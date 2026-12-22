#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
# Portable multi-checker kernel replay for Lean 4.35 split-file .olean modules.
# Checks:
#   1. Split-file Lean 4.35 module artifacts (.olean, .olean.server, .olean.private)
#   2. Module-mode declaration inventory for every declaration in CLAIM_MAP.tsv
#   3. Native leanchecker + leanchecker-paranoid across all compiled library modules
#   4. Export via leanexport + nanoda_bin kernel replay (strict 3-axiom allowlist)
# Fails loudly (nonzero exit, explicit error message) if any checker is missing,
# exits nonzero, or omits any mapped declaration.
set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "$0")" && pwd)"
LEAN_DIR="$(cd -- "$SCRIPT_DIR/.." && pwd)"
cd "$LEAN_DIR"

ROOT_MODULE="${ROOT_MODULE:-IsingNontrivialScattering}"
LEAN_PREFIX="${LEAN_PREFIX:-$(lake env lean --print-prefix)}"
LEANCHECKER_BIN="${LEANCHECKER_BIN:-${LEAN_PREFIX}/bin/leanchecker}"
PARANOID_BIN="${PARANOID_BIN:-${LEAN_PREFIX}/bin/leanchecker-paranoid}"
EXPORT_BIN="${EXPORT_BIN:-${LEAN_PREFIX}/bin/leanexport}"
NANODA_BIN="${NANODA_BIN:-${LEAN_PREFIX}/bin/nanoda_bin}"
SKIP_NANODA="${SKIP_NANODA:-0}"
REQUIRE_PARANOID="${REQUIRE_PARANOID:-1}"
NANODA_THREADS="${NANODA_THREADS:-2}"

fail() {
    echo "FAIL [kernel_replay]: $*" >&2
    exit 1
}

[[ -s CLAIM_MAP.tsv ]] || fail "Missing or empty CLAIM_MAP.tsv in $LEAN_DIR"
LIB_DIR=".lake/build/lib/lean"
[[ -f "${LIB_DIR}/${ROOT_MODULE}.olean" ]] || \
    fail "Missing built artifact ${LIB_DIR}/${ROOT_MODULE}.olean (run lake build first)"

# 1. Discover all compiled library modules and verify split-file Lean 4.35 artifacts
mapfile -t MODULES < <(
    find "${LIB_DIR}/${ROOT_MODULE}" "${LIB_DIR}/${ROOT_MODULE}.olean" -name '*.olean' 2>/dev/null \
    | sed "s|^${LIB_DIR}/||; s|\.olean$||; s|/|.|g" \
    | sort -u
)
[[ ${#MODULES[@]} -gt 0 ]] || fail "No compiled .olean modules discovered for ${ROOT_MODULE}"

for mod in "${MODULES[@]}"; do
    rel="${mod//.//}"
    for ext in olean olean.server olean.private; do
        if [[ ! -f "${LIB_DIR}/${rel}.${ext}" ]]; then
            fail "Missing Lean 4.35 split-file artifact: ${LIB_DIR}/${rel}.${ext}"
        fi
    done
done
echo "PASS [split-files]: verified .olean/.olean.server/.olean.private across ${#MODULES[@]} modules."

# 2. Extract mapped declaration names from CLAIM_MAP.tsv
mapfile -t DECLS < <(python3 -B -c '
import csv
with open("CLAIM_MAP.tsv", encoding="utf-8-sig", newline="") as f:
    r = csv.reader(f, delimiter="\t", strict=True)
    hdr = next(r)
    col = hdr.index("lean_declaration")
    seen = []
    for row in r:
        if not row: continue
        for item in row[col].split(";"):
            n = item.strip()
            if n and n not in seen:
                seen.append(n)
for n in seen:
    print(n)
')
DECL_COUNT="${#DECLS[@]}"
[[ "$DECL_COUNT" -gt 0 ]] || fail "No declarations parsed from CLAIM_MAP.tsv"

# 3. Verify every mapped declaration exists in the compiled environment (module-mode inventory)
TMP_DIR="$(mktemp -d -t kernel_replay_XXXXXX)"
cleanup() { rm -rf "$TMP_DIR"; }
trap cleanup EXIT

TMP_LIST="${TMP_DIR}/inventory.lean"
{
    echo "import ${ROOT_MODULE}"
    echo "open Lean in"
    echo "#eval show MetaM Unit from do"
    echo "  let env ← getEnv"
    for decl in "${DECLS[@]}"; do
        printf '  if (env.find? `%s).isNone then throwError "MISSING_DECL: %s"\n' "$decl" "$decl"
    done
    echo '  IO.println "INVENTORY_OK"'
} > "$TMP_LIST"

INV_OUT="$(lake env lean "$TMP_LIST" 2>&1)" || fail "Module-mode declaration inventory failed: $INV_OUT"
grep -q "INVENTORY_OK" <<< "$INV_OUT" || fail "Module-mode declaration inventory missing INVENTORY_OK: $INV_OUT"
echo "PASS [inventory]: all ${DECL_COUNT} mapped declarations present in ${ROOT_MODULE}."

# 4. Run native leanchecker across all declaration-bearing submodules + leanchecker-paranoid across all modules
[[ -x "$LEANCHECKER_BIN" ]] || fail "leanchecker binary not executable at LEANCHECKER_BIN=${LEANCHECKER_BIN}"
mapfile -t SUBMODULES < <(
    find "${LIB_DIR}/${ROOT_MODULE}" -name '*.olean' 2>/dev/null \
    | sed "s|^${LIB_DIR}/||; s|\.olean$||; s|/|.|g" \
    | sort -u
)
[[ ${#SUBMODULES[@]} -gt 0 ]] || fail "No declaration-bearing submodules discovered under ${LIB_DIR}/${ROOT_MODULE}"
echo "Running leanchecker across ${#SUBMODULES[@]} submodules..."
for mod in "${SUBMODULES[@]}"; do
    if ! lake env "$LEANCHECKER_BIN" "$mod"; then
        fail "leanchecker failed on module ${mod}"
    fi
done
echo "PASS [leanchecker]: ${#SUBMODULES[@]} submodules verified."

if [[ "$REQUIRE_PARANOID" == "1" ]]; then
    [[ -x "$PARANOID_BIN" ]] || fail "leanchecker-paranoid binary not executable at PARANOID_BIN=${PARANOID_BIN}"
    echo "Running leanchecker-paranoid across ${#SUBMODULES[@]} submodules..."
    for mod in "${SUBMODULES[@]}"; do
        if ! lake env "$PARANOID_BIN" "$mod"; then
            fail "leanchecker-paranoid failed on module ${mod}"
        fi
    done
    echo "PASS [leanchecker-paranoid]: ${#SUBMODULES[@]} submodules verified."
fi

# 5. Export mapped declarations with leanexport and replay with nanoda_bin
if [[ "$SKIP_NANODA" != "1" ]]; then
    [[ -x "$EXPORT_BIN" ]] || fail "leanexport binary not executable at EXPORT_BIN=${EXPORT_BIN}"
    [[ -x "$NANODA_BIN" ]] || fail "nanoda binary not executable at NANODA_BIN=${NANODA_BIN}"
    TMP_EXPORT="${TMP_DIR}/export.ndjson"
    TMP_CFG="${TMP_DIR}/nanoda.json"
    echo "Exporting ${DECL_COUNT} declarations from ${ROOT_MODULE} with leanexport..."
    if ! lake env "$EXPORT_BIN" "$ROOT_MODULE" -- "${DECLS[@]}" > "$TMP_EXPORT"; then
        fail "leanexport failed on ${ROOT_MODULE}"
    fi
    [[ -s "$TMP_EXPORT" ]] || fail "leanexport produced empty export file"
    cat > "$TMP_CFG" <<EOF
{
  "export_file_path": "${TMP_EXPORT}",
  "use_stdin": false,
  "num_threads": ${NANODA_THREADS},
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
EOF
    echo "Replaying NDJSON export with nanoda (${NANODA_BIN})..."
    if ! "$NANODA_BIN" "$TMP_CFG"; then
        fail "nanoda rejected export of ${ROOT_MODULE}"
    fi
    echo "PASS [nanoda]: ${DECL_COUNT} mapped declarations verified."
fi

echo "PASS [kernel_replay]: all enabled kernel checks succeeded (${#MODULES[@]} modules, ${DECL_COUNT} declarations)."
