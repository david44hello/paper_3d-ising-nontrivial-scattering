# Particles Proven to Scatter in 3D Ising Field Theory

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 20, 2026 UTC; mathematics unchanged since `v1`; Lean 4 formalization added)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25448736](https://doi.org/10.5281/zenodo.25448736) · [Zenodo (`v1`): 10.5281/zenodo.25446360](https://doi.org/10.5281/zenodo.25446360) · [Latest version (Zenodo): 10.5281/zenodo.25446359](https://doi.org/10.5281/zenodo.25446359)  
**GitHub release tags:** [`v2`](https://github.com/david44hello/paper_3d-ising-nontrivial-scattering/tree/v2) · [`v1`](https://github.com/david44hello/paper_3d-ising-nontrivial-scattering/tree/v1) · **Lean 4 formalization:** [lean/](lean/) ([guide](lean/WHAT_TO_READ.md)) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_3d-ising-nontrivial-scattering/tree/main/timestamps)

[Read the v2 paper](paper/3d_ising_nontrivial_scattering_v2.pdf) · [v2 LaTeX source](paper/3d_ising_nontrivial_scattering_v2.tex)

## Abstract

We prove that two lightest spin particles scatter nontrivially in the massive scaling limit of the nearest-neighbor Ising ferromagnet on the cubic lattice, approached from high temperature at zero field. In the resulting relativistic quantum theory in two space dimensions, there are nonzero transitions between arbitrarily prescribed open angular windows at energies arbitrarily close to the two-particle threshold. We prove discreteness of the odd mass spectrum below three times the mass gap. A four-current inequality gives a strict bound on a Euclidean four-point function after all four external poles are removed. We continue this quantity to physical wave packets by isolating a low-energy spectral measure and evaluating two external energy poles. The proof requires no assumption of asymptotic completeness. To the extent permitted by Mathlib, these results are verified in Lean.

## Contents

- `paper/3d_ising_nontrivial_scattering_v2.pdf` — Version v2 preprint (15 pages, US Letter)
- `paper/3d_ising_nontrivial_scattering_v2.tex` — Standalone LaTeX source for version v2
- `lean/` — Lean 4.35.0 formalization, claim map, audit scripts, and [verification guide](lean/WHAT_TO_READ.md)
- `comparator/` — Independent `lake comparator` challenge file and configuration
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)
- `LICENSE` — Apache License 2.0 (applies to `lean/` and `comparator/`)
- `NOTICE` — Rights notice

## Rights

- `paper/3d_ising_nontrivial_scattering_v2.pdf` and `paper/3d_ising_nontrivial_scattering_v2.tex`: All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 10:03:55 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980909** (`2026-12-20 10:14:44 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (28 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 11:41:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980919** (`2026-12-20 11:50:14 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
