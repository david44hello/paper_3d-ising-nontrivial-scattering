# Lean 4 Formalization: Nontrivial Scattering in the Three-Dimensional Ising Scaling Limit

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-ising-nontrivial-scattering).

This Lean 4 formalization covers every numbered theorem, proposition, lemma, and corollary of the paper through 13 conditional deductions — Theorem 1.1 (with exact wave-packet quantifiers, disjoint-arc deflection with zero free overlap, and unequal scattering maps), Proposition 2.1(a)–(b), Section 2.3 continuum thresholds, Lemma 3.1, Lemma 4.1, Proposition 4.2, Proposition 5.1, Lemma 6.1, Lemma 6.2, Proposition 6.3, Corollary 6.4, and the Section 5 two-regime exponential decay deduction — together with 11 unconditional Mathlib proofs of core algebraic, combinatorial, kinematic, geometric, and limit steps, and 1 interface non-vacuity proof. The concrete 3D Ising lattice construction, Osterwalder–Schrader / Wightman reconstruction, random-current / transfer-matrix bounds, Huang's four-current inequality, and analytic distribution / continuation steps enter explicitly as named interface hypotheses rather than being constructed in Lean; zero custom axioms are used.

For detailed proof scope, explicit inputs, and verification records, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install `elan` and Lean 4.35.0, then from `lean/` run:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 25 distinct declarations across 25 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
