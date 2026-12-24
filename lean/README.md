<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000066](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000066&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature and a short step of this paper's own proof (both listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-ising-nontrivial-scattering/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Particles Proven to Scatter in 3D Ising Field Theory

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-ising-nontrivial-scattering).

All twelve main results are proved in Lean, for every system with the properties listed in the input structures. Two of these properties are the starting points of main results, and they are assumed. The first is a subtraction in the time domain (`FixedDiskSystem.hsub_id`): tested against bounded functions of the total momentum, the transform of the amputated four-point function is a low-energy spectral term, present for times T ≥ 0, plus a remainder with a measurable density. From it Lean derives holomorphy and the Cauchy integral in Proposition 5.1 and Lemma 6.1, with decay bounds that are proved from the other inputs. The second is a pair of limits in norm (`SpinPairFieldLimit.hW_product_limit`): two smeared fields with product profiles and disjoint velocities, applied to the vacuum, converge to outgoing and incoming states for times to +∞ and −∞. From these limits Lean derives the convergence of the evolved ordered pair states in Lemma 6.2. Further steps of the paper are part of the inputs; [WHAT_TO_READ.md](WHAT_TO_READ.md), Section 3, lists them. The results of Section 2 are about two sets of masses that an interval weight of the vectors defines; Section 2 of the guide says what identifies these sets with the mass spectrum. That the scaling limit of the 3D Ising model has the listed properties is the content of two earlier papers by the same author (`doi:10.5281/zenodo.25438018` and `doi:10.5281/zenodo.25438636`), of the cited work of Huang, of the literature on reconstruction, and of the steps listed in the guide. Lean does not construct this limit.

In total, `Paper/Statements.lean` contains 34 audited declarations (zero custom axioms): all 12 main paper results (Theorem 1.1, Proposition 2.1(a)–(b), Section 2.3 continuum thresholds, Lemma 3.1, Lemma 4.1, Proposition 4.2, Proposition 5.1, Lemma 6.1, Lemma 6.2, Proposition 6.3, and Corollary 6.4), 2 supporting Section 5 deductions (`sec5_two_regime_decay` and `sec5_pair_small_and_ct`), 19 proofs of internal mathematical steps that take no input structure (some are implications from an earlier step of the paper or from Huang's inequality), and 1 interface inhabitation theorem (`interfaces_nonvacuous`, inhabiting the five base interface structures). Seven scaling-limit companion structures (`EvenRowLimit`, `OddRowLimit`, `SourceSlabLimit`, `FourCurrentLatticeLimit`, `FourCurrentTestedField`, `PairSpectralLimit`, `SpinPairFieldLimit`) encode the inputs from the two earlier papers by the same author, from Huang and from the literature on reconstruction, and the further steps of the paper, and have no proved synthetic witness in Lean.

For detailed proof scope, explicit inputs, and verification commands, see [WHAT_TO_READ.md](WHAT_TO_READ.md) and [AUDIT_NOTES.md](AUDIT_NOTES.md).

The one file with open proofs is `RegistryChallenge.lean`. It states the twelve main theorems with all their definitions and imports only Mathlib. `lake comparator` checks it against the library through `RegistrySolution.lean` and `comparator.json`.

## How to verify

Install `elan` and Lean 4.35.0, then from `lean/` run:

```bash
./scripts/check.sh
./scripts/kernel_replay.sh
```

The script checks the locked digests, scans all sources (it counts the 12 open goals of `RegistryChallenge.lean` and scans the rest strictly), builds the library and `RegistrySolution`, and compares the axiom reports with `AUDIT.md`. It does not build `RegistryChallenge.lean`; `lake comparator` does.

Expected final lines from `./scripts/check.sh`:

```text
Audited 34 distinct declarations across 34 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
