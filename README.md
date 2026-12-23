# Particles Proven to Scatter in 3D Ising Field Theory

All twelve main results are proved in Lean, for every system with the properties listed in the input structures. Two of these properties are the starting points of main results, and they are assumed. The first is a subtraction in the time domain (`FixedDiskSystem.hsub_id`): tested against bounded functions of the total momentum, the transform of the amputated four-point function is a low-energy spectral term, present for times T ≥ 0, plus a remainder with a measurable density. From it Lean derives holomorphy and the Cauchy integral in Proposition 5.1 and Lemma 6.1, with decay bounds that are proved from the other inputs. The second is a pair of limits in norm (`SpinPairFieldLimit.hW_product_limit`): two smeared fields with product profiles and disjoint velocities, applied to the vacuum, converge to outgoing and incoming states for times to +∞ and −∞. From these limits Lean derives the convergence of the evolved ordered pair states in Lemma 6.2. Further steps of the paper are part of the inputs; Section 3 of the reading guide in `lean/` lists them. The results of Section 2 are about two sets of masses that an interval weight of the vectors defines; Section 2 of the guide says what identifies these sets with the mass spectrum. That the scaling limit of the 3D Ising model has the listed properties is the content of two earlier papers by the same author, of the cited work of Huang, of the literature on reconstruction, and of the steps listed in the guide. Lean does not construct this limit.

The paper is on Zenodo: [doi:10.5281/zenodo.25446359](https://doi.org/10.5281/zenodo.25446359).

What is in this repository:

- `lean/` — Lean 4.35.0 formalization, claim map, audit scripts, and a reading guide.
- `comparator/` — Separate `lake comparator` challenge file and configuration.
- `LICENSE` — Apache License 2.0.
- `NOTICE` — Rights notice.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
