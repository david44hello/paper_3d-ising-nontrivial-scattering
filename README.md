# Particles Proven to Scatter in 3D Ising Field Theory

All twelve main results are proved in Lean. No main step of the paper is assumed. A few short standard steps are carried inside the input structures; Section 3 of the reading guide in `lean/` lists them. The theorems are about every system with the properties listed in the input structures. That the scaling limit of the 3D Ising model has these properties is the content of two earlier papers by the same author, of the cited work of Huang and of the literature on reconstruction. Lean does not construct this limit.

The paper is on Zenodo: [doi:10.5281/zenodo.25446359](https://doi.org/10.5281/zenodo.25446359).

What is in this repository:

- `lean/` — Lean 4.35.0 formalization, claim map, audit scripts, and a reading guide.
- `comparator/` — Separate `lake comparator` challenge file and configuration.
- `LICENSE` — Apache License 2.0.
- `NOTICE` — Rights notice.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
