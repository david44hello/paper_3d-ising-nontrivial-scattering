# Particles Proven to Scatter in 3D Ising Field Theory

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/KIWNZ.UBBDM  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25548885  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25446359

## Abstract

We prove that particles scatter in the three-dimensional Ising field theory. This theory is the massive scaling limit of the nearest-neighbor Ising ferromagnet on the cubic lattice, approached from high temperature at zero field, and it describes relativistic quantum particles in two space dimensions. The particles were constructed before, but it was open whether they interact. We show that two of the lightest particles can come in along any prescribed nonempty open set of directions and leave along any other, with nonzero amplitude, at energies arbitrarily close to the smallest energy of a pair. In this dimension, scattering was known for some weakly interacting fields. We do not assume that the interaction is weak. We also prove that, among the states that change sign under the spin flip, all masses below three times the smallest mass are isolated. The proof combines a strict inequality for Ising correlations with analytic continuation to the scattering amplitudes.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-ising-nontrivial-scattering/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32). 20 of 34 checked statements use no property of the scaling limit as input (19 intermediate steps of Sections 2, 3, 4 and 6, some of them implications from an earlier step, from a bound of [15], or from Huang's inequality [20, Eq. (2.13)], and one statement that gives an example for each of five of the twelve structures; the other seven have none in Lean), and 14 (Theorem 1.1, Proposition 2.1(a) and (b), Corollary 2.2, Lemmas 3.1, 4.1, 6.1 and 6.2, Propositions 4.2, 5.1 and 6.3, Corollary 6.4, and two estimates of Section 5, one of them with its covariance and norm bounds as hypotheses) are proved from explicit properties of the scaling limit (results of two earlier papers by the same author [14, 15] and of Huang [20], standard facts on the reconstruction of quantum fields, and steps of this paper that are named below) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Two of these inputs are the starting points of main results: the subtraction of the low-energy spectral term in the time domain, by which this paper defines the remainder D_T in Section 5 (for Proposition 5.1 and Lemma 6.1), and the incoming and outgoing limits of product packets [15, Proposition 5.4] (for Lemma 6.2). Some steps of this paper are not proved separately in Lean: rounding to lattice rows and mesh cells, the uniform two-point bound in the proof of Lemma 4.1, the exhaustion by finite boxes in the proof of Lemma A.1, the rescaling of the spins, measurable densities for the measures of Section 5, parity of the row and pair vectors, density of the cylinder vectors, the mass decomposition of the odd sector from 2m on, the derivatives in Lemma 3.1, and the equality of the Euclidean pair vectors with the field vectors. The Lean statements of Section 2 are about sets of masses defined by an abstract weight of the vectors; that this weight comes from the mass operator is not proved in Lean, and the last sentence of Corollary 2.2 is proved for the mass distribution of Gaussian momenta. Lemmas 3.2 and A.1 are not stated on their own in Lean; what the other proofs need from them is proved there. Lean does not construct the scaling limit. The estimate (7.1) and the formula for B(q) at the end of Section 4 are not formalized.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000066&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-ising-nontrivial-scattering/

## Contents

- `paper/3d_ising_nontrivial_scattering_v3.pdf`: the paper (v3, 24 pages).
- `paper/3d_ising_nontrivial_scattering_v3.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-nontrivial-scattering/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 10:03:55 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980909** (`2026-12-20 10:14:44 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-nontrivial-scattering/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-ising-nontrivial-scattering/blob/main/timestamps/v2/SHA256SUMS.txt) (28 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 11:41:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980919** (`2026-12-20 11:50:14 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-nontrivial-scattering/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-ising-nontrivial-scattering/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 05:54:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981402** (`2026-12-24 06:27:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
