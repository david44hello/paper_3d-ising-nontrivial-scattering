# What to Read: Guide to the Lean 4 Formalization

This guide explains the structure, mathematical coverage, explicit external inputs, and verification checks of the Lean 4.35.0 formalization of *Nontrivial scattering in the three-dimensional Ising scaling limit*.

## 1. Repository Layout

- `lean/IsingNontrivialScattering/Defs/Core.lean` — Concrete mathematical definitions in `ℝ²`, `ℝ³`, and `ℂ²`: unit-circle directions `UnitCircle` and `DisjointModAntipodal`, spin-flip parity `SpinParity`, `FiniteIsolatedShells`, two- and three-particle Minkowski invariant masses, filter polynomial `filterPoly`, Eq. (3.2) pair coordinates `pairCoords`, diameter `fourDiam`, ordered projection gaps `projGaps`, Eq. (3.2) transform exponent `transformExponent`, four-label pairings `Pairing4` and bubble sum `BScript`, subthreshold forward momenta `subthresholdMomenta`, Eq. (6.4) Lorentz boost `boostK`, and the external-derivative kernels `lszKernelK` and `lszKernelL`.
- `lean/IsingNontrivialScattering/Defs/PaperInterfaces.lean` — Seven explicit interface structures (`OddSpectrumSystem`, `SourceDecaySystem`, `FourCurrentSystem`, `FixedDiskSystem`, `LSZDoubleSystem`, `LSZSourceSystem`, `ScatteringSystem`) stating all outside citations and unformalized infinite-dimensional / lattice / analytic bridges as named hypotheses. Zero custom axioms are declared anywhere in the repository.
- `lean/IsingNontrivialScattering/Paper/Statements.lean` — All 25 audited theorems (13 conditional deductions covering every numbered claim and part of the paper + 11 unconditional Mathlib proofs of core algebraic, combinatorial, kinematic, geometric, and limit steps + 1 interface non-vacuity theorem).
- `lean/IsingNontrivialScattering/Proofs/` — Modular proof files (`Sec2OddSpectrum.lean`, `Sec3SourceDecay.lean`, `Sec4FourCurrent.lean`, `Sec5FixedDisk.lean`, `Sec6Scattering.lean`, `NonVacuity.lean`), imported privately by `Statements.lean`.
- `lean/CLAIM_MAP.tsv`, `lean/AUDIT.md`, `lean/AUDIT_NOTES.md`, `lean/PrintAxioms.lean` — Claim-by-claim map, machine-generated kernel axiom audit, modeling notes, and standalone `#check`/`#print axioms` script.
- `comparator/` — Independent `lake comparator` challenge file (`Challenge.lean`), target manifest (`comparator.json`), and comparator Lake configuration (`lakefile.toml`).

## 2. What Is Proved

### Main Paper Results (12 Conditional Deductions)

| Paper Claim | Lean Declaration | Status | What Lean Deduces |
| --- | --- | --- | --- |
| Theorem 1.1 | `IsingNontrivialScattering.thm_main_scattering` | `PROVED GIVEN ScatteringSystem` | Existence of two-particle packets in every sufficiently near-threshold open energy interval above $2m$, every ball about $P = 0$, and every pair of nonempty open rest-frame arcs modulo exchange with $\langle W_+ g, W_- f \rangle - \langle g, f \rangle \ne 0$; zero free overlap and actual deflection for arcs disjoint modulo exchange; $W_+ \ne W_-$. |
| Proposition 2.1(a) | `IsingNontrivialScattering.prop_oddspectrum_even_gap` | `PROVED GIVEN OddSpectrumSystem` | Every nonvacuum even invariant mass satisfies $\mu \ge 2m$ via $\gamma \uparrow m$. |
| Proposition 2.1(b) | `IsingNontrivialScattering.prop_oddspectrum_odd_discrete` | `PROVED GIVEN OddSpectrumSystem` | For every $b < 3m$ (including $b < m$ via the odd gap $m$), the odd sector up to $b$ consists of finitely many isolated mass shells of finite multiplicity, proved from dyadic odd-state counting and spatial sampling contradiction. |
| Section 2.3 (continuum thresholds) | `IsingNontrivialScattering.sec2_continuum_thresholds` | `PROVED GIVEN OddSpectrumSystem` | Both even $[2m, \infty)$ and odd $[3m, \infty)$ continuum thresholds are attained, with absolutely continuous pushforward measures charging every open subinterval above threshold. |
| Lemma 3.1 | `IsingNontrivialScattering.lem_productgap` | `PROVED GIVEN SourceDecaySystem` | Fixed-derivative decay $\lvert \partial^k U_j \rvert \le C(1+d)^2 e^{-M(g_1+g_3)-2mg_2}$ on every oriented unit axis ($\gamma \uparrow m$) and diameter bound $C(1+d)^2 e^{-2md}$ by projecting onto a maximizing diameter pair. |
| Lemma 4.1 | `IsingNontrivialScattering.lem_fourrows` | `PROVED GIVEN FourCurrentSystem` | For opposite pairs with $\max_i \lvert q_i \rvert < m$ and two distinct pairings: $0 < (\prod_i L(q_i)) / \mathcal{B}(q) \le \mathcal{L}_q D$ and absolute convergence, via the cube-cutoff volume limit $N \to \infty$, $r \to \infty$. |
| Proposition 4.2 | `IsingNontrivialScattering.prop_strict` | `PROVED GIVEN FourCurrentSystem` | Strict subthreshold sign $\int_{\mathbb{R}^2} J(z,0;s,i\kappa e;s',i\kappa e)\,ds\,ds' = \mathcal{L}_q U_j \le -2Z^4 / \mathcal{B}(q) < 0$, proved via Lemma 4.1, filter-polynomial normalization, subthreshold momentum geometry, and the $r \uparrow 1$ Yukawa-pole limit. |
| Proposition 5.1 | `IsingNontrivialScattering.prop_fixedisk` | `PROVED GIVEN FixedDiskSystem` | Holomorphic plus Cauchy-integral continuation of $J$ on a fixed complex neighborhood of $(2m, 0, 0)$ with uniform exponential total-variation decay in $\lvert s \rvert + \lvert s' \rvert$, deduced via `sec5_two_regime_decay`. |
| Lemma 6.1 | `IsingNontrivialScattering.lem_lszdouble` | `PROVED GIVEN LSZDoubleSystem` | Off-cut measure-tested double-pole inversion $F = A / ((\Omega - z)(\Omega' - z))$ on a small full-norm neighborhood ($s, s' > 2$, denominators nonzero on test support) and exact pointwise subthreshold on-shell identity Eq. (6.3) via `sec6_lsz_kernel_onshell`. |
| Lemma 6.2 | `IsingNontrivialScattering.lem_lszsource` | `PROVED GIVEN LSZSourceSystem` | Norm convergence $e^{i\tau H}\eta(H)Y_s(e^{-i\tau\Omega}f) \to W_\pm I(\eta(\Omega)e^{-c\Omega-\delta s}f)$ as $\tau \to \pm\infty$ ($s > 2$, $c > s/2 + 1$) from rapid commutator/shell decay and Haag–Ruelle Cook convergence. |
| Proposition 6.3 | `IsingNontrivialScattering.prop_lszphysical` | `PROVED GIVEN ScatteringSystem` | Vanishing connected two-to-two scattering forces vanishing of the upper boundary of $\mathcal{A}$ on any physical patch $E^2 - \lvert P \rvert^2 > 4m^2$ for all direction pairs $n, n' \in S^1$, derived from the two-way evaluation of Eq. (6.5), nonzero pole prefactor, and test separation. |
| Corollary 6.4 | `IsingNontrivialScattering.cor_lszangles` | `PROVED GIVEN ScatteringSystem` | Simultaneous energy, total-momentum, and open rest-frame arc packet existence plus zero free overlap and nonzero deflection for arcs disjoint modulo antipodal map; proved by shrinking to a physical patch, arc-local Proposition 6.3, angular analyticity on $S^1 \times S^1$, subthreshold continuation at $P = 0$, and contradiction with Proposition 4.2. |

### Supporting Mathematical Cores (11 Unconditional + 1 Conditional + 1 Consistency)

| Section / Topic | Lean Declaration | Status | Content |
| --- | --- | --- | --- |
| Section 2.2 | `sec2_twisted_trace_doubling` | `PROVED` | Exact Perron-ratio elimination and quartic trace comparison $\lvert R_2 - R_1^4 \rvert \le 16(e^\eta - 1)$ for positive bounded traces $0 < R_1, R_2 \le 2$ (allowing twisted traces below $1$). |
| Section 2.3 | `sec2_odd_quadruple_threshold` | `PROVED` | Parity-energy combinatorics: every ordered quadruple of odd total parity with at least two nonvacuum entries has total energy $\ge 3\gamma$. |
| Section 2.3 | `sec2_dyadic_count_and_sampling` | `PROVED` | Dyadic odd-state recursion bound $M(n, y) \le 4^n e^{E_{\mathrm{tot}}} M(0, y_1)$ and asymptotic spatial-sampling contradiction. |
| Section 2.3 | `sec2_multiparticle_kinematics` | `PROVED` | Two- and three-particle $(1, 2)$-Minkowski invariant mass lower bounds ($2m, 3m$) and exact attainment of every $M \ge 2m$ and $M \ge 3m$. |
| Section 3 | `sec3_filter_poly_properties` | `PROVED` | $Q(-m^2) = 1$ (including $D = \emptyset$), $(m^2 - \lambda^2) Q(-\lambda^2) = 0$ on $\{m\} \cup D$, and $Q(-r^2 m^2) \to 1$ as $r \to 1$. |
| Section 3 | `sec3_pair_coords_geometry` | `PROVED` | Diameter lower bounds $d \ge \lvert T \rvert + (\lvert s \rvert + \lvert s' \rvert)/2$ and $d \ge \max(\lvert X \rvert, (\lvert y \rvert + \lvert y' \rvert)/2)$; subthreshold momenta $\lvert q_i \rvert = m$ and $\lvert q_i + q_j \rvert < 2m$ for all $i \ne j$. |
| Section 4 | `sec4_volume_limit_fourrows` | `PROVED` | Exact $N \to \infty$ then $r \to \infty$ volume-cancellation limit deriving $P / B \le D$. |
| Section 4 | `sec4_subthreshold_pole_limit` | `PROVED` | Exact `Filter.Tendsto` limit $(m^2 - r^2 m^2) L(r q) \to Z$ as $r \uparrow 1$ from the Yukawa pole formula. |
| Section 5 | `sec5_two_regime_decay` | `PROVED GIVEN FixedDiskSystem` | Two-regime reflection-depth optimization ($a = \lvert s \rvert/2 + 2$ vs $a = \frac{m}{2B}\lvert y \rvert$, verifying $2m\lvert y \rvert \le 4Ma$) yielding $\lVert W(s, y) \rVert \le C_W e^{-c_W(\lvert s \rvert + \lvert y \rvert)}$ and two-region remainder exponential TV bound Eq. (5.4). |
| Section 6.1 | `sec6_lsz_kernel_onshell` | `PROVED` | Exact algebraic evaluation: for $z \ne \Omega = \omega_1 + \omega_2$, $L_z(r) = (\Omega - z) K_z(r)$; separately on the shell $z = \Omega$, $L_\Omega(r) = e^{-\delta r} / (4 \omega_1 \omega_2)$ for all $r \in \mathbb{R}$, where $\delta = (\omega_1 - \omega_2) / 2$. |
| Section 6.3 | `sec6_boost_kinematics` | `PROVED` | Exact algebraic verification of Eq. (6.4): for $m > 0$, $u > 0$, $u^2 - \lvert P \rvert^2 > 4m^2$, and unit $n \in S^1$, $\omega(P/2 + K(u, P, n)) + \omega(P/2 - K(u, P, n)) = u$; for $m > 0$, $0 < z < 2m$, and unit $e \in S^1$, the subthreshold $P = 0$ complex square norm satisfies $K(z, 0, e) \cdot K(z, 0, e) = -(m^2 - z^2/4)$. |
| Section 6.4 | `sec6_disjoint_arcs_exist` | `PROVED` | Explicit nonempty open arcs $U, V \subset S^1$ satisfying `DisjointModAntipodal U V`. |
| Sections 1–6 | `interfaces_nonvacuous` | `PROVED` | Concrete Lean witnesses proving all seven interface structures are inhabited and logically consistent. |

## 3. Explicit External Inputs and Published Sources

All external results enter as named structure fields rather than axioms:

- **High-temperature thermal scaling limit:** D. Goel, *3D Ising Field Theory Proven Unique with a Mass Gap Above the Curie Point*, Zenodo, `doi:10.5281/zenodo.25438018` (2026).
- **Wightman reconstruction, isolated lowest mass shell, Yukawa pole, finite-cylinder estimates, and Haag–Ruelle scattering isometries:** D. Goel, *Stable Particles and Scattering States Proven in the 3D Ising Scaling Limit*, Zenodo, `doi:10.5281/zenodo.25438636` (2026), Theorems 1.1 and 2.1, Lemmas 4.2–4.4, Lemma 5.2, Propositions 5.3–5.4, and Sections 2–5. (Note: Lemma 5.2 and Proposition 5.3 there stop below $2m$; the odd-sector adaptation through each $b < 3m$ belongs to the present paper.)
- **Two-current identity and four-current inequality:** T. C. Huang, *Construction of the three-dimensional Ising conformal field theory*, Hexagon `2612.02399v2` (2026), Eq. (2.5) and Proposition 2.2, Eq. (2.13) (p. 18); see also T. C. Huang, *A one-bubble inequality and non-Gaussian limits of the critical three-dimensional Ising model*, Hexagon `2612.01421v1` (2026).
- **Numerical forward scattering and Appendix C even-sector bound:** J. Matos, *Forward Scattering from Screening Masses in the 3D Ising Model*, `arXiv:2612.00176v2` (2026).
- **Unformalized internal bridges (distinct from cited results above):**
  - *Section 2:* Finite-volume lattice/transfer realization of the wide-torus even gap (`even_cylinder_doubling`), dyadic odd-state recursion (`dyadic_odd_recursion`), odd-sector spatial sampling transfer through $b < 3m$ (`odd_sampling_lower`), and absolute continuity / positive finite-class weighting of the two- and three-particle momentum pushforward measures (`heven_ac`, `hodd_ac`, `heven_charged_of_attained`, `hodd_charged_of_attained`).
  - *Section 3:* Rotated slab-cut Markov / $L^q$-clipping bound at every $0 < \gamma < m$ (`axis_gamma_bound`).
  - *Section 4:* Continuum cube-cutoff convergence (`hhuang_cube_bound`, `hL_cutoff_tendsto`), absolute convergence of $\mathcal{L}_q D$ (`hLqD_convergent`), distributional amputation identity (`hamputation_id`), continuity limits along $r \uparrow 1$ (`hbHat_tendsto`, `hB_tendsto`, `hLqUj_tendsto`), and Jacobian-1 change of variables (`hintJ_eq_LqUj`).
  - *Section 5:* Reflected pair-vector bounds (`hWNorm_time_bound`, `hWNorm_space_bound` under $2m\lvert y \rvert \le 4Ma$), remainder bounds (`hDT_diam_bound`, `hDT_high_energy_bound`), and the Laplace/Fourier transform implication from the two proved exponential decays (`hlaplace_fourier_from_decay`).
  - *Section 6:* Cleared distributional Klein–Gordon convolution and subthreshold kernel factorization (`hconvolution_factor`), commutator/shell-substitution decay (`hcommutator_tendsto`), weighted Haag–Ruelle Cook limit (`hcook_tendsto`), both spectral-jump evaluations (`hjump_eq_connected`, `hjump_eq_pole_pairing`), test separation (`htest_separation`), angular real analyticity on $S^1 \times S^1$ (`hangular_analyticity`), and boundary-to-subthreshold analytic continuation returning a zero of `fourCurrent.intJ` (`hsubthreshold_continuation`).
  - *Abstract conventions:* `transformExponent` records the exact Fourier phase signs $+i k \cdot y - i k' \cdot y'$, whereas the abstract functionals are interpreted under that convention rather than constructed as concrete integrals. `ScatteringSystem` specifies scalar homogeneity including complex conjugation rather than full sesquilinearity or a Hilbert-space realization. The seven consistency witnesses in `interfaces_nonvacuous` are abstract and independent; they do not realize a common quantum field.

## 4. Verification Summary

All checks below ran on Lean 4.35.0 (`commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, `x86_64-unknown-linux-gnu`) against the exact frozen Lean sources and comparator inputs (12 `.lean` source files, `Challenge.lean`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`).

- **Primary build and axiom audit (`./scripts/check.sh` from `lean/`):** Cold build completed in 45.15 s (2,278 Lake jobs) with peak RSS 2,818,424 KiB (~2.69 GiB). Both independent 25-row `#print axioms` probes (`scripts/audit.py` and `PrintAxioms.lean`) match `AUDIT.md` with strictly the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) in every row and zero `sorry` or forbidden constructs.
- **Native module replay (distinct from exported-target checks):**
  - Split-file declaration inventory across all 10 compiled library modules (`.olean`, `.olean.server`, `.olean.private`): 637 safe entries covering 632 distinct safe names (five compiler-generated equation lemmas appear in two modules each with independently verified equal types), 0 `unsafe`/`partial` entries, and all 25 mapped targets present.
  - Native `bin/leanchecker` (SHA-256 `12c38901`) replayed all 9 declaration-bearing modules directly, with the empty root module `IsingNontrivialScattering` checked separately.
  - Native `bin/leanchecker-paranoid` (SHA-256 `ca74d1e9`) replayed all 10 modules directly.
- **All-module declaration export (separate from comparator exports):** Whole-library export (91,088,618 bytes; SHA-256 `e7b4b6b3309d6af2270a0b7599b7815889fd6707d30d3e27f5c99fbef2b0b277`; 17,171 declaration records including dependencies, 4 quotient records, 581 inductive records, 1,821 inductive members, 0 missing names, axioms `{propext, Quot.sound, Classical.choice}`) passed **all seven checker runs across six implementations**:
  1. Lean default (`--from-export`),
  2. `leanchecker-paranoid --from-export` (`ca74d1e9`),
  3. `lean4lean` (`baaec030`, 17,168 declarations),
  4. `con-leche` (`23a32522`, 17,171 declarations),
  5. `con-ron` (`60f4ca9f`, 17,171 declarations),
  6. bundled `nanoda_bin` (`cbf13950`, 18,411 expanded declarations; zero type errors, one pretty-printer diagnostic `"Unable to print axioms"`),
  7. standalone `nanoda_bin` 0.4.32 (`9b5b5be4`, 18,411 expanded declarations; zero type errors, one pretty-printer diagnostic `"Unable to print axioms"`).
- **Lake Comparator exported-target checks (run from staged `lean/`):** All three modes matched all 25 ordered targets across both Challenge and Solution exports and returned `Your solution is okay!`:
  - Standard (`lake comparator` from staged `lean/`): 82.99 s (2 kernel checks: bundled NanoDa and Lean default).
  - Paranoid (`lake comparator --paranoid` from staged `lean/`): 88.67 s (7 kernel invocations across 6 implementations: `con-leche` 16,930, `con-ron` 16,930, `lean4lean` 16,927, `leanchecker-paranoid --from-export`, Lean default, and bundled NanoDa invoked twice as one implementation).
  - Standalone NanoDa 0.4.32 (`lake comparator --config standalone.json` from staged `lean/`): 42.20 s (2 kernel checks: standalone `nanoda_bin` 0.4.32 and Lean default).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
