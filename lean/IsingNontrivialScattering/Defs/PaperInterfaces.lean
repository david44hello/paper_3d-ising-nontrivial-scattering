-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace IsingNontrivialScattering

open scoped BigOperators
open Filter Topology

/-! ### Explicit Paper Interfaces (Sections 1–6)

Each structure below records the analytic objects, published/preprint external inputs
(Goel 2026 Zenodo doi:10.5281/zenodo.25438018; Goel 2026 Zenodo doi:10.5281/zenodo.25438636;
Huang Hexagon 2612.01421v1 and 2612.02399v2; Matos arXiv:2612.00176v2), and unformalized
infinite-dimensional spectral / lattice / distribution bridges used by the paper's deductions.
No structure assumes the conclusion of any numbered theorem, proposition, lemma, or corollary. -/

/-! #### Section 2: Odd Spectrum Below `3m` and Continuum Thresholds -/

/-- Interface for Proposition 2.1(a)–(b) and the Section 2.3 continuum thresholds.
Takes as inputs:
- the mass gap `m > 0`, finite-cylinder trace bounds (Goel211 Lemmas 4.3–4.4),
- the random-current even covariance bound Eq. (2.2) (Matos App. C / switching),
- the rotated twisted-seam Perron ratio and trace comparison,
- this paper's odd-subspace spatial sampling transfer through each `b < 3m` (adapting the
  `< 2m` argument of Goel211 Lemma 5.2 & Prop. 5.3 to the Lorentz-invariant odd sector),
- parity preservation and absolute continuity of the two- and three-particle momentum pushforward
  measures under the Haag–Ruelle isometries (Goel211 Sec. 5.3 & Prop. 5.4). -/
structure OddSpectrumSystem where
  m : ℝ
  hm_pos : 0 < m
  evenSpec : Set ℝ
  oddSpec : Set ℝ
  oddMult : ℝ → ℕ∞
  /-- Lower mass gap in the odd sector: every odd-sector invariant mass is at least `m`
  (Goel211 Theorem 1.1). -/
  hodd_lower_gap : ∀ μ ∈ oddSpec, m ≤ μ
  /-- For every `0 < γ < m`, finite-cylinder odd-gap `γ` implies via Eq. (2.2) that nonvacuum
  even eigenfunctions have decay rate at least `2γ`, and taking `R → ∞`, `w → ∞`, and Lorentz
  covariance places every nonvacuum even invariant mass at least `2γ`. -/
  even_cylinder_doubling : ∀ γ : ℝ, 0 < γ → γ < m → ∀ μ ∈ evenSpec, 2 * γ ≤ μ
  /-- Dyadic odd-state counts `N⁻_w(z)` on squares of dyadic width `w = 2^j` (uniform in large `R`). -/
  oddCount : ℕ → ℝ → ℝ
  oddCount_nonneg : ∀ j z, 0 ≤ oddCount j z
  oddCount_mono : ∀ j z₁ z₂, z₁ ≤ z₂ → oddCount j z₁ ≤ oddCount j z₂
  /-- Dyadic width scale `w_0 = 2^{j_0}` and summable shift / relative error sequences arising
  from Eq. (2.3), the binomial filter of Goel211 Theorem 4.1, and the odd-quadruple `3γ` threshold. -/
  dyadic_odd_recursion :
    ∀ b : ℝ, m ≤ b → b < 3 * m →
      ∃ y y₁ : ℝ, b < y ∧ y < y₁ ∧ y₁ < 3 * m ∧
      ∃ j₀ : ℕ, ∃ shift err : ℕ → ℝ,
        (∀ k, 0 ≤ shift k) ∧
        (∀ k, 0 ≤ err k) ∧
        (∃ S_tot : ℝ, S_tot < y₁ - y ∧ ∀ n : ℕ, ∑ k ∈ Finset.range n, shift k ≤ S_tot) ∧
        (∃ E_tot : ℝ, ∀ n : ℕ, ∑ k ∈ Finset.range n, err k ≤ E_tot) ∧
        (∀ k z, y ≤ z → z + shift k ≤ y₁ →
          1 + oddCount (j₀ + k + 1) z ≤ 4 * (1 + err k) * (1 + oddCount (j₀ + k) (z + shift k)))
  /-- Spatial sampling transfer in the Lorentz-invariant odd subspace (extending the `< 2m`
  method of Goel211 Lemma 5.2 & Prop. 5.3 to each `b < 3m` via odd projection of cylinder tests):
  if `FiniteIsolatedShells oddSpec oddMult b` fails, then for every `y ∈ (b, 3m)` there exists
  `c > 0` such that every `n ≥ 1` forces `oddCount j y ≥ c * n * (2 ^ j : ℝ)²` for all
  sufficiently large `j`. -/
  odd_sampling_lower :
    ∀ b y : ℝ, m ≤ b → b < y → y < 3 * m →
      ¬ FiniteIsolatedShells oddSpec oddMult b →
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∃ J : ℕ, ∀ j ≥ J,
        c * (n : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ oddCount j y
  /-- Parity-preserving Haag–Ruelle scattering maps (Goel211 Sec. 5.3 & Prop. 5.4) embed the
  two- and three-particle mass-`m` continua into the even and odd spectra respectively. -/
  two_particle_in_even : ∀ p₁ p₂ : Vec2, twoParticleInvMass m p₁ p₂ ∈ evenSpec
  three_particle_in_odd : ∀ p₁ p₂ p₃ : Vec2, threeParticleInvMass m p₁ p₂ p₃ ∈ oddSpec
  /-- Pushforward invariant-mass measures on the two-particle (even) and three-particle (odd)
  sectors, together with absolute continuity above threshold (gradient of invariant mass vanishes
  only on the null equal-velocity locus for `n = 2, 3`). -/
  evenPushforwardMass : Set ℝ → ℝ
  oddPushforwardMass : Set ℝ → ℝ
  evenPushforwardAC : Prop
  oddPushforwardAC : Prop
  heven_ac : evenPushforwardAC
  hodd_ac : oddPushforwardAC
  heven_charged_of_attained :
    ∀ a b : ℝ, 2 * m ≤ a → a < b →
      (∃ p₁ p₂ : Vec2, twoParticleInvMass m p₁ p₂ ∈ Set.Ioo a b) →
      0 < evenPushforwardMass (Set.Ioo a b)
  hodd_charged_of_attained :
    ∀ a b : ℝ, 3 * m ≤ a → a < b →
      (∃ p₁ p₂ p₃ : Vec2, threeParticleInvMass m p₁ p₂ p₃ ∈ Set.Ioo a b) →
      0 < oddPushforwardMass (Set.Ioo a b)

/-! #### Section 3: Amputated Euclidean Source `j` and Four-Point Decay -/

/-- Interface for Lemma 3.1 (four-point decay of `U_j` and its fixed derivatives).
Takes as inputs `2m < M < 3m`, the finite odd-mass set `D ⊂ (m, M]` from Proposition 2.1(b),
and the slab-cut Markov / clipping / even-gap / single-field decay bound along any rotated axis. -/
structure SourceDecaySystem where
  m : ℝ
  M : ℝ
  hm_pos : 0 < m
  hM_lower : 2 * m < M
  hM_upper : M < 3 * m
  oddMasses : Finset ℝ
  hoddMasses : ∀ l ∈ oddMasses, m < l ∧ l ≤ M
  /-- `k`-th center-derivative seminorm magnitude `|∂^k U_j(x₁, x₂, x₃, x₄)|`. -/
  UjDerivAbs : ℕ → (Fin 4 → Vec3) → ℝ
  hUjDerivAbs_nonneg : ∀ k x, 0 ≤ UjDerivAbs k x
  /-- Rotated slab-cut estimate from even-gap `2γ` (`0 < γ < m`) and single-field mass `M`
  decay (after removing `L^q` clipping error `C e^{-c(1+d)^2}` and crossing pairings). -/
  axis_gamma_bound :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ < m →
        ∀ (x : Fin 4 → Vec3) (e : Vec3), normSq3 e = 1 →
          let g := projGaps e x
          UjDerivAbs k x ≤ C * (1 + fourDiam x) ^ 2 *
            Real.exp (-M * (g.1 + g.2.2) - 2 * γ * g.2.1)

/-! #### Section 4: Integrated Four-Current Inequality and Strict Subthreshold Sign -/

/-- Interface for Lemma 4.1 (integrated four-current bound) and Proposition 4.2
(strict subthreshold sign after removing all four external poles).
External inputs:
- Yukawa asymptotics of `G` and pole `L(a) = Z / (m² - |a|²) + O(1)` (Goel211 Theorem 1.1),
- two-current pair majorant Eq. (4.3) (Huang Hexagon 2612.02399v2 Eq. (2.5)),
- integrated four-current inequality Eq. (4.4) on cubes `C_N = [-N, N]³`
  (Huang Hexagon 2612.02399v2 Proposition 2.2, Eq. (2.13)),
- distributional amputation identity Eq. (3.1) for `r ∈ (0, 1)`. -/
structure FourCurrentSystem where
  m : ℝ
  Z : ℝ
  hm_pos : 0 < m
  hZ_pos : 0 < Z
  oddMasses : Finset ℝ
  hoddMasses : ∀ l ∈ oddMasses, m < l
  /-- Pairings `P`: any two distinct pairings of the four labels (`card = 2`) used in `B(q)`. -/
  pairings : Finset Pairing4
  hpairings_card : pairings.card = 2
  /-- Two-point Laplace transform `L(a) = ∫ e^{a · x} G(x) dx` for `|a| < m`. -/
  L : Vec3 → ℝ
  /-- Squared-pair Laplace transform `B(a) = ∫ e^{a · x} G(x)² dx` for `|a| < 2m`. -/
  B : Vec3 → ℝ
  /-- Integrated four-point spin cumulant `L_q D` where `D = -U_φ / 2`, and its absolute
  convergence predicate (`L_q D < ∞` from the geometric-mean two-current majorant Eq. (4.3)). -/
  LqD : (Fin 4 → Vec3) → ℝ
  LqD_abs_convergent : (Fin 4 → Vec3) → Prop
  /-- Integrated four-point source cumulant `L_q U_j`. -/
  LqUj : (Fin 4 → Vec3) → ℝ
  /-- Integrated `J`-transform `∫_{ℝ²} J(z, 0; s, iκe; s', iκe) ds ds'`. -/
  intJ : ℝ → Vec2 → ℝ
  /-- Normalized radial bump transform `b̂(i q)` on `ℝ³`, equal to `1` on `|q| = m`
  and continuous along `r ↑ 1`. -/
  bHat : Vec3 → ℝ
  /-- Positivity of `L(a)` for `|a| < m`. -/
  hL_pos : ∀ a : Vec3, norm3 a < m → 0 < L a
  /-- Positivity of `B(a)` for `|a| < 2m`. -/
  hB_pos : ∀ a : Vec3, norm3 a < 2 * m → 0 < B a
  /-- Yukawa pole formula Eq. (4.1) from Goel211 Theorem 1.1:
  `L(a) = Z / (m² - |a|²) + O(1)` as `|a| ↑ m`. -/
  hL_pole : ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ a : Vec3, norm3 a < m →
    |L a - Z / (m ^ 2 - normSq3 a)| ≤ C_L
  /-- Cube-cutoff integrals `L_r(a)` over `C_r` approaching `L(a)` as `r → ∞` and cube-averaged
  four-current inequality Eq. (4.4) from Huang (Hexagon 2612.02399v2 Prop. 2.2, Eq. (2.13))
  with volume `|C_N|` and `|C_{N-r}| / |C_N| → 1`. -/
  L_cutoff : ℕ → Vec3 → ℝ
  hL_cutoff_tendsto : ∀ a : Vec3, norm3 a < m →
    Tendsto (fun r : ℕ => L_cutoff r a) atTop (nhds (L a))
  hL_cutoff_nonneg : ∀ r : ℕ, ∀ a : Vec3, norm3 a < m → 0 ≤ L_cutoff r a
  /-- Cube-cutoff consequence of Eq. (4.4): for every `q` with `q₁ = -q₃`, `q₂ = -q₄`,
  `max_i |q_i| < m`, and every `r < N`, the unsquared left side on `C_{N-r}` squared is at most
  `LqD q * BScript pairings B q * ∏ i, L (q i)` times `(|C_N| / |C_{N-r}|)²`. -/
  hhuang_cube_bound :
    ∀ (q : Fin 4 → Vec3), q 0 = neg3 (q 2) → q 1 = neg3 (q 3) →
      (∀ i, norm3 (q i) < m) →
      ∀ r N : ℕ, r < N →
        ((((N - r : ℕ) : ℝ) / (N : ℝ)) ^ 3 * ∏ i : Fin 4, L_cutoff r (q i)) ^ 2 ≤
          LqD q * (BScript pairings B q * ∏ i : Fin 4, L (q i))
  /-- Absolute convergence (`L_q D < ∞`) from the geometric-mean two-current majorant Eq. (4.3)
  (Huang Hexagon 2612.02399v2 Eq. (2.5)) and uniform local integrability on unit cubes. -/
  hLqD_convergent : ∀ (q : Fin 4 → Vec3), q 0 = neg3 (q 2) → q 1 = neg3 (q 3) →
    (∀ i, norm3 (q i) < m) → LqD_abs_convergent q
  /-- Amputation identity Eq. (3.1) for subthreshold scaled weights `r • q` (`0 < r < 1`):
  `-(1/2) L_{rq} U_j = L_{rq} D * ∏_i [(m² - r² m²) Q(-r² m²) b̂(i r q_i)]`. -/
  hamputation_id :
    ∀ (z : ℝ) (e : Vec2), 0 < z → z < 2 * m → onUnitCircle e →
      ∀ r : ℝ, 0 < r → r < 1 →
        -(1 / 2 : ℝ) * LqUj (fun i => smul3 r (subthresholdMomenta m z e i)) =
          LqD (fun i => smul3 r (subthresholdMomenta m z e i)) *
            ∏ i : Fin 4,
              ((m ^ 2 - r ^ 2 * m ^ 2) * filterPoly m oddMasses (-(r ^ 2 * m ^ 2)) *
                bHat (smul3 r (subthresholdMomenta m z e i)))
  /-- Radial bump normalization `b̂(i q_i) = 1` on `|q_i| = m` and continuity along `r ↑ 1`. -/
  hbHat_tendsto :
    ∀ (z : ℝ) (e : Vec2), 0 < z → z < 2 * m → onUnitCircle e → ∀ i : Fin 4,
      Tendsto (fun r : ℝ => bHat (smul3 r (subthresholdMomenta m z e i)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 1)
  /-- Continuity of `B(r a)` as `r ↑ 1` for `|a| < 2m`. -/
  hB_tendsto :
    ∀ a : Vec3, norm3 a < 2 * m →
      Tendsto (fun r : ℝ => B (smul3 r a)) (nhdsWithin 1 (Set.Iio 1)) (nhds (B a))
  /-- Strict decay margin of `U_j` (Section 3) justifies `L_{rq} U_j → L_q U_j` as `r ↑ 1`. -/
  hLqUj_tendsto :
    ∀ (z : ℝ) (e : Vec2), 0 < z → z < 2 * m → onUnitCircle e →
      Tendsto (fun r : ℝ => LqUj (fun i => smul3 r (subthresholdMomenta m z e i)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (LqUj (subthresholdMomenta m z e)))
  /-- Change-of-variables Jacobian-1 identification of `∫_{ℝ²} J(z, 0; s, iκe; s', iκe) ds ds'`
  with `L_q U_j` for `q = subthresholdMomenta m z e`. -/
  hintJ_eq_LqUj :
    ∀ (z : ℝ) (e : Vec2), 0 < z → z < 2 * m → onUnitCircle e →
      intJ z e = LqUj (subthresholdMomenta m z e)

/-! #### Section 5: Fixed Neighborhood in Relative Momenta -/

/-- Interface for Proposition 5.1 (Cauchy-integral decomposition of `J` on a fixed neighborhood
`|z - 2m| < r`, `|Im k|, |Im k'| < r` with uniform exponential total-variation decay in
`|s| + |s'|`). Takes the projected pair vector norms `‖W(s, y)‖`, remainder TV norms `‖D_T‖_TV`,
and Laplace/Fourier transform bounds from the exponential bounds proved in Section 5. -/
structure FixedDiskSystem where
  m : ℝ
  B : ℝ
  M : ℝ
  hm_pos : 0 < m
  hB_lower : 2 * m < B
  hB_upper : B < M
  /-- Abstract measure-valued type on the compact total-momentum ball `K ⊂ ℝ²`. -/
  MeasK : Type
  /-- Measure-valued representation of `J`, holomorphic remainder `R`, and Cauchy integral term. -/
  JVal : ℂ → ℝ → CVec2 → ℝ → CVec2 → MeasK
  RVal : ℂ → ℝ → CVec2 → ℝ → CVec2 → MeasK
  CauchyVal : ℂ → ℝ → CVec2 → ℝ → CVec2 → MeasK
  addMeas : MeasK → MeasK → MeasK
  /-- Total variation norms `‖R‖_TV` and `‖ν‖_TV`. -/
  RTV : ℂ → ℝ → CVec2 → ℝ → CVec2 → ℝ
  nuTV : ℝ → CVec2 → ℝ → CVec2 → ℝ
  /-- Holomorphy predicates on an open neighborhood of radius `r`. -/
  RHolomorphicOn : ℝ → Prop
  nuHolomorphicOn : ℝ → Prop
  /-- Projected pair vector norm `‖W(s, y)‖` and reflected-norm bounds along time and space.
  The spatial bound requires `2 m |y| ≤ 4 M a` so that the two crossed-pair covariance products
  (with total exponent `4 M a` across the reflection plane) are dominated by `exp(-2 m |y|)`. -/
  WNorm : ℝ → Vec2 → ℝ
  hWNorm_nonneg : ∀ s y, 0 ≤ WNorm s y
  hWNorm_time_bound :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ s : ℝ, ∀ y : Vec2, ∀ a : ℝ, |s| / 2 + 2 ≤ a →
      WNorm s y ^ 2 ≤ C₁ * (1 + a + norm2 y) ^ 2 *
        Real.exp (2 * B * a - 2 * M * |s| - 2 * m * (2 * a - |s|))
  hWNorm_space_bound :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ s : ℝ, ∀ y : Vec2, ∀ a : ℝ,
      |s| / 2 + 2 ≤ a → 2 * m * norm2 y ≤ 4 * M * a →
      WNorm s y ^ 2 ≤ C₂ * (1 + a + norm2 y) ^ 2 *
        Real.exp (2 * B * a - 2 * m * norm2 y)
  /-- Remainder total-variation norm `‖D_T(s, y; s', y')‖_TV` for `T ≥ 0`. -/
  DT_TV : ℝ → ℝ → Vec2 → ℝ → Vec2 → ℝ
  hDT_nonneg : ∀ T s y s' y', 0 ≤ DT_TV T s y s' y'
  /-- Large-diameter bound from Lemma 3.1 + `‖W‖` bound (for `T ≥ 0`). -/
  hDT_diam_bound :
    ∀ ρ : ℝ, 0 < ρ → ρ < m → ∃ C_ρ : ℝ, 0 < C_ρ ∧
      ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
        DT_TV T s y s' y' ≤
          C_ρ * Real.exp (-(2 * m - ρ) * max (T + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) +
          C_ρ * WNorm s y * WNorm s' y' * Real.exp (-2 * m * T)
  /-- Disjoint-slab high-energy bound from Proposition 2.1(a) and cutoff `B > 2m`. -/
  hDT_high_energy_bound :
    ∃ C_B : ℝ, 0 < C_B ∧
      ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
        DT_TV T s y s' y' ≤ C_B * Real.exp (-B * (T - (|s| + |s'|) / 2))
  /-- Passing from exponential decay of `‖W(s, y)‖` and `‖D_T‖_TV` to absolute convergence of
  the Laplace/Fourier transforms (Eq. (5.1)) on a neighborhood of radius `r > 0`. -/
  hlaplace_fourier_from_decay :
    (∃ C_W c_W : ℝ, 0 < C_W ∧ 0 < c_W ∧
      ∀ s : ℝ, ∀ y : Vec2, WNorm s y ≤ C_W * Real.exp (-c_W * (|s| + norm2 y))) →
    (∃ C_D ε : ℝ, 0 < C_D ∧ 0 < ε ∧
      ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
        DT_TV T s y s' y' ≤
          C_D * Real.exp (-(2 * m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y'))) →
    ∃ r C c : ℝ, 0 < r ∧ 0 < C ∧ 0 < c ∧
      RHolomorphicOn r ∧ nuHolomorphicOn r ∧
      (∀ z : ℂ, ∀ s s' : ℝ, ∀ k k' : CVec2,
        ‖z - (2 * m : ℂ)‖ < r → imNorm2 k < r → imNorm2 k' < r →
        (z.im ≠ 0 ∨ z.re < 2 * m) →
        JVal z s k s' k' = addMeas (RVal z s k s' k') (CauchyVal z s k s' k')) ∧
      (∀ z : ℂ, ∀ s s' : ℝ, ∀ k k' : CVec2,
        ‖z - (2 * m : ℂ)‖ < r / 2 → imNorm2 k < r / 2 → imNorm2 k' < r / 2 →
        RTV z s k s' k' + nuTV s k s' k' ≤ C * Real.exp (-c * (|s| + |s'|)))

/-! #### Section 6: Double-Pole Inversion, Ordered Sources, Physical Boundary, and Main Theorem -/

/-- Interface for Lemma 6.1 (inverting the four external Klein–Gordon derivatives).
Requires `s, s' > 2` (twice the unit smearing radius) and small full complex relative momenta
`cnorm2 k < r`, `cnorm2 k' < r`. Off the cut, `F` and `A` are modeled as measures in total
spatial momentum `P` tested against smooth compactly supported tests `TestP`, with smooth
multiplication by `(Ω - z)(Ω' - z)` (`mulDenom`) and its smooth reciprocal (`mulInvDenom`)
where both factors are nonzero on `testSupport φ`. On the subthreshold continuous-density
region (`z.im = 0`, `z.re < 2m`) pointwise evaluation in `P` is valid and Eq. (6.3) is deduced
via `sec6_lsz_kernel_onshell`. -/
structure LSZDoubleSystem where
  m : ℝ
  hm_pos : 0 < m
  s : ℝ
  s' : ℝ
  hs_gt : 2 < s
  hs'_gt : 2 < s'
  /-- Smooth compactly supported total-momentum tests on the local ball `ball2 r`. -/
  TestP : Type
  testSupport : TestP → Set Vec2
  /-- Multiplication of a smooth test `φ(P)` by the smooth denominator factor
  `(ω₁(P, k) + ω₂(P, k) - z)(ω₁(P, k') + ω₂(P, k') - z)` and by its smooth reciprocal where
  both factors are nonzero on `testSupport φ`. -/
  mulDenom : ℂ → CVec2 → CVec2 → TestP → TestP
  mulInvDenom : ℂ → CVec2 → CVec2 → TestP → TestP
  hmulInvDenom_support : ∀ (z : ℂ) (k k' : CVec2) (φ : TestP),
    testSupport (mulInvDenom z k k' φ) ⊆ testSupport φ
  /-- Measure-tested transforms `⟨F(z, ·; k, k'), φ⟩` and `⟨A(z, ·; k, k'), φ⟩`. -/
  FTest : ℂ → TestP → CVec2 → CVec2 → ℂ
  ATest : ℂ → TestP → CVec2 → CVec2 → ℂ
  /-- Pointwise subthreshold continuous density `A(z, P; k, k')` (justified for real `z < 2m`
  where the Euclidean integral converges absolutely). -/
  ADensity : ℂ → Vec2 → CVec2 → CVec2 → ℂ
  /-- Pair energies `ω₁, ω₂` and `Ω = ω₁ + ω₂`, `δ = (ω₁ - ω₂)/2`. -/
  omega1 : Vec2 → CVec2 → ℂ
  omega2 : Vec2 → CVec2 → ℂ
  /-- Weighted `J`-integral `∫_{ℝ²} exp(δ u + δ' v) J(z, P; u, k; v, k') du dv`. -/
  weightedJInt : ℂ → Vec2 → CVec2 → CVec2 → ℂ
  /-- Decomposition predicate: `A` is a holomorphic term plus a Cauchy integral (measure-valued
  in `P`), both holomorphic in `k, k'` on a fixed complex neighborhood of radius `r`. -/
  A_is_holo_plus_cauchy : ℝ → Prop
  /-- Local nonzero energies, smooth denominator-reciprocal cancellation on `testSupport φ`,
  cleared distributional convolution identity off the cut on the small neighborhood `r > 0`
  (requiring both factors nonzero on `testSupport φ`), and subthreshold on-shell factorization. -/
  hconvolution_factor :
    ∃ r : ℝ, 0 < r ∧ A_is_holo_plus_cauchy r ∧
      (∀ P : Vec2, ∀ k : CVec2, norm2 P < r → cnorm2 k < r →
        omega1 P k ≠ 0 ∧ omega2 P k ≠ 0) ∧
      (∀ z : ℂ, ∀ φ : TestP, ∀ k k' : CVec2,
        ‖z - (2 * m : ℂ)‖ < r → testSupport φ ⊆ ball2 r → cnorm2 k < r → cnorm2 k' < r →
        (∀ P ∈ testSupport φ,
          z ≠ omega1 P k + omega2 P k ∧ z ≠ omega1 P k' + omega2 P k') →
        mulDenom z k k' (mulInvDenom z k k' φ) = φ) ∧
      (∀ z : ℂ, ∀ φ : TestP, ∀ k k' : CVec2,
        ‖z - (2 * m : ℂ)‖ < r → testSupport φ ⊆ ball2 r → cnorm2 k < r → cnorm2 k' < r →
        (z.im ≠ 0 ∨ z.re < 2 * m) →
        (∀ P ∈ testSupport φ,
          z ≠ omega1 P k + omega2 P k ∧ z ≠ omega1 P k' + omega2 P k') →
        FTest z (mulDenom z k k' φ) k k' = ATest z φ k k') ∧
      (∀ z : ℂ, ∀ P : Vec2, ∀ k k' : CVec2,
        ‖z - (2 * m : ℂ)‖ < r → norm2 P < r → cnorm2 k < r → cnorm2 k' < r →
        z.im = 0 → z.re < 2 * m →
        let ω₁ := omega1 P k
        let ω₂ := omega2 P k
        let ω₁' := omega1 P k'
        let ω₂' := omega2 P k'
        z = ω₁ + ω₂ → z = ω₁' + ω₂' →
        ADensity z P k k' =
          lszKernelL z ω₁ ω₂ s * lszKernelL z ω₁' ω₂' s' * weightedJInt z P k k')

/-- Interface for Lemma 6.2 (ordered Euclidean pairs as Haag–Ruelle scattering sources).
Uses a genuine normed state space (`NormedAddCommGroup State`) and `s > 2`, `cDepth > s / 2 + 1`. -/
structure LSZSourceSystem where
  m : ℝ
  hm_pos : 0 < m
  cDepth : ℝ
  s : ℝ
  hs_gt : 2 < s
  hc_large : s / 2 + 1 < cDepth
  /-- Normed Hilbert state space and smooth compactly supported two-particle momentum profiles
  with disjoint velocities. -/
  State : Type
  instNormed : NormedAddCommGroup State
  Profile : Type
  Cutoff : Type
  /-- Supported sufficiently close to `2m` predicate on the smooth energy cutoff `η`. -/
  nearThresholdCutoff : Cutoff → Prop
  /-- Time-evolved ordered Euclidean pair `e^{iτH} η(H) Y_s(e^{-iτΩ} f)`. -/
  evolvedOrderedPair : Cutoff → ℝ → Profile → State
  /-- Retained Haag–Ruelle two-particle approximant after removing the smeared commutator
  and setting `e₁ = ω₁`, `e₂ = ω₂` on the light shell. -/
  retainedCookState : Cutoff → ℝ → Profile → State
  /-- Asymptotic scattering states `W_+ I(η(Ω) e^{-cΩ - δs} f)` and
  `W_- I(η(Ω) e^{-cΩ - δs} f)`. -/
  outgoingLimit : Cutoff → Profile → State
  incomingLimit : Cutoff → Profile → State
  /-- Rapidly decaying commutator and shell-substitution error (`O_N((1 + |τ|)^{-N})`) from
  Section 6.2. -/
  hcommutator_tendsto :
    ∀ η : Cutoff, nearThresholdCutoff η → ∀ f : Profile,
      Tendsto (fun τ : ℝ =>
          @Norm.norm State instNormed.toNorm (evolvedOrderedPair η τ f - retainedCookState η τ f))
        atTop (nhds 0) ∧
      Tendsto (fun τ : ℝ =>
          @Norm.norm State instNormed.toNorm (evolvedOrderedPair η τ f - retainedCookState η τ f))
        atBot (nhds 0)
  /-- Cook-method Haag–Ruelle convergence (Goel211 Sec. 5.4 & Prop. 5.4) of the retained
  two-particle approximant to `W_± I(η(Ω) e^{-cΩ - δs} f)`. -/
  hcook_tendsto :
    ∀ η : Cutoff, nearThresholdCutoff η → ∀ f : Profile,
      Tendsto (fun τ : ℝ =>
          @Norm.norm State instNormed.toNorm (retainedCookState η τ f - outgoingLimit η f))
        atTop (nhds 0) ∧
      Tendsto (fun τ : ℝ =>
          @Norm.norm State instNormed.toNorm (retainedCookState η τ f - incomingLimit η f))
        atBot (nhds 0)

/-- Normed group instance on `S.State` for `LSZSourceSystem`. -/
instance (S : LSZSourceSystem) : NormedAddCommGroup S.State := S.instNormed

/-- Physical patch condition of Section 6.3: `I₀` is a nonempty open subinterval inside the
near-threshold band `(2m, 2m + ε₀)`, `rP₀ > 0`, and `E² - |P|² > 4m²` throughout `I₀ × ball2 rP₀`. -/
def IsPhysicalPatch (m eps0 : ℝ) (I₀ : Set ℝ) (rP₀ : ℝ) : Prop :=
  IsOpen I₀ ∧ I₀.Nonempty ∧ I₀ ⊆ Set.Ioo (2 * m) (2 * m + eps0) ∧
    0 < rP₀ ∧ ∀ E ∈ I₀, ∀ P ∈ ball2 rP₀, 4 * m ^ 2 < E ^ 2 - normSq2 P

/-- Full scattering interface connecting Sections 4, 5, and 6 for Proposition 6.3,
Corollary 6.4, and Theorem 1.1. Preserves all exact wave-packet quantifiers, incoming Fourier
sign (`+i k · y`), outgoing conjugation (`-i k' · y'`), and antipodal-exchange symmetry without
assuming nonvanishing scattering, unequal maps, or Proposition 6.3 directly. -/
structure ScatteringSystem where
  m : ℝ
  hm_pos : 0 < m
  /-- Embedded Section 4 four-current system providing the strict subthreshold bound (Prop. 4.2). -/
  fourCurrent : FourCurrentSystem
  hm_eq : fourCurrent.m = m
  /-- Abstract two-particle wave packets over `K` (the mass-`m` projection of the one-spin space)
  and the incoming/outgoing Haag–Ruelle isometries `W_-, W_+`. -/
  Packet : Type
  PhysState : Type
  W_in : Packet → PhysState
  W_out : Packet → PhysState
  /-- Physical inner product `⟨W_+ g, W_- f⟩` and free two-particle inner product `⟨g, f⟩`,
  explicitly conjugate-linear in the outgoing first argument `g` and linear in the incoming
  second argument `f`. -/
  smulPacket : ℂ → Packet → Packet
  smulState : ℂ → PhysState → PhysState
  physInner : PhysState → PhysState → ℂ
  freeInner : Packet → Packet → ℂ
  hW_in_smul : ∀ (c : ℂ) (f : Packet), W_in (smulPacket c f) = smulState c (W_in f)
  hW_out_smul : ∀ (c : ℂ) (g : Packet), W_out (smulPacket c g) = smulState c (W_out g)
  hphysInner_conj_left : ∀ (c : ℂ) (x y : PhysState),
    physInner (smulState c x) y = starRingEnd ℂ c * physInner x y
  hphysInner_linear_right : ∀ (c : ℂ) (x y : PhysState),
    physInner x (smulState c y) = c * physInner x y
  hfreeInner_conj_left : ∀ (c : ℂ) (g f : Packet),
    freeInner (smulPacket c g) f = starRingEnd ℂ c * freeInner g f
  hfreeInner_linear_right : ∀ (c : ℂ) (g f : Packet),
    freeInner g (smulPacket c f) = c * freeInner g f
  /-- `W_-` and `W_+` are isometries on two-particle packets (Goel211 Proposition 5.4). -/
  hW_in_isometry : ∀ g f : Packet, physInner (W_in g) (W_in f) = freeInner g f
  hW_out_isometry : ∀ g f : Packet, physInner (W_out g) (W_out f) = freeInner g f
  /-- Support sets of a two-particle wave packet in total energy `E`, total spatial momentum `P`,
  and ordered rest-frame relative-momentum direction `n ∈ S¹` (before symmetrization). -/
  energySupport : Packet → Set ℝ
  momSupport : Packet → Set Vec2
  arcSupport : Packet → Set UnitCircle
  /-- Direct and exchanged one-particle contractions whose sum equals the symmetric free
  two-particle inner product `⟨g, f⟩` (Section 6.2). -/
  directOverlap : Packet → Packet → ℂ
  exchangedOverlap : Packet → Packet → ℂ
  hfreeInner_eq_sum : ∀ g f : Packet, freeInner g f = directOverlap g f + exchangedOverlap g f
  hdirect_zero_of_disjoint :
    ∀ g f : Packet, Disjoint (arcSupport f) (arcSupport g) → directOverlap g f = 0
  hexchanged_zero_of_disjoint :
    ∀ g f : Packet, Disjoint (arcSupport f) (antipodal '' arcSupport g) → exchangedOverlap g f = 0
  /-- Near-threshold disk radius `ε₀ > 0` from Proposition 5.1 and Lemma 6.1. -/
  eps0 : ℝ
  heps0_pos : 0 < eps0
  heps0_lt : eps0 < 2 * m
  /-- Common spectral-jump limit functional Eq. (6.5) as `τ → +∞`, the nonzero upper-pole
  prefactor `2πi / (2π)⁶`, and the upper-boundary distributional pairing against
  `A(E + i0, P; K(E, P, n), K(E, P, n'))` on a physical patch `(I₀, rP₀)`. -/
  jumpLimit : Set ℝ → ℝ → Packet → Packet → ℂ
  polePrefactor : ℂ
  hpolePrefactor_ne : polePrefactor ≠ 0
  upperBoundaryPairing : Set ℝ → ℝ → Packet → Packet → ℂ
  /-- Vanishing of the upper boundary distribution `A(E + i0, P; K(E, P, n), K(E, P, n'))` on
  a physical patch `I₀ × ball2 rP₀` at directions `(n, n')`. -/
  upperBoundaryZeroAt : Set ℝ → ℝ → UnitCircle → UnitCircle → Prop
  /-- Evaluation 1 of Eq. (6.5) (spectral measure + Lemma 6.2): on a physical patch `(I₀, rP₀)`
  with packets supported in `I₀ × ball2 rP₀`, the `τ → +∞` limit equals the connected scattering
  amplitude `⟨W_+ g, W_- f⟩ - ⟨g, f⟩` (after absorbing the nonvanishing smooth weights
  `η(Ω) e^{-cΩ - δs}`). -/
  hjump_eq_connected :
    ∀ (I₀ : Set ℝ) (rP₀ : ℝ), IsPhysicalPatch m eps0 I₀ rP₀ →
      ∀ f g : Packet,
        energySupport f ⊆ I₀ → energySupport g ⊆ I₀ →
        momSupport f ⊆ ball2 rP₀ → momSupport g ⊆ ball2 rP₀ →
        jumpLimit I₀ rP₀ g f = physInner (W_out g) (W_in f) - freeInner g f
  /-- Evaluation 2 of Eq. (6.5) (change of variables to `(u, v, n, n')` + half-line pole limits
  `2πi a(0)` for `r - i0` and `0` for `r + i0`): on a physical patch `(I₀, rP₀)`, the same limit
  equals `polePrefactor * upperBoundaryPairing I₀ rP₀ g f`. -/
  hjump_eq_pole_pairing :
    ∀ (I₀ : Set ℝ) (rP₀ : ℝ), IsPhysicalPatch m eps0 I₀ rP₀ →
      ∀ f g : Packet,
        energySupport f ⊆ I₀ → energySupport g ⊆ I₀ →
        momSupport f ⊆ ball2 rP₀ → momSupport g ⊆ ball2 rP₀ →
        jumpLimit I₀ rP₀ g f = polePrefactor * upperBoundaryPairing I₀ rP₀ g f
  /-- Density of restricted packet products and smooth angular dependence (end of Section 6.3):
  if the upper-boundary pairing vanishes for all packets supported in `I₀ × ball2 rP₀ × U`
  (incoming) and `I₀ × ball2 rP₀ × V` (outgoing), then the upper boundary vanishes at every
  direction pair `(n, n') ∈ U × V` (including equal directions when `U ∩ V` is nonempty). -/
  htest_separation :
    ∀ (I₀ : Set ℝ) (rP₀ : ℝ) (U V : Set UnitCircle),
      IsPhysicalPatch m eps0 I₀ rP₀ → IsOpen U → IsOpen V →
      (∀ f g : Packet,
        energySupport f ⊆ I₀ → energySupport g ⊆ I₀ →
        momSupport f ⊆ ball2 rP₀ → momSupport g ⊆ ball2 rP₀ →
        arcSupport f ⊆ U → arcSupport g ⊆ V →
        upperBoundaryPairing I₀ rP₀ g f = 0) →
      ∀ n ∈ U, ∀ n' ∈ V, upperBoundaryZeroAt I₀ rP₀ n n'
  /-- Real analyticity in the two rest-frame angles on the connected angular torus `S¹ × S¹`
  (Corollary 6.4): vanishing of the upper boundary on nonempty open arcs `U × V` forces
  vanishing at all pairs `(n, n') ∈ S¹ × S¹`. -/
  hangular_analyticity :
    ∀ (I₀ : Set ℝ) (rP₀ : ℝ) (U V : Set UnitCircle),
      IsPhysicalPatch m eps0 I₀ rP₀ →
      IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      (∀ n ∈ U, ∀ n' ∈ V, upperBoundaryZeroAt I₀ rP₀ n n') →
      ∀ n n' : UnitCircle, upperBoundaryZeroAt I₀ rP₀ n n'
  /-- Section 6.4 boundary-to-subthreshold analytic continuation (`∂̄ = 0` / Weyl's lemma /
  identity theorem) plus evaluation at `P = 0` (where `δ = δ' = 0` and
  `K(z, 0, e) = i √(m² - z²/4) e`) and the on-shell formula Eq. (6.3) with nonzero prefactor
  `1 / (16 (z/2)⁴)`: vanishing of the upper boundary at forward direction `n = n' = e` forces
  `∫_{ℝ²} J(z, 0; u, iκe; v, iκe) du dv = 0` at some subthreshold `z ∈ (0, 2m)`. -/
  hsubthreshold_continuation :
    ∀ (I₀ : Set ℝ) (rP₀ : ℝ) (e : UnitCircle),
      IsPhysicalPatch m eps0 I₀ rP₀ →
      upperBoundaryZeroAt I₀ rP₀ e e →
      ∃ z : ℝ, 0 < z ∧ z < 2 * m ∧ fourCurrent.intJ z e.1 = 0

/-- Connected two-to-two scattering amplitude `⟨W_+ g, W_- f⟩ - ⟨g, f⟩` of Theorem 1.1. -/
def ScatteringSystem.connectedAmp (S : ScatteringSystem) (g f : S.Packet) : ℂ :=
  S.physInner (S.W_out g) (S.W_in f) - S.freeInner g f

end IsingNontrivialScattering
