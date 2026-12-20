-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Order.Filter.AtTopBot.Basic
import IsingNontrivialScattering.Proofs.Sec2OddSpectrum
import IsingNontrivialScattering.Proofs.Sec3SourceDecay
import IsingNontrivialScattering.Proofs.Sec4FourCurrent
import IsingNontrivialScattering.Proofs.Sec5FixedDisk
import IsingNontrivialScattering.Proofs.Sec6Scattering
import IsingNontrivialScattering.Proofs.NonVacuity

@[expose] public section

namespace IsingNontrivialScattering

open scoped BigOperators
open Filter Topology

/-! ### Section 1: Main Scattering Theorem (Theorem 1.1) -/

/-- Theorem 1.1: Nontrivial two-to-two scattering of the lightest spin particles.
Retains the exact wave-packet quantifiers (one near-threshold band `(2m, 2m + ε₀)`, then any
nonempty open subinterval `I`, any positive total-momentum radius `rP`, and any two nonempty
open center-of-mass angular arcs `U, V` modulo exchange), proves actual deflection with zero
free overlap for arcs disjoint modulo exchange, and proves `W_+ ≠ W_-`. -/
theorem thm_main_scattering (S : ScatteringSystem) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (I : Set ℝ), IsOpen I → I.Nonempty → I ⊆ Set.Ioo (2 * S.m) (2 * S.m + ε₀) →
      ∀ (rP : ℝ), 0 < rP →
      ∀ (U V : Set UnitCircle), IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ f g : S.Packet,
          S.energySupport f ⊆ I ∧ S.energySupport g ⊆ I ∧
          S.momSupport f ⊆ ball2 rP ∧ S.momSupport g ⊆ ball2 rP ∧
          S.arcSupport f ⊆ antipodalClosure U ∧ S.arcSupport g ⊆ antipodalClosure V ∧
          S.connectedAmp g f ≠ 0 ∧
          (DisjointModAntipodal U V →
            S.freeInner g f = 0 ∧ S.physInner (S.W_out g) (S.W_in f) ≠ 0)) ∧
    S.W_out ≠ S.W_in :=
  Proofs.thm_main_scattering S

/-! ### Section 2: Odd Spectrum Below `3m` and Continuum Thresholds (Proposition 2.1) -/

/-- Proposition 2.1(a): The even subspace orthogonal to the vacuum has invariant mass at
least `2m`. -/
theorem prop_oddspectrum_even_gap (S : OddSpectrumSystem) :
    ∀ μ ∈ S.evenSpec, 2 * S.m ≤ μ :=
  Proofs.prop_oddspectrum_even_gap S

/-- Proposition 2.1(b): For each `b < 3m`, the odd sector up to invariant mass `b` consists
of finitely many isolated mass shells of finite multiplicity, with isolation understood within
that sector (covering `b < m` via the empty intersection from the odd lower gap `m`). -/
theorem prop_oddspectrum_odd_discrete (S : OddSpectrumSystem)
    (b : ℝ) (hb : b < 3 * S.m) :
    FiniteIsolatedShells S.oddSpec S.oddMult b :=
  Proofs.prop_oddspectrum_odd_discrete S b hb

/-- Section 2.3 (continuum thresholds): Both continuum thresholds `[2m, ∞)` (even sector)
and `[3m, ∞)` (odd sector) are attained by two and three copies of the lightest odd spin
particle respectively, with absolutely continuous momentum pushforward measures charging every
open subinterval above threshold. -/
theorem sec2_continuum_thresholds (S : OddSpectrumSystem) :
    (∀ M : ℝ, 2 * S.m ≤ M → M ∈ S.evenSpec) ∧
    (∀ M : ℝ, 3 * S.m ≤ M → M ∈ S.oddSpec) ∧
    S.evenPushforwardAC ∧
    S.oddPushforwardAC ∧
    (∀ a b : ℝ, 2 * S.m ≤ a → a < b → 0 < S.evenPushforwardMass (Set.Ioo a b)) ∧
    (∀ a b : ℝ, 3 * S.m ≤ a → a < b → 0 < S.oddPushforwardMass (Set.Ioo a b)) :=
  Proofs.sec2_continuum_thresholds S

/-! ### Section 3: Amputated Euclidean Source and Four-Point Decay (Lemma 3.1) -/

/-- Lemma 3.1: Four-point decay of `U_j` and any fixed number of derivatives in the centers:
`|∂^k U_j(x₁, x₂, x₃, x₄)| ≤ C (1 + d)² exp(-M(g₁ + g₃) - 2m g₂)` on every oriented unit axis,
and in particular `C (1 + d)² exp(-2m d)` by projecting onto a diameter. -/
theorem lem_productgap (S : SourceDecaySystem) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (x : Fin 4 → Vec3) (e : Vec3), normSq3 e = 1 →
        let g := projGaps e x
        S.UjDerivAbs k x ≤ C * (1 + fourDiam x) ^ 2 *
          Real.exp (-S.M * (g.1 + g.2.2) - 2 * S.m * g.2.1)) ∧
      (∀ x : Fin 4 → Vec3,
        S.UjDerivAbs k x ≤ C * (1 + fourDiam x) ^ 2 * Real.exp (-2 * S.m * fourDiam x)) :=
  Proofs.lem_productgap S k

/-! ### Section 4: Integrated Four-Current Bound and Strict Sign (Lemma 4.1, Proposition 4.2) -/

/-- Lemma 4.1: For `q₁ = -q₃`, `q₂ = -q₄`, and `max_i |q_i| < m`,
`0 < (∏_i L(q_i)) / B(q) ≤ L_q D < ∞` (with absolute convergence `LqD_abs_convergent q`). -/
theorem lem_fourrows (S : FourCurrentSystem)
    (q : Fin 4 → Vec3)
    (hq13 : q 0 = neg3 (q 2)) (hq24 : q 1 = neg3 (q 3))
    (hq_lt : ∀ i : Fin 4, norm3 (q i) < S.m) :
    0 < (∏ i : Fin 4, S.L (q i)) / BScript S.pairings S.B q ∧
    (∏ i : Fin 4, S.L (q i)) / BScript S.pairings S.B q ≤ S.LqD q ∧
    S.LqD_abs_convergent q :=
  Proofs.lem_fourrows S q hq13 hq24 hq_lt

/-- Proposition 4.2: Strict negative upper bound on the amputated four-point transform at
subthreshold forward momenta (`0 < z < 2m`, unit vector `e`, `κ = √(m² - z²/4)`):
`∫_{ℝ²} J(z, 0; s, iκe; s', iκe) ds ds' = L_q U_j ≤ -2 Z⁴ / B(q) < 0`. -/
theorem prop_strict (S : FourCurrentSystem)
    (z : ℝ) (e : Vec2) (hz0 : 0 < z) (hz2m : z < 2 * S.m) (he : onUnitCircle e) :
    let q := subthresholdMomenta S.m z e
    S.intJ z e = S.LqUj q ∧
    S.LqUj q ≤ -(2 * S.Z ^ 4) / BScript S.pairings S.B q ∧
    -(2 * S.Z ^ 4) / BScript S.pairings S.B q < 0 :=
  Proofs.prop_strict S z e hz0 hz2m he

/-! ### Section 5: Fixed Neighborhood in Relative Momenta (Proposition 5.1) -/

/-- Proposition 5.1: Holomorphic plus Cauchy-integral continuation of `J(z, dP; s, k; s', k')`
on a fixed neighborhood `|z - 2m| < r`, `|Im k|, |Im k'| < r` with uniform exponential
total-variation decay `‖R‖_TV + ‖ν‖_TV ≤ C exp(-c(|s| + |s'|))`. -/
theorem prop_fixedisk (S : FixedDiskSystem) :
    ∃ r C c : ℝ, 0 < r ∧ 0 < C ∧ 0 < c ∧
      S.RHolomorphicOn r ∧ S.nuHolomorphicOn r ∧
      (∀ z : ℂ, ∀ s s' : ℝ, ∀ k k' : CVec2,
        ‖z - (2 * S.m : ℂ)‖ < r → imNorm2 k < r → imNorm2 k' < r →
        (z.im ≠ 0 ∨ z.re < 2 * S.m) →
        S.JVal z s k s' k' = S.addMeas (S.RVal z s k s' k') (S.CauchyVal z s k s' k')) ∧
      (∀ z : ℂ, ∀ s s' : ℝ, ∀ k k' : CVec2,
        ‖z - (2 * S.m : ℂ)‖ < r / 2 → imNorm2 k < r / 2 → imNorm2 k' < r / 2 →
        S.RTV z s k s' k' + S.nuTV s k s' k' ≤ C * Real.exp (-c * (|s| + |s'|))) :=
  Proofs.prop_fixedisk S

/-! ### Section 6: Pole Inversion, Ordered Sources, Physical Boundary, and Angular Deflection -/

/-- Lemma 6.1: Double-pole continuation `F = A / ((Ω - z)(Ω' - z))` as a measure in total
momentum `P` (tested against smooth `φ` with smooth reciprocal denominator `mulInvDenom`)
off the cut on a small neighborhood (`‖z - 2m‖ < r`, `testSupport φ ⊆ ball2 r`,
`cnorm2 k < r`, `cnorm2 k' < r`) where both denominators are nonzero on `testSupport φ`,
with `A` a holomorphic term plus a Cauchy integral, and the exact pointwise on-shell identity
Eq. (6.3) initially below threshold evaluated via `L_Ω(r) = exp(-δ r) / (4 ω₁ ω₂)`. -/
theorem lem_lszdouble (S : LSZDoubleSystem) :
    ∃ r : ℝ, 0 < r ∧ S.A_is_holo_plus_cauchy r ∧
      (∀ z : ℂ, ∀ φ : S.TestP, ∀ k k' : CVec2,
        ‖z - (2 * S.m : ℂ)‖ < r → S.testSupport φ ⊆ ball2 r →
        cnorm2 k < r → cnorm2 k' < r →
        (z.im ≠ 0 ∨ z.re < 2 * S.m) →
        (∀ P ∈ S.testSupport φ,
          z ≠ S.omega1 P k + S.omega2 P k ∧ z ≠ S.omega1 P k' + S.omega2 P k') →
        S.FTest z φ k k' = S.ATest z (S.mulInvDenom z k k' φ) k k') ∧
      (∀ z : ℂ, ∀ P : Vec2, ∀ k k' : CVec2,
        ‖z - (2 * S.m : ℂ)‖ < r → norm2 P < r → cnorm2 k < r → cnorm2 k' < r →
        z.im = 0 → z.re < 2 * S.m →
        let ω₁ := S.omega1 P k
        let ω₂ := S.omega2 P k
        let ω₁' := S.omega1 P k'
        let ω₂' := S.omega2 P k'
        let δ := (ω₁ - ω₂) / 2
        let δ' := (ω₁' - ω₂') / 2
        z = ω₁ + ω₂ → z = ω₁' + ω₂' →
        S.ADensity z P k k' =
          (Complex.exp (-δ * (S.s : ℂ) - δ' * (S.s' : ℂ)) /
            (16 * ω₁ * ω₂ * ω₁' * ω₂')) * S.weightedJInt z P k k') :=
  Proofs.lem_lszdouble S

/-- Lemma 6.2: Ordered Euclidean pairs converge in norm as `τ → ±∞` to the Haag–Ruelle
scattering states `W_± I(η(Ω) e^{-cΩ - δs} f)`. -/
theorem lem_lszsource (S : LSZSourceSystem)
    (η : S.Cutoff) (hη : S.nearThresholdCutoff η) (f : S.Profile) :
    Tendsto (fun τ : ℝ => ‖S.evolvedOrderedPair η τ f - S.outgoingLimit η f‖)
      atTop (nhds 0) ∧
    Tendsto (fun τ : ℝ => ‖S.evolvedOrderedPair η τ f - S.incomingLimit η f‖)
      atBot (nhds 0) :=
  Proofs.lem_lszsource S η hη f

/-- Proposition 6.3: If connected two-to-two scattering of the spin-created lightest particle
vanishes, then on every physical patch `I₀ × ball2 rP₀` (`E² - |P|² > 4m²`) the upper boundary
of `A(z, P; K(z, P, n), K(z, P, n'))` vanishes for every pair of rest-frame directions
`n, n' ∈ S¹` (including equal directions). -/
theorem prop_lszphysical (S : ScatteringSystem)
    (I₀ : Set ℝ) (rP₀ : ℝ)
    (hpatch : IsPhysicalPatch S.m S.eps0 I₀ rP₀)
    (hvanish : ∀ f g : S.Packet, S.connectedAmp g f = 0) :
    ∀ n n' : UnitCircle, S.upperBoundaryZeroAt I₀ rP₀ n n' :=
  Proofs.prop_lszphysical S I₀ rP₀ hpatch hvanish

/-- Corollary 6.4: In every open energy interval sufficiently close to `2m` from above,
every ball about `P = 0`, and every pair of nonempty open rest-frame angular arcs `U, V`,
there exist two-particle packets with nonzero connected scattering and those energy, momentum,
and direction restrictions; in particular disjoint arcs modulo the antipodal map yield zero
free inner product and nonzero deflection. -/
theorem cor_lszangles (S : ScatteringSystem)
    (I : Set ℝ) (rP : ℝ) (U V : Set UnitCircle)
    (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (hI_sub : I ⊆ Set.Ioo (2 * S.m) (2 * S.m + S.eps0))
    (hrP : 0 < rP)
    (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hV_open : IsOpen V) (hV_ne : V.Nonempty) :
    ∃ f g : S.Packet,
      S.energySupport f ⊆ I ∧ S.energySupport g ⊆ I ∧
      S.momSupport f ⊆ ball2 rP ∧ S.momSupport g ⊆ ball2 rP ∧
      S.arcSupport f ⊆ U ∧ S.arcSupport g ⊆ V ∧
      S.connectedAmp g f ≠ 0 ∧
      (DisjointModAntipodal U V →
        S.freeInner g f = 0 ∧ S.physInner (S.W_out g) (S.W_in f) ≠ 0) :=
  Proofs.cor_lszangles S I rP U V hI_open hI_ne hI_sub hrP hU_open hU_ne hV_open hV_ne

/-! ### Unconditional Supporting Mathematical Cores (Sections 2–6) -/

/-- Section 2.2 (twisted-cycle trace doubling): Exact Perron-ratio elimination and quartic
trace comparison `|R₂ - R₁⁴| ≤ 16 (exp(η) - 1)` for positive bounded traces `0 < R₁, R₂ ≤ 2`
(allowing twisted traces `R¹` below `1`) satisfying `|log R₂ - 4 log R₁| ≤ η`. -/
theorem sec2_twisted_trace_doubling :
    (∀ (R2 R1 η : ℝ), 0 < R1 → R1 ≤ 2 → 0 < R2 → R2 ≤ 2 → 0 ≤ η →
      |Real.log R2 - 4 * Real.log R1| ≤ η →
      |R2 - R1 ^ 4| ≤ 16 * (Real.exp η - 1)) ∧
    (∀ (D B : ℝ → ℝ) (w t : ℝ) (c : ℝ), 0 < w →
      (∀ s, D s + s * c = B s) →
      D t = B t + (t / w) * (D w - B w)) :=
  Proofs.sec2_twisted_trace_doubling

/-- Section 2.3 (odd-quadruple `3γ` energy threshold): In an ordered quadruple of states with
odd total parity, where odd states have energy `≥ γ` and nonvacuum even states have energy
`≥ 2γ`, any quadruple with at least two nonvacuum entries has total energy `≥ 3γ`. -/
theorem sec2_odd_quadruple_threshold
    (γ : ℝ) (hγ : 0 < γ)
    (p₁ p₂ p₃ p₄ : SpinParity) (e₁ e₂ e₃ e₄ : ℝ)
    (hodd : quadParity p₁ p₂ p₃ p₄ = .odd)
    (h1 : (p₁ = .even ∧ e₁ = 0) ∨ (p₁ = .even ∧ 2 * γ ≤ e₁) ∨ (p₁ = .odd ∧ γ ≤ e₁))
    (h2 : (p₂ = .even ∧ e₂ = 0) ∨ (p₂ = .even ∧ 2 * γ ≤ e₂) ∨ (p₂ = .odd ∧ γ ≤ e₂))
    (h3 : (p₃ = .even ∧ e₃ = 0) ∨ (p₃ = .even ∧ 2 * γ ≤ e₃) ∨ (p₃ = .odd ∧ γ ≤ e₃))
    (h4 : (p₄ = .even ∧ e₄ = 0) ∨ (p₄ = .even ∧ 2 * γ ≤ e₄) ∨ (p₄ = .odd ∧ γ ≤ e₄))
    (htwo : 2 ≤ (if e₁ > 0 then 1 else 0) + (if e₂ > 0 then 1 else 0) +
                (if e₃ > 0 then 1 else 0) + (if e₄ > 0 then 1 else 0)) :
    3 * γ ≤ e₁ + e₂ + e₃ + e₄ :=
  Proofs.sec2_odd_quadruple_threshold γ hγ p₁ p₂ p₃ p₄ e₁ e₂ e₃ e₄ hodd h1 h2 h3 h4 htwo

/-- Section 2.3 (dyadic odd-state count iteration & sampling contradiction):
(1) Dyadic recursion `M(k + 1, z) ≤ 4(1 + err k) M(k, z + shift k)` with summable shifts and
errors yields `M(n, y) ≤ 4^n exp(E_tot) M(0, y₁)`;
(2) Linear-in-`n` quadratic lower bounds `c n (2^j)^2 ≤ C_y (2^j)^2` for all large `j` cannot
hold for every `n ≥ 1`. -/
theorem sec2_dyadic_count_and_sampling :
    (∀ (M : ℕ → ℝ → ℝ) (shift err : ℕ → ℝ) (y y₁ S_tot E_tot : ℝ),
      (∀ k z, 0 ≤ M k z) →
      (∀ k z₁ z₂, z₁ ≤ z₂ → M k z₁ ≤ M k z₂) →
      (∀ k, 0 ≤ shift k) →
      (∀ k, 0 ≤ err k) →
      S_tot ≤ y₁ - y →
      (∀ n : ℕ, ∑ k ∈ Finset.range n, shift k ≤ S_tot) →
      (∀ n : ℕ, ∑ k ∈ Finset.range n, err k ≤ E_tot) →
      (∀ k z, y ≤ z → z + shift k ≤ y₁ → M (k + 1) z ≤ 4 * (1 + err k) * M k (z + shift k)) →
      ∀ n : ℕ, M n y ≤ (4 : ℝ) ^ n * Real.exp E_tot * M 0 y₁) ∧
    (∀ (c C_y : ℝ), 0 < c →
      ¬ (∀ n : ℕ, 1 ≤ n → ∃ J : ℕ, ∀ j ≥ J,
        c * (n : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ C_y * ((2 : ℝ) ^ j) ^ 2)) :=
  Proofs.sec2_dyadic_count_and_sampling

/-- Section 2.3 (two- and three-particle Minkowski continuum kinematics):
For `m > 0`, two-particle invariant mass is always `≥ 2m` and attains every `M ≥ 2m`;
three-particle invariant mass is always `≥ 3m` and attains every `M ≥ 3m`. -/
theorem sec2_multiparticle_kinematics (m : ℝ) (hm : 0 < m) :
    (∀ p₁ p₂ : Vec2, 2 * m ≤ twoParticleInvMass m p₁ p₂) ∧
    (∀ M : ℝ, 2 * m ≤ M → ∃ p₁ p₂ : Vec2, twoParticleInvMass m p₁ p₂ = M) ∧
    (∀ p₁ p₂ p₃ : Vec2, 3 * m ≤ threeParticleInvMass m p₁ p₂ p₃) ∧
    (∀ M : ℝ, 3 * m ≤ M → ∃ p₁ p₂ p₃ : Vec2, threeParticleInvMass m p₁ p₂ p₃ = M) :=
  Proofs.sec2_multiparticle_kinematics m hm

/-- Section 3 (filter polynomial `Q(r)` properties):
`Q(-m²) = 1` (including empty `D`), `(m² - λ²) Q(-λ²) = 0` for every `λ ∈ {m} ∪ D`, and
`Q(-r² m²) → 1` as `r → 1`. -/
theorem sec3_filter_poly_properties (m : ℝ) (hm : 0 < m) (D : Finset ℝ)
    (hD : ∀ l ∈ D, m < l) :
    filterPoly m D (-(m ^ 2)) = 1 ∧
    (∀ l : ℝ, (l = m ∨ l ∈ D) → (m ^ 2 - l ^ 2) * filterPoly m D (-(l ^ 2)) = 0) ∧
    Tendsto (fun r : ℝ => filterPoly m D (-(r ^ 2 * m ^ 2))) (nhds 1) (nhds 1) :=
  Proofs.sec3_filter_poly_properties m hm D hD

/-- Section 3 (pair coordinates, diameter lower bounds, and subthreshold momentum norms):
(1) `fourDiam (pairCoords T s s' X y y') ≥ |T| + (|s| + |s'|)/2` and
    `≥ max (norm2 X) ((norm2 y + norm2 y') / 2)`;
(2) For `0 < z < 2m` and `e ∈ S¹`, `q = subthresholdMomenta m z e` satisfies
    `q 0 = -q 2`, `q 1 = -q 3`, `norm3 (q i) = m` for all `i`, and
    `norm3 (add3 (q i) (q j)) < 2 * m` for all `i ≠ j`. -/
theorem sec3_pair_coords_geometry :
    (∀ (T s s' : ℝ) (X y y' : Vec2),
      |T| + (|s| + |s'|) / 2 ≤ fourDiam (pairCoords T s s' X y y') ∧
      max (norm2 X) ((norm2 y + norm2 y') / 2) ≤ fourDiam (pairCoords T s s' X y y')) ∧
    (∀ (m z : ℝ) (e : Vec2), 0 < m → 0 < z → z < 2 * m → onUnitCircle e →
      let q := subthresholdMomenta m z e
      q 0 = neg3 (q 2) ∧ q 1 = neg3 (q 3) ∧
      (∀ i : Fin 4, norm3 (q i) = m) ∧
      (∀ i j : Fin 4, i ≠ j → norm3 (add3 (q i) (q j)) < 2 * m)) :=
  Proofs.sec3_pair_coords_geometry

/-- Section 4 (cube-cutoff volume limit for Lemma 4.1): From cube-averaged four-current
bounds `(((N - r)/N)³ P_r)² ≤ D * (B * P)` for all `r < N` with `P_r → P > 0` and `B > 0`,
taking `N → ∞` then `r → ∞` yields `P / B ≤ D`. -/
theorem sec4_volume_limit_fourrows
    (P_cut : ℕ → ℝ) (P B D : ℝ)
    (hP : 0 < P) (hB : 0 < B)
    (hP_nonneg : ∀ r, 0 ≤ P_cut r)
    (hP_lim : Tendsto P_cut atTop (nhds P))
    (hbound : ∀ r N : ℕ, r < N →
      ((((N - r : ℕ) : ℝ) / (N : ℝ)) ^ 3 * P_cut r) ^ 2 ≤ D * (B * P)) :
    P / B ≤ D :=
  Proofs.sec4_volume_limit_fourrows P_cut P B D hP hB hP_nonneg hP_lim hbound

/-- Section 4 (subthreshold Yukawa pole limit `r ↑ 1` for Proposition 4.2):
If `L(a) = Z / (m² - |a|²) + O(1)` for `|a| < m`, then for `|q| = m`,
`(m² - r² m²) L(r q) → Z` as `r ↑ 1`. -/
theorem sec4_subthreshold_pole_limit
    (m Z C_L : ℝ) (hm : 0 < m) (hCL : 0 ≤ C_L)
    (L : Vec3 → ℝ) (q : Vec3) (hq : norm3 q = m)
    (hpole : ∀ a : Vec3, norm3 a < m → |L a - Z / (m ^ 2 - normSq3 a)| ≤ C_L) :
    Tendsto (fun r : ℝ => (m ^ 2 - r ^ 2 * m ^ 2) * L (smul3 r q))
      (nhdsWithin 1 (Set.Iio 1)) (nhds Z) :=
  Proofs.sec4_subthreshold_pole_limit m Z C_L hm hCL L q hq hpole

/-- Section 5 (two-regime reflection depth optimization and remainder decay):
Given `0 < m`, `2m < B < M`, the time and space reflection-norm bounds yield `C_W, c_W > 0`
with `‖W(s, y)‖ ≤ C_W exp(-c_W(|s| + |y|))`, and combining with the diameter and high-energy
bounds yields `C_D, ε > 0` with `‖D_T‖_TV ≤ C_D exp(-(2m + ε) T - ε(|s| + |s'| + |y| + |y'|))`. -/
theorem sec5_two_regime_decay (S : FixedDiskSystem) :
    (∃ C_W c_W : ℝ, 0 < C_W ∧ 0 < c_W ∧
      ∀ s : ℝ, ∀ y : Vec2, S.WNorm s y ≤ C_W * Real.exp (-c_W * (|s| + norm2 y))) ∧
    (∃ C_D ε : ℝ, 0 < C_D ∧ 0 < ε ∧
      ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
        S.DT_TV T s y s' y' ≤
          C_D * Real.exp (-(2 * S.m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y'))) :=
  Proofs.sec5_two_regime_decay S

/-- Section 6.1 (external-pole removal kernel `L_z(r)`):
(1) For `z ≠ ω₁ + ω₂`, `lszKernelL z ω₁ ω₂ r = (ω₁ + ω₂ - z) * lszKernelK z ω₁ ω₂ r`;
(2) On the shell `z = ω₁ + ω₂`, `lszKernelL (ω₁ + ω₂) ω₁ ω₂ r = exp(-δ r) / (4 ω₁ ω₂)`
    for every `r ∈ ℝ`, where `δ = (ω₁ - ω₂) / 2`. -/
theorem sec6_lsz_kernel_onshell (z ω₁ ω₂ : ℂ) (r : ℝ) :
    (z ≠ ω₁ + ω₂ → lszKernelL z ω₁ ω₂ r = (ω₁ + ω₂ - z) * lszKernelK z ω₁ ω₂ r) ∧
    lszKernelL (ω₁ + ω₂) ω₁ ω₂ r =
      Complex.exp (-((ω₁ - ω₂) / 2) * (r : ℂ)) / (4 * ω₁ * ω₂) :=
  Proofs.sec6_lsz_kernel_onshell z ω₁ ω₂ r

/-- Section 6.3 (exact Lorentz boost kinematics `K(u, P, n)` of Eq. (6.4)):
For `m > 0`, `u > 0`, `u² - |P|² > 4m²`, and `n ∈ S¹`, putting `k = boostK m u P n` gives
`omega m (P/2 + k) + omega m (P/2 - k) = u`. At `P = 0` below threshold (`0 < z < 2m`),
`cdot2 (boostKSubthreshold m z e) (boostKSubthreshold m z e) = -(m² - z²/4)`. -/
theorem sec6_boost_kinematics :
    (∀ (m u : ℝ) (P n : Vec2), 0 < m → 0 < u → 4 * m ^ 2 < u ^ 2 - normSq2 P →
      onUnitCircle n →
      let k := boostK m u P n
      omega m (add2 (smul2 (1 / 2) P) k) + omega m (sub2 (smul2 (1 / 2) P) k) = u) ∧
    (∀ (m z : ℝ) (e : Vec2), 0 < m → 0 < z → z < 2 * m → onUnitCircle e →
      cdot2 (boostKSubthreshold m z e) (boostKSubthreshold m z e) =
        -((m ^ 2 - z ^ 2 / 4 : ℝ) : ℂ)) :=
  Proofs.sec6_boost_kinematics

/-- Section 6.4 (existence of nonempty open rest-frame arcs disjoint modulo antipodal map):
There exist nonempty open arcs `U, V ⊆ S¹` satisfying `DisjointModAntipodal U V`. -/
theorem sec6_disjoint_arcs_exist :
    ∃ U V : Set UnitCircle, IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧
      DisjointModAntipodal U V :=
  Proofs.sec6_disjoint_arcs_exist

/-- Non-vacuity of all seven paper interface structures: every explicit hypothesis structure
is inhabited by a concrete witness, confirming logical consistency. -/
theorem interfaces_nonvacuous :
    Nonempty OddSpectrumSystem ∧
    Nonempty SourceDecaySystem ∧
    Nonempty FourCurrentSystem ∧
    Nonempty FixedDiskSystem ∧
    Nonempty LSZDoubleSystem ∧
    Nonempty LSZSourceSystem ∧
    Nonempty ScatteringSystem :=
  Proofs.interfaces_nonvacuous

end IsingNontrivialScattering
