-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import IsingNontrivialScattering.Proofs.Sec2OddSpectrum
import IsingNontrivialScattering.Proofs.Sec2Switching
import IsingNontrivialScattering.Proofs.Sec2DyadicFilter
import IsingNontrivialScattering.Proofs.Sec2DyadicDerive
import IsingNontrivialScattering.Proofs.Sec2TwistedSeam
import IsingNontrivialScattering.Proofs.Sec2EvenGap
import IsingNontrivialScattering.Proofs.Sec2PushforwardAC
import IsingNontrivialScattering.Proofs.Sec3SourceDecay
import IsingNontrivialScattering.Proofs.Sec3SlabDerive
import IsingNontrivialScattering.Proofs.Sec3Margin
import IsingNontrivialScattering.Proofs.Sec3PairCoordsChange
import IsingNontrivialScattering.Proofs.Sec4FourCurrent
import IsingNontrivialScattering.Proofs.Sec4Integrals
import IsingNontrivialScattering.Proofs.Sec4AmputationAndLattice
import IsingNontrivialScattering.Proofs.Sec5FixedDisk
import IsingNontrivialScattering.Proofs.Sec5Laplace
import IsingNontrivialScattering.Proofs.Sec5PairSmallAndCT
import IsingNontrivialScattering.Proofs.Sec6Scattering
import IsingNontrivialScattering.Proofs.Sec6CookLimit
import IsingNontrivialScattering.Proofs.Sec6FinalJoin
import IsingNontrivialScattering.Proofs.Sec6KernelIntegral
import IsingNontrivialScattering.Proofs.Sec6DoubleIntegral
import IsingNontrivialScattering.Proofs.Sec6CookSource
import IsingNontrivialScattering.Proofs.Sec6JointAnalytic
import IsingNontrivialScattering.Proofs.Sec6OnShellConvergence
import IsingNontrivialScattering.Proofs.Sec6Oscillatory
import IsingNontrivialScattering.Proofs.Sec6Continuation
import IsingNontrivialScattering.Proofs.NonVacuity

@[expose] public section

namespace IsingNontrivialScattering

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 1: Main Scattering Theorem (Theorem 1.1) -/

/-- Theorem 1.1: Nontrivial two-to-two scattering of the lightest spin particles. The theorem is about every system
with the listed properties. That the scaling limit of the 3D Ising model has them is the content of two earlier papers
by the same author, of the work of Huang, of the literature on reconstruction, and of the steps named at the structures. Lean does not construct this limit here. -/
theorem thm_main_scattering
    (F : FixedDiskSystem) (E : FourCurrentLatticeLimit F.fourCurrent)
    (T : FourCurrentTestedField F.fourCurrent) (SL : SourceSlabLimit F.fourCurrent.source)
    (PS : PairSpectralLimit F SL) (SP : SpinPairFieldLimit F.fourCurrent SL) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (I : Set ℝ) (rP : ℝ) (U V : Set UnitCircle),
        IsOpen I → I.Nonempty → I ⊆ Set.Ioo (2 * F.fourCurrent.m) (2 * F.fourCurrent.m + ε₀) →
        0 < rP → IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ f g : Vec2 × Vec2 → ℂ,
          PacketIn F.fourCurrent.m I rP U f ∧
          PacketIn F.fourCurrent.m I rP V g ∧
          SP.connectedAmp g f ≠ 0 ∧
          (DisjointModAntipodal U V →
            freePair F.fourCurrent.m F.fourCurrent.Z g f = 0 ∧
            inner ℂ (SP.Wout g) (SP.Win f) ≠ 0)) ∧
    ∃ f : Vec2 × Vec2 → ℂ, IsSmoothCompactProfile f ∧ SP.Wout f ≠ SP.Win f :=
  Proofs.thm_main_scattering_final F E T SL PS SP

/-! ### Section 2: Odd Spectrum Below `3m` and Continuum Thresholds (Proposition 2.1) -/

/-- Proposition 2.1(a): Every `μ` in the even set `S.evenSpec` (interval weight `massWeight` of even vectors orthogonal to the vacuum) is at least `2m`. -/
theorem prop_oddspectrum_even_gap (S : OddSpectrumSystem) (E : EvenRowLimit S) :
    ∀ μ ∈ S.evenSpec, 2 * S.m ≤ μ :=
  Proofs.prop_oddspectrum_even_gap S E

/-- Proposition 2.1(b): For each `b < 3m`, the odd set `S.oddSpec` has only finitely many points at or below `b`, each isolated and with
finite `S.oddMult`. This is a parameter: `OddRowLimit.hmassSub_mult` asks for `k` orthonormal vectors of that mass for every finite `k` up to it. -/
theorem prop_oddspectrum_odd_discrete (S : OddSpectrumSystem) (O : OddRowLimit S)
    (b : ℝ) (hb : b < 3 * S.m) :
    FiniteIsolatedShells S.oddSpec S.oddMult b :=
  Proofs.prop_oddspectrum_odd_discrete S O b hb

/-- Section 2.3 (continuum thresholds): `S.evenSpec` contains `[2m, ∞)` and `S.oddSpec` contains `[3m, ∞)`, from the assumed properties of `W₂` and `W₃`;
and the two Gaussian pushforward measures are absolutely continuous and charge every open interval above their threshold. -/
theorem sec2_continuum_thresholds (S : OddSpectrumSystem) :
    (∀ M : ℝ, 2 * S.m ≤ M → M ∈ S.evenSpec) ∧
    (∀ M : ℝ, 3 * S.m ≤ M → M ∈ S.oddSpec) ∧
    evenPushforwardMeasure S.m ≪ volume ∧
    oddPushforwardMeasure S.m ≪ volume ∧
    (∀ a b : ℝ, 2 * S.m ≤ a → a < b → 0 < evenPushforwardMeasure S.m (Set.Ioo a b)) ∧
    (∀ a b : ℝ, 3 * S.m ≤ a → a < b → 0 < oddPushforwardMeasure S.m (Set.Ioo a b)) :=
  Proofs.sec2_continuum_thresholds S

/-! ### Section 3: Amputated Euclidean Source and Four-Point Decay (Lemma 3.1) -/

/-- Lemma 3.1: Four-point decay along any unit axis and diameter, for the fields `S.a k`: amputated fields with smooth
tests supported within distance 2 of the centers and moment bounds uniform in the centers. The two structures do not say
which family is which. The intended choice for `k = 0` gives `U_j` (`FourCurrentTestedField.hsource_a0` states this for
the later sections); a fixed derivative of `U_j` is another choice of tests. -/
theorem lem_productgap (S : SourceDecaySystem) (SL : SourceSlabLimit S) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (x : Fin 4 → Vec3) (e : Vec3), normSq3 e = 1 →
        let g := projGaps e x
        S.UjDerivAbs k x ≤ C * (1 + fourDiam x) ^ 2 *
          Real.exp (-S.M * (g.1 + g.2.2) - 2 * S.m * g.2.1)) ∧
      (∀ x : Fin 4 → Vec3,
        S.UjDerivAbs k x ≤ C * (1 + fourDiam x) ^ 2 * Real.exp (-2 * S.m * fourDiam x)) :=
  Proofs.lem_productgap S SL k

/-! ### Section 4: Integrated Four-Current Bound and Strict Sign (Lemma 4.1, Proposition 4.2) -/

/-- Lemma 4.1: For `q₁ = -q₃`, `q₂ = -q₄`, and `max_i |q_i| < m`,
`0 < (∏_i L(q_i)) / B(q) ≤ L_q D` with genuine `Integrable` convergence of `L_q D`. -/
theorem lem_fourrows (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (q : Fin 4 → Vec3)
    (hq13 : q 0 = neg3 (q 2)) (hq24 : q 1 = neg3 (q 3))
    (hq_lt : ∀ i : Fin 4, norm3 (q i) < S.m) :
    0 < (∏ i : Fin 4, S.L (q i)) / BScript S.pairings S.B q ∧
    (∏ i : Fin 4, S.L (q i)) / BScript S.pairings S.B q ≤ S.LqD q ∧
    Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * S.D_dens u) volume :=
  Proofs.lem_fourrows S E q hq13 hq24 hq_lt

/-- Proposition 4.2: Strict negative upper bound on `∫_{ℝ²} J(z, 0; s, iκe; s', iκe) ds ds' = L_q U_j` at the forward momenta for `0 < z < 2m` and a unit vector `e`. -/
theorem prop_strict (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : FourCurrentTestedField S) (SL : SourceSlabLimit S.source)
    (z : ℝ) (e : Vec2) (hz0 : 0 < z) (hz2m : z < 2 * S.m) (he : onUnitCircle e) :
    let q := subthresholdMomenta S.m z e
    S.intJ z e = S.LqUj q ∧
    S.LqUj q ≤ -(2 * S.Z ^ 4) / BScript S.pairings S.B q ∧
    -(2 * S.Z ^ 4) / BScript S.pairings S.B q < 0 :=
  Proofs.prop_strict S E T SL z e hz0 hz2m he

/-! ### Section 5: Fixed Neighborhood in Relative Momenta (Proposition 5.1) -/

/-- Proposition 5.1: on the neighborhood `|z - 2m| < r`, `|Im k|, |Im k'| < r` (`r ≤ S.rP`), `S.JVal` with `z.re < 2m`
is the sum of `S.RDens r`, holomorphic on the whole neighborhood, and a Cauchy integral of `S.nuDens r` over the spectrum
`[2m, B]`, holomorphic off this real interval. The identity is tested with bounded measurable functions of `P` that vanish outside `ball2 S.rP`. Holomorphy is stated
at each point and for bounded tests, with measurability and uniform exponential `L¹(μ_R) + L¹(μ_S)` bounds; it is not
stated as differentiability with values in a space of measures. -/
theorem prop_fixedisk (S : FixedDiskSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (T : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) :
    ∃ r C c : ℝ, 0 < r ∧ r ≤ S.rP ∧ 0 < C ∧ 0 < c ∧ S.IsRadius r C c :=
  Proofs.prop_fixedisk S E T SL PS

/-! ### Section 6: Pole Inversion, Ordered Sources, Physical Boundary, and Angular Deflection -/

/-- Lemma 6.1, for `s, s' > 2`: Every clause with a test function `φ`, also those on `FTest` and `ATest`, is for bounded measurable `φ`
that vanish outside `ball2 r_k` and for `k, k'` of length below `r_k`. Complete double-kernel Cauchy splitting with joint `(z, k, k')` holomorphy, identity of `Upsi_dens`
with `ursell4` of the `ψ`-smeared fields (the connected four-point function of `ψ` if these fields have mean zero); for real `k, k'`, pointwise Eq. (6.2) for `0 < z < 2m`, tested `FVal = FTest`
for `0 < z < 2m` with `2m - z < min r_k r'`, and slit-disk holomorphy of `FTest`; `ATest = ∫ φ * ADensity` for `0 < z < 2m` with `2m - z < min r_k r'`;
cleared inversion for `|z - 2m| < min r_k r'` off the cut where `z ≠ Ω` and `z ≠ Ω'` for all `|P| < r₀`; on-shell Eq. (6.3); and, for
a unit vector `e` and real `z` close enough below `2m`, the forward `P = 0` evaluation linked to `intJ`, constructing `S : LSZDoubleSystem` from `F : FixedDiskSystem` via Proposition 5.1.
Eq. (6.3) is stated as in the paper near zero momentum and below threshold: for `P, k, k'` of length below `r_k` and `z` with `z.re < 2m`
and `|z - 2m| < min r_k r'` the four energies are not zero and the integral converges absolutely, and for on-shell `z` the equation holds. -/
theorem lem_lszdouble (F : FixedDiskSystem) (E : FourCurrentLatticeLimit F.fourCurrent)
    (T : FourCurrentTestedField F.fourCurrent) (SL : SourceSlabLimit F.fourCurrent.source)
    (PS : PairSpectralLimit F SL) (s s' : ℝ) (hs : 2 < s) (hs' : 2 < s') :
    ∃ S : LSZDoubleSystem, S.fixedDisk = F ∧ S.s = s ∧ S.s' = s' ∧
      ∃ (r_k r' B₁ C_A : ℝ) (ρ₀ : (ℝ × Vec2) → CVec2 → CVec2 → ℂ),
        0 < r_k ∧ r_k ≤ S.r₀ ∧ 0 < r' ∧ r' ≤ S.r₀ ∧ 2 * S.m < B₁ ∧ B₁ ≤ S.B ∧ 0 ≤ C_A ∧
        (∀ q : ℝ × Vec2,
          DifferentiableOn ℂ (fun p : CVec2 × CVec2 => ρ₀ q p.1 p.2)
            ({k : CVec2 | cnorm2 k < r_k} ×ˢ {k' : CVec2 | cnorm2 k' < r_k})) ∧
        (∀ k k' : CVec2, cnorm2 k < r_k → cnorm2 k' < r_k →
          Measurable (fun q : ℝ × Vec2 => ρ₀ q k k') ∧
          IntegrableOn (fun q : ℝ × Vec2 => ρ₀ q k k')
            (Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2)) S.μ_S ∧
          ∫ q in Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2), ‖ρ₀ q k k'‖ ∂S.μ_S ≤ C_A) ∧
        (∀ (φ : Vec2 → ℂ) (M_φ : ℝ), 0 ≤ M_φ → Measurable φ →
          (∀ P : Vec2, ‖φ P‖ ≤ M_φ) → (∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0) →
          ∃ h : ℂ × CVec2 × CVec2 → ℂ,
            DifferentiableOn ℂ h
              (Metric.ball ((2 * S.m : ℝ) : ℂ) r' ×ˢ
                ({k : CVec2 | cnorm2 k < r_k} ×ˢ {k' : CVec2 | cnorm2 k' < r_k})) ∧
            (∀ z ∈ Metric.ball ((2 * S.m : ℝ) : ℂ) r', ∀ k k' : CVec2,
              cnorm2 k < r_k → cnorm2 k' < r_k → ‖h (z, k, k')‖ ≤ C_A * M_φ) ∧
            (∀ z ∈ slitDisk (2 * S.m) r', ∀ k k' : CVec2,
              cnorm2 k < r_k → cnorm2 k' < r_k →
              S.ATest z φ k k' = h (z, k, k') +
                ∫ q in Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2),
                  φ q.2 * ρ₀ q k k' / ((q.1 : ℂ) - z) ∂S.μ_S)) ∧
        (∀ x : Fin 4 → Vec3,
          ursell4 F.fourCurrent.source.P
            (fun i w => T.φ (fun y => F.fourCurrent.psiKernel (sub3 (x i) y)) w) =
            F.fourCurrent.Upsi_dens
              (sub3 (x 0) (x 3), sub3 (x 1) (x 3), sub3 (x 2) (x 3))) ∧
        (∀ (z : ℝ) (P k k' : Vec2), 0 < z → z < 2 * S.m →
          let Ω : ℂ := comegaPlus S.m P (ofRealVec2 k) + comegaMinus S.m P (ofRealVec2 k)
          let Ω' : ℂ := comegaPlus S.m P (ofRealVec2 k') + comegaMinus S.m P (ofRealVec2 k')
          Integrable (fun p : ℝ × (Vec2 × Vec2 × Vec2) =>
            Real.exp (z * p.1) *
              |S.fourCurrent.Upsi_dens (pairCoordsDiffFun ((p.1, S.s, S.s'), p.2))|) volume ∧
          S.fixedDisk.FVal (z : ℂ) P S.s (ofRealVec2 k) S.s' (ofRealVec2 k') =
            S.ADensity (z : ℂ) P (ofRealVec2 k) (ofRealVec2 k') / ((Ω - (z : ℂ)) * (Ω' - (z : ℂ)))) ∧
        (∀ (k k' : Vec2), norm2 k < r_k → norm2 k' < r_k →
          ∀ (φ : Vec2 → ℂ) (M_φ : ℝ), 0 ≤ M_φ → Measurable φ →
            (∀ P : Vec2, ‖φ P‖ ≤ M_φ) → (∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0) →
            (∀ z : ℝ, 0 < z → z < 2 * S.m → 2 * S.m - z < min r_k r' →
              (∫ P : Vec2, φ P * S.fixedDisk.FVal (z : ℂ) P S.s (ofRealVec2 k) S.s' (ofRealVec2 k')) =
                S.FTest (z : ℂ) φ (ofRealVec2 k) (ofRealVec2 k')) ∧
            DifferentiableOn ℂ (fun z => S.FTest z φ (ofRealVec2 k) (ofRealVec2 k'))
              (slitDisk (2 * S.m) (min r_k r'))) ∧
        (∀ (z : ℝ) (k k' : CVec2), 0 < z → z < 2 * S.m → 2 * S.m - z < min r_k r' →
          cnorm2 k < r_k → cnorm2 k' < r_k →
          ∀ (φ : Vec2 → ℂ), Measurable φ → (∃ M : ℝ, ∀ P : Vec2, ‖φ P‖ ≤ M) →
            (∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0) →
            S.ATest (z : ℂ) φ k k' = ∫ P : Vec2, φ P * S.ADensity (z : ℂ) P k k') ∧
        (∀ (z : ℂ) (φ : Vec2 → ℂ) (k k' : CVec2),
          ‖z - (2 * S.m : ℂ)‖ < min r_k r' → (z.im ≠ 0 ∨ z.re < 2 * S.m) →
          cnorm2 k < r_k → cnorm2 k' < r_k → Measurable φ → (∃ M, ∀ P, ‖φ P‖ ≤ M) →
          (∀ P, ¬ norm2 P < r_k → φ P = 0) →
          (∀ P, norm2 P < S.r₀ →
            z ≠ comegaPlus S.m P k + comegaMinus S.m P k ∧
            z ≠ comegaPlus S.m P k' + comegaMinus S.m P k') →
          S.FTest z φ k k' = S.ATest z
            (fun P => φ P / ((comegaPlus S.m P k + comegaMinus S.m P k - z) *
              (comegaPlus S.m P k' + comegaMinus S.m P k' - z))) k k') ∧
        (∀ (z : ℂ) (P : Vec2) (k k' : CVec2), ‖z - (2 * S.m : ℂ)‖ < min r_k r' → z.re < 2 * S.m →
          norm2 P < r_k → cnorm2 k < r_k → cnorm2 k' < r_k →
          let ω₁ := comegaPlus S.m P k; let ω₂ := comegaMinus S.m P k
          let ω₁' := comegaPlus S.m P k'; let ω₂' := comegaMinus S.m P k'
          let δ := (ω₁ - ω₂) / 2; let δ' := (ω₁' - ω₂') / 2
          ω₁ * ω₂ * ω₁' * ω₂' ≠ 0 ∧ Integrable (fun uv : ℝ × ℝ => Complex.exp (δ * (uv.1 : ℂ) + δ' * (uv.2 : ℂ)) * S.JDens z P uv.1 uv.2 k k') volume ∧
          (z = ω₁ + ω₂ → z = ω₁' + ω₂' → S.ADensity z P k k' =
            (Complex.exp (-δ * (S.s : ℂ) - δ' * (S.s' : ℂ)) / (16 * ω₁ * ω₂ * ω₁' * ω₂')) *
              ∫ uv : ℝ × ℝ, Complex.exp (δ * (uv.1 : ℂ) + δ' * (uv.2 : ℂ)) * S.JDens z P uv.1 uv.2 k k')) ∧
        (∀ (z : ℝ) (e : Vec2), 0 < z → z < 2 * S.m → 2 * S.m - z < min r_k (r_k ^ 2 / (2 * S.m)) →
          onUnitCircle e →
          let k := boostKSubthreshold S.m z e
          cnorm2 k < r_k ∧ comegaPlus S.m (0, 0) k = ((z / 2 : ℝ) : ℂ) ∧
          comegaMinus S.m (0, 0) k = ((z / 2 : ℝ) : ℂ) ∧
          S.ADensity (z : ℂ) (0, 0) k k =
            (1 / (16 * ((z / 2 : ℝ) : ℂ) ^ 4)) * (S.fourCurrent.intJ z e : ℂ)) := by
  obtain ⟨S, h1, h2, h3, r_k, r', B₁, C_A, ρ₀, a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ :=
    Proofs.lem_lszdouble F E T SL PS s s' hs hs'
  subst h1
  obtain ⟨r, hr, -, hconv⟩ := Proofs.sec6_eq63_integral_converges S.fixedDisk E T SL PS
  obtain ⟨rω, hrω, hω⟩ := Proofs.sec6_comega_near_rest S.fixedDisk.hm_pos one_pos
  -- The radius `r_k` is made so small that the integral of Eq. (6.3) converges and the energies are not zero.
  obtain ⟨ρ, hρ0, hρ, hρr, hρω⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r_k ∧ ρ ≤ r ∧ ρ ≤ rω :=
    ⟨min r_k (min r rω), lt_min a1 (lt_min hr hrω), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hmin : min ρ r' ≤ min r_k r' := min_le_min_right r' hρ
  have hball : {k : CVec2 | cnorm2 k < ρ} ⊆ {k : CVec2 | cnorm2 k < r_k} := fun _ hk => lt_of_lt_of_le hk hρ
  have hsupp : ∀ φ : Vec2 → ℂ, (∀ P : Vec2, ¬ norm2 P < ρ → φ P = 0) → ∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0 :=
    fun φ h P hP => h P fun hlt => hP (hlt.trans_le hρ)
  refine ⟨S, rfl, h2, h3, ρ, r', B₁, C_A, ρ₀, hρ0, hρ.trans a2, a3, a4, a5, a6, a7,
    fun q => (b1 q).mono (Set.prod_mono hball hball),
    fun k k' hk hk' => b2 k k' (hk.trans_le hρ) (hk'.trans_le hρ), ?_, b4, b5, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ M hM hmeas hb hs
    obtain ⟨h, d, e1, e2⟩ := b3 φ M hM hmeas hb (hsupp φ hs)
    exact ⟨h, d.mono (Set.prod_mono subset_rfl (Set.prod_mono hball hball)),
      fun z hz k k' hk hk' => e1 z hz k k' (hk.trans_le hρ) (hk'.trans_le hρ),
      fun z hz k k' hk hk' => e2 z hz k k' (hk.trans_le hρ) (hk'.trans_le hρ)⟩
  · intro k k' hk hk' φ M hM hmeas hb hs
    obtain ⟨c1, c2⟩ := b6 k k' (hk.trans_le hρ) (hk'.trans_le hρ) φ M hM hmeas hb (hsupp φ hs)
    exact ⟨fun z hz0 hz hclose => c1 z hz0 hz (hclose.trans_le hmin),
      c2.mono fun z hz => ⟨Metric.ball_subset_ball hmin hz.1, hz.2⟩⟩
  · intro z k k' hz0 hz hclose hk hk' φ hmeas hb hs
    exact b7 z k k' hz0 hz (hclose.trans_le hmin) (hk.trans_le hρ) (hk'.trans_le hρ) φ hmeas hb (hsupp φ hs)
  · intro z φ k k' hz hcut hk hk' hmeas hb hs hne
    exact b8 z φ k k' (hz.trans_le hmin) hcut (hk.trans_le hρ) (hk'.trans_le hρ) hmeas hb (hsupp φ hs) hne
  · intro z P k k' hz hzre hP hk hk'
    obtain ⟨-, -, n1, n2⟩ := hω P k (hP.trans_le hρω) (hk.trans_le hρω)
    obtain ⟨-, -, n3, n4⟩ := hω P k' (hP.trans_le hρω) (hk'.trans_le hρω)
    exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero n1 n2) n3) n4,
      hconv z P k k' (hz.trans_le ((min_le_left _ _).trans hρr)) hzre (hP.trans_le hρr) (hk.trans_le hρr) (hk'.trans_le hρr),
      b9 z P k k'⟩
  · intro z e hz0 hz hclose he
    have hm : 0 < 2 * S.m := by linarith [S.hm_pos]
    have hle : min ρ (ρ ^ 2 / (2 * S.m)) ≤ min r_k (r_k ^ 2 / (2 * S.m)) :=
      min_le_min hρ (div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ0.le hρ 2) hm.le)
    have h10 := b10 z e hz0 hz (hclose.trans_le hle) he
    dsimp only at h10 ⊢
    exact ⟨Proofs.sec6_boostK_lt (s := S.s) (s' := S.s') S.hm_pos hρ0 hz0 hz (hclose.trans_le (min_le_right _ _)) he, h10.2⟩

/-- Lemma 6.2: For fixed `s > 2`, `c > s / 2 + 1`, there is `h₀ > 0` such that for every smooth
compactly supported cutoff `η` supported in `|E - 2m| < h₀` and every smooth compactly supported
`(P, k)` profile `f` whose two particles have disjoint velocities, the evolved ordered pair
`evolvedOrderedPair SP s c η τ f` converges in norm as `τ → +∞` to `SP.Wout f₀` and as `τ → -∞`
to `SP.Win f₀`, where `f₀ = weightedAsymptoticProfile S.m s c η f`. -/
theorem lem_lszsource
    (S : FourCurrentSystem) (SL : SourceSlabLimit S.source) (SP : SpinPairFieldLimit S SL)
    (s c : ℝ) (hs : 2 < s) (hc : s / 2 + 1 < c) :
    ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (η : ℝ → ℂ), ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioo (2 * S.m - h₀) (2 * S.m + h₀) →
      ∀ (f : Vec2 × Vec2 → ℂ), IsSmoothCompactProfile f →
        DisjointVelocities S.m
          ((fun q : Vec2 × Vec2 => add2 (smul2 (1 / 2) q.1) q.2) '' tsupport f)
          ((fun q : Vec2 × Vec2 => sub2 (smul2 (1 / 2) q.1) q.2) '' tsupport f) →
        Tendsto (fun τ : ℝ => evolvedOrderedPair SP s c η τ f) atTop
          (nhds (SP.Wout (weightedAsymptoticProfile S.m s c η f))) ∧
        Tendsto (fun τ : ℝ => evolvedOrderedPair SP s c η τ f) atBot
          (nhds (SP.Win (weightedAsymptoticProfile S.m s c η f))) :=
  Proofs.sec6_cook_limit_of_spinPair S SL SP s c hs hc

/-- Proposition 6.3, for `s, s' > 2`: There is `ε₀ > 0` such that for every patch `I₀ × ball2 rP₀` with `I₀` open, not empty and inside `(2m, 2m + ε₀)`,
`rP₀ > 0` and `E² - |P|² > 4m²` on the patch (`IsPhysicalPatch`): if the connected two-to-two amplitude vanishes for all packets on it, the tested
upper boundary of `A` vanishes on it for every `(n, n') ∈ S¹ × S¹`, constructing `S : LSZDoubleSystem` from `F : FixedDiskSystem` via Proposition 5.1. -/
theorem prop_lszphysical
    (F : FixedDiskSystem) (E : FourCurrentLatticeLimit F.fourCurrent)
    (T : FourCurrentTestedField F.fourCurrent) (SL : SourceSlabLimit F.fourCurrent.source)
    (PS : PairSpectralLimit F SL) (SP : SpinPairFieldLimit F.fourCurrent SL)
    (s s' : ℝ) (hs : 2 < s) (hs' : 2 < s') :
    ∃ S : LSZDoubleSystem, S.fixedDisk = F ∧ S.s = s ∧ S.s' = s' ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (I₀ : Set ℝ) (rP₀ : ℝ), IsPhysicalPatch F.fourCurrent.m ε₀ I₀ rP₀ →
          (∀ f g : Vec2 × Vec2 → ℂ,
            PacketIn F.fourCurrent.m I₀ rP₀ Set.univ f →
            PacketIn F.fourCurrent.m I₀ rP₀ Set.univ g →
            SP.connectedAmp g f = 0) →
          ∀ n n' : UnitCircle, S.upperBoundaryZeroAt I₀ rP₀ n n' :=
  Proofs.prop_lszphysical_final F E T SL PS SP s s' hs hs'

/-- Corollary 6.4: For every nonempty open energy interval close enough above `2m`, ball of positive radius about zero total spatial momentum and pair of nonempty
open rest-frame arcs `U, V`, some packets have nonzero connected amplitude; if `DisjointModAntipodal U V`, also `freePair = 0` and `⟨W₊ g, W₋ f⟩ ≠ 0`. -/
theorem cor_lszangles
    (F : FixedDiskSystem) (E : FourCurrentLatticeLimit F.fourCurrent)
    (T : FourCurrentTestedField F.fourCurrent) (SL : SourceSlabLimit F.fourCurrent.source)
    (PS : PairSpectralLimit F SL) (SP : SpinPairFieldLimit F.fourCurrent SL) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (I : Set ℝ) (rP : ℝ) (U V : Set UnitCircle),
        IsOpen I → I.Nonempty → I ⊆ Set.Ioo (2 * F.fourCurrent.m) (2 * F.fourCurrent.m + ε₀) →
        0 < rP → IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ f g : Vec2 × Vec2 → ℂ,
          PacketIn F.fourCurrent.m I rP U f ∧
          PacketIn F.fourCurrent.m I rP V g ∧
          SP.connectedAmp g f ≠ 0 ∧
          (DisjointModAntipodal U V →
            freePair F.fourCurrent.m F.fourCurrent.Z g f = 0 ∧
            inner ℂ (SP.Wout g) (SP.Win f) ≠ 0) :=
  Proofs.cor_lszangles_final F E T SL PS SP

/-! ### Unconditional Internal-Step Theorems (Sections 2–6) -/

/-- Section 2.1, Eq. (2.2): Finite-graph ferromagnetic Ising random-current switching inequality. -/
theorem sec2_random_current_switching_eq22
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (β : E → ℝ) (hβ : ∀ e, 0 ≤ β e)
    (A B : Finset V) (hAB : Disjoint A B) :
    0 ≤ isingCov u v β A B ∧
    isingCov u v β A B ≤
      ∑ i ∈ A, ∑ j ∈ B,
        isingExpect u v β {i, j} * isingExpect u v β ((A.erase i) ∪ (B.erase j)) :=
  Proofs.sec2_random_current_switching_eq22 u v β hβ A B hAB

/-- Section 2.2: Trace elimination and quartic log-difference bound. -/
theorem sec2_twisted_trace_doubling :
    (∀ (R2 R1 η : ℝ), 0 < R1 → R1 ≤ 2 → 0 < R2 → R2 ≤ 2 → 0 ≤ η →
      |Real.log R2 - 4 * Real.log R1| ≤ η →
      |R2 - R1 ^ 4| ≤ 16 * (Real.exp η - 1)) ∧
    (∀ (D B : ℝ → ℝ) (w t c : ℝ), 0 < w →
      (∀ s, D s + s * c = B s) → D t = B t + (t / w) * (D w - B w)) :=
  Proofs.sec2_twisted_trace_doubling

/-- Section 2.3: Odd-quadruple `3γ` energy threshold. -/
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

/-- Section 2.3: Dyadic iteration bound and binomial filter `L¹` coefficient bound. -/
theorem sec2_dyadic_count_and_sampling :
    (∀ (M : ℕ → ℝ → ℝ) (shift err : ℕ → ℝ) (y y₁ S_tot E_tot : ℝ),
      (∀ k z, 0 ≤ M k z) → (∀ k z₁ z₂, z₁ ≤ z₂ → M k z₁ ≤ M k z₂) →
      (∀ k, 0 ≤ shift k) → (∀ k, 0 ≤ err k) → S_tot ≤ y₁ - y →
      (∀ n : ℕ, ∑ k ∈ Finset.range n, shift k ≤ S_tot) →
      (∀ n : ℕ, ∑ k ∈ Finset.range n, err k ≤ E_tot) →
      (∀ k z, y ≤ z → z + shift k ≤ y₁ → M (k + 1) z ≤ 4 * (1 + err k) * M k (z + shift k)) →
      ∀ n : ℕ, M n y ≤ (4 : ℝ) ^ n * Real.exp E_tot * M 0 y₁) ∧
    (∀ (D j0 : ℕ), ∃ c : ℕ → ℝ,
      (∀ x : ℝ, binomFilter D j0 x = ∑ t ∈ Finset.Icc j0 D, c t * x ^ t) ∧
      (∑ t ∈ Finset.Icc j0 D, |c t|) ≤ (3 : ℝ) ^ D) :=
  ⟨Proofs.sec2_dyadic_count_and_sampling.1, Proofs.binomFilter_poly_l1_bound⟩

/-- Section 2.3: Two- and three-particle kinematics and pushforward absolute continuity. -/
theorem sec2_multiparticle_kinematics (m : ℝ) (hm : 0 < m) :
    (∀ p₁ p₂ : Vec2, 2 * m ≤ twoParticleInvMass m p₁ p₂) ∧
    (∀ M : ℝ, 2 * m ≤ M → ∃ p₁ p₂ : Vec2, twoParticleInvMass m p₁ p₂ = M) ∧
    (∀ p₁ p₂ p₃ : Vec2, 3 * m ≤ threeParticleInvMass m p₁ p₂ p₃) ∧
    (∀ M : ℝ, 3 * m ≤ M → ∃ p₁ p₂ p₃ : Vec2, threeParticleInvMass m p₁ p₂ p₃ = M) ∧
    evenPushforwardMeasure m ≪ volume ∧
    oddPushforwardMeasure m ≪ volume :=
  ⟨(Proofs.sec2_multiparticle_kinematics m hm).1,
   (Proofs.sec2_multiparticle_kinematics m hm).2.1,
   (Proofs.sec2_multiparticle_kinematics m hm).2.2.1,
   (Proofs.sec2_multiparticle_kinematics m hm).2.2.2,
   (Proofs.sec2_even_pushforward_ac_and_pos m hm).1,
   (Proofs.sec2_odd_pushforward_ac_and_pos m hm).1⟩

/-- Section 3: Filter polynomial `Q(r)` properties. -/
theorem sec3_filter_poly_properties (m : ℝ) (hm : 0 < m) (D : Finset ℝ)
    (hD : ∀ l ∈ D, m < l) :
    filterPoly m D (-(m ^ 2)) = 1 ∧
    (∀ l : ℝ, (l = m ∨ l ∈ D) → (m ^ 2 - l ^ 2) * filterPoly m D (-(l ^ 2)) = 0) ∧
    Tendsto (fun r : ℝ => filterPoly m D (-(r ^ 2 * m ^ 2))) (nhds 1) (nhds 1) :=
  Proofs.sec3_filter_poly_properties m hm D hD

/-- Section 3: Pair-coordinate geometry and `9 × 9` difference-matrix unit determinant. -/
theorem sec3_pair_coords_geometry :
    (∀ (T s s' : ℝ) (X y y' : Vec2),
      |T| + (|s| + |s'|) / 2 ≤ fourDiam (pairCoords T s s' X y y') ∧
      max (norm2 X) ((norm2 y + norm2 y') / 2) ≤ fourDiam (pairCoords T s s' X y y')) ∧
    (∀ (m z : ℝ) (e : Vec2), 0 < m → 0 < z → z < 2 * m → onUnitCircle e →
      let q := subthresholdMomenta m z e
      q 0 = neg3 (q 2) ∧ q 1 = neg3 (q 3) ∧
      (∀ i : Fin 4, norm3 (q i) = m) ∧
      (∀ i j : Fin 4, i ≠ j → norm3 (add3 (q i) (q j)) < 2 * m)) ∧
    |pairCoordsDiffMatrix9.det| = 1 :=
  ⟨Proofs.sec3_pair_coords_geometry.1, Proofs.sec3_pair_coords_geometry.2,
   Proofs.sec3_paircoords_jacobian.2.2⟩

/-- Section 4: Finite-lattice weighted four-current Cauchy–Schwarz inequality (Eq. (4.4) from
Huang Eq. (2.13), summing over all four external sites including coincidences). -/
theorem sec4_lattice_weighted_eq44 {Λ : Type*} [Fintype Λ]
    (G : Λ → Λ → ℝ) (D : (Fin 4 → Λ) → ℝ) (f : Fin 4 → Λ → ℝ) (w : Λ → ℝ)
    (pairings : Finset Pairing4)
    (hG_nn : ∀ u v, 0 ≤ G u v) (hD_nn : ∀ x, 0 ≤ D x)
    (hf_nn : ∀ i x, 0 ≤ f i x) (hw_nn : ∀ u, 0 ≤ w u)
    (hhuang : ∀ x : Fin 4 → Λ,
      (∑ u : Λ, w u * ∏ i : Fin 4, G u (x i)) ^ 2 ≤
        D x * ∑ π ∈ pairings, ∑ u : Λ, ∑ v : Λ, w u * w v * (G u v) ^ 2 * latSitePairingH G x u v π) :
    (∑ u : Λ, w u * ∏ i : Fin 4, latConv G (f i) u) ^ 2 ≤
      (∑ x : Fin 4 → Λ, D x * ∏ i : Fin 4, f i (x i)) *
      (∑ π ∈ pairings, ∑ u : Λ, ∑ v : Λ, w u * w v * (G u v) ^ 2 * latPairingH G f u v π) := by
  have h1 := Proofs.sec4_lattice_weighted_eq44 pairings G hG_nn D hD_nn w hw_nn f hf_nn (fun x => by
    have hrew : (∑ u : Λ, w u * G u (x 0) * G u (x 1) * G u (x 2) * G u (x 3)) =
        ∑ u : Λ, w u * ∏ i : Fin 4, G u (x i) :=
      Finset.sum_congr rfl fun u _ => by rw [Fin.prod_univ_four]; ring
    rw [hrew]; exact hhuang x)
  have hrew_lhs : (∑ u : Λ, w u * ∏ i : Fin 4, latConv G (f i) u) =
      ∑ u : Λ, w u * latConv G (f 0) u * latConv G (f 1) u * latConv G (f 2) u * latConv G (f 3) u :=
    Finset.sum_congr rfl fun u _ => by rw [Fin.prod_univ_four]; ring
  rw [hrew_lhs]; exact h1

/-- Section 4: Cube-cutoff volume limit for Lemma 4.1. -/
theorem sec4_volume_limit_fourrows
    (P_cut : ℕ → ℝ) (P B D : ℝ)
    (hP : 0 < P) (hB : 0 < B)
    (hP_nonneg : ∀ r, 0 ≤ P_cut r)
    (hP_lim : Tendsto P_cut atTop (nhds P))
    (hbound : ∀ r N : ℕ, r < N →
      ((((N - r : ℕ) : ℝ) / (N : ℝ)) ^ 3 * P_cut r) ^ 2 ≤ D * (B * P)) :
    P / B ≤ D :=
  Proofs.sec4_volume_limit_fourrows P_cut P B D hP hB hP_nonneg hP_lim hbound

/-- Section 4: Exact 3D Yukawa radial Laplace transform and split-radius pole error bound. -/
theorem sec4_yukawa_pole_and_limit :
    (∀ (m : ℝ) (a : Vec3), 0 < m → norm3 a < m →
      Integrable (fun x : Vec3 => Real.exp (dot3 a x) * yukawaKernel m x) volume ∧
      (∫ x : Vec3, Real.exp (dot3 a x) * yukawaKernel m x) = 1 / (m ^ 2 - normSq3 a)) ∧
    (∀ (m Z ε C R : ℝ), 0 < m → 0 < ε → 0 ≤ C → 0 ≤ R →
      ∀ G : Vec3 → ℝ, AEStronglyMeasurable G volume →
        IntegrableOn G { x : Vec3 | norm3 x ≤ R } volume →
        (∀ x : Vec3, R < norm3 x →
          |G x - Z * yukawaKernel m x| ≤ C * Real.exp (-(m + ε) * norm3 x) / norm3 x) →
        ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ a : Vec3, norm3 a < m →
          |(∫ x : Vec3, Real.exp (dot3 a x) * G x) - Z / (m ^ 2 - normSq3 a)| ≤ C_L) :=
  ⟨fun m a hm ha => Proofs.sec4_yukawa_pole_radial m hm a ha,
   fun m Z ε C R hm hε hC hR G hGm hGl hGa =>
     Proofs.sec4_yukawa_pole_uniform_error m Z ε C R hm hε hC hR G hGm hGl hGa⟩

/-- Section 5: Two-regime reflection depth optimization and remainder decay. -/
theorem sec5_two_regime_decay (S : FixedDiskSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (T : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) :
    (∃ C_W c_W : ℝ, 0 < C_W ∧ 0 < c_W ∧
      ∀ s : ℝ, ∀ y : Vec2, PS.WNorm s y ≤ C_W * Real.exp (-c_W * (|s| + norm2 y))) ∧
    (∃ C_D ε : ℝ, 0 < C_D ∧ 0 < ε ∧
      ∀ T_t s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T_t →
        S.DT_TV T_t s y s' y' ≤
          C_D * Real.exp (-(2 * S.m + ε) * T_t - ε * (|s| + |s'| + norm2 y + norm2 y'))) :=
  Proofs.sec5_two_regime_decay S E T SL PS

/-- Section 6.1: Algebraic pole removal `L_z(r) = (Ω - z) K_z(r)` (`z ≠ Ω`) and on-shell value. -/
theorem sec6_lsz_kernel_onshell (z ω₁ ω₂ : ℂ) (r : ℝ) :
    (z ≠ ω₁ + ω₂ → lszKernelL z ω₁ ω₂ r = (ω₁ + ω₂ - z) * lszKernelK z ω₁ ω₂ r) ∧
    lszKernelL (ω₁ + ω₂) ω₁ ω₂ r =
      Complex.exp (-((ω₁ - ω₂) / 2) * (r : ℂ)) / (4 * ω₁ * ω₂) :=
  Proofs.sec6_lsz_kernel_onshell z ω₁ ω₂ r

/-- Section 6.3: Positive-phase half-line pole limits `2πi a(0)` and `0` with explicit `(N + 2)`-th
derivative `L¹`-seminorm decay for smooth (`ContDiff ℝ ∞`) compactly supported `a : ℝ → ℂ`. -/
theorem sec6_halfline_pole_asymptotics (a : ℝ → ℂ)
    (ha_diff : ContDiff ℝ ∞ a) (ha_supp : HasCompactSupport a) :
    let Lminus : ℝ → ℂ := fun τ => Complex.I * ∫ ξ in Set.Ioi (-τ), oscFourier a ξ
    let Lplus : ℝ → ℂ := fun τ => -Complex.I * ∫ ξ in Set.Ioi τ, oscFourier a (-ξ)
    (∀ τ : ℝ,
      Tendsto (fun ε : ℝ =>
        ∫ r : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r /
          ((r : ℂ) - (ε : ℂ) * Complex.I))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Lminus τ))) ∧
    (∀ τ : ℝ,
      Tendsto (fun ε : ℝ =>
        ∫ r : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r /
          ((r : ℂ) + (ε : ℂ) * Complex.I))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Lplus τ))) ∧
    (∀ (N : ℕ) (τ : ℝ), 0 < τ →
      ‖Lminus τ - (2 * Real.pi * Complex.I) * a 0‖ ≤
        (∫ r : ℝ, ‖iteratedDeriv (N + 2) a r‖) / ((N + 1 : ℝ) * τ ^ (N + 1)) ∧
      ‖Lplus τ‖ ≤
        (∫ r : ℝ, ‖iteratedDeriv (N + 2) a r‖) / ((N + 1 : ℝ) * τ ^ (N + 1))) :=
  Proofs.sec6_halfline_pole_asymptotics a ha_diff ha_supp

/-- Section 6.3: 2D iterated positive-phase half-line pole asymptotics on smooth compactly supported
joint tests `b : ℝ × ℝ → ℂ` (upper `(2πi)² b(0, 0)` at `O_N(τ^{-(N+1)})`, lower `0` at `O_N(τ^{-(N+2)})`). -/
theorem sec6_iterated_pole_asymptotics
    (b : ℝ × ℝ → ℂ) (hb_diff : ContDiff ℝ ∞ b) (hb_supp : HasCompactSupport b) :
    (∀ (N : ℕ) (τ : ℝ), 0 < τ →
      ‖poleMinus2D b τ - (2 * Real.pi * Complex.I) ^ 2 * b (0, 0)‖ ≤
        (2 * Real.pi * (∫ r' : ℝ, ‖iteratedDeriv (N + 2) (fun t' => b (0, t')) r'‖) +
         2 * Real.pi * (∫ r : ℝ, ‖iteratedDeriv (N + 2) (fun t => b (t, 0)) r‖) +
         (∫ r : ℝ, ∫ r' : ℝ,
           ‖iteratedDeriv 2 (fun t' => iteratedDeriv (N + 2) (fun t => b (t, t')) r) r'‖) / τ) /
        ((N + 1 : ℝ) * τ ^ (N + 1)) ∧
      ‖polePlus2D b τ‖ ≤
        (∫ r : ℝ, ∫ r' : ℝ,
          ‖iteratedDeriv 2 (fun t' => iteratedDeriv (N + 2) (fun t => b (t, t')) r) r'‖) /
        ((N + 1 : ℝ) * τ ^ (N + 2))) ∧
    Tendsto (fun τ : ℝ => poleMinus2D b τ) atTop (nhds ((2 * Real.pi * Complex.I) ^ 2 * b (0, 0))) ∧
    Tendsto (fun τ : ℝ => polePlus2D b τ) atTop (nhds 0) :=
  Proofs.sec6_iterated_pole_asymptotics b hb_diff hb_supp

/-- Section 6.3: Exact Lorentz boost kinematics `K(u, P, n)` of Eq. (6.4). -/
theorem sec6_boost_kinematics :
    (∀ (m u : ℝ) (P n : Vec2), 0 < m → 0 < u → 4 * m ^ 2 < u ^ 2 - normSq2 P →
      onUnitCircle n →
      let k := boostK m u P n
      omega m (add2 (smul2 (1 / 2) P) k) + omega m (sub2 (smul2 (1 / 2) P) k) = u) ∧
    (∀ (m z : ℝ) (e : Vec2), 0 < m → 0 < z → z < 2 * m → onUnitCircle e →
      cdot2 (boostKSubthreshold m z e) (boostKSubthreshold m z e) =
        -((m ^ 2 - z ^ 2 / 4 : ℝ) : ℂ)) :=
  Proofs.sec6_boost_kinematics

/-- Section 6.4: Angular strip uniqueness and decoupled `∂̄ = 0` slit-disk uniqueness. -/
theorem sec6_boundary_continuation :
    (∀ (δ : ℝ), 0 < δ → ∀ G : ℂ → ℂ → ℂ,
      (∀ w₁ ∈ complexStrip δ, DifferentiableOn ℂ (G w₁) (complexStrip δ)) →
      (∀ w₂ ∈ complexStrip δ, DifferentiableOn ℂ (fun w₁ => G w₁ w₂) (complexStrip δ)) →
      ∀ U₀ V₀ : Set ℝ, IsOpen U₀ → U₀.Nonempty → IsOpen V₀ → V₀.Nonempty →
      (∀ θ₁ ∈ U₀, ∀ θ₂ ∈ V₀, G (θ₁ : ℂ) (θ₂ : ℂ) = 0) →
      ∀ θ₁ θ₂ : ℝ, G (θ₁ : ℂ) (θ₂ : ℂ) = 0) ∧
    (∀ (m r a b E₀ δ₀ : ℝ), 0 < r → 0 < δ₀ →
      Set.Icc (E₀ - δ₀) (E₀ + δ₀) ⊆ Set.Ioo a b →
      (∀ x ∈ Set.Icc (E₀ - δ₀) (E₀ + δ₀), ∀ y ∈ Set.Icc (-δ₀) δ₀,
        ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Metric.ball ((2 * m : ℝ) : ℂ) r) →
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (slitDisk (2 * m) r) →
      IntegrableOn (fun p : ℝ × ℝ => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
        (Set.Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Set.Ioc 0 δ₀) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
        Tendsto (fun ε : ℝ => ∫ x : ℝ, (φ x : ℂ) * f ((x : ℂ) + (ε : ℂ) * Complex.I))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) →
      ∀ z ∈ slitDisk (2 * m) r, f z = 0) :=
  ⟨fun _ hδ G h2 h1 _ _ hUo hUne hVo hVne hz =>
     Proofs.sec6_angular_strip_uniqueness hδ G h2 h1 hUo hUne hVo hVne hz,
   fun m r a b E₀ δ₀ hr hδ₀ hsub hball f hf hint hbd =>
     Proofs.sec6_dbar_box_continuation m r a b E₀ δ₀ hr hδ₀ hsub hball f hf hint hbd⟩

/-- Section 2.1: Cylinder-exhaustion even eigenfunction gap `2γ ≤ μ` from finite-graph Eq. (2.2). -/
theorem sec2_cylinder_exhaustion_gap
    {ι : Type} [Fintype ι] (c : ι → ℝ) (α β_idx : ι → Type)
    [∀ a, Fintype (α a)] [∀ b, Fintype (β_idx b)] (C₁ C₂ : ι → ι → ℝ) (hC₁ : ∀ a b, 0 ≤ C₁ a b)
    (μ γ R var_f : ℝ) (hR : 0 < R) (hvar : 0 < var_f)
    (hexh : ∀ k : ℕ, 1 ≤ k →
      ∃ (V E : ℕ → Type) (_ : ∀ n, Fintype (V n)) (_ : ∀ n, DecidableEq (V n))
        (_ : ∀ n, Fintype (E n)) (_ : ∀ n, DecidableEq (E n))
        (u v : ∀ n, E n → V n) (J : ∀ n, E n → ℝ)
        (embA : ∀ n a, α a ↪ V n) (embB : ∀ n b, β_idx b ↪ V n)
        (cov_cyl : ι → ι → ℝ) (G_cyl odd_cyl : ∀ a b, α a → β_idx b → ℝ),
        (∀ n e, 0 ≤ J n e) ∧ (∀ n a b, Disjoint (Finset.univ.map (embA n a)) (Finset.univ.map (embB n b))) ∧
        (∑ a : ι, ∑ b : ι, c a * c b * cov_cyl a b = Real.exp (-μ * (k : ℝ) / R) * var_f) ∧
        (∀ a b, Tendsto (fun n => isingCov (u n) (v n) (J n) (Finset.univ.map (embA n a)) (Finset.univ.map (embB n b))) atTop (nhds (cov_cyl a b))) ∧
        (∀ a b i j, Tendsto (fun n => isingExpect (u n) (v n) (J n) {embA n a i, embB n b j}) atTop (nhds (G_cyl a b i j)) ∧
          Tendsto (fun n => isingExpect (u n) (v n) (J n) (((Finset.univ.map (embA n a)).erase (embA n a i)) ∪ ((Finset.univ.map (embB n b)).erase (embB n b j)))) atTop (nhds (odd_cyl a b i j))) ∧
        (∀ a b i j, |G_cyl a b i j| ≤ C₁ a b * Real.exp (-γ * (k : ℝ) / R) ∧ |odd_cyl a b i j| ≤ C₂ a b * Real.exp (-γ * (k : ℝ) / R))) :
    2 * γ ≤ μ :=
  Proofs.sec2_cylinder_exhaustion_eigenfunction_gap c α β_idx C₁ C₂ hC₁ μ γ R var_f hR hvar hexh

/-- Section 5: Reflected-pair geometry for `|s| / 2 ≤ a`; from `SourceDecaySystem` and `SourceSlabLimit` (`lem_productgap`), `WNorm` time/space
bounds given covariance decay and the reflected-norm inequality, and the `C_T` spatial `X`-integral given measurability in `X`. -/
theorem sec5_pair_small_and_ct :
    (∀ (a s : ℝ) (y : Vec2), |s| / 2 ≤ a →
      let x := reflectedPairCoords a s y
      fourDiam x ≤ 4 * a + norm2 y ∧ projGaps (1, 0, 0) x = (|s|, 2 * a - |s|, |s|) ∧
      norm2 y ≤ fourDiam x ∧ 4 * a ≤ dist3 (x 0) (x 3) + dist3 (x 1) (x 2) ∧
      4 * a ≤ dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) ∧
    (∀ (S : SourceDecaySystem) (_SL : SourceSlabLimit S) (B : ℝ) (WNorm : ℝ → Vec2 → ℝ) (cov : Vec3 → Vec3 → ℝ) (C₂ : ℝ),
      0 ≤ C₂ → (∀ u v : Vec3, |cov u v| ≤ C₂ * Real.exp (-S.M * dist3 u v)) →
      (∀ (s : ℝ) (y : Vec2) (a : ℝ), |s| / 2 + 2 ≤ a → let x := reflectedPairCoords a s y
        WNorm s y ^ 2 ≤ Real.exp (2 * B * a) * (S.UjDerivAbs 0 x + |cov (x 0) (x 3) * cov (x 1) (x 2)| +
          |cov (x 0) (x 2) * cov (x 1) (x 3)|)) →
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (s : ℝ) (y : Vec2) (a : ℝ), |s| / 2 + 2 ≤ a →
        WNorm s y ^ 2 ≤ C₁ * (1 + a + norm2 y) ^ 2 * Real.exp (2 * B * a - 2 * S.M * |s| - 2 * S.m * (2 * a - |s|))) ∧
      (∃ C₂' : ℝ, 0 < C₂' ∧ ∀ (s : ℝ) (y : Vec2) (a : ℝ), |s| / 2 + 2 ≤ a → 2 * S.m * norm2 y ≤ 4 * S.M * a →
        WNorm s y ^ 2 ≤ C₂' * (1 + a + norm2 y) ^ 2 * Real.exp (2 * B * a - 2 * S.m * norm2 y))) ∧
    (∀ (S : SourceDecaySystem) (_SL : SourceSlabLimit S) (K_area : ℝ), 0 ≤ K_area → ∀ ρ : ℝ, 0 < ρ → ρ < S.m →
      ∃ C_ρ : ℝ, 0 < C_ρ ∧ ∀ (T s s' : ℝ) (y y' : Vec2),
        AEStronglyMeasurable (fun X : Vec2 => S.UjDerivAbs 0 (pairCoords T s s' X y y')) volume →
        Integrable (fun X : Vec2 => S.UjDerivAbs 0 (pairCoords T s s' X y y')) volume ∧
        K_area * (∫ X : Vec2, S.UjDerivAbs 0 (pairCoords T s s' X y y')) ≤
          C_ρ * Real.exp (-(2 * S.m - ρ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2))) :=
  ⟨fun a s y ha => Proofs.sec5_reflectedPairCoords_geometry a s y ha,
   fun S SL B WNorm cov C₂ hC₂ hcov hW => Proofs.sec5_derive_WNorm_bounds S SL B WNorm cov C₂ hC₂ hcov hW,
   fun S SL K hK ρ hρ0 hρm => Proofs.sec5_CT_X_integral_bound S SL K hK ρ hρ0 hρm⟩

/-- Section 6.2: Ordered depth exponent, energy-window containment, and Cook two-sided norm convergence. -/
theorem sec6_cook_source_core :
    (∀ c s ω₁ ω₂ : ℝ, 2 < s → s / 2 + 1 < c →
      let a₁ : ℝ := c + s / 2; let a₂ : ℝ := c - s / 2; let Ω : ℝ := ω₁ + ω₂; let δ : ℝ := (ω₁ - ω₂) / 2
      1 < a₂ ∧ a₂ < a₁ ∧ 2 < a₁ - a₂ ∧ -a₂ * (ω₁ + ω₂) - (a₁ - a₂) * ω₁ = -c * Ω - δ * s) ∧
    (∀ m h e₁ e₂ : ℝ, 0 < h → |e₁ + e₂ - 2 * m| < h → m - h ≤ e₁ → m ≤ e₂ →
      e₁ ∈ Set.Icc (m - h) (m + 2 * h) ∧ e₂ ∈ Set.Icc (m - h) (m + 2 * h) ∧
      e₁ ∈ Set.Ioo (m - 2 * h) (m + 3 * h) ∧ e₂ ∈ Set.Ioo (m - 2 * h) (m + 3 * h)) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (u u' : ℝ → E) (C : ℝ), 0 ≤ C → (∀ τ, HasDerivAt u (u' τ) τ) →
      (∀ a b, IntervalIntegrable u' volume a b) → (∀ τ, ‖u' τ‖ ≤ C / (1 + |τ|) ^ 2) →
      ∃ u_out u_in : E, Tendsto u atTop (nhds u_out) ∧ Tendsto u atBot (nhds u_in) ∧
        (∀ τ, 0 ≤ τ → ‖u τ - u_out‖ ≤ C / (1 + τ)) ∧ (∀ τ, 0 ≤ τ → ‖u (-τ) - u_in‖ ≤ C / (1 + τ))) :=
  ⟨fun c s ω₁ ω₂ hs hc => Proofs.sec6_ordered_depth_exponent c s ω₁ ω₂ hs hc,
   fun m h e₁ e₂ hh hsum he₁ he₂ => Proofs.sec6_energy_window_containment m h e₁ e₂ hh hsum he₁ he₂,
   fun u u' C hC hd hi hb => Proofs.sec6_cook_norm_convergence u u' C hC hd hi hb⟩

/-- Section 6.1 & 6.4: Exact on-shell subthreshold boost `boostKSub`, `μ`-a.e. intrinsic 4-fold Cauchy substitution
`cauchySub4`, and `P`-continuous Euclidean subthreshold density for measurable `Uj_dens` with the axis bound of Lemma 3.1. -/
theorem sec6_subthreshold_boost_and_cauchy :
    (∀ (m z : ℝ) (P e : Vec2), 0 < m → 0 < z → z < 2 * m → norm2 P < z → onUnitCircle e →
      let w := Real.sqrt (z ^ 2 - normSq2 P); let κ := Real.sqrt (m ^ 2 - w ^ 2 / 4); let d := dot2 P e; let k := boostKSub m z P e
      comegaPlus m P k = ((z / 2 : ℝ) : ℂ) + Complex.I * ((κ * d / w : ℝ) : ℂ) ∧
      comegaMinus m P k = ((z / 2 : ℝ) : ℂ) - Complex.I * ((κ * d / w : ℝ) : ℂ) ∧
      comegaPlus m P k + comegaMinus m P k = (z : ℂ)) ∧
    (∀ {Q : Type} [MeasurableSpace Q] (μ : Measure Q) (R : ℝ), 0 ≤ R →
      ∀ (ρ₁ ρ₂ : Q → CVec2 → CVec2 → ℂ) (φ : Q → ℂ) (k k' : Q → CVec2),
      (∀ ζ₁ ζ₂ ζ₃ ζ₄ : ℂ, ‖ζ₁‖ = R → ‖ζ₂‖ = R → ‖ζ₃‖ = R → ‖ζ₄‖ = R →
        (fun q => ρ₁ q (ζ₁, ζ₂) (ζ₃, ζ₄)) =ᵐ[μ] (fun q => ρ₂ q (ζ₁, ζ₂) (ζ₃, ζ₄))) →
      cauchySub4 μ R ρ₁ φ k k' = cauchySub4 μ R ρ₂ φ k k') ∧
    (∀ (m M_src C_U s s' : ℝ), 0 < m → 2 * m < M_src → 0 < C_U →
      ∀ (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ), AEStronglyMeasurable Uj_dens volume →
      (∀ (u : Vec3 × Vec3 × Vec3) (v : Vec3), normSq3 v = 1 → let x := fourVec0 u; let g := projGaps v x
        |Uj_dens u| ≤ C_U * (1 + fourDiam x) ^ 2 * Real.exp (-M_src * (g.1 + g.2.2) - 2 * m * g.2.1)) →
      ∀ (z : ℝ) (e : Vec2), 0 < z → z < 2 * m → onUnitCircle e →
        ∃ r_sub : ℝ, 0 < r_sub ∧ r_sub ≤ z / 2 ∧
          ContinuousOn (fun P : Vec2 => lszDoubleADensity m s s'
            (fun _ P u v k k' => JSliceEuclidean z P k k' Uj_dens u v)
            (z : ℂ) P (boostKSub m z P e) (boostKSub m z P e)) (ball2 r_sub) ∧
          lszDoubleADensity m s s' (fun _ P u v k k' => JSliceEuclidean z P k k' Uj_dens u v)
            (z : ℂ) (0, 0) (boostKSub m z (0, 0) e) (boostKSub m z (0, 0) e) =
            (1 / (16 * ((z / 2 : ℝ) : ℂ) ^ 4)) * (intJConcrete m z e Uj_dens : ℂ)) :=
  ⟨fun m z P e hm hz0 hz2m hP he =>
    let h := Proofs.sec6_boostKSub_onshell m z P e hm hz0 hz2m hP he; ⟨h.1, h.2.1, h.2.2.1⟩,
   fun μ R hR ρ₁ ρ₂ φ k k' hae => Proofs.sec6_cauchySub4_congr_ae μ R hR ρ₁ ρ₂ φ k k' hae,
   fun m M_src C_U s s' hm hM hCU Uj_dens hmeas hdec z e hz0 hz2m he =>
    Proofs.sec6_subthreshold_euclidean_density_continuous m M_src C_U s s' hm hM hCU Uj_dens hmeas hdec z e hz0 hz2m he⟩

/-- Section 6.4: Existence of nonempty open sets of rest-frame directions disjoint modulo the antipodal map. -/
theorem sec6_disjoint_arcs_exist :
    ∃ U V : Set UnitCircle, IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧
      DisjointModAntipodal U V :=
  Proofs.sec6_disjoint_arcs_exist

/-- Independent inhabitation of all five base paper interface structures. -/
theorem interfaces_nonvacuous :
    Nonempty OddSpectrumSystem ∧
    Nonempty SourceDecaySystem ∧
    Nonempty FourCurrentSystem ∧
    Nonempty FixedDiskSystem ∧
    Nonempty LSZDoubleSystem :=
  Proofs.interfaces_nonvacuous

end IsingNontrivialScattering
