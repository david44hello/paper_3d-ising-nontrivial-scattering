-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec4FourCurrent
import IsingNontrivialScattering.Proofs.Sec4Group678Bridge
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.3: Hilbert-Space Semigroup Matrix Element Against `ursell4` of the Smeared Field

Proves the `T > 2c` identity (Section 6.3) expressing the tested spatial Fourier transform
`(2π)⁻⁶ ∫ f(P, k) conj g(P, k') Û_ψ(T, P; s, k; s', k') dP dk dk'` as the vacuum-subtracted
ordered Euclidean pair semigroup matrix element
`⟨Y s' c g, e^{-(T - 2c) H} Y s c f⟩ - crossedFourPoint S SL SP s s' c T f g`,
where `crossedFourPoint` is the explicit `σ ⊗ σ` two-particle spectral integral obtained from
`SP.hG_spec`, `SP.hpairE_inner`, `SP.hpairE_vac`, and `SP.hvac_supp`. -/

/-- Filter kernel `K_ψ = Q(-Δ) b` of the regularized spin field `ψ`. -/
noncomputable abbrev psiKernelOf (S : FourCurrentSystem) : Vec3 → ℝ := S.psiKernel

/-- The density of `ursell4` of the `ψ`-smeared field. -/
noncomputable abbrev UpsiDensOf (S : FourCurrentSystem) (u : Vec3 × Vec3 × Vec3) : ℝ := S.Upsi_dens u

/-- Euclidean Laplace–Fourier symbol of `K_ψ` at mass `λ` and spatial momentum `p`. -/
noncomputable def psiKernelHat (S : FourCurrentSystem) (lam : ℝ) (p : Vec2) : ℂ :=
  ∫ x : Vec3,
    Complex.exp (-((Real.sqrt (lam ^ 2 + normSq2 p) * x.1 : ℝ) : ℂ) -
      Complex.I * ((dot2 p x.2 : ℝ) : ℂ)) * (psiKernelOf S x : ℂ)

/-- Explicit `σ ⊗ σ` two-particle spectral integral representing the two crossed two-point
contractions in `S4_pair` for `T > 2c`. -/
noncomputable def crossedFourPoint
    (S : FourCurrentSystem) (SL : SourceSlabLimit S.source) (SP : SpinPairFieldLimit S SL)
    (s s' c T : ℝ) (f g : Vec2 × Vec2 → ℂ) : ℂ :=
  let _ := c
  ∫ lam₁ : ℝ, (∫ lam₂ : ℝ, (∫ p : Vec2 × Vec2,
    let ω₁ := Real.sqrt (lam₁ ^ 2 + normSq2 p.1)
    let ω₂ := Real.sqrt (lam₂ ^ 2 + normSq2 p.2)
    let P := add2 p.1 p.2
    let k := smul2 (1 / 2) (sub2 p.1 p.2)
    let K1 := psiKernelHat S lam₁ p.1
    let K2 := psiKernelHat S lam₂ p.2
    let w := (1 : ℂ) / (((2 * Real.pi) ^ 4 * 4 * ω₁ * ω₂ : ℝ) : ℂ)
    Complex.exp (-((T * (ω₁ + ω₂) : ℝ) : ℂ)) * w *
      (Complex.exp (-((((s + s') / 2) * (ω₁ - ω₂) : ℝ) : ℂ)) *
        starRingEnd ℂ K1 * starRingEnd ℂ K2 * K1 * K2 * starRingEnd ℂ (g (P, k)) * f (P, k) +
       Complex.exp (-((((s - s') / 2) * (ω₁ - ω₂) : ℝ) : ℂ)) *
        starRingEnd ℂ K1 * starRingEnd ℂ K2 * K1 * K2 * starRingEnd ℂ (g (P, neg2 k)) * f (P, k)))
    ∂SP.σ) ∂SP.σ

open scoped FourierTransform

/-! #### Linear changes of variables -/

private instance isAddHaar_vec2 : (volume : Measure Vec2).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

private instance isAddHaar_vec3 : (volume : Measure Vec3).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

private instance isAddHaar_vec2_two : (volume : Measure (Vec2 × Vec2)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

private instance isAddHaar_vec2_three : (volume : Measure (Vec2 × Vec2 × Vec2)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

private instance isAddHaar_vec2_four :
    (volume : Measure ((Vec2 × Vec2) × Vec2 × Vec2)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

private instance isAddHaar_vec3_two : (volume : Measure (Vec3 × Vec3)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

private instance isAddHaar_vec3_three : (volume : Measure (Vec3 × Vec3 × Vec3)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
private instance measurableAdd_vec3_three : MeasurableAdd₂ (Vec3 × Vec3 × Vec3) := inferInstance

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
private instance measurableAdd_vec3_four : MeasurableAdd₂ (Vec3 × Vec3 × Vec3 × Vec3) :=
  inferInstance

private instance isAddHaar_vec3_four :
    (volume : Measure (Vec3 × Vec3 × Vec3 × Vec3)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
private instance borelSpace_slice :
    BorelSpace ((Vec2 × Vec2 × Vec2) × (Vec3 × Vec3 × Vec3 × Vec3)) := Prod.borelSpace

private instance isAddHaar_slice :
    (volume : Measure ((Vec2 × Vec2 × Vec2) × (Vec3 × Vec3 × Vec3 × Vec3))).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- A continuous affine involution preserves Lebesgue measure. -/
private lemma measurePreserving_of_affine_involution {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
    [(volume : Measure V).IsAddHaarMeasure] (A : V → V) (hc : Continuous A)
    (hadd : ∀ x y, A (x + y) + A 0 = A x + A y) (hinv : ∀ x, A (A x) = x) :
    MeasurePreserving A volume volume := by
  let L₀ : V →+ V :=
    { toFun := fun x => A x - A 0
      map_zero' := sub_self _
      map_add' := fun x y => by
        rw [eq_sub_of_add_eq (hadd x y)]
        abel }
  let L : V →L[ℝ] V := L₀.toRealLinearMap (hc.sub continuous_const)
  have hL : ∀ x, L x = A x - A 0 := fun _ => rfl
  have hLL : (L : V →ₗ[ℝ] V) ∘ₗ (L : V →ₗ[ℝ] V) = LinearMap.id := by
    ext x
    have h := hadd (A x - A 0) (A 0)
    rw [sub_add_cancel, hinv, hinv, add_zero] at h
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hL, LinearMap.id_apply]
    rw [← h, add_sub_cancel_right]
  have hdet : LinearMap.det (L : V →ₗ[ℝ] V) * LinearMap.det (L : V →ₗ[ℝ] V) = 1 := by
    rw [← LinearMap.det_comp, hLL, LinearMap.det_id]
  have hne : LinearMap.det (L : V →ₗ[ℝ] V) ≠ 0 := fun h0 => by simp [h0] at hdet
  have habs : |(LinearMap.det (L : V →ₗ[ℝ] V))⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.mp hdet with h1 | h1 <;> simp [h1]
  have hmap : MeasurePreserving L volume volume := by
    refine ⟨L.continuous.measurable, ?_⟩
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure V) hne
    rw [habs, ENNReal.ofReal_one, one_smul] at h
    exact h
  have hA : A = (fun x => x + A 0) ∘ L := by
    ext x
    simp [hL]
  rw [hA]
  exact (measurePreserving_add_right volume (A 0)).comp hmap

/-! #### Fourier transforms of smooth compactly supported functions in angular normalisation -/

section FourierTransfer

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasureSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W]
  [BorelSpace W]

/-- The Fourier integral of a smooth compactly supported function is a Schwartz function. -/
private lemma exists_schwartz_fourier (e e' : V ≃L[ℝ] W)
    (he : MeasurePreserving e volume volume) (B : V → V → ℝ)
    (hB : ∀ q y, inner ℝ (e q) (e' y) = B q y)
    (φ : V → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∃ Φ : SchwartzMap V ℂ, ∀ y, Φ y = ∫ q, φ q * Complex.exp (Complex.I * ((B q y : ℝ) : ℂ)) := by
  have hpi : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  have hsm : ContDiff ℝ ∞ (φ ∘ e.symm) := hφ.comp e.symm.contDiff
  have hcs : HasCompactSupport (φ ∘ e.symm) := hφc.comp_homeomorph e.symm.toHomeomorph
  let ψ : SchwartzMap W ℂ := hcs.toSchwartzMap hsm
  let sc : W ≃L[ℝ] W := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ hpi)
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (e'.trans sc) (𝓕⁻ ψ), fun y => ?_⟩
  have hsc : (e'.trans sc) y = (2 * Real.pi)⁻¹ • e' y := rfl
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, hsc,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
    ← he.integral_comp e.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have hψ : ψ (e q) = φ q := by
    change φ (e.symm (e q)) = φ q
    rw [e.symm_apply_apply]
  simp only [hψ, inner_smul_right, hB, smul_eq_mul]
  rw [mul_comm]
  congr 2
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- Fourier inversion in angular normalisation for a continuous integrable function whose
Fourier integral is integrable. -/
private lemma fourier_inversion_angular (e e' : V ≃L[ℝ] W)
    (he : MeasurePreserving e volume volume) (he' : MeasurePreserving e' volume volume)
    (B : V → V → ℝ) (hB : ∀ q y, inner ℝ (e q) (e' y) = B q y)
    (φ : V → ℂ) (hφ : Continuous φ) (hφi : Integrable φ)
    (hint : Integrable (fun y => ∫ q, φ q * Complex.exp (Complex.I * ((B q y : ℝ) : ℂ))))
    (p : V) :
    ∫ y, (∫ q, φ q * Complex.exp (Complex.I * ((B q y : ℝ) : ℂ))) *
      Complex.exp (-(Complex.I * ((B p y : ℝ) : ℂ))) =
      (2 * Real.pi : ℂ) ^ (Module.finrank ℝ W) * φ p := by
  have hpi0 : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set ψ : W → ℂ := φ ∘ e.symm with hψ_def
  have hψe : ∀ q, ψ (e q) = φ q := fun q => by
    simp only [hψ_def, Function.comp_apply, e.symm_apply_apply]
  have hψc : Continuous ψ := hφ.comp e.symm.continuous
  have hψi : Integrable ψ := by
    refine (he.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mp ?_
    refine hφi.congr (Eventually.of_forall fun q => ?_)
    exact (hψe q).symm
  set Φ : V → ℂ := fun y => ∫ q, φ q * Complex.exp (Complex.I * ((B q y : ℝ) : ℂ)) with hΦ_def
  have hinvF : ∀ w : W, 𝓕⁻ ψ w = Φ (e'.symm ((2 * Real.pi) • w)) := fun w => by
    rw [Real.fourierInv_eq', ← he.integral_comp e.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [hψe, ← hB, e'.apply_symm_apply, inner_smul_right, smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hg : Integrable (fun w : W => Φ (e'.symm w)) := by
    refine (he'.integrable_comp_emb e'.toHomeomorph.measurableEmbedding).mp ?_
    refine hint.congr (Eventually.of_forall fun y => ?_)
    simp only [Function.comp_apply, e'.symm_apply_apply, hΦ_def]
  have hinvF_int : Integrable (𝓕⁻ ψ) := by
    have h : 𝓕⁻ ψ = fun w : W => Φ (e'.symm ((2 * Real.pi) • w)) := funext hinvF
    rw [h]
    exact hg.comp_smul hpi0.ne'
  have hF_int : Integrable (𝓕 ψ) := by
    have h : 𝓕 ψ = fun w : W => 𝓕⁻ ψ (-w) := by
      ext w
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [h]
    exact hinvF_int.comp_neg
  have hmain := congrFun (hψc.fourier_fourierInv_eq hψi hF_int) (e p)
  rw [hψe, Real.fourier_eq'] at hmain
  rw [← hmain]
  have hscale := Measure.integral_comp_smul (volume : Measure W)
    (fun w : W => Φ (e'.symm w) * Complex.exp (-(Complex.I * ((inner ℝ (e p) w : ℝ) : ℂ))))
    (2 * Real.pi)
  have hlhs : ∫ y, Φ y * Complex.exp (-(Complex.I * ((B p y : ℝ) : ℂ))) =
      ∫ w : W, Φ (e'.symm w) * Complex.exp (-(Complex.I * ((inner ℝ (e p) w : ℝ) : ℂ))) := by
    rw [← he'.integral_comp e'.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [e'.symm_apply_apply, hB]
  have hrhs : ∫ v : W, Complex.exp (((-2 * Real.pi * inner ℝ v (e p) : ℝ) : ℂ) * Complex.I) •
        𝓕⁻ ψ v =
      ∫ w : W, Φ (e'.symm ((2 * Real.pi) • w)) *
        Complex.exp (-(Complex.I * ((inner ℝ (e p) ((2 * Real.pi) • w) : ℝ) : ℂ))) := by
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hinvF, smul_eq_mul, inner_smul_right, real_inner_comm (e p) w]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  rw [hlhs, hrhs, hscale, abs_of_nonneg (by positivity), Complex.real_smul, ← mul_assoc]
  push_cast
  rw [mul_inv_cancel₀ (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi')), one_mul]

end FourierTransfer

/-! #### Smearing a smooth compactly supported kernel along an affine subspace -/

section Smearing

set_option maxSynthPendingDepth 3

variable {Y V : Type} [NormedAddCommGroup Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] {μ : Measure Y}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- Integrand of the smeared kernel is dominated by a multiple of the density. -/
private lemma smear_integrable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℂ →L[ℝ] E →L[ℝ] F)
    (φ : Y → ℂ) (hφc : Continuous φ) (hφ : Integrable φ μ) (ι : Y → V) (hι : Continuous ι)
    (g : V → E) (hg : Continuous g) (hgs : HasCompactSupport g) (x : V) :
    Integrable (fun y => L (φ y) (g (x - ι y))) μ := by
  obtain ⟨M, hM⟩ := hgs.exists_bound_of_continuous hg
  refine (hφ.norm.const_mul (‖L‖ * M)).mono' ?_ (Eventually.of_forall fun y => ?_)
  · have h1 : Continuous fun y => L (φ y) := L.continuous.comp hφc
    exact (h1.clm_apply (hg.comp (continuous_const.sub hι))).aestronglyMeasurable
  · calc ‖L (φ y) (g (x - ι y))‖ ≤ ‖L‖ * ‖φ y‖ * ‖g (x - ι y)‖ := L.le_opNorm₂ _ _
      _ ≤ ‖L‖ * ‖φ y‖ * M := by gcongr; exact hM _
      _ = ‖L‖ * M * ‖φ y‖ := by ring

/-- Differentiation of the smeared kernel falls on the kernel. -/
private lemma smear_hasFDerivAt {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℂ →L[ℝ] E →L[ℝ] F)
    (φ : Y → ℂ) (hφc : Continuous φ) (hφ : Integrable φ μ) (ι : Y → V) (hι : Continuous ι)
    (g : V → E) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) (x : V) :
    HasFDerivAt (fun x => ∫ y, L (φ y) (g (x - ι y)) ∂μ)
      (∫ y, L.precompR V (φ y) (fderiv ℝ g (x - ι y)) ∂μ) x := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hdc : Continuous (fderiv ℝ g) := hg1.continuous_fderiv one_ne_zero
  have hds : HasCompactSupport (fderiv ℝ g) := hgs.fderiv ℝ
  obtain ⟨M, hM⟩ := hds.exists_bound_of_continuous hdc
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
    (bound := fun y => ‖L.precompR V‖ * M * ‖φ y‖)
    (F' := fun z y => L.precompR V (φ y) (fderiv ℝ g (z - ι y))) Filter.univ_mem
    (Eventually.of_forall fun z =>
      (smear_integrable L φ hφc hφ ι hι g hg.continuous hgs z).aestronglyMeasurable)
    (smear_integrable L φ hφc hφ ι hι g hg.continuous hgs x)
    (smear_integrable (L.precompR V) φ hφc hφ ι hι _ hdc hds x).aestronglyMeasurable
    (Eventually.of_forall fun y z _ => ?_) (hφ.norm.const_mul _)
    (Eventually.of_forall fun y z _ => ?_)
  · calc ‖L.precompR V (φ y) (fderiv ℝ g (z - ι y))‖
        ≤ ‖L.precompR V‖ * ‖φ y‖ * ‖fderiv ℝ g (z - ι y)‖ :=
          (L.precompR V).le_opNorm₂ _ _
      _ ≤ ‖L.precompR V‖ * ‖φ y‖ * M := by gcongr; exact hM _
      _ = ‖L.precompR V‖ * M * ‖φ y‖ := by ring
  · have h1 : HasFDerivAt (fun z : V => g (z - ι y)) (fderiv ℝ g (z - ι y)) z := by
      have h2 : HasFDerivAt g (fderiv ℝ g (z - ι y)) (z - ι y) :=
        (hg1.differentiable one_ne_zero).differentiableAt.hasFDerivAt
      have h3 : HasFDerivAt (fun z : V => z - ι y) (ContinuousLinearMap.id ℝ V) z :=
        (hasFDerivAt_id z).sub_const _
      exact h2.comp z h3
    exact (L (φ y)).hasFDerivAt.comp z h1

/-- Smearing a smooth compactly supported kernel against a density with finite polynomial moments
gives a smooth function with rapidly decaying derivatives of every order. -/
private lemma smear_smooth_decay (φ : Y → ℂ) (hφc : Continuous φ)
    (hφ : ∀ k : ℕ, Integrable (fun y => ‖y‖ ^ k * ‖φ y‖) μ) (ι : Y → V) (hι : Continuous ι)
    (hιb : ∃ R : ℝ, 0 ≤ R ∧ ∀ y, ‖ι y‖ ≤ R + ‖y‖) (n : ℕ) :
    ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F] (L : ℂ →L[ℝ] E →L[ℝ] F) (g : V → E), ContDiff ℝ ∞ g →
      HasCompactSupport g →
      ContDiff ℝ n (fun x => ∫ y, L (φ y) (g (x - ι y)) ∂μ) ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ x,
        ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => ∫ y, L (φ y) (g (x - ι y)) ∂μ) x‖ ≤ C := by
  have hφ0 : Integrable φ μ := by
    have h := hφ 0
    simp only [pow_zero, one_mul] at h
    exact (integrable_norm_iff hφc.aestronglyMeasurable).mp h
  induction n with
  | zero =>
    intro E F _ _ _ _ L g hg hgs
    refine ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (smear_hasFDerivAt L φ hφc hφ0 ι hι g hg hgs x).continuousAt), fun k => ?_⟩
    obtain ⟨M, hM⟩ := hgs.exists_bound_of_continuous hg.continuous
    obtain ⟨ρ, hρ⟩ := hgs.isCompact.isBounded.exists_norm_le
    obtain ⟨R, hR, hιR⟩ := hιb
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    set A : ℝ := |ρ| + R with hA
    have hA0 : 0 ≤ A := by positivity
    refine ⟨∫ y, ‖L‖ * M * (2 ^ (k - 1) * (A ^ k * ‖φ y‖ + ‖y‖ ^ k * ‖φ y‖)) ∂μ, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    have hdom : Integrable (fun y => ‖L‖ * M * (2 ^ (k - 1) *
        (A ^ k * ‖φ y‖ + ‖y‖ ^ k * ‖φ y‖))) μ :=
      (((hφ0.norm.const_mul _).add (hφ k)).const_mul _).const_mul _
    calc ‖x‖ ^ k * ‖∫ y, L (φ y) (g (x - ι y)) ∂μ‖
        ≤ ‖x‖ ^ k * ∫ y, ‖L (φ y) (g (x - ι y))‖ ∂μ := by
          gcongr; exact norm_integral_le_integral_norm _
      _ = ∫ y, ‖x‖ ^ k * ‖L (φ y) (g (x - ι y))‖ ∂μ := (integral_const_mul _ _).symm
      _ ≤ _ := by
          refine integral_mono
            ((smear_integrable L φ hφc hφ0 ι hι g hg.continuous hgs x).norm.const_mul _) hdom
            fun y => ?_
          by_cases hz : g (x - ι y) = 0
          · simp only [hz, map_zero, norm_zero, mul_zero]
            positivity
          · have hmem : x - ι y ∈ tsupport g := subset_tsupport _ hz
            have hxn : ‖x‖ ≤ A + ‖y‖ := by
              calc ‖x‖ = ‖(x - ι y) + ι y‖ := by rw [sub_add_cancel]
                _ ≤ ‖x - ι y‖ + ‖ι y‖ := norm_add_le _ _
                _ ≤ |ρ| + (R + ‖y‖) := add_le_add ((hρ _ hmem).trans (le_abs_self ρ)) (hιR y)
                _ = A + ‖y‖ := by rw [hA]; ring
            have hpow : ‖x‖ ^ k ≤ 2 ^ (k - 1) * (A ^ k + ‖y‖ ^ k) :=
              (pow_le_pow_left₀ (norm_nonneg _) hxn k).trans (add_pow_le hA0 (norm_nonneg _) k)
            calc ‖x‖ ^ k * ‖L (φ y) (g (x - ι y))‖
                ≤ (2 ^ (k - 1) * (A ^ k + ‖y‖ ^ k)) * (‖L‖ * ‖φ y‖ * M) := by
                  gcongr
                  exact (L.le_opNorm₂ _ _).trans (by gcongr; exact hM _)
              _ = _ := by ring
  | succ n ih =>
    intro E F _ _ _ _ L g hg hgs
    have hfd : fderiv ℝ (fun x => ∫ y, L (φ y) (g (x - ι y)) ∂μ) =
        fun x => ∫ y, L.precompR V (φ y) (fderiv ℝ g (x - ι y)) ∂μ :=
      funext fun x => (smear_hasFDerivAt L φ hφc hφ0 ι hι g hg hgs x).fderiv
    have hdg : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    obtain ⟨h1, h2⟩ := ih (L.precompR V) (fderiv ℝ g) hdg (hgs.fderiv ℝ)
    refine ⟨?_, fun k => ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun x => (smear_hasFDerivAt L φ hφc hφ0 ι hι g hg hgs x).differentiableAt,
        fun h => absurd h (by simp), ?_⟩
      rw [hfd]
      exact h1
    · obtain ⟨C, hC⟩ := h2 k
      refine ⟨C, fun x => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, hfd]
      exact hC x

end Smearing

/-! #### The filter kernel: smoothness, support and reflection symmetries -/

private lemma partial3_eq_fderiv {g : Vec3 → ℝ} (hg : ContDiff ℝ ∞ g) :
    partial3_1 g = (fun x => fderiv ℝ g x (1, 0, 0)) ∧
    partial3_2 g = (fun x => fderiv ℝ g x (0, 1, 0)) ∧
    partial3_3 g = (fun x => fderiv ℝ g x (0, 0, 1)) := by
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩
  · have hline : HasDerivAt (fun s : ℝ => (s, x.2.1, x.2.2)) (1, 0, 0) x.1 :=
      (hasDerivAt_id x.1).prodMk ((hasDerivAt_const x.1 x.2.1).prodMk (hasDerivAt_const x.1 x.2.2))
    exact ((hgd x).hasFDerivAt.comp_hasDerivAt x.1 hline).deriv
  · have hline : HasDerivAt (fun s : ℝ => (x.1, s, x.2.2)) (0, 1, 0) x.2.1 :=
      (hasDerivAt_const x.2.1 x.1).prodMk
        ((hasDerivAt_id x.2.1).prodMk (hasDerivAt_const x.2.1 x.2.2))
    exact ((hgd x).hasFDerivAt.comp_hasDerivAt x.2.1 hline).deriv
  · have hline : HasDerivAt (fun s : ℝ => (x.1, x.2.1, s)) (0, 0, 1) x.2.2 :=
      (hasDerivAt_const x.2.2 x.1).prodMk
        ((hasDerivAt_const x.2.2 x.2.1).prodMk (hasDerivAt_id x.2.2))
    exact ((hgd x).hasFDerivAt.comp_hasDerivAt x.2.2 hline).deriv

private lemma partial3_smooth_tsupport {g : Vec3 → ℝ} (hg : ContDiff ℝ ∞ g) :
    (ContDiff ℝ ∞ (partial3_1 g) ∧ tsupport (partial3_1 g) ⊆ tsupport g) ∧
    (ContDiff ℝ ∞ (partial3_2 g) ∧ tsupport (partial3_2 g) ⊆ tsupport g) ∧
    (ContDiff ℝ ∞ (partial3_3 g) ∧ tsupport (partial3_3 g) ⊆ tsupport g) := by
  obtain ⟨h1, h2, h3⟩ := partial3_eq_fderiv hg
  have hdir : ∀ v : Vec3, ContDiff ℝ ∞ (fun x => fderiv ℝ g x v) ∧
      tsupport (fun x => fderiv ℝ g x v) ⊆ tsupport g := fun v =>
    ⟨(hg.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const,
      tsupport_fderiv_apply_subset ℝ v⟩
  rw [h1, h2, h3]
  exact ⟨hdir _, hdir _, hdir _⟩

private lemma filterOpList_smooth_tsupport' (m : ℝ) (ls : List ℝ) {g : Vec3 → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (filterOpList m ls g) ∧ tsupport (filterOpList m ls g) ⊆ tsupport g := by
  induction ls with
  | nil => exact ⟨hg, subset_rfl⟩
  | cons l tl ih =>
    obtain ⟨hsm, hsupp⟩ := ih
    obtain ⟨h1, h2, h3⟩ := partial3_smooth_tsupport hsm
    have h11 := (partial3_smooth_tsupport h1.1).1
    have h22 := (partial3_smooth_tsupport h2.1).2.1
    have h33 := (partial3_smooth_tsupport h3.1).2.2
    have hlap : ContDiff ℝ ∞ (lap3 (filterOpList m tl g)) := (h11.1.add h22.1).add h33.1
    have hlaps : tsupport (lap3 (filterOpList m tl g)) ⊆ tsupport (filterOpList m tl g) :=
      (tsupport_add _ _).trans (Set.union_subset
        ((tsupport_add _ _).trans (Set.union_subset (h11.2.trans h1.2) (h22.2.trans h2.2)))
        (h33.2.trans h3.2))
    have hstep : filterOpList m (l :: tl) g = fun x =>
        -(l ^ 2 - m ^ 2)⁻¹ * lap3 (filterOpList m tl g) x +
          (l ^ 2 / (l ^ 2 - m ^ 2)) * filterOpList m tl g x := funext fun x => by
      change (-lap3 (filterOpList m tl g) x + l ^ 2 * filterOpList m tl g x) / (l ^ 2 - m ^ 2) = _
      ring
    rw [hstep]
    refine ⟨(contDiff_const.mul hlap).add (contDiff_const.mul hsm), ?_⟩
    exact (tsupport_add _ _).trans (Set.union_subset
      ((tsupport_mul_subset_right.trans hlaps).trans hsupp) (tsupport_mul_subset_right.trans hsupp))

private lemma deriv_comp_mul_real (c : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    deriv (fun s => F (c * s)) x = c * deriv F (c * x) := by
  rw [← smul_eq_mul]
  exact deriv_comp_mul_left c F x

private lemma deriv_sign_mul_comp (c : ℝ) (hc : c * c = 1) (F : ℝ → ℝ) (x : ℝ) :
    deriv (fun s => c * F (c * s)) x = deriv F (c * x) := by
  rw [deriv_const_mul_field, deriv_comp_mul_real, ← mul_assoc, hc, one_mul]

/-- Coordinate sign changes. -/
private def signFlip3 (ε : ℝ × ℝ × ℝ) (x : Vec3) : Vec3 :=
  (ε.1 * x.1, ε.2.1 * x.2.1, ε.2.2 * x.2.2)

/-- The iterated filter preserves invariance under coordinate sign changes. -/
private lemma filterOpList_signFlip3 (m : ℝ) (ls : List ℝ) {g : Vec3 → ℝ} {ε : ℝ × ℝ × ℝ}
    (h1 : ε.1 * ε.1 = 1) (h2 : ε.2.1 * ε.2.1 = 1) (h3 : ε.2.2 * ε.2.2 = 1)
    (hg : ∀ x, g (signFlip3 ε x) = g x) (x : Vec3) :
    filterOpList m ls g (signFlip3 ε x) = filterOpList m ls g x := by
  induction ls generalizing x with
  | nil => exact hg x
  | cons l tl ih =>
    set f := filterOpList m tl g with hf
    have hd1 : ∀ y, partial3_1 f y = ε.1 * partial3_1 f (signFlip3 ε y) := fun y => by
      have h : (fun s : ℝ => f (s, y.2.1, y.2.2)) =
          fun s => (fun r => f (r, ε.2.1 * y.2.1, ε.2.2 * y.2.2)) (ε.1 * s) :=
        funext fun s => (ih (s, y.2.1, y.2.2)).symm
      simp only [partial3_1]
      rw [h]
      exact deriv_comp_mul_real ε.1 (fun r => f (r, ε.2.1 * y.2.1, ε.2.2 * y.2.2)) y.1
    have hd2 : ∀ y, partial3_2 f y = ε.2.1 * partial3_2 f (signFlip3 ε y) := fun y => by
      have h : (fun s : ℝ => f (y.1, s, y.2.2)) =
          fun s => (fun r => f (ε.1 * y.1, r, ε.2.2 * y.2.2)) (ε.2.1 * s) :=
        funext fun s => (ih (y.1, s, y.2.2)).symm
      simp only [partial3_2]
      rw [h]
      exact deriv_comp_mul_real ε.2.1 (fun r => f (ε.1 * y.1, r, ε.2.2 * y.2.2)) y.2.1
    have hd3 : ∀ y, partial3_3 f y = ε.2.2 * partial3_3 f (signFlip3 ε y) := fun y => by
      have h : (fun s : ℝ => f (y.1, y.2.1, s)) =
          fun s => (fun r => f (ε.1 * y.1, ε.2.1 * y.2.1, r)) (ε.2.2 * s) :=
        funext fun s => (ih (y.1, y.2.1, s)).symm
      simp only [partial3_3]
      rw [h]
      exact deriv_comp_mul_real ε.2.2 (fun r => f (ε.1 * y.1, ε.2.1 * y.2.1, r)) y.2.2
    have hdd1 : partial3_1 (partial3_1 f) x = partial3_1 (partial3_1 f) (signFlip3 ε x) := by
      have h : (fun s : ℝ => partial3_1 f (s, x.2.1, x.2.2)) =
          fun s => ε.1 * (fun r => partial3_1 f (r, ε.2.1 * x.2.1, ε.2.2 * x.2.2)) (ε.1 * s) :=
        funext fun s => hd1 (s, x.2.1, x.2.2)
      change deriv (fun s : ℝ => partial3_1 f (s, x.2.1, x.2.2)) x.1 = _
      rw [h]
      exact deriv_sign_mul_comp ε.1 h1 (fun r => partial3_1 f (r, ε.2.1 * x.2.1, ε.2.2 * x.2.2)) x.1
    have hdd2 : partial3_2 (partial3_2 f) x = partial3_2 (partial3_2 f) (signFlip3 ε x) := by
      have h : (fun s : ℝ => partial3_2 f (x.1, s, x.2.2)) =
          fun s => ε.2.1 * (fun r => partial3_2 f (ε.1 * x.1, r, ε.2.2 * x.2.2)) (ε.2.1 * s) :=
        funext fun s => hd2 (x.1, s, x.2.2)
      change deriv (fun s : ℝ => partial3_2 f (x.1, s, x.2.2)) x.2.1 = _
      rw [h]
      exact deriv_sign_mul_comp ε.2.1 h2 (fun r => partial3_2 f (ε.1 * x.1, r, ε.2.2 * x.2.2)) x.2.1
    have hdd3 : partial3_3 (partial3_3 f) x = partial3_3 (partial3_3 f) (signFlip3 ε x) := by
      have h : (fun s : ℝ => partial3_3 f (x.1, x.2.1, s)) =
          fun s => ε.2.2 * (fun r => partial3_3 f (ε.1 * x.1, ε.2.1 * x.2.1, r)) (ε.2.2 * s) :=
        funext fun s => hd3 (x.1, x.2.1, s)
      change deriv (fun s : ℝ => partial3_3 f (x.1, x.2.1, s)) x.2.2 = _
      rw [h]
      exact deriv_sign_mul_comp ε.2.2 h3 (fun r => partial3_3 f (ε.1 * x.1, ε.2.1 * x.2.1, r)) x.2.2
    change filterStepOp m l f (signFlip3 ε x) = filterStepOp m l f x
    simp only [filterStepOp, lap3]
    rw [ih, ← hdd1, ← hdd2, ← hdd3]

/-- Smoothness, support radius and reflection symmetries of the filter kernel. -/
private lemma psiKernelOf_props (S : FourCurrentSystem) :
    ContDiff ℝ ∞ (psiKernelOf S) ∧ HasCompactSupport (psiKernelOf S) ∧
    (∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ < 1 ∧ ∀ x, psiKernelOf S x ≠ 0 → |x.1| ≤ r₀) ∧
    (∀ x : Vec3, psiKernelOf S (-x.1, -x.2.1, -x.2.2) = psiKernelOf S x) ∧
    (∀ x : Vec3, psiKernelOf S (x.1, -x.2.1, -x.2.2) = psiKernelOf S x) := by
  obtain ⟨hsm, hsupp⟩ := filterOpList_smooth_tsupport' S.m S.oddMasses.toList S.hb_sm
  have hcs : HasCompactSupport (psiKernelOf S) :=
    S.hb_supp.of_isClosed_subset (isClosed_tsupport _) hsupp
  have hsymm : ∀ ε : ℝ × ℝ × ℝ, ε.1 * ε.1 = 1 → ε.2.1 * ε.2.1 = 1 → ε.2.2 * ε.2.2 = 1 →
      ∀ x, psiKernelOf S (signFlip3 ε x) = psiKernelOf S x := fun ε h1 h2 h3 x => by
    refine filterOpList_signFlip3 S.m _ h1 h2 h3 (fun y => ?_) x
    obtain ⟨gr, hgr⟩ := S.hb_radial
    rw [hgr, hgr]
    congr 1
    simp only [norm3, normSq3, dot3, signFlip3]
    congr 1
    linear_combination y.1 * y.1 * h1 + y.2.1 * y.2.1 * h2 + y.2.2 * y.2.2 * h3
  refine ⟨hsm, hcs, ?_, fun x => ?_, fun x => ?_⟩
  · rcases (tsupport (psiKernelOf S)).eq_empty_or_nonempty with he | hne
    · refine ⟨0, le_rfl, zero_lt_one, fun x hx => ?_⟩
      have := subset_tsupport _ hx
      rw [he] at this
      exact this.elim
    · obtain ⟨x₀, hx₀, hmax⟩ := hcs.isCompact.exists_isMaxOn hne
        (f := fun x : Vec3 => |x.1|) (by fun_prop)
      refine ⟨|x₀.1|, abs_nonneg _, ?_, fun x hx => hmax (subset_tsupport _ hx)⟩
      have h1 : norm3 x₀ < 1 := S.hb_ball (hsupp hx₀)
      refine lt_of_le_of_lt ?_ h1
      refine Real.abs_le_sqrt ?_
      simp only [normSq3, dot3]
      nlinarith [mul_self_nonneg x₀.2.1, mul_self_nonneg x₀.2.2]
  · have h := hsymm (-1, -1, -1) (by norm_num) (by norm_num) (by norm_num) x
    simpa only [signFlip3, neg_mul, one_mul] using h
  · have h := hsymm (1, -1, -1) (by norm_num) (by norm_num) (by norm_num) x
    simpa only [signFlip3, neg_mul, one_mul] using h

/-! #### Smearing the truncated density: domination, measurability and fixed-time slices -/

/-- Integrand of `smearedUrsell4`. -/
private def smearIntegrand (K : Vec3 → ℝ) (D : Vec3 × Vec3 × Vec3 → ℝ)
    (u : Vec3 × Vec3 × Vec3) (v : Vec3 × Vec3 × Vec3 × Vec3) : ℝ :=
  K v.1 * K v.2.1 * K v.2.2.1 * K v.2.2.2 *
    (-2 * D (sub3 (sub3 u.1 v.1) (neg3 v.2.2.2), sub3 (sub3 u.2.1 v.2.1) (neg3 v.2.2.2),
      sub3 (sub3 u.2.2 v.2.2.1) (neg3 v.2.2.2)))

private lemma sub3_sub3_neg3 (a b d : Vec3) : sub3 (sub3 a b) (neg3 d) = a - b + d := by
  ext <;> simp [sub3, neg3]

/-- Shear `v ↦ (u₁ - v₁ + v₄, u₂ - v₂ + v₄, u₃ - v₃ + v₄, v₄)`. -/
private def smearShear (u : Vec3 × Vec3 × Vec3) (v : Vec3 × Vec3 × Vec3 × Vec3) :
    Vec3 × Vec3 × Vec3 × Vec3 :=
  (u.1 - v.1 + v.2.2.2, u.2.1 - v.2.1 + v.2.2.2, u.2.2 - v.2.2.1 + v.2.2.2, v.2.2.2)

private lemma smearShear_involutive (u : Vec3 × Vec3 × Vec3) (v : Vec3 × Vec3 × Vec3 × Vec3) :
    smearShear u (smearShear u v) = v := by
  ext <;> simp only [smearShear, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub] <;> ring

private lemma measurePreserving_smearShear (u : Vec3 × Vec3 × Vec3) :
    MeasurePreserving (smearShear u) volume volume := by
  refine measurePreserving_of_affine_involution _ ?_ (fun x y => ?_)
    (smearShear_involutive u)
  · unfold smearShear; fun_prop
  · ext <;> simp [smearShear] <;> ring

private lemma measurePreserving_assoc4 : MeasurePreserving
    (fun d : Vec3 × Vec3 × Vec3 × Vec3 => ((d.1, d.2.1, d.2.2.1), d.2.2.2)) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (Vec3 × Vec3) × Vec3 ≃ᵐ _).symm
      volume volume := volume_preserving_prodAssoc.symm _
  have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc : (Vec3 × (Vec3 × Vec3)) × Vec3 ≃ᵐ _).symm
      volume volume := volume_preserving_prodAssoc.symm _
  exact h2.comp ((MeasurePreserving.id volume).prod h1)

private lemma integrable_density_tail {D : Vec3 × Vec3 × Vec3 → ℝ} (hD : Integrable D)
    {κ : Vec3 → ℝ} (hκ : Integrable κ) :
    Integrable (fun d : Vec3 × Vec3 × Vec3 × Vec3 =>
      |D (d.1, d.2.1, d.2.2.1)| * |κ d.2.2.2|) := by
  have h := hD.abs.mul_prod hκ.abs
  exact measurePreserving_assoc4.integrable_comp_of_integrable h

private lemma measurable_smearIntegrand {K : Vec3 → ℝ} (hK : Continuous K)
    {D : Vec3 × Vec3 × Vec3 → ℝ} (hD : Measurable D) :
    Measurable (fun q : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) =>
      smearIntegrand K D q.1 q.2) := by
  have harg : Measurable (fun q : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) =>
      (q.1.1 - q.2.1 + q.2.2.2.2, q.1.2.1 - q.2.2.1 + q.2.2.2.2,
        q.1.2.2 - q.2.2.2.1 + q.2.2.2.2)) := by fun_prop
  have hDm := hD.comp harg
  have hKm := hK.measurable
  simp only [smearIntegrand, sub3_sub3_neg3]
  simp only [Function.comp_def] at hDm
  fun_prop

private lemma abs_smearIntegrand_le {K : Vec3 → ℝ} {M : ℝ} (hM : ∀ x, |K x| ≤ M)
    (D : Vec3 × Vec3 × Vec3 → ℝ) (u : Vec3 × Vec3 × Vec3) (v : Vec3 × Vec3 × Vec3 × Vec3) :
    |smearIntegrand K D u v| ≤ 2 * M ^ 3 *
      (|D ((smearShear u v).1, (smearShear u v).2.1, (smearShear u v).2.2.1)| *
        |K (smearShear u v).2.2.2|) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  simp only [smearIntegrand, sub3_sub3_neg3, smearShear, abs_mul]
  rw [abs_neg, abs_two]
  calc _ ≤ M * M * M * |K v.2.2.2| *
        (2 * |D (u.1 - v.1 + v.2.2.2, u.2.1 - v.2.1 + v.2.2.2, u.2.2 - v.2.2.1 + v.2.2.2)|) := by
        gcongr <;> exact hM _
    _ = _ := by ring

/-- The smearing integrand is integrable with a bound uniform in the external point. -/
private lemma smearIntegrand_uniform {K : Vec3 → ℝ} (hK : Continuous K) (hKs : HasCompactSupport K)
    {D : Vec3 × Vec3 × Vec3 → ℝ} (hDm : Measurable D) (hD : Integrable D) :
    ∃ C : ℝ, ∀ u, Integrable (smearIntegrand K D u) ∧ ∫ v, |smearIntegrand K D u v| ≤ C := by
  obtain ⟨M, hM⟩ := hKs.exists_bound_of_continuous hK
  have hT := (integrable_density_tail hD (hK.integrable_of_hasCompactSupport hKs)).const_mul
    (2 * M ^ 3)
  refine ⟨∫ d : Vec3 × Vec3 × Vec3 × Vec3, 2 * M ^ 3 * (|D (d.1, d.2.1, d.2.2.1)| * |K d.2.2.2|),
    fun u => ?_⟩
  have hTu := (measurePreserving_smearShear u).integrable_comp_of_integrable hT
  have hbd := fun v => abs_smearIntegrand_le hM D u v
  have hmeas : Measurable (smearIntegrand K D u) :=
    (measurable_smearIntegrand hK hDm).comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (smearIntegrand K D u) :=
    hTu.mono' hmeas.aestronglyMeasurable (Eventually.of_forall hbd)
  refine ⟨hint, (integral_mono hint.abs hTu hbd).trans_eq ?_⟩
  have hmap := (measurePreserving_smearShear u).map_eq
  conv_rhs => rw [← hmap]
  rw [integral_map (measurePreserving_smearShear u).measurable.aemeasurable
    (by rw [hmap]; exact hT.aestronglyMeasurable)]
  rfl

private lemma measurable_smearedUrsell4 {K : Vec3 → ℝ} (hK : Continuous K)
    {D : Vec3 × Vec3 × Vec3 → ℝ} (hD : Measurable D) : Measurable (smearedUrsell4 K D) :=
  (measurable_smearIntegrand hK hD).stronglyMeasurable.integral_prod_right'.measurable

/-- Joint shear on spatial pair coordinates and smearing variables at fixed times. -/
private noncomputable def sliceShear (t : ℝ × ℝ × ℝ) (q : (Vec2 × Vec2 × Vec2) × (Vec3 × Vec3 × Vec3 × Vec3)) :
    (Vec2 × Vec2 × Vec2) × (Vec3 × Vec3 × Vec3 × Vec3) :=
  (q.1, smearShear (pairCoordsDiffFun (t, q.1)) q.2)

private lemma pairCoordsDiffFun_eq (t : ℝ × ℝ × ℝ) (ξ : Vec2 × Vec2 × Vec2) :
    pairCoordsDiffFun (t, ξ) =
      ((-t.1 / 2 - t.2.1 / 2 - (t.1 / 2 - t.2.2 / 2),
          -ξ.1.1 / 2 + ξ.2.1.1 / 2 - (ξ.1.1 / 2 - ξ.2.2.1 / 2),
          -ξ.1.2 / 2 + ξ.2.1.2 / 2 - (ξ.1.2 / 2 - ξ.2.2.2 / 2)),
        (-t.1 / 2 + t.2.1 / 2 - (t.1 / 2 - t.2.2 / 2),
          -ξ.1.1 / 2 - ξ.2.1.1 / 2 - (ξ.1.1 / 2 - ξ.2.2.1 / 2),
          -ξ.1.2 / 2 - ξ.2.1.2 / 2 - (ξ.1.2 / 2 - ξ.2.2.2 / 2)),
        (t.1 / 2 + t.2.2 / 2 - (t.1 / 2 - t.2.2 / 2),
          ξ.1.1 / 2 + ξ.2.2.1 / 2 - (ξ.1.1 / 2 - ξ.2.2.1 / 2),
          ξ.1.2 / 2 + ξ.2.2.2 / 2 - (ξ.1.2 / 2 - ξ.2.2.2 / 2))) := rfl

private lemma continuous_pairCoordsDiffFun (t : ℝ × ℝ × ℝ) :
    Continuous (fun ξ : Vec2 × Vec2 × Vec2 => pairCoordsDiffFun (t, ξ)) := by
  simp only [pairCoordsDiffFun_eq]
  fun_prop

private lemma sliceShear_involutive (t : ℝ × ℝ × ℝ)
    (q : (Vec2 × Vec2 × Vec2) × (Vec3 × Vec3 × Vec3 × Vec3)) :
    sliceShear t (sliceShear t q) = q :=
  Prod.ext rfl (smearShear_involutive _ _)

private lemma measurePreserving_sliceShear (t : ℝ × ℝ × ℝ) :
    MeasurePreserving (sliceShear t) volume volume := by
  refine measurePreserving_of_affine_involution _ ?_ (fun x y => ?_) (sliceShear_involutive t)
  · unfold sliceShear smearShear
    simp only [pairCoordsDiffFun_eq]
    fun_prop
  · ext <;> simp [sliceShear, smearShear, pairCoordsDiffFun_eq] <;> ring

/-- Recentering of the spatial pair coordinates around the smearing variables. -/
private noncomputable def sliceRecenter (q : (Vec2 × Vec2 × Vec2) × (Vec3 × Vec3 × Vec3 × Vec3)) :
    (Vec2 × Vec2 × Vec2) × (Vec3 × Vec3 × Vec3 × Vec3) :=
  (((1 / 2 : ℝ) • (q.2.2.2.1.2 - q.2.2.2.2.2) - (1 / 2 : ℝ) • (q.2.1.2 - q.2.2.2.2.2) -
        (1 / 2 : ℝ) • (q.2.2.1.2 - q.2.2.2.2.2) - q.1.1,
      q.2.1.2 - q.2.2.1.2 - q.1.2.1, q.2.2.2.1.2 - q.2.2.2.2.2 - q.1.2.2), q.2)

private lemma measurePreserving_sliceRecenter : MeasurePreserving sliceRecenter volume volume := by
  refine measurePreserving_of_affine_involution _ ?_ (fun x y => ?_) (fun x => ?_)
  · unfold sliceRecenter
    fun_prop
  · ext <;> simp [sliceRecenter] <;> ring
  · ext <;> simp [sliceRecenter]

/-- At fixed Euclidean times the smeared density is integrable in the spatial pair coordinates. -/
private lemma smearedUrsell4_slice_integrable {K : Vec3 → ℝ} (hK : Continuous K)
    (hKs : HasCompactSupport K) {D : Vec3 × Vec3 × Vec3 → ℝ} (hDm : Measurable D)
    (hD : Integrable D) (t : ℝ × ℝ × ℝ) :
    Integrable (fun ξ : Vec2 × Vec2 × Vec2 => smearedUrsell4 K D (pairCoordsDiffFun (t, ξ))) := by
  obtain ⟨M, hM⟩ := hKs.exists_bound_of_continuous hK
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨ρ, hρ⟩ := hKs.isCompact.isBounded.exists_norm_le
  have hρ0 : ∀ x, K x ≠ 0 → |x.2.1| ≤ |ρ| ∧ |x.2.2| ≤ |ρ| := fun x hx => by
    have h := (hρ x (subset_tsupport _ hx)).trans (le_abs_self ρ)
    exact ⟨((norm_fst_le x.2).trans (norm_snd_le x)).trans h,
      ((norm_snd_le x.2).trans (norm_snd_le x)).trans h⟩
  let box : Set (Vec2 × Vec2 × Vec2) := Metric.closedBall 0 (2 * |ρ|)
  let χ : Vec2 × Vec2 × Vec2 → ℝ := box.indicator (fun _ => 1)
  have hχ : Integrable χ := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (measure_closedBall_lt_top).ne
  let J : (Vec2 × Vec2 × Vec2) × (Vec3 × Vec3 × Vec3 × Vec3) → ℝ := fun q =>
    smearIntegrand K D (pairCoordsDiffFun (t, q.1)) q.2
  have hJm : Measurable J := (measurable_smearIntegrand hK hDm).comp
    (((continuous_pairCoordsDiffFun t).measurable.comp measurable_fst).prodMk measurable_snd)
  have hT := (hχ.mul_prod
    (integrable_density_tail hD (hK.integrable_of_hasCompactSupport hKs))).const_mul (2 * M ^ 3)
  have hTr := measurePreserving_sliceRecenter.integrable_comp_of_integrable hT
  have hJs : Integrable (J ∘ sliceShear t) := by
    refine hTr.mono' (hJm.comp (measurePreserving_sliceShear t).measurable).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    have hinv : smearShear (pairCoordsDiffFun (t, q.1)) (smearShear (pairCoordsDiffFun (t, q.1)) q.2) =
        q.2 := smearShear_involutive _ _
    have hb := abs_smearIntegrand_le hM D (pairCoordsDiffFun (t, q.1))
      (smearShear (pairCoordsDiffFun (t, q.1)) q.2)
    rw [hinv] at hb
    change |smearIntegrand K D (pairCoordsDiffFun (t, q.1))
      (smearShear (pairCoordsDiffFun (t, q.1)) q.2)| ≤
        2 * M ^ 3 * (χ (sliceRecenter q).1 * (|D (q.2.1, q.2.2.1, q.2.2.2.1)| * |K q.2.2.2.2|))
    by_cases hz : smearIntegrand K D (pairCoordsDiffFun (t, q.1))
        (smearShear (pairCoordsDiffFun (t, q.1)) q.2) = 0
    · rw [hz, abs_zero]
      have : 0 ≤ χ (sliceRecenter q).1 := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      positivity
    · have hmem : (sliceRecenter q).1 ∈ box := by
        have hK123 := hz
        simp only [smearIntegrand, mul_eq_zero, not_or] at hK123
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩ := hK123
        obtain ⟨h1a, h1b⟩ := hρ0 _ h1
        obtain ⟨h2a, h2b⟩ := hρ0 _ h2
        obtain ⟨h3a, h3b⟩ := hρ0 _ h3
        simp only [smearShear, pairCoordsDiffFun_eq, Prod.snd_add, Prod.snd_sub, Prod.fst_add,
          Prod.fst_sub, abs_le] at h1a h1b h2a h2b h3a h3b
        rw [mem_closedBall_zero_iff]
        simp only [Prod.norm_def, sliceRecenter, Real.norm_eq_abs, max_le_iff, abs_le,
          Prod.snd_sub, Prod.fst_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      have h1 : χ (sliceRecenter q).1 = 1 := Set.indicator_of_mem hmem _
      rw [h1, one_mul]
      exact hb
  have hJ : Integrable J := by
    have h := (measurePreserving_sliceShear t).integrable_comp_of_integrable hJs
    refine h.congr (Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply, sliceShear_involutive]
  exact hJ.integral_prod_left

/-! #### Polynomially bounded one-spin spectral measures -/

private lemma sigmaFinite_of_poly {σ : Measure ℝ}
    (hσ : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      σ (Set.Iic R) ≤ ENNReal.ofReal (C * (1 + R) ^ N)) : SigmaFinite σ := by
  obtain ⟨C, N, -, h⟩ := hσ
  refine ⟨⟨⟨fun n : ℕ => Set.Iic (n : ℝ), fun _ => trivial, fun n =>
    (h n n.cast_nonneg).trans_lt ENNReal.ofReal_lt_top, ?_⟩⟩⟩
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge x
  exact Set.mem_iUnion.mpr ⟨n, hn⟩

/-- Exponential weights are integrable against polynomially bounded measures on `[0, ∞)`. -/
private lemma integrable_exp_neg_abs_of_poly {σ : Measure ℝ} (h0 : σ (Set.Iio 0) = 0)
    (hσ : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      σ (Set.Iic R) ≤ ENNReal.ofReal (C * (1 + R) ^ N)) {a : ℝ} (ha : 0 < a) :
    Integrable (fun lam : ℝ => Real.exp (-(a * |lam|))) σ := by
  obtain ⟨C, N, hC, h⟩ := hσ
  refine ⟨(by fun_prop : Continuous fun lam : ℝ =>
    Real.exp (-(a * |lam|))).aestronglyMeasurable, ?_⟩
  have hsum : Summable fun n : ℕ => Real.exp (-(a * n)) * (C * (1 + ((n : ℝ) + 1)) ^ N) := by
    have h1 : Summable fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ N * Real.exp (-a * ((n + 2 : ℕ) : ℝ)) :=
      (summable_nat_add_iff 2).mpr (Real.summable_pow_mul_exp_neg_nat_mul N ha)
    refine (h1.mul_left (C * Real.exp (2 * a))).congr fun n => ?_
    have h2 : Real.exp (-(a * n)) = Real.exp (2 * a) * Real.exp (-a * ((n + 2 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h2]
    push_cast
    ring
  have hcover : (Set.univ : Set ℝ) ⊆
      Set.Iio 0 ∪ ⋃ n : ℕ, Set.Ico (n : ℝ) ((n : ℝ) + 1) := fun x _ => by
    rcases lt_or_ge x 0 with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⌊x⌋₊, Nat.floor_le hx, Nat.lt_floor_add_one x⟩)
  have hterm : ∀ n : ℕ, ∫⁻ lam in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖Real.exp (-(a * |lam|))‖ₑ ∂σ ≤
      ENNReal.ofReal (Real.exp (-(a * n)) * (C * (1 + ((n : ℝ) + 1)) ^ N)) := fun n => by
    calc ∫⁻ lam in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖Real.exp (-(a * |lam|))‖ₑ ∂σ
        ≤ ∫⁻ _ in Set.Ico (n : ℝ) ((n : ℝ) + 1), ENNReal.ofReal (Real.exp (-(a * n))) ∂σ := by
          refine setLIntegral_mono measurable_const fun x hx => ?_
          rw [Real.enorm_of_nonneg (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ?_))
          exact mul_le_mul_of_nonneg_left (hx.1.trans (le_abs_self x)) ha.le
      _ = ENNReal.ofReal (Real.exp (-(a * n))) * σ (Set.Ico (n : ℝ) ((n : ℝ) + 1)) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.exp (-(a * n))) *
            ENNReal.ofReal (C * (1 + ((n : ℝ) + 1)) ^ N) := by
          gcongr
          exact (measure_mono fun x hx => hx.2.le).trans (h _ (by positivity))
      _ = _ := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  have hfin : ∫⁻ lam, ‖Real.exp (-(a * |lam|))‖ₑ ∂σ ≤
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(a * n)) * (C * (1 + ((n : ℝ) + 1)) ^ N)) := by
    calc ∫⁻ lam, ‖Real.exp (-(a * |lam|))‖ₑ ∂σ
        = ∫⁻ lam in Set.univ, ‖Real.exp (-(a * |lam|))‖ₑ ∂σ := by rw [setLIntegral_univ]
      _ ≤ ∫⁻ lam in Set.Iio 0 ∪ ⋃ n : ℕ, Set.Ico (n : ℝ) ((n : ℝ) + 1),
            ‖Real.exp (-(a * |lam|))‖ₑ ∂σ := lintegral_mono_set hcover
      _ ≤ ∫⁻ lam in Set.Iio 0, ‖Real.exp (-(a * |lam|))‖ₑ ∂σ +
            ∫⁻ lam in ⋃ n : ℕ, Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖Real.exp (-(a * |lam|))‖ₑ ∂σ :=
          lintegral_union_le _ _ _
      _ ≤ 0 + ∑' n : ℕ, ∫⁻ lam in Set.Ico (n : ℝ) ((n : ℝ) + 1),
            ‖Real.exp (-(a * |lam|))‖ₑ ∂σ := by
          gcongr
          · exact (setLIntegral_measure_zero _ _ h0).le
          · exact lintegral_iUnion_le _ _
      _ ≤ _ := by rw [zero_add]; exact ENNReal.tsum_le_tsum hterm
  refine lt_of_le_of_lt hfin ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
  exact ENNReal.ofReal_lt_top

private lemma integrable_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-(a * |x|))) := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-(a * |x|))) (Set.Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 ha).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [abs_of_pos (Set.mem_Ioi.mp hx), neg_mul]
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-(a * |x|))) (Set.Iio 0) := by
    have h3 := h1.comp_neg
    rw [show -Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) by ext x; simp] at h3
    exact h3.congr_fun (fun x _ => by simp only [abs_neg]) measurableSet_Iio
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact (h2.congr_set_ae Iio_ae_eq_Iic.symm).union h1

/-! #### One-spin mass-shell weights -/

/-- One-spin energy. -/
private noncomputable def shellEnergy (lam : ℝ) (p : Vec2) : ℝ := Real.sqrt (lam ^ 2 + normSq2 p)

private lemma continuous_shellEnergy : Continuous fun q : ℝ × Vec2 => shellEnergy q.1 q.2 := by
  unfold shellEnergy normSq2 dot2
  fun_prop

private lemma shellEnergy_nonneg (lam : ℝ) (p : Vec2) : 0 ≤ shellEnergy lam p := Real.sqrt_nonneg _

private lemma abs_le_shellEnergy (lam : ℝ) (p : Vec2) :
    |lam| ≤ shellEnergy lam p ∧ |p.1| ≤ shellEnergy lam p ∧ |p.2| ≤ shellEnergy lam p := by
  unfold shellEnergy normSq2 dot2
  refine ⟨Real.abs_le_sqrt ?_, Real.abs_le_sqrt ?_, Real.abs_le_sqrt ?_⟩ <;>
    nlinarith [sq_nonneg lam, mul_self_nonneg p.1, mul_self_nonneg p.2]

/-- Exponential majorant of the momentum integral. -/
private noncomputable def momMajorant (a : ℝ) (p : Vec2) : ℝ := Real.exp (-(a * |p.1|)) * Real.exp (-(a * |p.2|))

private lemma momMajorant_nonneg (a : ℝ) (p : Vec2) : 0 ≤ momMajorant a p :=
  mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

private lemma integrable_momMajorant {a : ℝ} (ha : 0 < a) : Integrable (momMajorant a) :=
  (integrable_exp_neg_abs ha).mul_prod (integrable_exp_neg_abs ha)

/-- One-spin spectral integrand of the two-point function at the point `v`. -/
private noncomputable def shellKernel (v : Vec3) (lam : ℝ) (p : Vec2) : ℂ :=
  Complex.exp (-((v.1 * shellEnergy lam p : ℝ) : ℂ) + Complex.I * ((dot2 p v.2 : ℝ) : ℂ)) /
    (((2 * Real.pi) ^ 2 * 2 * shellEnergy lam p : ℝ) : ℂ)

private lemma measurable_shellKernel :
    Measurable fun q : Vec3 × ℝ × Vec2 => shellKernel q.1 q.2.1 q.2.2 := by
  have h1 : Continuous fun q : Vec3 × ℝ × Vec2 => shellEnergy q.2.1 q.2.2 :=
    continuous_shellEnergy.comp continuous_snd
  have h2 : Continuous fun q : Vec3 × ℝ × Vec2 => dot2 q.2.2 q.1.2 := by
    unfold dot2; fun_prop
  unfold shellKernel
  refine Measurable.div ?_ ?_
  · exact (by fun_prop : Continuous fun q : Vec3 × ℝ × Vec2 =>
      Complex.exp (-((q.1.1 * shellEnergy q.2.1 q.2.2 : ℝ) : ℂ) +
        Complex.I * ((dot2 q.2.2 q.1.2 : ℝ) : ℂ))).measurable
  · exact (by fun_prop : Continuous fun q : Vec3 × ℝ × Vec2 =>
      (((2 * Real.pi) ^ 2 * 2 * shellEnergy q.2.1 q.2.2 : ℝ) : ℂ)).measurable

private lemma norm_shellKernel_le {m α : ℝ} (hm : 0 < m) (hα : 0 < α) {v : Vec3} (hv : α ≤ v.1)
    {lam : ℝ} (hlam : m ≤ lam) (p : Vec2) :
    ‖shellKernel v lam p‖ ≤
      m⁻¹ * (Real.exp (-(α / 3 * |lam|)) * momMajorant (α / 3) p) := by
  obtain ⟨h1, h2, h3⟩ := abs_le_shellEnergy lam p
  have hω : m ≤ shellEnergy lam p := hlam.trans ((le_abs_self lam).trans h1)
  have hω0 : 0 < shellEnergy lam p := hm.trans_le hω
  have hden : m ≤ (2 * Real.pi) ^ 2 * 2 * shellEnergy lam p := by
    have : 1 ≤ (2 * Real.pi) ^ 2 * 2 := by nlinarith [Real.two_le_pi]
    nlinarith
  unfold shellKernel momMajorant
  rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (hm.le.trans hden),
    ← Real.exp_add, ← Real.exp_add, div_eq_inv_mul]
  gcongr
  have hre : (-((v.1 * shellEnergy lam p : ℝ) : ℂ) + Complex.I * ((dot2 p v.2 : ℝ) : ℂ)).re =
      -(v.1 * shellEnergy lam p) := by simp
  rw [hre]
  nlinarith [mul_le_mul_of_nonneg_right hv hω0.le]

/-! #### The truncated density tested against smeared ordered pairs -/

/-- Substitution matching the smeared pair variables with the smearing variables of
`smearedUrsell4`. -/
private def pairSmearSubst (a₁ a₂ b₁ b₂ : ℝ) (w : (Vec2 × Vec2) × Vec2 × Vec2)
    (p : (Vec3 × Vec3) × Vec3 × Vec3) : Vec3 × Vec3 × Vec3 × Vec3 :=
  ((-a₁ + p.1.1.1, w.1.1 - p.1.1.2), (-a₂ + p.1.2.1, w.1.2 - p.1.2.2),
    (b₁, w.2.1) - p.2.1, (b₂, w.2.2) - p.2.2)

private lemma measurePreserving_pairSmearSubst (a₁ a₂ b₁ b₂ : ℝ) (w : (Vec2 × Vec2) × Vec2 × Vec2) :
    MeasurePreserving (pairSmearSubst a₁ a₂ b₁ b₂ w) volume volume := by
  have hpast : ∀ (a : ℝ) (y : Vec2), MeasurePreserving
      (fun x : Vec3 => ((-a + x.1, y - x.2) : Vec3)) volume volume := fun a y =>
    (measurePreserving_add_left volume (-a)).prod (Measure.measurePreserving_sub_left volume y)
  have hfut : ∀ b : Vec3, MeasurePreserving (fun x : Vec3 => b - x) volume volume := fun b =>
    Measure.measurePreserving_sub_left volume b
  have h := ((hpast a₁ w.1.1).prod (hpast a₂ w.1.2)).prod
    ((hfut (b₁, w.2.1)).prod (hfut (b₂, w.2.2)))
  exact volume_preserving_prodAssoc.comp h

/-- External points of the smeared density determined by the spatial centres. -/
private def pairCentres (a₁ a₂ b₁ b₂ t : ℝ) (w : (Vec2 × Vec2) × Vec2 × Vec2) : Vec3 × Vec3 × Vec3 :=
  (sub3 (-a₁, w.1.1) (b₂ + t, w.2.2), sub3 (-a₂, w.1.2) (b₂ + t, w.2.2),
    sub3 (b₁ + t, w.2.1) (b₂ + t, w.2.2))

/-- Real kernel of the four-current term. -/
private def pairDensityKernel (K : Vec3 → ℝ) (D : Vec3 × Vec3 × Vec3 → ℝ) (a₁ a₂ b₁ b₂ t : ℝ)
    (p : (Vec3 × Vec3) × Vec3 × Vec3) (w : (Vec2 × Vec2) × Vec2 × Vec2) : ℝ :=
  K (sub3 p.1.1 (a₁, w.1.1)) * K (sub3 p.1.2 (a₂, w.1.2)) *
    (K (sub3 p.2.1 (b₁, w.2.1)) * K (sub3 p.2.2 (b₂, w.2.2))) *
    (-2 * D (sub3 (theta3 p.1.1) (add3 p.2.2 (t, 0, 0)), sub3 (theta3 p.1.2) (add3 p.2.2 (t, 0, 0)),
      sub3 (add3 p.2.1 (t, 0, 0)) (add3 p.2.2 (t, 0, 0))))

private lemma pairDensityKernel_eq {K : Vec3 → ℝ} (hneg : ∀ x : Vec3, K (-x.1, -x.2.1, -x.2.2) = K x)
    (hsp : ∀ x : Vec3, K (x.1, -x.2.1, -x.2.2) = K x) (D : Vec3 × Vec3 × Vec3 → ℝ)
    (a₁ a₂ b₁ b₂ t : ℝ) (p : (Vec3 × Vec3) × Vec3 × Vec3) (w : (Vec2 × Vec2) × Vec2 × Vec2) :
    pairDensityKernel K D a₁ a₂ b₁ b₂ t p w =
      smearIntegrand K D (pairCentres a₁ a₂ b₁ b₂ t w) (pairSmearSubst a₁ a₂ b₁ b₂ w p) := by
  have hp : ∀ (a : ℝ) (y : Vec2) (x : Vec3), K (sub3 x (a, y)) = K (-a + x.1, y - x.2) :=
    fun a y x => by
      rw [← hsp]
      congr 1
      ext <;> simp [sub3]
      ring
  have hf : ∀ (b x : Vec3), K (sub3 x b) = K (b - x) := fun b x => by
    rw [← hneg]
    congr 1
    ext <;> simp [sub3]
  unfold pairDensityKernel smearIntegrand
  rw [hp, hp, hf, hf]
  simp only [pairSmearSubst, ← mul_assoc]
  refine congrArg₂ (· * ·) rfl (congrArg D ?_)
  ext <;> simp only [pairCentres, sub3, theta3, add3, neg3, Prod.fst_sub, Prod.snd_sub] <;> ring

private lemma continuous_pairCentres (a₁ a₂ b₁ b₂ t : ℝ) : Continuous (pairCentres a₁ a₂ b₁ b₂ t) := by
  unfold pairCentres sub3
  fun_prop

private lemma measurable_pairDensityKernel {K : Vec3 → ℝ} (hK : Continuous K)
    {D : Vec3 × Vec3 × Vec3 → ℝ} (hD : Measurable D) (a₁ a₂ b₁ b₂ t : ℝ) :
    Measurable (fun q : ((Vec3 × Vec3) × Vec3 × Vec3) × ((Vec2 × Vec2) × Vec2 × Vec2) =>
      pairDensityKernel K D a₁ a₂ b₁ b₂ t q.1 q.2) := by
  unfold pairDensityKernel
  refine Measurable.mul (Continuous.measurable ?_) (measurable_const.mul (hD.comp ?_))
  · refine Continuous.mul (Continuous.mul (hK.comp ?_) (hK.comp ?_))
      (Continuous.mul (hK.comp ?_) (hK.comp ?_)) <;> (unfold sub3; fun_prop)
  · refine Continuous.measurable ?_
    unfold sub3 theta3 add3
    fun_prop

/-- Fubini identity: testing the truncated density against two smeared pairs equals testing the
smeared density against the two spatial profiles. -/
private lemma pairDensity_fubini {K : Vec3 → ℝ} (hK : Continuous K) (hKs : HasCompactSupport K)
    (hneg : ∀ x : Vec3, K (-x.1, -x.2.1, -x.2.2) = K x)
    (hsp : ∀ x : Vec3, K (x.1, -x.2.1, -x.2.2) = K x)
    {D : Vec3 × Vec3 × Vec3 → ℝ} (hDm : Measurable D) (hD : Integrable D)
    (a₁ a₂ b₁ b₂ t : ℝ) (F G : Vec2 × Vec2 → ℂ) (hFc : Continuous F) (hGc : Continuous G)
    (hF : Integrable F) (hG : Integrable G) :
    let lhs : (Vec3 × Vec3) × Vec3 × Vec3 → ℂ := fun p =>
      (∫ y : Vec2 × Vec2, ((K (sub3 p.1.1 (a₁, y.1)) * K (sub3 p.1.2 (a₂, y.2)) : ℝ) : ℂ) * F y) *
        starRingEnd ℂ (∫ z : Vec2 × Vec2,
          ((K (sub3 p.2.1 (b₁, z.1)) * K (sub3 p.2.2 (b₂, z.2)) : ℝ) : ℂ) * G z) *
        ((-2 * D (sub3 (theta3 p.1.1) (add3 p.2.2 (t, 0, 0)),
          sub3 (theta3 p.1.2) (add3 p.2.2 (t, 0, 0)),
          sub3 (add3 p.2.1 (t, 0, 0)) (add3 p.2.2 (t, 0, 0))) : ℝ) : ℂ)
    let rhs : (Vec2 × Vec2) × Vec2 × Vec2 → ℂ := fun w =>
      F w.1 * starRingEnd ℂ (G w.2) * (smearedUrsell4 K D (pairCentres a₁ a₂ b₁ b₂ t w) : ℂ)
    Integrable lhs ∧ Integrable rhs ∧ ∫ p, lhs p = ∫ w, rhs w := by
  intro lhs rhs
  obtain ⟨C, hC⟩ := smearIntegrand_uniform hK hKs hDm hD
  let Ψ : ((Vec3 × Vec3) × Vec3 × Vec3) × ((Vec2 × Vec2) × Vec2 × Vec2) → ℂ := fun q =>
    F q.2.1 * starRingEnd ℂ (G q.2.2) * (pairDensityKernel K D a₁ a₂ b₁ b₂ t q.1 q.2 : ℂ)
  have hsub := fun w => measurePreserving_pairSmearSubst a₁ a₂ b₁ b₂ w
  have hker : ∀ w, (fun p => pairDensityKernel K D a₁ a₂ b₁ b₂ t p w) =
      smearIntegrand K D (pairCentres a₁ a₂ b₁ b₂ t w) ∘ pairSmearSubst a₁ a₂ b₁ b₂ w := fun w =>
    funext fun p => pairDensityKernel_eq hneg hsp D a₁ a₂ b₁ b₂ t p w
  have hslice : ∀ w, Integrable (fun p => pairDensityKernel K D a₁ a₂ b₁ b₂ t p w) := fun w => by
    rw [hker]
    exact (hsub w).integrable_comp_of_integrable (hC _).1
  have hmapint : ∀ (w : (Vec2 × Vec2) × Vec2 × Vec2) (g : Vec3 × Vec3 × Vec3 × Vec3 → ℝ),
      Integrable g → ∫ p, g (pairSmearSubst a₁ a₂ b₁ b₂ w p) = ∫ v, g v := fun w g hg => by
    conv_rhs => rw [← (hsub w).map_eq]
    exact (integral_map (hsub w).measurable.aemeasurable
      (by rw [(hsub w).map_eq]; exact hg.aestronglyMeasurable)).symm
  have hval : ∀ w, ∫ p, pairDensityKernel K D a₁ a₂ b₁ b₂ t p w =
      smearedUrsell4 K D (pairCentres a₁ a₂ b₁ b₂ t w) := fun w => by
    rw [hker]
    exact hmapint w _ (hC _).1
  have hnorm : ∀ w, ∫ p, |pairDensityKernel K D a₁ a₂ b₁ b₂ t p w| ≤ C := fun w => by
    have h1 : ∫ p, |pairDensityKernel K D a₁ a₂ b₁ b₂ t p w| =
        ∫ v, |smearIntegrand K D (pairCentres a₁ a₂ b₁ b₂ t w) v| := by
      rw [← hmapint w _ (hC _).1.abs]
      exact integral_congr_ae (Eventually.of_forall fun p => congrArg abs (congrFun (hker w) p))
    rw [h1]
    exact (hC _).2
  have hΨm : AEStronglyMeasurable Ψ (volume.prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.mul (Continuous.measurable ?_)
      (Complex.measurable_ofReal.comp (measurable_pairDensityKernel hK hDm a₁ a₂ b₁ b₂ t))
    exact (hFc.comp (by fun_prop)).mul (Complex.continuous_conj.comp (hGc.comp (by fun_prop)))
  have hFG : Integrable (fun w : (Vec2 × Vec2) × Vec2 × Vec2 => ‖F w.1‖ * ‖G w.2‖) :=
    hF.norm.mul_prod hG.norm
  have hΨ : Integrable Ψ (volume.prod volume) := by
    rw [integrable_prod_iff' hΨm]
    refine ⟨Eventually.of_forall fun w =>
      (hslice w).ofReal.const_mul (F w.1 * starRingEnd ℂ (G w.2)), ?_⟩
    refine (hFG.mul_const C).mono' (hΨm.norm.prod_swap.integral_prod_right')
      (Eventually.of_forall fun w => ?_)
    have h1 : ∀ p, ‖Ψ (p, w)‖ = ‖F w.1‖ * ‖G w.2‖ * |pairDensityKernel K D a₁ a₂ b₁ b₂ t p w| :=
      fun p => by
        simp only [Ψ, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [h1]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hnorm w) (by positivity)
  have hl : ∀ p, ∫ w, Ψ (p, w) = lhs p := fun p => by
    simp only [lhs]
    rw [← integral_conj, ← integral_prod_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [Ψ, pairDensityKernel, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hr : ∀ w, ∫ p, Ψ (p, w) = rhs w := fun w => by
    simp only [Ψ, rhs]
    rw [integral_const_mul, integral_complex_ofReal, hval]
  refine ⟨?_, ?_, ?_⟩
  · have h := hΨ.integral_prod_left
    simp only [hl] at h
    exact h
  · have h := hΨ.integral_prod_right
    simp only [hr] at h
    exact h
  · rw [← integral_congr_ae (Eventually.of_forall hl), ← integral_congr_ae (Eventually.of_forall hr)]
    exact integral_integral_swap hΨ

/-! #### Crossed two-point contractions through the one-spin spectral representation -/

/-- Laplace–Fourier character of a Euclidean point. -/
private noncomputable def shellChar (lam : ℝ) (p : Vec2) (x : Vec3) : ℂ :=
  Complex.exp (-((shellEnergy lam p * x.1 : ℝ) : ℂ) - Complex.I * ((dot2 p x.2 : ℝ) : ℂ))

/-- Laplace–Fourier transform of a pair function at two mass-shell points. -/
private noncomputable def pairShellTransform (h : Vec3 × Vec3 → ℂ) (lam₁ lam₂ : ℝ) (p₁ p₂ : Vec2) : ℂ :=
  ∫ x : Vec3 × Vec3, h x * (shellChar lam₁ p₁ x.1 * shellChar lam₂ p₂ x.2)

/-- Two-particle spectral integrand of a crossed contraction. -/
private noncomputable def crossedIntegrand (h₁ h₂ : Vec3 × Vec3 → ℂ) (t : ℝ) (lam₁ lam₂ : ℝ)
    (p : Vec2 × Vec2) : ℂ :=
  Complex.exp (-((t * (shellEnergy lam₁ p.1 + shellEnergy lam₂ p.2) : ℝ) : ℂ)) *
    ((1 : ℂ) / (((2 * Real.pi) ^ 4 * 4 * shellEnergy lam₁ p.1 * shellEnergy lam₂ p.2 : ℝ) : ℂ)) *
    (pairShellTransform h₁ lam₁ lam₂ p.1 p.2 *
      starRingEnd ℂ (pairShellTransform h₂ lam₁ lam₂ p.1 p.2))

private lemma shellKernel_factor (lam : ℝ) (p : Vec2) (t : ℝ) (x x' : Vec3) :
    shellKernel (x.1 + x'.1 + t, x'.2.1 - x.2.1, x'.2.2 - x.2.2) lam p =
      Complex.exp (-((t * shellEnergy lam p : ℝ) : ℂ)) /
        (((2 * Real.pi) ^ 2 * 2 * shellEnergy lam p : ℝ) : ℂ) *
        (shellChar lam p x * starRingEnd ℂ (shellChar lam p x')) := by
  have hconj : starRingEnd ℂ (shellChar lam p x') =
      Complex.exp (-((shellEnergy lam p * x'.1 : ℝ) : ℂ) +
        Complex.I * ((dot2 p x'.2 : ℝ) : ℂ)) := by
    unfold shellChar
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj]
  unfold shellKernel shellChar
  rw [div_mul_eq_mul_div, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [dot2]
  push_cast
  ring

/-- Product of two two-point functions at positive time separations as a two-particle spectral
integral. -/
private lemma twoPoint_mul_eq {σ : Measure ℝ} {G : Vec3 → ℝ}
    (hG : ∀ (t : ℝ) (x : Vec2), 0 < t → (G (t, x) : ℂ) =
      ∫ lam : ℝ, (∫ p : Vec2, shellKernel (t, x) lam p) ∂σ)
    {v₁ v₂ : Vec3} (h₁ : 0 < v₁.1) (h₂ : 0 < v₂.1) :
    ((G v₁ * G v₂ : ℝ) : ℂ) = ∫ lam₁ : ℝ, (∫ lam₂ : ℝ, (∫ p : Vec2 × Vec2,
      shellKernel v₁ lam₁ p.1 * shellKernel v₂ lam₂ p.2) ∂σ) ∂σ := by
  have hG₁ := hG v₁.1 v₁.2 h₁
  have hG₂ := hG v₂.1 v₂.2 h₂
  rw [Complex.ofReal_mul]
  change (G (v₁.1, v₁.2) : ℂ) * (G (v₂.1, v₂.2) : ℂ) = _
  rw [hG₁, hG₂, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun lam₁ => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun lam₂ => ?_)
  exact (integral_prod_mul (fun p => shellKernel v₁ lam₁ p) (fun p => shellKernel v₂ lam₂ p)).symm

/-- Spectral evaluation of a crossed contraction against two pair functions supported at positive
Euclidean times. -/
private lemma crossed_contraction {m : ℝ} (hm : 0 < m) {σ : Measure ℝ} (hσ0 : σ (Set.Iio m) = 0)
    (hσ : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      σ (Set.Iic R) ≤ ENNReal.ofReal (C * (1 + R) ^ N))
    {G : Vec3 → ℝ} (hG : ∀ (t : ℝ) (x : Vec2), 0 < t → (G (t, x) : ℂ) =
      ∫ lam : ℝ, (∫ p : Vec2, shellKernel (t, x) lam p) ∂σ)
    (hGe : ∀ x : Vec3, G (neg3 x) = G x)
    (h₁ h₂ : Vec3 × Vec3 → ℂ) (hc₁ : Continuous h₁) (hc₂ : Continuous h₂)
    (hi₁ : Integrable h₁) (hi₂ : Integrable h₂) {α : ℝ} (hα : 0 < α)
    (hs₁ : ∀ x, h₁ x ≠ 0 → α ≤ x.1.1 ∧ α ≤ x.2.1) (hs₂ : ∀ x, h₂ x ≠ 0 → α ≤ x.1.1 ∧ α ≤ x.2.1)
    {t : ℝ} (ht : 0 ≤ t) :
    let lhs : (Vec3 × Vec3) × Vec3 × Vec3 → ℂ := fun p =>
      h₁ p.1 * starRingEnd ℂ (h₂ p.2) *
        ((G (sub3 (theta3 p.1.1) (add3 p.2.1 (t, 0, 0))) *
          G (sub3 (theta3 p.1.2) (add3 p.2.2 (t, 0, 0))) : ℝ) : ℂ)
    Integrable lhs ∧
      Integrable (fun l : ℝ × ℝ × Vec2 × Vec2 => crossedIntegrand h₁ h₂ t l.1 l.2.1 l.2.2)
        (σ.prod (σ.prod volume)) ∧
      ∫ p, lhs p = ∫ l : ℝ × ℝ × Vec2 × Vec2, crossedIntegrand h₁ h₂ t l.1 l.2.1 l.2.2
        ∂(σ.prod (σ.prod volume)) := by
  intro lhs
  have : SigmaFinite σ := sigmaFinite_of_poly hσ
  have hσ00 : σ (Set.Iio 0) = 0 := measure_mono_null (Set.Iio_subset_Iio hm.le) hσ0
  set Λ : Measure (ℝ × ℝ × Vec2 × Vec2) := σ.prod (σ.prod volume) with hΛ
  let sep : Vec3 → Vec3 → Vec3 := fun x x' => (x.1 + x'.1 + t, x'.2.1 - x.2.1, x'.2.2 - x.2.2)
  let J : ((Vec3 × Vec3) × Vec3 × Vec3) × (ℝ × ℝ × Vec2 × Vec2) → ℂ := fun q =>
    h₁ q.1.1 * starRingEnd ℂ (h₂ q.1.2) *
      (shellKernel (sep q.1.1.1 q.1.2.1) q.2.1 q.2.2.2.1 *
        shellKernel (sep q.1.1.2 q.1.2.2) q.2.2.1 q.2.2.2.2)
  have hJm : AEStronglyMeasurable J (volume.prod Λ) := by
    refine Measurable.aestronglyMeasurable (Measurable.mul (Continuous.measurable ?_)
      (Measurable.mul ?_ ?_))
    · exact (hc₁.comp (by fun_prop)).mul (Complex.continuous_conj.comp (hc₂.comp (by fun_prop)))
    · exact measurable_shellKernel.comp (g := fun q : Vec3 × ℝ × Vec2 => shellKernel q.1 q.2.1 q.2.2)
        (f := fun q : ((Vec3 × Vec3) × Vec3 × Vec3) × (ℝ × ℝ × Vec2 × Vec2) =>
          (sep q.1.1.1 q.1.2.1, q.2.1, q.2.2.2.1)) (by fun_prop)
    · exact measurable_shellKernel.comp (g := fun q : Vec3 × ℝ × Vec2 => shellKernel q.1 q.2.1 q.2.2)
        (f := fun q : ((Vec3 × Vec3) × Vec3 × Vec3) × (ℝ × ℝ × Vec2 × Vec2) =>
          (sep q.1.1.2 q.1.2.2, q.2.2.1, q.2.2.2.2)) (by fun_prop)
  have hα' : 0 < 2 * α := by positivity
  set a : ℝ := 2 * α / 3 with ha_def
  have ha : 0 < a := by positivity
  let maj : ℝ × ℝ × Vec2 × Vec2 → ℝ := fun l =>
    Real.exp (-(a * |l.1|)) * (Real.exp (-(a * |l.2.1|)) *
      (momMajorant a l.2.2.1 * momMajorant a l.2.2.2))
  have hmaj : Integrable maj Λ :=
    (integrable_exp_neg_abs_of_poly hσ00 hσ ha).mul_prod
      ((integrable_exp_neg_abs_of_poly hσ00 hσ ha).mul_prod
        ((integrable_momMajorant ha).mul_prod (integrable_momMajorant ha)))
  have hdom : Integrable (fun q : ((Vec3 × Vec3) × Vec3 × Vec3) × (ℝ × ℝ × Vec2 × Vec2) =>
      (‖h₁ q.1.1‖ * ‖h₂ q.1.2‖) * (m⁻¹ * m⁻¹ * maj q.2)) (volume.prod Λ) :=
    (hi₁.norm.mul_prod hi₂.norm).mul_prod (hmaj.const_mul _)
  have hσae : ∀ᵐ lam ∂σ, m ≤ lam := by
    rw [ae_iff, show {lam : ℝ | ¬ m ≤ lam} = Set.Iio m from Set.ext fun _ => not_le]
    exact hσ0
  have hΛae : ∀ᵐ l ∂Λ, m ≤ l.1 ∧ m ≤ l.2.1 := by
    have h1 : ∀ᵐ l ∂Λ, m ≤ l.1 := Measure.quasiMeasurePreserving_fst.ae hσae
    have h2 : ∀ᵐ l ∂Λ, m ≤ l.2.1 :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae hσae
    exact h1.and h2
  have hJ : Integrable J (volume.prod Λ) := by
    refine hdom.mono' hJm ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hΛae] with q hq
    have hnn : 0 ≤ maj q.2 := by simp only [maj, momMajorant]; positivity
    by_cases hz₁ : h₁ q.1.1 = 0
    · simp only [J, hz₁, zero_mul, norm_zero, le_refl]
    by_cases hz₂ : h₂ q.1.2 = 0
    · simp only [J, hz₂, map_zero, mul_zero, zero_mul, norm_zero, le_refl]
    obtain ⟨h1a, h1b⟩ := hs₁ _ hz₁
    obtain ⟨h2a, h2b⟩ := hs₂ _ hz₂
    have hk₁ := norm_shellKernel_le hm hα' (v := sep q.1.1.1 q.1.2.1)
      (show 2 * α ≤ q.1.1.1.1 + q.1.2.1.1 + t by linarith) hq.1 q.2.2.2.1
    have hk₂ := norm_shellKernel_le hm hα' (v := sep q.1.1.2 q.1.2.2)
      (show 2 * α ≤ q.1.1.2.1 + q.1.2.2.1 + t by linarith) hq.2 q.2.2.2.2
    have hmn := momMajorant_nonneg (2 * α / 3) q.2.2.2.1
    calc ‖J q‖ = (‖h₁ q.1.1‖ * ‖h₂ q.1.2‖) *
          (‖shellKernel (sep q.1.1.1 q.1.2.1) q.2.1 q.2.2.2.1‖ *
            ‖shellKernel (sep q.1.1.2 q.1.2.2) q.2.2.1 q.2.2.2.2‖) := by
          simp only [J, norm_mul, RCLike.norm_conj]
      _ ≤ (‖h₁ q.1.1‖ * ‖h₂ q.1.2‖) *
          ((m⁻¹ * (Real.exp (-(2 * α / 3 * |q.2.1|)) * momMajorant (2 * α / 3) q.2.2.2.1)) *
            (m⁻¹ * (Real.exp (-(2 * α / 3 * |q.2.2.1|)) *
              momMajorant (2 * α / 3) q.2.2.2.2))) := by
          gcongr
      _ = _ := by
          simp only [maj, ← ha_def]
          ring
  -- the spectral integral at fixed Euclidean points
  have hJae := hJ.prod_right_ae
  have hsep : ∀ x x' : Vec3, G (sub3 (theta3 x) (add3 x' (t, 0, 0))) = G (sep x x') :=
    fun x x' => by
      rw [← hGe]
      congr 1
      ext <;> simp only [neg3, sub3, theta3, add3, sep] <;> ring
  have hl : ∀ᵐ p, ∫ l, J (p, l) ∂Λ = lhs p := by
    filter_upwards [hJae] with p hp
    simp only [lhs, hsep]
    by_cases hz₁ : h₁ p.1 = 0
    · simp only [J, hz₁, zero_mul, integral_zero]
    by_cases hz₂ : h₂ p.2 = 0
    · simp only [J, hz₂, map_zero, mul_zero, zero_mul, integral_zero]
    obtain ⟨h1a, h1b⟩ := hs₁ _ hz₁
    obtain ⟨h2a, h2b⟩ := hs₂ _ hz₂
    have hne : h₁ p.1 * starRingEnd ℂ (h₂ p.2) ≠ 0 :=
      mul_ne_zero hz₁ ((map_ne_zero _).mpr hz₂)
    have hEE : Integrable (fun l : ℝ × ℝ × Vec2 × Vec2 =>
        shellKernel (sep p.1.1 p.2.1) l.1 l.2.2.1 * shellKernel (sep p.1.2 p.2.2) l.2.1 l.2.2.2) Λ :=
      (integrable_const_mul_iff (IsUnit.mk0 _ hne) _).mp hp
    simp only [J]
    rw [integral_const_mul, twoPoint_mul_eq hG
      (show 0 < p.1.1.1 + p.2.1.1 + t by linarith) (show 0 < p.1.2.1 + p.2.2.1 + t by linarith)]
    congr 1
    rw [hΛ, integral_prod _ hEE]
    refine integral_congr_ae ?_
    filter_upwards [hEE.prod_right_ae] with lam₁ hlam₁
    exact integral_prod _ hlam₁
  have hr : ∀ l, ∫ p, J (p, l) = crossedIntegrand h₁ h₂ t l.1 l.2.1 l.2.2 := fun l => by
    simp only [crossedIntegrand, pairShellTransform]
    rw [← integral_conj, ← integral_prod_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [J, sep, shellKernel_factor, map_mul]
    have he : Complex.exp (-((t * (shellEnergy l.1 l.2.2.1 + shellEnergy l.2.1 l.2.2.2) : ℝ) : ℂ)) =
        Complex.exp (-((t * shellEnergy l.1 l.2.2.1 : ℝ) : ℂ)) *
          Complex.exp (-((t * shellEnergy l.2.1 l.2.2.2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he]
    push_cast
    simp only [div_eq_mul_inv, mul_inv, one_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · exact hJ.integral_prod_left.congr hl
  · have h := hJ.integral_prod_right
    simp only [hr] at h
    exact h
  · rw [← integral_congr_ae hl, ← integral_congr_ae (Eventually.of_forall hr)]
    exact integral_integral_swap hJ

/-! #### Fourier analysis of the spatial pair profile -/

/-- Identification of `Vec2` with the Euclidean plane. -/
private noncomputable def euclid2 : Vec2 ≃L[ℝ] WithLp 2 (ℝ × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm

private lemma measurePreserving_euclid2 : MeasurePreserving euclid2 volume volume :=
  WithLp.volume_preserving_toLp ℝ ℝ

private lemma inner_euclid2 (x y : Vec2) : inner ℝ (euclid2 x) (euclid2 y) = dot2 x y := by
  change inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = dot2 x y
  simp only [WithLp.prod_inner_apply, dot2, RCLike.inner_apply, conj_trivial]
  ring

/-- Identification of `Vec2 × Vec2` with a four-dimensional Euclidean space. -/
private noncomputable def euclid4 :
    (Vec2 × Vec2) ≃L[ℝ] WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)) :=
  (euclid2.prodCongr euclid2).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ))).symm

private lemma measurePreserving_euclid4 : MeasurePreserving euclid4 volume volume :=
  (WithLp.volume_preserving_toLp (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ))).comp
    (measurePreserving_euclid2.prod measurePreserving_euclid2)

private lemma inner_euclid4 (q y : Vec2 × Vec2) :
    inner ℝ (euclid4 q) (euclid4 y) = dot2 q.1 y.1 + dot2 q.2 y.2 := by
  rw [← inner_euclid2, ← inner_euclid2]
  exact WithLp.prod_inner_apply _ _

/-- Centre and difference coordinates of a pair of spatial points. -/
private noncomputable def pairCentreDiff : (Vec2 × Vec2) ≃L[ℝ] (Vec2 × Vec2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => ((1 / 2 : ℝ) • (y.1 + y.2), y.1 - y.2)
      invFun := fun y => (y.1 + (1 / 2 : ℝ) • y.2, y.1 - (1 / 2 : ℝ) • y.2)
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun r y => by ext <;> simp <;> ring
      left_inv := fun y => by ext <;> simp <;> ring
      right_inv := fun y => by ext <;> simp <;> ring }

private lemma pairCentreDiff_apply (y : Vec2 × Vec2) :
    pairCentreDiff y = ((1 / 2 : ℝ) • (y.1 + y.2), y.1 - y.2) := rfl

private lemma measurePreserving_pairReflections :
    MeasurePreserving (fun y : Vec2 × Vec2 => (-y.2, -y.1)) volume volume ∧
    MeasurePreserving (fun y : Vec2 × Vec2 => (y.1, y.1 - y.2)) volume volume ∧
    MeasurePreserving (fun y : Vec2 × Vec2 => ((1 / 2 : ℝ) • y.2 - y.1, y.2)) volume volume := by
  refine ⟨measurePreserving_of_affine_involution _ (by fun_prop) (fun x y => ?_) (fun x => ?_),
    measurePreserving_of_affine_involution _ (by fun_prop) (fun x y => ?_) (fun x => ?_),
    measurePreserving_of_affine_involution _ (by fun_prop) (fun x y => ?_) (fun x => ?_)⟩ <;>
  ext <;> simp <;> ring

private lemma measurePreserving_pairCentreDiff : MeasurePreserving pairCentreDiff volume volume := by
  obtain ⟨h1, h2, h3⟩ := measurePreserving_pairReflections
  convert h3.comp (h2.comp h1) using 1
  funext y
  rw [pairCentreDiff_apply]
  ext <;> simp <;> ring

/-- Recombination `(a, η) ↦ (a + η / 2, a - η / 2)`. -/
private lemma measurePreserving_pairRecombine :
    MeasurePreserving (fun y : Vec2 × Vec2 =>
      (y.1 + (1 / 2 : ℝ) • y.2, y.1 - (1 / 2 : ℝ) • y.2)) volume volume := by
  obtain ⟨h1, h2, h3⟩ := measurePreserving_pairReflections
  convert h1.comp (h2.comp h3) using 1
  funext y
  ext <;> simp <;> ring

/-- Phase of the profile transform. -/
private noncomputable def profilePhase (q y : Vec2 × Vec2) : ℝ :=
  dot2 (add2 (smul2 (1 / 2) q.1) q.2) y.1 + dot2 (sub2 (smul2 (1 / 2) q.1) q.2) y.2

private lemma inner_profilePhase (q y : Vec2 × Vec2) :
    inner ℝ (euclid4 q) ((pairCentreDiff.trans euclid4) y) = profilePhase q y := by
  change inner ℝ (euclid4 q) (euclid4 (pairCentreDiff y)) = _
  rw [inner_euclid4, pairCentreDiff_apply]
  simp only [profilePhase, dot2, add2, sub2, smul2, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

private lemma measurePreserving_centreDiff_euclid4 :
    MeasurePreserving (pairCentreDiff.trans euclid4) volume volume :=
  measurePreserving_euclid4.comp measurePreserving_pairCentreDiff

private lemma two_pi_pow_ne_zero (n : ℕ) : (2 * Real.pi : ℂ) ^ n ≠ 0 :=
  pow_ne_zero _ (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))

/-- The spatial profile transform is a Schwartz function of the two points. -/
private lemma orderedPairProfileFT_schwartz {f : Vec2 × Vec2 → ℂ} (hf : IsSmoothCompactProfile f) :
    ∃ Φ : SchwartzMap (Vec2 × Vec2) ℂ, ∀ y, Φ y = orderedPairProfileFT f y.1 y.2 := by
  obtain ⟨Φ, hΦ⟩ := exists_schwartz_fourier euclid4 (pairCentreDiff.trans euclid4)
    measurePreserving_euclid4 profilePhase inner_profilePhase f hf.1 hf.2
  refine ⟨((2 * Real.pi : ℂ) ^ 4)⁻¹ • Φ, fun y => ?_⟩
  rw [_root_.smul_apply, hΦ, smul_eq_mul]
  rfl

/-- Fourier inversion of the spatial profile transform. -/
private lemma orderedPairProfileFT_inversion {f : Vec2 × Vec2 → ℂ} (hf : IsSmoothCompactProfile f)
    (p₁ p₂ : Vec2) :
    ∫ y : Vec2 × Vec2, orderedPairProfileFT f y.1 y.2 *
      Complex.exp (-(Complex.I * ((dot2 p₁ y.1 + dot2 p₂ y.2 : ℝ) : ℂ))) =
      f (add2 p₁ p₂, smul2 (1 / 2) (sub2 p₁ p₂)) := by
  obtain ⟨Φ, hΦ⟩ := exists_schwartz_fourier euclid4 (pairCentreDiff.trans euclid4)
    measurePreserving_euclid4 profilePhase inner_profilePhase f hf.1 hf.2
  have hint : Integrable (fun y => ∫ q, f q *
      Complex.exp (Complex.I * ((profilePhase q y : ℝ) : ℂ))) := by
    refine Φ.integrable.congr (Eventually.of_forall fun y => hΦ y)
  have h := fourier_inversion_angular euclid4 (pairCentreDiff.trans euclid4)
    measurePreserving_euclid4 measurePreserving_centreDiff_euclid4 profilePhase inner_profilePhase
    f hf.1.continuous (hf.1.continuous.integrable_of_hasCompactSupport hf.2) hint
    (add2 p₁ p₂, smul2 (1 / 2) (sub2 p₁ p₂))
  have hrank : Module.finrank ℝ (WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ))) = 4 := by
    rw [← euclid4.toLinearEquiv.finrank_eq]
    simp
  rw [hrank] at h
  rw [← mul_right_inj' (two_pi_pow_ne_zero 4), ← h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hphase : profilePhase (add2 p₁ p₂, smul2 (1 / 2) (sub2 p₁ p₂)) y =
      dot2 p₁ y.1 + dot2 p₂ y.2 := by
    simp only [profilePhase, dot2, add2, sub2, smul2]
    ring
  simp only [hphase]
  rw [← mul_assoc]
  congr 1
  change (2 * Real.pi : ℂ) ^ 4 * (((2 * Real.pi : ℂ) ^ 4)⁻¹ * _) = _
  rw [mul_inv_cancel_left₀ (two_pi_pow_ne_zero 4)]
  rfl

private lemma norm_cexp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I r

private lemma norm_cexp_neg_I_mul_ofReal (r : ℝ) : ‖Complex.exp (-(Complex.I * (r : ℂ)))‖ = 1 := by
  rw [show -(Complex.I * (r : ℂ)) = Complex.I * ((-r : ℝ) : ℂ) by push_cast; ring]
  exact norm_cexp_I_mul_ofReal (-r)

private lemma continuous_dot2_pair : Continuous fun p : Vec2 × Vec2 => dot2 p.1 p.2 := by
  unfold dot2
  fun_prop

/-- Planar Parseval identity for shifted Fourier integrals. -/
private lemma planar_parseval_shift (f₁ g₁ : Vec2 → ℂ) (hf₁ : Continuous f₁) (hf₁i : Integrable f₁)
    (hg₁i : Integrable g₁)
    (hA : Integrable (fun a : Vec2 => ∫ P, f₁ P * Complex.exp (Complex.I * ((dot2 P a : ℝ) : ℂ))))
    (X : Vec2) :
    ∫ a : Vec2, (∫ P, f₁ P * Complex.exp (Complex.I * ((dot2 P (a - (1 / 2 : ℝ) • X) : ℝ) : ℂ))) *
      starRingEnd ℂ
        (∫ P, g₁ P * Complex.exp (Complex.I * ((dot2 P (a + (1 / 2 : ℝ) • X) : ℝ) : ℂ))) =
      (2 * Real.pi : ℂ) ^ 2 * ∫ P : Vec2,
        Complex.exp (-(Complex.I * ((dot2 P X : ℝ) : ℂ))) * (f₁ P * starRingEnd ℂ (g₁ P)) := by
  set A : Vec2 → ℂ := fun a => ∫ P, f₁ P * Complex.exp (Complex.I * ((dot2 P a : ℝ) : ℂ))
    with hA_def
  have hinv : ∀ P : Vec2, ∫ a, A a * Complex.exp (-(Complex.I * ((dot2 P a : ℝ) : ℂ))) =
      (2 * Real.pi : ℂ) ^ 2 * f₁ P := fun P => by
    have h := fourier_inversion_angular euclid2 euclid2 measurePreserving_euclid2
      measurePreserving_euclid2 dot2 inner_euclid2 f₁ hf₁ hf₁i hA P
    have hrank : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
      rw [← euclid2.toLinearEquiv.finrank_eq]
      simp
    rwa [hrank] at h
  have hconj : ∀ a : Vec2, starRingEnd ℂ
      (∫ P, g₁ P * Complex.exp (Complex.I * ((dot2 P (a + (1 / 2 : ℝ) • X) : ℝ) : ℂ))) =
      ∫ P, starRingEnd ℂ (g₁ P) *
        Complex.exp (-(Complex.I * ((dot2 P (a + (1 / 2 : ℝ) • X) : ℝ) : ℂ))) := fun a => by
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hAs : Integrable (fun a : Vec2 => A (a - (1 / 2 : ℝ) • X)) := hA.comp_sub_right _
  have hg' : Integrable (fun P : Vec2 => starRingEnd ℂ (g₁ P)) :=
    (Complex.conjLIE.integrable_comp_iff).mpr hg₁i
  have hjoint : Integrable (Function.uncurry fun (a P : Vec2) =>
      A (a - (1 / 2 : ℝ) • X) * (starRingEnd ℂ (g₁ P) *
        Complex.exp (-(Complex.I * ((dot2 P (a + (1 / 2 : ℝ) • X) : ℝ) : ℂ)))))
      (volume.prod volume) := by
    have hcont : Continuous fun q : Vec2 × Vec2 =>
        Complex.exp (-(Complex.I * ((dot2 q.2 (q.1 + (1 / 2 : ℝ) • X) : ℝ) : ℂ))) := by
      have h := continuous_dot2_pair.comp
        (by fun_prop : Continuous fun q : Vec2 × Vec2 => (q.2, q.1 + (1 / 2 : ℝ) • X))
      simp only [Function.comp_def] at h
      fun_prop
    refine ((hAs.mul_prod hg').mul_bdd (c := 1) hcont.aestronglyMeasurable
      (Eventually.of_forall fun q => (norm_cexp_neg_I_mul_ofReal _).le)).congr
      (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry]
    ring
  calc ∫ a : Vec2, A (a - (1 / 2 : ℝ) • X) * starRingEnd ℂ
        (∫ P, g₁ P * Complex.exp (Complex.I * ((dot2 P (a + (1 / 2 : ℝ) • X) : ℝ) : ℂ)))
      = ∫ a : Vec2, ∫ P : Vec2, A (a - (1 / 2 : ℝ) • X) * (starRingEnd ℂ (g₁ P) *
          Complex.exp (-(Complex.I * ((dot2 P (a + (1 / 2 : ℝ) • X) : ℝ) : ℂ)))) := by
        simp only [hconj, integral_const_mul]
    _ = ∫ P : Vec2, ∫ a : Vec2, A (a - (1 / 2 : ℝ) • X) * (starRingEnd ℂ (g₁ P) *
          Complex.exp (-(Complex.I * ((dot2 P (a + (1 / 2 : ℝ) • X) : ℝ) : ℂ)))) :=
        integral_integral_swap hjoint
    _ = ∫ P : Vec2, (2 * Real.pi : ℂ) ^ 2 *
          (Complex.exp (-(Complex.I * ((dot2 P X : ℝ) : ℂ))) * (f₁ P * starRingEnd ℂ (g₁ P))) := by
        refine integral_congr_ae (Eventually.of_forall fun P => ?_)
        simp only
        have hshift := integral_sub_right_eq_self (μ := (volume : Measure Vec2))
          (fun a : Vec2 => A a * (starRingEnd ℂ (g₁ P) *
            Complex.exp (-(Complex.I * ((dot2 P (a + X) : ℝ) : ℂ))))) ((1 / 2 : ℝ) • X)
        have hpt : ∀ a : Vec2, a - (1 / 2 : ℝ) • X + X = a + (1 / 2 : ℝ) • X := fun a => by
          ext <;> simp <;> ring
        simp only [hpt] at hshift
        rw [hshift]
        have hsplit : ∀ a : Vec2, A a * (starRingEnd ℂ (g₁ P) *
            Complex.exp (-(Complex.I * ((dot2 P (a + X) : ℝ) : ℂ)))) =
            (starRingEnd ℂ (g₁ P) * Complex.exp (-(Complex.I * ((dot2 P X : ℝ) : ℂ)))) *
              (A a * Complex.exp (-(Complex.I * ((dot2 P a : ℝ) : ℂ)))) := fun a => by
          have he : Complex.exp (-(Complex.I * ((dot2 P (a + X) : ℝ) : ℂ))) =
              Complex.exp (-(Complex.I * ((dot2 P X : ℝ) : ℂ))) *
                Complex.exp (-(Complex.I * ((dot2 P a : ℝ) : ℂ))) := by
            rw [← Complex.exp_add]
            congr 1
            simp only [dot2, Prod.fst_add, Prod.snd_add]
            push_cast
            ring
          rw [he]
          ring
        simp only [hsplit]
        rw [integral_const_mul, hinv]
        ring
    _ = _ := integral_const_mul _ _

private lemma integral_comp_of_measurePreserving {α β E : Type} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
    {φ : α → β} (hφ : MeasurePreserving φ μ ν) {g : β → E} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  conv_rhs => rw [← hφ.map_eq]
  exact (integral_map hφ.measurable.aemeasurable (by rw [hφ.map_eq]; exact hg)).symm

private lemma integral_volume_prod {α β : Type} [MeasureSpace α] [MeasureSpace β]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)] {g : α × β → ℂ}
    (hg : Integrable g) : ∫ z, g z = ∫ x, ∫ y, g (x, y) :=
  integral_prod g hg

private lemma integral_volume_prod_symm {α β : Type} [MeasureSpace α] [MeasureSpace β]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)] {g : α × β → ℂ}
    (hg : Integrable g) : ∫ z, g z = ∫ y, ∫ x, g (x, y) :=
  integral_prod_symm g hg

/-- Partial Fourier integral of a profile in the relative momentum. -/
private noncomputable def relativeTransform (f : Vec2 × Vec2 → ℂ) (η P : Vec2) : ℂ :=
  ∫ k : Vec2, f (P, k) * Complex.exp (Complex.I * ((dot2 k η : ℝ) : ℂ))

private lemma relativeTransform_props {f : Vec2 × Vec2 → ℂ} (hf : IsSmoothCompactProfile f) (η : Vec2) :
    Continuous (relativeTransform f η) ∧ Integrable (relativeTransform f η) ∧
    (∀ a : Vec2, orderedPairProfileFT f (a + (1 / 2 : ℝ) • η) (a - (1 / 2 : ℝ) • η) =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ P, relativeTransform f η P *
        Complex.exp (Complex.I * ((dot2 P a : ℝ) : ℂ))) ∧
    Integrable (fun a : Vec2 => ∫ P, relativeTransform f η P *
      Complex.exp (Complex.I * ((dot2 P a : ℝ) : ℂ))) := by
  have hfc := hf.1.continuous
  have hk : Continuous fun q : Vec2 × Vec2 =>
      Complex.exp (Complex.I * ((dot2 q.2 η : ℝ) : ℂ)) := by
    have h := continuous_dot2_pair.comp (by fun_prop : Continuous fun q : Vec2 × Vec2 => (q.2, η))
    simp only [Function.comp_def] at h
    fun_prop
  have hP : ∀ a : Vec2, Continuous fun q : Vec2 × Vec2 =>
      Complex.exp (Complex.I * ((dot2 q.1 a : ℝ) : ℂ)) := fun a => by
    have h := continuous_dot2_pair.comp (by fun_prop : Continuous fun q : Vec2 × Vec2 => (q.1, a))
    simp only [Function.comp_def] at h
    fun_prop
  have hi : Integrable (fun q : Vec2 × Vec2 => f q *
      Complex.exp (Complex.I * ((dot2 q.2 η : ℝ) : ℂ))) :=
    (hfc.mul hk).integrable_of_hasCompactSupport hf.2.mul_right
  have hcont : Continuous (relativeTransform f η) := by
    obtain ⟨M, hM⟩ := hf.2.exists_bound_of_continuous hfc
    have hK₂ : IsCompact (Prod.snd '' tsupport f) := hf.2.isCompact.image continuous_snd
    refine continuous_of_dominated (bound := (Prod.snd '' tsupport f).indicator fun _ => M)
      (fun P => ?_) (fun P => Eventually.of_forall fun k => ?_) ?_
      (Eventually.of_forall fun k => ?_)
    · exact ((hfc.mul hk).comp (by fun_prop : Continuous fun k : Vec2 =>
        (P, k))).aestronglyMeasurable
    · rw [norm_mul, norm_cexp_I_mul_ofReal, mul_one]
      by_cases hz : f (P, k) = 0
      · rw [hz, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => (norm_nonneg _).trans (hM 0)) _
      · rw [Set.indicator_of_mem (show k ∈ Prod.snd '' tsupport f from
          ⟨(P, k), subset_tsupport _ hz, rfl⟩)]
        exact hM _
    · exact (integrable_indicator_iff hK₂.measurableSet).mpr
        (integrableOn_const hK₂.measure_lt_top.ne)
    · exact (hfc.mul hk).comp (by fun_prop : Continuous fun P : Vec2 => (P, k))
  have hform : ∀ a : Vec2, orderedPairProfileFT f (a + (1 / 2 : ℝ) • η) (a - (1 / 2 : ℝ) • η) =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ P, relativeTransform f η P *
        Complex.exp (Complex.I * ((dot2 P a : ℝ) : ℂ)) := fun a => by
    have hi2 : Integrable (fun q : Vec2 × Vec2 => f q *
        Complex.exp (Complex.I * ((dot2 q.2 η : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((dot2 q.1 a : ℝ) : ℂ))) :=
      ((hfc.mul hk).mul (hP a)).integrable_of_hasCompactSupport hf.2.mul_right.mul_right
    unfold orderedPairProfileFT
    congr 1
    simp only [relativeTransform, ← integral_mul_const]
    rw [← integral_prod _ hi2]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [dot2, add2, sub2, smul2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast
    ring
  refine ⟨hcont, hi.integral_prod_left, hform, ?_⟩
  obtain ⟨Φ, hΦ⟩ := orderedPairProfileFT_schwartz hf
  let Φ' : SchwartzMap (Vec2 × Vec2) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ pairCentreDiff.symm Φ
  have hΦ' : ∀ a : Vec2, Φ' (a, η) =
      orderedPairProfileFT f (a + (1 / 2 : ℝ) • η) (a - (1 / 2 : ℝ) • η) := fun a => hΦ _
  have hbd : ∀ y, (1 + ‖y‖) ^ 3 * ‖Φ' y‖ ≤
      2 ^ 3 * ((Finset.Iic (3, 0)).sup fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) Φ' :=
    fun y => by
      have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (3, 0)) (k := 3) (n := 0)
        le_rfl le_rfl Φ' y
      rwa [norm_iteratedFDeriv_zero] at h
  set C := 2 ^ 3 * ((Finset.Iic (3, 0)).sup fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) Φ'
  have hslice : Integrable (fun a : Vec2 => Φ' (a, η)) := by
    have hrank : (Module.finrank ℝ Vec2 : ℝ) < 3 := by
      have : Module.finrank ℝ Vec2 = 2 := by simp [Vec2]
      rw [this]
      norm_num
    refine ((integrable_one_add_norm (μ := (volume : Measure Vec2)) hrank).const_mul C).mono'
      (Φ'.continuous.comp (by fun_prop : Continuous fun a : Vec2 => (a, η))).aestronglyMeasurable
      (Eventually.of_forall fun a => ?_)
    have h1 : 0 < 1 + ‖a‖ := by positivity
    have h2 : (1 + ‖a‖) ^ 3 * ‖Φ' (a, η)‖ ≤ C := by
      refine le_trans ?_ (hbd (a, η))
      gcongr
      exact norm_fst_le (a, η)
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1.le, Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
    exact h2
  refine (hslice.const_mul ((2 * Real.pi : ℂ) ^ 4)).congr (Eventually.of_forall fun a => ?_)
  simp only [hΦ', hform]
  rw [mul_inv_cancel_left₀ (two_pi_pow_ne_zero 4)]

/-- Parseval identity in the common centre variable of two spatial profiles. -/
private lemma profile_parseval {f g : Vec2 × Vec2 → ℂ} (hf : IsSmoothCompactProfile f)
    (hg : IsSmoothCompactProfile g) (X η η' : Vec2) :
    ∫ a : Vec2, orderedPairProfileFT f (a - (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • η)
        (a - (1 / 2 : ℝ) • X - (1 / 2 : ℝ) • η) *
      starRingEnd ℂ (orderedPairProfileFT g (a + (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • η')
        (a + (1 / 2 : ℝ) • X - (1 / 2 : ℝ) • η')) =
      ((2 * Real.pi : ℂ) ^ 6)⁻¹ * ∫ P : Vec2,
        Complex.exp (-(Complex.I * ((dot2 P X : ℝ) : ℂ))) *
          (relativeTransform f η P * starRingEnd ℂ (relativeTransform g η' P)) := by
  obtain ⟨hfc, hfi, hff, hfA⟩ := relativeTransform_props hf η
  obtain ⟨-, hgi, hgf, -⟩ := relativeTransform_props hg η'
  have h := planar_parseval_shift _ _ hfc hfi hgi hfA X
  simp only [hff, hgf, map_mul, map_inv₀, map_pow, Complex.conj_ofReal, map_ofNat]
  rw [show ((2 * Real.pi : ℂ) ^ 6)⁻¹ = ((2 * Real.pi : ℂ) ^ 4)⁻¹ * ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
      (2 * Real.pi : ℂ) ^ 2 by
    have := two_pi_pow_ne_zero 1
    rw [pow_one] at this
    field_simp, mul_assoc, ← h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only
  ring

/-- Momentum-side Fubini identity for the tested spatial Fourier transform. -/
private lemma tested_transform_fubini {f g : Vec2 × Vec2 → ℂ} (hf : IsSmoothCompactProfile f)
    (hg : IsSmoothCompactProfile g) (U : Vec2 × Vec2 × Vec2 → ℝ) (hU : Integrable U) :
    ∫ P : Vec2, ∫ k : Vec2, ∫ k' : Vec2, f (P, k) * starRingEnd ℂ (g (P, k')) *
      (∫ y : Vec2, ∫ y' : Vec2, Complex.exp (Complex.I * ((dot2 k y - dot2 k' y' : ℝ) : ℂ)) *
        ∫ X : Vec2, Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) * (U (X, y, y') : ℂ)) =
    ∫ ξ : Vec2 × Vec2 × Vec2, (U ξ : ℂ) * ∫ P : Vec2,
      Complex.exp (-(Complex.I * ((dot2 P ξ.1 : ℝ) : ℂ))) *
        (relativeTransform f ξ.2.1 P * starRingEnd ℂ (relativeTransform g ξ.2.2 P)) := by
  have hUc : Integrable (fun ξ => (U ξ : ℂ)) := hU.ofReal
  let fg : Vec2 × Vec2 × Vec2 → ℂ := fun Z => f (Z.1, Z.2.1) * starRingEnd ℂ (g (Z.1, Z.2.2))
  have hfgc : Continuous fg :=
    (hf.1.continuous.comp (by fun_prop)).mul
      (Complex.continuous_conj.comp (hg.1.continuous.comp (by fun_prop)))
  have hfgs : HasCompactSupport fg := by
    refine HasCompactSupport.intro ((hf.2.isCompact.image continuous_fst).prod
      ((hf.2.isCompact.image continuous_snd).prod (hg.2.isCompact.image continuous_snd)))
      fun Z hZ => ?_
    by_contra hne
    have h1 : f (Z.1, Z.2.1) ≠ 0 := left_ne_zero_of_mul hne
    have h2 : g (Z.1, Z.2.2) ≠ 0 := fun h => hne (by simp only [fg, h, map_zero, mul_zero])
    exact hZ ⟨⟨_, subset_tsupport _ h1, rfl⟩, ⟨_, subset_tsupport _ h1, rfl⟩,
      ⟨_, subset_tsupport _ h2, rfl⟩⟩
  have hfgi : Integrable fg := hfgc.integrable_of_hasCompactSupport hfgs
  let ph : (Vec2 × Vec2 × Vec2) × (Vec2 × Vec2 × Vec2) → ℂ := fun q =>
    Complex.exp (Complex.I *
      ((dot2 q.1.2.1 q.2.2.1 - dot2 q.1.2.2 q.2.2.2 - dot2 q.1.1 q.2.1 : ℝ) : ℂ))
  have hphc : Continuous ph := by
    simp only [ph, dot2]
    fun_prop
  have hphn : ∀ q, ‖ph q‖ = 1 := fun q => norm_cexp_I_mul_ofReal _
  have hJ : Integrable (fun q : (Vec2 × Vec2 × Vec2) × (Vec2 × Vec2 × Vec2) =>
      fg q.1 * (ph q * (U q.2 : ℂ))) (volume.prod volume) := by
    refine ((hfgi.mul_prod hUc).bdd_mul (c := 1) hphc.aestronglyMeasurable
      (Eventually.of_forall fun q => (hphn q).le)).congr (Eventually.of_forall fun q => ?_)
    simp only
    ring
  have hslice : ∀ Z, Integrable (fun ξ => ph (Z, ξ) * (U ξ : ℂ)) := fun Z =>
    hUc.bdd_mul (c := 1) (hphc.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => (hphn (Z, ξ)).le)
  have hW : ∀ Z : Vec2 × Vec2 × Vec2,
      ∫ y : Vec2, ∫ y' : Vec2, Complex.exp (Complex.I * ((dot2 Z.2.1 y - dot2 Z.2.2 y' : ℝ) : ℂ)) *
        ∫ X : Vec2, Complex.exp (-Complex.I * ((dot2 Z.1 X : ℝ) : ℂ)) * (U (X, y, y') : ℂ) =
      ∫ ξ, ph (Z, ξ) * (U ξ : ℂ) := fun Z => by
    rw [integral_volume_prod_symm (hslice Z),
      integral_volume_prod (hslice Z).integral_prod_right]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [ph]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hWi : Integrable (fun Z : Vec2 × Vec2 × Vec2 => fg Z * ∫ ξ, ph (Z, ξ) * (U ξ : ℂ)) := by
    have h := hJ.integral_prod_left
    simp only [integral_const_mul] at h
    exact h
  calc ∫ P : Vec2, ∫ k : Vec2, ∫ k' : Vec2, f (P, k) * starRingEnd ℂ (g (P, k')) *
      (∫ y : Vec2, ∫ y' : Vec2, Complex.exp (Complex.I * ((dot2 k y - dot2 k' y' : ℝ) : ℂ)) *
        ∫ X : Vec2, Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) * (U (X, y, y') : ℂ))
      = ∫ Z : Vec2 × Vec2 × Vec2, fg Z * ∫ ξ, ph (Z, ξ) * (U ξ : ℂ) := by
        rw [integral_volume_prod hWi]
        refine integral_congr_ae ?_
        filter_upwards [hWi.prod_right_ae] with P hP
        rw [integral_volume_prod hP]
        refine integral_congr_ae (Eventually.of_forall fun k => ?_)
        refine integral_congr_ae (Eventually.of_forall fun k' => ?_)
        simp only [fg]
        rw [← hW (P, k, k')]
    _ = ∫ Z : Vec2 × Vec2 × Vec2, ∫ ξ, fg Z * (ph (Z, ξ) * (U ξ : ℂ)) := by
        simp only [integral_const_mul]
    _ = ∫ ξ, ∫ Z : Vec2 × Vec2 × Vec2, fg Z * (ph (Z, ξ) * (U ξ : ℂ)) :=
        integral_integral_swap hJ
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp only
        have h1 : ∀ Z, fg Z * (ph (Z, ξ) * (U ξ : ℂ)) = (U ξ : ℂ) * (fg Z * ph (Z, ξ)) :=
          fun Z => by ring
        simp only [h1]
        rw [integral_const_mul]
        congr 1
        have hint : Integrable (fun Z => fg Z * ph (Z, ξ)) :=
          (hfgc.mul (hphc.comp (by fun_prop))).integrable_of_hasCompactSupport hfgs.mul_right
        rw [integral_volume_prod hint]
        refine integral_congr_ae (Eventually.of_forall fun P => ?_)
        simp only [relativeTransform]
        rw [← integral_conj, ← integral_prod_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun κ => ?_)
        simp only [fg, ph, map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
        have h2 : Complex.exp (Complex.I *
            ((dot2 κ.1 ξ.2.1 - dot2 κ.2 ξ.2.2 - dot2 P ξ.1 : ℝ) : ℂ)) =
            Complex.exp (-(Complex.I * ((dot2 P ξ.1 : ℝ) : ℂ))) *
              (Complex.exp (Complex.I * ((dot2 κ.1 ξ.2.1 : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ((dot2 κ.2 ξ.2.2 : ℝ) : ℂ))) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [h2]
        ring

/-- Spatial centres as functions of the common centre and the pair coordinates. -/
private noncomputable def centreSubst (q : Vec2 × Vec2 × Vec2 × Vec2) : (Vec2 × Vec2) × Vec2 × Vec2 :=
  ((q.1 - (1 / 2 : ℝ) • q.2.1 + (1 / 2 : ℝ) • q.2.2.1,
      q.1 - (1 / 2 : ℝ) • q.2.1 - (1 / 2 : ℝ) • q.2.2.1),
    (q.1 + (1 / 2 : ℝ) • q.2.1 + (1 / 2 : ℝ) • q.2.2.2,
      q.1 + (1 / 2 : ℝ) • q.2.1 - (1 / 2 : ℝ) • q.2.2.2))

private lemma measurePreserving_centreSubst : MeasurePreserving centreSubst volume volume := by
  have hB := measurePreserving_pairRecombine
  have h1 : MeasurePreserving (fun y : Vec2 × Vec2 =>
      (y.1 - (1 / 2 : ℝ) • y.2, y.1 + (1 / 2 : ℝ) • y.2)) volume volume :=
    Measure.measurePreserving_swap.comp hB
  have h2 : MeasurePreserving (fun y : (Vec2 × Vec2) × Vec2 × Vec2 =>
      ((y.1.1, y.2.1), (y.1.2, y.2.2))) volume volume :=
    measurePreserving_of_affine_involution _ (by fun_prop) (fun x y => by ext <;> simp)
      (fun x => rfl)
  have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc : (Vec2 × Vec2) × (Vec2 × Vec2) ≃ᵐ _).symm
      volume volume := volume_preserving_prodAssoc.symm _
  exact (hB.prod hB).comp (h2.comp ((h1.prod (MeasurePreserving.id volume)).comp h3))

/-- The four-current term tested in momentum space equals the smeared density tested against the
two spatial profiles. -/
private lemma tested_density_eq {K : Vec3 → ℝ} (hK : Continuous K) (hKs : HasCompactSupport K)
    {D : Vec3 × Vec3 × Vec3 → ℝ} (hDm : Measurable D) (hD : Integrable D)
    {f g : Vec2 × Vec2 → ℂ} (hf : IsSmoothCompactProfile f) (hg : IsSmoothCompactProfile g)
    (s s' c T : ℝ)
    (hrhs : Integrable (fun w : (Vec2 × Vec2) × Vec2 × Vec2 =>
      orderedPairProfileFT f w.1.1 w.1.2 * starRingEnd ℂ (orderedPairProfileFT g w.2.1 w.2.2) *
        (smearedUrsell4 K D (pairCentres (c + s / 2) (c - s / 2) (c + s' / 2) (c - s' / 2)
          (T - 2 * c) w) : ℂ))) :
    ((2 * Real.pi : ℂ) ^ 6)⁻¹ *
      (∫ P : Vec2, ∫ k : Vec2, ∫ k' : Vec2, f (P, k) * starRingEnd ℂ (g (P, k')) *
        (∫ y : Vec2, ∫ y' : Vec2, Complex.exp (Complex.I * ((dot2 k y - dot2 k' y' : ℝ) : ℂ)) *
          fixedDiskCT (smearedUrsell4 K D) T P s y s' y')) =
    ∫ w : (Vec2 × Vec2) × Vec2 × Vec2,
      orderedPairProfileFT f w.1.1 w.1.2 * starRingEnd ℂ (orderedPairProfileFT g w.2.1 w.2.2) *
        (smearedUrsell4 K D (pairCentres (c + s / 2) (c - s / 2) (c + s' / 2) (c - s' / 2)
          (T - 2 * c) w) : ℂ) := by
  have hU := smearedUrsell4_slice_integrable hK hKs hDm hD (T, s, s')
  have hfub := tested_transform_fubini hf hg _ hU
  simp only [fixedDiskCT]
  have hint := measurePreserving_centreSubst.integrable_comp_of_integrable hrhs
  rw [hfub, ← integral_comp_of_measurePreserving measurePreserving_centreSubst
    hrhs.aestronglyMeasurable, ← integral_const_mul]
  refine Eq.trans ?_ (integral_volume_prod_symm hint).symm
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [Function.comp_apply]
  have hcent : ∀ a : Vec2, pairCentres (c + s / 2) (c - s / 2) (c + s' / 2) (c - s' / 2)
      (T - 2 * c) (centreSubst (a, ξ)) = pairCoordsDiffFun ((T, s, s'), ξ) := fun a => by
    rw [pairCoordsDiffFun_eq]
    ext <;> simp [pairCentres, centreSubst, sub3] <;> ring
  simp only [hcent]
  rw [integral_mul_const, mul_left_comm, ← profile_parseval hf hg ξ.1 ξ.2.1 ξ.2.2, mul_comm]
  rfl

/-! #### Laplace–Fourier transform of the smeared pair function -/

private lemma continuous_shellChar (lam : ℝ) (p : Vec2) : Continuous (shellChar lam p) := by
  unfold shellChar dot2
  fun_prop

private lemma shellChar_add (lam : ℝ) (p : Vec2) (x y : Vec3) :
    shellChar lam p (x + y) = shellChar lam p x * shellChar lam p y := by
  unfold shellChar
  rw [← Complex.exp_add]
  congr 1
  simp only [dot2, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

private lemma shellChar_split (lam : ℝ) (p : Vec2) (a : ℝ) (y : Vec2) :
    shellChar lam p (a, y) = Complex.exp (-((shellEnergy lam p * a : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((dot2 p y : ℝ) : ℂ))) := by
  unfold shellChar
  rw [← Complex.exp_add]
  congr 1

private lemma norm_shellChar (lam : ℝ) (p : Vec2) (x : Vec3) :
    ‖shellChar lam p x‖ = Real.exp (-(shellEnergy lam p * x.1)) := by
  rw [shellChar_split lam p x.1 x.2, norm_mul, norm_cexp_neg_I_mul_ofReal, mul_one,
    Complex.norm_exp]
  simp

/-- Shifted kernel weighted by a character. -/
private lemma shifted_kernel_char {K : Vec3 → ℝ} (hK : Continuous K) (hKs : HasCompactSupport K)
    (lam : ℝ) (p : Vec2) (b : Vec3) :
    Integrable (fun x : Vec3 => (K (sub3 x b) : ℂ) * shellChar lam p x) ∧
    ∫ x : Vec3, (K (sub3 x b) : ℂ) * shellChar lam p x =
      shellChar lam p b * ∫ x : Vec3, shellChar lam p x * (K x : ℂ) ∧
    ∫ x : Vec3, ‖(K (sub3 x b) : ℂ) * shellChar lam p x‖ =
      Real.exp (-(shellEnergy lam p * b.1)) * ∫ x : Vec3, ‖shellChar lam p x * (K x : ℂ)‖ := by
  have hpt : ∀ x : Vec3, (K (sub3 x b) : ℂ) * shellChar lam p x =
      shellChar lam p b * (shellChar lam p (x - b) * (K (x - b) : ℂ)) := fun x => by
    have h1 : shellChar lam p x = shellChar lam p b * shellChar lam p (x - b) := by
      rw [← shellChar_add, add_sub_cancel]
    have h2 : sub3 x b = x - b := rfl
    rw [h1, h2]
    ring
  have hint : Integrable (fun x : Vec3 => shellChar lam p x * (K x : ℂ)) :=
    ((continuous_shellChar lam p).mul (Complex.continuous_ofReal.comp hK)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hKs.comp_left Complex.ofReal_zero))
  simp only [hpt]
  refine ⟨(hint.comp_sub_right b).const_mul _, ?_, ?_⟩
  · rw [integral_const_mul]
    congr 1
    exact integral_sub_right_eq_self (μ := (volume : Measure Vec3))
      (fun x => shellChar lam p x * (K x : ℂ)) b
  · simp only [norm_mul (shellChar lam p b), norm_shellChar lam p b]
    rw [integral_const_mul]
    congr 1
    exact integral_sub_right_eq_self (μ := (volume : Measure Vec3))
      (fun x => ‖shellChar lam p x * (K x : ℂ)‖) b

/-- Laplace–Fourier transform of a pair function smeared with a compactly supported kernel. -/
private lemma pairShellTransform_smeared {K : Vec3 → ℝ} (hK : Continuous K) (hKs : HasCompactSupport K)
    {f : Vec2 × Vec2 → ℂ} (hf : IsSmoothCompactProfile f) (a₁ a₂ lam₁ lam₂ : ℝ) (p₁ p₂ : Vec2) :
    pairShellTransform (fun x => ∫ y : Vec2 × Vec2,
      ((K (sub3 x.1 (a₁, y.1)) * K (sub3 x.2 (a₂, y.2)) : ℝ) : ℂ) *
        orderedPairProfileFT f y.1 y.2) lam₁ lam₂ p₁ p₂ =
      Complex.exp (-((shellEnergy lam₁ p₁ * a₁ + shellEnergy lam₂ p₂ * a₂ : ℝ) : ℂ)) *
        (∫ x : Vec3, shellChar lam₁ p₁ x * (K x : ℂ)) *
        (∫ x : Vec3, shellChar lam₂ p₂ x * (K x : ℂ)) *
        f (add2 p₁ p₂, smul2 (1 / 2) (sub2 p₁ p₂)) := by
  obtain ⟨Φ, hΦ⟩ := orderedPairProfileFT_schwartz hf
  simp only [← hΦ]
  have h₁ := fun y : Vec2 => shifted_kernel_char hK hKs lam₁ p₁ (a₁, y)
  have h₂ := fun y : Vec2 => shifted_kernel_char hK hKs lam₂ p₂ (a₂, y)
  set c₁ : ℂ := ∫ x : Vec3, shellChar lam₁ p₁ x * (K x : ℂ) with hc₁
  set c₂ : ℂ := ∫ x : Vec3, shellChar lam₂ p₂ x * (K x : ℂ) with hc₂
  let Θ : (Vec3 × Vec3) × (Vec2 × Vec2) → ℂ := fun q =>
    Φ q.2 * (((K (sub3 q.1.1 (a₁, q.2.1)) : ℂ) * shellChar lam₁ p₁ q.1.1) *
      ((K (sub3 q.1.2 (a₂, q.2.2)) : ℂ) * shellChar lam₂ p₂ q.1.2))
  have hKc : Continuous fun x : Vec3 => (K x : ℂ) := Complex.continuous_ofReal.comp hK
  have hΘc : Continuous Θ := by
    have hsub₁ : Continuous fun q : (Vec3 × Vec3) × (Vec2 × Vec2) => sub3 q.1.1 (a₁, q.2.1) := by
      unfold sub3; fun_prop
    have hsub₂ : Continuous fun q : (Vec3 × Vec3) × (Vec2 × Vec2) => sub3 q.1.2 (a₂, q.2.2) := by
      unfold sub3; fun_prop
    exact (Φ.continuous.comp (by fun_prop)).mul
      (((hKc.comp hsub₁).mul ((continuous_shellChar lam₁ p₁).comp (by fun_prop))).mul
        ((hKc.comp hsub₂).mul ((continuous_shellChar lam₂ p₂).comp (by fun_prop))))
  have hΘ : Integrable Θ (volume.prod volume) := by
    rw [integrable_prod_iff' hΘc.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y => ((h₁ y.1).1.mul_prod (h₂ y.2).1).const_mul (Φ y), ?_⟩
    refine (Φ.integrable.norm.mul_const
      ((Real.exp (-(shellEnergy lam₁ p₁ * a₁)) *
          ∫ x : Vec3, ‖shellChar lam₁ p₁ x * (K x : ℂ)‖) *
        (Real.exp (-(shellEnergy lam₂ p₂ * a₂)) *
          ∫ x : Vec3, ‖shellChar lam₂ p₂ x * (K x : ℂ)‖))).congr
      (Eventually.of_forall fun y => ?_)
    simp only [Θ, norm_mul (Φ y)]
    rw [integral_const_mul, ← (h₁ y.1).2.2, ← (h₂ y.2).2.2, ← integral_prod_mul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => (norm_mul _ _).symm)
  calc pairShellTransform (fun x => ∫ y : Vec2 × Vec2,
      ((K (sub3 x.1 (a₁, y.1)) * K (sub3 x.2 (a₂, y.2)) : ℝ) : ℂ) * Φ y) lam₁ lam₂ p₁ p₂
      = ∫ x : Vec3 × Vec3, ∫ y : Vec2 × Vec2, Θ (x, y) := by
        unfold pairShellTransform
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        rw [← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [Θ]
        push_cast
        ring
    _ = ∫ y : Vec2 × Vec2, ∫ x : Vec3 × Vec3, Θ (x, y) := integral_integral_swap hΘ
    _ = ∫ y : Vec2 × Vec2,
          (Complex.exp (-((shellEnergy lam₁ p₁ * a₁ + shellEnergy lam₂ p₂ * a₂ : ℝ) : ℂ)) *
            c₁ * c₂) *
          (Φ y * Complex.exp (-(Complex.I * ((dot2 p₁ y.1 + dot2 p₂ y.2 : ℝ) : ℂ)))) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [Θ]
        rw [integral_const_mul]
        have h3 := integral_prod_mul (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))
          (fun x : Vec3 => (K (sub3 x (a₁, y.1)) : ℂ) * shellChar lam₁ p₁ x)
          (fun x : Vec3 => (K (sub3 x (a₂, y.2)) : ℂ) * shellChar lam₂ p₂ x)
        rw [(h₁ y.1).2.1, (h₂ y.2).2.1, shellChar_split, shellChar_split] at h3
        refine (congrArg (Φ y * ·) h3).trans ?_
        have h4 : Complex.exp (-((shellEnergy lam₁ p₁ * a₁ + shellEnergy lam₂ p₂ * a₂ : ℝ) : ℂ)) =
            Complex.exp (-((shellEnergy lam₁ p₁ * a₁ : ℝ) : ℂ)) *
              Complex.exp (-((shellEnergy lam₂ p₂ * a₂ : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        have h5 : Complex.exp (-(Complex.I * ((dot2 p₁ y.1 + dot2 p₂ y.2 : ℝ) : ℂ))) =
            Complex.exp (-(Complex.I * ((dot2 p₁ y.1 : ℝ) : ℂ))) *
              Complex.exp (-(Complex.I * ((dot2 p₂ y.2 : ℝ) : ℂ))) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [h4, h5]
        ring
    _ = _ := by
        rw [integral_const_mul]
        simp only [hΦ]
        rw [orderedPairProfileFT_inversion hf]

/-! #### Schwartz regularity and ordered support of the smeared pair function -/

/-- Smoothness and decay part of the pair test function. -/
private lemma orderedPairTestFun_schwartz (S : FourCurrentSystem) (s c : ℝ) (f : Vec2 × Vec2 → ℂ)
    (hf : IsSmoothCompactProfile f) :
    ∃ h : SchwartzMap (Vec3 × Vec3) ℂ,
      ∀ x₁ x₂ : Vec3, h (x₁, x₂) = orderedPairTestFun S s c f x₁ x₂ := by
  obtain ⟨hKsm, hKs, -, -, -⟩ := psiKernelOf_props S
  obtain ⟨Φ, hΦ⟩ := orderedPairProfileFT_schwartz hf
  let ι : Vec2 × Vec2 → Vec3 × Vec3 := fun y => ((c + s / 2, y.1), (c - s / 2, y.2))
  have hι : Continuous ι := by fun_prop
  have hιb : ∃ R : ℝ, 0 ≤ R ∧ ∀ y, ‖ι y‖ ≤ R + ‖y‖ := by
    refine ⟨|c + s / 2| + |c - s / 2|, by positivity, fun y => ?_⟩
    have h1 := norm_fst_le y
    have h2 := norm_snd_le y
    have h3 := norm_nonneg y
    have h4 := abs_nonneg (c + s / 2)
    have h5 := abs_nonneg (c - s / 2)
    refine (norm_prod_le_iff).mpr ⟨(norm_prod_le_iff).mpr ⟨?_, ?_⟩,
      (norm_prod_le_iff).mpr ⟨?_, ?_⟩⟩
    · change |c + s / 2| ≤ _; linarith
    · change ‖y.1‖ ≤ _; linarith
    · change |c - s / 2| ≤ _; linarith
    · change ‖y.2‖ ≤ _; linarith
  let K₂ : Vec3 × Vec3 → ℂ := fun x => ((psiKernelOf S x.1 * psiKernelOf S x.2 : ℝ) : ℂ)
  have hK₂ : ContDiff ℝ ∞ K₂ :=
    Complex.ofRealCLM.contDiff.comp ((hKsm.comp contDiff_fst).mul (hKsm.comp contDiff_snd))
  have hK₂s : HasCompactSupport K₂ := by
    refine HasCompactSupport.intro (hKs.isCompact.prod hKs.isCompact) fun x hx => ?_
    by_contra hne
    have h1 : psiKernelOf S x.1 * psiKernelOf S x.2 ≠ 0 := fun h => hne (by simp only [K₂, h,
      Complex.ofReal_zero])
    exact hx ⟨subset_tsupport _ (left_ne_zero_of_mul h1),
      subset_tsupport _ (right_ne_zero_of_mul h1)⟩
  have hmom : ∀ k : ℕ, Integrable (fun y => ‖y‖ ^ k * ‖Φ y‖) := fun k =>
    Φ.integrable_pow_mul volume k
  have hmain := fun n : ℕ => smear_smooth_decay (μ := (volume : Measure (Vec2 × Vec2))) Φ
    Φ.continuous hmom ι hι hιb n (ContinuousLinearMap.mul ℝ ℂ) K₂ hK₂ hK₂s
  refine ⟨{ toFun := fun x => ∫ y, ContinuousLinearMap.mul ℝ ℂ (Φ y) (K₂ (x - ι y))
            smooth' := contDiff_infty.mpr fun n => (hmain n).1
            decay' := fun k n => (hmain n).2 k }, fun x₁ x₂ => ?_⟩
  change ∫ y, Φ y * K₂ ((x₁, x₂) - ι y) = _
  unfold orderedPairTestFun
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hΦ]
  rw [mul_comm]
  rfl

/-- Time localisation of the pair test function. -/
private lemma orderedPairTestFun_support (S : FourCurrentSystem) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ < 1 ∧ ∀ (s c : ℝ) (f : Vec2 × Vec2 → ℂ) (x₁ x₂ : Vec3),
      orderedPairTestFun S s c f x₁ x₂ ≠ 0 →
        |x₁.1 - (c + s / 2)| ≤ r₀ ∧ |x₂.1 - (c - s / 2)| ≤ r₀ := by
  obtain ⟨-, -, ⟨r₀, h0, h1, hr⟩, -, -⟩ := psiKernelOf_props S
  refine ⟨r₀, h0, h1, fun s c f x₁ x₂ hne => ?_⟩
  by_contra hcon
  refine hne ?_
  unfold orderedPairTestFun
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  have hz : psiKernelOf S (sub3 x₁ (c + s / 2, y.1)) *
      psiKernelOf S (sub3 x₂ (c - s / 2, y.2)) = 0 := by
    by_contra hK
    exact hcon ⟨hr _ (left_ne_zero_of_mul hK), hr _ (right_ne_zero_of_mul hK)⟩
  simp only [hz, Complex.ofReal_zero, zero_mul, Pi.zero_apply]

/-! #### Vacuum subtraction in the semigroup matrix element -/

private lemma integral_sub_sub {α : Type} [MeasurableSpace α] {μ : Measure α} {t₁ t₂ t₃ t₄ : α → ℂ}
    (h₁ : Integrable t₁ μ) (h₂ : Integrable t₂ μ) (h₃ : Integrable t₃ μ) (h₄ : Integrable t₄ μ) :
    ∫ x, (t₁ x - t₂ x) - (t₃ x - t₄ x) ∂μ =
      (∫ x, t₁ x ∂μ - ∫ x, t₂ x ∂μ) - (∫ x, t₃ x ∂μ - ∫ x, t₄ x ∂μ) :=
  (integral_sub (h₁.sub h₂) (h₃.sub h₄)).trans
    (congrArg₂ (· - ·) (integral_sub h₁ h₂) (integral_sub h₃ h₄))

private lemma integral_add_add {α : Type} [MeasurableSpace α] {μ : Measure α} {t₁ t₂ t₃ t₄ : α → ℂ}
    (h₁ : Integrable t₁ μ) (h₂ : Integrable t₂ μ) (h₃ : Integrable t₃ μ) (h₄ : Integrable t₄ μ) :
    ∫ x, (t₁ x + t₂ x) + (t₃ x + t₄ x) ∂μ =
      (∫ x, t₁ x ∂μ + ∫ x, t₂ x ∂μ) + (∫ x, t₃ x ∂μ + ∫ x, t₄ x ∂μ) :=
  (integral_add (h₁.add h₂) (h₃.add h₄)).trans
    (congrArg₂ (· + ·) (integral_add h₁ h₂) (integral_add h₃ h₄))

private lemma conj_cexp_neg_ofReal (r : ℝ) :
    starRingEnd ℂ (Complex.exp (-(r : ℂ))) = Complex.exp (-(r : ℂ)) := by
  rw [← Complex.exp_conj, map_neg, Complex.conj_ofReal]

private lemma semigroup_weight_props {S : FourCurrentSystem} {SL : SourceSlabLimit S.source}
    (SP : SpinPairFieldLimit S SL) {t : ℝ} (ht : 0 ≤ t) (u v : Lp ℂ 2 SP.ν) :
    Integrable (fun x : SP.X => starRingEnd ℂ ((u : SP.X → ℂ) x) * (v : SP.X → ℂ) x) SP.ν ∧
    Integrable (fun x : SP.X => starRingEnd ℂ ((u : SP.X → ℂ) x) *
      Complex.exp (-((t * SP.en x : ℝ) : ℂ)) * (v : SP.X → ℂ) x) SP.ν ∧
    ∫ x : SP.X, starRingEnd ℂ ((u : SP.X → ℂ) x) * (v : SP.X → ℂ) x ∂SP.ν = inner ℂ u v := by
  have hpt : ∀ x : SP.X, inner ℂ ((u : SP.X → ℂ) x) ((v : SP.X → ℂ) x) =
      starRingEnd ℂ ((u : SP.X → ℂ) x) * (v : SP.X → ℂ) x := fun x => by
    rw [RCLike.inner_apply, mul_comm]
  have h1 : Integrable (fun x : SP.X =>
      starRingEnd ℂ ((u : SP.X → ℂ) x) * (v : SP.X → ℂ) x) SP.ν :=
    (L2.integrable_inner (𝕜 := ℂ) u v).congr (Eventually.of_forall hpt)
  refine ⟨h1, ?_, ?_⟩
  · have hm : Measurable fun x : SP.X => Complex.exp (-((t * SP.en x : ℝ) : ℂ)) :=
      Complex.measurable_exp.comp
        (Complex.measurable_ofReal.comp (measurable_const.mul SP.hen_meas)).neg
    refine (h1.bdd_mul (c := 1) hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)).congr
      (Eventually.of_forall fun x => ?_)
    · rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg ht (SP.hen_nn x))
    · simp only
      ring
  · rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x => (hpt x).symm)

private lemma vacuum_subtracted_semigroup {S : FourCurrentSystem} {SL : SourceSlabLimit S.source}
    (SP : SpinPairFieldLimit S SL) {t : ℝ} (ht : 0 ≤ t) (u v : Lp ℂ 2 SP.ν) :
    ∫ x : SP.X, starRingEnd ℂ (((u - inner ℂ SP.vac u • SP.vac : Lp ℂ 2 SP.ν) : SP.X → ℂ) x) *
        Complex.exp (-((t * SP.en x : ℝ) : ℂ)) *
          ((v - inner ℂ SP.vac v • SP.vac : Lp ℂ 2 SP.ν) : SP.X → ℂ) x ∂SP.ν =
      (∫ x : SP.X, starRingEnd ℂ ((u : SP.X → ℂ) x) *
        Complex.exp (-((t * SP.en x : ℝ) : ℂ)) * (v : SP.X → ℂ) x ∂SP.ν) -
      starRingEnd ℂ (inner ℂ SP.vac u) * inner ℂ SP.vac v := by
  set a : ℂ := inner ℂ SP.vac u with ha
  set b : ℂ := inner ℂ SP.vac v with hb
  obtain ⟨-, huv, -⟩ := semigroup_weight_props SP ht u v
  obtain ⟨hu0, -, hu⟩ := semigroup_weight_props SP ht u SP.vac
  obtain ⟨hv0, -, hv⟩ := semigroup_weight_props SP ht SP.vac v
  obtain ⟨hw0, -, hw⟩ := semigroup_weight_props SP ht SP.vac SP.vac
  have hvv : (inner ℂ SP.vac SP.vac : ℂ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, SP.hvac_norm]
    simp
  have hua : (inner ℂ u SP.vac : ℂ) = starRingEnd ℂ a := (inner_conj_symm _ _).symm
  have hae : ∀ᵐ x ∂SP.ν,
      starRingEnd ℂ (((u - a • SP.vac : Lp ℂ 2 SP.ν) : SP.X → ℂ) x) *
        Complex.exp (-((t * SP.en x : ℝ) : ℂ)) *
          ((v - b • SP.vac : Lp ℂ 2 SP.ν) : SP.X → ℂ) x =
      (starRingEnd ℂ ((u : SP.X → ℂ) x) *
          Complex.exp (-((t * SP.en x : ℝ) : ℂ)) * (v : SP.X → ℂ) x -
        b * (starRingEnd ℂ ((u : SP.X → ℂ) x) * (SP.vac : SP.X → ℂ) x)) -
      (starRingEnd ℂ a * (starRingEnd ℂ ((SP.vac : SP.X → ℂ) x) * (v : SP.X → ℂ) x) -
        starRingEnd ℂ a * b *
          (starRingEnd ℂ ((SP.vac : SP.X → ℂ) x) * (SP.vac : SP.X → ℂ) x)) := by
    filter_upwards [Lp.coeFn_sub u (a • SP.vac), Lp.coeFn_sub v (b • SP.vac),
      Lp.coeFn_smul a SP.vac, Lp.coeFn_smul b SP.vac, SP.hvac_supp] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, map_sub, map_mul]
    by_cases hen : SP.en x = 0
    · rw [hen, mul_zero, Complex.ofReal_zero, neg_zero, Complex.exp_zero]
      ring
    · rw [h5 (Or.inl hen)]
      simp only [map_zero, mul_zero, sub_zero, zero_mul]
  rw [integral_congr_ae hae, integral_sub_sub huv (hu0.const_mul b)
    (hv0.const_mul (starRingEnd ℂ a)) (hw0.const_mul (starRingEnd ℂ a * b)), integral_const_mul,
    integral_const_mul, integral_const_mul, hu, hv, hw, hvv, hua, ← hb]
  ring

/-! #### The disconnected contraction -/

/-- The two-point function is bounded at Euclidean times bounded away from zero. -/
private lemma twoPoint_bounded {m : ℝ} (hm : 0 < m) {σ : Measure ℝ} (hσ0 : σ (Set.Iio m) = 0)
    (hσ : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      σ (Set.Iic R) ≤ ENNReal.ofReal (C * (1 + R) ^ N))
    {G : Vec3 → ℝ} (hG : ∀ (t : ℝ) (x : Vec2), 0 < t → (G (t, x) : ℂ) =
      ∫ lam : ℝ, (∫ p : Vec2, shellKernel (t, x) lam p) ∂σ) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, ∀ v : Vec3, α ≤ v.1 → ‖(G v : ℂ)‖ ≤ C := by
  have hσ00 : σ (Set.Iio 0) = 0 := measure_mono_null (Set.Iio_subset_Iio hm.le) hσ0
  have ha : 0 < α / 3 := by positivity
  have hσae : ∀ᵐ lam ∂σ, m ≤ lam := by
    rw [ae_iff, show {lam : ℝ | ¬ m ≤ lam} = Set.Iio m from Set.ext fun _ => not_le]
    exact hσ0
  refine ⟨∫ lam : ℝ, m⁻¹ * (Real.exp (-(α / 3 * |lam|)) * ∫ p, momMajorant (α / 3) p) ∂σ,
    fun v hv => ?_⟩
  have h1 := hG v.1 v.2 (hα.trans_le hv)
  change ‖(G (v.1, v.2) : ℂ)‖ ≤ _
  rw [h1]
  refine norm_integral_le_of_norm_le
    (((integrable_exp_neg_abs_of_poly hσ00 hσ ha).mul_const _).const_mul _) ?_
  filter_upwards [hσae] with lam hlam
  rw [← integral_const_mul, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (((integrable_momMajorant ha).const_mul _).const_mul _)
    (Eventually.of_forall fun p => norm_shellKernel_le hm hα hv hlam p)

/-- Spatial reflection invariance of the two-point function at positive time. -/
private lemma twoPoint_theta {σ : Measure ℝ} {G : Vec3 → ℝ}
    (hG : ∀ (t : ℝ) (x : Vec2), 0 < t → (G (t, x) : ℂ) =
      ∫ lam : ℝ, (∫ p : Vec2, shellKernel (t, x) lam p) ∂σ)
    (hGe : ∀ x : Vec3, G (neg3 x) = G x) {x y : Vec3} (hxy : y.1 < x.1) :
    G (sub3 (theta3 x) (theta3 y)) = G (sub3 x y) := by
  have ht : 0 < x.1 - y.1 := sub_pos.mpr hxy
  have hleft : G (sub3 (theta3 x) (theta3 y)) = G (x.1 - y.1, -(x.2 - y.2)) := by
    rw [← hGe]
    congr 1
    ext <;> simp [neg3, sub3, theta3]
    ring
  rw [hleft]
  refine Complex.ofReal_injective ?_
  change (G (x.1 - y.1, -(x.2 - y.2)) : ℂ) = (G (x.1 - y.1, x.2 - y.2) : ℂ)
  rw [hG _ _ ht, hG _ _ ht]
  refine integral_congr_ae (Eventually.of_forall fun lam => ?_)
  simp only
  rw [← integral_neg_eq_self (μ := (volume : Measure Vec2))]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have h1 : shellEnergy lam (-p) = shellEnergy lam p := by
    simp [shellEnergy, normSq2, dot2]
  have h2 : dot2 (-p) (-(x.2 - y.2)) = dot2 p (x.2 - y.2) := by
    simp only [dot2, Prod.fst_neg, Prod.snd_neg, neg_mul_neg]
  simp only [shellKernel, h1, h2]

/-- Ordered pair functions are integrable against the two-point function. -/
private lemma pair_twoPoint_integrable {G : Vec3 → ℝ} (hGm : AEStronglyMeasurable G volume) {α C : ℝ}
    (hC : ∀ v : Vec3, α ≤ v.1 → ‖(G v : ℂ)‖ ≤ C) (h : SchwartzMap (Vec3 × Vec3) ℂ)
    (hs : ∀ p, h p ≠ 0 → p.2.1 + α ≤ p.1.1) :
    Integrable (fun p : Vec3 × Vec3 => h p * (G (sub3 p.1 p.2) : ℂ)) := by
  have hmp : MeasurePreserving (fun p : Vec3 × Vec3 => (p.1, p.1 - p.2)) volume volume :=
    measurePreserving_of_affine_involution _ (by fun_prop)
      (fun x y => by ext <;> simp <;> ring) (fun x => by ext <;> simp)
  have hq : QuasiMeasurePreserving (fun p : Vec3 × Vec3 => p.1 - p.2) volume volume :=
    Measure.quasiMeasurePreserving_snd.comp hmp.quasiMeasurePreserving
  have hGs : AEStronglyMeasurable (fun p : Vec3 × Vec3 => (G (sub3 p.1 p.2) : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hGm.comp_quasiMeasurePreserving hq)
  refine (h.integrable.norm.mul_const C).mono' (h.continuous.aestronglyMeasurable.mul hGs)
    (Eventually.of_forall fun p => ?_)
  by_cases hz : h p = 0
  · simp only [hz, zero_mul, norm_zero, le_refl]
  · rw [norm_mul]
    gcongr
    refine hC _ ?_
    change α ≤ p.1.1 - p.2.1
    linarith [hs p hz]

/-! #### Pointwise evaluation of the crossed spectral integrands -/

private lemma psiKernelHat_eq (S : FourCurrentSystem) (lam : ℝ) (p : Vec2) :
    psiKernelHat S lam p = ∫ x : Vec3, shellChar lam p x * (psiKernelOf S x : ℂ) := rfl

private lemma pairShellTransform_orderedPair (S : FourCurrentSystem) (s c : ℝ) {f : Vec2 × Vec2 → ℂ}
    (hf : IsSmoothCompactProfile f) (h : SchwartzMap (Vec3 × Vec3) ℂ)
    (hh : ∀ x₁ x₂ : Vec3, h (x₁, x₂) = orderedPairTestFun S s c f x₁ x₂)
    (lam₁ lam₂ : ℝ) (p₁ p₂ : Vec2) :
    pairShellTransform h lam₁ lam₂ p₁ p₂ =
      Complex.exp (-((shellEnergy lam₁ p₁ * (c + s / 2) + shellEnergy lam₂ p₂ * (c - s / 2) : ℝ) :
        ℂ)) * psiKernelHat S lam₁ p₁ * psiKernelHat S lam₂ p₂ *
        f (add2 p₁ p₂, smul2 (1 / 2) (sub2 p₁ p₂)) := by
  obtain ⟨hKsm, hKs, -, -, -⟩ := psiKernelOf_props S
  rw [psiKernelHat_eq, psiKernelHat_eq,
    ← pairShellTransform_smeared hKsm.continuous hKs hf (c + s / 2) (c - s / 2)]
  unfold pairShellTransform
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact congrArg (· * _) (hh x.1 x.2)

private lemma pairShellTransform_swap (h : Vec3 × Vec3 → ℂ) (lam₁ lam₂ : ℝ) (p₁ p₂ : Vec2) :
    pairShellTransform (fun x => h x.swap) lam₁ lam₂ p₁ p₂ =
      pairShellTransform h lam₂ lam₁ p₂ p₁ := by
  unfold pairShellTransform
  have hsw : MeasurePreserving (MeasurableEquiv.prodComm : Vec3 × Vec3 ≃ᵐ Vec3 × Vec3)
      volume volume := Measure.measurePreserving_swap
  refine Eq.trans ?_ (hsw.integral_comp'
    (fun x => h x * (shellChar lam₂ p₂ x.1 * shellChar lam₁ p₁ x.2)))
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change h x.swap * _ = h x.swap * (shellChar lam₂ p₂ x.2 * shellChar lam₁ p₁ x.1)
  rw [mul_comm (shellChar lam₂ p₂ x.2)]

private lemma crossedIntegrand_sum (S : FourCurrentSystem) (s s' c T : ℝ) {f g : Vec2 × Vec2 → ℂ}
    (hf : IsSmoothCompactProfile f) (hg : IsSmoothCompactProfile g)
    (h_f h_g : SchwartzMap (Vec3 × Vec3) ℂ)
    (hhf : ∀ x₁ x₂ : Vec3, h_f (x₁, x₂) = orderedPairTestFun S s c f x₁ x₂)
    (hhg : ∀ x₁ x₂ : Vec3, h_g (x₁, x₂) = orderedPairTestFun S s' c g x₁ x₂)
    (lam₁ lam₂ : ℝ) (p : Vec2 × Vec2) :
    crossedIntegrand h_f h_g (T - 2 * c) lam₁ lam₂ p +
      crossedIntegrand h_f (fun x => h_g x.swap) (T - 2 * c) lam₁ lam₂ p =
    Complex.exp (-((T * (shellEnergy lam₁ p.1 + shellEnergy lam₂ p.2) : ℝ) : ℂ)) *
      ((1 : ℂ) / (((2 * Real.pi) ^ 4 * 4 * shellEnergy lam₁ p.1 * shellEnergy lam₂ p.2 : ℝ) : ℂ)) *
      (Complex.exp (-((((s + s') / 2) * (shellEnergy lam₁ p.1 - shellEnergy lam₂ p.2) : ℝ) : ℂ)) *
          starRingEnd ℂ (psiKernelHat S lam₁ p.1) * starRingEnd ℂ (psiKernelHat S lam₂ p.2) *
          psiKernelHat S lam₁ p.1 * psiKernelHat S lam₂ p.2 *
          starRingEnd ℂ (g (add2 p.1 p.2, smul2 (1 / 2) (sub2 p.1 p.2))) *
          f (add2 p.1 p.2, smul2 (1 / 2) (sub2 p.1 p.2)) +
        Complex.exp (-((((s - s') / 2) * (shellEnergy lam₁ p.1 - shellEnergy lam₂ p.2) : ℝ) : ℂ)) *
          starRingEnd ℂ (psiKernelHat S lam₁ p.1) * starRingEnd ℂ (psiKernelHat S lam₂ p.2) *
          psiKernelHat S lam₁ p.1 * psiKernelHat S lam₂ p.2 *
          starRingEnd ℂ (g (add2 p.1 p.2, neg2 (smul2 (1 / 2) (sub2 p.1 p.2)))) *
          f (add2 p.1 p.2, smul2 (1 / 2) (sub2 p.1 p.2))) := by
  unfold crossedIntegrand
  rw [pairShellTransform_swap, pairShellTransform_orderedPair S s c hf h_f hhf,
    pairShellTransform_orderedPair S s' c hg h_g hhg,
    pairShellTransform_orderedPair S s' c hg h_g hhg]
  have hsw : ((add2 p.2 p.1, smul2 (1 / 2) (sub2 p.2 p.1)) : Vec2 × Vec2) =
      (add2 p.1 p.2, neg2 (smul2 (1 / 2) (sub2 p.1 p.2))) := by
    ext <;> simp only [add2, smul2, sub2, neg2] <;> ring
  rw [hsw]
  simp only [map_mul, conj_cexp_neg_ofReal]
  set ω₁ := shellEnergy lam₁ p.1
  set ω₂ := shellEnergy lam₂ p.2
  set w : ℂ := (1 : ℂ) / (((2 * Real.pi) ^ 4 * 4 * ω₁ * ω₂ : ℝ) : ℂ)
  have he₁ : Complex.exp (-(((T - 2 * c) * (ω₁ + ω₂) : ℝ) : ℂ)) *
      (Complex.exp (-((ω₁ * (c + s / 2) + ω₂ * (c - s / 2) : ℝ) : ℂ)) *
        Complex.exp (-((ω₁ * (c + s' / 2) + ω₂ * (c - s' / 2) : ℝ) : ℂ))) =
      Complex.exp (-((T * (ω₁ + ω₂) : ℝ) : ℂ)) *
        Complex.exp (-((((s + s') / 2) * (ω₁ - ω₂) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he₂ : Complex.exp (-(((T - 2 * c) * (ω₁ + ω₂) : ℝ) : ℂ)) *
      (Complex.exp (-((ω₁ * (c + s / 2) + ω₂ * (c - s / 2) : ℝ) : ℂ)) *
        Complex.exp (-((ω₂ * (c + s' / 2) + ω₁ * (c - s' / 2) : ℝ) : ℂ))) =
      Complex.exp (-((T * (ω₁ + ω₂) : ℝ) : ℂ)) *
        Complex.exp (-((((s - s') / 2) * (ω₁ - ω₂) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination
    (w * psiKernelHat S lam₁ p.1 * psiKernelHat S lam₂ p.2 *
      f (add2 p.1 p.2, smul2 (1 / 2) (sub2 p.1 p.2)) *
      starRingEnd ℂ (psiKernelHat S lam₁ p.1) * starRingEnd ℂ (psiKernelHat S lam₂ p.2) *
      starRingEnd ℂ (g (add2 p.1 p.2, smul2 (1 / 2) (sub2 p.1 p.2)))) * he₁ +
    (w * psiKernelHat S lam₁ p.1 * psiKernelHat S lam₂ p.2 *
      f (add2 p.1 p.2, smul2 (1 / 2) (sub2 p.1 p.2)) *
      starRingEnd ℂ (psiKernelHat S lam₁ p.1) * starRingEnd ℂ (psiKernelHat S lam₂ p.2) *
      starRingEnd ℂ (g (add2 p.1 p.2, neg2 (smul2 (1 / 2) (sub2 p.1 p.2))))) * he₂

/-- The truncated density is integrable and measurable. -/
private lemma D_dens_integrable (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S) :
    Measurable S.D_dens ∧ Integrable S.D_dens := by
  refine ⟨(Measure.measurable_rnDeriv S.μ_D volume).ennreal_toReal, ?_⟩
  have h0 : norm3 ((0, 0, 0) : Vec3) = 0 := by simp [norm3, normSq3, dot3]
  have h := (lem_fourrows S E (fun _ => (0, 0, 0)) (by simp [neg3]) (by simp [neg3])
    (fun _ => by rw [h0]; exact S.hm_pos)).2.2
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp [dot3]

/-- Smoothness, rapid decay, and strict ordered Euclidean time support of `orderedPairTestFun`
for `s > 2`, `c > s / 2 + 1`, and smooth compactly supported `(P, k)` profiles `f`. -/
theorem sec6_orderedPairTest_schwartz_and_ordered
    (S : FourCurrentSystem) (s c : ℝ) (hs : 2 < s) (hc : s / 2 + 1 < c)
    (f : Vec2 × Vec2 → ℂ) (hf : IsSmoothCompactProfile f) :
    ∃ h : SchwartzMap (Vec3 × Vec3) ℂ,
      (∀ x₁ x₂ : Vec3, h (x₁, x₂) = orderedPairTestFun S s c f x₁ x₂) ∧
      IsOrderedEuclSupp h := by
  obtain ⟨h, hh⟩ := orderedPairTestFun_schwartz S s c f hf
  obtain ⟨r₀, -, hr1, hr⟩ := orderedPairTestFun_support S
  refine ⟨h, hh, min ((c - s / 2 - r₀) / 2) ((s - 2 * r₀) / 2), c + s / 2 + 1,
    lt_min (by linarith) (by linarith), fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := hr s c f p.1 p.2 (by rw [← hh]; exact hp)
  rw [abs_le] at h1 h2
  have h3 := min_le_left ((c - s / 2 - r₀) / 2) ((s - 2 * r₀) / 2)
  have h4 := min_le_right ((c - s / 2 - r₀) / 2) ((s - 2 * r₀) / 2)
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Hilbert-space semigroup matrix element against the tested `ursell4` of the `ψ`-smeared field
for `T > 2c`, with vacuum cancellation and explicit `σ ⊗ σ` crossed-term subtraction. -/
theorem sec6_hilbert_vs_fourpoint_psi
    (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (SL : SourceSlabLimit S.source) (SP : SpinPairFieldLimit S SL)
    (s s' c T : ℝ) (hs : 2 < s) (hs' : 2 < s')
    (hc : s / 2 + 1 < c) (hc' : s' / 2 + 1 < c) (hT : 2 * c < T)
    (f g : Vec2 × Vec2 → ℂ) (hf : IsSmoothCompactProfile f) (hg : IsSmoothCompactProfile g)
    (h_f h_g : SchwartzMap (Vec3 × Vec3) ℂ)
    (hhf : ∀ x₁ x₂ : Vec3, h_f (x₁, x₂) = orderedPairTestFun S s c f x₁ x₂)
    (hhg : ∀ x₁ x₂ : Vec3, h_g (x₁, x₂) = orderedPairTestFun S s' c g x₁ x₂)
    (hord_f : IsOrderedEuclSupp h_f) (hord_g : IsOrderedEuclSupp h_g) :
    let Yf : Lp ℂ 2 SP.ν := SP.pairE h_f - inner ℂ SP.vac (SP.pairE h_f) • SP.vac
    let Yg : Lp ℂ 2 SP.ν := SP.pairE h_g - inner ℂ SP.vac (SP.pairE h_g) • SP.vac
    ((2 * Real.pi : ℂ) ^ 6)⁻¹ *
      (∫ P : Vec2, ∫ k : Vec2, ∫ k' : Vec2,
        f (P, k) * starRingEnd ℂ (g (P, k')) *
          (∫ y : Vec2, ∫ y' : Vec2,
            Complex.exp (Complex.I * ((dot2 k y - dot2 k' y' : ℝ) : ℂ)) *
              fixedDiskCT (UpsiDensOf S) T P s y s' y')) =
      (∫ x : SP.X, starRingEnd ℂ ((Yg : SP.X → ℂ) x) *
        Complex.exp (-(((T - 2 * c) * SP.en x : ℝ) : ℂ)) * (Yf : SP.X → ℂ) x ∂SP.ν) -
      crossedFourPoint S SL SP s s' c T f g := by
  intro Yf Yg
  have _ := hs; have _ := hs'; have _ := hc; have _ := hc'
  have ht : 0 ≤ T - 2 * c := by linarith
  obtain ⟨hKsm, hKs, -, hneg, hsp⟩ := psiKernelOf_props S
  obtain ⟨hDm, hD⟩ := D_dens_integrable S E
  have hG : ∀ (t : ℝ) (x : Vec2), 0 < t → (S.G (t, x) : ℂ) =
      ∫ lam : ℝ, (∫ p : Vec2, shellKernel (t, x) lam p) ∂SP.σ := SP.hG_spec
  -- the four-current term
  obtain ⟨Φf, hΦf⟩ := orderedPairProfileFT_schwartz hf
  obtain ⟨Φg, hΦg⟩ := orderedPairProfileFT_schwartz hg
  obtain ⟨hDi, hDr, hDe⟩ := pairDensity_fubini hKsm.continuous hKs hneg hsp hDm hD (c + s / 2)
    (c - s / 2) (c + s' / 2) (c - s' / 2) (T - 2 * c) Φf Φg Φf.continuous Φg.continuous
    Φf.integrable Φg.integrable
  simp only [hΦf, hΦg] at hDi hDr hDe
  have hlhs := tested_density_eq hKsm.continuous hKs hDm hD hf hg s s' c T hDr
  rw [← hDe] at hlhs
  let S4 : (Vec3 × Vec3) × Vec3 × Vec3 → ℝ := fun p =>
    S.S4_pair (theta3 p.1.1) (theta3 p.1.2) (add3 p.2.1 (T - 2 * c, 0, 0))
      (add3 p.2.2 (T - 2 * c, 0, 0))
  let tD : (Vec3 × Vec3) × Vec3 × Vec3 → ℂ := fun p => h_f p.1 * starRingEnd ℂ (h_g p.2) *
    ((-2 * S.D_dens (sub3 (theta3 p.1.1) (add3 p.2.2 (T - 2 * c, 0, 0)),
      sub3 (theta3 p.1.2) (add3 p.2.2 (T - 2 * c, 0, 0)),
      sub3 (add3 p.2.1 (T - 2 * c, 0, 0)) (add3 p.2.2 (T - 2 * c, 0, 0))) : ℝ) : ℂ)
  have htD : ∀ p, tD p = (∫ y : Vec2 × Vec2, ((psiKernelOf S (sub3 p.1.1 (c + s / 2, y.1)) *
      psiKernelOf S (sub3 p.1.2 (c - s / 2, y.2)) : ℝ) : ℂ) * orderedPairProfileFT f y.1 y.2) *
      starRingEnd ℂ (∫ z : Vec2 × Vec2, ((psiKernelOf S (sub3 p.2.1 (c + s' / 2, z.1)) *
        psiKernelOf S (sub3 p.2.2 (c - s' / 2, z.2)) : ℝ) : ℂ) *
          orderedPairProfileFT g z.1 z.2) *
      ((-2 * S.D_dens (sub3 (theta3 p.1.1) (add3 p.2.2 (T - 2 * c, 0, 0)),
        sub3 (theta3 p.1.2) (add3 p.2.2 (T - 2 * c, 0, 0)),
        sub3 (add3 p.2.1 (T - 2 * c, 0, 0)) (add3 p.2.2 (T - 2 * c, 0, 0))) : ℝ) : ℂ) :=
    fun p => by
      have h1 : h_f p.1 = orderedPairTestFun S s c f p.1.1 p.1.2 := hhf p.1.1 p.1.2
      have h2 : h_g p.2 = orderedPairTestFun S s' c g p.2.1 p.2.2 := hhg p.2.1 p.2.2
      simp only [tD, h1, h2]
      rfl
  have htDi : Integrable tD := hDi.congr (Eventually.of_forall fun p => (htD p).symm)
  have htDe : ((2 * Real.pi : ℂ) ^ 6)⁻¹ *
      (∫ P : Vec2, ∫ k : Vec2, ∫ k' : Vec2, f (P, k) * starRingEnd ℂ (g (P, k')) *
        (∫ y : Vec2, ∫ y' : Vec2, Complex.exp (Complex.I * ((dot2 k y - dot2 k' y' : ℝ) : ℂ)) *
          fixedDiskCT (UpsiDensOf S) T P s y s' y')) = ∫ p, tD p :=
    hlhs.trans (integral_congr_ae (Eventually.of_forall fun p => (htD p).symm))
  -- the disconnected term
  obtain ⟨αf, βf, hαf, hsf⟩ := hord_f
  obtain ⟨αg, βg, hαg, hsg⟩ := hord_g
  have hord_f : IsOrderedEuclSupp h_f := ⟨αf, βf, hαf, hsf⟩
  have hord_g : IsOrderedEuclSupp h_g := ⟨αg, βg, hαg, hsg⟩
  obtain ⟨Cf, hCf⟩ := twoPoint_bounded S.hm_pos SP.hσ_gap_low SP.hσ_poly hG hαf
  obtain ⟨Cg, hCg⟩ := twoPoint_bounded S.hm_pos SP.hσ_gap_low SP.hσ_poly hG hαg
  have hVf := pair_twoPoint_integrable S.hG_meas hCf h_f fun p hp => (hsf p hp).2.1
  have hVg := pair_twoPoint_integrable S.hG_meas hCg h_g fun p hp => (hsg p hp).2.1
  let tV : (Vec3 × Vec3) × Vec3 × Vec3 → ℂ := fun p =>
    (h_f p.1 * (S.G (sub3 p.1.1 p.1.2) : ℂ)) *
      starRingEnd ℂ (h_g p.2 * (S.G (sub3 p.2.1 p.2.2) : ℂ))
  have htVi : Integrable tV := hVf.mul_prod ((Complex.conjLIE.integrable_comp_iff).mpr hVg)
  have htVe : ∫ p, tV p = inner ℂ SP.vac (SP.pairE h_f) *
      starRingEnd ℂ (inner ℂ SP.vac (SP.pairE h_g)) := by
    have h1 := SP.hpairE_vac h_f hord_f
    have h2 := SP.hpairE_vac h_g hord_g
    refine (integral_prod_mul (μ := (volume : Measure (Vec3 × Vec3)))
      (ν := (volume : Measure (Vec3 × Vec3)))
      (fun p : Vec3 × Vec3 => h_f p * (S.G (sub3 p.1 p.2) : ℂ))
      (fun p : Vec3 × Vec3 => starRingEnd ℂ (h_g p * (S.G (sub3 p.1 p.2) : ℂ)))).trans ?_
    rw [integral_conj]
    exact (congrArg₂ (fun z w => z * starRingEnd ℂ w) h1 h2).symm
  -- the two crossed terms
  have hα : 0 < min αf αg := lt_min hαf hαg
  have hsf' : ∀ x, h_f x ≠ 0 → min αf αg ≤ x.1.1 ∧ min αf αg ≤ x.2.1 := fun x hx => by
    obtain ⟨h1, h2, -⟩ := hsf x hx
    have := min_le_left αf αg
    exact ⟨by linarith, by linarith⟩
  have hsg' : ∀ x, h_g x ≠ 0 → min αf αg ≤ x.1.1 ∧ min αf αg ≤ x.2.1 := fun x hx => by
    obtain ⟨h1, h2, -⟩ := hsg x hx
    have := min_le_right αf αg
    exact ⟨by linarith, by linarith⟩
  have hswc : Continuous fun x : Vec3 × Vec3 => h_g x.swap := h_g.continuous.comp continuous_swap
  have hgi : Integrable (h_g : Vec3 × Vec3 → ℂ) := h_g.integrable
  have hswi : Integrable fun x : Vec3 × Vec3 => h_g x.swap := Integrable.swap (f := h_g) hgi
  obtain ⟨h1i, h1Λ, h1e⟩ := crossed_contraction S.hm_pos SP.hσ_gap_low SP.hσ_poly hG S.hG_even
    h_f h_g h_f.continuous h_g.continuous h_f.integrable h_g.integrable hα hsf' hsg' ht
  obtain ⟨h2i, h2Λ, h2e⟩ := crossed_contraction S.hm_pos SP.hσ_gap_low SP.hσ_poly hG S.hG_even
    h_f (fun x => h_g x.swap) h_f.continuous hswc h_f.integrable hswi hα hsf'
    (fun x hx => (hsg' x.swap hx).symm) ht
  have hmsw : MeasurePreserving (fun p : (Vec3 × Vec3) × Vec3 × Vec3 => (p.1, p.2.swap))
      volume volume := (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  have h2i' := hmsw.integrable_comp_of_integrable h2i
  have h2e' := (integral_comp_of_measurePreserving hmsw h2i.aestronglyMeasurable).trans h2e
  let t₁ : (Vec3 × Vec3) × Vec3 × Vec3 → ℂ := fun p => h_f p.1 * starRingEnd ℂ (h_g p.2) *
    ((S.G (sub3 (theta3 p.1.1) (add3 p.2.1 (T - 2 * c, 0, 0))) *
      S.G (sub3 (theta3 p.1.2) (add3 p.2.2 (T - 2 * c, 0, 0))) : ℝ) : ℂ)
  let t₂ : (Vec3 × Vec3) × Vec3 × Vec3 → ℂ := fun p => h_f p.1 * starRingEnd ℂ (h_g p.2) *
    ((S.G (sub3 (theta3 p.1.1) (add3 p.2.2 (T - 2 * c, 0, 0))) *
      S.G (sub3 (theta3 p.1.2) (add3 p.2.1 (T - 2 * c, 0, 0))) : ℝ) : ℂ)
  have ht₁i : Integrable t₁ := h1i
  have ht₂i : Integrable t₂ := h2i'
  have ht₁e : ∫ p, t₁ p = ∫ l : ℝ × ℝ × Vec2 × Vec2,
      crossedIntegrand h_f h_g (T - 2 * c) l.1 l.2.1 l.2.2
        ∂(SP.σ.prod (SP.σ.prod volume)) := h1e
  have ht₂e : ∫ p, t₂ p = ∫ l : ℝ × ℝ × Vec2 × Vec2,
      crossedIntegrand h_f (fun x => h_g x.swap) (T - 2 * c) l.1 l.2.1 l.2.2
        ∂(SP.σ.prod (SP.σ.prod volume)) := h2e'
  -- splitting of the four-point function
  have hsplit : ∀ p : (Vec3 × Vec3) × Vec3 × Vec3,
      h_f p.1 * starRingEnd ℂ (h_g p.2) * (S4 p : ℂ) =
        (tD p + tV p) + (t₁ p + t₂ p) := fun p => by
    by_cases hz : h_f p.1 = 0
    · simp only [tD, tV, t₁, t₂, hz, zero_mul, add_zero]
    have hlt : p.1.2.1 < p.1.1.1 := by linarith [(hsf p.1 hz).2.1]
    have hG1 : S.G (sub3 (theta3 p.1.1) (theta3 p.1.2)) = S.G (sub3 p.1.1 p.1.2) :=
      twoPoint_theta hG S.hG_even hlt
    have hG2 : S.G (sub3 (add3 p.2.1 (T - 2 * c, 0, 0)) (add3 p.2.2 (T - 2 * c, 0, 0))) =
        S.G (sub3 p.2.1 p.2.2) := by
      congr 1
      ext <;> simp only [sub3, add3] <;> ring
    simp only [S4, tD, tV, t₁, t₂, FourCurrentSystem.S4_pair, hG1, hG2, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hinner := SP.hpairE_inner h_f h_g hord_f hord_g (T - 2 * c) ht
  have hflip : ∫ x : SP.X, starRingEnd ℂ ((SP.pairE h_g : SP.X → ℂ) x) *
      Complex.exp (-(((T - 2 * c) * SP.en x : ℝ) : ℂ)) * (SP.pairE h_f : SP.X → ℂ) x ∂SP.ν =
      ∫ p : (Vec3 × Vec3) × Vec3 × Vec3, h_f p.1 * starRingEnd ℂ (h_g p.2) * (S4 p : ℂ) := by
    have h1 := congrArg (starRingEnd ℂ) hinner
    rw [← integral_conj, ← integral_conj] at h1
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (h1.trans
      (integral_congr_ae (Eventually.of_forall fun p => ?_)))
    · simp only [map_mul, Complex.conj_conj, conj_cexp_neg_ofReal]
      ring
    · simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal, S4]
  have hcross : ∫ l : ℝ × ℝ × Vec2 × Vec2,
      crossedIntegrand h_f h_g (T - 2 * c) l.1 l.2.1 l.2.2
        ∂(SP.σ.prod (SP.σ.prod volume)) +
      ∫ l : ℝ × ℝ × Vec2 × Vec2,
        crossedIntegrand h_f (fun x => h_g x.swap) (T - 2 * c) l.1 l.2.1 l.2.2
          ∂(SP.σ.prod (SP.σ.prod volume)) = crossedFourPoint S SL SP s s' c T f g := by
    have : SigmaFinite SP.σ := sigmaFinite_of_poly SP.hσ_poly
    have hsum := h1Λ.add h2Λ
    rw [← integral_add h1Λ h2Λ]
    refine (integral_prod _ hsum).trans ?_
    refine integral_congr_ae ?_
    filter_upwards [hsum.prod_right_ae] with lam₁ hlam₁
    refine (integral_prod _ hlam₁).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun lam₂ => ?_)
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    exact crossedIntegrand_sum S s s' c T hf hg h_f h_g hhf hhg lam₁ lam₂ p
  rw [htDe, vacuum_subtracted_semigroup SP ht, hflip,
    integral_congr_ae (Eventually.of_forall hsplit), integral_add_add htDi htVi ht₁i ht₂i,
    htVe, ht₁e, ht₂e, ← hcross]
  ring

end IsingNontrivialScattering.Proofs
