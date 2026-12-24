-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec6CookLimit
public import IsingNontrivialScattering.Proofs.Sec6HilbertFourPoint
public import IsingNontrivialScattering.Proofs.Sec6PoleFormulaAndSep
import IsingNontrivialScattering.Proofs.Sec2OddSpectrum
import IsingNontrivialScattering.Proofs.Sec3FilterIterAndSlab
import IsingNontrivialScattering.Proofs.Sec4FourCurrent
import IsingNontrivialScattering.Proofs.Sec4WeakMajorantAndQuadric
import IsingNontrivialScattering.Proofs.Sec6ClearedInversion
import IsingNontrivialScattering.Proofs.Sec6Continuation
import IsingNontrivialScattering.Proofs.Sec6LSZFromFixedDisk
import IsingNontrivialScattering.Proofs.Sec6ResolventJump
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators ContDiff Classical
open Filter Topology MeasureTheory

/-! ### Section 6.3: Jump at Time `τ` from Hilbert-Space Semigroup and Plemelj Formula

Proves `sec6_testedJump_tendsto_hilbert_jump`. Below threshold the momentum-smeared `S.FTest` is
the Laplace transform in `T` of its time slices. The part `T ≤ 2c` continues holomorphically past
`2 * S.m`. For `T > 2c`, `sec6_hilbert_vs_fourpoint_psi` turns the slices into two spectral
semigroup integrals (over `SP.X` and over `σ ⊗ σ ⊗ dp`), whose Laplace tails are Cauchy transforms.
The identity principle on `slitDisk (2 * S.m) r` extends this decomposition off the cut, and the
Plemelj formula gives the `ε → 0⁺` limit of `testedJump S c η f g τ ε`, namely
`⟨u(τ) g, u(-τ) f⟩ - freePair g₀ f₀`. The Laplace-tail and Plemelj lemmas are proved here for
densities on an arbitrary s-finite spectral space, as needed for both integrals. -/

/-! #### Parameter integrals, Laplace tails and Cauchy jumps over a general spectral space -/

/-- An integral of holomorphic functions with a locally uniform integrable majorant is
holomorphic. -/
private lemma differentiableOn_integral_of_local_bound {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {U : Set ℂ} (hU : IsOpen U) (f : ℂ → Y → ℂ)
    (hmeas : ∀ z ∈ U, AEStronglyMeasurable (f z) μ)
    (hholo : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => f z x) U)
    (hbd : ∀ z₀ ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ dom : Y → ℝ, Integrable dom μ ∧
      ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball z₀ r, z ∈ U → ‖f z x‖ ≤ dom x) :
    DifferentiableOn ℂ (fun z => ∫ x, f z x ∂μ) U := by
  intro z₀ hz₀
  obtain ⟨r₁, hr₁, dom, hdom, hle⟩ := hbd z₀ hz₀
  obtain ⟨r₂, hr₂, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let r : ℝ := min r₁ r₂ / 4
  have hr : 0 < r := by
    have := lt_min hr₁ hr₂
    dsimp only [r]
    linarith
  have hr1 : 4 * r ≤ r₁ := by dsimp only [r]; linarith [min_le_left r₁ r₂]
  have hr2 : 4 * r ≤ r₂ := by dsimp only [r]; linarith [min_le_right r₁ r₂]
  have hsubU : ∀ z ∈ Metric.ball z₀ r, Metric.closedBall z r ⊆ U ∩ Metric.ball z₀ r₁ := by
    intro z hz w hw
    have h1 : dist w z₀ < 4 * r := by
      have := dist_triangle w z z₀
      rw [Metric.mem_ball] at hz
      rw [Metric.mem_closedBall] at hw
      linarith
    exact ⟨hball (Metric.mem_ball.mpr (h1.trans_le hr2)), Metric.mem_ball.mpr (h1.trans_le hr1)⟩
  have hint : Integrable (f z₀) μ := by
    refine hdom.mono' (hmeas z₀ hz₀) ?_
    filter_upwards [hle] with x hx
    exact hx z₀ (Metric.mem_ball_self hr₁) hz₀
  have hderiv_at : ∀ᵐ x ∂μ, HasDerivAt (fun z => f z x) (deriv (fun z => f z x) z₀) z₀ := by
    filter_upwards [hholo] with x hx
    exact ((hx z₀ hz₀).differentiableAt (hU.mem_nhds hz₀)).hasDerivAt
  have hderiv_meas : AEStronglyMeasurable (fun x => deriv (fun z => f z x) z₀) μ := by
    let step : ℕ → ℂ := fun n => ((r / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hstep_pos : ∀ n : ℕ, 0 < r / ((n : ℝ) + 2) := fun n => by positivity
    have hstep_ne : ∀ n, step n ≠ 0 := fun n => Complex.ofReal_ne_zero.mpr (hstep_pos n).ne'
    have hstep_lt : ∀ n : ℕ, r / ((n : ℝ) + 2) < r := fun n =>
      div_lt_self hr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hstep0 : Tendsto step atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      exact (Complex.continuous_ofReal.tendsto' (0 : ℝ) 0 Complex.ofReal_zero).comp h1
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n x => (step n)⁻¹ • (f (z₀ + step n) x - f z₀ x)) (fun n => ?_) ?_
    · have hmem : z₀ + step n ∈ U := by
        refine (hsubU z₀ (Metric.mem_ball_self hr) ?_).1
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (hstep_pos n).le]
        exact (hstep_lt n).le
      exact ((hmeas _ hmem).sub (hmeas _ hz₀)).fun_const_smul _
    · filter_upwards [hderiv_at] with x hx
      have hslope := hx.tendsto_slope_zero
      exact hslope.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hstep0, Eventually.of_forall fun n => hstep_ne n⟩)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := f)
    (F' := fun z x => deriv (fun w => f w x) z) (x₀ := z₀) (s := Metric.ball z₀ r)
    (bound := fun x => dom x / r) (Metric.ball_mem_nhds z₀ hr)
    (by filter_upwards [hU.mem_nhds hz₀] with z hz using hmeas z hz) hint hderiv_meas
    (by
      filter_upwards [hholo, hle] with x hx hxle z hz
      have hsub := hsubU z hz
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_ fun w hw => ?_
      · exact ((hx.mono fun w hw => (hsub hw).1).diffContOnCl_ball subset_rfl)
      · have hw' := hsub (Metric.sphere_subset_closedBall hw)
        exact hxle w hw'.2 hw'.1)
    (hdom.div_const r)
    (by
      filter_upwards [hholo] with x hx z hz
      have hzU : z ∈ U := (hsubU z hz (Metric.mem_closedBall_self hr.le)).1
      exact ((hx z hzU).differentiableAt (hU.mem_nhds hzU)).hasDerivAt)
  exact hmain.2.differentiableAt.differentiableWithinAt

section CauchyTransform

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
  {en : Y → ℝ} {ρ : Y → ℂ}

omit [SFinite μ] in
/-- The Cauchy transform of a spectral density above `2m` is holomorphic on the slit disk. -/
private lemma cauchy_transform_holo {m r : ℝ} (hen : Measurable en) (hρ : Integrable ρ μ)
    (hsupp : ∀ᵐ x ∂μ, ρ x ≠ 0 → 2 * m ≤ en x) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ x, ((en x : ℂ) - z)⁻¹ * ρ x ∂μ) (slitDisk (2 * m) r) := by
  have hopen := isOpen_slitDisk (2 * m) r
  refine differentiableOn_integral_of_local_bound hopen _ (fun z _ => ?_) ?_ fun z₀ hz₀ => ?_
  · exact (Measurable.aestronglyMeasurable (by fun_prop)).mul hρ.aestronglyMeasurable
  · filter_upwards [hsupp] with x hx z hz
    by_cases h0 : ρ x = 0
    · simp only [h0, mul_zero]
      exact differentiableWithinAt_const _
    · have hne : (en x : ℂ) - z ≠ 0 := by
        intro h
        have hz' : z = (en x : ℂ) := (sub_eq_zero.mp h).symm
        exact hz.2 (by rw [hz']; exact ⟨Complex.ofReal_im _, by simpa using hx h0⟩)
      exact (((differentiableAt_const _).sub differentiableAt_id).inv hne
        |>.mul_const _).differentiableWithinAt
  · obtain ⟨r₂, hr₂, hball⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
    refine ⟨r₂ / 2, by positivity, fun x => (r₂ / 2)⁻¹ * ‖ρ x‖, hρ.norm.const_mul _, ?_⟩
    filter_upwards [hsupp] with x hx z hz _
    rw [norm_mul]
    by_cases h0 : ρ x = 0
    · simp [h0]
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [norm_inv]
      refine inv_anti₀ (by positivity) ?_
      have hout : r₂ ≤ dist (en x : ℂ) z₀ := by
        by_contra hlt
        exact (hball (Metric.mem_ball.mpr (not_le.mp hlt))).2
          ⟨Complex.ofReal_im _, by simpa using hx h0⟩
      rw [Metric.mem_ball] at hz
      have htri := dist_triangle_right (en x : ℂ) z₀ z
      rw [← dist_eq_norm]
      have := dist_comm z z₀
      linarith [dist_triangle (en x : ℂ) z z₀]

/-- Laplace transform of one decaying exponential on the half-line `T > 2c`. -/
private lemma laplace_tail_one (c lam : ℝ) (z : ℂ) (hz : z.re < lam) :
    ∫ T in Set.Ioi (2 * c), Complex.exp (z * (T : ℂ)) *
        Complex.exp (-(((T - 2 * c) * lam : ℝ) : ℂ)) =
      Complex.exp ((2 * c : ℂ) * z) * ((lam : ℂ) - z)⁻¹ := by
  have hre : (z - (lam : ℂ)).re < 0 := by simpa using hz
  have hne : z - (lam : ℂ) ≠ 0 := by
    intro h0
    rw [h0] at hre
    simp at hre
  have hne' : (lam : ℂ) - z ≠ 0 := by
    rw [← neg_sub]
    exact neg_ne_zero.mpr hne
  have hfun : ∀ T : ℝ, Complex.exp (z * (T : ℂ)) *
      Complex.exp (-(((T - 2 * c) * lam : ℝ) : ℂ)) =
      Complex.exp ((2 * c : ℂ) * lam) * Complex.exp ((z - lam) * (T : ℂ)) := by
    intro T
    push_cast
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  simp_rw [hfun]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi hre, mul_div_assoc', mul_neg,
    ← Complex.exp_add]
  have harg : (2 * c : ℂ) * lam + (z - lam) * ((2 * c : ℝ) : ℂ) = (2 * c : ℂ) * z := by
    push_cast
    ring
  rw [harg]
  field_simp
  ring

/-- Laplace transform over `T > 2c` of a semigroup matrix element with spectrum above `2m`. -/
private lemma laplace_tail_spectral {m : ℝ} (c : ℝ) (hen : Measurable en) (hρ : Integrable ρ μ)
    (hsupp : ∀ᵐ x ∂μ, ρ x ≠ 0 → 2 * m ≤ en x) (z : ℂ) (hz : z.re < 2 * m) :
    IntegrableOn (fun T : ℝ => Complex.exp (z * (T : ℂ)) *
      ∫ x, Complex.exp (-(((T - 2 * c) * en x : ℝ) : ℂ)) * ρ x ∂μ) (Set.Ioi (2 * c)) ∧
    ∫ T in Set.Ioi (2 * c), Complex.exp (z * (T : ℂ)) *
        (∫ x, Complex.exp (-(((T - 2 * c) * en x : ℝ) : ℂ)) * ρ x ∂μ) =
      Complex.exp ((2 * c : ℂ) * z) * ∫ x, ((en x : ℂ) - z)⁻¹ * ρ x ∂μ := by
  have hjoint : Integrable (Function.uncurry fun (T : ℝ) (x : Y) =>
      Complex.exp (z * (T : ℂ)) * (Complex.exp (-(((T - 2 * c) * en x : ℝ) : ℂ)) * ρ x))
      ((volume.restrict (Set.Ioi (2 * c))).prod μ) := by
    have hexp : IntegrableOn (fun T : ℝ => Complex.exp ((z - (2 * m : ℝ)) * (T : ℂ)))
        (Set.Ioi (2 * c)) :=
      integrableOn_exp_mul_complex_Ioi (by simpa using hz) _
    have hdom := (hexp.const_mul (Complex.exp ((2 * c * (2 * m) : ℝ) : ℂ))).mul_prod hρ
    refine hdom.mono ?_ ?_
    · refine AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
        (AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
          hρ.aestronglyMeasurable.comp_snd)
    · have h1 : ∀ᵐ p : ℝ × Y ∂((volume.restrict (Set.Ioi (2 * c))).prod μ), p.1 ∈ Set.Ioi (2 * c) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      have h2 : ∀ᵐ p : ℝ × Y ∂((volume.restrict (Set.Ioi (2 * c))).prod μ),
          ρ p.2 ≠ 0 → 2 * m ≤ en p.2 := Measure.quasiMeasurePreserving_snd.ae hsupp
      filter_upwards [h1, h2] with p hT hlam
      by_cases h0 : ρ p.2 = 0
      · simp [Function.uncurry, h0]
      · have hlam' := hlam h0
        simp only [Set.mem_Ioi] at hT
        simp only [Function.uncurry, norm_mul]
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [Complex.norm_exp, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp,
          ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]
        nlinarith [mul_nonneg (sub_nonneg.mpr hT.le) (sub_nonneg.mpr hlam')]
  have hinner : ∀ T : ℝ, Complex.exp (z * (T : ℂ)) *
      (∫ x, Complex.exp (-(((T - 2 * c) * en x : ℝ) : ℂ)) * ρ x ∂μ) =
      ∫ x, Complex.exp (z * (T : ℂ)) *
        (Complex.exp (-(((T - 2 * c) * en x : ℝ) : ℂ)) * ρ x) ∂μ := fun T =>
    (integral_const_mul _ _).symm
  simp_rw [hinner]
  refine ⟨hjoint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hjoint, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hsupp] with x hx
  by_cases h0 : ρ x = 0
  · simp [h0]
  · simp_rw [← mul_assoc]
    rw [integral_mul_const, laplace_tail_one c (en x) z (hz.trans_le (hx h0))]

/-- The Poisson kernel `π⁻¹ ε / ((λ - E)² + ε²)`. -/
private noncomputable def poissonKernel (ε lam E : ℝ) : ℝ := Real.pi⁻¹ * (ε / ((lam - E) ^ 2 + ε ^ 2))

/-- The jump of the Cauchy kernel across the real axis is `2πi` times the Poisson kernel. -/
private lemma cauchy_kernel_jump {ε : ℝ} (hε : 0 < ε) (lam E : ℝ) :
    ((lam : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I))⁻¹ -
        ((lam : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ =
      (2 * Real.pi * Complex.I) * (poissonKernel ε lam E : ℂ) := by
  have hplus : (lam : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    exact hε.ne' him
  have hminus : (lam : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    exact hε.ne' him
  have hprod : ((lam : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I)) *
      ((lam : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I)) = ((lam : ℂ) - E) ^ 2 + (ε : ℂ) ^ 2 := by
    linear_combination (-(ε : ℂ) ^ 2) * Complex.I_sq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [inv_sub_inv hplus hminus, hprod]
  unfold poissonKernel
  push_cast
  field_simp
  ring

private lemma norm_cauchy_kernel_le {ε : ℝ} (hε : 0 < ε) (lam : ℝ) (z : ℂ) (hz : |z.im| = ε) :
    ‖((lam : ℂ) - z)⁻¹‖ ≤ ε⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ hε ?_
  have him := Complex.abs_im_le_norm ((lam : ℂ) - z)
  simpa [hz] using him

omit [SFinite μ] in
/-- Joint integrability of a tested Cauchy kernel at fixed height off the real axis. -/
private lemma tested_cauchy_joint_integrable (hen : Measurable en) (hρ : Integrable ρ μ)
    {φ : ℝ → ℂ} (hφ : Integrable φ) {ε s : ℝ} (hε : 0 < ε) (hs : |s| = ε) :
    Integrable (Function.uncurry fun (E : ℝ) (x : Y) =>
      φ E * (((en x : ℂ) - ((E : ℂ) + (s : ℂ) * Complex.I))⁻¹ * ρ x)) (volume.prod μ) := by
  have h1 := (hφ.mul_prod hρ).bdd_mul (c := ε⁻¹)
    (f := fun p : ℝ × Y => ((en p.2 : ℂ) - ((p.1 : ℂ) + (s : ℂ) * Complex.I))⁻¹)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun p => norm_cauchy_kernel_le hε _ _ (by simpa using hs))
  refine h1.congr (Eventually.of_forall fun p => ?_)
  simp only [Function.uncurry]
  ring

/-- Rescaling `E = λ + ε u` in the Poisson average. -/
private lemma poisson_average_eq (φ : ℝ → ℂ) {ε : ℝ} (hε : 0 < ε) (lam : ℝ) :
    ∫ E : ℝ, φ E * (poissonKernel ε lam E : ℂ) =
      ∫ u : ℝ, φ (lam + ε * u) * ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hshift := integral_add_left_eq_self (μ := (volume : Measure ℝ))
    (fun E : ℝ => φ E * (poissonKernel ε lam E : ℂ)) lam
  have hscale := Measure.integral_comp_mul_left
    (fun x : ℝ => φ (lam + x) * (poissonKernel ε lam (lam + x) : ℂ)) ε
  rw [hshift, abs_of_pos (inv_pos.mpr hε)] at hscale
  have hsolve : ∫ E : ℝ, φ E * (poissonKernel ε lam E : ℂ) =
      (ε : ℂ) * ∫ u : ℝ, φ (lam + ε * u) * (poissonKernel ε lam (lam + ε * u) : ℂ) := by
    rw [hscale, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hε.ne',
      Complex.ofReal_one, one_mul]
  rw [hsolve, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hpos : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
  have hden : (lam - (lam + ε * u)) ^ 2 + ε ^ 2 = ε ^ 2 * (1 + u ^ 2) := by ring
  have hker : ε * poissonKernel ε lam (lam + ε * u) = Real.pi⁻¹ * (1 + u ^ 2)⁻¹ := by
    simp only [poissonKernel]
    rw [hden]
    field_simp
  simp only
  rw [← hker]
  push_cast
  ring

private lemma integral_unit_cauchy (C : ℝ) : ∫ u : ℝ, C * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) = C := by
  rw [integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq,
    inv_mul_cancel₀ Real.pi_ne_zero, mul_one]

private lemma integrable_unit_cauchy (C : ℝ) :
    Integrable fun u : ℝ => C * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) :=
  (integrable_inv_one_add_sq.const_mul _).const_mul _

private lemma unit_cauchy_bound (φ : ℝ → ℂ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) (x u : ℝ) :
    ‖φ x * ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤ C * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) := by
  have hker : 0 ≤ Real.pi⁻¹ * (1 + u ^ 2)⁻¹ := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hker]
  exact mul_le_mul_of_nonneg_right (hC x) hker

/-- The Poisson average of a bounded function is bounded by the same constant. -/
private lemma norm_poisson_average (φ : ℝ → ℂ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) (lam : ℝ) : ‖∫ E : ℝ, φ E * (poissonKernel ε lam E : ℂ)‖ ≤ C := by
  rw [poisson_average_eq φ hε lam]
  exact (norm_integral_le_of_norm_le (integrable_unit_cauchy C)
    (Eventually.of_forall fun u => unit_cauchy_bound φ C hC _ u)).trans_eq (integral_unit_cauchy C)

/-- Poisson averages of a bounded continuous function converge pointwise as `ε ↓ 0`. -/
private lemma tendsto_poisson_average_pt (φ : ℝ → ℂ) (hφ_cont : Continuous φ) (C : ℝ)
    (hC : ∀ x, ‖φ x‖ ≤ C) (lam : ℝ) :
    Tendsto (fun ε : ℝ => ∫ E : ℝ, φ E * (poissonKernel ε lam E : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ lam)) := by
  have hlim : Tendsto (fun ε : ℝ => ∫ u : ℝ, φ (lam + ε * u) *
        ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ u : ℝ, φ lam * ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ => C * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹)) ?_ ?_ (integrable_unit_cauchy C) ?_
    · refine Eventually.of_forall fun ε => ?_
      exact Measurable.aestronglyMeasurable
        ((hφ_cont.measurable.comp (by fun_prop)).mul (by fun_prop))
    · exact Eventually.of_forall fun ε =>
        Eventually.of_forall fun u => unit_cauchy_bound φ C hC _ u
    · refine Eventually.of_forall fun u => Tendsto.mul_const _ ?_
      have hcont : Continuous fun ε : ℝ => φ (lam + ε * u) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hval : ∫ u : ℝ, φ lam * ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ) = φ lam := by
    have h1 := integral_unit_cauchy 1
    simp only [one_mul] at h1
    rw [integral_const_mul, integral_complex_ofReal, h1, Complex.ofReal_one, mul_one]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (poisson_average_eq φ hε lam).symm

/-- Plemelj jump of a Cauchy transform over a general spectral space. -/
private lemma cauchy_transform_jump (hen : Measurable en) (hρ : Integrable ρ μ)
    {φ : ℝ → ℂ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => (2 * Real.pi * Complex.I)⁻¹ *
        ((∫ E : ℝ, φ E * ∫ x, ((en x : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I))⁻¹ * ρ x ∂μ) -
          ∫ E : ℝ, φ E * ∫ x, ((en x : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * ρ x ∂μ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x, φ (en x) * ρ x ∂μ)) := by
  obtain ⟨C, hC⟩ := hφ_supp.exists_bound_of_continuous hφ_cont
  have hφ_int : Integrable φ := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hplus : ∀ ε : ℝ, 0 < ε → Integrable (Function.uncurry fun (E : ℝ) (x : Y) =>
      φ E * (((en x : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I))⁻¹ * ρ x)) (volume.prod μ) :=
    fun ε hε => tested_cauchy_joint_integrable hen hρ hφ_int hε (abs_of_pos hε)
  have hminus : ∀ ε : ℝ, 0 < ε → Integrable (Function.uncurry fun (E : ℝ) (x : Y) =>
      φ E * (((en x : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * ρ x)) (volume.prod μ) := by
    intro ε hε
    have h := tested_cauchy_joint_integrable (s := -ε) hen hρ hφ_int hε (by rw [abs_neg, abs_of_pos hε])
    simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using h
  have hid : ∀ ε : ℝ, 0 < ε → (2 * Real.pi * Complex.I)⁻¹ *
        ((∫ E : ℝ, φ E * ∫ x, ((en x : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I))⁻¹ * ρ x ∂μ) -
          ∫ E : ℝ, φ E * ∫ x, ((en x : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * ρ x ∂μ) =
      ∫ x, (∫ E : ℝ, φ E * (poissonKernel ε (en x) E : ℂ)) * ρ x ∂μ := by
    intro ε hε
    have hp := hplus ε hε
    have hm := hminus ε hε
    simp_rw [← integral_const_mul (φ _)]
    have hi1 : Integrable fun E : ℝ => ∫ x, φ E *
        (((en x : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I))⁻¹ * ρ x) ∂μ := hp.integral_prod_left
    have hi2 : Integrable fun E : ℝ => ∫ x, φ E *
        (((en x : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * ρ x) ∂μ := hm.integral_prod_left
    rw [← integral_sub hi1 hi2]
    rw [show (∫ E : ℝ, ((∫ x, φ E * (((en x : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I))⁻¹ * ρ x) ∂μ) -
        ∫ x, φ E * (((en x : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * ρ x) ∂μ)) =
        ∫ E : ℝ, ∫ x, (φ E * (((en x : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I))⁻¹ * ρ x) -
          φ E * (((en x : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * ρ x)) ∂μ from by
      refine integral_congr_ae ?_
      filter_upwards [hp.prod_right_ae, hm.prod_right_ae] with E h1 h2
      exact (integral_sub h1 h2).symm]
    rw [integral_integral_swap (hp.sub hm), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun E => ?_)
    have hj := cauchy_kernel_jump hε (en x) E
    simp only
    rw [← mul_sub, ← sub_mul, hj]
    field_simp
  have hlim : Tendsto (fun ε : ℝ => ∫ x, (∫ E : ℝ, φ E * (poissonKernel ε (en x) E : ℂ)) * ρ x ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x, φ (en x) * ρ x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C * ‖ρ x‖) ?_ ?_
      (hρ.norm.const_mul C) ?_
    · refine Eventually.of_forall fun ε => ?_
      refine AEStronglyMeasurable.mul ?_ hρ.aestronglyMeasurable
      have hm : Measurable (fun p : Y × ℝ => φ p.2 * (poissonKernel ε (en p.1) p.2 : ℂ)) := by
        have := hφ_cont.measurable
        unfold poissonKernel
        fun_prop
      exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_poisson_average φ C hC hε (en x)) (norm_nonneg _)
    · exact Eventually.of_forall fun x =>
        Tendsto.mul_const _ (tendsto_poisson_average_pt φ hφ_cont C hC (en x))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hid ε hε).symm

/-- The tested Cauchy transform at height `ε` is `o(1 / ε)`. -/
private lemma tested_cauchy_small (hen : Measurable en) (hρ : Integrable ρ μ)
    {φ : ℝ → ℂ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => (ε : ℂ) *
        ∫ E : ℝ, φ E * ∫ x, ((en x : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * ρ x ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hφ_int : Integrable φ := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  have hprod := hφ_int.mul_prod hρ
  have hnull : ∀ᵐ p : ℝ × Y ∂(volume.prod μ), p.1 ≠ en p.2 := by
    have hset : MeasurableSet {p : ℝ × Y | p.1 ≠ en p.2} :=
      (measurableSet_eq_fun measurable_fst (hen.comp measurable_snd)).compl
    rw [ae_iff]
    have hset' : MeasurableSet {p : ℝ × Y | ¬ p.1 ≠ en p.2} := hset.compl
    rw [Measure.prod_apply_symm hset']
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    have : (fun E : ℝ => (E, x)) ⁻¹' {p : ℝ × Y | ¬ p.1 ≠ en p.2} = {en x} := by
      ext E; simp
    rw [this, Real.volume_singleton]
  have hlim : Tendsto (fun ε : ℝ => ∫ p : ℝ × Y, (ε : ℂ) *
        ((en p.2 : ℂ) - ((p.1 : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * (φ p.1 * ρ p.2) ∂(volume.prod μ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ _ : ℝ × Y, (0 : ℂ) ∂(volume.prod μ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖φ p.1 * ρ p.2‖) ?_ ?_
      hprod.norm ?_
    · exact Eventually.of_forall fun ε =>
        (Measurable.aestronglyMeasurable (by fun_prop)).mul hprod.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun p => ?_
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      have hεp : 0 < ε := hε
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hεp.le]
      have h1 := norm_cauchy_kernel_le hεp (en p.2) ((p.1 : ℂ) - (ε : ℂ) * Complex.I)
        (by simp [abs_of_pos hεp])
      calc ε * _ ≤ ε * ε⁻¹ := mul_le_mul_of_nonneg_left h1 hεp.le
        _ = 1 := mul_inv_cancel₀ hεp.ne'
    · filter_upwards [hnull] with p hp
      have hne : (en p.2 : ℂ) - ((p.1 : ℂ) - ((0 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        rw [Complex.ofReal_zero, zero_mul, sub_zero, ← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hp.symm)
      have hc : ContinuousAt (fun ε : ℝ => (ε : ℂ) *
          ((en p.2 : ℂ) - ((p.1 : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * (φ p.1 * ρ p.2)) 0 := by
        refine ContinuousAt.mul (ContinuousAt.mul (by fun_prop) (ContinuousAt.inv₀ ?_ hne))
          continuousAt_const
        fun_prop
      have ht := hc.tendsto
      simp only [Complex.ofReal_zero, zero_mul] at ht
      exact ht.mono_left nhdsWithin_le_nhds
  rw [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεp : 0 < ε := hε
  have hj := tested_cauchy_joint_integrable (s := -ε) hen hρ hφ_int hεp
    (by rw [abs_neg, abs_of_pos hεp])
  simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at hj
  simp_rw [← integral_const_mul (φ _)]
  rw [integral_integral hj, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  ring

/-- Jump of `exp(2cz)` times a Cauchy transform, tested against a compactly supported function. -/
private lemma exp_cauchy_transform_jump (c : ℝ) (hen : Measurable en) (hρ : Integrable ρ μ)
    {φ : ℝ → ℂ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => (2 * Real.pi * Complex.I)⁻¹ * ∫ E : ℝ, φ E *
        (Complex.exp ((2 * c : ℂ) * ((E : ℂ) + (ε : ℂ) * Complex.I)) *
            (∫ x, ((en x : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I))⁻¹ * ρ x ∂μ) -
          Complex.exp ((2 * c : ℂ) * ((E : ℂ) - (ε : ℂ) * Complex.I)) *
            ∫ x, ((en x : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * ρ x ∂μ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x, φ (en x) * Complex.exp ((2 * c : ℂ) * (en x : ℂ)) * ρ x ∂μ)) := by
  let ψ : ℝ → ℂ := fun E => φ E * Complex.exp ((2 * c : ℂ) * (E : ℂ))
  have hψ_cont : Continuous ψ := hφ_cont.mul (by fun_prop)
  have hψ_supp : HasCompactSupport ψ := hφ_supp.mul_right
  have hψ_int : Integrable ψ := hψ_cont.integrable_of_hasCompactSupport hψ_supp
  let Cp : ℝ → ℝ → ℂ := fun ε E => ∫ x, ((en x : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I))⁻¹ * ρ x ∂μ
  let Cm : ℝ → ℝ → ℂ := fun ε E => ∫ x, ((en x : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * ρ x ∂μ
  have hJ := cauchy_transform_jump hen hρ hψ_cont hψ_supp
  have hS := tested_cauchy_small hen hρ hψ_cont hψ_supp
  have hphase : Tendsto (fun ε : ℝ => Complex.exp (2 * c * ε * Complex.I))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hc : Continuous fun ε : ℝ => Complex.exp (2 * c * ε * Complex.I) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hdiffq : Tendsto (fun ε : ℝ => (ε : ℂ)⁻¹ *
      (Complex.exp (2 * c * ε * Complex.I) - Complex.exp (-(2 * c * ε * Complex.I))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * c * Complex.I)) := by
    have hd : HasDerivAt (fun ε : ℝ => Complex.exp (2 * c * ε * Complex.I) -
        Complex.exp (-(2 * c * ε * Complex.I))) (4 * c * Complex.I) 0 := by
      have h0 : HasDerivAt (fun ε : ℝ => (2 * c * ε * Complex.I : ℂ)) (2 * c * Complex.I) 0 := by
        have h1 : HasDerivAt (fun ε : ℝ => (ε : ℂ)) 1 (0 : ℝ) := Complex.ofRealCLM.hasDerivAt
        have h2 := (h1.const_mul (2 * c : ℂ)).mul_const Complex.I
        simpa using h2
      have h3 := h0.cexp.fun_sub h0.fun_neg.cexp
      convert h3 using 1
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero]
      ring
    have ht := hd.tendsto_slope_zero_right
    refine ht.congr fun ε => ?_
    simp only [zero_add, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero,
      sub_self, sub_zero, Complex.real_smul, Complex.ofReal_inv]
  have hsum := (hphase.mul hJ).add ((hdiffq.mul hS).const_mul (2 * Real.pi * Complex.I)⁻¹)
  rw [one_mul, mul_zero, mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεp : 0 < ε := hε
  have hεne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hεp.ne'
  have hp : Integrable fun E : ℝ => ψ E * Cp ε E := by
    have h := (tested_cauchy_joint_integrable (s := ε) hen hρ hψ_int hεp
      (abs_of_pos hεp)).integral_prod_left
    refine h.congr (Eventually.of_forall fun E => ?_)
    simp only [Function.uncurry]
    exact integral_const_mul _ _
  have hm : Integrable fun E : ℝ => ψ E * Cm ε E := by
    have h := tested_cauchy_joint_integrable (s := -ε) hen hρ hψ_int hεp
      (by rw [abs_neg, abs_of_pos hεp])
    simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h
    refine h.integral_prod_left.congr (Eventually.of_forall fun E => ?_)
    simp only [Function.uncurry]
    exact integral_const_mul _ _
  have hsplit : ∀ E : ℝ, φ E *
        (Complex.exp ((2 * c : ℂ) * ((E : ℂ) + (ε : ℂ) * Complex.I)) * Cp ε E -
          Complex.exp ((2 * c : ℂ) * ((E : ℂ) - (ε : ℂ) * Complex.I)) * Cm ε E) =
      Complex.exp (2 * c * ε * Complex.I) * (ψ E * Cp ε E) -
        Complex.exp (-(2 * c * ε * Complex.I)) * (ψ E * Cm ε E) := by
    intro E
    have e1 : Complex.exp ((2 * c : ℂ) * ((E : ℂ) + (ε : ℂ) * Complex.I)) =
        Complex.exp (2 * c * ε * Complex.I) * Complex.exp ((2 * c : ℂ) * (E : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have e2 : Complex.exp ((2 * c : ℂ) * ((E : ℂ) - (ε : ℂ) * Complex.I)) =
        Complex.exp (-(2 * c * ε * Complex.I)) * Complex.exp ((2 * c : ℂ) * (E : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [e1, e2]
    simp only [ψ]
    ring
  change _ = (2 * Real.pi * Complex.I)⁻¹ * ∫ E : ℝ, φ E *
        (Complex.exp ((2 * c : ℂ) * ((E : ℂ) + (ε : ℂ) * Complex.I)) * Cp ε E -
          Complex.exp ((2 * c : ℂ) * ((E : ℂ) - (ε : ℂ) * Complex.I)) * Cm ε E)
  simp_rw [hsplit]
  rw [integral_sub (hp.const_mul _) (hm.const_mul _), integral_const_mul, integral_const_mul]
  change Complex.exp (2 * c * ε * Complex.I) * ((2 * Real.pi * Complex.I)⁻¹ *
      ((∫ E : ℝ, ψ E * Cp ε E) - ∫ E : ℝ, ψ E * Cm ε E)) + (2 * Real.pi * Complex.I)⁻¹ *
      ((ε : ℂ)⁻¹ * (Complex.exp (2 * c * ε * Complex.I) - Complex.exp (-(2 * c * ε * Complex.I))) *
        ((ε : ℂ) * ∫ E : ℝ, ψ E * Cm ε E)) = _
  field_simp
  ring

end CauchyTransform

/-- A function continuous on the half-plane `Re z > a` has no jump across the real axis when
tested on a compact set of energies above `a`. -/
private lemma halfplane_jump_zero {a : ℝ} {φ : ℝ → ℂ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hsub : tsupport φ ⊆ Set.Ioi a) {h : ℂ → ℂ}
    (hh : ContinuousOn h {z : ℂ | a < z.re}) :
    Tendsto (fun ε : ℝ => ∫ E : ℝ, φ E *
        (h ((E : ℂ) + (ε : ℂ) * Complex.I) - h ((E : ℂ) - (ε : ℂ) * Complex.I)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hopen : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hjoint : Continuous (Function.uncurry fun (ε : ℝ) (E : ℝ) => φ E *
      (h ((E : ℂ) + (ε : ℂ) * Complex.I) - h ((E : ℂ) - (ε : ℂ) * Complex.I))) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨ε, E⟩
    by_cases hE : E ∈ tsupport φ
    · have hE' : a < E := hsub hE
      have h1 : ContinuousAt (fun p : ℝ × ℝ => h ((p.2 : ℂ) + (p.1 : ℂ) * Complex.I)) (ε, E) := by
        refine ContinuousAt.comp (f := fun p : ℝ × ℝ => (p.2 : ℂ) + (p.1 : ℂ) * Complex.I)
          (hh.continuousAt (hopen.mem_nhds ?_)) (by fun_prop)
        simpa using hE'
      have h2 : ContinuousAt (fun p : ℝ × ℝ => h ((p.2 : ℂ) - (p.1 : ℂ) * Complex.I)) (ε, E) := by
        refine ContinuousAt.comp (f := fun p : ℝ × ℝ => (p.2 : ℂ) - (p.1 : ℂ) * Complex.I)
          (hh.continuousAt (hopen.mem_nhds ?_)) (by fun_prop)
        simpa using hE'
      exact ((hφ_cont.comp continuous_snd).continuousAt).mul (h1.sub h2)
    · have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (ε, E), p.2 ∉ tsupport φ :=
        continuous_snd.continuousAt.eventually 
          ((isClosed_tsupport φ).isOpen_compl.mem_nhds (show (ε, E).2 ∈ (tsupport φ)ᶜ from hE))
      refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [hev] with p hp
      simp [Function.uncurry, image_eq_zero_of_notMem_tsupport hp]
  have hcont : ContinuousOn (fun ε : ℝ => ∫ E : ℝ, φ E *
      (h ((E : ℂ) + (ε : ℂ) * Complex.I) - h ((E : ℂ) - (ε : ℂ) * Complex.I))) Set.univ := by
    refine continuousOn_integral_of_compact_support hφ_supp hjoint.continuousOn ?_
    intro ε E _ hE
    simp [image_eq_zero_of_notMem_tsupport hE]
  have hlim := (continuousOn_univ.mp hcont).tendsto 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, sub_zero, sub_self, mul_zero,
    integral_zero] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

/-! #### The filter kernel: support, on-shell normalization and growth of its symbol -/

private lemma filterKernel_partials_eq {g : Vec3 → ℝ} (hg : ContDiff ℝ ∞ g) :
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

private lemma filterKernel_partials_smooth {g : Vec3 → ℝ} (hg : ContDiff ℝ ∞ g) :
    (ContDiff ℝ ∞ (partial3_1 g) ∧ tsupport (partial3_1 g) ⊆ tsupport g) ∧
    (ContDiff ℝ ∞ (partial3_2 g) ∧ tsupport (partial3_2 g) ⊆ tsupport g) ∧
    (ContDiff ℝ ∞ (partial3_3 g) ∧ tsupport (partial3_3 g) ⊆ tsupport g) := by
  obtain ⟨h1, h2, h3⟩ := filterKernel_partials_eq hg
  have hdir : ∀ v : Vec3, ContDiff ℝ ∞ (fun x => fderiv ℝ g x v) ∧
      tsupport (fun x => fderiv ℝ g x v) ⊆ tsupport g := fun v =>
    ⟨(hg.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const,
      tsupport_fderiv_apply_subset ℝ v⟩
  rw [h1, h2, h3]
  exact ⟨hdir _, hdir _, hdir _⟩

/-- The iterated filter preserves smoothness and does not enlarge supports. -/
private lemma filterKernel_smooth_tsupport (m : ℝ) (ls : List ℝ) {g : Vec3 → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (filterOpList m ls g) ∧ tsupport (filterOpList m ls g) ⊆ tsupport g := by
  induction ls with
  | nil => exact ⟨hg, subset_rfl⟩
  | cons l tl ih =>
    obtain ⟨hsm, hsupp⟩ := ih
    obtain ⟨h1, h2, h3⟩ := filterKernel_partials_smooth hsm
    have h11 := (filterKernel_partials_smooth h1.1).1
    have h22 := (filterKernel_partials_smooth h2.1).2.1
    have h33 := (filterKernel_partials_smooth h3.1).2.2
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

/-- Smoothness, compact support and unit-size support of the filter kernel. -/
private lemma psiKernel_basic (S : FourCurrentSystem) :
    ContDiff ℝ ∞ (psiKernelOf S) ∧ HasCompactSupport (psiKernelOf S) ∧
    ∀ x, psiKernelOf S x ≠ 0 → |x.1| ≤ 1 ∧ ‖x‖ ≤ 1 := by
  obtain ⟨hsm, hsupp⟩ := filterKernel_smooth_tsupport S.m S.oddMasses.toList S.hb_sm
  refine ⟨hsm, S.hb_supp.of_isClosed_subset (isClosed_tsupport _) hsupp, fun x hx => ?_⟩
  have h1 : norm3 x < 1 := S.hb_ball (hsupp (subset_tsupport _ hx))
  have hsq : normSq3 x = x.1 * x.1 + x.2.1 * x.2.1 + x.2.2 * x.2.2 := rfl
  have hb1 : |x.1| ≤ norm3 x := Real.abs_le_sqrt (by
    rw [hsq]; nlinarith [mul_self_nonneg x.2.1, mul_self_nonneg x.2.2])
  have hb2 : |x.2.1| ≤ norm3 x := Real.abs_le_sqrt (by
    rw [hsq]; nlinarith [mul_self_nonneg x.1, mul_self_nonneg x.2.2])
  have hb3 : |x.2.2| ≤ norm3 x := Real.abs_le_sqrt (by
    rw [hsq]; nlinarith [mul_self_nonneg x.2.1, mul_self_nonneg x.1])
  refine ⟨hb1.trans h1.le, ?_⟩
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨hb1.trans h1.le, hb2.trans h1.le, hb3.trans h1.le⟩

/-- On the mass shell the iterated filter does not change the half-space exponential transform. -/
private lemma filterKernel_onshell_transform (m w : ℝ) (hm : 0 < m) (p : Vec2)
    (hdisp : w ^ 2 - normSq2 p = m ^ 2) {b : Vec3 → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbs : HasCompactSupport b) (ls : List ℝ) (hls : ∀ l ∈ ls, m < l) :
    ∫ x : Vec3, halfspaceExp w p x * (filterOpList m ls b x : ℂ) =
      ∫ x : Vec3, halfspaceExp w p x * (b x : ℂ) := by
  induction ls with
  | nil => rfl
  | cons l tl ih =>
    have hl : m < l := hls l List.mem_cons_self
    obtain ⟨hsm, hsupp⟩ := filterKernel_smooth_tsupport m tl hb
    have hcs : HasCompactSupport (filterOpList m tl b) :=
      hbs.of_isClosed_subset (isClosed_tsupport _) hsupp
    have hKG := (sec3_ampKernel_halfspace_ibp_iterated l w m p hdisp (hm.trans hl) []
      (by simp) (filterOpList m tl b) hsm hcs).1
    have hne : l ^ 2 - m ^ 2 ≠ 0 := by nlinarith
    have hne' : ((l ^ 2 - m ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    have hstep : ∀ x, (filterOpList m (l :: tl) b x : ℂ) =
        ((l ^ 2 - m ^ 2 : ℝ) : ℂ)⁻¹ * (ampKernel l [] (filterOpList m tl b) x : ℂ) := fun x => by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 1
      change (-lap3 (filterOpList m tl b) x + l ^ 2 * filterOpList m tl b x) / (l ^ 2 - m ^ 2) =
        (l ^ 2 - m ^ 2)⁻¹ * (l ^ 2 * filterOpList m tl b x - lap3 (filterOpList m tl b) x)
      ring
    simp_rw [hstep, mul_left_comm (halfspaceExp w p _)]
    rw [integral_const_mul, hKG, ih fun a ha => hls a (List.mem_cons_of_mem _ ha)]
    simp only [List.map_nil, List.prod_nil, mul_one]
    rw [← mul_assoc, inv_mul_cancel₀ hne', one_mul]

/-- The Euclidean symbol of the filter kernel equals one on the one-particle mass shell. -/
private lemma psiKernelHat_onshell (S : FourCurrentSystem) (p : Vec2) : psiKernelHat S S.m p = 1 := by
  set w : ℝ := Real.sqrt (S.m ^ 2 + normSq2 p) with hw
  have hnn : 0 ≤ normSq2 p := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hwsq : w ^ 2 = S.m ^ 2 + normSq2 p := Real.sq_sqrt (by positivity)
  have hneg : normSq2 (neg2 p) = normSq2 p := by simp [normSq2, dot2, neg2]
  have h1 : psiKernelHat S S.m p =
      ∫ x : Vec3, halfspaceExp w (neg2 p) x * (psiKernelOf S x : ℂ) := by
    unfold psiKernelHat halfspaceExp
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    congr 2
    simp only [dot2, neg2, ← hw]
    push_cast
    ring
  have hodd : ∀ l ∈ S.oddMasses.toList, S.m < l := fun l hl => by
    have h2 := S.source.hoddMasses l (by rw [S.hsource_odd]; exact Finset.mem_toList.mp hl)
    rw [S.hsource_m] at h2
    exact h2.1
  have h2 := filterKernel_onshell_transform S.m w S.hm_pos (neg2 p) (by rw [hneg, hwsq]; ring)
    S.hb_sm S.hb_supp S.oddMasses.toList hodd
  obtain ⟨g_rad, hrad⟩ := S.hb_radial
  have hquad := (sec4_radial_bump_complex_quadric S.b g_rad hrad S.hb_sm.continuous S.hb_supp).2 S.m
    (by
      have h3 : bumpFourierComplex S.b (Complex.I * (S.m : ℂ), 0, 0) =
          ((∫ y : Vec3, Real.exp (S.m * y.1) * S.b y : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        unfold bumpFourierComplex
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [Complex.ofReal_mul, Complex.ofReal_exp]
        congr 2
        push_cast
        linear_combination (-(S.m : ℂ) * (y.1 : ℂ)) * Complex.I_sq
      rw [h3, S.hb_norm_e1, Complex.ofReal_one])
    (-(Complex.I * (w : ℂ)), (p.1 : ℂ), (p.2 : ℂ)) (by
      have hwC : (w : ℂ) ^ 2 = (S.m : ℂ) ^ 2 + ((p.1 : ℂ) * p.1 + (p.2 : ℂ) * p.2) := by
        exact_mod_cast hwsq
      simp only
      linear_combination (w : ℂ) ^ 2 * Complex.I_sq - hwC)
  rw [h1]
  unfold psiKernelOf FourCurrentSystem.psiKernel
  rw [h2, ← hquad]
  unfold bumpFourierComplex halfspaceExp
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [neg2]
  congr 2
  push_cast
  linear_combination (-((w : ℂ) * (y.1 : ℂ))) * Complex.I_sq

/-- Joint measurability of the Euclidean symbol of the filter kernel. -/
private lemma measurable_psiKernelHat (S : FourCurrentSystem) :
    Measurable fun q : ℝ × Vec2 => psiKernelHat S q.1 q.2 := by
  have hK : Continuous (psiKernelOf S) := (psiKernel_basic S).1.continuous
  have hc : Continuous fun t : (ℝ × Vec2) × Vec3 =>
      Complex.exp (-((Real.sqrt (t.1.1 ^ 2 + normSq2 t.1.2) * t.2.1 : ℝ) : ℂ) -
        Complex.I * ((dot2 t.1.2 t.2.2 : ℝ) : ℂ)) * (psiKernelOf S t.2 : ℂ) := by
    unfold normSq2 dot2
    fun_prop
  exact hc.measurable.stronglyMeasurable.integral_prod_right'.measurable

/-- Exponential growth bound for the Euclidean symbol of the filter kernel. -/
private lemma norm_psiKernelHat_le (S : FourCurrentSystem) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lam : ℝ) (p : Vec2),
      ‖psiKernelHat S lam p‖ ≤ C * Real.exp (Real.sqrt (lam ^ 2 + normSq2 p)) := by
  obtain ⟨hsm, hsupp, hball⟩ := psiKernel_basic S
  have hint : Integrable (psiKernelOf S) := hsm.continuous.integrable_of_hasCompactSupport hsupp
  refine ⟨∫ x, ‖psiKernelOf S x‖, integral_nonneg fun _ => norm_nonneg _, fun lam p => ?_⟩
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hint.norm.mul_const _) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, mul_comm]
  by_cases h0 : psiKernelOf S x = 0
  · simp [h0]
  · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have h1 := (hball x h0).1
    have hw := Real.sqrt_nonneg (lam ^ 2 + normSq2 p)
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith [(abs_le.mp h1).1]

/-! #### Weighted integrability of the smeared density at fixed relative times -/

private lemma haar_vec2 : (volume : Measure Vec2).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

private lemma haar_vec3 : (volume : Measure Vec3).IsAddHaarMeasure := by
  have := haar_vec2
  exact Measure.prod.instIsAddHaarMeasure _ _

/-- Translation and reflection invariance of Lebesgue integrals over `Vec3`. -/
private lemma lintegral_vec3_reflect (f : Vec3 → ENNReal) (a : Vec3) :
    ∫⁻ x, f (a - x) = ∫⁻ x, f x := by
  have := haar_vec3
  exact lintegral_sub_left_eq_self f a

/-- Measurability of the four-fold smearing integrand. -/
private lemma measurable_smear_density {K : Vec3 → ℝ} (hK : Continuous K)
    {D : Vec3 × Vec3 × Vec3 → ℝ} (hD : Measurable D) :
    Measurable (fun q : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) =>
      K q.2.1 * K q.2.2.1 * K q.2.2.2.1 * K q.2.2.2.2 *
        (-2 * D (sub3 (sub3 q.1.1 q.2.1) (neg3 q.2.2.2.2),
          sub3 (sub3 q.1.2.1 q.2.2.1) (neg3 q.2.2.2.2),
          sub3 (sub3 q.1.2.2 q.2.2.2.1) (neg3 q.2.2.2.2)))) := by
  have harg : Measurable (fun q : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) =>
      (sub3 (sub3 q.1.1 q.2.1) (neg3 q.2.2.2.2),
        sub3 (sub3 q.1.2.1 q.2.2.1) (neg3 q.2.2.2.2),
        sub3 (sub3 q.1.2.2 q.2.2.2.1) (neg3 q.2.2.2.2))) := by
    unfold sub3 neg3
    fun_prop
  have hDm := hD.comp harg
  simp only [Function.comp_def] at hDm
  have hKm := hK.measurable
  fun_prop

private lemma measurable_smeared_density {K : Vec3 → ℝ} (hK : Continuous K)
    {D : Vec3 × Vec3 × Vec3 → ℝ} (hD : Measurable D) : Measurable (smearedUrsell4 K D) :=
  (measurable_smear_density hK hD).stronglyMeasurable.integral_prod_right'.measurable

/-- Indicator of the box of radius two around the origin of difference space. -/
private noncomputable def boxTwo (u : Vec3 × Vec3 × Vec3) : ENNReal :=
  (Metric.closedBall (0 : Vec3 × Vec3 × Vec3) 2).indicator (fun _ => 1) u

private lemma measurable_boxTwo : Measurable boxTwo :=
  measurable_const.indicator measurableSet_closedBall

/-- A density smeared with a bounded kernel of unit support is dominated by a box average. -/
private lemma enorm_smeared_density_le {K : Vec3 → ℝ} (hK : Continuous K) (hKs : HasCompactSupport K)
    (hK1 : ∀ x, K x ≠ 0 → ‖x‖ ≤ 1) {D : Vec3 × Vec3 × Vec3 → ℝ} (hD : Measurable D) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ u : Vec3 × Vec3 × Vec3,
      ‖smearedUrsell4 K D u‖ₑ ≤ C * ∫⁻ w, boxTwo (u - w) * ‖D w‖ₑ := by
  obtain ⟨M, hM⟩ := hKs.exists_bound_of_continuous hK
  have hKm := hK.measurable
  let κ : ENNReal := ENNReal.ofReal M
  have hκ : ∀ x, ‖K x‖ₑ ≤ κ := fun x => by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM x)
  have hKint : ∫⁻ x, ‖K x‖ₑ ≠ ⊤ :=
    (hK.integrable_of_hasCompactSupport hKs).hasFiniteIntegral.ne
  refine ⟨2 * κ ^ 3 * ∫⁻ x, ‖K x‖ₑ, ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hKint, fun u => ?_⟩
  let Ψ : Vec3 × Vec3 × Vec3 → ENNReal := fun w => boxTwo (u - w) * ‖D w‖ₑ
  have hΨ : Measurable Ψ :=
    (measurable_boxTwo.comp (measurable_const.sub measurable_id)).mul hD.enorm
  have hpt : ∀ v : Vec3 × Vec3 × Vec3 × Vec3,
      ‖K v.1 * K v.2.1 * K v.2.2.1 * K v.2.2.2 *
        (-2 * D (sub3 (sub3 u.1 v.1) (neg3 v.2.2.2), sub3 (sub3 u.2.1 v.2.1) (neg3 v.2.2.2),
          sub3 (sub3 u.2.2 v.2.2.1) (neg3 v.2.2.2)))‖ₑ ≤
      2 * κ ^ 3 * (‖K v.2.2.2‖ₑ *
        Ψ (u.1 + v.2.2.2 - v.1, u.2.1 + v.2.2.2 - v.2.1, u.2.2 + v.2.2.2 - v.2.2.1)) := by
    intro v
    have harg : (sub3 (sub3 u.1 v.1) (neg3 v.2.2.2), sub3 (sub3 u.2.1 v.2.1) (neg3 v.2.2.2),
        sub3 (sub3 u.2.2 v.2.2.1) (neg3 v.2.2.2)) =
        (u.1 + v.2.2.2 - v.1, u.2.1 + v.2.2.2 - v.2.1, u.2.2 + v.2.2.2 - v.2.2.1) := by
      ext <;> simp [sub3, neg3] <;> ring
    rw [harg]
    by_cases h0 : K v.1 * K v.2.1 * K v.2.2.1 * K v.2.2.2 = 0
    · rw [h0, zero_mul, enorm_zero]; exact zero_le
    · simp only [mul_eq_zero, not_or] at h0
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h0
      have hbox : boxTwo (u - (u.1 + v.2.2.2 - v.1, u.2.1 + v.2.2.2 - v.2.1,
          u.2.2 + v.2.2.2 - v.2.2.1)) = 1 := by
        refine Set.indicator_of_mem ?_ _
        rw [mem_closedBall_zero_iff]
        have hdiff : ∀ a b : Vec3, K a ≠ 0 → K b ≠ 0 → ‖a - b‖ ≤ 2 := fun a b ha hb =>
          (norm_sub_le a b).trans (by linarith [hK1 a ha, hK1 b hb])
        have hd1 := hdiff _ _ h1 h4
        have hd2 := hdiff _ _ h2 h4
        have hd3 := hdiff _ _ h3 h4
        have he : u - (u.1 + v.2.2.2 - v.1, u.2.1 + v.2.2.2 - v.2.1, u.2.2 + v.2.2.2 - v.2.2.1) =
            (v.1 - v.2.2.2, v.2.1 - v.2.2.2, v.2.2.1 - v.2.2.2) := by
          ext <;> simp <;> ring
        rw [he]
        simp only [Prod.norm_mk, max_le_iff]
        exact ⟨hd1, hd2, hd3⟩
      simp only [Ψ, hbox, one_mul, enorm_mul, enorm_neg]
      have h2e : ‖(2 : ℝ)‖ₑ = 2 := by
        rw [Real.enorm_eq_ofReal (by norm_num)]; simp
      rw [h2e]
      calc _ ≤ κ * κ * κ * ‖K v.2.2.2‖ₑ * (2 * ‖D (u.1 + v.2.2.2 - v.1, u.2.1 + v.2.2.2 - v.2.1,
              u.2.2 + v.2.2.2 - v.2.2.1)‖ₑ) := by
            gcongr <;> exact hκ _
        _ = _ := by ring
  have hmeas4 : Measurable fun v : Vec3 × Vec3 × Vec3 × Vec3 => ‖K v.2.2.2‖ₑ *
      Ψ (u.1 + v.2.2.2 - v.1, u.2.1 + v.2.2.2 - v.2.1, u.2.2 + v.2.2.2 - v.2.2.1) :=
    (by fun_prop : Measurable fun v : Vec3 × Vec3 × Vec3 × Vec3 => ‖K v.2.2.2‖ₑ).mul
      (hΨ.comp (by fun_prop))
  have hswap : ∫⁻ v : Vec3 × Vec3 × Vec3 × Vec3, ‖K v.2.2.2‖ₑ *
      Ψ (u.1 + v.2.2.2 - v.1, u.2.1 + v.2.2.2 - v.2.1, u.2.2 + v.2.2.2 - v.2.2.1) =
      (∫⁻ x, ‖K x‖ₑ) * ∫⁻ w, Ψ w := by
    have hassoc : MeasurePreserving
        (fun d : Vec3 × Vec3 × Vec3 × Vec3 => ((d.1, d.2.1, d.2.2.1), d.2.2.2)) volume volume := by
      have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (Vec3 × Vec3) × Vec3 ≃ᵐ _).symm
          volume volume := volume_preserving_prodAssoc.symm _
      have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc : (Vec3 × (Vec3 × Vec3)) × Vec3 ≃ᵐ _).symm
          volume volume := volume_preserving_prodAssoc.symm _
      exact h2.comp ((MeasurePreserving.id volume).prod h1)
    let H : (Vec3 × Vec3 × Vec3) × Vec3 → ENNReal := fun d => ‖K d.2‖ₑ *
      Ψ (u.1 + d.2 - d.1.1, u.2.1 + d.2 - d.1.2.1, u.2.2 + d.2 - d.1.2.2)
    have hH : Measurable H :=
      (by fun_prop : Measurable fun d : (Vec3 × Vec3 × Vec3) × Vec3 => ‖K d.2‖ₑ).mul
        (hΨ.comp (by fun_prop))
    have e1 := hassoc.lintegral_comp hH
    change ∫⁻ v : Vec3 × Vec3 × Vec3 × Vec3, H ((v.1, v.2.1, v.2.2.1), v.2.2.2) = _
    rw [e1, Measure.volume_eq_prod, lintegral_prod_symm _ hH.aemeasurable,
      ← lintegral_mul_const _ hKm.enorm]
    refine lintegral_congr fun d => ?_
    have hslice : Measurable fun x : Vec3 × Vec3 × Vec3 =>
        Ψ (u.1 + d - x.1, u.2.1 + d - x.2.1, u.2.2 + d - x.2.2) := hΨ.comp (by fun_prop)
    simp only [H]
    rw [lintegral_const_mul _ hslice]
    congr 1
    rw [Measure.volume_eq_prod, lintegral_prod _ hslice.aemeasurable,
      lintegral_prod _ hΨ.aemeasurable]
    have hin : ∀ x₁ : Vec3, (∫⁻ y : Vec3 × Vec3, Ψ (u.1 + d - x₁, u.2.1 + d - y.1, u.2.2 + d - y.2)) =
        ∫⁻ y : Vec3 × Vec3, Ψ (u.1 + d - x₁, y) := fun x₁ => by
      have hm1 : Measurable fun y : Vec3 × Vec3 => Ψ (u.1 + d - x₁, y) :=
        hΨ.comp (by fun_prop)
      have hm2 : Measurable fun y : Vec3 × Vec3 =>
          Ψ (u.1 + d - x₁, u.2.1 + d - y.1, u.2.2 + d - y.2) := hΨ.comp (by fun_prop)
      rw [Measure.volume_eq_prod, lintegral_prod _ hm2.aemeasurable,
        lintegral_prod _ hm1.aemeasurable]
      refine (lintegral_congr fun x₂ => lintegral_vec3_reflect
        (fun x₃ => Ψ (u.1 + d - x₁, u.2.1 + d - x₂, x₃)) (u.2.2 + d)).trans ?_
      exact lintegral_vec3_reflect (fun x₂ => ∫⁻ x₃ : Vec3, Ψ (u.1 + d - x₁, x₂, x₃)) (u.2.1 + d)
    simp only [hin]
    exact lintegral_vec3_reflect (fun x₁ => ∫⁻ y : Vec3 × Vec3, Ψ (x₁, y)) (u.1 + d)
  calc ‖smearedUrsell4 K D u‖ₑ
      ≤ ∫⁻ v : Vec3 × Vec3 × Vec3 × Vec3, ‖K v.1 * K v.2.1 * K v.2.2.1 * K v.2.2.2 *
        (-2 * D (sub3 (sub3 u.1 v.1) (neg3 v.2.2.2), sub3 (sub3 u.2.1 v.2.1) (neg3 v.2.2.2),
          sub3 (sub3 u.2.2 v.2.2.1) (neg3 v.2.2.2)))‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ v : Vec3 × Vec3 × Vec3 × Vec3, 2 * κ ^ 3 * (‖K v.2.2.2‖ₑ *
        Ψ (u.1 + v.2.2.2 - v.1, u.2.1 + v.2.2.2 - v.2.1, u.2.2 + v.2.2.2 - v.2.2.1)) :=
        lintegral_mono hpt
    _ = _ := by
        rw [lintegral_const_mul _ hmeas4, hswap]
        ring

private lemma pairCoordsDiff_apply (t : ℝ × ℝ × ℝ) (ξ : Vec2 × Vec2 × Vec2) :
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

private lemma continuous_pairCoordsDiff :
    Continuous (fun q : (ℝ × ℝ × ℝ) × Vec2 × Vec2 × Vec2 => pairCoordsDiffFun (q.1, q.2)) := by
  simp only [pairCoordsDiff_apply]
  fun_prop

/-- The set of slice points whose differences fall in a fixed box has bounded volume. -/
private lemma slice_box_volume_le (s s' : ℝ) (w : Vec3 × Vec3 × Vec3) :
    ∫⁻ p : ℝ × Vec2 × Vec2 × Vec2, boxTwo (pairCoordsDiffFun ((p.1, s, s'), p.2) - w) ≤
      volume (Metric.closedBall (0 : ℝ × Vec2 × Vec2 × Vec2) 8) := by
  have hv2 := haar_vec2
  have hhaar1 : (volume : Measure (Vec2 × Vec2)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hhaar2 : (volume : Measure (Vec2 × Vec2 × Vec2)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hhaar : (volume : Measure (ℝ × Vec2 × Vec2 × Vec2)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  let ctr : ℝ × Vec2 × Vec2 × Vec2 :=
    (-s / 2 + s' / 2 - w.1.1,
      (-(w.1.2.1 + w.2.1.2.1) / 2 + w.2.2.2.1 / 2, -(w.1.2.2 + w.2.1.2.2) / 2 + w.2.2.2.2 / 2),
      (w.1.2.1 - w.2.1.2.1, w.1.2.2 - w.2.1.2.2), (w.2.2.2.1, w.2.2.2.2))
  have hle : ∀ p : ℝ × Vec2 × Vec2 × Vec2, boxTwo (pairCoordsDiffFun ((p.1, s, s'), p.2) - w) ≤
      (Metric.closedBall ctr 8).indicator (fun _ => (1 : ENNReal)) p := by
    intro p
    unfold boxTwo
    by_cases hp : pairCoordsDiffFun ((p.1, s, s'), p.2) - w ∈
        Metric.closedBall (0 : Vec3 × Vec3 × Vec3) 2
    · have hmem : p ∈ Metric.closedBall ctr 8 := by
        rw [mem_closedBall_zero_iff] at hp
        rw [mem_closedBall_iff_norm]
        simp only [pairCoordsDiff_apply, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le,
          Prod.fst_sub, Prod.snd_sub] at hp
        simp only [ctr, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le, Prod.fst_sub,
          Prod.snd_sub]
        obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8, h9⟩ := hp
        refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hp]; exact zero_le
  calc _ ≤ ∫⁻ p, (Metric.closedBall ctr 8).indicator (fun _ => (1 : ENNReal)) p := lintegral_mono hle
    _ = volume (Metric.closedBall ctr 8) := by
        rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const, one_mul]
    _ = _ := Measure.addHaar_closedBall_center _ _ _

/-- Weight on difference space reproducing `exp (z T)` on the slices. -/
private noncomputable def sliceWeight (z : ℝ) (w : Vec3 × Vec3 × Vec3) : ℝ :=
  Real.exp (-z / 2 * w.1.1 + -z / 2 * w.2.1.1 + z / 2 * w.2.2.1)

private lemma measurable_sliceWeight (z : ℝ) : Measurable (sliceWeight z) := by
  unfold sliceWeight
  fun_prop

/-- The four-current density is integrable against the slice weight below threshold. -/
private lemma sliceWeight_density_integrable (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (z : ℝ) (hz : |z| < 2 * S.m) :
    Integrable (fun w : Vec3 × Vec3 × Vec3 => sliceWeight z w * S.D_dens w) := by
  let q : Fin 4 → Vec3 := ![(-z / 2, 0, 0), (-z / 2, 0, 0), (z / 2, 0, 0), (z / 2, 0, 0)]
  have hn : ∀ a : ℝ, norm3 (a, 0, 0) = |a| := fun a => by
    unfold norm3 normSq3 dot3
    simp only [mul_zero, add_zero]
    exact Real.sqrt_mul_self_eq_abs a
  have hz1 : |-z / 2| < S.m := by rw [abs_div, abs_neg, abs_two]; linarith
  have hz2 : |z / 2| < S.m := by rw [abs_div, abs_two]; linarith
  have hneg : ((-z / 2, 0, 0) : Vec3) = neg3 (z / 2, 0, 0) := by
    simp only [neg3, neg_zero, neg_div]
  have h := (lem_fourrows S E q hneg hneg (by
    intro i
    fin_cases i
    · exact (hn _).trans_lt hz1
    · exact (hn _).trans_lt hz1
    · exact (hn _).trans_lt hz2
    · exact (hn _).trans_lt hz2)).2.2
  refine h.congr (Eventually.of_forall fun w => ?_)
  change Real.exp (dot3 (-z / 2, 0, 0) w.1 + dot3 (-z / 2, 0, 0) w.2.1 + dot3 (z / 2, 0, 0) w.2.2) *
    S.D_dens w = _
  simp only [sliceWeight, dot3, zero_mul, add_zero]

/-- On a box of radius two the time weight is controlled by the slice weight. -/
private lemma exp_time_le_sliceWeight (z s s' : ℝ) (p : ℝ × Vec2 × Vec2 × Vec2) (w : Vec3 × Vec3 × Vec3)
    (hp : pairCoordsDiffFun ((p.1, s, s'), p.2) - w ∈
      Metric.closedBall (0 : Vec3 × Vec3 × Vec3) 2) :
    Real.exp (z * p.1) ≤ Real.exp (3 * |z|) * sliceWeight z w := by
  unfold sliceWeight
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [mem_closedBall_zero_iff] at hp
  have h1 := ((norm_fst_le _).trans (norm_fst_le _)).trans hp
  have h4 := (((norm_fst_le _).trans (norm_fst_le _)).trans (norm_snd_le _)).trans hp
  have h7 := (((norm_fst_le _).trans (norm_snd_le _)).trans (norm_snd_le _)).trans hp
  simp only [pairCoordsDiff_apply, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at h1 h4 h7
  set d1 := -p.1 / 2 - s / 2 - (p.1 / 2 - s' / 2) - w.1.1 with hd1
  set d2 := -p.1 / 2 + s / 2 - (p.1 / 2 - s' / 2) - w.2.1.1 with hd2
  set d3 := p.1 / 2 + s' / 2 - (p.1 / 2 - s' / 2) - w.2.2.1 with hd3
  have hid : z * p.1 = (-z / 2 * w.1.1 + -z / 2 * w.2.1.1 + z / 2 * w.2.2.1) +
      (-(z * d1) / 2 + -(z * d2) / 2 + z * d3 / 2) := by
    rw [hd1, hd2, hd3]; ring
  have hb : ∀ d : ℝ, |d| ≤ 2 → |z * d| ≤ 2 * |z| := fun d hd => by
    rw [abs_mul]; nlinarith [abs_nonneg z]
  have e1 := abs_le.mp (hb d1 h1)
  have e2 := abs_le.mp (hb d2 h4)
  have e3 := abs_le.mp (hb d3 h7)
  rw [hid]
  linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

private lemma boxed_weight_le (z s s' : ℝ) (D : Vec3 × Vec3 × Vec3 → ℝ) (p : ℝ × Vec2 × Vec2 × Vec2)
    (w : Vec3 × Vec3 × Vec3) :
    ENNReal.ofReal (Real.exp (z * p.1)) *
        (boxTwo (pairCoordsDiffFun ((p.1, s, s'), p.2) - w) * ‖D w‖ₑ) ≤
      ENNReal.ofReal (Real.exp (3 * |z|)) * (‖sliceWeight z w * D w‖ₑ *
        boxTwo (pairCoordsDiffFun ((p.1, s, s'), p.2) - w)) := by
  by_cases hp : pairCoordsDiffFun ((p.1, s, s'), p.2) - w ∈
      Metric.closedBall (0 : Vec3 × Vec3 × Vec3) 2
  · have h1 : boxTwo (pairCoordsDiffFun ((p.1, s, s'), p.2) - w) = 1 := Set.indicator_of_mem hp _
    have hwt : 0 ≤ sliceWeight z w := (Real.exp_pos _).le
    rw [h1, one_mul, mul_one, enorm_mul, ← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    rw [Real.enorm_of_nonneg hwt, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (exp_time_le_sliceWeight z s s' p w hp)
  · have h1 : boxTwo (pairCoordsDiffFun ((p.1, s, s'), p.2) - w) = 0 :=
      Set.indicator_of_notMem hp _
    rw [h1, zero_mul, mul_zero, mul_zero, mul_zero]

/-- Tonelli bound for a kernel average with uniformly bounded kernel mass. -/
private lemma lintegral_kernel_average_le {Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    {μ : Measure Y} {ν : Measure W} [SFinite μ] [SFinite ν]
    {χ : Y × W → ENNReal} (hχ : Measurable χ) {e d : W → ENNReal} (he : Measurable e)
    (hd : Measurable d) (a : Y → ENNReal) (B V : ENNReal)
    (hpt : ∀ p w, a p * (χ (p, w) * d w) ≤ B * (e w * χ (p, w)))
    (hV : ∀ w, ∫⁻ p, χ (p, w) ∂μ ≤ V) :
    ∫⁻ p, a p * ∫⁻ w, χ (p, w) * d w ∂ν ∂μ ≤ B * ((∫⁻ w, e w ∂ν) * V) := by
  have hQ : Measurable (Function.uncurry fun (p : Y) (w : W) => e w * χ (p, w)) :=
    (he.comp measurable_snd).mul hχ
  have hQr : ∀ p, Measurable fun w => e w * χ (p, w) := fun p =>
    hQ.comp (measurable_const.prodMk measurable_id)
  have hQi : Measurable fun p => ∫⁻ w, e w * χ (p, w) ∂ν := hQ.lintegral_prod_right'
  have hb : ∀ p, Measurable fun w => χ (p, w) * d w := fun p =>
    (hχ.comp (measurable_const.prodMk measurable_id)).mul hd
  calc _ ≤ ∫⁻ p, B * ∫⁻ w, e w * χ (p, w) ∂ν ∂μ := by
        refine lintegral_mono fun p => ?_
        rw [← lintegral_const_mul _ (hb p), ← lintegral_const_mul _ (hQr p)]
        exact lintegral_mono fun w => hpt p w
    _ = B * ∫⁻ w, ∫⁻ p, e w * χ (p, w) ∂μ ∂ν := by
        rw [lintegral_const_mul _ hQi, lintegral_lintegral_swap hQ.aemeasurable]
    _ ≤ _ := by
        refine mul_le_mul' le_rfl ?_
        rw [← lintegral_mul_const _ he]
        refine lintegral_mono fun w => ?_
        have hs : Measurable fun p => χ (p, w) := hχ.comp (measurable_id.prodMk measurable_const)
        rw [lintegral_const_mul _ hs]
        exact mul_le_mul' le_rfl (hV w)

private lemma measurable_slice_box (s s' : ℝ) :
    Measurable fun q : (ℝ × Vec2 × Vec2 × Vec2) × (Vec3 × Vec3 × Vec3) =>
      boxTwo (pairCoordsDiffFun ((q.1.1, s, s'), q.1.2) - q.2) := by
  refine measurable_boxTwo.comp (Continuous.measurable ?_)
  exact (continuous_pairCoordsDiff.comp (by fun_prop :
    Continuous fun q : (ℝ × Vec2 × Vec2 × Vec2) × (Vec3 × Vec3 × Vec3) =>
      ((q.1.1, s, s'), q.1.2))).sub continuous_snd

/-- Slice averages of a weighted density are finite. -/
private lemma lintegral_boxed_slices_lt_top (z s s' : ℝ) {D : Vec3 × Vec3 × Vec3 → ℝ} (hD : Measurable D)
    (hint : Integrable fun w => sliceWeight z w * D w) :
    ∫⁻ p : ℝ × Vec2 × Vec2 × Vec2, ENNReal.ofReal (Real.exp (z * p.1)) *
      ∫⁻ w, boxTwo (pairCoordsDiffFun ((p.1, s, s'), p.2) - w) * ‖D w‖ₑ < ⊤ := by
  have he : Measurable fun w => ‖sliceWeight z w * D w‖ₑ :=
    ((measurable_sliceWeight z).mul hD).enorm
  have h := lintegral_kernel_average_le (measurable_slice_box s s') he hD.enorm
    (fun p : ℝ × Vec2 × Vec2 × Vec2 => ENNReal.ofReal (Real.exp (z * p.1)))
    (ENNReal.ofReal (Real.exp (3 * |z|))) _ (boxed_weight_le z s s' D)
    (slice_box_volume_le s s') (μ := volume) (ν := volume)
  exact lt_of_le_of_lt h (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top hint.hasFiniteIntegral measure_closedBall_lt_top))

/-- Measurability of the connected density of the filtered field. -/
private lemma measurable_upsiDens (S : FourCurrentSystem) : Measurable (UpsiDensOf S) :=
  measurable_smeared_density (psiKernel_basic S).1.continuous
    (Measure.measurable_rnDeriv S.μ_D volume).ennreal_toReal

/-- At fixed relative times the connected density of the filtered field is integrable against
every exponential weight `exp (z T)` with `|z| < 2m`. -/
private lemma upsi_weighted_integrable (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (s s' z : ℝ) (hz : |z| < 2 * S.m) :
    Integrable (fun p : ℝ × Vec2 × Vec2 × Vec2 =>
      Real.exp (z * p.1) * UpsiDensOf S (pairCoordsDiffFun ((p.1, s, s'), p.2))) := by
  obtain ⟨hsm, hcs, hball⟩ := psiKernel_basic S
  have hD : Measurable S.D_dens :=
    (Measure.measurable_rnDeriv S.μ_D volume).ennreal_toReal
  have hu : Measurable fun p : ℝ × Vec2 × Vec2 × Vec2 =>
      pairCoordsDiffFun ((p.1, s, s'), p.2) := (continuous_pairCoordsDiff.comp (by fun_prop :
      Continuous fun p : ℝ × Vec2 × Vec2 × Vec2 => ((p.1, s, s'), p.2))).measurable
  have hw : Measurable fun p : ℝ × Vec2 × Vec2 × Vec2 => Real.exp (z * p.1) := by fun_prop
  refine ⟨(hw.mul ((measurable_upsiDens S).comp hu)).aestronglyMeasurable, ?_⟩
  obtain ⟨C, hC, hbd⟩ := enorm_smeared_density_le hsm.continuous hcs (fun x hx => (hball x hx).2) hD
  have hfin := lintegral_boxed_slices_lt_top z s s' hD (sliceWeight_density_integrable S E z hz)
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hC.lt_top hfin)
  rw [← lintegral_const_mul' _ _ hC]
  refine lintegral_mono fun p => ?_
  rw [enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
  exact mul_le_mul' le_rfl (hbd _)

/-! #### The crossed contraction as one spectral integral, and its one-particle atom -/

private lemma sigmaFinite_of_poly_growth {σ : Measure ℝ}
    (hσ : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      σ (Set.Iic R) ≤ ENNReal.ofReal (C * (1 + R) ^ N)) : SigmaFinite σ := by
  obtain ⟨C, N, -, h⟩ := hσ
  refine ⟨⟨⟨fun n : ℕ => Set.Iic (n : ℝ), fun _ => trivial, fun n =>
    (h n n.cast_nonneg).trans_lt ENNReal.ofReal_lt_top, ?_⟩⟩⟩
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge x
  exact Set.mem_iUnion.mpr ⟨n, hn⟩

/-- Exponential weights are integrable against polynomially bounded measures on `[0, ∞)`. -/
private lemma integrable_exp_of_poly_growth {σ : Measure ℝ} (h0 : σ (Set.Iio 0) = 0)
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

/-- One-particle energy at mass `lam`. -/
private noncomputable def shellE (lam : ℝ) (p : Vec2) : ℝ := Real.sqrt (lam ^ 2 + normSq2 p)

private lemma continuous_shellE : Continuous fun q : ℝ × Vec2 => shellE q.1 q.2 := by
  unfold shellE normSq2 dot2
  fun_prop

private lemma abs_le_shellE (lam : ℝ) (p : Vec2) : |lam| ≤ shellE lam p := by
  refine Real.abs_le_sqrt ?_
  have : 0 ≤ normSq2 p := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  linarith

private lemma shellE_nonneg (lam : ℝ) (p : Vec2) : 0 ≤ shellE lam p := Real.sqrt_nonneg _

/-- Total two-particle energy on `σ ⊗ σ ⊗ dp`. -/
private noncomputable def pairE2 (q : ℝ × ℝ × Vec2 × Vec2) : ℝ := shellE q.1 q.2.2.1 + shellE q.2.1 q.2.2.2

private lemma continuous_pairE2 : Continuous pairE2 :=
  (continuous_shellE.comp (by fun_prop : Continuous fun q : ℝ × ℝ × Vec2 × Vec2 => (q.1, q.2.2.1))).add
    (continuous_shellE.comp
      (by fun_prop : Continuous fun q : ℝ × ℝ × Vec2 × Vec2 => (q.2.1, q.2.2.2)))

/-- Total and relative momenta of an ordered pair. -/
private noncomputable def pkMap (p : Vec2 × Vec2) : Vec2 × Vec2 :=
  (add2 p.1 p.2, smul2 (1 / 2) (sub2 p.1 p.2))

/-- The change to total and relative momenta is a homeomorphism. -/
private noncomputable def pkHomeo : (Vec2 × Vec2) ≃ₜ (Vec2 × Vec2) where
  toFun := pkMap
  invFun := fun q => (add2 (smul2 (1 / 2) q.1) q.2, sub2 (smul2 (1 / 2) q.1) q.2)
  left_inv := fun p => by
    ext <;> simp only [pkMap, add2, sub2, smul2] <;> ring
  right_inv := fun p => by
    ext <;> simp only [pkMap, add2, sub2, smul2] <;> ring
  continuous_toFun := by
    unfold pkMap add2 sub2 smul2
    fun_prop
  continuous_invFun := by
    unfold add2 sub2 smul2
    fun_prop

private lemma continuous_pkMap : Continuous pkMap := pkHomeo.continuous

/-- Time-independent weight of the crossed contraction. -/
private noncomputable def crossedWeight (S : FourCurrentSystem) (s s' : ℝ) (f g : Vec2 × Vec2 → ℂ)
    (q : ℝ × ℝ × Vec2 × Vec2) : ℂ :=
  let ω₁ := shellE q.1 q.2.2.1
  let ω₂ := shellE q.2.1 q.2.2.2
  let K1 := psiKernelHat S q.1 q.2.2.1
  let K2 := psiKernelHat S q.2.1 q.2.2.2
  (1 : ℂ) / (((2 * Real.pi) ^ 4 * 4 * ω₁ * ω₂ : ℝ) : ℂ) *
    (Complex.exp (-((((s + s') / 2) * (ω₁ - ω₂) : ℝ) : ℂ)) *
      starRingEnd ℂ K1 * starRingEnd ℂ K2 * K1 * K2 * starRingEnd ℂ (g (pkMap q.2.2)) *
        f (pkMap q.2.2) +
     Complex.exp (-((((s - s') / 2) * (ω₁ - ω₂) : ℝ) : ℂ)) *
      starRingEnd ℂ K1 * starRingEnd ℂ K2 * K1 * K2 *
        starRingEnd ℂ (g ((pkMap q.2.2).1, neg2 (pkMap q.2.2).2)) * f (pkMap q.2.2))

/-- Spectral density of the crossed contraction at the reference time `2c`. -/
private noncomputable def crossedDensity (S : FourCurrentSystem) (s s' c : ℝ) (f g : Vec2 × Vec2 → ℂ)
    (q : ℝ × ℝ × Vec2 × Vec2) : ℂ :=
  Complex.exp (-((2 * c * pairE2 q : ℝ) : ℂ)) * crossedWeight S s s' f g q

private lemma measurable_crossed_combination {Y : Type*} [MeasurableSpace Y] {ω₁ ω₂ : Y → ℝ}
    {K1 K2 g1 g2 f1 : Y → ℂ} (hω₁ : Measurable ω₁) (hω₂ : Measurable ω₂) (hK1 : Measurable K1)
    (hK2 : Measurable K2) (hg1 : Measurable g1) (hg2 : Measurable g2) (hf1 : Measurable f1)
    (a a' : ℝ) :
    Measurable fun q => (1 : ℂ) / (((2 * Real.pi) ^ 4 * 4 * ω₁ q * ω₂ q : ℝ) : ℂ) *
      (Complex.exp (-((a * (ω₁ q - ω₂ q) : ℝ) : ℂ)) *
        starRingEnd ℂ (K1 q) * starRingEnd ℂ (K2 q) * K1 q * K2 q * starRingEnd ℂ (g1 q) * f1 q +
       Complex.exp (-((a' * (ω₁ q - ω₂ q) : ℝ) : ℂ)) *
        starRingEnd ℂ (K1 q) * starRingEnd ℂ (K2 q) * K1 q * K2 q * starRingEnd ℂ (g2 q) * f1 q) := by
  have hconj : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hK1c : Measurable fun q => starRingEnd ℂ (K1 q) := hconj.comp hK1
  have hK2c : Measurable fun q => starRingEnd ℂ (K2 q) := hconj.comp hK2
  have hg1c : Measurable fun q => starRingEnd ℂ (g1 q) := hconj.comp hg1
  have hg2c : Measurable fun q => starRingEnd ℂ (g2 q) := hconj.comp hg2
  have he : ∀ b : ℝ, Measurable fun q => Complex.exp (-((b * (ω₁ q - ω₂ q) : ℝ) : ℂ)) :=
    fun b => by fun_prop
  have hw : Measurable fun q => (1 : ℂ) / (((2 * Real.pi) ^ 4 * 4 * ω₁ q * ω₂ q : ℝ) : ℂ) := by
    fun_prop
  exact hw.mul (((((((he a).mul hK1c).mul hK2c).mul hK1).mul hK2).mul hg1c).mul hf1 |>.add
    (((((((he a').mul hK1c).mul hK2c).mul hK1).mul hK2).mul hg2c).mul hf1))

private lemma measurable_crossed_energies :
    (Measurable fun q : ℝ × ℝ × Vec2 × Vec2 => shellE q.1 q.2.2.1) ∧
    (Measurable fun q : ℝ × ℝ × Vec2 × Vec2 => shellE q.2.1 q.2.2.2) := by
  have h := continuous_shellE.measurable
  exact ⟨h.comp (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))),
    h.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))⟩

private lemma measurable_psiKernelHat_comp (S : FourCurrentSystem) {Y : Type*} [MeasurableSpace Y]
    {a : Y → ℝ} {b : Y → Vec2} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun y => psiKernelHat S (a y) (b y) := by
  have h : Measurable ((fun q : ℝ × Vec2 => psiKernelHat S q.1 q.2) ∘ fun y => (a y, b y)) :=
    (measurable_psiKernelHat S).comp (ha.prodMk hb)
  simp only [Function.comp_def] at h
  exact h

private lemma continuous_pk_reflect : Continuous fun p : Vec2 × Vec2 => ((pkMap p).1, neg2 (pkMap p).2) := by
  have hneg : Continuous fun q : Vec2 × Vec2 => (q.1, neg2 q.2) := by unfold neg2; fun_prop
  exact hneg.comp continuous_pkMap

private lemma measurable_crossedWeight (S : FourCurrentSystem) (s s' : ℝ) {f g : Vec2 × Vec2 → ℂ}
    (hf : Continuous f) (hg : Continuous g) : Measurable (crossedWeight S s s' f g) := by
  have hsnd : Measurable fun q : ℝ × ℝ × Vec2 × Vec2 => q.2.2 := measurable_snd.comp measurable_snd
  have hf1 : Measurable fun q : ℝ × ℝ × Vec2 × Vec2 => f (pkMap q.2.2) :=
    (hf.comp continuous_pkMap).measurable.comp hsnd
  have hg1 : Measurable fun q : ℝ × ℝ × Vec2 × Vec2 => g (pkMap q.2.2) :=
    (hg.comp continuous_pkMap).measurable.comp hsnd
  have hg2 : Measurable fun q : ℝ × ℝ × Vec2 × Vec2 =>
      g ((pkMap q.2.2).1, neg2 (pkMap q.2.2).2) :=
    (hg.comp continuous_pk_reflect).measurable.comp hsnd
  have h := measurable_crossed_combination measurable_crossed_energies.1
    measurable_crossed_energies.2
    (measurable_psiKernelHat_comp S (measurable_fst (α := ℝ) (β := ℝ × Vec2 × Vec2))
      (measurable_fst.comp hsnd))
    (measurable_psiKernelHat_comp S
      (measurable_fst.comp (measurable_snd (α := ℝ) (β := ℝ × Vec2 × Vec2)))
      (measurable_snd.comp hsnd))
    hg1 hg2 hf1 ((s + s') / 2) ((s - s') / 2)
  unfold crossedWeight
  exact h

/-- Exponential decay of the crossed spectral density in both spectral masses. -/
private lemma norm_crossedDensity_le (S : FourCurrentSystem) {s s' c : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (hc : s / 2 + 1 < c) (hc' : s' / 2 + 1 < c) {f g : Vec2 × Vec2 → ℂ}
    (hg : Continuous g) (hgs : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ × ℝ × Vec2 × Vec2, S.m ≤ q.1 → S.m ≤ q.2.1 →
      ‖crossedDensity S s s' c f g q‖ ≤
        C * (Real.exp (-((2 * c - 2 - (s + s') / 2) * |q.1|)) *
          (Real.exp (-((2 * c - 2 - (s + s') / 2) * |q.2.1|)) * ‖f (pkMap q.2.2)‖)) := by
  obtain ⟨CK, hCK, hK⟩ := norm_psiKernelHat_le S
  obtain ⟨Mg, hMg⟩ := hgs.exists_bound_of_continuous hg
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0)
  have hm := S.hm_pos
  refine ⟨(S.m ^ 2)⁻¹ * (2 * CK ^ 4 * Mg), by positivity, fun q h1 h2 => ?_⟩
  set ω₁ := shellE q.1 q.2.2.1 with hω₁
  set ω₂ := shellE q.2.1 q.2.2.2 with hω₂
  set δ := 2 * c - 2 - (s + s') / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have ha1 : |q.1| ≤ ω₁ := abs_le_shellE _ _
  have ha2 : |q.2.1| ≤ ω₂ := abs_le_shellE _ _
  have hm1 : S.m ≤ ω₁ := h1.trans ((le_abs_self _).trans ha1)
  have hm2 : S.m ≤ ω₂ := h2.trans ((le_abs_self _).trans ha2)
  have hk1 : ‖psiKernelHat S q.1 q.2.2.1‖ ≤ CK * Real.exp ω₁ := hK _ _
  have hk2 : ‖psiKernelHat S q.2.1 q.2.2.2‖ ≤ CK * Real.exp ω₂ := hK _ _
  set K1 := psiKernelHat S q.1 q.2.2.1
  set K2 := psiKernelHat S q.2.1 q.2.2.2
  have hden : S.m ^ 2 ≤ (2 * Real.pi) ^ 4 * 4 * ω₁ * ω₂ := by
    have hpi : 1 ≤ (2 * Real.pi) ^ 4 * 4 := by
      have h3 : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have := one_le_pow₀ h3 (n := 4)
      linarith
    have h4 : S.m ^ 2 ≤ ω₁ * ω₂ := by rw [sq]; exact mul_le_mul hm1 hm2 hm.le (hm.le.trans hm1)
    calc S.m ^ 2 ≤ 1 * (ω₁ * ω₂) := by linarith
      _ ≤ (2 * Real.pi) ^ 4 * 4 * (ω₁ * ω₂) :=
        mul_le_mul_of_nonneg_right hpi (mul_nonneg (hm.le.trans hm1) (hm.le.trans hm2))
      _ = _ := by ring
  have hw : ‖(1 : ℂ) / (((2 * Real.pi) ^ 4 * 4 * ω₁ * ω₂ : ℝ) : ℂ)‖ ≤ (S.m ^ 2)⁻¹ := by
    rw [norm_div, norm_one, one_div, Complex.norm_real,
      Real.norm_of_nonneg ((sq_nonneg S.m).trans hden)]
    exact inv_anti₀ (by positivity) hden
  have hterm : ∀ (a : ℝ) (y : ℂ), |a| ≤ (s + s') / 2 → ‖y‖ ≤ Mg →
      ‖Complex.exp (-((a * (ω₁ - ω₂) : ℝ) : ℂ)) * starRingEnd ℂ K1 * starRingEnd ℂ K2 * K1 * K2 *
        starRingEnd ℂ y * f (pkMap q.2.2)‖ ≤
      CK ^ 4 * Mg * Real.exp (((s + s') / 2 + 2) * (ω₁ + ω₂)) * ‖f (pkMap q.2.2)‖ := by
    intro a y ha hy
    have he : ‖Complex.exp (-((a * (ω₁ - ω₂) : ℝ) : ℂ))‖ ≤
        Real.exp ((s + s') / 2 * (ω₁ + ω₂)) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      have h5 : |ω₁ - ω₂| ≤ ω₁ + ω₂ := abs_le.mpr ⟨by linarith, by linarith⟩
      calc -(a * (ω₁ - ω₂)) ≤ |a * (ω₁ - ω₂)| := neg_le_abs _
        _ = |a| * |ω₁ - ω₂| := abs_mul _ _
        _ ≤ (s + s') / 2 * (ω₁ + ω₂) := mul_le_mul ha h5 (abs_nonneg _) (by linarith)
    simp only [norm_mul, Complex.norm_conj]
    calc _ ≤ Real.exp ((s + s') / 2 * (ω₁ + ω₂)) * (CK * Real.exp ω₁) * (CK * Real.exp ω₂) *
          (CK * Real.exp ω₁) * (CK * Real.exp ω₂) * Mg * ‖f (pkMap q.2.2)‖ := by
          gcongr
      _ = CK ^ 4 * Mg * (Real.exp ((s + s') / 2 * (ω₁ + ω₂)) * Real.exp ω₁ * Real.exp ω₂ *
          Real.exp ω₁ * Real.exp ω₂) * ‖f (pkMap q.2.2)‖ := by ring
      _ = _ := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 3
          ring
  have hW : ‖crossedWeight S s s' f g q‖ ≤ (S.m ^ 2)⁻¹ *
      (2 * CK ^ 4 * Mg * Real.exp (((s + s') / 2 + 2) * (ω₁ + ω₂)) * ‖f (pkMap q.2.2)‖) := by
    change ‖_ * (_ + _)‖ ≤ _
    rw [norm_mul]
    refine mul_le_mul hw ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by positivity)
    have t1 := hterm ((s + s') / 2) (g (pkMap q.2.2)) (abs_of_pos (by linarith)).le (hMg _)
    have t2 := hterm ((s - s') / 2) (g ((pkMap q.2.2).1, neg2 (pkMap q.2.2).2))
      (abs_le.mpr ⟨by linarith, by linarith⟩) (hMg _)
    linarith
  unfold crossedDensity
  rw [norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hE : pairE2 q = ω₁ + ω₂ := rfl
  rw [hE]
  calc _ ≤ Real.exp (-(2 * c * (ω₁ + ω₂))) * ((S.m ^ 2)⁻¹ *
        (2 * CK ^ 4 * Mg * Real.exp (((s + s') / 2 + 2) * (ω₁ + ω₂)) * ‖f (pkMap q.2.2)‖)) :=
        mul_le_mul_of_nonneg_left hW (Real.exp_pos _).le
    _ = (S.m ^ 2)⁻¹ * (2 * CK ^ 4 * Mg) * ((Real.exp (-(2 * c * (ω₁ + ω₂))) *
          Real.exp (((s + s') / 2 + 2) * (ω₁ + ω₂))) * ‖f (pkMap q.2.2)‖) := by ring
    _ ≤ (S.m ^ 2)⁻¹ * (2 * CK ^ 4 * Mg) * ((Real.exp (-(δ * |q.1|)) *
          Real.exp (-(δ * |q.2.1|))) * ‖f (pkMap q.2.2)‖) := by
        have hexp : Real.exp (-(2 * c * (ω₁ + ω₂))) * Real.exp (((s + s') / 2 + 2) * (ω₁ + ω₂)) ≤
            Real.exp (-(δ * |q.1|)) * Real.exp (-(δ * |q.2.1|)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h6 : -(2 * c * (ω₁ + ω₂)) + ((s + s') / 2 + 2) * (ω₁ + ω₂) = -(δ * (ω₁ + ω₂)) := by
            rw [hδ]; ring
          rw [h6]
          nlinarith
        gcongr
    _ = _ := by ring

section CrossedIntegral

variable {S : FourCurrentSystem} {SL : SourceSlabLimit S.source} (SP : SpinPairFieldLimit S SL)

/-- The two-particle spectral measure space `σ ⊗ σ ⊗ dp`. -/
private noncomputable def pairSpectral : Measure (ℝ × ℝ × Vec2 × Vec2) := SP.σ.prod (SP.σ.prod volume)

private lemma ae_mass_ge : ∀ᵐ lam ∂SP.σ, S.m ≤ lam := by
  have h := measure_eq_zero_iff_ae_notMem.mp SP.hσ_gap_low
  filter_upwards [h] with lam hlam
  exact not_lt.mp hlam

private lemma ae_mass_gap : ∀ᵐ lam ∂SP.σ, lam ≠ S.m → S.m + SP.ε₁ ≤ lam := by
  have h := measure_eq_zero_iff_ae_notMem.mp SP.hσ_gap_hi
  filter_upwards [h, ae_mass_ge SP] with lam h1 h2 hne
  by_contra hlt
  exact h1 ⟨lt_of_le_of_ne h2 (Ne.symm hne), not_le.mp hlt⟩

private lemma ae_pair_mass_ge : ∀ᵐ q ∂pairSpectral SP, S.m ≤ q.1 ∧ S.m ≤ q.2.1 := by
  have := sigmaFinite_of_poly_growth SP.hσ_poly
  have h1 : ∀ᵐ q : ℝ × ℝ × Vec2 × Vec2 ∂pairSpectral SP, S.m ≤ q.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_mass_ge SP)
  have h2 : ∀ᵐ q : ℝ × ℝ × Vec2 × Vec2 ∂pairSpectral SP, S.m ≤ q.2.1 :=
    (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae (ae_mass_ge SP)
  filter_upwards [h1, h2] with q h h' using ⟨h, h'⟩

/-- The two-particle spectral energy starts at `2m`. -/
private lemma ae_pairE2_ge : ∀ᵐ q ∂pairSpectral SP, 2 * S.m ≤ pairE2 q := by
  filter_upwards [ae_pair_mass_ge SP] with q hq
  have h1 := (le_abs_self q.1).trans (abs_le_shellE q.1 q.2.2.1)
  have h2 := (le_abs_self q.2.1).trans (abs_le_shellE q.2.1 q.2.2.2)
  have : pairE2 q = shellE q.1 q.2.2.1 + shellE q.2.1 q.2.2.2 := rfl
  linarith [hq.1, hq.2]

/-- The crossed spectral density is absolutely integrable. -/
private lemma crossedDensity_integrable {s s' c : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (hc : s / 2 + 1 < c) (hc' : s' / 2 + 1 < c) {f g : Vec2 × Vec2 → ℂ}
    (hf : Continuous f) (hfs : HasCompactSupport f) (hg : Continuous g)
    (hgs : HasCompactSupport g) :
    Integrable (crossedDensity S s s' c f g) (pairSpectral SP) := by
  have hsf := sigmaFinite_of_poly_growth SP.hσ_poly
  obtain ⟨C, hC, hbd⟩ := norm_crossedDensity_le S (f := f) hs hs' hc hc' hg hgs
  have hδ : 0 < 2 * c - 2 - (s + s') / 2 := by linarith
  have h0 : SP.σ (Set.Iio 0) = 0 :=
    measure_mono_null (Set.Iio_subset_Iio S.hm_pos.le) SP.hσ_gap_low
  have hexp := integrable_exp_of_poly_growth h0 SP.hσ_poly hδ
  have hfint : Integrable fun p : Vec2 × Vec2 => ‖f (pkMap p)‖ :=
    ((hf.comp continuous_pkMap).integrable_of_hasCompactSupport
      (hfs.comp_homeomorph pkHomeo)).norm
  have hdom := (hexp.mul_prod (hexp.mul_prod hfint)).const_mul C
  refine hdom.mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable (Measurable.mul ?_ (measurable_crossedWeight S s s' hf hg))
    have := continuous_pairE2
    exact (by fun_prop : Continuous fun q : ℝ × ℝ × Vec2 × Vec2 =>
      Complex.exp (-((2 * c * pairE2 q : ℝ) : ℂ))).measurable
  · filter_upwards [ae_pair_mass_ge SP] with q hq
    exact hbd q hq.1 hq.2

/-- The crossed four-point contraction as a single spectral integral. -/
private lemma crossedFourPoint_eq_spectral {s s' c : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (hc : s / 2 + 1 < c) (hc' : s' / 2 + 1 < c) {f g : Vec2 × Vec2 → ℂ}
    (hf : Continuous f) (hfs : HasCompactSupport f) (hg : Continuous g)
    (hgs : HasCompactSupport g) {T : ℝ} (hT : 2 * c < T) :
    crossedFourPoint S SL SP s s' c T f g =
      ∫ q, Complex.exp (-(((T - 2 * c) * pairE2 q : ℝ) : ℂ)) * crossedDensity S s s' c f g q
        ∂pairSpectral SP := by
  have hsf := sigmaFinite_of_poly_growth SP.hσ_poly
  have hint := crossedDensity_integrable SP hs hs' hc hc' hf hfs hg hgs
  have hE := continuous_pairE2
  have hint2 : Integrable (fun q => Complex.exp (-(((T - 2 * c) * pairE2 q : ℝ) : ℂ)) *
      crossedDensity S s s' c f g q) (pairSpectral SP) := by
    refine hint.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun q => ?_)
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by linarith) ?_))
    exact add_nonneg (shellE_nonneg _ _) (shellE_nonneg _ _)
  unfold pairSpectral at hint2 ⊢
  rw [integral_prod _ hint2]
  unfold crossedFourPoint
  refine integral_congr_ae ?_
  filter_upwards [hint2.prod_right_ae] with lam₁ h1
  rw [integral_prod _ h1]
  refine integral_congr_ae (Eventually.of_forall fun lam₂ => ?_)
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have hexp : Complex.exp (-((T * (shellE lam₁ p.1 + shellE lam₂ p.2) : ℝ) : ℂ)) =
      Complex.exp (-(((T - 2 * c) * (shellE lam₁ p.1 + shellE lam₂ p.2) : ℝ) : ℂ)) *
        Complex.exp (-((2 * c * (shellE lam₁ p.1 + shellE lam₂ p.2) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  change Complex.exp (-((T * (shellE lam₁ p.1 + shellE lam₂ p.2) : ℝ) : ℂ)) * _ * _ =
    Complex.exp (-(((T - 2 * c) * (shellE lam₁ p.1 + shellE lam₂ p.2) : ℝ) : ℂ)) *
      (Complex.exp (-((2 * c * (shellE lam₁ p.1 + shellE lam₂ p.2) : ℝ) : ℂ)) * (_ * _))
  rw [hexp]
  simp only [mul_assoc]
  rfl

/-- Integration against a measure when only one atom contributes. -/
private lemma integral_eq_atom {σ : Measure ℝ} {F : ℝ → ℂ} {a : ℝ}
    (h : ∀ᵐ lam ∂σ, lam ≠ a → F lam = 0) : ∫ lam, F lam ∂σ = (σ.real {a} : ℂ) * F a := by
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := {a})
    (by filter_upwards [h] with lam hlam hne using hlam hne), integral_singleton,
    Complex.real_smul]

/-- A near-threshold energy test sees only the one-particle atom of both spectral measures. -/
private lemma crossed_tested_eq_atom {s s' c : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (hc : s / 2 + 1 < c) (hc' : s' / 2 + 1 < c) {f g : Vec2 × Vec2 → ℂ}
    (hf : Continuous f) (hfs : HasCompactSupport f) (hg : Continuous g)
    (hgs : HasCompactSupport g) {φ : ℝ → ℂ} (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    (hφ_win : ∀ x, φ x ≠ 0 → x < 2 * S.m + SP.ε₁) :
    ∫ q, φ (pairE2 q) * Complex.exp ((2 * c : ℂ) * (pairE2 q : ℂ)) * crossedDensity S s s' c f g q
        ∂pairSpectral SP =
      (S.Z : ℂ) ^ 2 * ∫ p : Vec2 × Vec2, φ (pairE2 (S.m, S.m, p)) *
        crossedWeight S s s' f g (S.m, S.m, p) := by
  have hsf := sigmaFinite_of_poly_growth SP.hσ_poly
  have hint := crossedDensity_integrable SP hs hs' hc hc' hf hfs hg hgs
  have hE := continuous_pairE2
  let ψ : ℝ → ℂ := fun x => φ x * Complex.exp ((2 * c : ℂ) * (x : ℂ))
  have hψ : Continuous ψ := hφ.mul (by fun_prop)
  obtain ⟨M, hM⟩ := (show HasCompactSupport ψ from hφs.mul_right).exists_bound_of_continuous hψ
  have hint2 : Integrable (fun q => ψ (pairE2 q) * crossedDensity S s s' c f g q)
      (pairSpectral SP) :=
    hint.bdd_mul (c := M) (hψ.comp hE).aestronglyMeasurable (Eventually.of_forall fun q => hM _)
  have hcancel : ∀ q, ψ (pairE2 q) * crossedDensity S s s' c f g q =
      φ (pairE2 q) * crossedWeight S s s' f g q := fun q => by
    simp only [ψ, crossedDensity]
    have h1 : Complex.exp ((2 * c : ℂ) * (pairE2 q : ℂ)) *
        Complex.exp (-((2 * c * pairE2 q : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      push_cast
      rw [add_neg_cancel, Complex.exp_zero]
    linear_combination (φ (pairE2 q) * crossedWeight S s s' f g q) * h1
  have hzero : ∀ (lam₁ lam₂ : ℝ) (p : Vec2 × Vec2), 2 * S.m + SP.ε₁ ≤ |lam₁| + |lam₂| →
      φ (pairE2 (lam₁, lam₂, p)) * crossedWeight S s s' f g (lam₁, lam₂, p) = 0 := by
    intro lam₁ lam₂ p hle
    have h0 : φ (pairE2 (lam₁, lam₂, p)) = 0 := by
      by_contra hne
      have h1 := hφ_win _ hne
      have h2 : pairE2 (lam₁, lam₂, p) = shellE lam₁ p.1 + shellE lam₂ p.2 := rfl
      linarith [abs_le_shellE lam₁ p.1, abs_le_shellE lam₂ p.2]
    rw [h0, zero_mul]
  have hZ : SP.σ.real {S.m} = S.Z := by
    rw [Measure.real, SP.hσ_atom, ENNReal.toReal_ofReal S.hZ_pos.le]
  have hm := S.hm_pos
  have hε := SP.hε₁_pos
  change ∫ q, ψ (pairE2 q) * crossedDensity S s s' c f g q ∂pairSpectral SP = _
  unfold pairSpectral at hint2 ⊢
  rw [integral_prod _ hint2]
  have hinner : ∀ᵐ lam₁ ∂SP.σ, ∫ r : ℝ × Vec2 × Vec2, ψ (pairE2 (lam₁, r)) *
        crossedDensity S s s' c f g (lam₁, r) ∂(SP.σ.prod volume) =
      (S.Z : ℂ) * ∫ p : Vec2 × Vec2, φ (pairE2 (lam₁, S.m, p)) *
        crossedWeight S s s' f g (lam₁, S.m, p) := by
    filter_upwards [hint2.prod_right_ae, ae_mass_ge SP] with lam₁ h1 hge
    rw [integral_prod _ h1]
    simp_rw [hcancel]
    rw [integral_eq_atom (a := S.m), hZ]
    filter_upwards [ae_mass_gap SP] with lam₂ hgap hne
    refine (integral_congr_ae (Eventually.of_forall fun p => ?_)).trans (integral_zero _ _)
    refine hzero lam₁ lam₂ p ?_
    linarith [hgap hne, le_abs_self lam₁, le_abs_self lam₂]
  rw [integral_congr_ae hinner, integral_eq_atom (a := S.m), hZ]
  · ring
  · filter_upwards [ae_mass_gap SP] with lam₁ hgap hne
    have h0 : ∫ p : Vec2 × Vec2, φ (pairE2 (lam₁, S.m, p)) *
        crossedWeight S s s' f g (lam₁, S.m, p) = 0 := by
      refine (integral_congr_ae (Eventually.of_forall fun p => ?_)).trans (integral_zero _ _)
      refine hzero lam₁ S.m p ?_
      linarith [hgap hne, le_abs_self lam₁, le_abs_self S.m]
    rw [h0, mul_zero]

end CrossedIntegral

/-- Free phase modulation of a real `(P, k)` profile. -/
private noncomputable def phasedProfile (m τ : ℝ) (f : Vec2 × Vec2 → ℝ) (q : Vec2 × Vec2) : ℂ :=
  Complex.exp (-(Complex.I * ((τ * (omega m (add2 (smul2 (1 / 2) q.1) q.2) +
    omega m (sub2 (smul2 (1 / 2) q.1) q.2)) : ℝ) : ℂ))) * (f q : ℂ)

/-- Energy test function of the finite-time jump. -/
private noncomputable def jumpEnergyTest (η : ℝ → ℝ) (c τ : ℝ) (x : ℝ) : ℂ :=
  ((η x ^ 2 * Real.exp (-2 * c * x) : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((2 * τ * x : ℝ) : ℂ)))

private lemma omega_pkMap (m : ℝ) (p : Vec2 × Vec2) :
    omega m (add2 (smul2 (1 / 2) (pkMap p).1) (pkMap p).2) = omega m p.1 ∧
    omega m (sub2 (smul2 (1 / 2) (pkMap p).1) (pkMap p).2) = omega m p.2 := by
  have h := pkHomeo.left_inv p
  exact ⟨congrArg (omega m) (congrArg Prod.fst h), congrArg (omega m) (congrArg Prod.snd h)⟩

private lemma phasedProfile_pkMap (m τ : ℝ) (f : Vec2 × Vec2 → ℝ) (p : Vec2 × Vec2) :
    phasedProfile m τ f (pkMap p) =
      Complex.exp (-(Complex.I * ((τ * (omega m p.1 + omega m p.2) : ℝ) : ℂ))) *
        (f (pkMap p) : ℂ) := by
  unfold phasedProfile
  rw [(omega_pkMap m p).1, (omega_pkMap m p).2]

private lemma pkMap_swap (p : Vec2 × Vec2) : pkMap (p.2, p.1) = ((pkMap p).1, neg2 (pkMap p).2) := by
  ext <;> simp only [pkMap, add2, sub2, smul2, neg2] <;> ring

private lemma continuous_omega (m : ℝ) : Continuous (omega m) := by
  unfold omega normSq2 dot2
  fun_prop

/-- On the one-particle shell the tested crossed contraction is the free pairing of the
weighted asymptotic profiles. -/
private lemma crossed_onshell_eq_freePair (S : FourCurrentSystem) (s s' c τ : ℝ) {η : ℝ → ℝ}
    (hη : Continuous η) {f g : Vec2 × Vec2 → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hgs : HasCompactSupport g) :
    (S.Z : ℂ) ^ 2 * ∫ p : Vec2 × Vec2, jumpEnergyTest η c τ (pairE2 (S.m, S.m, p)) *
        crossedWeight S s s' (phasedProfile S.m (-τ) f) (phasedProfile S.m τ g) (S.m, S.m, p) =
      freePair S.m S.Z
        (weightedAsymptoticProfile S.m s' c (fun x => (η x : ℂ)) (fun q => (g q : ℂ)))
        (weightedAsymptoticProfile S.m s c (fun x => (η x : ℂ)) (fun q => (f q : ℂ))) := by
  set g₀ := weightedAsymptoticProfile S.m s' c (fun x => (η x : ℂ)) (fun q => (g q : ℂ)) with hg₀
  set f₀ := weightedAsymptoticProfile S.m s c (fun x => (η x : ℂ)) (fun q => (f q : ℂ)) with hf₀
  have hωc := continuous_omega S.m
  have hωpos : ∀ p, 0 < omega S.m p := fun p => by
    refine Real.sqrt_pos.mpr ?_
    have : 0 ≤ normSq2 p := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have := S.hm_pos
    positivity
  let W : Vec2 × Vec2 → ℂ := fun p =>
    (((S.Z ^ 2 / ((2 * Real.pi) ^ 4 * 4 * omega S.m p.1 * omega S.m p.2) : ℝ) : ℂ))
  have hW : Continuous W := by
    refine Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun p => ?_)
    have h1 := hωpos p.1
    have h2 := hωpos p.2
    positivity
  have hcont₀ : ∀ (a : ℝ) {F : Vec2 × Vec2 → ℝ}, Continuous F → Continuous
      (weightedAsymptoticProfile S.m a c (fun x => (η x : ℂ)) (fun q => (F q : ℂ))) := by
    intro a F hF
    have h1 : Continuous fun p : Vec2 × Vec2 => (F (pkMap p) : ℂ) :=
      Complex.continuous_ofReal.comp (hF.comp continuous_pkMap)
    change Continuous fun p : Vec2 × Vec2 => (η (omega S.m p.1 + omega S.m p.2) : ℂ) *
      Complex.exp (-(((c * (omega S.m p.1 + omega S.m p.2) +
        (omega S.m p.1 - omega S.m p.2) / 2 * a : ℝ) : ℂ))) * (F (pkMap p) : ℂ)
    exact (by fun_prop : Continuous fun p : Vec2 × Vec2 =>
      (η (omega S.m p.1 + omega S.m p.2) : ℂ) *
        Complex.exp (-(((c * (omega S.m p.1 + omega S.m p.2) +
          (omega S.m p.1 - omega S.m p.2) / 2 * a : ℝ) : ℂ)))).mul h1
  have hg₀c : Continuous g₀ := hcont₀ s' hg
  have hf₀c : Continuous f₀ := hcont₀ s hf
  have hg₀s : HasCompactSupport g₀ := by
    have h1 : HasCompactSupport fun p : Vec2 × Vec2 => (g (pkMap p) : ℂ) :=
      (hgs.comp_homeomorph pkHomeo).comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
    exact h1.mul_left
  have hconj : Continuous fun p => starRingEnd ℂ (g₀ p) := Complex.continuous_conj.comp hg₀c
  have hconjs : HasCompactSupport fun p => starRingEnd ℂ (g₀ p) :=
    hg₀s.comp_left (g := starRingEnd ℂ) (map_zero _)
  let A : Vec2 × Vec2 → ℂ := fun p => starRingEnd ℂ (g₀ p) * f₀ p * W p
  let B : Vec2 × Vec2 → ℂ := fun p => starRingEnd ℂ (g₀ p) * f₀ (p.2, p.1) * W p
  have hA : Integrable A := by
    refine Continuous.integrable_of_hasCompactSupport ((hconj.mul hf₀c).mul hW) ?_
    exact (hconjs.mul_right (f' := f₀)).mul_right
  have hB : Integrable B := by
    refine Continuous.integrable_of_hasCompactSupport
      ((hconj.mul (hf₀c.comp continuous_swap)).mul hW) ?_
    exact (hconjs.mul_right (f' := fun p : Vec2 × Vec2 => f₀ (p.2, p.1))).mul_right
  have hBswap : ∫ p : Vec2 × Vec2, B (p.2, p.1) = ∫ p, B p := by
    rw [Measure.volume_eq_prod]
    exact integral_prod_swap (μ := (volume : Measure Vec2)) (ν := volume) B
  have hBs : Integrable fun p : Vec2 × Vec2 => B (p.2, p.1) := by
    have h := hB
    rw [Measure.volume_eq_prod] at h ⊢
    exact h.swap
  have hfree : freePair S.m S.Z g₀ f₀ = (∫ p, A p) + ∫ p : Vec2 × Vec2, B (p.2, p.1) := by
    rw [hBswap, ← integral_add hA hB]
    unfold freePair
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [A, B, W]
    ring
  rw [hfree, ← integral_add hA hBs, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have hE1 : shellE S.m p.1 = omega S.m p.1 := rfl
  have hE2 : shellE S.m p.2 = omega S.m p.2 := rfl
  have hE : pairE2 (S.m, S.m, p) = omega S.m p.1 + omega S.m p.2 := rfl
  have hf1 := phasedProfile_pkMap S.m (-τ) f p
  have hg1 := phasedProfile_pkMap S.m τ g p
  have hg2 := phasedProfile_pkMap S.m τ g (p.2, p.1)
  rw [pkMap_swap] at hg2
  have hg₀1 : g₀ p = (η (omega S.m p.1 + omega S.m p.2) : ℂ) *
      Complex.exp (-(((c * (omega S.m p.1 + omega S.m p.2) +
        (omega S.m p.1 - omega S.m p.2) / 2 * s' : ℝ) : ℂ))) * (g (pkMap p) : ℂ) := rfl
  have hf₀1 : f₀ p = (η (omega S.m p.1 + omega S.m p.2) : ℂ) *
      Complex.exp (-(((c * (omega S.m p.1 + omega S.m p.2) +
        (omega S.m p.1 - omega S.m p.2) / 2 * s : ℝ) : ℂ))) * (f (pkMap p) : ℂ) := rfl
  have hg₀2 : g₀ (p.2, p.1) = (η (omega S.m p.2 + omega S.m p.1) : ℂ) *
      Complex.exp (-(((c * (omega S.m p.2 + omega S.m p.1) +
        (omega S.m p.2 - omega S.m p.1) / 2 * s' : ℝ) : ℂ))) * (g (pkMap (p.2, p.1)) : ℂ) := rfl
  rw [pkMap_swap, add_comm (omega S.m p.2)] at hg₀2
  simp only [A, B, W]
  rw [hE, hg₀1, hf₀1, hg₀2]
  simp only [crossedWeight, psiKernelHat_onshell, hE1, hE2, map_one, mul_one]
  rw [hf1, hg1, hg2, add_comm (omega S.m p.2) (omega S.m p.1)]
  unfold jumpEnergyTest
  set ω₁ := omega S.m p.1 with hω₁
  set ω₂ := omega S.m p.2 with hω₂
  have hω₁0 : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hωpos p.1).ne'
  have hω₂0 : (ω₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hωpos p.2).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hphase : ∀ a : ℝ, starRingEnd ℂ (Complex.exp (-(Complex.I * (a : ℂ)))) =
      Complex.exp (Complex.I * (a : ℂ)) := fun a => by
    rw [← Complex.exp_conj]
    simp
  have hreal : ∀ a : ℝ, starRingEnd ℂ (Complex.exp (-(a : ℂ))) = Complex.exp (-(a : ℂ)) :=
    fun a => by
      rw [← Complex.exp_conj]
      simp
  simp only [map_mul, hphase, hreal, Complex.conj_ofReal]
  have e1 : Complex.exp (-(Complex.I * ((2 * τ * (ω₁ + ω₂) : ℝ) : ℂ))) *
      (Complex.exp (Complex.I * ((τ * (ω₁ + ω₂) : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((-τ * (ω₁ + ω₂) : ℝ) : ℂ)))) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    rw [show -(Complex.I * ((2 * τ * (ω₁ + ω₂) : ℝ) : ℂ)) +
      (Complex.I * ((τ * (ω₁ + ω₂) : ℝ) : ℂ) + -(Complex.I * ((-τ * (ω₁ + ω₂) : ℝ) : ℂ))) = 0 by
      push_cast; ring, Complex.exp_zero]
  have e2 : ((Real.exp (-2 * c * (ω₁ + ω₂)) : ℝ) : ℂ) *
      Complex.exp (-(((s + s') / 2 * (ω₁ - ω₂) : ℝ) : ℂ)) =
      Complex.exp (-((c * (ω₁ + ω₂) + (ω₁ - ω₂) / 2 * s' : ℝ) : ℂ)) *
        Complex.exp (-((c * (ω₁ + ω₂) + (ω₁ - ω₂) / 2 * s : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e3 : ((Real.exp (-2 * c * (ω₁ + ω₂)) : ℝ) : ℂ) *
      Complex.exp (-(((s - s') / 2 * (ω₁ - ω₂) : ℝ) : ℂ)) =
      Complex.exp (-((c * (ω₁ + ω₂) + (ω₂ - ω₁) / 2 * s' : ℝ) : ℂ)) *
        Complex.exp (-((c * (ω₁ + ω₂) + (ω₁ - ω₂) / 2 * s : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hw : (((S.Z ^ 2 / ((2 * Real.pi) ^ 4 * 4 * ω₁ * ω₂) : ℝ) : ℂ)) =
      (S.Z : ℂ) ^ 2 * (1 / (((2 * Real.pi) ^ 4 * 4 * ω₁ * ω₂ : ℝ) : ℂ)) := by
    push_cast
    ring
  have hw' : (((S.Z ^ 2 / ((2 * Real.pi) ^ 4 * 4 * ω₂ * ω₁) : ℝ) : ℂ)) =
      (S.Z : ℂ) ^ 2 * (1 / (((2 * Real.pi) ^ 4 * 4 * ω₁ * ω₂ : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hw, hw', Complex.ofReal_mul (η (ω₁ + ω₂) ^ 2), Complex.ofReal_pow]
  set w0 : ℂ := 1 / (((2 * Real.pi) ^ 4 * 4 * ω₁ * ω₂ : ℝ) : ℂ)
  set x0 := Complex.exp (-(Complex.I * ((2 * τ * (ω₁ + ω₂) : ℝ) : ℂ)))
  set x1 := Complex.exp (Complex.I * ((τ * (ω₁ + ω₂) : ℝ) : ℂ))
  set x2 := Complex.exp (-(Complex.I * ((-τ * (ω₁ + ω₂) : ℝ) : ℂ)))
  linear_combination
    ((S.Z : ℂ) ^ 2 * w0 * (η (ω₁ + ω₂) : ℂ) ^ 2 * (f (pkMap p) : ℂ) *
      ((g (pkMap p) : ℂ) * ((Real.exp (-2 * c * (ω₁ + ω₂)) : ℝ) : ℂ) *
          Complex.exp (-(((s + s') / 2 * (ω₁ - ω₂) : ℝ) : ℂ)) +
        (g ((pkMap p).1, neg2 (pkMap p).2) : ℂ) * ((Real.exp (-2 * c * (ω₁ + ω₂)) : ℝ) : ℂ) *
          Complex.exp (-(((s - s') / 2 * (ω₁ - ω₂) : ℝ) : ℂ)))) * e1 +
    ((S.Z : ℂ) ^ 2 * w0 * (η (ω₁ + ω₂) : ℂ) ^ 2 * (f (pkMap p) : ℂ) * (g (pkMap p) : ℂ)) * e2 +
    ((S.Z : ℂ) ^ 2 * w0 * (η (ω₁ + ω₂) : ℂ) ^ 2 * (f (pkMap p) : ℂ) *
      (g ((pkMap p).1, neg2 (pkMap p).2) : ℂ)) * e3

/-! #### Reduction of the subthreshold amplitude to a Laplace integral over time slices -/

/-- Fubini for an amplitude dominated by a product of an integrable profile and an integrable
time-dependent majorant. -/
private lemma laplace_slice_fubini {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {α : Measure A} {β : Measure B} [SFinite α] [SFinite β] {Θ : A → ℝ → B → ℂ}
    (hΘ : AEStronglyMeasurable (fun t : A × (ℝ × B) => Θ t.1 t.2.1 t.2.2) (α.prod (volume.prod β)))
    (hΘT : ∀ T, AEStronglyMeasurable (fun t : A × B => Θ t.1 T t.2) (α.prod β))
    {φ : A → ℝ} (hφ : Integrable φ α) {n : ℝ → B → ℝ}
    (hn : Integrable (fun t : ℝ × B => n t.1 t.2) (volume.prod β))
    (hbd : ∀ a T b, ‖Θ a T b‖ ≤ φ a * n T b) :
    Integrable (fun T => ∫ a, ∫ b, Θ a T b ∂β ∂α) ∧
    ∫ a, ∫ t : ℝ × B, Θ a t.1 t.2 ∂(volume.prod β) ∂α = ∫ T, ∫ a, ∫ b, Θ a T b ∂β ∂α := by
  have hint : Integrable (fun t : A × (ℝ × B) => Θ t.1 t.2.1 t.2.2) (α.prod (volume.prod β)) :=
    (hφ.mul_prod hn).mono' hΘ (Eventually.of_forall fun t => hbd _ _ _)
  have hslice : ∀ᵐ T : ℝ, ∫ b, ∫ a, Θ a T b ∂α ∂β = ∫ a, ∫ b, Θ a T b ∂β ∂α := by
    filter_upwards [hn.prod_right_ae] with T hT
    have h1 : Integrable (Function.uncurry fun (a : A) (b : B) => Θ a T b) (α.prod β) :=
      (hφ.mul_prod hT).mono' (hΘT T) (Eventually.of_forall fun t => hbd _ _ _)
    exact (integral_integral_swap h1).symm
  have hright : Integrable (fun t : ℝ × B => ∫ a, Θ a t.1 t.2 ∂α) (volume.prod β) :=
    hint.integral_prod_right
  refine ⟨hright.integral_prod_left.congr hslice, ?_⟩
  have hswap : ∫ a, ∫ t : ℝ × B, Θ a t.1 t.2 ∂(volume.prod β) ∂α =
      ∫ t : ℝ × B, ∫ a, Θ a t.1 t.2 ∂α ∂(volume.prod β) :=
    integral_integral_swap (f := fun a (t : ℝ × B) => Θ a t.1 t.2) hint
  rw [hswap, integral_prod _ hright]
  exact integral_congr_ae hslice

section Slices

variable (S : FourCurrentSystem) (s s' : ℝ)

/-- Spatial absolute mass of the connected density at fixed relative positions. -/
private noncomputable def sliceMass (T : ℝ) (Y : Vec2 × Vec2) : ℝ :=
  ∫ X : Vec2, ‖UpsiDensOf S (pairCoordsDiffFun ((T, s, s'), (X, Y.1, Y.2)))‖

private lemma sliceMass_weighted_integrable (E : FourCurrentLatticeLimit S) {z : ℝ} (hz : |z| < 2 * S.m) :
    Integrable fun t : ℝ × (Vec2 × Vec2) => Real.exp (z * t.1) * sliceMass S s s' t.1 t.2 := by
  have h := upsi_weighted_integrable S E s s' z hz
  have hmp : MeasurePreserving
      (fun t : (ℝ × (Vec2 × Vec2)) × Vec2 => (t.1.1, (t.2, t.1.2))) volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × (Vec2 × Vec2)) × Vec2 ≃ᵐ _)
        volume volume := volume_preserving_prodAssoc
    have h2 : MeasurePreserving (Prod.swap : (Vec2 × Vec2) × Vec2 → Vec2 × (Vec2 × Vec2))
        volume volume := Measure.measurePreserving_swap
    exact ((MeasurePreserving.id (volume : Measure ℝ)).prod h2).comp h1
  have h3 := (hmp.integrable_comp_of_integrable h).norm
  rw [Measure.volume_eq_prod] at h3
  refine h3.integral_prod_left.congr (Eventually.of_forall fun t => ?_)
  simp only [sliceMass, Function.comp_apply, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact integral_const_mul _ _

private lemma norm_fixedDiskCT_le (T : ℝ) (P : Vec2) (Y : Vec2 × Vec2) :
    ‖fixedDiskCT (UpsiDensOf S) T P s Y.1 s' Y.2‖ ≤ sliceMass S s s' T Y := by
  unfold fixedDiskCT sliceMass
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only
  rw [norm_mul, Complex.norm_real,
    show -Complex.I * ((dot2 P X : ℝ) : ℂ) = ((-dot2 P X : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma measurable_fixedDiskCT_upsi :
    Measurable fun t : ℝ × Vec2 × (Vec2 × Vec2) =>
      fixedDiskCT (UpsiDensOf S) t.1 t.2.1 s t.2.2.1 s' t.2.2.2 := by
  have h1 : Measurable fun w : (ℝ × Vec2 × (Vec2 × Vec2)) × Vec2 =>
      UpsiDensOf S (pairCoordsDiffFun ((w.1.1, s, s'), (w.2, w.1.2.2.1, w.1.2.2.2))) :=
    (measurable_upsiDens S).comp (continuous_pairCoordsDiff.comp
      (by fun_prop : Continuous fun w : (ℝ × Vec2 × (Vec2 × Vec2)) × Vec2 =>
        ((w.1.1, s, s'), (w.2, w.1.2.2.1, w.1.2.2.2)))).measurable
  have h2 : Measurable fun w : (ℝ × Vec2 × (Vec2 × Vec2)) × Vec2 =>
      Complex.exp (-Complex.I * ((dot2 w.1.2.1 w.2 : ℝ) : ℂ)) := by
    unfold dot2
    fun_prop
  exact (h2.mul (Complex.continuous_ofReal.measurable.comp h1)).stronglyMeasurable
    |>.integral_prod_right'.measurable

/-- Momentum-smeared spatial Fourier transform of the connected density at time `T`. -/
private noncomputable def timeSlice (f g : Vec2 × Vec2 → ℂ) (T : ℝ) : ℂ :=
  ∫ P : Vec2, ∫ k : Vec2, ∫ k' : Vec2, f (P, k) * starRingEnd ℂ (g (P, k')) *
    (∫ y : Vec2, ∫ y' : Vec2, Complex.exp (Complex.I * ((dot2 k y - dot2 k' y' : ℝ) : ℂ)) *
      fixedDiskCT (UpsiDensOf S) T P s y s' y')

/-- Joint profile on `(P, (k, k'))`. -/
private noncomputable def jointProfile (f g : Vec2 × Vec2 → ℂ) (a : Vec2 × (Vec2 × Vec2)) : ℂ :=
  f (a.1, a.2.1) * starRingEnd ℂ (g (a.1, a.2.2))

private lemma jointProfile_props {f g : Vec2 × Vec2 → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hg : Continuous g) (hgs : HasCompactSupport g) :
    Continuous (jointProfile f g) ∧ HasCompactSupport (jointProfile f g) := by
  have hc : Continuous (jointProfile f g) := by
    unfold jointProfile
    have h1 : Continuous fun a : Vec2 × (Vec2 × Vec2) => f (a.1, a.2.1) := hf.comp (by fun_prop)
    have h2 : Continuous fun a : Vec2 × (Vec2 × Vec2) => g (a.1, a.2.2) := hg.comp (by fun_prop)
    exact h1.mul (Complex.continuous_conj.comp h2)
  refine ⟨hc, ?_⟩
  have hK : IsCompact ((Prod.fst '' tsupport f) ×ˢ
      ((Prod.snd '' tsupport f) ×ˢ (Prod.snd '' tsupport g))) :=
    (hfs.isCompact.image continuous_fst).prod
      ((hfs.isCompact.image continuous_snd).prod (hgs.isCompact.image continuous_snd))
  refine HasCompactSupport.intro hK fun a ha => ?_
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
  have h2' : g (a.1, a.2.2) ≠ 0 := fun h0 => h2 (by rw [h0, map_zero])
  exact ha ⟨⟨_, subset_tsupport _ h1, rfl⟩, ⟨_, subset_tsupport _ h1, rfl⟩,
    ⟨_, subset_tsupport _ h2', rfl⟩⟩

/-- Integrand of the amplitude in all momenta, relative positions and time. -/
private noncomputable def sliceIntegrand (f g : Vec2 × Vec2 → ℂ) (z : ℝ) (a : Vec2 × (Vec2 × Vec2)) (T : ℝ)
    (Y : Vec2 × Vec2) : ℂ :=
  jointProfile f g a * (Complex.exp ((z : ℂ) * (T : ℂ) +
    Complex.I * ((dot2 a.2.1 Y.1 - dot2 a.2.2 Y.2 : ℝ) : ℂ)) *
      fixedDiskCT (UpsiDensOf S) T a.1 s Y.1 s' Y.2)

private lemma measurable_sliceIntegrand {f g : Vec2 × Vec2 → ℂ} (hF : Continuous (jointProfile f g)) (z : ℝ) :
    Measurable fun t : (Vec2 × (Vec2 × Vec2)) × (ℝ × (Vec2 × Vec2)) =>
      sliceIntegrand S s s' f g z t.1 t.2.1 t.2.2 := by
  have h1 : Measurable fun t : (Vec2 × (Vec2 × Vec2)) × (ℝ × (Vec2 × Vec2)) =>
      jointProfile f g t.1 := hF.measurable.comp measurable_fst
  have h2 : Continuous fun t : (Vec2 × (Vec2 × Vec2)) × (ℝ × (Vec2 × Vec2)) =>
      Complex.exp ((z : ℂ) * (t.2.1 : ℂ) +
        Complex.I * ((dot2 t.1.2.1 t.2.2.1 - dot2 t.1.2.2 t.2.2.2 : ℝ) : ℂ)) := by
    unfold dot2
    fun_prop
  have h3 : Measurable fun t : (Vec2 × (Vec2 × Vec2)) × (ℝ × (Vec2 × Vec2)) =>
      (t.2.1, t.1.1, t.2.2) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have h4 := (measurable_fixedDiskCT_upsi S s s').comp h3
  simp only [Function.comp_def] at h4
  exact h1.mul (h2.measurable.mul h4)

private lemma norm_sliceIntegrand_le (f g : Vec2 × Vec2 → ℂ) (z : ℝ) (a : Vec2 × (Vec2 × Vec2)) (T : ℝ)
    (Y : Vec2 × Vec2) :
    ‖sliceIntegrand S s s' f g z a T Y‖ ≤
      ‖jointProfile f g a‖ * (Real.exp (z * T) * sliceMass S s s' T Y) := by
  unfold sliceIntegrand
  rw [norm_mul, norm_mul, Complex.norm_exp]
  have hre : ((z : ℂ) * (T : ℂ) +
      Complex.I * ((dot2 a.2.1 Y.1 - dot2 a.2.2 Y.2 : ℝ) : ℂ)).re = z * T := by simp
  rw [hre]
  have := norm_fixedDiskCT_le S s s' T a.1 Y
  gcongr

/-- For almost every time the slice integral reproduces the iterated momentum integrals. -/
private lemma ae_sliceIntegral_eq (E : FourCurrentLatticeLimit S) {f g : Vec2 × Vec2 → ℂ}
    (hf : Continuous f) (hfs : HasCompactSupport f) (hg : Continuous g) (hgs : HasCompactSupport g)
    {z : ℝ} (hz : |z| < 2 * S.m) :
    ∀ᵐ T : ℝ, ∫ a, ∫ Y, sliceIntegrand S s s' f g z a T Y =
      Complex.exp ((z : ℂ) * (T : ℂ)) * timeSlice S s s' f g T := by
  obtain ⟨hFc, hFs⟩ := jointProfile_props hf hfs hg hgs
  have hn := sliceMass_weighted_integrable S s s' E hz
  rw [Measure.volume_eq_prod] at hn
  filter_upwards [hn.prod_right_ae] with T hT
  have hmass : Integrable (sliceMass S s s' T) := by
    refine (hT.const_mul (Real.exp (z * T))⁻¹).congr (Eventually.of_forall fun Y => ?_)
    simp only
    rw [inv_mul_cancel_left₀ (Real.exp_pos _).ne']
  let e : Vec2 × (Vec2 × Vec2) → Vec2 × Vec2 → ℂ := fun a Y =>
    Complex.exp (Complex.I * ((dot2 a.2.1 Y.1 - dot2 a.2.2 Y.2 : ℝ) : ℂ)) *
      fixedDiskCT (UpsiDensOf S) T a.1 s Y.1 s' Y.2
  have he_meas : Measurable (Function.uncurry e) := by
    have h2 : Continuous fun t : (Vec2 × (Vec2 × Vec2)) × (Vec2 × Vec2) =>
        Complex.exp (Complex.I * ((dot2 t.1.2.1 t.2.1 - dot2 t.1.2.2 t.2.2 : ℝ) : ℂ)) := by
      unfold dot2
      fun_prop
    have h3 : Measurable fun t : (Vec2 × (Vec2 × Vec2)) × (Vec2 × Vec2) => (T, t.1.1, t.2) :=
      measurable_const.prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h4 := (measurable_fixedDiskCT_upsi S s s').comp h3
    simp only [Function.comp_def] at h4
    exact h2.measurable.mul h4
  have he_bd : ∀ a Y, ‖e a Y‖ ≤ sliceMass S s s' T Y := fun a Y => by
    simp only [e]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_fixedDiskCT_le S s s' T a.1 Y
  have he_int : ∀ a, Integrable (e a) := fun a =>
    hmass.mono' (he_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (he_bd a))
  have hiter : ∀ a, ∫ Y, e a Y = ∫ y : Vec2, ∫ y' : Vec2, e a (y, y') := fun a => by
    have h := he_int a
    rw [Measure.volume_eq_prod] at h ⊢
    exact integral_prod _ h
  let H : Vec2 × (Vec2 × Vec2) → ℂ := fun a => jointProfile f g a * ∫ Y, e a Y
  have hH_int : Integrable H := by
    refine ((hFc.integrable_of_hasCompactSupport hFs).norm.mul_const
      (∫ Y, sliceMass S s s' T Y)).mono' ?_ (Eventually.of_forall fun a => ?_)
    · exact (hFc.measurable.mul
        he_meas.stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable
    · simp only [H]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_integral_le_of_norm_le hmass (Eventually.of_forall (he_bd a))) (norm_nonneg _)
  have hleft : ∀ a, ∫ Y, sliceIntegrand S s s' f g z a T Y =
      Complex.exp ((z : ℂ) * (T : ℂ)) * H a := fun a => by
    simp only [H]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    simp only [sliceIntegrand, e, Complex.exp_add]
    ring
  simp_rw [hleft]
  rw [integral_const_mul]
  congr 1
  rw [Measure.volume_eq_prod] at hH_int ⊢
  rw [integral_prod _ hH_int]
  unfold timeSlice
  refine integral_congr_ae ?_
  filter_upwards [hH_int.prod_right_ae] with P hP
  rw [Measure.volume_eq_prod] at hP ⊢
  rw [integral_prod _ hP]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  refine integral_congr_ae (Eventually.of_forall fun k' => ?_)
  simp only [H]
  rw [hiter]
  rfl

/-- The momentum-smeared Laplace transform equals the Laplace transform of its time slices. -/
private lemma slice_laplace_representation (E : FourCurrentLatticeLimit S) {f g : Vec2 × Vec2 → ℂ}
    (hf : Continuous f) (hfs : HasCompactSupport f) (hg : Continuous g) (hgs : HasCompactSupport g)
    {z : ℝ} (hz : |z| < 2 * S.m) :
    Integrable (fun T : ℝ => Complex.exp ((z : ℂ) * (T : ℂ)) * timeSlice S s s' f g T) ∧
    ∫ q : Vec2 × Vec2, ∫ P : Vec2, f (P, q.1) * starRingEnd ℂ (g (P, q.2)) *
        (∫ p : ℝ × Vec2 × Vec2, Complex.exp ((z : ℂ) * (p.1 : ℂ) +
          Complex.I * ((dot2 q.1 p.2.1 - dot2 q.2 p.2.2 : ℝ) : ℂ)) *
            fixedDiskCT (UpsiDensOf S) p.1 P s p.2.1 s' p.2.2) =
      ∫ T : ℝ, Complex.exp ((z : ℂ) * (T : ℂ)) * timeSlice S s s' f g T := by
  obtain ⟨hFc, hFs⟩ := jointProfile_props hf hfs hg hgs
  have hn := sliceMass_weighted_integrable S s s' E hz
  have hφ : Integrable fun a => ‖jointProfile f g a‖ :=
    (hFc.integrable_of_hasCompactSupport hFs).norm
  have hmeas := measurable_sliceIntegrand S s s' hFc z
  have hmeasT : ∀ T : ℝ, Measurable fun t : (Vec2 × (Vec2 × Vec2)) × (Vec2 × Vec2) =>
      sliceIntegrand S s s' f g z t.1 T t.2 := fun T =>
    hmeas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  rw [Measure.volume_eq_prod] at hn
  obtain ⟨h1, h2⟩ := laplace_slice_fubini (α := volume) (β := volume)
    (Θ := sliceIntegrand S s s' f g z) hmeas.aestronglyMeasurable
    (fun T => (hmeasT T).aestronglyMeasurable) hφ hn (norm_sliceIntegrand_le S s s' f g z)
  have hae := ae_sliceIntegral_eq S s s' E hf hfs hg hgs hz
  refine ⟨h1.congr hae, ?_⟩
  rw [← integral_congr_ae hae, ← h2]
  have hjoint : Integrable (fun t : (Vec2 × (Vec2 × Vec2)) × (ℝ × (Vec2 × Vec2)) =>
      sliceIntegrand S s s' f g z t.1 t.2.1 t.2.2) (volume.prod (volume.prod volume)) :=
    (hφ.mul_prod hn).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun t => norm_sliceIntegrand_le S s s' f g z _ _ _)
  have hA := hjoint.integral_prod_left
  have hsymm : ∫ a : Vec2 × (Vec2 × Vec2), ∫ t : ℝ × (Vec2 × Vec2),
      sliceIntegrand S s s' f g z a t.1 t.2 ∂(volume.prod volume) =
      ∫ q : Vec2 × Vec2, ∫ P : Vec2, ∫ t : ℝ × (Vec2 × Vec2),
        sliceIntegrand S s s' f g z (P, q) t.1 t.2 ∂(volume.prod volume) := by
    rw [Measure.volume_eq_prod Vec2 (Vec2 × Vec2)] at hA ⊢
    exact integral_prod_symm _ hA
  rw [hsymm]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  simp only [sliceIntegrand]
  rw [integral_const_mul]
  rfl

end Slices

/-! #### Low times, and the Hilbert-space matrix element at high times -/

/-- The Laplace integral over `T ≤ 2c` extends holomorphically past threshold. -/
private lemma low_time_holo {a c : ℝ} (hc : 0 ≤ c) {G : ℝ → ℂ}
    (hG : Integrable fun T : ℝ => Complex.exp ((a : ℂ) * (T : ℂ)) * G T) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ T in Set.Iic (2 * c), Complex.exp (z * (T : ℂ)) * G T)
      {z : ℂ | a < z.re} := by
  have hopen : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsplit : ∀ (z : ℂ) (T : ℝ), Complex.exp (z * (T : ℂ)) * G T =
      Complex.exp ((z - a) * (T : ℂ)) * (Complex.exp ((a : ℂ) * (T : ℂ)) * G T) := fun z T => by
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hfun : (fun z : ℂ => ∫ T in Set.Iic (2 * c), Complex.exp (z * (T : ℂ)) * G T) =
      fun z : ℂ => ∫ T in Set.Iic (2 * c), Complex.exp ((z - a) * (T : ℂ)) *
        (Complex.exp ((a : ℂ) * (T : ℂ)) * G T) :=
    funext fun z => integral_congr_ae (Eventually.of_forall (hsplit z))
  rw [hfun]
  refine differentiableOn_integral_of_local_bound hopen _ (fun z _ => ?_)
    (Eventually.of_forall fun T => ?_) fun z₀ hz₀ => ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hG.integrableOn.aestronglyMeasurable
  · exact (by fun_prop : Differentiable ℂ fun z : ℂ => Complex.exp ((z - a) * (T : ℂ)) *
      (Complex.exp ((a : ℂ) * (T : ℂ)) * G T)).differentiableOn
  · refine ⟨1, one_pos, fun T => Real.exp ((z₀.re + 1 - a) * (2 * c)) *
      ‖Complex.exp ((a : ℂ) * (T : ℂ)) * G T‖, hG.integrableOn.norm.const_mul _, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Iic] with T hT z hz hzU
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : ((z - a) * (T : ℂ)).re = (z.re - a) * T := by simp
    rw [hre]
    have h1 : 0 ≤ z.re - a := (sub_pos.mpr hzU).le
    have h2 : z.re - a ≤ z₀.re + 1 - a := by
      have h3 := Complex.abs_re_le_norm (z - z₀)
      rw [Metric.mem_ball, dist_eq_norm] at hz
      rw [Complex.sub_re] at h3
      linarith [(abs_le.mp h3).2]
    calc (z.re - a) * T ≤ (z.re - a) * (2 * c) := mul_le_mul_of_nonneg_left hT h1
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by linarith)

private lemma phasedProfile_smooth {m : ℝ} (hm : 0 < m) (τ : ℝ) {f : Vec2 × Vec2 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f) :
    IsSmoothCompactProfile (phasedProfile m τ f) := by
  have hω : ContDiff ℝ ∞ (omega m) := by
    unfold omega normSq2 dot2
    refine ContDiff.sqrt (by fun_prop) fun p => ?_
    have := mul_self_nonneg p.1
    have := mul_self_nonneg p.2
    positivity
  have h1 : ContDiff ℝ ∞ fun q : Vec2 × Vec2 => omega m (add2 (smul2 (1 / 2) q.1) q.2) :=
    hω.comp (by unfold add2 smul2; fun_prop)
  have h2 : ContDiff ℝ ∞ fun q : Vec2 × Vec2 => omega m (sub2 (smul2 (1 / 2) q.1) q.2) :=
    hω.comp (by unfold sub2 smul2; fun_prop)
  have h3 : ContDiff ℝ ∞ fun q : Vec2 × Vec2 => ((τ * (omega m (add2 (smul2 (1 / 2) q.1) q.2) +
      omega m (sub2 (smul2 (1 / 2) q.1) q.2)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (h1.add h2))
  have h4 : ContDiff ℝ ∞ fun q : Vec2 × Vec2 => (f q : ℂ) := Complex.ofRealCLM.contDiff.comp hf
  refine ⟨((contDiff_const.mul h3).neg.cexp).mul h4, ?_⟩
  exact (hfs.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero).mul_left

section HilbertSide

variable {S : FourCurrentSystem} {SL : SourceSlabLimit S.source} (SP : SpinPairFieldLimit S SL)

/-- The ordered pair vector comes from an ordered Schwartz test function. -/
private lemma orderedPairY_witness {s c : ℝ} (hs : 2 < s) (hc : s / 2 + 1 < c) {f : Vec2 × Vec2 → ℂ}
    (hf : IsSmoothCompactProfile f) :
    ∃ h : SchwartzMap (Vec3 × Vec3) ℂ, (∀ x₁ x₂, h (x₁, x₂) = orderedPairTestFun S s c f x₁ x₂) ∧
      IsOrderedEuclSupp h ∧
      orderedPairY SP s c f = SP.pairE h - inner ℂ SP.vac (SP.pairE h) • SP.vac := by
  have hex := sec6_orderedPairTest_schwartz_and_ordered S s c hs hc f hf
  exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, dite_eq_left hex⟩

/-- The vacuum-subtracted pair vector has energies at least `2m`. -/
private lemma orderedPairY_energy_ge {s c : ℝ} (hs : 2 < s) (hc : s / 2 + 1 < c) {f : Vec2 × Vec2 → ℂ}
    (hf : IsSmoothCompactProfile f) :
    ∀ᵐ x ∂SP.ν, (orderedPairY SP s c f : SP.X → ℂ) x ≠ 0 → 2 * S.m ≤ SP.en x := by
  obtain ⟨h, -, hord, hY⟩ := orderedPairY_witness SP hs hc hf
  rw [hY]
  filter_upwards [SP.heven_spec h hord] with x hx hne
  obtain ⟨h1, h2⟩ := hx hne
  have hgap := prop_oddspectrum_even_gap SL.oddSys SP.evenRow _ h2
  rw [SL.hodd_m, S.hsource_m] at hgap
  refine hgap.trans (Real.sqrt_le_iff.mpr ⟨SP.hen_nn x, ?_⟩)
  have : 0 ≤ normSq2 (SP.mom x) := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  linarith

/-- Spectral density of the pair matrix element. -/
private noncomputable def pairMatrixDensity (s s' c : ℝ) (f g : Vec2 × Vec2 → ℂ) (x : SP.X) : ℂ :=
  starRingEnd ℂ ((orderedPairY SP s' c g : SP.X → ℂ) x) * (orderedPairY SP s c f : SP.X → ℂ) x

private lemma pairMatrixDensity_integrable (s s' c : ℝ) (f g : Vec2 × Vec2 → ℂ) :
    Integrable (pairMatrixDensity SP s s' c f g) SP.ν := by
  refine (L2.integrable_inner (𝕜 := ℂ) (orderedPairY SP s' c g) (orderedPairY SP s c f)).congr
    (Eventually.of_forall fun x => ?_)
  simp only [pairMatrixDensity, RCLike.inner_apply]
  ring

private lemma pairMatrixDensity_energy_ge {s s' c : ℝ} (hs : 2 < s) (hc : s / 2 + 1 < c)
    {f : Vec2 × Vec2 → ℂ} (hf : IsSmoothCompactProfile f) (g : Vec2 × Vec2 → ℂ) :
    ∀ᵐ x ∂SP.ν, pairMatrixDensity SP s s' c f g x ≠ 0 → 2 * S.m ≤ SP.en x := by
  filter_upwards [orderedPairY_energy_ge SP hs hc hf] with x hx hne
  exact hx (mul_ne_zero_iff.mp hne).2

/-- High-time slices as a difference of two spectral semigroup integrals. -/
private lemma timeSlice_high (E : FourCurrentLatticeLimit S) {s s' c : ℝ} (hs : 2 < s) (hs' : 2 < s')
    (hc : s / 2 + 1 < c) (hc' : s' / 2 + 1 < c) {f g : Vec2 × Vec2 → ℂ}
    (hf : IsSmoothCompactProfile f) (hg : IsSmoothCompactProfile g) {T : ℝ} (hT : 2 * c < T) :
    ((2 * Real.pi : ℂ) ^ 6)⁻¹ * timeSlice S s s' f g T =
      (∫ x, Complex.exp (-(((T - 2 * c) * SP.en x : ℝ) : ℂ)) *
        pairMatrixDensity SP s s' c f g x ∂SP.ν) -
      ∫ q, Complex.exp (-(((T - 2 * c) * pairE2 q : ℝ) : ℂ)) * crossedDensity S s s' c f g q
        ∂pairSpectral SP := by
  obtain ⟨h_f, hhf, hord_f, hYf⟩ := orderedPairY_witness SP hs hc hf
  obtain ⟨h_g, hhg, hord_g, hYg⟩ := orderedPairY_witness SP hs' hc' hg
  have h := sec6_hilbert_vs_fourpoint_psi S E SL SP s s' c T hs hs' hc hc' hT f g hf hg
    h_f h_g hhf hhg hord_f hord_g
  dsimp only at h
  rw [← hYf, ← hYg, crossedFourPoint_eq_spectral SP (by linarith) (by linarith) hc hc'
    hf.1.continuous hf.2 hg.1.continuous hg.2 hT] at h
  unfold timeSlice
  rw [h]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [pairMatrixDensity]
  ring

private lemma specMul_coeFn {F : ℝ × Vec2 → ℂ} (hF : Measurable F) {C : ℝ} (hC : ∀ q, ‖F q‖ ≤ C)
    (v : Lp ℂ 2 SP.ν) :
    (specMul SP F v : SP.X → ℂ) =ᵐ[SP.ν] fun x => F (SP.en x, SP.mom x) * (v : SP.X → ℂ) x := by
  have hmem : MemLp (fun x : SP.X => F (SP.en x, SP.mom x) * (v : SP.X → ℂ) x) 2 SP.ν := by
    have hm : Measurable fun x : SP.X => F (SP.en x, SP.mom x) :=
      hF.comp (SP.hen_meas.prodMk SP.hmom_meas)
    refine (Lp.memLp v).of_le_mul (c := C)
      (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  unfold specMul
  rw [dite_eq_left hmem]
  exact hmem.coeFn_toLp

/-- The tested pair matrix element is the inner product of the evolved pair vectors. -/
private lemma pairMatrix_tested_eq_inner {η : ℝ → ℝ} (hη : Continuous η) (hηs : HasCompactSupport η)
    (s s' c τ : ℝ) (f g : Vec2 × Vec2 → ℝ) :
    ∫ x, jumpEnergyTest η c τ (SP.en x) * Complex.exp ((2 * c : ℂ) * (SP.en x : ℂ)) *
        pairMatrixDensity SP s s' c (phasedProfile S.m (-τ) f) (phasedProfile S.m τ g) x ∂SP.ν =
      inner ℂ (evolvedOrderedPair SP s' c (fun x => (η x : ℂ)) τ (fun q => (g q : ℂ)))
        (evolvedOrderedPair SP s c (fun x => (η x : ℂ)) (-τ) (fun q => (f q : ℂ))) := by
  obtain ⟨M, hM⟩ := hηs.exists_bound_of_continuous hη
  let F : ℝ → ℝ × Vec2 → ℂ := fun t q => Complex.exp (Complex.I * ((t * q.1 : ℝ) : ℂ)) * (η q.1 : ℂ)
  have hFm : ∀ t, Measurable (F t) := fun t =>
    (by fun_prop : Continuous (F t)).measurable
  have hFb : ∀ t q, ‖F t q‖ ≤ M := fun t q => by
    simp only [F]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    exact hM _
  have h1 := specMul_coeFn SP (hFm τ) (hFb τ) (orderedPairY SP s' c (phasedProfile S.m τ g))
  have h2 := specMul_coeFn SP (hFm (-τ)) (hFb (-τ)) (orderedPairY SP s c (phasedProfile S.m (-τ) f))
  change _ = inner ℂ (specMul SP (F τ) (orderedPairY SP s' c (phasedProfile S.m τ g)))
    (specMul SP (F (-τ)) (orderedPairY SP s c (phasedProfile S.m (-τ) f)))
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]
  simp only [F, RCLike.inner_apply, map_mul, pairMatrixDensity, jumpEnergyTest, Complex.conj_ofReal]
  have hconj : starRingEnd ℂ (Complex.exp (Complex.I * ((τ * SP.en x : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ((τ * SP.en x : ℝ) : ℂ))) := by
    rw [← Complex.exp_conj]
    simp
  rw [hconj]
  have e1 : ((Real.exp (-2 * c * SP.en x) : ℝ) : ℂ) * Complex.exp ((2 * c : ℂ) * (SP.en x : ℂ)) = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    rw [show (-2 * (c : ℂ) * (SP.en x : ℂ) + 2 * (c : ℂ) * (SP.en x : ℂ)) = 0 by ring,
      Complex.exp_zero]
  have e2 : Complex.exp (-(Complex.I * ((2 * τ * SP.en x : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((-τ * SP.en x : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((τ * SP.en x : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [Complex.ofReal_mul, Complex.ofReal_pow, e2]
  set yg := (orderedPairY SP s' c (phasedProfile S.m τ g) : SP.X → ℂ) x
  set yf := (orderedPairY SP s c (phasedProfile S.m (-τ) f) : SP.X → ℂ) x
  linear_combination ((η (SP.en x) : ℂ) ^ 2 *
    (Complex.exp (Complex.I * ((-τ * SP.en x : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((τ * SP.en x : ℝ) : ℂ)))) * (starRingEnd ℂ yg * yf)) * e1

end HilbertSide

/-! #### The momentum-smeared amplitude near threshold: bounds, measurability, holomorphy -/

private lemma measurable_cpow_exponent (c : ℂ) : Measurable (fun w : ℂ => w ^ c) := by
  have heq : (fun w : ℂ => w ^ c) =
      fun w : ℂ => if w = 0 then (if c = 0 then 1 else 0) else Complex.exp (Complex.log w * c) := by
    ext w; exact Complex.cpow_def w c
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (Complex.continuous_exp.measurable.comp (Complex.measurable_log.mul measurable_const))

private lemma measurable_comega_joint (m : ℝ) :
    (Measurable fun t : Vec2 × CVec2 => comegaPlus m t.1 t.2) ∧
    (Measurable fun t : Vec2 × CVec2 => comegaMinus m t.1 t.2) := by
  unfold comegaPlus comegaMinus cdot2
  exact ⟨(measurable_cpow_exponent _).comp (by fun_prop),
    (measurable_cpow_exponent _).comp (by fun_prop)⟩

private lemma measurable_middle_joint :
    Measurable (fun t : ℂ × ℂ × ℂ × ℝ => lszMiddleIntegral t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold lszMiddleIntegral
  have hle : MeasurableSet { t : ℂ × ℂ × ℂ × ℝ | (0 : ℝ) ≤ t.2.2.2 } :=
    measurableSet_le measurable_const (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hz1 : MeasurableSet { t : ℂ × ℂ × ℂ × ℝ | t.2.1 - t.2.2.1 - t.1 = 0 } :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hz2 : MeasurableSet { t : ℂ × ℂ × ℂ × ℝ | t.2.2.1 - t.2.1 - t.1 = 0 } :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  exact Measurable.ite hle (Measurable.ite hz1 (by fun_prop) (by fun_prop))
    (Measurable.ite hz2 (by fun_prop) (by fun_prop))

private lemma measurable_kernelK_joint :
    Measurable (fun t : ℂ × ℂ × ℂ × ℝ => lszKernelK t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  have hmid := measurable_middle_joint
  have hmin : Measurable (fun t : ℂ × ℂ × ℂ × ℝ => min (0 : ℝ) t.2.2.2) :=
    measurable_const.min (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hmax : Measurable (fun t : ℂ × ℂ × ℂ × ℝ => max (0 : ℝ) t.2.2.2) :=
    measurable_const.max (measurable_snd.comp (measurable_snd.comp measurable_snd))
  unfold lszKernelK
  refine (by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => 1 / (4 * t.2.1 * t.2.2.1)).mul ?_
  refine (((Measurable.cexp ?_).div (by fun_prop)).add hmid).add ?_
  · exact (by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => (t.1 / 2 - t.2.1) * (t.2.2.2 : ℂ)).add
      ((by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => t.2.1 + t.2.2.1 - t.1).mul
        (Complex.continuous_ofReal.measurable.comp hmin))
  · exact (Measurable.cexp ((by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ =>
        (t.1 / 2 + t.2.1) * (t.2.2.2 : ℂ)).sub
      ((by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => t.2.1 + t.2.2.1 + t.1).mul
        (Complex.continuous_ofReal.measurable.comp hmax)))).div (by fun_prop)

/-- Composite measurability of one LSZ kernel at momentum-dependent energies. -/
private lemma measurable_kernelK_comp (m : ℝ) (z : ℂ) {Y : Type*} [MeasurableSpace Y] {P : Y → Vec2}
    {k : Y → CVec2} {r : Y → ℝ} (hP : Measurable P) (hk : Measurable k) (hr : Measurable r) :
    Measurable fun y => lszKernelK z (comegaPlus m (P y) (k y)) (comegaMinus m (P y) (k y)) (r y) := by
  have h1 := (measurable_comega_joint m).1.comp (hP.prodMk hk)
  have h2 := (measurable_comega_joint m).2.comp (hP.prodMk hk)
  simp only [Function.comp_def] at h1 h2
  have h3 : Measurable fun y => (z, comegaPlus m (P y) (k y), comegaMinus m (P y) (k y), r y) :=
    measurable_const.prodMk (h1.prodMk (h2.prodMk hr))
  have h4 := measurable_kernelK_joint.comp h3
  simp only [Function.comp_def] at h4
  exact h4

/-- For real momenta the complex energies are the physical one-particle energies. -/
private lemma comega_ofReal (m : ℝ) (P k : Vec2) :
    comegaPlus m P (ofRealVec2 k) = (omega m (add2 (smul2 (1 / 2) P) k) : ℂ) ∧
    comegaMinus m P (ofRealVec2 k) = (omega m (sub2 (smul2 (1 / 2) P) k) : ℂ) := by
  have hreal : ∀ a b : ℝ,
      (((m ^ 2 : ℝ) : ℂ) + ((a : ℂ) * (a : ℂ) + (b : ℂ) * (b : ℂ))) ^ ((1 / 2 : ℝ) : ℂ) =
      ((Real.sqrt (m ^ 2 + (a * a + b * b)) : ℝ) : ℂ) := by
    intro a b
    have hnn : 0 ≤ m ^ 2 + (a * a + b * b) := by
      nlinarith [sq_nonneg m, mul_self_nonneg a, mul_self_nonneg b]
    have hcast : ((m ^ 2 : ℝ) : ℂ) + ((a : ℂ) * (a : ℂ) + (b : ℂ) * (b : ℂ)) =
        ((m ^ 2 + (a * a + b * b) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ← Complex.ofReal_cpow hnn, ← Real.sqrt_eq_rpow]
  constructor
  · have h := hreal (P.1 / 2 + k.1) (P.2 / 2 + k.2)
    simp only [Complex.ofReal_add] at h
    unfold comegaPlus ofRealVec2 cdot2 omega normSq2 dot2 add2 smul2
    simp only
    rw [h]
    congr 4 <;> ring
  · have h := hreal (P.1 / 2 - k.1) (P.2 / 2 - k.2)
    simp only [Complex.ofReal_sub] at h
    unfold comegaMinus ofRealVec2 cdot2 omega normSq2 dot2 sub2 smul2
    simp only
    rw [h]
    congr 4 <;> ring

private lemma le_omega (m : ℝ) (p : Vec2) : m ≤ omega m p := by
  refine Real.le_sqrt_of_sq_le ?_
  have : 0 ≤ normSq2 p := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  linarith

/-- Pair energy as a function of total and relative momentum. -/
private noncomputable def pairOm (m : ℝ) (P k : Vec2) : ℝ :=
  omega m (add2 (smul2 (1 / 2) P) k) + omega m (sub2 (smul2 (1 / 2) P) k)

private lemma continuous_pairOm (m : ℝ) : Continuous fun q : Vec2 × Vec2 => pairOm m q.1 q.2 := by
  unfold pairOm omega normSq2 dot2 add2 sub2 smul2
  fun_prop

/-- Near-threshold pair energies force a small relative momentum. -/
private lemma norm2_lt_of_pairOm {m h r : ℝ} (hm : 0 < m) (hhm : h ≤ m) (hr : 0 < r)
    (hhr : 4 * m * h ≤ r ^ 2) {P k : Vec2} (hΩ : pairOm m P k < 2 * m + h) : norm2 k < r := by
  have hnn : ∀ p : Vec2, 0 ≤ normSq2 p := fun p =>
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  set a := add2 (smul2 (1 / 2) P) k with ha
  set b := sub2 (smul2 (1 / 2) P) k with hb
  have ha1 := le_omega m a
  have hb1 := le_omega m b
  have hΩ' : omega m a + omega m b < 2 * m + h := hΩ
  have hasq : omega m a ^ 2 = m ^ 2 + normSq2 a := Real.sq_sqrt (by have := hnn a; positivity)
  have hbsq : omega m b ^ 2 = m ^ 2 + normSq2 b := Real.sq_sqrt (by have := hnn b; positivity)
  have hpar : 2 * normSq2 k ≤ normSq2 a + normSq2 b := by
    have h1 : normSq2 a + normSq2 b = 2 * normSq2 k + (P.1 * P.1 + P.2 * P.2) / 2 := by
      rw [ha, hb]
      unfold normSq2 dot2 add2 sub2 smul2
      ring
    nlinarith [mul_self_nonneg P.1, mul_self_nonneg P.2]
  have h1 : normSq2 k < r ^ 2 := by nlinarith
  exact (Real.sqrt_lt_sqrt (hnn k) h1).trans_eq (Real.sqrt_sq hr.le)

private lemma cnorm2_ofReal (k : Vec2) : cnorm2 (ofRealVec2 k) = norm2 k := by
  unfold cnorm2 ofRealVec2 norm2 normSq2 dot2
  simp [Complex.normSq_ofReal]

private lemma kernel_growth_absorb_jump {c : ℝ} (hc : 0 < c) (s u : ℝ) :
    (1 + |s - u|) * Real.exp ((c / 4) * |s - u|) ≤
      (1 + |s| + 4 / c) * Real.exp ((c / 4) * |s|) * Real.exp ((c / 2) * |u|) := by
  have habs : |s - u| ≤ |s| + |u| := by
    have := abs_add_le s (-u); rwa [abs_neg, ← sub_eq_add_neg] at this
  have hu_lin : (c / 4) * |u| ≤ Real.exp ((c / 4) * |u|) := by
    linarith [Real.add_one_le_exp ((c / 4) * |u|)]
  have h1 : 1 + |s - u| ≤ (1 + |s| + 4 / c) * Real.exp ((c / 4) * |u|) := by
    have hu_le : |u| ≤ (4 / c) * Real.exp ((c / 4) * |u|) := by
      have hm := mul_le_mul_of_nonneg_left hu_lin (show 0 ≤ 4 / c by positivity)
      have hsimp : (4 / c) * ((c / 4) * |u|) = |u| := by field_simp [ne_of_gt hc]
      linarith
    have h1e : (1 : ℝ) ≤ Real.exp ((c / 4) * |u|) := Real.one_le_exp (by positivity)
    nlinarith [abs_nonneg s]
  have h2 : Real.exp ((c / 4) * |s - u|) ≤ Real.exp ((c / 4) * |s|) * Real.exp ((c / 4) * |u|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  calc (1 + |s - u|) * Real.exp ((c / 4) * |s - u|)
      ≤ ((1 + |s| + 4 / c) * Real.exp ((c / 4) * |u|)) *
          (Real.exp ((c / 4) * |s|) * Real.exp ((c / 4) * |u|)) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = (1 + |s| + 4 / c) * Real.exp ((c / 4) * |s|) *
          (Real.exp ((c / 4) * |u|) * Real.exp ((c / 4) * |u|)) := by ring
    _ = (1 + |s| + 4 / c) * Real.exp ((c / 4) * |s|) * Real.exp ((c / 2) * |u|) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma integrable_exp_abs_pair {a : ℝ} (ha : 0 < a) :
    Integrable (fun uv : ℝ × ℝ => Real.exp (-a * (|uv.1| + |uv.2|))) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-(a * |x|))) := by
    have hI : IntegrableOn (fun x : ℝ => Real.exp (-(a * |x|))) (Set.Ioi 0) := by
      refine (exp_neg_integrableOn_Ioi 0 ha).congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only [abs_of_pos (Set.mem_Ioi.mp hx), neg_mul]
    have hJ : IntegrableOn (fun x : ℝ => Real.exp (-(a * |x|))) (Set.Iio 0) := by
      have h3 := hI.comp_neg
      rw [show -Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) by ext x; simp] at h3
      exact h3.congr_fun (fun x _ => by simp only [abs_neg]) measurableSet_Iio
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact (hJ.congr_set_ae Iio_ae_eq_Iic.symm).union hI
  refine (h1.mul_prod h1).congr (Eventually.of_forall fun uv => ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  ring

/-- Uniform bound for the tested amplitude at real momenta near threshold, in terms of the
distance `ρ` of `z` to the physical cut. -/
private lemma FTest_uniform_bound (S : LSZDoubleSystem) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ S.r₀ ∧ ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (z : ℂ) (k k' : Vec2) (φ : Vec2 → ℂ) (M : ℝ), 0 ≤ M →
        ‖z - (2 * S.m : ℂ)‖ < δ → (∀ x : ℝ, 2 * S.m ≤ x → ρ ≤ ‖(x : ℂ) - z‖) →
        norm2 k < S.r₀ → norm2 k' < S.r₀ → (∀ P, ‖φ P‖ ≤ M) →
        (∀ P, φ P ≠ 0 → pairOm S.m P k < 2 * S.m + δ ∧ pairOm S.m P k' < 2 * S.m + δ) →
        ‖S.FTest z φ (ofRealVec2 k) (ofRealVec2 k')‖ ≤ M * C := by
  have hm := S.hm_pos
  have hcJ := S.hcJ
  have hCJ := S.hCJ
  obtain ⟨δ₀, C_L, hδ₀, hCL, hK⟩ := sec6_lszKernelK_bound S.m (S.c_J / 4) hm (by positivity)
  refine ⟨min δ₀ S.r₀, lt_min hδ₀ S.hr₀, min_le_right _ _, fun ρ hρ => ?_⟩
  let AA : ℝ → ℝ := fun a => (C_L / ρ) * ((1 + |a| + 4 / S.c_J) * Real.exp ((S.c_J / 4) * |a|))
  have hAA : ∀ a, 0 ≤ AA a := fun a => by dsimp only [AA]; positivity
  let I0 : ℝ := ∫ uv : ℝ × ℝ, Real.exp (-(S.c_J / 2) * (|uv.1| + |uv.2|))
  have hI0 : 0 ≤ I0 := integral_nonneg fun _ => (Real.exp_pos _).le
  have hIint := integrable_exp_abs_pair (a := S.c_J / 2) (by positivity)
  refine ⟨AA S.s * AA S.s' * S.C_J * I0 + AA S.s * AA S.s' * ρ⁻¹ * S.C_J * I0, by
    have := hAA S.s; have := hAA S.s'; positivity, ?_⟩
  intro z k k' φ M hM hz hsep hk hk' hφ hwin
  have hzδ : ‖z - (2 * S.m : ℂ)‖ < δ₀ := hz.trans_le (min_le_left _ _)
  have hzr : ‖z - (2 * S.m : ℂ)‖ < S.r₀ := hz.trans_le (min_le_right _ _)
  have hzball : z ∈ Metric.ball (2 * S.m : ℂ) S.r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hzr
  have hkc : cnorm2 (ofRealVec2 k) < S.r₀ := by rwa [cnorm2_ofReal]
  have hkc' : cnorm2 (ofRealVec2 k') < S.r₀ := by rwa [cnorm2_ofReal]
  have hkernel : ∀ (P q : Vec2) (a u : ℝ), pairOm S.m P q < 2 * S.m + min δ₀ S.r₀ →
      ‖lszKernelK z (comegaPlus S.m P (ofRealVec2 q)) (comegaMinus S.m P (ofRealVec2 q)) (a - u)‖ ≤
        AA a * Real.exp ((S.c_J / 2) * |u|) := by
    intro P q a u hΩ
    rw [(comega_ofReal S.m P q).1, (comega_ofReal S.m P q).2]
    have h1 := le_omega S.m (add2 (smul2 (1 / 2) P) q)
    have h2 := le_omega S.m (sub2 (smul2 (1 / 2) P) q)
    have hΩ' : omega S.m (add2 (smul2 (1 / 2) P) q) + omega S.m (sub2 (smul2 (1 / 2) P) q) <
        2 * S.m + δ₀ := hΩ.trans_le (by linarith [min_le_left δ₀ S.r₀])
    set o₁ := omega S.m (add2 (smul2 (1 / 2) P) q)
    set o₂ := omega S.m (sub2 (smul2 (1 / 2) P) q)
    have hn1 : ‖(o₁ : ℂ) - (S.m : ℂ)‖ < δ₀ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have hn2 : ‖(o₂ : ℂ) - (S.m : ℂ)‖ < δ₀ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have hs : ρ ≤ ‖(o₁ : ℂ) + (o₂ : ℂ) - z‖ := by
      have h3 := hsep (o₁ + o₂) (by linarith)
      rwa [Complex.ofReal_add] at h3
    have h3 := hK ρ z o₁ o₂ (a - u) hρ hzδ hn1 hn2 hs
    calc _ ≤ (C_L / ρ) * (1 + |a - u|) * Real.exp ((S.c_J / 4) * |a - u|) := h3
      _ = (C_L / ρ) * ((1 + |a - u|) * Real.exp ((S.c_J / 4) * |a - u|)) := by ring
      _ ≤ (C_L / ρ) * ((1 + |a| + 4 / S.c_J) * Real.exp ((S.c_J / 4) * |a|) *
            Real.exp ((S.c_J / 2) * |u|)) :=
          mul_le_mul_of_nonneg_left (kernel_growth_absorb_jump hcJ a u) (by positivity)
      _ = _ := by simp only [AA]; ring
  have hKK : ∀ (P : Vec2) (u v : ℝ),
      ‖φ P * lszKernelK z (comegaPlus S.m P (ofRealVec2 k)) (comegaMinus S.m P (ofRealVec2 k)) (S.s - u) *
        lszKernelK z (comegaPlus S.m P (ofRealVec2 k')) (comegaMinus S.m P (ofRealVec2 k')) (S.s' - v)‖ ≤
      M * (AA S.s * AA S.s') * Real.exp ((S.c_J / 2) * (|u| + |v|)) := by
    intro P u v
    by_cases h0 : φ P = 0
    · rw [h0, zero_mul, zero_mul, norm_zero]
      have := hAA S.s; have := hAA S.s'; positivity
    · obtain ⟨hw1, hw2⟩ := hwin P h0
      rw [norm_mul, norm_mul]
      have h1 := hkernel P k S.s u hw1
      have h2 := hkernel P k' S.s' v hw2
      calc _ ≤ M * (AA S.s * Real.exp ((S.c_J / 2) * |u|)) *
            (AA S.s' * Real.exp ((S.c_J / 2) * |v|)) := by
            have := hAA S.s
            gcongr
            exact hφ P
        _ = M * (AA S.s * AA S.s') * (Real.exp ((S.c_J / 2) * |u|) *
            Real.exp ((S.c_J / 2) * |v|)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have hexp : ∀ u v : ℝ, Real.exp ((S.c_J / 2) * (|u| + |v|)) *
      (S.C_J * Real.exp (-S.c_J * (|u| + |v|))) =
      S.C_J * Real.exp (-(S.c_J / 2) * (|u| + |v|)) := fun u v => by
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hMA : 0 ≤ M * (AA S.s * AA S.s') := by
    have := hAA S.s; have := hAA S.s'; positivity
  have hR := (S.hR_props _ _ hkc hkc').2.2 z hzball
  have hN := (S.hν_props _ _ hkc hkc').2
  unfold LSZDoubleSystem.FTest lszDoubleFTest
  have hb1 : ‖∫ uv : ℝ × ℝ, ∫ P : Vec2, φ P *
      lszKernelK z (comegaPlus S.m P (ofRealVec2 k)) (comegaMinus S.m P (ofRealVec2 k)) (S.s - uv.1) *
      lszKernelK z (comegaPlus S.m P (ofRealVec2 k')) (comegaMinus S.m P (ofRealVec2 k')) (S.s' - uv.2) *
      S.R_J z P uv.1 uv.2 (ofRealVec2 k) (ofRealVec2 k') ∂S.μ_R‖ ≤
      M * (AA S.s * AA S.s' * S.C_J * I0) := by
    have hdom := hIint.const_mul (M * (AA S.s * AA S.s') * S.C_J)
    refine (norm_integral_le_of_norm_le hdom (Eventually.of_forall fun uv => ?_)).trans_eq ?_
    · obtain ⟨hint, hle⟩ := hR uv.1 uv.2
      refine (norm_integral_le_of_norm_le (hint.norm.const_mul
        (M * (AA S.s * AA S.s') * Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|))))
        (Eventually.of_forall fun P => ?_)).trans ?_
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hKK P uv.1 uv.2) (norm_nonneg _)
      · rw [integral_const_mul]
        calc _ ≤ M * (AA S.s * AA S.s') * Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|)) *
              (S.C_J * Real.exp (-S.c_J * (|uv.1| + |uv.2|))) :=
              mul_le_mul_of_nonneg_left hle (mul_nonneg hMA (Real.exp_pos _).le)
          _ = _ := by rw [mul_assoc (M * (AA S.s * AA S.s')), hexp]; ring
    · rw [integral_const_mul]; ring
  have hb2 : ‖∫ uv : ℝ × ℝ, ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), φ q.2 *
      lszKernelK z (comegaPlus S.m q.2 (ofRealVec2 k)) (comegaMinus S.m q.2 (ofRealVec2 k)) (S.s - uv.1) *
      lszKernelK z (comegaPlus S.m q.2 (ofRealVec2 k')) (comegaMinus S.m q.2 (ofRealVec2 k'))
        (S.s' - uv.2) *
      S.ν_J q uv.1 uv.2 (ofRealVec2 k) (ofRealVec2 k') / ((q.1 : ℂ) - z) ∂S.μ_S‖ ≤
      M * (AA S.s * AA S.s' * ρ⁻¹ * S.C_J * I0) := by
    have hdom := hIint.const_mul (M * (AA S.s * AA S.s') * ρ⁻¹ * S.C_J)
    refine (norm_integral_le_of_norm_le hdom (Eventually.of_forall fun uv => ?_)).trans_eq ?_
    · obtain ⟨hint, hle⟩ := hN uv.1 uv.2
      refine (norm_integral_le_of_norm_le (hint.norm.const_mul
        (M * (AA S.s * AA S.s') * Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|)) * ρ⁻¹)) ?_).trans ?_
      · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq
        rw [norm_div, norm_mul, div_eq_mul_inv]
        have h1 := hKK q.2 uv.1 uv.2
        have h2 : ‖(q.1 : ℂ) - z‖⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ (hsep q.1 hq.1.1)
        calc _ ≤ M * (AA S.s * AA S.s') * Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|)) *
              ‖S.ν_J q uv.1 uv.2 (ofRealVec2 k) (ofRealVec2 k')‖ * ρ⁻¹ := by gcongr
          _ = _ := by ring
      · rw [integral_const_mul]
        calc _ ≤ M * (AA S.s * AA S.s') * Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|)) * ρ⁻¹ *
              (S.C_J * Real.exp (-S.c_J * (|uv.1| + |uv.2|))) :=
              mul_le_mul_of_nonneg_left hle
                (mul_nonneg (mul_nonneg hMA (Real.exp_pos _).le) (by positivity))
          _ = M * (AA S.s * AA S.s') * ρ⁻¹ * (Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|)) *
              (S.C_J * Real.exp (-S.c_J * (|uv.1| + |uv.2|)))) := by ring
          _ = _ := by rw [hexp]; ring
    · rw [integral_const_mul]; ring
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hb1 hb2
    _ = _ := by ring

/-- Joint `(P, k, k')` profile of the finite-time jump. -/
private noncomputable def jumpProfile (m τ : ℝ) (f g : Vec2 × Vec2 → ℝ) (q : Vec2 × Vec2) (P : Vec2) : ℂ :=
  ((f (P, q.1) * g (P, q.2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((τ * (pairOm m P q.1 + pairOm m P q.2) : ℝ) : ℂ))

/-- Momentum-smeared amplitude entering the finite-time jump. -/
private noncomputable def jumpAmplitude (S : LSZDoubleSystem) (τ : ℝ) (f g : Vec2 × Vec2 → ℝ) (z : ℂ) : ℂ :=
  ∫ q : Vec2 × Vec2, S.FTest z (jumpProfile S.m τ f g q) (ofRealVec2 q.1) (ofRealVec2 q.2)

private lemma continuous_jumpProfile (m τ : ℝ) {f g : Vec2 × Vec2 → ℝ} (hf : Continuous f)
    (hg : Continuous g) :
    Continuous fun t : (Vec2 × Vec2) × Vec2 => jumpProfile m τ f g t.1 t.2 := by
  have h1 : Continuous fun t : (Vec2 × Vec2) × Vec2 => pairOm m t.2 t.1.1 :=
    (continuous_pairOm m).comp (by fun_prop : Continuous fun t : (Vec2 × Vec2) × Vec2 => (t.2, t.1.1))
  have h2 : Continuous fun t : (Vec2 × Vec2) × Vec2 => pairOm m t.2 t.1.2 :=
    (continuous_pairOm m).comp (by fun_prop : Continuous fun t : (Vec2 × Vec2) × Vec2 => (t.2, t.1.2))
  unfold jumpProfile
  fun_prop

private lemma norm_jumpProfile (m τ : ℝ) (f g : Vec2 × Vec2 → ℝ) (q : Vec2 × Vec2) (P : Vec2) :
    ‖jumpProfile m τ f g q P‖ = ‖f (P, q.1)‖ * ‖g (P, q.2)‖ := by
  unfold jumpProfile
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    norm_mul]

private lemma jumpProfile_ne_zero {m τ : ℝ} {f g : Vec2 × Vec2 → ℝ} {q : Vec2 × Vec2} {P : Vec2}
    (h : jumpProfile m τ f g q P ≠ 0) : f (P, q.1) ≠ 0 ∧ g (P, q.2) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_jumpProfile, mul_ne_zero_iff] at h
  exact ⟨norm_ne_zero_iff.mp h.1, norm_ne_zero_iff.mp h.2⟩

private lemma FTest_zero (S : LSZDoubleSystem) (z : ℂ) (k k' : CVec2) :
    S.FTest z (fun _ => 0) k k' = 0 := by
  unfold LSZDoubleSystem.FTest lszDoubleFTest
  simp

/-- Measurability of the tested amplitude in the relative momenta. -/
private lemma measurable_FTest_profile (S : LSZDoubleSystem) (τ : ℝ) {f g : Vec2 × Vec2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (z : ℂ) :
    Measurable fun q : Vec2 × Vec2 =>
      S.FTest z (jumpProfile S.m τ f g q) (ofRealVec2 q.1) (ofRealVec2 q.2) := by
  have hprof := (continuous_jumpProfile S.m τ hf hg).measurable
  have hof : Measurable ofRealVec2 := by unfold ofRealVec2; fun_prop
  unfold LSZDoubleSystem.FTest lszDoubleFTest
  refine Measurable.add ?_ ?_
  · have h1 : Measurable fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × Vec2 =>
        jumpProfile S.m τ f g t.1.1 t.2 *
          lszKernelK z (comegaPlus S.m t.2 (ofRealVec2 t.1.1.1))
            (comegaMinus S.m t.2 (ofRealVec2 t.1.1.1)) (S.s - t.1.2.1) *
          lszKernelK z (comegaPlus S.m t.2 (ofRealVec2 t.1.1.2))
            (comegaMinus S.m t.2 (ofRealVec2 t.1.1.2)) (S.s' - t.1.2.2) *
          S.R_J z t.2 t.1.2.1 t.1.2.2 (ofRealVec2 t.1.1.1) (ofRealVec2 t.1.1.2) := by
      have a1 : Measurable fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × Vec2 =>
          jumpProfile S.m τ f g t.1.1 t.2 :=
        hprof.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      have a2 := measurable_kernelK_comp S.m z
        (P := fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × Vec2 => t.2)
        (k := fun t => ofRealVec2 t.1.1.1) (r := fun t => S.s - t.1.2.1)
        measurable_snd (hof.comp (by fun_prop)) (by fun_prop)
      have a3 := measurable_kernelK_comp S.m z
        (P := fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × Vec2 => t.2)
        (k := fun t => ofRealVec2 t.1.1.2) (r := fun t => S.s' - t.1.2.2)
        measurable_snd (hof.comp (by fun_prop)) (by fun_prop)
      have b1 : Measurable fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × Vec2 => ofRealVec2 t.1.1.1 :=
        hof.comp (by fun_prop)
      have b2 : Measurable fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × Vec2 => ofRealVec2 t.1.1.2 :=
        hof.comp (by fun_prop)
      have a4 : Measurable fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × Vec2 =>
          S.R_J z t.2 t.1.2.1 t.1.2.2 (ofRealVec2 t.1.1.1) (ofRealVec2 t.1.1.2) :=
        S.hR_meas.comp (measurable_const.prodMk (measurable_snd.prodMk
          ((by fun_prop : Measurable fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × Vec2 => t.1.2.1).prodMk
          ((by fun_prop : Measurable fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × Vec2 => t.1.2.2).prodMk
          (b1.prodMk b2)))))
      exact ((a1.mul a2).mul a3).mul a4
    exact h1.stronglyMeasurable.integral_prod_right'.integral_prod_right'.measurable
  · have h1 : Measurable fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × (ℝ × Vec2) =>
        jumpProfile S.m τ f g t.1.1 t.2.2 *
          lszKernelK z (comegaPlus S.m t.2.2 (ofRealVec2 t.1.1.1))
            (comegaMinus S.m t.2.2 (ofRealVec2 t.1.1.1)) (S.s - t.1.2.1) *
          lszKernelK z (comegaPlus S.m t.2.2 (ofRealVec2 t.1.1.2))
            (comegaMinus S.m t.2.2 (ofRealVec2 t.1.1.2)) (S.s' - t.1.2.2) *
          S.ν_J t.2 t.1.2.1 t.1.2.2 (ofRealVec2 t.1.1.1) (ofRealVec2 t.1.1.2) /
            ((t.2.1 : ℂ) - z) := by
      have c1 : Measurable fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × (ℝ × Vec2) => t.2.2 := by fun_prop
      have a1 : Measurable fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × (ℝ × Vec2) =>
          jumpProfile S.m τ f g t.1.1 t.2.2 :=
        hprof.comp ((measurable_fst.comp measurable_fst).prodMk c1)
      have b1 : Measurable fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × (ℝ × Vec2) => ofRealVec2 t.1.1.1 :=
        hof.comp (by fun_prop)
      have b2 : Measurable fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × (ℝ × Vec2) => ofRealVec2 t.1.1.2 :=
        hof.comp (by fun_prop)
      have a2 := measurable_kernelK_comp S.m z
        (P := fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × (ℝ × Vec2) => t.2.2)
        (k := fun t => ofRealVec2 t.1.1.1) (r := fun t => S.s - t.1.2.1) c1 b1 (by fun_prop)
      have a3 := measurable_kernelK_comp S.m z
        (P := fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × (ℝ × Vec2) => t.2.2)
        (k := fun t => ofRealVec2 t.1.1.2) (r := fun t => S.s' - t.1.2.2) c1 b2 (by fun_prop)
      have a4 : Measurable fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × (ℝ × Vec2) =>
          S.ν_J t.2 t.1.2.1 t.1.2.2 (ofRealVec2 t.1.1.1) (ofRealVec2 t.1.1.2) :=
        S.hν_meas.comp (measurable_snd.prodMk
          ((by fun_prop : Measurable fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × (ℝ × Vec2) =>
            t.1.2.1).prodMk
          ((by fun_prop : Measurable fun t : ((Vec2 × Vec2) × (ℝ × ℝ)) × (ℝ × Vec2) =>
            t.1.2.2).prodMk (b1.prodMk b2))))
      exact (((a1.mul a2).mul a3).mul a4).div (by fun_prop)
    exact h1.stronglyMeasurable.integral_prod_right'.integral_prod_right'.measurable

/-- The momentum-smeared amplitude is holomorphic on a slit disk around threshold. -/
private lemma jumpAmplitude_holo (S : LSZDoubleSystem) {r_F : ℝ}
    (hFTest_holo : ∀ (k k' : Vec2), norm2 k < r_F → norm2 k' < r_F →
      ∀ (φ : Vec2 → ℂ), Measurable φ → (∃ M_φ : ℝ, ∀ P : Vec2, ‖φ P‖ ≤ M_φ) →
        (∀ P : Vec2, ¬ norm2 P < r_F → φ P = 0) →
        DifferentiableOn ℂ (fun z => S.FTest z φ (ofRealVec2 k) (ofRealVec2 k'))
          (slitDisk (2 * S.m) r_F))
    {δ : ℝ} (hδF : δ ≤ r_F)
    (hbound : ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (z : ℂ) (k k' : Vec2) (φ : Vec2 → ℂ) (M : ℝ), 0 ≤ M →
        ‖z - (2 * S.m : ℂ)‖ < δ → (∀ x : ℝ, 2 * S.m ≤ x → ρ ≤ ‖(x : ℂ) - z‖) →
        norm2 k < S.r₀ → norm2 k' < S.r₀ → (∀ P, ‖φ P‖ ≤ M) →
        (∀ P, φ P ≠ 0 → pairOm S.m P k < 2 * S.m + δ ∧ pairOm S.m P k' < 2 * S.m + δ) →
        ‖S.FTest z φ (ofRealVec2 k) (ofRealVec2 k')‖ ≤ M * C)
    (τ : ℝ) {f g : Vec2 × Vec2 → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hg : Continuous g) (hgs : HasCompactSupport g)
    (hf_supp : ∀ P k, f (P, k) ≠ 0 → norm2 P < r_F ∧ norm2 k < r_F ∧ norm2 k < S.r₀ ∧
      pairOm S.m P k < 2 * S.m + δ)
    (hg_supp : ∀ P k, g (P, k) ≠ 0 → norm2 P < r_F ∧ norm2 k < r_F ∧ norm2 k < S.r₀ ∧
      pairOm S.m P k < 2 * S.m + δ) :
    DifferentiableOn ℂ (jumpAmplitude S τ f g) (slitDisk (2 * S.m) δ) := by
  have hopen := isOpen_slitDisk (2 * S.m) δ
  obtain ⟨Mf, hMf⟩ := hfs.exists_bound_of_continuous hf
  obtain ⟨Mg, hMg⟩ := hgs.exists_bound_of_continuous hg
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf 0)
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0)
  have hprof_bd : ∀ q P, ‖jumpProfile S.m τ f g q P‖ ≤ Mf * Mg := fun q P => by
    rw [norm_jumpProfile]; exact mul_le_mul (hMf _) (hMg _) (norm_nonneg _) hMf0
  have hprof_zero : ∀ q : Vec2 × Vec2, (∀ P, jumpProfile S.m τ f g q P = 0) →
      ∀ z, S.FTest z (jumpProfile S.m τ f g q) (ofRealVec2 q.1) (ofRealVec2 q.2) = 0 := by
    intro q h z
    rw [show jumpProfile S.m τ f g q = fun _ => 0 from funext h]
    exact FTest_zero S z _ _
  have hprof_meas : ∀ q, Measurable (jumpProfile S.m τ f g q) := fun q =>
    (continuous_jumpProfile S.m τ hf hg).measurable.comp (measurable_const.prodMk measurable_id)
  refine differentiableOn_integral_of_local_bound hopen _
    (fun z _ => (measurable_FTest_profile S τ hf hg z).aestronglyMeasurable) ?_ fun z₀ hz₀ => ?_
  · refine Eventually.of_forall fun q => ?_
    by_cases hq : ∀ P, jumpProfile S.m τ f g q P = 0
    · simp only [hprof_zero q hq]
      exact differentiableOn_const _
    · push Not at hq
      obtain ⟨P₀, hP₀⟩ := hq
      obtain ⟨h1, h2⟩ := jumpProfile_ne_zero hP₀
      refine (hFTest_holo q.1 q.2 (hf_supp _ _ h1).2.1 (hg_supp _ _ h2).2.1 _ (hprof_meas q)
        ⟨_, hprof_bd q⟩ fun P hP => ?_).mono fun z hz => ⟨Metric.ball_subset_ball hδF hz.1, hz.2⟩
      by_contra hne
      exact hP (hf_supp _ _ (jumpProfile_ne_zero hne).1).1
  · obtain ⟨r₂, hr₂, hball⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
    obtain ⟨C, hC, hCbd⟩ := hbound (r₂ / 2) (by positivity)
    let box : Set (Vec2 × Vec2) := (Prod.snd '' tsupport f) ×ˢ (Prod.snd '' tsupport g)
    have hbox : IsCompact box :=
      (hfs.isCompact.image continuous_snd).prod (hgs.isCompact.image continuous_snd)
    refine ⟨r₂ / 2, by positivity, box.indicator fun _ => Mf * Mg * C, ?_,
      Eventually.of_forall fun q z hz hzU => ?_⟩
    · rw [integrable_indicator_iff hbox.measurableSet]
      exact integrableOn_const hbox.measure_lt_top.ne
    · by_cases hq : ∀ P, jumpProfile S.m τ f g q P = 0
      · rw [hprof_zero q hq, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
      · push Not at hq
        obtain ⟨P₀, hP₀⟩ := hq
        obtain ⟨h1, h2⟩ := jumpProfile_ne_zero hP₀
        have hmem : q ∈ box := ⟨⟨(P₀, q.1), subset_tsupport _ h1, rfl⟩,
          ⟨(P₀, q.2), subset_tsupport _ h2, rfl⟩⟩
        rw [Set.indicator_of_mem hmem]
        have hzδ : ‖z - (2 * S.m : ℂ)‖ < δ := by
          have h3 := hzU.1
          rw [Metric.mem_ball, dist_eq_norm] at h3
          simpa using h3
        refine hCbd z q.1 q.2 _ _ (by positivity) hzδ (fun x hx => ?_)
          (hf_supp _ _ h1).2.2.1 (hg_supp _ _ h2).2.2.1 (hprof_bd q) fun P hP => ?_
        · have hout : r₂ ≤ dist (x : ℂ) z₀ := by
            by_contra hlt
            exact (hball (Metric.mem_ball.mpr (not_le.mp hlt))).2
              ⟨Complex.ofReal_im _, by simpa using hx⟩
          rw [Metric.mem_ball] at hz
          rw [← dist_eq_norm]
          linarith [dist_triangle (x : ℂ) z z₀]
        · obtain ⟨h3, h4⟩ := jumpProfile_ne_zero hP
          exact ⟨(hf_supp _ _ h3).2.2.2, (hg_supp _ _ h4).2.2.2⟩

/-! #### Assembly: subthreshold representation, continuation and boundary jump -/

/-- Identity principle on a slit disk from agreement just below threshold. -/
private lemma slitDisk_eq_of_subthreshold {m r : ℝ} (hr : 0 < r) {G₁ G₂ : ℂ → ℂ}
    (h₁ : DifferentiableOn ℂ G₁ (slitDisk (2 * m) r))
    (h₂ : DifferentiableOn ℂ G₂ (slitDisk (2 * m) r))
    (heq : ∀ z : ℝ, 2 * m - r < z → z < 2 * m → G₁ z = G₂ z) :
    Set.EqOn G₁ G₂ (slitDisk (2 * m) r) := by
  have hopen := isOpen_slitDisk (2 * m) r
  let x₀ : ℝ := 2 * m - r / 2
  have hx₀ : (x₀ : ℂ) ∈ slitDisk (2 * m) r := by
    refine ⟨?_, fun h => ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      simp only [x₀]
      rw [abs_lt]
      constructor <;> linarith
    · have h2 := h.2
      simp only [x₀, Complex.ofReal_re] at h2
      linarith
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (h₁.analyticOnNhd hopen)
    (h₂.analyticOnNhd hopen) (isPreconnected_slitDisk (2 * m) r hr) hx₀ ?_
  have ht : Tendsto (fun t : ℝ => ((x₀ + t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] (x₀ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun t : ℝ => ((x₀ + t : ℝ) : ℂ) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht h
      have h1 : x₀ + t = x₀ := Complex.ofReal_injective h
      have h2 : 0 < t := ht
      linarith
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, G₁ ((x₀ + t : ℝ) : ℂ) = G₂ ((x₀ + t : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r / 2 by linarith)] with t ht
    refine heq _ ?_ ?_ <;> simp only [x₀] <;> linarith [ht.1, ht.2]
  exact ht.frequently hev.frequently

/-- Points slightly above or below the window lie in the slit disk. -/
private lemma window_mem_slitDisk {m r h E ε : ℝ} (hh : h ≤ r / 2) (hE : E ∈ Set.Ioo (2 * m) (2 * m + h))
    (hε : 0 < ε) (hεr : ε < r / 2) :
    (E : ℂ) + (ε : ℂ) * Complex.I ∈ slitDisk (2 * m) r ∧
    (E : ℂ) - (ε : ℂ) * Complex.I ∈ slitDisk (2 * m) r := by
  have hn : ‖(ε : ℂ) * Complex.I‖ = ε := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have hE' : ‖(E : ℂ) - ((2 * m : ℝ) : ℂ)‖ < r / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith [hE.1])]
    linarith [hE.2]
  refine ⟨⟨?_, fun hc => ?_⟩, ⟨?_, fun hc => ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
    exact (norm_add_le _ _).trans_lt (by rw [hn]; linarith)
  · have h1 := hc.1
    simp at h1
    exact hε.ne' h1
  · rw [Metric.mem_ball, dist_eq_norm, sub_right_comm]
    exact (norm_sub_le _ _).trans_lt (by rw [hn]; linarith)
  · have h1 := hc.1
    simp at h1
    exact hε.ne' h1

private lemma jumpProfile_eq (m τ : ℝ) (f g : Vec2 × Vec2 → ℝ) (q : Vec2 × Vec2) (P : Vec2) :
    jumpProfile m τ f g q P =
      phasedProfile m (-τ) f (P, q.1) * starRingEnd ℂ (phasedProfile m τ g (P, q.2)) := by
  have hconj : starRingEnd ℂ (Complex.exp (-(Complex.I * ((τ * pairOm m P q.2 : ℝ) : ℂ)))) =
      Complex.exp (Complex.I * ((τ * pairOm m P q.2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj]
    simp
  change _ = Complex.exp (-(Complex.I * ((-τ * pairOm m P q.1 : ℝ) : ℂ))) * (f (P, q.1) : ℂ) *
    starRingEnd ℂ (Complex.exp (-(Complex.I * ((τ * pairOm m P q.2 : ℝ) : ℂ))) * (g (P, q.2) : ℂ))
  rw [map_mul, hconj, Complex.conj_ofReal]
  unfold jumpProfile
  have he : Complex.exp (Complex.I * ((τ * (pairOm m P q.1 + pairOm m P q.2) : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * ((-τ * pairOm m P q.1 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((τ * pairOm m P q.2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  push_cast
  ring

/-- Below threshold the momentum-smeared amplitude is the Laplace transform of its time slices. -/
private lemma jumpAmplitude_subthreshold (S : LSZDoubleSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    {r_F : ℝ}
    (hFTest_sub : ∀ (z : ℝ), 0 < z → z < 2 * S.m → 2 * S.m - z < r_F →
      ∀ (k k' : Vec2), norm2 k < r_F → norm2 k' < r_F →
      ∀ (φ : Vec2 → ℂ), Measurable φ → (∃ M_φ : ℝ, ∀ P : Vec2, ‖φ P‖ ≤ M_φ) →
        (∀ P : Vec2, ¬ norm2 P < r_F → φ P = 0) →
        S.FTest (z : ℂ) φ (ofRealVec2 k) (ofRealVec2 k') =
          ∫ P : Vec2, φ P * ∫ p : ℝ × Vec2 × Vec2,
            Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * ((dot2 k p.2.1 - dot2 k' p.2.2 : ℝ) : ℂ)) *
              fixedDiskCT (UpsiDensOf S.fourCurrent) p.1 P S.s p.2.1 S.s' p.2.2)
    (τ : ℝ) {f g : Vec2 × Vec2 → ℝ} (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g)
    (hf_supp : ∀ P k, f (P, k) ≠ 0 → norm2 P < r_F ∧ norm2 k < r_F)
    (hg_supp : ∀ P k, g (P, k) ≠ 0 → norm2 P < r_F ∧ norm2 k < r_F)
    {z : ℝ} (hz0 : 0 < z) (hz2 : z < 2 * S.m) (hzr : 2 * S.m - z < r_F) :
    Integrable (fun T : ℝ => Complex.exp ((z : ℂ) * (T : ℂ)) * timeSlice S.fourCurrent S.s S.s'
      (phasedProfile S.m (-τ) f) (phasedProfile S.m τ g) T) ∧
    jumpAmplitude S τ f g (z : ℂ) =
      ∫ T : ℝ, Complex.exp ((z : ℂ) * (T : ℂ)) * timeSlice S.fourCurrent S.s S.s'
        (phasedProfile S.m (-τ) f) (phasedProfile S.m τ g) T := by
  have hF := phasedProfile_smooth S.hm_pos (-τ) hf hfs
  have hG := phasedProfile_smooth S.hm_pos τ hg hgs
  have hz : |z| < 2 * S.fourCurrent.m := by rw [S.hm_eq, abs_of_pos hz0]; exact hz2
  obtain ⟨h1, h2⟩ := slice_laplace_representation S.fourCurrent S.s S.s' E hF.1.continuous hF.2
    hG.1.continuous hG.2 hz
  refine ⟨h1, ?_⟩
  rw [← h2]
  obtain ⟨Mf, hMf⟩ := hfs.exists_bound_of_continuous hf.continuous
  obtain ⟨Mg, hMg⟩ := hgs.exists_bound_of_continuous hg.continuous
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf 0)
  unfold jumpAmplitude
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only
  simp_rw [← jumpProfile_eq]
  by_cases hq : ∀ P, jumpProfile S.m τ f g q P = 0
  · rw [show jumpProfile S.m τ f g q = fun _ => 0 from funext hq, FTest_zero]
    simp
  · push Not at hq
    obtain ⟨P₀, hP₀⟩ := hq
    obtain ⟨h3, h4⟩ := jumpProfile_ne_zero hP₀
    refine hFTest_sub z hz0 hz2 hzr q.1 q.2 (hf_supp _ _ h3).2 (hg_supp _ _ h4).2 _
      ((continuous_jumpProfile S.m τ hf.continuous hg.continuous).measurable.comp
        (measurable_const.prodMk measurable_id)) ⟨Mf * Mg, fun P => ?_⟩ fun P hP => ?_
    · rw [norm_jumpProfile]
      exact mul_le_mul (hMf _) (hMg _) (norm_nonneg _) hMf0
    · by_contra hne
      exact hP (hf_supp _ _ (jumpProfile_ne_zero hne).1).1

/-- Integrability in the energy of one tested boundary value of `exp(2cz)` times a Cauchy
transform. -/
private lemma tested_exp_cauchy_integrable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    {en : Y → ℝ} {ρ : Y → ℂ} (hen : Measurable en) (hρ : Integrable ρ μ) (c : ℝ) {φ : ℝ → ℂ}
    (hφ : Continuous φ) (hφs : HasCompactSupport φ) {t : ℝ} (ht : t ≠ 0) :
    Integrable fun E : ℝ => φ E * (Complex.exp ((2 * c : ℂ) * ((E : ℂ) + (t : ℂ) * Complex.I)) *
      ∫ x, ((en x : ℂ) - ((E : ℂ) + (t : ℂ) * Complex.I))⁻¹ * ρ x ∂μ) := by
  let ψ : ℝ → ℂ := fun E => φ E * Complex.exp ((2 * c : ℂ) * ((E : ℂ) + (t : ℂ) * Complex.I))
  have hψ : Integrable ψ := (hφ.mul (by fun_prop)).integrable_of_hasCompactSupport hφs.mul_right
  have h := (tested_cauchy_joint_integrable hen hρ hψ (abs_pos.mpr ht) rfl).integral_prod_left
  refine h.congr (Eventually.of_forall fun E => ?_)
  simp only [Function.uncurry, ψ]
  rw [integral_const_mul, mul_assoc]

/-- Integrability in the energy of the tested jump of a function continuous past threshold. -/
private lemma tested_halfplane_integrable {a : ℝ} {φ : ℝ → ℂ} (hφ : Continuous φ)
    (hφs : HasCompactSupport φ) (hsub : tsupport φ ⊆ Set.Ioi a) {h : ℂ → ℂ}
    (hh : ContinuousOn h {z : ℂ | a < z.re}) (t : ℝ) :
    Integrable fun E : ℝ => φ E * h ((E : ℂ) + (t : ℂ) * Complex.I) := by
  have hopen : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine Continuous.integrable_of_hasCompactSupport ?_ hφs.mul_right
  rw [continuous_iff_continuousAt]
  intro E
  by_cases hE : E ∈ tsupport φ
  · refine hφ.continuousAt.mul (ContinuousAt.comp
      (f := fun E : ℝ => (E : ℂ) + (t : ℂ) * Complex.I)
      (hh.continuousAt (hopen.mem_nhds ?_)) (by fun_prop))
    simpa using hsub hE
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hE] with x hx
    simp [image_eq_zero_of_notMem_tsupport hx]

/-- Boundary jump of a sum of a regular part and the difference of two weighted Cauchy
transforms. -/
private lemma jump_of_decomposition {a c h₀ r m : ℝ} {Y₁ Y₂ : Type*} [MeasurableSpace Y₁]
    [MeasurableSpace Y₂] {μ₁ : Measure Y₁} {μ₂ : Measure Y₂} [SFinite μ₁] [SFinite μ₂]
    {e₁ : Y₁ → ℝ} {e₂ : Y₂ → ℝ} {ρ₁ : Y₁ → ℂ} {ρ₂ : Y₂ → ℂ} (he₁ : Measurable e₁)
    (he₂ : Measurable e₂) (hρ₁ : Integrable ρ₁ μ₁) (hρ₂ : Integrable ρ₂ μ₂)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    (hφw : tsupport φ ⊆ Set.Ioo (2 * m) (2 * m + h₀)) (hh : h₀ ≤ r / 2) (hr : 0 < r)
    (ham : a ≤ 2 * m) {L F : ℂ → ℂ} (hL : ContinuousOn L {z : ℂ | a < z.re})
    (hF : Set.EqOn F (fun z => L z + Complex.exp ((2 * c : ℂ) * z) *
      ((∫ x, ((e₁ x : ℂ) - z)⁻¹ * ρ₁ x ∂μ₁) - ∫ x, ((e₂ x : ℂ) - z)⁻¹ * ρ₂ x ∂μ₂))
      (slitDisk (2 * m) r)) :
    Tendsto (fun ε : ℝ => (2 * Real.pi * Complex.I)⁻¹ * ∫ E : ℝ, φ E *
        (F ((E : ℂ) + (ε : ℂ) * Complex.I) - F ((E : ℂ) - (ε : ℂ) * Complex.I)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((∫ x, φ (e₁ x) * Complex.exp ((2 * c : ℂ) * (e₁ x : ℂ)) * ρ₁ x ∂μ₁) -
        ∫ x, φ (e₂ x) * Complex.exp ((2 * c : ℂ) * (e₂ x : ℂ)) * ρ₂ x ∂μ₂)) := by
  have hsub : tsupport φ ⊆ Set.Ioi a := fun x hx => lt_of_le_of_lt ham (hφw hx).1
  have hJ₁ := exp_cauchy_transform_jump c he₁ hρ₁ hφ hφs
  have hJ₂ := exp_cauchy_transform_jump c he₂ hρ₂ hφ hφs
  have hJL := (halfplane_jump_zero hφ hφs hsub hL).const_mul (2 * Real.pi * Complex.I : ℂ)⁻¹
  have hsum := hJL.add (hJ₁.sub hJ₂)
  rw [mul_zero, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r / 2 by linarith)] with ε hε
  have hε0 : 0 < ε := hε.1
  have hneg : ∀ E : ℝ, (E : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I = (E : ℂ) - (ε : ℂ) * Complex.I :=
    fun E => by push_cast; ring
  have hL1 := tested_halfplane_integrable hφ hφs hsub hL ε
  have hL2 := tested_halfplane_integrable hφ hφs hsub hL (-ε)
  have hA1 := tested_exp_cauchy_integrable he₁ hρ₁ c hφ hφs hε0.ne'
  have hA2 := tested_exp_cauchy_integrable he₁ hρ₁ c hφ hφs (neg_ne_zero.mpr hε0.ne')
  have hB1 := tested_exp_cauchy_integrable he₂ hρ₂ c hφ hφs hε0.ne'
  have hB2 := tested_exp_cauchy_integrable he₂ hρ₂ c hφ hφs (neg_ne_zero.mpr hε0.ne')
  simp only [hneg] at hL2 hA2 hB2
  have hLi := hL1.sub hL2
  have hAi := hA1.sub hA2
  have hBi := hB1.sub hB2
  rw [← mul_sub, ← mul_add]
  congr 1
  have hI : ∀ E : ℝ, φ E * (F ((E : ℂ) + (ε : ℂ) * Complex.I) - F ((E : ℂ) - (ε : ℂ) * Complex.I)) =
      φ E * (L ((E : ℂ) + (ε : ℂ) * Complex.I) - L ((E : ℂ) - (ε : ℂ) * Complex.I)) +
      (φ E * (Complex.exp ((2 * c : ℂ) * ((E : ℂ) + (ε : ℂ) * Complex.I)) *
            (∫ x, ((e₁ x : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I))⁻¹ * ρ₁ x ∂μ₁) -
          Complex.exp ((2 * c : ℂ) * ((E : ℂ) - (ε : ℂ) * Complex.I)) *
            ∫ x, ((e₁ x : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * ρ₁ x ∂μ₁) -
        φ E * (Complex.exp ((2 * c : ℂ) * ((E : ℂ) + (ε : ℂ) * Complex.I)) *
            (∫ x, ((e₂ x : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I))⁻¹ * ρ₂ x ∂μ₂) -
          Complex.exp ((2 * c : ℂ) * ((E : ℂ) - (ε : ℂ) * Complex.I)) *
            ∫ x, ((e₂ x : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * ρ₂ x ∂μ₂)) := by
    intro E
    by_cases hE : E ∈ tsupport φ
    · obtain ⟨h1, h2⟩ := window_mem_slitDisk hh (hφw hE) hε0 hε.2
      rw [hF h1, hF h2]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hE]
      simp
  simp_rw [hI]
  have hLi' : Integrable fun E : ℝ => φ E *
      (L ((E : ℂ) + (ε : ℂ) * Complex.I) - L ((E : ℂ) - (ε : ℂ) * Complex.I)) :=
    hLi.congr (Eventually.of_forall fun E => by simp only [Pi.sub_apply]; ring)
  have hAi' : Integrable fun E : ℝ => φ E *
      (Complex.exp ((2 * c : ℂ) * ((E : ℂ) + (ε : ℂ) * Complex.I)) *
          (∫ x, ((e₁ x : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I))⁻¹ * ρ₁ x ∂μ₁) -
        Complex.exp ((2 * c : ℂ) * ((E : ℂ) - (ε : ℂ) * Complex.I)) *
          ∫ x, ((e₁ x : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * ρ₁ x ∂μ₁) :=
    hAi.congr (Eventually.of_forall fun E => by simp only [Pi.sub_apply]; ring)
  have hBi' : Integrable fun E : ℝ => φ E *
      (Complex.exp ((2 * c : ℂ) * ((E : ℂ) + (ε : ℂ) * Complex.I)) *
          (∫ x, ((e₂ x : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I))⁻¹ * ρ₂ x ∂μ₂) -
        Complex.exp ((2 * c : ℂ) * ((E : ℂ) - (ε : ℂ) * Complex.I)) *
          ∫ x, ((e₂ x : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * ρ₂ x ∂μ₂) :=
    hBi.congr (Eventually.of_forall fun E => by simp only [Pi.sub_apply]; ring)
  exact (congrArg₂ (· + ·) rfl (integral_sub hAi' hBi').symm).trans
    (integral_add hLi' (hAi'.sub hBi')).symm

/-- Section 6.3 jump identity at finite time `τ`: combining `sec6_hilbert_vs_fourpoint_psi`,
`sec6_resolvent_laplace_tail`, `sec6_plemelj_jump_of_cauchy_and_holo`, and the subthreshold
`FTest`–`FVal` identification on `slitDisk (2 * S.m) r_F`, the `ε → 0⁺` limit of
`testedJump S c η f g τ ε` equals `⟨u(τ) g, u(-τ) f⟩ - freePair g₀ f₀`. -/
theorem sec6_testedJump_tendsto_hilbert_jump
    (S : LSZDoubleSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (SL : SourceSlabLimit S.fourCurrent.source) (SP : SpinPairFieldLimit S.fourCurrent SL)
    (r_F : ℝ) (hrF : 0 < r_F)
    (hFTest_holo : ∀ (k k' : Vec2), norm2 k < r_F → norm2 k' < r_F →
      ∀ (φ : Vec2 → ℂ), Measurable φ → (∃ M_φ : ℝ, ∀ P : Vec2, ‖φ P‖ ≤ M_φ) →
        (∀ P : Vec2, ¬ norm2 P < r_F → φ P = 0) →
        DifferentiableOn ℂ (fun z => S.FTest z φ (ofRealVec2 k) (ofRealVec2 k'))
          (slitDisk (2 * S.m) r_F))
    (hFTest_sub : ∀ (z : ℝ), 0 < z → z < 2 * S.m → 2 * S.m - z < r_F →
      ∀ (k k' : Vec2), norm2 k < r_F → norm2 k' < r_F →
      ∀ (φ : Vec2 → ℂ), Measurable φ → (∃ M_φ : ℝ, ∀ P : Vec2, ‖φ P‖ ≤ M_φ) →
        (∀ P : Vec2, ¬ norm2 P < r_F → φ P = 0) →
        S.FTest (z : ℂ) φ (ofRealVec2 k) (ofRealVec2 k') =
          ∫ P : Vec2, φ P * ∫ p : ℝ × Vec2 × Vec2,
            Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * ((dot2 k p.2.1 - dot2 k' p.2.2 : ℝ) : ℂ)) *
              fixedDiskCT (UpsiDensOf S.fourCurrent) p.1 P S.s p.2.1 S.s' p.2.2) :
    ∃ (h₀ rP₀ : ℝ), 0 < h₀ ∧ 0 < rP₀ ∧
      ∀ (c : ℝ), S.s / 2 + 1 < c → S.s' / 2 + 1 < c →
      ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioo (2 * S.m) (2 * S.m + h₀) →
      ∀ (f g : Vec2 × Vec2 → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ContDiff ℝ ∞ g → HasCompactSupport g →
        (∀ P k, (P, k) ∈ tsupport f → P ∈ ball2 rP₀ ∧ norm2 k < r_F ∧
          omega S.m (add2 (smul2 (1 / 2) P) k) + omega S.m (sub2 (smul2 (1 / 2) P) k) ∈
            Set.Ioo (2 * S.m) (2 * S.m + h₀)) →
        (∀ P k, (P, k) ∈ tsupport g → P ∈ ball2 rP₀ ∧ norm2 k < r_F ∧
          omega S.m (add2 (smul2 (1 / 2) P) k) + omega S.m (sub2 (smul2 (1 / 2) P) k) ∈
            Set.Ioo (2 * S.m) (2 * S.m + h₀)) →
        ∀ τ : ℝ,
          Tendsto (fun ε : ℝ => testedJump S c η f g τ ε)
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (inner ℂ
              (evolvedOrderedPair SP S.s' c (fun x => (η x : ℂ)) τ (fun q => (g q : ℂ)))
              (evolvedOrderedPair SP S.s c (fun x => (η x : ℂ)) (-τ) (fun q => (f q : ℂ))) -
              freePair S.m S.fourCurrent.Z
                (weightedAsymptoticProfile S.m S.s' c (fun x => (η x : ℂ)) (fun q => (g q : ℂ)))
                (weightedAsymptoticProfile S.m S.s c (fun x => (η x : ℂ)) (fun q => (f q : ℂ))))) := by
  have hm := S.hm_pos
  have hmeq : S.fourCurrent.m = S.m := S.hm_eq
  obtain ⟨δ, hδ, hδr, hbound⟩ := FTest_uniform_bound S
  let R : ℝ := min δ (min (r_F / 2) S.m)
  have hR : 0 < R := lt_min hδ (lt_min (by linarith) hm)
  have hRδ : R ≤ δ := min_le_left _ _
  have hRF : R ≤ r_F / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hRm : R ≤ S.m := (min_le_right _ _).trans (min_le_right _ _)
  let h₀ : ℝ := min (R / 2) (min SP.ε₁ (S.r₀ ^ 2 / (4 * S.m)))
  have hh₀ : 0 < h₀ := lt_min (by linarith) (lt_min SP.hε₁_pos (by have := S.hr₀; positivity))
  have hh₀R : h₀ ≤ R / 2 := min_le_left _ _
  have hh₀ε : h₀ ≤ SP.ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hh₀r : 4 * S.m * h₀ ≤ S.r₀ ^ 2 := by
    have h1 : h₀ ≤ S.r₀ ^ 2 / (4 * S.m) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨h₀, r_F, hh₀, hrF, ?_⟩
  intro c hc hc' η hη hηs hηw f g hf hfs hg hgs hfw hgw τ
  have hc0 : 0 < c := by linarith [S.hs_gt]
  -- supports of the profiles
  have hsupp : ∀ u : Vec2 × Vec2 → ℝ, (∀ P k, (P, k) ∈ tsupport u → P ∈ ball2 r_F ∧ norm2 k < r_F ∧
      omega S.m (add2 (smul2 (1 / 2) P) k) + omega S.m (sub2 (smul2 (1 / 2) P) k) ∈
        Set.Ioo (2 * S.m) (2 * S.m + h₀)) → ∀ P k, u (P, k) ≠ 0 →
      norm2 P < r_F ∧ norm2 k < r_F ∧ norm2 k < S.r₀ ∧ pairOm S.m P k < 2 * S.m + R := by
    intro u hu P k hne
    obtain ⟨h1, h2, h3⟩ := hu P k (subset_tsupport _ hne)
    have h4 : pairOm S.m P k < 2 * S.m + h₀ := h3.2
    exact ⟨h1, h2, norm2_lt_of_pairOm hm (by linarith) S.hr₀ hh₀r h4, by linarith⟩
  have hfsupp := hsupp f hfw
  have hgsupp := hsupp g hgw
  -- the amplitude is holomorphic on the slit disk
  have hAmp : DifferentiableOn ℂ (jumpAmplitude S τ f g) (slitDisk (2 * S.m) R) := by
    refine jumpAmplitude_holo S hFTest_holo (by linarith) (fun ρ hρ => ?_) τ hf.continuous hfs hg.continuous hgs
      hfsupp hgsupp
    obtain ⟨C, hC, hbd⟩ := hbound ρ hρ
    exact ⟨C, hC, fun z k k' φ M hM hz hsep hk hk' hφ hwin =>
      hbd z k k' φ M hM (hz.trans_le hRδ) hsep hk hk' hφ fun P hP =>
        ⟨(hwin P hP).1.trans_le (by linarith), (hwin P hP).2.trans_le (by linarith)⟩⟩
  -- phase-modulated profiles, time slices and spectral densities
  let fτ : Vec2 × Vec2 → ℂ := phasedProfile S.fourCurrent.m (-τ) f
  let gτ : Vec2 × Vec2 → ℂ := phasedProfile S.fourCurrent.m τ g
  have hfτ : IsSmoothCompactProfile fτ := phasedProfile_smooth S.fourCurrent.hm_pos _ hf hfs
  have hgτ : IsSmoothCompactProfile gτ := phasedProfile_smooth S.fourCurrent.hm_pos _ hg hgs
  let κ : ℂ := ((2 * Real.pi : ℂ) ^ 6)⁻¹
  let G : ℝ → ℂ := fun T => κ * timeSlice S.fourCurrent S.s S.s' fτ gτ T
  let ρ₁ : SP.X → ℂ := pairMatrixDensity SP S.s S.s' c fτ gτ
  let ρ₂ : ℝ × ℝ × Vec2 × Vec2 → ℂ := crossedDensity S.fourCurrent S.s S.s' c fτ gτ
  have hs0 : 0 < S.s := by linarith [S.hs_gt]
  have hs0' : 0 < S.s' := by linarith [S.hs'_gt]
  have hσ : SigmaFinite SP.σ := sigmaFinite_of_poly_growth SP.hσ_poly
  have hsfin : SFinite (pairSpectral SP) := by unfold pairSpectral; infer_instance
  have hen : Measurable SP.en := SP.hen_meas
  have hE2 : Measurable pairE2 := continuous_pairE2.measurable
  have hρ₁ : Integrable ρ₁ SP.ν := pairMatrixDensity_integrable SP _ _ _ _ _
  have hρ₂ : Integrable ρ₂ (pairSpectral SP) := crossedDensity_integrable SP hs0 hs0' hc hc'
    hfτ.1.continuous hfτ.2 hgτ.1.continuous hgτ.2
  have hge₁ : ∀ᵐ x ∂SP.ν, ρ₁ x ≠ 0 → 2 * S.m ≤ SP.en x := by
    rw [← hmeq]
    exact pairMatrixDensity_energy_ge SP S.hs_gt hc hfτ gτ
  have hge₂ : ∀ᵐ q ∂pairSpectral SP, ρ₂ q ≠ 0 → 2 * S.m ≤ pairE2 q := by
    rw [← hmeq]
    exact (ae_pairE2_ge SP).mono fun _ h _ => h
  -- the amplitude below threshold as a Laplace transform
  have hLap : ∀ z : ℝ, 0 < z → z < 2 * S.m → 2 * S.m - z < r_F →
      Integrable (fun T : ℝ => Complex.exp ((z : ℂ) * (T : ℂ)) * G T) ∧
      κ * jumpAmplitude S τ f g (z : ℂ) = ∫ T : ℝ, Complex.exp ((z : ℂ) * (T : ℂ)) * G T := by
    intro z hz0 hz2 hzr
    obtain ⟨h1, h2⟩ := jumpAmplitude_subthreshold S E hFTest_sub τ hf hfs hg hgs
      (fun P k h => ⟨(hfsupp P k h).1, (hfsupp P k h).2.1⟩)
      (fun P k h => ⟨(hgsupp P k h).1, (hgsupp P k h).2.1⟩) hz0 hz2 hzr
    rw [← hmeq] at h1 h2
    have hcomm : ∀ T : ℝ, Complex.exp ((z : ℂ) * (T : ℂ)) * G T =
        κ * (Complex.exp ((z : ℂ) * (T : ℂ)) * timeSlice S.fourCurrent S.s S.s' fτ gτ T) :=
      fun T => mul_left_comm _ _ _
    simp_rw [hcomm]
    refine ⟨h1.const_mul κ, ?_⟩
    rw [integral_const_mul]
    exact congrArg (κ * ·) h2
  -- low-time piece
  let z₀ : ℝ := 2 * S.m - R
  have hz₀ : 0 < z₀ := by simp only [z₀]; linarith
  let L : ℂ → ℂ := fun z => ∫ T in Set.Iic (2 * c), Complex.exp (z * (T : ℂ)) * G T
  have hL : DifferentiableOn ℂ L {z : ℂ | z₀ < z.re} :=
    low_time_holo hc0.le (hLap z₀ hz₀ (by simp only [z₀]; linarith) (by simp only [z₀]; linarith)).1
  have hslit_re : slitDisk (2 * S.m) R ⊆ {z : ℂ | z₀ < z.re} := by
    intro z hz
    have h1 := hz.1
    rw [Metric.mem_ball, dist_eq_norm] at h1
    have h2 := (Complex.abs_re_le_norm (z - ((2 * S.m : ℝ) : ℂ))).trans_lt h1
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    simp only [Set.mem_ofPred_eq, z₀]
    linarith [(abs_lt.mp h2).1]
  -- continuation of the subthreshold decomposition to the slit disk
  have hdecomp : Set.EqOn (fun z => κ * jumpAmplitude S τ f g z)
      (fun z => L z + Complex.exp ((2 * c : ℂ) * z) *
        ((∫ x, ((SP.en x : ℂ) - z)⁻¹ * ρ₁ x ∂SP.ν) -
          ∫ q, ((pairE2 q : ℂ) - z)⁻¹ * ρ₂ q ∂pairSpectral SP)) (slitDisk (2 * S.m) R) := by
    refine slitDisk_eq_of_subthreshold hR (hAmp.const_mul κ) ?_ fun z hz1 hz2 => ?_
    · refine (hL.mono hslit_re).add (DifferentiableOn.mul ?_ ?_)
      · exact (by fun_prop : Differentiable ℂ fun z : ℂ =>
          Complex.exp ((2 * c : ℂ) * z)).differentiableOn
      · exact (cauchy_transform_holo hen hρ₁ hge₁).sub (cauchy_transform_holo hE2 hρ₂ hge₂)
    · obtain ⟨hi, he⟩ := hLap z (by linarith) hz2 (by linarith)
      have hzre : (z : ℂ).re < 2 * S.m := by simpa using hz2
      obtain ⟨i1, e1⟩ := laplace_tail_spectral c hen hρ₁ hge₁ (z : ℂ) hzre
      obtain ⟨i2, e2⟩ := laplace_tail_spectral c hE2 hρ₂ hge₂ (z : ℂ) hzre
      have htail : ∫ T in Set.Ioi (2 * c), Complex.exp ((z : ℂ) * (T : ℂ)) * G T =
          Complex.exp ((2 * c : ℂ) * (z : ℂ)) *
            ((∫ x, ((SP.en x : ℂ) - (z : ℂ))⁻¹ * ρ₁ x ∂SP.ν) -
              ∫ q, ((pairE2 q : ℂ) - (z : ℂ))⁻¹ * ρ₂ q ∂pairSpectral SP) := by
        rw [mul_sub, ← e1, ← e2, ← integral_sub i1 i2]
        refine setIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
        have h1 : G T = _ := timeSlice_high SP E S.hs_gt S.hs'_gt hc hc' hfτ hgτ hT
        simp only [h1]
        exact mul_sub _ _ _
      rw [he, ← integral_add_compl measurableSet_Iic hi, Set.compl_Iic, htail]
  -- the energy test function
  have hφ : Continuous (jumpEnergyTest η c τ) := by
    have := hη.continuous
    unfold jumpEnergyTest
    fun_prop
  have hφsub : tsupport (jumpEnergyTest η c τ) ⊆ tsupport η := by
    refine closure_mono fun x hx => ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    exact hx (by simp [jumpEnergyTest, h0])
  have hφs : HasCompactSupport (jumpEnergyTest η c τ) :=
    hηs.of_isClosed_subset (isClosed_tsupport _) hφsub
  have hJ := jump_of_decomposition (c := c) hen hE2 hρ₁ hρ₂ hφ hφs (hφsub.trans hηw) hh₀R hR
    (by simp only [z₀]; linarith) hL.continuousOn hdecomp
  -- identification of the two spectral limits
  have hval₁ := pairMatrix_tested_eq_inner SP hη.continuous hηs S.s S.s' c τ f g
  have hval₂ := (crossed_tested_eq_atom SP hs0 hs0' hc hc' hfτ.1.continuous hfτ.2
    hgτ.1.continuous hgτ.2 hφ hφs (fun x hx => by
      have h1 := (hηw (hφsub (subset_tsupport _ hx))).2
      rw [hmeq]
      linarith)).trans
    (crossed_onshell_eq_freePair S.fourCurrent S.s S.s' c τ hη.continuous hf.continuous
      hg.continuous hgs)
  rw [hmeq] at hval₂
  rw [← hval₁, ← hval₂]
  refine hJ.congr fun ε => ?_
  have htj : testedJump S c η f g τ ε =
      ((2 * Real.pi : ℂ) ^ 6 * (2 * Real.pi * Complex.I))⁻¹ * ∫ E : ℝ, jumpEnergyTest η c τ E *
        (jumpAmplitude S τ f g ((E : ℂ) + (ε : ℂ) * Complex.I) -
          jumpAmplitude S τ f g ((E : ℂ) - (ε : ℂ) * Complex.I)) := rfl
  have hκ : ∫ E : ℝ, jumpEnergyTest η c τ E *
        (κ * jumpAmplitude S τ f g ((E : ℂ) + (ε : ℂ) * Complex.I) -
          κ * jumpAmplitude S τ f g ((E : ℂ) - (ε : ℂ) * Complex.I)) =
      κ * ∫ E : ℝ, jumpEnergyTest η c τ E *
        (jumpAmplitude S τ f g ((E : ℂ) + (ε : ℂ) * Complex.I) -
          jumpAmplitude S τ f g ((E : ℂ) - (ε : ℂ) * Complex.I)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun E => by simp only; ring)
  rw [htj, hκ, mul_inv]
  simp only [κ]
  ring

end IsingNontrivialScattering.Proofs
