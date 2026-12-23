-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open MeasureTheory Filter Topology Metric Set

/-! ### Section 5: Joint Laplace–Fourier Holomorphy, General-Measure Cauchy Identity, and Norm Decay

For any complex Banach space `V` (e.g., complex measures on the compact momentum ball `K ⊂ ℝ²`
with total-variation norm) and any finite Borel energy measure `μ_E` on `[2m, B]` (covering point
masses, discrete mass shells, singular measures, and densities uniformly):
1. Proves **joint Fréchet holomorphy** (`DifferentiableOn ℂ`) of `R(z, k, k')` on `ℂ × CVec2 × CVec2`
   and `ν(E; k, k')` on `CVec2 × CVec2` via `hasFDerivAt_integral_of_dominated_of_fderiv_le`;
2. Proves the half-line Laplace–Cauchy identity
   `∫_{T ∈ Ioi 0} e^{z T} • (∫_{E ∈ [2m, B]} e^{-T E} • ν(E) ∂μ_E) = ∫_{E ∈ [2m, B]} (E - z)⁻¹ • ν(E) ∂μ_E`
   for `Re z < 2m`;
3. Proves uniform exponential norm decay `‖R‖ + ∫_{E ∈ [2m, B]} ‖ν(E)‖ ∂μ_E ≤ C * exp(-c * (|s| + |s'|))`
   on the smaller radius `r / 2` neighborhood. -/

/-- Generic **joint Fréchet derivative** under a Bochner integral for a family of complex-linear
exponents `w ↦ ∫ exp (L p w) • f p ∂μ` where `L : α → W →L[ℂ] ℂ`. -/
private lemma hasFDerivAt_integral_cexp_joint
    {α W V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {U : Set W} (hU : IsOpen U) {w₀ : W} (hw₀ : w₀ ∈ U)
    (L : α → W →L[ℂ] ℂ) (f : α → V) (M M' : α → ℝ)
    (hL_meas : ∀ w : W, AEStronglyMeasurable (fun p => L p w) μ)
    (hL_op_meas : AEStronglyMeasurable L μ)
    (hf_meas : AEStronglyMeasurable f μ)
    (hM_int : Integrable M μ) (hM'_int : Integrable M' μ)
    (hbound : ∀ w ∈ U, ∀ p : α, ‖Complex.exp (L p w) • f p‖ ≤ M p)
    (hbound' : ∀ w ∈ U, ∀ p : α, ‖L p‖ * ‖Complex.exp (L p w) • f p‖ ≤ M' p) :
    HasFDerivAt (fun w : W => ∫ p, Complex.exp (L p w) • f p ∂μ)
      (∫ p, (L p).smulRight (Complex.exp (L p w₀) • f p) ∂μ) w₀ := by
  have hnhds : U ∈ 𝓝 w₀ := hU.mem_nhds hw₀
  let G : W → α → V := fun w p => Complex.exp (L p w) • f p
  let G' : W → α → W →L[ℂ] V := fun w p =>
    (L p).smulRight (Complex.exp (L p w) • f p)
  have hmeas_G : ∀ w : W, AEStronglyMeasurable (G w) μ := fun w =>
    (Complex.continuous_exp.comp_aestronglyMeasurable (hL_meas w)).smul hf_meas
  have hmeas_G' : AEStronglyMeasurable (G' w₀) μ := by
    let smulR : (W →L[ℂ] ℂ) →L[ℂ] V →L[ℂ] (W →L[ℂ] V) :=
      ContinuousLinearMap.smulRightL ℂ W V
    exact smulR.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      (hL_op_meas.prodMk (hmeas_G w₀))
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := G) (F' := G') hnhds
    (Eventually.of_forall hmeas_G)
    (hM_int.mono' (hmeas_G w₀) (Eventually.of_forall (hbound w₀ hw₀)))
    hmeas_G'
    (bound := M')
    (Eventually.of_forall fun p w hw => by
      dsimp only [G']
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact hbound' w hw p)
    hM'_int
    (Eventually.of_forall fun p w _ => by
      have h1 : HasFDerivAt (fun z : W => L p z) (L p) w := (L p).hasFDerivAt
      have h2 : HasFDerivAt (fun z : W => Complex.exp (L p z))
          (Complex.exp (L p w) • L p) w :=
        (Complex.hasDerivAt_exp (L p w)).comp_hasFDerivAt w h1
      have h3 := h2.smul_const (f p)
      convert h3 using 1
      ext dw
      simp [G', ContinuousLinearMap.smulRight_apply, smul_smul, mul_comm])

/-- Generic **joint Fréchet holomorphy** under a Bochner integral for a family of complex-linear
exponents `w ↦ ∫ exp (L p w) • f p ∂μ` where `L : α → W →L[ℂ] ℂ`. -/
private lemma differentiableOn_integral_cexp_joint
    {α W V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {U : Set W} (hU : IsOpen U)
    (L : α → W →L[ℂ] ℂ) (f : α → V) (M M' : α → ℝ)
    (hL_meas : ∀ w : W, AEStronglyMeasurable (fun p => L p w) μ)
    (hL_op_meas : AEStronglyMeasurable L μ)
    (hf_meas : AEStronglyMeasurable f μ)
    (hM_int : Integrable M μ) (hM'_int : Integrable M' μ)
    (hbound : ∀ w ∈ U, ∀ p : α, ‖Complex.exp (L p w) • f p‖ ≤ M p)
    (hbound' : ∀ w ∈ U, ∀ p : α, ‖L p‖ * ‖Complex.exp (L p w) • f p‖ ≤ M' p) :
    DifferentiableOn ℂ (fun w : W => ∫ p, Complex.exp (L p w) • f p ∂μ) U := fun _ hw₀ =>
  (hasFDerivAt_integral_cexp_joint hU hw₀ L f M M' hL_meas hL_op_meas hf_meas hM_int hM'_int
    hbound hbound').differentiableAt.differentiableWithinAt

/-- Integrability of `x ↦ exp (-α * |x|)` on `ℝ` for `α > 0`. -/
private lemma integrable_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : ℝ => Real.exp (-α * |x|)) := by
  have hpos : IntegrableOn (fun x : ℝ => Real.exp (-α * x)) (Ioi (0 : ℝ)) := by
    let F : ℝ → ℝ := fun x => -Real.exp (-α * x) / α
    have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-α * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -α * t) (-α) x := by
        simpa using (hasDerivAt_id x).const_mul (-α)
      have h2 := (h1.exp.neg).div_const α
      have hval : -(Real.exp (-α * x) * -α) / α = Real.exp (-α * x) := by
        rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ (ne_of_gt hα)]
      rw [hval] at h2
      exact h2
    have ht : Tendsto F atTop (nhds 0) := by
      have h1 := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (show -α < 0 by linarith) tendsto_id)
      simpa [F] using (h1.neg).div_const α
    exact integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => (Real.exp_pos _).le) ht
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-α * |x|)) (Ioi (0 : ℝ)) :=
    hpos.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hIic : IntegrableOn (fun x : ℝ => Real.exp (-α * |x|)) (Iic (0 : ℝ)) := by
    have h1 := hIoi.comp_neg
    have hset : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
    rw [hset] at h1
    have h2 : IntegrableOn (fun x : ℝ => Real.exp (-α * |x|)) (Iio (0 : ℝ)) :=
      h1.congr_fun (fun x _ => by simp [abs_neg]) measurableSet_Iio
    exact h2.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- Integrability of `y ↦ exp (-α * norm2 y)` on `Vec2 = ℝ × ℝ` for `α > 0`. -/
private lemma integrable_exp_neg_mul_norm2 {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : Vec2 => Real.exp (-α * norm2 y)) := by
  have h1 := integrable_exp_neg_mul_abs (show 0 < α / 2 by positivity)
  have hprod : Integrable (fun y : Vec2 => Real.exp (-(α / 2) * |y.1|) * Real.exp (-(α / 2) * |y.2|)) :=
    h1.mul_prod h1
  refine hprod.mono' (Continuous.aestronglyMeasurable (by unfold norm2 normSq2 dot2; fun_prop)) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1y : |y.1| ≤ norm2 y := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have h2y : |y.2| ≤ norm2 y := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  nlinarith

/-- Integrability of `x ↦ |x| * exp (-α * |x|)` on `ℝ` for `α > 0`. -/
private lemma integrable_abs_mul_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : ℝ => |x| * Real.exp (-α * |x|)) := by
  have hdom := (integrable_exp_neg_mul_abs (show 0 < α / 2 by positivity)).const_mul (2 / α)
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : (α / 2) * |x| ≤ Real.exp ((α / 2) * |x|) := by linarith [Real.add_one_le_exp ((α / 2) * |x|)]
  have hx_le : |x| ≤ (2 / α) * Real.exp ((α / 2) * |x|) := by
    have h1 := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 / α by positivity)
    have h2 : (2 / α) * ((α / 2) * |x|) = |x| := by field_simp [ne_of_gt hα]
    linarith
  calc |x| * Real.exp (-α * |x|)
      ≤ ((2 / α) * Real.exp ((α / 2) * |x|)) * Real.exp (-α * |x|) :=
        mul_le_mul_of_nonneg_right hx_le (Real.exp_pos _).le
    _ = (2 / α) * (Real.exp ((α / 2) * |x|) * Real.exp (-α * |x|)) := by ring
    _ = (2 / α) * Real.exp (-(α / 2) * |x|) := by rw [← Real.exp_add]; congr 2; ring

/-- Integrability of `y ↦ norm2 y * exp (-α * norm2 y)` on `Vec2` for `α > 0`. -/
private lemma integrable_norm2_mul_exp_neg_mul_norm2 {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : Vec2 => norm2 y * Real.exp (-α * norm2 y)) := by
  have hdom := (integrable_exp_neg_mul_norm2 (show 0 < α / 2 by positivity)).const_mul (2 / α)
  refine hdom.mono' (Continuous.aestronglyMeasurable (by unfold norm2 normSq2 dot2; fun_prop)) ?_
  filter_upwards with y
  have hy0 : 0 ≤ norm2 y := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg hy0 (Real.exp_pos _).le)]
  have hexp : (α / 2) * norm2 y ≤ Real.exp ((α / 2) * norm2 y) := by linarith [Real.add_one_le_exp ((α / 2) * norm2 y)]
  have hy_le : norm2 y ≤ (2 / α) * Real.exp ((α / 2) * norm2 y) := by
    have h1 := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 / α by positivity)
    have h2 : (2 / α) * ((α / 2) * norm2 y) = norm2 y := by field_simp [ne_of_gt hα]
    linarith
  calc norm2 y * Real.exp (-α * norm2 y)
      ≤ ((2 / α) * Real.exp ((α / 2) * norm2 y)) * Real.exp (-α * norm2 y) :=
        mul_le_mul_of_nonneg_right hy_le (Real.exp_pos _).le
    _ = (2 / α) * (Real.exp ((α / 2) * norm2 y) * Real.exp (-α * norm2 y)) := by ring
    _ = (2 / α) * Real.exp (-(α / 2) * norm2 y) := by rw [← Real.exp_add]; congr 2; ring

/-- Key phase-norm bound: `‖exp (i * cdot2 k (ofRealVec2 y))‖ ≤ exp (imNorm2 k * norm2 y)`. -/
private lemma norm_cexp_I_cdot2_le (k : CVec2) (y : Vec2) :
    ‖Complex.exp (Complex.I * cdot2 k (ofRealVec2 y))‖ ≤ Real.exp (imNorm2 k * norm2 y) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : (Complex.I * cdot2 k (ofRealVec2 y)).re = -(k.1.im * y.1 + k.2.im * y.2) := by
    unfold cdot2 ofRealVec2; simp [Complex.mul_re, Complex.add_re]
  rw [hre]
  have hcs_sq : (-(k.1.im * y.1 + k.2.im * y.2)) ^ 2 ≤ normSq2 (k.1.im, k.2.im) * normSq2 y := by
    unfold normSq2 dot2; nlinarith [sq_nonneg (k.1.im * y.2 - k.2.im * y.1)]
  unfold imNorm2 norm2
  rw [← Real.sqrt_mul (by unfold normSq2 dot2; nlinarith)]
  exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs_sq)

/-- Opposite-sign phase-norm bound: `‖exp (-i * cdot2 k' (ofRealVec2 y'))‖ ≤ exp (imNorm2 k' * norm2 y')`. -/
private lemma norm_cexp_neg_I_cdot2_le (k' : CVec2) (y' : Vec2) :
    ‖Complex.exp (-(Complex.I * cdot2 k' (ofRealVec2 y')))‖ ≤ Real.exp (imNorm2 k' * norm2 y') := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : (-(Complex.I * cdot2 k' (ofRealVec2 y'))).re = k'.1.im * y'.1 + k'.2.im * y'.2 := by
    unfold cdot2 ofRealVec2; simp [Complex.mul_re, Complex.add_re]
  rw [hre]
  have hcs_sq : (k'.1.im * y'.1 + k'.2.im * y'.2) ^ 2 ≤ normSq2 (k'.1.im, k'.2.im) * normSq2 y' := by
    unfold normSq2 dot2; nlinarith [sq_nonneg (k'.1.im * y'.2 - k'.2.im * y'.1)]
  unfold imNorm2 norm2
  rw [← Real.sqrt_mul (by unfold normSq2 dot2; nlinarith)]
  exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs_sq)

/-- Banach-space half-line Laplace transform of a decaying exponential:
for `Re z < E` and `v : V`, `∫ T in Ioi 0, Complex.exp ((z - E) * T) • v = (E - z)⁻¹ • v`. -/
theorem sec5_halfline_laplace_cauchy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {z : ℂ} {E : ℝ} (hzE : z.re < E) (v : V) :
    ∫ T in Ioi (0 : ℝ), Complex.exp ((z - (E : ℂ)) * (T : ℂ)) • v = ((E : ℂ) - z)⁻¹ • v := by
  have hre : 0 < ((E : ℂ) - z).re := by simp [hzE]
  have hne : (E : ℂ) - z ≠ 0 := by intro h; rw [h] at hre; simp at hre
  let c : ℂ := (E : ℂ) - z
  have hscalar : ∫ T in Ioi (0 : ℝ), Complex.exp (-(c * (T : ℂ))) = c⁻¹ := by
    let F : ℝ → ℂ := fun T => -Complex.exp (-(c * (T : ℂ))) / c
    have hd : ∀ T ∈ Ici (0 : ℝ), HasDerivAt F (Complex.exp (-(c * (T : ℂ)))) T := by
      intro T _
      have h1 : HasDerivAt (fun x : ℝ => -(c * (x : ℂ))) (-c) T := by
        have h0 := (Complex.ofRealCLM.hasDerivAt (x := T)).const_mul (-c)
        convert h0 using 1
        · ext x; simp [Complex.ofRealCLM_apply]
        · simp [Complex.ofRealCLM_apply]
      have h2 := (h1.cexp.neg).div_const c
      have hval : -(Complex.exp (-(c * (T : ℂ))) * -c) / c = Complex.exp (-(c * (T : ℂ))) := by
        rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ hne]
      rw [hval] at h2
      exact h2
    have hint_real : IntegrableOn (fun T : ℝ => Real.exp (-c.re * T)) (Ioi (0 : ℝ)) :=
      (integrable_exp_neg_mul_abs hre).integrableOn.congr_fun
        (fun T hT => by dsimp only; rw [abs_of_pos hT]) measurableSet_Ioi
    have hint : IntegrableOn (fun T : ℝ => Complex.exp (-(c * (T : ℂ)))) (Ioi (0 : ℝ)) := by
      refine hint_real.mono' (by fun_prop) ?_
      filter_upwards with T
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have htend : Tendsto F atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 := (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (show -c.re < 0 by linarith) tendsto_id)).div_const ‖c‖
      rw [zero_div] at h1
      refine h1.congr (fun T => ?_)
      dsimp only [F]; rw [norm_div, norm_neg, Complex.norm_exp]; simp [Complex.mul_re]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htend
    simp only [F, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero] at hftc
    rw [hftc]; ring
  have hcongr : ∫ T in Ioi (0 : ℝ), Complex.exp ((z - (E : ℂ)) * (T : ℂ)) • v =
      (∫ T in Ioi (0 : ℝ), Complex.exp (-(c * (T : ℂ)))) • v := by
    rw [← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioi (fun T _ => ?_)
    congr 2; dsimp [c]; ring
  rw [hcongr, hscalar]

/-- Continuous `ℂ`-linear phase map `(z, k, k') ↦ z T + i k·y - i k'·y'`. -/
private noncomputable def phaseCLM3 (p : ℝ × Vec2 × Vec2) : (ℂ × CVec2 × CVec2) →L[ℂ] ℂ :=
  ((p.1 : ℂ) • ContinuousLinearMap.fst ℂ ℂ (CVec2 × CVec2)) +
  ((Complex.I * (p.2.1.1 : ℂ)) •
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp ((ContinuousLinearMap.fst ℂ CVec2 CVec2).comp
      (ContinuousLinearMap.snd ℂ ℂ (CVec2 × CVec2))))) +
  ((Complex.I * (p.2.1.2 : ℂ)) •
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp ((ContinuousLinearMap.fst ℂ CVec2 CVec2).comp
      (ContinuousLinearMap.snd ℂ ℂ (CVec2 × CVec2))))) -
  ((Complex.I * (p.2.2.1 : ℂ)) •
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp ((ContinuousLinearMap.snd ℂ CVec2 CVec2).comp
      (ContinuousLinearMap.snd ℂ ℂ (CVec2 × CVec2))))) -
  ((Complex.I * (p.2.2.2 : ℂ)) •
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp ((ContinuousLinearMap.snd ℂ CVec2 CVec2).comp
      (ContinuousLinearMap.snd ℂ ℂ (CVec2 × CVec2)))))

/-- Continuous `ℂ`-linear phase map `(k, k') ↦ i k·y - i k'·y'`. -/
private noncomputable def phaseCLM2 (p : Vec2 × Vec2) : (CVec2 × CVec2) →L[ℂ] ℂ :=
  ((Complex.I * (p.1.1 : ℂ)) • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))) +
  ((Complex.I * (p.1.2 : ℂ)) • ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))) -
  ((Complex.I * (p.2.1 : ℂ)) • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2))) -
  ((Complex.I * (p.2.2 : ℂ)) • ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2)))

private lemma phaseCLM3_apply (p : ℝ × Vec2 × Vec2) (w : ℂ × CVec2 × CVec2) :
    phaseCLM3 p w = w.1 * (p.1 : ℂ) + Complex.I * cdot2 w.2.1 (ofRealVec2 p.2.1) -
      Complex.I * cdot2 w.2.2 (ofRealVec2 p.2.2) := by
  change (p.1 : ℂ) * w.1 + (Complex.I * (p.2.1.1 : ℂ)) * w.2.1.1 +
      (Complex.I * (p.2.1.2 : ℂ)) * w.2.1.2 - (Complex.I * (p.2.2.1 : ℂ)) * w.2.2.1 -
      (Complex.I * (p.2.2.2 : ℂ)) * w.2.2.2 = _
  unfold cdot2 ofRealVec2
  ring

private lemma phaseCLM2_apply (p : Vec2 × Vec2) (w : CVec2 × CVec2) :
    phaseCLM2 p w = Complex.I * cdot2 w.1 (ofRealVec2 p.1) - Complex.I * cdot2 w.2 (ofRealVec2 p.2) := by
  change (Complex.I * (p.1.1 : ℂ)) * w.1.1 + (Complex.I * (p.1.2 : ℂ)) * w.1.2 -
      (Complex.I * (p.2.1 : ℂ)) * w.2.1 - (Complex.I * (p.2.2 : ℂ)) * w.2.2 = _
  unfold cdot2 ofRealVec2
  ring

private lemma norm_phaseCLM3_le (p : ℝ × Vec2 × Vec2) :
    ‖phaseCLM3 p‖ ≤ |p.1| + 2 * norm2 p.2.1 + 2 * norm2 p.2.2 := by
  have hnn : 0 ≤ |p.1| + 2 * norm2 p.2.1 + 2 * norm2 p.2.2 := by
    have h1 : 0 ≤ norm2 p.2.1 := Real.sqrt_nonneg _
    have h2 : 0 ≤ norm2 p.2.2 := Real.sqrt_nonneg _
    linarith [abs_nonneg p.1]
  refine ContinuousLinearMap.opNorm_le_bound _ hnn (fun w => ?_)
  rw [phaseCLM3_apply]
  have hw1 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  have hw21 : ‖w.2.1.1‖ ≤ ‖w‖ := le_trans (norm_fst_le _) (le_trans (norm_fst_le _) (norm_snd_le w))
  have hw22 : ‖w.2.1.2‖ ≤ ‖w‖ := le_trans (norm_snd_le _) (le_trans (norm_fst_le _) (norm_snd_le w))
  have hw31 : ‖w.2.2.1‖ ≤ ‖w‖ := le_trans (norm_fst_le _) (le_trans (norm_snd_le _) (norm_snd_le w))
  have hw32 : ‖w.2.2.2‖ ≤ ‖w‖ := le_trans (norm_snd_le _) (le_trans (norm_snd_le _) (norm_snd_le w))
  have hc : ∀ y : Vec2, |y.1| ≤ norm2 y ∧ |y.2| ≤ norm2 y := fun y => by
    unfold norm2 normSq2 dot2
    exact ⟨by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith),
           by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)⟩
  unfold cdot2 ofRealVec2
  have htri : ‖w.1 * (p.1 : ℂ) + Complex.I * (w.2.1.1 * (p.2.1.1 : ℂ) + w.2.1.2 * (p.2.1.2 : ℂ)) -
      Complex.I * (w.2.2.1 * (p.2.2.1 : ℂ) + w.2.2.2 * (p.2.2.2 : ℂ))‖ ≤
      ‖w.1 * (p.1 : ℂ)‖ + ‖w.2.1.1 * (p.2.1.1 : ℂ)‖ + ‖w.2.1.2 * (p.2.1.2 : ℂ)‖ +
      ‖w.2.2.1 * (p.2.2.1 : ℂ)‖ + ‖w.2.2.2 * (p.2.2.2 : ℂ)‖ := by
    calc _ ≤ ‖w.1 * (p.1 : ℂ) + Complex.I * (w.2.1.1 * (p.2.1.1 : ℂ) + w.2.1.2 * (p.2.1.2 : ℂ))‖ +
          ‖Complex.I * (w.2.2.1 * (p.2.2.1 : ℂ) + w.2.2.2 * (p.2.2.2 : ℂ))‖ := norm_sub_le _ _
      _ ≤ ‖w.1 * (p.1 : ℂ)‖ + ‖Complex.I * (w.2.1.1 * (p.2.1.1 : ℂ) + w.2.1.2 * (p.2.1.2 : ℂ))‖ +
          ‖Complex.I * (w.2.2.1 * (p.2.2.1 : ℂ) + w.2.2.2 * (p.2.2.2 : ℂ))‖ := by gcongr; exact norm_add_le _ _
      _ = ‖w.1 * (p.1 : ℂ)‖ + ‖w.2.1.1 * (p.2.1.1 : ℂ) + w.2.1.2 * (p.2.1.2 : ℂ)‖ +
          ‖w.2.2.1 * (p.2.2.1 : ℂ) + w.2.2.2 * (p.2.2.2 : ℂ)‖ := by simp
      _ ≤ ‖w.1 * (p.1 : ℂ)‖ + (‖w.2.1.1 * (p.2.1.1 : ℂ)‖ + ‖w.2.1.2 * (p.2.1.2 : ℂ)‖) +
          (‖w.2.2.1 * (p.2.2.1 : ℂ)‖ + ‖w.2.2.2 * (p.2.2.2 : ℂ)‖) := by gcongr <;> exact norm_add_le _ _
      _ = _ := by ring
  calc _ ≤ ‖w.1 * (p.1 : ℂ)‖ + ‖w.2.1.1 * (p.2.1.1 : ℂ)‖ + ‖w.2.1.2 * (p.2.1.2 : ℂ)‖ +
        ‖w.2.2.1 * (p.2.2.1 : ℂ)‖ + ‖w.2.2.2 * (p.2.2.2 : ℂ)‖ := htri
    _ = ‖w.1‖ * |p.1| + ‖w.2.1.1‖ * |p.2.1.1| + ‖w.2.1.2‖ * |p.2.1.2| +
        ‖w.2.2.1‖ * |p.2.2.1| + ‖w.2.2.2‖ * |p.2.2.2| := by simp [Complex.norm_real]
    _ ≤ ‖w‖ * |p.1| + ‖w‖ * norm2 p.2.1 + ‖w‖ * norm2 p.2.1 + ‖w‖ * norm2 p.2.2 + ‖w‖ * norm2 p.2.2 := by
        have h1 := hc p.2.1; have h2 := hc p.2.2
        gcongr
        · exact h1.1
        · exact h1.2
        · exact h2.1
        · exact h2.2
    _ = (|p.1| + 2 * norm2 p.2.1 + 2 * norm2 p.2.2) * ‖w‖ := by ring

private lemma norm_phaseCLM2_le (p : Vec2 × Vec2) :
    ‖phaseCLM2 p‖ ≤ 2 * norm2 p.1 + 2 * norm2 p.2 := by
  have hnn : 0 ≤ 2 * norm2 p.1 + 2 * norm2 p.2 := by
    have h1 : 0 ≤ norm2 p.1 := Real.sqrt_nonneg _
    have h2 : 0 ≤ norm2 p.2 := Real.sqrt_nonneg _
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ hnn (fun w => ?_)
  rw [phaseCLM2_apply]
  have hw11 : ‖w.1.1‖ ≤ ‖w‖ := le_trans (norm_fst_le _) (norm_fst_le w)
  have hw12 : ‖w.1.2‖ ≤ ‖w‖ := le_trans (norm_snd_le _) (norm_fst_le w)
  have hw21 : ‖w.2.1‖ ≤ ‖w‖ := le_trans (norm_fst_le _) (norm_snd_le w)
  have hw22 : ‖w.2.2‖ ≤ ‖w‖ := le_trans (norm_snd_le _) (norm_snd_le w)
  have hc : ∀ y : Vec2, |y.1| ≤ norm2 y ∧ |y.2| ≤ norm2 y := fun y => by
    unfold norm2 normSq2 dot2
    exact ⟨by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith),
           by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)⟩
  unfold cdot2 ofRealVec2
  have htri : ‖Complex.I * (w.1.1 * (p.1.1 : ℂ) + w.1.2 * (p.1.2 : ℂ)) -
      Complex.I * (w.2.1 * (p.2.1 : ℂ) + w.2.2 * (p.2.2 : ℂ))‖ ≤
      ‖w.1.1 * (p.1.1 : ℂ)‖ + ‖w.1.2 * (p.1.2 : ℂ)‖ + ‖w.2.1 * (p.2.1 : ℂ)‖ + ‖w.2.2 * (p.2.2 : ℂ)‖ := by
    calc _ ≤ ‖Complex.I * (w.1.1 * (p.1.1 : ℂ) + w.1.2 * (p.1.2 : ℂ))‖ +
          ‖Complex.I * (w.2.1 * (p.2.1 : ℂ) + w.2.2 * (p.2.2 : ℂ))‖ := norm_sub_le _ _
      _ = ‖w.1.1 * (p.1.1 : ℂ) + w.1.2 * (p.1.2 : ℂ)‖ +
          ‖w.2.1 * (p.2.1 : ℂ) + w.2.2 * (p.2.2 : ℂ)‖ := by simp
      _ ≤ (‖w.1.1 * (p.1.1 : ℂ)‖ + ‖w.1.2 * (p.1.2 : ℂ)‖) +
          (‖w.2.1 * (p.2.1 : ℂ)‖ + ‖w.2.2 * (p.2.2 : ℂ)‖) := by gcongr <;> exact norm_add_le _ _
      _ = _ := by ring
  calc _ ≤ ‖w.1.1 * (p.1.1 : ℂ)‖ + ‖w.1.2 * (p.1.2 : ℂ)‖ + ‖w.2.1 * (p.2.1 : ℂ)‖ + ‖w.2.2 * (p.2.2 : ℂ)‖ := htri
    _ = ‖w.1.1‖ * |p.1.1| + ‖w.1.2‖ * |p.1.2| + ‖w.2.1‖ * |p.2.1| + ‖w.2.2‖ * |p.2.2| := by simp [Complex.norm_real]
    _ ≤ ‖w‖ * norm2 p.1 + ‖w‖ * norm2 p.1 + ‖w‖ * norm2 p.2 + ‖w‖ * norm2 p.2 := by
        have h1 := hc p.1; have h2 := hc p.2
        gcongr
        · exact h1.1
        · exact h1.2
        · exact h2.1
        · exact h2.2
    _ = (2 * norm2 p.1 + 2 * norm2 p.2) * ‖w‖ := by ring

/-- Section 5 (joint Fréchet Laplace–Fourier holomorphy, general-measure Cauchy integral identity,
and uniform exponential norm decay):
Works for ANY finite Borel energy measure `μ_E` on `[2m, B]` (covering point masses, discrete
mass shells, and continuous spectra alike) and ANY complex Banach space `V`. -/
theorem sec5_laplace_fourier_from_decay
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (m B : ℝ) (hm : 0 < m) (_hB : 2 * m < B)
    (μ_E : Measure ℝ) [IsFiniteMeasure μ_E]
    (D_T : ℝ → ℝ → Vec2 → ℝ → Vec2 → V)
    (mu : ℝ → ℝ → Vec2 → ℝ → Vec2 → V)
    (hD_meas : ∀ s s' : ℝ, AEStronglyMeasurable (fun p : ℝ × Vec2 × Vec2 => D_T p.1 s p.2.1 s' p.2.2) volume)
    (hmu_meas : ∀ s s' : ℝ, AEStronglyMeasurable (fun q : ℝ × Vec2 × Vec2 => mu q.1 s q.2.1 s' q.2.2)
      ((μ_E.restrict (Icc (2 * m) B)).prod volume))
    (hmu_meas_E : ∀ E s s' : ℝ, AEStronglyMeasurable (fun p : Vec2 × Vec2 => mu E s p.1 s' p.2) volume)
    (C_μ c_W : ℝ) (hCμ : 0 < C_μ) (hcW : 0 < c_W)
    (hmu_bound : ∀ E ∈ Icc (2 * m) B, ∀ s s' : ℝ, ∀ y y' : Vec2,
      ‖mu E s y s' y'‖ ≤ C_μ * Real.exp (-c_W * (|s| + |s'| + norm2 y + norm2 y')))
    (C_D ε : ℝ) (hCD : 0 < C_D) (hε : 0 < ε)
    (hD_pos_bound : ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
      ‖D_T T s y s' y'‖ ≤ C_D * Real.exp (-(2 * m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y')))
    (C_neg ρ_neg : ℝ) (_hCneg : 0 < C_neg) (hρ_pos : 0 < ρ_neg) (hρ_lt : ρ_neg < m)
    (hD_neg_bound : ∀ T s s' : ℝ, ∀ y y' : Vec2, T < 0 →
      ‖D_T T s y s' y'‖ ≤ C_neg * Real.exp (m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y'))) :
    let r : ℝ := min (min (ε / 2) (c_W / 2)) (min (ρ_neg / 2) (m / 2))
    0 < r ∧
    -- (1) Joint Fréchet holomorphy of `R` in `(z, k, k')` on `‖z - 2m‖ < r ∧ imNorm2 k < r ∧ imNorm2 k' < r`
    (∀ s s' : ℝ,
      DifferentiableOn ℂ (fun w : ℂ × CVec2 × CVec2 => laplaceRemainder D_T w.1 s w.2.1 s' w.2.2)
        { w : ℂ × CVec2 × CVec2 | ‖w.1 - (2 * m : ℂ)‖ < r ∧ imNorm2 w.2.1 < r ∧ imNorm2 w.2.2 < r }) ∧
    -- (2) Joint Fréchet holomorphy of `ν(E)` in `(k, k')` on `imNorm2 k < r ∧ imNorm2 k' < r`
    (∀ E ∈ Icc (2 * m) B, ∀ s s' : ℝ,
      DifferentiableOn ℂ (fun w : CVec2 × CVec2 => fourierSpectral mu E s w.1 s' w.2)
        { w : CVec2 × CVec2 | imNorm2 w.1 < r ∧ imNorm2 w.2 < r }) ∧
    -- (3) Exact half-line Laplace–Cauchy identity for `Re z < 2m` and arbitrary finite measure `μ_E`
    (∀ z : ℂ, ∀ s s' : ℝ, ∀ k k' : CVec2, z.re < 2 * m → imNorm2 k < r → imNorm2 k' < r →
      (∫ T in Ioi (0 : ℝ), Complex.exp (z * (T : ℂ)) •
        ∫ E in Icc (2 * m) B, Complex.exp (-((T * E : ℝ) : ℂ)) • fourierSpectral mu E s k s' k' ∂μ_E) =
      cauchySpectral m B μ_E mu z s k s' k') ∧
    -- (4) Uniform exponential norm decay on radius `r / 2`
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ z : ℂ, ∀ s s' : ℝ, ∀ k k' : CVec2,
        ‖z - (2 * m : ℂ)‖ < r / 2 → imNorm2 k < r / 2 → imNorm2 k' < r / 2 →
        ‖laplaceRemainder D_T z s k s' k'‖ +
          ∫ E in Icc (2 * m) B, ‖fourierSpectral mu E s k s' k'‖ ∂μ_E ≤
          C * Real.exp (-c * (|s| + |s'|))) := by
  intro r
  have hr_pos : 0 < r := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hr_ε : r ≤ ε / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr_cW : r ≤ c_W / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr_ρ : r ≤ ρ_neg / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_m : r ≤ m / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  let C_tot : ℝ := max C_D C_neg
  have hCtot_pos : 0 < C_tot := lt_of_lt_of_le hCD (le_max_left _ _)
  have hD_dom : ∀ z : ℂ, ∀ s s' : ℝ, ∀ k k' : CVec2,
      ‖z - (2 * m : ℂ)‖ ≤ r → imNorm2 k ≤ r → imNorm2 k' ≤ r →
      ∀ p : ℝ × Vec2 × Vec2,
        ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
            Complex.I * cdot2 k' (ofRealVec2 p.2.2)) • D_T p.1 s p.2.1 s' p.2.2‖ ≤
        C_tot * Real.exp (-r * (|s| + |s'|)) *
          (Real.exp (-r * |p.1|) * Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2)) := by
    intro z s s' k k' hz hk hk' ⟨T, y, y'⟩
    dsimp only
    rw [norm_smul, show z * (T : ℂ) + Complex.I * cdot2 k (ofRealVec2 y) - Complex.I * cdot2 k' (ofRealVec2 y') =
      (z * (T : ℂ) + Complex.I * cdot2 k (ofRealVec2 y)) + -(Complex.I * cdot2 k' (ofRealVec2 y')) by ring,
      Complex.exp_add, Complex.exp_add, norm_mul, norm_mul, Complex.norm_exp]
    have hre_z : |z.re - 2 * m| ≤ r := by
      have := Complex.abs_re_le_norm (z - (2 * m : ℂ))
      simpa [Complex.sub_re] using le_trans this hz
    have hre_zT : (z * (T : ℂ)).re = z.re * T := by simp [Complex.mul_re]
    rw [hre_zT]
    have hky := norm_cexp_I_cdot2_le k y
    have hky' := norm_cexp_neg_I_cdot2_le k' y'
    have hy0 : 0 ≤ norm2 y := Real.sqrt_nonneg _
    have hy'0 : 0 ≤ norm2 y' := Real.sqrt_nonneg _
    have hs0 : 0 ≤ |s| + |s'| := add_nonneg (abs_nonneg s) (abs_nonneg s')
    have hphase : Real.exp (z.re * T) * ‖Complex.exp (Complex.I * cdot2 k (ofRealVec2 y))‖ *
        ‖Complex.exp (-(Complex.I * cdot2 k' (ofRealVec2 y')))‖ ≤
        Real.exp (z.re * T + r * norm2 y + r * norm2 y') := by
      calc _ ≤ Real.exp (z.re * T) * Real.exp (imNorm2 k * norm2 y) * Real.exp (imNorm2 k' * norm2 y') := by gcongr
        _ ≤ Real.exp (z.re * T) * Real.exp (r * norm2 y) * Real.exp (r * norm2 y') := by gcongr
        _ = Real.exp (z.re * T + r * norm2 y + r * norm2 y') := by rw [← Real.exp_add, ← Real.exp_add]
    rcases le_or_gt 0 T with hT0 | hTneg
    · have hDT := hD_pos_bound T s s' y y' hT0
      have hexp_le : z.re * T + r * norm2 y + r * norm2 y' +
          (-(2 * m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y')) ≤
          -r * (|s| + |s'|) + (-r * |T| + -r * norm2 y + -r * norm2 y') := by
        rw [abs_of_nonneg hT0]; nlinarith [(abs_le.mp hre_z).2, hr_ε, hy0, hy'0, hs0, hT0]
      calc _ ≤ Real.exp (z.re * T + r * norm2 y + r * norm2 y') *
            (C_D * Real.exp (-(2 * m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y'))) :=
            mul_le_mul hphase hDT (norm_nonneg _) (Real.exp_pos _).le
        _ = C_D * (Real.exp (z.re * T + r * norm2 y + r * norm2 y') *
            Real.exp (-(2 * m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y'))) := by ring
        _ ≤ C_tot * (Real.exp (z.re * T + r * norm2 y + r * norm2 y') *
            Real.exp (-(2 * m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y'))) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = C_tot * Real.exp (z.re * T + r * norm2 y + r * norm2 y' +
            (-(2 * m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y'))) := by rw [← Real.exp_add]
        _ ≤ C_tot * Real.exp (-r * (|s| + |s'|) + (-r * |T| + -r * norm2 y + -r * norm2 y')) := by gcongr
        _ = C_tot * Real.exp (-r * (|s| + |s'|)) *
            (Real.exp (-r * |T|) * Real.exp (-r * norm2 y) * Real.exp (-r * norm2 y')) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
    · have hDT := hD_neg_bound T s s' y y' hTneg
      have hexp_le : z.re * T + r * norm2 y + r * norm2 y' +
          (m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y')) ≤
          -r * (|s| + |s'|) + (-r * |T| + -r * norm2 y + -r * norm2 y') := by
        rw [abs_of_neg hTneg]
        have hcoeff_T : r ≤ z.re + m := by linarith [(abs_le.mp hre_z).1, hr_m]
        have hT_ineq : (z.re + m) * T ≤ r * T := mul_le_mul_of_nonpos_right hcoeff_T hTneg.le
        nlinarith [hr_ρ, hy0, hy'0, hs0, hT_ineq]
      calc _ ≤ Real.exp (z.re * T + r * norm2 y + r * norm2 y') *
            (C_neg * Real.exp (m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y'))) :=
            mul_le_mul hphase hDT (norm_nonneg _) (Real.exp_pos _).le
        _ = C_neg * (Real.exp (z.re * T + r * norm2 y + r * norm2 y') *
            Real.exp (m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y'))) := by ring
        _ ≤ C_tot * (Real.exp (z.re * T + r * norm2 y + r * norm2 y') *
            Real.exp (m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y'))) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = C_tot * Real.exp (z.re * T + r * norm2 y + r * norm2 y' +
            (m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y'))) := by rw [← Real.exp_add]
        _ ≤ C_tot * Real.exp (-r * (|s| + |s'|) + (-r * |T| + -r * norm2 y + -r * norm2 y')) := by gcongr
        _ = C_tot * Real.exp (-r * (|s| + |s'|)) *
            (Real.exp (-r * |T|) * Real.exp (-r * norm2 y) * Real.exp (-r * norm2 y')) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
  have hmu_dom : ∀ E ∈ Icc (2 * m) B, ∀ s s' : ℝ, ∀ k k' : CVec2,
      imNorm2 k ≤ r → imNorm2 k' ≤ r →
      ∀ p : Vec2 × Vec2,
        ‖Complex.exp (Complex.I * cdot2 k (ofRealVec2 p.1) -
            Complex.I * cdot2 k' (ofRealVec2 p.2)) • mu E s p.1 s' p.2‖ ≤
        C_μ * Real.exp (-r * (|s| + |s'|)) *
          (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2)) := by
    intro E hE s s' k k' hk hk' ⟨y, y'⟩
    dsimp only
    rw [norm_smul, sub_eq_add_neg, Complex.exp_add, norm_mul]
    have hky := norm_cexp_I_cdot2_le k y
    have hky' := norm_cexp_neg_I_cdot2_le k' y'
    have hy0 : 0 ≤ norm2 y := Real.sqrt_nonneg _
    have hy'0 : 0 ≤ norm2 y' := Real.sqrt_nonneg _
    have hs0 : 0 ≤ |s| + |s'| := add_nonneg (abs_nonneg s) (abs_nonneg s')
    have hphase : ‖Complex.exp (Complex.I * cdot2 k (ofRealVec2 y))‖ *
        ‖Complex.exp (-(Complex.I * cdot2 k' (ofRealVec2 y')))‖ ≤
        Real.exp (r * norm2 y + r * norm2 y') := by
      calc _ ≤ Real.exp (imNorm2 k * norm2 y) * Real.exp (imNorm2 k' * norm2 y') := by gcongr
        _ ≤ Real.exp (r * norm2 y) * Real.exp (r * norm2 y') := by gcongr
        _ = Real.exp (r * norm2 y + r * norm2 y') := (Real.exp_add _ _).symm
    have hmu := hmu_bound E hE s s' y y'
    have hexp_le : r * norm2 y + r * norm2 y' + (-c_W * (|s| + |s'| + norm2 y + norm2 y')) ≤
        -r * (|s| + |s'|) + (-r * norm2 y + -r * norm2 y') := by nlinarith [hr_cW, hy0, hy'0, hs0]
    calc _ ≤ Real.exp (r * norm2 y + r * norm2 y') *
          (C_μ * Real.exp (-c_W * (|s| + |s'| + norm2 y + norm2 y'))) :=
          mul_le_mul hphase hmu (norm_nonneg _) (Real.exp_pos _).le
      _ = C_μ * (Real.exp (r * norm2 y + r * norm2 y') *
          Real.exp (-c_W * (|s| + |s'| + norm2 y + norm2 y'))) := by ring
      _ = C_μ * Real.exp (r * norm2 y + r * norm2 y' + (-c_W * (|s| + |s'| + norm2 y + norm2 y'))) := by
          rw [← Real.exp_add]
      _ ≤ C_μ * Real.exp (-r * (|s| + |s'|) + (-r * norm2 y + -r * norm2 y')) := by gcongr
      _ = C_μ * Real.exp (-r * (|s| + |s'|)) * (Real.exp (-r * norm2 y) * Real.exp (-r * norm2 y')) := by
          rw [Real.exp_add, Real.exp_add]; ring
  have hint_prod2 : Integrable (fun p : Vec2 × Vec2 =>
      Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2)) :=
    (integrable_exp_neg_mul_norm2 hr_pos).mul_prod (integrable_exp_neg_mul_norm2 hr_pos)
  have hint_prod2_w : Integrable (fun p : Vec2 × Vec2 =>
      (2 * norm2 p.1 + 2 * norm2 p.2) * (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2))) := by
    have h1 : Integrable (fun p : Vec2 × Vec2 =>
        2 * norm2 p.1 * (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2))) :=
      (((integrable_norm2_mul_exp_neg_mul_norm2 hr_pos).const_mul 2).mul_prod (integrable_exp_neg_mul_norm2 hr_pos)).congr
        (Eventually.of_forall fun p => by ring)
    have h2 : Integrable (fun p : Vec2 × Vec2 =>
        2 * norm2 p.2 * (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2))) :=
      ((integrable_exp_neg_mul_norm2 hr_pos).mul_prod ((integrable_norm2_mul_exp_neg_mul_norm2 hr_pos).const_mul 2)).congr
        (Eventually.of_forall fun p => by ring)
    exact (h1.add h2).congr (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)
  have hint_prod3 : Integrable (fun p : ℝ × Vec2 × Vec2 =>
      Real.exp (-r * |p.1|) * Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2)) :=
    ((integrable_exp_neg_mul_abs hr_pos).mul_prod hint_prod2).congr
      (Eventually.of_forall fun p => (mul_assoc _ _ _).symm)
  have hint_prod3_w : Integrable (fun p : ℝ × Vec2 × Vec2 =>
      (|p.1| + 2 * norm2 p.2.1 + 2 * norm2 p.2.2) *
        (Real.exp (-r * |p.1|) * Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2))) := by
    have hT : Integrable (fun p : ℝ × Vec2 × Vec2 =>
        |p.1| * (Real.exp (-r * |p.1|) * Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2))) :=
      ((integrable_abs_mul_exp_neg_mul_abs hr_pos).mul_prod hint_prod2).congr
        (Eventually.of_forall fun p => by dsimp only; ring)
    have hY : Integrable (fun p : ℝ × Vec2 × Vec2 =>
        (2 * norm2 p.2.1 + 2 * norm2 p.2.2) *
          (Real.exp (-r * |p.1|) * Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2))) :=
      ((integrable_exp_neg_mul_abs hr_pos).mul_prod hint_prod2_w).congr
        (Eventually.of_forall fun p => by dsimp only; ring)
    exact (hT.add hY).congr (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)
  have hcont_imNorm2 : Continuous imNorm2 := by unfold imNorm2 norm2 normSq2 dot2; fun_prop
  refine ⟨hr_pos, ?_, ?_, ?_, ?_⟩
  · -- (1) Joint Fréchet holomorphy of `laplaceRemainder` in `(z, k, k')`
    intro s s'
    have hU : IsOpen { w : ℂ × CVec2 × CVec2 | ‖w.1 - (2 * m : ℂ)‖ < r ∧ imNorm2 w.2.1 < r ∧ imNorm2 w.2.2 < r } :=
      (isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_const)) continuous_const).inter
        ((isOpen_lt (hcont_imNorm2.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
          (isOpen_lt (hcont_imNorm2.comp (continuous_snd.comp continuous_snd)) continuous_const))
    have hL3_cont : Continuous phaseCLM3 := by
      unfold phaseCLM3
      fun_prop
    refine (differentiableOn_integral_cexp_joint hU phaseCLM3 (fun p => D_T p.1 s p.2.1 s' p.2.2)
      (fun p => C_tot * Real.exp (-r * (|s| + |s'|)) *
        (Real.exp (-r * |p.1|) * Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2)))
      (fun p => C_tot * Real.exp (-r * (|s| + |s'|)) *
        ((|p.1| + 2 * norm2 p.2.1 + 2 * norm2 p.2.2) *
          (Real.exp (-r * |p.1|) * Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2))))
      (fun w => ((ContinuousLinearMap.apply ℂ ℂ w).continuous.comp hL3_cont).aestronglyMeasurable)
      hL3_cont.aestronglyMeasurable (hD_meas s s')
      (hint_prod3.const_mul _) (hint_prod3_w.const_mul _)
      (fun w hw p => by rw [phaseCLM3_apply]; exact hD_dom w.1 s s' w.2.1 w.2.2 hw.1.le hw.2.1.le hw.2.2.le p)
      (fun w hw p => by
        rw [phaseCLM3_apply]
        have h1 := norm_phaseCLM3_le p
        have h2 := hD_dom w.1 s s' w.2.1 w.2.2 hw.1.le hw.2.1.le hw.2.2.le p
        have hnn : 0 ≤ |p.1| + 2 * norm2 p.2.1 + 2 * norm2 p.2.2 := by
          have := Real.sqrt_nonneg (normSq2 p.2.1); have := Real.sqrt_nonneg (normSq2 p.2.2)
          change 0 ≤ |p.1| + 2 * Real.sqrt (normSq2 p.2.1) + 2 * Real.sqrt (normSq2 p.2.2)
          linarith [abs_nonneg p.1]
        have h3 := mul_le_mul h1 h2 (norm_nonneg _) hnn
        linarith)).congr (fun w _ => by
          unfold laplaceRemainder; congr 1; ext p; rw [phaseCLM3_apply])
  · -- (2) Joint Fréchet holomorphy of `fourierSpectral` in `(k, k')`
    intro E hE s s'
    have hU : IsOpen { w : CVec2 × CVec2 | imNorm2 w.1 < r ∧ imNorm2 w.2 < r } :=
      (isOpen_lt (hcont_imNorm2.comp continuous_fst) continuous_const).inter
        (isOpen_lt (hcont_imNorm2.comp continuous_snd) continuous_const)
    have hL2_cont : Continuous phaseCLM2 := by
      unfold phaseCLM2
      fun_prop
    refine (differentiableOn_integral_cexp_joint hU phaseCLM2 (fun p => mu E s p.1 s' p.2)
      (fun p => C_μ * Real.exp (-r * (|s| + |s'|)) * (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2)))
      (fun p => C_μ * Real.exp (-r * (|s| + |s'|)) *
        ((2 * norm2 p.1 + 2 * norm2 p.2) * (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2))))
      (fun w => ((ContinuousLinearMap.apply ℂ ℂ w).continuous.comp hL2_cont).aestronglyMeasurable)
      hL2_cont.aestronglyMeasurable (hmu_meas_E E s s')
      (hint_prod2.const_mul _) (hint_prod2_w.const_mul _)
      (fun w hw p => by rw [phaseCLM2_apply]; exact hmu_dom E hE s s' w.1 w.2 hw.1.le hw.2.le p)
      (fun w hw p => by
        rw [phaseCLM2_apply]
        have h1 := norm_phaseCLM2_le p
        have h2 := hmu_dom E hE s s' w.1 w.2 hw.1.le hw.2.le p
        have hnn : 0 ≤ 2 * norm2 p.1 + 2 * norm2 p.2 := by
          have := Real.sqrt_nonneg (normSq2 p.1); have := Real.sqrt_nonneg (normSq2 p.2)
          change 0 ≤ 2 * Real.sqrt (normSq2 p.1) + 2 * Real.sqrt (normSq2 p.2)
          linarith
        have h3 := mul_le_mul h1 h2 (norm_nonneg _) hnn
        linarith)).congr (fun w _ => by
          unfold fourierSpectral; congr 1; ext p; rw [phaseCLM2_apply])
  · -- (3) Exact half-line Laplace–Cauchy identity for arbitrary finite measure `μ_E`
    intro z s s' k k' hzre hk hk'
    let Mν : ℝ := C_μ * Real.exp (-r * (|s| + |s'|)) *
      ∫ p : Vec2 × Vec2, Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2)
    have hν_bound : ∀ E ∈ Icc (2 * m) B, ‖fourierSpectral mu E s k s' k'‖ ≤ Mν := by
      intro E hE
      unfold fourierSpectral
      have hmeas_E : AEStronglyMeasurable (fun p : Vec2 × Vec2 =>
          Complex.exp (Complex.I * cdot2 k (ofRealVec2 p.1) -
            Complex.I * cdot2 k' (ofRealVec2 p.2)) • mu E s p.1 s' p.2) volume :=
        (Continuous.aestronglyMeasurable (by unfold cdot2 ofRealVec2; fun_prop)).smul (hmu_meas_E E s s')
      have hint_E := (hint_prod2.const_mul (C_μ * Real.exp (-r * (|s| + |s'|)))).mono' hmeas_E
        (Eventually.of_forall fun p => hmu_dom E hE s s' k k' hk.le hk'.le p)
      calc ‖∫ p : Vec2 × Vec2, Complex.exp (Complex.I * cdot2 k (ofRealVec2 p.1) -
              Complex.I * cdot2 k' (ofRealVec2 p.2)) • mu E s p.1 s' p.2‖
          ≤ ∫ p : Vec2 × Vec2, ‖Complex.exp (Complex.I * cdot2 k (ofRealVec2 p.1) -
              Complex.I * cdot2 k' (ofRealVec2 p.2)) • mu E s p.1 s' p.2‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ p : Vec2 × Vec2, C_μ * Real.exp (-r * (|s| + |s'|)) *
              (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2)) :=
            integral_mono hint_E.norm (hint_prod2.const_mul _) (hmu_dom E hE s s' k k' hk.le hk'.le)
        _ = Mν := integral_const_mul _ _
    have hν_meas : AEStronglyMeasurable (fun E : ℝ => fourierSpectral mu E s k s' k')
        (μ_E.restrict (Icc (2 * m) B)) := by
      have hph : Continuous (fun q : ℝ × Vec2 × Vec2 =>
          Complex.exp (Complex.I * cdot2 k (ofRealVec2 q.2.1) -
            Complex.I * cdot2 k' (ofRealVec2 q.2.2))) := by unfold cdot2 ofRealVec2; fun_prop
      exact (hph.aestronglyMeasurable.smul (hmu_meas s s')).integral_prod_right'
    have hjoint_int : Integrable (fun q : ℝ × ℝ =>
        Complex.exp ((z - (q.2 : ℂ)) * (q.1 : ℂ)) • fourierSpectral mu q.2 s k s' k')
        ((volume.restrict (Ioi (0 : ℝ))).prod (μ_E.restrict (Icc (2 * m) B))) := by
      have hT_int : IntegrableOn (fun T : ℝ => Real.exp (-(2 * m - z.re) * T)) (Ioi (0 : ℝ)) :=
        (integrable_exp_neg_mul_abs (show 0 < 2 * m - z.re by linarith)).integrableOn.congr_fun
          (fun T hT => by dsimp only; rw [abs_of_pos hT]) measurableSet_Ioi
      have hdom : Integrable (fun q : ℝ × ℝ => Real.exp (-(2 * m - z.re) * q.1) * Mν)
          ((volume.restrict (Ioi (0 : ℝ))).prod (μ_E.restrict (Icc (2 * m) B))) :=
        hT_int.mul_prod (integrableOn_const (hs := (measure_lt_top μ_E _).ne))
      refine hdom.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).smul hν_meas.comp_snd) ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Icc)] with q hq
      rw [norm_smul, Complex.norm_exp]
      have hre : ((z - (q.2 : ℂ)) * (q.1 : ℂ)).re = (z.re - q.2) * q.1 := by simp [Complex.mul_re]
      rw [hre]
      have hq1 : 0 < q.1 := hq.1
      have hq2 : 2 * m ≤ q.2 := hq.2.1
      have hexp_le : Real.exp ((z.re - q.2) * q.1) ≤ Real.exp (-(2 * m - z.re) * q.1) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul hexp_le (hν_bound q.2 hq.2) (norm_nonneg _) (Real.exp_pos _).le
    have hpull : (∫ T in Ioi (0 : ℝ), Complex.exp (z * (T : ℂ)) •
        ∫ E in Icc (2 * m) B, Complex.exp (-((T * E : ℝ) : ℂ)) • fourierSpectral mu E s k s' k' ∂μ_E) =
        ∫ T in Ioi (0 : ℝ), ∫ E in Icc (2 * m) B,
          Complex.exp ((z - (E : ℂ)) * (T : ℂ)) • fourierSpectral mu E s k s' k' ∂μ_E := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun T _ => ?_)
      rw [← integral_smul]
      refine setIntegral_congr_fun measurableSet_Icc (fun E _ => ?_)
      rw [smul_smul, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hpull, integral_integral_swap hjoint_int]
    unfold cauchySpectral
    refine setIntegral_congr_fun measurableSet_Icc (fun E hE => ?_)
    exact sec5_halfline_laplace_cauchy (by linarith [hE.1]) (fourierSpectral mu E s k s' k')
  · -- (4) Uniform exponential norm decay on radius `r / 2`
    let I3 : ℝ := ∫ p : ℝ × Vec2 × Vec2,
      Real.exp (-r * |p.1|) * Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2)
    let I2 : ℝ := ∫ p : Vec2 × Vec2, Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2)
    have hI3_nn : 0 ≤ I3 := integral_nonneg (fun _ => by positivity)
    have hI2_nn : 0 ≤ I2 := integral_nonneg (fun _ => by positivity)
    let μ_mass : ℝ := μ_E.real (Icc (2 * m) B)
    have hμ_nn : 0 ≤ μ_mass := ENNReal.toReal_nonneg
    let C : ℝ := C_tot * I3 + C_μ * I2 * μ_mass + 1
    have hC_pos : 0 < C := by dsimp [C]; positivity
    refine ⟨C, r, hC_pos, hr_pos, fun z s s' k k' hz hk hk' => ?_⟩
    have hz_r : ‖z - (2 * m : ℂ)‖ ≤ r := le_trans hz.le (by linarith)
    have hk_r : imNorm2 k ≤ r := le_trans hk.le (by linarith)
    have hk'_r : imNorm2 k' ≤ r := le_trans hk'.le (by linarith)
    have hR_le : ‖laplaceRemainder D_T z s k s' k'‖ ≤ C_tot * I3 * Real.exp (-r * (|s| + |s'|)) := by
      unfold laplaceRemainder
      have hmeas_D : AEStronglyMeasurable (fun p : ℝ × Vec2 × Vec2 =>
          Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
            Complex.I * cdot2 k' (ofRealVec2 p.2.2)) • D_T p.1 s p.2.1 s' p.2.2) volume :=
        (Continuous.aestronglyMeasurable (by unfold cdot2 ofRealVec2; fun_prop)).smul (hD_meas s s')
      have hint_D := (hint_prod3.const_mul (C_tot * Real.exp (-r * (|s| + |s'|)))).mono' hmeas_D
        (Eventually.of_forall fun p => hD_dom z s s' k k' hz_r hk_r hk'_r p)
      calc ‖∫ p : ℝ × Vec2 × Vec2, Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
              Complex.I * cdot2 k' (ofRealVec2 p.2.2)) • D_T p.1 s p.2.1 s' p.2.2‖
          ≤ ∫ p : ℝ × Vec2 × Vec2, ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
              Complex.I * cdot2 k' (ofRealVec2 p.2.2)) • D_T p.1 s p.2.1 s' p.2.2‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ p : ℝ × Vec2 × Vec2, C_tot * Real.exp (-r * (|s| + |s'|)) *
              (Real.exp (-r * |p.1|) * Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2)) :=
            integral_mono hint_D.norm (hint_prod3.const_mul _) (hD_dom z s s' k k' hz_r hk_r hk'_r)
        _ = C_tot * Real.exp (-r * (|s| + |s'|)) * I3 := integral_const_mul _ _
        _ = C_tot * I3 * Real.exp (-r * (|s| + |s'|)) := by ring
    have hν_pt : ∀ E ∈ Icc (2 * m) B,
        ‖fourierSpectral mu E s k s' k'‖ ≤ C_μ * I2 * Real.exp (-r * (|s| + |s'|)) := by
      intro E hE
      unfold fourierSpectral
      have hmeas_E : AEStronglyMeasurable (fun p : Vec2 × Vec2 =>
          Complex.exp (Complex.I * cdot2 k (ofRealVec2 p.1) -
            Complex.I * cdot2 k' (ofRealVec2 p.2)) • mu E s p.1 s' p.2) volume :=
        (Continuous.aestronglyMeasurable (by unfold cdot2 ofRealVec2; fun_prop)).smul (hmu_meas_E E s s')
      have hint_E := (hint_prod2.const_mul (C_μ * Real.exp (-r * (|s| + |s'|)))).mono' hmeas_E
        (Eventually.of_forall fun p => hmu_dom E hE s s' k k' hk_r hk'_r p)
      calc ‖∫ p : Vec2 × Vec2, Complex.exp (Complex.I * cdot2 k (ofRealVec2 p.1) -
              Complex.I * cdot2 k' (ofRealVec2 p.2)) • mu E s p.1 s' p.2‖
          ≤ ∫ p : Vec2 × Vec2, ‖Complex.exp (Complex.I * cdot2 k (ofRealVec2 p.1) -
              Complex.I * cdot2 k' (ofRealVec2 p.2)) • mu E s p.1 s' p.2‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ p : Vec2 × Vec2, C_μ * Real.exp (-r * (|s| + |s'|)) *
              (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2)) :=
            integral_mono hint_E.norm (hint_prod2.const_mul _) (hmu_dom E hE s s' k k' hk_r hk'_r)
        _ = C_μ * Real.exp (-r * (|s| + |s'|)) * I2 := integral_const_mul _ _
        _ = C_μ * I2 * Real.exp (-r * (|s| + |s'|)) := by ring
    have hν_int : ∫ E in Icc (2 * m) B, ‖fourierSpectral mu E s k s' k'‖ ∂μ_E ≤
        C_μ * I2 * μ_mass * Real.exp (-r * (|s| + |s'|)) := by
      have hν_meas : AEStronglyMeasurable (fun E : ℝ => fourierSpectral mu E s k s' k')
          (μ_E.restrict (Icc (2 * m) B)) := by
        have hph : Continuous (fun q : ℝ × Vec2 × Vec2 =>
            Complex.exp (Complex.I * cdot2 k (ofRealVec2 q.2.1) -
              Complex.I * cdot2 k' (ofRealVec2 q.2.2))) := by unfold cdot2 ofRealVec2; fun_prop
        exact (hph.aestronglyMeasurable.smul (hmu_meas s s')).integral_prod_right'
      have hν_integrable : IntegrableOn (fun E : ℝ => ‖fourierSpectral mu E s k s' k'‖) (Icc (2 * m) B) μ_E := by
        refine (integrableOn_const (C := C_μ * I2 * Real.exp (-r * (|s| + |s'|))) (hs := (measure_lt_top μ_E _).ne)).mono'
          hν_meas.norm ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with E hE
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hν_pt E hE
      calc ∫ E in Icc (2 * m) B, ‖fourierSpectral mu E s k s' k'‖ ∂μ_E
          ≤ ∫ _ in Icc (2 * m) B, C_μ * I2 * Real.exp (-r * (|s| + |s'|)) ∂μ_E :=
            setIntegral_mono_on hν_integrable (integrableOn_const (hs := (measure_lt_top μ_E _).ne))
              measurableSet_Icc hν_pt
        _ = μ_mass * (C_μ * I2 * Real.exp (-r * (|s| + |s'|))) := by
            rw [setIntegral_const, smul_eq_mul]
        _ = C_μ * I2 * μ_mass * Real.exp (-r * (|s| + |s'|)) := by ring
    have hexp_pos : 0 < Real.exp (-r * (|s| + |s'|)) := Real.exp_pos _
    calc ‖laplaceRemainder D_T z s k s' k'‖ + ∫ E in Icc (2 * m) B, ‖fourierSpectral mu E s k s' k'‖ ∂μ_E
        ≤ C_tot * I3 * Real.exp (-r * (|s| + |s'|)) +
          C_μ * I2 * μ_mass * Real.exp (-r * (|s| + |s'|)) := add_le_add hR_le hν_int
      _ ≤ C * Real.exp (-r * (|s| + |s'|)) := by dsimp [C]; nlinarith

/-- Section 5 (joint Fréchet holomorphy of the full `cauchySpectral` integral off the cut `[2m, B]`):
Works for ANY finite Borel energy measure `μ_E` on `[2m, B]` and ANY complex Banach space `V`,
establishing joint `DifferentiableOn ℂ` in `(z, k, k')` on `(ℂ \ ofReal '' [2m, B]) × {imNorm2 < r}²`. -/
theorem sec5_cauchySpectral_differentiableOn
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (m B : ℝ) (μ_E : Measure ℝ) [IsFiniteMeasure μ_E]
    (mu : ℝ → ℝ → Vec2 → ℝ → Vec2 → V)
    (hmu_meas : ∀ s s' : ℝ, AEStronglyMeasurable (fun q : ℝ × Vec2 × Vec2 => mu q.1 s q.2.1 s' q.2.2)
      ((μ_E.restrict (Icc (2 * m) B)).prod volume))
    (hmu_meas_E : ∀ E s s' : ℝ, AEStronglyMeasurable (fun p : Vec2 × Vec2 => mu E s p.1 s' p.2) volume)
    (C_μ c_W r : ℝ) (hCμ : 0 < C_μ) (hr_pos : 0 < r) (hr_cW : r ≤ c_W / 2)
    (hmu_bound : ∀ E ∈ Icc (2 * m) B, ∀ s s' : ℝ, ∀ y y' : Vec2,
      ‖mu E s y s' y'‖ ≤ C_μ * Real.exp (-c_W * (|s| + |s'| + norm2 y + norm2 y')))
    (s s' : ℝ) :
    DifferentiableOn ℂ
      (fun w : ℂ × CVec2 × CVec2 => cauchySpectral m B μ_E mu w.1 s w.2.1 s' w.2.2)
      { w : ℂ × CVec2 × CVec2 |
        w.1 ∉ (Complex.ofReal '' Icc (2 * m) B) ∧ imNorm2 w.2.1 < r ∧ imNorm2 w.2.2 < r } := by
  have hcont_imNorm2 : Continuous imNorm2 := by unfold imNorm2 norm2 normSq2 dot2; fun_prop
  have hL2_cont : Continuous phaseCLM2 := by unfold phaseCLM2; fun_prop
  have hmu_dom : ∀ E ∈ Icc (2 * m) B, ∀ k k' : CVec2, imNorm2 k ≤ r → imNorm2 k' ≤ r →
      ∀ p : Vec2 × Vec2,
        ‖Complex.exp (phaseCLM2 p (k, k')) • mu E s p.1 s' p.2‖ ≤
        C_μ * Real.exp (-r * (|s| + |s'|)) *
          (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2)) := by
    intro E hE k k' hk hk' ⟨y, y'⟩
    rw [phaseCLM2_apply]
    dsimp only
    rw [norm_smul, sub_eq_add_neg, Complex.exp_add, norm_mul]
    have hky := norm_cexp_I_cdot2_le k y
    have hky' := norm_cexp_neg_I_cdot2_le k' y'
    have hy0 : 0 ≤ norm2 y := Real.sqrt_nonneg _
    have hy'0 : 0 ≤ norm2 y' := Real.sqrt_nonneg _
    have hs0 : 0 ≤ |s| + |s'| := add_nonneg (abs_nonneg s) (abs_nonneg s')
    have hphase : ‖Complex.exp (Complex.I * cdot2 k (ofRealVec2 y))‖ *
        ‖Complex.exp (-(Complex.I * cdot2 k' (ofRealVec2 y')))‖ ≤
        Real.exp (r * norm2 y + r * norm2 y') := by
      calc _ ≤ Real.exp (imNorm2 k * norm2 y) * Real.exp (imNorm2 k' * norm2 y') := by gcongr
        _ ≤ Real.exp (r * norm2 y) * Real.exp (r * norm2 y') := by gcongr
        _ = Real.exp (r * norm2 y + r * norm2 y') := (Real.exp_add _ _).symm
    have hmu := hmu_bound E hE s s' y y'
    have hexp_le : r * norm2 y + r * norm2 y' + (-c_W * (|s| + |s'| + norm2 y + norm2 y')) ≤
        -r * (|s| + |s'|) + (-r * norm2 y + -r * norm2 y') := by nlinarith [hr_cW, hy0, hy'0, hs0]
    calc _ ≤ Real.exp (r * norm2 y + r * norm2 y') *
          (C_μ * Real.exp (-c_W * (|s| + |s'| + norm2 y + norm2 y'))) :=
          mul_le_mul hphase hmu (norm_nonneg _) (Real.exp_pos _).le
      _ = C_μ * (Real.exp (r * norm2 y + r * norm2 y') *
          Real.exp (-c_W * (|s| + |s'| + norm2 y + norm2 y'))) := by ring
      _ = C_μ * Real.exp (r * norm2 y + r * norm2 y' + (-c_W * (|s| + |s'| + norm2 y + norm2 y'))) := by
          rw [← Real.exp_add]
      _ ≤ C_μ * Real.exp (-r * (|s| + |s'|) + (-r * norm2 y + -r * norm2 y')) := by gcongr
      _ = C_μ * Real.exp (-r * (|s| + |s'|)) * (Real.exp (-r * norm2 y) * Real.exp (-r * norm2 y')) := by
          rw [Real.exp_add, Real.exp_add]; ring
  have hint_prod2 : Integrable (fun p : Vec2 × Vec2 =>
      Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2)) :=
    (integrable_exp_neg_mul_norm2 hr_pos).mul_prod (integrable_exp_neg_mul_norm2 hr_pos)
  have hint_prod2_w : Integrable (fun p : Vec2 × Vec2 =>
      (2 * norm2 p.1 + 2 * norm2 p.2) * (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2))) := by
    have h1 : Integrable (fun p : Vec2 × Vec2 =>
        2 * norm2 p.1 * (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2))) :=
      (((integrable_norm2_mul_exp_neg_mul_norm2 hr_pos).const_mul 2).mul_prod (integrable_exp_neg_mul_norm2 hr_pos)).congr
        (Eventually.of_forall fun p => by ring)
    have h2 : Integrable (fun p : Vec2 × Vec2 =>
        2 * norm2 p.2 * (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2))) :=
      ((integrable_exp_neg_mul_norm2 hr_pos).mul_prod ((integrable_norm2_mul_exp_neg_mul_norm2 hr_pos).const_mul 2)).congr
        (Eventually.of_forall fun p => by ring)
    exact (h1.add h2).congr (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)
  let Mν : ℝ := C_μ * Real.exp (-r * (|s| + |s'|)) *
    ∫ p : Vec2 × Vec2, Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2)
  let M'ν : ℝ := C_μ * Real.exp (-r * (|s| + |s'|)) *
    ∫ p : Vec2 × Vec2, (2 * norm2 p.1 + 2 * norm2 p.2) *
      (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2))
  let U2 : Set (CVec2 × CVec2) := { u : CVec2 × CVec2 | imNorm2 u.1 < r ∧ imNorm2 u.2 < r }
  have hU2 : IsOpen U2 :=
    (isOpen_lt (hcont_imNorm2.comp continuous_fst) continuous_const).inter
      (isOpen_lt (hcont_imNorm2.comp continuous_snd) continuous_const)
  let dν : ℝ → (CVec2 × CVec2) → (CVec2 × CVec2) →L[ℂ] V := fun E u =>
    ∫ p : Vec2 × Vec2, (phaseCLM2 p).smulRight (Complex.exp (phaseCLM2 p u) • mu E s p.1 s' p.2)
  have hν_fderiv : ∀ E ∈ Icc (2 * m) B, ∀ u ∈ U2,
      HasFDerivAt (fun v : CVec2 × CVec2 => fourierSpectral mu E s v.1 s' v.2) (dν E u) u := by
    intro E hE u hu
    have hraw := hasFDerivAt_integral_cexp_joint hU2 hu phaseCLM2 (fun p => mu E s p.1 s' p.2)
      (fun p => C_μ * Real.exp (-r * (|s| + |s'|)) * (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2)))
      (fun p => C_μ * Real.exp (-r * (|s| + |s'|)) *
        ((2 * norm2 p.1 + 2 * norm2 p.2) * (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2))))
      (fun v => ((ContinuousLinearMap.apply ℂ ℂ v).continuous.comp hL2_cont).aestronglyMeasurable)
      hL2_cont.aestronglyMeasurable (hmu_meas_E E s s')
      (hint_prod2.const_mul _) (hint_prod2_w.const_mul _)
      (fun v hv p => hmu_dom E hE v.1 v.2 hv.1.le hv.2.le p)
      (fun v hv p => by
        have h1 := norm_phaseCLM2_le p
        have h2 := hmu_dom E hE v.1 v.2 hv.1.le hv.2.le p
        have hnn : 0 ≤ 2 * norm2 p.1 + 2 * norm2 p.2 := by
          have := Real.sqrt_nonneg (normSq2 p.1); have := Real.sqrt_nonneg (normSq2 p.2)
          change 0 ≤ 2 * Real.sqrt (normSq2 p.1) + 2 * Real.sqrt (normSq2 p.2)
          linarith
        have h3 := mul_le_mul h1 h2 (norm_nonneg _) hnn
        linarith)
    refine hraw.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    unfold fourierSpectral
    exact integral_congr_ae (Eventually.of_forall fun p => by dsimp only; rw [phaseCLM2_apply])
  have hν_bound : ∀ E ∈ Icc (2 * m) B, ∀ u ∈ U2, ‖fourierSpectral mu E s u.1 s' u.2‖ ≤ Mν := by
    intro E hE u hu
    unfold fourierSpectral
    have hmeas_E : AEStronglyMeasurable (fun p : Vec2 × Vec2 =>
        Complex.exp (Complex.I * cdot2 u.1 (ofRealVec2 p.1) -
          Complex.I * cdot2 u.2 (ofRealVec2 p.2)) • mu E s p.1 s' p.2) volume :=
      (Continuous.aestronglyMeasurable (by unfold cdot2 ofRealVec2; fun_prop)).smul (hmu_meas_E E s s')
    have hint_E := (hint_prod2.const_mul (C_μ * Real.exp (-r * (|s| + |s'|)))).mono' hmeas_E
      (Eventually.of_forall fun p => by rw [← phaseCLM2_apply]; exact hmu_dom E hE u.1 u.2 hu.1.le hu.2.le p)
    calc ‖∫ p : Vec2 × Vec2, Complex.exp (Complex.I * cdot2 u.1 (ofRealVec2 p.1) -
            Complex.I * cdot2 u.2 (ofRealVec2 p.2)) • mu E s p.1 s' p.2‖
        ≤ ∫ p : Vec2 × Vec2, ‖Complex.exp (Complex.I * cdot2 u.1 (ofRealVec2 p.1) -
            Complex.I * cdot2 u.2 (ofRealVec2 p.2)) • mu E s p.1 s' p.2‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ p : Vec2 × Vec2, C_μ * Real.exp (-r * (|s| + |s'|)) *
            (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2)) :=
          integral_mono hint_E.norm (hint_prod2.const_mul _)
            (fun p => by rw [← phaseCLM2_apply]; exact hmu_dom E hE u.1 u.2 hu.1.le hu.2.le p)
      _ = Mν := integral_const_mul _ _
  have hdν_bound : ∀ E ∈ Icc (2 * m) B, ∀ u ∈ U2, ‖dν E u‖ ≤ M'ν := by
    intro E hE u hu
    dsimp only [dν]
    let smulR : ((CVec2 × CVec2) →L[ℂ] ℂ) →L[ℂ] V →L[ℂ] ((CVec2 × CVec2) →L[ℂ] V) :=
      ContinuousLinearMap.smulRightL ℂ (CVec2 × CVec2) V
    have hmeas_d : AEStronglyMeasurable (fun p : Vec2 × Vec2 =>
        (phaseCLM2 p).smulRight (Complex.exp (phaseCLM2 p u) • mu E s p.1 s' p.2)) volume :=
      smulR.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
        (hL2_cont.aestronglyMeasurable.prodMk
          ((Complex.continuous_exp.comp ((ContinuousLinearMap.apply ℂ ℂ u).continuous.comp hL2_cont)).aestronglyMeasurable.smul
            (hmu_meas_E E s s')))
    have hpt : ∀ p : Vec2 × Vec2,
        ‖(phaseCLM2 p).smulRight (Complex.exp (phaseCLM2 p u) • mu E s p.1 s' p.2)‖ ≤
          C_μ * Real.exp (-r * (|s| + |s'|)) *
            ((2 * norm2 p.1 + 2 * norm2 p.2) * (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2))) := by
      intro p
      rw [ContinuousLinearMap.norm_smulRight_apply]
      have h1 := norm_phaseCLM2_le p
      have h2 := hmu_dom E hE u.1 u.2 hu.1.le hu.2.le p
      have hnn : 0 ≤ 2 * norm2 p.1 + 2 * norm2 p.2 := by
        have := Real.sqrt_nonneg (normSq2 p.1); have := Real.sqrt_nonneg (normSq2 p.2)
        change 0 ≤ 2 * Real.sqrt (normSq2 p.1) + 2 * Real.sqrt (normSq2 p.2)
        linarith
      have h3 := mul_le_mul h1 h2 (norm_nonneg _) hnn
      linarith
    have hint_d := (hint_prod2_w.const_mul (C_μ * Real.exp (-r * (|s| + |s'|)))).mono' hmeas_d
      (Eventually.of_forall hpt)
    calc ‖∫ p : Vec2 × Vec2, (phaseCLM2 p).smulRight (Complex.exp (phaseCLM2 p u) • mu E s p.1 s' p.2)‖
        ≤ ∫ p : Vec2 × Vec2, ‖(phaseCLM2 p).smulRight (Complex.exp (phaseCLM2 p u) • mu E s p.1 s' p.2)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ p : Vec2 × Vec2, C_μ * Real.exp (-r * (|s| + |s'|)) *
            ((2 * norm2 p.1 + 2 * norm2 p.2) * (Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2))) :=
          integral_mono hint_d.norm (hint_prod2_w.const_mul _) hpt
      _ = M'ν := integral_const_mul _ _
  have hMν_nn : 0 ≤ Mν := by
    dsimp [Mν]; exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  have hM'ν_nn : 0 ≤ M'ν := by
    dsimp [M'ν]
    refine mul_nonneg (by positivity) (integral_nonneg fun p => ?_)
    have h1 : 0 ≤ norm2 p.1 := Real.sqrt_nonneg _
    have h2 : 0 ≤ norm2 p.2 := Real.sqrt_nonneg _
    positivity
  intro w₀ hw₀
  have hK_closed : IsClosed (Complex.ofReal '' Icc (2 * m) B) :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  obtain ⟨d, hd_pos, hball_compl⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl w₀.1 hw₀.1
  let δ : ℝ := d / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hdist_lb : ∀ z ∈ ball w₀.1 δ, ∀ E ∈ Icc (2 * m) B, δ ≤ ‖(E : ℂ) - z‖ := by
    intro z hz E hE
    have hE_not : (E : ℂ) ∉ ball w₀.1 d := fun hmem => hball_compl hmem ⟨E, hE, rfl⟩
    rw [mem_ball, not_lt] at hE_not
    have hz_lt : dist z w₀.1 < δ := mem_ball.mp hz
    have htri := dist_triangle (E : ℂ) z w₀.1
    rw [Complex.dist_eq (E : ℂ) z] at htri
    dsimp [δ] at hz_lt ⊢
    linarith
  let U_loc : Set (ℂ × CVec2 × CVec2) :=
    { w : ℂ × CVec2 × CVec2 | w.1 ∈ ball w₀.1 δ ∧ imNorm2 w.2.1 < r ∧ imNorm2 w.2.2 < r }
  have hU_loc : IsOpen U_loc :=
    (isOpen_ball.preimage continuous_fst).inter
      ((isOpen_lt (hcont_imNorm2.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
        (isOpen_lt (hcont_imNorm2.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hw₀_loc : w₀ ∈ U_loc := ⟨mem_ball_self hδ_pos, hw₀.2.1, hw₀.2.2⟩
  have hnhds : U_loc ∈ 𝓝 w₀ := hU_loc.mem_nhds hw₀_loc
  let fstCLM : (ℂ × CVec2 × CVec2) →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (CVec2 × CVec2)
  let sndCLM : (ℂ × CVec2 × CVec2) →L[ℂ] (CVec2 × CVec2) := ContinuousLinearMap.snd ℂ ℂ (CVec2 × CVec2)
  let G : (ℂ × CVec2 × CVec2) → ℝ → V := fun w E =>
    ((E : ℂ) - w.1)⁻¹ • fourierSpectral mu E s w.2.1 s' w.2.2
  let G' : (ℂ × CVec2 × CVec2) → ℝ → (ℂ × CVec2 × CVec2) →L[ℂ] V := fun w E =>
    ((((E : ℂ) - w.1) ^ 2)⁻¹ • fstCLM).smulRight (fourierSpectral mu E s w.2.1 s' w.2.2) +
    ((E : ℂ) - w.1)⁻¹ • ((dν E w.2).comp sndCLM)
  have hν_meas_u : ∀ u : CVec2 × CVec2,
      AEStronglyMeasurable (fun E : ℝ => fourierSpectral mu E s u.1 s' u.2)
        (μ_E.restrict (Icc (2 * m) B)) := by
    intro u
    have hph : Continuous (fun q : ℝ × Vec2 × Vec2 =>
        Complex.exp (Complex.I * cdot2 u.1 (ofRealVec2 q.2.1) -
          Complex.I * cdot2 u.2 (ofRealVec2 q.2.2))) := by unfold cdot2 ofRealVec2; fun_prop
    exact (hph.aestronglyMeasurable.smul (hmu_meas s s')).integral_prod_right'
  have hdν_meas_u : AEStronglyMeasurable (fun E : ℝ => dν E w₀.2) (μ_E.restrict (Icc (2 * m) B)) := by
    let smulR : ((CVec2 × CVec2) →L[ℂ] ℂ) →L[ℂ] V →L[ℂ] ((CVec2 × CVec2) →L[ℂ] V) :=
      ContinuousLinearMap.smulRightL ℂ (CVec2 × CVec2) V
    have hL2_q : AEStronglyMeasurable (fun q : ℝ × Vec2 × Vec2 => phaseCLM2 q.2)
        ((μ_E.restrict (Icc (2 * m) B)).prod volume) :=
      (hL2_cont.comp continuous_snd).aestronglyMeasurable
    have hexp_q : AEStronglyMeasurable (fun q : ℝ × Vec2 × Vec2 =>
        Complex.exp (phaseCLM2 q.2 w₀.2)) ((μ_E.restrict (Icc (2 * m) B)).prod volume) :=
      (Complex.continuous_exp.comp
        ((ContinuousLinearMap.apply ℂ ℂ w₀.2).continuous.comp (hL2_cont.comp continuous_snd))).aestronglyMeasurable
    exact (smulR.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      (hL2_q.prodMk (hexp_q.smul (hmu_meas s s')))).integral_prod_right'
  have hmeas_G : ∀ w ∈ U_loc, AEStronglyMeasurable (G w) (μ_E.restrict (Icc (2 * m) B)) := by
    intro w hw
    have hinv_cont : ContinuousOn (fun E : ℝ => ((E : ℂ) - w.1)⁻¹) (Icc (2 * m) B) := by
      refine ContinuousOn.inv₀ (Complex.continuous_ofReal.continuousOn.sub continuousOn_const)
        (fun E hE h0 => ?_)
      have hlb := hdist_lb w.1 hw.1 E hE
      rw [h0, norm_zero] at hlb
      linarith
    exact (hinv_cont.aestronglyMeasurable measurableSet_Icc).smul (hν_meas_u w.2)
  have hmeas_G' : AEStronglyMeasurable (G' w₀) (μ_E.restrict (Icc (2 * m) B)) := by
    have hinv_cont : ContinuousOn (fun E : ℝ => ((E : ℂ) - w₀.1)⁻¹) (Icc (2 * m) B) := by
      refine ContinuousOn.inv₀ (Complex.continuous_ofReal.continuousOn.sub continuousOn_const)
        (fun E hE h0 => ?_)
      have hlb := hdist_lb w₀.1 hw₀_loc.1 E hE; rw [h0, norm_zero] at hlb; linarith
    have hinv2_cont : ContinuousOn (fun E : ℝ => (((E : ℂ) - w₀.1) ^ 2)⁻¹) (Icc (2 * m) B) := by
      refine ContinuousOn.inv₀
        ((Complex.continuous_ofReal.continuousOn.sub continuousOn_const).pow 2)
        (fun E hE h0 => ?_)
      have hlb := hdist_lb w₀.1 hw₀_loc.1 E hE
      have h0' : (E : ℂ) - w₀.1 = 0 := sq_eq_zero_iff.mp h0
      rw [h0', norm_zero] at hlb; linarith
    let smulR3 : ((ℂ × CVec2 × CVec2) →L[ℂ] ℂ) →L[ℂ] V →L[ℂ] ((ℂ × CVec2 × CVec2) →L[ℂ] V) :=
      ContinuousLinearMap.smulRightL ℂ (ℂ × CVec2 × CVec2) V
    have ht1 : AEStronglyMeasurable (fun E : ℝ =>
        ((((E : ℂ) - w₀.1) ^ 2)⁻¹ • fstCLM).smulRight (fourierSpectral mu E s w₀.2.1 s' w₀.2.2))
        (μ_E.restrict (Icc (2 * m) B)) :=
      smulR3.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
        (((hinv2_cont.aestronglyMeasurable measurableSet_Icc).smul aestronglyMeasurable_const).prodMk
          (hν_meas_u w₀.2))
    let compSnd : ((CVec2 × CVec2) →L[ℂ] V) →L[ℂ] ((ℂ × CVec2 × CVec2) →L[ℂ] V) :=
      ContinuousLinearMap.compL ℂ (ℂ × CVec2 × CVec2) (CVec2 × CVec2) V |>.flip sndCLM
    have ht2 : AEStronglyMeasurable (fun E : ℝ =>
        ((E : ℂ) - w₀.1)⁻¹ • ((dν E w₀.2).comp sndCLM))
        (μ_E.restrict (Icc (2 * m) B)) :=
      (hinv_cont.aestronglyMeasurable measurableSet_Icc).smul
        (compSnd.continuous.comp_aestronglyMeasurable hdν_meas_u)
    exact ht1.add ht2
  have hint_G0 : Integrable (G w₀) (μ_E.restrict (Icc (2 * m) B)) := by
    refine (integrableOn_const (C := δ⁻¹ * Mν) (hs := (measure_lt_top μ_E _).ne)).mono'
      (hmeas_G w₀ hw₀_loc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with E hE
    dsimp only [G]
    rw [norm_smul, norm_inv]
    exact mul_le_mul (inv_anti₀ hδ_pos (hdist_lb w₀.1 hw₀_loc.1 E hE))
      (hν_bound E hE w₀.2 ⟨hw₀.2.1, hw₀.2.2⟩) (norm_nonneg _) (by positivity)
  have hbound_G' : ∀ᵐ E ∂(μ_E.restrict (Icc (2 * m) B)), ∀ w ∈ U_loc,
      ‖G' w E‖ ≤ (δ ^ 2)⁻¹ * Mν + δ⁻¹ * M'ν := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with E hE w hw
    dsimp only [G']
    have hlb := hdist_lb w.1 hw.1 E hE
    have hfst : ‖fstCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w => by simpa [fstCLM] using norm_fst_le w)
    have hsnd : ‖sndCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w => by simpa [sndCLM] using norm_snd_le w)
    have ht1 : ‖((((E : ℂ) - w.1) ^ 2)⁻¹ • fstCLM).smulRight (fourierSpectral mu E s w.2.1 s' w.2.2)‖ ≤
        (δ ^ 2)⁻¹ * Mν := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_inv, norm_pow]
      have h1 : (‖(E : ℂ) - w.1‖ ^ 2)⁻¹ * ‖fstCLM‖ ≤ (δ ^ 2)⁻¹ * 1 :=
        mul_le_mul (inv_anti₀ (sq_pos_of_pos hδ_pos) (pow_le_pow_left₀ hδ_pos.le hlb 2))
          hfst (norm_nonneg _) (by positivity)
      rw [mul_one] at h1
      exact mul_le_mul h1 (hν_bound E hE w.2 ⟨hw.2.1, hw.2.2⟩) (norm_nonneg _) (by positivity)
    have ht2 : ‖((E : ℂ) - w.1)⁻¹ • ((dν E w.2).comp sndCLM)‖ ≤ δ⁻¹ * M'ν := by
      rw [norm_smul, norm_inv]
      have hcomp : ‖(dν E w.2).comp sndCLM‖ ≤ M'ν := by
        calc ‖(dν E w.2).comp sndCLM‖ ≤ ‖dν E w.2‖ * ‖sndCLM‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ M'ν * 1 := mul_le_mul (hdν_bound E hE w.2 ⟨hw.2.1, hw.2.2⟩) hsnd (norm_nonneg _) hM'ν_nn
          _ = M'ν := mul_one _
      exact mul_le_mul (inv_anti₀ hδ_pos hlb) hcomp (norm_nonneg _) (by positivity)
    exact le_trans (norm_add_le _ _) (add_le_add ht1 ht2)
  have hderiv_G : ∀ᵐ E ∂(μ_E.restrict (Icc (2 * m) B)), ∀ w ∈ U_loc,
      HasFDerivAt (fun w' => G w' E) (G' w E) w := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with E hE w hw
    have hlb := hdist_lb w.1 hw.1 E hE
    have hne : (E : ℂ) - w.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hlb; linarith
    have h1 : HasDerivAt (fun z : ℂ => ((E : ℂ) - z)⁻¹) (((E : ℂ) - w.1) ^ 2)⁻¹ w.1 := by
      have hsub : HasDerivAt (fun z : ℂ => (E : ℂ) - z) (-1) w.1 := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id w.1).neg.const_add (E : ℂ)
      have hinv := hsub.inv hne
      have hval : -(-1 : ℂ) / ((E : ℂ) - w.1) ^ 2 = (((E : ℂ) - w.1) ^ 2)⁻¹ := by
        rw [neg_neg, one_div]
      rw [hval] at hinv
      exact hinv
    have hc : HasFDerivAt (fun w' : ℂ × CVec2 × CVec2 => ((E : ℂ) - w'.1)⁻¹)
        ((((E : ℂ) - w.1) ^ 2)⁻¹ • fstCLM) w :=
      h1.comp_hasFDerivAt w fstCLM.hasFDerivAt
    have hv : HasFDerivAt (fun w' : ℂ × CVec2 × CVec2 => fourierSpectral mu E s w'.2.1 s' w'.2.2)
        ((dν E w.2).comp sndCLM) w :=
      (hν_fderiv E hE w.2 ⟨hw.2.1, hw.2.2⟩).comp w sndCLM.hasFDerivAt
    have hsmul := hc.smul hv
    convert hsmul using 1
    dsimp only [G']
    rw [add_comm]
  have hdom := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := G) (F' := G') hnhds
    (by filter_upwards [hnhds] with w hw; exact hmeas_G w hw)
    hint_G0 hmeas_G' hbound_G'
    (integrableOn_const (hs := (measure_lt_top μ_E _).ne))
    hderiv_G
  exact hdom.differentiableAt.differentiableWithinAt

end IsingNontrivialScattering.Proofs
