-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec5Laplace
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Section 5: Physical Initial Equality & Banach-Valued Polydisk Substitution -/

/-- Integrability of `x ↦ exp (-α * |x|)` on `ℝ` for `α > 0`. -/
private lemma jc_integrable_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : ℝ => Real.exp (-α * |x|)) := by
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-α * |x|)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).congr_fun
      (fun x hx => by dsimp only; rw [abs_of_pos hx]) measurableSet_Ioi
  have hIio : IntegrableOn (fun x : ℝ => Real.exp (-α * |x|)) (Set.Iio (0 : ℝ)) := by
    have hneg := hIoi.comp_neg
    rw [show -Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) by ext x; simp] at hneg
    exact hneg.congr_fun (fun x _ => by simp [abs_neg]) measurableSet_Iio
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact (hIio.congr_set_ae Iio_ae_eq_Iic.symm).union hIoi

private lemma jc_abs_fst_le_norm2 (y : Vec2) : |y.1| ≤ norm2 y := by
  unfold norm2 normSq2 dot2
  exact Real.abs_le_sqrt (by nlinarith [mul_self_nonneg y.2])

private lemma jc_abs_snd_le_norm2 (y : Vec2) : |y.2| ≤ norm2 y := by
  unfold norm2 normSq2 dot2
  exact Real.abs_le_sqrt (by nlinarith [mul_self_nonneg y.1])

private lemma jc_measurable_norm2 : Measurable norm2 := by
  unfold norm2 normSq2 dot2; fun_prop

/-- Integrability of `y ↦ exp (-α * norm2 y)` on `Vec2` for `α > 0`. -/
private lemma jc_integrable_exp_neg_mul_norm2 {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : Vec2 => Real.exp (-α * norm2 y)) := by
  have hhalf := jc_integrable_exp_neg_mul_abs (half_pos hα)
  refine (hhalf.mul_prod hhalf).mono'
    (jc_measurable_norm2.const_mul (-α)).exp.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [jc_abs_fst_le_norm2 y, jc_abs_snd_le_norm2 y]

/-- Cauchy–Schwarz bound for the real part of the Fourier phase. -/
private lemma jc_abs_im_dot_le (k : CVec2) (y : Vec2) :
    |k.1.im * y.1 + k.2.im * y.2| ≤ imNorm2 k * norm2 y := by
  unfold imNorm2 norm2
  rw [← Real.sqrt_mul (by unfold normSq2 dot2; nlinarith [mul_self_nonneg k.1.im, mul_self_nonneg k.2.im])]
  refine Real.abs_le_sqrt ?_
  unfold normSq2 dot2
  nlinarith [sq_nonneg (k.1.im * y.2 - k.2.im * y.1)]

/-- Norm bound for the two-leg Fourier phase at complex relative momenta. -/
private lemma jc_norm_phase_le (k k' : CVec2) (y y' : Vec2) :
    ‖Complex.exp (Complex.I * cdot2 k (ofRealVec2 y) - Complex.I * cdot2 k' (ofRealVec2 y'))‖ ≤
      Real.exp (imNorm2 k * norm2 y + imNorm2 k' * norm2 y') := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : (Complex.I * cdot2 k (ofRealVec2 y) - Complex.I * cdot2 k' (ofRealVec2 y')).re =
      -(k.1.im * y.1 + k.2.im * y.2) + (k'.1.im * y'.1 + k'.2.im * y'.2) := by
    unfold cdot2 ofRealVec2; simp [Complex.mul_re, Complex.add_re]; ring
  rw [hre]
  exact add_le_add ((neg_le_abs _).trans (jc_abs_im_dot_le k y))
    ((le_abs_self _).trans (jc_abs_im_dot_le k' y'))

private lemma jc_measurable_phase (k k' : CVec2) :
    Measurable (fun w : Vec2 × Vec2 =>
      Complex.exp (Complex.I * cdot2 k (ofRealVec2 w.1) - Complex.I * cdot2 k' (ofRealVec2 w.2))) := by
  unfold cdot2 ofRealVec2; fun_prop

/-- Norm of the half-line Laplace factor. -/
private lemma jc_norm_laplace_le {m E T : ℝ} {z : ℂ} (hE : 2 * m ≤ E) (hT : 0 ≤ T) :
    ‖Complex.exp ((z - (E : ℂ)) * (T : ℂ))‖ ≤ Real.exp ((z.re - 2 * m) * T) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_right (by linarith) hT

private lemma jc_exp_mul_real_exp (z : ℂ) (E T : ℝ) :
    Complex.exp (z * (T : ℂ)) * ((Real.exp (-T * E) : ℝ) : ℂ) =
      Complex.exp ((z - (E : ℂ)) * (T : ℂ)) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Half-line Laplace evaluation on the closed half-line. -/
private lemma jc_integral_Ici_laplace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {z : ℂ} {E : ℝ} (hzE : z.re < E) (v : V) :
    ∫ T in Set.Ici (0 : ℝ), Complex.exp ((z - (E : ℂ)) * (T : ℂ)) • v = ((E : ℂ) - z)⁻¹ • v := by
  rw [integral_Ici_eq_integral_Ioi]
  exact Proofs.sec5_halfline_laplace_cauchy hzE v

/-- Exact positive half-line Laplace transform of a `V`-valued spectral measure on `[2m, B]`:
for `z.re < 2m`, integrating `exp(z T) • (∫_{E ∈ [2m, B]} exp(-T E) • f E ∂μ_E)` over `T ≥ 0`
equals the Cauchy integral `∫_{E ∈ [2m, B]} ((E : ℂ) - z)⁻¹ • f E ∂μ_E`. -/
theorem sec5_laplace_of_spectral_equals_cauchy
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (m B : ℝ) (hm : 0 < m) (hB : 2 * m < B)
    (μ_E : Measure ℝ) [IsFiniteMeasure μ_E]
    (f : ℝ → V) (M_f : ℝ)
    (hf_meas : AEStronglyMeasurable f (μ_E.restrict (Set.Icc (2 * m) B)))
    (hf_bd : ∀ E ∈ Set.Icc (2 * m) B, ‖f E‖ ≤ M_f)
    (z : ℂ) (hz : z.re < 2 * m) :
    ∫ T in Set.Ici (0 : ℝ), Complex.exp (z * (T : ℂ)) •
      (∫ E in Set.Icc (2 * m) B, ((Real.exp (-T * E) : ℝ) : ℂ) • f E ∂μ_E) =
    ∫ E in Set.Icc (2 * m) B, ((E : ℂ) - z)⁻¹ • f E ∂μ_E := by
  -- Positivity of the threshold and nondegeneracy of the window are not needed here.
  have _ := And.intro hm hB
  have hdom : Integrable (fun p : ℝ × ℝ => Real.exp ((z.re - 2 * m) * p.1) * M_f)
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (μ_E.restrict (Set.Icc (2 * m) B))) :=
    Integrable.mul_prod (f := fun T : ℝ => Real.exp ((z.re - 2 * m) * T)) (g := fun _ : ℝ => M_f)
      (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (by linarith) 0))
      (integrable_const M_f)
  have hint : Integrable (Function.uncurry fun T E : ℝ =>
        Complex.exp ((z - (E : ℂ)) * (T : ℂ)) • f E)
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (μ_E.restrict (Set.Icc (2 * m) B))) := by
    refine hdom.mono' ?_ ?_
    · have hexp : Measurable (fun p : ℝ × ℝ => Complex.exp ((z - (p.2 : ℂ)) * (p.1 : ℂ))) := by
        fun_prop
      exact hexp.aestronglyMeasurable.smul hf_meas.comp_snd
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ici.prod measurableSet_Icc)] with p hp
      rw [Function.uncurry_def, norm_smul]
      exact mul_le_mul (jc_norm_laplace_le hp.2.1 hp.1) (hf_bd p.2 hp.2) (norm_nonneg _)
        (Real.exp_pos _).le
  calc ∫ T in Set.Ici (0 : ℝ), Complex.exp (z * (T : ℂ)) •
        (∫ E in Set.Icc (2 * m) B, ((Real.exp (-T * E) : ℝ) : ℂ) • f E ∂μ_E)
      = ∫ T in Set.Ici (0 : ℝ), ∫ E in Set.Icc (2 * m) B,
          Complex.exp ((z - (E : ℂ)) * (T : ℂ)) • f E ∂μ_E := by
        refine integral_congr_ae (Eventually.of_forall fun T => ?_)
        dsimp only
        rw [← integral_smul]
        simp only [smul_smul, jc_exp_mul_real_exp]
    _ = ∫ E in Set.Icc (2 * m) B, (∫ T in Set.Ici (0 : ℝ),
          Complex.exp ((z - (E : ℂ)) * (T : ℂ)) • f E) ∂μ_E := integral_integral_swap hint
    _ = ∫ E in Set.Icc (2 * m) B, ((E : ℂ) - z)⁻¹ • f E ∂μ_E :=
        setIntegral_congr_fun measurableSet_Icc fun E hE =>
          jc_integral_Ici_laplace (lt_of_lt_of_le hz hE.1) (f E)

/-- The low-energy kernel on `((T, y, y'), E)`: half-line Laplace factor times the Fourier phase
times the spectral density. -/
private def jcKernel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (mu : ℝ → ℝ → Vec2 → ℝ → Vec2 → V) (s s' : ℝ) (k k' : CVec2) (z : ℂ)
    (x : (ℝ × Vec2 × Vec2) × ℝ) : V :=
  (if 0 ≤ x.1.1 then Complex.exp ((z - (x.2 : ℂ)) * (x.1.1 : ℂ)) else 0) •
    Complex.exp (Complex.I * cdot2 k (ofRealVec2 x.1.2.1) -
      Complex.I * cdot2 k' (ofRealVec2 x.1.2.2)) • mu x.2 s x.1.2.1 s' x.1.2.2

/-- Joint integrability of the low-energy kernel for `Re z < 2m`. -/
private lemma jc_integrable_spectral_kernel
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (m B : ℝ) (μ_E : Measure ℝ) [IsFiniteMeasure μ_E]
    (mu : ℝ → ℝ → Vec2 → ℝ → Vec2 → V) (s s' : ℝ) (k k' : CVec2) (z : ℂ)
    (hz_re : z.re < 2 * m)
    (hmu_meas : AEStronglyMeasurable (fun q : ℝ × Vec2 × Vec2 => mu q.1 s q.2.1 s' q.2.2)
      ((μ_E.restrict (Set.Icc (2 * m) B)).prod volume))
    {M_mu c_mu : ℝ} (hk : imNorm2 k < c_mu) (hk' : imNorm2 k' < c_mu)
    (hmu_bd : ∀ E ∈ Set.Icc (2 * m) B, ∀ y y' : Vec2,
      ‖mu E s y s' y'‖ ≤ M_mu * Real.exp (-c_mu * (norm2 y + norm2 y'))) :
    Integrable (jcKernel mu s s' k k' z)
      ((volume : Measure (ℝ × Vec2 × Vec2)).prod (μ_E.restrict (Set.Icc (2 * m) B))) := by
  have htime : Integrable ((Set.Ici (0 : ℝ)).indicator
      fun T : ℝ => Real.exp ((z.re - 2 * m) * T)) :=
    (integrable_indicator_iff measurableSet_Ici).mpr
      (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (by linarith) 0))
  have hspace := (jc_integrable_exp_neg_mul_norm2 (sub_pos.mpr hk)).mul_prod
    (jc_integrable_exp_neg_mul_norm2 (sub_pos.mpr hk'))
  have hdom := (htime.mul_prod hspace).mul_prod
    (integrable_const (μ := μ_E.restrict (Set.Icc (2 * m) B)) M_mu)
  refine hdom.mono' ?_ ?_
  · have hmu' : AEStronglyMeasurable
        (fun x : (ℝ × Vec2 × Vec2) × ℝ => mu x.2 s x.1.2.1 s' x.1.2.2)
        ((volume : Measure (ℝ × Vec2 × Vec2)).prod (μ_E.restrict (Set.Icc (2 * m) B))) :=
      hmu_meas.comp_quasiMeasurePreserving
        (Measure.measurePreserving_swap.quasiMeasurePreserving.comp
          (Measure.quasiMeasurePreserving_snd.comp
            (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure (Vec2 × Vec2))
              (μ_E.restrict (Set.Icc (2 * m) B))).quasiMeasurePreserving))
    have hlap : Measurable (fun x : (ℝ × Vec2 × Vec2) × ℝ =>
        if 0 ≤ x.1.1 then Complex.exp ((z - (x.2 : ℂ)) * (x.1.1 : ℂ)) else 0) :=
      Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop)
        measurable_const
    have hphase : Measurable (fun x : (ℝ × Vec2 × Vec2) × ℝ =>
        Complex.exp (Complex.I * cdot2 k (ofRealVec2 x.1.2.1) -
          Complex.I * cdot2 k' (ofRealVec2 x.1.2.2))) :=
      (jc_measurable_phase k k').comp (measurable_snd.comp measurable_fst)
    exact hlap.aestronglyMeasurable.smul (hphase.aestronglyMeasurable.smul hmu')
  · have hE_mem : ∀ᵐ x ∂((volume : Measure (ℝ × Vec2 × Vec2)).prod
        (μ_E.restrict (Set.Icc (2 * m) B))), x.2 ∈ Set.Icc (2 * m) B :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hE_mem] with x hx
    obtain ⟨⟨T, y, y'⟩, E⟩ := x
    by_cases hT : 0 ≤ T
    · simp only [jcKernel, ite_eq_left hT, Set.indicator_of_mem (Set.mem_Ici.mpr hT), norm_smul]
      have hsp : ‖Complex.exp (Complex.I * cdot2 k (ofRealVec2 y) -
            Complex.I * cdot2 k' (ofRealVec2 y'))‖ * ‖mu E s y s' y'‖ ≤
          Real.exp (-(c_mu - imNorm2 k) * norm2 y) *
            Real.exp (-(c_mu - imNorm2 k') * norm2 y') * M_mu := by
        calc _ ≤ Real.exp (imNorm2 k * norm2 y + imNorm2 k' * norm2 y') *
              (M_mu * Real.exp (-c_mu * (norm2 y + norm2 y'))) :=
              mul_le_mul (jc_norm_phase_le k k' y y') (hmu_bd E hx y y') (norm_nonneg _)
                (Real.exp_pos _).le
          _ = _ := by
              rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add, mul_comm M_mu]
              congr 2; ring
      calc _ ≤ Real.exp ((z.re - 2 * m) * T) * (Real.exp (-(c_mu - imNorm2 k) * norm2 y) *
            Real.exp (-(c_mu - imNorm2 k') * norm2 y') * M_mu) :=
            mul_le_mul (jc_norm_laplace_le hx.1 hT) hsp (by positivity) (Real.exp_pos _).le
        _ = _ := by ring
    · simp [jcKernel, hT]

/-- Integrating the low-energy kernel over `(T, y, y')` at fixed energy gives the Cauchy kernel. -/
private lemma jc_integral_kernel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (mu : ℝ → ℝ → Vec2 → ℝ → Vec2 → V) (s s' : ℝ) (k k' : CVec2) {z : ℂ} {E : ℝ}
    (hzE : z.re < E) :
    ∫ p : ℝ × Vec2 × Vec2, jcKernel mu s s' k k' z (p, E) =
      ((E : ℂ) - z)⁻¹ • fourierSpectral mu E s k s' k' := by
  have hprod := integral_prod_smul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Vec2 × Vec2)))
    (fun T : ℝ => if 0 ≤ T then Complex.exp ((z - (E : ℂ)) * (T : ℂ)) else 0)
    (fun w : Vec2 × Vec2 => Complex.exp (Complex.I * cdot2 k (ofRealVec2 w.1) -
      Complex.I * cdot2 k' (ofRealVec2 w.2)) • mu E s w.1 s' w.2)
  refine hprod.trans ?_
  have hind : (fun T : ℝ => if 0 ≤ T then Complex.exp ((z - (E : ℂ)) * (T : ℂ)) else 0) =
      (Set.Ici (0 : ℝ)).indicator fun T : ℝ => Complex.exp ((z - (E : ℂ)) * (T : ℂ)) := by
    ext T; simp [Set.indicator_apply]
  rw [hind, integral_indicator measurableSet_Ici, ← integral_smul_const]
  exact jc_integral_Ici_laplace hzE _

/-- Initial agreement for `Re z < 2m` near `2m`:
when `JVal` is the Laplace–Fourier transform of `C_T` and `D_T = C_T - 1_{T ≥ 0} ∫_{E ∈ [2m, B]} e^{-T E} • mu E ∂μ_E`,
subtracting the low-energy term splits `JVal` into `laplaceRemainder D_T + cauchySpectral mu`. -/
theorem sec5_initial_agreement_hJVal_eq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (m B r₀ : ℝ) (hm : 0 < m) (hB : 2 * m < B) (hr₀ : 0 < r₀)
    (μ_E : Measure ℝ) [IsFiniteMeasure μ_E]
    (C_T D_T : ℝ → ℝ → Vec2 → ℝ → Vec2 → V)
    (mu : ℝ → ℝ → Vec2 → ℝ → Vec2 → V)
    (JVal : ℂ → ℝ → CVec2 → ℝ → CVec2 → V)
    (s s' : ℝ) (k k' : CVec2) (z : ℂ)
    (hz_re : z.re < 2 * m)
    (hJ_def : JVal z s k s' k' =
      ∫ p : ℝ × Vec2 × Vec2, Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 p.2.2)) • C_T p.1 s p.2.1 s' p.2.2)
    (hDT_pos : ∀ T y y', 0 ≤ T →
      D_T T s y s' y' = C_T T s y s' y' -
        ∫ E in Set.Icc (2 * m) B, ((Real.exp (-T * E) : ℝ) : ℂ) • mu E s y s' y' ∂μ_E)
    (hDT_neg : ∀ T y y', T < 0 → D_T T s y s' y' = C_T T s y s' y')
    (hCT_int : Integrable (fun p : ℝ × Vec2 × Vec2 =>
      Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 p.2.2)) • C_T p.1 s p.2.1 s' p.2.2) volume)
    (hmu_meas : AEStronglyMeasurable (fun q : ℝ × Vec2 × Vec2 => mu q.1 s q.2.1 s' q.2.2)
      ((μ_E.restrict (Set.Icc (2 * m) B)).prod volume))
    (hmu_int : ∃ M_mu c_mu : ℝ, 0 ≤ M_mu ∧ imNorm2 k < c_mu ∧ imNorm2 k' < c_mu ∧
      ∀ E ∈ Set.Icc (2 * m) B, ∀ y y' : Vec2,
        ‖mu E s y s' y'‖ ≤ M_mu * Real.exp (-c_mu * (norm2 y + norm2 y'))) :
    JVal z s k s' k' =
      laplaceRemainder D_T z s k s' k' + cauchySpectral m B μ_E mu z s k s' k' := by
  -- The decay rate `c_mu` in `hmu_int` already controls both relative momenta.
  have _ := And.intro hm (And.intro hB hr₀)
  obtain ⟨M_mu, c_mu, -, hk, hk', hmu_bd⟩ := hmu_int
  have hG := jc_integrable_spectral_kernel m B μ_E mu s s' k k' z hz_re hmu_meas hk hk' hmu_bd
  have hsplit : ∀ p : ℝ × Vec2 × Vec2,
      Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 p.2.2)) • D_T p.1 s p.2.1 s' p.2.2 =
      Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 p.2.2)) • C_T p.1 s p.2.1 s' p.2.2 -
      ∫ E in Set.Icc (2 * m) B, jcKernel mu s s' k k' z (p, E) ∂μ_E := by
    rintro ⟨T, y, y'⟩
    by_cases hT : 0 ≤ T
    · dsimp only
      rw [hDT_pos T y y' hT, smul_sub, ← integral_smul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun E => ?_)
      simp only [jcKernel, ite_eq_left hT, smul_smul]
      rw [← jc_exp_mul_real_exp, add_sub_assoc, Complex.exp_add]
      congr 1; ring
    · simp only [hDT_neg T y y' (not_le.mp hT), jcKernel, ite_eq_right hT, zero_smul, integral_zero,
        sub_zero]
  have hcauchy : ∫ p : ℝ × Vec2 × Vec2, ∫ E in Set.Icc (2 * m) B,
      jcKernel mu s s' k k' z (p, E) ∂μ_E = cauchySpectral m B μ_E mu z s k s' k' := by
    rw [integral_integral_swap (f := fun p E => jcKernel mu s s' k k' z (p, E)) hG]
    exact setIntegral_congr_fun measurableSet_Icc fun E hE =>
      jc_integral_kernel mu s s' k k' (lt_of_lt_of_le hz_re hE.1)
  have hrem : laplaceRemainder D_T z s k s' k' =
      JVal z s k s' k' - cauchySpectral m B μ_E mu z s k s' k' := by
    unfold laplaceRemainder
    rw [integral_congr_ae (Eventually.of_forall hsplit), integral_sub hCT_int hG.integral_prod_left,
      hcauchy, hJ_def]
  rw [hrem, sub_add_cancel]

/-- Initial agreement `JVal = laplaceRemainder D_T + cauchySpectral mu` derived directly from
the exponential decay of `D_T` (no separate `hCT_int` assumption): `C_T`'s integrand is
automatically integrable as the sum of the exponentially decaying `D_T` integrand and the
spectral Cauchy kernel. -/
theorem sec5_initial_agreement_from_DT_decay
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (m B C_D ε C_neg ρ_neg r : ℝ)
    (hm : 0 < m) (hB : 2 * m < B) (hCD : 0 < C_D) (hε : 0 < ε)
    (_hCneg : 0 < C_neg) (hρ : 0 < ρ_neg) (hr_pos : 0 < r)
    (hr_ε : r ≤ ε / 2) (hr_ρ : r ≤ ρ_neg / 2) (hr_m : r ≤ m / 2)
    (μ_E : Measure ℝ) [IsFiniteMeasure μ_E]
    (C_T D_T : ℝ → ℝ → Vec2 → ℝ → Vec2 → V)
    (mu : ℝ → ℝ → Vec2 → ℝ → Vec2 → V)
    (s s' : ℝ) (k k' : CVec2) (z : ℂ)
    (hz_ball : ‖z - (2 * m : ℂ)‖ < r) (hz_re : z.re < 2 * m)
    (hk : imNorm2 k < r) (hk' : imNorm2 k' < r)
    (hD_meas : AEStronglyMeasurable (fun p : ℝ × Vec2 × Vec2 => D_T p.1 s p.2.1 s' p.2.2) volume)
    (hD_pos : ∀ T : ℝ, ∀ y y' : Vec2, 0 ≤ T →
      ‖D_T T s y s' y'‖ ≤ C_D * Real.exp (-(2 * m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y')))
    (hD_neg : ∀ T : ℝ, ∀ y y' : Vec2, T < 0 →
      ‖D_T T s y s' y'‖ ≤ C_neg * Real.exp (m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y')))
    (hDT_pos : ∀ T y y', 0 ≤ T →
      D_T T s y s' y' = C_T T s y s' y' -
        ∫ E in Set.Icc (2 * m) B, ((Real.exp (-T * E) : ℝ) : ℂ) • mu E s y s' y' ∂μ_E)
    (hDT_neg : ∀ T y y', T < 0 → D_T T s y s' y' = C_T T s y s' y')
    (hmu_meas : AEStronglyMeasurable (fun q : ℝ × Vec2 × Vec2 => mu q.1 s q.2.1 s' q.2.2)
      ((μ_E.restrict (Set.Icc (2 * m) B)).prod volume))
    (hmu_int : ∃ M_mu c_mu : ℝ, 0 ≤ M_mu ∧ imNorm2 k < c_mu ∧ imNorm2 k' < c_mu ∧
      ∀ E ∈ Set.Icc (2 * m) B, ∀ y y' : Vec2,
        ‖mu E s y s' y'‖ ≤ M_mu * Real.exp (-c_mu * (norm2 y + norm2 y'))) :
    (∫ p : ℝ × Vec2 × Vec2, Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 p.2.2)) • C_T p.1 s p.2.1 s' p.2.2) =
      laplaceRemainder D_T z s k s' k' + cauchySpectral m B μ_E mu z s k s' k' := by
  obtain ⟨M_mu, c_mu, hMmu_nn, hk_mu, hk'_mu, hmu_bd⟩ := hmu_int
  have hG := jc_integrable_spectral_kernel m B μ_E mu s s' k k' z hz_re hmu_meas hk_mu hk'_mu hmu_bd
  have hre_z : |z.re - 2 * m| ≤ r := by
    have := Complex.abs_re_le_norm (z - (2 * m : ℂ))
    simpa [Complex.sub_re] using le_trans this hz_ball.le
  set C_tot : ℝ := max C_D C_neg
  have hDT_int : Integrable (fun p : ℝ × Vec2 × Vec2 =>
      Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 p.2.2)) • D_T p.1 s p.2.1 s' p.2.2) volume := by
    have hdom : Integrable (fun p : ℝ × Vec2 × Vec2 =>
        C_tot * (Real.exp (-r * |p.1|) * (Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2)))) volume :=
      ((jc_integrable_exp_neg_mul_abs hr_pos).mul_prod
        ((jc_integrable_exp_neg_mul_norm2 hr_pos).mul_prod (jc_integrable_exp_neg_mul_norm2 hr_pos))).const_mul C_tot
    have hmeas : AEStronglyMeasurable (fun p : ℝ × Vec2 × Vec2 =>
        Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
          Complex.I * cdot2 k' (ofRealVec2 p.2.2)) • D_T p.1 s p.2.1 s' p.2.2) volume := by
      have hc : Measurable (fun p : ℝ × Vec2 × Vec2 =>
          Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
            Complex.I * cdot2 k' (ofRealVec2 p.2.2))) := by
        unfold cdot2 ofRealVec2; fun_prop
      exact hc.aestronglyMeasurable.smul hD_meas
    refine hdom.mono' hmeas (Eventually.of_forall fun ⟨T, y, y'⟩ => ?_)
    dsimp only
    rw [norm_smul, show z * (T : ℂ) + Complex.I * cdot2 k (ofRealVec2 y) - Complex.I * cdot2 k' (ofRealVec2 y') =
      z * (T : ℂ) + (Complex.I * cdot2 k (ofRealVec2 y) - Complex.I * cdot2 k' (ofRealVec2 y')) by ring,
      Complex.exp_add, norm_mul, Complex.norm_exp]
    have hreT : (z * (T : ℂ)).re = z.re * T := by simp [Complex.mul_re]
    rw [hreT]
    have hphase := jc_norm_phase_le k k' y y'
    have hy0 : 0 ≤ norm2 y := Real.sqrt_nonneg _
    have hy'0 : 0 ≤ norm2 y' := Real.sqrt_nonneg _
    have hs0 : 0 ≤ |s| + |s'| := add_nonneg (abs_nonneg s) (abs_nonneg s')
    have hph : Real.exp (z.re * T) * ‖Complex.exp (Complex.I * cdot2 k (ofRealVec2 y) -
        Complex.I * cdot2 k' (ofRealVec2 y'))‖ ≤ Real.exp (z.re * T + r * norm2 y + r * norm2 y') := by
      calc _ ≤ Real.exp (z.re * T) * Real.exp (imNorm2 k * norm2 y + imNorm2 k' * norm2 y') :=
            mul_le_mul_of_nonneg_left hphase (Real.exp_pos _).le
        _ ≤ Real.exp (z.re * T) * Real.exp (r * norm2 y + r * norm2 y') := by gcongr
        _ = Real.exp (z.re * T + r * norm2 y + r * norm2 y') := by rw [← Real.exp_add]; congr 1; ring
    rcases le_or_gt 0 T with hT0 | hTneg
    · have hexp : z.re * T + r * norm2 y + r * norm2 y' +
          (-(2 * m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y')) ≤
          -r * |T| + (-r * norm2 y + -r * norm2 y') := by
        rw [abs_of_nonneg hT0]; nlinarith [(abs_le.mp hre_z).2, hr_ε, hy0, hy'0, hs0, hT0]
      calc _ ≤ Real.exp (z.re * T + r * norm2 y + r * norm2 y') *
            (C_D * Real.exp (-(2 * m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y'))) :=
            mul_le_mul hph (hD_pos T y y' hT0) (norm_nonneg _) (Real.exp_pos _).le
        _ = C_D * (Real.exp (z.re * T + r * norm2 y + r * norm2 y') *
            Real.exp (-(2 * m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y'))) := by ring
        _ ≤ C_tot * (Real.exp (z.re * T + r * norm2 y + r * norm2 y') *
            Real.exp (-(2 * m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y'))) :=
            mul_le_mul_of_nonneg_right (le_max_left C_D C_neg) (by positivity)
        _ = C_tot * Real.exp (z.re * T + r * norm2 y + r * norm2 y' +
            (-(2 * m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y'))) := by rw [← Real.exp_add]
        _ ≤ C_tot * Real.exp (-r * |T| + (-r * norm2 y + -r * norm2 y')) := by gcongr
        _ = C_tot * (Real.exp (-r * |T|) * (Real.exp (-r * norm2 y) * Real.exp (-r * norm2 y'))) := by
            rw [Real.exp_add, Real.exp_add]
    · have hcoeff_T : r ≤ z.re + m := by linarith [(abs_le.mp hre_z).1, hr_m]
      have hT_ineq : (z.re + m) * T ≤ r * T := mul_le_mul_of_nonpos_right hcoeff_T hTneg.le
      have hexp : z.re * T + r * norm2 y + r * norm2 y' +
          (m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y')) ≤
          -r * |T| + (-r * norm2 y + -r * norm2 y') := by
        rw [abs_of_neg hTneg]; nlinarith [hr_ρ, hy0, hy'0, hs0, hT_ineq]
      calc _ ≤ Real.exp (z.re * T + r * norm2 y + r * norm2 y') *
            (C_neg * Real.exp (m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y'))) :=
            mul_le_mul hph (hD_neg T y y' hTneg) (norm_nonneg _) (Real.exp_pos _).le
        _ = C_neg * (Real.exp (z.re * T + r * norm2 y + r * norm2 y') *
            Real.exp (m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y'))) := by ring
        _ ≤ C_tot * (Real.exp (z.re * T + r * norm2 y + r * norm2 y') *
            Real.exp (m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y'))) :=
            mul_le_mul_of_nonneg_right (le_max_right C_D C_neg) (by positivity)
        _ = C_tot * Real.exp (z.re * T + r * norm2 y + r * norm2 y' +
            (m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y'))) := by rw [← Real.exp_add]
        _ ≤ C_tot * Real.exp (-r * |T| + (-r * norm2 y + -r * norm2 y')) := by gcongr
        _ = C_tot * (Real.exp (-r * |T|) * (Real.exp (-r * norm2 y) * Real.exp (-r * norm2 y'))) := by
            rw [Real.exp_add, Real.exp_add]
  have hCT_eq : (fun p : ℝ × Vec2 × Vec2 =>
      Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 p.2.2)) • C_T p.1 s p.2.1 s' p.2.2) =
      fun p : ℝ × Vec2 × Vec2 =>
        Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
          Complex.I * cdot2 k' (ofRealVec2 p.2.2)) • D_T p.1 s p.2.1 s' p.2.2 +
        ∫ E in Set.Icc (2 * m) B, jcKernel mu s s' k k' z (p, E) ∂μ_E := by
    ext ⟨T, y, y'⟩
    by_cases hT : 0 ≤ T
    · dsimp only
      rw [hDT_pos T y y' hT, smul_sub, ← integral_smul]
      have heq : (∫ E in Set.Icc (2 * m) B,
          Complex.exp (z * (T : ℂ) + Complex.I * cdot2 k (ofRealVec2 y) -
            Complex.I * cdot2 k' (ofRealVec2 y')) • (((Real.exp (-T * E) : ℝ) : ℂ) • mu E s y s' y') ∂μ_E) =
          ∫ E in Set.Icc (2 * m) B, jcKernel mu s s' k k' z ((T, y, y'), E) ∂μ_E := by
        refine integral_congr_ae (Eventually.of_forall fun E => ?_)
        simp only [jcKernel, ite_eq_left hT, smul_smul]
        rw [← jc_exp_mul_real_exp, add_sub_assoc, Complex.exp_add]
        congr 1; ring
      rw [heq, sub_add_cancel]
    · simp only [hDT_neg T y y' (not_le.mp hT), jcKernel, ite_eq_right hT, zero_smul, integral_zero, add_zero]
  have hCT_int : Integrable (fun p : ℝ × Vec2 × Vec2 =>
      Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 p.2.2)) • C_T p.1 s p.2.1 s' p.2.2) volume := by
    rw [hCT_eq]
    exact hDT_int.add hG.integral_prod_left
  exact sec5_initial_agreement_hJVal_eq m B r hm hB hr_pos μ_E C_T D_T mu
    (fun z s k s' k' => ∫ p : ℝ × Vec2 × Vec2,
      Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 p.2.2)) • C_T p.1 s p.2.1 s' p.2.2)
    s s' k k' z hz_re rfl hDT_pos hDT_neg hCT_int hmu_meas ⟨M_mu, c_mu, hMmu_nn, hk_mu, hk'_mu, hmu_bd⟩

private lemma jc_norm_fst_le_cnorm2 (k : CVec2) : ‖k.1‖ ≤ cnorm2 k := by
  rw [Complex.norm_def]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Complex.normSq_nonneg _))

private lemma jc_norm_snd_le_cnorm2 (k : CVec2) : ‖k.2‖ ≤ cnorm2 k := by
  rw [Complex.norm_def]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (Complex.normSq_nonneg _))

/-- Four-variable geometric series. -/
private lemma jc_summable_geometric4 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun α : ℕ × ℕ × ℕ × ℕ => x ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2)) := by
  have hone := summable_geometric_of_lt_one hx0 hx1
  have hnn : ∀ n : ℕ, 0 ≤ x ^ n := fun n => pow_nonneg hx0 n
  have htwo := hone.mul_of_nonneg hone hnn hnn
  have hthree := hone.mul_of_nonneg htwo hnn fun p => mul_nonneg (hnn _) (hnn _)
  have hfour := hone.mul_of_nonneg hthree hnn
    fun p => mul_nonneg (hnn _) (mul_nonneg (hnn _) (hnn _))
  refine hfour.congr fun α => ?_
  simp only [pow_add]; ring

/-- A countable family with summable `L¹` norms has an integrable pointwise sum. -/
private lemma jc_integrable_tsum {Q ι V : Type*} [MeasurableSpace Q] {μ : Measure Q} [Countable ι]
    [NormedAddCommGroup V] [CompleteSpace V] {F : ι → Q → V}
    (hF_int : ∀ i, Integrable (F i) μ) (hF_sum : Summable fun i => ∫ q, ‖F i q‖ ∂μ) :
    Integrable (fun q => ∑' i, F i q) μ := by
  have hfin : ∫⁻ q, ∑' i, ‖F i q‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun i => (hF_int i).1.enorm]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hF_int _)]
    exact hF_sum.tsum_ofReal_ne_top
  have hsummable : ∀ᵐ q ∂μ, Summable fun i => F i q := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun i => (hF_int i).1.enorm) hfin] with q hq
    exact Summable.of_norm (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hq.ne))
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun t : Finset ι => Finset.aestronglyMeasurable_fun_sum t fun i _ => (hF_int i).1)
    (hsummable.mono fun q hq => hq.hasSum), ?_⟩
  exact (lintegral_mono fun q => enorm_tsum_le_tsum_enorm).trans_lt hfin.lt_top

/-- Banach-valued total-variation summability of polydisk Taylor substitution for `q`-dependent
relative momenta `k(q), k'(q)` inside a smaller polydisk `cnorm2 ≤ r₁ < r₀`. -/
theorem sec5_banach_polydisk_taylor_substitution
    {Q : Type*} [MeasurableSpace Q] (μ : Measure Q)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (r₀ r₁ C : ℝ) (hr₁ : 0 < r₁) (hr₁_lt : r₁ < r₀) (hC : 0 ≤ C)
    (k k' : Q → CVec2)
    (hk_meas : Measurable (fun q => (k q).1) ∧ Measurable (fun q => (k q).2))
    (hk'_meas : Measurable (fun q => (k' q).1) ∧ Measurable (fun q => (k' q).2))
    (hk_bd : ∀ q, cnorm2 (k q) ≤ r₁) (hk'_bd : ∀ q, cnorm2 (k' q) ≤ r₁)
    (coeff : (ℕ × ℕ × ℕ × ℕ) → Q → V)
    (hcoeff_int : ∀ α, Integrable (coeff α) μ)
    (hcoeff_tv : ∀ α : ℕ × ℕ × ℕ × ℕ,
      ∫ q, ‖coeff α q‖ ∂μ ≤ C * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) :
    let term : (ℕ × ℕ × ℕ × ℕ) → Q → V := fun α q =>
      ((k q).1 ^ α.1 * (k q).2 ^ α.2.1 * (k' q).1 ^ α.2.2.1 * (k' q).2 ^ α.2.2.2) • coeff α q
    Summable (fun α => ∫ q, ‖term α q‖ ∂μ) ∧
    Integrable (fun q => ∑' α, term α q) μ ∧
    ∫ q, (∑' α, term α q) ∂μ = ∑' α, ∫ q, term α q ∂μ := by
  -- Nonnegativity of `C` already follows from `hcoeff_tv`.
  have _ := hC
  intro term
  have hr₀ : 0 < r₀ := hr₁.trans hr₁_lt
  have hterm_bd : ∀ α q, ‖term α q‖ ≤ r₁ ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) * ‖coeff α q‖ := by
    intro α q
    simp only [term, norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simp only [norm_mul, norm_pow, pow_add]
    gcongr
    · exact (jc_norm_fst_le_cnorm2 _).trans (hk_bd q)
    · exact (jc_norm_snd_le_cnorm2 _).trans (hk_bd q)
    · exact (jc_norm_fst_le_cnorm2 _).trans (hk'_bd q)
    · exact (jc_norm_snd_le_cnorm2 _).trans (hk'_bd q)
  have hterm_int : ∀ α, Integrable (term α) μ := by
    intro α
    refine ((hcoeff_int α).norm.const_mul _).mono' ?_ (Eventually.of_forall (hterm_bd α))
    have hmono : Measurable (fun q => (k q).1 ^ α.1 * (k q).2 ^ α.2.1 *
        (k' q).1 ^ α.2.2.1 * (k' q).2 ^ α.2.2.2) :=
      (((hk_meas.1.pow_const _).mul (hk_meas.2.pow_const _)).mul (hk'_meas.1.pow_const _)).mul
        (hk'_meas.2.pow_const _)
    exact hmono.aestronglyMeasurable.smul (hcoeff_int α).1
  have hsum : Summable (fun α => ∫ q, ‖term α q‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun α => integral_nonneg fun q => norm_nonneg _) (fun α => ?_)
      ((jc_summable_geometric4 (div_nonneg hr₁.le hr₀.le) ((div_lt_one hr₀).mpr hr₁_lt)).mul_left C)
    calc ∫ q, ‖term α q‖ ∂μ
        ≤ ∫ q, r₁ ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) * ‖coeff α q‖ ∂μ :=
          integral_mono (hterm_int α).norm ((hcoeff_int α).norm.const_mul _) (hterm_bd α)
      _ = r₁ ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) * ∫ q, ‖coeff α q‖ ∂μ := integral_const_mul _ _
      _ ≤ r₁ ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) *
            (C * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hcoeff_tv α) (pow_nonneg hr₁.le _)
      _ = C * (r₁ / r₀) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) := by
          rw [Real.rpow_neg hr₀.le, Real.rpow_natCast, div_pow]; ring
  exact ⟨hsum, jc_integrable_tsum hterm_int hsum,
    (integral_tsum_of_summable_integral_norm hterm_int hsum).symm⟩

end
end IsingNontrivialScattering
