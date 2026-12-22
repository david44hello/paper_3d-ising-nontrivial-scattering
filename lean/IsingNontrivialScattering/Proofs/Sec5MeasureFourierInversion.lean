-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open Filter Topology MeasureTheory
open scoped ContDiff FourierTransform

private instance isAddHaarMeasure_volume_vec2 :
    (volume : Measure Vec2).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

private theorem continuous_dot2 : Continuous (fun p : Vec2 × Vec2 => dot2 p.1 p.2) := by
  unfold dot2
  fun_prop

private theorem norm_exp_I_mul_real (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I t

private theorem norm_exp_neg_I_mul_real (t : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
  rw [show -Complex.I * (t : ℂ) = Complex.I * ((-t : ℝ) : ℂ) by push_cast; ring]
  exact norm_exp_I_mul_real (-t)

private theorem inner_toLp_eq_dot2 (P X : Vec2) :
    inner ℝ (WithLp.toLp 2 P) (WithLp.toLp 2 X) = dot2 P X := by
  simp only [WithLp.prod_inner_apply, dot2, RCLike.inner_apply, conj_trivial]
  ring

/-- The Fourier transform of a test function on `Vec2`, in the angular-frequency normalisation,
expressed through the Mathlib Fourier transform on the Euclidean plane. -/
private theorem testFourier_eq (f : SchwartzMap (WithLp 2 (ℝ × ℝ)) ℂ) (X : Vec2) :
    ∫ P : Vec2, Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) * f (WithLp.toLp 2 P) =
      (𝓕 f) (WithLp.toLp 2 ((2 * Real.pi)⁻¹ • X)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [SchwartzMap.fourier_coe, Real.fourier_eq',
    ← (WithLp.volume_preserving_toLp ℝ ℝ).integral_comp
      (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  simp only [inner_toLp_eq_dot2, smul_eq_mul]
  congr 2
  simp only [dot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  field_simp

private theorem testFourier_integrable (f : SchwartzMap (WithLp 2 (ℝ × ℝ)) ℂ) :
    Integrable (fun X : Vec2 =>
      ∫ P : Vec2, Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) * f (WithLp.toLp 2 P)) := by
  simp_rw [testFourier_eq]
  have h1 : Integrable (fun Y : Vec2 => (𝓕 f) (WithLp.toLp 2 Y)) :=
    (WithLp.volume_preserving_toLp ℝ ℝ).integrable_comp_of_integrable (𝓕 f).integrable
  exact h1.comp_smul (inv_ne_zero (by positivity))

private theorem testFourier_inversion (f : SchwartzMap (WithLp 2 (ℝ × ℝ)) ℂ) (P : Vec2) :
    ∫ X : Vec2, Complex.exp (Complex.I * ((dot2 P X : ℝ) : ℂ)) *
      (∫ Q : Vec2, Complex.exp (-Complex.I * ((dot2 Q X : ℝ) : ℂ)) * f (WithLp.toLp 2 Q)) =
      (2 * Real.pi : ℂ) ^ 2 * f (WithLp.toLp 2 P) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hinv : ∫ Y : Vec2, Complex.exp (((2 * Real.pi * dot2 Y P : ℝ) : ℂ) * Complex.I) *
      (𝓕 f) (WithLp.toLp 2 Y) = f (WithLp.toLp 2 P) := by
    have h0 : (𝓕⁻ (𝓕 f)) (WithLp.toLp 2 P) = f (WithLp.toLp 2 P) := by
      rw [FourierTransform.fourierInv_fourier_eq]
    rw [← h0, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
      ← (WithLp.volume_preserving_toLp ℝ ℝ).integral_comp
        (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    simp only [inner_toLp_eq_dot2, smul_eq_mul]
  have hscale := Measure.integral_comp_smul (volume : Measure Vec2)
    (fun Y : Vec2 => Complex.exp (((2 * Real.pi * dot2 Y P : ℝ) : ℂ) * Complex.I) *
      (𝓕 f) (WithLp.toLp 2 Y)) (2 * Real.pi)⁻¹
  rw [hinv] at hscale
  simp_rw [testFourier_eq]
  have hfin : Module.finrank ℝ Vec2 = 2 := by simp [Vec2]
  rw [hfin, inv_pow, inv_inv, abs_of_nonneg (by positivity), Complex.real_smul] at hscale
  push_cast at hscale
  rw [← hscale]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only
  congr 2
  simp only [dot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  field_simp

/-- The inversion identity tested against a Schwartz function. -/
private theorem schwartz_measure_inversion
    (σ : Measure (ℝ × Vec2)) [IsFiniteMeasure σ]
    (κ' : ℝ × Vec2 → ℂ) (hκ : Integrable κ' σ) (F : Vec2 → ℂ) (hF : Integrable F)
    (hF_def : ∀ X : Vec2, F X =
      ∫ q : ℝ × Vec2, Complex.exp (Complex.I * ((dot2 q.2 X : ℝ) : ℂ)) * κ' q ∂σ)
    (f : SchwartzMap (WithLp 2 (ℝ × ℝ)) ℂ) :
    ((2 * Real.pi : ℂ) ^ 2) * (∫ q : ℝ × Vec2, f (WithLp.toLp 2 q.2) * κ' q ∂σ) =
      ∫ P : Vec2, f (WithLp.toLp 2 P) *
        (∫ X : Vec2, Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) * F X) := by
  have hf : Integrable (fun P : Vec2 => f (WithLp.toLp 2 P)) :=
    (WithLp.volume_preserving_toLp ℝ ℝ).integrable_comp_of_integrable f.integrable
  set H : Vec2 → ℂ := fun X =>
    ∫ P : Vec2, Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) * f (WithLp.toLp 2 P) with hH_def
  have hH : Integrable H := testFourier_integrable f
  have hint1 : Integrable (Function.uncurry fun (P X : Vec2) =>
      f (WithLp.toLp 2 P) * (Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) * F X))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : Vec2 × Vec2 =>
        Complex.exp (-Complex.I * ((dot2 p.1 p.2 : ℝ) : ℂ))) (volume.prod volume) := by
      have := continuous_dot2
      exact (by fun_prop : Continuous fun p : Vec2 × Vec2 =>
        Complex.exp (-Complex.I * ((dot2 p.1 p.2 : ℝ) : ℂ))).aestronglyMeasurable
    refine ((hf.mul_prod hF).bdd_mul (c := 1) hmeas
      (Eventually.of_forall fun p => (norm_exp_neg_I_mul_real _).le)).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]
    ring
  have hint2 : Integrable (Function.uncurry fun (X : Vec2) (q : ℝ × Vec2) =>
      H X * (Complex.exp (Complex.I * ((dot2 q.2 X : ℝ) : ℂ)) * κ' q)) (volume.prod σ) := by
    have hmeas : AEStronglyMeasurable (fun p : Vec2 × (ℝ × Vec2) =>
        Complex.exp (Complex.I * ((dot2 p.2.2 p.1 : ℝ) : ℂ))) (volume.prod σ) := by
      have hc : Continuous fun p : Vec2 × (ℝ × Vec2) => dot2 p.2.2 p.1 :=
        continuous_dot2.comp (by fun_prop : Continuous fun p : Vec2 × (ℝ × Vec2) => (p.2.2, p.1))
      exact (by fun_prop : Continuous fun p : Vec2 × (ℝ × Vec2) =>
        Complex.exp (Complex.I * ((dot2 p.2.2 p.1 : ℝ) : ℂ))).aestronglyMeasurable
    refine ((hH.mul_prod hκ).bdd_mul (c := 1) hmeas
      (Eventually.of_forall fun p => (norm_exp_I_mul_real _).le)).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]
    ring
  symm
  calc ∫ P : Vec2, f (WithLp.toLp 2 P) *
        (∫ X : Vec2, Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) * F X)
      = ∫ P : Vec2, ∫ X : Vec2, f (WithLp.toLp 2 P) *
          (Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) * F X) := by
        simp_rw [integral_const_mul]
    _ = ∫ X : Vec2, ∫ P : Vec2, f (WithLp.toLp 2 P) *
          (Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) * F X) := integral_integral_swap hint1
    _ = ∫ X : Vec2, H X * F X := by
        refine integral_congr_ae (Eventually.of_forall fun X => ?_)
        simp only [hH_def]
        rw [← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun P => ?_)
        simp only
        ring
    _ = ∫ X : Vec2, ∫ q : ℝ × Vec2,
          H X * (Complex.exp (Complex.I * ((dot2 q.2 X : ℝ) : ℂ)) * κ' q) ∂σ := by
        refine integral_congr_ae (Eventually.of_forall fun X => ?_)
        simp only
        rw [hF_def X, integral_const_mul]
    _ = ∫ q : ℝ × Vec2, (∫ X : Vec2,
          H X * (Complex.exp (Complex.I * ((dot2 q.2 X : ℝ) : ℂ)) * κ' q)) ∂σ :=
        integral_integral_swap hint2
    _ = ∫ q : ℝ × Vec2, (2 * Real.pi : ℂ) ^ 2 * (f (WithLp.toLp 2 q.2) * κ' q) ∂σ := by
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        simp only
        rw [← mul_assoc, ← testFourier_inversion f q.2, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun X => ?_)
        simp only [hH_def]
        ring
    _ = _ := integral_const_mul _ _

private theorem measurableSet_ball2 (r : ℝ) : MeasurableSet (ball2 r) := by
  have hc : Continuous norm2 := by
    unfold norm2 normSq2 dot2
    fun_prop
  exact (isOpen_lt hc continuous_const).measurableSet

private theorem volume_ball2_lt_top (r : ℝ) : volume (ball2 r) < ⊤ := by
  refine (measure_mono (fun P hP => ?_)).trans_lt
    (measure_closedBall_lt_top (x := (0 : Vec2)) (r := r))
  have hP' : Real.sqrt (P.1 * P.1 + P.2 * P.2) < r := hP
  rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le ((Real.abs_le_sqrt ?_).trans hP'.le) ((Real.abs_le_sqrt ?_).trans hP'.le)
  · nlinarith [mul_self_nonneg P.2]
  · nlinarith [mul_self_nonneg P.1]

/-- Fourier inversion for a finite complex measure pushed forward along `(E, P) ↦ P`:
if `κ' : ℝ × Vec2 → ℂ` is `σ`-integrable on a finite measure `σ`, and its spatial Fourier
transform `F X := ∫ q, exp (I * (dot2 q.2 X : ℝ)) * κ' q ∂σ` is integrable on `Vec2`, then for
every bounded measurable `φ : Vec2 → ℂ` vanishing outside `ball2 rP`,
`(2 * Real.pi : ℂ) ^ 2 * ∫ q, φ q.2 * κ' q ∂σ =
  ∫ P in ball2 rP, φ P * (∫ X : Vec2, exp (-I * (dot2 P X : ℝ)) * F X)`. -/
theorem sec5_measure_fourier_inversion
    (σ : Measure (ℝ × Vec2)) [IsFiniteMeasure σ]
    (κ' : ℝ × Vec2 → ℂ) (hκ'_int : Integrable κ' σ)
    (hF_int : Integrable (fun X : Vec2 =>
      ∫ q : ℝ × Vec2, Complex.exp (Complex.I * ((dot2 q.2 X : ℝ) : ℂ)) * κ' q ∂σ) volume)
    (rP : ℝ) (hrP : 0 < rP)
    (φ : Vec2 → ℂ) (hφ_meas : Measurable φ) (hφ_bd : ∃ M : ℝ, ∀ P : Vec2, ‖φ P‖ ≤ M)
    (hφ_supp : ∀ P : Vec2, ¬ norm2 P < rP → φ P = 0) :
    ((2 * Real.pi : ℂ) ^ 2) * (∫ q : ℝ × Vec2, φ q.2 * κ' q ∂σ) =
      ∫ P in ball2 rP, φ P *
        (∫ X : Vec2, Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) *
          (∫ q : ℝ × Vec2, Complex.exp (Complex.I * ((dot2 q.2 X : ℝ) : ℂ)) * κ' q ∂σ)) := by
  have _ := hrP
  set F : Vec2 → ℂ := fun X =>
    ∫ q : ℝ × Vec2, Complex.exp (Complex.I * ((dot2 q.2 X : ℝ) : ℂ)) * κ' q ∂σ with hF_def
  set G : Vec2 → ℂ := fun P =>
    ∫ X : Vec2, Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) * F X with hG_def
  change _ = ∫ P in ball2 rP, φ P * G P
  obtain ⟨M, hM⟩ := hφ_bd
  -- `G` is bounded and continuous.
  set C : ℝ := ∫ X : Vec2, ‖F X‖ with hC_def
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hG_bd : ∀ P, ‖G P‖ ≤ C := by
    intro P
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [norm_mul, norm_exp_neg_I_mul_real, one_mul]
  have hG_cont : Continuous G := by
    refine continuous_of_dominated (bound := fun X => ‖F X‖) (fun P => ?_)
      (fun P => Eventually.of_forall fun X => ?_) hF_int.norm
      (Eventually.of_forall fun X => ?_)
    · have hc : Continuous fun X : Vec2 => dot2 P X :=
        continuous_dot2.comp (by fun_prop : Continuous fun X : Vec2 => (P, X))
      exact (by fun_prop : Continuous fun X : Vec2 =>
        Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ))).aestronglyMeasurable.mul
          hF_int.aestronglyMeasurable
    · simp only [norm_mul, norm_exp_neg_I_mul_real, one_mul, le_refl]
    · have hc : Continuous fun P : Vec2 => dot2 P X :=
        continuous_dot2.comp (by fun_prop : Continuous fun P : Vec2 => (P, X))
      fun_prop
  -- `φ` is integrable for Lebesgue measure, and the right side is a full integral.
  have hφ_zero : ∀ P, P ∉ ball2 rP → φ P = 0 := hφ_supp
  have hφ_vol : Integrable φ := by
    refine (integrableOn_iff_integrable_of_support_subset (s := ball2 rP) ?_).1 ?_
    · intro P hP
      by_contra hcon
      exact hP (hφ_zero P hcon)
    · exact Measure.integrableOn_of_bounded (M := M) (volume_ball2_lt_top rP).ne
        hφ_meas.aestronglyMeasurable (Eventually.of_forall hM)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun P hP => by rw [hφ_zero P hP, zero_mul])]
  -- The dominating measure on the momentum plane.
  set ν : Measure Vec2 := (σ.withDensity fun q => ‖κ' q‖ₑ).map Prod.snd with hν_def
  have hκ_meas : AEMeasurable (fun q => ‖κ' q‖ₑ) σ := hκ'_int.aestronglyMeasurable.enorm
  have : IsFiniteMeasure (σ.withDensity fun q => ‖κ' q‖ₑ) :=
    isFiniteMeasure_withDensity hκ'_int.hasFiniteIntegral.ne
  have : IsFiniteMeasure ν := by rw [hν_def]; infer_instance
  have hφ_ν : Integrable φ ν :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable M (Eventually.of_forall hM)
  have : IsFiniteMeasureOnCompacts (ν + volume) :=
    ⟨fun K hK => by
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  have hφ_mem : MemLp φ 1 (ν + volume) :=
    memLp_one_iff_integrable.2 (hφ_ν.add_measure hφ_vol)
  -- The two sides differ by at most a constant times `ε`.
  have key : ∀ ε : ℝ, 0 < ε → ‖((2 * Real.pi : ℂ) ^ 2) * (∫ q : ℝ × Vec2, φ q.2 * κ' q ∂σ) -
      ∫ P : Vec2, φ P * G P‖ ≤ ((2 * Real.pi) ^ 2 + C) * ε := by
    intro ε hε
    obtain ⟨ψ, hψ_supp, hψ_smooth, hψ_close⟩ :=
      hφ_mem.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl hε
    have hψ_cont : Continuous ψ := hψ_smooth.continuous
    have hdiff_meas : Measurable (φ - ψ) := hφ_meas.sub hψ_cont.measurable
    have hsum : ∫⁻ P, ‖(φ - ψ) P‖ₑ ∂ν + ∫⁻ P, ‖(φ - ψ) P‖ₑ ≤ ENNReal.ofReal ε := by
      rw [← lintegral_add_measure, ← eLpNorm_one_eq_lintegral_enorm hdiff_meas.aestronglyMeasurable]
      exact hψ_close
    -- The test function identity.
    have hψ_eq : ((2 * Real.pi : ℂ) ^ 2) * (∫ q : ℝ × Vec2, ψ q.2 * κ' q ∂σ) =
        ∫ P : Vec2, ψ P * G P := by
      have hsm : ContDiff ℝ ∞ (fun v : WithLp 2 (ℝ × ℝ) => ψ (WithLp.ofLp v)) :=
        hψ_smooth.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff
      have hcs : HasCompactSupport (fun v : WithLp 2 (ℝ × ℝ) => ψ (WithLp.ofLp v)) :=
        hψ_supp.comp_homeomorph (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph
      exact schwartz_measure_inversion σ κ' hκ'_int F hF_int (fun _ => rfl)
        (hcs.toSchwartzMap hsm)
    obtain ⟨N, hN⟩ := hψ_supp.exists_bound_of_continuous hψ_cont
    have hφκ : Integrable (fun q : ℝ × Vec2 => φ q.2 * κ' q) σ :=
      hκ'_int.bdd_mul (c := M) (hφ_meas.comp measurable_snd).aestronglyMeasurable
        (Eventually.of_forall fun q => hM q.2)
    have hψκ : Integrable (fun q : ℝ × Vec2 => ψ q.2 * κ' q) σ :=
      hκ'_int.bdd_mul (c := N) (hψ_cont.comp continuous_snd).aestronglyMeasurable
        (Eventually.of_forall fun q => hN q.2)
    have hφG : Integrable (fun P : Vec2 => φ P * G P) :=
      hφ_vol.mul_bdd (c := C) hG_cont.aestronglyMeasurable (Eventually.of_forall hG_bd)
    have hψG : Integrable (fun P : Vec2 => ψ P * G P) :=
      (hψ_cont.integrable_of_hasCompactSupport hψ_supp).mul_bdd (c := C)
        hG_cont.aestronglyMeasurable (Eventually.of_forall hG_bd)
    have hA : ‖∫ q : ℝ × Vec2, (φ - ψ) q.2 * κ' q ∂σ‖ ≤ ε := by
      rw [← ENNReal.ofReal_le_ofReal_iff hε.le, ofReal_norm]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      refine le_trans (le_of_eq ?_) (le_self_add.trans hsum)
      rw [hν_def, lintegral_map hdiff_meas.enorm measurable_snd,
        lintegral_withDensity_eq_lintegral_mul₀ hκ_meas (g := fun q => ‖(φ - ψ) q.2‖ₑ)
          (hdiff_meas.enorm.comp measurable_snd).aemeasurable]
      refine lintegral_congr fun q => ?_
      simp only [Pi.mul_apply, enorm_mul]
      exact mul_comm _ _
    have hB : ‖∫ P : Vec2, (φ - ψ) P * G P‖ ≤ C * ε := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm,
        ENNReal.ofReal_mul hC]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      calc ∫⁻ P, ‖(φ - ψ) P * G P‖ₑ ≤ ∫⁻ P, ENNReal.ofReal C * ‖(φ - ψ) P‖ₑ := by
            refine lintegral_mono fun P => ?_
            rw [enorm_mul, mul_comm]
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hG_bd P)
        _ = ENNReal.ofReal C * ∫⁻ P, ‖(φ - ψ) P‖ₑ := lintegral_const_mul _ hdiff_meas.enorm
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal ε := by
            gcongr
            exact le_add_self.trans hsum
    have hsplitA : ∫ q : ℝ × Vec2, (φ - ψ) q.2 * κ' q ∂σ =
        (∫ q : ℝ × Vec2, φ q.2 * κ' q ∂σ) - ∫ q : ℝ × Vec2, ψ q.2 * κ' q ∂σ := by
      rw [← integral_sub hφκ hψκ]
      simp only [Pi.sub_apply, sub_mul]
    have hsplitB : ∫ P : Vec2, (φ - ψ) P * G P =
        (∫ P : Vec2, φ P * G P) - ∫ P : Vec2, ψ P * G P := by
      rw [← integral_sub hφG hψG]
      simp only [Pi.sub_apply, sub_mul]
    have hrewrite : ((2 * Real.pi : ℂ) ^ 2) * (∫ q : ℝ × Vec2, φ q.2 * κ' q ∂σ) -
        ∫ P : Vec2, φ P * G P =
        ((2 * Real.pi : ℂ) ^ 2) * (∫ q : ℝ × Vec2, (φ - ψ) q.2 * κ' q ∂σ) -
          ∫ P : Vec2, (φ - ψ) P * G P := by
      rw [hsplitA, hsplitB, mul_sub, hψ_eq]
      ring
    have hnorm : ‖((2 * Real.pi : ℂ) ^ 2)‖ = (2 * Real.pi) ^ 2 := by
      rw [norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [hrewrite]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hnorm, add_mul]
    gcongr
  have hpos : 0 < (2 * Real.pi) ^ 2 + C := by positivity
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ => ?_))
  refine (key (δ / ((2 * Real.pi) ^ 2 + C)) (by positivity)).trans_eq ?_
  rw [zero_add]
  field_simp

end
end IsingNontrivialScattering
