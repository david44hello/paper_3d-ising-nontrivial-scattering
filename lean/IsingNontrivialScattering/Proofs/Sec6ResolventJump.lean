-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.3: Resolvent Laplace Tail, Plemelj Spectral Jump & Connected Scattering Limit -/

/-- Laplace transform of one decaying exponential on the half-line `T > 2c`. -/
private lemma laplace_tail_single (c lam : ℝ) (z : ℂ) (hz : z.re < lam) :
    ∫ T in Set.Ioi (2 * c), Complex.exp (z * (T : ℂ)) * (Real.exp (-(T - 2 * c) * lam) : ℂ) =
      Complex.exp ((2 * c : ℂ) * z) * ((lam : ℂ) - z)⁻¹ := by
  have hre : (z - (lam : ℂ)).re < 0 := by simpa using hz
  have hne : z - (lam : ℂ) ≠ 0 := by
    intro h0
    rw [h0] at hre
    simp at hre
  have hne' : (lam : ℂ) - z ≠ 0 := by
    rw [← neg_sub]
    exact neg_ne_zero.mpr hne
  have hfun : ∀ T : ℝ, Complex.exp (z * (T : ℂ)) * (Real.exp (-(T - 2 * c) * lam) : ℂ) =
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

/-- Joint integrability of the Laplace-weighted spectral density on `(2c, ∞) × [2m, ∞)`. -/
private lemma laplace_tail_integrable (m c : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ρ : ℝ → ℂ) (hρ_int : IntegrableOn ρ (Set.Ici (2 * m)) μ) (z : ℂ) (hz : z.re < 2 * m) :
    Integrable (Function.uncurry fun (T lam : ℝ) =>
      Complex.exp (z * (T : ℂ)) * (Real.exp (-(T - 2 * c) * lam) : ℂ) * ρ lam)
      ((volume.restrict (Set.Ioi (2 * c))).prod (μ.restrict (Set.Ici (2 * m)))) := by
  have hexp : IntegrableOn (fun T : ℝ => Complex.exp ((z - (2 * m : ℝ)) * (T : ℂ)))
      (Set.Ioi (2 * c)) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using hz) _
  have hdom := (hexp.const_mul (Complex.exp ((2 * c * (2 * m) : ℝ) : ℂ))).mul_prod hρ_int
  refine hdom.mono ?_ ?_
  · refine AEStronglyMeasurable.mul ?_ hρ_int.aestronglyMeasurable.comp_snd
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ici)] with p hp
    obtain ⟨hT, hlam⟩ := hp
    simp only [Set.mem_Ioi, Set.mem_Ici] at hT hlam
    simp only [Function.uncurry, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_exp, Complex.norm_exp, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_exp, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    nlinarith [mul_nonneg (sub_nonneg.mpr hT.le) (sub_nonneg.mpr hlam)]

/-- Positive-`T` tail (`T > 2c`) Laplace transform of a complex-valued spectral measure
`ρ(λ) dμ(λ)` on `[2m, ∞)` yields `exp(2 c z) * ∫_{λ ≥ 2m} (λ - z)⁻¹ * ρ(λ) ∂μ` for all
`z : ℂ` with `z.re < 2m` (handling complex matrix elements `⟨u, dE_H(λ) v⟩`). -/
theorem sec6_resolvent_laplace_tail
    (m c : ℝ) (hm : 0 < m) (hc : 0 < c)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ρ : ℝ → ℂ) (hρ_int : IntegrableOn ρ (Set.Ici (2 * m)) μ)
    (z : ℂ) (hz : z.re < 2 * m) :
    ∫ T in Set.Ioi (2 * c), Complex.exp (z * (T : ℂ)) *
      (∫ lam in Set.Ici (2 * m), (Real.exp (-(T - 2 * c) * lam) : ℂ) * ρ lam ∂μ) =
    Complex.exp ((2 * c : ℂ) * z) *
      ∫ lam in Set.Ici (2 * m), ((lam : ℂ) - z)⁻¹ * ρ lam ∂μ := by
  -- The signs of `m` and `c` are part of the setting; the identity itself only needs `hz`.
  have _ := hm
  have _ := hc
  have hinner : ∀ T : ℝ, Complex.exp (z * (T : ℂ)) *
      (∫ lam in Set.Ici (2 * m), (Real.exp (-(T - 2 * c) * lam) : ℂ) * ρ lam ∂μ) =
      ∫ lam in Set.Ici (2 * m),
        Complex.exp (z * (T : ℂ)) * (Real.exp (-(T - 2 * c) * lam) : ℂ) * ρ lam ∂μ := by
    intro T
    rw [← integral_const_mul]
    simp_rw [mul_assoc]
  simp_rw [hinner]
  rw [integral_integral_swap (laplace_tail_integrable m c μ ρ hρ_int z hz), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun lam hlam => ?_
  rw [integral_mul_const, laplace_tail_single c lam z (hz.trans_le hlam), mul_assoc]

/-- The Poisson kernel `π⁻¹ ε / ((λ - E)² + ε²)`. -/
private def poissonKer (ε lam E : ℝ) : ℝ := Real.pi⁻¹ * (ε / ((lam - E) ^ 2 + ε ^ 2))

/-- The jump of the Cauchy kernel across the real axis is `2πi` times the Poisson kernel. -/
private lemma cauchy_jump_eq_poissonKer {ε : ℝ} (hε : 0 < ε) (lam E : ℝ) :
    ((lam : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I))⁻¹ - ((lam : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ =
      (2 * Real.pi * Complex.I) * (poissonKer ε lam E : ℂ) := by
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
  unfold poissonKer
  push_cast
  field_simp
  ring

private lemma norm_inv_sub_le_inv {ε : ℝ} (hε : 0 < ε) (lam : ℝ) (z : ℂ) (hz : |z.im| = ε) :
    ‖((lam : ℂ) - z)⁻¹‖ ≤ ε⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ hε ?_
  have him := Complex.abs_im_le_norm ((lam : ℂ) - z)
  simpa [hz] using him

/-- The Cauchy transform integrand is integrable off the real axis. -/
private lemma cauchy_integrable (μ : Measure ℝ) (ρ : ℝ → ℂ) (hρ_int : Integrable ρ μ)
    {ε : ℝ} (hε : 0 < ε) (z : ℂ) (hz : |z.im| = ε) :
    Integrable (fun lam : ℝ => ((lam : ℂ) - z)⁻¹ * ρ lam) μ := by
  refine hρ_int.bdd_mul (c := ε⁻¹) ?_ (Eventually.of_forall fun lam => norm_inv_sub_le_inv hε lam z hz)
  exact Measurable.aestronglyMeasurable (by fun_prop)

private lemma continuous_poissonKer {ε : ℝ} (hε : 0 < ε) :
    Continuous fun p : ℝ × ℝ => poissonKer ε p.2 p.1 := by
  unfold poissonKer
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun p => ?_)
  positivity

private lemma poissonKer_nonneg {ε : ℝ} (hε : 0 < ε) (lam E : ℝ) : 0 ≤ poissonKer ε lam E := by
  unfold poissonKer
  positivity

private lemma poissonKer_le {ε : ℝ} (hε : 0 < ε) (lam E : ℝ) :
    poissonKer ε lam E ≤ Real.pi⁻¹ * ε⁻¹ := by
  unfold poissonKer
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have hsq : ε⁻¹ * ((lam - E) ^ 2 + ε ^ 2) = ε⁻¹ * (lam - E) ^ 2 + ε := by
    field_simp
  rw [hsq]
  have : 0 ≤ ε⁻¹ * (lam - E) ^ 2 := by positivity
  linarith

/-- Joint integrability of `φ(E) · P_ε(λ - E) · ρ(λ)`. -/
private lemma poisson_prod_integrable (φ : ℝ → ℝ) (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ρ : ℝ → ℂ) (hρ_int : Integrable ρ μ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (Function.uncurry fun (E lam : ℝ) => ((φ E * poissonKer ε lam E : ℝ) : ℂ) * ρ lam)
      (volume.prod μ) := by
  have hφ_int : Integrable (fun E : ℝ => ((φ E * (Real.pi⁻¹ * ε⁻¹) : ℝ) : ℂ)) :=
    ((hφ_cont.integrable_of_hasCompactSupport hφ_supp).mul_const _).ofReal
  refine (hφ_int.mul_prod hρ_int).mono ?_ (Eventually.of_forall fun p => ?_)
  · refine AEStronglyMeasurable.mul ?_ hρ_int.aestronglyMeasurable.comp_snd
    exact (Complex.continuous_ofReal.comp
      ((hφ_cont.comp continuous_fst).mul (continuous_poissonKer hε))).aestronglyMeasurable
  · simp only [Function.uncurry, norm_mul, Complex.norm_real]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← norm_mul, Real.norm_of_nonneg (poissonKer_nonneg hε _ _),
      Real.norm_of_nonneg (by positivity)]
    exact poissonKer_le hε _ _

/-- Rescaling `E = λ + ε u` in the Poisson average. -/
private lemma poisson_average_rescale (φ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (lam : ℝ) :
    ∫ E : ℝ, φ E * poissonKer ε lam E =
      ∫ u : ℝ, φ (lam + ε * u) * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) := by
  have hshift := integral_add_left_eq_self (μ := (volume : Measure ℝ))
    (fun E : ℝ => φ E * poissonKer ε lam E) lam
  have hscale := Measure.integral_comp_mul_left
    (fun x : ℝ => φ (lam + x) * poissonKer ε lam (lam + x)) ε
  rw [hshift, abs_of_pos (inv_pos.mpr hε), smul_eq_mul] at hscale
  have hsolve : ∫ E : ℝ, φ E * poissonKer ε lam E =
      ε * ∫ u : ℝ, φ (lam + ε * u) * poissonKer ε lam (lam + ε * u) := by
    rw [hscale, mul_inv_cancel_left₀ hε.ne']
  rw [hsolve, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hpos : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
  have hden : (lam - (lam + ε * u)) ^ 2 + ε ^ 2 = ε ^ 2 * (1 + u ^ 2) := by ring
  simp only [poissonKer]
  rw [hden]
  field_simp

private lemma integral_normalized_cauchy (C : ℝ) :
    ∫ u : ℝ, C * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) = C := by
  rw [integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq,
    inv_mul_cancel₀ Real.pi_ne_zero, mul_one]

private lemma integrable_normalized_cauchy (C : ℝ) :
    Integrable fun u : ℝ => C * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) :=
  (integrable_inv_one_add_sq.const_mul _).const_mul _

private lemma normalized_cauchy_bound (φ : ℝ → ℝ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) (x u : ℝ) :
    ‖φ x * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹)‖ ≤ C * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) := by
  have hker : 0 ≤ Real.pi⁻¹ * (1 + u ^ 2)⁻¹ := by positivity
  rw [norm_mul, Real.norm_of_nonneg hker]
  exact mul_le_mul_of_nonneg_right (hC x) hker

/-- The Poisson average of a bounded function is bounded by the same constant. -/
private lemma norm_poisson_average_le (φ : ℝ → ℝ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) (lam : ℝ) : ‖∫ E : ℝ, φ E * poissonKer ε lam E‖ ≤ C := by
  rw [poisson_average_rescale φ hε lam]
  exact (norm_integral_le_of_norm_le (integrable_normalized_cauchy C)
    (Eventually.of_forall fun u => normalized_cauchy_bound φ C hC _ u)).trans_eq
      (integral_normalized_cauchy C)

/-- Poisson averages of a bounded continuous function converge pointwise as `ε ↓ 0`. -/
private lemma tendsto_poisson_average (φ : ℝ → ℝ) (hφ_cont : Continuous φ) (C : ℝ)
    (hC : ∀ x, ‖φ x‖ ≤ C) (lam : ℝ) :
    Tendsto (fun ε : ℝ => ∫ E : ℝ, φ E * poissonKer ε lam E)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ lam)) := by
  have hlim : Tendsto (fun ε : ℝ => ∫ u : ℝ, φ (lam + ε * u) * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ u : ℝ, φ lam * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ => C * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹)) ?_ ?_ (integrable_normalized_cauchy C) ?_
    · refine Eventually.of_forall fun ε => ?_
      exact Measurable.aestronglyMeasurable
        ((hφ_cont.measurable.comp (by fun_prop)).mul (by fun_prop))
    · exact Eventually.of_forall fun ε =>
        Eventually.of_forall fun u => normalized_cauchy_bound φ C hC _ u
    · refine Eventually.of_forall fun u => Tendsto.mul_const _ ?_
      have hcont : Continuous fun ε : ℝ => φ (lam + ε * u) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [integral_normalized_cauchy] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (poisson_average_rescale φ hε lam).symm

/-- A continuous function has no jump across the real axis when tested on a compact set. -/
private lemma tendsto_continuous_jump_zero (φ : ℝ → ℝ) (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (h : ℂ → ℂ) (hh_cont : Continuous h) :
    Tendsto (fun ε : ℝ => ∫ E : ℝ, (φ E : ℂ) *
        (h ((E : ℂ) + (ε : ℂ) * Complex.I) - h ((E : ℂ) - (ε : ℂ) * Complex.I)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont : ContinuousOn (fun ε : ℝ => ∫ E : ℝ, (φ E : ℂ) *
      (h ((E : ℂ) + (ε : ℂ) * Complex.I) - h ((E : ℂ) - (ε : ℂ) * Complex.I))) Set.univ := by
    refine continuousOn_integral_of_compact_support hφ_supp ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · intro ε E _ hE
      simp [image_eq_zero_of_notMem_tsupport hE]
  have hlim := (continuousOn_univ.mp hcont).tendsto 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, sub_zero, sub_self, mul_zero,
    integral_zero] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

/-- The Cauchy-transform jump tested against `φ` is the Poisson average integrated against `ρ dμ`. -/
private lemma cauchy_jump_tested (φ : ℝ → ℝ) (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (h : ℂ → ℂ) (hh_cont : Continuous h)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (ρ : ℝ → ℂ) (hρ_int : Integrable ρ μ)
    {ε : ℝ} (hε : 0 < ε) :
    (2 * Real.pi * Complex.I)⁻¹ * ∫ E : ℝ, (φ E : ℂ) *
        ((h ((E : ℂ) + (ε : ℂ) * Complex.I) +
            ∫ lam : ℝ, ((lam : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I))⁻¹ * ρ lam ∂μ) -
          (h ((E : ℂ) - (ε : ℂ) * Complex.I) +
            ∫ lam : ℝ, ((lam : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * ρ lam ∂μ)) =
      (2 * Real.pi * Complex.I)⁻¹ * (∫ E : ℝ, (φ E : ℂ) *
        (h ((E : ℂ) + (ε : ℂ) * Complex.I) - h ((E : ℂ) - (ε : ℂ) * Complex.I))) +
      ∫ lam : ℝ, ((∫ E : ℝ, φ E * poissonKer ε lam E : ℝ) : ℂ) * ρ lam ∂μ := by
  have hprod := poisson_prod_integrable φ hφ_cont hφ_supp μ ρ hρ_int hε
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hjump : ∀ E : ℝ,
      (∫ lam : ℝ, ((lam : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I))⁻¹ * ρ lam ∂μ) -
        (∫ lam : ℝ, ((lam : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * ρ lam ∂μ) =
      (2 * Real.pi * Complex.I) * ∫ lam : ℝ, (poissonKer ε lam E : ℂ) * ρ lam ∂μ := by
    intro E
    rw [← integral_sub
      (cauchy_integrable μ ρ hρ_int hε _ (by simp [abs_of_pos hε]))
      (cauchy_integrable μ ρ hρ_int hε _ (by simp [abs_of_pos hε])), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun lam => ?_)
    simp only
    rw [← sub_mul, cauchy_jump_eq_poissonKer hε, mul_assoc]
  have hsplit : ∀ E : ℝ, (φ E : ℂ) *
        ((h ((E : ℂ) + (ε : ℂ) * Complex.I) +
            ∫ lam : ℝ, ((lam : ℂ) - ((E : ℂ) + (ε : ℂ) * Complex.I))⁻¹ * ρ lam ∂μ) -
          (h ((E : ℂ) - (ε : ℂ) * Complex.I) +
            ∫ lam : ℝ, ((lam : ℂ) - ((E : ℂ) - (ε : ℂ) * Complex.I))⁻¹ * ρ lam ∂μ)) =
      (φ E : ℂ) * (h ((E : ℂ) + (ε : ℂ) * Complex.I) - h ((E : ℂ) - (ε : ℂ) * Complex.I)) +
        (2 * Real.pi * Complex.I) *
          ∫ lam : ℝ, ((φ E * poissonKer ε lam E : ℝ) : ℂ) * ρ lam ∂μ := by
    intro E
    have hpull : ∫ lam : ℝ, ((φ E * poissonKer ε lam E : ℝ) : ℂ) * ρ lam ∂μ =
        (φ E : ℂ) * ∫ lam : ℝ, (poissonKer ε lam E : ℂ) * ρ lam ∂μ := by
      rw [← integral_const_mul]
      simp_rw [Complex.ofReal_mul, mul_assoc]
    rw [hpull, add_sub_add_comm, hjump E]
    ring
  have hh_int : Integrable fun E : ℝ => (φ E : ℂ) *
      (h ((E : ℂ) + (ε : ℂ) * Complex.I) - h ((E : ℂ) - (ε : ℂ) * Complex.I)) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (hφ_supp.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero).mul_right
  have hinner_int : Integrable fun E : ℝ =>
      ∫ lam : ℝ, ((φ E * poissonKer ε lam E : ℝ) : ℂ) * ρ lam ∂μ := hprod.integral_prod_left
  simp_rw [hsplit]
  rw [integral_add hh_int (hinner_int.const_mul _), integral_const_mul, mul_add,
    inv_mul_cancel_left₀ h2pi, integral_integral_swap hprod]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun lam => ?_)
  simp only
  rw [integral_mul_const, integral_complex_ofReal]

/-- Plemelj jump formula for `h(z) + ∫ (λ - z)⁻¹ * ρ(λ) dμ(λ)` against a compactly supported
continuous test `φ : ℝ → ℝ`: the continuous/holomorphic part `h` has zero jump across the real
axis, and `(2πi)⁻¹ ∫ φ(E) (F(E + iε) - F(E - iε)) dE → ∫ φ(λ) * ρ(λ) ∂μ(λ)` as `ε ↓ 0`
(handling complex spectral densities `ρ ∈ L¹(μ)` for off-diagonal matrix elements). -/
theorem sec6_plemelj_jump_of_cauchy_and_holo
    (φ : ℝ → ℝ) (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (h : ℂ → ℂ) (hh_cont : Continuous h)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ρ : ℝ → ℂ) (hρ_int : Integrable ρ μ) :
    let F : ℂ → ℂ := fun z => h z + ∫ lam : ℝ, ((lam : ℂ) - z)⁻¹ * ρ lam ∂μ
    Tendsto (fun ε : ℝ =>
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ E : ℝ, (φ E : ℂ) * (F ((E : ℂ) + (ε : ℂ) * Complex.I) - F ((E : ℂ) - (ε : ℂ) * Complex.I)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ lam : ℝ, (φ lam : ℂ) * ρ lam ∂μ)) := by
  intro F
  obtain ⟨C, hC⟩ := hφ_supp.exists_bound_of_continuous hφ_cont
  have hcauchy : Tendsto
      (fun ε : ℝ => ∫ lam : ℝ, ((∫ E : ℝ, φ E * poissonKer ε lam E : ℝ) : ℂ) * ρ lam ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ lam : ℝ, (φ lam : ℂ) * ρ lam ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun lam => C * ‖ρ lam‖) ?_ ?_
      (hρ_int.norm.const_mul C) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hmeas := (poisson_prod_integrable φ hφ_cont hφ_supp μ ρ hρ_int hε).swap.integral_prod_left
      refine hmeas.aestronglyMeasurable.congr (Eventually.of_forall fun lam => ?_)
      simp only [Function.comp_apply, Prod.swap_prod_mk, Function.uncurry_apply_pair]
      rw [integral_mul_const, integral_complex_ofReal]
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun lam => ?_
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (norm_poisson_average_le φ C hC hε lam) (norm_nonneg _)
    · refine Eventually.of_forall fun lam => Tendsto.mul_const _ ?_
      exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_poisson_average φ hφ_cont C hC lam)
  have hsum := ((tendsto_continuous_jump_zero φ hφ_cont hφ_supp h hh_cont).const_mul
    (2 * Real.pi * Complex.I : ℂ)⁻¹).add hcauchy
  rw [mul_zero, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (cauchy_jump_tested φ hφ_cont hφ_supp h hh_cont μ ρ hρ_int hε).symm

/-- Passage from two-sided Hilbert-space packet convergence `u_out τ → W_out g`, `u_in τ → W_in f`
and the free overlap `freeInner g f` to the connected scattering amplitude
`⟨W_out g, W_in f⟩ - freePair g f` (for the Section 6.3 finite-time jump limit). -/
theorem sec6_spectral_phase_limit_to_connectedAmp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u_out u_in : ℝ → H) (w_out w_in : H) (freeOverlap : ℂ)
    (hout : Tendsto u_out atTop (nhds w_out))
    (hin : Tendsto u_in atTop (nhds w_in)) :
    Tendsto (fun τ : ℝ => @inner ℂ H _ (u_out τ) (u_in τ) - freeOverlap)
      atTop (nhds (@inner ℂ H _ w_out w_in - freeOverlap)) := by
  exact (hout.inner hin).sub_const freeOverlap

end
end IsingNontrivialScattering
