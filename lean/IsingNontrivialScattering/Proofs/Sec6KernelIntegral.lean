-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open MeasureTheory Filter Topology Metric Set

/-! ### Section 6.1: Explicit Kernel Integral, Holomorphy/Growth of `L_z(r)`, and Cauchy Divided-Difference Splitting -/

/-- Auxiliary real exponential integrability on `(b, ∞)` for `0 < α`. -/
private lemma integrableOn_rexp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) (b : ℝ) :
    IntegrableOn (fun a : ℝ => Real.exp (-α * a)) (Ioi b) := by
  let F : ℝ → ℝ := fun a => -Real.exp (-α * a) / α
  have hderiv : ∀ a ∈ Ici b, HasDerivAt F (Real.exp (-α * a)) a := by
    intro a _
    have h1 : HasDerivAt (fun t : ℝ => -α * t) (-α) a := by
      simpa using (hasDerivAt_id a).const_mul (-α)
    have h2 := (h1.exp.neg).div_const α
    convert h2 using 1
    field_simp [ne_of_gt hα]
  have htend : Tendsto F atTop (nhds 0) := by
    have h1 : Tendsto (fun a : ℝ => Real.exp (-α * a)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    simpa [F] using (h1.neg).div_const α
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun a _ => (Real.exp_pos _).le) htend

/-- Auxiliary improper integral `∫_{a ∈ Ioi b} exp (-c * a) = exp (-c * b) / c` for `0 < c.re`. -/
private lemma integral_Ioi_cexp_neg_mul {c : ℂ} (hc : 0 < c.re) (b : ℝ) :
    ∫ a in Ioi b, Complex.exp (-c * (a : ℂ)) = Complex.exp (-c * (b : ℂ)) / c := by
  have hc_ne : c ≠ 0 := by
    intro h; rw [h] at hc; simp at hc
  let F : ℝ → ℂ := fun a => -Complex.exp (-c * (a : ℂ)) / c
  have hderiv : ∀ a ∈ Ici b, HasDerivAt F (Complex.exp (-c * (a : ℂ))) a := by
    intro a _
    have h1 : HasDerivAt (fun t : ℝ => -c * (t : ℂ)) (-c) a := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := a)).const_mul (-c)
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-c * (t : ℂ)))
        (Complex.exp (-c * (a : ℂ)) * (-c)) a := h1.cexp
    have h3 : HasDerivAt F (-(Complex.exp (-c * (a : ℂ)) * (-c)) / c) a :=
      (h2.neg).div_const c
    convert h3 using 1
    field_simp [hc_ne]
  have hint : IntegrableOn (fun a : ℝ => Complex.exp (-c * (a : ℂ))) (Ioi b) := by
    refine (integrableOn_rexp_neg_mul_Ioi hc b).mono' (by fun_prop) ?_
    filter_upwards with a
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have htend : Tendsto F atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun a : ℝ => Real.exp (-c.re * a) / ‖c‖) atTop (nhds (0 / ‖c‖)) := by
      have hexp : Tendsto (fun a : ℝ => Real.exp (-c.re * a)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
      exact hexp.div_const ‖c‖
    rw [zero_div] at h1
    refine h1.congr (fun a => ?_)
    dsimp only [F]
    rw [norm_div, norm_neg, Complex.norm_exp]
    simp [Complex.mul_re]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  dsimp only [F] at hftc
  rw [hftc]; ring

/-- Auxiliary improper integral `∫_{a ∈ Iic b} exp (c * a) = exp (c * b) / c` for `0 < c.re`. -/
private lemma integral_Iic_cexp_mul {c : ℂ} (hc : 0 < c.re) (b : ℝ) :
    ∫ a in Iic b, Complex.exp (c * (a : ℂ)) = Complex.exp (c * (b : ℂ)) / c := by
  have h1 := integral_comp_neg_Ioi (f := fun a : ℝ => Complex.exp (c * (a : ℂ))) (-b)
  simp only [neg_neg] at h1
  rw [← h1]
  have hcongr : ∫ a in Ioi (-b), Complex.exp (c * ((-a : ℝ) : ℂ)) =
      ∫ a in Ioi (-b), Complex.exp (-c * (a : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun a _ => ?_)
    push_cast; ring_nf
  rw [hcongr, integral_Ioi_cexp_neg_mul hc (-b)]
  push_cast; ring_nf

/-- Middle-interval exact integration proving `∫ a in min 0 r..max 0 r, exp(...) = lszMiddleIntegral`. -/
private lemma intervalIntegral_lszMiddle (z ω₁ ω₂ : ℂ) (r : ℝ) :
    ∫ a in min 0 r..max 0 r,
      Complex.exp (z * ((r : ℂ) - (a : ℂ)) / 2 - ω₁ * ((|r - a| : ℝ) : ℂ) -
        z * (a : ℂ) / 2 - ω₂ * ((|a| : ℝ) : ℂ)) =
    lszMiddleIntegral z ω₁ ω₂ r := by
  by_cases hr : 0 ≤ r
  · rw [min_eq_left hr, max_eq_right hr]
    unfold lszMiddleIntegral
    simp only [hr, ↓reduceIte]
    set α : ℂ := ω₁ - ω₂ - z
    have hcongr : ∀ a ∈ uIcc (0 : ℝ) r,
        Complex.exp (z * ((r : ℂ) - (a : ℂ)) / 2 - ω₁ * ((|r - a| : ℝ) : ℂ) -
          z * (a : ℂ) / 2 - ω₂ * ((|a| : ℝ) : ℂ)) =
        Complex.exp ((z / 2 - ω₁) * (r : ℂ)) * Complex.exp (α * (a : ℂ)) := by
      intro a ha
      rw [Set.uIcc_of_le hr] at ha
      rw [abs_of_nonneg (sub_nonneg.mpr ha.2), abs_of_nonneg ha.1, ← Complex.exp_add]
      congr 1; dsimp only [α]; push_cast; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    by_cases hα : α = 0
    · simp only [hα, ↓reduceIte, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
        sub_zero, Complex.real_smul]
      ring
    · simp only [hα, ↓reduceIte]
      have hderiv : ∀ a ∈ uIcc (0 : ℝ) r,
          HasDerivAt (fun t : ℝ => Complex.exp (α * (t : ℂ)) / α) (Complex.exp (α * (a : ℂ))) a := by
        intro a _
        have h1 : HasDerivAt (fun t : ℝ => α * (t : ℂ)) α a := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := a)).const_mul α
        have h2 := (h1.cexp).div_const α
        convert h2 using 1
        field_simp [hα]
      have hint : IntervalIntegrable (fun a : ℝ => Complex.exp (α * (a : ℂ))) volume 0 r :=
        (by fun_prop : Continuous fun a : ℝ => Complex.exp (α * (a : ℂ))).intervalIntegrable 0 r
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      ring
  · push Not at hr
    rw [min_eq_right hr.le, max_eq_left hr.le]
    unfold lszMiddleIntegral
    simp only [not_le.mpr hr, ↓reduceIte]
    set β : ℂ := ω₂ - ω₁ - z
    have hcongr : ∀ a ∈ uIcc r (0 : ℝ),
        Complex.exp (z * ((r : ℂ) - (a : ℂ)) / 2 - ω₁ * ((|r - a| : ℝ) : ℂ) -
          z * (a : ℂ) / 2 - ω₂ * ((|a| : ℝ) : ℂ)) =
        Complex.exp ((z / 2 + ω₁) * (r : ℂ)) * Complex.exp (β * (a : ℂ)) := by
      intro a ha
      rw [Set.uIcc_of_le hr.le] at ha
      rw [abs_of_nonpos (sub_nonpos.mpr ha.1), abs_of_nonpos ha.2, ← Complex.exp_add]
      congr 1; dsimp only [β]; push_cast; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    by_cases hβ : β = 0
    · simp only [hβ, ↓reduceIte, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
        zero_sub, Complex.real_smul]
      push_cast; ring
    · simp only [hβ, ↓reduceIte]
      have hderiv : ∀ a ∈ uIcc r (0 : ℝ),
          HasDerivAt (fun t : ℝ => Complex.exp (β * (t : ℂ)) / β) (Complex.exp (β * (a : ℂ))) a := by
        intro a _
        have h1 : HasDerivAt (fun t : ℝ => β * (t : ℂ)) β a := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := a)).const_mul β
        have h2 := (h1.cexp).div_const β
        convert h2 using 1
        field_simp [hβ]
      have hint : IntervalIntegrable (fun a : ℝ => Complex.exp (β * (a : ℂ))) volume r 0 :=
        (by fun_prop : Continuous fun a : ℝ => Complex.exp (β * (a : ℂ))).intervalIntegrable r 0
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      ring

/-- Section 6.1 (explicit integral evaluation of `K_z(r)`):
For `Re(ω₁ + ω₂ - z) > 0` and `Re(ω₁ + ω₂ + z) > 0`, the explicit 1D Laplace convolution integral
of Lemma 6.1 equals the closed form `lszKernelK z ω₁ ω₂ r`. -/
theorem sec6_lsz_kernel_integral_eq (z ω₁ ω₂ : ℂ) (r : ℝ)
    (hminus : 0 < (ω₁ + ω₂ - z).re) (hplus : 0 < (ω₁ + ω₂ + z).re) :
    (1 / (4 * ω₁ * ω₂)) *
      ∫ a : ℝ, Complex.exp (z * ((r : ℂ) - (a : ℂ)) / 2 - ω₁ * ((|r - a| : ℝ) : ℂ) -
        z * (a : ℂ) / 2 - ω₂ * ((|a| : ℝ) : ℂ)) =
    lszKernelK z ω₁ ω₂ r := by
  let f : ℝ → ℂ := fun a =>
    Complex.exp (z * ((r : ℂ) - (a : ℂ)) / 2 - ω₁ * ((|r - a| : ℝ) : ℂ) -
      z * (a : ℂ) / 2 - ω₂ * ((|a| : ℝ) : ℂ))
  let m0 : ℝ := min 0 r
  let M0 : ℝ := max 0 r
  have hmM : m0 ≤ M0 := le_trans (min_le_left 0 r) (le_max_left 0 r)
  have hleft_eq : ∀ a ∈ Iic m0,
      f a = Complex.exp ((z / 2 - ω₁) * (r : ℂ)) * Complex.exp ((ω₁ + ω₂ - z) * (a : ℂ)) := by
    intro a ha
    have ha0 : a ≤ 0 := le_trans ha (min_le_left 0 r)
    have har : a ≤ r := le_trans ha (min_le_right 0 r)
    dsimp only [f]
    rw [abs_of_nonneg (sub_nonneg.mpr har), abs_of_nonpos ha0, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hright_eq : ∀ a ∈ Ioi M0,
      f a = Complex.exp ((z / 2 + ω₁) * (r : ℂ)) * Complex.exp (-(ω₁ + ω₂ + z) * (a : ℂ)) := by
    intro a ha
    have ha0 : 0 ≤ a := le_trans (le_max_left 0 r) ha.le
    have har : r ≤ a := le_trans (le_max_right 0 r) ha.le
    dsimp only [f]
    rw [abs_of_nonpos (sub_nonpos.mpr har), abs_of_nonneg ha0, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hint_left : IntegrableOn f (Iic m0) := by
    rw [integrableOn_congr_fun hleft_eq measurableSet_Iic]
    apply Integrable.const_mul
    have hnorm : IntegrableOn (fun a : ℝ => Real.exp ((ω₁ + ω₂ - z).re * a)) (Iic m0) := by
      have h1 := integrableOn_rexp_neg_mul_Ioi hminus (-m0)
      have h2 := h1.comp_neg
      have hset : -Ioi (-m0) = Iio m0 := by ext x; simp
      rw [hset] at h2
      have h3 : IntegrableOn (fun a : ℝ => Real.exp ((ω₁ + ω₂ - z).re * a)) (Iio m0) := by
        refine h2.congr_fun (fun a _ => ?_) measurableSet_Iio
        dsimp only; congr 1; simp only [Complex.sub_re, Complex.add_re]; ring
      exact (integrableOn_Iic_iff_integrableOn_Iio).mpr h3
    refine hnorm.mono' (by fun_prop) ?_
    filter_upwards with a
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hint_mid : IntegrableOn f (Ioc m0 M0) :=
    (by fun_prop : Continuous f).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hint_right : IntegrableOn f (Ioi M0) := by
    rw [integrableOn_congr_fun hright_eq measurableSet_Ioi]
    apply Integrable.const_mul
    have hnorm := integrableOn_rexp_neg_mul_Ioi hplus M0
    refine hnorm.mono' (by fun_prop) ?_
    filter_upwards with a
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hunion1 : Iic m0 ∪ Ioc m0 M0 = Iic M0 := Iic_union_Ioc_eq_Iic hmM
  have hdisj1 : Disjoint (Iic m0) (Ioc m0 M0) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact not_lt.mpr hx1 hx2.1
  have hint_IicM : IntegrableOn f (Iic M0) := by
    rw [← hunion1]; exact hint_left.union hint_mid
  have hunion2 : Iic M0 ∪ Ioi M0 = univ := Iic_union_Ioi
  have hdisj2 : Disjoint (Iic M0) (Ioi M0) := Iic_disjoint_Ioi le_rfl
  have hsplit : ∫ a : ℝ, f a = (∫ a in Iic m0, f a) + (∫ a in Ioc m0 M0, f a) + (∫ a in Ioi M0, f a) := by
    rw [← setIntegral_univ, ← hunion2,
      setIntegral_union hdisj2 measurableSet_Ioi hint_IicM hint_right,
      ← hunion1, setIntegral_union hdisj1 measurableSet_Ioc hint_left hint_mid]
  have hval_left : ∫ a in Iic m0, f a =
      Complex.exp ((z / 2 - ω₁) * (r : ℂ) + (ω₁ + ω₂ - z) * (m0 : ℂ)) / (ω₁ + ω₂ - z) := by
    rw [setIntegral_congr_fun measurableSet_Iic hleft_eq, integral_const_mul,
      integral_Iic_cexp_mul hminus m0, ← mul_div_assoc, ← Complex.exp_add]
  have hval_mid : ∫ a in Ioc m0 M0, f a = lszMiddleIntegral z ω₁ ω₂ r := by
    rw [← intervalIntegral.integral_of_le hmM]
    exact intervalIntegral_lszMiddle z ω₁ ω₂ r
  have hval_right : ∫ a in Ioi M0, f a =
      Complex.exp ((z / 2 + ω₁) * (r : ℂ) - (ω₁ + ω₂ + z) * (M0 : ℂ)) / (ω₁ + ω₂ + z) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hright_eq, integral_const_mul,
      integral_Ioi_cexp_neg_mul hplus M0, ← mul_div_assoc, ← Complex.exp_add]
    congr 2; ring
  change (1 / (4 * ω₁ * ω₂)) * ∫ a : ℝ, f a = lszKernelK z ω₁ ω₂ r
  rw [hsplit, hval_left, hval_mid, hval_right]
  unfold lszKernelK
  dsimp only [m0, M0]

/-- Holomorphy of `z ↦ lszMiddleIntegral z ω₁ ω₂ r` on all of `ℂ` (removable `α = 0` / `β = 0`). -/
private lemma differentiable_lszMiddleIntegral (ω₁ ω₂ : ℂ) (r : ℝ) :
    Differentiable ℂ (fun z : ℂ => lszMiddleIntegral z ω₁ ω₂ r) := by
  let g : ℂ → ℂ := fun w => Complex.exp (w * (r : ℂ))
  have hg : Differentiable ℂ g := by fun_prop
  have hslope : Differentiable ℂ (dslope g 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := univ) univ_mem).mpr hg.differentiableOn)
  have hd : deriv g 0 = (r : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ => w * (r : ℂ)) (r : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (r : ℂ)
    have h2 : HasDerivAt g (Complex.exp ((0 : ℂ) * (r : ℂ)) * (r : ℂ)) 0 := h1.cexp
    rw [h2.deriv]
    simp
  by_cases hr : 0 ≤ r
  · have heq : (fun z : ℂ => lszMiddleIntegral z ω₁ ω₂ r) =
        (fun z : ℂ => Complex.exp ((z / 2 - ω₁) * (r : ℂ)) * dslope g 0 (ω₁ - ω₂ - z)) := by
      ext z
      unfold lszMiddleIntegral
      simp only [hr, ↓reduceIte, dslope]
      by_cases hα : ω₁ - ω₂ - z = 0
      · simp only [hα, ↓reduceIte, Function.update_self, hd]; ring
      · simp only [hα, ↓reduceIte, Function.update_of_ne hα, slope_def_field, g,
          zero_mul, Complex.exp_zero, sub_zero]
        ring
    rw [heq]
    exact (by fun_prop : Differentiable ℂ fun z : ℂ => Complex.exp ((z / 2 - ω₁) * (r : ℂ))).mul
      (hslope.comp (by fun_prop))
  · have heq : (fun z : ℂ => lszMiddleIntegral z ω₁ ω₂ r) =
        (fun z : ℂ => -Complex.exp ((z / 2 + ω₁) * (r : ℂ)) * dslope g 0 (ω₂ - ω₁ - z)) := by
      ext z
      unfold lszMiddleIntegral
      simp only [hr, ↓reduceIte, dslope]
      by_cases hβ : ω₂ - ω₁ - z = 0
      · simp only [hβ, ↓reduceIte, Function.update_self, hd]; ring
      · simp only [hβ, ↓reduceIte, Function.update_of_ne hβ, slope_def_field, g,
          zero_mul, Complex.exp_zero, sub_zero]
        ring
    rw [heq]
    exact (by fun_prop : Differentiable ℂ fun z : ℂ => -Complex.exp ((z / 2 + ω₁) * (r : ℂ))).mul
      (hslope.comp (by fun_prop))

/-- Section 6.1 (holomorphy and exponential growth bound of `L_z(r)`):
(1) `z ↦ lszKernelL z ω₁ ω₂ r` is holomorphic on `{z | z ≠ -(ω₁ + ω₂)}` (in particular through
    the pole `z = ω₁ + ω₂`);
(2) For `m > 0` and any `ε > 0`, there exist `δ > 0` and `C > 0` such that on the `δ`-neighborhood
    of `(2m, m, m)`, `‖lszKernelL z ω₁ ω₂ r‖ ≤ C * (1 + |r|) * Real.exp (ε * |r|)` for all `r ∈ ℝ`. -/
theorem sec6_lsz_kernel_holo_and_bound :
    (∀ (ω₁ ω₂ : ℂ) (r : ℝ),
      DifferentiableOn ℂ (fun z : ℂ => lszKernelL z ω₁ ω₂ r) { z : ℂ | z ≠ -(ω₁ + ω₂) }) ∧
    (∀ (m ε : ℝ), 0 < m → 0 < ε →
      ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
        ∀ (z ω₁ ω₂ : ℂ) (r : ℝ),
          ‖z - (2 * m : ℂ)‖ < δ → ‖ω₁ - (m : ℂ)‖ < δ → ‖ω₂ - (m : ℂ)‖ < δ →
          ‖lszKernelL z ω₁ ω₂ r‖ ≤ C * (1 + |r|) * Real.exp (ε * |r|)) := by
  constructor
  · intro ω₁ ω₂ r
    unfold lszKernelL
    intro z hz
    have hden : ω₁ + ω₂ + z ≠ 0 := by
      intro h; apply hz; exact eq_neg_of_add_eq_zero_right h
    have h1 : DifferentiableAt ℂ
        (fun w : ℂ => Complex.exp ((w / 2 - ω₁) * (r : ℂ) + (ω₁ + ω₂ - w) * ((min (0 : ℝ) r : ℝ) : ℂ))) z := by
      fun_prop
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (ω₁ + ω₂ - w) * lszMiddleIntegral w ω₁ ω₂ r) z :=
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => ω₁ + ω₂ - w) z).mul
        ((differentiable_lszMiddleIntegral ω₁ ω₂ r) z)
    have h3 : DifferentiableAt ℂ
        (fun w : ℂ => (ω₁ + ω₂ - w) / (ω₁ + ω₂ + w) *
          Complex.exp ((w / 2 + ω₁) * (r : ℂ) - (ω₁ + ω₂ + w) * ((max (0 : ℝ) r : ℝ) : ℂ))) z :=
      ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => ω₁ + ω₂ - w) z).div
        (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => ω₁ + ω₂ + w) z) hden).mul (by fun_prop)
    exact (((h1.add h2).add h3).const_mul (1 / (4 * ω₁ * ω₂))).differentiableWithinAt
  · intro m ε hm hε
    let δ : ℝ := min (m / 4) (ε / 4)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_m : δ ≤ m / 4 := min_le_left _ _
    have hδ_ε : δ ≤ ε / 4 := min_le_right _ _
    let C : ℝ := (1 / (4 * (3 * m / 4) * (3 * m / 4))) * (1 + 3 * δ + 3 * δ / (3 * m))
    have hC_pos : 0 < C := by dsimp [C]; positivity
    refine ⟨δ, C, hδ_pos, hC_pos, fun z ω₁ ω₂ r hz hω₁ hω₂ => ?_⟩
    have hre_z : |z.re - 2 * m| < δ := by
      have := Complex.abs_re_le_norm (z - (2 * m : ℂ))
      simpa [Complex.sub_re] using lt_of_le_of_lt this hz
    have hre_1 : |ω₁.re - m| < δ := by
      have := Complex.abs_re_le_norm (ω₁ - (m : ℂ))
      simpa [Complex.sub_re] using lt_of_le_of_lt this hω₁
    have hre_2 : |ω₂.re - m| < δ := by
      have := Complex.abs_re_le_norm (ω₂ - (m : ℂ))
      simpa [Complex.sub_re] using lt_of_le_of_lt this hω₂
    have hω₁_lb : 3 * m / 4 ≤ ‖ω₁‖ := by
      have h1 : 3 * m / 4 ≤ ω₁.re := by linarith [(abs_lt.mp hre_1).1]
      exact le_trans h1 (le_trans (le_abs_self _) (Complex.abs_re_le_norm ω₁))
    have hω₂_lb : 3 * m / 4 ≤ ‖ω₂‖ := by
      have h1 : 3 * m / 4 ≤ ω₂.re := by linarith [(abs_lt.mp hre_2).1]
      exact le_trans h1 (le_trans (le_abs_self _) (Complex.abs_re_le_norm ω₂))
    have hΩsub : ‖ω₁ + ω₂ - z‖ ≤ 3 * δ := by
      have hrew : ω₁ + ω₂ - z = (ω₁ - (m : ℂ)) + (ω₂ - (m : ℂ)) - (z - (2 * m : ℂ)) := by ring
      rw [hrew]
      calc ‖(ω₁ - (m : ℂ)) + (ω₂ - (m : ℂ)) - (z - (2 * m : ℂ))‖
          ≤ ‖(ω₁ - (m : ℂ)) + (ω₂ - (m : ℂ))‖ + ‖z - (2 * m : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖ω₁ - (m : ℂ)‖ + ‖ω₂ - (m : ℂ)‖ + ‖z - (2 * m : ℂ)‖ := by gcongr; exact norm_add_le _ _
        _ ≤ 3 * δ := by linarith
    have hΩadd_lb : 3 * m ≤ ‖ω₁ + ω₂ + z‖ := by
      have hre : 3 * m ≤ (ω₁ + ω₂ + z).re := by
        simp only [Complex.add_re]
        linarith [(abs_lt.mp hre_1).1, (abs_lt.mp hre_2).1, (abs_lt.mp hre_z).1]
      exact le_trans hre (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    have ht1 : ‖Complex.exp ((z / 2 - ω₁) * (r : ℂ) + (ω₁ + ω₂ - z) * ((min (0 : ℝ) r : ℝ) : ℂ))‖ ≤
        Real.exp (ε * |r|) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre_eq : ((z / 2 - ω₁) * (r : ℂ) + (ω₁ + ω₂ - z) * ((min (0 : ℝ) r : ℝ) : ℂ)).re =
          (z.re / 2 - ω₁.re) * r + (ω₁.re + ω₂.re - z.re) * min 0 r := by
        simp [Complex.mul_re, Complex.add_re, Complex.sub_re]
      rw [hre_eq]
      rcases le_total 0 r with hr | hr
      · rw [min_eq_left hr, mul_zero, add_zero]
        have h1 : |(z.re / 2 - ω₁.re) * r| ≤ (3 * δ / 2) * |r| := by
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg r)
          rw [abs_le]
          constructor <;> linarith [(abs_lt.mp hre_z).1, (abs_lt.mp hre_z).2, (abs_lt.mp hre_1).1, (abs_lt.mp hre_1).2]
        have : (z.re / 2 - ω₁.re) * r ≤ (3 * δ / 2) * |r| := le_trans (le_abs_self _) h1
        nlinarith [abs_nonneg r]
      · rw [min_eq_right hr]
        have hcomb : (z.re / 2 - ω₁.re) * r + (ω₁.re + ω₂.re - z.re) * r = (ω₂.re - z.re / 2) * r := by ring
        rw [hcomb]
        have h3 : |(ω₂.re - z.re / 2) * r| ≤ (3 * δ / 2) * |r| := by
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg r)
          rw [abs_le]
          constructor <;> linarith [(abs_lt.mp hre_z).1, (abs_lt.mp hre_z).2, (abs_lt.mp hre_2).1, (abs_lt.mp hre_2).2]
        have : (ω₂.re - z.re / 2) * r ≤ (3 * δ / 2) * |r| := le_trans (le_abs_self _) h3
        nlinarith [abs_nonneg r]
    have ht2_mid : ‖lszMiddleIntegral z ω₁ ω₂ r‖ ≤ |r| * Real.exp (ε * |r|) := by
      rw [← intervalIntegral_lszMiddle z ω₁ ω₂ r]
      have hlen : |max (0 : ℝ) r - min (0 : ℝ) r| = |r| := by
        rcases le_total 0 r with hr | hr
        · rw [max_eq_right hr, min_eq_left hr, sub_zero]
        · rw [max_eq_left hr, min_eq_right hr, zero_sub, abs_neg]
      have hbound : ∀ a ∈ uIoc (min (0 : ℝ) r) (max (0 : ℝ) r),
          ‖Complex.exp (z * ((r : ℂ) - (a : ℂ)) / 2 - ω₁ * ((|r - a| : ℝ) : ℂ) -
            z * (a : ℂ) / 2 - ω₂ * ((|a| : ℝ) : ℂ))‖ ≤ Real.exp (ε * |r|) := by
        intro a ha
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre_e : (z * ((r : ℂ) - (a : ℂ)) / 2 - ω₁ * ((|r - a| : ℝ) : ℂ) -
            z * (a : ℂ) / 2 - ω₂ * ((|a| : ℝ) : ℂ)).re =
            (z.re / 2) * (r - 2 * a) - ω₁.re * |r - a| - ω₂.re * |a| := by
          simp [Complex.sub_re, Complex.mul_re]; ring
        rw [hre_e]
        rcases le_total 0 r with hr | hr
        · rw [min_eq_left hr, max_eq_right hr, Set.uIoc_of_le hr] at ha
          rw [abs_of_nonneg (sub_nonneg.mpr ha.2), abs_of_nonneg ha.1.le, abs_of_nonneg hr]
          have hrew : (z.re / 2) * (r - 2 * a) - ω₁.re * (r - a) - ω₂.re * a =
              (z.re / 2 - ω₁.re) * (r - a) - (z.re / 2 + ω₂.re) * a := by ring
          rw [hrew]
          have hpart1 : (z.re / 2 - ω₁.re) * (r - a) ≤ ε * r := by
            have h1 : z.re / 2 - ω₁.re ≤ ε := by linarith [(abs_lt.mp hre_z).2, (abs_lt.mp hre_1).1]
            have h2 : 0 ≤ r - a := sub_nonneg.mpr ha.2
            have h3 : (z.re / 2 - ω₁.re) * (r - a) ≤ ε * (r - a) := mul_le_mul_of_nonneg_right h1 h2
            nlinarith [ha.1]
          have hpart2 : 0 ≤ (z.re / 2 + ω₂.re) * a := by
            have h1 : 0 ≤ z.re / 2 + ω₂.re := by linarith [(abs_lt.mp hre_z).1, (abs_lt.mp hre_2).1]
            exact mul_nonneg h1 ha.1.le
          linarith
        · rw [min_eq_right hr, max_eq_left hr, Set.uIoc_of_le hr] at ha
          rw [abs_of_nonpos (sub_nonpos.mpr ha.1.le), abs_of_nonpos ha.2, abs_of_nonpos hr]
          have hrew : (z.re / 2) * (r - 2 * a) - ω₁.re * -(r - a) - ω₂.re * -a =
              (z.re / 2 + ω₁.re) * (r - a) + (ω₂.re - z.re / 2) * a := by ring
          rw [hrew]
          have hpart1 : (z.re / 2 + ω₁.re) * (r - a) ≤ 0 := by
            have h1 : 0 ≤ z.re / 2 + ω₁.re := by linarith [(abs_lt.mp hre_z).1, (abs_lt.mp hre_1).1]
            exact mul_nonpos_of_nonneg_of_nonpos h1 (sub_nonpos.mpr ha.1.le)
          have hpart2 : (ω₂.re - z.re / 2) * a ≤ ε * (-r) := by
            have h1 : -ε ≤ ω₂.re - z.re / 2 := by linarith [(abs_lt.mp hre_z).2, (abs_lt.mp hre_2).1]
            have h2 : (ω₂.re - z.re / 2) * a ≤ (-ε) * a := mul_le_mul_of_nonpos_right h1 ha.2
            nlinarith [ha.1]
          linarith
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rwa [hlen, mul_comm] at hnorm_int
    have ht2 : ‖(ω₁ + ω₂ - z) * lszMiddleIntegral z ω₁ ω₂ r‖ ≤ (3 * δ) * |r| * Real.exp (ε * |r|) := by
      rw [norm_mul]
      calc ‖ω₁ + ω₂ - z‖ * ‖lszMiddleIntegral z ω₁ ω₂ r‖
          ≤ (3 * δ) * (|r| * Real.exp (ε * |r|)) :=
            mul_le_mul hΩsub ht2_mid (norm_nonneg _) (by positivity)
        _ = (3 * δ) * |r| * Real.exp (ε * |r|) := by ring
    have ht3 : ‖(ω₁ + ω₂ - z) / (ω₁ + ω₂ + z) *
        Complex.exp ((z / 2 + ω₁) * (r : ℂ) - (ω₁ + ω₂ + z) * ((max (0 : ℝ) r : ℝ) : ℂ))‖ ≤
        (3 * δ / (3 * m)) * Real.exp (ε * |r|) := by
      rw [norm_mul, norm_div, Complex.norm_exp]
      have hfrac : ‖ω₁ + ω₂ - z‖ / ‖ω₁ + ω₂ + z‖ ≤ 3 * δ / (3 * m) :=
        div_le_div₀ (by positivity) hΩsub (by positivity) hΩadd_lb
      have hexp : Real.exp ((z / 2 + ω₁) * (r : ℂ) - (ω₁ + ω₂ + z) * ((max (0 : ℝ) r : ℝ) : ℂ)).re ≤
          Real.exp (ε * |r|) := by
        apply Real.exp_le_exp.mpr
        have hre_eq : ((z / 2 + ω₁) * (r : ℂ) - (ω₁ + ω₂ + z) * ((max (0 : ℝ) r : ℝ) : ℂ)).re =
            (z.re / 2 + ω₁.re) * r - (ω₁.re + ω₂.re + z.re) * max 0 r := by
          simp [Complex.sub_re, Complex.mul_re, Complex.add_re]
        rw [hre_eq]
        rcases le_total 0 r with hr | hr
        · rw [max_eq_right hr, abs_of_nonneg hr]
          have hrew : (z.re / 2 + ω₁.re) * r - (ω₁.re + ω₂.re + z.re) * r = -(z.re / 2 + ω₂.re) * r := by ring
          rw [hrew]
          have hpos : 0 ≤ z.re / 2 + ω₂.re := by linarith [(abs_lt.mp hre_z).1, (abs_lt.mp hre_2).1]
          nlinarith
        · rw [max_eq_left hr, mul_zero, sub_zero, abs_of_nonpos hr]
          have hpos : 0 ≤ z.re / 2 + ω₁.re := by linarith [(abs_lt.mp hre_z).1, (abs_lt.mp hre_1).1]
          nlinarith
      exact mul_le_mul hfrac hexp (Real.exp_pos _).le (by positivity)
    unfold lszKernelL
    dsimp only
    rw [norm_mul, norm_div, norm_one]
    have hpre : 1 / ‖4 * ω₁ * ω₂‖ ≤ 1 / (4 * (3 * m / 4) * (3 * m / 4)) := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [norm_mul, norm_mul]
      have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
      rw [h4]
      have hmul : (3 * m / 4) * (3 * m / 4) ≤ ‖ω₁‖ * ‖ω₂‖ :=
        mul_le_mul hω₁_lb hω₂_lb (by positivity) (norm_nonneg _)
      linarith
    have hsum :
        ‖Complex.exp ((z / 2 - ω₁) * (r : ℂ) + (ω₁ + ω₂ - z) * ((min (0 : ℝ) r : ℝ) : ℂ)) +
          (ω₁ + ω₂ - z) * lszMiddleIntegral z ω₁ ω₂ r +
          (ω₁ + ω₂ - z) / (ω₁ + ω₂ + z) *
            Complex.exp ((z / 2 + ω₁) * (r : ℂ) - (ω₁ + ω₂ + z) * ((max (0 : ℝ) r : ℝ) : ℂ))‖ ≤
        (1 + 3 * δ + 3 * δ / (3 * m)) * (1 + |r|) * Real.exp (ε * |r|) := by
      have hcoeff : 1 + 3 * δ * |r| + 3 * δ / (3 * m) ≤ (1 + 3 * δ + 3 * δ / (3 * m)) * (1 + |r|) := by
        have hr0 : 0 ≤ |r| := abs_nonneg r
        have hdm : 0 ≤ 3 * δ / (3 * m) := by positivity
        nlinarith
      calc _ ≤ ‖Complex.exp ((z / 2 - ω₁) * (r : ℂ) + (ω₁ + ω₂ - z) * ((min (0 : ℝ) r : ℝ) : ℂ)) +
              (ω₁ + ω₂ - z) * lszMiddleIntegral z ω₁ ω₂ r‖ +
            ‖(ω₁ + ω₂ - z) / (ω₁ + ω₂ + z) *
              Complex.exp ((z / 2 + ω₁) * (r : ℂ) - (ω₁ + ω₂ + z) * ((max (0 : ℝ) r : ℝ) : ℂ))‖ :=
            norm_add_le _ _
        _ ≤ ‖Complex.exp ((z / 2 - ω₁) * (r : ℂ) + (ω₁ + ω₂ - z) * ((min (0 : ℝ) r : ℝ) : ℂ))‖ +
            ‖(ω₁ + ω₂ - z) * lszMiddleIntegral z ω₁ ω₂ r‖ +
            ‖(ω₁ + ω₂ - z) / (ω₁ + ω₂ + z) *
              Complex.exp ((z / 2 + ω₁) * (r : ℂ) - (ω₁ + ω₂ + z) * ((max (0 : ℝ) r : ℝ) : ℂ))‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ Real.exp (ε * |r|) + (3 * δ) * |r| * Real.exp (ε * |r|) +
            (3 * δ / (3 * m)) * Real.exp (ε * |r|) := by linarith [ht1, ht2, ht3]
        _ = (1 + 3 * δ * |r| + 3 * δ / (3 * m)) * Real.exp (ε * |r|) := by ring
        _ ≤ (1 + 3 * δ + 3 * δ / (3 * m)) * (1 + |r|) * Real.exp (ε * |r|) :=
            mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
    calc (1 / ‖4 * ω₁ * ω₂‖) *
          ‖Complex.exp ((z / 2 - ω₁) * (r : ℂ) + (ω₁ + ω₂ - z) * ((min (0 : ℝ) r : ℝ) : ℂ)) +
            (ω₁ + ω₂ - z) * lszMiddleIntegral z ω₁ ω₂ r +
            (ω₁ + ω₂ - z) / (ω₁ + ω₂ + z) *
              Complex.exp ((z / 2 + ω₁) * (r : ℂ) - (ω₁ + ω₂ + z) * ((max (0 : ℝ) r : ℝ) : ℂ))‖
        ≤ (1 / (4 * (3 * m / 4) * (3 * m / 4))) *
            ((1 + 3 * δ + 3 * δ / (3 * m)) * (1 + |r|) * Real.exp (ε * |r|)) :=
          mul_le_mul hpre hsum (norm_nonneg _) (by positivity)
      _ = C * (1 + |r|) * Real.exp (ε * |r|) := by dsimp [C]; ring

/-- Section 6.1 (analytic factor multiplying a Cauchy integral):
For `g` holomorphic on `ball (2m) r`, `2m < B₁ < 2m + r`, `B₁ ≤ B`, and a finite measure `μ`
with integrable density `ρ` on `[2m, B]`, shortening `[2m, B]` to `[2m, B₁]` splits
`g(z) * ∫_{[2m, B]} ρ(λ)/(λ - z) dμ(λ)` into a holomorphic function `H(z)` on `ball (2m) r'`
plus the Cauchy integral `∫_{[2m, B₁]} (g(λ) ρ(λ))/(λ - z) dμ(λ)` for all off-cut `z ∈ ball (2m) r'`. -/
theorem sec6_divided_difference_cauchy
    (m B B₁ r : ℝ) (hB₁_gt : 2 * m < B₁) (hB₁_lt : B₁ < 2 * m + r) (hB₁_le : B₁ ≤ B)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball (2 * m : ℂ) r))
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ρ : ℝ → ℂ) (hρ : IntegrableOn ρ (Icc (2 * m) B) μ) :
    let r' : ℝ := min (r / 2) ((B₁ - 2 * m) / 2)
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (ball (2 * m : ℂ) r') ∧
      ∀ z ∈ ball (2 * m : ℂ) r', (z.im ≠ 0 ∨ z.re < 2 * m) →
        g z * (∫ lam in Icc (2 * m) B, ρ lam / ((lam : ℂ) - z) ∂μ) =
          H z + ∫ lam in Icc (2 * m) B₁, (g (lam : ℂ) * ρ lam) / ((lam : ℂ) - z) ∂μ := by
  intro r'
  have hr_pos : 0 < r := by linarith
  have hr'_pos : 0 < r' := lt_min (by positivity) (by linarith)
  have hr'_le_r2 : r' ≤ r / 2 := min_le_left _ _
  have hr'_le_B1 : r' ≤ (B₁ - 2 * m) / 2 := min_le_right _ _
  let H₁ : ℂ → ℂ := fun z => -∫ lam in Icc (2 * m) B₁, dslope g (lam : ℂ) z * ρ lam ∂μ
  let H₂ : ℂ → ℂ := fun z => g z * ∫ lam in Ioc B₁ B, ρ lam / ((lam : ℂ) - z) ∂μ
  refine ⟨fun z => H₁ z + H₂ z, ?_, ?_⟩
  · let R₀ : ℝ := max (3 * r / 4) ((B₁ - 2 * m + r) / 2)
    have hR₀_lt : R₀ < r := max_lt (by linarith) (by linarith)
    let R₁ : ℝ := (R₀ + r) / 2
    have hR₀_lt_R₁ : R₀ < R₁ := by dsimp [R₁]; linarith
    have hR₁_lt_r : R₁ < r := by dsimp [R₁]; linarith
    have hR₁_pos : 0 < R₁ := by
      have : 0 < R₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      linarith
    have hball_R₁ : closedBall (2 * m : ℂ) R₁ ⊆ ball (2 * m : ℂ) r :=
      closedBall_subset_ball hR₁_lt_r
    have hg_cont_cl : ContinuousOn g (closedBall (2 * m : ℂ) R₁) :=
      hg.continuousOn.mono hball_R₁
    have hg_cont : ContinuousOn g (sphere (2 * m : ℂ) R₁) :=
      hg_cont_cl.mono sphere_subset_closedBall
    obtain ⟨M_g, hMg⟩ := (isCompact_sphere (2 * m : ℂ) R₁).exists_bound_of_continuousOn hg_cont
    have hMg_nonneg : 0 ≤ M_g := by
      have hpt : ((2 * m : ℂ) + (R₁ : ℂ)) ∈ sphere (2 * m : ℂ) R₁ := by
        simp [Complex.norm_real, abs_of_pos hR₁_pos]
      exact le_trans (norm_nonneg _) (hMg _ hpt)
    have hlam_in_R₀ : ∀ lam ∈ Icc (2 * m) B₁, (lam : ℂ) ∈ ball (2 * m : ℂ) R₀ := by
      intro lam hlam
      rw [mem_ball, Complex.dist_eq]
      have h1 : (lam : ℂ) - (2 * m : ℂ) = ((lam - 2 * m : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hlam.1])]
      have hB1_R0 : B₁ - 2 * m < R₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      linarith [hlam.2]
    have hz_in_R₀ : ∀ z ∈ ball (2 * m : ℂ) r', z ∈ ball (2 * m : ℂ) R₀ := fun z hz =>
      ball_subset_ball (le_trans hr'_le_r2 (le_trans (by linarith) (le_max_left _ _))) hz
    have hgap : 0 < R₁ - R₀ := by linarith
    have hdist_sph_ball : ∀ u ∈ sphere (2 * m : ℂ) R₁, ∀ v ∈ ball (2 * m : ℂ) R₀,
        R₁ - R₀ ≤ ‖u - v‖ := by
      intro u hu v hv
      have h1 : dist u (2 * m : ℂ) = R₁ := mem_sphere.mp hu
      have h2 : dist v (2 * m : ℂ) < R₀ := mem_ball.mp hv
      have h3 : dist u (2 * m : ℂ) ≤ dist u v + dist v (2 * m : ℂ) := dist_triangle _ _ _
      rw [Complex.dist_eq] at h3
      have h4 : ‖u - (2 * m : ℂ)‖ = R₁ := by rwa [← Complex.dist_eq]
      have h5 : dist u v = ‖u - v‖ := Complex.dist_eq u v
      linarith
    have hdslope_eq_ci : ∀ lam ∈ Icc (2 * m) B₁, ∀ z ∈ ball (2 * m : ℂ) r',
        dslope g (lam : ℂ) z =
          (2 * Real.pi * Complex.I)⁻¹ •
            ∮ w in C((2 * m : ℂ), R₁), g w / ((w - z) * (w - (lam : ℂ))) := by
      intro lam hlam z hz
      have hlam_ball : (lam : ℂ) ∈ ball (2 * m : ℂ) R₁ :=
        ball_subset_ball hR₀_lt_R₁.le (hlam_in_R₀ lam hlam)
      have hz_ball : z ∈ ball (2 * m : ℂ) R₁ :=
        ball_subset_ball hR₀_lt_R₁.le (hz_in_R₀ z hz)
      have hgz := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        Set.countable_empty hz_ball hg_cont_cl (fun w hw => (hg w (hball_R₁ (ball_subset_closedBall hw.1))).differentiableAt (isOpen_ball.mem_nhds (hball_R₁ (ball_subset_closedBall hw.1))))
      have hglam := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        Set.countable_empty hlam_ball hg_cont_cl (fun w hw => (hg w (hball_R₁ (ball_subset_closedBall hw.1))).differentiableAt (isOpen_ball.mem_nhds (hball_R₁ (ball_subset_closedBall hw.1))))
      by_cases hzl : z = (lam : ℂ)
      · subst hzl
        rw [dslope_same]
        have hder := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
          isOpen_ball hball_R₁ hg hz_ball
        rw [← hder]
        congr 1
        refine circleIntegral.integral_congr hR₁_pos.le (fun w _ => ?_)
        simp [smul_eq_mul, div_eq_mul_inv, sq, mul_comm]
      · rw [dslope_of_ne _ hzl, slope_def_field, ← hgz, ← hglam, ← smul_sub, smul_div_assoc]
        have hint_z : CircleIntegrable (fun w => (w - z)⁻¹ • g w) (2 * m : ℂ) R₁ := by
          apply ContinuousOn.circleIntegrable hR₁_pos.le
          refine (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) (fun w hw h0 => ?_)).smul hg_cont
          change w - z = 0 at h0
          have := hdist_sph_ball w hw z (hz_in_R₀ z hz); rw [h0, norm_zero] at this; linarith
        have hint_l : CircleIntegrable (fun w => (w - (lam : ℂ))⁻¹ • g w) (2 * m : ℂ) R₁ := by
          apply ContinuousOn.circleIntegrable hR₁_pos.le
          refine (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) (fun w hw h0 => ?_)).smul hg_cont
          change w - (lam : ℂ) = 0 at h0
          have := hdist_sph_ball w hw (lam : ℂ) (hlam_in_R₀ lam hlam); rw [h0, norm_zero] at this; linarith
        congr 1
        rw [← circleIntegral.integral_sub hint_z hint_l, div_eq_inv_mul, ← smul_eq_mul,
          ← circleIntegral.integral_smul]
        refine circleIntegral.integral_congr hR₁_pos.le (fun w hw => ?_)
        have hwz : w - z ≠ 0 := by
          intro h0; have := hdist_sph_ball w hw z (hz_in_R₀ z hz); rw [h0, norm_zero] at this; linarith
        have hwl : w - (lam : ℂ) ≠ 0 := by
          intro h0; have := hdist_sph_ball w hw (lam : ℂ) (hlam_in_R₀ lam hlam); rw [h0, norm_zero] at this; linarith
        have hzl' : z - (lam : ℂ) ≠ 0 := sub_ne_zero.mpr hzl
        simp only [smul_eq_mul]
        field_simp [hwz, hwl, hzl']
        ring
    have hH₁_diff : DifferentiableOn ℂ H₁ (ball (2 * m : ℂ) r') := by
      intro z₀ hz₀
      have hball_nhds : ball (2 * m : ℂ) r' ∈ 𝓝 z₀ := isOpen_ball.mem_nhds hz₀
      let F : ℂ → ℝ → ℂ := fun z lam => dslope g (lam : ℂ) z * ρ lam
      let F' : ℂ → ℝ → ℂ := fun z lam =>
        ((2 * Real.pi * Complex.I)⁻¹ •
          ∮ w in C((2 * m : ℂ), R₁), g w / ((w - z) ^ 2 * (w - (lam : ℂ)))) * ρ lam
      have hHasDeriv : ∀ lam ∈ Icc (2 * m) B₁, ∀ z ∈ ball (2 * m : ℂ) r',
          HasDerivAt (fun w => F w lam) (F' z lam) z := by
        intro lam hlam z hz
        have hcongr : (fun w => dslope g (lam : ℂ) w) =ᶠ[𝓝 z]
            (fun w => (2 * Real.pi * Complex.I)⁻¹ •
              ∮ u in C((2 * m : ℂ), R₁), g u / ((u - w) * (u - (lam : ℂ)))) := by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw
          exact hdslope_eq_ci lam hlam w hw
        have hci_deriv : HasDerivAt
            (fun w => ∮ u in C((2 * m : ℂ), R₁), g u / ((u - w) * (u - (lam : ℂ))))
            (∮ u in C((2 * m : ℂ), R₁), g u / ((u - z) ^ 2 * (u - (lam : ℂ)))) z := by
          unfold circleIntegral
          have hball_z : ball (2 * m : ℂ) r' ∈ 𝓝 z := isOpen_ball.mem_nhds hz
          let K : ℂ → ℝ → ℂ := fun w θ =>
            deriv (circleMap (2 * m : ℂ) R₁) θ •
              (g (circleMap (2 * m : ℂ) R₁ θ) /
                ((circleMap (2 * m : ℂ) R₁ θ - w) * (circleMap (2 * m : ℂ) R₁ θ - (lam : ℂ))))
          let K' : ℂ → ℝ → ℂ := fun w θ =>
            deriv (circleMap (2 * m : ℂ) R₁) θ •
              (g (circleMap (2 * m : ℂ) R₁ θ) /
                ((circleMap (2 * m : ℂ) R₁ θ - w) ^ 2 * (circleMap (2 * m : ℂ) R₁ θ - (lam : ℂ))))
          have hK_deriv : ∀ θ, ∀ w ∈ ball (2 * m : ℂ) r', HasDerivAt (fun w => K w θ) (K' w θ) w := by
            intro θ w hw
            have hu_sph := circleMap_mem_sphere (2 * m : ℂ) hR₁_pos.le θ
            have huw : circleMap (2 * m : ℂ) R₁ θ - w ≠ 0 := by
              intro h0; have := hdist_sph_ball _ hu_sph w (hz_in_R₀ w hw); rw [h0, norm_zero] at this; linarith
            have hul : circleMap (2 * m : ℂ) R₁ θ - (lam : ℂ) ≠ 0 := by
              intro h0; have := hdist_sph_ball _ hu_sph (lam : ℂ) (hlam_in_R₀ lam hlam); rw [h0, norm_zero] at this; linarith
            have hsub : HasDerivAt (fun w' : ℂ => circleMap (2 * m : ℂ) R₁ θ - w') (-1) w := by
              simpa [sub_eq_add_neg] using (hasDerivAt_id w).neg.const_add (circleMap (2 * m : ℂ) R₁ θ)
            have hinv : HasDerivAt (fun w' : ℂ => (circleMap (2 * m : ℂ) R₁ θ - w')⁻¹)
                (-(-1) / (circleMap (2 * m : ℂ) R₁ θ - w) ^ 2) w := hsub.inv huw
            have hmul := hinv.const_mul (deriv (circleMap (2 * m : ℂ) R₁) θ *
              (g (circleMap (2 * m : ℂ) R₁ θ) / (circleMap (2 * m : ℂ) R₁ θ - (lam : ℂ))))
            convert hmul using 1
            · ext w'; simp only [K, smul_eq_mul, div_eq_mul_inv, mul_inv]; ring
            · simp only [K', smul_eq_mul, neg_neg, div_eq_mul_inv, mul_inv]; ring
          have hbound_K' : ∀ θ, ∀ w ∈ ball (2 * m : ℂ) r',
              ‖K' w θ‖ ≤ R₁ * (M_g / ((R₁ - R₀) ^ 2 * (R₁ - R₀))) := by
            intro θ w hw
            have hu_sph := circleMap_mem_sphere (2 * m : ℂ) hR₁_pos.le θ
            have hdist_w := hdist_sph_ball _ hu_sph w (hz_in_R₀ w hw)
            have hdist_l := hdist_sph_ball _ hu_sph (lam : ℂ) (hlam_in_R₀ lam hlam)
            dsimp only [K']
            rw [norm_smul, deriv_circleMap, norm_mul, Complex.norm_I, mul_one,
              norm_circleMap_zero, abs_of_pos hR₁_pos, norm_div, norm_mul, norm_pow]
            apply mul_le_mul_of_nonneg_left _ hR₁_pos.le
            exact div_le_div₀ hMg_nonneg (hMg _ hu_sph) (by positivity)
              (mul_le_mul (pow_le_pow_left₀ hgap.le hdist_w 2) hdist_l hgap.le (by positivity))
          have hderiv_cm_cont : Continuous (deriv (circleMap (2 * m : ℂ) R₁)) := by
            have h : deriv (circleMap (2 * m : ℂ) R₁) = fun θ => circleMap 0 R₁ θ * Complex.I :=
              funext (deriv_circleMap _ _)
            rw [h]; exact (continuous_circleMap _ _).mul continuous_const
          have hK_cont : ∀ w ∈ ball (2 * m : ℂ) r', Continuous (K w) := by
            intro w hw
            refine Continuous.smul hderiv_cm_cont ?_
            refine Continuous.div (hg_cont.comp_continuous (continuous_circleMap _ _)
              (fun θ => circleMap_mem_sphere _ hR₁_pos.le θ)) ?_ (fun θ => ?_)
            · exact ((continuous_circleMap _ _).sub continuous_const).mul
                ((continuous_circleMap _ _).sub continuous_const)
            · have hu_sph := circleMap_mem_sphere (2 * m : ℂ) hR₁_pos.le θ
              apply mul_ne_zero
              · intro h0; have := hdist_sph_ball _ hu_sph w (hz_in_R₀ w hw); rw [h0, norm_zero] at this; linarith
              · intro h0; have := hdist_sph_ball _ hu_sph (lam : ℂ) (hlam_in_R₀ lam hlam); rw [h0, norm_zero] at this; linarith
          have hK'_cont : Continuous (K' z) := by
            refine Continuous.smul hderiv_cm_cont ?_
            refine Continuous.div (hg_cont.comp_continuous (continuous_circleMap _ _)
              (fun θ => circleMap_mem_sphere _ hR₁_pos.le θ)) ?_ (fun θ => ?_)
            · exact (((continuous_circleMap _ _).sub continuous_const).pow 2).mul
                ((continuous_circleMap _ _).sub continuous_const)
            · have hu_sph := circleMap_mem_sphere (2 * m : ℂ) hR₁_pos.le θ
              apply mul_ne_zero
              · apply pow_ne_zero; intro h0; have := hdist_sph_ball _ hu_sph z (hz_in_R₀ z hz); rw [h0, norm_zero] at this; linarith
              · intro h0; have := hdist_sph_ball _ hu_sph (lam : ℂ) (hlam_in_R₀ lam hlam); rw [h0, norm_zero] at this; linarith
          have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_z
            (by filter_upwards [hball_z] with w hw; exact (hK_cont w hw).aestronglyMeasurable)
            ((hK_cont z hz).intervalIntegrable 0 (2 * Real.pi))
            hK'_cont.aestronglyMeasurable
            (bound := fun _ => R₁ * (M_g / ((R₁ - R₀) ^ 2 * (R₁ - R₀))))
            (Eventually.of_forall fun θ _ w hw => hbound_K' θ w hw)
            (intervalIntegrable_const (μ := volume))
            (Eventually.of_forall fun θ _ w hw => hK_deriv θ w hw)
          exact hres.2
        have hstep := (hci_deriv.const_smul (2 * Real.pi * Complex.I)⁻¹).congr_of_eventuallyEq hcongr
        exact hstep.mul_const (ρ lam)
      let C₁ : ℝ := (2 * Real.pi)⁻¹ * (2 * Real.pi * R₁ * (M_g / ((R₁ - R₀) ^ 2 * (R₁ - R₀))))
      have hbound_F' : ∀ z ∈ ball (2 * m : ℂ) r', ∀ lam ∈ Icc (2 * m) B₁,
          ‖F' z lam‖ ≤ C₁ * ‖ρ lam‖ := by
        intro z hz lam hlam
        dsimp only [F']
        rw [norm_mul, norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          show ‖(2 : ℂ)‖ = 2 by norm_num]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        dsimp only [C₁]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine circleIntegral.norm_integral_le_of_norm_le_const (c := (2 * m : ℂ)) (R := R₁)
          (C := M_g / ((R₁ - R₀) ^ 2 * (R₁ - R₀))) hR₁_pos.le (fun w hw => ?_)
        have hdist_z := hdist_sph_ball w hw z (hz_in_R₀ z hz)
        have hdist_l := hdist_sph_ball w hw (lam : ℂ) (hlam_in_R₀ lam hlam)
        rw [norm_div, norm_mul, norm_pow]
        exact div_le_div₀ hMg_nonneg (hMg _ hw) (by positivity)
          (mul_le_mul (pow_le_pow_left₀ hgap.le hdist_z 2) hdist_l hgap.le (by positivity))
      let C₀ : ℝ := (2 * Real.pi)⁻¹ * (2 * Real.pi * R₁ * (M_g / ((R₁ - R₀) * (R₁ - R₀))))
      have hρ_B1 : IntegrableOn ρ (Icc (2 * m) B₁) μ :=
        hρ.mono_set (Icc_subset_Icc_right hB₁_le)
      have hF_meas : ∀ z ∈ ball (2 * m : ℂ) r',
          AEStronglyMeasurable (F z) (μ.restrict (Icc (2 * m) B₁)) := by
        intro z hz
        have hcont_d : ContinuousOn (fun lam : ℝ => dslope g (lam : ℂ) z) (Icc (2 * m) B₁) := by
          have hcont_inner : ContinuousOn (fun lam : ℝ =>
              ∮ w in C((2 * m : ℂ), R₁), g w / ((w - z) * (w - (lam : ℂ)))) (Icc (2 * m) B₁) := by
            intro lam₀ hlam₀
            unfold circleIntegral
            refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ =>
                R₁ * (M_g / ((R₁ - R₀) * (R₁ - R₀)))) ?_ ?_ intervalIntegrable_const ?_
            · filter_upwards [self_mem_nhdsWithin] with lam hlam
              have hderiv_cm_cont : Continuous (deriv (circleMap (2 * m : ℂ) R₁)) := by
                have h : deriv (circleMap (2 * m : ℂ) R₁) = fun θ => circleMap 0 R₁ θ * Complex.I :=
                  funext (deriv_circleMap _ _)
                rw [h]; exact (continuous_circleMap _ _).mul continuous_const
              have hcont_θ : Continuous (fun θ : ℝ => deriv (circleMap (2 * m : ℂ) R₁) θ •
                  (g (circleMap (2 * m : ℂ) R₁ θ) /
                    ((circleMap (2 * m : ℂ) R₁ θ - z) * (circleMap (2 * m : ℂ) R₁ θ - (lam : ℂ))))) := by
                refine Continuous.smul hderiv_cm_cont ?_
                refine Continuous.div (hg_cont.comp_continuous (continuous_circleMap _ _)
                  (fun θ => circleMap_mem_sphere _ hR₁_pos.le θ)) ?_ (fun θ => ?_)
                · exact ((continuous_circleMap _ _).sub continuous_const).mul
                    ((continuous_circleMap _ _).sub continuous_const)
                · have hu_sph := circleMap_mem_sphere (2 * m : ℂ) hR₁_pos.le θ
                  apply mul_ne_zero
                  · intro h0; have := hdist_sph_ball _ hu_sph z (hz_in_R₀ z hz); rw [h0, norm_zero] at this; linarith
                  · intro h0; have := hdist_sph_ball _ hu_sph (lam : ℂ) (hlam_in_R₀ lam hlam); rw [h0, norm_zero] at this; linarith
              exact hcont_θ.aestronglyMeasurable
            · filter_upwards [self_mem_nhdsWithin] with lam hlam
              refine Eventually.of_forall fun θ _ => ?_
              have hu_sph := circleMap_mem_sphere (2 * m : ℂ) hR₁_pos.le θ
              have hdist_z := hdist_sph_ball _ hu_sph z (hz_in_R₀ z hz)
              have hdist_l := hdist_sph_ball _ hu_sph (lam : ℂ) (hlam_in_R₀ lam hlam)
              rw [norm_smul, deriv_circleMap, norm_mul, Complex.norm_I, mul_one,
                norm_circleMap_zero, abs_of_pos hR₁_pos, norm_div, norm_mul]
              apply mul_le_mul_of_nonneg_left _ hR₁_pos.le
              exact div_le_div₀ hMg_nonneg (hMg _ hu_sph) (by positivity)
                (mul_le_mul hdist_z hdist_l hgap.le (by positivity))
            · refine Eventually.of_forall fun θ _ => ?_
              have hu_sph := circleMap_mem_sphere (2 * m : ℂ) hR₁_pos.le θ
              have hne : (circleMap (2 * m : ℂ) R₁ θ - z) *
                  (circleMap (2 * m : ℂ) R₁ θ - (lam₀ : ℂ)) ≠ 0 := by
                apply mul_ne_zero
                · intro h0; have := hdist_sph_ball _ hu_sph z (hz_in_R₀ z hz); rw [h0, norm_zero] at this; linarith
                · intro h0; have := hdist_sph_ball _ hu_sph (lam₀ : ℂ) (hlam_in_R₀ lam₀ hlam₀); rw [h0, norm_zero] at this; linarith
              exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact hne))
          exact (hcont_inner.const_smul (2 * Real.pi * Complex.I)⁻¹).congr
            (fun lam hlam => hdslope_eq_ci lam hlam z hz)
        exact (hcont_d.aestronglyMeasurable measurableSet_Icc).mul hρ_B1.aestronglyMeasurable
      have hF'_meas : AEStronglyMeasurable (F' z₀) (μ.restrict (Icc (2 * m) B₁)) := by
        have hcont_inner : ContinuousOn (fun lam : ℝ =>
            ∮ w in C((2 * m : ℂ), R₁), g w / ((w - z₀) ^ 2 * (w - (lam : ℂ)))) (Icc (2 * m) B₁) := by
          intro lam₀ hlam₀
          unfold circleIntegral
          refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ =>
              R₁ * (M_g / ((R₁ - R₀) ^ 2 * (R₁ - R₀)))) ?_ ?_ intervalIntegrable_const ?_
          · filter_upwards [self_mem_nhdsWithin] with lam hlam
            have hderiv_cm_cont : Continuous (deriv (circleMap (2 * m : ℂ) R₁)) := by
              have h : deriv (circleMap (2 * m : ℂ) R₁) = fun θ => circleMap 0 R₁ θ * Complex.I :=
                funext (deriv_circleMap _ _)
              rw [h]; exact (continuous_circleMap _ _).mul continuous_const
            have hcont_θ : Continuous (fun θ : ℝ => deriv (circleMap (2 * m : ℂ) R₁) θ •
                (g (circleMap (2 * m : ℂ) R₁ θ) /
                  ((circleMap (2 * m : ℂ) R₁ θ - z₀) ^ 2 * (circleMap (2 * m : ℂ) R₁ θ - (lam : ℂ))))) := by
              refine Continuous.smul hderiv_cm_cont ?_
              refine Continuous.div (hg_cont.comp_continuous (continuous_circleMap _ _)
                (fun θ => circleMap_mem_sphere _ hR₁_pos.le θ)) ?_ (fun θ => ?_)
              · exact (((continuous_circleMap _ _).sub continuous_const).pow 2).mul
                  ((continuous_circleMap _ _).sub continuous_const)
              · have hu_sph := circleMap_mem_sphere (2 * m : ℂ) hR₁_pos.le θ
                apply mul_ne_zero
                · apply pow_ne_zero; intro h0; have := hdist_sph_ball _ hu_sph z₀ (hz_in_R₀ z₀ hz₀); rw [h0, norm_zero] at this; linarith
                · intro h0; have := hdist_sph_ball _ hu_sph (lam : ℂ) (hlam_in_R₀ lam hlam); rw [h0, norm_zero] at this; linarith
            exact hcont_θ.aestronglyMeasurable
          · filter_upwards [self_mem_nhdsWithin] with lam hlam
            refine Eventually.of_forall fun θ _ => ?_
            have hu_sph := circleMap_mem_sphere (2 * m : ℂ) hR₁_pos.le θ
            have hdist_z := hdist_sph_ball _ hu_sph z₀ (hz_in_R₀ z₀ hz₀)
            have hdist_l := hdist_sph_ball _ hu_sph (lam : ℂ) (hlam_in_R₀ lam hlam)
            rw [norm_smul, deriv_circleMap, norm_mul, Complex.norm_I, mul_one,
              norm_circleMap_zero, abs_of_pos hR₁_pos, norm_div, norm_mul, norm_pow]
            apply mul_le_mul_of_nonneg_left _ hR₁_pos.le
            exact div_le_div₀ hMg_nonneg (hMg _ hu_sph) (by positivity)
              (mul_le_mul (pow_le_pow_left₀ hgap.le hdist_z 2) hdist_l hgap.le (by positivity))
          · refine Eventually.of_forall fun θ _ => ?_
            have hu_sph := circleMap_mem_sphere (2 * m : ℂ) hR₁_pos.le θ
            have hne : (circleMap (2 * m : ℂ) R₁ θ - z₀) ^ 2 *
                (circleMap (2 * m : ℂ) R₁ θ - (lam₀ : ℂ)) ≠ 0 := by
              apply mul_ne_zero
              · apply pow_ne_zero; intro h0; have := hdist_sph_ball _ hu_sph z₀ (hz_in_R₀ z₀ hz₀); rw [h0, norm_zero] at this; linarith
              · intro h0; have := hdist_sph_ball _ hu_sph (lam₀ : ℂ) (hlam_in_R₀ lam₀ hlam₀); rw [h0, norm_zero] at this; linarith
            exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact hne))
        exact ((hcont_inner.const_smul (2 * Real.pi * Complex.I)⁻¹).aestronglyMeasurable measurableSet_Icc).mul
          hρ_B1.aestronglyMeasurable
      have hF_int : Integrable (F z₀) (μ.restrict (Icc (2 * m) B₁)) := by
        refine (hρ_B1.norm.const_mul C₀).mono' (hF_meas z₀ hz₀) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with lam hlam
        dsimp only [F]
        rw [hdslope_eq_ci lam hlam z₀ hz₀, norm_mul, norm_smul, norm_inv, norm_mul, norm_mul,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          show ‖(2 : ℂ)‖ = 2 by norm_num]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        dsimp only [C₀]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine circleIntegral.norm_integral_le_of_norm_le_const (c := (2 * m : ℂ)) (R := R₁)
          (C := M_g / ((R₁ - R₀) * (R₁ - R₀))) hR₁_pos.le (fun w hw => ?_)
        have hdist_z := hdist_sph_ball w hw z₀ (hz_in_R₀ z₀ hz₀)
        have hdist_l := hdist_sph_ball w hw (lam : ℂ) (hlam_in_R₀ lam hlam)
        rw [norm_div, norm_mul]
        exact div_le_div₀ hMg_nonneg (hMg _ hw) (by positivity)
          (mul_le_mul hdist_z hdist_l hgap.le (by positivity))
      have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
        hball_nhds (by filter_upwards [hball_nhds] with z hz; exact hF_meas z hz)
        hF_int hF'_meas
        (bound := fun lam => C₁ * ‖ρ lam‖)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with lam hlam z hz; exact hbound_F' z hz lam hlam)
        (hρ_B1.norm.const_mul C₁)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with lam hlam z hz; exact hHasDeriv lam hlam z hz)
      exact (hdom.2.neg).differentiableAt.differentiableWithinAt
    have hH₂_diff : DifferentiableOn ℂ H₂ (ball (2 * m : ℂ) r') := by
      have hg_sub : DifferentiableOn ℂ g (ball (2 * m : ℂ) r') :=
        hg.mono (ball_subset_ball (by linarith))
      refine hg_sub.mul ?_
      intro z₀ hz₀
      have hball_nhds : ball (2 * m : ℂ) r' ∈ 𝓝 z₀ := isOpen_ball.mem_nhds hz₀
      have hρ_tail : IntegrableOn ρ (Ioc B₁ B) μ :=
        hρ.mono_set (fun x hx => ⟨le_trans hB₁_gt.le hx.1.le, hx.2⟩)
      have hsep : ∀ z ∈ ball (2 * m : ℂ) r', ∀ lam ∈ Ioc B₁ B,
          (B₁ - 2 * m) / 2 ≤ ‖(lam : ℂ) - z‖ := by
        intro z hz lam hlam
        have hz_norm : ‖z - (2 * m : ℂ)‖ < r' := by rwa [← Complex.dist_eq]
        have hzre : |z.re - 2 * m| < r' := by
          have := Complex.abs_re_le_norm (z - (2 * m : ℂ))
          simpa [Complex.sub_re] using lt_of_le_of_lt this hz_norm
        have hre : (B₁ - 2 * m) / 2 ≤ ((lam : ℂ) - z).re := by
          simp only [Complex.sub_re, Complex.ofReal_re]
          linarith [hlam.1, (abs_lt.mp hzre).2]
        exact le_trans hre (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
      have hgap2 : 0 < (B₁ - 2 * m) / 2 := by linarith
      let G : ℂ → ℝ → ℂ := fun z lam => ρ lam / ((lam : ℂ) - z)
      let G' : ℂ → ℝ → ℂ := fun z lam => ρ lam / ((lam : ℂ) - z) ^ 2
      have hinv_meas : ∀ z ∈ ball (2 * m : ℂ) r',
          AEStronglyMeasurable (fun lam : ℝ => ((lam : ℂ) - z)⁻¹) (μ.restrict (Ioc B₁ B)) := by
        intro z hz
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        refine ContinuousOn.inv₀ (by fun_prop) (fun lam hlam h0 => ?_)
        have := hsep z hz lam hlam; rw [h0, norm_zero] at this; linarith
      have hG_meas : ∀ z ∈ ball (2 * m : ℂ) r', AEStronglyMeasurable (G z) (μ.restrict (Ioc B₁ B)) := by
        intro z hz
        have : G z = fun lam => ρ lam * ((lam : ℂ) - z)⁻¹ := by ext lam; simp [G, div_eq_mul_inv]
        rw [this]
        exact hρ_tail.aestronglyMeasurable.mul (hinv_meas z hz)
      have hG'_meas : AEStronglyMeasurable (G' z₀) (μ.restrict (Ioc B₁ B)) := by
        have : G' z₀ = fun lam => ρ lam * (((lam : ℂ) - z₀)⁻¹ * ((lam : ℂ) - z₀)⁻¹) := by
          ext lam; simp [G', div_eq_mul_inv, sq]
        rw [this]
        exact hρ_tail.aestronglyMeasurable.mul ((hinv_meas z₀ hz₀).mul (hinv_meas z₀ hz₀))
      have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G')
        hball_nhds
        (by filter_upwards [hball_nhds] with z hz; exact hG_meas z hz)
        (by
          refine (hρ_tail.norm.const_mul ((B₁ - 2 * m) / 2)⁻¹).mono' (hG_meas z₀ hz₀) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hlam
          dsimp only [G]
          rw [norm_div, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hgap2 (hsep z₀ hz₀ lam hlam)) (norm_nonneg _))
        hG'_meas
        (bound := fun lam => (((B₁ - 2 * m) / 2) ^ 2)⁻¹ * ‖ρ lam‖)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hlam z hz
          dsimp only [G']
          rw [norm_div, norm_pow, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ (pow_pos hgap2 2) (pow_le_pow_left₀ hgap2.le (hsep z hz lam hlam) 2))
            (norm_nonneg _))
        (hρ_tail.norm.const_mul (((B₁ - 2 * m) / 2) ^ 2)⁻¹)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hlam z hz
          have hne : (lam : ℂ) - z ≠ 0 := by
            intro h0; have := hsep z hz lam hlam; rw [h0, norm_zero] at this; linarith
          have ha : HasDerivAt (fun w : ℂ => (lam : ℂ) - w) (-1) z := by
            simpa [sub_eq_add_neg] using (hasDerivAt_id z).neg.const_add (lam : ℂ)
          have hb := (ha.inv hne).const_mul (ρ lam)
          convert hb using 1
          · ext w; simp [G, div_eq_mul_inv]
          · simp [G', div_eq_mul_inv])
      exact hdom.2.differentiableAt.differentiableWithinAt
    exact hH₁_diff.add hH₂_diff
  · intro z hz hoff
    have hsplit_set : Icc (2 * m) B = Icc (2 * m) B₁ ∪ Ioc B₁ B :=
      (Icc_union_Ioc_eq_Icc hB₁_gt.le hB₁_le).symm
    have hdisj : Disjoint (Icc (2 * m) B₁) (Ioc B₁ B) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
    have hne_all : ∀ lam ∈ Icc (2 * m) B, (lam : ℂ) - z ≠ 0 := by
      intro lam hlam h0
      have hzeq : z = (lam : ℂ) := (sub_eq_zero.mp h0).symm
      rw [hzeq] at hoff
      rcases hoff with him | hre
      · exact him (Complex.ofReal_im lam)
      · simp only [Complex.ofReal_re] at hre; linarith [hlam.1]
    have hsep_z : ∃ c > 0, ∀ lam ∈ Icc (2 * m) B, c ≤ ‖(lam : ℂ) - z‖ := by
      rcases hoff with him | hre
      · refine ⟨|z.im|, abs_pos.mpr him, fun lam _ => ?_⟩
        have h1 : |((lam : ℂ) - z).im| ≤ ‖(lam : ℂ) - z‖ := Complex.abs_im_le_norm _
        simpa [Complex.sub_im] using h1
      · refine ⟨2 * m - z.re, by linarith, fun lam hlam => ?_⟩
        have h1 : 2 * m - z.re ≤ ((lam : ℂ) - z).re := by
          simp [Complex.sub_re]; linarith [hlam.1]
        exact le_trans h1 (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    obtain ⟨cz, hcz_pos, hcz⟩ := hsep_z
    have hinv_meas_B1 : AEStronglyMeasurable (fun lam : ℝ => ((lam : ℂ) - z)⁻¹) (μ.restrict (Icc (2 * m) B₁)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
      refine ContinuousOn.inv₀ (by fun_prop) (fun lam hlam => hne_all lam ⟨hlam.1, le_trans hlam.2 hB₁_le⟩)
    have hinv_meas_tail : AEStronglyMeasurable (fun lam : ℝ => ((lam : ℂ) - z)⁻¹) (μ.restrict (Ioc B₁ B)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.inv₀ (by fun_prop) (fun lam hlam => hne_all lam ⟨le_trans hB₁_gt.le hlam.1.le, hlam.2⟩)
    have hρ_B1 : IntegrableOn ρ (Icc (2 * m) B₁) μ :=
      hρ.mono_set (Icc_subset_Icc_right hB₁_le)
    have hρ_t : IntegrableOn ρ (Ioc B₁ B) μ :=
      hρ.mono_set (fun x hx => ⟨le_trans hB₁_gt.le hx.1.le, hx.2⟩)
    have hint_B1 : IntegrableOn (fun lam : ℝ => ρ lam / ((lam : ℂ) - z)) (Icc (2 * m) B₁) μ := by
      refine (hρ_B1.norm.const_mul cz⁻¹).mono'
        (by
          have : (fun lam : ℝ => ρ lam / ((lam : ℂ) - z)) = fun lam => ρ lam * ((lam : ℂ) - z)⁻¹ := by
            ext lam; exact div_eq_mul_inv _ _
          rw [this]; exact hρ_B1.aestronglyMeasurable.mul hinv_meas_B1) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with lam hlam
      rw [norm_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hcz_pos (hcz lam ⟨hlam.1, le_trans hlam.2 hB₁_le⟩))
        (norm_nonneg _)
    have hint_tail : IntegrableOn (fun lam : ℝ => ρ lam / ((lam : ℂ) - z)) (Ioc B₁ B) μ := by
      refine (hρ_t.norm.const_mul cz⁻¹).mono'
        (by
          have : (fun lam : ℝ => ρ lam / ((lam : ℂ) - z)) = fun lam => ρ lam * ((lam : ℂ) - z)⁻¹ := by
            ext lam; exact div_eq_mul_inv _ _
          rw [this]; exact hρ_t.aestronglyMeasurable.mul hinv_meas_tail) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hlam
      rw [norm_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hcz_pos (hcz lam ⟨le_trans hB₁_gt.le hlam.1.le, hlam.2⟩))
        (norm_nonneg _)
    have hsplit_int : ∫ lam in Icc (2 * m) B, ρ lam / ((lam : ℂ) - z) ∂μ =
        (∫ lam in Icc (2 * m) B₁, ρ lam / ((lam : ℂ) - z) ∂μ) +
        (∫ lam in Ioc B₁ B, ρ lam / ((lam : ℂ) - z) ∂μ) := by
      rw [hsplit_set]
      exact setIntegral_union hdisj measurableSet_Ioc hint_B1 hint_tail
    rw [hsplit_int, mul_add]
    dsimp only [H₁, H₂]
    have hg_cont_B1 : ContinuousOn (fun lam : ℝ => g (lam : ℂ)) (Icc (2 * m) B₁) := by
      refine hg.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun lam hlam => ?_)
      rw [mem_ball, Complex.dist_eq]
      have h1 : (lam : ℂ) - (2 * m : ℂ) = ((lam - 2 * m : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hlam.1])]
      linarith [hlam.2]
    obtain ⟨MgB1, hMgB1⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont_B1
    have hMgB1_nn : 0 ≤ MgB1 := le_trans (norm_nonneg _) (hMgB1 (2 * m) ⟨le_rfl, hB₁_gt.le⟩)
    have hint_gρ : IntegrableOn (fun lam : ℝ => (g (lam : ℂ) * ρ lam) / ((lam : ℂ) - z)) (Icc (2 * m) B₁) μ := by
      refine (hρ_B1.norm.const_mul (MgB1 / cz)).mono'
        (by
          have : (fun lam : ℝ => (g (lam : ℂ) * ρ lam) / ((lam : ℂ) - z)) =
              fun lam : ℝ => (g (lam : ℂ) * ρ lam) * ((lam : ℂ) - z)⁻¹ := by
            ext lam; exact div_eq_mul_inv _ _
          rw [this]
          exact ((hg_cont_B1.aestronglyMeasurable measurableSet_Icc).mul hρ_B1.aestronglyMeasurable).mul
            hinv_meas_B1) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with lam hlam
      rw [norm_div, norm_mul]
      calc ‖g (lam : ℂ)‖ * ‖ρ lam‖ / ‖(lam : ℂ) - z‖
          = (‖g (lam : ℂ)‖ / ‖(lam : ℂ) - z‖) * ‖ρ lam‖ := by ring
        _ ≤ (MgB1 / cz) * ‖ρ lam‖ :=
            mul_le_mul_of_nonneg_right
              (div_le_div₀ hMgB1_nn (hMgB1 lam hlam) hcz_pos (hcz lam ⟨hlam.1, le_trans hlam.2 hB₁_le⟩))
              (norm_nonneg _)
    have hint_gzρ : IntegrableOn (fun lam : ℝ => g z * (ρ lam / ((lam : ℂ) - z))) (Icc (2 * m) B₁) μ :=
      hint_B1.const_mul (g z)
    have hpt_id : ∀ lam ∈ Icc (2 * m) B₁,
        -(dslope g (lam : ℂ) z * ρ lam) + (g (lam : ℂ) * ρ lam) / ((lam : ℂ) - z) =
        g z * (ρ lam / ((lam : ℂ) - z)) := by
      intro lam hlam
      have hne : z ≠ (lam : ℂ) := by
        intro h; exact hne_all lam ⟨hlam.1, le_trans hlam.2 hB₁_le⟩ (sub_eq_zero.mpr h.symm)
      rw [dslope_of_ne _ hne, slope_def_field]
      have hsub : (lam : ℂ) - z ≠ 0 := hne_all lam ⟨hlam.1, le_trans hlam.2 hB₁_le⟩
      have hsub' : z - (lam : ℂ) ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hsub, hsub']
      ring
    have hsub_int := integral_sub hint_gρ hint_gzρ
    have hcongr_dslope : ∫ lam in Icc (2 * m) B₁, dslope g (lam : ℂ) z * ρ lam ∂μ =
        ∫ lam in Icc (2 * m) B₁, ((g (lam : ℂ) * ρ lam) / ((lam : ℂ) - z) -
          g z * (ρ lam / ((lam : ℂ) - z))) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Icc (fun lam hlam => ?_)
      have h1 := hpt_id lam hlam
      linear_combination -h1
    rw [hcongr_dslope, hsub_int, integral_const_mul]
    ring

end IsingNontrivialScattering.Proofs
