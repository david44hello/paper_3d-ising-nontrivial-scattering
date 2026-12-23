-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open MeasureTheory Filter Topology Metric Set Real
open scoped ContDiff

/-! ### Section 6.4: Angular Strip Uniqueness, Continuous Density Testing at `P = 0`, Slit-Disk Connectedness, and `bar-∂ = 0` / Cauchy-Integral Boundary-to-Subthreshold Continuation -/

private lemma isOpen_complexStrip (δ : ℝ) : IsOpen (complexStrip δ) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

private lemma isPreconnected_complexStrip (δ : ℝ) : IsPreconnected (complexStrip δ) := by
  have hconv : Convex ℝ (complexStrip δ) := by
    intro x hx y hy a b ha hb hab
    change |(a • x + b • y).im| < δ
    have him : (a • x + b • y).im = a * x.im + b * y.im := by
      simp [Complex.real_smul]
    rw [him]
    calc |a * x.im + b * y.im|
        ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * δ + b * δ := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            rw [hb1]; simp; exact hy
          · have h1 : a * |x.im| < a * δ := mul_lt_mul_of_pos_left hx ha_pos
            have h2 : b * |y.im| ≤ b * δ := mul_le_mul_of_nonneg_left hy.le hb
            linarith
      _ = δ := by linear_combination δ * hab
  exact hconv.isPreconnected

/-- 1D identity theorem on a complex strip from vanishing on a nonempty open real set. -/
private lemma eq_zero_on_complexStrip_of_real_open {δ : ℝ} (hδ : 0 < δ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (complexStrip δ))
    {U : Set ℝ} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hzero : ∀ x ∈ U, f (x : ℂ) = 0) :
    ∀ w ∈ complexStrip δ, f w = 0 := by
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
  have hS_open : IsOpen (complexStrip δ) := isOpen_complexStrip δ
  have hana : AnalyticOnNhd ℂ f (complexStrip δ) := hf.analyticOnNhd hS_open
  have hx₀_mem : (x₀ : ℂ) ∈ complexStrip δ := by
    change |((x₀ : ℂ)).im| < δ; simpa using hδ
  have hfreq : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), f z = 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, hx₀_W, hW_sub⟩ := hV
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hW_open (x₀ : ℂ) hx₀_W
    let t : ℝ := min (ε / 2) (r / 2)
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    refine ⟨((x₀ + t : ℝ) : ℂ), ?_, ?_⟩
    · apply hW_sub
      refine ⟨hr_ball ?_, ?_⟩
      · rw [Metric.mem_ball, Complex.dist_eq]
        have hsub : ((x₀ + t : ℝ) : ℂ) - (x₀ : ℂ) = (t : ℂ) := by push_cast; ring
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · intro heq
        have := congrArg Complex.re heq
        simp at this; linarith
    · apply hzero (x₀ + t)
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact hana.eqOn_zero_of_preconnected_of_frequently_eq_zero (isPreconnected_complexStrip δ) hx₀_mem hfreq

/-- Section 6.4 (2-variable angular real-analyticity uniqueness on `S¹ × S¹`):
If `G : ℂ → ℂ → ℂ` is separately holomorphic on the strip `|Im w| < δ` in each variable and
vanishes on `U₀ × V₀` for nonempty open `U₀, V₀ ⊆ ℝ`, then `G θ₁ θ₂ = 0` for ALL `θ₁, θ₂ ∈ ℝ`. -/
theorem sec6_angular_strip_uniqueness
    {δ : ℝ} (hδ : 0 < δ) (G : ℂ → ℂ → ℂ)
    (hdiff2 : ∀ w₁ ∈ complexStrip δ, DifferentiableOn ℂ (G w₁) (complexStrip δ))
    (hdiff1 : ∀ w₂ ∈ complexStrip δ, DifferentiableOn ℂ (fun w₁ => G w₁ w₂) (complexStrip δ))
    {U₀ V₀ : Set ℝ} (hU_open : IsOpen U₀) (hU_ne : U₀.Nonempty)
    (hV_open : IsOpen V₀) (hV_ne : V₀.Nonempty)
    (hzero : ∀ θ₁ ∈ U₀, ∀ θ₂ ∈ V₀, G (θ₁ : ℂ) (θ₂ : ℂ) = 0) :
    ∀ θ₁ θ₂ : ℝ, G (θ₁ : ℂ) (θ₂ : ℂ) = 0 := by
  have hmem_real : ∀ θ : ℝ, (θ : ℂ) ∈ complexStrip δ := fun θ => by
    change |((θ : ℂ)).im| < δ; simpa using hδ
  have hstep1 : ∀ θ₁ ∈ U₀, ∀ θ₂ : ℝ, G (θ₁ : ℂ) (θ₂ : ℂ) = 0 := fun θ₁ hθ₁ θ₂ =>
    eq_zero_on_complexStrip_of_real_open hδ (hdiff2 _ (hmem_real θ₁)) hV_open hV_ne
      (fun x hx => hzero θ₁ hθ₁ x hx) _ (hmem_real θ₂)
  intro θ₁ θ₂
  exact eq_zero_on_complexStrip_of_real_open hδ (hdiff1 _ (hmem_real θ₂)) hU_open hU_ne
    (fun x hx => hstep1 x hx θ₂) _ (hmem_real θ₁)

/-- Section 6.4 (testing a continuous density on an open momentum ball below threshold):
If `g : Vec2 → ℂ` is continuous on an open set `U ⊆ Vec2` and `∫ P, (φ P : ℂ) * g P = 0` for
every smooth (`ContDiff ℝ ∞`) compactly supported real test `φ` with `tsupport φ ⊆ U`, then
`g P = 0` for EVERY `P ∈ U`. -/
theorem sec6_continuous_eq_zero_of_integral_test_eq_zero
    {U : Set Vec2} (hU : IsOpen U) {g : Vec2 → ℂ} (hg : ContinuousOn g U)
    (htest : ∀ φ : Vec2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ P : Vec2, (φ P : ℂ) * g P = 0) :
    ∀ P ∈ U, g P = 0 := by
  have hae : ∀ᵐ P : Vec2, P ∈ U → g P = 0 :=
    hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.locallyIntegrableOn hU.measurableSet)
      (fun φ hφ_diff hφ_supp hφ_sub => by
        simpa [Complex.real_smul] using htest φ hφ_diff hφ_supp hφ_sub)
  intro P hP
  by_contra hne
  have hopen_nz : IsOpen (U ∩ { Q : Vec2 | g Q ≠ 0 }) :=
    hg.isOpen_inter_preimage hU isOpen_ne
  have hne_nz : (U ∩ { Q : Vec2 | g Q ≠ 0 }).Nonempty := ⟨P, hP, hne⟩
  have hpos_vol : 0 < volume (U ∩ { Q : Vec2 | g Q ≠ 0 }) :=
    hopen_nz.measure_pos volume hne_nz
  have hzero_vol : volume (U ∩ { Q : Vec2 | g Q ≠ 0 }) = 0 := by
    rw [ae_iff] at hae
    refine measure_mono_null (fun Q hQ => ?_) hae
    simp only [Set.mem_ofPred_eq, not_imp]
    exact hQ
  rw [hzero_vol] at hpos_vol
  exact lt_irrefl 0 hpos_vol

theorem isOpen_slitDisk (c r : ℝ) : IsOpen (slitDisk c r) := by
  unfold slitDisk
  have hclosed : IsClosed { z : ℂ | z.im = 0 ∧ c ≤ z.re } :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  exact isOpen_ball.sdiff hclosed

theorem isPreconnected_slitDisk (c r : ℝ) (hr : 0 < r) : IsPreconnected (slitDisk c r) := by
  let p₀ : ℂ := ((c - r / 2 : ℝ) : ℂ)
  have hp₀_ball : p₀ ∈ ball (c : ℂ) r := by
    rw [mem_ball, Complex.dist_eq]
    have hsub : p₀ - (c : ℂ) = ((-(r / 2) : ℝ) : ℂ) := by dsimp [p₀]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    linarith
  have hp₀_mem : p₀ ∈ slitDisk c r := by
    refine ⟨hp₀_ball, fun h => ?_⟩
    have hre : p₀.re = c - r / 2 := by simp [p₀]
    linarith [h.2]
  have hpc : IsPathConnected (slitDisk c r) := by
    refine ⟨p₀, hp₀_mem, fun z hz => ?_⟩
    let γ : Path p₀ z :=
      { toFun := fun t => (1 - (t : ℝ)) • p₀ + (t : ℝ) • z
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    refine ⟨γ, fun t => ?_⟩
    have ht : (t : ℝ) ∈ Icc (0 : ℝ) 1 := t.2
    refine ⟨(convex_ball (c : ℂ) r) hp₀_ball hz.1 (by linarith [ht.2]) ht.1 (by ring), fun hbad => ?_⟩
    have him : ((1 - (t : ℝ)) • p₀ + (t : ℝ) • z).im = (t : ℝ) * z.im := by
      simp [p₀, Complex.real_smul]
    have hre : ((1 - (t : ℝ)) • p₀ + (t : ℝ) • z).re = (1 - (t : ℝ)) * (c - r / 2) + (t : ℝ) * z.re := by
      simp [p₀, Complex.real_smul]
    change (((1 - (t : ℝ)) • p₀ + (t : ℝ) • z).im = 0 ∧ c ≤ ((1 - (t : ℝ)) • p₀ + (t : ℝ) • z).re) at hbad
    rw [him, hre] at hbad
    rcases mul_eq_zero.mp hbad.1 with ht0 | hzim0
    · rw [ht0] at hbad; linarith [hbad.2, hr]
    · have hzre_lt : z.re < c := by
        by_contra hge; push Not at hge
        exact hz.2 ⟨hzim0, hge⟩
      have h1 : (1 - (t : ℝ)) * (c - r / 2) ≤ (1 - (t : ℝ)) * c := by nlinarith [ht.2]
      rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
      · rw [← ht0] at hbad; linarith [hbad.2, hr]
      · have h2 : (t : ℝ) * z.re < (t : ℝ) * c := mul_lt_mul_of_pos_left hzre_lt ht_pos
        linarith [hbad.2]
  exact hpc.isConnected.isPreconnected

/-- Cauchy integral `z ↦ ∫ lam in Icc a₀ B, ρ lam / (lam - z) ∂μ` is holomorphic on `slitDisk a₀ r`. -/
private lemma differentiableOn_cauchyIntegral_slitDisk
    (a₀ B r : ℝ) (_hr : 0 < r) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ρ : ℝ → ℂ) (hρ : IntegrableOn ρ (Icc a₀ B) μ) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ lam in Icc a₀ B, ρ lam / ((lam : ℂ) - z) ∂μ) (slitDisk a₀ r) := by
  intro z₀ hz₀
  have hsep_z₀ : ∃ d > 0, ∀ lam ∈ Icc a₀ B, d ≤ ‖(lam : ℂ) - z₀‖ := by
    by_cases him : z₀.im ≠ 0
    · refine ⟨|z₀.im|, abs_pos.mpr him, fun lam _ => ?_⟩
      simpa [Complex.sub_im] using Complex.abs_im_le_norm ((lam : ℂ) - z₀)
    · push Not at him
      have hre_lt : z₀.re < a₀ := by
        by_contra hge; push Not at hge; exact hz₀.2 ⟨him, hge⟩
      refine ⟨a₀ - z₀.re, by linarith, fun lam hlam => ?_⟩
      have h1 : a₀ - z₀.re ≤ ((lam : ℂ) - z₀).re := by simp [Complex.sub_re]; linarith [hlam.1]
      exact le_trans h1 (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  obtain ⟨d, hd_pos, hd⟩ := hsep_z₀
  have hball_nhds : ball z₀ (d / 2) ∈ 𝓝 z₀ := ball_mem_nhds z₀ (by positivity)
  have hsep_ball : ∀ z ∈ ball z₀ (d / 2), ∀ lam ∈ Icc a₀ B, d / 2 ≤ ‖(lam : ℂ) - z‖ := by
    intro z hz lam hlam
    have h1 := hd lam hlam
    have h2 : ‖z - z₀‖ < d / 2 := by rwa [← Complex.dist_eq]
    have h3 : ‖(lam : ℂ) - z₀‖ ≤ ‖(lam : ℂ) - z‖ + ‖z - z₀‖ := by
      have : (lam : ℂ) - z₀ = ((lam : ℂ) - z) + (z - z₀) := by ring
      rw [this]; exact norm_add_le _ _
    linarith
  let G : ℂ → ℝ → ℂ := fun z lam => ρ lam / ((lam : ℂ) - z)
  let G' : ℂ → ℝ → ℂ := fun z lam => ρ lam / ((lam : ℂ) - z) ^ 2
  have hinv_meas : ∀ z ∈ ball z₀ (d / 2),
      AEStronglyMeasurable (fun lam : ℝ => ((lam : ℂ) - z)⁻¹) (μ.restrict (Icc a₀ B)) := by
    intro z hz
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
    refine ContinuousOn.inv₀ (by fun_prop) (fun lam hlam h0 => ?_)
    have := hsep_ball z hz lam hlam; rw [h0, norm_zero] at this; linarith
  have hG_meas : ∀ z ∈ ball z₀ (d / 2), AEStronglyMeasurable (G z) (μ.restrict (Icc a₀ B)) := by
    intro z hz
    have : G z = fun lam : ℝ => ρ lam * ((lam : ℂ) - z)⁻¹ := by ext lam; exact div_eq_mul_inv _ _
    rw [this]; exact hρ.aestronglyMeasurable.mul (hinv_meas z hz)
  have hG'_meas : AEStronglyMeasurable (G' z₀) (μ.restrict (Icc a₀ B)) := by
    have : G' z₀ = fun lam : ℝ => ρ lam * (((lam : ℂ) - z₀)⁻¹ * ((lam : ℂ) - z₀)⁻¹) := by
      ext lam; simp [G', div_eq_mul_inv, sq]
    rw [this]; exact hρ.aestronglyMeasurable.mul ((hinv_meas z₀ (mem_ball_self (by positivity))).mul
      (hinv_meas z₀ (mem_ball_self (by positivity))))
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G')
    hball_nhds
    (by filter_upwards [hball_nhds] with z hz; exact hG_meas z hz)
    (by
      refine (hρ.norm.const_mul (d / 2)⁻¹).mono' (hG_meas z₀ (mem_ball_self (by positivity))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with lam hlam
      dsimp only [G]; rw [norm_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
        (hsep_ball z₀ (mem_ball_self (by positivity)) lam hlam)) (norm_nonneg _))
    hG'_meas
    (bound := fun lam => ((d / 2) ^ 2)⁻¹ * ‖ρ lam‖)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with lam hlam z hz
      dsimp only [G']; rw [norm_div, norm_pow, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hsep_ball z hz lam hlam) 2))
        (norm_nonneg _))
    (hρ.norm.const_mul ((d / 2) ^ 2)⁻¹)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with lam hlam z hz
      have hne : (lam : ℂ) - z ≠ 0 := by
        intro h0; have := hsep_ball z hz lam hlam; rw [h0, norm_zero] at this; linarith
      have ha : HasDerivAt (fun w : ℂ => (lam : ℂ) - w) (-1) z := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id z).neg.const_add (lam : ℂ)
      have hb := (ha.inv hne).const_mul (ρ lam)
      convert hb using 1
      · ext w; simp [G, div_eq_mul_inv]
      · simp [G', div_eq_mul_inv])
  exact hdom.2.differentiableAt.differentiableWithinAt

/-- Elementary AM-GM bound `‖(lam - (x + i y))⁻¹‖ ≤ (√|lam - x| * √y)⁻¹` for `y > 0`, `x ≠ lam`. -/
private lemma norm_inv_sub_le_sqrt_prod (lam x y : ℝ) (hy : 0 < y) (hx : x ≠ lam) :
    ‖((lam : ℂ) - ((x : ℂ) + (y : ℂ) * Complex.I))⁻¹‖ ≤ (Real.sqrt |lam - x| * Real.sqrt y)⁻¹ := by
  rw [norm_inv]
  have hnorm_sq : ‖(lam : ℂ) - ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 = (lam - x) ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im]; ring
  have hprod_pos : 0 < Real.sqrt |lam - x| * Real.sqrt y :=
    mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hx)))) (Real.sqrt_pos.mpr hy)
  apply inv_anti₀ hprod_pos
  have hsq : (Real.sqrt |lam - x| * Real.sqrt y) ^ 2 ≤ ‖(lam : ℂ) - ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt hy.le, hnorm_sq]
    have h1 : 0 ≤ (|lam - x| - y) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs] at h1
    nlinarith
  nlinarith [norm_nonneg ((lam : ℂ) - ((x : ℂ) + (y : ℂ) * Complex.I))]

/-- Elementary 1D integral `∫ u in Ioo 0 R, (√u)⁻¹ = 2 √R` for `R > 0`. -/
private lemma integrableOn_inv_sqrt_Ioo {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun u : ℝ => (Real.sqrt u)⁻¹) (Ioo 0 R) ∧
    ∫ u in Ioo 0 R, (Real.sqrt u)⁻¹ = 2 * Real.sqrt R := by
  have hpow : ∀ u ∈ Ioo (0 : ℝ) R, (Real.sqrt u)⁻¹ = u ^ (-(1 / 2 : ℝ)) := by
    intro u hu
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hu.1.le]
  have hint := intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num) (a := (0 : ℝ)) (b := R)
  have hint_Ioo : IntegrableOn (fun u : ℝ => (Real.sqrt u)⁻¹) (Ioo 0 R) := by
    have h1 : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Ioc 0 R) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hint
    exact (h1.mono_set Ioo_subset_Ioc_self).congr_fun (fun u hu => (hpow u hu).symm) measurableSet_Ioo
  refine ⟨hint_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hpow, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl (by norm_num : -(1 / 2 : ℝ) > -1))]
  rw [Real.zero_rpow (by norm_num), sub_zero]
  have h1 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h1, ← Real.sqrt_eq_rpow]
  ring

/-- Uniform box `L¹` bound for `(x, y) ↦ ‖(lam - (x + i y))⁻¹‖` on `[a₁, b₁] × (0, η]` (independent of `lam`). -/
lemma cauchy_kernel_box_L1 (a₁ b₁ η : ℝ) (hab : a₁ < b₁) (hη : 0 < η) (lam : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => ‖((lam : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹‖)
      (Icc a₁ b₁ ×ˢ Ioc 0 η) ∧
    ∫ p in Icc a₁ b₁ ×ˢ Ioc 0 η, ‖((lam : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹‖ ≤
      8 * Real.sqrt (b₁ - a₁) * Real.sqrt η := by
  let L : ℝ := b₁ - a₁
  have hL : 0 < L := by linarith
  -- Bound `(√|lam - x|)⁻¹` on `Ioo a₁ b₁` uniformly by `4 √L` via comparing to `(√(x - c))⁻¹` and `(√(c - x))⁻¹`
  have hleft_int : ∀ c : ℝ, IntegrableOn (fun x : ℝ => (Real.sqrt (c - x))⁻¹) (Ioo (c - L) c) ∧
      ∫ x in Ioo (c - L) c, (Real.sqrt (c - x))⁻¹ = 2 * Real.sqrt L := by
    intro c
    have h0 := integrableOn_inv_sqrt_Ioo hL
    have h1 : Integrable (fun x : ℝ => (Ioo 0 L).indicator (fun t => (Real.sqrt t)⁻¹) (c - x)) volume :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr h0.1).comp_sub_left c
    have h1' : IntegrableOn (fun x : ℝ => (Real.sqrt (c - x))⁻¹) (Ioo (c - L) c) := by
      rw [← integrable_indicator_iff measurableSet_Ioo]
      refine h1.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ Ioo (c - L) c
      · have hx' : c - x ∈ Ioo 0 L := ⟨by linarith [hx.2], by linarith [hx.1]⟩
        rw [indicator_of_mem hx, indicator_of_mem hx']
      · have hx' : c - x ∉ Ioo 0 L := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
        rw [indicator_of_notMem hx, indicator_of_notMem hx']
    refine ⟨h1', ?_⟩
    rw [← integral_indicator measurableSet_Ioo, ← h0.2, ← integral_indicator measurableSet_Ioo]
    rw [← integral_sub_left_eq_self (fun u => (Ioo 0 L).indicator (fun t => (Real.sqrt t)⁻¹) u) volume c]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ Ioo (c - L) c
    · have hx' : c - x ∈ Ioo 0 L := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [indicator_of_mem hx, indicator_of_mem hx']
    · have hx' : c - x ∉ Ioo 0 L := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [indicator_of_notMem hx, indicator_of_notMem hx']
  have hright_int : ∀ c : ℝ, IntegrableOn (fun x : ℝ => (Real.sqrt (x - c))⁻¹) (Ioo c (c + L)) ∧
      ∫ x in Ioo c (c + L), (Real.sqrt (x - c))⁻¹ = 2 * Real.sqrt L := by
    intro c
    have h0 := integrableOn_inv_sqrt_Ioo hL
    have h1 : Integrable (fun x : ℝ => (Ioo 0 L).indicator (fun t => (Real.sqrt t)⁻¹) (x - c)) volume :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr h0.1).comp_sub_right c
    have h1' : IntegrableOn (fun x : ℝ => (Real.sqrt (x - c))⁻¹) (Ioo c (c + L)) := by
      rw [← integrable_indicator_iff measurableSet_Ioo]
      refine h1.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ Ioo c (c + L)
      · have hx' : x - c ∈ Ioo 0 L := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [indicator_of_mem hx, indicator_of_mem hx']
      · have hx' : x - c ∉ Ioo 0 L := fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [indicator_of_notMem hx, indicator_of_notMem hx']
    refine ⟨h1', ?_⟩
    rw [← integral_indicator measurableSet_Ioo, ← h0.2, ← integral_indicator measurableSet_Ioo]
    rw [← integral_sub_right_eq_self (fun u => (Ioo 0 L).indicator (fun t => (Real.sqrt t)⁻¹) u) c]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ Ioo c (c + L)
    · have hx' : x - c ∈ Ioo 0 L := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [indicator_of_mem hx, indicator_of_mem hx']
    · have hx' : x - c ∉ Ioo 0 L := fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [indicator_of_notMem hx, indicator_of_notMem hx']
  -- Clamp `c = max a₁ (min b₁ lam) ∈ [a₁, b₁]`: on `Ioo a₁ c`, `lam ≥ c > x`; on `Ioo c b₁`, `lam ≤ c < x`!
  let c : ℝ := max a₁ (min b₁ lam)
  have hc_ge : a₁ ≤ c := le_max_left _ _
  have hc_le : c ≤ b₁ := max_le hab.le (min_le_left _ _)
  have hsub1 : Ioo a₁ c ⊆ Ioo (c - L) c := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hsub2 : Ioo c b₁ ⊆ Ioo c (c + L) := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hdom1 : ∀ x ∈ Ioo a₁ c, (Real.sqrt |lam - x|)⁻¹ ≤ (Real.sqrt (c - x))⁻¹ := by
    intro x hx
    have hc_le_lam : c ≤ lam := by
      by_contra hgt; push Not at hgt
      have hmin : min b₁ lam = lam := min_eq_right (by linarith [hc_le])
      have hca : a₁ < c := lt_trans hx.1 hx.2
      have hcl : c = lam := by
        dsimp only [c]; rw [hmin]
        exact max_eq_right (by
          by_contra hlt; push Not at hlt
          have h1 : max a₁ lam = a₁ := max_eq_left hlt.le
          have h2 : c = a₁ := by dsimp only [c]; rw [hmin, h1]
          linarith)
      linarith
    rw [abs_of_pos (by linarith [hx.2])]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith [hx.2])) (Real.sqrt_le_sqrt (by linarith))
  have hdom2 : ∀ x ∈ Ioo c b₁, (Real.sqrt |lam - x|)⁻¹ ≤ (Real.sqrt (x - c))⁻¹ := by
    intro x hx
    have hlam_le_c : lam ≤ c := by
      by_contra hgt; push Not at hgt
      have hcb : c < b₁ := lt_trans hx.1 hx.2
      rcases le_or_gt b₁ lam with hbl | hlb
      · have hmin : min b₁ lam = b₁ := min_eq_left hbl
        have : c = b₁ := by dsimp only [c]; rw [hmin]; exact max_eq_right hab.le
        linarith
      · have hmin : min b₁ lam = lam := min_eq_right hlb.le
        have : lam ≤ c := by dsimp only [c]; rw [hmin]; exact le_max_right _ _
        linarith
    rw [abs_of_neg (by linarith [hx.1]), neg_sub]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith [hx.1])) (Real.sqrt_le_sqrt (by linarith))
  have hmeas_fx : AEStronglyMeasurable (fun x : ℝ => (Real.sqrt |lam - x|)⁻¹) (volume.restrict (Icc a₁ b₁)) :=
    (Measurable.aestronglyMeasurable (by fun_prop))
  have hint1 : IntegrableOn (fun x : ℝ => (Real.sqrt |lam - x|)⁻¹) (Ioo a₁ c) := by
    refine ((hleft_int c).1.mono_set hsub1).mono'
      (hmeas_fx.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hc_le))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact hdom1 x hx
  have hint2 : IntegrableOn (fun x : ℝ => (Real.sqrt |lam - x|)⁻¹) (Ioo c b₁) := by
    refine ((hright_int c).1.mono_set hsub2).mono'
      (hmeas_fx.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hc_ge))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact hdom2 x hx
  have hfx_union : IntegrableOn (fun x : ℝ => (Real.sqrt |lam - x|)⁻¹) (Ioo a₁ c ∪ Ioo c b₁) :=
    hint1.union hint2
  have hdiff_null : Icc a₁ b₁ =ᵐ[volume] (Ioo a₁ c ∪ Ioo c b₁ : Set ℝ) := by
    have hsub_ae : (Ioo a₁ c ∪ Ioo c b₁ : Set ℝ) ⊆ Icc a₁ b₁ :=
      union_subset (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hc_le))
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hc_ge))
    have hcompl : Icc a₁ b₁ \ (Ioo a₁ c ∪ Ioo c b₁) ⊆ ({a₁, c, b₁} : Set ℝ) := by
      intro x ⟨hx, hnot⟩
      simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
      simp only [mem_insert_iff, mem_singleton_iff]
      rcases lt_or_eq_of_le hx.1 with ha1 | rfl
      · rcases lt_or_eq_of_le hx.2 with hb1 | rfl
        · rcases lt_trichotomy x c with hlt | rfl | hgt
          · exfalso; rcases hnot.1 with h | h <;> linarith
          · right; left; rfl
          · exfalso; rcases hnot.2 with h | h <;> linarith
        · right; right; rfl
      · left; rfl
    have hfin : ({a₁, c, b₁} : Set ℝ).Finite := by simp
    have hnull : volume (Icc a₁ b₁ \ (Ioo a₁ c ∪ Ioo c b₁)) = 0 :=
      measure_mono_null hcompl (hfin.measure_zero volume)
    exact (ae_eq_set.mpr ⟨hnull, measure_mono_null (sdiff_eq_empty.mpr hsub_ae).subset (by simp)⟩)
  have hfx_int : IntegrableOn (fun x : ℝ => (Real.sqrt |lam - x|)⁻¹) (Icc a₁ b₁) :=
    hfx_union.congr_set_ae hdiff_null
  have hfx_le : ∫ x in Icc a₁ b₁, (Real.sqrt |lam - x|)⁻¹ ≤ 4 * Real.sqrt L := by
    rw [setIntegral_congr_set hdiff_null]
    have hdisj : Disjoint (Ioo a₁ c) (Ioo c b₁) := by
      rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
    rw [setIntegral_union hdisj measurableSet_Ioo hint1 hint2]
    have hle1 : ∫ x in Ioo a₁ c, (Real.sqrt |lam - x|)⁻¹ ≤ 2 * Real.sqrt L := by
      calc ∫ x in Ioo a₁ c, (Real.sqrt |lam - x|)⁻¹
          ≤ ∫ x in Ioo a₁ c, (Real.sqrt (c - x))⁻¹ :=
            setIntegral_mono_on hint1 ((hleft_int c).1.mono_set hsub1) measurableSet_Ioo hdom1
        _ ≤ ∫ x in Ioo (c - L) c, (Real.sqrt (c - x))⁻¹ :=
            setIntegral_mono_set (hleft_int c).1 (Eventually.of_forall fun _ => by positivity) hsub1.eventuallyLE
        _ = 2 * Real.sqrt L := (hleft_int c).2
    have hle2 : ∫ x in Ioo c b₁, (Real.sqrt |lam - x|)⁻¹ ≤ 2 * Real.sqrt L := by
      calc ∫ x in Ioo c b₁, (Real.sqrt |lam - x|)⁻¹
          ≤ ∫ x in Ioo c b₁, (Real.sqrt (x - c))⁻¹ :=
            setIntegral_mono_on hint2 ((hright_int c).1.mono_set hsub2) measurableSet_Ioo hdom2
        _ ≤ ∫ x in Ioo c (c + L), (Real.sqrt (x - c))⁻¹ :=
            setIntegral_mono_set (hright_int c).1 (Eventually.of_forall fun _ => by positivity) hsub2.eventuallyLE
        _ = 2 * Real.sqrt L := (hright_int c).2
    linarith
  have hfy_int : IntegrableOn (fun y : ℝ => (Real.sqrt y)⁻¹) (Ioc 0 η) :=
    (integrableOn_inv_sqrt_Ioo hη).1.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hfy_eq : ∫ y in Ioc 0 η, (Real.sqrt y)⁻¹ = 2 * Real.sqrt η := by
    rw [integral_Ioc_eq_integral_Ioo]; exact (integrableOn_inv_sqrt_Ioo hη).2
  have hprod_dom : IntegrableOn (fun p : ℝ × ℝ => (Real.sqrt |lam - p.1|)⁻¹ * (Real.sqrt p.2)⁻¹)
      (Icc a₁ b₁ ×ˢ Ioc 0 η) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hfx_int.mul_prod hfy_int
  have hker_cont : ContinuousOn (fun p : ℝ × ℝ => ‖((lam : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹‖)
      (Icc a₁ b₁ ×ˢ Ioc 0 η) := by
    refine ContinuousOn.norm (ContinuousOn.inv₀ (by fun_prop) (fun p hp h0 => ?_))
    have him := congrArg Complex.im h0
    simp at him; linarith [hp.2.1]
  have hker_int : IntegrableOn (fun p : ℝ × ℝ => ‖((lam : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹‖)
      (Icc a₁ b₁ ×ˢ Ioc 0 η) := by
    refine hprod_dom.mono' (hker_cont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Ioc)) ?_
    have hae_ne : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a₁ b₁ ×ˢ Ioc 0 η)), p.1 ≠ lam := by
      have hnull_slice : volume (({lam} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
      have h1 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ lam := by
        rw [ae_iff]
        refine measure_mono_null (fun p hp => ?_) hnull_slice
        simp only [Set.mem_ofPred_eq, not_not] at hp
        exact ⟨hp, mem_univ _⟩
      exact ae_restrict_of_ae h1
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioc), hae_ne] with p hp hne
    rw [Real.norm_of_nonneg (norm_nonneg _), ← mul_inv]
    exact norm_inv_sub_le_sqrt_prod lam p.1 p.2 hp.2.1 hne
  refine ⟨hker_int, ?_⟩
  have hprod_le : ∫ p in Icc a₁ b₁ ×ˢ Ioc 0 η, ‖((lam : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹‖ ≤
      ∫ p in Icc a₁ b₁ ×ˢ Ioc 0 η, (Real.sqrt |lam - p.1|)⁻¹ * (Real.sqrt p.2)⁻¹ := by
    have hae_ne : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a₁ b₁ ×ˢ Ioc 0 η)), p.1 ≠ lam := by
      have hnull_slice : volume (({lam} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
      refine ae_restrict_of_ae (ae_iff.mpr (measure_mono_null (fun p hp => ?_) hnull_slice))
      simp only [Set.mem_ofPred_eq, not_not] at hp
      exact ⟨hp, mem_univ _⟩
    refine setIntegral_mono_ae_restrict hker_int hprod_dom ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioc), hae_ne] with p hp hne
    rw [← mul_inv]
    exact norm_inv_sub_le_sqrt_prod lam p.1 p.2 hp.2.1 hne
  have hprod_eval : ∫ p in Icc a₁ b₁ ×ˢ Ioc 0 η, (Real.sqrt |lam - p.1|)⁻¹ * (Real.sqrt p.2)⁻¹ =
      (∫ x in Icc a₁ b₁, (Real.sqrt |lam - x|)⁻¹) * (∫ y in Ioc 0 η, (Real.sqrt y)⁻¹) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul (f := fun x => (Real.sqrt |lam - x|)⁻¹) (g := fun y => (Real.sqrt y)⁻¹)]
  rw [hprod_eval, hfy_eq] at hprod_le
  calc ∫ p in Icc a₁ b₁ ×ˢ Ioc 0 η, ‖((lam : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹‖
      ≤ (∫ x in Icc a₁ b₁, (Real.sqrt |lam - x|)⁻¹) * (2 * Real.sqrt η) := hprod_le
    _ ≤ (4 * Real.sqrt L) * (2 * Real.sqrt η) :=
        mul_le_mul_of_nonneg_right hfx_le (by positivity)
    _ = 8 * Real.sqrt (b₁ - a₁) * Real.sqrt η := by dsimp [L]; ring

/-- Fubini swap for a continuous function on a rectangle of interval integrals. -/
private lemma intervalIntegral_swap_continuous {g : ℝ → ℝ → ℂ} (hg : Continuous (Function.uncurry g))
    (a b c d : ℝ) :
    (∫ y in c..d, ∫ x in a..b, g x y) = ∫ x in a..b, ∫ y in c..d, g x y := by
  have hle : ∀ a' b' c' d' : ℝ, a' ≤ b' → c' ≤ d' →
      (∫ y in c'..d', ∫ x in a'..b', g x y) = ∫ x in a'..b', ∫ y in c'..d', g x y := by
    intro a' b' c' d' hab hcd
    simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
    have hjoint : Integrable (fun p : ℝ × ℝ => g p.2 p.1)
        ((volume.restrict (Ioc c' d')).prod (volume.restrict (Ioc a' b'))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ((hg.comp continuous_swap).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact integral_integral_swap hjoint
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact hle a b c d hab hcd
  · rw [intervalIntegral.integral_symm d c, hle a b d c hab hdc, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [intervalIntegral.integral_symm d c]
  · rw [intervalIntegral.integral_symm b a]
    simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_neg]
    rw [hle b a c d hba hcd]
  · have h1 : (∫ y in c..d, ∫ x in a..b, g x y) = ∫ y in d..c, ∫ x in b..a, g x y := by
      rw [intervalIntegral.integral_symm d c]
      simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_neg, neg_neg]
    have h2 : (∫ x in a..b, ∫ y in c..d, g x y) = ∫ x in b..a, ∫ y in d..c, g x y := by
      rw [intervalIntegral.integral_symm b a]
      simp_rw [intervalIntegral.integral_symm d c, intervalIntegral.integral_neg, neg_neg]
    rw [h1, h2, hle b a d c hba hdc]

/-- Continuity of a parameter-dependent interval integral of a continuous function. -/
private lemma continuous_intervalIntegral_of_continuous {g : ℝ → ℝ → ℂ}
    (hg : Continuous (Function.uncurry g)) (c d : ℝ) :
    Continuous (fun x : ℝ => ∫ y in c..d, g x y) := by
  have hle : ∀ c' d' : ℝ, c' ≤ d' → Continuous (fun x : ℝ => ∫ y in c'..d', g x y) := by
    intro c' d' hcd
    simp_rw [intervalIntegral.integral_of_le hcd]
    rw [continuous_iff_continuousAt]
    intro x₀
    have hcomp_box : IsCompact (Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc c' d') :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp_box.exists_bound_of_continuousOn hg.continuousOn
    refine continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ (integrableOn_const (by simp)) ?_
    · refine Eventually.of_forall fun x => (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [Icc_mem_nhds (by linarith : x₀ - 1 < x₀) (by linarith : x₀ < x₀ + 1)] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hM (x, y) ⟨hx, hy.1.le, hy.2⟩
    · filter_upwards with y
      exact (hg.comp (continuous_id.prodMk continuous_const)).continuousAt
  rcases le_total c d with hcd | hdc
  · exact hle c d hcd
  · have hrew : (fun x : ℝ => ∫ y in c..d, g x y) = fun x => -(∫ y in d..c, g x y) := by
      ext x; exact intervalIntegral.integral_symm d c
    rw [hrew]; exact (hle d c hdc).neg

/-- Companion lemma for Section 6.4: a local holomorphic + Cauchy-integral representation on an
upper box `[E₀ - δ₀, E₀ + δ₀] × (0, δ₀]` (for any finite Borel measure `μ` and `μ`-integrable `ρ`)
is automatically `L¹`-integrable on that box. This separates the local Cauchy representation
(which holds near any interior point of `I₀`, even when a global boost substitution has branch
points at threshold) from the slit-disk `∂̄ = 0` continuation step below. -/
theorem sec6_local_cauchy_box_L1
    (E₀ δ₀ a₁ B : ℝ) (hδ₀ : 0 < δ₀)
    (U : Set ℂ) (hU_box : ∀ x ∈ Icc (E₀ - δ₀) (E₀ + δ₀), ∀ y ∈ Icc (-δ₀) δ₀,
      ((x : ℂ) + (y : ℂ) * Complex.I) ∈ U)
    (h : ℂ → ℂ) (hh : ContinuousOn h U)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ρ : ℝ → ℂ) (hρ : IntegrableOn ρ (Icc a₁ B) μ)
    (f : ℂ → ℂ)
    (hf_eq : ∀ p ∈ Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc 0 δ₀,
      f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) =
        h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) +
        ∫ lam in Icc a₁ B, ρ lam / ((lam : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ∂μ) :
    IntegrableOn (fun p : ℝ × ℝ => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc 0 δ₀) := by
  let Rbox : Set (ℝ × ℝ) := Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Icc (-δ₀) δ₀
  let Rup : Set (ℝ × ℝ) := Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc 0 δ₀
  have hh_int : IntegrableOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) Rup := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) Rbox :=
      hh.comp (by fun_prop) (fun p hp => hU_box p.1 hp.1 p.2 hp.2)
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Subset.rfl (fun y hy => ⟨by linarith [hy.1], hy.2⟩))
  have hc_int : IntegrableOn (fun p : ℝ × ℝ =>
      ∫ lam in Icc a₁ B, ρ lam / ((lam : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ∂μ) Rup := by
    have hjoint_meas : AEStronglyMeasurable
        (fun q : (ℝ × ℝ) × ℝ => ρ q.2 / ((q.2 : ℂ) - ((q.1.1 : ℂ) + (q.1.2 : ℂ) * Complex.I)))
        ((volume.restrict Rup).prod (μ.restrict (Icc a₁ B))) := by
      have h1 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => ρ q.2)
          ((volume.restrict Rup).prod (μ.restrict (Icc a₁ B))) :=
        hρ.aestronglyMeasurable.comp_snd
      have h2 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ =>
          ((q.2 : ℂ) - ((q.1.1 : ℂ) + (q.1.2 : ℂ) * Complex.I))⁻¹)
          ((volume.restrict Rup).prod (μ.restrict (Icc a₁ B))) := by
        have hmeas_set : MeasurableSet (Rup ×ˢ Icc a₁ B) :=
          (measurableSet_Icc.prod measurableSet_Ioc).prod measurableSet_Icc
        rw [Measure.prod_restrict]
        refine ContinuousOn.aestronglyMeasurable ?_ hmeas_set
        refine ContinuousOn.inv₀ (by fun_prop) (fun q hq h0 => ?_)
        have him := congrArg Complex.im h0
        simp at him; linarith [hq.1.2.1]
      have hrew : (fun q : (ℝ × ℝ) × ℝ => ρ q.2 / ((q.2 : ℂ) - ((q.1.1 : ℂ) + (q.1.2 : ℂ) * Complex.I))) =
          fun q => ρ q.2 * ((q.2 : ℂ) - ((q.1.1 : ℂ) + (q.1.2 : ℂ) * Complex.I))⁻¹ := by
        ext q; exact div_eq_mul_inv _ _
      rw [hrew]; exact h1.mul h2
    have hjoint_int : Integrable
        (fun q : (ℝ × ℝ) × ℝ => ρ q.2 / ((q.2 : ℂ) - ((q.1.1 : ℂ) + (q.1.2 : ℂ) * Complex.I)))
        ((volume.restrict Rup).prod (μ.restrict (Icc a₁ B))) := by
      rw [integrable_prod_iff' hjoint_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with lam _
        have hbox := (cauchy_kernel_box_L1 (E₀ - δ₀) (E₀ + δ₀) δ₀ (by linarith) hδ₀ lam).1
        refine (hbox.const_mul ‖ρ lam‖).mono' ?_ ?_
        · have hcont : ContinuousOn (fun p : ℝ × ℝ => ρ lam / ((lam : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))) Rup := by
            refine ContinuousOn.div continuousOn_const (by fun_prop) (fun p hp h0 => ?_)
            have him := congrArg Complex.im h0; simp at him; linarith [hp.2.1]
          exact hcont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Ioc)
        · filter_upwards with p
          rw [norm_div, div_eq_mul_inv, ← norm_inv]
      · have hle_const : ∀ lam : ℝ,
            ∫ p in Rup, ‖ρ lam / ((lam : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))‖ ≤
            (8 * Real.sqrt ((E₀ + δ₀) - (E₀ - δ₀)) * Real.sqrt δ₀) * ‖ρ lam‖ := by
          intro lam
          have hbox := (cauchy_kernel_box_L1 (E₀ - δ₀) (E₀ + δ₀) δ₀ (by linarith) hδ₀ lam).2
          have heq : (fun p : ℝ × ℝ => ‖ρ lam / ((lam : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))‖) =
              fun p => ‖ρ lam‖ * ‖((lam : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹‖ := by
            ext p; rw [norm_div, div_eq_mul_inv, norm_inv]
          rw [heq, integral_const_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right hbox (norm_nonneg _)
        refine (hρ.norm.const_mul (8 * Real.sqrt ((E₀ + δ₀) - (E₀ - δ₀)) * Real.sqrt δ₀)).mono'
          (hjoint_meas.norm.prod_swap.integral_prod_right') ?_
        filter_upwards with lam
        rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
        exact hle_const lam
    exact hjoint_int.integral_prod_left
  exact (hh_int.add hc_int).congr_fun (fun p hp => (hf_eq p hp).symm)
    (measurableSet_Icc.prod measurableSet_Ioc)

/-- Section 6.4 (`bar-∂ = 0` slit-disk boundary-to-subthreshold continuation, decoupled form):
Let `f` be holomorphic on `slitDisk (2m) r` and `L¹`-integrable on a single upper box
`[E₀ - δ₀, E₀ + δ₀] × (0, δ₀]` whose real base lies inside `(a, b) ⊆ (2m, 2m + r)` and whose
symmetric box `[E₀ - δ₀, E₀ + δ₀] × [-δ₀, δ₀]` lies inside `ball (2m) r`. If `f` has zero upper
distributional boundary on `(a, b)`, then `f(z) = 0` on the ENTIRE `slitDisk (2m) r` — in
particular for every real subthreshold `z ∈ (2m - r, 2m)`. -/
theorem sec6_dbar_box_continuation
    (m r a b E₀ δ₀ : ℝ) (hr : 0 < r) (hδ₀_pos : 0 < δ₀)
    (hbox_sub_ab : Icc (E₀ - δ₀) (E₀ + δ₀) ⊆ Ioo a b)
    (hbox_in_ball : ∀ x ∈ Icc (E₀ - δ₀) (E₀ + δ₀), ∀ y ∈ Icc (-δ₀) δ₀,
      ((x : ℂ) + (y : ℂ) * Complex.I) ∈ ball ((2 * m : ℝ) : ℂ) r)
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (slitDisk (2 * m) r))
    (hF_int_up : IntegrableOn (fun p : ℝ × ℝ => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc 0 δ₀))
    (hbd_zero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      Tendsto (fun ε : ℝ => ∫ x : ℝ, (φ x : ℂ) * f ((x : ℂ) + (ε : ℂ) * Complex.I))
        (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ∀ z ∈ slitDisk (2 * m) r, f z = 0 := by
  have hupper_in_slit : ∀ x ∈ Icc (E₀ - δ₀) (E₀ + δ₀), ∀ y ∈ Ioc 0 δ₀,
      ((x : ℂ) + (y : ℂ) * Complex.I) ∈ slitDisk (2 * m) r := by
    intro x hx y hy
    refine ⟨hbox_in_ball x hx y ⟨by linarith [hy.1], hy.2⟩, fun hbad => ?_⟩
    change (((x : ℂ) + (y : ℂ) * Complex.I).im = 0 ∧ 2 * m ≤ ((x : ℂ) + (y : ℂ) * Complex.I).re) at hbad
    have him : (((x : ℂ) + (y : ℂ) * Complex.I)).im = y := by simp
    rw [him] at hbad; linarith [hy.1, hbad.1]
  -- Zero-extension `F(x, y) = if 0 < y then f(x + i y) else 0` is `L¹` on `[E₀-δ₀, E₀+δ₀] × [-δ₀, δ₀]`
  let F : ℝ × ℝ → ℂ := fun p => if 0 < p.2 then f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) else 0
  let Rbox : Set (ℝ × ℝ) := Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Icc (-δ₀) δ₀
  let Rup : Set (ℝ × ℝ) := Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc 0 δ₀
  have hF_int_box : IntegrableOn F Rbox := by
    have hunion : Rbox = (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Icc (-δ₀) 0) ∪ Rup := by
      ext ⟨x, y⟩
      simp only [Rbox, Rup, mem_prod, mem_union, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨hx, hyl, hyu⟩
        rcases le_or_gt y 0 with hy0 | hy0
        · left; exact ⟨hx, hyl, hy0⟩
        · right; exact ⟨hx, hy0, hyu⟩
      · rintro (⟨hx, hyl, hy0⟩ | ⟨hx, hy0, hyu⟩)
        · exact ⟨hx, hyl, le_trans hy0 hδ₀_pos.le⟩
        · exact ⟨hx, by linarith, hyu⟩
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_zero (μ := volume)).congr_fun (fun p hp => ?_)
        (measurableSet_Icc.prod measurableSet_Icc)
      dsimp only [F]
      simp [not_lt.mpr hp.2.2]
    · refine hF_int_up.congr_fun (fun p hp => ?_) (measurableSet_Icc.prod measurableSet_Ioc)
      dsimp only [F]
      simp [hp.2.1]
  -- Step 4: Distributional `∂̄ F = 0` on product smooth tests `u(x) * v(y)`
  have hdbar_prod : ∀ (u v : ℝ → ℝ),
      ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ Ioo (E₀ - δ₀) (E₀ + δ₀) →
      ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ioo (-δ₀) δ₀ →
      ∫ p in Rbox, F p * (((deriv u p.1 * v p.2 : ℝ) : ℂ) + Complex.I * ((u p.1 * deriv v p.2 : ℝ) : ℂ)) = 0 := by
    intro u v hu_diff hu_supp hu_sub hv_diff hv_supp hv_sub
    have hu_zero_end : u (E₀ - δ₀) = 0 ∧ u (E₀ + δ₀) = 0 := by
      constructor <;> (by_contra hne; have hm := hu_sub (subset_tsupport u hne); linarith [hm.1, hm.2])
    have hv_zero_top : v δ₀ = 0 := by
      by_contra hne; have hm := hv_sub (subset_tsupport v hne); linarith [hm.2]
    let Ψ : ℝ × ℝ → ℂ := fun p =>
      ((deriv u p.1 * v p.2 : ℝ) : ℂ) + Complex.I * ((u p.1 * deriv v p.2 : ℝ) : ℂ)
    have hΨ_cont : Continuous Ψ := by
      have hdu : Continuous (deriv u) := hu_diff.continuous_deriv (by simp)
      have hdv : Continuous (deriv v) := hv_diff.continuous_deriv (by simp)
      have hu_c : Continuous u := hu_diff.continuous
      have hv_c : Continuous v := hv_diff.continuous
      exact (Complex.continuous_ofReal.comp ((hdu.comp continuous_fst).mul (hv_c.comp continuous_snd))).add
        (continuous_const.mul (Complex.continuous_ofReal.comp ((hu_c.comp continuous_fst).mul (hdv.comp continuous_snd))))
    have hRbox_comp : IsCompact Rbox := isCompact_Icc.prod isCompact_Icc
    obtain ⟨MΨ, hMΨ⟩ := hRbox_comp.exists_bound_of_continuousOn hΨ_cont.continuousOn
    have hMΨ_nn : 0 ≤ MΨ := le_trans (norm_nonneg _)
      (hMΨ (E₀, 0) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hδ₀_pos.le⟩⟩)
    -- Step 4a: Rewrite integral over `Rbox` as integral over `Rup` (since `F = 0` for `y ≤ 0`)
    have hFΨ_int_up : IntegrableOn (fun p : ℝ × ℝ => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * Ψ p) Rup := by
      refine (hF_int_up.norm.const_mul MΨ).mono'
        (hF_int_up.aestronglyMeasurable.mul hΨ_cont.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioc)] with p hp
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hMΨ p ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩)
        (norm_nonneg (f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)))
    have hbox_eq_up : ∫ p in Rbox, F p * Ψ p =
        ∫ p in Rup, f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * Ψ p := by
      have hunion : Rbox = (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Icc (-δ₀) 0) ∪ Rup := by
        ext ⟨x, y⟩
        simp only [Rbox, Rup, mem_prod, mem_union, mem_Icc, mem_Ioc]
        constructor
        · rintro ⟨hx, hyl, hyu⟩
          rcases le_or_gt y 0 with hy0 | hy0
          · left; exact ⟨hx, hyl, hy0⟩
          · right; exact ⟨hx, hy0, hyu⟩
        · rintro (⟨hx, hyl, hy0⟩ | ⟨hx, hy0, hyu⟩)
          · exact ⟨hx, hyl, le_trans hy0 hδ₀_pos.le⟩
          · exact ⟨hx, by linarith, hyu⟩
      have hdisj : Disjoint (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Icc (-δ₀) 0) Rup := by
        rw [Set.disjoint_left]; intro p h1 h2; linarith [h1.2.2, h2.2.1]
      have hbot_int : IntegrableOn (fun p : ℝ × ℝ => F p * Ψ p) (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Icc (-δ₀) 0) := by
        refine (integrableOn_zero (μ := volume)).congr_fun (fun p hp => ?_)
          (measurableSet_Icc.prod measurableSet_Icc)
        dsimp only [F]; simp [not_lt.mpr hp.2.2]
      have htop_int : IntegrableOn (fun p : ℝ × ℝ => F p * Ψ p) Rup :=
        hFΨ_int_up.congr_fun (fun p hp => by dsimp only [F]; simp [hp.2.1])
          (measurableSet_Icc.prod measurableSet_Ioc)
      rw [hunion, setIntegral_union hdisj (measurableSet_Icc.prod measurableSet_Ioc) hbot_int htop_int]
      have hzero_bot : ∫ p in Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Icc (-δ₀) 0, F p * Ψ p = 0 := by
        rw [← integral_zero (ℝ × ℝ) ℂ]
        refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) (fun p hp => ?_)
        dsimp only [F]; simp [not_lt.mpr hp.2.2]
      rw [hzero_bot, zero_add]
      exact setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Ioc) (fun p hp => by
        dsimp only [F]; simp [hp.2.1])
    -- Step 4b: For each `ε ∈ (0, δ₀)`, prove `∫_{[E₀-δ₀,E₀+δ₀] × (ε, δ₀]} f * Ψ = -i * v ε * ∫ x, u x * f(x + i ε)`
    have hslice_eval : ∀ ε : ℝ, 0 < ε → ε < δ₀ →
        (∫ p in Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc ε δ₀, f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * Ψ p) =
        -Complex.I * (v ε : ℂ) * ∫ x : ℝ, (u x : ℂ) * f ((x : ℂ) + (ε : ℂ) * Complex.I) := by
      intro ε hε0 hεδ
      have hboxε_sub : ∀ p ∈ Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Icc ε δ₀,
          ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∈ slitDisk (2 * m) r := fun p hp =>
        hupper_in_slit p.1 hp.1 p.2 ⟨lt_of_lt_of_le hε0 hp.2.1, hp.2.2⟩
      have hf_diff_at : ∀ x ∈ Icc (E₀ - δ₀) (E₀ + δ₀), ∀ y ∈ Icc ε δ₀,
          HasDerivAt f (deriv f ((x : ℂ) + (y : ℂ) * Complex.I)) ((x : ℂ) + (y : ℂ) * Complex.I) := by
        intro x hx y hy
        exact ((hf_diff _ (hboxε_sub (x, y) ⟨hx, hy⟩)).differentiableAt
          ((isOpen_slitDisk (2 * m) r).mem_nhds (hboxε_sub (x, y) ⟨hx, hy⟩))).hasDerivAt
      have hf_cont_box : ContinuousOn (fun p : ℝ × ℝ => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
          (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Icc ε δ₀) :=
        hf_diff.continuousOn.comp (by fun_prop) hboxε_sub
      have hdf_cont_box : ContinuousOn (fun p : ℝ × ℝ => deriv f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
          (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Icc ε δ₀) := by
        have hda : AnalyticOnNhd ℂ f (slitDisk (2 * m) r) :=
          hf_diff.analyticOnNhd (isOpen_slitDisk (2 * m) r)
        exact (hda.deriv.continuousOn).comp (by fun_prop) hboxε_sub
      -- Split integral into term 1 (`f * u' * v`) + term 2 (`i * f * u * v'`)
      let T1 : ℝ × ℝ → ℂ := fun p => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * ((deriv u p.1 * v p.2 : ℝ) : ℂ)
      let T2 : ℝ × ℝ → ℂ := fun p => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * (Complex.I * ((u p.1 * deriv v p.2 : ℝ) : ℂ))
      have hT1_int : IntegrableOn T1 (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc ε δ₀) := by
        have hcont : ContinuousOn T1 (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Icc ε δ₀) := by
          have hdu : Continuous (deriv u) := hu_diff.continuous_deriv (by simp)
          exact hf_cont_box.mul (Complex.continuous_ofReal.comp
            ((hdu.comp continuous_fst).mul (hv_diff.continuous.comp continuous_snd))).continuousOn
        exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Subset.rfl Ioc_subset_Icc_self)
      have hT2_int : IntegrableOn T2 (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc ε δ₀) := by
        have hcont : ContinuousOn T2 (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Icc ε δ₀) := by
          have hdv : Continuous (deriv v) := hv_diff.continuous_deriv (by simp)
          exact hf_cont_box.mul (continuous_const.mul (Complex.continuous_ofReal.comp
            ((hu_diff.continuous.comp continuous_fst).mul (hdv.comp continuous_snd)))).continuousOn
        exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Subset.rfl Ioc_subset_Icc_self)
      have hsplit_T : (∫ p in Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc ε δ₀,
          f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * Ψ p) =
          (∫ p in Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc ε δ₀, T1 p) +
          (∫ p in Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc ε δ₀, T2 p) := by
        rw [← integral_add hT1_int hT2_int]
        refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Ioc) (fun p _ => ?_)
        dsimp only [T1, T2, Ψ]; ring
      -- Fubini on T1 (integrate `x` first, then `y`) and apply 1D IBP in `x`
      have hT1_eval : ∫ p in Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc ε δ₀, T1 p =
          -∫ y in Ioc ε δ₀, ∫ x in Icc (E₀ - δ₀) (E₀ + δ₀),
            deriv f ((x : ℂ) + (y : ℂ) * Complex.I) * ((u x * v y : ℝ) : ℂ) := by
        have hT1_prod : Integrable T1 ((volume.restrict (Icc (E₀ - δ₀) (E₀ + δ₀))).prod (volume.restrict (Ioc ε δ₀))) := by
          rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
        rw [show (∫ p in Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc ε δ₀, T1 p) =
            ∫ p, T1 p ∂((volume.restrict (Icc (E₀ - δ₀) (E₀ + δ₀))).prod (volume.restrict (Ioc ε δ₀))) by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]]
        rw [integral_prod_symm _ hT1_prod, ← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : E₀ - δ₀ ≤ E₀ + δ₀),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : E₀ - δ₀ ≤ E₀ + δ₀)]
        have hfx_deriv : ∀ x ∈ uIcc (E₀ - δ₀) (E₀ + δ₀),
            HasDerivAt (fun t : ℝ => f ((t : ℂ) + (y : ℂ) * Complex.I))
              (deriv f ((x : ℂ) + (y : ℂ) * Complex.I)) x := by
          intro x hx
          rw [Set.uIcc_of_le (by linarith)] at hx
          have harg : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) 1 x := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
          have h0 := (hf_diff_at x hx y ⟨hy.1.le, hy.2⟩).scomp x harg
          rw [smul_eq_mul, one_mul] at h0
          exact h0
        have hux_deriv : ∀ x ∈ uIcc (E₀ - δ₀) (E₀ + δ₀),
            HasDerivAt (fun t : ℝ => ((u t * v y : ℝ) : ℂ)) (((deriv u x * v y : ℝ) : ℂ)) x := by
          intro x _
          have h1 : HasDerivAt (fun t : ℝ => u t * v y) (deriv u x * v y) x :=
            ((hu_diff.differentiable (by simp) x).hasDerivAt).mul_const (v y)
          exact h1.ofReal_comp
        have hfx'_int : IntervalIntegrable (fun x : ℝ => deriv f ((x : ℂ) + (y : ℂ) * Complex.I))
            volume (E₀ - δ₀) (E₀ + δ₀) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (by linarith)]
          exact hdf_cont_box.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun x hx => ⟨hx, hy.1.le, hy.2⟩)
        have hux'_int : IntervalIntegrable (fun x : ℝ => ((deriv u x * v y : ℝ) : ℂ))
            volume (E₀ - δ₀) (E₀ + δ₀) :=
          (Complex.continuous_ofReal.comp ((hu_diff.continuous_deriv (by simp)).mul continuous_const)).intervalIntegrable _ _
        have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hfx_deriv hux_deriv hfx'_int hux'_int
        rw [hu_zero_end.1, hu_zero_end.2] at hibp
        simp only [zero_mul, Complex.ofReal_zero, mul_zero, sub_self, zero_sub] at hibp
        simpa [T1] using hibp
      -- Fubini on T2 (integrate `y` first, then `x`) and apply 1D IBP in `y`
      have hT2_eval : ∫ p in Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc ε δ₀, T2 p =
          -Complex.I * (v ε : ℂ) * (∫ x in Icc (E₀ - δ₀) (E₀ + δ₀), (u x : ℂ) * f ((x : ℂ) + (ε : ℂ) * Complex.I)) +
          ∫ x in Icc (E₀ - δ₀) (E₀ + δ₀), ∫ y in Ioc ε δ₀,
            deriv f ((x : ℂ) + (y : ℂ) * Complex.I) * ((u x * v y : ℝ) : ℂ) := by
        have hT2_prod : Integrable T2 ((volume.restrict (Icc (E₀ - δ₀) (E₀ + δ₀))).prod (volume.restrict (Ioc ε δ₀))) := by
          rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
        rw [show (∫ p in Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc ε δ₀, T2 p) =
            ∫ p, T2 p ∂((volume.restrict (Icc (E₀ - δ₀) (E₀ + δ₀))).prod (volume.restrict (Ioc ε δ₀))) by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]]
        rw [integral_prod _ hT2_prod]
        have hinner : ∀ x ∈ Icc (E₀ - δ₀) (E₀ + δ₀),
            (∫ y in Ioc ε δ₀, T2 (x, y)) =
            -Complex.I * (v ε : ℂ) * ((u x : ℂ) * f ((x : ℂ) + (ε : ℂ) * Complex.I)) +
            ∫ y in Ioc ε δ₀, deriv f ((x : ℂ) + (y : ℂ) * Complex.I) * ((u x * v y : ℝ) : ℂ) := by
          intro x hx
          rw [← intervalIntegral.integral_of_le hεδ.le, ← intervalIntegral.integral_of_le hεδ.le]
          have hfy_deriv : ∀ y ∈ uIcc ε δ₀,
              HasDerivAt (fun t : ℝ => f ((x : ℂ) + (t : ℂ) * Complex.I))
                (deriv f ((x : ℂ) + (y : ℂ) * Complex.I) * Complex.I) y := by
            intro y hy
            rw [Set.uIcc_of_le hεδ.le] at hy
            have harg : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
              simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
            have h0 := (hf_diff_at x hx y hy).scomp y harg
            rw [smul_eq_mul, mul_comm] at h0
            exact h0
          have hvy_deriv : ∀ y ∈ uIcc ε δ₀,
              HasDerivAt (fun t : ℝ => Complex.I * ((u x * v t : ℝ) : ℂ))
                (Complex.I * ((u x * deriv v y : ℝ) : ℂ)) y := by
            intro y _
            have h1 : HasDerivAt (fun t : ℝ => u x * v t) (u x * deriv v y) y :=
              ((hv_diff.differentiable (by simp) y).hasDerivAt).const_mul (u x)
            exact h1.ofReal_comp.const_mul Complex.I
          have hfy'_int : IntervalIntegrable (fun y : ℝ => deriv f ((x : ℂ) + (y : ℂ) * Complex.I) * Complex.I)
              volume ε δ₀ := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le hεδ.le]
            exact (hdf_cont_box.comp (continuous_const.prodMk continuous_id).continuousOn
              (fun y hy => ⟨hx, hy⟩)).mul continuousOn_const
          have hvy'_int : IntervalIntegrable (fun y : ℝ => Complex.I * ((u x * deriv v y : ℝ) : ℂ))
              volume ε δ₀ :=
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.mul (hv_diff.continuous_deriv (by simp))))).intervalIntegrable _ _
          have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hfy_deriv hvy_deriv hfy'_int hvy'_int
          rw [hv_zero_top] at hibp
          simp only [mul_zero, Complex.ofReal_zero, zero_sub] at hibp
          have hrew : (fun y : ℝ =>
              deriv f ((x : ℂ) + (y : ℂ) * Complex.I) * Complex.I * (Complex.I * ((u x * v y : ℝ) : ℂ))) =
              fun y : ℝ => -(deriv f ((x : ℂ) + (y : ℂ) * Complex.I) * ((u x * v y : ℝ) : ℂ)) := by
            ext y
            have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
            linear_combination (deriv f ((x : ℂ) + (y : ℂ) * Complex.I) * ((u x * v y : ℝ) : ℂ)) * hI2
          rw [hrew, intervalIntegral.integral_neg, sub_neg_eq_add] at hibp
          change ∫ y : ℝ in ε..δ₀, f ((x : ℂ) + (y : ℂ) * Complex.I) * (Complex.I * ((u x * deriv v y : ℝ) : ℂ)) = _
          rw [hibp]; push_cast; ring
        rw [setIntegral_congr_fun measurableSet_Icc hinner]
        have hint_bd : IntegrableOn (fun x : ℝ => -Complex.I * (v ε : ℂ) * ((u x : ℂ) * f ((x : ℂ) + (ε : ℂ) * Complex.I)))
            (Icc (E₀ - δ₀) (E₀ + δ₀)) := by
          have hcont : ContinuousOn (fun x : ℝ => -Complex.I * (v ε : ℂ) * ((u x : ℂ) * f ((x : ℂ) + (ε : ℂ) * Complex.I)))
              (Icc (E₀ - δ₀) (E₀ + δ₀)) :=
            continuousOn_const.mul ((Complex.continuous_ofReal.comp hu_diff.continuous).continuousOn.mul
              (hf_cont_box.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx, le_rfl, hεδ.le⟩)))
          exact hcont.integrableOn_compact isCompact_Icc
        have hint_bulk : IntegrableOn (fun x : ℝ => ∫ y in Ioc ε δ₀,
            deriv f ((x : ℂ) + (y : ℂ) * Complex.I) * ((u x * v y : ℝ) : ℂ)) (Icc (E₀ - δ₀) (E₀ + δ₀)) := by
          have hjoint : IntegrableOn (fun p : ℝ × ℝ =>
              deriv f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * ((u p.1 * v p.2 : ℝ) : ℂ))
              (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc ε δ₀) := by
            have hcont : ContinuousOn (fun p : ℝ × ℝ =>
                deriv f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * ((u p.1 * v p.2 : ℝ) : ℂ))
                (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Icc ε δ₀) :=
              hdf_cont_box.mul (Complex.continuous_ofReal.comp
                ((hu_diff.continuous.comp continuous_fst).mul (hv_diff.continuous.comp continuous_snd))).continuousOn
            exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
              (prod_mono Subset.rfl Ioc_subset_Icc_self)
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hjoint
          exact hjoint.integral_prod_left
        rw [integral_add hint_bd hint_bulk, integral_const_mul]
      -- Swap `x` and `y` in the bulk term of `hT2_eval` so it cancels `hT1_eval` identically!
      have hswap_bulk : (∫ x in Icc (E₀ - δ₀) (E₀ + δ₀), ∫ y in Ioc ε δ₀,
            deriv f ((x : ℂ) + (y : ℂ) * Complex.I) * ((u x * v y : ℝ) : ℂ)) =
          ∫ y in Ioc ε δ₀, ∫ x in Icc (E₀ - δ₀) (E₀ + δ₀),
            deriv f ((x : ℂ) + (y : ℂ) * Complex.I) * ((u x * v y : ℝ) : ℂ) := by
        have hjoint : Integrable (fun p : ℝ × ℝ =>
            deriv f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * ((u p.1 * v p.2 : ℝ) : ℂ))
            ((volume.restrict (Icc (E₀ - δ₀) (E₀ + δ₀))).prod (volume.restrict (Ioc ε δ₀))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          have hcont : ContinuousOn (fun p : ℝ × ℝ =>
              deriv f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * ((u p.1 * v p.2 : ℝ) : ℂ))
              (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Icc ε δ₀) :=
            hdf_cont_box.mul (Complex.continuous_ofReal.comp
              ((hu_diff.continuous.comp continuous_fst).mul (hv_diff.continuous.comp continuous_snd))).continuousOn
          exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (prod_mono Subset.rfl Ioc_subset_Icc_self)
        exact integral_integral_swap hjoint
      -- Replace `∫ x in Icc (E₀ - δ₀) (E₀ + δ₀), u x * f(x + i ε)` with `∫ x : ℝ, u x * f(x + i ε)`
      have hfull_x : (∫ x in Icc (E₀ - δ₀) (E₀ + δ₀), (u x : ℂ) * f ((x : ℂ) + (ε : ℂ) * Complex.I)) =
          ∫ x : ℝ, (u x : ℂ) * f ((x : ℂ) + (ε : ℂ) * Complex.I) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)
        have hu0 : u x = 0 := by
          by_contra hne; exact hx (Ioo_subset_Icc_self (hu_sub (subset_tsupport u hne)))
        rw [hu0, Complex.ofReal_zero, zero_mul]
      rw [hsplit_T, hT1_eval, hT2_eval, hswap_bulk, hfull_x]
      ring
    -- Step 4c: Let `ε ↓ 0` on both sides of `hslice_eval`!
    have hlhs_lim : Tendsto (fun ε : ℝ =>
        ∫ p in Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc ε δ₀, f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * Ψ p)
        (nhdsWithin 0 (Ioi 0))
        (nhds (∫ p in Rup, f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * Ψ p)) := by
      have heq_ind : ∀ ε : ℝ, 0 < ε →
          (∫ p in Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc ε δ₀, f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * Ψ p) =
          ∫ p in Rup, { q : ℝ × ℝ | ε < q.2 }.indicator (fun q => f ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) * Ψ q) p := by
        intro ε hε
        have hsub : Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc ε δ₀ ⊆ Rup :=
          prod_mono Subset.rfl (fun y hy => ⟨lt_trans hε hy.1, hy.2⟩)
        rw [← integral_indicator (measurableSet_Icc.prod measurableSet_Ioc),
          ← integral_indicator (measurableSet_Icc.prod measurableSet_Ioc)]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        by_cases hp : p ∈ Rup
        · rw [indicator_of_mem hp]
          by_cases hεp : p ∈ { q : ℝ × ℝ | ε < q.2 }
          · have hp_mem : p ∈ Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc ε δ₀ := ⟨hp.1, hεp, hp.2.2⟩
            rw [indicator_of_mem hεp, indicator_of_mem hp_mem]
          · rw [indicator_of_notMem hεp, indicator_of_notMem (fun h => hεp h.2.1)]
        · rw [indicator_of_notMem hp, indicator_of_notMem (fun h => hp (hsub h))]
      have hdct : Tendsto (fun ε : ℝ =>
          ∫ p in Rup, { q : ℝ × ℝ | ε < q.2 }.indicator (fun q => f ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) * Ψ q) p)
          (nhdsWithin 0 (Ioi 0))
          (nhds (∫ p in Rup, f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * Ψ p)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (bound := fun p => ‖f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * Ψ p‖) ?_ ?_ hFΨ_int_up.norm ?_
        · refine Eventually.of_forall fun ε => ?_
          exact hFΨ_int_up.aestronglyMeasurable.indicator (measurableSet_lt measurable_const measurable_snd)
        · refine Eventually.of_forall fun ε => Eventually.of_forall fun p => ?_
          by_cases hεp : p ∈ { q : ℝ × ℝ | ε < q.2 }
          · rw [indicator_of_mem hεp]
          · rw [indicator_of_notMem hεp, norm_zero]; exact norm_nonneg _
        · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioc)] with p hp
          have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), ε < p.2 :=
            nhdsWithin_le_nhds (Iio_mem_nhds hp.2.1)
          exact tendsto_const_nhds.congr' (hev.mono fun ε hε =>
            (indicator_of_mem (show p ∈ { q : ℝ × ℝ | ε < q.2 } from hε) _).symm)
      refine hdct.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (heq_ind ε hε).symm
    have hrhs_lim : Tendsto (fun ε : ℝ =>
        -Complex.I * (v ε : ℂ) * ∫ x : ℝ, (u x : ℂ) * f ((x : ℂ) + (ε : ℂ) * Complex.I))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hv_lim : Tendsto (fun ε : ℝ => -Complex.I * (v ε : ℂ)) (nhdsWithin 0 (Ioi 0))
          (nhds (-Complex.I * (v 0 : ℂ))) :=
        ((tendsto_const_nhds.mul ((Complex.continuous_ofReal.comp hv_diff.continuous).tendsto 0)).mono_left
          nhdsWithin_le_nhds)
      have hbd := hbd_zero u hu_diff hu_supp (hu_sub.trans (Ioo_subset_Icc_self.trans hbox_sub_ab))
      simpa using hv_lim.mul hbd
    have hev_eq : (fun ε : ℝ =>
        ∫ p in Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc ε δ₀, f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * Ψ p) =ᶠ[nhdsWithin 0 (Ioi 0)]
        (fun ε : ℝ => -Complex.I * (v ε : ℂ) * ∫ x : ℝ, (u x : ℂ) * f ((x : ℂ) + (ε : ℂ) * Complex.I)) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ₀_pos)] with ε hε0 hεδ
      exact hslice_eval ε hε0 hεδ
    rw [hbox_eq_up]
    exact tendsto_nhds_unique (hlhs_lim.congr' hev_eq) hrhs_lim
  -- Step 5: For every `δ ∈ (0, δ₀ / 4)`, mollify `F` with a product `ContDiffBump` and prove `F_δ ≡ 0` on `ball E₀ (δ₀ / 2)`!
  have hmoll_zero : ∀ (δ : ℝ) (hδ0 : 0 < δ) (_hδ_lt : δ < δ₀ / 4),
      let b1 : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
      let η : ℝ → ℝ := b1.normed volume
      ∀ z ∈ ball (E₀ : ℂ) (δ₀ / 2),
        (∫ p in Rbox, F p * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ)) = 0 := by
    intro δ hδ0 hδ_lt b1 η
    have hη_diff : ContDiff ℝ ∞ η := b1.contDiff_normed
    have hη_supp : HasCompactSupport η := b1.hasCompactSupport_normed
    have hη_tsupp : tsupport η ⊆ closedBall (0 : ℝ) δ := (b1.tsupport_normed_eq (μ := volume)).subset
    have hη_zero_out : ∀ t : ℝ, δ ≤ |t| → η t = 0 := by
      intro t ht
      have hsub : Function.support η ⊆ ball (0 : ℝ) δ := (b1.support_normed_eq (μ := volume)).subset
      by_contra hne
      have hm : t ∈ ball (0 : ℝ) δ := hsub hne
      rw [mem_ball, Real.dist_eq, sub_zero] at hm
      linarith
    let Fδ : ℂ → ℂ := fun z => ∫ p in Rbox, F p * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ)
    -- Step 5a: Compute `∂_x Fδ` and `∂_y Fδ` and show `∂_x Fδ + i ∂_y Fδ = 0` on `ball (E₀ : ℂ) (δ₀ / 2)`!
    let Fx : ℂ → ℂ := fun z => ∫ p in Rbox, F p * ((deriv η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ)
    let Fy : ℂ → ℂ := fun z => ∫ p in Rbox, F p * ((η (z.re - p.1) * deriv η (z.im - p.2) : ℝ) : ℂ)
    obtain ⟨Mη, hMη⟩ := hη_diff.continuous.bounded_above_of_compact_support hη_supp
    have hMη_nn : 0 ≤ Mη := le_trans (norm_nonneg _) (hMη 0)
    have hdη_diff : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη_diff).2
    have hdη_supp : HasCompactSupport (deriv η) := hη_supp.deriv
    obtain ⟨Mdη, hMdη⟩ := hdη_diff.continuous.bounded_above_of_compact_support hdη_supp
    have hMdη_nn : 0 ≤ Mdη := le_trans (norm_nonneg _) (hMdη 0)
    have hFδ_cont : Continuous Fδ := by
      refine continuous_of_dominated (bound := fun p => ‖F p‖ * (Mη * Mη)) ?_ ?_
        (hF_int_box.norm.mul_const (Mη * Mη)) ?_
      · intro z
        exact hF_int_box.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp (((hη_diff.continuous.comp (continuous_const.sub continuous_fst)).mul
            (hη_diff.continuous.comp (continuous_const.sub continuous_snd))))).aestronglyMeasurable
      · intro z; filter_upwards with p
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (by simpa [Real.norm_eq_abs] using hMη (z.re - p.1))
            (by simpa [Real.norm_eq_abs] using hMη (z.im - p.2)) (abs_nonneg _) hMη_nn) (norm_nonneg _)
      · filter_upwards with p
        exact continuous_const.mul (Complex.continuous_ofReal.comp
          ((hη_diff.continuous.comp (Complex.continuous_re.sub continuous_const)).mul
            (hη_diff.continuous.comp (Complex.continuous_im.sub continuous_const))))
    have hFx_cont : Continuous Fx := by
      refine continuous_of_dominated (bound := fun p => ‖F p‖ * (Mdη * Mη)) ?_ ?_
        (hF_int_box.norm.mul_const (Mdη * Mη)) ?_
      · intro z
        exact hF_int_box.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp (((hdη_diff.continuous.comp (continuous_const.sub continuous_fst)).mul
            (hη_diff.continuous.comp (continuous_const.sub continuous_snd))))).aestronglyMeasurable
      · intro z; filter_upwards with p
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (by simpa [Real.norm_eq_abs] using hMdη (z.re - p.1))
            (by simpa [Real.norm_eq_abs] using hMη (z.im - p.2)) (abs_nonneg _) hMdη_nn) (norm_nonneg _)
      · filter_upwards with p
        exact continuous_const.mul (Complex.continuous_ofReal.comp
          ((hdη_diff.continuous.comp (Complex.continuous_re.sub continuous_const)).mul
            (hη_diff.continuous.comp (Complex.continuous_im.sub continuous_const))))
    have hFy_cont : Continuous Fy := by
      refine continuous_of_dominated (bound := fun p => ‖F p‖ * (Mη * Mdη)) ?_ ?_
        (hF_int_box.norm.mul_const (Mη * Mdη)) ?_
      · intro z
        exact hF_int_box.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp (((hη_diff.continuous.comp (continuous_const.sub continuous_fst)).mul
            (hdη_diff.continuous.comp (continuous_const.sub continuous_snd))))).aestronglyMeasurable
      · intro z; filter_upwards with p
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (by simpa [Real.norm_eq_abs] using hMη (z.re - p.1))
            (by simpa [Real.norm_eq_abs] using hMdη (z.im - p.2)) (abs_nonneg _) hMη_nn) (norm_nonneg _)
      · filter_upwards with p
        exact continuous_const.mul (Complex.continuous_ofReal.comp
          ((hη_diff.continuous.comp (Complex.continuous_re.sub continuous_const)).mul
            (hdη_diff.continuous.comp (Complex.continuous_im.sub continuous_const))))
    have hderiv_x : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => Fδ ((t : ℂ) + (y : ℂ) * Complex.I))
        (Fx ((x : ℂ) + (y : ℂ) * Complex.I)) x := by
      intro x y
      have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Rbox) (x₀ := x)
        (s := univ) univ_mem
        (F := fun t p => F p * ((η (t - p.1) * η (y - p.2) : ℝ) : ℂ))
        (F' := fun t p => F p * ((deriv η (t - p.1) * η (y - p.2) : ℝ) : ℂ))
        (by
          refine Eventually.of_forall fun t => hF_int_box.aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp ((hη_diff.continuous.comp (continuous_const.sub continuous_fst)).mul
              (hη_diff.continuous.comp (continuous_const.sub continuous_snd)))).aestronglyMeasurable)
        (by
          refine (hF_int_box.norm.mul_const (Mη * Mη)).mono'
            (hF_int_box.aestronglyMeasurable.mul
              (Complex.continuous_ofReal.comp ((hη_diff.continuous.comp (continuous_const.sub continuous_fst)).mul
                (hη_diff.continuous.comp (continuous_const.sub continuous_snd)))).aestronglyMeasurable) ?_
          filter_upwards with p
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (by simpa [Real.norm_eq_abs] using hMη (x - p.1))
              (by simpa [Real.norm_eq_abs] using hMη (y - p.2)) (abs_nonneg _) hMη_nn) (norm_nonneg _))
        (hF_int_box.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp ((hdη_diff.continuous.comp (continuous_const.sub continuous_fst)).mul
            (hη_diff.continuous.comp (continuous_const.sub continuous_snd)))).aestronglyMeasurable)
        (bound := fun p => ‖F p‖ * (Mdη * Mη))
        (by
          filter_upwards with p t _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (by simpa [Real.norm_eq_abs] using hMdη (t - p.1))
              (by simpa [Real.norm_eq_abs] using hMη (y - p.2)) (abs_nonneg _) hMdη_nn) (norm_nonneg _))
        (hF_int_box.norm.mul_const (Mdη * Mη))
        (by
          filter_upwards with p t _
          have h1 : HasDerivAt (fun s : ℝ => η (s - p.1)) (deriv η (t - p.1)) t := by
            have h0 := ((hη_diff.differentiable (by simp) (t - p.1)).hasDerivAt).comp t
              ((hasDerivAt_id t).sub_const p.1)
            rw [mul_one] at h0
            exact h0
          exact (h1.mul_const (η (y - p.2))).ofReal_comp.const_mul (F p))
      have heq_fn : (fun t : ℝ => ∫ p in Rbox, F p * ((η (t - p.1) * η (y - p.2) : ℝ) : ℂ)) =
          (fun t : ℝ => Fδ ((t : ℂ) + (y : ℂ) * Complex.I)) := by ext t; simp [Fδ]
      have heq_val : (∫ p in Rbox, F p * ((deriv η (x - p.1) * η (y - p.2) : ℝ) : ℂ)) =
          Fx ((x : ℂ) + (y : ℂ) * Complex.I) := by simp [Fx]
      rw [heq_fn, heq_val] at hdom
      exact hdom.2
    have hderiv_y : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => Fδ ((x : ℂ) + (t : ℂ) * Complex.I))
        (Fy ((x : ℂ) + (y : ℂ) * Complex.I)) y := by
      intro x y
      have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Rbox) (x₀ := y)
        (s := univ) univ_mem
        (F := fun t p => F p * ((η (x - p.1) * η (t - p.2) : ℝ) : ℂ))
        (F' := fun t p => F p * ((η (x - p.1) * deriv η (t - p.2) : ℝ) : ℂ))
        (by
          refine Eventually.of_forall fun t => hF_int_box.aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp ((hη_diff.continuous.comp (continuous_const.sub continuous_fst)).mul
              (hη_diff.continuous.comp (continuous_const.sub continuous_snd)))).aestronglyMeasurable)
        (by
          refine (hF_int_box.norm.mul_const (Mη * Mη)).mono'
            (hF_int_box.aestronglyMeasurable.mul
              (Complex.continuous_ofReal.comp ((hη_diff.continuous.comp (continuous_const.sub continuous_fst)).mul
                (hη_diff.continuous.comp (continuous_const.sub continuous_snd)))).aestronglyMeasurable) ?_
          filter_upwards with p
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (by simpa [Real.norm_eq_abs] using hMη (x - p.1))
              (by simpa [Real.norm_eq_abs] using hMη (y - p.2)) (abs_nonneg _) hMη_nn) (norm_nonneg _))
        (hF_int_box.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp ((hη_diff.continuous.comp (continuous_const.sub continuous_fst)).mul
            (hdη_diff.continuous.comp (continuous_const.sub continuous_snd)))).aestronglyMeasurable)
        (bound := fun p => ‖F p‖ * (Mη * Mdη))
        (by
          filter_upwards with p t _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (by simpa [Real.norm_eq_abs] using hMη (x - p.1))
              (by simpa [Real.norm_eq_abs] using hMdη (t - p.2)) (abs_nonneg _) hMη_nn) (norm_nonneg _))
        (hF_int_box.norm.mul_const (Mη * Mdη))
        (by
          filter_upwards with p t _
          have h1 : HasDerivAt (fun s : ℝ => η (s - p.2)) (deriv η (t - p.2)) t := by
            have h0 := ((hη_diff.differentiable (by simp) (t - p.2)).hasDerivAt).comp t
              ((hasDerivAt_id t).sub_const p.2)
            rw [mul_one] at h0
            exact h0
          exact (h1.const_mul (η (x - p.1))).ofReal_comp.const_mul (F p))
      have heq_fn : (fun t : ℝ => ∫ p in Rbox, F p * ((η (x - p.1) * η (t - p.2) : ℝ) : ℂ)) =
          (fun t : ℝ => Fδ ((x : ℂ) + (t : ℂ) * Complex.I)) := by ext t; simp [Fδ]
      have heq_val : (∫ p in Rbox, F p * ((η (x - p.1) * deriv η (y - p.2) : ℝ) : ℂ)) =
          Fy ((x : ℂ) + (y : ℂ) * Complex.I) := by simp [Fy]
      rw [heq_fn, heq_val] at hdom
      exact hdom.2
    have hCR : ∀ z ∈ ball (E₀ : ℂ) (δ₀ / 2), Fx z + Complex.I * Fy z = 0 := by
      intro z hz
      let u : ℝ → ℝ := fun x => η (z.re - x)
      let v : ℝ → ℝ := fun y => η (z.im - y)
      have hz_re : |z.re - E₀| < δ₀ / 2 := by
        have := Complex.abs_re_le_norm (z - (E₀ : ℂ))
        rw [← Complex.dist_eq] at this
        simpa [Complex.sub_re] using lt_of_le_of_lt this (mem_ball.mp hz)
      have hz_im : |z.im| < δ₀ / 2 := by
        have := Complex.abs_im_le_norm (z - (E₀ : ℂ))
        rw [← Complex.dist_eq] at this
        simpa [Complex.sub_im] using lt_of_le_of_lt this (mem_ball.mp hz)
      have hu_diff : ContDiff ℝ ∞ u := hη_diff.comp (contDiff_const.sub contDiff_id)
      have hv_diff : ContDiff ℝ ∞ v := hη_diff.comp (contDiff_const.sub contDiff_id)
      have hu_supp : HasCompactSupport u := by
        have hcomp : u = η ∘ (fun x : ℝ => z.re - x) := rfl
        rw [hcomp]
        exact hη_supp.comp_homeomorph (Homeomorph.subLeft z.re)
      have hv_supp : HasCompactSupport v := by
        have hcomp : v = η ∘ (fun y : ℝ => z.im - y) := rfl
        rw [hcomp]
        exact hη_supp.comp_homeomorph (Homeomorph.subLeft z.im)
      have hu_sub : tsupport u ⊆ Ioo (E₀ - δ₀) (E₀ + δ₀) := by
        intro x hx
        have hmem : z.re - x ∈ tsupport η := by
          have : tsupport (η ∘ Homeomorph.subLeft z.re) = (Homeomorph.subLeft z.re) ⁻¹' tsupport η :=
            tsupport_comp_eq_preimage η (Homeomorph.subLeft z.re)
          have hx' : x ∈ tsupport (η ∘ Homeomorph.subLeft z.re) := hx
          rw [this] at hx'
          exact hx'
        have hcb := hη_tsupp hmem
        rw [mem_closedBall, Real.dist_eq, sub_zero] at hcb
        rw [abs_le] at hcb; rw [abs_lt] at hz_re
        exact ⟨by linarith, by linarith⟩
      have hv_sub : tsupport v ⊆ Ioo (-δ₀) δ₀ := by
        intro y hy
        have hmem : z.im - y ∈ tsupport η := by
          have : tsupport (η ∘ Homeomorph.subLeft z.im) = (Homeomorph.subLeft z.im) ⁻¹' tsupport η :=
            tsupport_comp_eq_preimage η (Homeomorph.subLeft z.im)
          have hy' : y ∈ tsupport (η ∘ Homeomorph.subLeft z.im) := hy
          rw [this] at hy'
          exact hy'
        have hcb := hη_tsupp hmem
        rw [mem_closedBall, Real.dist_eq, sub_zero] at hcb
        rw [abs_le] at hcb; rw [abs_lt] at hz_im
        exact ⟨by linarith, by linarith⟩
      have hdu : ∀ x : ℝ, deriv u x = -deriv η (z.re - x) := by
        intro x
        have h1 : HasDerivAt (fun t : ℝ => z.re - t) (-1) x := by
          have h0 := (hasDerivAt_const x z.re).sub (hasDerivAt_id x)
          rw [zero_sub] at h0
          exact h0
        have h2 : HasDerivAt u (-deriv η (z.re - x)) x := by
          have h0 := ((hη_diff.differentiable (by simp) (z.re - x)).hasDerivAt).comp x h1
          rw [mul_neg_one] at h0
          exact h0
        exact h2.deriv
      have hdv : ∀ y : ℝ, deriv v y = -deriv η (z.im - y) := by
        intro y
        have h1 : HasDerivAt (fun t : ℝ => z.im - t) (-1) y := by
          have h0 := (hasDerivAt_const y z.im).sub (hasDerivAt_id y)
          rw [zero_sub] at h0
          exact h0
        have h2 : HasDerivAt v (-deriv η (z.im - y)) y := by
          have h0 := ((hη_diff.differentiable (by simp) (z.im - y)).hasDerivAt).comp y h1
          rw [mul_neg_one] at h0
          exact h0
        exact h2.deriv
      have hd0 := hdbar_prod u v hu_diff hu_supp hu_sub hv_diff hv_supp hv_sub
      have hFx_int : IntegrableOn (fun p : ℝ × ℝ => F p * ((deriv η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ)) Rbox := by
        refine (hF_int_box.norm.mul_const (Mdη * Mη)).mono'
          (hF_int_box.aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp ((hdη_diff.continuous.comp (continuous_const.sub continuous_fst)).mul
              (hη_diff.continuous.comp (continuous_const.sub continuous_snd)))).aestronglyMeasurable) ?_
        filter_upwards with p
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (by simpa [Real.norm_eq_abs] using hMdη (z.re - p.1))
            (by simpa [Real.norm_eq_abs] using hMη (z.im - p.2)) (abs_nonneg _) hMdη_nn) (norm_nonneg _)
      have hFy_int : IntegrableOn (fun p : ℝ × ℝ => F p * ((η (z.re - p.1) * deriv η (z.im - p.2) : ℝ) : ℂ)) Rbox := by
        refine (hF_int_box.norm.mul_const (Mη * Mdη)).mono'
          (hF_int_box.aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp ((hη_diff.continuous.comp (continuous_const.sub continuous_fst)).mul
              (hdη_diff.continuous.comp (continuous_const.sub continuous_snd)))).aestronglyMeasurable) ?_
        filter_upwards with p
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (by simpa [Real.norm_eq_abs] using hMη (z.re - p.1))
            (by simpa [Real.norm_eq_abs] using hMdη (z.im - p.2)) (abs_nonneg _) hMη_nn) (norm_nonneg _)
      have heq_neg : Fx z + Complex.I * Fy z =
          -∫ p in Rbox, F p * (((deriv u p.1 * v p.2 : ℝ) : ℂ) + Complex.I * ((u p.1 * deriv v p.2 : ℝ) : ℂ)) := by
        dsimp only [Fx, Fy]
        rw [← integral_const_mul, ← integral_add hFx_int (hFy_int.const_mul Complex.I), ← integral_neg]
        refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) (fun p _ => ?_)
        rw [hdu p.1, hdv p.2]
        dsimp only [u, v]
        push_cast; ring
      rw [heq_neg, hd0, neg_zero]
    -- Step 5b: Rectangle integral of `Fδ` vanishes by 1D FTC + Fubini + `hCR`, so Morera gives `DifferentiableOn ℂ Fδ`!
    have hFδ_diff : DifferentiableOn ℂ Fδ (ball (E₀ : ℂ) (δ₀ / 2)) := by
      rw [← Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_ball]
      refine ⟨?_, hFδ_cont.continuousOn⟩
      intro z₁ z₂ hrect
      -- `∫ x in z₁.re..z₂.re, (Fδ(x + i z₁.im) - Fδ(x + i z₂.im)) + i ∫ y in z₁.im..z₂.im, (Fδ(z₂.re + i y) - Fδ(z₁.re + i y))`
      have hhor : (∫ x in z₁.re..z₂.re, Fδ ((x : ℂ) + (z₁.im : ℂ) * Complex.I)) -
          (∫ x in z₁.re..z₂.re, Fδ ((x : ℂ) + (z₂.im : ℂ) * Complex.I)) =
          -∫ x in z₁.re..z₂.re, ∫ y in z₁.im..z₂.im, Fy ((x : ℂ) + (y : ℂ) * Complex.I) := by
        have hi1 : IntervalIntegrable (fun x : ℝ => Fδ ((x : ℂ) + (z₁.im : ℂ) * Complex.I)) volume z₁.re z₂.re :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        have hi2 : IntervalIntegrable (fun x : ℝ => Fδ ((x : ℂ) + (z₂.im : ℂ) * Complex.I)) volume z₁.re z₂.re :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr (fun x _ => ?_)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := z₁.im) (b := z₂.im)
          (f := fun y : ℝ => Fδ ((x : ℂ) + (y : ℂ) * Complex.I))
          (f' := fun y : ℝ => Fy ((x : ℂ) + (y : ℂ) * Complex.I))
          (fun y _ => hderiv_y x y)
          (Continuous.intervalIntegrable (by fun_prop) z₁.im z₂.im)
        rw [hftc]; ring
      have hvert : (∫ y in z₁.im..z₂.im, Fδ ((z₂.re : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y in z₁.im..z₂.im, Fδ ((z₁.re : ℂ) + (y : ℂ) * Complex.I)) =
          ∫ y in z₁.im..z₂.im, ∫ x in z₁.re..z₂.re, Fx ((x : ℂ) + (y : ℂ) * Complex.I) := by
        have hi1 : IntervalIntegrable (fun y : ℝ => Fδ ((z₂.re : ℂ) + (y : ℂ) * Complex.I)) volume z₁.im z₂.im :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        have hi2 : IntervalIntegrable (fun y : ℝ => Fδ ((z₁.re : ℂ) + (y : ℂ) * Complex.I)) volume z₁.im z₂.im :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        rw [← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr (fun y _ => ?_)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := z₁.re) (b := z₂.re)
          (f := fun x : ℝ => Fδ ((x : ℂ) + (y : ℂ) * Complex.I))
          (f' := fun x : ℝ => Fx ((x : ℂ) + (y : ℂ) * Complex.I))
          (fun x _ => hderiv_x x y)
          (Continuous.intervalIntegrable (by fun_prop) z₁.re z₂.re)
        exact hftc.symm
      have hswap : (∫ y in z₁.im..z₂.im, ∫ x in z₁.re..z₂.re, Fx ((x : ℂ) + (y : ℂ) * Complex.I)) =
          ∫ x in z₁.re..z₂.re, ∫ y in z₁.im..z₂.im, Fx ((x : ℂ) + (y : ℂ) * Complex.I) :=
        intervalIntegral_swap_continuous
          (g := fun x y => Fx ((x : ℂ) + (y : ℂ) * Complex.I))
          (hFx_cont.comp ((Complex.continuous_ofReal.comp continuous_fst).add
            ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))
          z₁.re z₂.re z₁.im z₂.im
      rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
      have hrew_rect : ((∫ x in z₁.re..z₂.re, Fδ ((x : ℂ) + (z₁.im : ℂ) * Complex.I)) -
          (∫ x in z₁.re..z₂.re, Fδ ((x : ℂ) + (z₂.im : ℂ) * Complex.I)) +
          Complex.I • (∫ y in z₁.im..z₂.im, Fδ ((z₂.re : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y in z₁.im..z₂.im, Fδ ((z₁.re : ℂ) + (y : ℂ) * Complex.I))) =
          ((∫ x in z₁.re..z₂.re, Fδ ((x : ℂ) + (z₁.im : ℂ) * Complex.I)) -
          (∫ x in z₁.re..z₂.re, Fδ ((x : ℂ) + (z₂.im : ℂ) * Complex.I))) +
          Complex.I * ((∫ y in z₁.im..z₂.im, Fδ ((z₂.re : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y in z₁.im..z₂.im, Fδ ((z₁.re : ℂ) + (y : ℂ) * Complex.I))) := by
        simp only [smul_eq_mul]; ring
      rw [hrew_rect, hhor, hvert, hswap, ← intervalIntegral.integral_const_mul]
      have hFy_cont_int : Continuous (fun x : ℝ => ∫ y in z₁.im..z₂.im, Fy ((x : ℂ) + (y : ℂ) * Complex.I)) :=
        continuous_intervalIntegral_of_continuous (g := fun x y => Fy ((x : ℂ) + (y : ℂ) * Complex.I))
          (hFy_cont.comp ((Complex.continuous_ofReal.comp continuous_fst).add
            ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))) z₁.im z₂.im
      have hFx_cont_int : Continuous (fun x : ℝ => ∫ y in z₁.im..z₂.im, Fx ((x : ℂ) + (y : ℂ) * Complex.I)) :=
        continuous_intervalIntegral_of_continuous (g := fun x y => Fx ((x : ℂ) + (y : ℂ) * Complex.I))
          (hFx_cont.comp ((Complex.continuous_ofReal.comp continuous_fst).add
            ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))) z₁.im z₂.im
      have hcomb : (-∫ x in z₁.re..z₂.re, ∫ y in z₁.im..z₂.im, Fy ((x : ℂ) + (y : ℂ) * Complex.I)) +
          (∫ x in z₁.re..z₂.re, Complex.I * ∫ y in z₁.im..z₂.im, Fx ((x : ℂ) + (y : ℂ) * Complex.I)) =
          ∫ x in z₁.re..z₂.re, ∫ y in z₁.im..z₂.im,
            Complex.I * (Fx ((x : ℂ) + (y : ℂ) * Complex.I) + Complex.I * Fy ((x : ℂ) + (y : ℂ) * Complex.I)) := by
        have ha1 : IntervalIntegrable (fun x : ℝ => -∫ y in z₁.im..z₂.im, Fy ((x : ℂ) + (y : ℂ) * Complex.I))
            volume z₁.re z₂.re := Continuous.intervalIntegrable (by fun_prop) _ _
        have ha2 : IntervalIntegrable (fun x : ℝ => Complex.I * ∫ y in z₁.im..z₂.im, Fx ((x : ℂ) + (y : ℂ) * Complex.I))
            volume z₁.re z₂.re := Continuous.intervalIntegrable (by fun_prop) _ _
        rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_add ha1 ha2]
        refine intervalIntegral.integral_congr (fun x _ => ?_)
        have hb1 : IntervalIntegrable (fun y : ℝ => -Fy ((x : ℂ) + (y : ℂ) * Complex.I))
            volume z₁.im z₂.im := Continuous.intervalIntegrable (by fun_prop) _ _
        have hb2 : IntervalIntegrable (fun y : ℝ => Complex.I * Fx ((x : ℂ) + (y : ℂ) * Complex.I))
            volume z₁.im z₂.im := Continuous.intervalIntegrable (by fun_prop) _ _
        rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add hb1 hb2]
        refine intervalIntegral.integral_congr (fun y _ => ?_)
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination -Fy ((x : ℂ) + (y : ℂ) * Complex.I) * hI2
      rw [hcomb]
      have hzero_in : ∀ x ∈ uIcc z₁.re z₂.re, ∀ y ∈ uIcc z₁.im z₂.im,
          Complex.I * (Fx ((x : ℂ) + (y : ℂ) * Complex.I) + Complex.I * Fy ((x : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
        intro x hx y hy
        have hmem : ((x : ℂ) + (y : ℂ) * Complex.I) ∈ ball (E₀ : ℂ) (δ₀ / 2) := by
          apply hrect
          exact ⟨by simpa using hx, by simpa using hy⟩
        rw [hCR _ hmem, mul_zero]
      have h1 : ∀ x ∈ uIcc z₁.re z₂.re,
          (∫ y in z₁.im..z₂.im,
            Complex.I * (Fx ((x : ℂ) + (y : ℂ) * Complex.I) + Complex.I * Fy ((x : ℂ) + (y : ℂ) * Complex.I))) = 0 := by
        intro x hx
        rw [intervalIntegral.integral_congr (fun y hy => hzero_in x hx y hy), intervalIntegral.integral_zero]
      rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_zero]
    -- Step 5c: `Fδ = 0` on the lower open neighborhood of `E₀ - i * (δ₀ / 3)`, hence `≡ 0` on `ball E₀ (δ₀ / 2)`!
    let z_bot : ℂ := (E₀ : ℂ) - ((δ₀ / 3 : ℝ) : ℂ) * Complex.I
    have hz_bot_mem : z_bot ∈ ball (E₀ : ℂ) (δ₀ / 2) := by
      rw [mem_ball, Complex.dist_eq]
      have hsub : z_bot - (E₀ : ℂ) = -(((δ₀ / 3 : ℝ) : ℂ) * Complex.I) := by dsimp [z_bot]; ring
      rw [hsub, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    have hev_zero : Fδ =ᶠ[𝓝 z_bot] 0 := by
      have hopen : IsOpen { z : ℂ | z.im < -δ } := isOpen_lt Complex.continuous_im continuous_const
      have hmem : z_bot ∈ { z : ℂ | z.im < -δ } := by
        change z_bot.im < -δ
        have : z_bot.im = -(δ₀ / 3) := by dsimp [z_bot]; simp
        linarith
      filter_upwards [hopen.mem_nhds hmem] with z hz
      change ∫ p in Rbox, F p * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ) = 0
      rw [← integral_zero (ℝ × ℝ) ℂ]
      refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) (fun p _ => ?_)
      rcases le_or_gt p.2 0 with hp0 | hp0
      · dsimp only [F]; simp [not_lt.mpr hp0]
      · have hfar : δ ≤ |z.im - p.2| := by
          have : z.im < -δ := hz
          rw [abs_of_neg (by linarith)]
          linarith
        rw [hη_zero_out (z.im - p.2) hfar, mul_zero, Complex.ofReal_zero, mul_zero]
    have hana : AnalyticOnNhd ℂ Fδ (ball (E₀ : ℂ) (δ₀ / 2)) := hFδ_diff.analyticOnNhd isOpen_ball
    exact hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hz_bot_mem hev_zero
  -- Step 6: For every `z ∈ ball (E₀ : ℂ) (δ₀ / 2)` with `0 < z.im`, `Fδ z → f z` as `δ ↓ 0`, hence `f z = 0`!
  have hf_zero_upper : ∀ z ∈ ball (E₀ : ℂ) (δ₀ / 2), 0 < z.im → f z = 0 := by
    intro z hz hzim
    by_contra hne
    have hpos : 0 < ‖f z‖ := norm_pos_iff.mpr hne
    have hz_slit : z ∈ slitDisk (2 * m) r := by
      have hz_re : |z.re - E₀| < δ₀ / 2 := by
        have := Complex.abs_re_le_norm (z - (E₀ : ℂ))
        rw [← Complex.dist_eq] at this
        simpa [Complex.sub_re] using lt_of_le_of_lt this (mem_ball.mp hz)
      have hz_im : |z.im| < δ₀ / 2 := by
        have := Complex.abs_im_le_norm (z - (E₀ : ℂ))
        rw [← Complex.dist_eq] at this
        simpa [Complex.sub_im] using lt_of_le_of_lt this (mem_ball.mp hz)
      rw [← Complex.re_add_im z]
      exact hupper_in_slit z.re ⟨by linarith [(abs_lt.mp hz_re).1], by linarith [(abs_lt.mp hz_re).2]⟩
        z.im ⟨hzim, by linarith [(abs_lt.mp hz_im).2]⟩
    have hf_cont_at : ContinuousAt f z :=
      (hf_diff z hz_slit).continuousWithinAt.continuousAt ((isOpen_slitDisk (2 * m) r).mem_nhds hz_slit)
    obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.continuousAt_iff.mp hf_cont_at (‖f z‖ / 2) (by positivity)
    let δ : ℝ := min (min (δ₀ / 8) (z.im / 2)) (ρ₀ / 4)
    have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have hδ_lt : δ < δ₀ / 4 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
    have hδ_im : δ < z.im := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
    have hδ_ρ : 2 * δ < ρ₀ := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) (by linarith)
    let b1 : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
    let η : ℝ → ℝ := b1.normed volume
    have h0 := hmoll_zero δ hδ_pos hδ_lt z hz
    -- Prove `∫ p in Rbox, η(z.re - p.1) * η(z.im - p.2) = 1`
    have hz_re : |z.re - E₀| < δ₀ / 2 := by
      have := Complex.abs_re_le_norm (z - (E₀ : ℂ))
      rw [← Complex.dist_eq] at this
      simpa [Complex.sub_re] using lt_of_le_of_lt this (mem_ball.mp hz)
    have hz_im : |z.im| < δ₀ / 2 := by
      have := Complex.abs_im_le_norm (z - (E₀ : ℂ))
      rw [← Complex.dist_eq] at this
      simpa [Complex.sub_im] using lt_of_le_of_lt this (mem_ball.mp hz)
    have hη_int1 : ∫ t : ℝ, η t = 1 := b1.integral_normed
    have hη_cont : Continuous η := (b1.contDiff_normed (μ := volume) (n := 0)).continuous
    have hη_supp : HasCompactSupport η := b1.hasCompactSupport_normed (μ := volume)
    have hη_zero_out : ∀ t : ℝ, δ ≤ |t| → η t = 0 := by
      intro t ht; by_contra hne'
      have hm : t ∈ ball (0 : ℝ) δ := (b1.support_normed_eq (μ := volume)).subset hne'
      rw [mem_ball, Real.dist_eq, sub_zero] at hm; linarith
    have hint_x : ∫ x in Icc (E₀ - δ₀) (E₀ + δ₀), η (z.re - x) = 1 := by
      have heq_all : ∫ x in Icc (E₀ - δ₀) (E₀ + δ₀), η (z.re - x) = ∫ x : ℝ, η (z.re - x) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)
        apply hη_zero_out
        by_contra hlt; push Not at hlt; rw [abs_lt] at hlt; rw [abs_lt] at hz_re
        exact hx ⟨by linarith, by linarith⟩
      rw [heq_all, integral_sub_left_eq_self η volume z.re, hη_int1]
    have hint_y : ∫ y in Icc (-δ₀) δ₀, η (z.im - y) = 1 := by
      have heq_all : ∫ y in Icc (-δ₀) δ₀, η (z.im - y) = ∫ y : ℝ, η (z.im - y) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)
        apply hη_zero_out
        by_contra hlt; push Not at hlt; rw [abs_lt] at hlt; rw [abs_lt] at hz_im
        exact hy ⟨by linarith, by linarith⟩
      rw [heq_all, integral_sub_left_eq_self η volume z.im, hη_int1]
    have hbox_mass : ∫ p in Rbox, η (z.re - p.1) * η (z.im - p.2) = 1 := by
      dsimp only [Rbox]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        integral_prod_mul (f := fun x => η (z.re - x)) (g := fun y => η (z.im - y)),
        hint_x, hint_y, mul_one]
    have hbox_mass_C : ∫ p in Rbox, f z * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ) = f z := by
      rw [integral_const_mul]
      have hof : (∫ p in Rbox, ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ)) =
          ((∫ p in Rbox, η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm
          (((hη_cont.comp (continuous_const.sub continuous_fst)).mul
            (hη_cont.comp (continuous_const.sub continuous_snd))).continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc))
      rw [hof, hbox_mass, Complex.ofReal_one, mul_one]
    have hη_nn : ∀ t : ℝ, 0 ≤ η t := b1.nonneg_normed
    have hdiff_le : ‖f z‖ ≤ ‖f z‖ / 2 := by
      have hdiff_eq : f z = ∫ p in Rbox, (f z - F p) * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ) := by
        have hint1 : IntegrableOn (fun p : ℝ × ℝ => f z * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ)) Rbox :=
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((hη_cont.comp (continuous_const.sub continuous_fst)).mul
              (hη_cont.comp (continuous_const.sub continuous_snd))))).continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)
        have hint2 : IntegrableOn (fun p : ℝ × ℝ => F p * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ)) Rbox := by
          obtain ⟨Mη, hMη⟩ := hη_cont.bounded_above_of_compact_support hη_supp
          have hMη_nn : 0 ≤ Mη := le_trans (norm_nonneg _) (hMη 0)
          refine (hF_int_box.norm.mul_const (Mη * Mη)).mono'
            (hF_int_box.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp
              ((hη_cont.comp (continuous_const.sub continuous_fst)).mul
                (hη_cont.comp (continuous_const.sub continuous_snd)))).aestronglyMeasurable) ?_
          filter_upwards with p
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (by simpa [Real.norm_eq_abs] using hMη (z.re - p.1))
              (by simpa [Real.norm_eq_abs] using hMη (z.im - p.2)) (abs_nonneg _) hMη_nn) (norm_nonneg _)
        calc f z = f z - 0 := (sub_zero _).symm
          _ = (∫ p in Rbox, f z * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ)) -
              (∫ p in Rbox, F p * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ)) := by
              rw [hbox_mass_C, h0]
          _ = ∫ p in Rbox, (f z * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ) -
              F p * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ)) := (integral_sub hint1 hint2).symm
          _ = ∫ p in Rbox, (f z - F p) * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ) := by
              refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) (fun p _ => by ring)
      have hstep : ∫ p in Rbox, ‖(f z - F p) * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ)‖ ≤
          ∫ p in Rbox, (‖f z‖ / 2) * (η (z.re - p.1) * η (z.im - p.2)) := by
        have hdom_int : IntegrableOn (fun p : ℝ × ℝ => (‖f z‖ / 2) * (η (z.re - p.1) * η (z.im - p.2))) Rbox :=
          (continuous_const.mul ((hη_cont.comp (continuous_const.sub continuous_fst)).mul
            (hη_cont.comp (continuous_const.sub continuous_snd)))).continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)
        have hleft_int : IntegrableOn (fun p : ℝ × ℝ => ‖(f z - F p) * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ)‖) Rbox := by
          have hint1 : IntegrableOn (fun p : ℝ × ℝ => f z * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ)) Rbox :=
            (continuous_const.mul (Complex.continuous_ofReal.comp
              ((hη_cont.comp (continuous_const.sub continuous_fst)).mul
                (hη_cont.comp (continuous_const.sub continuous_snd))))).continuousOn.integrableOn_compact
              (isCompact_Icc.prod isCompact_Icc)
          have hint2 : IntegrableOn (fun p : ℝ × ℝ => F p * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ)) Rbox := by
            obtain ⟨Mη, hMη⟩ := hη_cont.bounded_above_of_compact_support hη_supp
            have hMη_nn : 0 ≤ Mη := le_trans (norm_nonneg _) (hMη 0)
            refine (hF_int_box.norm.mul_const (Mη * Mη)).mono'
              (hF_int_box.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp
                ((hη_cont.comp (continuous_const.sub continuous_fst)).mul
                  (hη_cont.comp (continuous_const.sub continuous_snd)))).aestronglyMeasurable) ?_
            filter_upwards with p
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (by simpa [Real.norm_eq_abs] using hMη (z.re - p.1))
                (by simpa [Real.norm_eq_abs] using hMη (z.im - p.2)) (abs_nonneg _) hMη_nn) (norm_nonneg _)
          exact ((hint1.sub hint2).congr_fun (fun p _ => by simp only [Pi.sub_apply]; ring)
            (measurableSet_Icc.prod measurableSet_Icc)).norm
        refine setIntegral_mono_on hleft_int hdom_int (measurableSet_Icc.prod measurableSet_Icc) (fun p _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hη_nn _) (hη_nn _))]
        by_cases hnear : |z.re - p.1| < δ ∧ |z.im - p.2| < δ
        · have hp2_pos : 0 < p.2 := by linarith [(abs_lt.mp hnear.2).2]
          have hFp : F p = f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by simp [F, hp2_pos]
          rw [hFp]
          have hdist_lt : dist ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) z < ρ₀ := by
            rw [Complex.dist_eq]
            have hrew : ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) - z =
                ((p.1 - z.re : ℝ) : ℂ) + ((p.2 - z.im : ℝ) : ℂ) * Complex.I := by
              apply Complex.ext <;> simp
            rw [hrew]
            calc ‖((p.1 - z.re : ℝ) : ℂ) + ((p.2 - z.im : ℝ) : ℂ) * Complex.I‖
                ≤ ‖((p.1 - z.re : ℝ) : ℂ)‖ + ‖((p.2 - z.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = |p.1 - z.re| + |p.2 - z.im| := by
                  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                    Complex.norm_real, Real.norm_eq_abs]
              _ = |z.re - p.1| + |z.im - p.2| := by rw [abs_sub_comm p.1 z.re, abs_sub_comm p.2 z.im]
              _ < ρ₀ := by linarith [hnear.1, hnear.2, hδ_ρ]
          have hclose : ‖f z - f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ ≤ ‖f z‖ / 2 := by
            have := hρ₀ hdist_lt
            rw [Complex.dist_eq, norm_sub_rev] at this
            exact this.le
          exact mul_le_mul_of_nonneg_right hclose (mul_nonneg (hη_nn _) (hη_nn _))
        · rw [not_and_or, not_lt, not_lt] at hnear
          rcases hnear with h1 | h2
          · rw [hη_zero_out _ h1, zero_mul, mul_zero, mul_zero]
          · rw [hη_zero_out _ h2, mul_zero, mul_zero, mul_zero]
      calc ‖f z‖
          = ‖∫ p in Rbox, (f z - F p) * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ)‖ := by rw [← hdiff_eq]
        _ ≤ ∫ p in Rbox, ‖(f z - F p) * ((η (z.re - p.1) * η (z.im - p.2) : ℝ) : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ p in Rbox, (‖f z‖ / 2) * (η (z.re - p.1) * η (z.im - p.2)) := hstep
        _ = (‖f z‖ / 2) * ∫ p in Rbox, η (z.re - p.1) * η (z.im - p.2) := integral_const_mul _ _
        _ = ‖f z‖ / 2 := by rw [hbox_mass, mul_one]
    linarith
  -- Step 7: Propagate `f = 0` from `ball E₀ (δ₀ / 2) ∩ {z | 0 < z.im}` to the entire `slitDisk (2m) r`!
  let z_top : ℂ := (E₀ : ℂ) + ((δ₀ / 4 : ℝ) : ℂ) * Complex.I
  have hz_top_ball : z_top ∈ ball (E₀ : ℂ) (δ₀ / 2) := by
    rw [mem_ball, Complex.dist_eq]
    have hsub : z_top - (E₀ : ℂ) = ((δ₀ / 4 : ℝ) : ℂ) * Complex.I := by dsimp [z_top]; ring
    rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  have hz_top_slit : z_top ∈ slitDisk (2 * m) r :=
    hupper_in_slit E₀ ⟨by linarith, by linarith⟩ (δ₀ / 4) ⟨by positivity, by linarith⟩
  have hev_top : f =ᶠ[𝓝 z_top] 0 := by
    have hopen : IsOpen (ball (E₀ : ℂ) (δ₀ / 2) ∩ { z : ℂ | 0 < z.im }) :=
      isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
    have hmem : z_top ∈ ball (E₀ : ℂ) (δ₀ / 2) ∩ { z : ℂ | 0 < z.im } :=
      ⟨hz_top_ball, by change 0 < z_top.im; dsimp [z_top]; simp; positivity⟩
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact hf_zero_upper z hz.1 hz.2
  have hana_slit : AnalyticOnNhd ℂ f (slitDisk (2 * m) r) :=
    hf_diff.analyticOnNhd (isOpen_slitDisk (2 * m) r)
  exact hana_slit.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_slitDisk (2 * m) r hr) hz_top_slit hev_top

/-- Section 6.4 (global Cauchy-integral specialization of `sec6_dbar_box_continuation`):
Let `f(z) = h(z) + ∫_{[2m, B]} ρ(λ) / (λ - z) dμ(λ)` where `h` is holomorphic on `ball (2m) r`
and `ρ` is `μ`-integrable on `[2m, B]`. If `f` has zero upper distributional boundary on a
nonempty open interval `(a, b) ⊆ (2m, min B (2m + r))`, then `f(z) = 0` on the ENTIRE slit disk
`slitDisk (2m) r` — in particular for every real subthreshold `z ∈ (2m - r, 2m)`. -/
theorem sec6_dbar_cauchy_continuation
    (m r B a b : ℝ) (hr : 0 < r) (ha : 2 * m < a) (hab : a < b)
    (_hb_B : b < B) (hb_r : b < 2 * m + r)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h (ball ((2 * m : ℝ) : ℂ) r))
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ρ : ℝ → ℂ) (hρ : IntegrableOn ρ (Icc (2 * m) B) μ)
    (f : ℂ → ℂ)
    (hf_eq : ∀ z ∈ slitDisk (2 * m) r,
      f z = h z + ∫ lam in Icc (2 * m) B, ρ lam / ((lam : ℂ) - z) ∂μ)
    (hbd_zero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      Tendsto (fun ε : ℝ => ∫ x : ℝ, (φ x : ℂ) * f ((x : ℂ) + (ε : ℂ) * Complex.I))
        (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ∀ z ∈ slitDisk (2 * m) r, f z = 0 := by
  have hf_diff : DifferentiableOn ℂ f (slitDisk (2 * m) r) := by
    have hsum : DifferentiableOn ℂ (fun z => h z + ∫ lam in Icc (2 * m) B, ρ lam / ((lam : ℂ) - z) ∂μ)
        (slitDisk (2 * m) r) :=
      (hh.mono sdiff_subset).add (differentiableOn_cauchyIntegral_slitDisk (2 * m) B r hr μ ρ hρ)
    exact hsum.congr hf_eq
  let E₀ : ℝ := (a + b) / 2
  let δ₀ : ℝ := min ((b - a) / 8) ((2 * m + r - E₀) / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (by dsimp [E₀]; linarith)
  have hbox_sub_ab : Icc (E₀ - δ₀) (E₀ + δ₀) ⊆ Ioo a b := by
    intro x hx
    have hle : δ₀ ≤ (b - a) / 8 := min_le_left _ _
    exact ⟨by dsimp [E₀] at hx; linarith [hx.1], by dsimp [E₀] at hx; linarith [hx.2]⟩
  have hbox_in_ball : ∀ x ∈ Icc (E₀ - δ₀) (E₀ + δ₀), ∀ y ∈ Icc (-δ₀) δ₀,
      ((x : ℂ) + (y : ℂ) * Complex.I) ∈ ball ((2 * m : ℝ) : ℂ) r := by
    intro x hx y hy
    rw [mem_ball, Complex.dist_eq]
    have hle1 : δ₀ ≤ (b - a) / 8 := min_le_left _ _
    have hre : |x - 2 * m| ≤ E₀ - 2 * m + δ₀ := by
      rw [abs_le]; constructor <;> [dsimp [E₀] at *; skip] <;> linarith [hx.1, hx.2, ha, hab, hle1]
    have him : |y| ≤ δ₀ := abs_le.mpr ⟨hy.1, hy.2⟩
    have hnorm : ‖((x : ℂ) + (y : ℂ) * Complex.I) - ((2 * m : ℝ) : ℂ)‖ ≤ |x - 2 * m| + |y| := by
      have hrew : ((x : ℂ) + (y : ℂ) * Complex.I) - ((2 * m : ℝ) : ℂ) =
          ((x - 2 * m : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrew]
      calc ‖((x - 2 * m : ℝ) : ℂ) + (y : ℂ) * Complex.I‖
          ≤ ‖((x - 2 * m : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |x - 2 * m| + |y| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
    have hle2 : δ₀ ≤ (2 * m + r - E₀) / 4 := min_le_right _ _
    linarith
  have hF_int_up : IntegrableOn (fun p : ℝ × ℝ => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc 0 δ₀) := by
    refine sec6_local_cauchy_box_L1 E₀ δ₀ (2 * m) B hδ₀_pos (ball ((2 * m : ℝ) : ℂ) r) hbox_in_ball
      h hh.continuousOn μ ρ hρ f (fun p hp => ?_)
    refine hf_eq _ ⟨hbox_in_ball p.1 hp.1 p.2 ⟨by linarith [hp.2.1], hp.2.2⟩, fun hbad => ?_⟩
    change (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im = 0 ∧ 2 * m ≤ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).re) at hbad
    have him : (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)).im = p.2 := by simp
    rw [him] at hbad; linarith [hp.2.1, hbad.1]
  exact sec6_dbar_box_continuation m r a b E₀ δ₀ hr hδ₀_pos hbox_sub_ab hbox_in_ball
    f hf_diff hF_int_up hbd_zero

end IsingNontrivialScattering.Proofs
