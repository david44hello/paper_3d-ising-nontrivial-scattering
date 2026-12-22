-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.Complex.Basic
import IsingNontrivialScattering.Proofs.Sec6Continuation
import IsingNontrivialScattering.Proofs.Sec6JointAnalytic
import IsingNontrivialScattering.Proofs.Sec6LocalSlitHolo
import IsingNontrivialScattering.Proofs.Sec6SlitAndSubthreshold
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.4: Measure-Valued Polydisk Slit-Disk Holomorphy (All Real Angles), Off-Cut Integrability & Upper-Branch Local Cauchy Splitting -/

/-! ### Helper lemmas: `L¹` families, multi-index bounds and the near-cut splitting -/

/-- Total degree of a multi-index in `ℕ⁴`. -/
private abbrev deg4 (α : ℕ × ℕ × ℕ × ℕ) : ℕ := α.1 + α.2.1 + α.2.2.1 + α.2.2.2

/-- The monomial `k₁^α₁ k₂^α₂ k'₁^α₃ k'₂^α₄`. -/
private abbrev mono4 (α : ℕ × ℕ × ℕ × ℕ) (k k' : CVec2) : ℂ :=
  k.1 ^ α.1 * k.2 ^ α.2.1 * k'.1 ^ α.2.2.1 * k'.2 ^ α.2.2.2

/-- Each component of a complex pair is bounded by its Euclidean norm. -/
private lemma norm_components_le (k : CVec2) : ‖k.1‖ ≤ cnorm2 k ∧ ‖k.2‖ ≤ cnorm2 k := by
  unfold cnorm2
  constructor <;> refine Real.le_sqrt_of_sq_le ?_ <;> rw [Complex.sq_norm]
  · linarith [Complex.normSq_nonneg k.2]
  · linarith [Complex.normSq_nonneg k.1]

private lemma norm_mono4_le {r₁ : ℝ} {k k' : CVec2} (hk : cnorm2 k ≤ r₁) (hk' : cnorm2 k' ≤ r₁)
    (α : ℕ × ℕ × ℕ × ℕ) : ‖mono4 α k k'‖ ≤ r₁ ^ deg4 α := by
  have hr₁ : 0 ≤ r₁ := (Real.sqrt_nonneg _).trans hk
  have hpow : ∀ (w : ℂ) (n : ℕ), ‖w‖ ≤ r₁ → ‖w‖ ^ n ≤ r₁ ^ n :=
    fun w n hw => pow_le_pow_left₀ (norm_nonneg w) hw n
  have hk₁ := hpow k.1 α.1 ((norm_components_le k).1.trans hk)
  have hk₂ := hpow k.2 α.2.1 ((norm_components_le k).2.trans hk)
  have hk₃ := hpow k'.1 α.2.2.1 ((norm_components_le k').1.trans hk')
  have hk₄ := hpow k'.2 α.2.2.2 ((norm_components_le k').2.trans hk')
  simp only [mono4, deg4, norm_mul, norm_pow, pow_add]
  gcongr

/-- The geometric series `∑ x ^ |α|` over multi-indices `α ∈ ℕ⁴` converges for `0 ≤ x < 1`. -/
private lemma summable_pow_deg4 {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    Summable (fun α : ℕ × ℕ × ℕ × ℕ => x ^ deg4 α) := by
  have hg : Summable (fun n : ℕ => x ^ n) := summable_geometric_of_lt_one hx₀ hx₁
  have hg₀ : 0 ≤ fun n : ℕ => x ^ n := fun n => pow_nonneg hx₀ n
  have h₂ : Summable (fun p : ℕ × ℕ => x ^ p.1 * x ^ p.2) := hg.mul_of_nonneg hg hg₀ hg₀
  have h₂₀ : 0 ≤ fun p : ℕ × ℕ => x ^ p.1 * x ^ p.2 := fun p => mul_nonneg (hg₀ _) (hg₀ _)
  have h₃ : Summable (fun p : ℕ × ℕ × ℕ => x ^ p.1 * (x ^ p.2.1 * x ^ p.2.2)) :=
    hg.mul_of_nonneg h₂ hg₀ h₂₀
  have h₃₀ : 0 ≤ fun p : ℕ × ℕ × ℕ => x ^ p.1 * (x ^ p.2.1 * x ^ p.2.2) :=
    fun p => mul_nonneg (hg₀ _) (h₂₀ p.2)
  refine (hg.mul_of_nonneg h₃ hg₀ h₃₀).congr fun α => ?_
  simp only [deg4, pow_add, mul_assoc]

/-- A summable `L¹` majorant with geometric decay in the multi-index degree. -/
private lemma summable_geometric_bound {r₀ r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁_lt : r₁ < r₀) (K : ℝ) :
    Summable (fun α : ℕ × ℕ × ℕ × ℕ => K * (r₁ / r₀) ^ deg4 α) :=
  (summable_pow_deg4 (div_nonneg hr₁.le (hr₁.trans hr₁_lt).le)
    ((div_lt_one (hr₁.trans hr₁_lt)).mpr hr₁_lt)).mul_left K

/-- Rewriting `r₁ ^ |α| * (K * r₀ ^ (-|α|))` as a geometric term. -/
private lemma pow_mul_rpow_neg {r₀ : ℝ} (hr₀ : 0 < r₀) (r₁ K : ℝ) (n : ℕ) :
    r₁ ^ n * (K * r₀ ^ (-(n : ℝ))) = K * (r₁ / r₀) ^ n := by
  rw [Real.rpow_neg hr₀.le, Real.rpow_natCast, div_pow]; ring

section L1Families

variable {X : Type*} [MeasurableSpace X]

/-- A bounded weight times a monomial of bounded momenta times an `L¹` coefficient is `L¹`, with
the geometric total-variation bound. -/
private lemma weighted_term_bounds (μ : Measure X) {r₀ r₁ Cg Mc : ℝ} (hr₀ : 0 < r₀)
    (hr₁ : 0 < r₁) (hMc : 0 ≤ Mc) (c : X → ℂ) (hc : Measurable c) (hc_bd : ∀ x, ‖c x‖ ≤ Mc)
    (κ₁ κ₂ : X → CVec2) (hκ₁ : Measurable κ₁) (hκ₂ : Measurable κ₂)
    (hκ₁_bd : ∀ᵐ x ∂μ, cnorm2 (κ₁ x) ≤ r₁) (hκ₂_bd : ∀ᵐ x ∂μ, cnorm2 (κ₂ x) ≤ r₁)
    (α : ℕ × ℕ × ℕ × ℕ) (g : X → ℂ) (hg : Integrable g μ)
    (hg_bd : ∫ x, ‖g x‖ ∂μ ≤ Cg * r₀ ^ (-(deg4 α : ℝ))) :
    Integrable (fun x => c x * mono4 α (κ₁ x) (κ₂ x) * g x) μ ∧
      ∫ x, ‖c x * mono4 α (κ₁ x) (κ₂ x) * g x‖ ∂μ ≤ Mc * Cg * (r₁ / r₀) ^ deg4 α := by
  have hbd : ∀ᵐ x ∂μ, ‖c x * mono4 α (κ₁ x) (κ₂ x) * g x‖ ≤ Mc * r₁ ^ deg4 α * ‖g x‖ := by
    filter_upwards [hκ₁_bd, hκ₂_bd] with x h₁ h₂
    rw [norm_mul, norm_mul]
    gcongr
    · exact hc_bd x
    · exact norm_mono4_le h₁ h₂ α
  have hmeas : Measurable (fun x => c x * mono4 α (κ₁ x) (κ₂ x)) := by
    simp only [mono4]; fun_prop
  have hint : Integrable (fun x => c x * mono4 α (κ₁ x) (κ₂ x) * g x) μ :=
    (hg.norm.const_mul (Mc * r₁ ^ deg4 α)).mono' (hmeas.aestronglyMeasurable.mul hg.1) hbd
  refine ⟨hint, ?_⟩
  calc ∫ x, ‖c x * mono4 α (κ₁ x) (κ₂ x) * g x‖ ∂μ
      ≤ ∫ x, Mc * r₁ ^ deg4 α * ‖g x‖ ∂μ :=
        integral_mono_ae hint.norm (hg.norm.const_mul _) hbd
    _ = Mc * r₁ ^ deg4 α * ∫ x, ‖g x‖ ∂μ := integral_const_mul _ _
    _ ≤ Mc * r₁ ^ deg4 α * (Cg * r₀ ^ (-(deg4 α : ℝ))) := by gcongr
    _ = Mc * Cg * (r₁ / r₀) ^ deg4 α := by
        rw [mul_assoc, pow_mul_rpow_neg hr₀, mul_assoc]

/-- Cauchy's formula bounds the derivative at every point of the half-radius disk by the mean of
the boundary values. -/
private lemma norm_deriv_le_circle_mean {U : Set ℂ} (hU : IsOpen U) {z₀ w : ℂ} {ε : ℝ}
    (hε : 0 < ε) (hsub : Metric.closedBall z₀ ε ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hw : w ∈ Metric.ball z₀ (ε / 2)) :
    ‖deriv f w‖ ≤ (2 * Real.pi)⁻¹ * (ε * ((ε / 2) ^ 2)⁻¹) *
      ∫ θ in Set.Ioc 0 (2 * Real.pi), ‖f (circleMap z₀ ε θ)‖ := by
  have hw' : w ∈ Metric.ball z₀ ε := Metric.ball_subset_ball (by linarith) hw
  have hcircle : ∀ θ, circleMap z₀ ε θ ∈ U := fun θ =>
    hsub (Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hε.le θ))
  have hcont : Continuous (fun θ => f (circleMap z₀ ε θ)) :=
    hf.continuousOn.comp_continuous (continuous_circleMap z₀ ε) hcircle
  have hsep : ∀ θ, ε / 2 ≤ ‖circleMap z₀ ε θ - w‖ := by
    intro θ
    have h₁ : ‖circleMap z₀ ε θ - z₀‖ = ε := by
      have := mem_sphere_iff_norm.mp (circleMap_mem_sphere z₀ hε.le θ); exact this
    have h₂ : ‖w - z₀‖ < ε / 2 := mem_ball_iff_norm.mp hw
    linarith [norm_sub_le_norm_sub_add_norm_sub (circleMap z₀ ε θ) w z₀]
  rw [← Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable hU hsub hf hw',
    norm_smul, circleIntegral, intervalIntegral.integral_of_le (by positivity)]
  have hpre : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    simp [abs_of_pos Real.pi_pos]
  rw [hpre, mul_assoc, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun θ => ?_)
  · exact ((continuous_const.mul hcont.norm).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · rw [norm_smul, norm_smul, deriv_circleMap, norm_mul, Complex.norm_I, mul_one,
      norm_circleMap_zero, abs_of_pos hε, norm_inv, norm_pow, ← mul_assoc]
    have := pow_le_pow_left₀ (by positivity) (hsep θ) 2
    gcongr

/-- An `L¹`-bounded family of holomorphic functions has a holomorphic integral. Only a uniform
bound on `∫ ‖f z x‖ dμ` is needed; no pointwise bound uniform in `x` is assumed. -/
private lemma differentiableOn_integral_of_L1_bound (μ : Measure X) [SFinite μ] {U : Set ℂ}
    (hU : IsOpen U) {A : ℝ} (f : ℂ → X → ℂ) (hf_meas : Measurable (fun p : ℂ × X => f p.1 p.2))
    (hf_holo : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => f z x) U)
    (hf_int : ∀ z ∈ U, Integrable (f z) μ) (hf_bd : ∀ z ∈ U, ∫ x, ‖f z x‖ ∂μ ≤ A) :
    DifferentiableOn ℂ (fun z => ∫ x, f z x ∂μ) U := by
  intro z₀ hz₀
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz₀)
  have hhalf : Metric.ball z₀ (ε / 2) ⊆ U :=
    (Metric.ball_subset_ball (by linarith)).trans (Metric.ball_subset_closedBall.trans hsub)
  have hcircle : ∀ θ, circleMap z₀ ε θ ∈ U := fun θ =>
    hsub (Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hε.le θ))
  let arc : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hcm : Measurable (circleMap z₀ ε) := (continuous_circleMap z₀ ε).measurable
  have hjoint_meas : Measurable (fun t : ℝ × X => f (circleMap z₀ ε t.1) t.2) :=
    hf_meas.comp ((hcm.comp measurable_fst).prodMk measurable_snd)
  have hjoint : Integrable (fun t : ℝ × X => f (circleMap z₀ ε t.1) t.2) (arc.prod μ) := by
    refine (integrable_prod_iff hjoint_meas.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun θ => hf_int _ (hcircle θ), ?_⟩
    refine (integrable_const A).mono'
      hjoint_meas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (Eventually.of_forall fun θ => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hf_bd _ (hcircle θ)
  have hbound_int : Integrable (fun x => (2 * Real.pi)⁻¹ * (ε * ((ε / 2) ^ 2)⁻¹) *
      ∫ θ, ‖f (circleMap z₀ ε θ) x‖ ∂arc) μ := hjoint.norm.integral_prod_right.const_mul _
  have hderiv_meas : AEStronglyMeasurable (fun x => deriv (fun z => f z x) z₀) μ := by
    have hdcm : Measurable (deriv (circleMap z₀ ε)) := by
      rw [funext (deriv_circleMap z₀ ε)]
      exact ((continuous_circleMap 0 ε).mul continuous_const).measurable
    have hker : Measurable (fun t : X × ℝ => deriv (circleMap z₀ ε) t.2 •
        (((circleMap z₀ ε t.2 - z₀) ^ 2)⁻¹ • f (circleMap z₀ ε t.2) t.1)) :=
      (hdcm.comp measurable_snd).smul
        ((((hcm.comp measurable_snd).sub measurable_const).pow_const 2).inv.smul
          (hf_meas.comp ((hcm.comp measurable_snd).prodMk measurable_fst)))
    have hint := (hker.stronglyMeasurable.integral_prod_right' (ν := arc)).const_smul
      ((2 * Real.pi * Complex.I : ℂ)⁻¹)
    refine hint.aestronglyMeasurable.congr ?_
    filter_upwards [hf_holo] with x hx
    rw [← Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable hU hsub hx
      (Metric.mem_ball_self hε), circleIntegral, intervalIntegral.integral_of_le (by positivity)]
    rfl
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := f)
    (F' := fun z x => deriv (fun w => f w x) z)
    (Metric.ball_mem_nhds z₀ (half_pos hε))
    (by filter_upwards [hU.mem_nhds hz₀] with z hz using (hf_int z hz).1)
    (hf_int z₀ hz₀) hderiv_meas
    (by
      filter_upwards [hf_holo] with x hx w hw
      exact norm_deriv_le_circle_mean hU hε hsub hx hw)
    hbound_int
    (by
      filter_upwards [hf_holo] with x hx w hw
      exact (hx.differentiableAt (hU.mem_nhds (hhalf hw))).hasDerivAt)
  exact hmain.2.differentiableAt.differentiableWithinAt

/-- Holomorphy and summability of a weighted polydisk series whose coefficients are controlled
only in total variation. -/
private lemma polydisk_integral_series (μ : Measure X) [SFinite μ] {U : Set ℂ} (hU : IsOpen U)
    {r₀ r₁ Cg Mc : ℝ} (hr₁ : 0 < r₁) (hr₁_lt : r₁ < r₀) (hMc : 0 ≤ Mc)
    (c : X → ℂ) (hc : Measurable c) (hc_bd : ∀ x, ‖c x‖ ≤ Mc) (κ₁ κ₂ : ℂ → X → CVec2)
    (hκ₁ : Measurable (fun p : ℂ × X => κ₁ p.1 p.2))
    (hκ₂ : Measurable (fun p : ℂ × X => κ₂ p.1 p.2))
    (hκ₁_holo : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => (κ₁ z x).1) U ∧
      DifferentiableOn ℂ (fun z => (κ₁ z x).2) U)
    (hκ₂_holo : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => (κ₂ z x).1) U ∧
      DifferentiableOn ℂ (fun z => (κ₂ z x).2) U)
    (hκ₁_bd : ∀ᵐ x ∂μ, ∀ z ∈ U, cnorm2 (κ₁ z x) ≤ r₁)
    (hκ₂_bd : ∀ᵐ x ∂μ, ∀ z ∈ U, cnorm2 (κ₂ z x) ≤ r₁)
    (g : (ℕ × ℕ × ℕ × ℕ) → ℂ → X → ℂ) (hg_meas : ∀ α, Measurable (fun p : ℂ × X => g α p.1 p.2))
    (hg_holo : ∀ α, ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => g α z x) U)
    (hg_bd : ∀ α, ∀ z ∈ U, Integrable (g α z) μ ∧
      ∫ x, ‖g α z x‖ ∂μ ≤ Cg * r₀ ^ (-(deg4 α : ℝ))) :
    DifferentiableOn ℂ
      (fun z => ∑' α, ∫ x, c x * mono4 α (κ₁ z x) (κ₂ z x) * g α z x ∂μ) U ∧
    ∀ z ∈ U, Summable (fun α => ∫ x, c x * mono4 α (κ₁ z x) (κ₂ z x) * g α z x ∂μ) := by
  have hr₀ : 0 < r₀ := hr₁.trans hr₁_lt
  have hterm : ∀ α, ∀ z ∈ U, Integrable (fun x => c x * mono4 α (κ₁ z x) (κ₂ z x) * g α z x) μ ∧
      ∫ x, ‖c x * mono4 α (κ₁ z x) (κ₂ z x) * g α z x‖ ∂μ ≤ Mc * Cg * (r₁ / r₀) ^ deg4 α := by
    intro α z hz
    exact weighted_term_bounds μ hr₀ hr₁ hMc c hc hc_bd (κ₁ z) (κ₂ z)
      (hκ₁.comp (measurable_const.prodMk measurable_id))
      (hκ₂.comp (measurable_const.prodMk measurable_id))
      (hκ₁_bd.mono fun x hx => hx z hz) (hκ₂_bd.mono fun x hx => hx z hz) α (g α z)
      (hg_bd α z hz).1 (hg_bd α z hz).2
  have hnorm : ∀ α, ∀ z ∈ U, ‖∫ x, c x * mono4 α (κ₁ z x) (κ₂ z x) * g α z x ∂μ‖ ≤
      Mc * Cg * (r₁ / r₀) ^ deg4 α := fun α z hz =>
    (norm_integral_le_integral_norm _).trans (hterm α z hz).2
  have hsum := summable_geometric_bound hr₁ hr₁_lt (Mc * Cg)
  refine ⟨Complex.differentiableOn_tsum_of_summable_norm hsum (fun α => ?_) hU hnorm,
    fun z hz => hsum.of_norm_bounded fun α => hnorm α z hz⟩
  refine differentiableOn_integral_of_L1_bound μ hU (A := Mc * Cg * (r₁ / r₀) ^ deg4 α)
    (fun z x => c x * mono4 α (κ₁ z x) (κ₂ z x) * g α z x) ?_ ?_
    (fun z hz => (hterm α z hz).1) (fun z hz => (hterm α z hz).2)
  · have hg' := hg_meas α
    have hc' : Measurable (fun p : ℂ × X => c p.2) := hc.comp measurable_snd
    simp only [mono4]
    fun_prop
  · filter_upwards [hκ₁_holo, hκ₂_holo, hg_holo α] with x h₁ h₂ hg'
    exact ((differentiableOn_const _).mul
      ((((h₁.1.pow _).mul (h₁.2.pow _)).mul (h₂.1.pow _)).mul (h₂.2.pow _))).mul hg'

/-- An a.e. pointwise summable series of a.e. strongly measurable functions has an a.e. strongly
measurable sum. -/
private lemma aestronglyMeasurable_tsum_of_ae_summable {ι E : Type*} [Countable ι]
    [NormedAddCommGroup E] {μ : Measure X} {F : ι → X → E}
    (hF : ∀ i, AEStronglyMeasurable (F i) μ) (hsum : ∀ᵐ x ∂μ, Summable (fun i => F i x)) :
    AEStronglyMeasurable (fun x => ∑' i, F i x) μ := by
  classical
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
    (f := fun s x => ∑ i ∈ s, F i x) (fun s => Finset.aestronglyMeasurable_fun_sum s fun i _ => hF i) ?_
  filter_upwards [hsum] with x hx using hx.hasSum

/-- A series with summable `L¹` norms is a.e. absolutely summable with integrable absolute sum. -/
private lemma ae_summable_norm_of_summable_integral_norm {ι : Type*} [Countable ι]
    {μ : Measure X} {F : ι → X → ℝ} (hF_nonneg : ∀ i x, 0 ≤ F i x) (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i => ∫ x, F i x ∂μ) :
    (∀ᵐ x ∂μ, Summable fun i => F i x) ∧ Integrable (fun x => ∑' i, F i x) μ := by
  have hnorm : ∀ i x, ‖F i x‖ = F i x := fun i x => Real.norm_of_nonneg (hF_nonneg i x)
  have hlin : ∫⁻ x, ∑' i, ‖F i x‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun i => (hF_int i).1.enorm]
    simp_rw [← fun i => ofReal_integral_norm_eq_lintegral_enorm (hF_int i), hnorm]
    exact hF_sum.tsum_ofReal_ne_top
  have hsum : ∀ᵐ x ∂μ, Summable fun i => F i x := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun i => (hF_int i).1.enorm) hlin]
      with x hx
    have hx' := NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hx.ne)
    simpa only [coe_nnnorm, hnorm] using hx'
  refine ⟨hsum, aestronglyMeasurable_tsum_of_ae_summable (fun i => (hF_int i).1) hsum, ?_⟩
  exact (lintegral_mono fun x => enorm_tsum_le_tsum_enorm).trans_lt hlin.lt_top

end L1Families

/-- Schwarz bound for the divided difference of a bounded holomorphic function. -/
private lemma norm_dslope_le_of_norm_le {f : ℂ → ℂ} {V : Set ℂ} {K δ : ℝ} (hδ : 0 < δ) {a z : ℂ}
    (hball : Metric.ball a δ ⊆ V) (hz : z ∈ V) (hf : DifferentiableOn ℂ f V)
    (hbd : ∀ w ∈ V, ‖f w‖ ≤ K) : ‖dslope f a z‖ ≤ 2 * K / δ := by
  have ha : a ∈ V := hball (Metric.mem_ball_self hδ)
  have hdiff : ∀ w ∈ V, ‖f w - f a‖ ≤ 2 * K := fun w hw =>
    (norm_sub_le _ _).trans (by linarith [hbd w hw, hbd a ha])
  by_cases hza : z ∈ Metric.ball a δ
  · refine Complex.norm_dslope_le_div_of_mapsTo_ball (hf.mono hball) (fun w hw => ?_) hza
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hdiff w (hball hw)
  · have hdist : δ ≤ ‖z - a‖ := by
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hza; exact hza
    have hne : z ≠ a := by
      rintro rfl
      rw [sub_self, norm_zero] at hdist
      linarith
    rw [dslope_of_ne _ hne, slope_def_field, norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans (hdiff z hz)) (hdiff z hz) hδ hdist

/-- The divided difference `q ↦ dslope (N · q) q.1 z` at fixed `z` is a.e. strongly measurable. -/
private lemma aestronglyMeasurable_dslope_near (ν : Measure (ℝ × Vec2)) (N : ℂ → (ℝ × Vec2) → ℂ)
    {V : Set ℂ} (hV : IsOpen V) (hN_holo : ∀ᵐ q ∂ν, DifferentiableOn ℂ (fun z => N z q) V)
    (hN_meas : ∀ z ∈ V, AEStronglyMeasurable (N z) ν)
    (hN_diag : AEStronglyMeasurable (fun q => N (q.1 : ℂ) q) ν)
    (hmem : ∀ᵐ q ∂ν, (q.1 : ℂ) ∈ V) {z : ℂ} (hz : z ∈ V) :
    AEStronglyMeasurable (fun q => dslope (fun w => N w q) (q.1 : ℂ) z) ν := by
  obtain ⟨d, hd, hd_sub⟩ := Metric.isOpen_iff.mp hV z hz
  let step : ℕ → ℝ := fun n => d / 2 * (1 / ((n : ℝ) + 1))
  let shift : ℕ → ℂ := fun n => z + (step n : ℂ)
  have hstep_pos : ∀ n, 0 < step n := fun n => by positivity
  have hstep_lt : ∀ n, step n < d := by
    intro n
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 : step n ≤ d / 2 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hshift_ne : ∀ n, shift n ≠ z := by
    intro n hn
    have hzero : (step n : ℂ) = 0 := by simpa [shift] using hn
    exact (hstep_pos n).ne' (Complex.ofReal_eq_zero.mp hzero)
  have hshift_mem : ∀ n, shift n ∈ V := by
    intro n
    refine hd_sub ?_
    rw [mem_ball_iff_norm]
    simpa [shift, Complex.norm_real, abs_of_pos (hstep_pos n)] using hstep_lt n
  have hshift : Tendsto shift atTop (𝓝 z) := by
    have h0 : Tendsto step atTop (𝓝 0) := by
      simpa [step] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (d / 2)
    have hlim := (Complex.continuous_ofReal.tendsto 0).comp h0
    simpa [shift, Function.comp_def] using hlim.const_add z
  have hquot : ∀ n, AEStronglyMeasurable
      (fun q : ℝ × Vec2 => (shift n - (q.1 : ℂ))⁻¹ * (N (shift n) q - N (q.1 : ℂ) q)) ν := by
    intro n
    have hinv : Measurable (fun q : ℝ × Vec2 => (shift n - (q.1 : ℂ))⁻¹) :=
      (measurable_const.sub (Complex.measurable_ofReal.comp measurable_fst)).inv
    exact hinv.aestronglyMeasurable.mul ((hN_meas (shift n) (hshift_mem n)).sub hN_diag)
  refine aestronglyMeasurable_of_tendsto_ae atTop hquot ?_
  filter_upwards [hmem, hN_holo] with q hq hholo
  have hcont : ContinuousOn (dslope (fun w => N w q) (q.1 : ℂ)) V :=
    (continuousOn_dslope (hV.mem_nhds hq)).2
      ⟨hholo.continuousOn, hholo.differentiableAt (hV.mem_nhds hq)⟩
  refine ((hcont.continuousAt (hV.mem_nhds hz)).tendsto.comp hshift).congr' ?_
  have hne : ∀ᶠ n in atTop, shift n ≠ (q.1 : ℂ) := by
    by_cases heq : z = (q.1 : ℂ)
    · exact Eventually.of_forall fun n => heq ▸ hshift_ne n
    · exact hshift.eventually_ne heq
  filter_upwards [hne] with n hn
  simp only [Function.comp_apply]
  rw [dslope_of_ne _ hn, slope_def_module, smul_eq_mul]

/-- The closed box of half-width `δ₀` lies in the disk of radius `2 δ₀`. -/
private lemma box_mem_ball {E₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀) {x y : ℝ}
    (hx : x ∈ Set.Icc (E₀ - δ₀) (E₀ + δ₀)) (hy : y ∈ Set.Icc (-δ₀) δ₀) :
    (x : ℂ) + (y : ℂ) * Complex.I ∈ Metric.ball (E₀ : ℂ) (2 * δ₀) := by
  have hsq : ‖(x : ℂ) + (y : ℂ) * Complex.I - (E₀ : ℂ)‖ ^ 2 = (x - E₀) ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hx' : (x - E₀) ^ 2 ≤ δ₀ ^ 2 := sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2])
  have hy' : y ^ 2 ≤ δ₀ ^ 2 := sq_le_sq' hy.1 hy.2
  rw [mem_ball_iff_norm]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [hsq]
  nlinarith [sq_pos_of_pos hδ₀]

/-- The imaginary part bounds the distance of a point to the real axis from below. -/
private lemma im_le_norm_sub (p : ℝ × ℝ) (x : ℝ) :
    p.2 ≤ ‖(x : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ := by
  have hle := Complex.abs_im_le_norm ((x : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
  have him : ((x : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)).im = -p.2 := by simp
  rw [him, abs_neg] at hle
  exact (le_abs_self _).trans hle

/-- Near-cut splitting: a Cauchy integral with numerator `N z q`, holomorphic in `z` on the disk
`ball E₀ (2 δ₀)` and dominated there by an integrable `G q`, equals on the upper half-box a function
continuous up to and across the cut plus a Cauchy integral with the frozen density `N q.1 q`. -/
private lemma near_cut_splitting {E₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀) (ν : Measure (ℝ × Vec2))
    (N : ℂ → (ℝ × Vec2) → ℂ) (G : ℝ × Vec2 → ℝ) (hG : Integrable G ν)
    (hN_holo : ∀ᵐ q ∂ν, DifferentiableOn ℂ (fun z => N z q) (Metric.ball (E₀ : ℂ) (2 * δ₀)))
    (hN_bd : ∀ᵐ q ∂ν, ∀ z ∈ Metric.ball (E₀ : ℂ) (2 * δ₀), ‖N z q‖ ≤ G q)
    (hN_meas : ∀ z ∈ Metric.ball (E₀ : ℂ) (2 * δ₀), AEStronglyMeasurable (N z) ν)
    (hN_diag : AEStronglyMeasurable (fun q => N (q.1 : ℂ) q)
      (ν.restrict {q | |q.1 - E₀| ≤ 7 / 4 * δ₀})) :
    ∃ h : ℂ → ℂ,
      ContinuousOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
        (Set.Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Set.Icc (-δ₀) δ₀) ∧
      Integrable ({q : ℝ × Vec2 | |q.1 - E₀| ≤ 7 / 4 * δ₀}.indicator fun q => N (q.1 : ℂ) q) ν ∧
      ∀ p ∈ Set.Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Set.Ioc 0 δ₀,
        ∫ q, N ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) q /
            ((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ∂ν =
          h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) +
          ∫ q, {q : ℝ × Vec2 | |q.1 - E₀| ≤ 7 / 4 * δ₀}.indicator (fun q => N (q.1 : ℂ) q) q /
            ((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ∂ν := by
  classical
  set near : Set (ℝ × Vec2) := {q | |q.1 - E₀| ≤ 7 / 4 * δ₀} with hnear_def
  let V : Set ℂ := Metric.ball (E₀ : ℂ) (2 * δ₀)
  let box : Set (ℝ × ℝ) := Set.Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Set.Icc (-δ₀) δ₀
  let zOf : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  let remNear : ℂ → ℝ × Vec2 → ℂ := fun z q => -dslope (fun w => N w q) (q.1 : ℂ) z
  let remFar : ℂ → ℝ × Vec2 → ℂ := fun z q => N z q / ((q.1 : ℂ) - z)
  let rem : ℂ → ℝ × Vec2 → ℂ := fun z => near.piecewise (remNear z) (remFar z)
  let ρ : ℝ × Vec2 → ℂ := near.indicator fun q => N (q.1 : ℂ) q
  have hV : IsOpen V := Metric.isOpen_ball
  have hnear_meas : MeasurableSet near :=
    measurableSet_le (by fun_prop : Measurable fun q : ℝ × Vec2 => |q.1 - E₀|) measurable_const
  have hnear_ball : ∀ q ∈ near, Metric.ball (q.1 : ℂ) (δ₀ / 4) ⊆ V := by
    intro q hq
    refine Metric.ball_subset_ball' ?_
    have hdist : dist (q.1 : ℂ) (E₀ : ℂ) ≤ 7 / 4 * δ₀ := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hq
    linarith
  have hnear_V : ∀ q ∈ near, (q.1 : ℂ) ∈ V := fun q hq =>
    hnear_ball q hq (Metric.mem_ball_self (by positivity))
  have hbox_V : ∀ p ∈ box, zOf p ∈ V := fun p hp => box_mem_ball hδ₀ hp.1 hp.2
  have hfar_dist : ∀ p ∈ box, ∀ q ∉ near, δ₀ / 4 ≤ ‖(q.1 : ℂ) - zOf p‖ := by
    intro p hp q hq
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have hre : ((q.1 : ℂ) - zOf p).re = q.1 - p.1 := by simp [zOf]
    have hq' : 7 / 4 * δ₀ < |q.1 - E₀| := not_le.mp hq
    have hp' : |p.1 - E₀| ≤ δ₀ := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have htri : |q.1 - E₀| ≤ |q.1 - p.1| + |p.1 - E₀| := abs_sub_le _ _ _
    rw [hre]
    linarith
  have hcauchy_meas : ∀ z : ℂ, Measurable (fun q : ℝ × Vec2 => ((q.1 : ℂ) - z)⁻¹) := fun z =>
    ((Complex.measurable_ofReal.comp measurable_fst).sub measurable_const).inv
  have hmem_near : ∀ᵐ q ∂(ν.restrict near), (q.1 : ℂ) ∈ V := by
    filter_upwards [ae_restrict_mem hnear_meas] with q hq using hnear_V q hq
  have hrem_meas : ∀ p ∈ box, AEStronglyMeasurable (rem (zOf p)) ν := by
    intro p hp
    refine AEStronglyMeasurable.piecewise hnear_meas.nullMeasurableSet ?_ ?_
    · exact (aestronglyMeasurable_dslope_near (ν.restrict near) N hV (ae_restrict_of_ae hN_holo)
        (fun z hz => (hN_meas z hz).restrict) hN_diag hmem_near (hbox_V p hp)).neg
    · simp only [remFar, div_eq_mul_inv]
      exact ((hN_meas _ (hbox_V p hp)).mul (hcauchy_meas (zOf p)).aestronglyMeasurable).restrict
  have hrem_bd : ∀ p ∈ box, ∀ᵐ q ∂ν, ‖rem (zOf p) q‖ ≤ 8 / δ₀ * G q := by
    intro p hp
    filter_upwards [hN_holo, hN_bd] with q hholo hbd
    have hG₀ : 0 ≤ G q := (norm_nonneg _).trans (hbd _ (hbox_V p hp))
    have hscale : 2 * G q / (δ₀ / 4) = 8 / δ₀ * G q := by field_simp; ring
    by_cases hq : q ∈ near
    · simp only [rem, Set.piecewise_eq_of_mem _ _ _ hq, remNear, norm_neg]
      rw [← hscale]
      exact norm_dslope_le_of_norm_le (by positivity) (hnear_ball q hq) (hbox_V p hp) hholo hbd
    · simp only [rem, Set.piecewise_eq_of_notMem _ _ _ hq, remFar, norm_div]
      rw [← hscale]
      refine div_le_div₀ (by positivity) ?_ (by positivity) (hfar_dist p hp q hq)
      linarith [hbd _ (hbox_V p hp)]
  have hbound_int : Integrable (fun q => 8 / δ₀ * G q) ν := hG.const_mul _
  have hzOf_cont : Continuous zOf := by fun_prop
  have hrem_cont : ∀ᵐ q ∂ν, ContinuousOn (fun p => rem (zOf p) q) box := by
    filter_upwards [hN_holo] with q hholo
    by_cases hq : q ∈ near
    · simp only [rem, Set.piecewise_eq_of_mem _ _ _ hq, remNear]
      have hslope : ContinuousOn (dslope (fun w => N w q) (q.1 : ℂ)) V :=
        (continuousOn_dslope (hV.mem_nhds (hnear_V q hq))).2
          ⟨hholo.continuousOn, hholo.differentiableAt (hV.mem_nhds (hnear_V q hq))⟩
      exact (hslope.comp hzOf_cont.continuousOn hbox_V).neg
    · simp only [rem, Set.piecewise_eq_of_notMem _ _ _ hq, remFar]
      refine (hholo.continuousOn.comp hzOf_cont.continuousOn hbox_V).div
        (continuousOn_const.sub hzOf_cont.continuousOn) fun p hp => ?_
      exact norm_pos_iff.mp ((by positivity : 0 < δ₀ / 4).trans_le (hfar_dist p hp q hq))
  have hρ_int : Integrable ρ ν := by
    refine hG.mono' ((aestronglyMeasurable_indicator_iff hnear_meas).2 hN_diag) ?_
    filter_upwards [hN_bd] with q hbd
    by_cases hq : q ∈ near
    · simp only [ρ, Set.indicator_of_mem hq]
      exact hbd _ (hnear_V q hq)
    · simp only [ρ, Set.indicator_of_notMem hq, norm_zero]
      exact (norm_nonneg _).trans (hbd _ (Metric.mem_ball_self (by positivity)))
  refine ⟨fun z => ∫ q, rem z q ∂ν, ?_, hρ_int, ?_⟩
  · exact continuousOn_of_dominated hrem_meas hrem_bd hbound_int hrem_cont
  intro p hp
  have hp_box : p ∈ box := ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩
  have him_dist : ∀ q : ℝ × Vec2, p.2 ≤ ‖(q.1 : ℂ) - zOf p‖ := fun q => im_le_norm_sub p q.1
  have hne : ∀ q : ℝ × Vec2, (q.1 : ℂ) - zOf p ≠ 0 := fun q =>
    norm_pos_iff.mp (hp.2.1.trans_le (him_dist q))
  have hrem_int : Integrable (rem (zOf p)) ν :=
    hbound_int.mono' (hrem_meas p hp_box) (hrem_bd p hp_box)
  have hcauchy_int : Integrable (fun q => ρ q / ((q.1 : ℂ) - zOf p)) ν := by
    refine (hρ_int.norm.div_const p.2).mono' ?_ (Eventually.of_forall fun q => ?_)
    · simp only [div_eq_mul_inv]
      exact hρ_int.aestronglyMeasurable.mul (hcauchy_meas (zOf p)).aestronglyMeasurable
    · rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hp.2.1 (him_dist q)
  change (∫ q, N (zOf p) q / ((q.1 : ℂ) - zOf p) ∂ν) =
    (∫ q, rem (zOf p) q ∂ν) + ∫ q, ρ q / ((q.1 : ℂ) - zOf p) ∂ν
  rw [← integral_add hrem_int hcauchy_int]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  by_cases hq : q ∈ near
  · have hzq : zOf p ≠ (q.1 : ℂ) := fun heq => hne q (by rw [heq, sub_self])
    have hqz := hne q
    simp only [rem, ρ, Set.piecewise_eq_of_mem _ _ _ hq, Set.indicator_of_mem hq, remNear]
    rw [dslope_of_ne _ hzq, slope_def_field, ← neg_sub (q.1 : ℂ) (zOf p), div_neg, neg_neg]
    field_simp
    ring
  · simp only [rem, ρ, Set.piecewise_eq_of_notMem _ _ _ hq, Set.indicator_of_notMem hq, remFar,
      zero_div, add_zero]

/-- The open disk `ball2 r` is measurable. -/
private lemma measurableSet_ball2 (r : ℝ) : MeasurableSet (ball2 r) := by
  have hcont : Continuous norm2 := by unfold norm2 normSq2 dot2; fun_prop
  exact (isOpen_lt hcont continuous_const).measurableSet

/-- Around each point of the slit disk there is a closed ball inside the slit disk on which the
distance to the excluded ray `[a, ∞)` is bounded below. -/
private lemma exists_closedBall_sep_ray {a r : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ slitDisk a r) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ Metric.closedBall z₀ ρ ⊆ slitDisk a r ∧
      ∀ z ∈ Metric.closedBall z₀ ρ, ∀ x : ℝ, a ≤ x → δ ≤ ‖(x : ℂ) - z‖ := by
  have hpoint : ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, a ≤ x → d ≤ ‖(x : ℂ) - z₀‖ := by
    by_cases him : z₀.im = 0
    · have hre : z₀.re < a := by
        by_contra hge
        exact hz₀.2 ⟨him, not_lt.mp hge⟩
      refine ⟨a - z₀.re, sub_pos.mpr hre, fun x hx => ?_⟩
      have h₁ : a - z₀.re ≤ ((x : ℂ) - z₀).re := by
        rw [Complex.sub_re, Complex.ofReal_re]; linarith
      exact h₁.trans (Complex.re_le_norm _)
    · refine ⟨|z₀.im|, abs_pos.mpr him, fun x _ => ?_⟩
      simpa [Complex.sub_im] using Complex.abs_im_le_norm ((x : ℂ) - z₀)
  obtain ⟨d, hd, hd_le⟩ := hpoint
  obtain ⟨ε, hε, hε_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp ((Proofs.isOpen_slitDisk a r).mem_nhds hz₀)
  refine ⟨min ε (d / 2), d / 2, lt_min hε (half_pos hd), half_pos hd,
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hε_sub, fun z hz x hx => ?_⟩
  have hz_le : ‖z - z₀‖ ≤ d / 2 := (mem_closedBall_iff_norm.mp hz).trans (min_le_right _ _)
  have htri : ‖(x : ℂ) - z₀‖ ≤ ‖(x : ℂ) - z‖ + ‖z - z₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith [hd_le x hx]

/-- Dividing an `L¹` density by a Cauchy denominator of modulus at least `δ` costs `δ⁻¹`. -/
private lemma cauchy_density_bounds {μ : Measure (ℝ × Vec2)} {f : ℝ × Vec2 → ℂ} {K δ : ℝ} {z : ℂ}
    (hf : Integrable f μ) (hK : ∫ q, ‖f q‖ ∂μ ≤ K) (hδ : 0 < δ)
    (hz : ∀ᵐ q ∂μ, δ ≤ ‖(q.1 : ℂ) - z‖) :
    Integrable (fun q => f q / ((q.1 : ℂ) - z)) μ ∧
      ∫ q, ‖f q / ((q.1 : ℂ) - z)‖ ∂μ ≤ δ⁻¹ * K := by
  have hbd : ∀ᵐ q ∂μ, ‖f q / ((q.1 : ℂ) - z)‖ ≤ δ⁻¹ * ‖f q‖ := by
    filter_upwards [hz] with q hq
    rw [norm_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hq) (norm_nonneg _)
  have hinv : Measurable (fun q : ℝ × Vec2 => ((q.1 : ℂ) - z)⁻¹) :=
    ((Complex.measurable_ofReal.comp measurable_fst).sub measurable_const).inv
  have hint : Integrable (fun q => f q / ((q.1 : ℂ) - z)) μ := by
    refine (hf.norm.const_mul δ⁻¹).mono' ?_ hbd
    simp only [div_eq_mul_inv]
    exact hf.1.mul hinv.aestronglyMeasurable
  refine ⟨hint, (integral_mono_ae hint.norm (hf.norm.const_mul _) hbd).trans ?_⟩
  rw [integral_const_mul]
  gcongr

/-- Section 6.4 + off-cut integrability for ALL real angle pairs `(θ₁, θ₂)` matching `lszDoubleATest`'s
`μ_R` / `μ_S` total-variation measures and upper-half-plane branch continuation `k_up`:
1. `DifferentiableOn ℂ (fun z => ATested χ z θ₁ θ₂) (slitDisk (2 * m) r_s)` for ALL real `(θ₁, θ₂)`;
2. For every `φ ∈ C^∞_c` and `ε > 0` keeping `tsupport φ + iε ⊆ slitDisk (2 * m) r_s`,
   `fun x => (φ x : ℂ) * ATested χ (x + iε) θ₁ θ₂` is `Continuous`, `HasCompactSupport`, and `Integrable`
   on `ℝ` for ALL real `(θ₁, θ₂)`;
3. On any closed box `[E₀ - δ₀, E₀ + δ₀] × [-δ₀, δ₀] ⊆ ball (2m) r_s` (`2m < E₀ - δ₀`, `E₀ + δ₀ < B`),
   given an upper-branch analytic continuation `k_up` holomorphic on `Metric.ball (E₀ : ℂ) (2 * δ₀)`
   with `cnorm2 (k_up z P θ) ≤ r₁` that agrees with `k_boot` on `z.im > 0`, there exist `h : ℂ → ℂ`
   continuous on the closed box and `ρ : ℝ × Vec2 → ℂ` `IntegrableOn` `[2m, B] × ℝ²` (w.r.t. `μ_S`)
   giving the exact local Cauchy splitting of `ATested χ (x + i y) θ₁ θ₂` on the upper half-box
   `[E₀ - δ₀, E₀ + δ₀] × (0, δ₀]`! -/
theorem sec6_measure_polydisk_slit_holo_and_local_cauchy
    (m B r_s rP₀ r₀ r₁ C : ℝ)
    (hm : 0 < m) (hB : 2 * m < B) (hrs : 0 < r_s) (hrP : 0 < rP₀)
    (hr₁ : 0 < r₁) (hr₁_lt : r₁ < r₀) (hC : 0 ≤ C)
    (μ_R : Measure Vec2) [IsFiniteMeasure μ_R]
    (μ_S : Measure (ℝ × Vec2)) [IsFiniteMeasure μ_S]
    (k_boot : ℂ → Vec2 → ℝ → CVec2)
    (hk_meas : ∀ θ : ℝ, Measurable (fun p : ℂ × Vec2 => k_boot p.1 p.2 θ))
    (hk_holo : ∀ P ∈ ball2 rP₀, ∀ θ : ℝ,
      DifferentiableOn ℂ (fun z => (k_boot z P θ).1) (slitDisk (2 * m) r_s) ∧
      DifferentiableOn ℂ (fun z => (k_boot z P θ).2) (slitDisk (2 * m) r_s))
    (hk_bd : ∀ z ∈ slitDisk (2 * m) r_s, ∀ P ∈ ball2 rP₀, ∀ θ : ℝ, cnorm2 (k_boot z P θ) ≤ r₁)
    (R : (ℕ × ℕ × ℕ × ℕ) → ℂ → Vec2 → ℂ)
    (ν : (ℕ × ℕ × ℕ × ℕ) → (ℝ × Vec2) → ℂ)
    (hR_holo : ∀ α, ∀ P ∈ ball2 rP₀, DifferentiableOn ℂ (fun z => R α z P) (Metric.ball ((2 * m : ℝ) : ℂ) r_s))
    (hR_meas : ∀ α, Measurable (fun p : ℂ × Vec2 => R α p.1 p.2))
    (hR_bd : ∀ α, ∀ z ∈ Metric.ball ((2 * m : ℝ) : ℂ) r_s,
      IntegrableOn (fun P => R α z P) (ball2 rP₀) μ_R ∧
      ∫ P in ball2 rP₀, ‖R α z P‖ ∂μ_R ≤ C * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ)))
    (hν_meas : ∀ α, Measurable (ν α))
    (hν_bd : ∀ α,
      IntegrableOn (ν α) (Set.Icc (2 * m) B ×ˢ ball2 rP₀) μ_S ∧
      ∫ q in Set.Icc (2 * m) B ×ˢ ball2 rP₀, ‖ν α q‖ ∂μ_S ≤
        C * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) :
    let M : (ℕ × ℕ × ℕ × ℕ) → ℝ → ℝ → ℂ → Vec2 → ℂ := fun α θ₁ θ₂ z P =>
      (k_boot z P θ₁).1 ^ α.1 * (k_boot z P θ₁).2 ^ α.2.1 *
      (k_boot z P θ₂).1 ^ α.2.2.1 * (k_boot z P θ₂).2 ^ α.2.2.2
    let ATested : (Vec2 → ℝ) → ℂ → ℝ → ℝ → ℂ := fun χ z θ₁ θ₂ =>
      ∑' α : ℕ × ℕ × ℕ × ℕ,
        ((∫ P : Vec2, (χ P : ℂ) * M α θ₁ θ₂ z P * R α z P ∂μ_R) +
         ∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2),
           (χ q.2 : ℂ) * M α θ₁ θ₂ z q.2 * ν α q / ((q.1 : ℂ) - z) ∂μ_S)
    (∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
      ∀ θ₁ θ₂ : ℝ, DifferentiableOn ℂ (fun z => ATested χ z θ₁ θ₂) (slitDisk (2 * m) r_s)) ∧
    (∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ θ₁ θ₂ : ℝ, ∀ ε : ℝ, 0 < ε →
        (∀ x ∈ tsupport φ, ((x : ℂ) + (ε : ℂ) * Complex.I) ∈ slitDisk (2 * m) r_s) →
        Continuous (fun x : ℝ => (φ x : ℂ) * ATested χ ((x : ℂ) + (ε : ℂ) * Complex.I) θ₁ θ₂) ∧
        HasCompactSupport (fun x : ℝ => (φ x : ℂ) * ATested χ ((x : ℂ) + (ε : ℂ) * Complex.I) θ₁ θ₂) ∧
        Integrable (fun x : ℝ => (φ x : ℂ) * ATested χ ((x : ℂ) + (ε : ℂ) * Complex.I) θ₁ θ₂) volume) ∧
    (∀ (E₀ δ₀ : ℝ), 0 < δ₀ → 2 * m < E₀ - δ₀ → E₀ + δ₀ < B →
      (∀ x ∈ Set.Icc (E₀ - δ₀) (E₀ + δ₀), ∀ y ∈ Set.Icc (-δ₀) δ₀,
        ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Metric.ball ((2 * m : ℝ) : ℂ) r_s) →
      ∀ k_up : ℂ → Vec2 → ℝ → CVec2,
        (∀ θ : ℝ, Measurable (fun p : ℂ × Vec2 => k_up p.1 p.2 θ)) →
        (∀ P ∈ ball2 rP₀, ∀ θ : ℝ,
          DifferentiableOn ℂ (fun z => (k_up z P θ).1) (Metric.ball (E₀ : ℂ) (2 * δ₀)) ∧
          DifferentiableOn ℂ (fun z => (k_up z P θ).2) (Metric.ball (E₀ : ℂ) (2 * δ₀)) ∧
          ∀ z ∈ Metric.ball (E₀ : ℂ) (2 * δ₀), cnorm2 (k_up z P θ) ≤ r₁) →
        (∀ P ∈ ball2 rP₀, ∀ θ : ℝ, ∀ z ∈ slitDisk (2 * m) r_s,
          z ∈ Metric.ball (E₀ : ℂ) (2 * δ₀) → 0 < z.im → k_boot z P θ = k_up z P θ) →
        ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
        ∀ θ₁ θ₂ : ℝ,
          ∃ (h : ℂ → ℂ) (ρ : ℝ × Vec2 → ℂ),
            ContinuousOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
              (Set.Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Set.Icc (-δ₀) δ₀) ∧
            IntegrableOn ρ (Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2)) μ_S ∧
            ∀ p ∈ Set.Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Set.Ioc 0 δ₀,
              ATested χ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) θ₁ θ₂ =
                h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) +
                ∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2),
                  ρ q / ((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ∂μ_S) := by
  -- These sign and position conditions are part of the setting but are not used by the argument.
  have _ := And.intro hm (And.intro hB (And.intro hrs (And.intro hrP hC)))
  intro M ATested
  have hr₀ : 0 < r₀ := hr₁.trans hr₁_lt
  let S : Set (ℝ × Vec2) := Set.Icc (2 * m) B ×ˢ ball2 rP₀
  have hD : MeasurableSet (ball2 rP₀) := measurableSet_ball2 rP₀
  have hS : MeasurableSet S := measurableSet_Icc.prod hD
  have hSuniv : MeasurableSet (Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have hS_sub : S ⊆ Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2) :=
    Set.prod_mono_right (Set.subset_univ _)
  have hS_diff : ∀ q ∈ (Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2)) \ S, q.2 ∉ ball2 rP₀ :=
    fun q hq hmem => hq.2 ⟨hq.1.1, hmem⟩
  -- The test function is bounded, measurable and vanishes off the momentum disk.
  have hχ_zero : ∀ χ : Vec2 → ℝ, tsupport χ ⊆ ball2 rP₀ → ∀ P ∉ ball2 rP₀, χ P = 0 :=
    fun χ hχs P hP => image_eq_zero_of_notMem_tsupport fun hmem => hP (hχs hmem)
  have hχ_bdd : ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∃ Mχ : ℝ, 0 ≤ Mχ ∧ ∀ P, ‖(χ P : ℂ)‖ ≤ Mχ := by
    intro χ hχ hχc
    obtain ⟨Mχ, hMχ⟩ := hχc.exists_bound_of_continuous hχ.continuous
    exact ⟨Mχ, (norm_nonneg _).trans (hMχ (0, 0)), fun P => by
      rw [Complex.norm_real]; exact hMχ P⟩
  have hχ_meas : ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → Measurable (fun P : Vec2 => (χ P : ℂ)) :=
    fun χ hχ => Complex.measurable_ofReal.comp hχ.continuous.measurable
  -- Splitting the tested amplitude into its regular and Cauchy series over the momentum disk.
  have hsplit : ∀ χ : Vec2 → ℝ, tsupport χ ⊆ ball2 rP₀ → ∀ (θ₁ θ₂ : ℝ) (z : ℂ)
      (κ : ℂ → Vec2 → ℝ → CVec2), (∀ P ∈ ball2 rP₀, ∀ θ, k_boot z P θ = κ z P θ) →
      Summable (fun α => ∫ P in ball2 rP₀,
        (χ P : ℂ) * mono4 α (κ z P θ₁) (κ z P θ₂) * R α z P ∂μ_R) →
      Summable (fun α => ∫ q in S,
        (χ q.2 : ℂ) * mono4 α (κ z q.2 θ₁) (κ z q.2 θ₂) * (ν α q / ((q.1 : ℂ) - z)) ∂μ_S) →
      ATested χ z θ₁ θ₂ =
        (∑' α, ∫ P in ball2 rP₀, (χ P : ℂ) * mono4 α (κ z P θ₁) (κ z P θ₂) * R α z P ∂μ_R) +
        ∑' α, ∫ q in S,
          (χ q.2 : ℂ) * mono4 α (κ z q.2 θ₁) (κ z q.2 θ₂) * (ν α q / ((q.1 : ℂ) - z)) ∂μ_S := by
    intro χ hχs θ₁ θ₂ z κ hκ hsum₁ hsum₂
    have h0 := hχ_zero χ hχs
    rw [← hsum₁.tsum_add hsum₂]
    refine tsum_congr fun α => ?_
    congr 1
    · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball2 rP₀)
        (fun P hP => by simp [h0 P hP])]
      refine setIntegral_congr_fun hD fun P hP => ?_
      simp only [M, hκ P hP]
    · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSuniv hS_sub
        (fun q hq => by simp [h0 q.2 (hS_diff q hq)])]
      refine setIntegral_congr_fun hS fun q hq => ?_
      simp only [M, hκ q.2 hq.2, mul_div_assoc]
  -- Cauchy densities over the cut, away from the evaluation point.
  have hcauchy : ∀ α, ∀ (z : ℂ) (δ : ℝ), 0 < δ → (∀ q ∈ S, δ ≤ ‖(q.1 : ℂ) - z‖) →
      Integrable (fun q => ν α q / ((q.1 : ℂ) - z)) (μ_S.restrict S) ∧
      ∫ q, ‖ν α q / ((q.1 : ℂ) - z)‖ ∂(μ_S.restrict S) ≤
        δ⁻¹ * C * r₀ ^ (-(deg4 α : ℝ)) := by
    intro α z δ hδ hz
    rw [mul_assoc]
    exact cauchy_density_bounds (hν_bd α).1 (hν_bd α).2 hδ ((ae_restrict_mem hS).mono hz)
  have hpart1 : ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
      ∀ θ₁ θ₂ : ℝ, DifferentiableOn ℂ (fun z => ATested χ z θ₁ θ₂) (slitDisk (2 * m) r_s) := by
    intro χ hχ hχc hχs θ₁ θ₂ z₀ hz₀
    obtain ⟨Mχ, hMχ₀, hMχ⟩ := hχ_bdd χ hχ hχc
    obtain ⟨ρ, δ, hρ, hδ, hsub, hsep⟩ := exists_closedBall_sep_ray hz₀
    have hball : Metric.ball z₀ ρ ⊆ slitDisk (2 * m) r_s := Metric.ball_subset_closedBall.trans hsub
    have hdist : ∀ z ∈ Metric.ball z₀ ρ, ∀ q ∈ S, δ ≤ ‖(q.1 : ℂ) - z‖ := fun z hz q hq =>
      hsep z (Metric.ball_subset_closedBall hz) q.1 hq.1.1
    have hP_ae : ∀ᵐ P ∂(μ_R.restrict (ball2 rP₀)), P ∈ ball2 rP₀ := ae_restrict_mem hD
    have hq_ae : ∀ᵐ q ∂(μ_S.restrict S), q ∈ S := ae_restrict_mem hS
    have hsnd : Measurable (fun p : ℂ × (ℝ × Vec2) => (p.1, p.2.2)) := by fun_prop
    obtain ⟨hR_diff, hR_sum⟩ := polydisk_integral_series (μ_R.restrict (ball2 rP₀))
      Metric.isOpen_ball hr₁ hr₁_lt hMχ₀ (fun P => (χ P : ℂ)) (hχ_meas χ hχ) hMχ
      (fun z P => k_boot z P θ₁) (fun z P => k_boot z P θ₂) (hk_meas θ₁) (hk_meas θ₂)
      (hP_ae.mono fun P hP => ⟨(hk_holo P hP θ₁).1.mono hball, (hk_holo P hP θ₁).2.mono hball⟩)
      (hP_ae.mono fun P hP => ⟨(hk_holo P hP θ₂).1.mono hball, (hk_holo P hP θ₂).2.mono hball⟩)
      (hP_ae.mono fun P hP z hz => hk_bd z (hball hz) P hP θ₁)
      (hP_ae.mono fun P hP z hz => hk_bd z (hball hz) P hP θ₂)
      R hR_meas (fun α => hP_ae.mono fun P hP => (hR_holo α P hP).mono fun z hz => (hball hz).1)
      (fun α z hz => hR_bd α z (hball hz).1)
    obtain ⟨hS_diff', hS_sum⟩ := polydisk_integral_series (μ_S.restrict S)
      Metric.isOpen_ball hr₁ hr₁_lt hMχ₀ (fun q => (χ q.2 : ℂ))
      ((hχ_meas χ hχ).comp measurable_snd) (fun q => hMχ q.2)
      (fun z q => k_boot z q.2 θ₁) (fun z q => k_boot z q.2 θ₂)
      ((hk_meas θ₁).comp hsnd) ((hk_meas θ₂).comp hsnd)
      (hq_ae.mono fun q hq =>
        ⟨(hk_holo q.2 hq.2 θ₁).1.mono hball, (hk_holo q.2 hq.2 θ₁).2.mono hball⟩)
      (hq_ae.mono fun q hq =>
        ⟨(hk_holo q.2 hq.2 θ₂).1.mono hball, (hk_holo q.2 hq.2 θ₂).2.mono hball⟩)
      (hq_ae.mono fun q hq z hz => hk_bd z (hball hz) q.2 hq.2 θ₁)
      (hq_ae.mono fun q hq z hz => hk_bd z (hball hz) q.2 hq.2 θ₂)
      (fun α z q => ν α q / ((q.1 : ℂ) - z))
      (fun α => ((hν_meas α).comp measurable_snd).div
        ((Complex.measurable_ofReal.comp (measurable_fst.comp measurable_snd)).sub measurable_fst))
      (fun α => hq_ae.mono fun q hq => (differentiableOn_const _).div
        ((differentiableOn_const _).sub differentiableOn_id)
        fun z hz => norm_pos_iff.mp (hδ.trans_le (hdist z hz q hq)))
      (fun α z hz => hcauchy α z δ hδ (hdist z hz))
    have hdiff := (hR_diff.add hS_diff').congr fun z hz =>
      hsplit χ hχs θ₁ θ₂ z k_boot (fun _ _ _ => rfl) (hR_sum z hz) (hS_sum z hz)
    exact (hdiff.differentiableAt (Metric.ball_mem_nhds z₀ hρ)).differentiableWithinAt
  refine ⟨hpart1, ?_, ?_⟩
  · intro χ hχ hχc hχs φ hφ hφc θ₁ θ₂ ε _ hmem
    have hdiff := hpart1 χ hχ hχc hχs θ₁ θ₂
    have hcs : HasCompactSupport
        (fun x : ℝ => (φ x : ℂ) * ATested χ ((x : ℂ) + (ε : ℂ) * Complex.I) θ₁ θ₂) :=
      (hφc.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero).mul_right
    have hcont : Continuous
        (fun x : ℝ => (φ x : ℂ) * ATested χ ((x : ℂ) + (ε : ℂ) * Complex.I) θ₁ θ₂) := by
      refine continuous_of_tsupport fun x hx => ?_
      have hx' : x ∈ tsupport φ := by
        refine closure_mono (Function.support_subset_iff'.2 fun t ht => ?_) hx
        simp [Function.notMem_support.1 ht]
      have hinner : ContinuousAt (fun t : ℝ => (t : ℂ) + (ε : ℂ) * Complex.I) x := by fun_prop
      have houter : ContinuousAt (fun z : ℂ => ATested χ z θ₁ θ₂)
          ((x : ℂ) + (ε : ℂ) * Complex.I) :=
        (hdiff.differentiableAt
          ((Proofs.isOpen_slitDisk (2 * m) r_s).mem_nhds (hmem x hx'))).continuousAt
      exact (Complex.continuous_ofReal.comp hφ.continuous).continuousAt.mul
        (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + (ε : ℂ) * Complex.I) houter hinner)
    exact ⟨hcont, hcs, hcont.integrable_of_hasCompactSupport hcs⟩
  · intro E₀ δ₀ hδ₀ _ _ hbox k_up hup_meas hup hagree χ hχ hχc hχs θ₁ θ₂
    obtain ⟨Mχ, hMχ₀, hMχ⟩ := hχ_bdd χ hχ hχc
    have h0 := hχ_zero χ hχs
    let V : Set ℂ := Metric.ball (E₀ : ℂ) (2 * δ₀)
    let near : Set (ℝ × Vec2) := {q | |q.1 - E₀| ≤ 7 / 4 * δ₀}
    have hP_ae : ∀ᵐ P ∂(μ_R.restrict (ball2 rP₀)), P ∈ ball2 rP₀ := ae_restrict_mem hD
    have hq_ae : ∀ᵐ q ∂(μ_S.restrict S), q ∈ S := ae_restrict_mem hS
    -- The regular series is holomorphic near the closed box.
    obtain ⟨hR_diff, hR_sum⟩ := polydisk_integral_series (μ_R.restrict (ball2 rP₀))
      (U := Metric.ball ((2 * m : ℝ) : ℂ) r_s ∩ V) (Metric.isOpen_ball.inter Metric.isOpen_ball)
      hr₁ hr₁_lt hMχ₀ (fun P => (χ P : ℂ)) (hχ_meas χ hχ) hMχ
      (fun z P => k_up z P θ₁) (fun z P => k_up z P θ₂) (hup_meas θ₁) (hup_meas θ₂)
      (hP_ae.mono fun P hP => ⟨(hup P hP θ₁).1.mono Set.inter_subset_right,
        (hup P hP θ₁).2.1.mono Set.inter_subset_right⟩)
      (hP_ae.mono fun P hP => ⟨(hup P hP θ₂).1.mono Set.inter_subset_right,
        (hup P hP θ₂).2.1.mono Set.inter_subset_right⟩)
      (hP_ae.mono fun P hP z hz => (hup P hP θ₁).2.2 z hz.2)
      (hP_ae.mono fun P hP z hz => (hup P hP θ₂).2.2 z hz.2)
      R hR_meas (fun α => hP_ae.mono fun P hP => (hR_holo α P hP).mono Set.inter_subset_left)
      (fun α z hz => hR_bd α z hz.1)
    -- The summed Cauchy numerator and its integrable majorant.
    let F : (ℕ × ℕ × ℕ × ℕ) → ℂ → ℝ × Vec2 → ℂ := fun α z q =>
      (χ q.2 : ℂ) * mono4 α (k_up z q.2 θ₁) (k_up z q.2 θ₂) * ν α q
    let N : ℂ → ℝ × Vec2 → ℂ := fun z q => ∑' α, F α z q
    let Fd : (ℕ × ℕ × ℕ × ℕ) → ℝ × Vec2 → ℝ := fun α q => Mχ * r₁ ^ deg4 α * ‖ν α q‖
    have hFd_nonneg : ∀ α q, 0 ≤ Fd α q := fun α q => by positivity
    have hFd_int : ∀ α, Integrable (Fd α) (μ_S.restrict S) := fun α =>
      Integrable.const_mul (Integrable.norm (hν_bd α).1) _
    have hFd_sum : Summable fun α => ∫ q, Fd α q ∂(μ_S.restrict S) := by
      refine (summable_geometric_bound hr₁ hr₁_lt (Mχ * C)).of_nonneg_of_le
        (fun α => integral_nonneg (hFd_nonneg α)) fun α => ?_
      calc ∫ q, Fd α q ∂(μ_S.restrict S)
          = Mχ * r₁ ^ deg4 α * ∫ q in S, ‖ν α q‖ ∂μ_S := integral_const_mul _ _
        _ ≤ Mχ * r₁ ^ deg4 α * (C * r₀ ^ (-(deg4 α : ℝ))) := by
            gcongr
            exact (hν_bd α).2
        _ = Mχ * C * (r₁ / r₀) ^ deg4 α := by rw [mul_assoc, pow_mul_rpow_neg hr₀, mul_assoc]
    obtain ⟨hFd_ae, hG_int⟩ := ae_summable_norm_of_summable_integral_norm hFd_nonneg hFd_int hFd_sum
    have hF_le : ∀ α, ∀ z ∈ V, ∀ q ∈ S, ‖F α z q‖ ≤ Fd α q := by
      intro α z hz q hq
      have hmono := norm_mono4_le ((hup q.2 hq.2 θ₁).2.2 z hz) ((hup q.2 hq.2 θ₂).2.2 z hz) α
      calc ‖F α z q‖
          = ‖(χ q.2 : ℂ)‖ * ‖mono4 α (k_up z q.2 θ₁) (k_up z q.2 θ₂)‖ * ‖ν α q‖ := by
            rw [← norm_mul, ← norm_mul]
        _ ≤ Fd α q := mul_le_mul_of_nonneg_right
            (mul_le_mul (hMχ q.2) hmono (norm_nonneg _) hMχ₀) (norm_nonneg _)
    have hF_meas : ∀ α, ∀ w : ℝ × Vec2 → ℂ, Measurable w → Measurable (fun q => F α (w q) q) := by
      intro α w hw
      have hk₁ : Measurable (fun q => k_up (w q) q.2 θ₁) :=
        (hup_meas θ₁).comp (hw.prodMk measurable_snd)
      have hk₂ : Measurable (fun q => k_up (w q) q.2 θ₂) :=
        (hup_meas θ₂).comp (hw.prodMk measurable_snd)
      have hc : Measurable (fun q : ℝ × Vec2 => (χ q.2 : ℂ)) := (hχ_meas χ hχ).comp measurable_snd
      have hν := hν_meas α
      simp only [F, mono4]
      fun_prop
    have hN_holo : ∀ᵐ q ∂(μ_S.restrict S), DifferentiableOn ℂ (fun z => N z q) V := by
      filter_upwards [hq_ae, hFd_ae] with q hq hsum
      refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun α => ?_) Metric.isOpen_ball
        fun α z hz => hF_le α z hz q hq
      have h₁ := hup q.2 hq.2 θ₁
      have h₂ := hup q.2 hq.2 θ₂
      exact ((differentiableOn_const _).mul ((((h₁.1.pow _).mul (h₁.2.1.pow _)).mul
        (h₂.1.pow _)).mul (h₂.2.1.pow _))).mul (differentiableOn_const _)
    have hN_bd : ∀ᵐ q ∂(μ_S.restrict S), ∀ z ∈ V, ‖N z q‖ ≤ ∑' α, Fd α q := by
      filter_upwards [hq_ae, hFd_ae] with q hq hsum z hz
      exact tsum_of_norm_bounded hsum.hasSum fun α => hF_le α z hz q hq
    have hN_meas : ∀ z ∈ V, AEStronglyMeasurable (N z) (μ_S.restrict S) := by
      intro z hz
      refine aestronglyMeasurable_tsum_of_ae_summable
        (fun α => (hF_meas α (fun _ => z) measurable_const).aestronglyMeasurable) ?_
      filter_upwards [hq_ae, hFd_ae] with q hq hsum
      exact hsum.of_norm_bounded fun α => hF_le α z hz q hq
    have hnear_meas : MeasurableSet near :=
      measurableSet_le (by fun_prop : Measurable fun q : ℝ × Vec2 => |q.1 - E₀|) measurable_const
    have hnear_V : ∀ q ∈ near, (q.1 : ℂ) ∈ V := by
      intro q hq
      have hq' : |q.1 - E₀| ≤ 7 / 4 * δ₀ := hq
      rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      linarith
    have hN_diag : AEStronglyMeasurable (fun q => N (q.1 : ℂ) q)
        ((μ_S.restrict S).restrict near) := by
      refine aestronglyMeasurable_tsum_of_ae_summable (fun α => (hF_meas α (fun q => (q.1 : ℂ))
        (Complex.measurable_ofReal.comp measurable_fst)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hnear_meas, ae_restrict_of_ae hq_ae,
        ae_restrict_of_ae hFd_ae] with q hqn hq hsum
      exact hsum.of_norm_bounded fun α => hF_le α _ (hnear_V q hqn) q hq
    obtain ⟨h_S, hh_cont, hρ_int, hh_eq⟩ := near_cut_splitting hδ₀ (μ_S.restrict S) N
      (fun q => ∑' α, Fd α q) hG_int hN_holo hN_bd hN_meas hN_diag
    let ρ : ℝ × Vec2 → ℂ := near.indicator fun q => N (q.1 : ℂ) q
    have hρ_zero : ∀ q ∈ (Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2)) \ S, ρ q = 0 := by
      intro q hq
      have hN0 : N (q.1 : ℂ) q = 0 := by simp [N, F, h0 q.2 (hS_diff q hq)]
      simp only [ρ, Set.indicator_apply, hN0, ite_self]
    refine ⟨fun z => (∑' α, ∫ P in ball2 rP₀,
      (χ P : ℂ) * mono4 α (k_up z P θ₁) (k_up z P θ₂) * R α z P ∂μ_R) + h_S z, ρ, ?_, ?_, ?_⟩
    · refine ContinuousOn.add ?_ hh_cont
      have hz_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
      exact hR_diff.continuousOn.comp hz_cont.continuousOn fun p hp =>
        ⟨hbox p.1 hp.1 p.2 hp.2, box_mem_ball hδ₀ hp.1 hp.2⟩
    · exact IntegrableOn.of_forall_sdiff_eq_zero hρ_int hSuniv hρ_zero
    intro p hp
    have hy : p.2 ∈ Set.Icc (-δ₀) δ₀ := ⟨by linarith [hp.2.1], hp.2.2⟩
    set z : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I with hz_def
    have hz_im : z.im = p.2 := by simp [hz_def]
    have hz_pos : 0 < z.im := by rw [hz_im]; exact hp.2.1
    have hz_ball : z ∈ Metric.ball ((2 * m : ℝ) : ℂ) r_s := hbox p.1 hp.1 p.2 hy
    have hz_V : z ∈ V := box_mem_ball hδ₀ hp.1 hy
    have hz_slit : z ∈ slitDisk (2 * m) r_s := ⟨hz_ball, fun hcut => hz_pos.ne' hcut.1⟩
    -- Interchanging the multi-index sum with the Cauchy integral off the real axis.
    have hterm : ∀ α, Integrable (fun q => (χ q.2 : ℂ) * mono4 α (k_up z q.2 θ₁) (k_up z q.2 θ₂) *
          (ν α q / ((q.1 : ℂ) - z))) (μ_S.restrict S) ∧
        ∫ q, ‖(χ q.2 : ℂ) * mono4 α (k_up z q.2 θ₁) (k_up z q.2 θ₂) *
          (ν α q / ((q.1 : ℂ) - z))‖ ∂(μ_S.restrict S) ≤
          Mχ * (p.2⁻¹ * C) * (r₁ / r₀) ^ deg4 α := fun α =>
      weighted_term_bounds (μ_S.restrict S) hr₀ hr₁ hMχ₀ (fun q => (χ q.2 : ℂ))
        ((hχ_meas χ hχ).comp measurable_snd) (fun q => hMχ q.2)
        (fun q => k_up z q.2 θ₁) (fun q => k_up z q.2 θ₂)
        ((hup_meas θ₁).comp (measurable_const.prodMk measurable_snd))
        ((hup_meas θ₂).comp (measurable_const.prodMk measurable_snd))
        (hq_ae.mono fun q hq => (hup q.2 hq.2 θ₁).2.2 z hz_V)
        (hq_ae.mono fun q hq => (hup q.2 hq.2 θ₂).2.2 z hz_V) α _
        (hcauchy α z p.2 hp.2.1 fun q _ => im_le_norm_sub p q.1).1
        (hcauchy α z p.2 hp.2.1 fun q _ => im_le_norm_sub p q.1).2
    have hswap := hasSum_integral_of_summable_integral_norm (fun α => (hterm α).1)
      ((summable_geometric_bound hr₁ hr₁_lt (Mχ * (p.2⁻¹ * C))).of_nonneg_of_le
        (fun α => integral_nonneg fun _ => norm_nonneg _) fun α => (hterm α).2)
    have hN_eq : ∀ q : ℝ × Vec2, (∑' α, (χ q.2 : ℂ) * mono4 α (k_up z q.2 θ₁) (k_up z q.2 θ₂) *
        (ν α q / ((q.1 : ℂ) - z))) = N z q / ((q.1 : ℂ) - z) := by
      intro q
      simp only [N, F, ← mul_div_assoc, tsum_div_const]
    rw [hsplit χ hχs θ₁ θ₂ z k_up (fun P hP θ => hagree P hP θ z hz_slit hz_V hz_pos)
      (hR_sum z ⟨hz_ball, hz_V⟩) hswap.summable, hswap.tsum_eq]
    simp only [hN_eq]
    rw [hh_eq p hp, add_assoc, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSuniv hS_sub
      (fun q hq => by rw [hρ_zero q hq, zero_div])]

end
end IsingNontrivialScattering
