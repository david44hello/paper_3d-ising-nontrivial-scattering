-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec6BoundaryLimAndSlit
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.4: Distributional Cauchy Boundary Limit, Angular Strip Holomorphy & 4-Variable Power-Series Uniqueness -/

/-! ### Holomorphy of bounded pointwise limits and of parameter integrals -/

/-- A function reproduced by Cauchy's formula on every closed disk of an open set is holomorphic. -/
private lemma differentiableOn_of_cauchy_repr {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hrepr : ∀ (z₀ : ℂ) (ε : ℝ), 0 < ε → Metric.closedBall z₀ ε ⊆ U →
      CircleIntegrable F z₀ ε ∧ ∀ w ∈ Metric.ball z₀ ε,
        (∮ ζ in C(z₀, ε), (ζ - w)⁻¹ • F ζ) = (2 * Real.pi * Complex.I : ℂ) • F w) :
    DifferentiableOn ℂ F U := by
  intro z₀ hz₀
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz₀)
  obtain ⟨hint, hrep⟩ := hrepr z₀ ε hε hsub
  have hsph : z₀ ∉ Metric.sphere z₀ |ε| := by
    rw [Metric.mem_sphere, dist_self, abs_of_pos hε]; exact hε.ne
  have hdiff := ((Complex.hasDerivAt_circleIntegral_sub_inv_smul hint hsph).const_smul
    (2 * Real.pi * Complex.I : ℂ)⁻¹).differentiableAt
  refine (hdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [Metric.ball_mem_nhds z₀ hε] with w hw
  simp only [Pi.smul_apply, hrep w hw]
  rw [inv_smul_smul₀ Complex.two_pi_I_ne_zero]

private lemma circleMap_mem_of_closedBall_subset {U : Set ℂ} {z₀ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hsub : Metric.closedBall z₀ ε ⊆ U) (θ : ℝ) : circleMap z₀ ε θ ∈ U :=
  hsub (Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hε.le θ))

/-- The Cauchy kernel pulled back to the circle is continuous. -/
private lemma continuous_circle_kernel {z₀ w : ℂ} {ε : ℝ} (hw : w ∈ Metric.ball z₀ ε) :
    Continuous (fun θ : ℝ => deriv (circleMap z₀ ε) θ * (circleMap z₀ ε θ - w)⁻¹) := by
  rw [funext (deriv_circleMap z₀ ε)]
  exact ((continuous_circleMap 0 ε).mul continuous_const).mul (continuous_circleMap_inv hw)

/-- A pointwise limit of uniformly bounded holomorphic functions is holomorphic. -/
private lemma differentiableOn_of_tendsto_bounded {U : Set ℂ} (hU : IsOpen U) {K : ℝ}
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hbd : ∀ n, ∀ w ∈ U, ‖F n w‖ ≤ K)
    (hlim : ∀ w ∈ U, Tendsto (fun n => F n w) atTop (𝓝 (f w))) :
    DifferentiableOn ℂ f U := by
  refine differentiableOn_of_cauchy_repr hU fun z₀ ε hε hsub => ?_
  have hmem := circleMap_mem_of_closedBall_subset hε hsub
  have hcont : ∀ n, Continuous (fun θ => F n (circleMap z₀ ε θ)) := fun n =>
    (hF n).continuousOn.comp_continuous (continuous_circleMap z₀ ε) hmem
  have hmeas : Measurable (fun θ => f (circleMap z₀ ε θ)) :=
    measurable_of_tendsto_metrizable (fun n => (hcont n).measurable)
      (tendsto_pi_nhds.2 fun θ => hlim _ (hmem θ))
  have hf_bd : ∀ w ∈ U, ‖f w‖ ≤ K := fun w hw =>
    le_of_tendsto (hlim w hw).norm (Eventually.of_forall fun n => hbd n w hw)
  refine ⟨(intervalIntegrable_const (c := K)).mono_fun' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun θ => hf_bd _ (hmem θ)), fun w hw => ?_⟩
  have hker := continuous_circle_kernel hw
  have hlim_int : Tendsto (fun n => ∮ ζ in C(z₀, ε), (ζ - w)⁻¹ • F n ζ) atTop
      (𝓝 (∮ ζ in C(z₀, ε), (ζ - w)⁻¹ • f ζ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun θ => ‖deriv (circleMap z₀ ε) θ * (circleMap z₀ ε θ - w)⁻¹‖ * K) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun n => ?_
      simp only [smul_eq_mul, ← mul_assoc]
      exact (hker.mul (hcont n)).aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun θ _ => ?_
      simp only [smul_eq_mul, ← mul_assoc]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbd n _ (hmem θ)) (norm_nonneg _)
    · exact (hker.norm.mul continuous_const).intervalIntegrable _ _
    · exact Eventually.of_forall fun θ _ => ((hlim _ (hmem θ)).const_smul _).const_smul _
  refine tendsto_nhds_unique (hlim_int.congr fun n => ?_)
    ((hlim w (hsub (Metric.ball_subset_closedBall hw))).const_smul _)
  exact ((hF n).mono hsub).circleIntegral_sub_inv_smul hw

/-- One-sided version: a pointwise limit as `ε ↓ 0` of uniformly bounded holomorphic functions is
holomorphic. -/
private lemma differentiableOn_of_tendsto_right {U : Set ℂ} (hU : IsOpen U) {K ε₀ : ℝ}
    (hε₀ : 0 < ε₀) {F : ℝ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ ε ∈ Set.Ioo 0 ε₀, DifferentiableOn ℂ (F ε) U)
    (hbd : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ w ∈ U, ‖F ε w‖ ≤ K)
    (hlim : ∀ w ∈ U, Tendsto (fun ε => F ε w) (𝓝[>] 0) (𝓝 (f w))) :
    DifferentiableOn ℂ f U := by
  obtain ⟨step, hstep⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hstep.eventually (Ioo_mem_nhdsGT hε₀))
  have hshift : Tendsto (fun n => step (n + n₀)) atTop (𝓝[>] (0 : ℝ)) :=
    hstep.comp (tendsto_add_atTop_nat n₀)
  exact differentiableOn_of_tendsto_bounded hU
    (fun n => hF _ (hn₀ (n + n₀) (Nat.le_add_left _ _)))
    (fun n => hbd _ (hn₀ (n + n₀) (Nat.le_add_left _ _))) fun w hw => (hlim w hw).comp hshift

section ParameterIntegrals

variable {X : Type*} [MeasurableSpace X]

/-- An `L¹`-bounded family of holomorphic functions, measurable on circles, has a holomorphic
integral. -/
private lemma differentiableOn_integral_of_circle_meas (μ : Measure X) [SFinite μ] {U : Set ℂ}
    (hU : IsOpen U) {A : ℝ} (f : ℂ → X → ℂ)
    (hmeas : ∀ (z₀ : ℂ) (ε : ℝ), 0 < ε → Metric.closedBall z₀ ε ⊆ U →
      Measurable (fun t : ℝ × X => f (circleMap z₀ ε t.1) t.2))
    (hholo : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => f z x) U)
    (hint : ∀ z ∈ U, Integrable (f z) μ) (hbd : ∀ z ∈ U, ∫ x, ‖f z x‖ ∂μ ≤ A) :
    DifferentiableOn ℂ (fun z => ∫ x, f z x ∂μ) U := by
  refine differentiableOn_of_cauchy_repr hU fun z₀ ε hε hsub => ?_
  have hmem := circleMap_mem_of_closedBall_subset hε hsub
  have hjm := hmeas z₀ ε hε hsub
  have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    rw [Set.uIoc_of_le (by positivity)]; infer_instance
  have hjoint : Integrable (fun t : ℝ × X => f (circleMap z₀ ε t.1) t.2)
      ((volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod μ) := by
    refine (integrable_prod_iff hjm.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun θ => hint _ (hmem θ), ?_⟩
    refine (integrable_const A).mono'
      hjm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (Eventually.of_forall fun θ => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hbd _ (hmem θ)
  refine ⟨intervalIntegrable_iff.2 hjoint.integral_prod_left, fun w hw => ?_⟩
  have hker := continuous_circle_kernel hw
  obtain ⟨Mk, hMk⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (s := Set.uIcc 0 (2 * Real.pi)) hker.continuousOn
  have hprod : Integrable (Function.uncurry fun (θ : ℝ) (x : X) =>
      deriv (circleMap z₀ ε) θ * (circleMap z₀ ε θ - w)⁻¹ * f (circleMap z₀ ε θ) x)
      ((volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod μ) := by
    refine hjoint.bdd_mul (c := Mk) (hker.measurable.comp measurable_fst).aestronglyMeasurable ?_
    have hae : ∀ᵐ θ ∂(volume.restrict (Set.uIoc 0 (2 * Real.pi))), θ ∈ Set.uIoc 0 (2 * Real.pi) :=
      ae_restrict_mem measurableSet_uIoc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae] with t ht
    exact hMk _ (Set.uIoc_subset_uIcc ht)
  calc (∮ ζ in C(z₀, ε), (ζ - w)⁻¹ • ∫ x, f ζ x ∂μ)
      = ∫ θ in 0..2 * Real.pi, ∫ x,
          deriv (circleMap z₀ ε) θ * (circleMap z₀ ε θ - w)⁻¹ * f (circleMap z₀ ε θ) x ∂μ := by
        simp only [circleIntegral, smul_eq_mul, ← mul_assoc, integral_const_mul]
    _ = ∫ x, (∫ θ in 0..2 * Real.pi,
          deriv (circleMap z₀ ε) θ * (circleMap z₀ ε θ - w)⁻¹ * f (circleMap z₀ ε θ) x) ∂μ :=
        intervalIntegral_integral_swap hprod
    _ = ∫ x, (2 * Real.pi * Complex.I : ℂ) • f w x ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hholo] with x hx
        rw [← (hx.mono hsub).circleIntegral_sub_inv_smul hw]
        simp only [circleIntegral, smul_eq_mul, ← mul_assoc]
    _ = (2 * Real.pi * Complex.I : ℂ) • ∫ x, f w x ∂μ := integral_smul _ _

/-- Dominated version: separate measurability in `x` and holomorphy in the parameter suffice. -/
private lemma differentiableOn_integral_of_dominated (μ : Measure X) [SFinite μ] {U : Set ℂ}
    (hU : IsOpen U) (f : ℂ → X → ℂ) (dom : X → ℝ) (hmeas : ∀ z ∈ U, Measurable (f z))
    (hholo : ∀ x, DifferentiableOn ℂ (fun z => f z x) U) (hdom : Integrable dom μ)
    (hbd : ∀ z ∈ U, ∀ᵐ x ∂μ, ‖f z x‖ ≤ dom x) :
    DifferentiableOn ℂ (fun z => ∫ x, f z x ∂μ) U := by
  have hint : ∀ z ∈ U, Integrable (f z) μ := fun z hz =>
    hdom.mono' (hmeas z hz).aestronglyMeasurable (hbd z hz)
  refine differentiableOn_integral_of_circle_meas μ hU (A := ∫ x, dom x ∂μ) f
    (fun z₀ ε hε hsub => ?_) (Eventually.of_forall hholo) hint
    fun z hz => integral_mono_ae (hint z hz).norm hdom (hbd z hz)
  have hmem := circleMap_mem_of_closedBall_subset hε hsub
  exact (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (θ : ℝ) (x : X) => f (circleMap z₀ ε θ) x)
    (fun x => (hholo x).continuousOn.comp_continuous (continuous_circleMap z₀ ε) hmem)
    fun θ => (hmeas _ (hmem θ)).stronglyMeasurable).measurable

end ParameterIntegrals

/-- The angular strip is open. -/
private lemma isOpen_strip_half_width (δ : ℝ) : IsOpen (complexStrip δ) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

/-! ### Uniqueness of the coefficients of a four-variable power series -/

/-- Total degree of a multi-index in `ℕ⁴`. -/
private abbrev totalDeg (α : ℕ × ℕ × ℕ × ℕ) : ℕ := α.1 + α.2.1 + α.2.2.1 + α.2.2.2

/-- The geometric series `∑ K * x ^ |α|` over `ℕ⁴` converges for `0 ≤ x < 1`. -/
private lemma summable_geometric_totalDeg {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) (K : ℝ) :
    Summable (fun α : ℕ × ℕ × ℕ × ℕ => K * x ^ totalDeg α) := by
  have hg : Summable (fun n : ℕ => x ^ n) := summable_geometric_of_lt_one hx₀ hx₁
  have hg₀ : 0 ≤ fun n : ℕ => x ^ n := fun n => pow_nonneg hx₀ n
  have h₂ := hg.mul_of_nonneg hg hg₀ hg₀
  have h₂₀ : 0 ≤ fun p : ℕ × ℕ => x ^ p.1 * x ^ p.2 := fun p => mul_nonneg (hg₀ _) (hg₀ _)
  have h₃ := hg.mul_of_nonneg h₂ hg₀ h₂₀
  have h₃₀ : 0 ≤ fun p : ℕ × ℕ × ℕ => x ^ p.1 * (x ^ p.2.1 * x ^ p.2.2) :=
    fun p => mul_nonneg (hg₀ _) (h₂₀ p.2)
  refine ((hg.mul_of_nonneg h₃ hg₀ h₃₀).congr fun α => ?_).mul_left K
  simp only [totalDeg, pow_add, mul_assoc]

/-- Rewriting `r₁ ^ n * (K * r₀ ^ (-n))` as a geometric term. -/
private lemma pow_mul_rpow_neg_natCast {r₀ : ℝ} (hr₀ : 0 < r₀) (r₁ K : ℝ) (n : ℕ) :
    r₁ ^ n * (K * r₀ ^ (-(n : ℝ))) = K * (r₁ / r₀) ^ n := by
  rw [Real.rpow_neg hr₀.le, Real.rpow_natCast, div_pow]; ring

/-- A one-variable power series vanishing on a disk has zero coefficients. -/
private lemma coeff_eq_zero_of_tsum_eq_zero {ρ : ℝ} (hρ : 0 < ρ) (d : ℕ → ℂ)
    (hsum : Summable (fun n => ρ ^ n * ‖d n‖))
    (hzero : ∀ z : ℂ, ‖z‖ < ρ → ∑' n, z ^ n * d n = 0) (n : ℕ) : d n = 0 := by
  lift ρ to NNReal using hρ.le
  let p : FormalMultilinearSeries ℂ ℂ ℂ := fun k => ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (d k)
  have hp : HasFPowerSeriesOnBall (0 : ℂ → ℂ) p 0 (ρ : ENNReal) := by
    refine ⟨p.le_radius_of_summable_norm (hsum.congr fun k => ?_), by simpa using hρ, fun {z} hz => ?_⟩
    · simp [p, mul_comm]
    · have hz' : ‖z‖ < ρ := by
        simpa [← NNReal.coe_lt_coe, enorm_eq_nnnorm] using hz
      have hs : Summable (fun k => z ^ k * d k) := hsum.of_norm_bounded fun k => by
        rw [norm_mul, norm_pow]; gcongr
      have hs' := hs.hasSum
      rw [hzero z hz'] at hs'
      simpa [p] using hs'
  have hzero' := congrFun hp.hasFPowerSeriesAt.eq_zero n
  exact (ContinuousMultilinearMap.mkPiRing_eq_zero_iff _).1 hzero'

/-- Peeling off one variable of a convergent multivariable power series that vanishes. -/
private lemma tsum_slice_eq_zero {ι : Type*} {ρ : ℝ} (hρ : 0 < ρ) (c : ℕ × ι → ℂ) (mon : ι → ℂ)
    (wt : ι → ℝ) (hmon : ∀ i, ‖mon i‖ ≤ wt i)
    (hsum : Summable (fun p : ℕ × ι => ρ ^ p.1 * (wt p.2 * ‖c p‖)))
    (hzero : ∀ z : ℂ, ‖z‖ < ρ → ∑' p : ℕ × ι, z ^ p.1 * (mon p.2 * c p) = 0) (n : ℕ) :
    ∑' i, mon i * c (n, i) = 0 := by
  have hsum' : Summable (fun p : ℕ × ι => ρ ^ p.1 * ‖mon p.2 * c p‖) := by
    refine hsum.of_nonneg_of_le (fun p => by positivity) fun p => ?_
    rw [norm_mul]
    gcongr
    exact hmon p.2
  refine coeff_eq_zero_of_tsum_eq_zero hρ (fun k => ∑' i, mon i * c (k, i)) ?_ (fun z hz => ?_) n
  · refine hsum'.prod.of_nonneg_of_le (fun k => by positivity) fun k => ?_
    have hk : Summable (fun i => ‖mon i * c (k, i)‖) :=
      (summable_mul_left_iff (pow_pos hρ k).ne').1 (hsum'.prod_factor k)
    change ρ ^ k * ‖∑' i, mon i * c (k, i)‖ ≤ ∑' i, ρ ^ k * ‖mon i * c (k, i)‖
    rw [tsum_mul_left]
    gcongr
    exact norm_tsum_le_tsum_norm hk
  · have hz_sum : Summable (fun p : ℕ × ι => z ^ p.1 * (mon p.2 * c p)) := by
      refine hsum'.of_norm_bounded fun p => ?_
      rw [norm_mul, norm_pow]
      gcongr
    rw [← hzero z hz, hz_sum.tsum_prod]
    exact tsum_congr fun k => tsum_mul_left.symm

/-! ### The one-dimensional Cauchy boundary limit -/

/-- Logarithmic majorant of the rotated logarithm. -/
private lemma norm_log_rotated_le {t ε : ℝ} (hε : 0 < ε) (ht : t ≠ 0) :
    ‖Complex.log ((ε : ℂ) + (t : ℂ) * Complex.I)‖ ≤ |Real.log t| + (|t| + ε + Real.pi) := by
  set pt : ℂ := (ε : ℂ) + (t : ℂ) * Complex.I with hpt_def
  have him : pt.im = t := by simp [hpt_def]
  have hlow : |t| ≤ ‖pt‖ := him ▸ Complex.abs_im_le_norm pt
  have hhigh : ‖pt‖ ≤ ε + |t| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [abs_of_pos hε]
  have ht_pos : 0 < |t| := abs_pos.2 ht
  have hlog_low : Real.log t ≤ Real.log ‖pt‖ := by
    rw [← Real.log_abs t]; exact Real.log_le_log ht_pos hlow
  have hlog_high : Real.log ‖pt‖ ≤ ε + |t| := (Real.log_le_self (norm_nonneg _)).trans hhigh
  have hre : |(Complex.log pt).re| ≤ |Real.log t| + (|t| + ε) := by
    rw [Complex.log_re]
    exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log t), abs_nonneg (Real.log t)],
      by linarith [abs_nonneg (Real.log t)]⟩
  have hima : |(Complex.log pt).im| ≤ Real.pi := by
    rw [Complex.log_im]; exact Complex.abs_arg_le_pi pt
  linarith [Complex.norm_le_abs_re_add_abs_im (Complex.log pt)]

/-- The integrable majorant `|log t| + c` cut off to `[-D, D]`. -/
private def logMaj (c D : ℝ) : ℝ → ℝ :=
  (Set.Icc (-D) D).indicator fun t => |Real.log t| + (D + c)

private lemma integrable_logMaj (c D : ℝ) : Integrable (logMaj c D) := by
  refine (integrable_indicator_iff measurableSet_Icc).2 ?_
  have hlog : IntegrableOn Real.log (Set.Icc (-D) D) := by
    rcases le_or_gt (-D) D with hD | hD
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hD).1
        intervalIntegral.intervalIntegrable_log'
    · rw [Set.Icc_eq_empty (not_le.2 hD)]; exact integrableOn_empty
  exact hlog.abs.add (integrableOn_const (by simp) (by simp))

private lemma logMaj_nonneg {c D : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D) (t : ℝ) : 0 ≤ logMaj c D t :=
  Set.indicator_nonneg (fun _ _ => by positivity) t

/-- Integration by parts of a Cauchy integral against the rotated logarithm. -/
private lemma cauchy_integral_by_parts {u u' : ℝ → ℂ} (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu'_cont : Continuous u') (hu_supp : HasCompactSupport u) (hu'_supp : HasCompactSupport u')
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, u x / ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I)) =
      ∫ x : ℝ, u' x * Complex.log ((ε : ℂ) + ((lam - x : ℝ) : ℂ) * Complex.I) := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  let arg : ℝ → ℂ := fun x => (ε : ℂ) + ((lam - x : ℝ) : ℂ) * Complex.I
  have harg_re : ∀ x, 0 < (arg x).re := fun x => by simpa [arg] using hε
  have harg_ne : ∀ x, arg x ≠ 0 := fun x h => by simpa [h] using harg_re x
  have hden : ∀ x : ℝ, arg x = Complex.I * ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I)) := by
    intro x
    simp only [arg]
    push_cast
    linear_combination (ε : ℂ) * Complex.I_sq
  have harg_cont : Continuous arg := by fun_prop
  have hv : ∀ x, HasDerivAt (fun x => Complex.log (arg x)) (-Complex.I / arg x) x := by
    intro x
    have hreal : HasDerivAt (fun x : ℝ => lam - x) (-1) x := (hasDerivAt_id x).const_sub lam
    have harg : HasDerivAt arg (-Complex.I) x := by
      have h := (hreal.ofReal_comp.mul_const Complex.I).const_add (ε : ℂ)
      simpa [arg] using h
    exact harg.clog_real (Or.inl (harg_re x))
  have hlog_cont : Continuous (fun x => Complex.log (arg x)) :=
    continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have hv'_cont : Continuous (fun x => -Complex.I / arg x) :=
    continuous_const.div harg_cont harg_ne
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (u' := u')
    (v := fun x => Complex.log (arg x)) (v' := fun x => -Complex.I / arg x)
    (fun x _ => hu x) (fun x _ => hv x)
    ((hu_cont.mul hv'_cont).integrable_of_hasCompactSupport hu_supp.mul_right)
    ((hu'_cont.mul hlog_cont).integrable_of_hasCompactSupport hu'_supp.mul_right)
    ((hu_cont.mul hlog_cont).integrable_of_hasCompactSupport hu_supp.mul_right)
  rw [← neg_neg (∫ x : ℝ, u' x * _), ← hparts, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hne := harg_ne x
  rw [hden x] at hne
  have hne' := right_ne_zero_of_mul hne
  simp only [hden x]
  field_simp

section SmearedCauchy

variable {φ : ℝ → ℝ} {U_z : Set ℂ} {r_z : ℝ}

private lemma upPt_mem (hcover : ∀ x ∈ tsupport φ, Metric.closedBall (x : ℂ) r_z ⊆ U_z) {x ε : ℝ}
    (hx : x ∈ tsupport φ) (hε : ε ∈ Set.Icc 0 r_z) : (x : ℂ) + (ε : ℂ) * Complex.I ∈ U_z := by
  refine hcover x hx ?_
  rw [mem_closedBall_iff_norm]
  simpa [abs_of_nonneg hε.1] using hε.2

/-- Continuity of a function vanishing off `tsupport φ`. -/
private lemma continuous_of_tsupport_weight {u : ℝ → ℂ} (hzero : ∀ x ∉ tsupport φ, u x = 0)
    (hcont : ∀ x ∈ tsupport φ, ContinuousAt u x) : Continuous u := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport φ
  · exact hcont x hx
  · have hev : u =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.mem_of_superset ((isClosed_tsupport φ).isOpen_compl.mem_nhds hx) hzero
    exact continuousAt_const.congr hev.symm

private lemma continuousAt_upPt_comp (hU_open : IsOpen U_z) {f : ℂ → ℂ} (hf : ContinuousOn f U_z)
    {x ε : ℝ} (hmem : (x : ℂ) + (ε : ℂ) * Complex.I ∈ U_z) :
    ContinuousAt (fun y : ℝ => f ((y : ℂ) + (ε : ℂ) * Complex.I)) x :=
  ContinuousAt.comp (f := fun y : ℝ => (y : ℂ) + (ε : ℂ) * Complex.I)
    (hf.continuousAt (hU_open.mem_nhds hmem)) (by fun_prop)

private lemma continuous_weight_mul (hφ : Continuous φ) (hU_open : IsOpen U_z)
    (hcover : ∀ x ∈ tsupport φ, Metric.closedBall (x : ℂ) r_z ⊆ U_z) {f : ℂ → ℂ}
    (hf : ContinuousOn f U_z) {ε : ℝ} (hε : ε ∈ Set.Icc 0 r_z) :
    Continuous (fun x : ℝ => (φ x : ℂ) * f ((x : ℂ) + (ε : ℂ) * Complex.I)) := by
  refine continuous_of_tsupport_weight (φ := φ)
    (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) fun x hx => ?_
  exact (Complex.continuous_ofReal.comp hφ).continuousAt.mul
    (continuousAt_upPt_comp hU_open hf (upPt_mem hcover hx hε))

private lemma deriv_eq_zero_of_notMem_tsupport' {x : ℝ} (hx : x ∉ tsupport φ) : deriv φ x = 0 :=
  Function.notMem_support.1 fun h => hx (support_deriv_subset h)

/-- Single-function version of the boundary limit: uniform bound and existence of the limit. -/
private lemma cauchy_boundary_single (hφ_sm : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hU_open : IsOpen U_z) (hrz : 0 < r_z)
    (hcover : ∀ x ∈ tsupport φ, Metric.closedBall (x : ℂ) r_z ⊆ U_z) :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ (B_M : ℝ) (g : ℂ → ℂ), 0 ≤ B_M → DifferentiableOn ℂ g U_z →
      (∀ z ∈ U_z, ‖g z‖ ≤ B_M) → ∀ lam : ℝ,
      (∀ ε ∈ Set.Ioo 0 (r_z / 4),
        ‖∫ x : ℝ, (φ x : ℂ) * g ((x : ℂ) + (ε : ℂ) * Complex.I) /
          ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))‖ ≤ Cφ * B_M) ∧
      ∃ L : ℂ, Tendsto (fun ε : ℝ => ∫ x : ℝ, (φ x : ℂ) * g ((x : ℂ) + (ε : ℂ) * Complex.I) /
        ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))) (𝓝[>] 0) (𝓝 L) := by
  have hφ_cont := hφ_sm.continuous
  have hdφ_cont : Continuous (deriv φ) := hφ_sm.continuous_deriv (by simp)
  obtain ⟨K, hK, hKsub⟩ := hφ_supp.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  have habs : ∀ x ∈ tsupport φ, |x| ≤ K := fun x hx => by
    simpa [Real.norm_eq_abs] using mem_closedBall_iff_norm.1 (hKsub hx)
  obtain ⟨P₀, hP₀⟩ := hφ_supp.exists_bound_of_continuous hφ_cont
  obtain ⟨P₁, hP₁⟩ := hφ_supp.deriv.exists_bound_of_continuous hdφ_cont
  have hP₀0 : 0 ≤ P₀ := (norm_nonneg _).trans (hP₀ 0)
  have hP₁0 : 0 ≤ P₁ := (norm_nonneg _).trans (hP₁ 0)
  have hφ_int : Integrable (fun x => ‖φ x‖) := (hφ_cont.integrable_of_hasCompactSupport hφ_supp).norm
  set Cd : ℝ := P₁ + P₀ * (2 / r_z) with hCd
  set c₀ : ℝ := r_z / 4 + Real.pi with hc₀
  have hCd0 : 0 ≤ Cd := by positivity
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hI₁ : 0 ≤ ∫ x, ‖φ x‖ := integral_nonneg fun _ => norm_nonneg _
  have hI₂ : 0 ≤ ∫ t, logMaj c₀ (2 * K + 1) t :=
    integral_nonneg (logMaj_nonneg hc₀0 (by positivity))
  refine ⟨(∫ x, ‖φ x‖) + Cd * ∫ t, logMaj c₀ (2 * K + 1) t, by positivity,
    fun B_M g hB hg hg_bd lam => ?_⟩
  have hdg_cont : ContinuousOn (deriv g) U_z := (hg.deriv hU_open).continuousOn
  let u : ℝ → ℝ → ℂ := fun ε x => (φ x : ℂ) * g ((x : ℂ) + (ε : ℂ) * Complex.I)
  let u' : ℝ → ℝ → ℂ := fun ε x => ((deriv φ x : ℝ) : ℂ) * g ((x : ℂ) + (ε : ℂ) * Complex.I) +
    (φ x : ℂ) * deriv g ((x : ℂ) + (ε : ℂ) * Complex.I)
  have hε_Icc : ∀ ε ∈ Set.Ico 0 (r_z / 4), ε ∈ Set.Icc 0 r_z := fun ε hε =>
    ⟨hε.1, by linarith [hε.2]⟩
  have hu_zero : ∀ ε, ∀ x ∉ tsupport φ, u ε x = 0 := fun ε x hx => by
    simp [u, image_eq_zero_of_notMem_tsupport hx]
  have hu'_zero : ∀ ε, ∀ x ∉ tsupport φ, u' ε x = 0 := fun ε x hx => by
    simp [u', image_eq_zero_of_notMem_tsupport hx, deriv_eq_zero_of_notMem_tsupport' hx]
  have hsupp_of : ∀ f : ℝ → ℂ, (∀ x ∉ tsupport φ, f x = 0) → HasCompactSupport f := fun f hf =>
    HasCompactSupport.intro hφ_supp hf
  have hu'_cont : ∀ ε ∈ Set.Ico 0 (r_z / 4), Continuous (u' ε) := by
    intro ε hε
    refine continuous_of_tsupport_weight (hu'_zero ε) fun x hx => ?_
    have hmem := upPt_mem hcover hx (hε_Icc ε hε)
    exact ((Complex.continuous_ofReal.comp hdφ_cont).continuousAt.mul
      (continuousAt_upPt_comp hU_open hg.continuousOn hmem)).add
      ((Complex.continuous_ofReal.comp hφ_cont).continuousAt.mul
        (continuousAt_upPt_comp hU_open hdg_cont hmem))
  have hu_deriv : ∀ ε ∈ Set.Ico 0 (r_z / 4), ∀ x, HasDerivAt (u ε) (u' ε x) x := by
    intro ε hε x
    by_cases hx : x ∈ tsupport φ
    · have hmem := upPt_mem hcover hx (hε_Icc ε hε)
      have hgz := (hg.differentiableAt (hU_open.mem_nhds hmem)).hasDerivAt
      have hin : HasDerivAt (fun y : ℝ => (y : ℂ) + (ε : ℂ) * Complex.I) 1 x :=
        (Complex.ofRealCLM.hasDerivAt (x := x)).add_const _
      have hφx := ((hφ_sm.differentiable (by simp)) x).hasDerivAt.ofReal_comp
      have hcomp := hgz.comp x hin
      rw [mul_one] at hcomp
      exact hφx.mul hcomp
    · rw [hu'_zero ε x hx]
      have hev : u ε =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.mem_of_superset ((isClosed_tsupport φ).isOpen_compl.mem_nhds hx) (hu_zero ε)
      exact (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev
  have hu'_bd : ∀ ε ∈ Set.Ico 0 (r_z / 4), ∀ x ∈ tsupport φ, ‖u' ε x‖ ≤ Cd * B_M := by
    intro ε hε x hx
    have hball : Metric.closedBall ((x : ℂ) + (ε : ℂ) * Complex.I) (r_z / 2) ⊆ U_z := by
      refine (Metric.closedBall_subset_closedBall' ?_).trans (hcover x hx)
      have hdist : dist ((x : ℂ) + (ε : ℂ) * Complex.I) (x : ℂ) = ε := by
        simp [dist_eq_norm, abs_of_nonneg hε.1]
      rw [hdist]; linarith [hε.2]
    have hdg : ‖deriv g ((x : ℂ) + (ε : ℂ) * Complex.I)‖ ≤ B_M / (r_z / 2) :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hrz)
        ((hg.mono hball).diffContOnCl_ball subset_rfl)
        fun z hz => hg_bd z (hball (Metric.sphere_subset_closedBall hz))
    have hgx := hg_bd _ (upPt_mem hcover hx (hε_Icc ε hε))
    calc ‖u' ε x‖ ≤ ‖((deriv φ x : ℝ) : ℂ)‖ * ‖g ((x : ℂ) + (ε : ℂ) * Complex.I)‖ +
          ‖(φ x : ℂ)‖ * ‖deriv g ((x : ℂ) + (ε : ℂ) * Complex.I)‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ P₁ * B_M + P₀ * (B_M / (r_z / 2)) := by
          rw [Complex.norm_real, Complex.norm_real]
          gcongr
          exacts [hP₁ x, hP₀ x]
      _ = Cd * B_M := by rw [hCd]; field_simp
  have hmaj : ∀ D, K + |lam| ≤ D → ∀ ε ∈ Set.Ioo 0 (r_z / 4), ∀ x, x ≠ lam →
      ‖u' ε x * Complex.log ((ε : ℂ) + ((lam - x : ℝ) : ℂ) * Complex.I)‖ ≤
        Cd * B_M * logMaj c₀ D (lam - x) := by
    intro D hD ε hε x hxl
    have hD0 : 0 ≤ D := by linarith [abs_nonneg lam]
    by_cases hx : x ∈ tsupport φ
    · have ht : |lam - x| ≤ D := by linarith [abs_sub lam x, habs x hx]
      have hlog := norm_log_rotated_le hε.1 (sub_ne_zero.2 hxl.symm)
      have hin : lam - x ∈ Set.Icc (-D) D := abs_le.1 ht
      rw [norm_mul, logMaj, Set.indicator_of_mem hin]
      refine mul_le_mul (hu'_bd ε ⟨hε.1.le, hε.2⟩ x hx) (hlog.trans ?_) (norm_nonneg _)
        (by positivity)
      rw [hc₀]; linarith [hε.2]
    · rw [hu'_zero ε x hx, zero_mul, norm_zero]
      exact mul_nonneg (by positivity) (logMaj_nonneg hc₀0 hD0 _)
  have hne_ae : ∀ᵐ x : ℝ, x ≠ lam := by simp [ae_iff, measure_singleton]
  have hparts : ∀ ε ∈ Set.Ioo 0 (r_z / 4),
      ∫ x : ℝ, (φ x : ℂ) * g ((x : ℂ) + (ε : ℂ) * Complex.I) /
          ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I)) =
        ∫ x : ℝ, u' ε x * Complex.log ((ε : ℂ) + ((lam - x : ℝ) : ℂ) * Complex.I) := fun ε hε =>
    cauchy_integral_by_parts (hu_deriv ε ⟨hε.1.le, hε.2⟩) (hu'_cont ε ⟨hε.1.le, hε.2⟩)
      (hsupp_of _ (hu_zero ε)) (hsupp_of _ (hu'_zero ε)) lam hε.1
  have hmaj_int : ∀ D, Integrable (fun x => Cd * B_M * logMaj c₀ D (lam - x)) := fun D =>
    ((integrable_logMaj c₀ D).comp_sub_left lam).const_mul _
  refine ⟨fun ε hε => ?_, ∫ x : ℝ, u' 0 x * Complex.log (((lam - x : ℝ) : ℂ) * Complex.I), ?_⟩
  · rcases le_or_gt |lam| (K + 1) with hlam | hlam
    · rw [hparts ε hε]
      calc ‖∫ x : ℝ, u' ε x * Complex.log ((ε : ℂ) + ((lam - x : ℝ) : ℂ) * Complex.I)‖
          ≤ ∫ x, Cd * B_M * logMaj c₀ (2 * K + 1) (lam - x) := by
            refine norm_integral_le_of_norm_le (hmaj_int _) ?_
            filter_upwards [hne_ae] with x hx using hmaj _ (by linarith) ε hε x hx
        _ = Cd * (∫ t, logMaj c₀ (2 * K + 1) t) * B_M := by
            rw [integral_const_mul, integral_sub_left_eq_self]; ring
        _ ≤ _ := by gcongr; linarith
    · calc ‖∫ x : ℝ, (φ x : ℂ) * g ((x : ℂ) + (ε : ℂ) * Complex.I) /
              ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))‖
          ≤ ∫ x, ‖φ x‖ * B_M := by
            refine norm_integral_le_of_norm_le (hφ_int.mul_const _)
              (Eventually.of_forall fun x => ?_)
            by_cases hx : x ∈ tsupport φ
            · have hre : |lam - x| ≤ ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I)‖ := by
                simpa using Complex.abs_re_le_norm ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))
              have hone : 1 ≤ ‖(lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I)‖ := by
                linarith [abs_sub_abs_le_abs_sub lam x, habs x hx]
              rw [norm_div, norm_mul, Complex.norm_real]
              refine (div_le_self (by positivity) hone).trans ?_
              gcongr
              exact hg_bd _ (upPt_mem hcover hx (hε_Icc ε ⟨hε.1.le, hε.2⟩))
            · simp [image_eq_zero_of_notMem_tsupport hx]
        _ = (∫ x, ‖φ x‖) * B_M := integral_mul_const _ _
        _ ≤ _ := by gcongr; linarith [mul_nonneg hCd0 hI₂]
  · have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (r_z / 4) :=
      Ioo_mem_nhdsGT (by positivity)
    refine Tendsto.congr' (hsmall.mono fun ε hε => (hparts ε hε).symm) ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => Cd * B_M * logMaj c₀ (K + |lam|) (lam - x)) ?_ ?_ (hmaj_int _) ?_
    · filter_upwards [hsmall] with ε hε
      have hlogc : Continuous fun x : ℝ =>
          Complex.log ((ε : ℂ) + ((lam - x : ℝ) : ℂ) * Complex.I) :=
        Continuous.clog (by fun_prop) fun x => Or.inl (by simpa using hε.1)
      exact ((hu'_cont ε ⟨hε.1.le, hε.2⟩).mul hlogc).aestronglyMeasurable
    · filter_upwards [hsmall] with ε hε
      filter_upwards [hne_ae] with x hx using hmaj _ le_rfl ε hε x hx
    · filter_upwards [hne_ae] with x hxl
      by_cases hx : x ∈ tsupport φ
      · have hin : Tendsto (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] 0)
            (𝓝 ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
          (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
        have hmem := upPt_mem hcover hx (ε := 0) ⟨le_rfl, hrz.le⟩
        have hg_lim := (hg.continuousOn.continuousAt (hU_open.mem_nhds hmem)).tendsto.comp hin
        have hdg_lim := (hdg_cont.continuousAt (hU_open.mem_nhds hmem)).tendsto.comp hin
        have hlog_in : Tendsto (fun ε : ℝ => (ε : ℂ) + ((lam - x : ℝ) : ℂ) * Complex.I) (𝓝[>] 0)
            (𝓝 (((lam - x : ℝ) : ℂ) * Complex.I)) := by
          refine (Continuous.tendsto' (by fun_prop) 0 _ ?_).mono_left nhdsWithin_le_nhds
          simp
        have hslit : ((lam - x : ℝ) : ℂ) * Complex.I ∈ Complex.slitPlane := by
          refine Or.inr ?_
          simpa [sub_eq_zero] using hxl.symm
        exact ((hg_lim.const_mul _).add (hdg_lim.const_mul _)).mul
          ((continuousAt_clog hslit).tendsto.comp hlog_in)
      · simp only [hu'_zero _ x hx, zero_mul]
        exact tendsto_const_nhds

private lemma norm_inv_cauchy_le (lam x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))⁻¹‖ ≤ ε⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ hε ?_
  have him := Complex.abs_im_le_norm ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))
  simpa [abs_of_pos hε] using him

private lemma cauchy_denom_ne_zero (lam x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I) ≠ 0 := fun h => by
  have him := congrArg Complex.im h
  simp [hε.ne'] at him

/-- Smearing a bounded, separately holomorphic function against `φ` and a bounded continuous
kernel gives a holomorphic function of the parameter. -/
private lemma differentiableOn_smeared (hφ : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hU_open : IsOpen U_z) (hcover : ∀ x ∈ tsupport φ, Metric.closedBall (x : ℂ) r_z ⊆ U_z)
    {S : Set ℂ} (hS : IsOpen S) {B_M Mk : ℝ} (N : ℂ → ℂ → ℂ)
    (hN_z : ∀ w ∈ S, DifferentiableOn ℂ (fun z => N z w) U_z)
    (hN_w : ∀ z ∈ U_z, DifferentiableOn ℂ (N z) S)
    (hN_bd : ∀ z ∈ U_z, ∀ w ∈ S, ‖N z w‖ ≤ B_M) {ε : ℝ} (hε : ε ∈ Set.Icc 0 r_z)
    (ker : ℝ → ℂ) (hker : Continuous ker) (hker_bd : ∀ x, ‖ker x‖ ≤ Mk) :
    DifferentiableOn ℂ
      (fun w => ∫ x : ℝ, (φ x : ℂ) * N ((x : ℂ) + (ε : ℂ) * Complex.I) w * ker x) S := by
  refine differentiableOn_integral_of_dominated volume hS
    (fun w x => (φ x : ℂ) * N ((x : ℂ) + (ε : ℂ) * Complex.I) w * ker x)
    (fun x => ‖φ x‖ * (B_M * Mk)) (fun w hw => ?_) (fun x => ?_)
    ((hφ.integrable_of_hasCompactSupport hφ_supp).norm.mul_const _)
    fun w hw => Eventually.of_forall fun x => ?_
  · exact ((continuous_weight_mul hφ hU_open hcover (hN_z w hw).continuousOn hε).mul
      hker).measurable
  · by_cases hx : x ∈ tsupport φ
    · exact ((hN_w _ (upPt_mem hcover hx hε)).const_mul _).mul_const _
    · simp only [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_mul]
      exact differentiableOn_const _
  · by_cases hx : x ∈ tsupport φ
    · have hbd := hN_bd _ (upPt_mem hcover hx hε) w hw
      rw [norm_mul, norm_mul, Complex.norm_real, mul_assoc]
      gcongr
      · exact (norm_nonneg _).trans hbd
      · exact hker_bd x
    · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Smeared Cauchy integrals at fixed height `ε > 0` are holomorphic in the parameter. -/
private lemma differentiableOn_smeared_cauchy (hφ : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hU_open : IsOpen U_z) (hcover : ∀ x ∈ tsupport φ, Metric.closedBall (x : ℂ) r_z ⊆ U_z)
    {S : Set ℂ} (hS : IsOpen S) {B_M : ℝ} (N : ℂ → ℂ → ℂ)
    (hN_z : ∀ w ∈ S, DifferentiableOn ℂ (fun z => N z w) U_z)
    (hN_w : ∀ z ∈ U_z, DifferentiableOn ℂ (N z) S)
    (hN_bd : ∀ z ∈ U_z, ∀ w ∈ S, ‖N z w‖ ≤ B_M) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (r_z / 4))
    (lam : ℝ) :
    DifferentiableOn ℂ (fun w => ∫ x : ℝ, (φ x : ℂ) * N ((x : ℂ) + (ε : ℂ) * Complex.I) w /
      ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))) S := by
  simp only [div_eq_mul_inv]
  refine differentiableOn_smeared hφ hφ_supp hU_open hcover hS N hN_z hN_w hN_bd
    ⟨hε.1.le, by linarith [hε.1, hε.2]⟩ _ ?_ fun x => norm_inv_cauchy_le lam x hε.1
  exact Continuous.inv₀ (by fun_prop) fun x => cauchy_denom_ne_zero lam x hε.1

end SmearedCauchy

/-! ### Main theorems -/

/-- Uniform `ε ↓ 0` boundary limit and separate angular strip holomorphy for a tested 1D Cauchy
integral with an analytic weight `M z w₁ w₂`:
for any compactly supported smooth test `φ : ℝ → ℝ`, open `U_z ⊆ ℂ` containing a uniform closed
disk of radius `r_z > 0` around every point of `tsupport φ`, angular strip half-width `δ > 0`,
and constant `B_M ≥ 0`:
there exists `C_φ ≥ 0` (depending only on `φ` and `r_z`) such that for EVERY `M : ℂ → ℂ → ℂ → ℂ`
holomorphic in `z ∈ U_z` and separately holomorphic in `w₁, w₂ ∈ complexStrip δ` with
`‖M z w₁ w₂‖ ≤ B_M` on `U_z × complexStrip δ × complexStrip δ`, there is a boundary limit
`L_M : ℝ → ℂ → ℂ → ℂ` satisfying:
1. Uniform bound `‖∫ x, φ x * M (x + iε) w₁ w₂ / (λ - (x + iε))‖ ≤ C_φ * B_M` for all `λ : ℝ`,
   `ε ∈ Set.Ioo 0 (r_z / 4)`, and `w₁, w₂ ∈ complexStrip δ`;
2. Convergence `Tendsto (fun ε => ∫ x, φ x * M (x + iε) w₁ w₂ / (λ - (x + iε))) (nhdsWithin 0 (Ioi 0)) (nhds (L_M λ w₁ w₂))`;
3. Separate holomorphy of `L_M λ` in `w₁, w₂ ∈ complexStrip δ` for every `λ : ℝ`. -/
theorem sec6_1d_cauchy_boundary_limit_and_holo
    (φ : ℝ → ℝ) (hφ_sm : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (U_z : Set ℂ) (hU_open : IsOpen U_z) (r_z : ℝ) (hrz : 0 < r_z)
    (hcover : ∀ x ∈ tsupport φ, Metric.closedBall (x : ℂ) r_z ⊆ U_z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C_φ : ℝ, 0 ≤ C_φ ∧
      ∀ (B_M : ℝ) (_ : 0 ≤ B_M) (M : ℂ → ℂ → ℂ → ℂ),
        (∀ w₁ ∈ complexStrip δ, ∀ w₂ ∈ complexStrip δ,
          DifferentiableOn ℂ (fun z => M z w₁ w₂) U_z) →
        (∀ z ∈ U_z, ∀ w₂ ∈ complexStrip δ,
          DifferentiableOn ℂ (fun w₁ => M z w₁ w₂) (complexStrip δ)) →
        (∀ z ∈ U_z, ∀ w₁ ∈ complexStrip δ,
          DifferentiableOn ℂ (fun w₂ => M z w₁ w₂) (complexStrip δ)) →
        (∀ z ∈ U_z, ∀ w₁ ∈ complexStrip δ, ∀ w₂ ∈ complexStrip δ,
          ‖M z w₁ w₂‖ ≤ B_M) →
        ∃ L_M : ℝ → ℂ → ℂ → ℂ,
          (∀ (lam : ℝ) (ε : ℝ), ε ∈ Set.Ioo 0 (r_z / 4) →
            ∀ w₁ ∈ complexStrip δ, ∀ w₂ ∈ complexStrip δ,
              ‖∫ x : ℝ, (φ x : ℂ) * M ((x : ℂ) + (ε : ℂ) * Complex.I) w₁ w₂ /
                ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))‖ ≤ C_φ * B_M) ∧
          (∀ (lam : ℝ), ∀ w₁ ∈ complexStrip δ, ∀ w₂ ∈ complexStrip δ,
            Tendsto (fun ε : ℝ => ∫ x : ℝ, (φ x : ℂ) * M ((x : ℂ) + (ε : ℂ) * Complex.I) w₁ w₂ /
              ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I)))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (L_M lam w₁ w₂))) ∧
          (∀ (lam : ℝ), ∀ w₁ ∈ complexStrip δ,
            DifferentiableOn ℂ (fun w₂ => L_M lam w₁ w₂) (complexStrip δ)) ∧
          (∀ (lam : ℝ), ∀ w₂ ∈ complexStrip δ,
            DifferentiableOn ℂ (fun w₁ => L_M lam w₁ w₂) (complexStrip δ)) := by
  have _ := hδ -- positivity of the strip width is not needed for the argument
  have hφ := hφ_sm.continuous
  have hstrip := isOpen_strip_half_width δ
  obtain ⟨C_φ, hC_φ, hsingle⟩ := cauchy_boundary_single hφ_sm hφ_supp hU_open hrz hcover
  refine ⟨C_φ, hC_φ, fun B_M hB M hM_z hM_w₁ hM_w₂ hM_bd => ?_⟩
  let smear : ℝ → ℝ → ℂ → ℂ → ℂ := fun lam ε w₁ w₂ =>
    ∫ x : ℝ, (φ x : ℂ) * M ((x : ℂ) + (ε : ℂ) * Complex.I) w₁ w₂ /
      ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))
  have hprops := fun (lam : ℝ) (w₁ : ℂ) (hw₁ : w₁ ∈ complexStrip δ) (w₂ : ℂ)
      (hw₂ : w₂ ∈ complexStrip δ) =>
    hsingle B_M (fun z => M z w₁ w₂) hB (hM_z w₁ hw₁ w₂ hw₂)
      (fun z hz => hM_bd z hz w₁ hw₁ w₂ hw₂) lam
  have hlim : ∀ (lam : ℝ), ∀ w₁ ∈ complexStrip δ, ∀ w₂ ∈ complexStrip δ,
      Tendsto (fun ε => smear lam ε w₁ w₂) (𝓝[>] 0)
        (𝓝 (limUnder (𝓝[>] 0) fun ε => smear lam ε w₁ w₂)) := fun lam w₁ hw₁ w₂ hw₂ =>
    tendsto_nhds_limUnder (hprops lam w₁ hw₁ w₂ hw₂).2
  refine ⟨fun lam w₁ w₂ => limUnder (𝓝[>] 0) fun ε => smear lam ε w₁ w₂,
    fun lam ε hε w₁ hw₁ w₂ hw₂ => (hprops lam w₁ hw₁ w₂ hw₂).1 ε hε, hlim,
    fun lam w₁ hw₁ => ?_, fun lam w₂ hw₂ => ?_⟩
  · exact differentiableOn_of_tendsto_right hstrip (by positivity : 0 < r_z / 4)
      (F := fun ε w₂ => smear lam ε w₁ w₂)
      (fun ε hε => differentiableOn_smeared_cauchy hφ hφ_supp hU_open hcover hstrip
        (fun z w₂ => M z w₁ w₂) (fun w₂ hw₂ => hM_z w₁ hw₁ w₂ hw₂) (fun z hz => hM_w₂ z hz w₁ hw₁)
        (fun z hz w₂ hw₂ => hM_bd z hz w₁ hw₁ w₂ hw₂) hε lam)
      (fun ε hε w₂ hw₂ => (hprops lam w₁ hw₁ w₂ hw₂).1 ε hε) (hlim lam w₁ hw₁)
  · exact differentiableOn_of_tendsto_right hstrip (by positivity : 0 < r_z / 4)
      (F := fun ε w₁ => smear lam ε w₁ w₂)
      (fun ε hε => differentiableOn_smeared_cauchy hφ hφ_supp hU_open hcover hstrip
        (fun z w₁ => M z w₁ w₂) (fun w₁ hw₁ => hM_z w₁ hw₁ w₂ hw₂) (fun z hz => hM_w₁ z hz w₂ hw₂)
        (fun z hz w₁ hw₁ => hM_bd z hz w₁ hw₁ w₂ hw₂) hε lam)
      (fun ε hε w₁ hw₁ => (hprops lam w₁ hw₁ w₂ hw₂).1 ε hε) fun w₁ hw₁ => hlim lam w₁ hw₁ w₂ hw₂

section TestedTerm

/-- Multiplying an `L¹` function by a measurable weight bounded by `K` costs a factor `K`. -/
private lemma bounded_weight_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {K A : ℝ}
    (hK : 0 ≤ K) {wt g : X → ℂ} (hwt : Measurable wt) (hwt_bd : ∀ x, ‖wt x‖ ≤ K)
    (hg : Integrable g μ) (hg_bd : ∫ x, ‖g x‖ ∂μ ≤ A) :
    Integrable (fun x => wt x * g x) μ ∧ ∫ x, ‖wt x * g x‖ ∂μ ≤ K * A := by
  have hint := hg.bdd_mul hwt.aestronglyMeasurable (Eventually.of_forall hwt_bd)
  refine ⟨hint, (integral_mono hint.norm (hg.norm.const_mul K) fun x => ?_).trans ?_⟩
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hwt_bd x) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hg_bd hK

variable {φ : ℝ → ℝ} {U_z : Set ℂ} {r_z : ℝ}

/-- One term of the tested polydisk series, in a single angular variable `w`: integrability,
uniform bound, existence of the boundary limit, and holomorphy in `w` at fixed height. -/
private lemma tested_term_properties (hφ_sm : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hU_open : IsOpen U_z) (hrz : 0 < r_z)
    (hcover : ∀ x ∈ tsupport φ, Metric.closedBall (x : ℂ) r_z ⊆ U_z) {Cφ : ℝ}
    (hsingle : ∀ (B_M : ℝ) (g : ℂ → ℂ), 0 ≤ B_M → DifferentiableOn ℂ g U_z →
      (∀ z ∈ U_z, ‖g z‖ ≤ B_M) → ∀ lam : ℝ,
      (∀ ε ∈ Set.Ioo 0 (r_z / 4),
        ‖∫ x : ℝ, (φ x : ℂ) * g ((x : ℂ) + (ε : ℂ) * Complex.I) /
          ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))‖ ≤ Cφ * B_M) ∧
      ∃ L : ℂ, Tendsto (fun ε : ℝ => ∫ x : ℝ, (φ x : ℂ) * g ((x : ℂ) + (ε : ℂ) * Complex.I) /
        ((lam : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))) (𝓝[>] 0) (𝓝 L))
    (hCφ : 0 ≤ Cφ) (μ_R : Measure Vec2) [SFinite μ_R] (μ_S : Measure (ℝ × Vec2)) [SFinite μ_S]
    {S : Set ℂ} (hS : IsOpen S) {K A : ℝ} (hK : 0 ≤ K) (V : ℂ → ℂ → Vec2 → ℂ)
    (hV_meas : ∀ w ∈ S, Measurable (fun p : ℂ × Vec2 => V p.1 w p.2))
    (hV_z : ∀ w ∈ S, ∀ P, DifferentiableOn ℂ (fun z => V z w P) U_z)
    (hV_w : ∀ z ∈ U_z, ∀ P, DifferentiableOn ℂ (fun w => V z w P) S)
    (hV_bd : ∀ z ∈ U_z, ∀ w ∈ S, ∀ P, ‖V z w P‖ ≤ K)
    (R : ℂ → Vec2 → ℂ) (hR_meas : Measurable (fun p : ℂ × Vec2 => R p.1 p.2))
    (hR_holo : ∀ᵐ P ∂μ_R, DifferentiableOn ℂ (fun z => R z P) U_z)
    (hR_bd : ∀ z ∈ U_z, Integrable (R z) μ_R ∧ ∫ P, ‖R z P‖ ∂μ_R ≤ A)
    (ν : ℝ × Vec2 → ℂ) (hν_meas : Measurable ν) (hν_int : Integrable ν μ_S)
    (hν_bd : ∫ q, ‖ν q‖ ∂μ_S ≤ A) :
    let summand : ℝ → ℂ → ℝ → ℂ := fun ε w x => (φ x : ℂ) *
      ((∫ P, V ((x : ℂ) + (ε : ℂ) * Complex.I) w P * R ((x : ℂ) + (ε : ℂ) * Complex.I) P ∂μ_R) +
        ∫ q, V ((x : ℂ) + (ε : ℂ) * Complex.I) w q.2 *
          (ν q / ((q.1 : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))) ∂μ_S)
    (∀ ε ∈ Set.Ioo 0 (r_z / 4), ∀ w ∈ S, Integrable (summand ε w) ∧
      ∫ x, ‖summand ε w x‖ ≤ (∫ x, ‖φ x‖) * (1 + ε⁻¹) * (K * A)) ∧
    (∀ ε ∈ Set.Ioo 0 (r_z / 4), ∀ w ∈ S,
      ‖∫ x, summand ε w x‖ ≤ ((∫ x, ‖φ x‖) + Cφ) * (K * A)) ∧
    (∀ w ∈ S, ∃ L : ℂ, Tendsto (fun ε => ∫ x, summand ε w x) (𝓝[>] 0) (𝓝 L)) ∧
    ∀ ε ∈ Set.Ioo 0 (r_z / 4), DifferentiableOn ℂ (fun w => ∫ x, summand ε w x) S := by
  intro summand
  have hφ := hφ_sm.continuous
  have hφ_int : Integrable (fun x => ‖φ x‖) := (hφ.integrable_of_hasCompactSupport hφ_supp).norm
  have hφ_zero : ∀ x ∉ tsupport φ, (φ x : ℂ) = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero]
  have hA : 0 ≤ A := (integral_nonneg fun _ => norm_nonneg _).trans hν_bd
  have hIoo : ∀ ε ∈ Set.Ioo 0 (r_z / 4), ε ∈ Set.Icc 0 r_z := fun ε hε =>
    ⟨hε.1.le, by linarith [hε.1, hε.2]⟩
  have hV_sec : ∀ z, ∀ w ∈ S, Measurable (V z w) := fun z w hw =>
    (hV_meas w hw).comp (measurable_const.prodMk measurable_id)
  let reg : ℂ → ℂ → ℂ := fun z w => ∫ P, V z w P * R z P ∂μ_R
  let cau : ℂ → ℂ → ℂ := fun z w => ∫ q, V z w q.2 * (ν q / ((q.1 : ℂ) - z)) ∂μ_S
  let inner : ℝ → ℂ → ℝ × Vec2 → ℂ := fun ε w q =>
    ∫ x : ℝ, (φ x : ℂ) * V ((x : ℂ) + (ε : ℂ) * Complex.I) w q.2 /
      ((q.1 : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))
  -- The regular part is separately holomorphic and bounded.
  have hreg_int : ∀ z ∈ U_z, ∀ w ∈ S, Integrable (fun P => V z w P * R z P) μ_R ∧
      ∫ P, ‖V z w P * R z P‖ ∂μ_R ≤ K * A := fun z hz w hw =>
    bounded_weight_integral hK (hV_sec z w hw) (hV_bd z hz w hw) (hR_bd z hz).1 (hR_bd z hz).2
  have hreg_bd : ∀ z ∈ U_z, ∀ w ∈ S, ‖reg z w‖ ≤ K * A := fun z hz w hw =>
    (norm_integral_le_integral_norm _).trans (hreg_int z hz w hw).2
  have hreg_z : ∀ w ∈ S, DifferentiableOn ℂ (fun z => reg z w) U_z := by
    intro w hw
    refine differentiableOn_integral_of_circle_meas μ_R hU_open (A := K * A)
      (fun z P => V z w P * R z P) (fun z₀ ε _ _ => ?_) ?_ (fun z hz => (hreg_int z hz w hw).1)
      fun z hz => (hreg_int z hz w hw).2
    · exact ((hV_meas w hw).mul hR_meas).comp
        (((continuous_circleMap z₀ ε).measurable.comp measurable_fst).prodMk measurable_snd)
    · filter_upwards [hR_holo] with P hP using (hV_z w hw P).mul hP
  have hreg_w : ∀ z ∈ U_z, DifferentiableOn ℂ (reg z) S := fun z hz =>
    differentiableOn_integral_of_dominated μ_R hS (fun w P => V z w P * R z P)
      (fun P => K * ‖R z P‖)
      (fun w hw => (hV_sec z w hw).mul (hR_meas.comp (measurable_const.prodMk measurable_id)))
      (fun P => (hV_w z hz P).mul_const _) ((hR_bd z hz).1.norm.const_mul K)
      fun w hw => Eventually.of_forall fun P => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hV_bd z hz w hw P) (norm_nonneg _)
  -- The Cauchy part at height `ε`.
  have hdens : ∀ (x : ℝ) (ε : ℝ), 0 < ε →
      Integrable (fun q => ν q / ((q.1 : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))) μ_S ∧
      ∫ q, ‖ν q / ((q.1 : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))‖ ∂μ_S ≤ ε⁻¹ * A := by
    intro x ε hε
    have h := bounded_weight_integral (μ := μ_S) (inv_nonneg.2 hε.le)
      (wt := fun q => ((q.1 : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))⁻¹) (by fun_prop)
      (fun q => norm_inv_cauchy_le q.1 x hε) hν_int hν_bd
    simpa only [div_eq_inv_mul] using h
  have hcau_bd : ∀ x ∈ tsupport φ, ∀ ε ∈ Set.Ioo 0 (r_z / 4), ∀ w ∈ S,
      ‖cau ((x : ℂ) + (ε : ℂ) * Complex.I) w‖ ≤ ε⁻¹ * (K * A) := by
    intro x hx ε hε w hw
    refine (norm_integral_le_integral_norm _).trans
      ((bounded_weight_integral hK ((hV_sec _ w hw).comp measurable_snd)
        (fun q => hV_bd _ (upPt_mem hcover hx (hIoo ε hε)) w hw q.2)
        (hdens x ε hε.1).1 (hdens x ε hε.1).2).2.trans (le_of_eq (by ring)))
  have hjoint_meas : ∀ (ε : ℝ), ∀ w ∈ S, Measurable (fun p : ℝ × (ℝ × Vec2) =>
      (φ p.1 : ℂ) * V ((p.1 : ℂ) + (ε : ℂ) * Complex.I) w p.2.2 /
        ((p.2.1 : ℂ) - ((p.1 : ℂ) + (ε : ℂ) * Complex.I))) := by
    intro ε w hw
    have hVm : Measurable (fun p : ℝ × (ℝ × Vec2) =>
        V ((p.1 : ℂ) + (ε : ℂ) * Complex.I) w p.2.2) :=
      (hV_meas w hw).comp (g := fun p : ℂ × Vec2 => V p.1 w p.2)
        (f := fun p : ℝ × (ℝ × Vec2) => ((p.1 : ℂ) + (ε : ℂ) * Complex.I, p.2.2)) (by fun_prop)
    have hφm : Measurable (fun p : ℝ × (ℝ × Vec2) => (φ p.1 : ℂ)) :=
      Complex.measurable_ofReal.comp (hφ.measurable.comp measurable_fst)
    exact (hφm.mul hVm).div (by fun_prop)
  have hjoint : ∀ ε ∈ Set.Ioo 0 (r_z / 4), ∀ w ∈ S, Integrable (Function.uncurry
      fun (x : ℝ) (q : ℝ × Vec2) => (φ x : ℂ) * V ((x : ℂ) + (ε : ℂ) * Complex.I) w q.2 /
        ((q.1 : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I)) * ν q) (volume.prod μ_S) := by
    intro ε hε w hw
    refine (hφ_int.mul_prod (hν_int.norm.const_mul (K * ε⁻¹))).mono'
      ((hjoint_meas ε w hw).mul (hν_meas.comp measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    obtain ⟨x, q⟩ := p
    simp only [Function.uncurry_apply_pair]
    by_cases hx : x ∈ tsupport φ
    · rw [norm_mul, div_eq_mul_inv, norm_mul, norm_mul, Complex.norm_real, mul_assoc (‖φ x‖),
        mul_assoc (‖φ x‖)]
      have hε0 := hε.1
      gcongr
      · exact hV_bd _ (upPt_mem hcover hx (hIoo ε hε)) w hw q.2
      · exact norm_inv_cauchy_le q.1 x hε.1
    · rw [hφ_zero x hx]
      simp only [zero_mul, zero_div, norm_zero]
      have hε0 := hε.1
      positivity
  have hcau_eq : ∀ (ε : ℝ) (w : ℂ) (x : ℝ), (φ x : ℂ) * cau ((x : ℂ) + (ε : ℂ) * Complex.I) w =
      ∫ q, (φ x : ℂ) * V ((x : ℂ) + (ε : ℂ) * Complex.I) w q.2 /
        ((q.1 : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I)) * ν q ∂μ_S := by
    intro ε w x
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun q => by ring)
  have hreg_x : ∀ ε ∈ Set.Icc 0 r_z, ∀ w ∈ S, Continuous (fun x : ℝ =>
      (φ x : ℂ) * reg ((x : ℂ) + (ε : ℂ) * Complex.I) w) := fun ε hε w hw =>
    continuous_weight_mul hφ hU_open hcover (hreg_z w hw).continuousOn hε
  have hreg_xint : ∀ ε ∈ Set.Icc 0 r_z, ∀ w ∈ S, Integrable (fun x : ℝ =>
      (φ x : ℂ) * reg ((x : ℂ) + (ε : ℂ) * Complex.I) w) := fun ε hε w hw =>
    (hreg_x ε hε w hw).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hφ_supp fun x hx => by rw [hφ_zero x hx, zero_mul])
  have hcau_xint : ∀ ε ∈ Set.Ioo 0 (r_z / 4), ∀ w ∈ S, Integrable (fun x : ℝ =>
      (φ x : ℂ) * cau ((x : ℂ) + (ε : ℂ) * Complex.I) w) := by
    intro ε hε w hw
    simp only [hcau_eq]
    exact (hjoint ε hε w hw).integral_prod_left
  -- Splitting the tested term, with the Cauchy part integrated first in `x`.
  have hsplit : ∀ ε ∈ Set.Ioo 0 (r_z / 4), ∀ w ∈ S, ∫ x, summand ε w x =
      (∫ x : ℝ, (φ x : ℂ) * reg ((x : ℂ) + (ε : ℂ) * Complex.I) w) +
        ∫ q, inner ε w q * ν q ∂μ_S := by
    intro ε hε w hw
    have hswap := integral_integral_swap (hjoint ε hε w hw)
    simp only [← hcau_eq, integral_mul_const] at hswap
    rw [← hswap, ← integral_add (hreg_xint ε (hIoo ε hε) w hw) (hcau_xint ε hε w hw)]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_add _ _ _)
  have hinner := fun (w : ℂ) (hw : w ∈ S) (q : ℝ × Vec2) =>
    hsingle K (fun z => V z w q.2) hK (hV_z w hw q.2) (fun z hz => hV_bd z hz w hw q.2) q.1
  have hinner_meas : ∀ (ε : ℝ), ∀ w ∈ S, Measurable (inner ε w) := fun ε w hw =>
    ((hjoint_meas ε w hw).comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hreg_pt : ∀ ε ∈ Set.Icc 0 r_z, ∀ w ∈ S, ∀ x : ℝ,
      ‖(φ x : ℂ) * reg ((x : ℂ) + (ε : ℂ) * Complex.I) w‖ ≤ ‖φ x‖ * (K * A) := by
    intro ε hε w hw x
    by_cases hx : x ∈ tsupport φ
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hreg_bd _ (upPt_mem hcover hx hε) w hw) (norm_nonneg _)
    · rw [hφ_zero x hx, zero_mul, norm_zero]; positivity
  have hinner_pt : ∀ ε ∈ Set.Ioo 0 (r_z / 4), ∀ w ∈ S, ∀ q,
      ‖inner ε w q * ν q‖ ≤ Cφ * K * ‖ν q‖ := fun ε hε w hw q => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hinner w hw q).1 ε hε) (norm_nonneg _)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (r_z / 4) := Ioo_mem_nhdsGT (by positivity)
  refine ⟨fun ε hε w hw => ?_, fun ε hε w hw => ?_, fun w hw => ?_, fun ε hε => ?_⟩
  · have hint : Integrable (summand ε w) :=
      ((hreg_xint ε (hIoo ε hε) w hw).add (hcau_xint ε hε w hw)).congr
        (Eventually.of_forall fun x => (mul_add _ _ _).symm)
    refine ⟨hint, ?_⟩
    rw [mul_assoc, ← integral_mul_const]
    refine integral_mono hint.norm (hφ_int.mul_const _) fun x => ?_
    have hε0 := hε.1
    by_cases hx : x ∈ tsupport φ
    · simp only [summand]
      rw [norm_mul, Complex.norm_real]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
      rw [add_mul, one_mul]
      exact add_le_add (hreg_bd _ (upPt_mem hcover hx (hIoo ε hε)) w hw) (hcau_bd x hx ε hε w hw)
    · simp only [summand]
      rw [hφ_zero x hx, zero_mul, norm_zero]; positivity
  · rw [hsplit ε hε w hw, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← integral_mul_const]
      exact norm_integral_le_of_norm_le (hφ_int.mul_const _)
        (Eventually.of_forall (hreg_pt ε (hIoo ε hε) w hw))
    · refine (norm_integral_le_of_norm_le (hν_int.norm.const_mul (Cφ * K))
        (Eventually.of_forall (hinner_pt ε hε w hw))).trans ?_
      rw [integral_const_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hν_bd (by positivity)
  · choose Lq hLq using fun q => (hinner w hw q).2
    refine ⟨(∫ x : ℝ, (φ x : ℂ) * reg ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) w) +
      ∫ q, Lq q * ν q ∂μ_S, ?_⟩
    refine Tendsto.congr' (hsmall.mono fun ε hε => (hsplit ε hε w hw).symm) (Tendsto.add ?_ ?_)
    · refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖ * (K * A))
        (hsmall.mono fun ε hε => (hreg_x ε (hIoo ε hε) w hw).aestronglyMeasurable)
        (hsmall.mono fun ε hε => Eventually.of_forall (hreg_pt ε (hIoo ε hε) w hw))
        (hφ_int.mul_const _) (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport φ
      · have hin : Tendsto (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] 0)
            (𝓝 ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
          (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
        have hmem := upPt_mem hcover hx (ε := 0) ⟨le_rfl, hrz.le⟩
        exact (((hreg_z w hw).continuousOn.continuousAt
          (hU_open.mem_nhds hmem)).tendsto.comp hin).const_mul _
      · simp only [hφ_zero x hx, zero_mul]
        exact tendsto_const_nhds
    · exact tendsto_integral_filter_of_dominated_convergence (fun q => Cφ * K * ‖ν q‖)
        (Eventually.of_forall fun ε => ((hinner_meas ε w hw).mul hν_meas).aestronglyMeasurable)
        (hsmall.mono fun ε hε => Eventually.of_forall (hinner_pt ε hε w hw))
        (hν_int.norm.const_mul _) (Eventually.of_forall fun q => (hLq q).mul_const _)
  · refine DifferentiableOn.congr (DifferentiableOn.add ?_ ?_) (hsplit ε hε)
    · have h := differentiableOn_smeared hφ hφ_supp hU_open hcover hS reg hreg_z hreg_w hreg_bd
        (hIoo ε hε) (fun _ => 1) continuous_const (Mk := 1) (fun _ => by simp)
      simpa only [mul_one] using h
    · refine differentiableOn_integral_of_dominated μ_S hS (fun w q => inner ε w q * ν q)
        (fun q => Cφ * K * ‖ν q‖) (fun w hw => (hinner_meas ε w hw).mul hν_meas) (fun q => ?_)
        (hν_int.norm.const_mul _) fun w hw => Eventually.of_forall (hinner_pt ε hε w hw)
      exact (differentiableOn_smeared_cauchy hφ hφ_supp hU_open hcover hS
        (fun z w => V z w q.2) (fun w hw => hV_z w hw q.2) (fun z hz => hV_w z hz q.2)
        (fun z hz w hw => hV_bd z hz w hw q.2) hε q.1).mul_const _

/-- The monomial `k₁^α₁ k₂^α₂ k'₁^α₃ k'₂^α₄`. -/
private abbrev monomial4 (α : ℕ × ℕ × ℕ × ℕ) (k k' : CVec2) : ℂ :=
  k.1 ^ α.1 * k.2 ^ α.2.1 * k'.1 ^ α.2.2.1 * k'.2 ^ α.2.2.2

private lemma norm_component_le_cnorm2 (k : CVec2) : ‖k.1‖ ≤ cnorm2 k ∧ ‖k.2‖ ≤ cnorm2 k := by
  unfold cnorm2
  constructor <;> refine Real.le_sqrt_of_sq_le ?_ <;> rw [Complex.sq_norm]
  · linarith [Complex.normSq_nonneg k.2]
  · linarith [Complex.normSq_nonneg k.1]

private lemma norm_monomial4_le {r₁ : ℝ} {k k' : CVec2} (hk : cnorm2 k ≤ r₁)
    (hk' : cnorm2 k' ≤ r₁) (α : ℕ × ℕ × ℕ × ℕ) : ‖monomial4 α k k'‖ ≤ r₁ ^ totalDeg α := by
  have hr₁ : 0 ≤ r₁ := (Real.sqrt_nonneg _).trans hk
  have hpow : ∀ (w : ℂ) (n : ℕ), ‖w‖ ≤ r₁ → ‖w‖ ^ n ≤ r₁ ^ n :=
    fun w n hw => pow_le_pow_left₀ (norm_nonneg w) hw n
  have hk₁ := hpow k.1 α.1 ((norm_component_le_cnorm2 k).1.trans hk)
  have hk₂ := hpow k.2 α.2.1 ((norm_component_le_cnorm2 k).2.trans hk)
  have hk₃ := hpow k'.1 α.2.2.1 ((norm_component_le_cnorm2 k').1.trans hk')
  have hk₄ := hpow k'.2 α.2.2.2 ((norm_component_le_cnorm2 k').2.trans hk')
  simp only [monomial4, totalDeg, norm_mul, norm_pow, pow_add]
  gcongr

end TestedTerm

/-- Tested boundary limit and separate angular strip holomorphy of a measure-valued polydisk
representation `(R_α, ν_α)` substituted at a varying boost `k_boot` agreeing with an upper-branch
holomorphic boost `k_up` on `U_z ∩ {z.im > 0}`:
proves angular strip holomorphy of the upper boundary for arbitrary finite spectral measures `μ_R, μ_S`. -/
theorem sec6_polydisk_boundary_limit_and_angular_holo
    (m B r_s rP₀ r₀ r₁ C δ r_z : ℝ)
    (hm : 0 < m) (hB : 2 * m < B) (hrs : 0 < r_s) (hrP : 0 < rP₀)
    (hr₁ : 0 < r₁) (hr₁_lt : r₁ < r₀) (hC : 0 ≤ C) (hδ : 0 < δ) (hrz : 0 < r_z)
    (μ_R : Measure Vec2) [IsFiniteMeasure μ_R]
    (μ_S : Measure (ℝ × Vec2)) [IsFiniteMeasure μ_S]
    (U_z : Set ℂ) (hU_open : IsOpen U_z) (hU_ball : U_z ⊆ Metric.ball ((2 * m : ℝ) : ℂ) r_s)
    (φ : ℝ → ℝ) (hφ_sm : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hcover : ∀ x ∈ tsupport φ, Metric.closedBall (x : ℂ) r_z ⊆ U_z)
    (χ : Vec2 → ℝ) (hχ_sm : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ ball2 rP₀)
    (k_boot k_up : ℂ → Vec2 → ℂ → CVec2)
    (hk_up_meas : ∀ w ∈ complexStrip δ, Measurable (fun p : ℂ × Vec2 => k_up p.1 p.2 w))
    (hk_up_z : ∀ P ∈ ball2 rP₀, ∀ w ∈ complexStrip δ,
      DifferentiableOn ℂ (fun z => (k_up z P w).1) U_z ∧
      DifferentiableOn ℂ (fun z => (k_up z P w).2) U_z)
    (hk_up_w : ∀ z ∈ U_z, ∀ P ∈ ball2 rP₀,
      DifferentiableOn ℂ (fun w => (k_up z P w).1) (complexStrip δ) ∧
      DifferentiableOn ℂ (fun w => (k_up z P w).2) (complexStrip δ))
    (hk_up_bd : ∀ z ∈ U_z, ∀ P ∈ ball2 rP₀, ∀ w ∈ complexStrip δ, cnorm2 (k_up z P w) ≤ r₁)
    (hk_agree : ∀ z ∈ U_z, 0 < z.im → ∀ P ∈ ball2 rP₀, ∀ θ : ℝ,
      k_boot z P (θ : ℂ) = k_up z P (θ : ℂ))
    (R : (ℕ × ℕ × ℕ × ℕ) → ℂ → Vec2 → ℂ)
    (hR_meas : ∀ α, Measurable (fun p : ℂ × Vec2 => R α p.1 p.2))
    (hR_holo : ∀ α, ∀ P ∈ ball2 rP₀, DifferentiableOn ℂ (fun z => R α z P) (Metric.ball ((2 * m : ℝ) : ℂ) r_s))
    (hR_bd : ∀ α, ∀ z ∈ Metric.ball ((2 * m : ℝ) : ℂ) r_s,
      IntegrableOn (R α z) (ball2 rP₀) μ_R ∧
      ∫ P in ball2 rP₀, ‖R α z P‖ ∂μ_R ≤ C * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ)))
    (ν : (ℕ × ℕ × ℕ × ℕ) → (ℝ × Vec2) → ℂ)
    (hν_meas : ∀ α, Measurable (ν α))
    (hν_bd : ∀ α,
      IntegrableOn (ν α) (Set.Icc (2 * m) B ×ˢ ball2 rP₀) μ_S ∧
      ∫ q in Set.Icc (2 * m) B ×ˢ ball2 rP₀, ‖ν α q‖ ∂μ_S ≤
        C * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) :
    let M : (ℕ × ℕ × ℕ × ℕ) → ℂ → ℂ → ℂ → Vec2 → ℂ := fun α w₁ w₂ z P =>
      (k_boot z P w₁).1 ^ α.1 * (k_boot z P w₁).2 ^ α.2.1 *
      (k_boot z P w₂).1 ^ α.2.2.1 * (k_boot z P w₂).2 ^ α.2.2.2
    let ATested : ℂ → ℂ → ℂ → ℂ := fun z w₁ w₂ =>
      ∑' α : ℕ × ℕ × ℕ × ℕ,
        ((∫ P : Vec2, (χ P : ℂ) * M α w₁ w₂ z P * R α z P ∂μ_R) +
         ∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2),
           (χ q.2 : ℂ) * M α w₁ w₂ z q.2 * ν α q / ((q.1 : ℂ) - z) ∂μ_S)
    ∃ bdLimit : ℂ → ℂ → ℂ,
      (∀ θ₁ θ₂ : ℝ,
        Tendsto (fun ε : ℝ => ∫ x : ℝ, (φ x : ℂ) * ATested ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (bdLimit (θ₁ : ℂ) (θ₂ : ℂ)))) ∧
      (∀ w₁ ∈ complexStrip δ, DifferentiableOn ℂ (bdLimit w₁) (complexStrip δ)) ∧
      (∀ w₂ ∈ complexStrip δ, DifferentiableOn ℂ (fun w₁ => bdLimit w₁ w₂) (complexStrip δ)) := by
  -- These sign conditions are part of the setting but are not needed for the argument.
  have _ := And.intro hm (And.intro hB (And.intro hrs hrP))
  intro M ATested
  have hr₀ : 0 < r₀ := hr₁.trans hr₁_lt
  have hstrip := isOpen_strip_half_width δ
  have hball_meas : MeasurableSet (ball2 rP₀) := by
    have hcont : Continuous norm2 := by unfold norm2 normSq2 dot2; fun_prop
    exact (isOpen_lt hcont continuous_const).measurableSet
  let S : Set (ℝ × Vec2) := Set.Icc (2 * m) B ×ˢ ball2 rP₀
  obtain ⟨C_φ, hC_φ, hsingle⟩ := cauchy_boundary_single hφ_sm hφ_supp hU_open hrz hcover
  obtain ⟨Mχ, hMχ⟩ := hχ_supp.exists_bound_of_continuous hχ_sm.continuous
  have hMχ₀ : 0 ≤ Mχ := (norm_nonneg _).trans (hMχ (0, 0))
  have hχ_zero : ∀ P ∉ ball2 rP₀, (χ P : ℂ) = 0 := fun P hP => by
    rw [image_eq_zero_of_notMem_tsupport fun hmem => hP (hχ_sub hmem), Complex.ofReal_zero]
  have hχ_meas : Measurable (fun P : Vec2 => (χ P : ℂ)) :=
    Complex.measurable_ofReal.comp hχ_sm.continuous.measurable
  -- The weight `χ` times the boosted monomial, extended by zero off the momentum disk.
  let V : (ℕ × ℕ × ℕ × ℕ) → ℂ → ℂ → ℂ → Vec2 → ℂ := fun α z w₁ w₂ P =>
    (χ P : ℂ) * monomial4 α (k_up z P w₁) (k_up z P w₂)
  have hV_zero : ∀ α z w₁ w₂, ∀ P ∉ ball2 rP₀, V α z w₁ w₂ P = 0 := fun α z w₁ w₂ P hP => by
    simp only [V, hχ_zero P hP, zero_mul]
  have hV_meas : ∀ α, ∀ w₁ ∈ complexStrip δ, ∀ w₂ ∈ complexStrip δ,
      Measurable (fun p : ℂ × Vec2 => V α p.1 w₁ w₂ p.2) := by
    intro α w₁ hw₁ w₂ hw₂
    have h₁ := hk_up_meas w₁ hw₁
    have h₂ := hk_up_meas w₂ hw₂
    have h₃ : Measurable (fun p : ℂ × Vec2 => (χ p.2 : ℂ)) := hχ_meas.comp measurable_snd
    simp only [V, monomial4]
    fun_prop
  have hV_z : ∀ α, ∀ w₁ ∈ complexStrip δ, ∀ w₂ ∈ complexStrip δ, ∀ P,
      DifferentiableOn ℂ (fun z => V α z w₁ w₂ P) U_z := by
    intro α w₁ hw₁ w₂ hw₂ P
    by_cases hP : P ∈ ball2 rP₀
    · have h₁ := hk_up_z P hP w₁ hw₁
      have h₂ := hk_up_z P hP w₂ hw₂
      exact (((h₁.1.pow _).mul (h₁.2.pow _)).mul (h₂.1.pow _)).mul (h₂.2.pow _) |>.const_mul _
    · simp only [hV_zero α _ w₁ w₂ P hP]; exact differentiableOn_const _
  have hV_w₁ : ∀ α, ∀ w₂, ∀ z ∈ U_z, ∀ P,
      DifferentiableOn ℂ (fun w₁ => V α z w₁ w₂ P) (complexStrip δ) := by
    intro α w₂ z hz P
    by_cases hP : P ∈ ball2 rP₀
    · have h₁ := hk_up_w z hz P hP
      exact ((((h₁.1.pow _).mul (h₁.2.pow _)).mul_const _).mul_const _).const_mul _
    · simp only [hV_zero α z _ w₂ P hP]; exact differentiableOn_const _
  have hV_w₂ : ∀ α, ∀ w₁, ∀ z ∈ U_z, ∀ P,
      DifferentiableOn ℂ (fun w₂ => V α z w₁ w₂ P) (complexStrip δ) := by
    intro α w₁ z hz P
    by_cases hP : P ∈ ball2 rP₀
    · have h₂ := hk_up_w z hz P hP
      exact (((h₂.1.pow _).const_mul _).mul (h₂.2.pow _)).const_mul _
    · simp only [hV_zero α z w₁ _ P hP]; exact differentiableOn_const _
  have hV_bd : ∀ α, ∀ z ∈ U_z, ∀ w₁ ∈ complexStrip δ, ∀ w₂ ∈ complexStrip δ, ∀ P,
      ‖V α z w₁ w₂ P‖ ≤ Mχ * r₁ ^ totalDeg α := by
    intro α z hz w₁ hw₁ w₂ hw₂ P
    by_cases hP : P ∈ ball2 rP₀
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hMχ P) (norm_monomial4_le (hk_up_bd z hz P hP w₁ hw₁)
        (hk_up_bd z hz P hP w₂ hw₂) α) (norm_nonneg _) hMχ₀
    · rw [hV_zero α z w₁ w₂ P hP, norm_zero]; positivity
  have hprops := fun (α : ℕ × ℕ × ℕ × ℕ) (W : ℂ → ℂ → Vec2 → ℂ) hW₁ hW₂ hW₃ hW₄ =>
    tested_term_properties hφ_sm hφ_supp hU_open hrz hcover hsingle hC_φ
      (μ_R.restrict (ball2 rP₀)) (μ_S.restrict S) hstrip
      (K := Mχ * r₁ ^ totalDeg α) (A := C * r₀ ^ (-(totalDeg α : ℝ))) (by positivity)
      W hW₁ hW₂ hW₃ hW₄ (R α) (hR_meas α)
      ((ae_restrict_mem hball_meas).mono fun P hP => (hR_holo α P hP).mono hU_ball)
      (fun z hz => hR_bd α z (hU_ball hz)) (ν α) (hν_meas α) (hν_bd α).1 (hν_bd α).2
  have hprops₁ := fun α w₂ (hw₂ : w₂ ∈ complexStrip δ) =>
    hprops α (fun z w₁ P => V α z w₁ w₂ P) (fun w₁ hw₁ => hV_meas α w₁ hw₁ w₂ hw₂)
      (fun w₁ hw₁ => hV_z α w₁ hw₁ w₂ hw₂) (hV_w₁ α w₂)
      fun z hz w₁ hw₁ => hV_bd α z hz w₁ hw₁ w₂ hw₂
  have hprops₂ := fun α w₁ (hw₁ : w₁ ∈ complexStrip δ) =>
    hprops α (fun z w₂ P => V α z w₁ w₂ P) (fun w₂ hw₂ => hV_meas α w₁ hw₁ w₂ hw₂)
      (fun w₂ hw₂ => hV_z α w₁ hw₁ w₂ hw₂) (hV_w₂ α w₁)
      fun z hz w₂ hw₂ => hV_bd α z hz w₁ hw₁ w₂ hw₂
  have hconst : ∀ α : ℕ × ℕ × ℕ × ℕ, Mχ * r₁ ^ totalDeg α * (C * r₀ ^ (-(totalDeg α : ℝ))) =
      Mχ * C * (r₁ / r₀) ^ totalDeg α := fun α => by
    rw [mul_assoc, pow_mul_rpow_neg_natCast hr₀, mul_assoc]
  -- The tested term of multi-index `α`, before and after integration in `x`.
  let summand : (ℕ × ℕ × ℕ × ℕ) → ℝ → ℂ → ℂ → ℝ → ℂ := fun α ε w₁ w₂ x => (φ x : ℂ) *
    ((∫ P in ball2 rP₀, V α ((x : ℂ) + (ε : ℂ) * Complex.I) w₁ w₂ P *
        R α ((x : ℂ) + (ε : ℂ) * Complex.I) P ∂μ_R) +
      ∫ q in S, V α ((x : ℂ) + (ε : ℂ) * Complex.I) w₁ w₂ q.2 *
        (ν α q / ((q.1 : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))) ∂μ_S)
  let term : (ℕ × ℕ × ℕ × ℕ) → ℝ → ℂ → ℂ → ℂ := fun α ε w₁ w₂ => ∫ x, summand α ε w₁ w₂ x
  let Cterm : ℝ := ((∫ x, ‖φ x‖) + C_φ) * (Mχ * C)
  have hI : 0 ≤ ∫ x, ‖φ x‖ := integral_nonneg fun _ => norm_nonneg _
  have hterm_bd : ∀ α, ∀ ε ∈ Set.Ioo 0 (r_z / 4), ∀ w₁ ∈ complexStrip δ, ∀ w₂ ∈ complexStrip δ,
      ‖term α ε w₁ w₂‖ ≤ Cterm * (r₁ / r₀) ^ totalDeg α := by
    intro α ε hε w₁ hw₁ w₂ hw₂
    refine ((hprops₁ α w₂ hw₂).2.1 ε hε w₁ hw₁).trans (le_of_eq ?_)
    rw [hconst α, ← mul_assoc]
  have hterm_lim : ∀ α w₁ w₂, w₁ ∈ complexStrip δ → w₂ ∈ complexStrip δ →
      Tendsto (fun ε => term α ε w₁ w₂) (𝓝[>] 0)
        (𝓝 (limUnder (𝓝[>] 0) fun ε => term α ε w₁ w₂)) := fun α w₁ w₂ hw₁ hw₂ =>
    tendsto_nhds_limUnder ((hprops₁ α w₂ hw₂).2.2.1 w₁ hw₁)
  obtain ⟨hlim, hholo₂, hholo₁⟩ := sec6_varying_boost_boundary_limit_and_holo δ (r_z / 4) r₀ r₁
    Cterm hδ (by positivity) hr₀ hr₁.le hr₁_lt (by positivity) term
    (fun α w₁ w₂ => limUnder (𝓝[>] 0) fun ε => term α ε w₁ w₂) hterm_lim
    (fun α w₂ hw₂ => differentiableOn_of_tendsto_right hstrip (by positivity : 0 < r_z / 4)
      (F := fun ε w₁ => term α ε w₁ w₂) (hprops₁ α w₂ hw₂).2.2.2
      (fun ε hε w₁ hw₁ => hterm_bd α ε hε w₁ hw₁ w₂ hw₂)
      fun w₁ hw₁ => hterm_lim α w₁ w₂ hw₁ hw₂)
    (fun α w₁ hw₁ => differentiableOn_of_tendsto_right hstrip (by positivity : 0 < r_z / 4)
      (F := fun ε w₂ => term α ε w₁ w₂) (hprops₂ α w₁ hw₁).2.2.2
      (fun ε hε w₂ hw₂ => hterm_bd α ε hε w₁ hw₁ w₂ hw₂)
      fun w₂ hw₂ => hterm_lim α w₁ w₂ hw₁ hw₂)
    hterm_bd
  refine ⟨_, fun θ₁ θ₂ => ?_, hholo₂, hholo₁⟩
  have hreal : ∀ θ : ℝ, (θ : ℂ) ∈ complexStrip δ := fun θ => by
    simpa [complexStrip] using hδ
  refine (hlim (θ₁ : ℂ) (hreal θ₁) (θ₂ : ℂ) (hreal θ₂)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < r_z / 4)] with ε hε
  have hε0 : 0 < ε := hε.1
  -- Interchanging the multi-index sum with the test integral at fixed height.
  have hswap := (hasSum_integral_of_summable_integral_norm
    (fun α => ((hprops₁ α θ₂ (hreal θ₂)).1 ε hε θ₁ (hreal θ₁)).1)
    ((summable_geometric_totalDeg (div_nonneg hr₁.le hr₀.le) ((div_lt_one hr₀).2 hr₁_lt)
      ((∫ x, ‖φ x‖) * (1 + ε⁻¹) * (Mχ * C))).of_nonneg_of_le
      (fun α => integral_nonneg fun _ => norm_nonneg _) fun α => by
        refine ((hprops₁ α θ₂ (hreal θ₂)).1 ε hε θ₁ (hreal θ₁)).2.trans (le_of_eq ?_)
        rw [hconst α, mul_assoc _ (Mχ * C)])).tsum_eq
  refine hswap.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  by_cases hx : x ∈ tsupport φ
  · have hz : (x : ℂ) + (ε : ℂ) * Complex.I ∈ U_z :=
      upPt_mem hcover hx ⟨hε.1.le, by linarith [hε.2]⟩
    have hz_im : 0 < ((x : ℂ) + (ε : ℂ) * Complex.I).im := by simpa using hε0
    simp only [ATested, tsum_mul_left]
    congr 1
    refine tsum_congr fun α => ?_
    congr 1
    · symm
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball2 rP₀)
        (fun P hP => by simp only [hχ_zero P hP, zero_mul])]
      refine setIntegral_congr_fun hball_meas fun P hP => ?_
      simp only [M, V, monomial4, hk_agree _ hz hz_im P hP]
    · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := S)
        (measurableSet_Icc.prod MeasurableSet.univ) (Set.prod_mono_right (Set.subset_univ _))
        (fun q hq => by
          simp only [hχ_zero q.2 fun hmem => hq.2 ⟨hq.1.1, hmem⟩, zero_mul, zero_div])]
      refine setIntegral_congr_fun (measurableSet_Icc.prod hball_meas) fun q hq => ?_
      simp only [M, V, monomial4, hk_agree _ hz hz_im q.2 hq.2, mul_div_assoc]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Uniqueness of coefficients for convergent 4-variable polydisk power series on `cnorm2 k < r₁`:
if two series with geometric coefficient bounds `‖a α‖, ‖b α‖ ≤ C * r₀ ^ (-|α|)` agree for all
`k, k' : CVec2` with `cnorm2 k < r₁` and `cnorm2 k' < r₁` (`0 < r₁ < r₀`), then `a = b`. -/
theorem sec6_power_series4_coeff_unique
    (r₀ r₁ C : ℝ) (hr₁ : 0 < r₁) (hr₁_lt : r₁ < r₀) (hC : 0 ≤ C)
    (a b : (ℕ × ℕ × ℕ × ℕ) → ℂ)
    (ha : ∀ α, ‖a α‖ ≤ C * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ)))
    (hb : ∀ α, ‖b α‖ ≤ C * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ)))
    (heq : ∀ k k' : CVec2, cnorm2 k < r₁ → cnorm2 k' < r₁ →
      (∑' α : ℕ × ℕ × ℕ × ℕ, k.1 ^ α.1 * k.2 ^ α.2.1 * k'.1 ^ α.2.2.1 * k'.2 ^ α.2.2.2 * a α) =
      (∑' α : ℕ × ℕ × ℕ × ℕ, k.1 ^ α.1 * k.2 ^ α.2.1 * k'.1 ^ α.2.2.1 * k'.2 ^ α.2.2.2 * b α)) :
    ∀ α : ℕ × ℕ × ℕ × ℕ, a α = b α := by
  have _ := hC
  have hr₀ : 0 < r₀ := hr₁.trans hr₁_lt
  set ρ : ℝ := r₁ / 2 with hρ_def
  have hρ : 0 < ρ := half_pos hr₁
  have hρ_lt : ρ < r₀ := (half_lt_self hr₁).trans hr₁_lt
  let wt₁ : ℕ → ℝ := fun n => ρ ^ n
  let wt₂ : ℕ × ℕ → ℝ := fun i => ρ ^ i.1 * wt₁ i.2
  let wt₃ : ℕ × ℕ × ℕ → ℝ := fun i => ρ ^ i.1 * wt₂ i.2
  have hsum_of : ∀ f : ℕ × ℕ × ℕ × ℕ → ℂ, (∀ α, ‖f α‖ ≤ C * r₀ ^ (-(totalDeg α : ℝ))) →
      Summable (fun α => ρ ^ α.1 * (wt₃ α.2 * ‖f α‖)) := by
    intro f hf
    refine (summable_geometric_totalDeg (div_nonneg hρ.le hr₀.le) ((div_lt_one hr₀).2 hρ_lt)
      C).of_nonneg_of_le (fun α => by positivity) fun α => ?_
    have hrw : ρ ^ α.1 * (wt₃ α.2 * ‖f α‖) = ρ ^ totalDeg α * ‖f α‖ := by
      simp only [wt₁, wt₂, wt₃, totalDeg, pow_add]; ring
    rw [hrw, ← pow_mul_rpow_neg_natCast hr₀]
    gcongr
    exact hf α
  let mon₁ : ℂ → ℕ → ℂ := fun z₄ n => z₄ ^ n
  let mon₂ : ℂ → ℂ → ℕ × ℕ → ℂ := fun z₃ z₄ i => z₃ ^ i.1 * mon₁ z₄ i.2
  let mon₃ : ℂ → ℂ → ℂ → ℕ × ℕ × ℕ → ℂ := fun z₂ z₃ z₄ i => z₂ ^ i.1 * mon₂ z₃ z₄ i.2
  have hmon₁ : ∀ z₄ : ℂ, ‖z₄‖ < ρ → ∀ i, ‖mon₁ z₄ i‖ ≤ wt₁ i := by
    intro z₄ h₄ i
    simp only [mon₁, wt₁, norm_pow]
    gcongr
  have hmon₂ : ∀ z₃ z₄ : ℂ, ‖z₃‖ < ρ → ‖z₄‖ < ρ → ∀ i, ‖mon₂ z₃ z₄ i‖ ≤ wt₂ i := by
    intro z₃ z₄ h₃ h₄ i
    simp only [mon₂, wt₂, norm_mul, norm_pow]
    gcongr
    exact hmon₁ z₄ h₄ i.2
  have hmon₃ : ∀ z₂ z₃ z₄ : ℂ, ‖z₂‖ < ρ → ‖z₃‖ < ρ → ‖z₄‖ < ρ →
      ∀ i, ‖mon₃ z₂ z₃ z₄ i‖ ≤ wt₃ i := by
    intro z₂ z₃ z₄ h₂ h₃ h₄ i
    simp only [mon₃, wt₃, norm_mul, norm_pow]
    gcongr
    exact hmon₂ z₃ z₄ h₃ h₄ i.2
  have hcnorm : ∀ z z' : ℂ, ‖z‖ < ρ → ‖z'‖ < ρ → cnorm2 (z, z') < r₁ := by
    intro z z' hz hz'
    unfold cnorm2
    rw [Real.sqrt_lt' hr₁, ← Complex.sq_norm, ← Complex.sq_norm]
    have h₁ : ‖z‖ ^ 2 < ρ ^ 2 := by gcongr
    have h₂ : ‖z'‖ ^ 2 < ρ ^ 2 := by gcongr
    have h₃ : r₁ ^ 2 = 4 * ρ ^ 2 := by rw [hρ_def]; ring
    nlinarith [sq_pos_of_pos hρ]
  let c : ℕ × ℕ × ℕ × ℕ → ℂ := fun α => a α - b α
  have hsummable : ∀ f : ℕ × ℕ × ℕ × ℕ → ℂ, (∀ α, ‖f α‖ ≤ C * r₀ ^ (-(totalDeg α : ℝ))) →
      ∀ z₁ z₂ z₃ z₄ : ℂ, ‖z₁‖ < ρ → ‖z₂‖ < ρ → ‖z₃‖ < ρ → ‖z₄‖ < ρ →
      Summable (fun α : ℕ × ℕ × ℕ × ℕ => z₁ ^ α.1 * (mon₃ z₂ z₃ z₄ α.2 * f α)) := by
    intro f hf z₁ z₂ z₃ z₄ h₁ h₂ h₃ h₄
    refine (hsum_of f hf).of_norm_bounded fun α => ?_
    rw [norm_mul, norm_mul, norm_pow]
    gcongr
    exact hmon₃ z₂ z₃ z₄ h₂ h₃ h₄ α.2
  have hzero : ∀ z₁ z₂ z₃ z₄ : ℂ, ‖z₁‖ < ρ → ‖z₂‖ < ρ → ‖z₃‖ < ρ → ‖z₄‖ < ρ →
      ∑' α : ℕ × ℕ × ℕ × ℕ, z₁ ^ α.1 * (mon₃ z₂ z₃ z₄ α.2 * c α) = 0 := by
    intro z₁ z₂ z₃ z₄ h₁ h₂ h₃ h₄
    have hab := heq (z₁, z₂) (z₃, z₄) (hcnorm _ _ h₁ h₂) (hcnorm _ _ h₃ h₄)
    have hrw : ∀ f : ℕ × ℕ × ℕ × ℕ → ℂ,
        ∑' α : ℕ × ℕ × ℕ × ℕ, z₁ ^ α.1 * z₂ ^ α.2.1 * z₃ ^ α.2.2.1 * z₄ ^ α.2.2.2 * f α =
        ∑' α : ℕ × ℕ × ℕ × ℕ, z₁ ^ α.1 * (mon₃ z₂ z₃ z₄ α.2 * f α) := fun f =>
      tsum_congr fun α => by simp only [mon₁, mon₂, mon₃]; ring
    simp only [hrw] at hab
    simp only [c, mul_sub]
    rw [(hsummable a ha z₁ z₂ z₃ z₄ h₁ h₂ h₃ h₄).tsum_sub
      (hsummable b hb z₁ z₂ z₃ z₄ h₁ h₂ h₃ h₄), hab, sub_self]
  have hsumc : Summable (fun α => ρ ^ α.1 * (wt₃ α.2 * ‖c α‖)) := by
    refine ((hsum_of a ha).add (hsum_of b hb)).of_nonneg_of_le (fun α => by positivity) fun α => ?_
    rw [← mul_add, ← mul_add]
    gcongr
    exact norm_sub_le _ _
  rintro ⟨n₁, n₂, n₃, n₄⟩
  have hsum₂ : Summable (fun i : ℕ × ℕ × ℕ => ρ ^ i.1 * (wt₂ i.2 * ‖c (n₁, i)‖)) :=
    ((summable_mul_left_iff (pow_pos hρ n₁).ne').1 (hsumc.prod_factor n₁)).congr fun i => by
      simp only [wt₃, mul_assoc]
  have hsum₃ : Summable (fun i : ℕ × ℕ => ρ ^ i.1 * (wt₁ i.2 * ‖c (n₁, n₂, i)‖)) :=
    ((summable_mul_left_iff (pow_pos hρ n₂).ne').1 (hsum₂.prod_factor n₂)).congr fun i => by
      simp only [wt₂, mul_assoc]
  have hsum₄ : Summable (fun i : ℕ => ρ ^ i * ‖c (n₁, n₂, n₃, i)‖) :=
    (summable_mul_left_iff (pow_pos hρ n₃).ne').1 (hsum₃.prod_factor n₃)
  have hstep₁ : ∀ z₂ z₃ z₄ : ℂ, ‖z₂‖ < ρ → ‖z₃‖ < ρ → ‖z₄‖ < ρ →
      ∑' i, mon₃ z₂ z₃ z₄ i * c (n₁, i) = 0 := fun z₂ z₃ z₄ h₂ h₃ h₄ =>
    tsum_slice_eq_zero hρ c (mon₃ z₂ z₃ z₄) wt₃ (hmon₃ z₂ z₃ z₄ h₂ h₃ h₄) hsumc
      (fun z₁ h₁ => hzero z₁ z₂ z₃ z₄ h₁ h₂ h₃ h₄) n₁
  have hstep₂ : ∀ z₃ z₄ : ℂ, ‖z₃‖ < ρ → ‖z₄‖ < ρ →
      ∑' i, mon₂ z₃ z₄ i * c (n₁, n₂, i) = 0 := fun z₃ z₄ h₃ h₄ =>
    tsum_slice_eq_zero hρ (fun i => c (n₁, i)) (mon₂ z₃ z₄) wt₂ (hmon₂ z₃ z₄ h₃ h₄) hsum₂
      (fun z₂ h₂ => by simpa only [mon₃, mul_assoc] using hstep₁ z₂ z₃ z₄ h₂ h₃ h₄) n₂
  have hstep₃ : ∀ z₄ : ℂ, ‖z₄‖ < ρ → ∑' i, mon₁ z₄ i * c (n₁, n₂, n₃, i) = 0 := fun z₄ h₄ =>
    tsum_slice_eq_zero hρ (fun i => c (n₁, n₂, i)) (mon₁ z₄) wt₁ (hmon₁ z₄ h₄) hsum₃
      (fun z₃ h₃ => by simpa only [mon₂, mul_assoc] using hstep₂ z₃ z₄ h₃ h₄) n₃
  exact sub_eq_zero.1 (coeff_eq_zero_of_tsum_eq_zero hρ (fun i => c (n₁, n₂, n₃, i)) hsum₄ hstep₃ n₄)

end
end IsingNontrivialScattering
