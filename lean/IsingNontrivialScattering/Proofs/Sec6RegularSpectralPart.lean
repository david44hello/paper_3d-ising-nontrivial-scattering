-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec6SlitAllAngles
public import IsingNontrivialScattering.Proofs.Sec6BoundaryCauchyHolo
import IsingNontrivialScattering.Proofs.Sec6Continuation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.4: Regular Spectral Remainder `R_Sα` on `μ_S` — Slit Holomorphy, Box Continuity, and Angular Boundary Limit -/

/-! ### Helper lemmas: `L¹` families, multi-index bounds and smeared boundary values -/

/-- A function reproduced by Cauchy's formula on every closed disk of an open set is holomorphic. -/
private lemma holo_of_cauchy_repr {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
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

section ParameterIntegrals

variable {X : Type*} [MeasurableSpace X]

/-- An `L¹`-bounded family of holomorphic functions, measurable in the integration variable, has a
holomorphic integral. No pointwise bound uniform in `x` is assumed. -/
private lemma holo_integral_of_L1_bound (μ : Measure X) [SFinite μ] {U : Set ℂ} (hU : IsOpen U)
    {A : ℝ} (f : ℂ → X → ℂ) (hmeas : ∀ z ∈ U, Measurable (f z))
    (hholo : ∀ x, DifferentiableOn ℂ (fun z => f z x) U)
    (hint : ∀ z ∈ U, Integrable (f z) μ) (hbd : ∀ z ∈ U, ∫ x, ‖f z x‖ ∂μ ≤ A) :
    DifferentiableOn ℂ (fun z => ∫ x, f z x ∂μ) U := by
  refine holo_of_cauchy_repr hU fun z₀ ε hε hsub => ?_
  have hmem : ∀ θ : ℝ, circleMap z₀ ε θ ∈ U := fun θ =>
    hsub (Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hε.le θ))
  have hjm : Measurable (fun t : ℝ × X => f (circleMap z₀ ε t.1) t.2) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (θ : ℝ) (x : X) => f (circleMap z₀ ε θ) x)
      (fun x => (hholo x).continuousOn.comp_continuous (continuous_circleMap z₀ ε) hmem)
      fun θ => (hmeas _ (hmem θ)).stronglyMeasurable).measurable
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
  have hker : Continuous (fun θ : ℝ => deriv (circleMap z₀ ε) θ * (circleMap z₀ ε θ - w)⁻¹) := by
    rw [funext (deriv_circleMap z₀ ε)]
    exact ((continuous_circleMap 0 ε).mul continuous_const).mul (continuous_circleMap_inv hw)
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
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [← ((hholo x).mono hsub).circleIntegral_sub_inv_smul hw]
        simp only [circleIntegral, smul_eq_mul, ← mul_assoc]
    _ = (2 * Real.pi * Complex.I : ℂ) • ∫ x, f w x ∂μ := integral_smul _ _

/-- Version of `holo_integral_of_L1_bound` over a measurable set, with holomorphy only there. -/
private lemma holo_setIntegral_of_L1_bound (μ : Measure X) [SFinite μ] {S : Set X}
    (hS : MeasurableSet S) {U : Set ℂ} (hU : IsOpen U) {A : ℝ} (f : ℂ → X → ℂ)
    (hmeas : ∀ z ∈ U, Measurable (f z))
    (hholo : ∀ x ∈ S, DifferentiableOn ℂ (fun z => f z x) U)
    (hint : ∀ z ∈ U, IntegrableOn (f z) S μ) (hbd : ∀ z ∈ U, ∫ x in S, ‖f z x‖ ∂μ ≤ A) :
    DifferentiableOn ℂ (fun z => ∫ x in S, f z x ∂μ) U := by
  simp only [← integral_indicator hS]
  refine holo_integral_of_L1_bound μ hU (A := A) (fun z => S.indicator (f z))
    (fun z hz => (hmeas z hz).indicator hS) (fun x => ?_)
    (fun z hz => (integrable_indicator_iff hS).2 (hint z hz)) fun z hz => ?_
  · by_cases hx : x ∈ S
    · simpa only [Set.indicator_of_mem hx] using hholo x hx
    · simp only [Set.indicator_of_notMem hx]; exact differentiableOn_const _
  · simp only [norm_indicator_eq_indicator_norm]
    rw [integral_indicator hS]
    exact hbd z hz

/-- Total degree of a multi-index in `ℕ⁴`. -/
private abbrev multiDeg (α : ℕ × ℕ × ℕ × ℕ) : ℕ := α.1 + α.2.1 + α.2.2.1 + α.2.2.2

/-- The monomial `k₁^α₁ k₂^α₂ k'₁^α₃ k'₂^α₄`. -/
private abbrev momentumMono (α : ℕ × ℕ × ℕ × ℕ) (k k' : CVec2) : ℂ :=
  k.1 ^ α.1 * k.2 ^ α.2.1 * k'.1 ^ α.2.2.1 * k'.2 ^ α.2.2.2

private lemma norm_coord_le_cnorm2 (k : CVec2) : ‖k.1‖ ≤ cnorm2 k ∧ ‖k.2‖ ≤ cnorm2 k := by
  unfold cnorm2
  constructor <;> refine Real.le_sqrt_of_sq_le ?_ <;> rw [Complex.sq_norm]
  · linarith [Complex.normSq_nonneg k.2]
  · linarith [Complex.normSq_nonneg k.1]

private lemma norm_momentumMono_le {r₁ : ℝ} {k k' : CVec2} (hk : cnorm2 k ≤ r₁)
    (hk' : cnorm2 k' ≤ r₁) (α : ℕ × ℕ × ℕ × ℕ) : ‖momentumMono α k k'‖ ≤ r₁ ^ multiDeg α := by
  have hr₁ : 0 ≤ r₁ := (Real.sqrt_nonneg _).trans hk
  have hpow : ∀ (w : ℂ) (n : ℕ), ‖w‖ ≤ r₁ → ‖w‖ ^ n ≤ r₁ ^ n :=
    fun w n hw => pow_le_pow_left₀ (norm_nonneg w) hw n
  have hk₁ := hpow k.1 α.1 ((norm_coord_le_cnorm2 k).1.trans hk)
  have hk₂ := hpow k.2 α.2.1 ((norm_coord_le_cnorm2 k).2.trans hk)
  have hk₃ := hpow k'.1 α.2.2.1 ((norm_coord_le_cnorm2 k').1.trans hk')
  have hk₄ := hpow k'.2 α.2.2.2 ((norm_coord_le_cnorm2 k').2.trans hk')
  simp only [momentumMono, multiDeg, norm_mul, norm_pow, pow_add]
  gcongr

/-- The geometric series `∑ K * x ^ |α|` over `ℕ⁴` converges for `0 ≤ x < 1`. -/
private lemma summable_geometric_multiDeg {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) (K : ℝ) :
    Summable (fun α : ℕ × ℕ × ℕ × ℕ => K * x ^ multiDeg α) := by
  have hg : Summable (fun n : ℕ => x ^ n) := summable_geometric_of_lt_one hx₀ hx₁
  have hg₀ : 0 ≤ fun n : ℕ => x ^ n := fun n => pow_nonneg hx₀ n
  have h₂ := hg.mul_of_nonneg hg hg₀ hg₀
  have h₂₀ : 0 ≤ fun p : ℕ × ℕ => x ^ p.1 * x ^ p.2 := fun p => mul_nonneg (hg₀ _) (hg₀ _)
  have h₃ := hg.mul_of_nonneg h₂ hg₀ h₂₀
  have h₃₀ : 0 ≤ fun p : ℕ × ℕ × ℕ => x ^ p.1 * (x ^ p.2.1 * x ^ p.2.2) :=
    fun p => mul_nonneg (hg₀ _) (h₂₀ p.2)
  refine ((hg.mul_of_nonneg h₃ hg₀ h₃₀).congr fun α => ?_).mul_left K
  simp only [multiDeg, pow_add, mul_assoc]

/-- Holomorphy and a uniform bound for a weighted polydisk series whose coefficients are controlled
only in total variation on `S`. The parameter `z` may be the energy or a boost angle. -/
private lemma tested_series_holo_and_bound (μ : Measure X) [SFinite μ] {S : Set X}
    (hS : MeasurableSet S) {U : Set ℂ} (hU : IsOpen U) {r₀ r₁ C Mc : ℝ} (hr₁ : 0 < r₁)
    (hr₁_lt : r₁ < r₀) (hMc : 0 ≤ Mc) (c : X → ℂ) (hc : Measurable c) (hc_bd : ∀ x, ‖c x‖ ≤ Mc)
    (κ₁ κ₂ : ℂ → X → CVec2)
    (hκ₁ : ∀ z ∈ U, Measurable (κ₁ z)) (hκ₂ : ∀ z ∈ U, Measurable (κ₂ z))
    (hκ₁_holo : ∀ x ∈ S, DifferentiableOn ℂ (fun z => (κ₁ z x).1) U ∧
      DifferentiableOn ℂ (fun z => (κ₁ z x).2) U)
    (hκ₂_holo : ∀ x ∈ S, DifferentiableOn ℂ (fun z => (κ₂ z x).1) U ∧
      DifferentiableOn ℂ (fun z => (κ₂ z x).2) U)
    (hκ₁_bd : ∀ x ∈ S, ∀ z ∈ U, cnorm2 (κ₁ z x) ≤ r₁)
    (hκ₂_bd : ∀ x ∈ S, ∀ z ∈ U, cnorm2 (κ₂ z x) ≤ r₁)
    (g : (ℕ × ℕ × ℕ × ℕ) → ℂ → X → ℂ) (hg_meas : ∀ α, ∀ z ∈ U, Measurable (g α z))
    (hg_holo : ∀ α, ∀ x ∈ S, DifferentiableOn ℂ (fun z => g α z x) U)
    (hg_bd : ∀ α, ∀ z ∈ U, IntegrableOn (g α z) S μ ∧
      ∫ x in S, ‖g α z x‖ ∂μ ≤ C * r₀ ^ (-(multiDeg α : ℝ))) :
    DifferentiableOn ℂ
      (fun z => ∑' α, ∫ x in S, c x * momentumMono α (κ₁ z x) (κ₂ z x) * g α z x ∂μ) U ∧
    ∀ z ∈ U, ‖∑' α, ∫ x in S, c x * momentumMono α (κ₁ z x) (κ₂ z x) * g α z x ∂μ‖ ≤
      ∑' α, Mc * C * (r₁ / r₀) ^ multiDeg α := by
  have hr₀ : 0 < r₀ := hr₁.trans hr₁_lt
  have hmeas : ∀ α, ∀ z ∈ U,
      Measurable (fun x => c x * momentumMono α (κ₁ z x) (κ₂ z x) * g α z x) := by
    intro α z hz
    have h₁ := hκ₁ z hz
    have h₂ := hκ₂ z hz
    have h₃ := hg_meas α z hz
    simp only [momentumMono]
    fun_prop
  have hterm : ∀ α, ∀ z ∈ U,
      IntegrableOn (fun x => c x * momentumMono α (κ₁ z x) (κ₂ z x) * g α z x) S μ ∧
      ∫ x in S, ‖c x * momentumMono α (κ₁ z x) (κ₂ z x) * g α z x‖ ∂μ ≤
        Mc * C * (r₁ / r₀) ^ multiDeg α := by
    intro α z hz
    obtain ⟨hg_int, hg_le⟩ := hg_bd α z hz
    have hbd : ∀ᵐ x ∂(μ.restrict S), ‖c x * momentumMono α (κ₁ z x) (κ₂ z x) * g α z x‖ ≤
        Mc * r₁ ^ multiDeg α * ‖g α z x‖ := by
      filter_upwards [ae_restrict_mem hS] with x hx
      rw [norm_mul, norm_mul]
      gcongr
      · exact hc_bd x
      · exact norm_momentumMono_le (hκ₁_bd x hx z hz) (hκ₂_bd x hx z hz) α
    have hdom := hg_int.norm.const_mul (Mc * r₁ ^ multiDeg α)
    have hint := hdom.mono' (hmeas α z hz).aestronglyMeasurable hbd
    refine ⟨hint, (integral_mono_ae hint.norm hdom hbd).trans ?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hg_le (by positivity)).trans (le_of_eq ?_)
    rw [Real.rpow_neg hr₀.le, Real.rpow_natCast, div_pow]
    ring
  have hnorm : ∀ α, ∀ z ∈ U,
      ‖∫ x in S, c x * momentumMono α (κ₁ z x) (κ₂ z x) * g α z x ∂μ‖ ≤
        Mc * C * (r₁ / r₀) ^ multiDeg α := fun α z hz =>
    (norm_integral_le_integral_norm _).trans (hterm α z hz).2
  have hsum := summable_geometric_multiDeg (div_nonneg hr₁.le hr₀.le)
    ((div_lt_one hr₀).2 hr₁_lt) (Mc * C)
  refine ⟨Complex.differentiableOn_tsum_of_summable_norm hsum (fun α => ?_) hU hnorm,
    fun z hz => tsum_of_norm_bounded hsum.hasSum fun α => hnorm α z hz⟩
  refine holo_setIntegral_of_L1_bound μ hS hU (A := Mc * C * (r₁ / r₀) ^ multiDeg α)
    (fun z x => c x * momentumMono α (κ₁ z x) (κ₂ z x) * g α z x) (hmeas α) (fun x hx => ?_)
    (fun z hz => (hterm α z hz).1) fun z hz => (hterm α z hz).2
  have h₁ := hκ₁_holo x hx
  have h₂ := hκ₂_holo x hx
  exact ((differentiableOn_const _).mul ((((h₁.1.pow _).mul (h₁.2.pow _)).mul
    (h₂.1.pow _)).mul (h₂.2.pow _))).mul (hg_holo α x hx)

end ParameterIntegrals

/-- The open disk `ball2 r` is measurable. -/
private lemma measurableSet_momentum_disk (r : ℝ) : MeasurableSet (ball2 r) := by
  have hcont : Continuous norm2 := by unfold norm2 normSq2 dot2; fun_prop
  exact (isOpen_lt hcont continuous_const).measurableSet

/-- The angular strip is open. -/
private lemma isOpen_angular_strip (δ : ℝ) : IsOpen (complexStrip δ) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

/-- The closed box of half-width `δ₀` lies in the disk of radius `2 δ₀`. -/
private lemma closed_box_mem_ball {E₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀) {x y : ℝ}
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

section SmearedBoundary

variable {φ : ℝ → ℝ} {U_z : Set ℂ} {r_z : ℝ}

private lemma shifted_mem (hcover : ∀ x ∈ tsupport φ, Metric.closedBall (x : ℂ) r_z ⊆ U_z)
    {x ε : ℝ} (hx : x ∈ tsupport φ) (hε : ε ∈ Set.Icc 0 r_z) :
    (x : ℂ) + (ε : ℂ) * Complex.I ∈ U_z := by
  refine hcover x hx ?_
  rw [mem_closedBall_iff_norm]
  simpa [abs_of_nonneg hε.1] using hε.2

/-- Smearing at height `ε ∈ [0, r_z]` gives a continuous integrand. -/
private lemma continuous_smeared (hφ : Continuous φ) (hU : IsOpen U_z)
    (hcover : ∀ x ∈ tsupport φ, Metric.closedBall (x : ℂ) r_z ⊆ U_z) {f : ℂ → ℂ}
    (hf : ContinuousOn f U_z) {ε : ℝ} (hε : ε ∈ Set.Icc 0 r_z) :
    Continuous (fun x : ℝ => (φ x : ℂ) * f ((x : ℂ) + (ε : ℂ) * Complex.I)) := by
  refine continuous_of_tsupport fun x hx => ?_
  have hx' : x ∈ tsupport φ := by
    refine closure_mono (Function.support_subset_iff'.2 fun t ht => ?_) hx
    simp [Function.notMem_support.1 ht]
  exact (Complex.continuous_ofReal.comp hφ).continuousAt.mul
    (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + (ε : ℂ) * Complex.I)
      (hf.continuousAt (hU.mem_nhds (shifted_mem hcover hx' hε))) (by fun_prop))

private lemma norm_smeared_le (hcover : ∀ x ∈ tsupport φ, Metric.closedBall (x : ℂ) r_z ⊆ U_z)
    {f : ℂ → ℂ} {K : ℝ} (hf : ∀ z ∈ U_z, ‖f z‖ ≤ K) {ε : ℝ}
    (hε : ε ∈ Set.Icc 0 r_z) (x : ℝ) :
    ‖(φ x : ℂ) * f ((x : ℂ) + (ε : ℂ) * Complex.I)‖ ≤ ‖φ x‖ * K := by
  by_cases hx : x ∈ tsupport φ
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hf _ (shifted_mem hcover hx hε)) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_mul, norm_zero, norm_zero,
      zero_mul]

/-- Boundary value of a bounded holomorphic function smeared against `φ`: the limit `ε ↓ 0` is the
smeared value on the real axis. -/
private lemma tendsto_smeared (hφ : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hU : IsOpen U_z) (hrz : 0 < r_z)
    (hcover : ∀ x ∈ tsupport φ, Metric.closedBall (x : ℂ) r_z ⊆ U_z) {f : ℂ → ℂ} {K : ℝ}
    (hf : ContinuousOn f U_z) (hf_bd : ∀ z ∈ U_z, ‖f z‖ ≤ K) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ, (φ x : ℂ) * f ((x : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, (φ x : ℂ) * f ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))) := by
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Icc 0 r_z :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hrz) Set.Ioo_subset_Icc_self
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖ * K)
    (hsmall.mono fun ε hε => (continuous_smeared hφ hU hcover hf hε).aestronglyMeasurable)
    (hsmall.mono fun ε hε => Eventually.of_forall (norm_smeared_le hcover hf_bd hε))
    ((hφ.integrable_of_hasCompactSupport hφ_supp).norm.mul_const K)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport φ
  · have hin : Tendsto (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] 0)
        (𝓝 ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have hmem := shifted_mem hcover hx (ε := 0) ⟨le_rfl, hrz.le⟩
    exact ((hf.continuousAt (hU.mem_nhds hmem)).tendsto.comp hin).const_mul _
  · simp only [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_mul]
    exact tendsto_const_nhds

/-- The smeared boundary value is holomorphic in an auxiliary parameter. -/
private lemma holo_smeared (hφ : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hU : IsOpen U_z) (hrz : 0 < r_z)
    (hcover : ∀ x ∈ tsupport φ, Metric.closedBall (x : ℂ) r_z ⊆ U_z) {W : Set ℂ} (hW : IsOpen W)
    {G : ℂ → ℂ → ℂ} {K : ℝ} (hG_z : ∀ w ∈ W, ContinuousOn (fun z => G z w) U_z)
    (hG_w : ∀ z ∈ U_z, DifferentiableOn ℂ (G z) W) (hG_bd : ∀ z ∈ U_z, ∀ w ∈ W, ‖G z w‖ ≤ K) :
    DifferentiableOn ℂ
      (fun w => ∫ x : ℝ, (φ x : ℂ) * G ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) w) W := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 r_z := ⟨le_rfl, hrz.le⟩
  have hdom : Integrable (fun x => ‖φ x‖ * K) :=
    (hφ.integrable_of_hasCompactSupport hφ_supp).norm.mul_const K
  have hcont := fun w (hw : w ∈ W) => continuous_smeared hφ hU hcover (hG_z w hw) h0
  have hle := fun w (hw : w ∈ W) =>
    norm_smeared_le hcover (f := fun z => G z w) (fun z hz => hG_bd z hz w hw) h0
  have hint := fun w (hw : w ∈ W) => hdom.mono' (hcont w hw).aestronglyMeasurable
    (Eventually.of_forall (hle w hw))
  refine holo_integral_of_L1_bound volume hW (A := ∫ x, ‖φ x‖ * K)
    (fun w x => (φ x : ℂ) * G ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) w)
    (fun w hw => (hcont w hw).measurable) (fun x => ?_) hint
    fun w hw => integral_mono (hint w hw).norm hdom (hle w hw)
  by_cases hx : x ∈ tsupport φ
  · exact (hG_w _ (shifted_mem hcover hx h0)).const_mul _
  · simp only [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_mul]
    exact differentiableOn_const _

end SmearedBoundary

/-- For the regular spectral remainder polydisk series `R_S α z q` integrated over
`Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2)` against a finite measure `μ_S` (the third component
produced by `Sec6PolydiskCoeffsFromLSZ`, with no Cauchy pole `1 / (q.1 - z)`), proves all three
properties needed to add directly to `Sec6SlitAllAngles` and `Sec6BoundaryCauchyHolo`:
1. `DifferentiableOn ℂ (A_reg χ · θ₁ θ₂) (slitDisk (2 * m) r_s)` for all real `θ₁, θ₂` and
   `χ ∈ C^∞_c(ball2 rP₀)`;
2. Local continuity on `[E₀ - δ₀, E₀ + δ₀] × [-δ₀, δ₀]` (via upper-branch `k_up` matching `k_boot`
   for `0 < z.im`), giving a continuous function `h_reg` agreeing with `A_reg` on the upper half-box;
3. For any `φ ∈ C^∞_c(ℝ)` with `∀ x ∈ tsupport φ, Metric.closedBall (x : ℂ) r_z ⊆ U_z`, an
   `ε ↓ 0` boundary limit `bdLimit_reg : ℂ → ℂ → ℂ` separately holomorphic on `complexStrip δ`. -/
theorem sec6_regular_spectral_part_slit_box_and_boundary
    (m B r_s rP₀ r₀ r₁ C : ℝ)
    (hm : 0 < m) (hB : 2 * m < B) (hrs : 0 < r_s) (hrP : 0 < rP₀)
    (hr₁ : 0 < r₁) (hr₁_lt : r₁ < r₀) (hC : 0 ≤ C)
    (μ_S : Measure (ℝ × Vec2)) [IsFiniteMeasure μ_S]
    (k_boot : ℂ → Vec2 → ℂ → CVec2)
    (hk_meas : ∀ θ : ℝ, Measurable (fun p : ℂ × Vec2 => k_boot p.1 p.2 (θ : ℂ)))
    (hk_holo : ∀ P ∈ ball2 rP₀, ∀ θ : ℝ,
      DifferentiableOn ℂ (fun z => (k_boot z P (θ : ℂ)).1) (slitDisk (2 * m) r_s) ∧
      DifferentiableOn ℂ (fun z => (k_boot z P (θ : ℂ)).2) (slitDisk (2 * m) r_s))
    (hk_bd : ∀ z ∈ slitDisk (2 * m) r_s, ∀ P ∈ ball2 rP₀, ∀ θ : ℝ,
      cnorm2 (k_boot z P (θ : ℂ)) ≤ r₁)
    (R_S : (ℕ × ℕ × ℕ × ℕ) → ℂ → (ℝ × Vec2) → ℂ)
    (hRS_meas : ∀ α, Measurable (fun p : ℂ × (ℝ × Vec2) => R_S α p.1 p.2))
    (hRS_holo : ∀ α, ∀ q ∈ Set.Icc (2 * m) B ×ˢ ball2 rP₀,
      DifferentiableOn ℂ (fun z => R_S α z q) (Metric.ball ((2 * m : ℝ) : ℂ) r_s))
    (hRS_bd : ∀ α, ∀ z ∈ Metric.ball ((2 * m : ℝ) : ℂ) r_s,
      IntegrableOn (R_S α z) (Set.Icc (2 * m) B ×ˢ ball2 rP₀) μ_S ∧
      ∫ q in Set.Icc (2 * m) B ×ˢ ball2 rP₀, ‖R_S α z q‖ ∂μ_S ≤
        C * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) :
    let M : (ℕ × ℕ × ℕ × ℕ) → ℂ → ℂ → ℂ → Vec2 → ℂ := fun α w₁ w₂ z P =>
      (k_boot z P w₁).1 ^ α.1 * (k_boot z P w₁).2 ^ α.2.1 *
      (k_boot z P w₂).1 ^ α.2.2.1 * (k_boot z P w₂).2 ^ α.2.2.2
    let A_reg : (Vec2 → ℝ) → ℂ → ℂ → ℂ → ℂ := fun χ z w₁ w₂ =>
      ∑' α : ℕ × ℕ × ℕ × ℕ,
        ∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2),
          (χ q.2 : ℂ) * M α w₁ w₂ z q.2 * R_S α z q ∂μ_S
    (∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
      ∀ θ₁ θ₂ : ℝ, DifferentiableOn ℂ (fun z => A_reg χ z (θ₁ : ℂ) (θ₂ : ℂ)) (slitDisk (2 * m) r_s)) ∧
    (∀ (E₀ δ₀ : ℝ), 0 < δ₀ →
      (∀ x ∈ Set.Icc (E₀ - δ₀) (E₀ + δ₀), ∀ y ∈ Set.Icc (-δ₀) δ₀,
        ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Metric.ball ((2 * m : ℝ) : ℂ) r_s) →
      ∀ k_up : ℂ → Vec2 → ℝ → CVec2,
        (∀ θ : ℝ, Measurable (fun p : ℂ × Vec2 => k_up p.1 p.2 θ)) →
        (∀ P ∈ ball2 rP₀, ∀ θ : ℝ,
          DifferentiableOn ℂ (fun z => (k_up z P θ).1) (Metric.ball (E₀ : ℂ) (2 * δ₀)) ∧
          DifferentiableOn ℂ (fun z => (k_up z P θ).2) (Metric.ball (E₀ : ℂ) (2 * δ₀)) ∧
          ∀ z ∈ Metric.ball (E₀ : ℂ) (2 * δ₀), cnorm2 (k_up z P θ) ≤ r₁) →
        (∀ P ∈ ball2 rP₀, ∀ θ : ℝ, ∀ z ∈ slitDisk (2 * m) r_s,
          z ∈ Metric.ball (E₀ : ℂ) (2 * δ₀) → 0 < z.im → k_boot z P (θ : ℂ) = k_up z P θ) →
        ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
        ∀ θ₁ θ₂ : ℝ,
          ∃ h_reg : ℂ → ℂ,
            ContinuousOn (fun p : ℝ × ℝ => h_reg ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
              (Set.Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Set.Icc (-δ₀) δ₀) ∧
            ∀ p ∈ Set.Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Set.Ioc 0 δ₀,
              A_reg χ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ) =
                h_reg ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ∧
    (∀ (δ r_z : ℝ), 0 < δ → 0 < r_z →
      ∀ (U_z : Set ℂ), IsOpen U_z → U_z ⊆ Metric.ball ((2 * m : ℝ) : ℂ) r_s →
      ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∀ x ∈ tsupport φ, Metric.closedBall (x : ℂ) r_z ⊆ U_z) →
      ∀ (χ : Vec2 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
      ∀ k_up : ℂ → Vec2 → ℂ → CVec2,
        (∀ w ∈ complexStrip δ, Measurable (fun p : ℂ × Vec2 => k_up p.1 p.2 w)) →
        (∀ P ∈ ball2 rP₀, ∀ w ∈ complexStrip δ,
          DifferentiableOn ℂ (fun z => (k_up z P w).1) U_z ∧
          DifferentiableOn ℂ (fun z => (k_up z P w).2) U_z) →
        (∀ z ∈ U_z, ∀ P ∈ ball2 rP₀,
          DifferentiableOn ℂ (fun w => (k_up z P w).1) (complexStrip δ) ∧
          DifferentiableOn ℂ (fun w => (k_up z P w).2) (complexStrip δ)) →
        (∀ z ∈ U_z, ∀ P ∈ ball2 rP₀, ∀ w ∈ complexStrip δ, cnorm2 (k_up z P w) ≤ r₁) →
        (∀ z ∈ U_z, 0 < z.im → ∀ P ∈ ball2 rP₀, ∀ θ : ℝ,
          k_boot z P (θ : ℂ) = k_up z P (θ : ℂ)) →
        ∃ bdLimit_reg : ℂ → ℂ → ℂ,
          (∀ θ₁ θ₂ : ℝ,
            Tendsto (fun ε : ℝ => ∫ x : ℝ, (φ x : ℂ) * A_reg χ ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (bdLimit_reg (θ₁ : ℂ) (θ₂ : ℂ)))) ∧
          (∀ w₁ ∈ complexStrip δ, DifferentiableOn ℂ (bdLimit_reg w₁) (complexStrip δ)) ∧
          (∀ w₂ ∈ complexStrip δ, DifferentiableOn ℂ (fun w₁ => bdLimit_reg w₁ w₂) (complexStrip δ))) := by
  -- These sign and position conditions are part of the setting but are not used by the argument.
  have _ := And.intro hm (And.intro hB (And.intro hrs (And.intro hrP hC)))
  intro M A_reg
  have hr₀ : 0 < r₀ := hr₁.trans hr₁_lt
  let S : Set (ℝ × Vec2) := Set.Icc (2 * m) B ×ˢ ball2 rP₀
  have hS : MeasurableSet S := measurableSet_Icc.prod (measurableSet_momentum_disk rP₀)
  have hχ_bdd : ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∃ Mχ : ℝ, 0 ≤ Mχ ∧ ∀ q : ℝ × Vec2, ‖(χ q.2 : ℂ)‖ ≤ Mχ := by
    intro χ hχ hχc
    obtain ⟨Mχ, hMχ⟩ := hχc.exists_bound_of_continuous hχ.continuous
    exact ⟨Mχ, (norm_nonneg _).trans (hMχ (0, 0)), fun q => by
      rw [Complex.norm_real]; exact hMχ q.2⟩
  have hχ_meas : ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → Measurable (fun q : ℝ × Vec2 => (χ q.2 : ℂ)) :=
    fun χ hχ => Complex.measurable_ofReal.comp (hχ.continuous.measurable.comp measurable_snd)
  have hRS_sec : ∀ α z, Measurable (R_S α z) := fun α z =>
    (hRS_meas α).comp (measurable_const.prodMk measurable_id)
  have hslit : slitDisk (2 * m) r_s ⊆ Metric.ball ((2 * m : ℝ) : ℂ) r_s := fun z hz => hz.1
  -- The tested series only sees the momentum disk, where the boost may be replaced by any branch
  -- agreeing with it.
  have hreduce : ∀ χ : Vec2 → ℝ, tsupport χ ⊆ ball2 rP₀ → ∀ (z w₁ w₂ : ℂ) (κ₁ κ₂ : Vec2 → CVec2),
      (∀ P ∈ ball2 rP₀, k_boot z P w₁ = κ₁ P) → (∀ P ∈ ball2 rP₀, k_boot z P w₂ = κ₂ P) →
      A_reg χ z w₁ w₂ = ∑' α, ∫ q in S,
        (χ q.2 : ℂ) * momentumMono α (κ₁ q.2) (κ₂ q.2) * R_S α z q ∂μ_S := by
    intro χ hχs z w₁ w₂ κ₁ κ₂ h₁ h₂
    refine tsum_congr fun α => ?_
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := S)
      (measurableSet_Icc.prod MeasurableSet.univ) (Set.prod_mono_right (Set.subset_univ _))
      (fun q hq => by
        rw [image_eq_zero_of_notMem_tsupport fun hmem => hq.2 ⟨hq.1.1, hχs hmem⟩,
          Complex.ofReal_zero, zero_mul, zero_mul])]
    refine setIntegral_congr_fun hS fun q hq => ?_
    simp only [M, momentumMono, h₁ q.2 hq.2, h₂ q.2 hq.2]
  refine ⟨?_, ?_, ?_⟩
  · -- Holomorphy on the slit disk.
    intro χ hχ hχc hχs θ₁ θ₂
    obtain ⟨Mχ, hMχ₀, hMχ⟩ := hχ_bdd χ hχ hχc
    refine (tested_series_holo_and_bound μ_S hS (Proofs.isOpen_slitDisk (2 * m) r_s) hr₁ hr₁_lt
      hMχ₀ (fun q => (χ q.2 : ℂ)) (hχ_meas χ hχ) hMχ
      (fun z q => k_boot z q.2 θ₁) (fun z q => k_boot z q.2 θ₂)
      (fun z _ => (hk_meas θ₁).comp (measurable_const.prodMk measurable_snd))
      (fun z _ => (hk_meas θ₂).comp (measurable_const.prodMk measurable_snd))
      (fun q hq => hk_holo q.2 hq.2 θ₁) (fun q hq => hk_holo q.2 hq.2 θ₂)
      (fun q hq z hz => hk_bd z hz q.2 hq.2 θ₁) (fun q hq z hz => hk_bd z hz q.2 hq.2 θ₂)
      R_S (fun α z _ => hRS_sec α z) (fun α q hq => (hRS_holo α q hq).mono hslit)
      (fun α z hz => hRS_bd α z (hslit hz))).1.congr fun z _ => ?_
    exact hreduce χ hχs z θ₁ θ₂ (fun P => k_boot z P θ₁) (fun P => k_boot z P θ₂)
      (fun _ _ => rfl) fun _ _ => rfl
  · -- Continuity up to and across the cut on a closed box.
    intro E₀ δ₀ hδ₀ hbox k_up hup_meas hup hagree χ hχ hχc hχs θ₁ θ₂
    obtain ⟨Mχ, hMχ₀, hMχ⟩ := hχ_bdd χ hχ hχc
    have hholo := (tested_series_holo_and_bound μ_S hS
      (U := Metric.ball ((2 * m : ℝ) : ℂ) r_s ∩ Metric.ball (E₀ : ℂ) (2 * δ₀))
      (Metric.isOpen_ball.inter Metric.isOpen_ball) hr₁ hr₁_lt
      hMχ₀ (fun q => (χ q.2 : ℂ)) (hχ_meas χ hχ) hMχ
      (fun z q => k_up z q.2 θ₁) (fun z q => k_up z q.2 θ₂)
      (fun z _ => (hup_meas θ₁).comp (measurable_const.prodMk measurable_snd))
      (fun z _ => (hup_meas θ₂).comp (measurable_const.prodMk measurable_snd))
      (fun q hq => ⟨(hup q.2 hq.2 θ₁).1.mono Set.inter_subset_right,
        (hup q.2 hq.2 θ₁).2.1.mono Set.inter_subset_right⟩)
      (fun q hq => ⟨(hup q.2 hq.2 θ₂).1.mono Set.inter_subset_right,
        (hup q.2 hq.2 θ₂).2.1.mono Set.inter_subset_right⟩)
      (fun q hq z hz => (hup q.2 hq.2 θ₁).2.2 z hz.2)
      (fun q hq z hz => (hup q.2 hq.2 θ₂).2.2 z hz.2)
      R_S (fun α z _ => hRS_sec α z) (fun α q hq => (hRS_holo α q hq).mono Set.inter_subset_left)
      (fun α z hz => hRS_bd α z hz.1)).1
    have hz_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
    refine ⟨fun z => ∑' α, ∫ q in S, (χ q.2 : ℂ) *
        momentumMono α (k_up z q.2 θ₁) (k_up z q.2 θ₂) * R_S α z q ∂μ_S,
      hholo.continuousOn.comp hz_cont.continuousOn fun p hp =>
        ⟨hbox p.1 hp.1 p.2 hp.2, closed_box_mem_ball hδ₀ hp.1 hp.2⟩, fun p hp => ?_⟩
    have hy : p.2 ∈ Set.Icc (-δ₀) δ₀ := ⟨by linarith [hp.2.1], hp.2.2⟩
    have hz_pos : 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im := by simpa using hp.2.1
    have hz_V := closed_box_mem_ball hδ₀ hp.1 hy
    have hz_slit : (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ slitDisk (2 * m) r_s :=
      ⟨hbox p.1 hp.1 p.2 hy, fun hcut => hz_pos.ne' hcut.1⟩
    exact hreduce χ hχs _ θ₁ θ₂ (fun P => k_up _ P θ₁) (fun P => k_up _ P θ₂)
      (fun P hP => hagree P hP θ₁ _ hz_slit hz_V hz_pos)
      fun P hP => hagree P hP θ₂ _ hz_slit hz_V hz_pos
  · -- Boundary limit and separate holomorphy in the angles.
    intro δ r_z hδ hrz U_z hU_open hU_ball φ hφ hφc hcover χ hχ hχc hχs k_up hup_meas hup_z hup_w
      hup_bd hagree
    obtain ⟨Mχ, hMχ₀, hMχ⟩ := hχ_bdd χ hχ hχc
    have hstrip := isOpen_angular_strip δ
    have hup_sec : ∀ (z : ℂ), ∀ w ∈ complexStrip δ,
        Measurable (fun q : ℝ × Vec2 => k_up z q.2 w) := fun z w hw =>
      (hup_meas w hw).comp (measurable_const.prodMk measurable_snd)
    let G : ℂ → ℂ → ℂ → ℂ := fun z w₁ w₂ => ∑' α, ∫ q in S,
      (χ q.2 : ℂ) * momentumMono α (k_up z q.2 w₁) (k_up z q.2 w₂) * R_S α z q ∂μ_S
    let K : ℝ := ∑' α : ℕ × ℕ × ℕ × ℕ, Mχ * C * (r₁ / r₀) ^ multiDeg α
    have hG_z : ∀ w₁ ∈ complexStrip δ, ∀ w₂ ∈ complexStrip δ,
        DifferentiableOn ℂ (fun z => G z w₁ w₂) U_z ∧ ∀ z ∈ U_z, ‖G z w₁ w₂‖ ≤ K :=
      fun w₁ hw₁ w₂ hw₂ => tested_series_holo_and_bound μ_S hS hU_open hr₁ hr₁_lt
        hMχ₀ (fun q => (χ q.2 : ℂ)) (hχ_meas χ hχ) hMχ
        (fun z q => k_up z q.2 w₁) (fun z q => k_up z q.2 w₂)
        (fun z _ => hup_sec z w₁ hw₁) (fun z _ => hup_sec z w₂ hw₂)
        (fun q hq => hup_z q.2 hq.2 w₁ hw₁) (fun q hq => hup_z q.2 hq.2 w₂ hw₂)
        (fun q hq z hz => hup_bd z hz q.2 hq.2 w₁ hw₁)
        (fun q hq z hz => hup_bd z hz q.2 hq.2 w₂ hw₂)
        R_S (fun α z _ => hRS_sec α z) (fun α q hq => (hRS_holo α q hq).mono hU_ball)
        fun α z hz => hRS_bd α z (hU_ball hz)
    have hG_w₁ : ∀ w₂ ∈ complexStrip δ, ∀ z ∈ U_z,
        DifferentiableOn ℂ (fun w₁ => G z w₁ w₂) (complexStrip δ) :=
      fun w₂ hw₂ z hz => (tested_series_holo_and_bound μ_S hS hstrip hr₁ hr₁_lt
        hMχ₀ (fun q => (χ q.2 : ℂ)) (hχ_meas χ hχ) hMχ
        (fun w₁ q => k_up z q.2 w₁) (fun _ q => k_up z q.2 w₂)
        (fun w₁ hw₁ => hup_sec z w₁ hw₁) (fun _ _ => hup_sec z w₂ hw₂)
        (fun q hq => hup_w z hz q.2 hq.2)
        (fun q _ => ⟨differentiableOn_const _, differentiableOn_const _⟩)
        (fun q hq w₁ hw₁ => hup_bd z hz q.2 hq.2 w₁ hw₁)
        (fun q hq _ _ => hup_bd z hz q.2 hq.2 w₂ hw₂)
        (fun α _ q => R_S α z q) (fun α _ _ => hRS_sec α z)
        (fun α q _ => differentiableOn_const _)
        fun α _ _ => hRS_bd α z (hU_ball hz)).1
    have hG_w₂ : ∀ w₁ ∈ complexStrip δ, ∀ z ∈ U_z,
        DifferentiableOn ℂ (fun w₂ => G z w₁ w₂) (complexStrip δ) :=
      fun w₁ hw₁ z hz => (tested_series_holo_and_bound μ_S hS hstrip hr₁ hr₁_lt
        hMχ₀ (fun q => (χ q.2 : ℂ)) (hχ_meas χ hχ) hMχ
        (fun _ q => k_up z q.2 w₁) (fun w₂ q => k_up z q.2 w₂)
        (fun _ _ => hup_sec z w₁ hw₁) (fun w₂ hw₂ => hup_sec z w₂ hw₂)
        (fun q _ => ⟨differentiableOn_const _, differentiableOn_const _⟩)
        (fun q hq => hup_w z hz q.2 hq.2)
        (fun q hq _ _ => hup_bd z hz q.2 hq.2 w₁ hw₁)
        (fun q hq w₂ hw₂ => hup_bd z hz q.2 hq.2 w₂ hw₂)
        (fun α _ q => R_S α z q) (fun α _ _ => hRS_sec α z)
        (fun α q _ => differentiableOn_const _)
        fun α _ _ => hRS_bd α z (hU_ball hz)).1
    refine ⟨fun w₁ w₂ => ∫ x : ℝ, (φ x : ℂ) * G ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) w₁ w₂,
      fun θ₁ θ₂ => ?_, fun w₁ hw₁ => ?_, fun w₂ hw₂ => ?_⟩
    · have hreal : ∀ θ : ℝ, (θ : ℂ) ∈ complexStrip δ := fun θ => by
        simpa [complexStrip] using hδ
      obtain ⟨hdiff, hbd⟩ := hG_z θ₁ (hreal θ₁) θ₂ (hreal θ₂)
      refine (tendsto_smeared hφ.continuous hφc hU_open hrz hcover hdiff.continuousOn hbd).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hrz] with ε hε
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport φ
      · have hz := shifted_mem hcover hx (Set.Ioo_subset_Icc_self hε)
        have hz_im : 0 < ((x : ℂ) + (ε : ℂ) * Complex.I).im := by simpa using hε.1
        dsimp only
        rw [hreduce χ hχs _ θ₁ θ₂ (fun P => k_up _ P θ₁) (fun P => k_up _ P θ₂)
          (fun P hP => hagree _ hz hz_im P hP θ₁) fun P hP => hagree _ hz hz_im P hP θ₂]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · exact holo_smeared hφ.continuous hφc hU_open hrz hcover hstrip (G := fun z w₂ => G z w₁ w₂)
        (fun w₂ hw₂ => (hG_z w₁ hw₁ w₂ hw₂).1.continuousOn) (hG_w₂ w₁ hw₁)
        fun z hz w₂ hw₂ => (hG_z w₁ hw₁ w₂ hw₂).2 z hz
    · exact holo_smeared hφ.continuous hφc hU_open hrz hcover hstrip (G := fun z w₁ => G z w₁ w₂)
        (fun w₁ hw₁ => (hG_z w₁ hw₁ w₂ hw₂).1.continuousOn) (hG_w₁ w₂ hw₂)
        fun z hz w₁ hw₁ => (hG_z w₁ hw₁ w₂ hw₂).2 z hz

end
end IsingNontrivialScattering
