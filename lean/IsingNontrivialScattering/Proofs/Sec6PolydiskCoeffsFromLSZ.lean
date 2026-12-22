-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec6DoubleIntegral
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.1: Polydisk Taylor Expansion of `lszDoubleATest` via 4-Circle Cauchy Extraction -/

/-! #### Normalized angular averages and the five-circle Cauchy formula -/

/-- Normalized Lebesgue measure on one period `(0, 2π]`. -/
private def angleMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

private instance : IsProbabilityMeasure angleMeasure := ⟨by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [angleMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ h2pi.ne', ENNReal.ofReal_one]⟩

/-- Cauchy's formula as an angular average, with a constant prefactor. -/
private lemma angle_cauchy {c z : ℂ} {R : ℝ} {f : ℂ → ℂ} (A : ℂ)
    (hf : DiffContOnCl ℂ f (Metric.ball c R)) (hz : z ∈ Metric.ball c R) :
    ∫ θ, A * ((circleMap c R θ - z)⁻¹ * (circleMap c R θ - c)) * f (circleMap c R θ) ∂angleMeasure =
      A * f z := by
  have h := hf.circleIntegral_sub_inv_smul hz
  unfold circleIntegral at h
  rw [intervalIntegral.integral_of_le (by positivity)] at h
  have h2 : ∀ θ : ℝ, A * ((circleMap c R θ - z)⁻¹ * (circleMap c R θ - c)) * f (circleMap c R θ) =
      (A * Complex.I⁻¹) * (deriv (circleMap c R) θ • (circleMap c R θ - z)⁻¹ • f (circleMap c R θ)) := by
    intro θ
    rw [deriv_circleMap, circleMap_sub_center, smul_eq_mul, smul_eq_mul]
    field_simp
  simp_rw [h2]
  rw [integral_const_mul, angleMeasure, integral_smul_measure, h,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, Complex.real_smul]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- Fubini with slicewise evaluation of the inner integral at every point whose slice is integrable. -/
private lemma integral_prod_of_slice {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {g : X × Y → ℂ} {G : X → ℂ}
    (hg : Integrable g (μ.prod ν))
    (h : ∀ x, Integrable (fun y => g (x, y)) ν → ∫ y, g (x, y) ∂ν = G x) :
    ∫ p, g p ∂(μ.prod ν) = ∫ x, G x ∂μ := by
  rw [integral_prod _ hg]
  exact integral_congr_ae (hg.prod_right_ae.mono fun x hx => h x hx)

private lemma cnorm2_lt_of_norm_le {a b : ℂ} {r ρ : ℝ} (hr : 0 < r) (hrρ : 2 * r ≤ ρ)
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : cnorm2 (a, b) < ρ := by
  unfold cnorm2
  rw [Real.sqrt_lt' (by linarith), Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg a, norm_nonneg b]

private lemma norm_fst_le_cnorm2 (k : CVec2) : ‖k.1‖ ≤ cnorm2 k := by
  unfold cnorm2; rw [← Real.sqrt_sq (norm_nonneg k.1), Complex.sq_norm]
  exact Real.sqrt_le_sqrt (by linarith [Complex.normSq_nonneg k.2])

private lemma norm_snd_le_cnorm2 (k : CVec2) : ‖k.2‖ ≤ cnorm2 k := by
  unfold cnorm2; rw [← Real.sqrt_sq (norm_nonneg k.2), Complex.sq_norm]
  exact Real.sqrt_le_sqrt (by linarith [Complex.normSq_nonneg k.1])

/-- Angles for one circle in the disk variable `z` and four circles in the momentum components. -/
private abbrev Angles := ℝ × ℝ × ℝ × ℝ × ℝ

private def torusMeasure : Measure Angles :=
  angleMeasure.prod (angleMeasure.prod (angleMeasure.prod (angleMeasure.prod angleMeasure)))

private instance : IsProbabilityMeasure torusMeasure := by unfold torusMeasure; infer_instance

/-- The first and second momentum points on the four-fold circle product. -/
private def torusK (r : ℝ) (t : Angles) : CVec2 := (circleMap 0 r t.2.1, circleMap 0 r t.2.2.1)
private def torusK' (r : ℝ) (t : Angles) : CVec2 := (circleMap 0 r t.2.2.2.1, circleMap 0 r t.2.2.2.2)

/-- Five-fold Cauchy formula as one integral over the product torus, assuming only separate
holomorphy and integrability on the torus. -/
private lemma torus_cauchy {c z : ℂ} {R R' r ρ : ℝ} (hRR' : R < R') (hr : 0 < r)
    (hrρ : 2 * r ≤ ρ) (f : ℂ → CVec2 → CVec2 → ℂ)
    (hfz : ∀ k k' : CVec2, cnorm2 k < ρ → cnorm2 k' < ρ →
      DifferentiableOn ℂ (fun w => f w k k') (Metric.ball c R'))
    (hfk : ∀ w ∈ Metric.ball c R', SeparateHolo4 ρ (f w))
    (hR : 0 < R) (hz : z ∈ Metric.ball c R) (k k' : CVec2)
    (hk1 : ‖k.1‖ < r) (hk2 : ‖k.2‖ < r) (hk1' : ‖k'.1‖ < r) (hk2' : ‖k'.2‖ < r) (A : ℂ)
    (hint : Integrable (fun t : Angles =>
      A * ((circleMap c R t.1 - z)⁻¹ * (circleMap c R t.1 - c)) *
        ((circleMap 0 r t.2.1 - k.1)⁻¹ * (circleMap 0 r t.2.1 - 0)) *
        ((circleMap 0 r t.2.2.1 - k.2)⁻¹ * (circleMap 0 r t.2.2.1 - 0)) *
        ((circleMap 0 r t.2.2.2.1 - k'.1)⁻¹ * (circleMap 0 r t.2.2.2.1 - 0)) *
        ((circleMap 0 r t.2.2.2.2 - k'.2)⁻¹ * (circleMap 0 r t.2.2.2.2 - 0)) *
        f (circleMap c R t.1) (torusK r t) (torusK' r t)) torusMeasure) :
    ∫ t : Angles, A * ((circleMap c R t.1 - z)⁻¹ * (circleMap c R t.1 - c)) *
        ((circleMap 0 r t.2.1 - k.1)⁻¹ * (circleMap 0 r t.2.1 - 0)) *
        ((circleMap 0 r t.2.2.1 - k.2)⁻¹ * (circleMap 0 r t.2.2.1 - 0)) *
        ((circleMap 0 r t.2.2.2.1 - k'.1)⁻¹ * (circleMap 0 r t.2.2.2.1 - 0)) *
        ((circleMap 0 r t.2.2.2.2 - k'.2)⁻¹ * (circleMap 0 r t.2.2.2.2 - 0)) *
        f (circleMap c R t.1) (torusK r t) (torusK' r t) ∂torusMeasure = A * f z k k' := by
  have hcm : ∀ θ, ‖circleMap 0 r θ‖ ≤ r := fun θ => by
    rw [norm_circleMap_zero, abs_of_pos hr]
  have hcl : ∀ ζ ∈ Metric.closedBall (0 : ℂ) r, ‖ζ‖ ≤ r := fun ζ hζ => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hζ
  have hb : ∀ {ζ : ℂ}, ‖ζ‖ < r → ζ ∈ Metric.ball (0 : ℂ) r := fun h => by
    simpa [Metric.mem_ball, dist_zero_right] using h
  have hw : ∀ θ, circleMap c R θ ∈ Metric.ball c R' := fun θ =>
    Metric.closedBall_subset_ball hRR' (Metric.sphere_subset_closedBall (circleMap_mem_sphere c hR.le θ))
  have hlt : ∀ {a b : ℂ}, ‖a‖ ≤ r → ‖b‖ ≤ r → cnorm2 (a, b) < ρ := fun ha hb =>
    cnorm2_lt_of_norm_le hr hrρ ha hb
  unfold torusMeasure torusK torusK' at *
  rw [integral_prod_of_slice (G := fun θ₀ =>
    A * ((circleMap c R θ₀ - z)⁻¹ * (circleMap c R θ₀ - c)) * f (circleMap c R θ₀) k k') hint]
  · exact angle_cauchy A ((hfz k k' (hlt hk1.le hk2.le) (hlt hk1'.le hk2'.le)).diffContOnCl_ball
      (Metric.closedBall_subset_ball hRR')) hz
  intro θ₀ h0
  have hS := hfk _ (hw θ₀)
  dsimp only at h0 ⊢
  rw [integral_prod_of_slice (G := fun θ₁ =>
    A * ((circleMap c R θ₀ - z)⁻¹ * (circleMap c R θ₀ - c)) *
      ((circleMap 0 r θ₁ - k.1)⁻¹ * (circleMap 0 r θ₁ - 0)) *
      f (circleMap c R θ₀) (circleMap 0 r θ₁, k.2) (k'.1, k'.2)) h0]
  · exact angle_cauchy (f := fun ζ => f (circleMap c R θ₀) (ζ, k.2) (k'.1, k'.2)) _
      ((hS.1 k.2 k'.1 k'.2).diffContOnCl_ball
        fun ζ hζ => ⟨hlt (hcl ζ hζ) hk2.le, hlt hk1'.le hk2'.le⟩) (hb hk1)
  intro θ₁ h1
  dsimp only at h1 ⊢
  rw [integral_prod_of_slice (G := fun θ₂ =>
    A * ((circleMap c R θ₀ - z)⁻¹ * (circleMap c R θ₀ - c)) *
      ((circleMap 0 r θ₁ - k.1)⁻¹ * (circleMap 0 r θ₁ - 0)) *
      ((circleMap 0 r θ₂ - k.2)⁻¹ * (circleMap 0 r θ₂ - 0)) *
      f (circleMap c R θ₀) (circleMap 0 r θ₁, circleMap 0 r θ₂) (k'.1, k'.2)) h1]
  · exact angle_cauchy (f := fun ζ => f (circleMap c R θ₀) (circleMap 0 r θ₁, ζ) (k'.1, k'.2)) _
      ((hS.2.1 (circleMap 0 r θ₁) k'.1 k'.2).diffContOnCl_ball
        fun ζ hζ => ⟨hlt (hcm θ₁) (hcl ζ hζ), hlt hk1'.le hk2'.le⟩) (hb hk2)
  intro θ₂ h2
  dsimp only at h2 ⊢
  rw [integral_prod_of_slice (G := fun θ₃ =>
    A * ((circleMap c R θ₀ - z)⁻¹ * (circleMap c R θ₀ - c)) *
      ((circleMap 0 r θ₁ - k.1)⁻¹ * (circleMap 0 r θ₁ - 0)) *
      ((circleMap 0 r θ₂ - k.2)⁻¹ * (circleMap 0 r θ₂ - 0)) *
      ((circleMap 0 r θ₃ - k'.1)⁻¹ * (circleMap 0 r θ₃ - 0)) *
      f (circleMap c R θ₀) (circleMap 0 r θ₁, circleMap 0 r θ₂) (circleMap 0 r θ₃, k'.2)) h2]
  · exact angle_cauchy (f := fun ζ => f (circleMap c R θ₀) (circleMap 0 r θ₁, circleMap 0 r θ₂) (ζ, k'.2)) _
      ((hS.2.2.1 (circleMap 0 r θ₁) (circleMap 0 r θ₂) k'.2).diffContOnCl_ball
        fun ζ hζ => ⟨hlt (hcm θ₁) (hcm θ₂), hlt (hcl ζ hζ) hk2'.le⟩) (hb hk1')
  intro θ₃ _
  dsimp only
  exact angle_cauchy (f := fun ζ => f (circleMap c R θ₀) (circleMap 0 r θ₁, circleMap 0 r θ₂)
      (circleMap 0 r θ₃, ζ)) _
    ((hS.2.2.2 (circleMap 0 r θ₁) (circleMap 0 r θ₂) (circleMap 0 r θ₃)).diffContOnCl_ball
      fun ζ hζ => ⟨hlt (hcm θ₁) (hcm θ₂), hlt (hcm θ₃) (hcl ζ hζ)⟩) (hb hk2')

/-! #### Cauchy transforms over an arbitrary parameter space -/

section CauchyTransform

variable {Y : Type*} [MeasurableSpace Y] {η : Measure Y} {c : ℂ} {R : ℝ} {w g : Y → ℂ}

omit [MeasurableSpace Y] in
private lemma sub_ne_zero_of_circle {z : ℂ} (hwR : ∀ p, ‖w p - c‖ = R) (hz : z ∈ Metric.ball c R)
    (p : Y) : w p - z ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  rw [Metric.mem_ball, Complex.dist_eq, ← h, hwR p] at hz
  exact lt_irrefl _ hz

omit [MeasurableSpace Y] in
private lemma le_norm_sub_of_circle {z : ℂ} (hwR : ∀ p, ‖w p - c‖ = R) (p : Y) :
    R - ‖z - c‖ ≤ ‖w p - z‖ := by
  have h := norm_sub_norm_le (w p - c) (z - c)
  rw [hwR p, sub_sub_sub_cancel_right] at h
  exact h

private lemma integrable_cauchyTransform_iff {z : ℂ} (hw : Measurable w)
    (hwR : ∀ p, ‖w p - c‖ = R) (hz : z ∈ Metric.ball c R) :
    Integrable (fun p => (w p - z)⁻¹ * g p) η ↔ Integrable g η := by
  have hgap : 0 < R - ‖z - c‖ := by
    rw [Metric.mem_ball, Complex.dist_eq] at hz; linarith
  constructor
  · intro h
    have h2 := h.bdd_mul (c := R + ‖z - c‖) (hw.sub_const z).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        have := norm_sub_le (w p - c) (z - c)
        rwa [hwR p, sub_sub_sub_cancel_right] at this)
    refine h2.congr (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero_of_circle hwR hz p), one_mul]
  · intro h
    refine h.bdd_mul (c := (R - ‖z - c‖)⁻¹) (hw.sub_const z).inv.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [norm_inv]
    exact inv_anti₀ hgap (le_norm_sub_of_circle hwR p)

/-- A Cauchy transform off a circle is holomorphic in the open disk, with no hypothesis on the density:
if the density is not integrable, the transform vanishes identically. -/
private lemma cauchyTransform_differentiableOn (hw : Measurable w)
    (hwR : ∀ p, ‖w p - c‖ = R) :
    DifferentiableOn ℂ (fun z => ∫ p, (w p - z)⁻¹ * g p ∂η) (Metric.ball c R) := by
  by_cases hg : Integrable g η
  swap
  · refine (differentiableOn_const (0 : ℂ)).congr fun z hz => ?_
    exact integral_undef fun h => hg ((integrable_cauchyTransform_iff hw hwR hz).mp h)
  intro z₀ hz₀
  have hz₀' : ‖z₀ - c‖ < R := by rwa [Metric.mem_ball, Complex.dist_eq] at hz₀
  let ε : ℝ := (R - ‖z₀ - c‖) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hball : ∀ z ∈ Metric.ball z₀ ε, ‖z - c‖ + ε < R := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have h1 : ‖z - c‖ ≤ ‖z - z₀‖ + ‖z₀ - c‖ := by
      have := norm_add_le (z - z₀) (z₀ - c); rwa [sub_add_sub_cancel] at this
    dsimp only [ε] at hz ⊢; linarith
  have hin : ∀ z ∈ Metric.ball z₀ ε, z ∈ Metric.ball c R := fun z hz => by
    rw [Metric.mem_ball, Complex.dist_eq]; linarith [hball z hz]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := η) (𝕜 := ℂ)
    (F := fun z p => (w p - z)⁻¹ * g p) (F' := fun z p => ((w p - z) ^ 2)⁻¹ * g p)
    (bound := fun p => (ε ^ 2)⁻¹ * ‖g p‖) (Metric.ball_mem_nhds z₀ hε)
    (Eventually.of_forall fun z => (hw.sub_const z).inv.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    ((integrable_cauchyTransform_iff hw hwR hz₀).mpr hg)
    (((hw.sub_const z₀).pow_const 2).inv.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun p z hz => by
      rw [norm_mul, norm_inv, norm_pow]
      have h1 : ε ≤ ‖w p - z‖ := by
        linarith [hball z hz, le_norm_sub_of_circle (z := z) hwR p]
      gcongr)
    (hg.norm.const_mul _)
    (Eventually.of_forall fun p z hz => by
      have hne := sub_ne_zero_of_circle hwR (hin z hz) p
      have h1 : HasDerivAt (fun y : ℂ => w p - y) (-1) z := (hasDerivAt_id z).const_sub (w p)
      have h2 := (h1.fun_inv hne).mul_const (g p)
      simpa [one_div] using h2)
  exact hd.2.differentiableAt.differentiableWithinAt

/-- Partial fractions for Cauchy transforms, valid without integrability of the density. -/
private lemma cauchyTransform_divided_difference {z a : ℂ} (hw : Measurable w)
    (hwR : ∀ p, ‖w p - c‖ = R) (hz : z ∈ Metric.ball c R) (ha : a ∈ Metric.ball c R) (hza : z ≠ a) :
    ∫ p, (w p - z)⁻¹ * ((w p - a)⁻¹ * g p) ∂η =
      (∫ p, (w p - z)⁻¹ * g p ∂η - ∫ p, (w p - a)⁻¹ * g p ∂η) / (z - a) := by
  by_cases hg : Integrable g η
  · rw [← integral_sub ((integrable_cauchyTransform_iff hw hwR hz).mpr hg)
      ((integrable_cauchyTransform_iff hw hwR ha).mpr hg), ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have h1 := sub_ne_zero_of_circle hwR hz p
    have h2 := sub_ne_zero_of_circle hwR ha p
    have h3 : z - a ≠ 0 := sub_ne_zero.mpr hza
    dsimp only
    field_simp
    ring
  · have h1 : ¬ Integrable (fun p => (w p - a)⁻¹ * g p) η := fun h =>
      hg ((integrable_cauchyTransform_iff hw hwR ha).mp h)
    rw [integral_undef h1, integral_undef fun h => hg ((integrable_cauchyTransform_iff hw hwR hz).mp h),
      integral_undef fun h => h1 ((integrable_cauchyTransform_iff hw hwR hz).mp h)]
    simp

private lemma enorm_cauchyTransform_le {z : ℂ} (hR : 0 < R)
    (hwR : ∀ p, ‖w p - c‖ = R) (hz : z ∈ Metric.ball c (R / 2)) :
    ‖∫ p, (w p - z)⁻¹ * g p ∂η‖ₑ ≤ ENNReal.ofReal (2 / R) * ∫⁻ p, ‖g p‖ₑ ∂η := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  rw [enorm_mul]
  gcongr
  rw [← ofReal_norm, norm_inv]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Metric.mem_ball, Complex.dist_eq] at hz
  rw [← inv_div]
  exact inv_anti₀ (by positivity) (by linarith [le_norm_sub_of_circle (z := z) hwR p])

end CauchyTransform

/-! #### Torus coefficients and their Taylor series -/

section TorusCoef

variable {X : Type*} [MeasurableSpace X]

/-- The Fourier monomial `ζ₁^a ζ₂^b ζ₃^c ζ₄^d` on the four momentum circles. -/
private def torusMonomial (r : ℝ) (α : ℕ × ℕ × ℕ × ℕ) (t : Angles) : ℂ :=
  circleMap 0 r t.2.1 ^ α.1 * circleMap 0 r t.2.2.1 ^ α.2.1 *
    circleMap 0 r t.2.2.2.1 ^ α.2.2.1 * circleMap 0 r t.2.2.2.2 ^ α.2.2.2

private def torusDensity (F : ℂ → X → ℝ × ℝ → CVec2 → CVec2 → ℂ) (c : ℂ) (R r : ℝ)
    (α : ℕ × ℕ × ℕ × ℕ) (x : X) (p : (ℝ × ℝ) × Angles) : ℂ :=
  F (circleMap c R p.2.1) x p.1 (torusK r p.2) (torusK' r p.2) * (circleMap c R p.2.1 - c) *
    (torusMonomial r α p.2)⁻¹

/-- Taylor coefficient density at the disk point `z`, extracted by five circle averages and one
integral over the two relative times. -/
private def torusCoef (F : ℂ → X → ℝ × ℝ → CVec2 → CVec2 → ℂ) (c : ℂ) (R r : ℝ)
    (α : ℕ × ℕ × ℕ × ℕ) (z : ℂ) (x : X) : ℂ :=
  ∫ p : (ℝ × ℝ) × Angles, (circleMap c R p.2.1 - z)⁻¹ * torusDensity F c R r α x p
    ∂(volume.prod torusMeasure)

/-- Standing hypotheses for the coefficient extraction. -/
private structure TorusHyp (μ : Measure X) (F : ℂ → X → ℝ × ℝ → CVec2 → CVec2 → ℂ) (c : ℂ)
    (R' ρ : ℝ) (C : ENNReal) : Prop where
  meas : Measurable (fun t : ℂ × X × (ℝ × ℝ) × CVec2 × CVec2 =>
    F t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
  holo_z : ∀ (x : X) (y : ℝ × ℝ) (k k' : CVec2), cnorm2 k < ρ → cnorm2 k' < ρ →
    DifferentiableOn ℂ (fun z => F z x y k k') (Metric.ball c R')
  holo_k : ∀ z ∈ Metric.ball c R', ∀ (x : X) (y : ℝ × ℝ), SeparateHolo4 ρ (F z x y)
  bd : ∀ z ∈ Metric.ball c R', ∀ k k' : CVec2, cnorm2 k < ρ → cnorm2 k' < ρ →
    ∫⁻ x, ∫⁻ y : ℝ × ℝ, ‖F z x y k k'‖ₑ ∂volume ∂μ ≤ C

private lemma measurable_angle_circle (c : ℂ) (R : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × Angles => circleMap c R p.2.1) :=
  (continuous_circleMap c R).measurable.comp (measurable_fst.comp measurable_snd)

private lemma norm_angle_circle (c : ℂ) {R : ℝ} (hR : 0 < R) (p : (ℝ × ℝ) × Angles) :
    ‖circleMap c R p.2.1 - c‖ = R := by
  rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR]

private lemma measurable_torusK (r : ℝ) : Measurable (torusK r) := by
  have h := (continuous_circleMap 0 r).measurable
  exact (h.comp (measurable_fst.comp measurable_snd)).prodMk
    (h.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))

private lemma measurable_torusK' (r : ℝ) : Measurable (torusK' r) := by
  have h := (continuous_circleMap 0 r).measurable
  exact (h.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
    (h.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))

private lemma measurable_torusMonomial (r : ℝ) (α : ℕ × ℕ × ℕ × ℕ) :
    Measurable (torusMonomial r α) := by
  have h1 := measurable_torusK r
  have h2 := measurable_torusK' r
  exact (((h1.fst.pow_const _).mul (h1.snd.pow_const _)).mul (h2.fst.pow_const _)).mul
    (h2.snd.pow_const _)

private lemma norm_torusMonomial {r : ℝ} (hr : 0 < r) (α : ℕ × ℕ × ℕ × ℕ) (t : Angles) :
    ‖torusMonomial r α t‖ = r ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) := by
  simp only [torusMonomial, norm_mul, norm_pow, norm_circleMap_zero, abs_of_pos hr, pow_add]

private lemma cnorm2_torusK {r ρ : ℝ} (hr : 0 < r) (hrρ : 2 * r ≤ ρ) (t : Angles) :
    cnorm2 (torusK r t) < ρ ∧ cnorm2 (torusK' r t) < ρ := by
  have hcm : ∀ θ, ‖circleMap 0 r θ‖ ≤ r := fun θ => by rw [norm_circleMap_zero, abs_of_pos hr]
  exact ⟨cnorm2_lt_of_norm_le hr hrρ (hcm _) (hcm _), cnorm2_lt_of_norm_le hr hrρ (hcm _) (hcm _)⟩

variable {μ : Measure X} [SFinite μ] {F : ℂ → X → ℝ × ℝ → CVec2 → CVec2 → ℂ} {c : ℂ}
  {R R' r ρ : ℝ} {C : ENNReal}

omit [SFinite μ] in
private lemma TorusHyp.measurable_onTorus (hF : TorusHyp μ F c R' ρ C) (R r : ℝ) :
    Measurable (fun q : X × (ℝ × ℝ) × Angles =>
      F (circleMap c R q.2.2.1) q.1 q.2.1 (torusK r q.2.2) (torusK' r q.2.2)) :=
  hF.meas.comp (((measurable_angle_circle c R).comp measurable_snd).prodMk
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (((measurable_torusK r).comp (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_torusK' r).comp (measurable_snd.comp measurable_snd))))))

omit [SFinite μ] in
private lemma TorusHyp.measurable_density (hF : TorusHyp μ F c R' ρ C) (R r : ℝ)
    (α : ℕ × ℕ × ℕ × ℕ) :
    Measurable (fun q : X × (ℝ × ℝ) × Angles => torusDensity F c R r α q.1 q.2) :=
  ((hF.measurable_onTorus R r).mul
    (((measurable_angle_circle c R).comp measurable_snd).sub_const c)).mul
      ((measurable_torusMonomial r α).comp (measurable_snd.comp measurable_snd)).inv

/-- Tonelli bound for the torus average of the densities. -/
private lemma TorusHyp.lintegral_onTorus (hF : TorusHyp μ F c R' ρ C) (hR : 0 < R) (hRR' : R < R')
    (hr : 0 < r) (hrρ : 2 * r ≤ ρ) :
    ∫⁻ x, ∫⁻ p : (ℝ × ℝ) × Angles,
      ‖F (circleMap c R p.2.1) x p.1 (torusK r p.2) (torusK' r p.2)‖ₑ
        ∂(volume.prod torusMeasure) ∂μ ≤ C := by
  have hm := (hF.measurable_onTorus R r).enorm
  have h1 : ∀ x, ∫⁻ p : (ℝ × ℝ) × Angles,
      ‖F (circleMap c R p.2.1) x p.1 (torusK r p.2) (torusK' r p.2)‖ₑ ∂(volume.prod torusMeasure) =
      ∫⁻ t, ∫⁻ y : ℝ × ℝ, ‖F (circleMap c R t.1) x y (torusK r t) (torusK' r t)‖ₑ
        ∂volume ∂torusMeasure :=
    fun x => lintegral_prod_symm _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · calc _ ≤ ∫⁻ _ : Angles, C ∂torusMeasure := by
          refine lintegral_mono fun t => ?_
          exact hF.bd _ (Metric.closedBall_subset_ball hRR' (Metric.sphere_subset_closedBall
            (circleMap_mem_sphere c hR.le t.1))) _ _ (cnorm2_torusK hr hrρ t).1 (cnorm2_torusK hr hrρ t).2
      _ = C := by rw [lintegral_const, measure_univ, mul_one]
  · have h2 : Measurable (fun q : (X × Angles) × (ℝ × ℝ) =>
        ‖F (circleMap c R q.1.2.1) q.1.1 q.2 (torusK r q.1.2) (torusK' r q.1.2)‖ₑ) :=
      hm.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact h2.lintegral_prod_right'.aemeasurable

omit [MeasurableSpace X] in
private lemma enorm_torusDensity (hR : 0 < R) (hr : 0 < r) (α : ℕ × ℕ × ℕ × ℕ) (x : X)
    (p : (ℝ × ℝ) × Angles) :
    ‖torusDensity F c R r α x p‖ₑ =
      ENNReal.ofReal (R * (r ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2))⁻¹) *
        ‖F (circleMap c R p.2.1) x p.1 (torusK r p.2) (torusK' r p.2)‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), torusDensity, norm_mul,
    norm_mul, norm_angle_circle c hR, norm_inv, norm_torusMonomial hr]
  congr 1; ring

private lemma TorusHyp.lintegral_density (hF : TorusHyp μ F c R' ρ C) (hR : 0 < R) (hRR' : R < R')
    (hr : 0 < r) (hrρ : 2 * r ≤ ρ) (α : ℕ × ℕ × ℕ × ℕ) :
    ∫⁻ x, ∫⁻ p, ‖torusDensity F c R r α x p‖ₑ ∂(volume.prod torusMeasure) ∂μ ≤
      ENNReal.ofReal (R * (r ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2))⁻¹) * C := by
  simp_rw [enorm_torusDensity hR hr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact hF.lintegral_onTorus hR hRR' hr hrρ

omit [SFinite μ] in
private lemma TorusHyp.measurable_coef (hF : TorusHyp μ F c R' ρ C) (R r : ℝ)
    (α : ℕ × ℕ × ℕ × ℕ) :
    Measurable (fun q : ℂ × X => torusCoef F c R r α q.1 q.2) := by
  have h : Measurable (fun q : (ℂ × X) × (ℝ × ℝ) × Angles =>
      (circleMap c R q.2.2.1 - q.1.1)⁻¹ * torusDensity F c R r α q.1.2 q.2) :=
    (((measurable_angle_circle c R).comp measurable_snd).sub
      (measurable_fst.comp measurable_fst)).inv.mul
      ((hF.measurable_density R r α).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right.measurable

/-- The Taylor series of the tested density at a fixed disk point. -/
private lemma TorusHyp.hasSum_coef (hF : TorusHyp μ F c R' ρ C) (hC : C ≠ ⊤) (hR : 0 < R)
    (hRR' : R < R') (hr : 0 < r) (hrρ : 2 * r ≤ ρ) {z : ℂ} (hz : z ∈ Metric.ball c R)
    {k k' : CVec2} (hk1 : ‖k.1‖ < r) (hk2 : ‖k.2‖ < r) (hk1' : ‖k'.1‖ < r) (hk2' : ‖k'.2‖ < r)
    {ψ : X → ℂ} {M : ℝ} (hψm : Measurable ψ) (hψ : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ M) :
    HasSum (fun α : ℕ × ℕ × ℕ × ℕ =>
      k.1 ^ α.1 * k.2 ^ α.2.1 * k'.1 ^ α.2.2.1 * k'.2 ^ α.2.2.2 *
        ∫ x, ψ x * torusCoef F c R r α z x ∂μ)
      (∫ x, ψ x * ∫ y : ℝ × ℝ, F z x y k k' ∂volume ∂μ) := by
  let Φ : X × (ℝ × ℝ) × Angles → ℂ := fun q => ψ q.1 * ((circleMap c R q.2.2.1 - z)⁻¹ *
    (F (circleMap c R q.2.2.1) q.1 q.2.1 (torusK r q.2.2) (torusK' r q.2.2) *
      (circleMap c R q.2.2.1 - c)))
  let mon : (ℕ × ℕ × ℕ × ℕ) → ℂ := fun α =>
    k.1 ^ α.1 * k.2 ^ α.2.1 * k'.1 ^ α.2.2.1 * k'.2 ^ α.2.2.2
  let term : (ℕ × ℕ × ℕ × ℕ) → X × (ℝ × ℝ) × Angles → ℂ := fun α q =>
    Φ q * (mon α * (torusMonomial r α q.2.2)⁻¹)
  have hFm := hF.measurable_onTorus R r
  have hF_int : Integrable (fun q : X × (ℝ × ℝ) × Angles =>
      F (circleMap c R q.2.2.1) q.1 q.2.1 (torusK r q.2.2) (torusK' r q.2.2))
      (μ.prod (volume.prod torusMeasure)) := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hFm.enorm.aemeasurable]
    exact (hF.lintegral_onTorus hR hRR' hr hrρ).trans_lt hC.lt_top
  have hw : Measurable (fun q : X × (ℝ × ℝ) × Angles => circleMap c R q.2.2.1) :=
    (measurable_angle_circle c R).comp measurable_snd
  have hwR : ∀ q : X × (ℝ × ℝ) × Angles, ‖circleMap c R q.2.2.1 - c‖ = R :=
    fun q => norm_angle_circle c hR q.2
  have hΦ : Integrable Φ (μ.prod (volume.prod torusMeasure)) := by
    have h1 := hF_int.mul_bdd (c := R) (hw.sub_const c).aestronglyMeasurable
      (Eventually.of_forall fun q => (hwR q).le)
    have h2 := (integrable_cauchyTransform_iff hw hwR hz).mpr h1
    exact h2.bdd_mul (hψm.comp measurable_fst).aestronglyMeasurable
      (Measure.quasiMeasurePreserving_fst.ae hψ)
  let b : (ℕ × ℕ × ℕ × ℕ) → ℝ := fun α =>
    (‖k.1‖ / r) ^ α.1 * ((‖k.2‖ / r) ^ α.2.1 * ((‖k'.1‖ / r) ^ α.2.2.1 * (‖k'.2‖ / r) ^ α.2.2.2))
  have hgeo : ∀ {ζ : ℂ}, ‖ζ‖ < r → Summable fun n : ℕ => (‖ζ‖ / r) ^ n := fun h =>
    summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).mpr h)
  have hb : Summable b := by
    refine (hgeo hk1).mul_of_nonneg ((hgeo hk2).mul_of_nonneg ((hgeo hk1').mul_of_nonneg (hgeo hk2')
      ?_ ?_) ?_ ?_) ?_ ?_ <;> intro n <;> simp only [Pi.zero_apply] <;> positivity
  have hterm_norm : ∀ α q, ‖term α q‖ = b α * ‖Φ q‖ := by
    intro α q
    simp only [term, mon, b, norm_mul, norm_inv, norm_pow, norm_torusMonomial hr, div_pow, pow_add]
    field_simp
  have hterm_int : ∀ α, Integrable (term α) (μ.prod (volume.prod torusMeasure)) := by
    intro α
    refine (hΦ.norm.const_mul (b α)).mono' ?_ (Eventually.of_forall fun q => (hterm_norm α q).le)
    exact hΦ.aestronglyMeasurable.mul (((measurable_torusMonomial r α).comp
      (measurable_snd.comp measurable_snd)).inv.const_mul _).aestronglyMeasurable
  have hsum := hasSum_integral_of_summable_integral_norm hterm_int (by
    simp_rw [hterm_norm, integral_const_mul]
    exact hb.mul_right _)
  have hterm_eq : ∀ α, ∫ q, term α q ∂(μ.prod (volume.prod torusMeasure)) =
      mon α * ∫ x, ψ x * torusCoef F c R r α z x ∂μ := by
    intro α
    rw [integral_prod _ (hterm_int α), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [torusCoef]
    rw [← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only [term, Φ, torusDensity]
    ring
  have hgeom : ∀ {ζ : ℂ} (θ : ℝ), ‖ζ‖ < r →
      HasSum (fun n : ℕ => ζ ^ n * (circleMap 0 r θ ^ n)⁻¹)
        ((circleMap 0 r θ - ζ)⁻¹ * (circleMap 0 r θ - 0)) := by
    intro ζ θ hζ
    have hne : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.ne'
    have hn : ‖ζ / circleMap 0 r θ‖ < 1 := by
      rw [norm_div, norm_circleMap_zero, abs_of_pos hr]; exact (div_lt_one hr).mpr hζ
    have hsub : circleMap 0 r θ - ζ ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [← h, norm_circleMap_zero, abs_of_pos hr] at hζ
      exact lt_irrefl _ hζ
    have h := hasSum_geometric_of_norm_lt_one hn
    have hval : (1 - ζ / circleMap 0 r θ)⁻¹ = (circleMap 0 r θ - ζ)⁻¹ * (circleMap 0 r θ - 0) := by
      field_simp
      simp
    rw [hval] at h
    exact h.congr_fun fun n => by rw [div_pow, div_eq_mul_inv]
  have htsum : ∀ q : X × (ℝ × ℝ) × Angles, ∑' α, term α q =
      ψ q.1 * ((circleMap c R q.2.2.1 - z)⁻¹ * (circleMap c R q.2.2.1 - c)) *
        ((circleMap 0 r q.2.2.2.1 - k.1)⁻¹ * (circleMap 0 r q.2.2.2.1 - 0)) *
        ((circleMap 0 r q.2.2.2.2.1 - k.2)⁻¹ * (circleMap 0 r q.2.2.2.2.1 - 0)) *
        ((circleMap 0 r q.2.2.2.2.2.1 - k'.1)⁻¹ * (circleMap 0 r q.2.2.2.2.2.1 - 0)) *
        ((circleMap 0 r q.2.2.2.2.2.2 - k'.2)⁻¹ * (circleMap 0 r q.2.2.2.2.2.2 - 0)) *
        F (circleMap c R q.2.2.1) q.1 q.2.1 (torusK r q.2.2) (torusK' r q.2.2) := by
    intro q
    have hsn : ∀ {ζ : ℂ} (θ : ℝ), ‖ζ‖ < r →
        Summable fun n : ℕ => ‖ζ ^ n * (circleMap 0 r θ ^ n)⁻¹‖ := fun θ h =>
      (hgeo h).congr fun n => by
        rw [norm_mul, norm_inv, norm_pow, norm_pow, norm_circleMap_zero, abs_of_pos hr, div_pow,
          div_eq_mul_inv]
    have s34 := summable_mul_of_summable_norm (hsn q.2.2.2.2.2.1 hk1') (hsn q.2.2.2.2.2.2 hk2')
    have s34n := (hsn q.2.2.2.2.2.1 hk1').mul_norm (hsn q.2.2.2.2.2.2 hk2')
    have s234 := summable_mul_of_summable_norm (hsn q.2.2.2.2.1 hk2) s34n
    have s234n := (hsn q.2.2.2.2.1 hk2).mul_norm s34n
    have s1234 := summable_mul_of_summable_norm (hsn q.2.2.2.1 hk1) s234n
    have h34 := (hgeom q.2.2.2.2.2.1 hk1').mul (hgeom q.2.2.2.2.2.2 hk2') s34
    have h234 := (hgeom q.2.2.2.2.1 hk2).mul h34 s234
    have h1234 := ((hgeom q.2.2.2.1 hk1).mul h234 s1234).mul_left (Φ q)
    have hfin := h1234.congr_fun (g := fun α => term α q) fun α => by
      dsimp only [term, mon, torusMonomial]
      simp only [mul_inv]
      ring
    rw [hfin.tsum_eq]
    dsimp only [Φ]
    ring
  have htot : ∫ q, ∑' α, term α q ∂(μ.prod (volume.prod torusMeasure)) =
      ∫ x, ψ x * ∫ y : ℝ × ℝ, F z x y k k' ∂volume ∂μ := by
    have htsum_int : Integrable (fun q => ∑' α, term α q) (μ.prod (volume.prod torusMeasure)) := by
      refine (hΦ.norm.const_mul (∑' α, b α)).mono' ?_ (Eventually.of_forall fun q => ?_)
      · have hcm := (continuous_circleMap 0 r).measurable
        have hq : Measurable (fun q : X × (ℝ × ℝ) × Angles => q.2.2.2) :=
          measurable_snd.comp (measurable_snd.comp measurable_snd)
        have hf : ∀ (ζ : ℂ) {u : X × (ℝ × ℝ) × Angles → ℝ}, Measurable u →
            Measurable fun q => (circleMap 0 r (u q) - ζ)⁻¹ * (circleMap 0 r (u q) - 0) :=
          fun ζ u hu => ((hcm.comp hu).sub_const ζ).inv.mul ((hcm.comp hu).sub_const 0)
        have hprod := (((hf k.1 hq.fst).mul (hf k.2 hq.snd.fst)).mul
          (hf k'.1 hq.snd.snd.fst)).mul (hf k'.2 hq.snd.snd.snd)
        refine (hΦ.aestronglyMeasurable.mul hprod.aestronglyMeasurable).congr
          (Eventually.of_forall fun q => ?_)
        simp only [Pi.mul_apply]
        rw [htsum q]
        dsimp only [Φ]
        ring
      · have hsm : Summable fun α => ‖term α q‖ := by
          simp_rw [hterm_norm]; exact hb.mul_right _
        refine (norm_tsum_le_tsum_norm hsm).trans ?_
        simp_rw [hterm_norm]
        rw [tsum_mul_right]
    simp_rw [htsum] at htsum_int ⊢
    refine integral_prod_of_slice htsum_int fun x hx => ?_
    dsimp only at hx ⊢
    rw [integral_prod_of_slice (G := fun y => ψ x * F z x y k k') hx, integral_const_mul]
    intro y hy
    exact torus_cauchy hRR' hr hrρ (fun w => F w x y) (hF.holo_z x y) (fun w hw => hF.holo_k w hw x y)
      hR hz k k' hk1 hk2 hk1' hk2' (ψ x) hy
  rw [htot] at hsum
  exact hsum.congr_fun fun α => (hterm_eq α).symm

/-- The Taylor series and Fubini swap of the tested density for measurable `x`-dependent
relative momenta `k, k' : X → CVec2` uniformly inside the closed polydisk of radius `r₁ < r`. -/
private lemma TorusHyp.hasSum_coef_var (hF : TorusHyp μ F c R' ρ C) (hC : C ≠ ⊤) (hR : 0 < R)
    (hRR' : R < R') (hr : 0 < r) (hrρ : 2 * r ≤ ρ) {z : ℂ} (hz : z ∈ Metric.ball c R)
    {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁_lt : r₁ < r)
    {k k' : X → CVec2} (hkm : Measurable k) (hk'm : Measurable k')
    (hk_bd : ∀ x, cnorm2 (k x) ≤ r₁) (hk'_bd : ∀ x, cnorm2 (k' x) ≤ r₁)
    {ψ : X → ℂ} {M : ℝ} (hψm : Measurable ψ) (hψ : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ M) :
    HasSum (fun α : ℕ × ℕ × ℕ × ℕ =>
      ∫ x, ψ x * ((k x).1 ^ α.1 * (k x).2 ^ α.2.1 * (k' x).1 ^ α.2.2.1 * (k' x).2 ^ α.2.2.2) *
        torusCoef F c R r α z x ∂μ)
      (∫ y : ℝ × ℝ, ∫ x, ψ x * F z x y (k x) (k' x) ∂μ) := by
  let Φ : X × (ℝ × ℝ) × Angles → ℂ := fun q => ψ q.1 * ((circleMap c R q.2.2.1 - z)⁻¹ *
    (F (circleMap c R q.2.2.1) q.1 q.2.1 (torusK r q.2.2) (torusK' r q.2.2) *
      (circleMap c R q.2.2.1 - c)))
  let mon : (ℕ × ℕ × ℕ × ℕ) → X → ℂ := fun α x =>
    (k x).1 ^ α.1 * (k x).2 ^ α.2.1 * (k' x).1 ^ α.2.2.1 * (k' x).2 ^ α.2.2.2
  let term : (ℕ × ℕ × ℕ × ℕ) → X × (ℝ × ℝ) × Angles → ℂ := fun α q =>
    Φ q * (mon α q.1 * (torusMonomial r α q.2.2)⁻¹)
  have hFm := hF.measurable_onTorus R r
  have hF_int : Integrable (fun q : X × (ℝ × ℝ) × Angles =>
      F (circleMap c R q.2.2.1) q.1 q.2.1 (torusK r q.2.2) (torusK' r q.2.2))
      (μ.prod (volume.prod torusMeasure)) := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hFm.enorm.aemeasurable]
    exact (hF.lintegral_onTorus hR hRR' hr hrρ).trans_lt hC.lt_top
  have hw : Measurable (fun q : X × (ℝ × ℝ) × Angles => circleMap c R q.2.2.1) :=
    (measurable_angle_circle c R).comp measurable_snd
  have hwR : ∀ q : X × (ℝ × ℝ) × Angles, ‖circleMap c R q.2.2.1 - c‖ = R :=
    fun q => norm_angle_circle c hR q.2
  have hΦ : Integrable Φ (μ.prod (volume.prod torusMeasure)) := by
    have h1 := hF_int.mul_bdd (c := R) (hw.sub_const c).aestronglyMeasurable
      (Eventually.of_forall fun q => (hwR q).le)
    have h2 := (integrable_cauchyTransform_iff hw hwR hz).mpr h1
    exact h2.bdd_mul (hψm.comp measurable_fst).aestronglyMeasurable
      (Measure.quasiMeasurePreserving_fst.ae hψ)
  let b : (ℕ × ℕ × ℕ × ℕ) → ℝ := fun α =>
    (r₁ / r) ^ α.1 * ((r₁ / r) ^ α.2.1 * ((r₁ / r) ^ α.2.2.1 * (r₁ / r) ^ α.2.2.2))
  have hgeo_r₁ : Summable fun n : ℕ => (r₁ / r) ^ n :=
    summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).mpr hr₁_lt)
  have hb : Summable b := by
    refine hgeo_r₁.mul_of_nonneg (hgeo_r₁.mul_of_nonneg (hgeo_r₁.mul_of_nonneg hgeo_r₁
      ?_ ?_) ?_ ?_) ?_ ?_ <;> intro n <;> simp only [Pi.zero_apply] <;> positivity
  have hk1_le : ∀ x, ‖(k x).1‖ ≤ r₁ := fun x => (norm_fst_le_cnorm2 (k x)).trans (hk_bd x)
  have hk2_le : ∀ x, ‖(k x).2‖ ≤ r₁ := fun x => (norm_snd_le_cnorm2 (k x)).trans (hk_bd x)
  have hk1'_le : ∀ x, ‖(k' x).1‖ ≤ r₁ := fun x => (norm_fst_le_cnorm2 (k' x)).trans (hk'_bd x)
  have hk2'_le : ∀ x, ‖(k' x).2‖ ≤ r₁ := fun x => (norm_snd_le_cnorm2 (k' x)).trans (hk'_bd x)
  have hmon_le : ∀ α x, ‖mon α x‖ ≤ r₁ ^ α.1 * r₁ ^ α.2.1 * r₁ ^ α.2.2.1 * r₁ ^ α.2.2.2 := by
    intro α x
    simp only [mon, norm_mul, norm_pow]
    gcongr
    · exact hk1_le x
    · exact hk2_le x
    · exact hk1'_le x
    · exact hk2'_le x
  have hterm_norm : ∀ α q, ‖term α q‖ ≤ b α * ‖Φ q‖ := by
    intro α q
    simp only [term, norm_mul, norm_inv, norm_torusMonomial hr]
    have h1 := hmon_le α q.1
    have h2 : ‖mon α q.1‖ * (r ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2))⁻¹ ≤ b α := by
      have hbd : r₁ ^ α.1 * r₁ ^ α.2.1 * r₁ ^ α.2.2.1 * r₁ ^ α.2.2.2 *
          (r ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2))⁻¹ = b α := by
        simp only [b, div_pow, pow_add]; field_simp
      rw [← hbd]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    calc ‖Φ q‖ * (‖mon α q.1‖ * (r ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2))⁻¹)
        ≤ ‖Φ q‖ * b α := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = b α * ‖Φ q‖ := mul_comm _ _
  have hmon_meas : ∀ α, Measurable (mon α) := fun α => by
    have hk1m : Measurable fun x => (k x).1 := measurable_fst.comp hkm
    have hk2m : Measurable fun x => (k x).2 := measurable_snd.comp hkm
    have hk1'm : Measurable fun x => (k' x).1 := measurable_fst.comp hk'm
    have hk2'm : Measurable fun x => (k' x).2 := measurable_snd.comp hk'm
    exact (((hk1m.pow_const α.1).mul (hk2m.pow_const α.2.1)).mul
      (hk1'm.pow_const α.2.2.1)).mul (hk2'm.pow_const α.2.2.2)
  have hterm_int : ∀ α, Integrable (term α) (μ.prod (volume.prod torusMeasure)) := by
    intro α
    refine (hΦ.norm.const_mul (b α)).mono' ?_ (Eventually.of_forall fun q => hterm_norm α q)
    exact hΦ.aestronglyMeasurable.mul (((hmon_meas α).comp measurable_fst).mul
      (((measurable_torusMonomial r α).comp (measurable_snd.comp measurable_snd)).inv)).aestronglyMeasurable
  have hsum := hasSum_integral_of_summable_integral_norm hterm_int (by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun α => ?_) (hb.mul_right (∫ q, ‖Φ q‖ ∂(μ.prod (volume.prod torusMeasure))))
    calc ∫ q, ‖term α q‖ ∂(μ.prod (volume.prod torusMeasure))
        ≤ ∫ q, b α * ‖Φ q‖ ∂(μ.prod (volume.prod torusMeasure)) :=
          integral_mono (hterm_int α).norm (hΦ.norm.const_mul (b α)) (hterm_norm α)
      _ = b α * ∫ q, ‖Φ q‖ ∂(μ.prod (volume.prod torusMeasure)) := integral_const_mul _ _)
  have hterm_eq : ∀ α, ∫ q, term α q ∂(μ.prod (volume.prod torusMeasure)) =
      ∫ x, ψ x * mon α x * torusCoef F c R r α z x ∂μ := by
    intro α
    rw [integral_prod _ (hterm_int α)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [torusCoef]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only [term, Φ, torusDensity]
    ring
  have hgeom : ∀ {ζ : ℂ} (θ : ℝ), ‖ζ‖ < r →
      HasSum (fun n : ℕ => ζ ^ n * (circleMap 0 r θ ^ n)⁻¹)
        ((circleMap 0 r θ - ζ)⁻¹ * (circleMap 0 r θ - 0)) := by
    intro ζ θ hζ
    have hne : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.ne'
    have hn : ‖ζ / circleMap 0 r θ‖ < 1 := by
      rw [norm_div, norm_circleMap_zero, abs_of_pos hr]; exact (div_lt_one hr).mpr hζ
    have hsub : circleMap 0 r θ - ζ ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [← h, norm_circleMap_zero, abs_of_pos hr] at hζ
      exact lt_irrefl _ hζ
    have h := hasSum_geometric_of_norm_lt_one hn
    have hval : (1 - ζ / circleMap 0 r θ)⁻¹ = (circleMap 0 r θ - ζ)⁻¹ * (circleMap 0 r θ - 0) := by
      field_simp; simp
    rw [hval] at h
    exact h.congr_fun fun n => by rw [div_pow, div_eq_mul_inv]
  have hgeo_pt : ∀ {ζ : ℂ}, ‖ζ‖ < r → Summable fun n : ℕ => (‖ζ‖ / r) ^ n := fun h =>
    summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).mpr h)
  have htsum : ∀ q : X × (ℝ × ℝ) × Angles, ∑' α, term α q =
      ψ q.1 * ((circleMap c R q.2.2.1 - z)⁻¹ * (circleMap c R q.2.2.1 - c)) *
        ((circleMap 0 r q.2.2.2.1 - (k q.1).1)⁻¹ * (circleMap 0 r q.2.2.2.1 - 0)) *
        ((circleMap 0 r q.2.2.2.2.1 - (k q.1).2)⁻¹ * (circleMap 0 r q.2.2.2.2.1 - 0)) *
        ((circleMap 0 r q.2.2.2.2.2.1 - (k' q.1).1)⁻¹ * (circleMap 0 r q.2.2.2.2.2.1 - 0)) *
        ((circleMap 0 r q.2.2.2.2.2.2 - (k' q.1).2)⁻¹ * (circleMap 0 r q.2.2.2.2.2.2 - 0)) *
        F (circleMap c R q.2.2.1) q.1 q.2.1 (torusK r q.2.2) (torusK' r q.2.2) := by
    intro q
    have hk1 := (hk1_le q.1).trans_lt hr₁_lt
    have hk2 := (hk2_le q.1).trans_lt hr₁_lt
    have hk1' := (hk1'_le q.1).trans_lt hr₁_lt
    have hk2' := (hk2'_le q.1).trans_lt hr₁_lt
    have hsn : ∀ {ζ : ℂ} (θ : ℝ), ‖ζ‖ < r →
        Summable fun n : ℕ => ‖ζ ^ n * (circleMap 0 r θ ^ n)⁻¹‖ := fun θ h =>
      (hgeo_pt h).congr fun n => by
        rw [norm_mul, norm_inv, norm_pow, norm_pow, norm_circleMap_zero, abs_of_pos hr, div_pow,
          div_eq_mul_inv]
    have s34 := summable_mul_of_summable_norm (hsn q.2.2.2.2.2.1 hk1') (hsn q.2.2.2.2.2.2 hk2')
    have s34n := (hsn q.2.2.2.2.2.1 hk1').mul_norm (hsn q.2.2.2.2.2.2 hk2')
    have s234 := summable_mul_of_summable_norm (hsn q.2.2.2.2.1 hk2) s34n
    have s234n := (hsn q.2.2.2.2.1 hk2).mul_norm s34n
    have s1234 := summable_mul_of_summable_norm (hsn q.2.2.2.1 hk1) s234n
    have h34 := (hgeom q.2.2.2.2.2.1 hk1').mul (hgeom q.2.2.2.2.2.2 hk2') s34
    have h234 := (hgeom q.2.2.2.2.1 hk2).mul h34 s234
    have h1234 := ((hgeom q.2.2.2.1 hk1).mul h234 s1234).mul_left (Φ q)
    have hfin := h1234.congr_fun (g := fun α => term α q) fun α => by
      dsimp only [term, mon, torusMonomial]
      simp only [mul_inv]; ring
    rw [hfin.tsum_eq]
    dsimp only [Φ]; ring
  have htsum_int : Integrable (fun q => ∑' α, term α q) (μ.prod (volume.prod torusMeasure)) := by
    refine (hΦ.norm.const_mul (∑' α, b α)).mono' ?_ (Eventually.of_forall fun q => ?_)
    · have hcm := (continuous_circleMap 0 r).measurable
      have hq : Measurable (fun q : X × (ℝ × ℝ) × Angles => q.2.2.2) :=
        measurable_snd.comp (measurable_snd.comp measurable_snd)
      have hf : ∀ {ζ : X → ℂ}, Measurable ζ → ∀ {u : X × (ℝ × ℝ) × Angles → ℝ}, Measurable u →
          Measurable fun q => (circleMap 0 r (u q) - ζ q.1)⁻¹ * (circleMap 0 r (u q) - 0) :=
        fun {_} hζ {_} hu => ((hcm.comp hu).sub (hζ.comp measurable_fst)).inv.mul ((hcm.comp hu).sub_const 0)
      have hprod := (((hf (measurable_fst.comp hkm) hq.fst).mul
        (hf (measurable_snd.comp hkm) hq.snd.fst)).mul
        (hf (measurable_fst.comp hk'm) hq.snd.snd.fst)).mul
        (hf (measurable_snd.comp hk'm) hq.snd.snd.snd)
      refine (hΦ.aestronglyMeasurable.mul hprod.aestronglyMeasurable).congr
        (Eventually.of_forall fun q => ?_)
      simp only [Pi.mul_apply, Function.comp_apply]; rw [htsum q]; dsimp only [Φ]; ring
    · have hsm : Summable fun α => ‖term α q‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun α => hterm_norm α q) (hb.mul_right _)
      refine (norm_tsum_le_tsum_norm hsm).trans ?_
      rw [← tsum_mul_right]
      exact Summable.tsum_le_tsum (fun α => hterm_norm α q) hsm (hb.mul_right _)
  -- Rewrite the LHS integral to `∫ x, ∫ y, ψ x * F z x y (k x) (k' x)` and also prove joint integrability
  -- on `μ.prod volume` so we can swap `∫ x` and `∫ y`!
  have hpair_int : Integrable (fun p : X × (ℝ × ℝ) => ψ p.1 * F z p.1 p.2 (k p.1) (k' p.1))
      (μ.prod volume) := by
    have hpm : Measurable (fun p : X × (ℝ × ℝ) => ψ p.1 * F z p.1 p.2 (k p.1) (k' p.1)) :=
      (hψm.comp measurable_fst).mul
        (hF.meas.comp (measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.prodMk
          ((hkm.comp measurable_fst).prodMk (hk'm.comp measurable_fst))))))
    refine ⟨hpm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hpm.enorm.aemeasurable]
    have hlt : ∫⁻ x, ∫⁻ y : ℝ × ℝ, ∫⁻ θ : Angles, ‖∑' α, term α (x, y, θ)‖ₑ ∂torusMeasure ∂volume ∂μ < ⊤ := by
      have h1 : ∫⁻ q, ‖∑' α, term α q‖ₑ ∂(μ.prod (volume.prod torusMeasure)) < ⊤ :=
        hasFiniteIntegral_iff_enorm.mp htsum_int.2
      rw [lintegral_prod _ htsum_int.aestronglyMeasurable.enorm] at h1
      refine (lintegral_mono_ae ?_).trans_lt h1
      filter_upwards [htsum_int.prod_right_ae] with x hx
      rw [← lintegral_prod _ hx.aestronglyMeasurable.enorm]
    refine (lintegral_mono_ae ?_).trans_lt hlt
    filter_upwards [htsum_int.prod_right_ae] with x hx
    refine lintegral_mono_ae ?_
    filter_upwards [hx.prod_right_ae] with y hy
    have hy' : Integrable (fun θ : Angles =>
        ψ x * ((circleMap c R θ.1 - z)⁻¹ * (circleMap c R θ.1 - c)) *
          ((circleMap 0 r θ.2.1 - (k x).1)⁻¹ * (circleMap 0 r θ.2.1 - 0)) *
          ((circleMap 0 r θ.2.2.1 - (k x).2)⁻¹ * (circleMap 0 r θ.2.2.1 - 0)) *
          ((circleMap 0 r θ.2.2.2.1 - (k' x).1)⁻¹ * (circleMap 0 r θ.2.2.2.1 - 0)) *
          ((circleMap 0 r θ.2.2.2.2 - (k' x).2)⁻¹ * (circleMap 0 r θ.2.2.2.2 - 0)) *
          F (circleMap c R θ.1) x y (torusK r θ) (torusK' r θ)) torusMeasure :=
      hy.congr (Eventually.of_forall fun θ => htsum (x, y, θ))
    have hval := torus_cauchy hRR' hr hrρ (fun w => F w x y) (hF.holo_z x y)
      (fun w hw => hF.holo_k w hw x y) hR hz (k x) (k' x)
      ((hk1_le x).trans_lt hr₁_lt) ((hk2_le x).trans_lt hr₁_lt)
      ((hk1'_le x).trans_lt hr₁_lt) ((hk2'_le x).trans_lt hr₁_lt) (ψ x) hy'
    have heq : ψ x * F z x y (k x) (k' x) = ∫ θ : Angles, ∑' α, term α (x, y, θ) ∂torusMeasure := by
      rw [← hval]
      exact integral_congr_ae (Eventually.of_forall fun θ => (htsum (x, y, θ)).symm)
    rw [heq]
    exact enorm_integral_le_lintegral_enorm _
  have htot : ∫ q, ∑' α, term α q ∂(μ.prod (volume.prod torusMeasure)) =
      ∫ y : ℝ × ℝ, ∫ x, ψ x * F z x y (k x) (k' x) ∂μ := by
    rw [← integral_integral_swap hpair_int]
    simp_rw [htsum] at htsum_int ⊢
    refine integral_prod_of_slice htsum_int fun x hx => ?_
    dsimp only at hx ⊢
    refine integral_prod_of_slice (G := fun y => ψ x * F z x y (k x) (k' x)) hx fun y hy => ?_
    exact torus_cauchy hRR' hr hrρ (fun w => F w x y) (hF.holo_z x y) (fun w hw => hF.holo_k w hw x y)
      hR hz (k x) (k' x) ((hk1_le x).trans_lt hr₁_lt) ((hk2_le x).trans_lt hr₁_lt)
      ((hk1'_le x).trans_lt hr₁_lt) ((hk2'_le x).trans_lt hr₁_lt) (ψ x) hy
  rw [htot] at hsum
  exact hsum.congr_fun fun α => (hterm_eq α).symm

/-- Order exchange between the relative times and the spectral variable for measurable `x`-dependent
relative momenta `k, k' : X → CVec2` uniformly inside the closed polydisk of radius `r₁ < r`. -/
private lemma TorusHyp.integral_swap_var (hF : TorusHyp μ F c R' ρ C) (hC : C ≠ ⊤) (hR : 0 < R)
    (hRR' : R < R') (hr : 0 < r) (hrρ : 2 * r ≤ ρ) {z : ℂ} (hz : z ∈ Metric.ball c R)
    {r₁ : ℝ} (hr₁_lt : r₁ < r)
    {k k' : X → CVec2} (hkm : Measurable k) (hk'm : Measurable k')
    (hk_bd : ∀ x, cnorm2 (k x) ≤ r₁) (hk'_bd : ∀ x, cnorm2 (k' x) ≤ r₁)
    {ψ : X → ℂ} {M : ℝ} (hψm : Measurable ψ) (hψ : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ M) :
    ∫ y : ℝ × ℝ, ∫ x, ψ x * F z x y (k x) (k' x) ∂μ =
      ∫ x, ψ x * ∫ y : ℝ × ℝ, F z x y (k x) (k' x) ∂volume ∂μ := by
  have hzR : 0 < R - ‖z - c‖ := by
    rw [Metric.mem_ball, Complex.dist_eq] at hz; linarith
  have hgap : 0 < r - r₁ := sub_pos.mpr hr₁_lt
  let q₁ : ℝ := (r - r₁)⁻¹ * r
  have hq₁ : 0 < q₁ := mul_pos (inv_pos.mpr hgap) hr
  let K : ℝ := (R - ‖z - c‖)⁻¹ * R * q₁ * q₁ * q₁ * q₁
  have hK : 0 < K := by
    have := inv_pos.mpr hzR
    dsimp only [K]; positivity
  -- The Cauchy weight on the torus and its uniform bound
  let wt : X → Angles → ℂ := fun x t =>
    1 * ((circleMap c R t.1 - z)⁻¹ * (circleMap c R t.1 - c)) *
      ((circleMap 0 r t.2.1 - (k x).1)⁻¹ * (circleMap 0 r t.2.1 - 0)) *
      ((circleMap 0 r t.2.2.1 - (k x).2)⁻¹ * (circleMap 0 r t.2.2.1 - 0)) *
      ((circleMap 0 r t.2.2.2.1 - (k' x).1)⁻¹ * (circleMap 0 r t.2.2.2.1 - 0)) *
      ((circleMap 0 r t.2.2.2.2 - (k' x).2)⁻¹ * (circleMap 0 r t.2.2.2.2 - 0))
  have hfac : ∀ (θ : ℝ) {ζ : ℂ}, ‖ζ‖ ≤ r₁ →
      ‖(circleMap 0 r θ - ζ)⁻¹ * (circleMap 0 r θ - 0)‖ ≤ q₁ := by
    intro θ ζ hζ
    have h1 : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
    have h2 := norm_sub_norm_le (circleMap 0 r θ) ζ
    rw [h1] at h2
    rw [norm_mul, norm_inv, sub_zero, h1]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hgap (by linarith)) hr.le
  have hfac₀ : ∀ θ : ℝ, ‖(circleMap c R θ - z)⁻¹ * (circleMap c R θ - c)‖ ≤ (R - ‖z - c‖)⁻¹ * R := by
    intro θ
    have h1 : ∀ ϑ : ℝ, ‖circleMap c R ϑ - c‖ = R := fun ϑ => by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR]
    rw [norm_mul, norm_inv, h1]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hzR (le_norm_sub_of_circle h1 θ)) hR.le
  have hk1 : ∀ x, ‖(k x).1‖ ≤ r₁ := fun x => (norm_fst_le_cnorm2 (k x)).trans (hk_bd x)
  have hk2 : ∀ x, ‖(k x).2‖ ≤ r₁ := fun x => (norm_snd_le_cnorm2 (k x)).trans (hk_bd x)
  have hk1' : ∀ x, ‖(k' x).1‖ ≤ r₁ := fun x => (norm_fst_le_cnorm2 (k' x)).trans (hk'_bd x)
  have hk2' : ∀ x, ‖(k' x).2‖ ≤ r₁ := fun x => (norm_snd_le_cnorm2 (k' x)).trans (hk'_bd x)
  have hwt : ∀ x t, ‖wt x t‖ ≤ K := by
    intro x t
    dsimp only [wt, K]
    rw [one_mul]
    exact norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (hfac₀ _)
      (hfac _ (hk1 x))) (hfac _ (hk2 x))) (hfac _ (hk1' x))) (hfac _ (hk2' x))
  have hwt_meas : ∀ x, Measurable (wt x) := by
    intro x
    have hcm : ∀ a b, Measurable (circleMap a b) := fun a b => (continuous_circleMap a b).measurable
    dsimp only [wt]
    fun_prop (disch := assumption)
  -- Pointwise domination by the torus average
  have hFm := hF.measurable_onTorus R r
  have hpt : ∀ x (y : ℝ × ℝ), ‖F z x y (k x) (k' x)‖ₑ ≤ ENNReal.ofReal K *
      ∫⁻ t, ‖F (circleMap c R t.1) x y (torusK r t) (torusK' r t)‖ₑ ∂torusMeasure := by
    intro x y
    by_cases htop : ∫⁻ t, ‖F (circleMap c R t.1) x y (torusK r t) (torusK' r t)‖ₑ ∂torusMeasure = ⊤
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK).ne']
      exact le_top
    have hGi : Integrable (fun t => F (circleMap c R t.1) x y (torusK r t) (torusK' r t)) torusMeasure :=
      ⟨(hFm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable,
        hasFiniteIntegral_iff_enorm.mpr (lt_top_iff_ne_top.mpr htop)⟩
    have hint := hGi.bdd_mul (hwt_meas x).aestronglyMeasurable (Eventually.of_forall (hwt x))
    have hval := torus_cauchy hRR' hr hrρ (fun w => F w x y) (hF.holo_z x y)
      (fun w hw => hF.holo_k w hw x y) hR hz (k x) (k' x)
      ((hk1 x).trans_lt hr₁_lt) ((hk2 x).trans_lt hr₁_lt)
      ((hk1' x).trans_lt hr₁_lt) ((hk2' x).trans_lt hr₁_lt) 1 hint
    rw [one_mul] at hval
    rw [← hval, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
    rw [enorm_mul]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hwt x t)
  -- Joint integrability and Fubini
  have hm : Measurable (fun q : X × (ℝ × ℝ) => F z q.1 q.2 (k q.1) (k' q.1)) :=
    hF.meas.comp (measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.prodMk
      ((hkm.comp measurable_fst).prodMk (hk'm.comp measurable_fst)))))
  have hi : Integrable (fun q : X × (ℝ × ℝ) => F z q.1 q.2 (k q.1) (k' q.1)) (μ.prod volume) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
    calc ∫⁻ x, ∫⁻ y : ℝ × ℝ, ‖F z x y (k x) (k' x)‖ₑ ∂volume ∂μ
        ≤ ∫⁻ x, ∫⁻ y : ℝ × ℝ, ENNReal.ofReal K *
            ∫⁻ t, ‖F (circleMap c R t.1) x y (torusK r t) (torusK' r t)‖ₑ ∂torusMeasure ∂volume ∂μ :=
          lintegral_mono fun x => lintegral_mono fun y => hpt x y
      _ = ENNReal.ofReal K * ∫⁻ x, ∫⁻ p : (ℝ × ℝ) × Angles,
            ‖F (circleMap c R p.2.1) x p.1 (torusK r p.2) (torusK' r p.2)‖ₑ
              ∂(volume.prod torusMeasure) ∂μ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x => ?_
          have hsl : Measurable (fun p : (ℝ × ℝ) × Angles =>
              ‖F (circleMap c R p.2.1) x p.1 (torusK r p.2) (torusK' r p.2)‖ₑ) :=
            hFm.enorm.comp (measurable_const.prodMk measurable_id)
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod _ hsl.aemeasurable]
      _ ≤ ENNReal.ofReal K * C := by
          gcongr
          exact hF.lintegral_onTorus hR hRR' hr hrρ
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC.lt_top
  have hψi := hi.bdd_mul (hψm.comp measurable_fst).aestronglyMeasurable
    (Measure.quasiMeasurePreserving_fst.ae hψ)
  rw [← integral_integral_swap (f := fun x y => ψ x * F z x y (k x) (k' x)) hψi]
  exact integral_congr_ae (Eventually.of_forall fun x => integral_const_mul _ _)

end TorusCoef

/-! #### The pair of external-derivative kernels as a function of the momenta -/

private lemma measurable_cpow_right (c : ℂ) : Measurable (fun w : ℂ => w ^ c) := by
  have heq : (fun w : ℂ => w ^ c) =
      fun w : ℂ => if w = 0 then (if c = 0 then 1 else 0) else Complex.exp (Complex.log w * c) := by
    ext w; exact Complex.cpow_def w c
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (Complex.continuous_exp.measurable.comp (Complex.measurable_log.mul measurable_const))

private lemma measurable_comegaPlus (m : ℝ) :
    Measurable (fun q : Vec2 × CVec2 => comegaPlus m q.1 q.2) := by
  unfold comegaPlus cdot2; exact (measurable_cpow_right _).comp (by fun_prop)

private lemma measurable_comegaMinus (m : ℝ) :
    Measurable (fun q : Vec2 × CVec2 => comegaMinus m q.1 q.2) := by
  unfold comegaMinus cdot2; exact (measurable_cpow_right _).comp (by fun_prop)

private lemma measurable_kernelL :
    Measurable (fun t : ℂ × ℂ × ℂ × ℝ => lszKernelL t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  have hmid : Measurable (fun t : ℂ × ℂ × ℂ × ℝ => lszMiddleIntegral t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    unfold lszMiddleIntegral
    have hle : MeasurableSet { t : ℂ × ℂ × ℂ × ℝ | (0 : ℝ) ≤ t.2.2.2 } :=
      measurableSet_le measurable_const (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hz1 : MeasurableSet { t : ℂ × ℂ × ℂ × ℝ | t.2.1 - t.2.2.1 - t.1 = 0 } :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    have hz2 : MeasurableSet { t : ℂ × ℂ × ℂ × ℝ | t.2.2.1 - t.2.1 - t.1 = 0 } :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    have hbr1 : Measurable (fun t : ℂ × ℂ × ℂ × ℝ =>
        if t.2.1 - t.2.2.1 - t.1 = 0 then
          (t.2.2.2 : ℂ) * Complex.exp ((t.1 / 2 - t.2.1) * (t.2.2.2 : ℂ))
        else
          Complex.exp ((t.1 / 2 - t.2.1) * (t.2.2.2 : ℂ)) *
            (Complex.exp ((t.2.1 - t.2.2.1 - t.1) * (t.2.2.2 : ℂ)) - 1) / (t.2.1 - t.2.2.1 - t.1)) :=
      Measurable.ite hz1 (by fun_prop) (by fun_prop)
    have hbr2 : Measurable (fun t : ℂ × ℂ × ℂ × ℝ =>
        if t.2.2.1 - t.2.1 - t.1 = 0 then
          -(t.2.2.2 : ℂ) * Complex.exp ((t.1 / 2 + t.2.1) * (t.2.2.2 : ℂ))
        else
          Complex.exp ((t.1 / 2 + t.2.1) * (t.2.2.2 : ℂ)) *
            (1 - Complex.exp ((t.2.2.1 - t.2.1 - t.1) * (t.2.2.2 : ℂ))) / (t.2.2.1 - t.2.1 - t.1)) :=
      Measurable.ite hz2 (by fun_prop) (by fun_prop)
    exact Measurable.ite hle hbr1 hbr2
  unfold lszKernelL
  have hmin : Measurable (fun t : ℂ × ℂ × ℂ × ℝ => min (0 : ℝ) t.2.2.2) :=
    measurable_const.min (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hmax : Measurable (fun t : ℂ × ℂ × ℂ × ℝ => max (0 : ℝ) t.2.2.2) :=
    measurable_const.max (measurable_snd.comp (measurable_snd.comp measurable_snd))
  refine (by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => 1 / (4 * t.2.1 * t.2.2.1)).mul ?_
  refine ((Measurable.cexp ?_).add ((by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ =>
    t.2.1 + t.2.2.1 - t.1).mul hmid)).add ?_
  · exact (by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => (t.1 / 2 - t.2.1) * (t.2.2.2 : ℂ)).add
      ((by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => t.2.1 + t.2.2.1 - t.1).mul
        (Complex.continuous_ofReal.measurable.comp hmin))
  · exact (by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ =>
      (t.2.1 + t.2.2.1 - t.1) / (t.2.1 + t.2.2.1 + t.1)).mul
      (Measurable.cexp ((by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ =>
        (t.1 / 2 + t.2.1) * (t.2.2.2 : ℂ)).sub
        ((by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => t.2.1 + t.2.2.1 + t.1).mul
          (Complex.continuous_ofReal.measurable.comp hmax))))

/-- Exponential absorption of the shifted kernel growth. -/
private lemma shifted_growth_absorb {c : ℝ} (hc : 0 < c) (s u : ℝ) :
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

/-- The middle integral is holomorphic along any holomorphic pair of energies, including across
the removable zeros of its denominators. -/
private lemma differentiableAt_middleIntegral {z : ℂ} {r : ℝ} {ω₁ ω₂ : ℂ → ℂ} {ζ : ℂ}
    (h1 : DifferentiableAt ℂ ω₁ ζ) (h2 : DifferentiableAt ℂ ω₂ ζ) :
    DifferentiableAt ℂ (fun ξ => lszMiddleIntegral z (ω₁ ξ) (ω₂ ξ) r) ζ := by
  let g : ℂ → ℂ := fun w => Complex.exp (w * (r : ℂ))
  have hg : Differentiable ℂ g := by fun_prop
  have hslope : Differentiable ℂ (dslope g 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := Set.univ) univ_mem).mpr
      hg.differentiableOn)
  have hd : deriv g 0 = (r : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ => w * (r : ℂ)) (r : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (r : ℂ)
    have h2 : HasDerivAt g (Complex.exp ((0 : ℂ) * (r : ℂ)) * (r : ℂ)) 0 := h1.cexp
    rw [h2.deriv]
    simp
  by_cases hr : 0 ≤ r
  · have heq : (fun ξ : ℂ => lszMiddleIntegral z (ω₁ ξ) (ω₂ ξ) r) =
        (fun ξ : ℂ => Complex.exp ((z / 2 - ω₁ ξ) * (r : ℂ)) * dslope g 0 (ω₁ ξ - ω₂ ξ - z)) := by
      ext ξ
      unfold lszMiddleIntegral
      simp only [hr, ↓reduceIte, dslope]
      by_cases hα : ω₁ ξ - ω₂ ξ - z = 0
      · simp only [hα, ↓reduceIte, Function.update_self, hd]; ring
      · simp only [hα, ↓reduceIte, Function.update_of_ne hα, slope_def_field, g,
          zero_mul, Complex.exp_zero, sub_zero]
        ring
    rw [heq]
    exact (((h1.const_sub _).mul_const _).cexp).mul
      ((hslope _).comp ζ ((h1.sub h2).sub_const z))
  · have heq : (fun ξ : ℂ => lszMiddleIntegral z (ω₁ ξ) (ω₂ ξ) r) =
        (fun ξ : ℂ => -Complex.exp ((z / 2 + ω₁ ξ) * (r : ℂ)) * dslope g 0 (ω₂ ξ - ω₁ ξ - z)) := by
      ext ξ
      unfold lszMiddleIntegral
      simp only [hr, ↓reduceIte, dslope]
      by_cases hβ : ω₂ ξ - ω₁ ξ - z = 0
      · simp only [hβ, ↓reduceIte, Function.update_self, hd]; ring
      · simp only [hβ, ↓reduceIte, Function.update_of_ne hβ, slope_def_field, g,
          zero_mul, Complex.exp_zero, sub_zero]
        ring
    rw [heq]
    exact (((h1.const_add _).mul_const _).cexp.neg).mul
      ((hslope _).comp ζ ((h2.sub h1).sub_const z))

private lemma differentiableAt_kernelL {z : ℂ} {r : ℝ} {ω₁ ω₂ : ℂ → ℂ} {ζ : ℂ}
    (h1 : DifferentiableAt ℂ ω₁ ζ) (h2 : DifferentiableAt ℂ ω₂ ζ)
    (hne1 : ω₁ ζ ≠ 0) (hne2 : ω₂ ζ ≠ 0) (hne : ω₁ ζ + ω₂ ζ + z ≠ 0) :
    DifferentiableAt ℂ (fun ξ => lszKernelL z (ω₁ ξ) (ω₂ ξ) r) ζ := by
  unfold lszKernelL
  have hmid := differentiableAt_middleIntegral (z := z) (r := r) h1 h2
  have hΩ : DifferentiableAt ℂ (fun ξ => ω₁ ξ + ω₂ ξ) ζ := h1.add h2
  refine DifferentiableAt.mul ?_ (((DifferentiableAt.cexp ?_).add
    ((hΩ.sub_const z).mul hmid)).add (((hΩ.sub_const z).div (hΩ.add_const z) hne).mul
      (DifferentiableAt.cexp ?_)))
  · exact (differentiableAt_const _).div ((h1.const_mul 4).mul h2)
      (mul_ne_zero (mul_ne_zero (by norm_num) hne1) hne2)
  · exact ((h1.const_sub _).mul_const _).add ((hΩ.sub_const z).mul_const _)
  · exact ((h1.const_add _).mul_const _).sub ((hΩ.add_const z).mul_const _)

/-- The complex square root of the shifted energy is holomorphic wherever it is close to `m`. -/
private lemma differentiableAt_sqrt_of_near {m : ℝ} (hm : 0 < m) {h : ℂ → ℂ} {ζ : ℂ}
    (hh : DifferentiableAt ℂ h ζ)
    (hnear : ‖h ζ ^ ((1 / 2 : ℝ) : ℂ) - (m : ℂ)‖ < m / 2) :
    DifferentiableAt ℂ (fun ξ => h ξ ^ ((1 / 2 : ℝ) : ℂ)) ζ := by
  refine hh.cpow_const (Or.inl ?_)
  set a : ℂ := h ζ ^ ((1 / 2 : ℝ) : ℂ) with ha
  have hsq : h ζ = a ^ 2 := by
    have he : ((1 / 2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ)⁻¹ := by push_cast; norm_num
    rw [ha, he]
    exact (Complex.cpow_nat_inv_pow (h ζ) two_ne_zero).symm
  have hre : |a.re - m| < m / 2 := by
    simpa [Complex.sub_re] using lt_of_le_of_lt (Complex.abs_re_le_norm (a - (m : ℂ))) hnear
  have him : |a.im| < m / 2 := by
    simpa [Complex.sub_im] using lt_of_le_of_lt (Complex.abs_im_le_norm (a - (m : ℂ))) hnear
  rw [hsq, sq, Complex.mul_re]
  have h1 := (abs_lt.mp hre).1
  have h2 := abs_lt.mp him
  nlinarith [h2.1, h2.2]

/-- Product of the two external-derivative kernels. -/
private def pairKernel (m s s' : ℝ) (z : ℂ) (P : Vec2) (y : ℝ × ℝ) (k k' : CVec2) : ℂ :=
  lszKernelL z (comegaPlus m P k) (comegaMinus m P k) (s - y.1) *
    lszKernelL z (comegaPlus m P k') (comegaMinus m P k') (s' - y.2)

private lemma measurable_pairKernel (m s s' : ℝ) :
    Measurable (fun t : ℂ × Vec2 × (ℝ × ℝ) × CVec2 × CVec2 =>
      pairKernel m s s' t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
  have hP : Measurable (fun t : ℂ × Vec2 × (ℝ × ℝ) × CVec2 × CVec2 => t.2.1) :=
    measurable_snd.fst
  have hk : Measurable (fun t : ℂ × Vec2 × (ℝ × ℝ) × CVec2 × CVec2 => t.2.2.2.1) :=
    measurable_snd.snd.snd.fst
  have hk' : Measurable (fun t : ℂ × Vec2 × (ℝ × ℝ) × CVec2 × CVec2 => t.2.2.2.2) :=
    measurable_snd.snd.snd.snd
  have hy : Measurable (fun t : ℂ × Vec2 × (ℝ × ℝ) × CVec2 × CVec2 => t.2.2.1) :=
    measurable_snd.snd.fst
  exact (measurable_kernelL.comp (measurable_fst.prodMk
    (((measurable_comegaPlus m).comp (hP.prodMk hk)).prodMk
      (((measurable_comegaMinus m).comp (hP.prodMk hk)).prodMk (hy.fst.const_sub s))))).mul
    (measurable_kernelL.comp (measurable_fst.prodMk
      (((measurable_comegaPlus m).comp (hP.prodMk hk')).prodMk
        (((measurable_comegaMinus m).comp (hP.prodMk hk')).prodMk (hy.snd.const_sub s')))))

/-- Uniform analytic control of the kernel pair near rest. -/
private lemma pairKernel_near_rest {m r₀ c_J : ℝ} (s s' : ℝ) (hm : 0 < m) (hr₀ : 0 < r₀)
    (hcJ : 0 < c_J) :
    ∃ ρ R' M_L : ℝ, 0 < ρ ∧ ρ ≤ r₀ ∧ 0 < R' ∧ R' ≤ r₀ ∧ 0 < M_L ∧
      (∀ z ∈ Metric.ball ((2 * m : ℝ) : ℂ) R', ∀ P : Vec2, norm2 P < ρ → ∀ (y : ℝ × ℝ) (k k' : CVec2),
        cnorm2 k < ρ → cnorm2 k' < ρ →
          ‖pairKernel m s s' z P y k k'‖ ≤ M_L * Real.exp ((c_J / 2) * (|y.1| + |y.2|))) ∧
      (∀ P : Vec2, norm2 P < ρ → ∀ (y : ℝ × ℝ) (k k' : CVec2), cnorm2 k < ρ → cnorm2 k' < ρ →
        DifferentiableOn ℂ (fun z => pairKernel m s s' z P y k k')
          (Metric.ball ((2 * m : ℝ) : ℂ) R')) ∧
      (∀ z ∈ Metric.ball ((2 * m : ℝ) : ℂ) R', ∀ P : Vec2, norm2 P < ρ → ∀ y : ℝ × ℝ,
        SeparateHolo4 ρ (pairKernel m s s' z P y)) := by
  obtain ⟨δ₀, C_L, hδ₀_pos, hCL_pos, hL_bound₀⟩ :=
    Proofs.sec6_lsz_kernel_holo_and_bound.2 m (c_J / 4) hm (by positivity)
  let δ : ℝ := min δ₀ (m / 4)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
  have hδ_le_m4 : δ ≤ m / 4 := min_le_right _ _
  have hδ_le : δ ≤ δ₀ := min_le_left _ _
  obtain ⟨r_ω, hr_ω_pos, hcomega₀⟩ := Proofs.sec6_comega_near_rest hm hδ_pos
  let ρ : ℝ := min r_ω r₀
  have hcomega : ∀ (P : Vec2) (k : CVec2), norm2 P < ρ → cnorm2 k < ρ →
      ‖comegaPlus m P k - (m : ℂ)‖ < δ ∧ ‖comegaMinus m P k - (m : ℂ)‖ < δ ∧
        comegaPlus m P k ≠ 0 ∧ comegaMinus m P k ≠ 0 := fun P k hP hk =>
    hcomega₀ P k (hP.trans_le (min_le_left _ _)) (hk.trans_le (min_le_left _ _))
  have hzδ : ∀ z ∈ Metric.ball ((2 * m : ℝ) : ℂ) (min r₀ δ), ‖z - (2 * m : ℂ)‖ < δ := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    push_cast at hz
    exact hz.trans_le (min_le_right _ _)
  have hsum : ∀ (z ω₁ ω₂ : ℂ), ‖z - (2 * m : ℂ)‖ < δ → ‖ω₁ - (m : ℂ)‖ < δ → ‖ω₂ - (m : ℂ)‖ < δ →
      ω₁ + ω₂ + z ≠ 0 := by
    intro z ω₁ ω₂ hz h1 h2 h0
    have hre_z : |z.re - 2 * m| < δ := by
      simpa [Complex.sub_re] using lt_of_le_of_lt (Complex.abs_re_le_norm (z - (2 * m : ℂ))) hz
    have hre_1 : |ω₁.re - m| < δ := by
      simpa [Complex.sub_re] using lt_of_le_of_lt (Complex.abs_re_le_norm (ω₁ - (m : ℂ))) h1
    have hre_2 : |ω₂.re - m| < δ := by
      simpa [Complex.sub_re] using lt_of_le_of_lt (Complex.abs_re_le_norm (ω₂ - (m : ℂ))) h2
    have hre : (ω₁ + ω₂ + z).re = 0 := by rw [h0]; simp
    simp only [Complex.add_re] at hre
    linarith [(abs_lt.mp hre_z).1, (abs_lt.mp hre_1).1, (abs_lt.mp hre_2).1]
  let N : ℝ → ℝ := fun t => C_L * (1 + |t| + 4 / c_J) * Real.exp ((c_J / 4) * |t|)
  have hN : ∀ t, 0 < N t := fun t => by dsimp only [N]; positivity
  have hone : ∀ (t u : ℝ) (z : ℂ), ‖z - (2 * m : ℂ)‖ < δ → ∀ (P : Vec2) (k : CVec2),
      norm2 P < ρ → cnorm2 k < ρ →
      ‖lszKernelL z (comegaPlus m P k) (comegaMinus m P k) (t - u)‖ ≤
        N t * Real.exp ((c_J / 2) * |u|) := by
    intro t u z hz P k hP hk
    obtain ⟨h1, h2, -, -⟩ := hcomega P k hP hk
    have hb := hL_bound₀ z _ _ (t - u) (hz.trans_le hδ_le) (h1.trans_le hδ_le) (h2.trans_le hδ_le)
    have ha := mul_le_mul_of_nonneg_left (shifted_growth_absorb hcJ t u) hCL_pos.le
    dsimp only [N]
    linarith
  have hholo : ∀ (z : ℂ), ‖z - (2 * m : ℂ)‖ < δ → ∀ (P : Vec2), norm2 P < ρ → ∀ (r : ℝ)
      (κ : ℂ → CVec2) (ζ : ℂ), DifferentiableAt ℂ (fun ξ => (κ ξ).1) ζ →
      DifferentiableAt ℂ (fun ξ => (κ ξ).2) ζ → cnorm2 (κ ζ) < ρ →
      DifferentiableAt ℂ (fun ξ => lszKernelL z (comegaPlus m P (κ ξ)) (comegaMinus m P (κ ξ)) r) ζ := by
    intro z hz P hP r κ ζ hκ1 hκ2 hκ
    obtain ⟨h1, h2, h3, h4⟩ := hcomega P (κ ζ) hP hκ
    have hδm : δ ≤ m / 2 := by linarith
    have hp : DifferentiableAt ℂ (fun ξ => comegaPlus m P (κ ξ)) ζ := by
      refine differentiableAt_sqrt_of_near hm ?_ (h1.trans_le hδm)
      unfold cdot2
      exact (((hκ1.const_add _).mul (hκ1.const_add _)).add
        ((hκ2.const_add _).mul (hκ2.const_add _))).const_add _
    have hq : DifferentiableAt ℂ (fun ξ => comegaMinus m P (κ ξ)) ζ := by
      refine differentiableAt_sqrt_of_near hm ?_ (h2.trans_le hδm)
      unfold cdot2
      exact (((hκ1.const_sub _).mul (hκ1.const_sub _)).add
        ((hκ2.const_sub _).mul (hκ2.const_sub _))).const_add _
    exact differentiableAt_kernelL hp hq h3 h4 (hsum z _ _ hz h1 h2)
  refine ⟨ρ, min r₀ δ, N s * N s', lt_min hr_ω_pos hr₀, min_le_right _ _, lt_min hr₀ hδ_pos,
    min_le_left _ _, mul_pos (hN s) (hN s'), ?_, ?_, ?_⟩
  · intro z hz P hP y k k' hk hk'
    rw [pairKernel, norm_mul]
    calc _ ≤ (N s * Real.exp ((c_J / 2) * |y.1|)) * (N s' * Real.exp ((c_J / 2) * |y.2|)) :=
          mul_le_mul (hone s y.1 z (hzδ z hz) P k hP hk) (hone s' y.2 z (hzδ z hz) P k' hP hk')
            (norm_nonneg _) (mul_pos (hN s) (Real.exp_pos _)).le
      _ = N s * N s' * Real.exp ((c_J / 2) * (|y.1| + |y.2|)) := by
          rw [mul_add, Real.exp_add]; ring
  · intro P hP y k k' hk hk'
    have hsub : ∀ k : CVec2, cnorm2 k < ρ → Metric.ball ((2 * m : ℝ) : ℂ) (min r₀ δ) ⊆
        {z : ℂ | z ≠ -(comegaPlus m P k + comegaMinus m P k)} := by
      intro k hk z hz h0
      obtain ⟨h1, h2, -, -⟩ := hcomega P k hP hk
      exact hsum z _ _ (hzδ z hz) h1 h2 (by rw [h0]; ring)
    exact ((Proofs.sec6_lsz_kernel_holo_and_bound.1 _ _ (s - y.1)).mono (hsub k hk)).mul
      ((Proofs.sec6_lsz_kernel_holo_and_bound.1 _ _ (s' - y.2)).mono (hsub k' hk'))
  · intro z hz P hP y
    have hz' := hzδ z hz
    refine ⟨fun k2 k1' k2' ζ hζ => ?_, fun k1 k1' k2' ζ hζ => ?_, fun k1 k2 k2' ζ hζ => ?_,
      fun k1 k2 k1' ζ hζ => ?_⟩
    · exact ((hholo z hz' P hP _ (fun ξ => (ξ, k2)) ζ differentiableAt_id (differentiableAt_const _)
        hζ.1).mul_const _).differentiableWithinAt
    · exact ((hholo z hz' P hP _ (fun ξ => (k1, ξ)) ζ (differentiableAt_const _) differentiableAt_id
        hζ.1).mul_const _).differentiableWithinAt
    · exact ((hholo z hz' P hP _ (fun ξ => (ξ, k2')) ζ differentiableAt_id (differentiableAt_const _)
        hζ.2).const_mul _).differentiableWithinAt
    · exact ((hholo z hz' P hP _ (fun ξ => (k1', ξ)) ζ (differentiableAt_const _) differentiableAt_id
        hζ.2).const_mul _).differentiableWithinAt

/-! #### Assembly: cut densities and `L¹` bounds -/

private lemma SeparateHolo4.mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') {f : CVec2 → CVec2 → ℂ}
    (hf : SeparateHolo4 ρ' f) : SeparateHolo4 ρ f :=
  ⟨fun a b d => (hf.1 a b d).mono fun _ hζ => ⟨hζ.1.trans_le h, hζ.2.trans_le h⟩,
    fun a b d => (hf.2.1 a b d).mono fun _ hζ => ⟨hζ.1.trans_le h, hζ.2.trans_le h⟩,
    fun a b d => (hf.2.2.1 a b d).mono fun _ hζ => ⟨hζ.1.trans_le h, hζ.2.trans_le h⟩,
    fun a b d => (hf.2.2.2 a b d).mono fun _ hζ => ⟨hζ.1.trans_le h, hζ.2.trans_le h⟩⟩

private lemma SeparateHolo4.mul {ρ : ℝ} {f g : CVec2 → CVec2 → ℂ} (hf : SeparateHolo4 ρ f)
    (hg : SeparateHolo4 ρ g) : SeparateHolo4 ρ (fun k k' => f k k' * g k k') :=
  ⟨fun a b d => (hf.1 a b d).mul (hg.1 a b d), fun a b d => (hf.2.1 a b d).mul (hg.2.1 a b d),
    fun a b d => (hf.2.2.1 a b d).mul (hg.2.2.1 a b d),
    fun a b d => (hf.2.2.2 a b d).mul (hg.2.2.2 a b d)⟩

private lemma separateHolo4_zero (ρ : ℝ) : SeparateHolo4 ρ (fun _ _ => 0) :=
  ⟨fun _ _ _ => differentiableOn_const 0, fun _ _ _ => differentiableOn_const 0,
    fun _ _ _ => differentiableOn_const 0, fun _ _ _ => differentiableOn_const 0⟩

private lemma integrable_exp_neg_abs_pair {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ × ℝ => Real.exp (-a * (|y.1| + |y.2|))) := by
  have h1 : Integrable (fun u : ℝ => Real.exp (-a * |u|)) := by
    have hIoi : IntegrableOn (fun u : ℝ => Real.exp (-a * |u|)) (Set.Ioi (0 : ℝ)) :=
      (exp_neg_integrableOn_Ioi 0 ha).congr_fun
        (fun u hu => by dsimp only; rw [abs_of_pos hu]) measurableSet_Ioi
    have hIic : IntegrableOn (fun u : ℝ => Real.exp (-a * |u|)) (Set.Iic (0 : ℝ)) := by
      have h1 := hIoi.comp_neg
      have hset : -Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
      rw [hset] at h1
      exact (integrableOn_Iic_iff_integrableOn_Iio).mpr
        (h1.congr_fun (fun u _ => by dsimp only; rw [abs_neg]) measurableSet_Iio)
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  exact (h1.mul_prod h1).congr (Eventually.of_forall fun y => by
    dsimp only; rw [← Real.exp_add]; congr 1; ring)

/-- Tonelli mass of the exponential weight left after the kernel growth is absorbed. -/
private def expMass (c_J : ℝ) : ENNReal :=
  ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (Real.exp (-(c_J / 2) * (|y.1| + |y.2|)))

private lemma expMass_ne_top {c_J : ℝ} (hcJ : 0 < c_J) : expMass c_J ≠ ⊤ := by
  have h := (integrable_exp_neg_abs_pair (half_pos hcJ)).lintegral_lt_top
  exact h.ne

/-- The product of the kernel pair with a spectral density, cut off in the total momentum. -/
private def cutDensity {X : Type*} (m s s' ρ : ℝ) (π : X → Vec2)
    (J : ℂ → X → ℝ → ℝ → CVec2 → CVec2 → ℂ) (z : ℂ) (x : X) (y : ℝ × ℝ) (k k' : CVec2) : ℂ :=
  if norm2 (π x) < ρ then pairKernel m s s' z (π x) y k k' * J z x y.1 y.2 k k' else 0

private lemma measurable_norm2 : Measurable norm2 := by
  unfold norm2 normSq2 dot2; fun_prop

/-- Verification of the coefficient-extraction hypotheses for a cut density. -/
private lemma torusHyp_cutDensity {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {m s s' ρ r₀ R' M_L C_J c_J : ℝ} {c : ℂ} (hρ : ρ ≤ r₀) (hR' : R' ≤ r₀) (hML : 0 < M_L)
    (hGbd : ∀ z ∈ Metric.ball c R', ∀ P : Vec2, norm2 P < ρ → ∀ (y : ℝ × ℝ) (k k' : CVec2),
      cnorm2 k < ρ → cnorm2 k' < ρ →
        ‖pairKernel m s s' z P y k k'‖ ≤ M_L * Real.exp ((c_J / 2) * (|y.1| + |y.2|)))
    (hGz : ∀ P : Vec2, norm2 P < ρ → ∀ (y : ℝ × ℝ) (k k' : CVec2), cnorm2 k < ρ → cnorm2 k' < ρ →
      DifferentiableOn ℂ (fun z => pairKernel m s s' z P y k k') (Metric.ball c R'))
    (hGk : ∀ z ∈ Metric.ball c R', ∀ P : Vec2, norm2 P < ρ → ∀ y : ℝ × ℝ,
      SeparateHolo4 ρ (pairKernel m s s' z P y))
    {π : X → Vec2} (hπ : Measurable π) {J : ℂ → X → ℝ → ℝ → CVec2 → CVec2 → ℂ}
    (hJm : Measurable (fun q : ℂ × X × ℝ × ℝ × CVec2 × CVec2 =>
      J q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2))
    (hJz : ∀ k k' : CVec2, cnorm2 k < r₀ → cnorm2 k' < r₀ → ∀ (x : X) (u v : ℝ),
      DifferentiableOn ℂ (fun z => J z x u v k k') (Metric.ball c r₀))
    (hJk : ∀ z ∈ Metric.ball c r₀, ∀ (x : X) (u v : ℝ), SeparateHolo4 r₀ (fun k k' => J z x u v k k'))
    (hJbd : ∀ k k' : CVec2, cnorm2 k < r₀ → cnorm2 k' < r₀ → ∀ z ∈ Metric.ball c r₀, ∀ u v : ℝ,
      Integrable (fun x => J z x u v k k') μ ∧
        ∫ x, ‖J z x u v k k'‖ ∂μ ≤ C_J * Real.exp (-c_J * (|u| + |v|))) :
    TorusHyp μ (cutDensity m s s' ρ π J) c R' ρ (ENNReal.ofReal (M_L * C_J) * expMass c_J) := by
  have hmeas : Measurable (fun t : ℂ × X × (ℝ × ℝ) × CVec2 × CVec2 =>
      cutDensity m s s' ρ π J t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
    have h1 : Measurable (fun t : ℂ × X × (ℝ × ℝ) × CVec2 × CVec2 =>
        (t.1, π t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)) := by fun_prop
    have h2 : Measurable (fun t : ℂ × X × (ℝ × ℝ) × CVec2 × CVec2 =>
        (t.1, t.2.1, t.2.2.1.1, t.2.2.1.2, t.2.2.2.1, t.2.2.2.2)) := by fun_prop
    have h3 : MeasurableSet {t : ℂ × X × (ℝ × ℝ) × CVec2 × CVec2 | norm2 (π t.2.1) < ρ} :=
      measurableSet_lt (measurable_norm2.comp (hπ.comp measurable_snd.fst)) measurable_const
    have h4 := (measurable_pairKernel m s s').comp h1
    have h5 := hJm.comp h2
    exact Measurable.ite h3 (h4.mul h5) measurable_const
  refine ⟨hmeas, fun x y k k' hk hk' => ?_, fun z hz x y => ?_, fun z hz k k' hk hk' => ?_⟩
  · unfold cutDensity
    by_cases hx : norm2 (π x) < ρ
    · simp only [hx, ↓reduceIte]
      exact (hGz _ hx y k k' hk hk').mul ((hJz k k' (hk.trans_le hρ) (hk'.trans_le hρ) x y.1 y.2).mono
        (Metric.ball_subset_ball hR'))
    · simp only [hx, ↓reduceIte]
      exact differentiableOn_const 0
  · unfold cutDensity
    by_cases hx : norm2 (π x) < ρ
    · simp only [hx, ↓reduceIte]
      exact (hGk z hz _ hx y).mul ((hJk z (Metric.ball_subset_ball hR' hz) x y.1 y.2).mono hρ)
    · simp only [hx, ↓reduceIte]
      exact separateHolo4_zero ρ
  · have hzm : Measurable (fun q : X × (ℝ × ℝ) => ‖cutDensity m s s' ρ π J z q.1 q.2 k k'‖ₑ) :=
      (hmeas.comp (by fun_prop : Measurable fun q : X × (ℝ × ℝ) => (z, q.1, q.2, k, k'))).enorm
    rw [lintegral_lintegral_swap hzm.aemeasurable, expMass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    obtain ⟨hJi, hJb⟩ := hJbd k k' (hk.trans_le hρ) (hk'.trans_le hρ) z
      (Metric.ball_subset_ball hR' hz) y.1 y.2
    have hpt : ∀ x, ‖cutDensity m s s' ρ π J z x y k k'‖ₑ ≤
        ENNReal.ofReal (M_L * Real.exp ((c_J / 2) * (|y.1| + |y.2|))) * ‖J z x y.1 y.2 k k'‖ₑ := by
      intro x
      unfold cutDensity
      by_cases hx : norm2 (π x) < ρ
      · simp only [hx, ↓reduceIte, enorm_mul]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hGbd z hz _ hx y k k' hk hk')
      · simp [hx]
    calc ∫⁻ x, ‖cutDensity m s s' ρ π J z x y k k'‖ₑ ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (M_L * Real.exp ((c_J / 2) * (|y.1| + |y.2|))) *
            ‖J z x y.1 y.2 k k'‖ₑ ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (M_L * Real.exp ((c_J / 2) * (|y.1| + |y.2|))) *
            ENNReal.ofReal (∫ x, ‖J z x y.1 y.2 k k'‖ ∂μ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ofReal_integral_norm_eq_lintegral_enorm hJi]
      _ ≤ ENNReal.ofReal (M_L * Real.exp ((c_J / 2) * (|y.1| + |y.2|))) *
            ENNReal.ofReal (C_J * Real.exp (-c_J * (|y.1| + |y.2|))) := by gcongr
      _ = ENNReal.ofReal (M_L * C_J) * ENNReal.ofReal (Real.exp (-(c_J / 2) * (|y.1| + |y.2|))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul' (Real.exp_pos _).le]
          congr 1
          have : Real.exp (-(c_J / 2) * (|y.1| + |y.2|)) =
              Real.exp ((c_J / 2) * (|y.1| + |y.2|)) * Real.exp (-c_J * (|y.1| + |y.2|)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]; ring

/-- Order exchange between the relative times and the spectral variable at one momentum point. -/
private lemma TorusHyp.integral_swap {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {F : ℂ → X → ℝ × ℝ → CVec2 → CVec2 → ℂ} {c : ℂ} {R' ρ : ℝ} {C : ENNReal}
    (hF : TorusHyp μ F c R' ρ C) (hC : C ≠ ⊤) {z : ℂ} (hz : z ∈ Metric.ball c R') {k k' : CVec2}
    (hk : cnorm2 k < ρ) (hk' : cnorm2 k' < ρ) {ψ : X → ℂ} {M : ℝ} (hψm : Measurable ψ)
    (hψ : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ M) :
    ∫ y : ℝ × ℝ, ∫ x, ψ x * F z x y k k' ∂μ =
      ∫ x, ψ x * ∫ y : ℝ × ℝ, F z x y k k' ∂volume ∂μ := by
  have hm : Measurable (fun q : X × (ℝ × ℝ) => F z q.1 q.2 k k') :=
    hF.meas.comp (by fun_prop : Measurable fun q : X × (ℝ × ℝ) => (z, q.1, q.2, k, k'))
  have hi : Integrable (fun q : X × (ℝ × ℝ) => F z q.1 q.2 k k') (μ.prod volume) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
    exact (hF.bd z hz k k' hk hk').trans_lt hC.lt_top
  have hψi := hi.bdd_mul (hψm.comp measurable_fst).aestronglyMeasurable
    (Measure.quasiMeasurePreserving_fst.ae hψ)
  rw [← integral_integral_swap (f := fun x y => ψ x * F z x y k k') hψi]
  exact integral_congr_ae (Eventually.of_forall fun x => integral_const_mul _ _)

private lemma integrableOn_and_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    (hS : MeasurableSet S) {f : X → ℂ} (hf : Measurable f) {D : X → ENNReal} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hfD : ∀ x ∈ S, ‖f x‖ₑ ≤ ENNReal.ofReal a * D x)
    (hD : ∫⁻ x in S, D x ∂μ ≤ ENNReal.ofReal b) :
    IntegrableOn f S μ ∧ ∫ x in S, ‖f x‖ ∂μ ≤ a * b := by
  have h1 : ∫⁻ x in S, ‖f x‖ₑ ∂μ ≤ ENNReal.ofReal (a * b) := by
    calc ∫⁻ x in S, ‖f x‖ₑ ∂μ ≤ ∫⁻ x in S, ENNReal.ofReal a * D x ∂μ :=
          setLIntegral_mono' hS hfD
      _ = ENNReal.ofReal a * ∫⁻ x in S, D x ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal b := by gcongr
      _ = ENNReal.ofReal (a * b) := (ENNReal.ofReal_mul ha).symm
  have hi : IntegrableOn f S μ := ⟨hf.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_enorm]; exact h1.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hb), ofReal_integral_norm_eq_lintegral_enorm hi]
  exact h1

/-- The divided difference of the coefficient density in the disk variable at the real spectral
point `q.1`, written as a Cauchy transform. -/
private def torusSlope (F : ℂ → ℝ × Vec2 → ℝ × ℝ → CVec2 → CVec2 → ℂ) (c : ℂ) (R r : ℝ)
    (α : ℕ × ℕ × ℕ × ℕ) (z : ℂ) (q : ℝ × Vec2) : ℂ :=
  ∫ p : (ℝ × ℝ) × Angles, (circleMap c R p.2.1 - z)⁻¹ *
    ((circleMap c R p.2.1 - (q.1 : ℂ))⁻¹ * torusDensity F c R r α q p) ∂(volume.prod torusMeasure)

/-- The regular spectral remainder density. -/
private def regularCoef (F : ℂ → ℝ × Vec2 → ℝ × ℝ → CVec2 → CVec2 → ℂ) (c : ℂ) (R r B₁ : ℝ)
    (α : ℕ × ℕ × ℕ × ℕ) (z : ℂ) (q : ℝ × Vec2) : ℂ :=
  if q.1 ≤ B₁ then -torusSlope F c R r α z q else torusCoef F c R r α z q / ((q.1 : ℂ) - z)

private lemma TorusHyp.measurable_regularCoef {μ : Measure (ℝ × Vec2)}
    {F : ℂ → ℝ × Vec2 → ℝ × ℝ → CVec2 → CVec2 → ℂ} {c : ℂ} {R' ρ : ℝ} {C : ENNReal}
    (hF : TorusHyp μ F c R' ρ C) (R r B₁ : ℝ) (α : ℕ × ℕ × ℕ × ℕ) :
    Measurable (fun p : ℂ × (ℝ × Vec2) => regularCoef F c R r B₁ α p.1 p.2) := by
  have hq : Measurable (fun p : ℂ × (ℝ × Vec2) => ((p.2.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp measurable_snd.fst
  refine Measurable.ite (measurableSet_le measurable_snd.fst measurable_const) (Measurable.neg ?_)
    ((hF.measurable_coef R r α).div (hq.sub measurable_fst))
  have hw : Measurable (fun t : (ℂ × (ℝ × Vec2)) × (ℝ × ℝ) × Angles => circleMap c R t.2.2.1) :=
    (measurable_angle_circle c R).comp measurable_snd
  have h : Measurable (fun t : (ℂ × (ℝ × Vec2)) × (ℝ × ℝ) × Angles =>
      (circleMap c R t.2.2.1 - t.1.1)⁻¹ * ((circleMap c R t.2.2.1 - (t.1.2.1 : ℂ))⁻¹ *
        torusDensity F c R r α t.1.2 t.2)) :=
    (hw.sub measurable_fst.fst).inv.mul ((hw.sub (hq.comp measurable_fst)).inv.mul
      ((hF.measurable_density R r α).comp (measurable_fst.snd.prodMk measurable_snd)))
  exact h.stronglyMeasurable.integral_prod_right.measurable

/-- Pointwise split of the full resolvent density into its regular and boundary parts. -/
private lemma regularCoef_split {F : ℂ → ℝ × Vec2 → ℝ × ℝ → CVec2 → CVec2 → ℂ} {c z : ℂ}
    {R r B₁ : ℝ} (hR : 0 < R) (α : ℕ × ℕ × ℕ × ℕ) (q : ℝ × Vec2) (hz : z ∈ Metric.ball c R)
    (hq : q.1 ≤ B₁ → (q.1 : ℂ) ∈ Metric.ball c R) (hne : (q.1 : ℂ) - z ≠ 0) :
    torusCoef F c R r α z q / ((q.1 : ℂ) - z) = regularCoef F c R r B₁ α z q +
      if q.1 ≤ B₁ then torusCoef F c R r α q.1 q / ((q.1 : ℂ) - z) else 0 := by
  unfold regularCoef
  by_cases h : q.1 ≤ B₁
  · simp only [h, ↓reduceIte]
    have hs := cauchyTransform_divided_difference (η := (volume : Measure (ℝ × ℝ)).prod torusMeasure)
      (g := torusDensity F c R r α q) (measurable_angle_circle c R) (norm_angle_circle c hR) hz (hq h)
      (fun h0 => hne (by rw [h0, sub_self]))
    have hne' : z - (q.1 : ℂ) ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hne
    rw [torusSlope, hs, torusCoef, torusCoef, ← neg_sub z (q.1 : ℂ)]
    field_simp
    ring
  · simp only [h, ↓reduceIte, add_zero]

/-- A point of the slit disk keeps a positive distance from the spectral half-line. -/
private lemma slitDisk_gap {a r : ℝ} {z : ℂ} (hz : z ∈ slitDisk a r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, a ≤ t → ε ≤ ‖(t : ℂ) - z‖ := by
  by_cases him : z.im = 0
  · have hre : z.re < a := by
      by_contra h
      exact hz.2 ⟨him, not_lt.mp h⟩
    refine ⟨a - z.re, sub_pos.mpr hre, fun t ht => ?_⟩
    have := (le_abs_self _).trans (Complex.abs_re_le_norm ((t : ℂ) - z))
    rw [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  · refine ⟨|z.im|, abs_pos.mpr him, fun t _ => ?_⟩
    have := Complex.abs_im_le_norm ((t : ℂ) - z)
    rwa [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at this

/-- Polydisk Taylor coefficient extraction for `lszDoubleATest`:
given `μ_R, μ_S, R_J, ν_J` satisfying `LSZDoubleSystem`'s exponential `(u, v)` total-variation
bounds together with separate holomorphy of `R_J` and `ν_J` in the four complex relative momentum
components `(k.1, k.2, k'.1, k'.2)` on `cnorm2 k < r₀ ∧ cnorm2 k' < r₀`, there exist common radii
`r_c, r_s, rP_max > 0`, a shortened spectral upper limit `B₁ ∈ (2m, B]`, a constant `C_A ≥ 0`,
and coefficient densities `R_α` (on `μ_R`), `R_Sα` (regular spectral remainder on `μ_S`), and
`ν_α` (boundary spectral density on `μ_S`) satisfying:
1. Joint measurability, holomorphy of `R_α` and `R_Sα` in `z ∈ Metric.ball (2m) r_s`, and
   geometric `L¹` bounds `≤ C_A * r_c ^ (-|α|)` on `ball2 rP_max`;
2. Exact polydisk Taylor series representation of `lszDoubleATest m B s s' μ_R μ_S R_J ν_J z φ k k'`
   for every `z ∈ slitDisk (2m) r_s`, every `k, k'` with `cnorm2 k < r_c` and `cnorm2 k' < r_c`,
   and every bounded measurable `φ : Vec2 → ℂ` vanishing outside `ball2 rP_max`. -/
theorem sec6_polydisk_taylor_from_lsz_double
    (m B r₀ C_J c_J s s' : ℝ)
    (hm : 0 < m) (hB : 2 * m < B) (hr₀ : 0 < r₀) (hCJ : 0 < C_J) (hcJ : 0 < c_J)
    (hs : 2 < s) (hs' : 2 < s')
    (μ_R : Measure Vec2) [IsFiniteMeasure μ_R]
    (μ_S : Measure (ℝ × Vec2)) [IsFiniteMeasure μ_S]
    (R_J : ℂ → Vec2 → ℝ → ℝ → CVec2 → CVec2 → ℂ)
    (ν_J : (ℝ × Vec2) → ℝ → ℝ → CVec2 → CVec2 → ℂ)
    (hR_meas : Measurable (fun q : ℂ × Vec2 × ℝ × ℝ × CVec2 × CVec2 =>
      R_J q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2))
    (hR_holo_z : ∀ k k' : CVec2, cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ (P : Vec2) (u v : ℝ),
        DifferentiableOn ℂ (fun z => R_J z P u v k k') (Metric.ball ((2 * m : ℝ) : ℂ) r₀))
    (hR_holo_k : ∀ z ∈ Metric.ball ((2 * m : ℝ) : ℂ) r₀, ∀ (P : Vec2) (u v : ℝ),
      SeparateHolo4 r₀ (fun k k' => R_J z P u v k k'))
    (hR_bd : ∀ k k' : CVec2, cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ z ∈ Metric.ball ((2 * m : ℝ) : ℂ) r₀, ∀ u v : ℝ,
        Integrable (fun P : Vec2 => R_J z P u v k k') μ_R ∧
        ∫ P : Vec2, ‖R_J z P u v k k'‖ ∂μ_R ≤ C_J * Real.exp (-c_J * (|u| + |v|)))
    (hν_meas : Measurable (fun q : (ℝ × Vec2) × ℝ × ℝ × CVec2 × CVec2 =>
      ν_J q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (hν_holo_k : ∀ (q : ℝ × Vec2) (u v : ℝ),
      SeparateHolo4 r₀ (fun k k' => ν_J q u v k k'))
    (hν_bd : ∀ k k' : CVec2, cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ u v : ℝ,
        IntegrableOn (fun q : ℝ × Vec2 => ν_J q u v k k')
          (Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2)) μ_S ∧
        ∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2), ‖ν_J q u v k k'‖ ∂μ_S ≤
          C_J * Real.exp (-c_J * (|u| + |v|))) :
    ∃ (r_c r_s rP_max B₁ C_A : ℝ)
      (R_α : (ℕ × ℕ × ℕ × ℕ) → ℂ → Vec2 → ℂ)
      (R_Sα : (ℕ × ℕ × ℕ × ℕ) → ℂ → (ℝ × Vec2) → ℂ)
      (ν_α : (ℕ × ℕ × ℕ × ℕ) → (ℝ × Vec2) → ℂ),
      0 < r_c ∧ r_c < r₀ ∧ 0 < r_s ∧ r_s ≤ r₀ ∧ 0 < rP_max ∧ rP_max ≤ r₀ ∧
      2 * m < B₁ ∧ B₁ ≤ B ∧ 0 ≤ C_A ∧
      (∀ α, Measurable (fun p : ℂ × Vec2 => R_α α p.1 p.2)) ∧
      (∀ α, ∀ P ∈ ball2 rP_max,
        DifferentiableOn ℂ (fun z => R_α α z P) (Metric.ball ((2 * m : ℝ) : ℂ) r_s)) ∧
      (∀ α, ∀ z ∈ Metric.ball ((2 * m : ℝ) : ℂ) r_s,
        IntegrableOn (R_α α z) (ball2 rP_max) μ_R ∧
        ∫ P in ball2 rP_max, ‖R_α α z P‖ ∂μ_R ≤
          C_A * r_c ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) ∧
      (∀ α, Measurable (fun p : ℂ × (ℝ × Vec2) => R_Sα α p.1 p.2)) ∧
      (∀ α, ∀ q ∈ Set.Icc (2 * m) B ×ˢ ball2 rP_max,
        DifferentiableOn ℂ (fun z => R_Sα α z q) (Metric.ball ((2 * m : ℝ) : ℂ) r_s)) ∧
      (∀ α, ∀ z ∈ Metric.ball ((2 * m : ℝ) : ℂ) r_s,
        IntegrableOn (R_Sα α z) (Set.Icc (2 * m) B ×ˢ ball2 rP_max) μ_S ∧
        ∫ q in Set.Icc (2 * m) B ×ˢ ball2 rP_max, ‖R_Sα α z q‖ ∂μ_S ≤
          C_A * r_c ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) ∧
      (∀ α, Measurable (ν_α α)) ∧
      (∀ α,
        IntegrableOn (ν_α α) (Set.Icc (2 * m) B₁ ×ˢ ball2 rP_max) μ_S ∧
        ∫ q in Set.Icc (2 * m) B₁ ×ˢ ball2 rP_max, ‖ν_α α q‖ ∂μ_S ≤
          C_A * r_c ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) ∧
      (∀ z ∈ slitDisk (2 * m) r_s, ∀ k k' : CVec2, cnorm2 k < r_c → cnorm2 k' < r_c →
        ∀ (φ : Vec2 → ℂ) (M_φ : ℝ), 0 ≤ M_φ → Measurable φ →
          (∀ P : Vec2, ‖φ P‖ ≤ M_φ) → (∀ P : Vec2, ¬ norm2 P < rP_max → φ P = 0) →
          lszDoubleATest m B s s' μ_R μ_S R_J ν_J z φ k k' =
            ∑' α : ℕ × ℕ × ℕ × ℕ,
              k.1 ^ α.1 * k.2 ^ α.2.1 * k'.1 ^ α.2.2.1 * k'.2 ^ α.2.2.2 *
                ((∫ P : Vec2, φ P * R_α α z P ∂μ_R) +
                 (∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2), φ q.2 * R_Sα α z q ∂μ_S) +
                 (∫ q in Set.Icc (2 * m) B₁ ×ˢ (Set.univ : Set Vec2),
                   φ q.2 * ν_α α q / ((q.1 : ℂ) - z) ∂μ_S))) ∧
      (∀ z ∈ slitDisk (2 * m) r_s, ∀ (rP_use r₁ : ℝ), 0 < rP_use → rP_use ≤ rP_max →
        0 ≤ r₁ → r₁ < r_c → ∀ (w₁ w₂ : ℂ),
        (∀ P : Vec2, norm2 P < rP_use → cnorm2 (complexBoostK m z P w₁) ≤ r₁ ∧ cnorm2 (complexBoostK m z P w₂) ≤ r₁) →
        ∀ (χ : Vec2 → ℝ) (M_χ : ℝ), 0 ≤ M_χ → Measurable χ →
          (∀ P : Vec2, ‖(χ P : ℂ)‖ ≤ M_χ) → (∀ P : Vec2, ¬ norm2 P < rP_use → χ P = 0) →
          lszDoubleATestBoosted m B s s' μ_R μ_S R_J ν_J χ z w₁ w₂ =
            ∑' α : ℕ × ℕ × ℕ × ℕ,
              let M : Vec2 → ℂ := fun P =>
                (complexBoostK m z P w₁).1 ^ α.1 * (complexBoostK m z P w₁).2 ^ α.2.1 *
                (complexBoostK m z P w₂).1 ^ α.2.2.1 * (complexBoostK m z P w₂).2 ^ α.2.2.2
              ((∫ P : Vec2, (χ P : ℂ) * M P * R_α α z P ∂μ_R) +
               (∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2), (χ q.2 : ℂ) * M q.2 * R_Sα α z q ∂μ_S) +
               (∫ q in Set.Icc (2 * m) B₁ ×ˢ (Set.univ : Set Vec2),
                 (χ q.2 : ℂ) * M q.2 * ν_α α q / ((q.1 : ℂ) - z) ∂μ_S))) := by
  have _ := And.intro hCJ (And.intro hs hs')
  obtain ⟨ρ, R', M_L, hρ, hρr₀, hR', hR'r₀, hML, hGbd, hGz, hGk⟩ :=
    pairKernel_near_rest s s' hm hr₀ hcJ
  let c : ℂ := ((2 * m : ℝ) : ℂ)
  let R : ℝ := R' / 2
  let r : ℝ := ρ / 2
  let B₁ : ℝ := min B (2 * m + R / 4)
  let r_s : ℝ := (B₁ - 2 * m) / 2
  let S : Set (ℝ × Vec2) := Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2)
  let S₁ : Set (ℝ × Vec2) := Set.Icc (2 * m) B₁ ×ˢ (Set.univ : Set Vec2)
  let F_R : ℂ → Vec2 → ℝ × ℝ → CVec2 → CVec2 → ℂ := cutDensity m s s' ρ id R_J
  let F_S : ℂ → ℝ × Vec2 → ℝ × ℝ → CVec2 → CVec2 → ℂ :=
    cutDensity m s s' ρ Prod.snd (fun _ q u v k k' => ν_J q u v k k')
  let C : ENNReal := ENNReal.ofReal (M_L * C_J) * expMass c_J
  -- Radii
  have hR : 0 < R := half_pos hR'
  have hRR' : R < R' := half_lt_self hR'
  have hr : 0 < r := half_pos hρ
  have hrρ : 2 * r ≤ ρ := le_of_eq (mul_div_cancel₀ ρ two_ne_zero)
  have hrlt : r < ρ := half_lt_self hρ
  have hB₁ : 2 * m < B₁ := lt_min hB (by linarith)
  have hB₁B : B₁ ≤ B := min_le_left _ _
  have hB₁R : B₁ ≤ 2 * m + R / 4 := min_le_right _ _
  have hrs : 0 < r_s := half_pos (by linarith)
  have hrsR : r_s ≤ R / 8 := by dsimp only [r_s]; linarith
  have hballs : Metric.ball c r_s ⊆ Metric.ball c (R / 2) := Metric.ball_subset_ball (by linarith)
  have hballR : Metric.ball c (R / 2) ⊆ Metric.ball c R := Metric.ball_subset_ball (by linarith)
  have hreal : ∀ t : ℝ, 2 * m ≤ t → t ≤ B₁ → (t : ℂ) ∈ Metric.ball c (R / 2) := by
    intro t h1 h2
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith
  have hfar : ∀ t : ℝ, ¬ t ≤ B₁ → ∀ z ∈ Metric.ball c r_s, r_s ≤ ‖(t : ℂ) - z‖ := by
    intro t ht z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have h1 : ‖(t : ℂ) - c‖ = t - 2 * m := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have h2 := norm_sub_norm_le ((t : ℂ) - c) (z - c)
    rw [sub_sub_sub_cancel_right, h1] at h2
    have h3 : B₁ - 2 * m = 2 * r_s := by dsimp only [r_s]; ring
    linarith
  have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hS₁ : MeasurableSet S₁ := measurableSet_Icc.prod MeasurableSet.univ
  have hS₁S : S₁ ⊆ S := Set.prod_mono (Set.Icc_subset_Icc_right hB₁B) subset_rfl
  have hball2 : MeasurableSet (ball2 ρ) := measurableSet_lt measurable_norm2 measurable_const
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (expMass_ne_top hcJ)
  -- The two cut densities satisfy the extraction hypotheses
  have hFR : TorusHyp μ_R F_R c R' ρ C :=
    torusHyp_cutDensity μ_R hρr₀ hR'r₀ hML hGbd hGz hGk measurable_id hR_meas hR_holo_z hR_holo_k hR_bd
  have hFS : TorusHyp (μ_S.restrict S) F_S c R' ρ C := by
    refine torusHyp_cutDensity (μ_S.restrict S) hρr₀ hR'r₀ hML hGbd hGz hGk measurable_snd
      (J := fun _ q u v k k' => ν_J q u v k k') (r₀ := r₀) ?_ ?_ ?_ ?_
    · exact hν_meas.comp measurable_snd
    · exact fun k k' _ _ x u v => differentiableOn_const _
    · exact fun z _ x u v => hν_holo_k x u v
    · exact fun k k' hk hk' z _ u v => hν_bd k k' hk hk' u v
  -- `L¹` majorants
  let K : ℝ := R * C.toReal
  have hK : 0 ≤ K := mul_nonneg hR.le ENNReal.toReal_nonneg
  let rp : (ℕ × ℕ × ℕ × ℕ) → ℝ := fun α => (r ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2))⁻¹
  have hrp : ∀ α, 0 < rp α := fun α => by dsimp only [rp]; positivity
  have hrpow : ∀ α : ℕ × ℕ × ℕ × ℕ,
      r ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ)) = rp α := fun α => by
    rw [Real.rpow_neg hr.le, Real.rpow_natCast]
  have hKC : ∀ α, ENNReal.ofReal (R * rp α) * C = ENNReal.ofReal (K * rp α) := fun α => by
    nth_rw 1 [← ENNReal.ofReal_toReal hC]
    rw [← ENNReal.ofReal_mul (mul_pos hR (hrp α)).le]
    congr 1; dsimp only [K]; ring
  let D_R : (ℕ × ℕ × ℕ × ℕ) → Vec2 → ENNReal := fun α x =>
    ∫⁻ p, ‖torusDensity F_R c R r α x p‖ₑ ∂(volume.prod torusMeasure)
  let D_S : (ℕ × ℕ × ℕ × ℕ) → ℝ × Vec2 → ENNReal := fun α x =>
    ∫⁻ p, ‖torusDensity F_S c R r α x p‖ₑ ∂(volume.prod torusMeasure)
  have hD_R : ∀ α, ∫⁻ x in ball2 ρ, D_R α x ∂μ_R ≤ ENNReal.ofReal (K * rp α) := fun α => by
    rw [← hKC]
    exact (setLIntegral_le_lintegral _ _).trans (hFR.lintegral_density hR hRR' hr hrρ α)
  have hD_S : ∀ α, ∀ S' ⊆ S, ∫⁻ x in S', D_S α x ∂μ_S ≤ ENNReal.ofReal (K * rp α) := fun α S' hS' => by
    rw [← hKC]
    exact (lintegral_mono_set hS').trans (hFS.lintegral_density hR hRR' hr hrρ α)
  have hcoefS : ∀ α, ∀ z ∈ Metric.ball c (R / 2), ∀ q,
      ‖torusCoef F_S c R r α z q‖ₑ ≤ ENNReal.ofReal (2 / R) * D_S α q := fun α z hz q =>
    enorm_cauchyTransform_le hR (norm_angle_circle c hR) hz
  have hslope : ∀ α, ∀ z ∈ Metric.ball c (R / 2), ∀ q : ℝ × Vec2, (q.1 : ℂ) ∈ Metric.ball c (R / 2) →
      ‖torusSlope F_S c R r α z q‖ₑ ≤ ENNReal.ofReal (2 / R * (2 / R)) * D_S α q := by
    intro α z hz q hq
    refine (enorm_cauchyTransform_le hR (norm_angle_circle c hR) hz).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    gcongr
    dsimp only [D_S]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun p => ?_
    rw [enorm_mul]
    gcongr
    rw [← ofReal_norm, norm_inv]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Metric.mem_ball, Complex.dist_eq] at hq
    rw [← inv_div]
    exact inv_anti₀ (by positivity)
      (by linarith [le_norm_sub_of_circle (z := (q.1 : ℂ)) (norm_angle_circle c hR) p])
  let a_S : ℝ := 2 / R * (2 / R) + r_s⁻¹ * (2 / R)
  have ha_S : 0 ≤ a_S := by dsimp only [a_S]; positivity
  have hregular : ∀ α, ∀ z ∈ Metric.ball c r_s, ∀ q ∈ S,
      ‖regularCoef F_S c R r B₁ α z q‖ₑ ≤ ENNReal.ofReal a_S * D_S α q := by
    intro α z hz q hq
    unfold regularCoef
    by_cases h : q.1 ≤ B₁
    · simp only [h, ↓reduceIte, enorm_neg]
      refine (hslope α z (hballs hz) q (hreal q.1 hq.1.1 h)).trans ?_
      gcongr
      dsimp only [a_S]
      linarith [show 0 ≤ r_s⁻¹ * (2 / R) by positivity]
    · simp only [h, ↓reduceIte]
      rw [div_eq_inv_mul, enorm_mul]
      calc ‖((q.1 : ℂ) - z)⁻¹‖ₑ * ‖torusCoef F_S c R r α z q‖ₑ
          ≤ ENNReal.ofReal r_s⁻¹ * (ENNReal.ofReal (2 / R) * D_S α q) := by
            gcongr
            · rw [← ofReal_norm, norm_inv]
              exact ENNReal.ofReal_le_ofReal (inv_anti₀ hrs (hfar q.1 h z hz))
            · exact hcoefS α z (hballs hz) q
        _ = ENNReal.ofReal (r_s⁻¹ * (2 / R)) * D_S α q := by
            rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
        _ ≤ ENNReal.ofReal a_S * D_S α q := by
            gcongr
            dsimp only [a_S]
            linarith [show 0 ≤ 2 / R * (2 / R) by positivity]
  have hboundary : ∀ α, ∀ q ∈ S₁,
      ‖torusCoef F_S c R r α (q.1 : ℂ) q‖ₑ ≤ ENNReal.ofReal (2 / R) * D_S α q := fun α q hq =>
    hcoefS α _ (hreal q.1 hq.1.1 hq.1.2) q
  have hν_measα : ∀ α, Measurable fun q : ℝ × Vec2 => torusCoef F_S c R r α (q.1 : ℂ) q := fun α =>
    (hFS.measurable_coef R r α).comp
      ((Complex.continuous_ofReal.measurable.comp measurable_fst).prodMk measurable_id)
  have hreg_meas : ∀ α, Measurable fun p : ℂ × (ℝ × Vec2) => regularCoef F_S c R r B₁ α p.1 p.2 :=
    hFS.measurable_regularCoef R r B₁
  let C_A : ℝ := (2 / R + a_S) * K
  have hconst : ∀ a : ℝ, a ≤ 2 / R + a_S → ∀ α, a * (K * rp α) ≤
      C_A * r ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ)) := by
    intro a ha α
    rw [hrpow, ← mul_assoc]
    have := (hrp α).le
    dsimp only [C_A]
    gcongr
  have h2R : (0 : ℝ) ≤ 2 / R := by positivity
  have hKrp : ∀ α, 0 ≤ K * rp α := fun α => mul_nonneg hK (hrp α).le
  refine ⟨r, r_s, ρ, B₁, C_A, torusCoef F_R c R r, regularCoef F_S c R r B₁,
    fun α q => torusCoef F_S c R r α (q.1 : ℂ) q, hr, hrlt.trans_le hρr₀, hrs,
    by linarith, hρ, hρr₀, hB₁, hB₁B, mul_nonneg (add_nonneg h2R ha_S) hK,
    hFR.measurable_coef R r, ?_, ?_, hreg_meas, ?_, ?_, hν_measα, ?_, ?_, ?_⟩
  · intro α P _
    exact (cauchyTransform_differentiableOn (measurable_angle_circle c R)
      (norm_angle_circle c hR)).mono (hballs.trans hballR)
  · intro α z hz
    obtain ⟨h1, h2⟩ := integrableOn_and_bound hball2
      ((hFR.measurable_coef R r α).comp (measurable_const.prodMk measurable_id)) h2R (hKrp α)
      (fun x _ => enorm_cauchyTransform_le hR (norm_angle_circle c hR) (hballs hz)) (hD_R α)
    exact ⟨h1, h2.trans (hconst _ (by linarith) α)⟩
  · intro α q hq
    unfold regularCoef
    by_cases h : q.1 ≤ B₁
    · simp only [h, ↓reduceIte]
      exact ((cauchyTransform_differentiableOn (measurable_angle_circle c R)
        (norm_angle_circle c hR)).mono (hballs.trans hballR)).neg
    · simp only [h, ↓reduceIte]
      refine ((cauchyTransform_differentiableOn (measurable_angle_circle c R)
        (norm_angle_circle c hR)).mono (hballs.trans hballR)).div
          ((differentiableOn_const _).sub differentiableOn_id) fun z hz h0 => ?_
      have := hfar q.1 h z hz
      rw [h0, norm_zero] at this
      linarith
  · intro α z hz
    have hsub : Set.Icc (2 * m) B ×ˢ ball2 ρ ⊆ S := Set.prod_mono subset_rfl (Set.subset_univ _)
    obtain ⟨h1, h2⟩ := integrableOn_and_bound (measurableSet_Icc.prod hball2)
      ((hreg_meas α).comp (measurable_const.prodMk measurable_id)) ha_S (hKrp α)
      (fun x hx => hregular α z hz x (hsub hx)) (hD_S α _ hsub)
    exact ⟨h1, h2.trans (hconst _ (by linarith) α)⟩
  · intro α
    have hsub : Set.Icc (2 * m) B₁ ×ˢ ball2 ρ ⊆ S₁ := Set.prod_mono subset_rfl (Set.subset_univ _)
    obtain ⟨h1, h2⟩ := integrableOn_and_bound (measurableSet_Icc.prod hball2) (hν_measα α) h2R (hKrp α)
      (fun x hx => hboundary α x (hsub hx)) (hD_S α _ (hsub.trans hS₁S))
    exact ⟨h1, h2.trans (hconst _ (by linarith) α)⟩
  · intro z hz k k' hk hk' φ M_φ hMφ hφ_meas hφ_bd hφ_supp
    have hzs : z ∈ Metric.ball c r_s := hz.1
    have hzR : z ∈ Metric.ball c R := hballR (hballs hzs)
    have hzR' : z ∈ Metric.ball c R' := Metric.ball_subset_ball hRR'.le hzR
    obtain ⟨ε, hε, hgap⟩ := slitDisk_gap hz
    have hkρ : cnorm2 k < ρ := hk.trans hrlt
    have hkρ' : cnorm2 k' < ρ := hk'.trans hrlt
    have hcast : Measurable fun q : ℝ × Vec2 => (q.1 : ℂ) - z :=
      (Complex.continuous_ofReal.measurable.comp measurable_fst).sub_const z
    let ψ : ℝ × Vec2 → ℂ := S.indicator fun q => φ q.2 / ((q.1 : ℂ) - z)
    have hψm : Measurable ψ := ((hφ_meas.comp measurable_snd).div hcast).indicator hS
    have hψ_on : ∀ q ∈ S, ψ q = φ q.2 / ((q.1 : ℂ) - z) := fun q hq => Set.indicator_of_mem hq _
    have hquot : ∀ q : ℝ × Vec2, 2 * m ≤ q.1 → ‖φ q.2 / ((q.1 : ℂ) - z)‖ ≤ M_φ / ε := by
      intro q hq
      rw [norm_div]
      exact div_le_div₀ hMφ (hφ_bd _) hε (hgap _ hq)
    have hψb : ∀ᵐ q ∂(μ_S.restrict S), ‖ψ q‖ ≤ M_φ / ε := by
      filter_upwards [ae_restrict_mem hS] with q hq
      rw [hψ_on q hq]
      exact hquot q hq.1.1
    have hφb : ∀ᵐ P ∂μ_R, ‖φ P‖ ≤ M_φ := Eventually.of_forall hφ_bd
    have hk1 := (norm_fst_le_cnorm2 k).trans_lt hk
    have hk2 := (norm_snd_le_cnorm2 k).trans_lt hk
    have hk1' := (norm_fst_le_cnorm2 k').trans_lt hk'
    have hk2' := (norm_snd_le_cnorm2 k').trans_lt hk'
    have hsumR := hFR.hasSum_coef hC hR hRR' hr hrρ hzR hk1 hk2 hk1' hk2' hφ_meas hφb
    have hsumS := hFS.hasSum_coef hC hR hRR' hr hrρ hzR hk1 hk2 hk1' hk2' hψm hψb
    rw [← hFR.integral_swap hC hzR' hkρ hkρ' hφ_meas hφb] at hsumR
    rw [← hFS.integral_swap hC hzR' hkρ hkρ' hψm hψb] at hsumS
    have hLHS : lszDoubleATest m B s s' μ_R μ_S R_J ν_J z φ k k' =
        (∫ y : ℝ × ℝ, ∫ x, φ x * F_R z x y k k' ∂μ_R) +
          ∫ y : ℝ × ℝ, ∫ q in S, ψ q * F_S z q y k k' ∂μ_S := by
      unfold lszDoubleATest
      congr 1
      · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        refine integral_congr_ae (Eventually.of_forall fun P => ?_)
        dsimp only [F_R, cutDensity, id]
        by_cases hP : norm2 P < ρ
        · simp only [hP, ↓reduceIte, pairKernel]; ring
        · simp only [hφ_supp P hP, zero_mul]
      · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        refine setIntegral_congr_fun hS fun q hq => ?_
        rw [hψ_on q hq]
        dsimp only [F_S, cutDensity]
        by_cases hP : norm2 q.2 < ρ
        · simp only [hP, ↓reduceIte, pairKernel]; ring
        · simp only [hφ_supp q.2 hP, zero_mul, zero_div]
    rw [hLHS, ← (hsumR.add hsumS).tsum_eq]
    refine tsum_congr fun α => ?_
    rw [← mul_add, add_assoc]
    congr 2
    -- Split the spectral coefficient into regular and boundary parts
    have hreg_int : IntegrableOn (fun q => φ q.2 * regularCoef F_S c R r B₁ α z q) S μ_S := by
      refine (integrableOn_and_bound hS
        ((hreg_meas α).comp (measurable_const.prodMk measurable_id)) ha_S (hKrp α)
        (fun x hx => hregular α z hzs x hx) (hD_S α _ subset_rfl)).1.bdd_mul (c := M_φ)
          (hφ_meas.comp measurable_snd).aestronglyMeasurable (Eventually.of_forall fun q => hφ_bd _)
    have hbd_int : IntegrableOn (fun q : ℝ × Vec2 =>
        φ q.2 * torusCoef F_S c R r α (q.1 : ℂ) q / ((q.1 : ℂ) - z)) S₁ μ_S := by
      have h1 := (integrableOn_and_bound hS₁ (hν_measα α) h2R (hKrp α)
        (hboundary α) (hD_S α _ hS₁S)).1.bdd_mul (c := M_φ / ε)
          (f := fun q : ℝ × Vec2 => φ q.2 / ((q.1 : ℂ) - z))
          ((hφ_meas.comp measurable_snd).div hcast).aestronglyMeasurable (by
            filter_upwards [ae_restrict_mem hS₁] with q hq
            exact hquot q hq.1.1)
      exact h1.congr (Eventually.of_forall fun q => by dsimp only; ring)
    have hind : ∫ q in S₁, φ q.2 * torusCoef F_S c R r α (q.1 : ℂ) q / ((q.1 : ℂ) - z) ∂μ_S =
        ∫ q in S, S₁.indicator (fun q : ℝ × Vec2 =>
          φ q.2 * torusCoef F_S c R r α (q.1 : ℂ) q / ((q.1 : ℂ) - z)) q ∂μ_S := by
      rw [setIntegral_indicator hS₁, Set.inter_eq_self_of_subset_right hS₁S]
    change ∫ q in S, ψ q * torusCoef F_S c R r α z q ∂μ_S =
      (∫ q in S, φ q.2 * regularCoef F_S c R r B₁ α z q ∂μ_S) +
        ∫ q in S₁, φ q.2 * torusCoef F_S c R r α (q.1 : ℂ) q / ((q.1 : ℂ) - z) ∂μ_S
    rw [hind, ← integral_add hreg_int ((integrable_indicator_iff hS₁).mpr
      (by rw [IntegrableOn, Measure.restrict_restrict hS₁, Set.inter_eq_self_of_subset_left hS₁S]
          exact hbd_int))]
    refine setIntegral_congr_fun hS fun q hq => ?_
    have hne : (q.1 : ℂ) - z ≠ 0 := by
      intro h0
      have := hgap q.1 hq.1.1
      rw [h0, norm_zero] at this
      linarith
    have hsplit := regularCoef_split (F := F_S) (r := r) hR α q hzR
      (fun h => hballR (hreal q.1 hq.1.1 h)) hne
    rw [hψ_on q hq, div_mul_eq_mul_div, mul_div_assoc, hsplit, mul_add]
    congr 1
    by_cases h : q.1 ≤ B₁
    · rw [Set.indicator_of_mem (show q ∈ S₁ from ⟨⟨hq.1.1, h⟩, Set.mem_univ _⟩)]
      simp only [h, ↓reduceIte, mul_div_assoc]
    · rw [Set.indicator_of_notMem (fun hmem : q ∈ S₁ => h hmem.1.2)]
      simp only [h, ↓reduceIte, mul_zero]
  · intro z hz rP_use r₁ _ hrP_use_le hr₁ hr₁_lt w₁ w₂ hk_bd χ M_χ hMχ hχ_meas hχ_bd hχ_supp
    have hzs : z ∈ Metric.ball c r_s := hz.1
    have hzR : z ∈ Metric.ball c R := hballR (hballs hzs)
    obtain ⟨ε, hε, hgap⟩ := slitDisk_gap hz
    have hcast : Measurable fun q : ℝ × Vec2 => (q.1 : ℂ) - z :=
      (Complex.continuous_ofReal.measurable.comp measurable_fst).sub_const z
    have hχc_meas : Measurable (fun P : Vec2 => (χ P : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp hχ_meas
    let k_cut : Vec2 → CVec2 := fun P => if norm2 P < rP_use then complexBoostK m z P w₁ else (0, 0)
    let k'_cut : Vec2 → CVec2 := fun P => if norm2 P < rP_use then complexBoostK m z P w₂ else (0, 0)
    have hboost_meas : ∀ w : ℂ, Measurable (fun P : Vec2 => complexBoostK m z P w) := fun w => by
      have hnormSq : Measurable (fun P : Vec2 => ((normSq2 P : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (by unfold normSq2 dot2; fun_prop)
      have hW : Measurable (fun P : Vec2 => complexBoostW z P) :=
        (measurable_cpow_right _).comp (measurable_const.sub hnormSq)
      have hrad : Measurable (fun P : Vec2 =>
          Complex.I * (((m ^ 2 : ℝ) : ℂ) - (z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4) ^ ((1 / 2 : ℝ) : ℂ)) :=
        measurable_const.mul ((measurable_cpow_right _).comp
          (measurable_const.sub ((measurable_const.sub hnormSq).div_const 4)))
      have hp1 : Measurable (fun P : Vec2 => (P.1 : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp measurable_fst
      have hp2 : Measurable (fun P : Vec2 => (P.2 : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp measurable_snd
      have hcoeff : Measurable (fun P : Vec2 =>
          ((P.1 : ℂ) * Complex.cos w + (P.2 : ℂ) * Complex.sin w) / (complexBoostW z P * (z + complexBoostW z P))) :=
        ((hp1.mul measurable_const).add (hp2.mul measurable_const)).div
          (hW.mul (measurable_const.add hW))
      exact (hrad.mul (measurable_const.add (hcoeff.mul hp1))).prodMk
        (hrad.mul (measurable_const.add (hcoeff.mul hp2)))
    have hk_cut_m : Measurable k_cut :=
      Measurable.ite (measurableSet_lt measurable_norm2 measurable_const) (hboost_meas w₁) measurable_const
    have hk'_cut_m : Measurable k'_cut :=
      Measurable.ite (measurableSet_lt measurable_norm2 measurable_const) (hboost_meas w₂) measurable_const
    have hk_cut_bd : ∀ P, cnorm2 (k_cut P) ≤ r₁ := fun P => by
      dsimp only [k_cut]; split_ifs with hP
      · exact (hk_bd P hP).1
      · simp [cnorm2, hr₁]
    have hk'_cut_bd : ∀ P, cnorm2 (k'_cut P) ≤ r₁ := fun P => by
      dsimp only [k'_cut]; split_ifs with hP
      · exact (hk_bd P hP).2
      · simp [cnorm2, hr₁]
    let ψ : ℝ × Vec2 → ℂ := S.indicator fun q => (χ q.2 : ℂ) / ((q.1 : ℂ) - z)
    have hψm : Measurable ψ := ((hχc_meas.comp measurable_snd).div hcast).indicator hS
    have hψ_on : ∀ q ∈ S, ψ q = (χ q.2 : ℂ) / ((q.1 : ℂ) - z) := fun q hq => Set.indicator_of_mem hq _
    have hquot : ∀ q : ℝ × Vec2, 2 * m ≤ q.1 → ‖(χ q.2 : ℂ) / ((q.1 : ℂ) - z)‖ ≤ M_χ / ε := by
      intro q hq
      rw [norm_div]
      exact div_le_div₀ hMχ (hχ_bd _) hε (hgap _ hq)
    have hψb : ∀ᵐ q ∂(μ_S.restrict S), ‖ψ q‖ ≤ M_χ / ε := by
      filter_upwards [ae_restrict_mem hS] with q hq
      rw [hψ_on q hq]; exact hquot q hq.1.1
    have hχb : ∀ᵐ P ∂μ_R, ‖(χ P : ℂ)‖ ≤ M_χ := Eventually.of_forall hχ_bd
    have hsumR := hFR.hasSum_coef_var hC hR hRR' hr hrρ hzR hr₁ hr₁_lt hk_cut_m hk'_cut_m
      hk_cut_bd hk'_cut_bd hχc_meas hχb
    have hsumS := hFS.hasSum_coef_var hC hR hRR' hr hrρ hzR hr₁ hr₁_lt
      (hk_cut_m.comp measurable_snd) (hk'_cut_m.comp measurable_snd)
      (fun q => hk_cut_bd q.2) (fun q => hk'_cut_bd q.2) hψm hψb
    dsimp only [Function.comp_apply] at hsumS
    have hLHS : lszDoubleATestBoosted m B s s' μ_R μ_S R_J ν_J χ z w₁ w₂ =
        (∫ y : ℝ × ℝ, ∫ P, (χ P : ℂ) * F_R z P y (k_cut P) (k'_cut P) ∂μ_R) +
          ∫ y : ℝ × ℝ, ∫ q in S, ψ q * F_S z q y (k_cut q.2) (k'_cut q.2) ∂μ_S := by
      unfold lszDoubleATestBoosted
      congr 1
      · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        refine integral_congr_ae (Eventually.of_forall fun P => ?_)
        dsimp only [F_R, cutDensity, id, k_cut, k'_cut]
        by_cases hP : norm2 P < rP_use
        · have hPρ : norm2 P < ρ := lt_of_lt_of_le hP hrP_use_le
          simp only [hP, hPρ, ↓reduceIte, pairKernel]; ring
        · simp only [hχ_supp P hP, Complex.ofReal_zero, zero_mul]
      · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        refine setIntegral_congr_fun hS fun q hq => ?_
        rw [hψ_on q hq]
        dsimp only [F_S, cutDensity, k_cut, k'_cut]
        by_cases hP : norm2 q.2 < rP_use
        · have hPρ : norm2 q.2 < ρ := lt_of_lt_of_le hP hrP_use_le
          simp only [hP, hPρ, ↓reduceIte, pairKernel]; ring
        · simp only [hχ_supp q.2 hP, Complex.ofReal_zero, zero_mul, zero_div]
    rw [hLHS, ← (hsumR.add hsumS).tsum_eq]
    refine tsum_congr fun α => ?_
    dsimp only
    rw [add_assoc]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun P => ?_)
      by_cases hP : norm2 P < rP_use
      · simp only [k_cut, k'_cut, hP, ↓reduceIte]
      · simp only [hχ_supp P hP, Complex.ofReal_zero, zero_mul]
    · let M_cut : Vec2 → ℂ := fun P =>
        (k_cut P).1 ^ α.1 * (k_cut P).2 ^ α.2.1 * (k'_cut P).1 ^ α.2.2.1 * (k'_cut P).2 ^ α.2.2.2
      have hM_cut_m : Measurable M_cut := by
        have h1 : Measurable fun P => (k_cut P).1 := measurable_fst.comp hk_cut_m
        have h2 : Measurable fun P => (k_cut P).2 := measurable_snd.comp hk_cut_m
        have h3 : Measurable fun P => (k'_cut P).1 := measurable_fst.comp hk'_cut_m
        have h4 : Measurable fun P => (k'_cut P).2 := measurable_snd.comp hk'_cut_m
        exact (((h1.pow_const α.1).mul (h2.pow_const α.2.1)).mul (h3.pow_const α.2.2.1)).mul (h4.pow_const α.2.2.2)
      let B_M : ℝ := r₁ ^ α.1 * r₁ ^ α.2.1 * r₁ ^ α.2.2.1 * r₁ ^ α.2.2.2
      have hM_cut_bd : ∀ P, ‖M_cut P‖ ≤ B_M := fun P => by
        simp only [M_cut, B_M, norm_mul, norm_pow]
        gcongr
        · exact (norm_fst_le_cnorm2 _).trans (hk_cut_bd P)
        · exact (norm_snd_le_cnorm2 _).trans (hk_cut_bd P)
        · exact (norm_fst_le_cnorm2 _).trans (hk'_cut_bd P)
        · exact (norm_snd_le_cnorm2 _).trans (hk'_cut_bd P)
      have hreg_int : IntegrableOn (fun q => (χ q.2 : ℂ) * M_cut q.2 * regularCoef F_S c R r B₁ α z q) S μ_S := by
        refine (integrableOn_and_bound hS
          ((hreg_meas α).comp (measurable_const.prodMk measurable_id)) ha_S (hKrp α)
          (fun x hx => hregular α z hzs x hx) (hD_S α _ subset_rfl)).1.bdd_mul (c := M_χ * B_M)
            ((hχc_meas.comp measurable_snd).mul (hM_cut_m.comp measurable_snd)).aestronglyMeasurable
            (Eventually.of_forall fun q => by
              rw [norm_mul]; exact mul_le_mul (hχ_bd _) (hM_cut_bd _) (norm_nonneg _) hMχ)
      have hbd_int : IntegrableOn (fun q : ℝ × Vec2 =>
          (χ q.2 : ℂ) * M_cut q.2 * torusCoef F_S c R r α (q.1 : ℂ) q / ((q.1 : ℂ) - z)) S₁ μ_S := by
        have h1 := (integrableOn_and_bound hS₁ (hν_measα α) h2R (hKrp α)
          (hboundary α) (hD_S α _ hS₁S)).1.bdd_mul (c := (M_χ / ε) * B_M)
            (f := fun q : ℝ × Vec2 => ((χ q.2 : ℂ) / ((q.1 : ℂ) - z)) * M_cut q.2)
            (((hχc_meas.comp measurable_snd).div hcast).mul (hM_cut_m.comp measurable_snd)).aestronglyMeasurable (by
              filter_upwards [ae_restrict_mem hS₁] with q hq
              rw [norm_mul]
              exact mul_le_mul (hquot q hq.1.1) (hM_cut_bd _) (norm_nonneg _) (by positivity))
        exact h1.congr (Eventually.of_forall fun q => by dsimp only; ring)
      have hcut_eq_reg : (∫ q in S, (χ q.2 : ℂ) * M_cut q.2 * regularCoef F_S c R r B₁ α z q ∂μ_S) =
          ∫ q in S, (χ q.2 : ℂ) *
            ((complexBoostK m z q.2 w₁).1 ^ α.1 * (complexBoostK m z q.2 w₁).2 ^ α.2.1 *
             (complexBoostK m z q.2 w₂).1 ^ α.2.2.1 * (complexBoostK m z q.2 w₂).2 ^ α.2.2.2) *
            regularCoef F_S c R r B₁ α z q ∂μ_S := by
        refine setIntegral_congr_fun hS fun q _ => ?_
        by_cases hP : norm2 q.2 < rP_use
        · simp only [M_cut, k_cut, k'_cut, hP, ↓reduceIte]
        · simp only [hχ_supp q.2 hP, Complex.ofReal_zero, zero_mul]
      have hcut_eq_bd : (∫ q in S₁, (χ q.2 : ℂ) * M_cut q.2 * torusCoef F_S c R r α (q.1 : ℂ) q / ((q.1 : ℂ) - z) ∂μ_S) =
          ∫ q in S₁, (χ q.2 : ℂ) *
            ((complexBoostK m z q.2 w₁).1 ^ α.1 * (complexBoostK m z q.2 w₁).2 ^ α.2.1 *
             (complexBoostK m z q.2 w₂).1 ^ α.2.2.1 * (complexBoostK m z q.2 w₂).2 ^ α.2.2.2) *
            torusCoef F_S c R r α (q.1 : ℂ) q / ((q.1 : ℂ) - z) ∂μ_S := by
        refine setIntegral_congr_fun hS₁ fun q _ => ?_
        by_cases hP : norm2 q.2 < rP_use
        · simp only [M_cut, k_cut, k'_cut, hP, ↓reduceIte]
        · simp only [hχ_supp q.2 hP, Complex.ofReal_zero, zero_mul, zero_div]
      rw [← hcut_eq_reg, ← hcut_eq_bd]
      have hind : ∫ q in S₁, (χ q.2 : ℂ) * M_cut q.2 * torusCoef F_S c R r α (q.1 : ℂ) q / ((q.1 : ℂ) - z) ∂μ_S =
          ∫ q in S, S₁.indicator (fun q : ℝ × Vec2 =>
            (χ q.2 : ℂ) * M_cut q.2 * torusCoef F_S c R r α (q.1 : ℂ) q / ((q.1 : ℂ) - z)) q ∂μ_S := by
        rw [setIntegral_indicator hS₁, Set.inter_eq_self_of_subset_right hS₁S]
      change ∫ q in S, ψ q * M_cut q.2 * torusCoef F_S c R r α z q ∂μ_S =
        (∫ q in S, (χ q.2 : ℂ) * M_cut q.2 * regularCoef F_S c R r B₁ α z q ∂μ_S) +
          ∫ q in S₁, (χ q.2 : ℂ) * M_cut q.2 * torusCoef F_S c R r α (q.1 : ℂ) q / ((q.1 : ℂ) - z) ∂μ_S
      rw [hind, ← integral_add hreg_int ((integrable_indicator_iff hS₁).mpr
        (by rw [IntegrableOn, Measure.restrict_restrict hS₁, Set.inter_eq_self_of_subset_left hS₁S]
            exact hbd_int))]
      refine setIntegral_congr_fun hS fun q hq => ?_
      have hne : (q.1 : ℂ) - z ≠ 0 := by
        intro h0; have := hgap q.1 hq.1.1; rw [h0, norm_zero] at this; linarith
      have hsplit := regularCoef_split (F := F_S) (r := r) hR α q hzR
        (fun h => hballR (hreal q.1 hq.1.1 h)) hne
      rw [hψ_on q hq, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, hsplit, mul_add]
      congr 1
      by_cases h : q.1 ≤ B₁
      · rw [Set.indicator_of_mem (show q ∈ S₁ from ⟨⟨hq.1.1, h⟩, Set.mem_univ _⟩)]
        simp only [h, ↓reduceIte, mul_div_assoc]
      · rw [Set.indicator_of_notMem (fun hmem : q ∈ S₁ => h hmem.1.2)]
        simp only [h, ↓reduceIte, mul_zero]

private lemma measurable_complexBoostK (m : ℝ) (z w : ℂ) :
    Measurable (fun P : Vec2 => complexBoostK m z P w) := by
  have hnormSq : Measurable (fun P : Vec2 => ((normSq2 P : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (by unfold normSq2 dot2; fun_prop)
  have hW : Measurable (fun P : Vec2 => complexBoostW z P) :=
    (measurable_cpow_right _).comp (measurable_const.sub hnormSq)
  have hrad : Measurable (fun P : Vec2 =>
      Complex.I * (((m ^ 2 : ℝ) : ℂ) - (z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4) ^ ((1 / 2 : ℝ) : ℂ)) :=
    measurable_const.mul ((measurable_cpow_right _).comp
      (measurable_const.sub ((measurable_const.sub hnormSq).div_const 4)))
  have hp1 : Measurable (fun P : Vec2 => (P.1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp measurable_fst
  have hp2 : Measurable (fun P : Vec2 => (P.2 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp measurable_snd
  have hcoeff : Measurable (fun P : Vec2 => ((P.1 : ℂ) * Complex.cos w + (P.2 : ℂ) * Complex.sin w) /
      (complexBoostW z P * (z + complexBoostW z P))) :=
    ((hp1.mul measurable_const).add (hp2.mul measurable_const)).div
      (hW.mul (measurable_const.add hW))
  exact (hrad.mul (measurable_const.add (hcoeff.mul hp1))).prodMk
    (hrad.mul (measurable_const.add (hcoeff.mul hp2)))

set_option linter.unusedVariables false in
/-- Single-measure fixed-`z` polydisk Taylor expansion for `lszDoubleADensity`:
the radii `r_c, r_s, rP_max > 0` depend only on `(m, r₁, c_J, s, s')`, before quantifying the
finite measure `μ`, the `z`-dependent bound constant `C_J`, the complex point `z ∈ Metric.ball (2m) r_s`,
and the density `J`. Gives the same Taylor coefficients `J_α` for both constant `(k, k')` and
`P`-dependent boosted momenta `(complexBoostK m z P w₁, complexBoostK m z P w₂)`. -/
theorem sec6_polydisk_taylor_fixed_z_single
    (m r₁ c_J s s' : ℝ)
    (hm : 0 < m) (hr₁ : 0 < r₁) (hcJ : 0 < c_J) (hs : 2 < s) (hs' : 2 < s') :
    ∃ r_c r_s rP_max : ℝ, 0 < r_c ∧ r_c < r₁ ∧ 0 < r_s ∧ r_s ≤ r₁ ∧ 0 < rP_max ∧ rP_max ≤ r₁ ∧
    ∀ (μ : Measure Vec2) [IsFiniteMeasure μ] (C_J : ℝ) (hCJ : 0 < C_J)
      (z : ℂ) (hz : z ∈ Metric.ball ((2 * m : ℝ) : ℂ) r_s)
      (J : Vec2 → ℝ → ℝ → CVec2 → CVec2 → ℂ),
      Measurable (fun q : Vec2 × ℝ × ℝ × CVec2 × CVec2 =>
        J q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) →
      (∀ P u v, SeparateHolo4 r₁ (fun k k' => J P u v k k')) →
      (∀ k k' : CVec2, cnorm2 k < r₁ → cnorm2 k' < r₁ → ∀ u v : ℝ,
        Integrable (fun P : Vec2 => J P u v k k') μ ∧
        ∫ P : Vec2, ‖J P u v k k'‖ ∂μ ≤ C_J * Real.exp (-c_J * (|u| + |v|))) →
      ∃ (C_A : ℝ) (J_α : (ℕ × ℕ × ℕ × ℕ) → Vec2 → ℂ),
        0 ≤ C_A ∧
        (∀ α, Measurable (J_α α)) ∧
        (∀ α, IntegrableOn (J_α α) (ball2 rP_max) μ ∧
          ∫ P in ball2 rP_max, ‖J_α α P‖ ∂μ ≤
            C_A * r_c ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) ∧
        (∀ k k' : CVec2, cnorm2 k < r_c → cnorm2 k' < r_c →
          ∀ (φ : Vec2 → ℂ) (M_φ : ℝ), 0 ≤ M_φ → Measurable φ →
            (∀ P, ‖φ P‖ ≤ M_φ) → (∀ P, ¬ norm2 P < rP_max → φ P = 0) →
            (∫ P : Vec2, φ P * lszDoubleADensity m s s' (fun _ => J) z P k k' ∂μ) =
            ∑' α : ℕ × ℕ × ℕ × ℕ,
              k.1 ^ α.1 * k.2 ^ α.2.1 * k'.1 ^ α.2.2.1 * k'.2 ^ α.2.2.2 *
                ∫ P : Vec2, φ P * J_α α P ∂μ) ∧
        (∀ (rP_use r_b : ℝ), 0 < rP_use → rP_use ≤ rP_max → 0 ≤ r_b → r_b < r_c →
          ∀ (w₁ w₂ : ℂ),
          (∀ P : Vec2, norm2 P < rP_use →
            cnorm2 (complexBoostK m z P w₁) ≤ r_b ∧ cnorm2 (complexBoostK m z P w₂) ≤ r_b) →
          ∀ (χ : Vec2 → ℝ) (M_χ : ℝ), 0 ≤ M_χ → Measurable χ →
            (∀ P, ‖(χ P : ℂ)‖ ≤ M_χ) → (∀ P, ¬ norm2 P < rP_use → χ P = 0) →
            (∫ P : Vec2, (χ P : ℂ) *
              lszDoubleADensity m s s' (fun _ => J) z P
                (complexBoostK m z P w₁) (complexBoostK m z P w₂) ∂μ) =
            ∑' α : ℕ × ℕ × ℕ × ℕ,
              let M : Vec2 → ℂ := fun P =>
                (complexBoostK m z P w₁).1 ^ α.1 * (complexBoostK m z P w₁).2 ^ α.2.1 *
                (complexBoostK m z P w₂).1 ^ α.2.2.1 * (complexBoostK m z P w₂).2 ^ α.2.2.2
              ∫ P : Vec2, (χ P : ℂ) * M P * J_α α P ∂μ) := by
  have _ := And.intro hs hs'
  obtain ⟨ρ, R', M_L, hρ, hρr₁, hR', hR'r₁, hML, hGbd, hGz, hGk⟩ :=
    pairKernel_near_rest s s' hm hr₁ hcJ
  let c : ℂ := ((2 * m : ℝ) : ℂ)
  let R : ℝ := R' / 2
  let r : ℝ := ρ / 2
  have hR : 0 < R := half_pos hR'
  have hRR' : R < R' := half_lt_self hR'
  have hr : 0 < r := half_pos hρ
  have hrρ : 2 * r ≤ ρ := le_of_eq (mul_div_cancel₀ ρ two_ne_zero)
  have hrlt : r < ρ := half_lt_self hρ
  refine ⟨r, R / 2, ρ, hr, hrlt.trans_le hρr₁, half_pos hR, by linarith, hρ, hρr₁, ?_⟩
  intro μ _ C_J hCJ z hz J hJ_meas hJ_holo hJ_bd
  let F : ℂ → Vec2 → ℝ × ℝ → CVec2 → CVec2 → ℂ := cutDensity m s s' ρ id (fun _ => J)
  let C : ENNReal := ENNReal.ofReal (M_L * C_J) * expMass c_J
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (expMass_ne_top hcJ)
  have hzR : z ∈ Metric.ball c R := Metric.ball_subset_ball (by linarith) hz
  have hF : TorusHyp μ F c R' ρ C :=
    torusHyp_cutDensity μ hρr₁ hR'r₁ hML hGbd hGz hGk measurable_id (J := fun _ => J)
      (hJ_meas.comp measurable_snd) (fun _ _ _ _ _ _ _ => differentiableOn_const _)
      (fun _ _ => hJ_holo) (fun k k' hk hk' _ _ => hJ_bd k k' hk hk')
  -- Inside the momentum cutoff, the time integral of the cut density is the tested density
  have hF_eq : ∀ P : Vec2, norm2 P < ρ → ∀ k k' : CVec2,
      ∫ y : ℝ × ℝ, F z P y k k' = lszDoubleADensity m s s' (fun _ => J) z P k k' := by
    intro P hP k k'
    unfold lszDoubleADensity
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [F, cutDensity, id, hP, ↓reduceIte, pairKernel]
  let K : ℝ := R * C.toReal
  have hK : 0 ≤ K := mul_nonneg hR.le ENNReal.toReal_nonneg
  have h2R : (0 : ℝ) ≤ 2 / R := by positivity
  have hcoef_meas : ∀ α, Measurable (torusCoef F c R r α z) := fun α =>
    (hF.measurable_coef R r α).comp (measurable_const.prodMk measurable_id)
  have hball2 : MeasurableSet (ball2 ρ) := measurableSet_lt measurable_norm2 measurable_const
  refine ⟨2 / R * K, fun α => torusCoef F c R r α z, mul_nonneg h2R hK, hcoef_meas, ?_, ?_, ?_⟩
  · intro α
    let rp : ℝ := (r ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2))⁻¹
    have hrp : 0 < rp := by dsimp only [rp]; positivity
    have hD : ∫⁻ x in ball2 ρ, ∫⁻ p, ‖torusDensity F c R r α x p‖ₑ ∂(volume.prod torusMeasure) ∂μ ≤
        ENNReal.ofReal (K * rp) := by
      refine ((setLIntegral_le_lintegral _ _).trans
        (hF.lintegral_density hR hRR' hr hrρ α)).trans_eq ?_
      nth_rw 1 [← ENNReal.ofReal_toReal hC]
      rw [← ENNReal.ofReal_mul (mul_pos hR hrp).le]
      congr 1; dsimp only [K, rp]; ring
    obtain ⟨h1, h2⟩ := integrableOn_and_bound hball2 (hcoef_meas α) h2R (mul_nonneg hK hrp.le)
      (fun x _ => enorm_cauchyTransform_le hR (norm_angle_circle c hR) hz) hD
    refine ⟨h1, h2.trans_eq ?_⟩
    rw [Real.rpow_neg hr.le, Real.rpow_natCast]
    exact (mul_assoc _ _ _).symm
  · intro k k' hk hk' φ M_φ _ hφ_meas hφ_bd hφ_supp
    rw [(hF.hasSum_coef hC hR hRR' hr hrρ hzR ((norm_fst_le_cnorm2 k).trans_lt hk)
      ((norm_snd_le_cnorm2 k).trans_lt hk) ((norm_fst_le_cnorm2 k').trans_lt hk')
      ((norm_snd_le_cnorm2 k').trans_lt hk') hφ_meas (Eventually.of_forall hφ_bd)).tsum_eq]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    dsimp only
    by_cases hP : norm2 P < ρ
    · rw [hF_eq P hP]
    · rw [hφ_supp P hP, zero_mul, zero_mul]
  · intro rP_use r_b _ hrP_use_le hr_b hr_b_lt w₁ w₂ hk_bd χ M_χ _ hχ_meas hχ_bd hχ_supp
    let k_cut : ℂ → Vec2 → CVec2 := fun w P =>
      if norm2 P < rP_use then complexBoostK m z P w else (0, 0)
    have hk_cut_in : ∀ (w : ℂ) (P : Vec2), norm2 P < rP_use → k_cut w P = complexBoostK m z P w :=
      fun _ _ hP => by simp only [k_cut, hP, ↓reduceIte]
    have hk_cut_m : ∀ w, Measurable (k_cut w) := fun w =>
      Measurable.ite (measurableSet_lt measurable_norm2 measurable_const)
        (measurable_complexBoostK m z w) measurable_const
    have hk_cut_bd : ∀ w, (∀ P, norm2 P < rP_use → cnorm2 (complexBoostK m z P w) ≤ r_b) →
        ∀ P, cnorm2 (k_cut w P) ≤ r_b := fun w hw P => by
      dsimp only [k_cut]
      split_ifs with hP
      · exact hw P hP
      · simp [cnorm2, hr_b]
    have hbd₁ := hk_cut_bd w₁ fun P hP => (hk_bd P hP).1
    have hbd₂ := hk_cut_bd w₂ fun P hP => (hk_bd P hP).2
    have hχc_meas : Measurable (fun P : Vec2 => (χ P : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp hχ_meas
    have hχb : ∀ᵐ P ∂μ, ‖(χ P : ℂ)‖ ≤ M_χ := Eventually.of_forall hχ_bd
    have hsum := hF.hasSum_coef_var hC hR hRR' hr hrρ hzR hr_b hr_b_lt (hk_cut_m w₁) (hk_cut_m w₂)
      hbd₁ hbd₂ hχc_meas hχb
    rw [hF.integral_swap_var hC hR hRR' hr hrρ hzR hr_b_lt (hk_cut_m w₁) (hk_cut_m w₂)
      hbd₁ hbd₂ hχc_meas hχb] at hsum
    have hLHS : (∫ P : Vec2, (χ P : ℂ) * lszDoubleADensity m s s' (fun _ => J) z P
        (complexBoostK m z P w₁) (complexBoostK m z P w₂) ∂μ) =
        ∫ P, (χ P : ℂ) * ∫ y : ℝ × ℝ, F z P y (k_cut w₁ P) (k_cut w₂ P) ∂volume ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun P => ?_)
      dsimp only
      by_cases hP : norm2 P < rP_use
      · rw [hk_cut_in w₁ P hP, hk_cut_in w₂ P hP, hF_eq P (hP.trans_le hrP_use_le)]
      · rw [hχ_supp P hP, Complex.ofReal_zero, zero_mul, zero_mul]
    rw [hLHS, ← hsum.tsum_eq]
    refine tsum_congr fun α => integral_congr_ae (Eventually.of_forall fun P => ?_)
    dsimp only
    by_cases hP : norm2 P < rP_use
    · rw [hk_cut_in w₁ P hP, hk_cut_in w₂ P hP]
    · rw [hχ_supp P hP, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul, zero_mul]

end
end IsingNontrivialScattering
