-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 4: Centered-vs-Floor Half-Cell `L¹` Shift Bridge & Smooth-to-Continuous Moment Extension -/

/-- Centered symmetric mesh interpolant on mesh spacing `h > 0` (using `round(z / h)` so
`|-z|` and `|z|` map symmetrically when `g` is coordinate-even), versus the floor interpolant
`floor(z / h)` used in piecewise-constant cube partitions. Notice `round(z / h) = floor(z / h + 1/2)`,
i.e., the floor interpolant at `z` equals the centered interpolant shifted by `(-h/2, -h/2, -h/2)`! -/
def halfCellShift (h : ℝ) (x : Vec3) : Vec3 :=
  (x.1 - h / 2, x.2.1 - h / 2, x.2.2 - h / 2)

/-! #### Helper lemmas for the half-cell shift -/

private lemma isCompact_cube3_mesh (R : ℝ) : IsCompact (cube3 R) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private instance isAddRightInvariant_volume_vec3 :
    (volume : Measure Vec3).IsAddRightInvariant := by
  have h2 : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [Measure.volume_eq_prod]
  infer_instance

private lemma halfCellShift_mem_cube3 {R h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) {x : Vec3}
    (hx : x ∈ cube3 R) : halfCellShift h x ∈ cube3 (R + 1) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := hx
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [halfCellShift] <;> linarith

private lemma dist_halfCellShift_lt {h δ : ℝ} (hh0 : 0 < h) (hhδ : h < δ) (x : Vec3) :
    dist (halfCellShift h x) x < δ := by
  have hc : ∀ t : ℝ, dist (t - h / 2) t < δ := fun t => by
    rw [Real.dist_eq, show t - h / 2 - t = -(h / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_lt (hc _) (max_lt (hc _) (hc _))

/-- Translating an integrable function on the larger cube gives an integrable function on the
smaller cube. -/
private lemma integrableOn_comp_halfCellShift {R h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    {A : Vec3 → ℝ} (hA : IntegrableOn A (cube3 (R + 1)) volume) :
    IntegrableOn (fun x => A (halfCellShift h x)) (cube3 R) volume := by
  have hB : Integrable ((cube3 (R + 1)).indicator A) volume :=
    hA.integrable_indicator (isCompact_cube3_mesh _).measurableSet
  have hC := hB.comp_sub_right ((h / 2, h / 2, h / 2) : Vec3)
  refine (hC.integrableOn (s := cube3 R)).congr_fun (fun x hx => ?_)
    (isCompact_cube3_mesh _).measurableSet
  exact Set.indicator_of_mem (halfCellShift_mem_cube3 hh0 hh1 hx) A

/-- Translation invariance: the shifted integral of a nonnegative function over the smaller cube is
at most its integral over the larger cube. -/
private lemma setIntegral_comp_halfCellShift_le {R h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    {A : Vec3 → ℝ} (hA0 : ∀ x, 0 ≤ A x) (hA : IntegrableOn A (cube3 (R + 1)) volume) :
    ∫ x in cube3 R, A (halfCellShift h x) ≤ ∫ x in cube3 (R + 1), A x := by
  have hB : Integrable ((cube3 (R + 1)).indicator A) volume :=
    hA.integrable_indicator (isCompact_cube3_mesh _).measurableSet
  have hC := hB.comp_sub_right ((h / 2, h / 2, h / 2) : Vec3)
  calc ∫ x in cube3 R, A (halfCellShift h x)
      = ∫ x in cube3 R, (cube3 (R + 1)).indicator A (x - ((h / 2, h / 2, h / 2) : Vec3)) :=
        setIntegral_congr_fun (isCompact_cube3_mesh _).measurableSet fun x hx =>
          (Set.indicator_of_mem (halfCellShift_mem_cube3 hh0 hh1 hx) A).symm
    _ ≤ ∫ x, (cube3 (R + 1)).indicator A (x - ((h / 2, h / 2, h / 2) : Vec3)) :=
        setIntegral_le_integral hC
          (Eventually.of_forall fun x => Set.indicator_nonneg (fun y _ => hA0 y) _)
    _ = ∫ x, (cube3 (R + 1)).indicator A x :=
        integral_sub_right_eq_self ((cube3 (R + 1)).indicator A) _
    _ = ∫ x in cube3 (R + 1), A x :=
        integral_indicator (isCompact_cube3_mesh _).measurableSet

/-- `L¹` approximation on a cube by a uniformly continuous function that is integrable. -/
private lemma exists_uniformContinuous_L1_approx {R : ℝ} {F : Vec3 → ℝ}
    (hF : IntegrableOn F (cube3 R) volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Vec3 → ℝ, UniformContinuous g ∧ Integrable g volume ∧
      ∫ x in cube3 R, |F x - g x| ≤ ε := by
  have hmeas := (isCompact_cube3_mesh R).measurableSet
  have hB : Integrable ((cube3 R).indicator F) volume := hF.integrable_indicator hmeas
  obtain ⟨g, hgs, hgε, hgc, hgi⟩ := hB.exists_hasCompactSupport_integral_sub_le hε
  refine ⟨g, hgs.uniformContinuous_of_continuous hgc, hgi, le_trans ?_ hgε⟩
  calc ∫ x in cube3 R, |F x - g x|
      = ∫ x in cube3 R, ‖(cube3 R).indicator F x - g x‖ :=
        setIntegral_congr_fun hmeas fun x hx => by
          simp only [Set.indicator_of_mem hx, Real.norm_eq_abs]
    _ ≤ ∫ x, ‖(cube3 R).indicator F x - g x‖ :=
        setIntegral_le_integral (hB.sub hgi).norm (Eventually.of_forall fun x => norm_nonneg _)

/-- The deterministic `L¹` estimate behind the half-cell shift bridge. -/
private lemma setIntegral_halfCellShift_sub_le {R h η : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    {f F g : Vec3 → ℝ}
    (hf : IntegrableOn f (cube3 (R + 1)) volume) (hF : IntegrableOn F (cube3 (R + 1)) volume)
    (hg : Integrable g volume)
    (hη : ∀ x, |g (halfCellShift h x) - g x| ≤ η) :
    ∫ x in cube3 R, |f (halfCellShift h x) - F x| ≤
      (∫ x in cube3 (R + 1), |f x - F x|) + 2 * (∫ x in cube3 (R + 1), |F x - g x|)
        + η * volume.real (cube3 R) := by
  have hsub : cube3 R ⊆ cube3 (R + 1) := by
    refine Set.prod_mono ?_ (Set.prod_mono ?_ ?_) <;>
      exact Set.Icc_subset_Icc (by linarith) (by linarith)
  have hmeas := (isCompact_cube3_mesh R).measurableSet
  have hfF : IntegrableOn (fun x => |f x - F x|) (cube3 (R + 1)) volume := (hf.sub hF).abs
  have hFg : IntegrableOn (fun x => |F x - g x|) (cube3 (R + 1)) volume :=
    (hF.sub hg.integrableOn).abs
  have i1 := integrableOn_comp_halfCellShift hh0 hh1 hfF
  have i2 := integrableOn_comp_halfCellShift hh0 hh1 hFg
  have i3 : IntegrableOn (fun x => |F x - g x|) (cube3 R) volume := hFg.mono_set hsub
  have i4 : IntegrableOn (fun _ : Vec3 => η) (cube3 R) volume :=
    integrableOn_const (isCompact_cube3_mesh R).measure_lt_top.ne
  have i12 : IntegrableOn (fun x => |f (halfCellShift h x) - F (halfCellShift h x)|
      + |F (halfCellShift h x) - g (halfCellShift h x)|) (cube3 R) volume := i1.add i2
  have i123 : IntegrableOn (fun x => (|f (halfCellShift h x) - F (halfCellShift h x)|
      + |F (halfCellShift h x) - g (halfCellShift h x)|) + |F x - g x|) (cube3 R) volume :=
    i12.add i3
  have i0 : IntegrableOn (fun x => |f (halfCellShift h x) - F x|) (cube3 R) volume :=
    ((integrableOn_comp_halfCellShift hh0 hh1 hf).sub (hF.mono_set hsub)).abs
  have e1 := setIntegral_comp_halfCellShift_le hh0 hh1 (fun x => abs_nonneg (f x - F x)) hfF
  have e2 := setIntegral_comp_halfCellShift_le hh0 hh1 (fun x => abs_nonneg (F x - g x)) hFg
  have e3 : ∫ x in cube3 R, |F x - g x| ≤ ∫ x in cube3 (R + 1), |F x - g x| :=
    setIntegral_mono_set hFg (Eventually.of_forall fun x => abs_nonneg _) hsub.eventuallyLE
  have e4 : ∫ _ in cube3 R, η = η * volume.real (cube3 R) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hpt : ∀ x ∈ cube3 R, |f (halfCellShift h x) - F x| ≤
      ((|f (halfCellShift h x) - F (halfCellShift h x)|
        + |F (halfCellShift h x) - g (halfCellShift h x)|) + |F x - g x|) + η := fun x _ => by
    have t1 := abs_sub_le (f (halfCellShift h x)) (F (halfCellShift h x)) (F x)
    have t2 := abs_sub_le (F (halfCellShift h x)) (g (halfCellShift h x)) (F x)
    have t3 := abs_sub_le (g (halfCellShift h x)) (g x) (F x)
    rw [abs_sub_comm (g x) (F x)] at t3
    linarith [hη x]
  have key := setIntegral_mono_on i0 (i123.add i4) hmeas hpt
  have split : ∫ x in cube3 R, (((|f (halfCellShift h x) - F (halfCellShift h x)|
        + |F (halfCellShift h x) - g (halfCellShift h x)|) + |F x - g x|) + η) =
      (((∫ x in cube3 R, |f (halfCellShift h x) - F (halfCellShift h x)|)
        + ∫ x in cube3 R, |F (halfCellShift h x) - g (halfCellShift h x)|)
        + ∫ x in cube3 R, |F x - g x|) + ∫ _ in cube3 R, η := by
    rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
  have key' := key.trans_eq split
  linarith

/-- Half-cell shift `L¹` convergence bridge:
if a sequence of functions `f_n : Vec3 → ℝ` (e.g. centered symmetric mesh interpolants satisfying
`CoordNonincreasing`!) converges in `L¹(cube3 (R + 1))` to `F : Vec3 → ℝ` (with `F ∈ L¹(cube3 (R + 1))`)
and mesh spacings `h_n → 0` (`0 < h_n ≤ 1`), then the half-cell shifted functions
`x ↦ f_n (halfCellShift (h_n) x)` ALSO converge in `L¹(cube3 R)` to `F`!
Applying this to both `G_n` and `G_n²` bridges centered monotone `L²` convergence directly to
the floor-cell `L¹` hypotheses of `Sec4ContinuumEq44`! -/
theorem sec4_halfCellShift_L1_tendsto
    (R : ℝ) (hR : 0 < R)
    (F : Vec3 → ℝ) (f_n : ℕ → Vec3 → ℝ) (h_n : ℕ → ℝ)
    (hF_int : IntegrableOn F (cube3 (R + 1)) volume)
    (hfn_int : ∀ n, IntegrableOn (f_n n) (cube3 (R + 1)) volume)
    (hh_pos : ∀ n, 0 < h_n n)
    (hh_le : ∀ n, h_n n ≤ 1)
    (hh_lim : Tendsto h_n atTop (nhds 0))
    (hL1 : Tendsto (fun n => ∫ x in cube3 (R + 1), |f_n n x - F x|) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x in cube3 R, |f_n n (halfCellShift (h_n n) x) - F x|) atTop (nhds 0) := by
  -- The estimate holds for every real `R`; positivity of `R` is not needed.
  have _ := hR
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hV : 0 ≤ volume.real (cube3 R) := measureReal_nonneg
  obtain ⟨g, hgu, hgi, hgε⟩ := exists_uniformContinuous_L1_approx hF_int (ε := ε / 8) (by linarith)
  obtain ⟨η, hη0, hηV⟩ : ∃ η : ℝ, 0 < η ∧ η * volume.real (cube3 R) ≤ ε / 4 := by
    refine ⟨ε / 4 / (volume.real (cube3 R) + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.1 hgu η hη0
  filter_upwards [hh_lim.eventually_lt_const hδ0,
    hL1.eventually_lt_const (show (0 : ℝ) < ε / 4 by linarith)] with n hn1 hn2
  have hest := setIntegral_halfCellShift_sub_le (R := R) (η := η) (hh_pos n) (hh_le n)
    (hfn_int n) hF_int hgi fun x => (hδ (dist_halfCellShift_lt (hh_pos n) hn1 x)).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => abs_nonneg _)]
  linarith

/-! #### Helper lemmas for the four-point moment extension -/

private lemma abs_mul4_le {x y z w p q r s : ℝ} (hx : |x| ≤ p) (hy : |y| ≤ q) (hz : |z| ≤ r)
    (hw : |w| ≤ s) : |x * y * z * w| ≤ p * q * r * s := by
  have hp : 0 ≤ p := (abs_nonneg x).trans hx
  have hq : 0 ≤ q := (abs_nonneg y).trans hy
  have hr : 0 ≤ r := (abs_nonneg z).trans hz
  rw [abs_mul, abs_mul, abs_mul]
  gcongr

/-- Telescoping estimate for the difference of two fourfold products. -/
private lemma abs_prod4_sub_prod4_le {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ B δ : ℝ}
    (ha₁ : |a₁| ≤ B) (ha₂ : |a₂| ≤ B) (ha₃ : |a₃| ≤ B)
    (hb₀ : |b₀| ≤ B) (hb₁ : |b₁| ≤ B) (hb₂ : |b₂| ≤ B)
    (h₀ : |a₀ - b₀| ≤ δ) (h₁ : |a₁ - b₁| ≤ δ) (h₂ : |a₂ - b₂| ≤ δ) (h₃ : |a₃ - b₃| ≤ δ) :
    |a₀ * a₁ * a₂ * a₃ - b₀ * b₁ * b₂ * b₃| ≤ 4 * B ^ 3 * δ := by
  have t₀ := abs_le.1 (abs_mul4_le h₀ ha₁ ha₂ ha₃)
  have t₁ := abs_le.1 (abs_mul4_le hb₀ h₁ ha₂ ha₃)
  have t₂ := abs_le.1 (abs_mul4_le hb₀ hb₁ h₂ ha₃)
  have t₃ := abs_le.1 (abs_mul4_le hb₀ hb₁ hb₂ h₃)
  rw [abs_le]
  constructor <;> nlinarith [t₀.1, t₀.2, t₁.1, t₁.2, t₂.1, t₂.2, t₃.1, t₃.2]

/-- Replacing a continuous weight by a uniformly close one changes the weighted integral of a
nonnegative density by at most the uniform error times the total mass. -/
private lemma abs_setIntegral_weight_sub_le {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : Set X} (hK : IsCompact K)
    {P Q D : X → ℝ} {η : ℝ} (hP : Continuous P) (hQ : Continuous Q)
    (hD0 : ∀ x, 0 ≤ D x) (hD : IntegrableOn D K μ) (hPQ : ∀ x ∈ K, |P x - Q x| ≤ η) :
    |(∫ x in K, P x * D x ∂μ) - ∫ x in K, Q x * D x ∂μ| ≤ η * ∫ x in K, D x ∂μ := by
  have iP : IntegrableOn (fun x => P x * D x) K μ := hD.continuousOn_mul hP.continuousOn hK
  have iQ : IntegrableOn (fun x => Q x * D x) K μ := hD.continuousOn_mul hQ.continuousOn hK
  rw [← integral_sub iP iQ, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (setIntegral_mono_on (iP.sub iQ).abs (hD.const_mul η) hK.measurableSet fun x hx => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (hD0 x)]
  exact mul_le_mul_of_nonneg_right (hPQ x hx) (hD0 x)

/-- A common bound for four continuous functions on a cube. -/
private lemma exists_common_bound_cube3 (N : ℝ) {f₀ f₁ f₂ f₃ : Vec3 → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ cube3 N, |f₀ x| ≤ B ∧ |f₁ x| ≤ B ∧ |f₂ x| ≤ B ∧ |f₃ x| ≤ B := by
  have hc : Continuous fun x => |f₀ x| + |f₁ x| + |f₂ x| + |f₃ x| := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_cube3_mesh N).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have hx' := ((le_abs_self _).trans (hC x hx)).trans (le_max_left C 0)
  have p₀ := abs_nonneg (f₀ x)
  have p₁ := abs_nonneg (f₁ x)
  have p₂ := abs_nonneg (f₂ x)
  have p₃ := abs_nonneg (f₃ x)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Uniform approximation of a fourfold product of continuous functions by products from a
uniformly dense class. -/
private lemma exists_dense_prod4_approx (N : ℝ) (DenseClass : Set (Vec3 → ℝ))
    (hDense_approx : ∀ f : Vec3 → ℝ, Continuous f → ∀ ε > 0,
      ∃ φ ∈ DenseClass, ∀ x ∈ cube3 N, |f x - φ x| < ε)
    {f₀ f₁ f₂ f₃ : Vec3 → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃)
    {η : ℝ} (hη : 0 < η) :
    ∃ φ₀ ∈ DenseClass, ∃ φ₁ ∈ DenseClass, ∃ φ₂ ∈ DenseClass, ∃ φ₃ ∈ DenseClass,
      ∀ x ∈ cube3 N ×ˢ (cube3 N ×ˢ (cube3 N ×ˢ cube3 N)),
        |f₀ x.1 * f₁ x.2.1 * f₂ x.2.2.1 * f₃ x.2.2.2
          - φ₀ x.1 * φ₁ x.2.1 * φ₂ x.2.2.1 * φ₃ x.2.2.2| ≤ η := by
  obtain ⟨B, hB0, hB⟩ := exists_common_bound_cube3 N h₀ h₁ h₂ h₃
  have hden : 0 < 4 * (B + 1) ^ 3 := by positivity
  obtain ⟨δ, hδ0, hδ1, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 4 * (B + 1) ^ 3 * δ ≤ η := by
    refine ⟨min 1 (η / (4 * (B + 1) ^ 3)), lt_min one_pos (div_pos hη hden), min_le_left _ _, ?_⟩
    calc 4 * (B + 1) ^ 3 * min 1 (η / (4 * (B + 1) ^ 3))
        ≤ 4 * (B + 1) ^ 3 * (η / (4 * (B + 1) ^ 3)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hden.le
      _ = η := mul_div_cancel₀ η hden.ne'
  obtain ⟨φ₀, m₀, a₀⟩ := hDense_approx f₀ h₀ δ hδ0
  obtain ⟨φ₁, m₁, a₁⟩ := hDense_approx f₁ h₁ δ hδ0
  obtain ⟨φ₂, m₂, a₂⟩ := hDense_approx f₂ h₂ δ hδ0
  obtain ⟨φ₃, m₃, a₃⟩ := hDense_approx f₃ h₃ δ hδ0
  refine ⟨φ₀, m₀, φ₁, m₁, φ₂, m₂, φ₃, m₃, fun x hx => le_trans ?_ hδη⟩
  obtain ⟨x₀, x₁, x₂, x₃⟩ := hx
  have near : ∀ {s t : ℝ}, |s| ≤ B → |s - t| < δ → |t| ≤ B + 1 := fun {s t} hs hst => by
    have := abs_sub_abs_le_abs_sub t s
    rw [abs_sub_comm t s] at this
    linarith
  have up : ∀ {s : ℝ}, |s| ≤ B → |s| ≤ B + 1 := fun hs => by linarith
  exact abs_prod4_sub_prod4_le (up (hB _ x₁).2.1) (up (hB _ x₂).2.2.1) (up (hB _ x₃).2.2.2)
    (near (hB _ x₀).1 (a₀ _ x₀)) (near (hB _ x₁).2.1 (a₁ _ x₁))
    (near (hB _ x₂).2.2.1 (a₂ _ x₂))
    (a₀ _ x₀).le (a₁ _ x₁).le (a₂ _ x₂).le (a₃ _ x₃).le

/-- Smooth-to-continuous 4-point moment extension:
if a sequence of nonnegative locally integrable densities `D_n : (Vec3 × Vec3 × Vec3 × Vec3) → ℝ`
is uniformly bounded in `L¹` on compact cube `K := (cube3 N)⁴` (`∫_K D_n ≤ M_D`), `D_lim` is
integrable on `K`, and `∫_K (∏ i, φ_i (x_i)) * D_n x → ∫_K (∏ i, φ_i (x_i)) * D_lim x` for ALL
smooth compactly supported functions `φ_0, φ_1, φ_2, φ_3` (in fact, for ANY uniform-norm dense
family of continuous functions on `cube3 N`), then the same convergence holds for ALL continuous
functions `f_0, f_1, f_2, f_3 : Vec3 → ℝ`! -/
theorem sec4_product_moment_extension_from_dense_uniform
    (N : ℝ) (hN : 0 ≤ N)
    (D_n : ℕ → (Vec3 × Vec3 × Vec3 × Vec3) → ℝ)
    (D_lim : (Vec3 × Vec3 × Vec3 × Vec3) → ℝ)
    (M_D : ℝ) (hMD : 0 ≤ M_D)
    (hDn_nonneg : ∀ n x, 0 ≤ D_n n x)
    (hDlim_nonneg : ∀ x, 0 ≤ D_lim x)
    (hDn_int : ∀ n, IntegrableOn (D_n n) (cube3 N ×ˢ (cube3 N ×ˢ (cube3 N ×ˢ cube3 N))) volume)
    (hDlim_int : IntegrableOn D_lim (cube3 N ×ˢ (cube3 N ×ˢ (cube3 N ×ˢ cube3 N))) volume)
    (hDn_bd : ∀ n, ∫ x in cube3 N ×ˢ (cube3 N ×ˢ (cube3 N ×ˢ cube3 N)), D_n n x ≤ M_D)
    (DenseClass : Set (Vec3 → ℝ))
    (hDense_cont : ∀ φ ∈ DenseClass, Continuous φ)
    (hDense_approx : ∀ f : Vec3 → ℝ, Continuous f → ∀ ε > 0,
      ∃ φ ∈ DenseClass, ∀ x ∈ cube3 N, |f x - φ x| < ε)
    (hDense_lim : ∀ φ₀ ∈ DenseClass, ∀ φ₁ ∈ DenseClass, ∀ φ₂ ∈ DenseClass, ∀ φ₃ ∈ DenseClass,
      Tendsto (fun n => ∫ x in cube3 N ×ˢ (cube3 N ×ˢ (cube3 N ×ˢ cube3 N)),
        φ₀ x.1 * φ₁ x.2.1 * φ₂ x.2.2.1 * φ₃ x.2.2.2 * D_n n x) atTop
      (nhds (∫ x in cube3 N ×ˢ (cube3 N ×ˢ (cube3 N ×ˢ cube3 N)),
        φ₀ x.1 * φ₁ x.2.1 * φ₂ x.2.2.1 * φ₃ x.2.2.2 * D_lim x))) :
    ∀ f₀ f₁ f₂ f₃ : Vec3 → ℝ, Continuous f₀ → Continuous f₁ → Continuous f₂ → Continuous f₃ →
      Tendsto (fun n => ∫ x in cube3 N ×ˢ (cube3 N ×ˢ (cube3 N ×ˢ cube3 N)),
        f₀ x.1 * f₁ x.2.1 * f₂ x.2.2.1 * f₃ x.2.2.2 * D_n n x) atTop
      (nhds (∫ x in cube3 N ×ˢ (cube3 N ×ˢ (cube3 N ×ˢ cube3 N)),
        f₀ x.1 * f₁ x.2.1 * f₂ x.2.2.1 * f₃ x.2.2.2 * D_lim x)) := by
  -- The argument holds for every real `N`; nonnegativity of `N` is not needed.
  have _ := hN
  intro f₀ f₁ f₂ f₃ h₀ h₁ h₂ h₃
  have hK : IsCompact (cube3 N ×ˢ (cube3 N ×ˢ (cube3 N ×ˢ cube3 N))) :=
    (isCompact_cube3_mesh N).prod ((isCompact_cube3_mesh N).prod
      ((isCompact_cube3_mesh N).prod (isCompact_cube3_mesh N)))
  have hL : 0 ≤ ∫ x in cube3 N ×ˢ (cube3 N ×ˢ (cube3 N ×ˢ cube3 N)), D_lim x :=
    integral_nonneg fun x => hDlim_nonneg x
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη0, hηM⟩ : ∃ η : ℝ, 0 < η ∧
      η * (M_D + ∫ x in cube3 N ×ˢ (cube3 N ×ˢ (cube3 N ×ˢ cube3 N)), D_lim x) ≤ ε / 2 := by
    refine ⟨ε / 2 / (M_D + (∫ x in cube3 N ×ˢ (cube3 N ×ˢ (cube3 N ×ˢ cube3 N)), D_lim x) + 1),
      by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨φ₀, m₀, φ₁, m₁, φ₂, m₂, φ₃, m₃, happrox⟩ :=
    exists_dense_prod4_approx N DenseClass hDense_approx h₀ h₁ h₂ h₃ hη0
  have c₀ := hDense_cont φ₀ m₀
  have c₁ := hDense_cont φ₁ m₁
  have c₂ := hDense_cont φ₂ m₂
  have c₃ := hDense_cont φ₃ m₃
  have hP : Continuous fun x : Vec3 × Vec3 × Vec3 × Vec3 =>
      f₀ x.1 * f₁ x.2.1 * f₂ x.2.2.1 * f₃ x.2.2.2 := by fun_prop
  have hQ : Continuous fun x : Vec3 × Vec3 × Vec3 × Vec3 =>
      φ₀ x.1 * φ₁ x.2.1 * φ₂ x.2.2.1 * φ₃ x.2.2.2 := by fun_prop
  filter_upwards [Metric.tendsto_nhds.1 (hDense_lim φ₀ m₀ φ₁ m₁ φ₂ m₂ φ₃ m₃) (ε / 2)
    (by linarith)] with n hn
  have b1 := abs_setIntegral_weight_sub_le hK hP hQ (hDn_nonneg n) (hDn_int n) happrox
  have b2 := abs_setIntegral_weight_sub_le hK hP hQ hDlim_nonneg hDlim_int happrox
  have b3 := mul_le_mul_of_nonneg_left (hDn_bd n) hη0.le
  rw [Real.dist_eq, abs_lt] at hn ⊢
  rw [abs_le] at b1 b2
  rw [mul_add] at hηM
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, hn.1, hn.2]

end
end IsingNontrivialScattering
