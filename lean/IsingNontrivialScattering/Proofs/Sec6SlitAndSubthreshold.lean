-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec6JointAnalytic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.4: Slit-Disk Holomorphy, Local Cauchy Splitting & Subthreshold `P = 0` Evaluation -/

/-- Evaluating a Carathéodory function (continuous in the complex variable, a.e. strongly
measurable in `q`) on the diagonal `z = q.1` is a.e. strongly measurable. -/
private lemma aestronglyMeasurable_diagonal
    (ν : Measure (ℝ × Vec2)) (g : ℂ → (ℝ × Vec2) → ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hg_cont : ∀ q, ContinuousOn (fun z => g z q) V)
    (hg_meas : ∀ z, AEStronglyMeasurable (g z) ν)
    (hmem : ∀ᵐ q ∂ν, (q.1 : ℂ) ∈ V) :
    AEStronglyMeasurable (fun q => g (q.1 : ℂ) q) ν := by
  let grid : ℕ → ℤ → ℝ := fun n k => (k : ℝ) / ((n : ℝ) + 1)
  have hstep : ∀ n : ℕ, AEStronglyMeasurable
      (fun q : ℝ × Vec2 => g (grid n ⌊((n : ℝ) + 1) * q.1⌋ : ℂ) q) ν := by
    intro n
    let cell : ℤ → Set (ℝ × Vec2) := fun k => {q | ⌊((n : ℝ) + 1) * q.1⌋ = k}
    have hcell_meas : ∀ k, MeasurableSet (cell k) := fun k =>
      (Int.measurable_floor.comp (measurable_const.mul measurable_fst)) (measurableSet_singleton k)
    have hcover : (⋃ k, cell k) = Set.univ := by
      ext q; simp [cell]
    rw [← Measure.restrict_univ (μ := ν), ← hcover, aestronglyMeasurable_iUnion_iff]
    intro k
    refine ((hg_meas (grid n k : ℂ)).restrict (s := cell k)).congr ?_
    filter_upwards [ae_restrict_mem (hcell_meas k)] with q hq
    have hq' : ⌊((n : ℝ) + 1) * q.1⌋ = k := hq
    rw [hq']
  refine aestronglyMeasurable_of_tendsto_ae atTop hstep ?_
  filter_upwards [hmem] with q hq
  have hgrid : Tendsto (fun n : ℕ => grid n ⌊((n : ℝ) + 1) * q.1⌋) atTop (𝓝 q.1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlow := Int.floor_le (((n : ℝ) + 1) * q.1)
    have hupp := Int.lt_floor_add_one (((n : ℝ) + 1) * q.1)
    have hrew : grid n ⌊((n : ℝ) + 1) * q.1⌋ - q.1 =
        ((⌊((n : ℝ) + 1) * q.1⌋ : ℝ) - ((n : ℝ) + 1) * q.1) / ((n : ℝ) + 1) := by
      simp only [grid]; field_simp
    rw [Real.dist_eq, hrew, abs_div, abs_of_pos hn]
    gcongr
    rw [abs_le]; constructor <;> linarith
  exact ((hg_cont q).continuousAt (hV.mem_nhds hq)).tendsto.comp
    ((Complex.continuous_ofReal.tendsto q.1).comp hgrid)

/-- The divided difference `q ↦ dslope (g · q) q.1 z` at fixed `z` is a.e. strongly measurable. -/
private lemma aestronglyMeasurable_dslope_diagonal
    (ν : Measure (ℝ × Vec2)) (g : ℂ → (ℝ × Vec2) → ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hg_holo : ∀ q, DifferentiableOn ℂ (fun z => g z q) V)
    (hg_meas : ∀ z, AEStronglyMeasurable (g z) ν)
    (hmem : ∀ᵐ q ∂ν, (q.1 : ℂ) ∈ V) (z : ℂ) (hz : z ∈ V) :
    AEStronglyMeasurable (fun q => dslope (fun w => g w q) (q.1 : ℂ) z) ν := by
  have hdiag := aestronglyMeasurable_diagonal ν g V hV (fun q => (hg_holo q).continuousOn) hg_meas hmem
  let shift : ℕ → ℂ := fun n => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hshift_ne : ∀ n, shift n ≠ z := by
    intro n hn
    have hzero : ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) = 0 := by simpa [shift] using hn
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact hpos.ne' (Complex.ofReal_eq_zero.mp hzero)
  have hshift : Tendsto shift atTop (𝓝 z) := by
    have hlim := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [shift, Function.comp_def] using hlim.const_add z
  have hstep : ∀ n, AEStronglyMeasurable
      (fun q : ℝ × Vec2 => (shift n - (q.1 : ℂ))⁻¹ * (g (shift n) q - g (q.1 : ℂ) q)) ν := by
    intro n
    have hinv : Measurable (fun q : ℝ × Vec2 => (shift n - (q.1 : ℂ))⁻¹) :=
      (measurable_const.sub (Complex.measurable_ofReal.comp measurable_fst)).inv
    exact hinv.aestronglyMeasurable.mul ((hg_meas (shift n)).sub hdiag)
  refine aestronglyMeasurable_of_tendsto_ae atTop hstep ?_
  filter_upwards [hmem] with q hq
  have hcont : ContinuousOn (dslope (fun w => g w q) (q.1 : ℂ)) V :=
    (continuousOn_dslope (hV.mem_nhds hq)).2
      ⟨(hg_holo q).continuousOn, (hg_holo q).differentiableAt (hV.mem_nhds hq)⟩
  have hlim := (hcont.continuousAt (hV.mem_nhds hz)).tendsto.comp hshift
  refine hlim.congr' ?_
  have hne : ∀ᶠ n in atTop, shift n ≠ (q.1 : ℂ) := by
    by_cases heq : z = (q.1 : ℂ)
    · exact Eventually.of_forall fun n => heq ▸ hshift_ne n
    · exact hshift.eventually_ne heq
  filter_upwards [hne] with n hn
  simp only [Function.comp_apply]
  rw [dslope_of_ne _ hn, slope_def_module, smul_eq_mul]

/-- Uniform Schwarz bound for the divided difference of a bounded holomorphic function. -/
private lemma norm_dslope_le_of_bounded
    (f : ℂ → ℂ) (V : Set ℂ) (M_f δ : ℝ) (hδ : 0 < δ) (a z : ℂ)
    (hball : Metric.ball a δ ⊆ V) (hz : z ∈ V)
    (hf : DifferentiableOn ℂ f V) (hbd : ∀ w ∈ V, ‖f w‖ ≤ M_f) :
    ‖dslope f a z‖ ≤ 2 * M_f / δ := by
  have ha : a ∈ V := hball (Metric.mem_ball_self hδ)
  have hdiff : ∀ w ∈ V, ‖f w - f a‖ ≤ 2 * M_f := fun w hw =>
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

/-- Local Cauchy splitting after freezing analytic factors at `q.1` on `[E₀ - δ₀, E₀ + δ₀]`:
if `g : ℂ → (ℝ × Vec2) → ℂ` is jointly bounded and holomorphic in `z` on a disk `B(E₀, R_loc)`
containing `[E₀ - δ₀, E₀ + δ₀] × [-δ₀, δ₀]`, and `ρ₀` is `μ_loc`-integrable on `[2m, B_loc] × ℝ²`,
then splitting `g z q / (q.1 - z) = ((g z q - g (q.1) q) / (q.1 - z)) + g (q.1) q / (q.1 - z)`
on the near-cut portion `q.1 ∈ [E₀ - 2δ₀, E₀ + 2δ₀]` and keeping the far-cut portion holomorphic
produces a continuous remainder `h` on `[E₀ - δ₀, E₀ + δ₀] × [-δ₀, δ₀]` plus a `z`-independent
integrable Cauchy density `ρ_frozen` on `[2m, B_loc] × ℝ²` (discharging the local Cauchy splitting
needed for slit-disk holomorphy and local Cauchy splitting). -/
theorem sec6_freeze_analytic_factor_local_cauchy
    (m B_loc E₀ δ₀ R_loc : ℝ)
    (hm : 0 < m) (hB : 2 * m < B_loc) (hδ₀ : 0 < δ₀) (hR : 4 * δ₀ < R_loc)
    (hI_sub : Set.Icc (E₀ - 2 * δ₀) (E₀ + 2 * δ₀) ⊆ Set.Ioo (2 * m) B_loc)
    (μ_loc : Measure (ℝ × Vec2)) [IsFiniteMeasure μ_loc]
    (g : ℂ → (ℝ × Vec2) → ℂ) (ρ₀ : ℝ × Vec2 → ℂ) (M_g : ℝ) (hMg : 0 ≤ M_g)
    (hg_holo : ∀ q, DifferentiableOn ℂ (fun z => g z q) (Metric.ball (E₀ : ℂ) R_loc))
    (hg_meas : ∀ z, AEStronglyMeasurable (fun q => g z q) (μ_loc.restrict (Set.Icc (2 * m) B_loc ×ˢ Set.univ)))
    (hg_bd : ∀ z ∈ Metric.ball (E₀ : ℂ) R_loc, ∀ q, ‖g z q‖ ≤ M_g)
    (hρ₀_int : IntegrableOn ρ₀ (Set.Icc (2 * m) B_loc ×ˢ (Set.univ : Set Vec2)) μ_loc) :
    ∃ (h : ℂ → ℂ) (ρ_frozen : ℝ × Vec2 → ℂ),
      ContinuousOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
        (Set.Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Set.Icc (-δ₀) δ₀) ∧
      IntegrableOn ρ_frozen (Set.Icc (2 * m) B_loc ×ˢ (Set.univ : Set Vec2)) μ_loc ∧
      ∀ p ∈ Set.Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Set.Ioc 0 δ₀,
        let z : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
        (∫ q in Set.Icc (2 * m) B_loc ×ˢ (Set.univ : Set Vec2),
          g z q * ρ₀ q / ((q.1 : ℂ) - z) ∂μ_loc) =
        h z + ∫ q in Set.Icc (2 * m) B_loc ×ˢ (Set.univ : Set Vec2),
          ρ_frozen q / ((q.1 : ℂ) - z) ∂μ_loc := by
  -- The splitting is purely local: positivity of `m` and the window position (`hm`, `hB`, `hI_sub`)
  -- are recorded in the statement but are not needed by the argument.
  have _ := And.intro hm (And.intro hB hI_sub)
  classical
  let S : Set (ℝ × Vec2) := Set.Icc (2 * m) B_loc ×ˢ Set.univ
  let near : Set (ℝ × Vec2) := {q | q.1 ∈ Set.Icc (E₀ - 2 * δ₀) (E₀ + 2 * δ₀)}
  let V : Set ℂ := Metric.ball (E₀ : ℂ) R_loc
  let ν : Measure (ℝ × Vec2) := μ_loc.restrict S
  let box : Set (ℝ × ℝ) := Set.Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Set.Icc (-δ₀) δ₀
  let zOf : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  let remNear : ℂ → ℝ × Vec2 → ℂ := fun z q => -dslope (fun w => g w q) (q.1 : ℂ) z * ρ₀ q
  let remFar : ℂ → ℝ × Vec2 → ℂ := fun z q => g z q * ρ₀ q / ((q.1 : ℂ) - z)
  let rem : ℂ → ℝ × Vec2 → ℂ := fun z => near.piecewise (remNear z) (remFar z)
  let ρ_frozen : ℝ × Vec2 → ℂ := near.piecewise (fun q => g (q.1 : ℂ) q * ρ₀ q) (fun _ => 0)
  have hV : IsOpen V := Metric.isOpen_ball
  have hnear_meas : MeasurableSet near := measurable_fst measurableSet_Icc
  have hρ₀ : Integrable ρ₀ ν := hρ₀_int
  have hg_meas' : ∀ z, AEStronglyMeasurable (g z) (ν.restrict near) := fun z => (hg_meas z).restrict
  -- Geometry of the near cut and of the closed box.
  have hnear_ball : ∀ q ∈ near, Metric.ball (q.1 : ℂ) δ₀ ⊆ V := by
    intro q hq
    refine Metric.ball_subset_ball' ?_
    have hdist : dist (q.1 : ℂ) (E₀ : ℂ) ≤ 2 * δ₀ := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hq.1, hq.2]
    linarith
  have hnear_V : ∀ q ∈ near, (q.1 : ℂ) ∈ V := fun q hq => hnear_ball q hq (Metric.mem_ball_self hδ₀)
  have hbox_V : ∀ p ∈ box, zOf p ∈ V := by
    intro p hp
    have hre : ‖((p.1 - E₀ : ℝ) : ℂ)‖ ≤ δ₀ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hp.1.1, hp.1.2]
    have him : ‖(p.2 : ℂ) * Complex.I‖ ≤ δ₀ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr hp.2
    have hsplit : zOf p - (E₀ : ℂ) = ((p.1 - E₀ : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I := by
      simp only [zOf]; push_cast; ring
    rw [Metric.mem_ball, dist_eq_norm, hsplit]
    linarith [norm_add_le ((p.1 - E₀ : ℝ) : ℂ) ((p.2 : ℂ) * Complex.I)]
  have hfar_dist : ∀ p ∈ box, ∀ q ∉ near, δ₀ ≤ ‖(q.1 : ℂ) - zOf p‖ := by
    intro p hp q hq
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have hre : ((q.1 : ℂ) - zOf p).re = q.1 - p.1 := by simp [zOf]
    rw [hre, le_abs]
    by_contra hcon
    push Not at hcon
    exact hq ⟨by linarith [hcon.2, hp.1.1], by linarith [hcon.1, hp.1.2]⟩
  -- Measurability, domination and continuity of the remainder integrand.
  have hmem_near : ∀ᵐ q ∂(ν.restrict near), (q.1 : ℂ) ∈ V := by
    filter_upwards [ae_restrict_mem hnear_meas] with q hq using hnear_V q hq
  have hcauchy_meas : ∀ z : ℂ, Measurable (fun q : ℝ × Vec2 => ((q.1 : ℂ) - z)⁻¹) := fun z =>
    ((Complex.measurable_ofReal.comp measurable_fst).sub measurable_const).inv
  have hrem_meas : ∀ p ∈ box, AEStronglyMeasurable (rem (zOf p)) ν := by
    intro p hp
    refine AEStronglyMeasurable.piecewise hnear_meas.nullMeasurableSet ?_ ?_
    · exact (aestronglyMeasurable_dslope_diagonal (ν.restrict near) g V hV hg_holo hg_meas'
        hmem_near (zOf p) (hbox_V p hp)).neg.mul hρ₀.aestronglyMeasurable.restrict
    · simp only [remFar, div_eq_mul_inv]
      exact (((hg_meas (zOf p)).mul hρ₀.aestronglyMeasurable).mul
        (hcauchy_meas (zOf p)).aestronglyMeasurable).restrict
  have hrem_bd : ∀ p ∈ box, ∀ q, ‖rem (zOf p) q‖ ≤ 2 * M_g / δ₀ * ‖ρ₀ q‖ := by
    intro p hp q
    by_cases hq : q ∈ near
    · simp only [rem, Set.piecewise_eq_of_mem _ _ _ hq, remNear, norm_mul, norm_neg]
      gcongr
      exact norm_dslope_le_of_bounded _ V M_g δ₀ hδ₀ _ _ (hnear_ball q hq) (hbox_V p hp)
        (hg_holo q) (fun w hw => hg_bd w hw q)
    · simp only [rem, Set.piecewise_eq_of_notMem _ _ _ hq, remFar, norm_div, norm_mul]
      rw [mul_div_right_comm]
      gcongr
      · linarith [hg_bd (zOf p) (hbox_V p hp) q]
      · exact hfar_dist p hp q hq
  have hbound_int : Integrable (fun q => 2 * M_g / δ₀ * ‖ρ₀ q‖) ν := hρ₀.norm.const_mul _
  have hzOf_cont : Continuous zOf := by fun_prop
  have hrem_cont : ∀ q, ContinuousOn (fun p => rem (zOf p) q) box := by
    intro q
    by_cases hq : q ∈ near
    · simp only [rem, Set.piecewise_eq_of_mem _ _ _ hq, remNear]
      have hslope : ContinuousOn (dslope (fun w => g w q) (q.1 : ℂ)) V :=
        (continuousOn_dslope (hV.mem_nhds (hnear_V q hq))).2
          ⟨(hg_holo q).continuousOn, (hg_holo q).differentiableAt (hV.mem_nhds (hnear_V q hq))⟩
      exact ((hslope.comp hzOf_cont.continuousOn hbox_V).neg).mul continuousOn_const
    · simp only [rem, Set.piecewise_eq_of_notMem _ _ _ hq, remFar]
      refine (((hg_holo q).continuousOn.comp hzOf_cont.continuousOn hbox_V).mul
        continuousOn_const).div (continuousOn_const.sub hzOf_cont.continuousOn) fun p hp => ?_
      exact norm_pos_iff.mp (hδ₀.trans_le (hfar_dist p hp q hq))
  -- The frozen density is integrable, with or without the Cauchy factor.
  have hfrozen_int : Integrable ρ_frozen ν := by
    refine (hρ₀.norm.const_mul M_g).mono' ?_ (Eventually.of_forall fun q => ?_)
    · exact AEStronglyMeasurable.piecewise hnear_meas.nullMeasurableSet
        ((aestronglyMeasurable_diagonal (ν.restrict near) g V hV
          (fun q => (hg_holo q).continuousOn) hg_meas' hmem_near).mul
          hρ₀.aestronglyMeasurable.restrict) aestronglyMeasurable_const
    · by_cases hq : q ∈ near
      · simp only [ρ_frozen, Set.piecewise_eq_of_mem _ _ _ hq, norm_mul]
        gcongr
        exact hg_bd _ (hnear_V q hq) q
      · simp only [ρ_frozen, Set.piecewise_eq_of_notMem _ _ _ hq, norm_zero]
        positivity
  refine ⟨fun z => ∫ q, rem z q ∂ν, ρ_frozen, ?_, hfrozen_int, ?_⟩
  · exact continuousOn_of_dominated hrem_meas
      (fun p hp => Eventually.of_forall (hrem_bd p hp)) hbound_int (Eventually.of_forall hrem_cont)
  intro p hp
  have hp_box : p ∈ box := ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩
  have him_dist : ∀ q : ℝ × Vec2, p.2 ≤ ‖(q.1 : ℂ) - zOf p‖ := by
    intro q
    have him : ((q.1 : ℂ) - zOf p).im = -p.2 := by simp [zOf]
    have hle := Complex.abs_im_le_norm ((q.1 : ℂ) - zOf p)
    rw [him, abs_neg] at hle
    exact (le_abs_self _).trans hle
  have hne : ∀ q : ℝ × Vec2, (q.1 : ℂ) - zOf p ≠ 0 := fun q =>
    norm_pos_iff.mp (hp.2.1.trans_le (him_dist q))
  have hrem_int : Integrable (rem (zOf p)) ν :=
    hbound_int.mono' (hrem_meas p hp_box) (Eventually.of_forall (hrem_bd p hp_box))
  have hcauchy_int : Integrable (fun q => ρ_frozen q / ((q.1 : ℂ) - zOf p)) ν := by
    refine (hfrozen_int.norm.div_const p.2).mono' ?_ (Eventually.of_forall fun q => ?_)
    · simp only [div_eq_mul_inv]
      exact hfrozen_int.aestronglyMeasurable.mul (hcauchy_meas (zOf p)).aestronglyMeasurable
    · rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hp.2.1 (him_dist q)
  change (∫ q, g (zOf p) q * ρ₀ q / ((q.1 : ℂ) - zOf p) ∂ν) =
    (∫ q, rem (zOf p) q ∂ν) + ∫ q, ρ_frozen q / ((q.1 : ℂ) - zOf p) ∂ν
  rw [← integral_add hrem_int hcauchy_int]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  by_cases hq : q ∈ near
  · have hzq : zOf p ≠ (q.1 : ℂ) := fun heq => hne q (by rw [heq, sub_self])
    have hzq' : zOf p - (q.1 : ℂ) ≠ 0 := sub_ne_zero.mpr hzq
    have hqz := hne q
    simp only [rem, ρ_frozen, Set.piecewise_eq_of_mem _ _ _ hq, remNear]
    rw [dslope_of_ne _ hzq, slope_def_field, ← neg_sub (q.1 : ℂ) (zOf p), div_neg, neg_neg]
    field_simp
    ring
  · simp only [rem, ρ_frozen, Set.piecewise_eq_of_notMem _ _ _ hq, remFar, zero_div, add_zero]

/-- Exact subthreshold `P = 0` evaluation and Euclidean density continuity for measurable `Uj_dens` with the
axis bound of Lemma 3.1 (supporting implication for Section 6.4; identifying the physical `JDens` and `ATested` with
this Euclidean integral remains separate): for `0 < z < 2m` and unit vector `e = thetaToUnit θ`,
`boostKSub m z (0, 0) e = boostKSubthreshold m z e`, and the Euclidean subthreshold density
`P ↦ lszDoubleADensity m s s' (fun _ P u v k k' => JSliceEuclidean z P k k' Uj_dens u v) z P (boostKSub m z P e) (boostKSub m z P e)`
is continuous on a positive ball `ball2 r_sub` around `0` and equals
`(1 / (16 * (z / 2) ^ 4)) * intJConcrete m z e Uj_dens` at `P = (0, 0)`. -/
theorem sec6_subthreshold_density_agreement_and_p0
    (m M_src C_U s s' : ℝ) (hm : 0 < m) (hM : 2 * m < M_src) (hCU : 0 < C_U)
    (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hUj_meas : AEStronglyMeasurable Uj_dens volume)
    (hUj_decay : ∀ (u : Vec3 × Vec3 × Vec3) (v : Vec3), normSq3 v = 1 →
      let x := fourVec0 u
      let g := projGaps v x
      |Uj_dens u| ≤ C_U * (1 + fourDiam x) ^ 2 *
        Real.exp (-M_src * (g.1 + g.2.2) - 2 * m * g.2.1))
    (z : ℝ) (hz_pos : 0 < z) (hz_lt : z < 2 * m) (θ : ℝ) :
    let e := (thetaToUnit θ).1
    let ADensitySub : Vec2 → ℂ := fun P =>
      lszDoubleADensity m s s'
        (fun _ P u v k k' => JSliceEuclidean z P k k' Uj_dens u v)
        (z : ℂ) P (boostKSub m z P e) (boostKSub m z P e)
    (boostKSub m z (0, 0) e = boostKSubthreshold m z e) ∧
    (∃ r_sub : ℝ, 0 < r_sub ∧ r_sub ≤ z / 2 ∧
      ContinuousOn ADensitySub (ball2 r_sub) ∧
      ADensitySub (0, 0) =
        lszDoubleADensity m s s'
          (fun _ P u v k k' => JSliceEuclidean z P k k' Uj_dens u v)
          (z : ℂ) (0, 0) (boostKSubthreshold m z e) (boostKSubthreshold m z e) ∧
      ADensitySub (0, 0) = (1 / (16 * ((z / 2 : ℝ) : ℂ) ^ 4)) * (intJConcrete m z e Uj_dens : ℂ)) := by
  intro e ADensitySub
  have hboost : boostKSub m z (0, 0) e = boostKSubthreshold m z e :=
    Proofs.sec6_boostKSub_at_zero m z e hz_pos
  obtain ⟨r_sub, hr_pos, hr_le, hcont, hvalue⟩ :=
    Proofs.sec6_subthreshold_euclidean_density_continuous m M_src C_U s s' hm hM hCU Uj_dens
      hUj_meas hUj_decay z e hz_pos hz_lt (thetaToUnit θ).2
  refine ⟨hboost, r_sub, hr_pos, hr_le, hcont, ?_, hvalue⟩
  simp only [ADensitySub, hboost]

end
end IsingNontrivialScattering
