-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import IsingNontrivialScattering.Proofs.Sec3Margin
import IsingNontrivialScattering.Proofs.Sec3PairCoordsChange
import IsingNontrivialScattering.Proofs.Sec3SourceDecay
import IsingNontrivialScattering.Proofs.Sec4Integrals
import IsingNontrivialScattering.Proofs.Sec6Continuation
import IsingNontrivialScattering.Proofs.Sec6DoubleIntegral
import IsingNontrivialScattering.Proofs.Sec6KernelIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open MeasureTheory Filter Topology Metric Set

/-! ### Section 6.1 & 6.4: Cauchy-Splitting Upper-Box `L¹`, On-Shell Subthreshold Boost
Euclidean Density Continuity, and Intrinsic Polydisk Cauchy Substitution

Proves three self-contained analytic theorems:
1. `sec6_cauchy_splitting_implies_box_L1`: Any `μ_S`-valued 2D spectral Cauchy splitting
   `f z = h z + ∫ q in [2m, B₁] × univ, ρ q / (q.1 - z) ∂μ_S` (as produced by `lem_lszdouble`)
   is automatically `DifferentiableOn ℂ f (slitDisk (2m) r')` and `IntegrableOn` on every
   upper box `[E₀ - δ₀, E₀ + δ₀] × (0, δ₀]` contained in `ball (2m) r'`.
2. `sec6_boostKSub_onshell` & `sec6_subthreshold_euclidean_density_continuous` (Section 6.4):
   For `0 < m`, `0 < z < 2m`, `onUnitCircle e`, and small real `P`, the
   on-shell subthreshold boost `boostKSub m z P e` satisfies `ω₁ = z/2 + i κ d / w`,
   `ω₂ = z/2 - i κ d / w` (`ω₁ + ω₂ = z`, purely imaginary `δ = i κ d / w`), and the
   substituted Euclidean density `P ↦ lszDoubleADensity ... (z : ℂ) P (boostKSub m z P e) (boostKSub m z P e)`
   is `ContinuousOn (ball2 r_sub)` for measurable `Uj_dens` with the axis bound of Lemma 3.1, by
   `sec3_strict_diameter_margin`, evaluating at `P = (0, 0)` to
   `(1 / (16 (z/2)⁴)) * intJConcrete m z e Uj_dens`.
3. `sec6_cauchySub4_congr_ae`, `sec6_cauchySub4_differentiableOn`, and
   `sec6_cauchy4_pointwise_formula` (Section 6.1): Intrinsic 4-fold Cauchy-circle
   substitution into an `L¹(μ)`-bounded family `ρ : Q → CVec2 → CVec2 → ℂ`, invariant under
   `μ`-null representative changes at each fixed `(ζ, ζ')` (ruling out the diagonal `1_{k=P}`
   obstruction) and `DifferentiableOn ℂ` in auxiliary holomorphic parameters `w ∈ U`, together
   with the scalar 4-variable Cauchy integral formula on `closedBall 0 R` (under continuity up
   to the boundary torus and separate interior holomorphy). -/

/-! #### Part 1: `μ_S`-Valued 2D Cauchy Splitting Implies Slit-Disk Holomorphy & Upper-Box `L¹` -/

theorem sec6_cauchy_splitting_implies_box_L1
    (m r' B₁ E₀ δ₀ : ℝ) (_hr' : 0 < r') (hδ₀ : 0 < δ₀)
    (hbox_ball : ∀ x ∈ Icc (E₀ - δ₀) (E₀ + δ₀), ∀ y ∈ Icc (-δ₀) δ₀,
      ((x : ℂ) + (y : ℂ) * Complex.I) ∈ ball ((2 * m : ℝ) : ℂ) r')
    (μ_S : Measure (ℝ × Vec2)) [IsFiniteMeasure μ_S]
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h (ball ((2 * m : ℝ) : ℂ) r'))
    (ρ : ℝ × Vec2 → ℂ) (hρ : IntegrableOn ρ (Icc (2 * m) B₁ ×ˢ (univ : Set Vec2)) μ_S)
    (f : ℂ → ℂ)
    (hf_eq : ∀ z ∈ slitDisk (2 * m) r',
      f z = h z + ∫ q in Icc (2 * m) B₁ ×ˢ (univ : Set Vec2), ρ q / ((q.1 : ℂ) - z) ∂μ_S) :
    DifferentiableOn ℂ f (slitDisk (2 * m) r') ∧
    IntegrableOn (fun p : ℝ × ℝ => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc 0 δ₀) := by
  let S_dom : Set (ℝ × Vec2) := Icc (2 * m) B₁ ×ˢ (univ : Set Vec2)
  have hS_meas : MeasurableSet S_dom := measurableSet_Icc.prod MeasurableSet.univ
  have hbox_slit : ∀ p ∈ Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc 0 δ₀,
      ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∈ slitDisk (2 * m) r' := by
    intro p hp
    refine ⟨hbox_ball p.1 hp.1 p.2 ⟨by linarith [hp.2.1], hp.2.2⟩, fun hbad => ?_⟩
    have him : (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)).im = p.2 := by simp
    linarith [hbad.1, hp.2.1]
  have hcauchy_diff : DifferentiableOn ℂ
      (fun z : ℂ => ∫ q in S_dom, ρ q / ((q.1 : ℂ) - z) ∂μ_S) (slitDisk (2 * m) r') := by
    intro z₀ hz₀
    have hopen : IsOpen (slitDisk (2 * m) r') := isOpen_slitDisk (2 * m) r'
    obtain ⟨δ_z, hδz_pos, _⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
    have hz₀_dist : ∃ d > 0, ∀ lam ∈ Icc (2 * m) B₁, d ≤ ‖(lam : ℂ) - z₀‖ := by
      have hcomp : IsCompact (Complex.ofReal '' Icc (2 * m) B₁) :=
        isCompact_Icc.image Complex.continuous_ofReal
      by_cases hne : (Icc (2 * m) B₁).Nonempty
      · have hnot : z₀ ∉ Complex.ofReal '' Icc (2 * m) B₁ := by
          rintro ⟨lam, hlam, rfl⟩
          exact hz₀.2 ⟨by simp, by simpa using hlam.1⟩
        have hpos : 0 < Metric.infDist z₀ (Complex.ofReal '' Icc (2 * m) B₁) :=
          (hcomp.isClosed.notMem_iff_infDist_pos (hne.image _)).mp hnot
        refine ⟨Metric.infDist z₀ (Complex.ofReal '' Icc (2 * m) B₁), hpos, fun lam hlam => ?_⟩
        rw [← Complex.dist_eq, dist_comm]
        exact Metric.infDist_le_dist_of_mem ⟨lam, hlam, rfl⟩
      · refine ⟨1, zero_lt_one, fun lam hlam => False.elim (hne ⟨lam, hlam⟩)⟩
    obtain ⟨d, hd_pos, hd_le⟩ := hz₀_dist
    let ε : ℝ := min (δ_z / 2) (d / 2)
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hlow : ∀ z ∈ ball z₀ ε, ∀ q ∈ S_dom, d / 2 ≤ ‖(q.1 : ℂ) - z‖ := by
      intro z hz q hq
      have h1 : d ≤ ‖(q.1 : ℂ) - z₀‖ := hd_le q.1 hq.1
      have h2 : ‖z - z₀‖ < d / 2 :=
        lt_of_lt_of_le (show ‖z - z₀‖ < ε by simpa [Metric.mem_ball, Complex.dist_eq] using hz) (min_le_right _ _)
      have htri : ‖(q.1 : ℂ) - z₀‖ ≤ ‖(q.1 : ℂ) - z‖ + ‖z - z₀‖ := by
        calc ‖(q.1 : ℂ) - z₀‖ = ‖((q.1 : ℂ) - z) + (z - z₀)‖ := by ring_nf
          _ ≤ ‖(q.1 : ℂ) - z‖ + ‖z - z₀‖ := norm_add_le _ _
      linarith
    have hder : HasDerivAt (fun z : ℂ => ∫ q in S_dom, ρ q / ((q.1 : ℂ) - z) ∂μ_S)
        (∫ q in S_dom, ρ q / ((q.1 : ℂ) - z₀) ^ 2 ∂μ_S) z₀ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball z₀ ε)
        (F := fun z q => ρ q / ((q.1 : ℂ) - z))
        (F' := fun z q => ρ q / ((q.1 : ℂ) - z) ^ 2)
        (bound := fun q => ‖ρ q‖ / (d / 2) ^ 2)
        (Metric.ball_mem_nhds z₀ hε_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
      · refine Eventually.of_forall fun z => ?_
        have hrew : (fun q : ℝ × Vec2 => ρ q / ((q.1 : ℂ) - z)) = fun q => ρ q * ((q.1 : ℂ) - z)⁻¹ := by
          ext q; exact div_eq_mul_inv _ _
        rw [hrew]
        exact hρ.aestronglyMeasurable.mul
          (((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const).measurable.inv.aestronglyMeasurable)
      · refine (hρ.norm.div_const (d / 2)).mono' ?_ ?_
        · have hrew : (fun q : ℝ × Vec2 => ρ q / ((q.1 : ℂ) - z₀)) = fun q => ρ q * ((q.1 : ℂ) - z₀)⁻¹ := by
            ext q; exact div_eq_mul_inv _ _
          rw [hrew]
          exact hρ.aestronglyMeasurable.mul
            (((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const).measurable.inv.aestronglyMeasurable)
        · filter_upwards [ae_restrict_mem hS_meas] with q hq
          rw [norm_div]
          exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (hlow z₀ (Metric.mem_ball_self hε_pos) q hq)
      · have hrew : (fun q : ℝ × Vec2 => ρ q / ((q.1 : ℂ) - z₀) ^ 2) =
            fun q => ρ q * (((q.1 : ℂ) - z₀) ^ 2)⁻¹ := by ext q; exact div_eq_mul_inv _ _
        rw [hrew]
        exact hρ.aestronglyMeasurable.mul
          ((((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const).pow 2).measurable.inv.aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem hS_meas] with q hq z hz
        rw [norm_div, norm_pow]
        have hsq : (d / 2) ^ 2 ≤ ‖(q.1 : ℂ) - z‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hlow z hz q hq) 2
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hsq
      · exact hρ.norm.div_const ((d / 2) ^ 2)
      · filter_upwards [ae_restrict_mem hS_meas] with q hq z hz
        have hne : (q.1 : ℂ) - z ≠ 0 := by
          intro h0; have := hlow z hz q hq; rw [h0, norm_zero] at this; linarith
        have hsub : HasDerivAt (fun w : ℂ => (q.1 : ℂ) - w) (-1) z := by
          simpa [Pi.sub_def] using (hasDerivAt_const z (q.1 : ℂ)).sub (hasDerivAt_id z)
        have hdiv := (hasDerivAt_const z (ρ q)).div hsub hne
        convert hdiv using 1
        ring
    exact hder.differentiableAt.differentiableWithinAt
  have hf_diff : DifferentiableOn ℂ f (slitDisk (2 * m) r') :=
    ((hh.mono sdiff_subset).add hcauchy_diff).congr hf_eq
  refine ⟨hf_diff, ?_⟩
  let Rbox : Set (ℝ × ℝ) := Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Icc (-δ₀) δ₀
  let Rup : Set (ℝ × ℝ) := Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc 0 δ₀
  have hRup_meas : MeasurableSet Rup := measurableSet_Icc.prod measurableSet_Ioc
  have hh_int : IntegrableOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) Rup := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) Rbox :=
      hh.continuousOn.comp (by fun_prop) (fun p hp => hbox_ball p.1 hp.1 p.2 hp.2)
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Subset.rfl (fun y hy => ⟨by linarith [hy.1], hy.2⟩))
  have hc_int : IntegrableOn (fun p : ℝ × ℝ =>
      ∫ q in S_dom, ρ q / ((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ∂μ_S) Rup := by
    have hjoint_meas : AEStronglyMeasurable
        (fun pq : (ℝ × ℝ) × (ℝ × Vec2) =>
          ρ pq.2 / ((pq.2.1 : ℂ) - ((pq.1.1 : ℂ) + (pq.1.2 : ℂ) * Complex.I)))
        ((volume.restrict Rup).prod (μ_S.restrict S_dom)) := by
      have h1 : AEStronglyMeasurable (fun pq : (ℝ × ℝ) × (ℝ × Vec2) => ρ pq.2)
          ((volume.restrict Rup).prod (μ_S.restrict S_dom)) :=
        hρ.aestronglyMeasurable.comp_snd
      have h2 : AEStronglyMeasurable (fun pq : (ℝ × ℝ) × (ℝ × Vec2) =>
          ((pq.2.1 : ℂ) - ((pq.1.1 : ℂ) + (pq.1.2 : ℂ) * Complex.I))⁻¹)
          ((volume.restrict Rup).prod (μ_S.restrict S_dom)) := by
        rw [Measure.prod_restrict]
        refine ContinuousOn.aestronglyMeasurable ?_ (hRup_meas.prod hS_meas)
        refine ContinuousOn.inv₀ (by fun_prop) (fun pq hpq h0 => ?_)
        have him := congrArg Complex.im h0
        simp at him; linarith [hpq.1.2.1]
      have hrew : (fun pq : (ℝ × ℝ) × (ℝ × Vec2) =>
          ρ pq.2 / ((pq.2.1 : ℂ) - ((pq.1.1 : ℂ) + (pq.1.2 : ℂ) * Complex.I))) =
          fun pq => ρ pq.2 * ((pq.2.1 : ℂ) - ((pq.1.1 : ℂ) + (pq.1.2 : ℂ) * Complex.I))⁻¹ := by
        ext pq; exact div_eq_mul_inv _ _
      rw [hrew]; exact h1.mul h2
    have hjoint_int : Integrable
        (fun pq : (ℝ × ℝ) × (ℝ × Vec2) =>
          ρ pq.2 / ((pq.2.1 : ℂ) - ((pq.1.1 : ℂ) + (pq.1.2 : ℂ) * Complex.I)))
        ((volume.restrict Rup).prod (μ_S.restrict S_dom)) := by
      rw [integrable_prod_iff' hjoint_meas]
      refine ⟨ae_of_all _ fun q => ?_, ?_⟩
      · have hbox_q := (cauchy_kernel_box_L1 (E₀ - δ₀) (E₀ + δ₀) δ₀ (by linarith) hδ₀ q.1).1
        have hrew : (fun p : ℝ × ℝ => ρ q / ((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))) =
            fun p => ρ q * ((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹ := by
          ext p; exact div_eq_mul_inv _ _
        rw [hrew]
        refine (hbox_q.const_mul ‖ρ q‖).mono' ?_ (ae_of_all _ fun p => by rw [norm_mul])
        have hcont : ContinuousOn (fun p : ℝ × ℝ =>
            ρ q * ((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹) Rup :=
          continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) (fun p hp h0 => by
            have him := congrArg Complex.im h0; simp at him; linarith [hp.2.1]))
        exact hcont.aestronglyMeasurable hRup_meas
      · refine (hρ.norm.const_mul (8 * Real.sqrt ((E₀ + δ₀) - (E₀ - δ₀)) * Real.sqrt δ₀)).mono'
          (hjoint_meas.norm.prod_swap.integral_prod_right') ?_
        refine ae_of_all _ fun q => ?_
        have hbox_q := cauchy_kernel_box_L1 (E₀ - δ₀) (E₀ + δ₀) δ₀ (by linarith) hδ₀ q.1
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hrew : (fun p : ℝ × ℝ => ‖ρ q / ((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))‖) =
            fun p => ‖ρ q‖ * ‖((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹‖ := by
          ext p; rw [div_eq_mul_inv, norm_mul]
        rw [hrew, integral_const_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hbox_q.2 (norm_nonneg _)
    exact hjoint_int.integral_prod_left
  have hcongr : EqOn (fun p : ℝ × ℝ => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) +
        ∫ q in S_dom, ρ q / ((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ∂μ_S) Rup :=
    fun p hp => hf_eq _ (hbox_slit p hp)
  exact (hh_int.add hc_int).congr_fun hcongr.symm hRup_meas

/-- Local upper-box `L¹` integrability from ANY local Cauchy splitting on `[E₀ - δ₀, E₀ + δ₀] × (0, δ₀]`
with `h` continuous on the closed box (no regularity through `2m` required) and any finite Borel measure `μ_loc`. -/
theorem sec6_local_cauchy_splitting_implies_box_L1
    (m B_loc E₀ δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (μ_loc : Measure (ℝ × Vec2)) [IsFiniteMeasure μ_loc]
    (h : ℂ → ℂ)
    (hh_cont : ContinuousOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Icc (-δ₀) δ₀))
    (ρ : ℝ × Vec2 → ℂ) (hρ : IntegrableOn ρ (Icc (2 * m) B_loc ×ˢ (univ : Set Vec2)) μ_loc)
    (f : ℂ → ℂ)
    (hf_eq : ∀ p ∈ Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc 0 δ₀,
      f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) =
        h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) +
        ∫ q in Icc (2 * m) B_loc ×ˢ (univ : Set Vec2),
          ρ q / ((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ∂μ_loc) :
    IntegrableOn (fun p : ℝ × ℝ => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc 0 δ₀) := by
  let S_dom : Set (ℝ × Vec2) := Icc (2 * m) B_loc ×ˢ (univ : Set Vec2)
  let Rup : Set (ℝ × ℝ) := Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Ioc 0 δ₀
  have hRup_meas : MeasurableSet Rup := measurableSet_Icc.prod measurableSet_Ioc
  have hh_int : IntegrableOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) Rup :=
    (hh_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Subset.rfl (fun y hy => ⟨by linarith [hy.1], hy.2⟩))
  have hc_int : IntegrableOn (fun p : ℝ × ℝ =>
      ∫ q in S_dom, ρ q / ((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ∂μ_loc) Rup := by
    have hjoint_meas : AEStronglyMeasurable
        (fun pq : (ℝ × ℝ) × (ℝ × Vec2) =>
          ρ pq.2 / ((pq.2.1 : ℂ) - ((pq.1.1 : ℂ) + (pq.1.2 : ℂ) * Complex.I)))
        ((volume.restrict Rup).prod (μ_loc.restrict S_dom)) := by
      have h1 : AEStronglyMeasurable (fun pq : (ℝ × ℝ) × (ℝ × Vec2) => ρ pq.2)
          ((volume.restrict Rup).prod (μ_loc.restrict S_dom)) :=
        hρ.aestronglyMeasurable.comp_snd
      have h2 : AEStronglyMeasurable
          (fun pq : (ℝ × ℝ) × (ℝ × Vec2) =>
            ((pq.2.1 : ℂ) - ((pq.1.1 : ℂ) + (pq.1.2 : ℂ) * Complex.I))⁻¹)
          ((volume.restrict Rup).prod (μ_loc.restrict S_dom)) :=
        (((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).sub
          ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).add
            ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
              continuous_const))).measurable.inv).aestronglyMeasurable
      have hrew : (fun pq : (ℝ × ℝ) × (ℝ × Vec2) =>
          ρ pq.2 / ((pq.2.1 : ℂ) - ((pq.1.1 : ℂ) + (pq.1.2 : ℂ) * Complex.I))) =
          fun pq => ρ pq.2 * ((pq.2.1 : ℂ) - ((pq.1.1 : ℂ) + (pq.1.2 : ℂ) * Complex.I))⁻¹ := by
        ext pq; exact div_eq_mul_inv _ _
      rw [hrew]; exact h1.mul h2
    have hjoint_int : Integrable
        (fun pq : (ℝ × ℝ) × (ℝ × Vec2) =>
          ρ pq.2 / ((pq.2.1 : ℂ) - ((pq.1.1 : ℂ) + (pq.1.2 : ℂ) * Complex.I)))
        ((volume.restrict Rup).prod (μ_loc.restrict S_dom)) := by
      rw [integrable_prod_iff' hjoint_meas]
      refine ⟨ae_of_all _ fun q => ?_, ?_⟩
      · have hbox_q := (cauchy_kernel_box_L1 (E₀ - δ₀) (E₀ + δ₀) δ₀ (by linarith) hδ₀ q.1).1
        have hrew : (fun p : ℝ × ℝ => ρ q / ((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))) =
            fun p => ρ q * ((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹ := by
          ext p; exact div_eq_mul_inv _ _
        rw [hrew]
        refine (hbox_q.const_mul ‖ρ q‖).mono' ?_ (ae_of_all _ fun p => by rw [norm_mul])
        have hcont : ContinuousOn (fun p : ℝ × ℝ =>
            ρ q * ((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹) Rup :=
          continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) (fun p hp h0 => by
            have him := congrArg Complex.im h0; simp at him; linarith [hp.2.1]))
        exact hcont.aestronglyMeasurable hRup_meas
      · refine (hρ.norm.const_mul (8 * Real.sqrt ((E₀ + δ₀) - (E₀ - δ₀)) * Real.sqrt δ₀)).mono'
          (hjoint_meas.norm.prod_swap.integral_prod_right') ?_
        refine ae_of_all _ fun q => ?_
        have hbox_q := cauchy_kernel_box_L1 (E₀ - δ₀) (E₀ + δ₀) δ₀ (by linarith) hδ₀ q.1
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hrew : (fun p : ℝ × ℝ => ‖ρ q / ((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))‖) =
            fun p => ‖ρ q‖ * ‖((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹‖ := by
          ext p; rw [div_eq_mul_inv, norm_mul]
        rw [hrew, integral_const_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hbox_q.2 (norm_nonneg _)
    exact hjoint_int.integral_prod_left
  exact (hh_int.add hc_int).congr_fun (fun p hp => (hf_eq p hp).symm) hRup_meas

/-! #### Part 2: Exact On-Shell Subthreshold Boost Kinematics (`boostKSub`) -/

theorem sec6_boostKSub_at_zero (m z : ℝ) (e : Vec2) (hz0 : 0 < z) :
    boostKSub m z (0, 0) e = boostKSubthreshold m z e := by
  unfold boostKSub boostKSubthreshold subthresholdKappa normSq2 dot2
  simp [Real.sqrt_sq hz0.le]

theorem sec6_boostKSub_onshell (m z : ℝ) (P e : Vec2)
    (hm : 0 < m) (hz0 : 0 < z) (hz2m : z < 2 * m) (hP : norm2 P < z) (he : onUnitCircle e) :
    let w := Real.sqrt (z ^ 2 - normSq2 P)
    let κ := Real.sqrt (m ^ 2 - w ^ 2 / 4)
    let d := dot2 P e
    let k := boostKSub m z P e
    comegaPlus m P k = ((z / 2 : ℝ) : ℂ) + Complex.I * ((κ * d / w : ℝ) : ℂ) ∧
    comegaMinus m P k = ((z / 2 : ℝ) : ℂ) - Complex.I * ((κ * d / w : ℝ) : ℂ) ∧
    comegaPlus m P k + comegaMinus m P k = (z : ℂ) ∧
    (comegaPlus m P k - comegaMinus m P k) / 2 = Complex.I * ((κ * d / w : ℝ) : ℂ) := by
  dsimp only
  have hP_sq_lt : normSq2 P < z ^ 2 := by
    have hnn : 0 ≤ normSq2 P := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hsq := pow_lt_pow_left₀ hP (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    dsimp only [norm2] at hsq
    rwa [Real.sq_sqrt hnn] at hsq
  set w : ℝ := Real.sqrt (z ^ 2 - normSq2 P)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hw_sq : w ^ 2 = z ^ 2 - normSq2 P := Real.sq_sqrt (by linarith)
  have hwz_pos : 0 < z + w := by linarith
  have hP_sq : P.1 * P.1 + P.2 * P.2 = z ^ 2 - w ^ 2 := by
    have : normSq2 P = P.1 * P.1 + P.2 * P.2 := rfl; linarith
  have hκ_rad : 0 < m ^ 2 - w ^ 2 / 4 := by
    have hw_le : w ^ 2 ≤ z ^ 2 := by
      have : 0 ≤ normSq2 P := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      linarith
    nlinarith
  set κ : ℝ := Real.sqrt (m ^ 2 - w ^ 2 / 4)
  have hκ_sq : κ ^ 2 = m ^ 2 - w ^ 2 / 4 := Real.sq_sqrt hκ_rad.le
  set d : ℝ := dot2 P e
  set c : ℝ := d / (w * (z + w))
  have he_sq : e.1 * e.1 + e.2 * e.2 = 1 := he
  have hd_def : P.1 * e.1 + P.2 * e.2 = d := rfl
  set u1 : ℝ := e.1 + c * P.1
  set u2 : ℝ := e.2 + c * P.2
  have hPu : P.1 * u1 + P.2 * u2 = (z / w) * d := by
    dsimp only [u1, u2, c]
    have h1 : P.1 * (e.1 + d / (w * (z + w)) * P.1) + P.2 * (e.2 + d / (w * (z + w)) * P.2) =
        (P.1 * e.1 + P.2 * e.2) + d / (w * (z + w)) * (P.1 * P.1 + P.2 * P.2) := by ring
    rw [h1, hd_def, hP_sq]; field_simp [hw_pos.ne', hwz_pos.ne']; ring
  have hu_sq : u1 * u1 + u2 * u2 = 1 + d ^ 2 / w ^ 2 := by
    dsimp only [u1, u2, c]
    have h1 : (e.1 + d / (w * (z + w)) * P.1) * (e.1 + d / (w * (z + w)) * P.1) +
        (e.2 + d / (w * (z + w)) * P.2) * (e.2 + d / (w * (z + w)) * P.2) =
        (e.1 * e.1 + e.2 * e.2) + 2 * (d / (w * (z + w))) * (P.1 * e.1 + P.2 * e.2) +
          (d / (w * (z + w))) ^ 2 * (P.1 * P.1 + P.2 * P.2) := by ring
    rw [h1, he_sq, hd_def, hP_sq]; field_simp [hw_pos.ne', hwz_pos.ne']; ring
  have hcpow_sq : ∀ (ζ : ℂ), 0 < ζ.re → (ζ ^ 2) ^ ((1 / 2 : ℝ) : ℂ) = ζ := by
    intro ζ hζ
    have harg_abs : |Complex.arg ζ| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hζ)
    have harg := abs_lt.mp harg_abs
    rw [← Complex.cpow_natCast ζ 2, ← Complex.cpow_mul]
    · norm_num
    · simp only [Complex.log_im, Nat.cast_ofNat, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        mul_zero]
      linarith [harg.1]
    · simp only [Complex.log_im, Nat.cast_ofNat, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        mul_zero]
      linarith [harg.2]
  have hplus_sq : (((m ^ 2 : ℝ) : ℂ) + cdot2
      ((((P.1 / 2 : ℝ) : ℂ) + (boostKSub m z P e).1),
       (((P.2 / 2 : ℝ) : ℂ) + (boostKSub m z P e).2))
      ((((P.1 / 2 : ℝ) : ℂ) + (boostKSub m z P e).1),
       (((P.2 / 2 : ℝ) : ℂ) + (boostKSub m z P e).2))) =
      (((z / 2 : ℝ) : ℂ) + Complex.I * ((κ * d / w : ℝ) : ℂ)) ^ 2 := by
    unfold cdot2 boostKSub
    change (((m ^ 2 : ℝ) : ℂ) +
      ((((P.1 / 2 : ℝ) : ℂ) + Complex.I * (κ : ℂ) * (u1 : ℂ)) *
       (((P.1 / 2 : ℝ) : ℂ) + Complex.I * (κ : ℂ) * (u1 : ℂ)) +
       (((P.2 / 2 : ℝ) : ℂ) + Complex.I * (κ : ℂ) * (u2 : ℂ)) *
       (((P.2 / 2 : ℝ) : ℂ) + Complex.I * (κ : ℂ) * (u2 : ℂ)))) =
      (((z / 2 : ℝ) : ℂ) + Complex.I * ((κ * d / w : ℝ) : ℂ)) ^ 2
    apply Complex.ext
    · simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add, sq]
      have h1 : m * m + (P.1 / 2 * (P.1 / 2) - κ * u1 * (κ * u1) +
          (P.2 / 2 * (P.2 / 2) - κ * u2 * (κ * u2))) =
          m ^ 2 + (P.1 * P.1 + P.2 * P.2) / 4 - κ ^ 2 * (u1 * u1 + u2 * u2) := by ring
      rw [h1, hP_sq, hu_sq]
      field_simp [hw_pos.ne']
      nlinarith [hκ_sq]
    · simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add, sq]
      have h1 : P.1 / 2 * (κ * u1) + κ * u1 * (P.1 / 2) + (P.2 / 2 * (κ * u2) + κ * u2 * (P.2 / 2)) =
          κ * (P.1 * u1 + P.2 * u2) := by ring
      rw [h1, hPu]
      field_simp [hw_pos.ne']
      ring
  have hminus_sq : (((m ^ 2 : ℝ) : ℂ) + cdot2
      ((((P.1 / 2 : ℝ) : ℂ) - (boostKSub m z P e).1),
       (((P.2 / 2 : ℝ) : ℂ) - (boostKSub m z P e).2))
      ((((P.1 / 2 : ℝ) : ℂ) - (boostKSub m z P e).1),
       (((P.2 / 2 : ℝ) : ℂ) - (boostKSub m z P e).2))) =
      (((z / 2 : ℝ) : ℂ) - Complex.I * ((κ * d / w : ℝ) : ℂ)) ^ 2 := by
    unfold cdot2 boostKSub
    change (((m ^ 2 : ℝ) : ℂ) +
      ((((P.1 / 2 : ℝ) : ℂ) - Complex.I * (κ : ℂ) * (u1 : ℂ)) *
       (((P.1 / 2 : ℝ) : ℂ) - Complex.I * (κ : ℂ) * (u1 : ℂ)) +
       (((P.2 / 2 : ℝ) : ℂ) - Complex.I * (κ : ℂ) * (u2 : ℂ)) *
       (((P.2 / 2 : ℝ) : ℂ) - Complex.I * (κ : ℂ) * (u2 : ℂ)))) =
      (((z / 2 : ℝ) : ℂ) - Complex.I * ((κ * d / w : ℝ) : ℂ)) ^ 2
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul,
        sub_zero, zero_sub, zero_add, sq]
      have h1 : m * m + (P.1 / 2 * (P.1 / 2) - -(κ * u1) * -(κ * u1) +
          (P.2 / 2 * (P.2 / 2) - -(κ * u2) * -(κ * u2))) =
          m ^ 2 + (P.1 * P.1 + P.2 * P.2) / 4 - κ ^ 2 * (u1 * u1 + u2 * u2) := by ring
      rw [h1, hP_sq, hu_sq]
      field_simp [hw_pos.ne']
      nlinarith [hκ_sq]
    · simp only [Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul,
        sub_zero, zero_sub, zero_add, sq]
      have h1 : P.1 / 2 * -(κ * u1) + -(κ * u1) * (P.1 / 2) + (P.2 / 2 * -(κ * u2) + -(κ * u2) * (P.2 / 2)) =
          -(κ * (P.1 * u1 + P.2 * u2)) := by ring
      rw [h1, hPu]
      field_simp [hw_pos.ne']
      ring
  have hwp : comegaPlus m P (boostKSub m z P e) =
      ((z / 2 : ℝ) : ℂ) + Complex.I * ((κ * d / w : ℝ) : ℂ) := by
    unfold comegaPlus; dsimp only; rw [hplus_sq]
    exact hcpow_sq _ (by simp; linarith)
  have hwm : comegaMinus m P (boostKSub m z P e) =
      ((z / 2 : ℝ) : ℂ) - Complex.I * ((κ * d / w : ℝ) : ℂ) := by
    unfold comegaMinus; dsimp only; rw [hminus_sq]
    exact hcpow_sq _ (by simp; linarith)
  refine ⟨hwp, hwm, ?_, ?_⟩
  · rw [hwp, hwm]; push_cast; ring
  · rw [hwp, hwm]; ring

/-! #### Part 3: Intrinsic 4-Fold Cauchy-Circle Polydisk Substitution (Section 6.1) -/

theorem sec6_cauchySub4_congr_ae {Q : Type*} [MeasurableSpace Q] (μ : Measure Q) (R : ℝ) (hR : 0 ≤ R)
    (ρ₁ ρ₂ : Q → CVec2 → CVec2 → ℂ) (φ : Q → ℂ) (k k' : Q → CVec2)
    (hae : ∀ ζ₁ ζ₂ ζ₃ ζ₄ : ℂ,
      ‖ζ₁‖ = R → ‖ζ₂‖ = R → ‖ζ₃‖ = R → ‖ζ₄‖ = R →
      (fun q => ρ₁ q (ζ₁, ζ₂) (ζ₃, ζ₄)) =ᵐ[μ] (fun q => ρ₂ q (ζ₁, ζ₂) (ζ₃, ζ₄))) :
    cauchySub4 μ R ρ₁ φ k k' = cauchySub4 μ R ρ₂ φ k k' := by
  unfold cauchySub4
  congr 1
  refine circleIntegral.integral_congr hR fun ζ₁ hζ₁ => ?_
  refine circleIntegral.integral_congr hR fun ζ₂ hζ₂ => ?_
  refine circleIntegral.integral_congr hR fun ζ₃ hζ₃ => ?_
  refine circleIntegral.integral_congr hR fun ζ₄ hζ₄ => ?_
  have h1 : ‖ζ₁‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ₁
  have h2 : ‖ζ₂‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ₂
  have h3 : ‖ζ₃‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ₃
  have h4 : ‖ζ₄‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ₄
  refine integral_congr_ae ?_
  filter_upwards [hae ζ₁ ζ₂ ζ₃ ζ₄ h1 h2 h3 h4] with q hq
  rw [hq]

/-- Helper: parametric complex differentiation under a 1D `circleIntegral` on `C(0, R)` under a
uniform derivative bound on `ball w₀ ε`. -/
private lemma hasDerivAt_circleIntegral_of_dominated
    {R ε B : ℝ} (hR : 0 < R) (hε : 0 < ε) (_hB : 0 ≤ B)
    (w₀ : ℂ) (F F' : ℂ → ℂ → ℂ)
    (hF_meas : ∀ w ∈ ball w₀ ε, AEStronglyMeasurable (fun θ : ℝ =>
      deriv (circleMap 0 R) θ • F w (circleMap 0 R θ)) (volume.restrict (Ioc 0 (2 * Real.pi))))
    (hF_int0 : IntervalIntegrable (fun θ : ℝ => deriv (circleMap 0 R) θ • F w₀ (circleMap 0 R θ))
      volume 0 (2 * Real.pi))
    (hF'_meas : AEStronglyMeasurable (fun θ : ℝ =>
      deriv (circleMap 0 R) θ • F' w₀ (circleMap 0 R θ)) (volume.restrict (Ioc 0 (2 * Real.pi))))
    (hF'_bd : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), ∀ w ∈ ball w₀ ε,
      ‖F' w (circleMap 0 R θ)‖ ≤ B)
    (hF_der : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), ∀ w ∈ ball w₀ ε,
      HasDerivAt (fun z => F z (circleMap 0 R θ)) (F' w (circleMap 0 R θ)) w) :
    HasDerivAt (fun w => ∮ ζ in C(0, R), F w ζ) (∮ ζ in C(0, R), F' w₀ ζ) w₀ := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hrew : ∀ g : ℂ → ℂ, (∮ ζ in C(0, R), g ζ) =
      ∫ θ in Ioc 0 (2 * Real.pi), deriv (circleMap 0 R) θ • g (circleMap 0 R θ) := fun g => by
    unfold circleIntegral
    exact intervalIntegral.integral_of_le h2pi
  simp_rw [hrew]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball w₀ ε)
    (F := fun w θ => deriv (circleMap 0 R) θ • F w (circleMap 0 R θ))
    (F' := fun w θ => deriv (circleMap 0 R) θ • F' w (circleMap 0 R θ))
    (bound := fun _ => R * B)
    (Metric.ball_mem_nhds w₀ hε) ?_ ?_ hF'_meas ?_ ?_ ?_).2
  · filter_upwards [Metric.ball_mem_nhds w₀ hε] with w hw
    exact hF_meas w hw
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi).mp hF_int0
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ w hw
    rw [norm_smul, deriv_circleMap, norm_mul, Complex.norm_I, mul_one,
      norm_circleMap_zero, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (hF'_bd θ hθ w hw) hR.le
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ w hw
    exact (hF_der θ hθ w hw).const_smul (deriv (circleMap 0 R) θ)

/-- Intrinsic 4-fold Cauchy-circle substitution holomorphy (Section 6.1):
If `ρ : Q → CVec2 → CVec2 → ℂ` has uniform `L¹(μ)` norm `≤ M` on the torus `‖ζ_j‖ = R`,
`φ : Q → ℂ` is bounded measurable, and `w ↦ (k w q, k' w q)` is holomorphic on open `U ⊆ ℂ`
with all 4 coordinates bounded by `R / 2` and uniform local derivative bound `C_d` on `U`,
then `w ↦ cauchySub4 μ R ρ φ (k w) (k' w)` is `DifferentiableOn ℂ _ U`. -/
theorem sec6_cauchySub4_differentiableOn {Q : Type*} [MeasurableSpace Q]
    (μ : Measure Q) (R M M_φ : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (hMφ : 0 ≤ M_φ)
    (ρ : Q → CVec2 → CVec2 → ℂ) (φ : Q → ℂ)
    (hφ_meas : Measurable φ) (hφ_bd : ∀ q, ‖φ q‖ ≤ M_φ)
    (hρ_joint : ∀ (ζ₁ ζ₂ ζ₃ ζ₄ : ℂ), ‖ζ₁‖ = R → ‖ζ₂‖ = R → ‖ζ₃‖ = R → ‖ζ₄‖ = R →
      Integrable (fun q => ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)) μ ∧
      ∫ q, ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ ∂μ ≤ M)
    (U : Set ℂ) (_hU : IsOpen U)
    (k k' : ℂ → Q → CVec2) (k_d k'_d : ℂ → Q → CVec2)
    (hk_meas : ∀ w ∈ U, Measurable (fun q => k w q) ∧ Measurable (fun q => k' w q) ∧
      Measurable (fun q => k_d w q) ∧ Measurable (fun q => k'_d w q))
    (hk_bd : ∀ w ∈ U, ∀ q,
      ‖(k w q).1‖ ≤ R / 2 ∧ ‖(k w q).2‖ ≤ R / 2 ∧ ‖(k' w q).1‖ ≤ R / 2 ∧ ‖(k' w q).2‖ ≤ R / 2)
    (hk_der : ∀ w ∈ U, ∀ q,
      HasDerivAt (fun z => (k z q).1) (k_d w q).1 w ∧
      HasDerivAt (fun z => (k z q).2) (k_d w q).2 w ∧
      HasDerivAt (fun z => (k' z q).1) (k'_d w q).1 w ∧
      HasDerivAt (fun z => (k' z q).2) (k'_d w q).2 w)
    (hk_der_loc : ∀ w₀ ∈ U, ∃ ε C_d : ℝ, 0 < ε ∧ 0 ≤ C_d ∧ ball w₀ ε ⊆ U ∧
      ∀ w ∈ ball w₀ ε, ∀ q,
        ‖(k_d w q).1‖ ≤ C_d ∧ ‖(k_d w q).2‖ ≤ C_d ∧ ‖(k'_d w q).1‖ ≤ C_d ∧ ‖(k'_d w q).2‖ ≤ C_d)
    (hρ_circle_meas : ∀ w ∈ U,
      ∀ (ζ₁ ζ₂ ζ₃ : ℂ), ‖ζ₁‖ = R → ‖ζ₂‖ = R → ‖ζ₃‖ = R →
        Measurable (fun θ₄ : ℝ =>
          ∫ q : Q, φ q * ρ q (ζ₁, ζ₂) (ζ₃, circleMap 0 R θ₄) /
            ((ζ₁ - (k w q).1) * (ζ₂ - (k w q).2) * (ζ₃ - (k' w q).1) * (circleMap 0 R θ₄ - (k' w q).2)) ∂μ))
    (hρ_circle_meas3 : ∀ w ∈ U,
      ∀ (ζ₁ ζ₂ : ℂ), ‖ζ₁‖ = R → ‖ζ₂‖ = R →
        Measurable (fun θ₃ : ℝ => ∮ ζ₄ in C(0, R),
          ∫ q : Q, φ q * ρ q (ζ₁, ζ₂) (circleMap 0 R θ₃, ζ₄) /
            ((ζ₁ - (k w q).1) * (ζ₂ - (k w q).2) * (circleMap 0 R θ₃ - (k' w q).1) * (ζ₄ - (k' w q).2)) ∂μ))
    (hρ_circle_meas2 : ∀ w ∈ U,
      ∀ (ζ₁ : ℂ), ‖ζ₁‖ = R →
        Measurable (fun θ₂ : ℝ => ∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R),
          ∫ q : Q, φ q * ρ q (ζ₁, circleMap 0 R θ₂) (ζ₃, ζ₄) /
            ((ζ₁ - (k w q).1) * (circleMap 0 R θ₂ - (k w q).2) * (ζ₃ - (k' w q).1) * (ζ₄ - (k' w q).2)) ∂μ))
    (hρ_circle_meas1 : ∀ w ∈ U,
      Measurable (fun θ₁ : ℝ => ∮ ζ₂ in C(0, R), ∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R),
        ∫ q : Q, φ q * ρ q (circleMap 0 R θ₁, ζ₂) (ζ₃, ζ₄) /
          ((circleMap 0 R θ₁ - (k w q).1) * (ζ₂ - (k w q).2) * (ζ₃ - (k' w q).1) * (ζ₄ - (k' w q).2)) ∂μ)) :
    DifferentiableOn ℂ (fun w => cauchySub4 μ R ρ φ (k w) (k' w)) U := by
  -- Note: even cleaner if we pack `(ζ₁, ζ₂, ζ₃, ζ₄)` as a single product measure over `Ioc 0 (2π)⁴`!
  -- Keeping the 4-layer proof modular: first prove `HasDerivAt` for the inner `∫ q` at every torus point,
  -- then lift through `hasDerivAt_circleIntegral_of_dominated` 4 times.
  intro w₀ hw₀
  obtain ⟨ε, C_d, hε_pos, hCd_nn, hball_sub, hkd_bd⟩ := hk_der_loc w₀ hw₀
  let inner : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ := fun w ζ₁ ζ₂ ζ₃ ζ₄ =>
    ∫ q : Q, φ q * ρ q (ζ₁, ζ₂) (ζ₃, ζ₄) /
      ((ζ₁ - (k w q).1) * (ζ₂ - (k w q).2) * (ζ₃ - (k' w q).1) * (ζ₄ - (k' w q).2)) ∂μ
  let inner' : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ := fun w ζ₁ ζ₂ ζ₃ ζ₄ =>
    ∫ q : Q, φ q * ρ q (ζ₁, ζ₂) (ζ₃, ζ₄) *
      (((k_d w q).1 / (ζ₁ - (k w q).1) + (k_d w q).2 / (ζ₂ - (k w q).2) +
        (k'_d w q).1 / (ζ₃ - (k' w q).1) + (k'_d w q).2 / (ζ₄ - (k' w q).2)) /
       ((ζ₁ - (k w q).1) * (ζ₂ - (k w q).2) * (ζ₃ - (k' w q).1) * (ζ₄ - (k' w q).2))) ∂μ
  have hsub_ge : ∀ (ζ v : ℂ), ‖ζ‖ = R → ‖v‖ ≤ R / 2 → R / 2 ≤ ‖ζ - v‖ := by
    intro ζ v hζ hv
    have htri : ‖ζ‖ ≤ ‖ζ - v‖ + ‖v‖ := by
      calc ‖ζ‖ = ‖(ζ - v) + v‖ := by ring_nf
        _ ≤ ‖ζ - v‖ + ‖v‖ := norm_add_le _ _
    linarith
  -- Step A: `HasDerivAt` of `inner · ζ₁ ζ₂ ζ₃ ζ₄` on `ball w₀ ε` + uniform bounds!
  have hinner_props : ∀ ζ₁ ζ₂ ζ₃ ζ₄ : ℂ,
      ‖ζ₁‖ = R → ‖ζ₂‖ = R → ‖ζ₃‖ = R → ‖ζ₄‖ = R →
      (∀ w ∈ ball w₀ ε,
        ‖inner w ζ₁ ζ₂ ζ₃ ζ₄‖ ≤ M_φ * M / (R / 2) ^ 4 ∧
        ‖inner' w ζ₁ ζ₂ ζ₃ ζ₄‖ ≤ M_φ * M * (4 * C_d / (R / 2) ^ 5) ∧
        HasDerivAt (fun z => inner z ζ₁ ζ₂ ζ₃ ζ₄) (inner' w ζ₁ ζ₂ ζ₃ ζ₄) w) := by
    intro ζ₁ ζ₂ ζ₃ ζ₄ h1 h2 h3 h4 w hw
    have hwU : w ∈ U := hball_sub hw
    obtain ⟨hρ_int, hρ_L1⟩ := hρ_joint ζ₁ ζ₂ ζ₃ ζ₄ h1 h2 h3 h4
    have hR2_pos : 0 < R / 2 := by positivity
    have hden_ge : ∀ z ∈ ball w₀ ε, ∀ q : Q,
        (R / 2) ^ 4 ≤ ‖(ζ₁ - (k z q).1) * (ζ₂ - (k z q).2) * (ζ₃ - (k' z q).1) * (ζ₄ - (k' z q).2)‖ := by
      intro z hz q
      have hkb := hk_bd z (hball_sub hz) q
      rw [norm_mul, norm_mul, norm_mul]
      have g1 := hsub_ge ζ₁ (k z q).1 h1 hkb.1
      have g2 := hsub_ge ζ₂ (k z q).2 h2 hkb.2.1
      have g3 := hsub_ge ζ₃ (k' z q).1 h3 hkb.2.2.1
      have g4 := hsub_ge ζ₄ (k' z q).2 h4 hkb.2.2.2
      have h12 := mul_le_mul g1 g2 hR2_pos.le (le_trans hR2_pos.le g1)
      have h123 := mul_le_mul h12 g3 hR2_pos.le (mul_nonneg (le_trans hR2_pos.le g1) (le_trans hR2_pos.le g2))
      have h1234 := mul_le_mul h123 g4 hR2_pos.le (mul_nonneg (mul_nonneg (le_trans hR2_pos.le g1) (le_trans hR2_pos.le g2)) (le_trans hR2_pos.le g3))
      linarith [show (R / 2) * (R / 2) * (R / 2) * (R / 2) = (R / 2) ^ 4 by ring]
    have hinner_bd : ‖inner w ζ₁ ζ₂ ζ₃ ζ₄‖ ≤ M_φ * M / (R / 2) ^ 4 := by
      dsimp only [inner]
      calc ‖∫ q, φ q * ρ q (ζ₁, ζ₂) (ζ₃, ζ₄) /
              ((ζ₁ - (k w q).1) * (ζ₂ - (k w q).2) * (ζ₃ - (k' w q).1) * (ζ₄ - (k' w q).2)) ∂μ‖
          ≤ ∫ q, ‖φ q * ρ q (ζ₁, ζ₂) (ζ₃, ζ₄) /
              ((ζ₁ - (k w q).1) * (ζ₂ - (k w q).2) * (ζ₃ - (k' w q).1) * (ζ₄ - (k' w q).2))‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ q, (M_φ / (R / 2) ^ 4) * ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ ∂μ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (hρ_int.norm.const_mul _) (ae_of_all _ fun q => ?_)
            dsimp only
            rw [norm_div, norm_mul]
            have hnum : ‖φ q‖ * ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ ≤ M_φ * ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ :=
              mul_le_mul_of_nonneg_right (hφ_bd q) (norm_nonneg _)
            calc ‖φ q‖ * ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ /
                    ‖(ζ₁ - (k w q).1) * (ζ₂ - (k w q).2) * (ζ₃ - (k' w q).1) * (ζ₄ - (k' w q).2)‖
                ≤ M_φ * ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ / (R / 2) ^ 4 :=
                  div_le_div₀ (by positivity) hnum (by positivity) (hden_ge w hw q)
              _ = (M_φ / (R / 2) ^ 4) * ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ := by ring
        _ = (M_φ / (R / 2) ^ 4) * ∫ q, ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ ∂μ := integral_const_mul _ _
        _ ≤ (M_φ / (R / 2) ^ 4) * M := mul_le_mul_of_nonneg_left hρ_L1 (by positivity)
        _ = M_φ * M / (R / 2) ^ 4 := by ring
    have hpt_der_bd : ∀ z ∈ ball w₀ ε, ∀ q : Q,
        ‖φ q * ρ q (ζ₁, ζ₂) (ζ₃, ζ₄) *
          (((k_d z q).1 / (ζ₁ - (k z q).1) + (k_d z q).2 / (ζ₂ - (k z q).2) +
            (k'_d z q).1 / (ζ₃ - (k' z q).1) + (k'_d z q).2 / (ζ₄ - (k' z q).2)) /
           ((ζ₁ - (k z q).1) * (ζ₂ - (k z q).2) * (ζ₃ - (k' z q).1) * (ζ₄ - (k' z q).2)))‖ ≤
        (M_φ * (4 * C_d / (R / 2) ^ 5)) * ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ := by
      intro z hz q
      have hkb := hk_bd z (hball_sub hz) q
      have hdb := hkd_bd z hz q
      have hsum_bd : ‖(k_d z q).1 / (ζ₁ - (k z q).1) + (k_d z q).2 / (ζ₂ - (k z q).2) +
          (k'_d z q).1 / (ζ₃ - (k' z q).1) + (k'_d z q).2 / (ζ₄ - (k' z q).2)‖ ≤ 4 * C_d / (R / 2) := by
        have b1 : ‖(k_d z q).1 / (ζ₁ - (k z q).1)‖ ≤ C_d / (R / 2) := by
          rw [norm_div]; exact div_le_div₀ hCd_nn hdb.1 hR2_pos (hsub_ge ζ₁ _ h1 hkb.1)
        have b2 : ‖(k_d z q).2 / (ζ₂ - (k z q).2)‖ ≤ C_d / (R / 2) := by
          rw [norm_div]; exact div_le_div₀ hCd_nn hdb.2.1 hR2_pos (hsub_ge ζ₂ _ h2 hkb.2.1)
        have b3 : ‖(k'_d z q).1 / (ζ₃ - (k' z q).1)‖ ≤ C_d / (R / 2) := by
          rw [norm_div]; exact div_le_div₀ hCd_nn hdb.2.2.1 hR2_pos (hsub_ge ζ₃ _ h3 hkb.2.2.1)
        have b4 : ‖(k'_d z q).2 / (ζ₄ - (k' z q).2)‖ ≤ C_d / (R / 2) := by
          rw [norm_div]; exact div_le_div₀ hCd_nn hdb.2.2.2 hR2_pos (hsub_ge ζ₄ _ h4 hkb.2.2.2)
        have htri : ‖(k_d z q).1 / (ζ₁ - (k z q).1) + (k_d z q).2 / (ζ₂ - (k z q).2) +
            (k'_d z q).1 / (ζ₃ - (k' z q).1) + (k'_d z q).2 / (ζ₄ - (k' z q).2)‖ ≤
            ‖(k_d z q).1 / (ζ₁ - (k z q).1)‖ + ‖(k_d z q).2 / (ζ₂ - (k z q).2)‖ +
            ‖(k'_d z q).1 / (ζ₃ - (k' z q).1)‖ + ‖(k'_d z q).2 / (ζ₄ - (k' z q).2)‖ := by
          calc _ ≤ ‖(k_d z q).1 / (ζ₁ - (k z q).1) + (k_d z q).2 / (ζ₂ - (k z q).2) +
                (k'_d z q).1 / (ζ₃ - (k' z q).1)‖ + ‖(k'_d z q).2 / (ζ₄ - (k' z q).2)‖ := norm_add_le _ _
            _ ≤ (‖(k_d z q).1 / (ζ₁ - (k z q).1) + (k_d z q).2 / (ζ₂ - (k z q).2)‖ +
                ‖(k'_d z q).1 / (ζ₃ - (k' z q).1)‖) + _ := add_le_add (norm_add_le _ _) le_rfl
            _ ≤ _ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
        have h4 : C_d / (R / 2) + C_d / (R / 2) + C_d / (R / 2) + C_d / (R / 2) = 4 * C_d / (R / 2) := by ring
        linarith
      rw [norm_mul, norm_mul, norm_div]
      have hfrac : ‖(k_d z q).1 / (ζ₁ - (k z q).1) + (k_d z q).2 / (ζ₂ - (k z q).2) +
            (k'_d z q).1 / (ζ₃ - (k' z q).1) + (k'_d z q).2 / (ζ₄ - (k' z q).2)‖ /
            ‖(ζ₁ - (k z q).1) * (ζ₂ - (k z q).2) * (ζ₃ - (k' z q).1) * (ζ₄ - (k' z q).2)‖ ≤
          4 * C_d / (R / 2) ^ 5 := by
        calc _ ≤ (4 * C_d / (R / 2)) / (R / 2) ^ 4 :=
              div_le_div₀ (by positivity) hsum_bd (by positivity) (hden_ge z hz q)
          _ = 4 * C_d / (R / 2) ^ 5 := by ring
      have hprod : ‖φ q‖ * ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ * (4 * C_d / (R / 2) ^ 5) ≤
          (M_φ * (4 * C_d / (R / 2) ^ 5)) * ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ := by
        have := mul_le_mul_of_nonneg_right (hφ_bd q) (mul_nonneg (norm_nonneg (ρ q (ζ₁, ζ₂) (ζ₃, ζ₄))) (by positivity : 0 ≤ 4 * C_d / (R / 2) ^ 5))
        linarith
      calc ‖φ q‖ * ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ *
              (‖(k_d z q).1 / (ζ₁ - (k z q).1) + (k_d z q).2 / (ζ₂ - (k z q).2) +
                (k'_d z q).1 / (ζ₃ - (k' z q).1) + (k'_d z q).2 / (ζ₄ - (k' z q).2)‖ /
               ‖(ζ₁ - (k z q).1) * (ζ₂ - (k z q).2) * (ζ₃ - (k' z q).1) * (ζ₄ - (k' z q).2)‖)
          ≤ ‖φ q‖ * ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ * (4 * C_d / (R / 2) ^ 5) :=
            mul_le_mul_of_nonneg_left hfrac (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ (M_φ * (4 * C_d / (R / 2) ^ 5)) * ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ := hprod
    have hinner'_bd : ‖inner' w ζ₁ ζ₂ ζ₃ ζ₄‖ ≤ M_φ * M * (4 * C_d / (R / 2) ^ 5) := by
      dsimp only [inner']
      calc ‖∫ q, _ ∂μ‖ ≤ ∫ q, ‖_‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ q, (M_φ * (4 * C_d / (R / 2) ^ 5)) * ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hρ_int.norm.const_mul _)
              (ae_of_all _ fun q => hpt_der_bd w hw q)
        _ = (M_φ * (4 * C_d / (R / 2) ^ 5)) * ∫ q, ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ ∂μ := integral_const_mul _ _
        _ ≤ (M_φ * (4 * C_d / (R / 2) ^ 5)) * M := mul_le_mul_of_nonneg_left hρ_L1 (by positivity)
        _ = M_φ * M * (4 * C_d / (R / 2) ^ 5) := by ring
    refine ⟨hinner_bd, hinner'_bd, ?_⟩
    -- Differentiate `inner` at `w` using `ball w₀ ε ∈ nhds w`!
    have hnhds : ball w₀ ε ∈ nhds w := isOpen_ball.mem_nhds hw
    dsimp only [inner, inner']
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball w₀ ε)
      (F := fun z q => φ q * ρ q (ζ₁, ζ₂) (ζ₃, ζ₄) /
        ((ζ₁ - (k z q).1) * (ζ₂ - (k z q).2) * (ζ₃ - (k' z q).1) * (ζ₄ - (k' z q).2)))
      (F' := fun z q => φ q * ρ q (ζ₁, ζ₂) (ζ₃, ζ₄) *
        (((k_d z q).1 / (ζ₁ - (k z q).1) + (k_d z q).2 / (ζ₂ - (k z q).2) +
          (k'_d z q).1 / (ζ₃ - (k' z q).1) + (k'_d z q).2 / (ζ₄ - (k' z q).2)) /
         ((ζ₁ - (k z q).1) * (ζ₂ - (k z q).2) * (ζ₃ - (k' z q).1) * (ζ₄ - (k' z q).2))))
      (bound := fun q => (M_φ * (4 * C_d / (R / 2) ^ 5)) * ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖)
      hnhds ?_ ?_ ?_ ?_ (hρ_int.norm.const_mul _) ?_).2
    · filter_upwards [hnhds] with z hz
      obtain ⟨hm1, hm2, _, _⟩ := hk_meas z (hball_sub hz)
      have hden_m : Measurable (fun q =>
          ((ζ₁ - (k z q).1) * (ζ₂ - (k z q).2) * (ζ₃ - (k' z q).1) * (ζ₄ - (k' z q).2))⁻¹) :=
        ((((measurable_const.sub (measurable_fst.comp hm1)).mul
          (measurable_const.sub (measurable_snd.comp hm1))).mul
          (measurable_const.sub (measurable_fst.comp hm2))).mul
          (measurable_const.sub (measurable_snd.comp hm2))).inv
      have hrew : (fun q => φ q * ρ q (ζ₁, ζ₂) (ζ₃, ζ₄) /
          ((ζ₁ - (k z q).1) * (ζ₂ - (k z q).2) * (ζ₃ - (k' z q).1) * (ζ₄ - (k' z q).2))) =
          fun q => (φ q * ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)) *
            ((ζ₁ - (k z q).1) * (ζ₂ - (k z q).2) * (ζ₃ - (k' z q).1) * (ζ₄ - (k' z q).2))⁻¹ := by
        ext q; exact div_eq_mul_inv _ _
      rw [hrew]
      exact (hφ_meas.aestronglyMeasurable.mul hρ_int.aestronglyMeasurable).mul hden_m.aestronglyMeasurable
    · obtain ⟨hm1, hm2, _, _⟩ := hk_meas w hwU
      have hden_m : Measurable (fun q =>
          ((ζ₁ - (k w q).1) * (ζ₂ - (k w q).2) * (ζ₃ - (k' w q).1) * (ζ₄ - (k' w q).2))⁻¹) :=
        ((((measurable_const.sub (measurable_fst.comp hm1)).mul
          (measurable_const.sub (measurable_snd.comp hm1))).mul
          (measurable_const.sub (measurable_fst.comp hm2))).mul
          (measurable_const.sub (measurable_snd.comp hm2))).inv
      refine (hρ_int.norm.const_mul (M_φ / (R / 2) ^ 4)).mono' ?_ (ae_of_all _ fun q => ?_)
      · have hrew : (fun q => φ q * ρ q (ζ₁, ζ₂) (ζ₃, ζ₄) /
            ((ζ₁ - (k w q).1) * (ζ₂ - (k w q).2) * (ζ₃ - (k' w q).1) * (ζ₄ - (k' w q).2))) =
            fun q => (φ q * ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)) *
              ((ζ₁ - (k w q).1) * (ζ₂ - (k w q).2) * (ζ₃ - (k' w q).1) * (ζ₄ - (k' w q).2))⁻¹ := by
          ext q; exact div_eq_mul_inv _ _
        rw [hrew]
        exact (hφ_meas.aestronglyMeasurable.mul hρ_int.aestronglyMeasurable).mul hden_m.aestronglyMeasurable
      · rw [norm_div, norm_mul]
        calc ‖φ q‖ * ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ /
                ‖(ζ₁ - (k w q).1) * (ζ₂ - (k w q).2) * (ζ₃ - (k' w q).1) * (ζ₄ - (k' w q).2)‖
            ≤ M_φ * ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ / (R / 2) ^ 4 :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hφ_bd q) (norm_nonneg _))
                (by positivity) (hden_ge w hw q)
          _ = (M_φ / (R / 2) ^ 4) * ‖ρ q (ζ₁, ζ₂) (ζ₃, ζ₄)‖ := by ring
    · obtain ⟨hm1, hm2, hmd1, hmd2⟩ := hk_meas w hwU
      have hm_fac : Measurable (fun q =>
          (((k_d w q).1 / (ζ₁ - (k w q).1) + (k_d w q).2 / (ζ₂ - (k w q).2) +
            (k'_d w q).1 / (ζ₃ - (k' w q).1) + (k'_d w q).2 / (ζ₄ - (k' w q).2)) /
           ((ζ₁ - (k w q).1) * (ζ₂ - (k w q).2) * (ζ₃ - (k' w q).1) * (ζ₄ - (k' w q).2)))) :=
        (((((measurable_fst.comp hmd1).div (measurable_const.sub (measurable_fst.comp hm1))).add
          ((measurable_snd.comp hmd1).div (measurable_const.sub (measurable_snd.comp hm1)))).add
          ((measurable_fst.comp hmd2).div (measurable_const.sub (measurable_fst.comp hm2)))).add
          ((measurable_snd.comp hmd2).div (measurable_const.sub (measurable_snd.comp hm2)))).div
        ((((measurable_const.sub (measurable_fst.comp hm1)).mul
          (measurable_const.sub (measurable_snd.comp hm1))).mul
          (measurable_const.sub (measurable_fst.comp hm2))).mul
          (measurable_const.sub (measurable_snd.comp hm2)))
      exact (hφ_meas.aestronglyMeasurable.mul hρ_int.aestronglyMeasurable).mul hm_fac.aestronglyMeasurable
    · exact ae_of_all _ fun q z hz => hpt_der_bd z hz q
    · refine ae_of_all _ fun q z hz => ?_
      have hkb := hk_bd z (hball_sub hz) q
      have hdq := hk_der z (hball_sub hz) q
      have hne1 : ζ₁ - (k z q).1 ≠ 0 := by
        intro h0; have := hsub_ge ζ₁ _ h1 hkb.1; rw [h0, norm_zero] at this; linarith
      have hne2 : ζ₂ - (k z q).2 ≠ 0 := by
        intro h0; have := hsub_ge ζ₂ _ h2 hkb.2.1; rw [h0, norm_zero] at this; linarith
      have hne3 : ζ₃ - (k' z q).1 ≠ 0 := by
        intro h0; have := hsub_ge ζ₃ _ h3 hkb.2.2.1; rw [h0, norm_zero] at this; linarith
      have hne4 : ζ₄ - (k' z q).2 ≠ 0 := by
        intro h0; have := hsub_ge ζ₄ _ h4 hkb.2.2.2; rw [h0, norm_zero] at this; linarith
      have hd1 : HasDerivAt (fun t => ζ₁ - (k t q).1) (-(k_d z q).1) z := by
        simpa [Pi.sub_def] using (hasDerivAt_const z ζ₁).sub hdq.1
      have hd2 : HasDerivAt (fun t => ζ₂ - (k t q).2) (-(k_d z q).2) z := by
        simpa [Pi.sub_def] using (hasDerivAt_const z ζ₂).sub hdq.2.1
      have hd3 : HasDerivAt (fun t => ζ₃ - (k' t q).1) (-(k'_d z q).1) z := by
        simpa [Pi.sub_def] using (hasDerivAt_const z ζ₃).sub hdq.2.2.1
      have hd4 : HasDerivAt (fun t => ζ₄ - (k' t q).2) (-(k'_d z q).2) z := by
        simpa [Pi.sub_def] using (hasDerivAt_const z ζ₄).sub hdq.2.2.2
      have hprod_d := ((hd1.mul hd2).mul hd3).mul hd4
      have hprod_ne : (ζ₁ - (k z q).1) * (ζ₂ - (k z q).2) * (ζ₃ - (k' z q).1) * (ζ₄ - (k' z q).2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) hne4
      have hdiv := (hasDerivAt_const z (φ q * ρ q (ζ₁, ζ₂) (ζ₃, ζ₄))).div hprod_d hprod_ne
      refine hdiv.congr_deriv ?_
      have halg : ∀ (c d1 d2 d3 d4 a1 a2 a3 a4 : ℂ),
          d1 ≠ 0 → d2 ≠ 0 → d3 ≠ 0 → d4 ≠ 0 →
          (0 * (d1 * d2 * d3 * d4) - c * ((((-a1 * d2 + d1 * -a2) * d3 + d1 * d2 * -a3) * d4 +
              d1 * d2 * d3 * -a4))) / (d1 * d2 * d3 * d4) ^ 2 =
            c * ((a1 / d1 + a2 / d2 + a3 / d3 + a4 / d4) / (d1 * d2 * d3 * d4)) := by
        intro c d1 d2 d3 d4 a1 a2 a3 a4 h1 h2 h3 h4
        field_simp [h1, h2, h3, h4]
        ring
      exact halg (φ q * ρ q (ζ₁, ζ₂) (ζ₃, ζ₄))
        (ζ₁ - (k z q).1) (ζ₂ - (k z q).2) (ζ₃ - (k' z q).1) (ζ₄ - (k' z q).2)
        (k_d z q).1 (k_d z q).2 (k'_d z q).1 (k'_d z q).2 hne1 hne2 hne3 hne4
  -- Step B: Reusable 1-layer circle-integral lift, applied 4 times (`ζ₄ → ζ₃ → ζ₂ → ζ₁`)!
  have hlift : ∀ (B₀ B₁ : ℝ), 0 ≤ B₀ → 0 ≤ B₁ →
      ∀ (G G' : ℂ → ℂ → ℂ),
        (∀ w ∈ ball w₀ ε, Measurable (fun θ : ℝ => G w (circleMap 0 R θ))) →
        (∀ ζ : ℂ, ‖ζ‖ = R → ∀ w ∈ ball w₀ ε,
          ‖G w ζ‖ ≤ B₀ ∧ ‖G' w ζ‖ ≤ B₁ ∧ HasDerivAt (fun z => G z ζ) (G' w ζ) w) →
        ∀ w ∈ ball w₀ ε,
          ‖∮ ζ in C(0, R), G w ζ‖ ≤ (2 * Real.pi * R) * B₀ ∧
          ‖∮ ζ in C(0, R), G' w ζ‖ ≤ (2 * Real.pi * R) * B₁ ∧
          HasDerivAt (fun z => ∮ ζ in C(0, R), G z ζ) (∮ ζ in C(0, R), G' w ζ) w := by
    intro B₀ B₁ hB₀ hB₁ G G' hG_meas hG_props w hw
    have hbd := fun θ (_hθ : θ ∈ Ioc (0 : ℝ) (2 * Real.pi)) z (hz : z ∈ ball w₀ ε) =>
      hG_props (circleMap 0 R θ) (by simp [norm_circleMap_zero, abs_of_pos hR]) z hz
    have hcd : Measurable (fun θ : ℝ => deriv (circleMap 0 R) θ) := by
      have heq : (fun θ : ℝ => deriv (circleMap 0 R) θ) = fun θ => circleMap 0 R θ * Complex.I := by
        ext θ; exact deriv_circleMap 0 R θ
      rw [heq]; exact (continuous_circleMap 0 R).measurable.mul measurable_const
    have hder : HasDerivAt (fun z => ∮ ζ in C(0, R), G z ζ) (∮ ζ in C(0, R), G' w ζ) w := by
      obtain ⟨ε', hε'_pos, hε'_sub⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
      refine hasDerivAt_circleIntegral_of_dominated hR hε'_pos hB₁ w G G'
        (fun z hz => (hcd.smul (hG_meas z (hε'_sub hz))).aestronglyMeasurable)
        ?_ ?_ (fun θ hθ z hz => (hbd θ hθ z (hε'_sub hz)).2.1)
        (fun θ hθ z hz => (hbd θ hθ z (hε'_sub hz)).2.2)
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
        refine (integrableOn_const (C := R * B₀) measure_Ioc_lt_top.ne).mono'
          (hcd.smul (hG_meas w hw)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        rw [norm_smul, deriv_circleMap, norm_mul, Complex.norm_I, mul_one,
          norm_circleMap_zero, abs_of_pos hR]
        exact mul_le_mul_of_nonneg_left (hbd θ hθ w hw).1 hR.le
      · have hlim : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
            Tendsto (fun n : ℕ =>
              ((((n : ℝ) + 1) : ℂ) *
                (deriv (circleMap 0 R) θ • G (w + (((n : ℝ) + 1 : ℂ)⁻¹ * ((ε' / 2 : ℝ) : ℂ))) (circleMap 0 R θ) -
                 deriv (circleMap 0 R) θ • G w (circleMap 0 R θ))) * ((2 / ε' : ℝ) : ℂ)) atTop
              (nhds (deriv (circleMap 0 R) θ • G' w (circleMap 0 R θ))) := by
          intro θ hθ
          have hd := ((hbd θ hθ w hw).2.2.const_smul (deriv (circleMap 0 R) θ)).tendsto_slope_zero
          have ht : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℂ)⁻¹ * ((ε' / 2 : ℝ) : ℂ))) atTop (nhdsWithin 0 ({0}ᶜ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Eventually.of_forall fun n => ?_⟩
            · have h0 : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ)⁻¹)) atTop (nhds 0) :=
                tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              have hc : Tendsto (fun n : ℕ => ((((n : ℝ) + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ((ε' / 2 : ℝ) : ℂ)) atTop
                  (nhds (0 * ((ε' / 2 : ℝ) : ℂ))) :=
                (Complex.continuous_ofReal.tendsto 0 |>.comp h0).mul tendsto_const_nhds
              simpa using hc
            · simp only [mem_compl_iff, mem_singleton_iff]
              exact mul_ne_zero (inv_ne_zero (by exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)))
                (Complex.ofReal_ne_zero.mpr (by positivity))
          refine (hd.comp ht).congr fun n => ?_
          simp only [Function.comp_def, Pi.smul_apply, smul_eq_mul]
          have hne1 : ((n : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)
          have hne2 : ((ε' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε'_pos.ne'
          push_cast; field_simp [hne1, hne2]
        refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter ℕ))
          (f := fun (n : ℕ) (θ : ℝ) =>
            ((((n : ℝ) + 1) : ℂ) *
              (deriv (circleMap 0 R) θ • G (w + (((n : ℝ) + 1 : ℂ)⁻¹ * ((ε' / 2 : ℝ) : ℂ))) (circleMap 0 R θ) -
               deriv (circleMap 0 R) θ • G w (circleMap 0 R θ))) * ((2 / ε' : ℝ) : ℂ))
          (fun n : ℕ => ?_) ?_
        · have hz_in : w + (((n : ℝ) + 1 : ℂ)⁻¹ * ((ε' / 2 : ℝ) : ℂ)) ∈ ball w₀ ε := by
            apply hε'_sub
            rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, norm_inv,
              Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ε' / 2)]
            have h1 : ‖((n : ℝ) + 1 : ℂ)‖ = (n : ℝ) + 1 := by
              rw [show ((n : ℝ) + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            rw [h1]
            have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
            nlinarith
          exact ((measurable_const.mul ((hcd.smul (hG_meas _ hz_in)).sub (hcd.smul (hG_meas w hw)))).mul
            measurable_const).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
          exact hlim θ hθ
    refine ⟨?_, ?_, hder⟩
    · exact circleIntegral.norm_integral_le_of_norm_le_const hR.le fun ζ hζ =>
        (hG_props ζ (by simpa [Metric.mem_sphere, dist_zero_right] using hζ) w hw).1
    · exact circleIntegral.norm_integral_le_of_norm_le_const hR.le fun ζ hζ =>
        (hG_props ζ (by simpa [Metric.mem_sphere, dist_zero_right] using hζ) w hw).2.1
  have hL4 : ∀ ζ₁ ζ₂ ζ₃ : ℂ, ‖ζ₁‖ = R → ‖ζ₂‖ = R → ‖ζ₃‖ = R → ∀ w ∈ ball w₀ ε,
      ‖∮ ζ₄ in C(0, R), inner w ζ₁ ζ₂ ζ₃ ζ₄‖ ≤ (2 * Real.pi * R) * (M_φ * M / (R / 2) ^ 4) ∧
      ‖∮ ζ₄ in C(0, R), inner' w ζ₁ ζ₂ ζ₃ ζ₄‖ ≤ (2 * Real.pi * R) * (M_φ * M * (4 * C_d / (R / 2) ^ 5)) ∧
      HasDerivAt (fun z => ∮ ζ₄ in C(0, R), inner z ζ₁ ζ₂ ζ₃ ζ₄)
        (∮ ζ₄ in C(0, R), inner' w ζ₁ ζ₂ ζ₃ ζ₄) w :=
    fun ζ₁ ζ₂ ζ₃ h1 h2 h3 =>
      hlift _ _ (by positivity) (by positivity) (fun z ζ₄ => inner z ζ₁ ζ₂ ζ₃ ζ₄)
        (fun z ζ₄ => inner' z ζ₁ ζ₂ ζ₃ ζ₄)
        (fun z hz => hρ_circle_meas z (hball_sub hz) ζ₁ ζ₂ ζ₃ h1 h2 h3)
        (fun ζ₄ h4 => hinner_props ζ₁ ζ₂ ζ₃ ζ₄ h1 h2 h3 h4)
  have hL3 : ∀ ζ₁ ζ₂ : ℂ, ‖ζ₁‖ = R → ‖ζ₂‖ = R → ∀ w ∈ ball w₀ ε,
      ‖∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R), inner w ζ₁ ζ₂ ζ₃ ζ₄‖ ≤
        (2 * Real.pi * R) * ((2 * Real.pi * R) * (M_φ * M / (R / 2) ^ 4)) ∧
      ‖∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R), inner' w ζ₁ ζ₂ ζ₃ ζ₄‖ ≤
        (2 * Real.pi * R) * ((2 * Real.pi * R) * (M_φ * M * (4 * C_d / (R / 2) ^ 5))) ∧
      HasDerivAt (fun z => ∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R), inner z ζ₁ ζ₂ ζ₃ ζ₄)
        (∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R), inner' w ζ₁ ζ₂ ζ₃ ζ₄) w :=
    fun ζ₁ ζ₂ h1 h2 =>
      hlift _ _ (by positivity) (by positivity)
        (fun z ζ₃ => ∮ ζ₄ in C(0, R), inner z ζ₁ ζ₂ ζ₃ ζ₄)
        (fun z ζ₃ => ∮ ζ₄ in C(0, R), inner' z ζ₁ ζ₂ ζ₃ ζ₄)
        (fun z hz => hρ_circle_meas3 z (hball_sub hz) ζ₁ ζ₂ h1 h2)
        (fun ζ₃ h3 => hL4 ζ₁ ζ₂ ζ₃ h1 h2 h3)
  have hL2 : ∀ ζ₁ : ℂ, ‖ζ₁‖ = R → ∀ w ∈ ball w₀ ε,
      ‖∮ ζ₂ in C(0, R), ∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R), inner w ζ₁ ζ₂ ζ₃ ζ₄‖ ≤
        (2 * Real.pi * R) * ((2 * Real.pi * R) * ((2 * Real.pi * R) * (M_φ * M / (R / 2) ^ 4))) ∧
      ‖∮ ζ₂ in C(0, R), ∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R), inner' w ζ₁ ζ₂ ζ₃ ζ₄‖ ≤
        (2 * Real.pi * R) * ((2 * Real.pi * R) * ((2 * Real.pi * R) * (M_φ * M * (4 * C_d / (R / 2) ^ 5)))) ∧
      HasDerivAt (fun z => ∮ ζ₂ in C(0, R), ∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R), inner z ζ₁ ζ₂ ζ₃ ζ₄)
        (∮ ζ₂ in C(0, R), ∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R), inner' w ζ₁ ζ₂ ζ₃ ζ₄) w :=
    fun ζ₁ h1 =>
      hlift _ _ (by positivity) (by positivity)
        (fun z ζ₂ => ∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R), inner z ζ₁ ζ₂ ζ₃ ζ₄)
        (fun z ζ₂ => ∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R), inner' z ζ₁ ζ₂ ζ₃ ζ₄)
        (fun z hz => hρ_circle_meas2 z (hball_sub hz) ζ₁ h1)
        (fun ζ₂ h2 => hL3 ζ₁ ζ₂ h1 h2)
  have hL1 :=
    hlift _ _ (by positivity) (by positivity)
      (fun z ζ₁ => ∮ ζ₂ in C(0, R), ∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R), inner z ζ₁ ζ₂ ζ₃ ζ₄)
      (fun z ζ₁ => ∮ ζ₂ in C(0, R), ∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R), inner' z ζ₁ ζ₂ ζ₃ ζ₄)
      (fun z hz => hρ_circle_meas1 z (hball_sub hz))
      (fun ζ₁ h1 => hL2 ζ₁ h1) w₀ (Metric.mem_ball_self hε_pos)
  exact (hL1.2.2.const_mul (((2 * Real.pi * Complex.I) ^ 4)⁻¹)).differentiableAt.differentiableWithinAt

/-- Pointwise 4-fold Cauchy integral formula on the polydisk `ball 0 R` for a function
`f : CVec2 → CVec2 → ℂ` separately holomorphic in each of the 4 complex coordinates on
`closedBall 0 R` (continuous on `closedBall 0 R`, differentiable on `ball 0 R`).
This rules out the torus-zero / origin-one anomaly whenever `ρ q` is pointwise holomorphic
inside the polydisk. -/
theorem sec6_cauchy4_pointwise_formula
    (R : ℝ) (hR : 0 < R) (f : CVec2 → CVec2 → ℂ)
    (hdiff4 : ∀ ζ₁ ζ₂ ζ₃ : ℂ, ‖ζ₁‖ ≤ R → ‖ζ₂‖ ≤ R → ‖ζ₃‖ ≤ R →
      ContinuousOn (fun ζ₄ => f (ζ₁, ζ₂) (ζ₃, ζ₄)) (closedBall 0 R) ∧
      DifferentiableOn ℂ (fun ζ₄ => f (ζ₁, ζ₂) (ζ₃, ζ₄)) (ball 0 R))
    (hdiff3 : ∀ ζ₁ ζ₂ ζ₄ : ℂ, ‖ζ₁‖ ≤ R → ‖ζ₂‖ ≤ R → ‖ζ₄‖ < R →
      ContinuousOn (fun ζ₃ => f (ζ₁, ζ₂) (ζ₃, ζ₄)) (closedBall 0 R) ∧
      DifferentiableOn ℂ (fun ζ₃ => f (ζ₁, ζ₂) (ζ₃, ζ₄)) (ball 0 R))
    (hdiff2 : ∀ ζ₁ ζ₃ ζ₄ : ℂ, ‖ζ₁‖ ≤ R → ‖ζ₃‖ < R → ‖ζ₄‖ < R →
      ContinuousOn (fun ζ₂ => f (ζ₁, ζ₂) (ζ₃, ζ₄)) (closedBall 0 R) ∧
      DifferentiableOn ℂ (fun ζ₂ => f (ζ₁, ζ₂) (ζ₃, ζ₄)) (ball 0 R))
    (hdiff1 : ∀ ζ₂ ζ₃ ζ₄ : ℂ, ‖ζ₂‖ < R → ‖ζ₃‖ < R → ‖ζ₄‖ < R →
      ContinuousOn (fun ζ₁ => f (ζ₁, ζ₂) (ζ₃, ζ₄)) (closedBall 0 R) ∧
      DifferentiableOn ℂ (fun ζ₁ => f (ζ₁, ζ₂) (ζ₃, ζ₄)) (ball 0 R))
    (k k' : CVec2)
    (hk1 : ‖k.1‖ < R) (hk2 : ‖k.2‖ < R) (hk'1 : ‖k'.1‖ < R) (hk'2 : ‖k'.2‖ < R) :
    ((2 * Real.pi * Complex.I) ^ 4)⁻¹ *
      ∮ ζ₁ in C(0, R), ∮ ζ₂ in C(0, R), ∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R),
        f (ζ₁, ζ₂) (ζ₃, ζ₄) / ((ζ₁ - k.1) * (ζ₂ - k.2) * (ζ₃ - k'.1) * (ζ₄ - k'.2)) =
    f k k' := by
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have h1d : ∀ (g : ℂ → ℂ) (w : ℂ), ‖w‖ < R →
      ContinuousOn g (closedBall 0 R) → DifferentiableOn ℂ g (ball 0 R) →
      (∮ ζ in C(0, R), g ζ / (ζ - w)) = (2 * Real.pi * Complex.I) * g w := by
    intro g w hw hgc hgd
    have hw_ball : w ∈ ball (0 : ℂ) R := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hc := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (c := (0 : ℂ)) (R := R) (s := (∅ : Set ℂ)) Set.countable_empty hw_ball hgc
      (fun z hz => (hgd z hz.1).differentiableAt (isOpen_ball.mem_nhds hz.1))
    have hrew : (∮ ζ in C(0, R), g ζ / (ζ - w)) = ∮ ζ in C(0, R), (ζ - w)⁻¹ • g ζ := by
      refine circleIntegral.integral_congr hR.le fun ζ _ => ?_
      rw [smul_eq_mul, div_eq_inv_mul]
    rw [hrew, hc, smul_eq_mul]
  -- Evaluate innermost `ζ₄` integral
  have hstep4 : ∀ ζ₁ ζ₂ ζ₃ : ℂ, ‖ζ₁‖ = R → ‖ζ₂‖ = R → ‖ζ₃‖ = R →
      (∮ ζ₄ in C(0, R), f (ζ₁, ζ₂) (ζ₃, ζ₄) / ((ζ₁ - k.1) * (ζ₂ - k.2) * (ζ₃ - k'.1) * (ζ₄ - k'.2))) =
      (2 * Real.pi * Complex.I) * (f (ζ₁, ζ₂) (ζ₃, k'.2) / ((ζ₁ - k.1) * (ζ₂ - k.2) * (ζ₃ - k'.1))) := by
    intro ζ₁ ζ₂ ζ₃ h1 h2 h3
    have hsplit : ∀ ζ₄ : ℂ,
        f (ζ₁, ζ₂) (ζ₃, ζ₄) / ((ζ₁ - k.1) * (ζ₂ - k.2) * (ζ₃ - k'.1) * (ζ₄ - k'.2)) =
        (((ζ₁ - k.1) * (ζ₂ - k.2) * (ζ₃ - k'.1))⁻¹) • (f (ζ₁, ζ₂) (ζ₃, ζ₄) / (ζ₄ - k'.2)) := by
      intro ζ₄; rw [smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    simp_rw [hsplit]
    rw [circleIntegral.integral_smul, h1d (fun ζ₄ => f (ζ₁, ζ₂) (ζ₃, ζ₄)) k'.2 hk'2
      (hdiff4 ζ₁ ζ₂ ζ₃ h1.le h2.le h3.le).1 (hdiff4 ζ₁ ζ₂ ζ₃ h1.le h2.le h3.le).2]
    rw [smul_eq_mul]; ring
  -- Evaluate `ζ₃` integral
  have hstep3 : ∀ ζ₁ ζ₂ : ℂ, ‖ζ₁‖ = R → ‖ζ₂‖ = R →
      (∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R), f (ζ₁, ζ₂) (ζ₃, ζ₄) / ((ζ₁ - k.1) * (ζ₂ - k.2) * (ζ₃ - k'.1) * (ζ₄ - k'.2))) =
      (2 * Real.pi * Complex.I) ^ 2 * (f (ζ₁, ζ₂) (k'.1, k'.2) / ((ζ₁ - k.1) * (ζ₂ - k.2))) := by
    intro ζ₁ ζ₂ h1 h2
    have hcongr := circleIntegral.integral_congr (c := (0 : ℂ)) hR.le fun ζ₃ hζ₃ =>
      hstep4 ζ₁ ζ₂ ζ₃ h1 h2 (by simpa [Metric.mem_sphere, dist_zero_right] using hζ₃)
    rw [hcongr]
    have hsplit : ∀ ζ₃ : ℂ,
        (2 * Real.pi * Complex.I) * (f (ζ₁, ζ₂) (ζ₃, k'.2) / ((ζ₁ - k.1) * (ζ₂ - k.2) * (ζ₃ - k'.1))) =
        ((2 * Real.pi * Complex.I) * ((ζ₁ - k.1) * (ζ₂ - k.2))⁻¹) • (f (ζ₁, ζ₂) (ζ₃, k'.2) / (ζ₃ - k'.1)) := by
      intro ζ₃; rw [smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    simp_rw [hsplit]
    rw [circleIntegral.integral_smul, h1d (fun ζ₃ => f (ζ₁, ζ₂) (ζ₃, k'.2)) k'.1 hk'1
      (hdiff3 ζ₁ ζ₂ k'.2 h1.le h2.le hk'2).1 (hdiff3 ζ₁ ζ₂ k'.2 h1.le h2.le hk'2).2]
    rw [smul_eq_mul]; ring
  -- Evaluate `ζ₂` integral
  have hstep2 : ∀ ζ₁ : ℂ, ‖ζ₁‖ = R →
      (∮ ζ₂ in C(0, R), ∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R),
        f (ζ₁, ζ₂) (ζ₃, ζ₄) / ((ζ₁ - k.1) * (ζ₂ - k.2) * (ζ₃ - k'.1) * (ζ₄ - k'.2))) =
      (2 * Real.pi * Complex.I) ^ 3 * (f (ζ₁, k.2) k' / (ζ₁ - k.1)) := by
    intro ζ₁ h1
    have hcongr := circleIntegral.integral_congr (c := (0 : ℂ)) hR.le fun ζ₂ hζ₂ =>
      hstep3 ζ₁ ζ₂ h1 (by simpa [Metric.mem_sphere, dist_zero_right] using hζ₂)
    rw [hcongr]
    have hsplit : ∀ ζ₂ : ℂ,
        (2 * Real.pi * Complex.I) ^ 2 * (f (ζ₁, ζ₂) (k'.1, k'.2) / ((ζ₁ - k.1) * (ζ₂ - k.2))) =
        ((2 * Real.pi * Complex.I) ^ 2 * (ζ₁ - k.1)⁻¹) • (f (ζ₁, ζ₂) (k'.1, k'.2) / (ζ₂ - k.2)) := by
      intro ζ₂; rw [smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    simp_rw [hsplit]
    rw [circleIntegral.integral_smul, h1d (fun ζ₂ => f (ζ₁, ζ₂) (k'.1, k'.2)) k.2 hk2
      (hdiff2 ζ₁ k'.1 k'.2 h1.le hk'1 hk'2).1 (hdiff2 ζ₁ k'.1 k'.2 h1.le hk'1 hk'2).2]
    rw [smul_eq_mul]; ring
  -- Evaluate outermost `ζ₁` integral
  have hcongr1 := circleIntegral.integral_congr (c := (0 : ℂ)) hR.le fun ζ₁ hζ₁ =>
    hstep2 ζ₁ (by simpa [Metric.mem_sphere, dist_zero_right] using hζ₁)
  rw [hcongr1]
  have hsplit1 : ∀ ζ₁ : ℂ,
      (2 * Real.pi * Complex.I) ^ 3 * (f (ζ₁, k.2) k' / (ζ₁ - k.1)) =
      ((2 * Real.pi * Complex.I) ^ 3) • (f (ζ₁, k.2) k' / (ζ₁ - k.1)) := fun _ => by rw [smul_eq_mul]
  simp_rw [hsplit1]
  rw [circleIntegral.integral_smul, h1d (fun ζ₁ => f (ζ₁, k.2) k') k.1 hk1
    (hdiff1 k.2 k'.1 k'.2 hk2 hk'1 hk'2).1 (hdiff1 k.2 k'.1 k'.2 hk2 hk'1 hk'2).2]
  rw [smul_eq_mul]
  field_simp [h2piI]

theorem sec6_JSliceEuclidean_at_zero (m z : ℝ) (e : Vec2)
    (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ) (s s' : ℝ) :
    JSliceEuclidean z (0, 0) (boostKSubthreshold m z e) (boostKSubthreshold m z e) Uj_dens s s' =
      (JSliceSubthreshold m z e Uj_dens s s' : ℂ) := by
  unfold JSliceEuclidean JSliceSubthreshold
  have hinner : ∀ (T : ℝ) (X y y' : Vec2),
      Complex.exp ((z : ℂ) * (T : ℂ) - Complex.I * ((dot2 (0, 0) X : ℝ) : ℂ) +
        Complex.I * cdot2 (boostKSubthreshold m z e) (ofRealVec2 y) -
        Complex.I * cdot2 (boostKSubthreshold m z e) (ofRealVec2 y')) *
        (Uj_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y'))) : ℂ) =
      ((Real.exp (z * T - subthresholdKappa m z * dot2 e y +
        subthresholdKappa m z * dot2 e y') *
        Uj_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y'))) : ℝ) : ℂ) := by
    intro T X y y'
    have hdot0 : dot2 (0, 0) X = 0 := by unfold dot2; ring
    have hk : ∀ v : Vec2,
        Complex.I * cdot2 (boostKSubthreshold m z e) (ofRealVec2 v) =
        ((-(subthresholdKappa m z * dot2 e v) : ℝ) : ℂ) := fun v => by
      unfold cdot2 boostKSubthreshold ofRealVec2 dot2
      have h1 : Complex.I * (Complex.I * (subthresholdKappa m z : ℂ) * (e.1 : ℂ) * (v.1 : ℂ) +
          Complex.I * (subthresholdKappa m z : ℂ) * (e.2 : ℂ) * (v.2 : ℂ)) =
          Complex.I ^ 2 * ((subthresholdKappa m z * (e.1 * v.1 + e.2 * v.2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, Complex.I_sq]; push_cast; ring
    rw [hdot0, hk y, hk y', Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2; push_cast; ring
  simp_rw [hinner]
  simp_rw [integral_complex_ofReal]

/-- Real subthreshold 4-momentum tuple associated with the on-shell subthreshold boost
`boostKSub m z P e` at real total momentum `P` (`norm2 P < z`). Sums to `0` identically
and reduces to `subthresholdMomenta m z e` at `P = (0, 0)`. -/
def subthresholdMomentaP (m z : ℝ) (P e : Vec2) : Fin 4 → Vec3 :=
  let w := Real.sqrt (z ^ 2 - normSq2 P)
  let κ := Real.sqrt (m ^ 2 - w ^ 2 / 4)
  let c := dot2 P e / (w * (z + w))
  let v1 := κ * (e.1 + c * P.1)
  let v2 := κ * (e.2 + c * P.2)
  fun i => match i with
    | ⟨0, _⟩ => (-z / 2, -v1, -v2)
    | ⟨1, _⟩ => (-z / 2, v1, v2)
    | ⟨2, _⟩ => (z / 2, v1, v2)
    | ⟨3, _⟩ => (z / 2, -v1, -v2)

private lemma subthresholdMomentaP_at_zero (m z : ℝ) (e : Vec2) (hz0 : 0 < z) :
    subthresholdMomentaP m z (0, 0) e = subthresholdMomenta m z e := by
  funext i
  fin_cases i <;>
    simp [subthresholdMomentaP, subthresholdMomenta, subthresholdKappa, normSq2, dot2,
      Real.sqrt_sq hz0.le]

private lemma subthresholdMomentaP_sum_zero (m z : ℝ) (P e : Vec2) :
    add3 (add3 (subthresholdMomentaP m z P e 0) (subthresholdMomentaP m z P e 1))
      (add3 (subthresholdMomentaP m z P e 2) (subthresholdMomentaP m z P e 3)) = (0, 0, 0) := by
  simp only [subthresholdMomentaP, add3]
  ext <;> ring

private lemma subthresholdMomentaP_exponent_match (m z : ℝ) (P e : Vec2)
    (p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2)) :
    let u := pairCoordsDiffFun p
    let q := subthresholdMomentaP m z P e
    let w := Real.sqrt (z ^ 2 - normSq2 P)
    let κ := Real.sqrt (m ^ 2 - w ^ 2 / 4)
    let c := dot2 P e / (w * (z + w))
    let v : Vec2 := (κ * (e.1 + c * P.1), κ * (e.2 + c * P.2))
    dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2 =
      z * p.1.1 - dot2 v p.2.2.1 + dot2 v p.2.2.2 := by
  unfold pairCoordsDiffFun pairCoords sub3 subthresholdMomentaP dot3 dot2
  dsimp only
  ring

/-- Standalone 9D Fubini helper factoring out `∫ p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2), G p`
into `∫ uv : ℝ × ℝ, ∫ T, ∫ X, ∫ y, ∫ y', G ((T, uv.1, uv.2), (X, y, y'))`. -/
private lemma integral_vec9_iter_uv (G : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) → ℂ)
    (hG : Integrable G volume) :
    (∫ p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2), G p) =
      ∫ uv : ℝ × ℝ, ∫ T : ℝ, ∫ X : Vec2, ∫ y : Vec2, ∫ y' : Vec2,
        G ((T, uv.1, uv.2), (X, y, y')) := by
  have hGe : Integrable (fun q : (ℝ × ℝ) × (ℝ × Vec2 × Vec2 × Vec2) => G (pairReorderEquiv q)) volume :=
    measurePreserving_pairReorderEquiv.integrable_comp_of_integrable hG
  have hstep0 : (∫ p, G p) = ∫ q, G (pairReorderEquiv q) :=
    (measurePreserving_pairReorderEquiv.integral_comp pairReorderEquiv.measurableEmbedding G).symm
  rw [hstep0, Measure.volume_eq_prod, integral_prod _ hGe]
  refine integral_congr_ae (hGe.prod_right_ae.mono fun uv huv => ?_)
  dsimp only
  rw [Measure.volume_eq_prod, integral_prod _ huv]
  refine integral_congr_ae (huv.prod_right_ae.mono fun T hT => ?_)
  dsimp only
  rw [Measure.volume_eq_prod, integral_prod _ hT]
  refine integral_congr_ae (hT.prod_right_ae.mono fun X hX => ?_)
  dsimp only
  rw [Measure.volume_eq_prod, integral_prod _ hX]
  rfl

/-- Concrete `P`-continuous subthreshold Euclidean density (Section 6.4):
From the axis bound of Lemma 3.1 for measurable `Uj_dens` (`hUj_decay`) and `sec3_strict_diameter_margin`, for every
`0 < z < 2m` and unit `e`, there exists `r_sub > 0` (`r_sub ≤ z / 2`) such that the substituted
on-shell Euclidean density
  `P ↦ lszDoubleADensity m s s' (fun _ P u v k k' => JSliceEuclidean z P k k' Uj_dens u v)
         (z : ℂ) P (boostKSub m z P e) (boostKSub m z P e)`
is `ContinuousOn (ball2 r_sub)` (varying BOTH `P` and the on-shell boost `k = boostKSub m z P e`)
and evaluates at `P = (0, 0)` to `(1 / (16 * ((z / 2 : ℝ) : ℂ) ^ 4)) * (intJConcrete m z e Uj_dens : ℂ)`. -/
theorem sec6_subthreshold_euclidean_density_continuous
    (m M_src C_U s s' : ℝ) (hm : 0 < m) (hM : 2 * m < M_src) (hCU : 0 < C_U)
    (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hUj_meas : AEStronglyMeasurable Uj_dens volume)
    (hUj_decay : ∀ (u : Vec3 × Vec3 × Vec3) (v : Vec3), normSq3 v = 1 →
      let x := fourVec0 u
      let g := projGaps v x
      |Uj_dens u| ≤ C_U * (1 + fourDiam x) ^ 2 *
        Real.exp (-M_src * (g.1 + g.2.2) - 2 * m * g.2.1))
    (z : ℝ) (e : Vec2) (hz0 : 0 < z) (hz2m : z < 2 * m) (he : onUnitCircle e) :
    ∃ r_sub : ℝ, 0 < r_sub ∧ r_sub ≤ z / 2 ∧
      ContinuousOn (fun P : Vec2 =>
        lszDoubleADensity m s s'
          (fun _ P u v k k' => JSliceEuclidean z P k k' Uj_dens u v)
          (z : ℂ) P (boostKSub m z P e) (boostKSub m z P e)) (ball2 r_sub) ∧
      lszDoubleADensity m s s'
        (fun _ P u v k k' => JSliceEuclidean z P k k' Uj_dens u v)
        (z : ℂ) (0, 0) (boostKSub m z (0, 0) e) (boostKSub m z (0, 0) e) =
        (1 / (16 * ((z / 2 : ℝ) : ℂ) ^ 4)) * (intJConcrete m z e Uj_dens : ℂ) := by
  let q0 : Fin 4 → Vec3 := subthresholdMomenta m z e
  have hq0_props := (sec3_pair_coords_geometry.2 m z e hm hz0 hz2m he)
  dsimp only at hq0_props
  have hq0_sum : add3 (add3 (q0 0) (q0 1)) (add3 (q0 2) (q0 3)) = (0, 0, 0) := by
    simpa [q0, subthresholdMomentaP_at_zero m z e hz0] using subthresholdMomentaP_sum_zero m z (0, 0) e
  have hq0_norm : ∀ i : Fin 4, norm3 (q0 i) ≤ m := fun i => (hq0_props.2.2.1 i).le
  have hq0_pair : ∀ i j : Fin 4, i ≠ j → norm3 (add3 (q0 i) (q0 j)) < 2 * m := hq0_props.2.2.2
  obtain ⟨δ, η, hδ_pos, hη_pos, hmargin⟩ :=
    (sec3_strict_diameter_margin m M_src z e hm hM hz0 hz2m he).2
  -- Continuity of `P ↦ subthresholdMomentaP m z P e i` at `(0, 0)` gives `r_sub > 0` with `dist3 < δ`!
  have hqP_cont : ∀ i : Fin 4, ContinuousAt (fun P : Vec2 => subthresholdMomentaP m z P e i) (0, 0) := by
    have hw_cont : ContinuousAt (fun P : Vec2 => Real.sqrt (z ^ 2 - normSq2 P)) (0, 0) := by
      unfold normSq2 dot2; fun_prop
    have hw0 : Real.sqrt (z ^ 2 - normSq2 (0, 0)) = z := by
      unfold normSq2 dot2; simp [Real.sqrt_sq hz0.le]
    have hκ_cont : ContinuousAt (fun P : Vec2 => Real.sqrt (m ^ 2 - (Real.sqrt (z ^ 2 - normSq2 P)) ^ 2 / 4)) (0, 0) := by
      unfold normSq2 dot2; fun_prop
    have hc_cont : ContinuousAt (fun P : Vec2 =>
        dot2 P e / (Real.sqrt (z ^ 2 - normSq2 P) * (z + Real.sqrt (z ^ 2 - normSq2 P)))) (0, 0) := by
      refine ContinuousAt.div (by unfold dot2; fun_prop)
        (hw_cont.mul (continuousAt_const.add hw_cont)) ?_
      rw [hw0]; positivity
    have hv1_cont : ContinuousAt (fun P : Vec2 =>
        Real.sqrt (m ^ 2 - (Real.sqrt (z ^ 2 - normSq2 P)) ^ 2 / 4) *
          (e.1 + dot2 P e / (Real.sqrt (z ^ 2 - normSq2 P) * (z + Real.sqrt (z ^ 2 - normSq2 P))) * P.1)) (0, 0) :=
      hκ_cont.mul (continuousAt_const.add (hc_cont.mul continuousAt_fst))
    have hv2_cont : ContinuousAt (fun P : Vec2 =>
        Real.sqrt (m ^ 2 - (Real.sqrt (z ^ 2 - normSq2 P)) ^ 2 / 4) *
          (e.2 + dot2 P e / (Real.sqrt (z ^ 2 - normSq2 P) * (z + Real.sqrt (z ^ 2 - normSq2 P))) * P.2)) (0, 0) :=
      hκ_cont.mul (continuousAt_const.add (hc_cont.mul continuousAt_snd))
    intro i
    fin_cases i
    · exact continuousAt_const.prodMk (hv1_cont.neg.prodMk hv2_cont.neg)
    · exact continuousAt_const.prodMk (hv1_cont.prodMk hv2_cont)
    · exact continuousAt_const.prodMk (hv1_cont.prodMk hv2_cont)
    · exact continuousAt_const.prodMk (hv1_cont.neg.prodMk hv2_cont.neg)
  have hdist_cont : ∀ i : Fin 4, ContinuousAt (fun P : Vec2 => dist3 (subthresholdMomentaP m z P e i) (q0 i)) (0, 0) := by
    intro i
    have hsub_cont : ContinuousAt (fun P : Vec2 => sub3 (subthresholdMomentaP m z P e i) (q0 i)) (0, 0) := by
      unfold sub3
      exact ((continuousAt_fst.comp (hqP_cont i)).sub continuousAt_const).prodMk
        (((continuousAt_fst.comp (continuousAt_snd.comp (hqP_cont i))).sub continuousAt_const).prodMk
         ((continuousAt_snd.comp (continuousAt_snd.comp (hqP_cont i))).sub continuousAt_const))
    have hnorm_cont : Continuous (fun v : Vec3 => norm3 v) := by unfold norm3 normSq3 dot3; fun_prop
    exact hnorm_cont.continuousAt.comp hsub_cont
  have hdist_ev : ∀ i : Fin 4, ∀ᶠ P : Vec2 in nhds (0, 0),
      dist3 (subthresholdMomentaP m z P e i) (q0 i) < δ := by
    intro i
    have h0 : dist3 (subthresholdMomentaP m z (0, 0) e i) (q0 i) = 0 := by
      rw [subthresholdMomentaP_at_zero m z e hz0]
      unfold dist3 norm3 normSq3 dot3 sub3; simp [q0]
    exact (hdist_cont i).eventually (Iio_mem_nhds (show dist3 (subthresholdMomentaP m z (0, 0) e i) (q0 i) < δ by
      rw [h0]; exact hδ_pos))
  have hall_ev : ∀ᶠ P : Vec2 in nhds (0, 0), ∀ i : Fin 4,
      dist3 (subthresholdMomentaP m z P e i) (q0 i) < δ :=
    (eventually_all (ι := Fin 4)).mpr hdist_ev
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.eventually_nhds_iff.mp hall_ev
  let r_sub : ℝ := min (r₁ / 2) (z / 2)
  have hr_sub_pos : 0 < r_sub := lt_min (by positivity) (by positivity)
  have hr_sub_le : r_sub ≤ z / 2 := min_le_right _ _
  have hP_lt_z : ∀ P ∈ ball2 r_sub, norm2 P < z := fun P hP => by
    have hlt : norm2 P < r_sub := hP; linarith
  have hP_close : ∀ P ∈ ball2 r_sub, ∀ i : Fin 4,
      dist3 (subthresholdMomentaP m z P e i) (q0 i) < δ := by
    intro P hP
    apply hr₁_ball
    rw [dist_eq_norm]
    have h1 : ‖P - (0, 0)‖ ≤ norm2 P := by
      rw [show (0, 0) = (0 : Vec2) from rfl, sub_zero, Prod.norm_def]
      refine max_le ?_ ?_
      · rw [Real.norm_eq_abs]; unfold norm2 normSq2 dot2
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
      · rw [Real.norm_eq_abs]; unfold norm2 normSq2 dot2
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    have h2 : norm2 P < r_sub := hP
    have h3 : r_sub ≤ r₁ / 2 := min_le_left _ _
    linarith
  -- Construct uniform integrable dominant `bound9 : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) → ℝ` via `sec3_pairCoordsDiff_measurePreserving`!
  let C_maj : ℝ := C_U * (1 + 4 / η) ^ 2
  have hCmaj_nn : 0 ≤ C_maj := by positivity
  let boundU : Vec3 × Vec3 × Vec3 → ℝ := fun u =>
    C_maj * Real.exp (-(η / 18) *
      (|u.1.1| + |u.1.2.1| + |u.1.2.2| +
       |u.2.1.1| + |u.2.1.2.1| + |u.2.1.2.2| +
       |u.2.2.1| + |u.2.2.2.1| + |u.2.2.2.2|))
  have hboundU_int : Integrable boundU volume := by
    have h1d : Integrable (fun t : ℝ => Real.exp (-(η / 18) * |t|)) volume := by
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
      refine IntegrableOn.union ?_ ?_
      · refine (integrableOn_exp_mul_Iic (by positivity : 0 < η / 18) 0).congr_fun (fun t ht => ?_) measurableSet_Iic
        dsimp only; rw [abs_of_nonpos ht]; congr 1; ring
      · refine (integrableOn_exp_mul_Ioi (by linarith : -(η / 18) < 0) 0).congr_fun (fun t ht => ?_) measurableSet_Ioi
        dsimp only; rw [abs_of_pos ht]
    have h2d : Integrable (fun w : Vec2 =>
        Real.exp (-(η / 18) * |w.1|) * Real.exp (-(η / 18) * |w.2|)) volume := by
      rw [Measure.volume_eq_prod]; exact h1d.mul_prod h1d
    have h3d : Integrable (fun v : Vec3 => Real.exp (-(η / 18) * (|v.1| + |v.2.1| + |v.2.2|))) volume := by
      have hrew : (fun v : Vec3 => Real.exp (-(η / 18) * (|v.1| + |v.2.1| + |v.2.2|))) =
          fun v => Real.exp (-(η / 18) * |v.1|) *
            (Real.exp (-(η / 18) * |v.2.1|) * Real.exp (-(η / 18) * |v.2.2|)) := by
        ext v; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hrew, Measure.volume_eq_prod]
      exact h1d.mul_prod h2d
    have h6d : Integrable (fun w : Vec3 × Vec3 =>
        Real.exp (-(η / 18) * (|w.1.1| + |w.1.2.1| + |w.1.2.2|)) *
        Real.exp (-(η / 18) * (|w.2.1| + |w.2.2.1| + |w.2.2.2|))) volume := by
      rw [Measure.volume_eq_prod]; exact h3d.mul_prod h3d
    have h9d : Integrable (fun u : Vec3 × Vec3 × Vec3 =>
        Real.exp (-(η / 18) * (|u.1.1| + |u.1.2.1| + |u.1.2.2| +
          |u.2.1.1| + |u.2.1.2.1| + |u.2.1.2.2| +
          |u.2.2.1| + |u.2.2.2.1| + |u.2.2.2.2|))) volume := by
      have hrew : (fun u : Vec3 × Vec3 × Vec3 =>
          Real.exp (-(η / 18) * (|u.1.1| + |u.1.2.1| + |u.1.2.2| +
            |u.2.1.1| + |u.2.1.2.1| + |u.2.1.2.2| +
            |u.2.2.1| + |u.2.2.2.1| + |u.2.2.2.2|))) =
          fun u => Real.exp (-(η / 18) * (|u.1.1| + |u.1.2.1| + |u.1.2.2|)) *
            (Real.exp (-(η / 18) * (|u.2.1.1| + |u.2.1.2.1| + |u.2.1.2.2|)) *
             Real.exp (-(η / 18) * (|u.2.2.1| + |u.2.2.2.1| + |u.2.2.2.2|))) := by
        ext u; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hrew, Measure.volume_eq_prod]
      exact h3d.mul_prod h6d
    exact h9d.const_mul C_maj
  have hboundP_int : Integrable (fun p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) => boundU (pairCoordsDiffFun p)) volume := by
    have hcongr : (fun p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) => boundU (pairCoordsDiffFun p)) =
        fun p => boundU (pairCoordsDiffEquiv p) := by
      ext p; rw [pairCoordsDiffEquiv_apply]
    rw [hcongr]
    exact sec3_pairCoordsDiff_measurePreserving.integrable_comp_of_integrable hboundU_int
  have hpoly_le : ∀ d : ℝ, 0 ≤ d → (1 + d) ^ 2 * Real.exp (-η * d) ≤ (1 + 4 / η) ^ 2 * Real.exp (-(η / 2) * d) := by
    intro d hd
    have h1 : (η / 4) * d ≤ Real.exp ((η / 4) * d) := by linarith [Real.add_one_le_exp ((η / 4) * d)]
    have h2 : 1 + d ≤ (1 + 4 / η) * Real.exp ((η / 4) * d) := by
      have hexp1 : 1 ≤ Real.exp ((η / 4) * d) := Real.one_le_exp (by positivity)
      have hd_le : d ≤ (4 / η) * Real.exp ((η / 4) * d) := by
        have hne : η ≠ 0 := hη_pos.ne'
        calc d = (4 / η) * ((η / 4) * d) := by field_simp [hne]
          _ ≤ (4 / η) * Real.exp ((η / 4) * d) := mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have hsq : (1 + d) ^ 2 ≤ ((1 + 4 / η) * Real.exp ((η / 4) * d)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h2 2
    have hrew : ((1 + 4 / η) * Real.exp ((η / 4) * d)) ^ 2 * Real.exp (-η * d) =
        (1 + 4 / η) ^ 2 * Real.exp (-(η / 2) * d) := by
      rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; push_cast; ring
    calc (1 + d) ^ 2 * Real.exp (-η * d)
        ≤ ((1 + 4 / η) * Real.exp ((η / 4) * d)) ^ 2 * Real.exp (-η * d) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = (1 + 4 / η) ^ 2 * Real.exp (-(η / 2) * d) := hrew
  have hl1_le : ∀ u : Vec3 × Vec3 × Vec3,
      |u.1.1| + |u.1.2.1| + |u.1.2.2| + |u.2.1.1| + |u.2.1.2.1| + |u.2.1.2.2| +
      |u.2.2.1| + |u.2.2.2.1| + |u.2.2.2.2| ≤ 9 * fourDiam (fourVec0 u) := by
    intro u
    have hcomp : ∀ v : Vec3, |v.1| + |v.2.1| + |v.2.2| ≤ 3 * norm3 v := fun v => by
      have c1 : |v.1| ≤ norm3 v := by
        unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
      have c2 : |v.2.1| ≤ norm3 v := by
        unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
      have c3 : |v.2.2| ≤ norm3 v := by
        unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
      linarith
    have hd0 : ∀ v : Vec3, dist3 v (0, 0, 0) = norm3 v := fun v => by
      unfold dist3 norm3 normSq3 dot3 sub3; congr 1; ring
    have d1 : norm3 u.1 ≤ fourDiam (fourVec0 u) := by
      rw [← hd0]; unfold fourDiam fourVec0
      exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have d2 : norm3 u.2.1 ≤ fourDiam (fourVec0 u) := by
      rw [← hd0]; unfold fourDiam fourVec0
      exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have d3 : norm3 u.2.2 ≤ fourDiam (fourVec0 u) := by
      rw [← hd0]; unfold fourDiam fourVec0
      exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith [hcomp u.1, hcomp u.2.1, hcomp u.2.2]
  -- Define the 9D complex integrand `F9 P p` and prove `‖F9 P p‖ ≤ boundU (pairCoordsDiffFun p)` for all `P ∈ ball2 r_sub`!
  let δ_fn : Vec2 → ℝ := fun P =>
    let w := Real.sqrt (z ^ 2 - normSq2 P)
    let κ := Real.sqrt (m ^ 2 - w ^ 2 / 4)
    κ * dot2 P e / w
  let F9 : Vec2 → (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) → ℂ := fun P p =>
    Complex.exp (Complex.I * ((δ_fn P : ℝ) : ℂ) * ((p.1.2.1 + p.1.2.2 : ℝ) : ℂ)) *
      (Complex.exp ((z : ℂ) * (p.1.1 : ℂ) - Complex.I * ((dot2 P p.2.1 : ℝ) : ℂ) +
        Complex.I * cdot2 (boostKSub m z P e) (ofRealVec2 p.2.2.1) -
        Complex.I * cdot2 (boostKSub m z P e) (ofRealVec2 p.2.2.2)) *
       (Uj_dens (pairCoordsDiffFun p) : ℂ))
  have hF9_norm_le : ∀ P ∈ ball2 r_sub, ∀ p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2),
      ‖F9 P p‖ ≤ boundU (pairCoordsDiffFun p) := by
    intro P hP p
    set u := pairCoordsDiffFun p
    set x := fourVec0 u
    obtain ⟨v, hv_unit, hv_ineq⟩ := hmargin (subthresholdMomentaP m z P e)
      (subthresholdMomentaP_sum_zero m z P e) (hP_close P hP) x
    have hdec := hUj_decay u v hv_unit
    dsimp only at hdec
    have hsum_eq : ∑ i : Fin 4, dot3 (subthresholdMomentaP m z P e i) (x i) =
        dot3 (subthresholdMomentaP m z P e 0) u.1 +
        dot3 (subthresholdMomentaP m z P e 1) u.2.1 +
        dot3 (subthresholdMomentaP m z P e 2) u.2.2 := by
      rw [Fin.sum_univ_four]; simp [x, fourVec0, dot3]
    rw [hsum_eq, subthresholdMomentaP_exponent_match m z P e p] at hv_ineq
    set E_exp : ℝ := z * p.1.1 -
      dot2 (Real.sqrt (m ^ 2 - (Real.sqrt (z ^ 2 - normSq2 P)) ^ 2 / 4) *
          (e.1 + dot2 P e / (Real.sqrt (z ^ 2 - normSq2 P) * (z + Real.sqrt (z ^ 2 - normSq2 P))) * P.1),
        Real.sqrt (m ^ 2 - (Real.sqrt (z ^ 2 - normSq2 P)) ^ 2 / 4) *
          (e.2 + dot2 P e / (Real.sqrt (z ^ 2 - normSq2 P) * (z + Real.sqrt (z ^ 2 - normSq2 P))) * P.2)) p.2.2.1 +
      dot2 (Real.sqrt (m ^ 2 - (Real.sqrt (z ^ 2 - normSq2 P)) ^ 2 / 4) *
          (e.1 + dot2 P e / (Real.sqrt (z ^ 2 - normSq2 P) * (z + Real.sqrt (z ^ 2 - normSq2 P))) * P.1),
        Real.sqrt (m ^ 2 - (Real.sqrt (z ^ 2 - normSq2 P)) ^ 2 / 4) *
          (e.2 + dot2 P e / (Real.sqrt (z ^ 2 - normSq2 P) * (z + Real.sqrt (z ^ 2 - normSq2 P))) * P.2)) p.2.2.2
    have hnorm_eq : ‖F9 P p‖ = Real.exp E_exp * |Uj_dens u| := by
      dsimp only [F9]
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have hre1 : (Complex.I * ((δ_fn P : ℝ) : ℂ) * ((p.1.2.1 + p.1.2.2 : ℝ) : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [hre1, Real.exp_zero, one_mul]
      congr 2
      dsimp only [E_exp]
      unfold cdot2 boostKSub ofRealVec2 dot2
      simp only [Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_sub]
      ring
    rw [hnorm_eq]
    have hd_nn : 0 ≤ fourDiam x := by
      unfold fourDiam; exact le_trans (Real.sqrt_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
    calc Real.exp E_exp * |Uj_dens u|
        ≤ Real.exp E_exp * (C_U * (1 + fourDiam x) ^ 2 *
              Real.exp (-M_src * ((projGaps v x).1 + (projGaps v x).2.2) - 2 * m * (projGaps v x).2.1)) :=
            mul_le_mul_of_nonneg_left hdec (Real.exp_pos _).le
      _ = C_U * ((1 + fourDiam x) ^ 2 *
            Real.exp (E_exp - M_src * ((projGaps v x).1 + (projGaps v x).2.2) - 2 * m * (projGaps v x).2.1)) := by
            rw [show C_U * (1 + fourDiam x) ^ 2 * Real.exp (-M_src * ((projGaps v x).1 + (projGaps v x).2.2) - 2 * m * (projGaps v x).2.1) =
              (C_U * (1 + fourDiam x) ^ 2) * Real.exp (-M_src * ((projGaps v x).1 + (projGaps v x).2.2) - 2 * m * (projGaps v x).2.1) from rfl]
            rw [mul_left_comm (Real.exp E_exp), ← Real.exp_add, mul_assoc]
            congr 3; ring
      _ ≤ C_U * ((1 + fourDiam x) ^ 2 * Real.exp (-η * fourDiam x)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [E_exp]; linarith)) (sq_nonneg _)) hCU.le
      _ ≤ C_U * ((1 + 4 / η) ^ 2 * Real.exp (-(η / 2) * fourDiam x)) :=
            mul_le_mul_of_nonneg_left (hpoly_le (fourDiam x) hd_nn) hCU.le
      _ ≤ boundU u := by
            dsimp only [boundU, C_maj]; rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hl1_le u]))
              (mul_nonneg hCU.le (sq_nonneg _))
  -- Combine on-shell reduction (`sec6_boostKSub_onshell` + `sec6_lsz_double_onshell`), Fubini collapsing
  -- `∫ uv, e^{i δ_fn P (uv.1 + uv.2)} * JSliceEuclidean ... = ∫ p, F9 P p`, and `continuousOn_of_dominated`!
  refine ⟨r_sub, hr_sub_pos, hr_sub_le, ?_, ?_⟩
  · -- Continuity of `P ↦ ∫ p, F9 P p` on `ball2 r_sub` via dominated convergence + continuous prefactor!
    have hF9_int : ∀ P ∈ ball2 r_sub, Integrable (F9 P) volume := by
      intro P hP
      refine hboundP_int.mono' ?_ (ae_of_all _ (hF9_norm_le P hP))
      have hU_m : AEStronglyMeasurable (fun p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) =>
          (Uj_dens (pairCoordsDiffFun p) : ℂ)) volume := by
        have hcongr : (fun p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) => (Uj_dens (pairCoordsDiffFun p) : ℂ)) =
            fun p => (Uj_dens (pairCoordsDiffEquiv p) : ℂ) := by
          ext p; rw [pairCoordsDiffEquiv_apply]
        rw [hcongr]
        exact Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hUj_meas.comp_measurePreserving sec3_pairCoordsDiff_measurePreserving)
      have hphase_c : Continuous (fun p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) =>
          Complex.exp (Complex.I * ((δ_fn P : ℝ) : ℂ) * ((p.1.2.1 + p.1.2.2 : ℝ) : ℂ)) *
          Complex.exp ((z : ℂ) * (p.1.1 : ℂ) - Complex.I * ((dot2 P p.2.1 : ℝ) : ℂ) +
            Complex.I * cdot2 (boostKSub m z P e) (ofRealVec2 p.2.2.1) -
            Complex.I * cdot2 (boostKSub m z P e) (ofRealVec2 p.2.2.2))) := by
        unfold dot2 cdot2 ofRealVec2; fun_prop
      have hrew : F9 P = fun p => (Complex.exp (Complex.I * ((δ_fn P : ℝ) : ℂ) * ((p.1.2.1 + p.1.2.2 : ℝ) : ℂ)) *
          Complex.exp ((z : ℂ) * (p.1.1 : ℂ) - Complex.I * ((dot2 P p.2.1 : ℝ) : ℂ) +
            Complex.I * cdot2 (boostKSub m z P e) (ofRealVec2 p.2.2.1) -
            Complex.I * cdot2 (boostKSub m z P e) (ofRealVec2 p.2.2.2))) *
          (Uj_dens (pairCoordsDiffFun p) : ℂ) := by ext p; dsimp only [F9]; ring
      rw [hrew]; exact hphase_c.aestronglyMeasurable.mul hU_m
    have hF9_eq_iter : ∀ P ∈ ball2 r_sub,
        (∫ uv : ℝ × ℝ, Complex.exp (Complex.I * ((δ_fn P : ℝ) : ℂ) * (uv.1 : ℂ) +
            Complex.I * ((δ_fn P : ℝ) : ℂ) * (uv.2 : ℂ)) *
          JSliceEuclidean z P (boostKSub m z P e) (boostKSub m z P e) Uj_dens uv.1 uv.2) =
        ∫ p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2), F9 P p := by
      intro P hP
      rw [integral_vec9_iter_uv (F9 P) (hF9_int P hP)]
      refine integral_congr_ae (ae_of_all _ fun uv => ?_)
      dsimp only [JSliceEuclidean, F9]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun T => ?_)
      dsimp only; rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      dsimp only; rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only; rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y' => ?_)
      dsimp only
      have hexp : Complex.exp (Complex.I * ((δ_fn P : ℝ) : ℂ) * (uv.1 : ℂ) +
          Complex.I * ((δ_fn P : ℝ) : ℂ) * (uv.2 : ℂ)) =
          Complex.exp (Complex.I * ((δ_fn P : ℝ) : ℂ) * ((uv.1 + uv.2 : ℝ) : ℂ)) := by
        congr 1; push_cast; ring
      rw [hexp]
    have hcont_int : ContinuousOn (fun P : Vec2 => ∫ p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2), F9 P p) (ball2 r_sub) := by
      refine continuousOn_of_dominated (fun P hP => (hF9_int P hP).aestronglyMeasurable)
        (fun P hP => ae_of_all _ (hF9_norm_le P hP)) hboundP_int (ae_of_all _ fun p => ?_)
      -- Continuity of `P ↦ F9 P p` on `ball2 r_sub`!
      have hball_nz : ∀ P ∈ ball2 r_sub, Real.sqrt (z ^ 2 - normSq2 P) ≠ 0 := fun P hP => by
        have hlt := hP_lt_z P hP
        have hsq : normSq2 P < z ^ 2 := by
          have hnn : 0 ≤ normSq2 P := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
          have h := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          dsimp only [norm2] at h; rwa [Real.sq_sqrt hnn] at h
        exact (Real.sqrt_pos.mpr (by linarith)).ne'
      have hδ_cont : ContinuousOn δ_fn (ball2 r_sub) := by
        dsimp only [δ_fn]
        refine ContinuousOn.div ?_ (by unfold normSq2 dot2; fun_prop) hball_nz
        unfold normSq2 dot2; fun_prop
      have hk_cont : ContinuousOn (fun P : Vec2 => boostKSub m z P e) (ball2 r_sub) := by
        unfold boostKSub
        have hc_cont : ContinuousOn (fun P : Vec2 =>
            dot2 P e / (Real.sqrt (z ^ 2 - normSq2 P) * (z + Real.sqrt (z ^ 2 - normSq2 P)))) (ball2 r_sub) := by
          refine ContinuousOn.div (by unfold dot2; fun_prop)
            ((by unfold normSq2 dot2; fun_prop : ContinuousOn (fun P : Vec2 => Real.sqrt (z ^ 2 - normSq2 P)) (ball2 r_sub)).mul
             (continuousOn_const.add (by unfold normSq2 dot2; fun_prop))) (fun P hP => ?_)
          exact mul_ne_zero (hball_nz P hP) (by linarith [Real.sqrt_nonneg (z ^ 2 - normSq2 P)])
        refine ContinuousOn.prodMk ?_ ?_
        · exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (by unfold normSq2 dot2; fun_prop))).mul
            (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.add (hc_cont.mul continuousOn_fst)))
        · exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (by unfold normSq2 dot2; fun_prop))).mul
            (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.add (hc_cont.mul continuousOn_snd)))
      dsimp only [F9]
      refine (Complex.continuous_exp.comp_continuousOn ((continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn hδ_cont)).mul continuousOn_const)).mul ?_
      refine (Complex.continuous_exp.comp_continuousOn ?_).mul continuousOn_const
      refine ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (by unfold dot2; fun_prop)))).add
        (continuousOn_const.mul (((continuous_fst.comp_continuousOn hk_cont).mul continuousOn_const).add
          ((continuous_snd.comp_continuousOn hk_cont).mul continuousOn_const)))).sub
        (continuousOn_const.mul (((continuous_fst.comp_continuousOn hk_cont).mul continuousOn_const).add
          ((continuous_snd.comp_continuousOn hk_cont).mul continuousOn_const)))
    have hpref_cont : ContinuousOn (fun P : Vec2 =>
        Complex.exp (-(Complex.I * ((δ_fn P : ℝ) : ℂ)) * (s : ℂ) -
          (Complex.I * ((δ_fn P : ℝ) : ℂ)) * (s' : ℂ)) /
        (16 * (((z / 2 : ℝ) : ℂ) + Complex.I * ((δ_fn P : ℝ) : ℂ)) *
          (((z / 2 : ℝ) : ℂ) - Complex.I * ((δ_fn P : ℝ) : ℂ)) *
          (((z / 2 : ℝ) : ℂ) + Complex.I * ((δ_fn P : ℝ) : ℂ)) *
          (((z / 2 : ℝ) : ℂ) - Complex.I * ((δ_fn P : ℝ) : ℂ)))) (ball2 r_sub) := by
      have hball_nz : ∀ P ∈ ball2 r_sub, Real.sqrt (z ^ 2 - normSq2 P) ≠ 0 := fun P hP => by
        have hlt := hP_lt_z P hP
        have hsq : normSq2 P < z ^ 2 := by
          have hnn : 0 ≤ normSq2 P := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
          have h := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          dsimp only [norm2] at h; rwa [Real.sq_sqrt hnn] at h
        exact (Real.sqrt_pos.mpr (by linarith)).ne'
      have hδ_cont : ContinuousOn δ_fn (ball2 r_sub) := by
        dsimp only [δ_fn]
        refine ContinuousOn.div (by unfold normSq2 dot2; fun_prop) (by unfold normSq2 dot2; fun_prop) hball_nz
      have hδC := Complex.continuous_ofReal.comp_continuousOn hδ_cont
      refine ContinuousOn.div ?_ ?_ (fun P _ => ?_)
      · exact Complex.continuous_exp.comp_continuousOn
          (((continuousOn_const.mul hδC).neg.mul continuousOn_const).sub
           ((continuousOn_const.mul hδC).mul continuousOn_const))
      · exact ((((continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul hδC))).mul
          (continuousOn_const.sub (continuousOn_const.mul hδC))).mul
          (continuousOn_const.add (continuousOn_const.mul hδC))).mul
          (continuousOn_const.sub (continuousOn_const.mul hδC)))
      · have hp : ((z / 2 : ℝ) : ℂ) + Complex.I * ((δ_fn P : ℝ) : ℂ) ≠ 0 := fun h0 => by
          have hre := congrArg Complex.re h0; simp at hre; linarith
        have hm' : ((z / 2 : ℝ) : ℂ) - Complex.I * ((δ_fn P : ℝ) : ℂ) ≠ 0 := fun h0 => by
          have hre := congrArg Complex.re h0; simp at hre; linarith
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) hm') hp) hm'
    refine (hpref_cont.mul hcont_int).congr fun P hP => ?_
    have hon := sec6_boostKSub_onshell m z P e hm hz0 hz2m (hP_lt_z P hP) he
    dsimp only at hon
    have hlsz := sec6_lsz_double_onshell (z : ℂ)
      (comegaPlus m P (boostKSub m z P e)) (comegaMinus m P (boostKSub m z P e))
      (comegaPlus m P (boostKSub m z P e)) (comegaMinus m P (boostKSub m z P e))
      s s' (fun u v => JSliceEuclidean z P (boostKSub m z P e) (boostKSub m z P e) Uj_dens u v)
      hon.2.2.1.symm hon.2.2.1.symm
    unfold lszDoubleADensity
    rw [hlsz, hon.1, hon.2.1]
    have hδ_eq : (((z / 2 : ℝ) : ℂ) + Complex.I * ((δ_fn P : ℝ) : ℂ) -
        (((z / 2 : ℝ) : ℂ) - Complex.I * ((δ_fn P : ℝ) : ℂ))) / 2 =
        Complex.I * ((δ_fn P : ℝ) : ℂ) := by ring
    dsimp only [δ_fn] at hδ_eq ⊢
    rw [hδ_eq]
    congr 1
    exact hF9_eq_iter P hP
  · -- Evaluation at `P = (0, 0)`!
    rw [sec6_boostKSub_at_zero m z e hz0]
    have hp0 := sec6_lsz_subthreshold_p0 m z e s s'
      (fun u v => JSliceEuclidean z (0, 0) (boostKSubthreshold m z e) (boostKSubthreshold m z e) Uj_dens u v)
      hm hz0 hz2m he
    dsimp only at hp0
    unfold lszDoubleADensity
    rw [hp0.2.2.2]
    have hcongr : (∫ uv : ℝ × ℝ,
        JSliceEuclidean z (0, 0) (boostKSubthreshold m z e) (boostKSubthreshold m z e) Uj_dens uv.1 uv.2) =
        ∫ uv : ℝ × ℝ, (JSliceSubthreshold m z e Uj_dens uv.1 uv.2 : ℂ) :=
      integral_congr_ae (ae_of_all _ fun uv => sec6_JSliceEuclidean_at_zero m z e Uj_dens uv.1 uv.2)
    have hUj_int := sec4_Uj_dens_integrable m M_src C_U hm hM hCU Uj_dens hUj_meas hUj_decay z e hz0 hz2m he
    have hprod_c := (sec3_prod_intJ_complex_eq_LqUj m z e Uj_dens hUj_int).2
    have hintJ_eq := sec3_intJ_eq_LqUj m z e Uj_dens
    rw [hcongr, hprod_c, ← hintJ_eq]

end

end IsingNontrivialScattering.Proofs
