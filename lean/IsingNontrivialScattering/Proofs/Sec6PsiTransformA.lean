-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec4AmputationAndLattice
public import IsingNontrivialScattering.Proofs.Sec4Group678Bridge
public import IsingNontrivialScattering.Proofs.Sec6FourSymbolInversion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.1 (Lemma 6.1, part A): `ψ` Kernel, Tested Four-Point Function, and Relative-Time KG Identity

1. Defines `psiKernel`, `Upsi_dens`, and `FVal` (exact form of Lemma 6.1).
2. Proves Clause (a): `ursell4` of the tested field `ψ` at any four points `x : Fin 4 → Vec3`
   equals `Upsi_dens (x 0 - x 3, x 1 - x 3, x 2 - x 3)`.
3. Proves the spatial Fourier transform and relative-time convolution identities
   `kgPairOp z ω₁ ω₂ (pairAlpha z Â_ψ(·, p₁) Â_ψ(·, p₂)) = pairAlpha z Â_j(·, p₁) Â_j(·, p₂)`
   (and the primed version via time-reversal `pairAlpha'_eq_pairAlpha`), plus smooth compact support
   and uniform-in-momentum `L¹` bounds. -/

/-- Kernel of `ψ = b * Q(-Δ)φ`. `ampKernel` is `(m² - Δ)` applied to it. -/
abbrev psiKernel (S : FourCurrentSystem) : Vec3 → ℝ := S.psiKernel

/-- Connected four-point density of `ψ` smeared against `S.D_dens`. -/
abbrev Upsi_dens (S : FourCurrentSystem) (u : Vec3 × Vec3 × Vec3) : ℝ := S.Upsi_dens u

/-- The same Laplace–Fourier transform as `FixedDiskSystem.JVal`, with `ψ` in place of `j`. -/
abbrev FVal (S : FixedDiskSystem) (z : ℂ) (P : Vec2) (s : ℝ) (k : CVec2) (s' : ℝ) (k' : CVec2) : ℂ :=
  S.FVal z P s k s' k'

/-! #### 1. Smoothness and compact support of `filterOpList` and `psiKernel` -/

private lemma partial3_smooth_compact_psi (f : Vec3 → ℝ) (hf_sm : ContDiff ℝ ∞ f)
    (hf_supp : HasCompactSupport f) :
    (ContDiff ℝ ∞ (partial3_1 f) ∧ HasCompactSupport (partial3_1 f)) ∧
    (ContDiff ℝ ∞ (partial3_2 f) ∧ HasCompactSupport (partial3_2 f)) ∧
    (ContDiff ℝ ∞ (partial3_3 f) ∧ HasCompactSupport (partial3_3 f)) := by
  have h1 : partial3_1 f = fun x => fderiv ℝ f x (1, 0, 0) := by
    ext ⟨a, b, c⟩; unfold partial3_1
    have hline : HasDerivAt (fun s : ℝ => (s, b, c)) (1, 0, 0) a :=
      (hasDerivAt_id a).prodMk ((hasDerivAt_const a b).prodMk (hasDerivAt_const a c))
    exact ((hf_sm.differentiable (by simp) (a, b, c)).hasFDerivAt.comp_hasDerivAt a hline).deriv
  have h2 : partial3_2 f = fun x => fderiv ℝ f x (0, 1, 0) := by
    ext ⟨a, b, c⟩; unfold partial3_2
    have hline : HasDerivAt (fun s : ℝ => (a, s, c)) (0, 1, 0) b :=
      (hasDerivAt_const b a).prodMk ((hasDerivAt_id b).prodMk (hasDerivAt_const b c))
    exact ((hf_sm.differentiable (by simp) (a, b, c)).hasFDerivAt.comp_hasDerivAt b hline).deriv
  have h3 : partial3_3 f = fun x => fderiv ℝ f x (0, 0, 1) := by
    ext ⟨a, b, c⟩; unfold partial3_3
    have hline : HasDerivAt (fun s : ℝ => (a, b, s)) (0, 0, 1) c :=
      (hasDerivAt_const c a).prodMk ((hasDerivAt_const c b).prodMk (hasDerivAt_id c))
    exact ((hf_sm.differentiable (by simp) (a, b, c)).hasFDerivAt.comp_hasDerivAt c hline).deriv
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf_sm.fderiv_right (by simp)
  have hsupp_fd : ∀ v : Vec3, HasCompactSupport (fun x => fderiv ℝ f x v) := fun v => by
    refine HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact fun x hx => ?_
    by_contra hmem
    have h0 : f =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen (tsupport f)ᶜ := isClosed_tsupport f |>.isOpen_compl
      filter_upwards [hopen.mem_nhds hmem] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hf0 : fderiv ℝ f x = 0 := by rw [h0.fderiv_eq]; simp
    exact hx (by simp [hf0])
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [h1]; exact hfd.clm_apply contDiff_const
  · rw [h1]; exact hsupp_fd (1, 0, 0)
  · rw [h2]; exact hfd.clm_apply contDiff_const
  · rw [h2]; exact hsupp_fd (0, 1, 0)
  · rw [h3]; exact hfd.clm_apply contDiff_const
  · rw [h3]; exact hsupp_fd (0, 0, 1)

private lemma lap3_smooth_compact_psi (f : Vec3 → ℝ) (hf_sm : ContDiff ℝ ∞ f)
    (hf_supp : HasCompactSupport f) :
    ContDiff ℝ ∞ (lap3 f) ∧ HasCompactSupport (lap3 f) := by
  obtain ⟨⟨h1s, h1c⟩, ⟨h2s, h2c⟩, ⟨h3s, h3c⟩⟩ := partial3_smooth_compact_psi f hf_sm hf_supp
  obtain ⟨⟨h11s, h11c⟩, -, -⟩ := partial3_smooth_compact_psi _ h1s h1c
  obtain ⟨-, ⟨h22s, h22c⟩, -⟩ := partial3_smooth_compact_psi _ h2s h2c
  obtain ⟨-, -, ⟨h33s, h33c⟩⟩ := partial3_smooth_compact_psi _ h3s h3c
  exact ⟨(h11s.add h22s).add h33s, (h11c.add h22c).add h33c⟩

theorem filterOpList_smooth_compact (m : ℝ) (ls : List ℝ) (b : Vec3 → ℝ)
    (hb_sm : ContDiff ℝ ∞ b) (hb_supp : HasCompactSupport b) :
    ContDiff ℝ ∞ (filterOpList m ls b) ∧ HasCompactSupport (filterOpList m ls b) := by
  induction ls with
  | nil => exact ⟨hb_sm, hb_supp⟩
  | cons l tl ih =>
    obtain ⟨hsm, hsupp⟩ := ih
    obtain ⟨hlsm, hlsupp⟩ := lap3_smooth_compact_psi _ hsm hsupp
    have hrew : filterOpList m (l :: tl) b = fun x =>
        (l ^ 2 - m ^ 2)⁻¹ * (-lap3 (filterOpList m tl b) x + l ^ 2 * filterOpList m tl b x) :=
      funext fun x => by simp only [filterOpList, filterStepOp]; ring
    rw [hrew]
    exact ⟨contDiff_const.mul (hlsm.neg.add (contDiff_const.mul hsm)),
      (hlsupp.neg.add (hsupp.mul_left)).mul_left⟩

theorem psiKernel_smooth_compact (S : FourCurrentSystem) :
    ContDiff ℝ ∞ (psiKernel S) ∧ HasCompactSupport (psiKernel S) :=
  filterOpList_smooth_compact S.m S.oddMasses.toList S.b S.hb_sm S.hb_supp

/-! #### 2. Clause (a): Connected four-point function of `ψ` equals `Upsi_dens` -/

private lemma measurePreserving_sub3_psi (a : Vec3) :
    MeasurePreserving (sub3 a) (volume : Measure Vec3) volume :=
  have hreal : ∀ c : ℝ, MeasurePreserving (fun t : ℝ => c - t) volume volume :=
    fun c => Measure.measurePreserving_sub_left volume c
  (hreal a.1).prod ((hreal a.2.1).prod (hreal a.2.2))

/-- General tested-field four-point identity from `μ_D = volume.withDensity (ofReal ∘ D_dens)`:
for ANY smooth compactly supported kernel `K : Vec3 → ℝ` and ANY four points `x : Fin 4 → Vec3`,
`ursell4 P (fun i ω => φ (fun y => K (sub3 (x i) y)) ω) = smearedUrsell4 K D_dens (x 0 - x 3, x 1 - x 3, x 2 - x 3)`. -/
theorem sec6_tested_ursell4_general_kernel
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K : Vec3 → ℝ) (hK_sm : ContDiff ℝ ∞ K) (hK_supp : HasCompactSupport K)
    (μ_D : Measure (Vec3 × Vec3 × Vec3)) [IsLocallyFiniteMeasure μ_D]
    (hμD_ac : μ_D = volume.withDensity (fun u => ENNReal.ofReal (μ_D.rnDeriv volume u).toReal))
    (φ : (Vec3 → ℝ) → Ω → ℝ)
    (hD_def_mu : ∀ f : Fin 4 → Vec3 → ℝ,
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) →
      ursell4 P (fun i w => φ (f i) w) =
        -(2 : ℝ) * ∫ x4 : Vec3, ∫ u : Vec3 × Vec3 × Vec3,
          f 0 (add3 u.1 x4) * f 1 (add3 u.2.1 x4) * f 2 (add3 u.2.2 x4) * f 3 x4 ∂μ_D)
    (x : Fin 4 → Vec3) :
    let D_dens : Vec3 × Vec3 × Vec3 → ℝ := fun u => (μ_D.rnDeriv volume u).toReal
    ursell4 P (fun i w => φ (fun y => K (sub3 (x i) y)) w) =
      smearedUrsell4 K D_dens (sub3 (x 0) (x 3), sub3 (x 1) (x 3), sub3 (x 2) (x 3)) := by
  intro D_dens
  let f : Fin 4 → Vec3 → ℝ := fun i y => K (sub3 (x i) y)
  have hf : ∀ i : Fin 4, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) := fun i =>
    ⟨hK_sm.comp (contDiff_const.sub contDiff_id),
      hK_supp.comp_homeomorph (Homeomorph.subLeft (x i))⟩
  have hD_meas : Measurable D_dens := (Measure.measurable_rnDeriv μ_D volume).ennreal_toReal
  have hD_nn : ∀ u, 0 ≤ D_dens u := fun _ => ENNReal.toReal_nonneg
  -- Step 1: Convert `μ_D` integral to Lebesgue `D_dens` integral on compact support
  have hsupp_R : ∃ R : ℝ, 0 < R ∧ ∀ i : Fin 4, ∀ z : Vec3, z ∉ cube3 R → f i z = 0 := by
    have hone : ∀ i : Fin 4, ∃ R : ℝ, 0 < R ∧ ∀ z : Vec3, z ∉ cube3 R → f i z = 0 := by
      intro i
      obtain ⟨C, hC⟩ := (hf i).2.isCompact.isBounded.subset_closedBall (0 : Vec3)
      refine ⟨max C 1, by positivity, fun z hz => image_eq_zero_of_notMem_tsupport fun hmem => hz ?_⟩
      have hd : dist z (0 : Vec3) ≤ max C 1 :=
        le_trans (by simpa [Metric.mem_closedBall] using hC hmem) (le_max_left _ _)
      rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff] at hd
      simp only [cube3, Set.mem_prod, Set.mem_Icc, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero] at hd ⊢
      exact ⟨abs_le.mp hd.1, abs_le.mp hd.2.1, abs_le.mp hd.2.2⟩
    choose Rf hRf_pos hRf_zero using hone
    let R := max (max (Rf 0) (Rf 1)) (max (Rf 2) (Rf 3))
    refine ⟨R, lt_of_lt_of_le (hRf_pos 0) (le_trans (le_max_left _ _) (le_max_left _ _)), fun i z hz => ?_⟩
    have hle : Rf i ≤ R := by
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    exact hRf_zero i z fun hmem => hz (by
      simp only [cube3, Set.mem_prod, Set.mem_Icc] at hmem ⊢
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
  obtain ⟨R, hR_pos, hf_zero⟩ := hsupp_R
  have hbd_B : ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Fin 4, ∀ z : Vec3, |f i z| ≤ B := by
    have hcomp : IsCompact (cube3 R) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hone : ∀ i : Fin 4, ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Vec3, |f i z| ≤ B := fun i => by
      obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn (hf i).1.continuous.continuousOn
      refine ⟨max B 0, le_max_right _ _, fun z => ?_⟩
      by_cases hz : z ∈ cube3 R
      · exact le_trans (by simpa [Real.norm_eq_abs] using hB z hz) (le_max_left _ _)
      · rw [hf_zero i z hz, abs_zero]; exact le_max_right _ _
    choose Bf hBf_nn hBf using hone
    let B := max (max (Bf 0) (Bf 1)) (max (Bf 2) (Bf 3))
    refine ⟨B, le_trans (hBf_nn 0) (le_trans (le_max_left _ _) (le_max_left _ _)), fun i z => le_trans (hBf i z) ?_⟩
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨B, hB_nn, hf_bd⟩ := hbd_B
  have hQ2R_fin : μ_D (cube3 (2 * R) ×ˢ (cube3 (2 * R) ×ˢ cube3 (2 * R))) < ⊤ :=
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
      ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))).measure_lt_top
  have hD_int_2R : IntegrableOn D_dens (cube3 (2 * R) ×ˢ (cube3 (2 * R) ×ˢ cube3 (2 * R))) volume := by
    have hmeas_set : MeasurableSet (cube3 (2 * R) ×ˢ (cube3 (2 * R) ×ˢ cube3 (2 * R))) :=
      (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)).prod
        ((measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)).prod
          (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)))
    refine ⟨hD_meas.aestronglyMeasurable, ?_⟩
    have hlt : ∫⁻ u in cube3 (2 * R) ×ˢ (cube3 (2 * R) ×ˢ cube3 (2 * R)), ENNReal.ofReal (D_dens u) ∂volume < ⊤ := by
      have h1 := withDensity_apply (fun u => ENNReal.ofReal (D_dens u)) hmeas_set (μ := volume)
      rw [← hμD_ac] at h1
      rwa [← h1]
    exact lt_of_le_of_lt (lintegral_mono fun u => by rw [← ofReal_norm, Real.norm_of_nonneg (hD_nn u)]) hlt
  have hprod_int : Integrable (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
      D_dens p.1 * (f 0 (add3 p.1.1 p.2) * f 1 (add3 p.1.2.1 p.2) * f 2 (add3 p.1.2.2 p.2) * f 3 p.2)) volume := by
    let S_u := cube3 (2 * R) ×ˢ (cube3 (2 * R) ×ˢ cube3 (2 * R))
    have hSu_m : MeasurableSet S_u :=
      (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)).prod
        ((measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)).prod
          (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)))
    have hQR_m : MeasurableSet (cube3 R) := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
    have hdom_u : Integrable (S_u.indicator (fun u => B ^ 4 * D_dens u)) volume :=
      (integrable_indicator_iff hSu_m).mpr (hD_int_2R.const_mul (B ^ 4))
    have hdom_x : Integrable ((cube3 R).indicator (fun _ : Vec3 => (1 : ℝ))) volume :=
      (integrable_indicator_iff hQR_m).mpr (integrableOn_const
        ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).measure_lt_top.ne))
    have hdom : Integrable (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
        S_u.indicator (fun u => B ^ 4 * D_dens u) p.1 * (cube3 R).indicator (fun _ => (1 : ℝ)) p.2) volume :=
      hdom_u.mul_prod hdom_x
    have hfm : Measurable (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
        D_dens p.1 * (f 0 (add3 p.1.1 p.2) * f 1 (add3 p.1.2.1 p.2) * f 2 (add3 p.1.2.2 p.2) * f 3 p.2)) := by
      have hadd : ∀ (g : (Vec3 × Vec3 × Vec3) × Vec3 → Vec3), Measurable g →
          Measurable (fun p => add3 (g p) p.2) := fun g hg => by
        unfold add3
        exact (hg.fst.add measurable_snd.fst).prodMk
          ((hg.snd.fst.add measurable_snd.snd.fst).prodMk (hg.snd.snd.add measurable_snd.snd.snd))
      have h0 := (hf 0).1.continuous.measurable.comp (hadd (fun p => p.1.1) measurable_fst.fst)
      have h1 := (hf 1).1.continuous.measurable.comp (hadd (fun p => p.1.2.1) measurable_fst.snd.fst)
      have h2 := (hf 2).1.continuous.measurable.comp (hadd (fun p => p.1.2.2) measurable_fst.snd.snd)
      have h3 : Measurable (fun p : (Vec3 × Vec3 × Vec3) × Vec3 => f 3 p.2) :=
        (hf 3).1.continuous.measurable.comp measurable_snd
      exact (hD_meas.comp measurable_fst).mul (((h0.mul h1).mul h2).mul h3)
    refine hdom.mono' hfm.aestronglyMeasurable (Eventually.of_forall fun ⟨u, x4⟩ => ?_)
    by_cases hx4 : x4 ∈ cube3 R
    · by_cases hu : u ∈ S_u
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hx4, mul_one,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hD_nn u)]
        calc D_dens u * (|f 0 (add3 u.1 x4)| * |f 1 (add3 u.2.1 x4)| * |f 2 (add3 u.2.2 x4)| * |f 3 x4|)
            ≤ D_dens u * (B * B * B * B) := by gcongr; exact hf_bd 0 _; exact hf_bd 1 _; exact hf_bd 2 _; exact hf_bd 3 _
          _ = B ^ 4 * D_dens u := by ring
      · have hzero : f 0 (add3 u.1 x4) * f 1 (add3 u.2.1 x4) * f 2 (add3 u.2.2 x4) = 0 := by
          have hmem_add : ∀ a : Vec3, add3 a x4 ∈ cube3 R → a ∈ cube3 (2 * R) := fun a ha => by
            simp only [cube3, add3, Set.mem_prod, Set.mem_Icc] at ha hx4 ⊢
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          by_cases h0 : add3 u.1 x4 ∈ cube3 R
          · by_cases h1 : add3 u.2.1 x4 ∈ cube3 R
            · by_cases h2 : add3 u.2.2 x4 ∈ cube3 R
              · exact False.elim (hu ⟨hmem_add u.1 h0, hmem_add u.2.1 h1, hmem_add u.2.2 h2⟩)
              · rw [hf_zero 2 _ h2, mul_zero]
            · rw [hf_zero 1 _ h1, mul_zero, zero_mul]
          · rw [hf_zero 0 _ h0, zero_mul, zero_mul]
        rw [hzero, zero_mul, mul_zero, norm_zero]
        exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    · rw [hf_zero 3 x4 hx4, mul_zero, mul_zero, norm_zero]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  -- Step 2: Evaluate `hD_def_mu` and change variables `z ↦ (x 0 - y 0, x 1 - y 1, x 2 - y 2, x 3 - y 3)`
  rw [hD_def_mu f hf]
  have hinner : ∀ x4 : Vec3,
      (∫ u : Vec3 × Vec3 × Vec3,
        f 0 (add3 u.1 x4) * f 1 (add3 u.2.1 x4) * f 2 (add3 u.2.2 x4) * f 3 x4 ∂μ_D) =
      ∫ u : Vec3 × Vec3 × Vec3,
        D_dens u * (f 0 (add3 u.1 x4) * f 1 (add3 u.2.1 x4) * f 2 (add3 u.2.2 x4) * f 3 x4) := fun x4 => by
    conv_lhs => rw [hμD_ac]
    rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun u => ENNReal.ofReal (μ_D.rnDeriv volume u).toReal) from ENNReal.measurable_ofReal.comp hD_meas)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [D_dens]
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, smul_eq_mul]
  simp_rw [hinner]
  have hprod_eq : (∫ x4 : Vec3, ∫ u : Vec3 × Vec3 × Vec3,
      D_dens u * (f 0 (add3 u.1 x4) * f 1 (add3 u.2.1 x4) * f 2 (add3 u.2.2 x4) * f 3 x4)) =
      ∫ p : (Vec3 × Vec3 × Vec3) × Vec3,
        D_dens p.1 * (f 0 (add3 p.1.1 p.2) * f 1 (add3 p.1.2.1 p.2) * f 2 (add3 p.1.2.2 p.2) * f 3 p.2) := by
    symm; rw [Measure.volume_eq_prod, integral_prod_symm _ hprod_int]
  rw [hprod_eq]
  -- Measure-preserving map `z = (z0, z1, z2, z3) ↦ ((z0 - z3, z1 - z3, z2 - z3), z3)`
  let sh : (Vec3 × Vec3 × Vec3 × Vec3) ≃ᵐ ((Vec3 × Vec3 × Vec3) × Vec3) :=
    { toFun := fun z => ((sub3 z.1 z.2.2.2, sub3 z.2.1 z.2.2.2, sub3 z.2.2.1 z.2.2.2), z.2.2.2)
      invFun := fun p => (add3 p.1.1 p.2, add3 p.1.2.1 p.2, add3 p.1.2.2 p.2, p.2)
      left_inv := fun ⟨a, b, c, d⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
      right_inv := fun ⟨⟨a, b, c⟩, d⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
      measurable_toFun := by
        change Measurable (fun z : Vec3 × Vec3 × Vec3 × Vec3 =>
          (((z.1.1 - z.2.2.2.1, z.1.2.1 - z.2.2.2.2.1, z.1.2.2 - z.2.2.2.2.2),
            (z.2.1.1 - z.2.2.2.1, z.2.1.2.1 - z.2.2.2.2.1, z.2.1.2.2 - z.2.2.2.2.2),
            (z.2.2.1.1 - z.2.2.2.1, z.2.2.1.2.1 - z.2.2.2.2.1, z.2.2.1.2.2 - z.2.2.2.2.2)), z.2.2.2)); fun_prop
      measurable_invFun := by
        change Measurable (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
          ((p.1.1.1 + p.2.1, p.1.1.2.1 + p.2.2.1, p.1.1.2.2 + p.2.2.2),
           (p.1.2.1.1 + p.2.1, p.1.2.1.2.1 + p.2.2.1, p.1.2.1.2.2 + p.2.2.2),
           (p.1.2.2.1 + p.2.1, p.1.2.2.2.1 + p.2.2.1, p.1.2.2.2.2 + p.2.2.2), p.2)); fun_prop }
  have hmp_sh : MeasurePreserving sh volume volume := by
    have hmp_sub : ∀ d : Vec3, MeasurePreserving (fun a : Vec3 => sub3 a d) volume volume := fun d => by
      have h1 := measurePreserving_sub_right (volume : Measure ℝ) d.1
      have h2 := measurePreserving_sub_right (volume : Measure ℝ) d.2.1
      have h3 := measurePreserving_sub_right (volume : Measure ℝ) d.2.2
      have hp : MeasurePreserving (Prod.map (fun a : ℝ => a - d.1)
          (Prod.map (fun a : ℝ => a - d.2.1) (fun a : ℝ => a - d.2.2))) volume volume := by
        simpa only [Measure.volume_eq_prod] using h1.prod (h2.prod h3)
      have heq : (fun a : Vec3 => sub3 a d) =
          Prod.map (fun a : ℝ => a - d.1) (Prod.map (fun a : ℝ => a - d.2.1) (fun a : ℝ => a - d.2.2)) := by
        ext ⟨_, _, _⟩ <;> rfl
      rwa [heq]
    let split4 : (Vec3 × Vec3 × Vec3 × Vec3) ≃ᵐ ((Vec3 × Vec3 × Vec3) × Vec3) :=
      { toFun := fun z => ((z.1, z.2.1, z.2.2.1), z.2.2.2)
        invFun := fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        measurable_toFun := (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)).prodMk measurable_snd.snd.snd
        measurable_invFun := measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd)) }
    have hmp_split4 : MeasurePreserving split4 volume volume :=
      (((measurePreserving_prodAssoc volume volume volume).prod (MeasurePreserving.id volume)).comp
        (((measurePreserving_prodAssoc (volume.prod volume) volume volume).symm).comp
          (measurePreserving_prodAssoc volume volume (volume.prod volume)).symm))
    let sh3 : ((Vec3 × Vec3 × Vec3) × Vec3) ≃ᵐ ((Vec3 × Vec3 × Vec3) × Vec3) :=
      { toFun := fun p => ((sub3 p.1.1 p.2, sub3 p.1.2.1 p.2, sub3 p.1.2.2 p.2), p.2)
        invFun := fun p => ((add3 p.1.1 p.2, add3 p.1.2.1 p.2, add3 p.1.2.2 p.2), p.2)
        left_inv := fun ⟨⟨a, b, c⟩, d⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
        right_inv := fun ⟨⟨a, b, c⟩, d⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
        measurable_toFun := by
          change Measurable (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
            (((p.1.1.1 - p.2.1, p.1.1.2.1 - p.2.2.1, p.1.1.2.2 - p.2.2.2),
              (p.1.2.1.1 - p.2.1, p.1.2.1.2.1 - p.2.2.1, p.1.2.1.2.2 - p.2.2.2),
              (p.1.2.2.1 - p.2.1, p.1.2.2.2.1 - p.2.2.1, p.1.2.2.2.2 - p.2.2.2)), p.2)); fun_prop
        measurable_invFun := by
          change Measurable (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
            (((p.1.1.1 + p.2.1, p.1.1.2.1 + p.2.2.1, p.1.1.2.2 + p.2.2.2),
              (p.1.2.1.1 + p.2.1, p.1.2.1.2.1 + p.2.2.1, p.1.2.1.2.2 + p.2.2.2),
              (p.1.2.2.1 + p.2.1, p.1.2.2.2.1 + p.2.2.1, p.1.2.2.2.2 + p.2.2.2)), p.2)); fun_prop }
    have hmp_sh3 : MeasurePreserving sh3 volume volume := by
      refine ⟨sh3.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply sh3.measurable hs, Measure.volume_eq_prod,
        Measure.prod_apply_symm (sh3.measurable hs), Measure.prod_apply_symm hs]
      refine lintegral_congr fun x4 => ?_
      have hmp9 : MeasurePreserving (fun u : Vec3 × Vec3 × Vec3 => (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4)) volume volume := by
        have hp := (hmp_sub x4).prod ((hmp_sub x4).prod (hmp_sub x4))
        have heq : (fun u : Vec3 × Vec3 × Vec3 => (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4)) =
            Prod.map (fun a => sub3 a x4) (Prod.map (fun b => sub3 b x4) (fun c => sub3 c x4)) := by
          ext ⟨_, _, _⟩ <;> rfl
        rwa [heq]
      exact hmp9.measure_preimage (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
    exact hmp_sh3.comp hmp_split4
  rw [← hmp_sh.integral_comp sh.measurableEmbedding]
  -- Now reflect `z_i = sub3 (x i) y_i`
  have hpres_ref : MeasurePreserving
      (fun y : Vec3 × Vec3 × Vec3 × Vec3 => (sub3 (x 0) y.1, sub3 (x 1) y.2.1, sub3 (x 2) y.2.2.1, sub3 (x 3) y.2.2.2))
      volume volume :=
    (measurePreserving_sub3_psi (x 0)).prod ((measurePreserving_sub3_psi (x 1)).prod
      ((measurePreserving_sub3_psi (x 2)).prod (measurePreserving_sub3_psi (x 3))))
  have hemb_ref : MeasurableEmbedding
      (fun y : Vec3 × Vec3 × Vec3 × Vec3 => (sub3 (x 0) y.1, sub3 (x 1) y.2.1, sub3 (x 2) y.2.2.1, sub3 (x 3) y.2.2.2)) :=
    (Homeomorph.subLeft (x 0)).measurableEmbedding.prodMap ((Homeomorph.subLeft (x 1)).measurableEmbedding.prodMap
      ((Homeomorph.subLeft (x 2)).measurableEmbedding.prodMap (Homeomorph.subLeft (x 3)).measurableEmbedding))
  rw [← hpres_ref.integral_comp hemb_ref]
  unfold smearedUrsell4
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hinv : ∀ a b : Vec3, sub3 a (sub3 a b) = b := fun a b => by unfold sub3; ext <;> dsimp only <;> ring
  have hadd_sub : ∀ a b : Vec3, add3 (sub3 a b) b = a := fun a b => by unfold add3 sub3; ext <;> dsimp only <;> ring
  have hdiff4 : ∀ a b c d : Vec3, sub3 (sub3 a c) (sub3 b d) = sub3 (sub3 (sub3 a b) c) (neg3 d) :=
    fun a b c d => by unfold sub3 neg3; ext <;> dsimp only <;> ring
  dsimp only [sh, f, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [hadd_sub, hadd_sub, hadd_sub, hinv, hinv, hinv, hinv, hdiff4, hdiff4, hdiff4]
  ring

/-- **Lemma 6.1, clause (a):** For every `x : Fin 4 → Vec3`, the connected four-point function of
`ψ` evaluated at `x` equals `Upsi_dens S (x 0 - x 3, x 1 - x 3, x 2 - x 3)`. -/
theorem sec6_psi_ursell4_eq (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : FourCurrentTestedField S) (x : Fin 4 → Vec3) :
    ursell4 S.source.P (fun i w => T.φ (fun y => psiKernel S (sub3 (x i) y)) w) =
      Upsi_dens S (sub3 (x 0) (x 3), sub3 (x 1) (x 3), sub3 (x 2) (x 3)) := by
  have hμD_ac : S.μ_D = volume.withDensity (fun u => ENNReal.ofReal (S.D_dens u)) :=
    (sec4_close_group6_and_7_unified S.pairings S.G S.hG_meas S.hG_nonneg S.hG_even S.hG_loc
      S.μ_D E.M E.hM_pos E.hM_top E.g E.hg_nn E.hg_sym1 E.hg_sym2 E.hg_sym3
      E.hg_step1 E.hg_step2 E.hg_step3 E.hCp E.hp0 E.hp E.hcent_maj E.hG2_weak
      E.D_diff E.hDn_nn E.hhuang25_1 E.hhuang25_2 E.hhuang213 E.hD4_weak).2.1
  obtain ⟨hsm, hsupp⟩ := psiKernel_smooth_compact S
  exact sec6_tested_ursell4_general_kernel S.source.P (psiKernel S) hsm hsupp S.μ_D hμD_ac T.φ T.hD_def_mu x

/-! #### 3. Spatial Fourier transform `spatialFT` and relative-time kernels `pairAlpha`, `pairAlpha'` -/

/-- Spatial 2D Fourier transform `Â(t, p) = ∫_{ℝ²} e^{i p · ξ} A(t, ξ) d²ξ`. -/
def spatialFT (A : Vec3 → ℝ) (p : Vec2) (t : ℝ) : ℂ :=
  ∫ ξ : Vec2, Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) * (A (t, ξ.1, ξ.2) : ℂ)

/-- Unprimed relative-time smearing factor
`α_A(r) = ∫ g₁(a - r) g₂(a) e^{-(z/2)(2a - r)} da`. -/
def pairAlpha (z : ℝ) (g₁ g₂ : ℝ → ℂ) (r : ℝ) : ℂ :=
  ∫ a : ℝ, g₁ (a - r) * g₂ a * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((2 * a - r : ℝ) : ℂ))

/-- Primed relative-time smearing factor
`α'_A(r) = ∫ g₁(a + r) g₂(a) e^{(z/2)(2a + r)} da`. -/
def pairAlpha' (z : ℝ) (g₁ g₂ : ℝ → ℂ) (r : ℝ) : ℂ :=
  ∫ a : ℝ, g₁ (a + r) * g₂ a * Complex.exp (((z / 2 : ℝ) : ℂ) * ((2 * a + r : ℝ) : ℂ))

/-- Time-reflection identity: `pairAlpha' z g₁ g₂ = pairAlpha z (g₁ ∘ Neg.neg) (g₂ ∘ Neg.neg)`. -/
theorem pairAlpha'_eq_pairAlpha (z : ℝ) (g₁ g₂ : ℝ → ℂ) (r : ℝ) :
    pairAlpha' z g₁ g₂ r = pairAlpha z (fun t => g₁ (-t)) (fun t => g₂ (-t)) r := by
  unfold pairAlpha' pairAlpha
  rw [← MeasureTheory.integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have h1 : -a + r = -(a - r) := by ring
  have h2 : ((z / 2 : ℝ) : ℂ) * ((2 * -a + r : ℝ) : ℂ) = -((z / 2 : ℝ) : ℂ) * ((2 * a - r : ℝ) : ℂ) := by
    push_cast; ring
  dsimp only
  rw [h1, h2]

/-- Complex 1D integration by parts on compactly supported `C^∞_c` functions against `e^{i c x}`. -/
private lemma ibp_exp_I_1d (c : ℝ) (f : ℝ → ℝ) (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    (∫ x : ℝ, Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) * ((deriv f x : ℝ) : ℂ)) =
      -(Complex.I * (c : ℂ)) * ∫ x : ℝ, Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) * (f x : ℂ) := by
  obtain ⟨R, hR⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M := max R 1
  have hM : 0 < M := by positivity
  have hf_zero : ∀ x : ℝ, |x| > M → f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hmem => by
      have hd : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hmem
      linarith [le_max_left R 1]
  have hdf_zero : ∀ x : ℝ, |x| > M → deriv f x = 0 := fun x hx => by
    have h0 : f =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen {y : ℝ | |y| > M} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hx] with y hy; exact hf_zero y hy
    rw [h0.deriv_eq]; simp
  let F : ℝ → ℂ := fun x => Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) * (f x : ℂ)
  let F' : ℝ → ℂ := fun x =>
    Complex.I * (c : ℂ) * Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) * (f x : ℂ) +
    Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) * ((deriv f x : ℝ) : ℂ)
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => Complex.I * ((c * y : ℝ) : ℂ)) (Complex.I * (c : ℂ)) x := by
      have : (fun y : ℝ => Complex.I * ((c * y : ℝ) : ℂ)) = fun y : ℝ => (Complex.I * (c : ℂ)) * (y : ℂ) := by
        ext y; push_cast; ring
      rw [this]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (c : ℂ))
    have h2 : HasDerivAt (fun y : ℝ => (f y : ℂ)) ((deriv f x : ℝ) : ℂ) x :=
      (hf_sm.differentiable (by simp) x).hasDerivAt.ofReal_comp
    have h3 := h1.cexp.mul h2
    convert h3 using 1; dsimp only [F']; ring
  have hI1 : Integrable (fun x : ℝ => Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) * (f x : ℂ)) volume :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop : Continuous fun x : ℝ =>
      Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) * (f x : ℂ))
      (hf_supp.comp_left Complex.ofReal_zero |>.mul_left))
  have hdf_cont : Continuous (deriv f) := (hf_sm.continuous_deriv (by simp))
  have hdf_supp : HasCompactSupport (deriv f) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun x hx => by
      by_contra hmem
      have habs : |x| > M := by
        by_contra hle; push Not at hle; exact hmem (abs_le.mp hle)
      exact hx (hdf_zero x habs)
  have hI2 : Integrable (fun x : ℝ => Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) * ((deriv f x : ℝ) : ℂ)) volume :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop : Continuous fun x : ℝ =>
      Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) * ((deriv f x : ℝ) : ℂ))
      (hdf_supp.comp_left Complex.ofReal_zero |>.mul_left))
  have hF_zero_at : ∀ x : ℝ, |x| > M → F x = 0 := fun x hx => by simp [F, hf_zero x hx]
  have hFT : (∫ x : ℝ, F' x) = 0 := by
    have hlim_top : Tendsto F atTop (nhds 0) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨M + 1, fun x hx =>
        (hF_zero_at x (by rw [abs_of_pos (by linarith)]; linarith)).symm⟩)
    have hlim_bot : Tendsto F atBot (nhds 0) :=
      tendsto_const_nhds.congr' (Filter.eventually_atBot.mpr ⟨-(M + 1), fun x hx =>
        (hF_zero_at x (by rw [abs_of_neg (by linarith)]; linarith)).symm⟩)
    have hI_F' : Integrable F' volume :=
      (hI1.const_mul (Complex.I * (c : ℂ))).congr (Eventually.of_forall fun x => by ring) |>.add hI2
    have hval := integral_of_hasDerivAt_of_tendsto hF_deriv hI_F' hlim_bot hlim_top
    simpa using hval
  have hsplit : (∫ x : ℝ, F' x) =
      Complex.I * (c : ℂ) * (∫ x : ℝ, Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) * (f x : ℂ)) +
      ∫ x : ℝ, Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) * ((deriv f x : ℝ) : ℂ) := by
    have hrew : F' = fun x =>
        (Complex.I * (c : ℂ)) * (Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) * (f x : ℂ)) +
        Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) * ((deriv f x : ℝ) : ℂ) := by
      ext x; dsimp only [F']; ring
    rw [hrew, integral_add (hI1.const_mul _) hI2, integral_const_mul]
  rw [hsplit] at hFT
  linear_combination hFT

private lemma continuous_exp_dot2 (p : Vec2) :
    Continuous (fun ξ : Vec2 => Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ))) := by
  unfold dot2
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))))

/-- Differentiating `spatialFT A p t` in `t`: yields `spatialFT (partial3_1 A) p t`. -/
lemma hasDerivAt_spatialFT (A : Vec3 → ℝ) (hA_sm : ContDiff ℝ ∞ A) (hA_supp : HasCompactSupport A)
    (p : Vec2) (t : ℝ) :
    HasDerivAt (spatialFT A p) (spatialFT (partial3_1 A) p t) t := by
  obtain ⟨⟨h1s, h1c⟩, -, -⟩ := partial3_smooth_compact_psi A hA_sm hA_supp
  obtain ⟨R, hR⟩ := (hA_supp.isCompact.union h1c.isCompact).isBounded.subset_closedBall (0 : Vec3)
  let M := max R 1
  have hM : 0 < M := by positivity
  let S2 : Set Vec2 := Set.Icc (-M) M ×ˢ Set.Icc (-M) M
  have hS2_comp : IsCompact S2 := isCompact_Icc.prod isCompact_Icc
  have hS2_m : MeasurableSet S2 := measurableSet_Icc.prod measurableSet_Icc
  have hbox_comp : IsCompact (Set.Icc (-M) M ×ˢ S2) := isCompact_Icc.prod hS2_comp
  obtain ⟨B1, hB1⟩ := hbox_comp.exists_bound_of_continuousOn h1s.continuous.continuousOn
  have hB1' : ∀ (s : ℝ) (ξ : Vec2), |partial3_1 A (s, ξ.1, ξ.2)| ≤ max B1 0 := fun s ξ => by
    by_cases hmem : (s, ξ.1, ξ.2) ∈ Set.Icc (-M) M ×ˢ S2
    · exact le_trans (by simpa [Real.norm_eq_abs] using hB1 (s, ξ.1, ξ.2) hmem) (le_max_left _ _)
    · have h0 : partial3_1 A (s, ξ.1, ξ.2) = 0 := image_eq_zero_of_notMem_tsupport fun hts => hmem (by
        have hd : dist (s, ξ.1, ξ.2) (0 : Vec3) ≤ R := by
          simpa [Metric.mem_closedBall] using hR (Or.inr hts)
        rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff] at hd
        simp only [S2, Set.mem_prod, Set.mem_Icc, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero] at hd ⊢
        have hRM : R ≤ M := le_max_left R 1
        exact ⟨abs_le.mp (hd.1.trans hRM), abs_le.mp (hd.2.1.trans hRM), abs_le.mp (hd.2.2.trans hRM)⟩)
      rw [h0, abs_zero]; exact le_max_right _ _
  have hzero_xi : ∀ (s : ℝ) (ξ : Vec2), ξ ∉ S2 → partial3_1 A (s, ξ.1, ξ.2) = 0 := fun s ξ hξ =>
    image_eq_zero_of_notMem_tsupport fun hts => hξ (by
      obtain ⟨R1, hR1⟩ := h1c.isCompact.isBounded.subset_closedBall (0 : Vec3)
      have : (s, ξ.1, ξ.2) ∈ Metric.closedBall (0 : Vec3) R := hR (Or.inr hts)
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff] at this
      simp only [S2, Set.mem_prod, Set.mem_Icc, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero] at this ⊢
      have hRM : R ≤ M := le_max_left R 1
      exact ⟨abs_le.mp (this.2.1.trans hRM), abs_le.mp (this.2.2.trans hRM)⟩)
  let bound : Vec2 → ℝ := S2.indicator fun _ => max B1 0
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff hS2_m).mpr (integrableOn_const hS2_comp.measure_lt_top.ne)
  have hF_int : Integrable (fun ξ : Vec2 =>
      Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) * (A (t, ξ.1, ξ.2) : ℂ)) volume := by
    have hcomp_slice : HasCompactSupport (fun ξ : Vec2 => A (t, ξ.1, ξ.2)) := by
      refine HasCompactSupport.of_support_subset_isCompact hS2_comp fun ξ hξ => ?_
      by_contra hnot
      exact hξ (image_eq_zero_of_notMem_tsupport fun hts => hnot (by
        have hd : (t, ξ.1, ξ.2) ∈ Metric.closedBall (0 : Vec3) R := hR (Or.inl hts)
        rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff] at hd
        simp only [S2, Set.mem_prod, Set.mem_Icc, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero] at hd ⊢
        have hRM : R ≤ M := le_max_left R 1
        exact ⟨abs_le.mp (hd.2.1.trans hRM), abs_le.mp (hd.2.2.trans hRM)⟩))
    exact Continuous.integrable_of_hasCompactSupport
      ((continuous_exp_dot2 p).mul
        (Complex.continuous_ofReal.comp (hA_sm.continuous.comp (continuous_const.prodMk continuous_id))))
      ((hcomp_slice.comp_left Complex.ofReal_zero).mul_left)
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s (ξ : Vec2) => Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) * (A (s, ξ.1, ξ.2) : ℂ))
    (F' := fun s (ξ : Vec2) => Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) * ((partial3_1 A (s, ξ.1, ξ.2) : ℝ) : ℂ))
    (s := Set.univ) (bound := bound) Filter.univ_mem
    (Eventually.of_forall fun s =>
      ((continuous_exp_dot2 p).mul
        (Complex.continuous_ofReal.comp (hA_sm.continuous.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
    hF_int
    (((continuous_exp_dot2 p).mul
      (Complex.continuous_ofReal.comp (h1s.continuous.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
    (Eventually.of_forall fun ξ s _ => by
      rw [norm_mul, show Complex.I * ((dot2 p ξ : ℝ) : ℂ) = ((dot2 p ξ : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      dsimp only [bound]
      by_cases hξ : ξ ∈ S2
      · rw [Set.indicator_of_mem hξ]; exact hB1' s ξ
      · rw [Set.indicator_of_notMem hξ, hzero_xi s ξ hξ, abs_zero])
    hbound_int
    (Eventually.of_forall fun ξ s _ => by
      have hline : HasDerivAt (fun u : ℝ => A (u, ξ.1, ξ.2)) (partial3_1 A (s, ξ.1, ξ.2)) s := by
        have hline0 : HasDerivAt (fun u : ℝ => (u, ξ.1, ξ.2)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) s :=
          (hasDerivAt_id s).prodMk ((hasDerivAt_const s ξ.1).prodMk (hasDerivAt_const s ξ.2))
        have hcomp := (hA_sm.differentiable (by simp) (s, ξ.1, ξ.2)).hasFDerivAt.comp_hasDerivAt s hline0
        exact hcomp.differentiableAt.hasDerivAt
      exact hline.ofReal_comp.const_mul _)
  exact hdom.2

lemma spatialFT_smooth_compact (A : Vec3 → ℝ) (hA_sm : ContDiff ℝ ∞ A) (hA_supp : HasCompactSupport A)
    (p : Vec2) :
    ContDiff ℝ ∞ (spatialFT A p) ∧ HasCompactSupport (spatialFT A p) := by
  have hsupp : ∀ (B : Vec3 → ℝ), HasCompactSupport B → HasCompactSupport (spatialFT B p) := fun B hB => by
    obtain ⟨R, hR⟩ := hB.isCompact.isBounded.subset_closedBall (0 : Vec3)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -max R 1) (b := max R 1)) fun t ht => ?_
    by_contra hnot
    apply ht
    unfold spatialFT
    have h0 : ∀ ξ : Vec2, B (t, ξ.1, ξ.2) = 0 := fun ξ =>
      image_eq_zero_of_notMem_tsupport fun hts => hnot (by
        have hd : dist (t, ξ.1, ξ.2) (0 : Vec3) ≤ R := by simpa [Metric.mem_closedBall] using hR hts
        rw [Prod.dist_eq, max_le_iff] at hd
        have : |t| ≤ max R 1 := le_trans (by simpa [Real.dist_eq] using hd.1) (le_max_left R 1)
        exact abs_le.mp this)
    simp [h0]
  have hcn : ∀ n : ℕ, ∀ B : Vec3 → ℝ, ContDiff ℝ ∞ B → HasCompactSupport B →
      ContDiff ℝ n (spatialFT B p) := by
    intro n
    induction n with
    | zero =>
      intro B hB_sm hB_supp
      exact contDiff_zero.mpr (Differentiable.continuous fun t => (hasDerivAt_spatialFT B hB_sm hB_supp p t).differentiableAt)
    | succ k ih =>
      intro B hB_sm hB_supp
      refine (contDiff_succ_iff_deriv (n := (k : ℕ))).mpr ⟨fun t => (hasDerivAt_spatialFT B hB_sm hB_supp p t).differentiableAt, by simp, ?_⟩
      have hder : deriv (spatialFT B p) = spatialFT (partial3_1 B) p :=
        funext fun t => (hasDerivAt_spatialFT B hB_sm hB_supp p t).deriv
      rw [hder]
      obtain ⟨⟨h1s, h1c⟩, -, -⟩ := partial3_smooth_compact_psi B hB_sm hB_supp
      exact ih (partial3_1 B) h1s h1c
  exact ⟨contDiff_infty.mpr fun n => hcn n A hA_sm hA_supp, hsupp A hA_supp⟩

/-- **Spatial Klein–Gordon identity for `spatialFT`:**
if `A ∈ C^∞_c(ℝ³)` and `K x = m² A x - lap3 A x`, then
`(m² + |p|²) Â(t, p) - ∂²_t Â(t, p) = K̂(t, p)`. -/
theorem spatialFT_kg_eq (m : ℝ) (A : Vec3 → ℝ) (hA_sm : ContDiff ℝ ∞ A) (hA_supp : HasCompactSupport A)
    (p : Vec2) (t : ℝ) :
    (((m ^ 2 + normSq2 p : ℝ) : ℂ)) * spatialFT A p t - deriv (deriv (spatialFT A p)) t =
      spatialFT (fun x => m ^ 2 * A x - lap3 A x) p t := by
  obtain ⟨⟨h1s, h1c⟩, ⟨h2s, h2c⟩, ⟨h3s, h3c⟩⟩ := partial3_smooth_compact_psi A hA_sm hA_supp
  obtain ⟨⟨h11s, h11c⟩, -, -⟩ := partial3_smooth_compact_psi _ h1s h1c
  obtain ⟨-, ⟨h22s, h22c⟩, -⟩ := partial3_smooth_compact_psi _ h2s h2c
  obtain ⟨-, -, ⟨h33s, h33c⟩⟩ := partial3_smooth_compact_psi _ h3s h3c
  have hdt2 : deriv (deriv (spatialFT A p)) t = spatialFT (partial3_1 (partial3_1 A)) p t := by
    have h1 : deriv (spatialFT A p) = spatialFT (partial3_1 A) p :=
      funext fun s => (hasDerivAt_spatialFT A hA_sm hA_supp p s).deriv
    rw [h1]
    exact (hasDerivAt_spatialFT (partial3_1 A) h1s h1c p t).deriv
  -- Integrability of `spatialFT` integrands for any `C^∞_c` function
  have hint2 : ∀ B : Vec3 → ℝ, ContDiff ℝ ∞ B → HasCompactSupport B →
      Integrable (fun ξ : Vec2 => Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) * (B (t, ξ.1, ξ.2) : ℂ)) volume := by
    intro B hBs hBc
    obtain ⟨R, hR⟩ := hBc.isCompact.isBounded.subset_closedBall (0 : Vec3)
    have hslice : HasCompactSupport (fun ξ : Vec2 => B (t, ξ.1, ξ.2)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -max R 1) (b := max R 1) |>.prod isCompact_Icc) fun ξ hξ => by
        by_contra hnot
        exact hξ (image_eq_zero_of_notMem_tsupport fun hts => hnot (by
          have hd : dist (t, ξ.1, ξ.2) (0 : Vec3) ≤ R := by simpa [Metric.mem_closedBall] using hR hts
          rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff] at hd
          have hRM : R ≤ max R 1 := le_max_left R 1
          simp only [Set.mem_prod, Set.mem_Icc, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero] at hd ⊢
          exact ⟨abs_le.mp (hd.2.1.trans hRM), abs_le.mp (hd.2.2.trans hRM)⟩))
    exact Continuous.integrable_of_hasCompactSupport
      ((continuous_exp_dot2 p).mul
        (Complex.continuous_ofReal.comp (hBs.continuous.comp (continuous_const.prodMk continuous_id))))
      ((hslice.comp_left Complex.ofReal_zero).mul_left)
  -- Spatial IBP in `ξ.1`: `spatialFT (partial3_2 (partial3_2 A)) p t = -(p.1^2) * spatialFT A p t`
  have hslice_x1 : ∀ B : Vec3 → ℝ, ContDiff ℝ ∞ B → HasCompactSupport B → ∀ y2 : ℝ,
      ContDiff ℝ ∞ (fun y1 : ℝ => B (t, y1, y2)) ∧ HasCompactSupport (fun y1 : ℝ => B (t, y1, y2)) := by
    intro B hBs hBc y2
    obtain ⟨R, hR⟩ := hBc.isCompact.isBounded.subset_closedBall (0 : Vec3)
    refine ⟨hBs.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)),
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -max R 1) (b := max R 1)) fun y1 hy1 => ?_⟩
    by_contra hnot
    exact hy1 (image_eq_zero_of_notMem_tsupport fun hts => hnot (by
      have hd : dist (t, y1, y2) (0 : Vec3) ≤ R := by simpa [Metric.mem_closedBall] using hR hts
      rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff] at hd
      have hy1_le : |y1| ≤ R := by simpa [Real.dist_eq] using hd.2.1
      exact abs_le.mp (hy1_le.trans (le_max_left R 1))))
  have hslice_x2 : ∀ B : Vec3 → ℝ, ContDiff ℝ ∞ B → HasCompactSupport B → ∀ y1 : ℝ,
      ContDiff ℝ ∞ (fun y2 : ℝ => B (t, y1, y2)) ∧ HasCompactSupport (fun y2 : ℝ => B (t, y1, y2)) := by
    intro B hBs hBc y1
    obtain ⟨R, hR⟩ := hBc.isCompact.isBounded.subset_closedBall (0 : Vec3)
    refine ⟨hBs.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)),
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -max R 1) (b := max R 1)) fun y2 hy2 => ?_⟩
    by_contra hnot
    exact hy2 (image_eq_zero_of_notMem_tsupport fun hts => hnot (by
      have hd : dist (t, y1, y2) (0 : Vec3) ≤ R := by simpa [Metric.mem_closedBall] using hR hts
      rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff] at hd
      have hy2_le : |y2| ≤ R := by simpa [Real.dist_eq] using hd.2.2
      exact abs_le.mp (hy2_le.trans (le_max_left R 1))))
  have hx1_step : ∀ B : Vec3 → ℝ, ContDiff ℝ ∞ B → HasCompactSupport B →
      spatialFT (partial3_2 B) p t = -(Complex.I * (p.1 : ℂ)) * spatialFT B p t := by
    intro B hBs hBc
    obtain ⟨-, ⟨hB2s, hB2c⟩, -⟩ := partial3_smooth_compact_psi B hBs hBc
    unfold spatialFT
    rw [Measure.volume_eq_prod, integral_prod_symm _ (hint2 _ hB2s hB2c),
      integral_prod_symm _ (hint2 _ hBs hBc), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y2 => ?_)
    have hsplit_exp : ∀ y1 : ℝ, Complex.exp (Complex.I * ((dot2 p (y1, y2) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((p.2 * y2 : ℝ) : ℂ)) * Complex.exp (Complex.I * ((p.1 * y1 : ℝ) : ℂ)) := fun y1 => by
      rw [← Complex.exp_add]; congr 1; unfold dot2; push_cast; ring
    simp_rw [hsplit_exp, mul_assoc, integral_const_mul]
    obtain ⟨hs, hc⟩ := hslice_x1 B hBs hBc y2
    have hibp := ibp_exp_I_1d p.1 (fun y1 => B (t, y1, y2)) hs hc
    have heq : (∫ y1 : ℝ, Complex.exp (Complex.I * ((p.1 * y1 : ℝ) : ℂ)) * (partial3_2 B (t, y1, y2) : ℂ)) =
        -(Complex.I * (p.1 : ℂ)) * ∫ y1 : ℝ, Complex.exp (Complex.I * ((p.1 * y1 : ℝ) : ℂ)) * (B (t, y1, y2) : ℂ) := hibp
    rw [heq]; ring
  have hx2_step : ∀ B : Vec3 → ℝ, ContDiff ℝ ∞ B → HasCompactSupport B →
      spatialFT (partial3_3 B) p t = -(Complex.I * (p.2 : ℂ)) * spatialFT B p t := by
    intro B hBs hBc
    obtain ⟨-, -, ⟨hB3s, hB3c⟩⟩ := partial3_smooth_compact_psi B hBs hBc
    unfold spatialFT
    rw [Measure.volume_eq_prod, integral_prod _ (hint2 _ hB3s hB3c),
      integral_prod _ (hint2 _ hBs hBc), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y1 => ?_)
    have hsplit_exp : ∀ y2 : ℝ, Complex.exp (Complex.I * ((dot2 p (y1, y2) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((p.1 * y1 : ℝ) : ℂ)) * Complex.exp (Complex.I * ((p.2 * y2 : ℝ) : ℂ)) := fun y2 => by
      rw [← Complex.exp_add]; congr 1; unfold dot2; push_cast; ring
    simp_rw [hsplit_exp, mul_assoc, integral_const_mul]
    obtain ⟨hs, hc⟩ := hslice_x2 B hBs hBc y1
    have hibp := ibp_exp_I_1d p.2 (fun y2 => B (t, y1, y2)) hs hc
    have heq : (∫ y2 : ℝ, Complex.exp (Complex.I * ((p.2 * y2 : ℝ) : ℂ)) * (partial3_3 B (t, y1, y2) : ℂ)) =
        -(Complex.I * (p.2 : ℂ)) * ∫ y2 : ℝ, Complex.exp (Complex.I * ((p.2 * y2 : ℝ) : ℂ)) * (B (t, y1, y2) : ℂ) := hibp
    rw [heq]; ring
  have hx11 : spatialFT (partial3_2 (partial3_2 A)) p t = -((p.1 ^ 2 : ℝ) : ℂ) * spatialFT A p t := by
    rw [hx1_step (partial3_2 A) h2s h2c, hx1_step A hA_sm hA_supp]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast; linear_combination ((p.1 : ℂ) ^ 2 * spatialFT A p t) * hI2
  have hx22 : spatialFT (partial3_3 (partial3_3 A)) p t = -((p.2 ^ 2 : ℝ) : ℂ) * spatialFT A p t := by
    rw [hx2_step (partial3_3 A) h3s h3c, hx2_step A hA_sm hA_supp]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast; linear_combination ((p.2 : ℂ) ^ 2 * spatialFT A p t) * hI2
  -- Expand `spatialFT (m² A - lap3 A)` linearly
  have hlin : spatialFT (fun x => m ^ 2 * A x - lap3 A x) p t =
      ((m ^ 2 : ℝ) : ℂ) * spatialFT A p t -
      (spatialFT (partial3_1 (partial3_1 A)) p t + spatialFT (partial3_2 (partial3_2 A)) p t +
        spatialFT (partial3_3 (partial3_3 A)) p t) := by
    unfold spatialFT lap3
    have hrew : (fun ξ : Vec2 => Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) *
        ((m ^ 2 * A (t, ξ.1, ξ.2) - (partial3_1 (partial3_1 A) (t, ξ.1, ξ.2) +
          partial3_2 (partial3_2 A) (t, ξ.1, ξ.2) + partial3_3 (partial3_3 A) (t, ξ.1, ξ.2)) : ℝ) : ℂ)) =
      fun ξ => ((m ^ 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) * (A (t, ξ.1, ξ.2) : ℂ)) -
        ((Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) * (partial3_1 (partial3_1 A) (t, ξ.1, ξ.2) : ℂ) +
          Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) * (partial3_2 (partial3_2 A) (t, ξ.1, ξ.2) : ℂ)) +
          Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) * (partial3_3 (partial3_3 A) (t, ξ.1, ξ.2) : ℂ)) := by
      ext ξ; push_cast; ring
    have hi12 : Integrable (fun ξ : Vec2 =>
        Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) * (partial3_1 (partial3_1 A) (t, ξ.1, ξ.2) : ℂ) +
        Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) * (partial3_2 (partial3_2 A) (t, ξ.1, ξ.2) : ℂ)) volume :=
      (hint2 _ h11s h11c).add (hint2 _ h22s h22c)
    have hi123 : Integrable (fun ξ : Vec2 =>
        (Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) * (partial3_1 (partial3_1 A) (t, ξ.1, ξ.2) : ℂ) +
         Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) * (partial3_2 (partial3_2 A) (t, ξ.1, ξ.2) : ℂ)) +
        Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) * (partial3_3 (partial3_3 A) (t, ξ.1, ξ.2) : ℂ)) volume :=
      hi12.add (hint2 _ h33s h33c)
    rw [hrew, integral_sub ((hint2 A hA_sm hA_supp).const_mul _) hi123,
      integral_const_mul, integral_add hi12 (hint2 _ h33s h33c),
      integral_add (hint2 _ h11s h11c) (hint2 _ h22s h22c)]
  rw [hlin, hdt2, hx11, hx22]
  unfold normSq2 dot2; push_cast; ring

/-! #### 4. Relative-time `kgPairOp` on `pairAlpha` and `pairAlpha'` -/

private lemma kgOp1D_exp_mul (α w : ℂ) (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (r : ℝ) :
    kgOp1D α w (fun u : ℝ => Complex.exp (α * (u : ℂ)) * f u) r =
      Complex.exp (α * (r : ℂ)) * (w ^ 2 * f r - deriv (deriv f) r) := by
  have hd1 : ∀ u : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (α * (s : ℂ)) * f s)
      (Complex.exp (α * (u : ℂ)) * (α * f u + deriv f u)) u := fun u => by
    have he : HasDerivAt (fun s : ℝ => Complex.exp (α * (s : ℂ))) (Complex.exp (α * (u : ℂ)) * α) u := by
      have hlin : HasDerivAt (fun s : ℝ => α * (s : ℂ)) α u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul α
      exact hlin.cexp
    have hf1 : HasDerivAt f (deriv f u) u := (hf.differentiable (by norm_num) u).hasDerivAt
    convert he.mul hf1 using 1; ring
  have hder1 : deriv (fun s : ℝ => Complex.exp (α * (s : ℂ)) * f s) =
      fun u : ℝ => Complex.exp (α * (u : ℂ)) * (α * f u + deriv f u) :=
    funext fun u => (hd1 u).deriv
  have hd2 : HasDerivAt (fun u : ℝ => Complex.exp (α * (u : ℂ)) * (α * f u + deriv f u))
      (Complex.exp (α * (r : ℂ)) * (α ^ 2 * f r + 2 * α * deriv f r + deriv (deriv f) r)) r := by
    have he : HasDerivAt (fun s : ℝ => Complex.exp (α * (s : ℂ))) (Complex.exp (α * (r : ℂ)) * α) r := by
      have hlin : HasDerivAt (fun s : ℝ => α * (s : ℂ)) α r := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul α
      exact hlin.cexp
    have hf1 : HasDerivAt f (deriv f r) r := (hf.differentiable (by norm_num) r).hasDerivAt
    have hfc1 : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hf).2.2
    have hf2 : HasDerivAt (deriv f) (deriv (deriv f) r) r := (hfc1.differentiable (by norm_num) r).hasDerivAt
    convert he.mul ((hf1.const_mul α).add hf2) using 1
    dsimp only [Pi.add_apply]; ring
  unfold kgOp1D
  rw [hder1, hd2.deriv]
  ring

private lemma hasDerivAt_convMinus (g h : ℝ → ℂ) (hg_sm : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hh_cont : Continuous h) (hh_supp : HasCompactSupport h) (r : ℝ) :
    HasDerivAt (fun u => ∫ a : ℝ, g (a - u) * h a) (-(∫ a : ℝ, deriv g (a - r) * h a)) r := by
  obtain ⟨R, hR⟩ := hh_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M := max R 1
  have hM : 0 < M := by positivity
  have hS_comp : IsCompact (Set.Icc (-M) M) := isCompact_Icc
  obtain ⟨Bg, hBg⟩ := (hg_sm.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun x hx => by
      by_contra hmem
      have h0 : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hmem] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact hx (by rw [h0.deriv_eq]; simp))
  obtain ⟨Bh, hBh⟩ := hh_cont.bounded_above_of_compact_support hh_supp
  let bound : ℝ → ℝ := (Set.Icc (-M) M).indicator fun _ => max Bg 0 * max Bh 0
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const hS_comp.measure_lt_top.ne)
  have hzero_h : ∀ a : ℝ, a ∉ Set.Icc (-M) M → h a = 0 := fun a ha =>
    image_eq_zero_of_notMem_tsupport fun hts => ha (by
      have hd : |a| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hts
      exact abs_le.mp (hd.trans (le_max_left R 1)))
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := r)
    (F := fun u a => g (a - u) * h a)
    (F' := fun u a => (-deriv g (a - u)) * h a)
    (s := Set.univ) (bound := bound) Filter.univ_mem
    (Eventually.of_forall fun u => ((hg_sm.continuous.comp (continuous_id.sub continuous_const)).mul hh_cont).aestronglyMeasurable)
    (Continuous.integrable_of_hasCompactSupport ((hg_sm.continuous.comp (continuous_id.sub continuous_const)).mul hh_cont)
      hh_supp.mul_left)
    ((((hg_sm.continuous_deriv (by simp)).comp (continuous_id.sub continuous_const)).neg.mul hh_cont).aestronglyMeasurable)
    (Eventually.of_forall fun a u _ => by
      dsimp only [bound]
      by_cases ha : a ∈ Set.Icc (-M) M
      · rw [Set.indicator_of_mem ha, norm_mul, norm_neg]
        exact mul_le_mul ((hBg (a - u)).trans (le_max_left _ _)) ((hBh a).trans (le_max_left _ _))
          (norm_nonneg _) (le_max_right _ _)
      · rw [Set.indicator_of_notMem ha, hzero_h a ha, mul_zero, norm_zero])
    hbound_int
    (Eventually.of_forall fun a u _ => by
      have h1 : HasDerivAt (fun s : ℝ => a - s) (-1 : ℝ) u := by simpa using (hasDerivAt_id u).const_sub a
      have h2 := ((hg_sm.differentiable (by simp) (a - u)).hasDerivAt.scomp u h1).mul_const (h a)
      simpa only [Function.comp_def, neg_one_smul] using h2)
  convert hdom.2 using 1
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun a => by ring)

private lemma convMinus_smooth_compact (g h : ℝ → ℂ) (hg_sm : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hh_cont : Continuous h) (hh_supp : HasCompactSupport h) :
    ContDiff ℝ ∞ (fun u => ∫ a : ℝ, g (a - u) * h a) ∧
    HasCompactSupport (fun u => ∫ a : ℝ, g (a - u) * h a) := by
  have hsupp : ∀ g₀ : ℝ → ℂ, HasCompactSupport g₀ → HasCompactSupport (fun u => ∫ a : ℝ, g₀ (a - u) * h a) := by
    intro g₀ hg₀
    obtain ⟨Rg, hRg⟩ := hg₀.isCompact.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨Rh, hRh⟩ := hh_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let M := max Rg 0 + max Rh 0 + 1
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun u hu => ?_
    by_contra hnot
    apply hu
    have h0 : ∀ a : ℝ, g₀ (a - u) * h a = 0 := fun a => by
      by_cases ha : |a| ≤ max Rh 0
      · have hgu : g₀ (a - u) = 0 := image_eq_zero_of_notMem_tsupport fun hts => hnot (by
          have hd : |a - u| ≤ Rg := by simpa [Metric.mem_closedBall, Real.dist_eq] using hRg hts
          have habs : |u| ≤ M := by
            have := abs_sub_abs_le_abs_sub a u
            have h1 : |u| - |a| ≤ |a - u| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub u a
            linarith [le_max_left Rg 0]
          exact abs_le.mp habs)
        rw [hgu, zero_mul]
      · have hha : h a = 0 := image_eq_zero_of_notMem_tsupport fun hts => ha (by
          have hd : |a| ≤ Rh := by simpa [Metric.mem_closedBall, Real.dist_eq] using hRh hts
          exact hd.trans (le_max_left Rh 0))
        rw [hha, mul_zero]
    simp [h0]
  have hcn : ∀ n : ℕ, ∀ g₀ : ℝ → ℂ, ContDiff ℝ ∞ g₀ → HasCompactSupport g₀ →
      ContDiff ℝ n (fun u => ∫ a : ℝ, g₀ (a - u) * h a) := by
    intro n
    induction n with
    | zero =>
      intro g₀ hg₀s hg₀c
      exact contDiff_zero.mpr (Differentiable.continuous fun u => (hasDerivAt_convMinus g₀ h hg₀s hg₀c hh_cont hh_supp u).differentiableAt)
    | succ k ih =>
      intro g₀ hg₀s hg₀c
      refine (contDiff_succ_iff_deriv (n := (k : ℕ))).mpr ⟨fun u => (hasDerivAt_convMinus g₀ h hg₀s hg₀c hh_cont hh_supp u).differentiableAt, by simp, ?_⟩
      have hder : deriv (fun u => ∫ a : ℝ, g₀ (a - u) * h a) =
          fun u => -(∫ a : ℝ, deriv g₀ (a - u) * h a) :=
        funext fun u => (hasDerivAt_convMinus g₀ h hg₀s hg₀c hh_cont hh_supp u).deriv
      rw [hder]
      have hd_sm : ContDiff ℝ ∞ (deriv g₀) := ((contDiff_succ_iff_deriv (n := ∞)).mp hg₀s).2.2
      have hd_supp : HasCompactSupport (deriv g₀) :=
        HasCompactSupport.of_support_subset_isCompact hg₀c.isCompact fun x hx => by
          by_contra hmem
          have h0 : g₀ =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport g₀).isOpen_compl.mem_nhds hmem] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          exact hx (by rw [h0.deriv_eq]; simp)
      exact (ih (deriv g₀) hd_sm hd_supp).neg
  exact ⟨contDiff_infty.mpr fun n => hcn n g hg_sm hg_supp, hsupp g hg_supp⟩

/-- Smoothness and compact support of `pairAlpha z g₁ g₂`. -/
theorem pairAlpha_smooth_compact (z : ℝ) (g₁ g₂ : ℝ → ℂ)
    (hg₁_sm : ContDiff ℝ ∞ g₁) (hg₁_supp : HasCompactSupport g₁)
    (hg₂_sm : ContDiff ℝ ∞ g₂) (hg₂_supp : HasCompactSupport g₂) :
    ContDiff ℝ ∞ (pairAlpha z g₁ g₂) ∧ HasCompactSupport (pairAlpha z g₁ g₂) := by
  let h₂ : ℝ → ℂ := fun a => g₂ a * Complex.exp (-(z : ℂ) * (a : ℂ))
  have hh₂_cont : Continuous h₂ := hg₂_sm.continuous.mul (by fun_prop)
  have hh₂_supp : HasCompactSupport h₂ := hg₂_supp.mul_right
  have hfac : pairAlpha z g₁ g₂ = fun r : ℝ =>
      Complex.exp (((z / 2 : ℝ) : ℂ) * (r : ℂ)) * ∫ a : ℝ, g₁ (a - r) * h₂ a := by
    ext r; unfold pairAlpha; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only [h₂]
    have hexp : Complex.exp (((z / 2 : ℝ) : ℂ) * (r : ℂ)) * Complex.exp (-(z : ℂ) * (a : ℂ)) =
        Complex.exp (-((z / 2 : ℝ) : ℂ) * ((2 * a - r : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; ring
  rw [hfac]
  obtain ⟨hc_sm, hc_supp⟩ := convMinus_smooth_compact g₁ h₂ hg₁_sm hg₁_supp hh₂_cont hh₂_supp
  have hexp_sm : ContDiff ℝ ∞ (fun r : ℝ => Complex.exp (((z / 2 : ℝ) : ℂ) * (r : ℂ))) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  exact ⟨hexp_sm.mul hc_sm, hc_supp.mul_left⟩

/-- **First-factor relative-time Klein–Gordon identity:**
`kgOp1D (z / 2) ω₁ (pairAlpha z g₁ g₂) = pairAlpha z (fun t => ω₁² g₁ t - g₁'' t) g₂`. -/
theorem kgOp1D_left_pairAlpha (z : ℝ) (ω₁ : ℂ) (g₁ g₂ : ℝ → ℂ)
    (hg₁_sm : ContDiff ℝ ∞ g₁) (hg₁_supp : HasCompactSupport g₁)
    (hg₂_sm : ContDiff ℝ ∞ g₂) (hg₂_supp : HasCompactSupport g₂) (r : ℝ) :
    kgOp1D ((z / 2 : ℝ) : ℂ) ω₁ (pairAlpha z g₁ g₂) r =
      pairAlpha z (fun t => ω₁ ^ 2 * g₁ t - deriv (deriv g₁) t) g₂ r := by
  let h₂ : ℝ → ℂ := fun a => g₂ a * Complex.exp (-(z : ℂ) * (a : ℂ))
  have hh₂_cont : Continuous h₂ := hg₂_sm.continuous.mul (by fun_prop)
  have hh₂_supp : HasCompactSupport h₂ := hg₂_supp.mul_right
  have hfac : pairAlpha z g₁ g₂ = fun u : ℝ =>
      Complex.exp (((z / 2 : ℝ) : ℂ) * (u : ℂ)) * ∫ a : ℝ, g₁ (a - u) * h₂ a := by
    ext u; unfold pairAlpha; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only [h₂]
    have hexp : Complex.exp (((z / 2 : ℝ) : ℂ) * (u : ℂ)) * Complex.exp (-(z : ℂ) * (a : ℂ)) =
        Complex.exp (-((z / 2 : ℝ) : ℂ) * ((2 * a - u : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; ring
  obtain ⟨hc_sm, _⟩ := convMinus_smooth_compact g₁ h₂ hg₁_sm hg₁_supp hh₂_cont hh₂_supp
  rw [hfac, kgOp1D_exp_mul _ ω₁ _ (hc_sm.of_le (by simp))]
  have hd1 : deriv (fun u => ∫ a : ℝ, g₁ (a - u) * h₂ a) = fun u => -(∫ a : ℝ, deriv g₁ (a - u) * h₂ a) :=
    funext fun u => (hasDerivAt_convMinus g₁ h₂ hg₁_sm hg₁_supp hh₂_cont hh₂_supp u).deriv
  have hdg₁_sm : ContDiff ℝ ∞ (deriv g₁) := ((contDiff_succ_iff_deriv (n := ∞)).mp hg₁_sm).2.2
  have hdg₁_supp : HasCompactSupport (deriv g₁) :=
    HasCompactSupport.of_support_subset_isCompact hg₁_supp.isCompact fun x hx => by
      by_contra hmem
      have h0 : g₁ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport g₁).isOpen_compl.mem_nhds hmem] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact hx (by rw [h0.deriv_eq]; simp)
  have hd2 : deriv (deriv (fun u => ∫ a : ℝ, g₁ (a - u) * h₂ a)) r =
      ∫ a : ℝ, deriv (deriv g₁) (a - r) * h₂ a := by
    rw [hd1]
    have h := (hasDerivAt_convMinus (deriv g₁) h₂ hdg₁_sm hdg₁_supp hh₂_cont hh₂_supp r).neg
    simpa using h.deriv
  rw [hd2]
  have hi1 : Integrable (fun a : ℝ => g₁ (a - r) * h₂ a) volume :=
    Continuous.integrable_of_hasCompactSupport ((hg₁_sm.continuous.comp (continuous_id.sub continuous_const)).mul hh₂_cont)
      hh₂_supp.mul_left
  have hi2 : Integrable (fun a : ℝ => deriv (deriv g₁) (a - r) * h₂ a) volume :=
    Continuous.integrable_of_hasCompactSupport
      (((hdg₁_sm.continuous_deriv (by simp)).comp (continuous_id.sub continuous_const)).mul hh₂_cont)
      hh₂_supp.mul_left
  rw [← integral_const_mul, ← integral_sub (hi1.const_mul _) hi2, ← integral_const_mul]
  unfold pairAlpha
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only [h₂]
  have hexp : Complex.exp (((z / 2 : ℝ) : ℂ) * (r : ℂ)) * Complex.exp (-(z : ℂ) * (a : ℂ)) =
      Complex.exp (-((z / 2 : ℝ) : ℂ) * ((2 * a - r : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← hexp]; ring

/-- **Second-factor relative-time Klein–Gordon identity:**
`kgOp1D (-(z / 2)) ω₂ (pairAlpha z g₁ g₂) = pairAlpha z g₁ (fun t => ω₂² g₂ t - g₂'' t)`. -/
theorem kgOp1D_right_pairAlpha (z : ℝ) (ω₂ : ℂ) (g₁ g₂ : ℝ → ℂ)
    (hg₁_sm : ContDiff ℝ ∞ g₁) (hg₁_supp : HasCompactSupport g₁)
    (hg₂_sm : ContDiff ℝ ∞ g₂) (hg₂_supp : HasCompactSupport g₂) (r : ℝ) :
    kgOp1D (-((z / 2 : ℝ) : ℂ)) ω₂ (pairAlpha z g₁ g₂) r =
      pairAlpha z g₁ (fun t => ω₂ ^ 2 * g₂ t - deriv (deriv g₂) t) r := by
  -- Change variables `b = a - r` (`a = b + r`) and reflect `b ↦ -b`.
  let h₁ : ℝ → ℂ := fun b => g₁ (-b) * Complex.exp ((z : ℂ) * (b : ℂ))
  have hh₁_cont : Continuous h₁ := (hg₁_sm.continuous.comp continuous_neg).mul (by fun_prop)
  have hh₁_supp : HasCompactSupport h₁ := (hg₁_supp.comp_homeomorph (Homeomorph.neg ℝ)).mul_right
  have hg₂_neg_sm : ContDiff ℝ ∞ (fun t => g₂ (-t)) := hg₂_sm.comp contDiff_neg
  have hg₂_neg_supp : HasCompactSupport (fun t => g₂ (-t)) := hg₂_supp.comp_homeomorph (Homeomorph.neg ℝ)
  have hfac : pairAlpha z g₁ g₂ = fun u : ℝ =>
      Complex.exp (-((z / 2 : ℝ) : ℂ) * (u : ℂ)) * ∫ b : ℝ, g₂ (-(b - u)) * h₁ b := by
    ext u; unfold pairAlpha
    rw [← integral_add_right_eq_self _ u, ← MeasureTheory.integral_neg_eq_self, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    dsimp only [h₁]
    have harg1 : -b + u - u = -b := by ring
    have harg2 : -(b - u) = -b + u := by ring
    rw [harg1, harg2]
    have hexp : Complex.exp (-((z / 2 : ℝ) : ℂ) * (u : ℂ)) * Complex.exp ((z : ℂ) * (b : ℂ)) =
        Complex.exp (-((z / 2 : ℝ) : ℂ) * ((2 * (-b + u) - u : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; ring
  obtain ⟨hc_sm, _⟩ := convMinus_smooth_compact (fun t => g₂ (-t)) h₁ hg₂_neg_sm hg₂_neg_supp hh₁_cont hh₁_supp
  rw [hfac, kgOp1D_exp_mul _ ω₂ _ (hc_sm.of_le (by simp))]
  have hd1 : deriv (fun u => ∫ b : ℝ, g₂ (-(b - u)) * h₁ b) =
      fun u => -(∫ b : ℝ, deriv (fun t => g₂ (-t)) (b - u) * h₁ b) :=
    funext fun u => (hasDerivAt_convMinus (fun t => g₂ (-t)) h₁ hg₂_neg_sm hg₂_neg_supp hh₁_cont hh₁_supp u).deriv
  have hdg_sm : ContDiff ℝ ∞ (deriv (fun t => g₂ (-t))) := ((contDiff_succ_iff_deriv (n := ∞)).mp hg₂_neg_sm).2.2
  have hdg_supp : HasCompactSupport (deriv (fun t => g₂ (-t))) :=
    HasCompactSupport.of_support_subset_isCompact hg₂_neg_supp.isCompact fun x hx => by
      by_contra hmem
      have h0 : (fun t => g₂ (-t)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (fun t => g₂ (-t))).isOpen_compl.mem_nhds hmem] with y hy
        exact image_eq_zero_of_notMem_tsupport (f := fun t => g₂ (-t)) hy
      exact hx (by rw [h0.deriv_eq]; simp)
  have hd2_eq : ∀ s : ℝ, deriv (deriv (fun t => g₂ (-t))) s = deriv (deriv g₂) (-s) := fun s => by
    have h1 : deriv (fun t => g₂ (-t)) = fun u => -deriv g₂ (-u) := funext fun u => by
      have := (hg₂_sm.differentiable (by simp) (-u)).hasDerivAt.scomp u (hasDerivAt_neg u)
      simpa only [Function.comp_def, neg_one_smul] using this.deriv
    rw [h1]
    have h2 := (((((contDiff_succ_iff_deriv (n := ∞)).mp hg₂_sm).2.2).differentiable (by simp) (-s)).hasDerivAt.scomp s
      (hasDerivAt_neg s)).neg
    have h2_d : deriv (fun u : ℝ => -deriv g₂ (-u)) s = deriv (deriv g₂) (-s) := by
      simpa only [Function.comp_def, Pi.neg_def, neg_one_smul, neg_neg] using h2.deriv
    exact h2_d
  have hd2 : deriv (deriv (fun u => ∫ b : ℝ, g₂ (-(b - u)) * h₁ b)) r =
      ∫ b : ℝ, deriv (deriv g₂) (-(b - r)) * h₁ b := by
    rw [hd1]
    have h := (hasDerivAt_convMinus (deriv (fun t => g₂ (-t))) h₁ hdg_sm hdg_supp hh₁_cont hh₁_supp r).neg
    have hder_eq : deriv (fun u => -(∫ b : ℝ, deriv (fun t => g₂ (-t)) (b - u) * h₁ b)) r =
        ∫ b : ℝ, deriv (deriv (fun t => g₂ (-t))) (b - r) * h₁ b := by
      simpa using h.deriv
    rw [hder_eq]
    refine integral_congr_ae (Eventually.of_forall fun b => by dsimp only; rw [hd2_eq])
  rw [hd2]
  have hi1 : Integrable (fun b : ℝ => g₂ (-(b - r)) * h₁ b) volume :=
    Continuous.integrable_of_hasCompactSupport ((hg₂_neg_sm.continuous.comp (continuous_id.sub continuous_const)).mul hh₁_cont)
      hh₁_supp.mul_left
  have hi2 : Integrable (fun b : ℝ => deriv (deriv g₂) (-(b - r)) * h₁ b) volume :=
    Continuous.integrable_of_hasCompactSupport
      ((((((contDiff_succ_iff_deriv (n := ∞)).mp hg₂_sm).2.2).continuous_deriv (by simp)).comp
        (continuous_neg.comp (continuous_id.sub continuous_const))).mul hh₁_cont)
      hh₁_supp.mul_left
  rw [← integral_const_mul, ← integral_sub (hi1.const_mul _) hi2, ← integral_const_mul]
  unfold pairAlpha
  symm
  rw [← integral_add_right_eq_self _ r, ← MeasureTheory.integral_neg_eq_self]
  symm
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  dsimp only [h₁]
  have harg1 : -b + r - r = -b := by ring
  have harg2 : -(b - r) = -b + r := by ring
  rw [harg1, harg2]
  have hexp : Complex.exp (-((z / 2 : ℝ) : ℂ) * (r : ℂ)) * Complex.exp ((z : ℂ) * (b : ℂ)) =
      Complex.exp (-((z / 2 : ℝ) : ℂ) * ((2 * (-b + r) - r : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← hexp]; ring

/-- **Two-factor relative-time Klein–Gordon identity for `pairAlpha`:**
`kgPairOp (z : ℂ) ω₁ ω₂ (pairAlpha z g₁ g₂) = pairAlpha z (ω₁² g₁ - g₁'') (ω₂² g₂ - g₂'')`. -/
theorem kgPairOp_pairAlpha (z : ℝ) (ω₁ ω₂ : ℂ) (g₁ g₂ : ℝ → ℂ)
    (hg₁_sm : ContDiff ℝ ∞ g₁) (hg₁_supp : HasCompactSupport g₁)
    (hg₂_sm : ContDiff ℝ ∞ g₂) (hg₂_supp : HasCompactSupport g₂) (r : ℝ) :
    kgPairOp (z : ℂ) ω₁ ω₂ (pairAlpha z g₁ g₂) r =
      pairAlpha z (fun t => ω₁ ^ 2 * g₁ t - deriv (deriv g₁) t)
        (fun t => ω₂ ^ 2 * g₂ t - deriv (deriv g₂) t) r := by
  have hz2 : (z : ℂ) / 2 = ((z / 2 : ℝ) : ℂ) := by push_cast; ring
  have hstep1 : kgOp1D (-((z : ℂ) / 2)) ω₂ (pairAlpha z g₁ g₂) =
      pairAlpha z g₁ (fun t => ω₂ ^ 2 * g₂ t - deriv (deriv g₂) t) := by
    ext u; rw [hz2]; exact kgOp1D_right_pairAlpha z ω₂ g₁ g₂ hg₁_sm hg₁_supp hg₂_sm hg₂_supp u
  have hg₂'_sm : ContDiff ℝ ∞ (fun t => ω₂ ^ 2 * g₂ t - deriv (deriv g₂) t) :=
    (contDiff_const.mul hg₂_sm).sub (((contDiff_succ_iff_deriv (n := ∞)).mp
      (((contDiff_succ_iff_deriv (n := ∞)).mp hg₂_sm).2.2)).2.2)
  have hg₂'_supp : HasCompactSupport (fun t => ω₂ ^ 2 * g₂ t - deriv (deriv g₂) t) := by
    have hd1 : HasCompactSupport (deriv g₂) :=
      HasCompactSupport.of_support_subset_isCompact hg₂_supp.isCompact fun x hx => by
        by_contra hmem
        have h0 : g₂ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport g₂).isOpen_compl.mem_nhds hmem] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        exact hx (by rw [h0.deriv_eq]; simp)
    have hd2 : HasCompactSupport (deriv (deriv g₂)) :=
      HasCompactSupport.of_support_subset_isCompact hd1.isCompact fun x hx => by
        by_contra hmem
        have h0 : deriv g₂ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport (deriv g₂)).isOpen_compl.mem_nhds hmem] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        exact hx (by rw [h0.deriv_eq]; simp)
    exact (hg₂_supp.mul_left).sub hd2
  unfold kgPairOp
  rw [hstep1, hz2]
  exact kgOp1D_left_pairAlpha z ω₁ g₁ _ hg₁_sm hg₁_supp hg₂'_sm hg₂'_supp r

/-- **Two-factor relative-time Klein–Gordon identity for `pairAlpha'`:**
deduced in 5 lines from `kgPairOp_pairAlpha` via `pairAlpha'_eq_pairAlpha`. -/
theorem kgPairOp_pairAlpha' (z : ℝ) (ω₁ ω₂ : ℂ) (g₁ g₂ : ℝ → ℂ)
    (hg₁_sm : ContDiff ℝ ∞ g₁) (hg₁_supp : HasCompactSupport g₁)
    (hg₂_sm : ContDiff ℝ ∞ g₂) (hg₂_supp : HasCompactSupport g₂) (r : ℝ) :
    kgPairOp (z : ℂ) ω₁ ω₂ (pairAlpha' z g₁ g₂) r =
      pairAlpha' z (fun t => ω₁ ^ 2 * g₁ t - deriv (deriv g₁) t)
        (fun t => ω₂ ^ 2 * g₂ t - deriv (deriv g₂) t) r := by
  have h1 : pairAlpha' z g₁ g₂ = pairAlpha z (fun t => g₁ (-t)) (fun t => g₂ (-t)) :=
    funext (pairAlpha'_eq_pairAlpha z g₁ g₂)
  rw [h1, kgPairOp_pairAlpha z ω₁ ω₂ (fun t => g₁ (-t)) (fun t => g₂ (-t))
    (hg₁_sm.comp contDiff_neg) (hg₁_supp.comp_homeomorph (Homeomorph.neg ℝ))
    (hg₂_sm.comp contDiff_neg) (hg₂_supp.comp_homeomorph (Homeomorph.neg ℝ)) r,
    pairAlpha'_eq_pairAlpha]
  have hd2_neg : ∀ (g : ℝ → ℂ), ContDiff ℝ ∞ g → ∀ s : ℝ, deriv (deriv (fun t => g (-t))) s = deriv (deriv g) (-s) := by
    intro g hg s
    have h1' : deriv (fun t => g (-t)) = fun u => -deriv g (-u) := funext fun u => by
      have := (hg.differentiable (by simp) (-u)).hasDerivAt.scomp u (hasDerivAt_neg u)
      simpa only [Function.comp_def, neg_one_smul] using this.deriv
    rw [h1']
    have h2' := (((((contDiff_succ_iff_deriv (n := ∞)).mp hg).2.2).differentiable (by simp) (-s)).hasDerivAt.scomp s
      (hasDerivAt_neg s)).neg
    have h2'_d : deriv (fun u : ℝ => -deriv g (-u)) s = deriv (deriv g) (-s) := by
      simpa only [Function.comp_def, Pi.neg_def, neg_one_smul, neg_neg] using h2'.deriv
    exact h2'_d
  simp_rw [hd2_neg g₁ hg₁_sm, hd2_neg g₂ hg₂_sm]

/-- Smoothness and compact support of `pairAlpha' z g₁ g₂`. -/
theorem pairAlpha'_smooth_compact (z : ℝ) (g₁ g₂ : ℝ → ℂ)
    (hg₁_sm : ContDiff ℝ ∞ g₁) (hg₁_supp : HasCompactSupport g₁)
    (hg₂_sm : ContDiff ℝ ∞ g₂) (hg₂_supp : HasCompactSupport g₂) :
    ContDiff ℝ ∞ (pairAlpha' z g₁ g₂) ∧ HasCompactSupport (pairAlpha' z g₁ g₂) := by
  have h1 : pairAlpha' z g₁ g₂ = pairAlpha z (fun t => g₁ (-t)) (fun t => g₂ (-t)) :=
    funext (pairAlpha'_eq_pairAlpha z g₁ g₂)
  rw [h1]
  exact pairAlpha_smooth_compact z _ _ (hg₁_sm.comp contDiff_neg)
    (hg₁_supp.comp_homeomorph (Homeomorph.neg ℝ)) (hg₂_sm.comp contDiff_neg)
    (hg₂_supp.comp_homeomorph (Homeomorph.neg ℝ))

end
end IsingNontrivialScattering.Proofs
