-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.Main
public import IsingNontrivialScattering.Proofs.Sec4CoordMonotoneAndL2
public import IsingNontrivialScattering.Proofs.Sec4ContinuumEq44
public import IsingNontrivialScattering.Proofs.Sec4CenteredMeshBridge
public import IsingNontrivialScattering.Proofs.Sec4PairMajorants
public import IsingNontrivialScattering.Proofs.Sec4WeakMajorantAndQuadric
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology Set

/-! ### Section 4.1: Unified Lattice-to-Continuum Bridge for Pair Majorants and Weighted Eq. (4.4)

Connects ONE shared lattice sequence `(M n, g n, D_diff n)` at mesh `h_n = 1 / M n` to both:
1. Continuum pair majorants (`C_D = 1`) and absolute continuity `μ_D = volume.withDensity (ofReal ∘ D_dens)`
   directly from lattice Huang Eq. (2.5), four-point weak moment convergence, and centered local `L¹`
   convergence of `g n → G`;
2. Continuum weighted four-current inequality Eq. (4.4) for every cube size `N : ℕ`,
   using `N * M n` cells per half-side so the mesh step `N / (N * M n) = 1 / M n` matches the
   exact same lattice sequence `(g n, D_diff n)` for every `N ≥ 1`. -/

/-- Piecewise-constant difference-space four-point density on `Vec3 × Vec3 × Vec3` from `D_diff`. -/
def floorDCont (h : ℝ) (D_diff : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → ℝ)
    (u : Vec3 × Vec3 × Vec3) : ℝ :=
  D_diff (floorIdx3 h u.1, floorIdx3 h u.2.1, floorIdx3 h u.2.2)

/-- First lattice-floor pair-product majorant (`13|24`): `g (⌊u₁/h⌋ - ⌊u₃/h⌋) * g (⌊u₂/h⌋)`. -/
def latPairProd1 (h : ℝ) (g : (ℤ × ℤ × ℤ) → ℝ) (u : Vec3 × Vec3 × Vec3) : ℝ :=
  floorDiffInterp h g u.1 u.2.2 * g (floorIdx3 h u.2.1)

/-- Second lattice-floor pair-product majorant (`12|34`): `g (⌊u₁/h⌋ - ⌊u₂/h⌋) * g (⌊u₃/h⌋)`. -/
def latPairProd2 (h : ℝ) (g : (ℤ × ℤ × ℤ) → ℝ) (u : Vec3 × Vec3 × Vec3) : ℝ :=
  floorDiffInterp h g u.1 u.2.1 * g (floorIdx3 h u.2.2)

/-- Fractional cell remainder `x - h * ⌊x/h⌋ ∈ [0, h)³`. -/
def cellRem3 (h : ℝ) (x : Vec3) : Vec3 :=
  (x.1 - h * (⌊x.1 / h⌋ : ℝ), x.2.1 - h * (⌊x.2.1 / h⌋ : ℝ), x.2.2 - h * (⌊x.2.2 / h⌋ : ℝ))

lemma floor_sub_floor_eq_floor_add_rem {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    ⌊a / h⌋ - ⌊b / h⌋ = ⌊(a - b + (b - h * (⌊b / h⌋ : ℝ))) / h⌋ := by
  have hne : h ≠ 0 := hh.ne'
  have hrew : (a - b + (b - h * (⌊b / h⌋ : ℝ))) / h = a / h - (⌊b / h⌋ : ℝ) := by
    field_simp [hne]; ring
  rw [hrew, Int.floor_sub_intCast]

lemma cellRem3_norm_le {h : ℝ} (hh : 0 < h) (x : Vec3) :
    norm3 (cellRem3 h x) ≤ Real.sqrt 3 * h := by
  have h1D : ∀ t : ℝ, 0 ≤ t - h * (⌊t / h⌋ : ℝ) ∧ t - h * (⌊t / h⌋ : ℝ) ≤ h := fun t => by
    have hfl := Int.floor_le (t / h)
    have hlt := Int.lt_floor_add_one (t / h)
    have hmul1 : (⌊t / h⌋ : ℝ) * h ≤ t := (le_div_iff₀ hh).mp hfl
    have hmul2 : t < ((⌊t / h⌋ : ℝ) + 1) * h := (div_lt_iff₀ hh).mp hlt
    exact ⟨by linarith, by linarith⟩
  have h1 := h1D x.1
  have h2 := h1D x.2.1
  have h3 := h1D x.2.2
  unfold norm3 normSq3 dot3 cellRem3
  dsimp only
  calc Real.sqrt ((x.1 - h * ↑⌊x.1 / h⌋) * (x.1 - h * ↑⌊x.1 / h⌋) +
        (x.2.1 - h * ↑⌊x.2.1 / h⌋) * (x.2.1 - h * ↑⌊x.2.1 / h⌋) +
        (x.2.2 - h * ↑⌊x.2.2 / h⌋) * (x.2.2 - h * ↑⌊x.2.2 / h⌋))
      ≤ Real.sqrt (3 * h ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = Real.sqrt 3 * h := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hh.le]

lemma floorDiffInterp_eq_meshInterp1 {M : ℕ} (hM : 0 < M) (g : (ℤ × ℤ × ℤ) → ℝ) (x y : Vec3) :
    floorDiffInterp (1 / (M : ℝ)) g x y =
      meshInterp1 1 M g (add3 (sub3 x y) (cellRem3 (1 / (M : ℝ)) y)) := by
  have hh : 0 < 1 / (M : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr hM)
  unfold floorDiffInterp meshInterp1 subZ3 floorIdx3 add3 sub3 cellRem3
  dsimp only
  rw [floor_sub_floor_eq_floor_add_rem hh x.1 y.1,
    floor_sub_floor_eq_floor_add_rem hh x.2.1 y.2.1,
    floor_sub_floor_eq_floor_add_rem hh x.2.2 y.2.2]

private lemma cube3_measurableSet_l2 (R : ℝ) : MeasurableSet (cube3 R) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

private lemma cube3_volume_l2 {R : ℝ} (hR : 0 ≤ R) :
    volume (cube3 R) = ENNReal.ofReal ((2 * R) ^ 3) := by
  unfold cube3
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

private lemma cube3_volume_ne_top_l2 {R : ℝ} (hR : 0 ≤ R) : volume (cube3 R) ≠ ⊤ := by
  rw [cube3_volume_l2 hR]; exact ENNReal.ofReal_ne_top

private lemma mp_add_right_vec3_l2 (t : Vec3) :
    MeasurePreserving (fun x : Vec3 => add3 x t) volume volume := by
  have h1 := measurePreserving_add_right (volume : Measure ℝ) t.1
  have h2 := measurePreserving_add_right (volume : Measure ℝ) t.2.1
  have h3 := measurePreserving_add_right (volume : Measure ℝ) t.2.2
  have hp : MeasurePreserving (Prod.map (fun a : ℝ => a + t.1)
      (Prod.map (fun a : ℝ => a + t.2.1) (fun a : ℝ => a + t.2.2))) volume volume := by
    simpa only [Measure.volume_eq_prod] using h1.prod (h2.prod h3)
  have heq : (fun x : Vec3 => add3 x t) =
      Prod.map (fun a : ℝ => a + t.1) (Prod.map (fun a : ℝ => a + t.2.1) (fun a : ℝ => a + t.2.2)) := by
    ext ⟨a, b, c⟩ <;> rfl
  rwa [heq]

private lemma mp_sub_right_vec3_l2 (t : Vec3) :
    MeasurePreserving (fun x : Vec3 => sub3 x t) volume volume := by
  have h1 := measurePreserving_sub_right (volume : Measure ℝ) t.1
  have h2 := measurePreserving_sub_right (volume : Measure ℝ) t.2.1
  have h3 := measurePreserving_sub_right (volume : Measure ℝ) t.2.2
  have hp : MeasurePreserving (Prod.map (fun a : ℝ => a - t.1)
      (Prod.map (fun a : ℝ => a - t.2.1) (fun a : ℝ => a - t.2.2))) volume volume := by
    simpa only [Measure.volume_eq_prod] using h1.prod (h2.prod h3)
  have heq : (fun x : Vec3 => sub3 x t) =
      Prod.map (fun a : ℝ => a - t.1) (Prod.map (fun a : ℝ => a - t.2.1) (fun a : ℝ => a - t.2.2)) := by
    ext ⟨a, b, c⟩ <;> rfl
  rwa [heq]

private def addRightEquiv_l2 (t : Vec3) : Vec3 ≃ᵐ Vec3 where
  toFun x := add3 x t
  invFun x := sub3 x t
  left_inv x := by unfold add3 sub3; ext <;> dsimp only <;> ring
  right_inv x := by unfold add3 sub3; ext <;> dsimp only <;> ring
  measurable_toFun := by change Measurable (fun x : Vec3 => (x.1 + t.1, x.2.1 + t.2.1, x.2.2 + t.2.2)); fun_prop
  measurable_invFun := by change Measurable (fun x : Vec3 => (x.1 - t.1, x.2.1 - t.2.1, x.2.2 - t.2.2)); fun_prop

private def subRightEquiv_l2 (t : Vec3) : Vec3 ≃ᵐ Vec3 where
  toFun x := sub3 x t
  invFun x := add3 x t
  left_inv x := by unfold add3 sub3; ext <;> dsimp only <;> ring
  right_inv x := by unfold add3 sub3; ext <;> dsimp only <;> ring
  measurable_toFun := by change Measurable (fun x : Vec3 => (x.1 - t.1, x.2.1 - t.2.1, x.2.2 - t.2.2)); fun_prop
  measurable_invFun := by change Measurable (fun x : Vec3 => (x.1 + t.1, x.2.1 + t.2.1, x.2.2 + t.2.2)); fun_prop

private lemma measurable_floorIdx3_l2 (h : ℝ) : Measurable (floorIdx3 h) := by
  have hm1 : Measurable (fun t : ℝ => ⌊t / h⌋) := Int.floor_mono.measurable.comp (measurable_id.div_const h)
  exact (hm1.comp measurable_fst).prodMk
    ((hm1.comp (measurable_fst.comp measurable_snd)).prodMk
      (hm1.comp (measurable_snd.comp measurable_snd)))

private lemma measurable_floorDiffInterp_l2 (h : ℝ) (g : (ℤ × ℤ × ℤ) → ℝ) :
    Measurable (fun p : Vec3 × Vec3 => floorDiffInterp h g p.1 p.2) := by
  have h1 : Measurable (fun p : Vec3 × Vec3 => (floorIdx3 h p.1, floorIdx3 h p.2)) :=
    ((measurable_floorIdx3_l2 h).comp measurable_fst).prodMk
      ((measurable_floorIdx3_l2 h).comp measurable_snd)
  exact (measurable_of_countable (f := fun q : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) => g (subZ3 q.1 q.2))).comp h1

private lemma floorIdx3_finite_on_cube3 {R h : ℝ} (_hR : 0 ≤ R) (hh : 0 < h) :
    Set.Finite (floorIdx3 h '' cube3 R) := by
  have h1d : Set.Finite ((fun t : ℝ => ⌊t / h⌋) '' Set.Icc (-R) R) := by
    refine (Set.finite_Icc ⌊(-R) / h⌋ ⌊R / h⌋).subset ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right ht.1 hh.le),
      Int.floor_mono (div_le_div_of_nonneg_right ht.2 hh.le)⟩
  refine (h1d.prod (h1d.prod h1d)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨x.1, hx.1, rfl⟩, ⟨x.2.1, hx.2.1, rfl⟩, ⟨x.2.2, hx.2.2, rfl⟩⟩

private lemma floorDiffInterp_integrableOn_cube3_prod {R h : ℝ} (hR : 0 ≤ R) (hh : 0 < h)
    (g : (ℤ × ℤ × ℤ) → ℝ) :
    IntegrableOn (fun p : Vec3 × Vec3 => floorDiffInterp h g p.1 p.2) (cube3 R ×ˢ cube3 R) volume := by
  have hfin1 := floorIdx3_finite_on_cube3 hR hh
  have hfin2 : Set.Finite ((fun p : Vec3 × Vec3 => (floorIdx3 h p.1, floorIdx3 h p.2)) '' (cube3 R ×ˢ cube3 R)) := by
    refine (hfin1.prod hfin1).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p.1, hp.1, rfl⟩, ⟨p.2, hp.2, rfl⟩⟩
  have hfin_vals : Set.Finite ((fun p : Vec3 × Vec3 => ‖floorDiffInterp h g p.1 p.2‖) '' (cube3 R ×ˢ cube3 R)) :=
    (hfin2.image (fun q : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) => ‖g (subZ3 q.1 q.2)‖)).subset (by
      rintro _ ⟨p, hp, rfl⟩; exact ⟨(floorIdx3 h p.1, floorIdx3 h p.2), ⟨p, hp, rfl⟩, rfl⟩)
  obtain ⟨B, hB⟩ := hfin_vals.bddAbove
  have hvol : volume (cube3 R ×ˢ cube3 R) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (cube3_volume_ne_top_l2 hR) (cube3_volume_ne_top_l2 hR)
  refine (integrableOn_const (C := B) (hs := hvol)).mono'
    (measurable_floorDiffInterp_l2 h g).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem ((cube3_measurableSet_l2 R).prod (cube3_measurableSet_l2 R))] with p hp
  exact hB ⟨p, hp, rfl⟩

/-- **Uniform `L²` translation continuity on `cube3 (2R)`:**
If `H²` is integrable on `cube3 (2R + 1)`, then `sup_{norm3 t < δ} ∫_{cube3 (2R)} (H(z + t) - H z)² → 0`
as `δ → 0`, proved by symmetric truncation + dominated convergence + `sec4_L1_translation_uniform_small`. -/
theorem sec4_L2_translation_uniform_small {R : ℝ} (hR : 0 < R)
    (H : Vec3 → ℝ) (hH_meas : AEStronglyMeasurable H (volume.restrict (cube3 (2 * R + 1))))
    (hH2 : IntegrableOn (fun z => (H z) ^ 2) (cube3 (2 * R + 1)) volume) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ t : Vec3, norm3 t < δ →
        (∫ z in cube3 (2 * R), (H (add3 z t) - H z) ^ 2) < ε := by
  intro ε hε
  let clip : ℕ → Vec3 → ℝ := fun K z => max (-(K : ℝ)) (min (K : ℝ) (H z))
  have hclip_abs : ∀ K z, |clip K z| ≤ (K : ℝ) := fun K z => by
    dsimp only [clip]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) K]) (min_le_left _ _)⟩
  have hclip_diff_le : ∀ K z, (H z - clip K z) ^ 2 ≤ (H z) ^ 2 := fun K z => by
    dsimp only [clip]
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    rcases le_or_gt (H z) (-(K : ℝ)) with h1 | h1
    · rw [min_eq_right (by linarith), max_eq_left h1]; nlinarith
    · rcases le_or_gt (H z) (K : ℝ) with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1.le, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [min_eq_left h2.le, max_eq_right (by linarith)]; nlinarith
  have hclip_meas : ∀ K, AEStronglyMeasurable (clip K) (volume.restrict (cube3 (2 * R + 1))) := fun K =>
    aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf hH_meas)
  have hclip_tendsto : Tendsto (fun K : ℕ => ∫ z in cube3 (2 * R + 1), (H z - clip K z) ^ 2) atTop (nhds 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun K z => (H z - clip K z) ^ 2) (f := fun _ => (0 : ℝ)) (fun z => (H z) ^ 2)
      (fun K => (hH_meas.sub (hclip_meas K)).pow 2) hH2
      (fun K => Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hclip_diff_le K z)
      (Eventually.of_forall fun z => by
        obtain ⟨K₀, hK₀⟩ := exists_nat_gt |H z|
        have hev : ∀ᶠ K : ℕ in atTop, (H z - clip K z) ^ 2 = 0 := by
          filter_upwards [Filter.eventually_ge_atTop K₀] with K hK
          have hle : |H z| ≤ (K : ℝ) := le_trans hK₀.le (Nat.cast_le.mpr hK)
          have h1 := (abs_le.mp hle).1
          have h2 := (abs_le.mp hle).2
          dsimp only [clip]
          rw [min_eq_right h2, max_eq_right h1, sub_self]; ring
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
    simpa [integral_zero] using h
  obtain ⟨K, hK_small⟩ := Metric.tendsto_atTop.mp hclip_tendsto (ε / 12) (by positivity)
  have hK_lt : ∫ z in cube3 (2 * R + 1), (H z - clip K z) ^ 2 < ε / 12 := by
    have h1 := hK_small K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
    exact h1
  have hclip_int : IntegrableOn (clip K) (cube3 (2 * R + 1)) volume := by
    refine (integrableOn_const (C := (K : ℝ)) (hs := cube3_volume_ne_top_l2 (by positivity))).mono'
      (hclip_meas K) (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hclip_abs K z)
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_L1⟩ := sec4_L1_translation_uniform_small hR (clip K) hclip_int
    (ε / (6 * (2 * (K : ℝ) + 1))) (by positivity)
  refine ⟨δ, hδ_pos, hδ_le1, fun t ht => ?_⟩
  have hcoord : |t.1| ≤ norm3 t ∧ |t.2.1| ≤ norm3 t ∧ |t.2.2| ≤ norm3 t := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))
  have ht1 : norm3 t < 1 := lt_of_lt_of_le ht hδ_le1
  have him_sub : (fun z : Vec3 => add3 z t) '' cube3 (2 * R) ⊆ cube3 (2 * R + 1) := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [cube3, add3, Set.mem_prod, Set.mem_Icc] at hz ⊢
    exact ⟨⟨by linarith [(abs_le.mp (le_trans hcoord.1 ht1.le)).1], by linarith [(abs_le.mp (le_trans hcoord.1 ht1.le)).2]⟩,
      ⟨by linarith [(abs_le.mp (le_trans hcoord.2.1 ht1.le)).1], by linarith [(abs_le.mp (le_trans hcoord.2.1 ht1.le)).2]⟩,
      ⟨by linarith [(abs_le.mp (le_trans hcoord.2.2 ht1.le)).1], by linarith [(abs_le.mp (le_trans hcoord.2.2 ht1.le)).2]⟩⟩
  have hsub_cube : cube3 (2 * R) ⊆ cube3 (2 * R + 1) := fun z hz => by
    simp only [cube3, Set.mem_prod, Set.mem_Icc] at hz ⊢
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmp := mp_add_right_vec3_l2 t
  have hemb := (addRightEquiv_l2 t).measurableEmbedding
  have him_pre : (fun z : Vec3 => add3 z t) ⁻¹' ((fun z : Vec3 => add3 z t) '' cube3 (2 * R)) = cube3 (2 * R) :=
    Set.preimage_image_eq _ (addRightEquiv_l2 t).injective
  have hshift_int : ∀ F : Vec3 → ℝ, IntegrableOn F (cube3 (2 * R + 1)) volume →
      IntegrableOn (fun z => F (add3 z t)) (cube3 (2 * R)) volume := fun F hF => by
    have h1 := (hmp.integrableOn_comp_preimage hemb (f := F) (s := (fun z : Vec3 => add3 z t) '' cube3 (2 * R))).mpr
      (hF.mono_set him_sub)
    rw [him_pre] at h1; exact h1
  have hdiff_int : IntegrableOn (fun z => (H z - clip K z) ^ 2) (cube3 (2 * R + 1)) volume :=
    hH2.mono' ((hH_meas.sub (hclip_meas K)).pow 2) (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hclip_diff_le K z)
  have hshift_H2 : IntegrableOn (fun z => (H (add3 z t)) ^ 2) (cube3 (2 * R)) volume := hshift_int _ hH2
  have hshift_diff : IntegrableOn (fun z => (H (add3 z t) - clip K (add3 z t)) ^ 2) (cube3 (2 * R)) volume :=
    hshift_int _ hdiff_int
  have hbase_diff : IntegrableOn (fun z => (H z - clip K z) ^ 2) (cube3 (2 * R)) volume :=
    hdiff_int.mono_set hsub_cube
  have hclip_shift : IntegrableOn (fun z => clip K (add3 z t)) (cube3 (2 * R)) volume := hshift_int _ hclip_int
  have hclip_L1_int : IntegrableOn (fun z => |clip K (add3 z t) - clip K z|) (cube3 (2 * R)) volume :=
    (hclip_shift.sub (hclip_int.mono_set hsub_cube)).abs
  have hH_shift_meas : AEStronglyMeasurable (fun z => H (add3 z t)) (volume.restrict (cube3 (2 * R))) := by
    have h1 : IntegrableOn H (cube3 (2 * R + 1)) volume := by
      refine ((integrableOn_const (C := (1 : ℝ)) (hs := cube3_volume_ne_top_l2 (by positivity))).add hH2).mono'
        hH_meas (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (|H z| - 1), sq_abs (H z)])
    exact (hshift_int H h1).1
  have h_lhs_int : IntegrableOn (fun z => (H (add3 z t) - H z) ^ 2) (cube3 (2 * R)) volume := by
    refine ((hshift_H2.const_mul 2).add ((hH2.mono_set hsub_cube).const_mul 2)).mono'
      ((hH_shift_meas.sub (hH_meas.mono_measure (Measure.restrict_mono hsub_cube le_rfl))).pow 2)
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (H (add3 z t) + H z)])
  have hpt : ∀ z ∈ cube3 (2 * R),
      (H (add3 z t) - H z) ^ 2 ≤
        3 * (H (add3 z t) - clip K (add3 z t)) ^ 2 +
        3 * (2 * (K : ℝ)) * |clip K (add3 z t) - clip K z| +
        3 * (H z - clip K z) ^ 2 := fun z _ => by
    set a := H (add3 z t) - clip K (add3 z t)
    set b := clip K (add3 z t) - clip K z
    set c := clip K z - H z
    have hsum : H (add3 z t) - H z = a + b + c := by dsimp only [a, b, c]; ring
    have hsq3 : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    have hb_le : |b| ≤ 2 * (K : ℝ) := by
      calc |b| ≤ |clip K (add3 z t)| + |clip K z| := abs_sub _ _
        _ ≤ (K : ℝ) + (K : ℝ) := add_le_add (hclip_abs K _) (hclip_abs K _)
        _ = 2 * (K : ℝ) := by ring
    have hb2 : b ^ 2 ≤ (2 * (K : ℝ)) * |b| := by
      rw [← sq_abs b, sq]; exact mul_le_mul_of_nonneg_right hb_le (abs_nonneg b)
    have hc2 : c ^ 2 = (H z - clip K z) ^ 2 := by dsimp only [c]; ring
    rw [hsum, ← hc2]
    linarith [mul_le_mul_of_nonneg_left hb2 (show (0 : ℝ) ≤ 3 by norm_num)]
  have h12_int : IntegrableOn (fun z =>
      3 * (H (add3 z t) - clip K (add3 z t)) ^ 2 +
      3 * (2 * (K : ℝ)) * |clip K (add3 z t) - clip K z|) (cube3 (2 * R)) volume :=
    (hshift_diff.const_mul 3).add (hclip_L1_int.const_mul (3 * (2 * (K : ℝ))))
  have h123_int : IntegrableOn (fun z =>
      3 * (H (add3 z t) - clip K (add3 z t)) ^ 2 +
      3 * (2 * (K : ℝ)) * |clip K (add3 z t) - clip K z| +
      3 * (H z - clip K z) ^ 2) (cube3 (2 * R)) volume :=
    h12_int.add (hbase_diff.const_mul 3)
  have hmono := setIntegral_mono_on h_lhs_int h123_int (cube3_measurableSet_l2 (2 * R)) hpt
  rw [integral_add h12_int (hbase_diff.const_mul 3),
    integral_add (hshift_diff.const_mul 3) (hclip_L1_int.const_mul (3 * (2 * (K : ℝ)))),
    integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  have ht1_le : ∫ z in cube3 (2 * R), (H (add3 z t) - clip K (add3 z t)) ^ 2 ≤
      ∫ w in cube3 (2 * R + 1), (H w - clip K w) ^ 2 := by
    have heq := hmp.setIntegral_preimage_emb hemb (fun w => (H w - clip K w) ^ 2)
      ((fun z : Vec3 => add3 z t) '' cube3 (2 * R))
    rw [him_pre] at heq; rw [heq]
    exact setIntegral_mono_set hdiff_int (Eventually.of_forall fun _ => sq_nonneg _) him_sub.eventuallyLE
  have ht3_le : ∫ z in cube3 (2 * R), (H z - clip K z) ^ 2 ≤
      ∫ w in cube3 (2 * R + 1), (H w - clip K w) ^ 2 :=
    setIntegral_mono_set hdiff_int (Eventually.of_forall fun _ => sq_nonneg _) hsub_cube.eventuallyLE
  have ht2_lt : 3 * (2 * (K : ℝ)) * ∫ z in cube3 (2 * R), |clip K (add3 z t) - clip K z| < ε / 2 := by
    have hK_nn : 0 ≤ 2 * (K : ℝ) := by positivity
    have h1 := hδ_L1 t ht
    have h2 : 3 * (2 * (K : ℝ)) * ∫ z in cube3 (2 * R), |clip K (add3 z t) - clip K z| ≤
        3 * (2 * (K : ℝ)) * (ε / (6 * (2 * (K : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left h1.le (by positivity)
    have h3 : 3 * (2 * (K : ℝ)) * (ε / (6 * (2 * (K : ℝ) + 1))) < ε / 2 := by
      have hden : 0 < 6 * (2 * (K : ℝ) + 1) := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ hden zero_lt_two]
      nlinarith
    exact lt_of_le_of_lt h2 h3
  linarith

/-- **Asymptotic Half-Cell `L²` Convergence Transfer (`centeredMeshInterp1 → meshInterp1`):**
If `centeredMeshInterp1 1 (M n) (g n) → G` in `L²(cube3 (2R + 1))` with `M n → ∞`, then
`meshInterp1 1 (M n) (g n) → G` in `L²(cube3 (2R))`. -/
theorem sec4_meshInterp1_L2_tendsto_of_centered {R : ℝ} (hR : 0 < R)
    (M : ℕ → ℕ) (hM_pos : ∀ n, 0 < M n) (hM_top : Tendsto M atTop atTop)
    (g : ℕ → (ℤ × ℤ × ℤ) → ℝ) (G : Vec3 → ℝ)
    (hG_meas : AEStronglyMeasurable G (volume.restrict (cube3 (2 * R + 1))))
    (hG2_int : IntegrableOn (fun z => (G z) ^ 2) (cube3 (2 * R + 1)) volume)
    (hcent_meas : ∀ n, AEStronglyMeasurable (centeredMeshInterp1 1 (M n) (g n)) (volume.restrict (cube3 (2 * R + 1))))
    (hcent2_int : ∀ n, IntegrableOn (fun w => (centeredMeshInterp1 1 (M n) (g n) w) ^ 2) (cube3 (2 * R + 1)) volume)
    (hcent_L2 : Tendsto (fun n => ∫ w in cube3 (2 * R + 1),
      (centeredMeshInterp1 1 (M n) (g n) w - G w) ^ 2) atTop (nhds 0)) :
    Tendsto (fun n => ∫ z in cube3 (2 * R),
      (meshInterp1 1 (M n) (g n) z - G z) ^ 2) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_shift⟩ :=
    sec4_L2_translation_uniform_small hR G hG_meas hG2_int (ε / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hcent_L2 (ε / 4) (by positivity)
  have hM_real : Tendsto (fun n => (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM_top
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp hM_real (max 1 (Real.sqrt 3 / (2 * δ)) + 1))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hM_gt : max 1 (Real.sqrt 3 / (2 * δ)) < (M n : ℝ) := by
    have := hN₂ n (le_trans (le_max_right _ _) hn); linarith
  have hM_pos_r : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (hM_pos n)
  set h : ℝ := 1 / (M n : ℝ)
  set t : Vec3 := (-(h / 2), -(h / 2), -(h / 2))
  have hh_le1 : h / 2 ≤ 1 := by
    have h1 : (1 : ℝ) < (M n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
    dsimp [h]; rw [div_le_one zero_lt_two, div_le_iff₀ hM_pos_r]; linarith
  have ht_norm : norm3 t < δ := by
    have h2 : Real.sqrt 3 / (2 * δ) < (M n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
    have ht_eq : norm3 t = Real.sqrt 3 * (h / 2) := by
      unfold norm3 normSq3 dot3 t; dsimp only
      have hpos : 0 ≤ h / 2 := by dsimp [h]; positivity
      have hsq : -(h / 2) * -(h / 2) + -(h / 2) * -(h / 2) + -(h / 2) * -(h / 2) = 3 * (h / 2) ^ 2 := by ring
      rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hpos]
    rw [ht_eq]; dsimp [h]
    have h2' : Real.sqrt 3 < (M n : ℝ) * (2 * δ) := (div_lt_iff₀ (by positivity)).mp h2
    have h3 : Real.sqrt 3 * (1 / (M n : ℝ) / 2) = Real.sqrt 3 / (2 * (M n : ℝ)) := by ring
    rw [h3, div_lt_iff₀ (by positivity)]; linarith
  have hmp := mp_add_right_vec3_l2 t
  have hemb := (addRightEquiv_l2 t).measurableEmbedding
  have him_sub : (fun z : Vec3 => add3 z t) '' cube3 (2 * R) ⊆ cube3 (2 * R + 1) := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [cube3, add3, t, Set.mem_prod, Set.mem_Icc] at hz ⊢
    have hh0 : 0 ≤ h / 2 := by dsimp [h]; positivity
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub_cube : cube3 (2 * R) ⊆ cube3 (2 * R + 1) := fun z hz => by
    simp only [cube3, Set.mem_prod, Set.mem_Icc] at hz ⊢
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have him_pre : (fun z : Vec3 => add3 z t) ⁻¹' ((fun z : Vec3 => add3 z t) '' cube3 (2 * R)) = cube3 (2 * R) :=
    Set.preimage_image_eq _ (addRightEquiv_l2 t).injective
  have hshift_int : ∀ F : Vec3 → ℝ, IntegrableOn F (cube3 (2 * R + 1)) volume →
      IntegrableOn (fun z => F (add3 z t)) (cube3 (2 * R)) volume := fun F hF => by
    have h1 := (hmp.integrableOn_comp_preimage hemb (f := F) (s := (fun z : Vec3 => add3 z t) '' cube3 (2 * R))).mpr
      (hF.mono_set him_sub)
    rw [him_pre] at h1; exact h1
  have hdiff_base : IntegrableOn (fun w => (centeredMeshInterp1 1 (M n) (g n) w - G w) ^ 2)
      (cube3 (2 * R + 1)) volume := by
    refine (((hcent2_int n).const_mul 2).add (hG2_int.const_mul 2)).mono'
      (((hcent_meas n).sub hG_meas).pow 2) (Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (centeredMeshInterp1 1 (M n) (g n) w + G w)])
  have hdiff_shift : IntegrableOn (fun z => (centeredMeshInterp1 1 (M n) (g n) (add3 z t) - G (add3 z t)) ^ 2)
      (cube3 (2 * R)) volume := hshift_int _ hdiff_base
  have hG_int1 : IntegrableOn G (cube3 (2 * R + 1)) volume := by
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := cube3_volume_ne_top_l2 (by positivity))).add hG2_int).mono'
      hG_meas (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (|G z| - 1), sq_abs (G z)])
  have hcent_int1 : IntegrableOn (centeredMeshInterp1 1 (M n) (g n)) (cube3 (2 * R + 1)) volume := by
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := cube3_volume_ne_top_l2 (by positivity))).add (hcent2_int n)).mono'
      (hcent_meas n) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (|centeredMeshInterp1 1 (M n) (g n) z| - 1), sq_abs (centeredMeshInterp1 1 (M n) (g n) z)])
  have hG_shift_diff : IntegrableOn (fun z => (G (add3 z t) - G z) ^ 2) (cube3 (2 * R)) volume := by
    refine (((hshift_int _ hG2_int).const_mul 2).add ((hG2_int.mono_set hsub_cube).const_mul 2)).mono'
      (((hshift_int _ hG_int1).1.sub (hG_meas.mono_measure (Measure.restrict_mono hsub_cube le_rfl))).pow 2)
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (G (add3 z t) + G z)])
  have hcent_G_diff : IntegrableOn (fun z => (centeredMeshInterp1 1 (M n) (g n) (add3 z t) - G z) ^ 2)
      (cube3 (2 * R)) volume := by
    refine (((hshift_int _ (hcent2_int n)).const_mul 2).add ((hG2_int.mono_set hsub_cube).const_mul 2)).mono'
      (((hshift_int _ hcent_int1).1.sub (hG_meas.mono_measure (Measure.restrict_mono hsub_cube le_rfl))).pow 2)
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (centeredMeshInterp1 1 (M n) (g n) (add3 z t) + G z)])
  have hae : ∀ᵐ z : Vec3 ∂(volume.restrict (cube3 (2 * R))),
      meshInterp1 1 (M n) (g n) z = centeredMeshInterp1 1 (M n) (g n) (add3 z t) :=
    ae_restrict_of_ae (sec4_meshInterp1_ae_eq_centered_shift zero_lt_one (hM_pos n) (g n))
  have hcongr : (∫ z in cube3 (2 * R), (meshInterp1 1 (M n) (g n) z - G z) ^ 2) =
      ∫ z in cube3 (2 * R), (centeredMeshInterp1 1 (M n) (g n) (add3 z t) - G z) ^ 2 :=
    integral_congr_ae (hae.mono fun z hz => by dsimp only; rw [hz])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _), hcongr]
  have htri : ∫ z in cube3 (2 * R), (centeredMeshInterp1 1 (M n) (g n) (add3 z t) - G z) ^ 2 ≤
      2 * (∫ z in cube3 (2 * R), (centeredMeshInterp1 1 (M n) (g n) (add3 z t) - G (add3 z t)) ^ 2) +
      2 * (∫ z in cube3 (2 * R), (G (add3 z t) - G z) ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hdiff_shift.const_mul 2) (hG_shift_diff.const_mul 2)]
    refine setIntegral_mono_on hcent_G_diff ((hdiff_shift.const_mul 2).add (hG_shift_diff.const_mul 2))
      (cube3_measurableSet_l2 (2 * R)) fun z _ => by
        nlinarith [sq_nonneg ((centeredMeshInterp1 1 (M n) (g n) (add3 z t) - G (add3 z t)) - (G (add3 z t) - G z))]
  have hterm1 : ∫ z in cube3 (2 * R), (centeredMeshInterp1 1 (M n) (g n) (add3 z t) - G (add3 z t)) ^ 2 ≤
      ∫ w in cube3 (2 * R + 1), (centeredMeshInterp1 1 (M n) (g n) w - G w) ^ 2 := by
    have heq := hmp.setIntegral_preimage_emb hemb
      (fun w => (centeredMeshInterp1 1 (M n) (g n) w - G w) ^ 2) ((fun z : Vec3 => add3 z t) '' cube3 (2 * R))
    rw [him_pre] at heq; rw [heq]
    exact setIntegral_mono_set hdiff_base (Eventually.of_forall fun _ => sq_nonneg _) him_sub.eventuallyLE
  have hpart1 : ∫ w in cube3 (2 * R + 1), (centeredMeshInterp1 1 (M n) (g n) w - G w) ^ 2 < ε / 4 := by
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
    exact h1
  have hpart2 : ∫ z in cube3 (2 * R), (G (add3 z t) - G z) ^ 2 < ε / 4 := hδ_shift t ht_norm
  linarith

/-- **Two-variable `L¹(cube3 R × cube3 R)` convergence of `floorDiffInterp`:**
If `meshInterp1 1 (M n) (g n) → G` in `L¹(cube3 (2R + 1))` with `M n → ∞`, then
`floorDiffInterp (1 / M n) (g n) x y → G (sub3 x y)` in `L¹(cube3 R × cube3 R)`. -/
theorem sec4_floorDiff_L1_tendsto {R : ℝ} (hR : 0 < R)
    (M : ℕ → ℕ) (hM_pos : ∀ n, 0 < M n) (hM_top : Tendsto M atTop atTop)
    (g : ℕ → (ℤ × ℤ × ℤ) → ℝ) (G : Vec3 → ℝ)
    (hG_int : IntegrableOn G (cube3 (2 * R + 1)) volume)
    (hmesh_int : ∀ n, IntegrableOn (meshInterp1 1 (M n) (g n)) (cube3 (2 * R + 1)) volume)
    (hmesh_L1 : Tendsto (fun n => ∫ w in cube3 (2 * R + 1),
      |meshInterp1 1 (M n) (g n) w - G w|) atTop (nhds 0)) :
    Tendsto (fun n => ∫ p in cube3 R ×ˢ cube3 R,
      |floorDiffInterp (1 / (M n : ℝ)) (g n) p.1 p.2 - G (sub3 p.1 p.2)|) atTop (nhds 0) := by
  have hvolR_pos : 0 < (2 * R) ^ 3 := by positivity
  have hvolR_eq : volume (cube3 R) = ENNReal.ofReal ((2 * R) ^ 3) := cube3_volume_l2 hR.le
  have hvolR_ne : volume (cube3 R) ≠ ⊤ := cube3_volume_ne_top_l2 hR.le
  -- `G (sub3 p.1 p.2)` is integrable on `cube3 R × cube3 R` via shear `(x, y) ↦ (x - y, y)`
  have hG_2var : IntegrableOn (fun p : Vec3 × Vec3 => G (sub3 p.1 p.2)) (cube3 R ×ˢ cube3 R) volume := by
    let sh : Vec3 × Vec3 ≃ᵐ Vec3 × Vec3 :=
      { toFun := fun p => (sub3 p.1 p.2, p.2)
        invFun := fun p => (add3 p.1 p.2, p.2)
        left_inv := fun ⟨a, b⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
        right_inv := fun ⟨a, b⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
        measurable_toFun := by
          change Measurable (fun p : Vec3 × Vec3 =>
            ((p.1.1 - p.2.1, p.1.2.1 - p.2.2.1, p.1.2.2 - p.2.2.2), p.2)); fun_prop
        measurable_invFun := by
          change Measurable (fun p : Vec3 × Vec3 =>
            ((p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 + p.2.2.2), p.2)); fun_prop }
    have hmp_sh : MeasurePreserving sh volume volume := by
      refine ⟨sh.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply sh.measurable hs, Measure.volume_eq_prod,
        Measure.prod_apply_symm (sh.measurable hs), Measure.prod_apply_symm hs]
      refine lintegral_congr fun y => ?_
      exact (mp_sub_right_vec3_l2 y).measure_preimage
        (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
    have hprod_G : IntegrableOn (fun q : Vec3 × Vec3 => G q.1) (cube3 (2 * R + 1) ×ˢ cube3 R) volume := by
      unfold IntegrableOn
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      simpa only [mul_one] using hG_int.mul_prod (integrableOn_const (C := (1 : ℝ)) (hs := hvolR_ne))
    have him_sub : sh '' (cube3 R ×ˢ cube3 R) ⊆ cube3 (2 * R + 1) ×ˢ cube3 R := by
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      simp only [sh, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, cube3, sub3, Set.mem_prod, Set.mem_Icc] at hx hy ⊢
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hy⟩
    have hpre := (hmp_sh.integrableOn_comp_preimage sh.measurableEmbedding
      (f := fun q : Vec3 × Vec3 => G q.1) (s := sh '' (cube3 R ×ˢ cube3 R))).mpr
      (hprod_G.mono_set him_sub)
    rwa [Set.preimage_image_eq _ sh.injective] at hpre
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / (3 * (2 * R) ^ 3)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_shift⟩ := sec4_L1_translation_uniform_small hR G hG_int η hη
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hmesh_L1 η hη
  have hM_real : Tendsto (fun n => (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM_top
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp hM_real (max 1 (Real.sqrt 3 / δ) + 1))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hM_gt : max 1 (Real.sqrt 3 / δ) < (M n : ℝ) := by
    have := hN₂ n (le_trans (le_max_right _ _) hn); linarith
  have hM_pos_r : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (hM_pos n)
  set h : ℝ := 1 / (M n : ℝ)
  have hh_pos : 0 < h := div_pos zero_lt_one hM_pos_r
  have hsqrt3_h : Real.sqrt 3 * h < δ := by
    have h2 : Real.sqrt 3 / δ < (M n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
    have h2' : Real.sqrt 3 < (M n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp h2
    dsimp [h]; rw [mul_one_div, div_lt_iff₀ hM_pos_r]; linarith
  have hpart1_n : ∫ w in cube3 (2 * R + 1), |meshInterp1 1 (M n) (g n) w - G w| < η := by
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1
  have hdiff_2var : IntegrableOn (fun p : Vec3 × Vec3 =>
      |floorDiffInterp h (g n) p.1 p.2 - G (sub3 p.1 p.2)|) (cube3 R ×ˢ cube3 R) volume :=
    ((floorDiffInterp_integrableOn_cube3_prod hR.le hh_pos (g n)).sub hG_2var).abs
  have hfub : (∫ p in cube3 R ×ˢ cube3 R, |floorDiffInterp h (g n) p.1 p.2 - G (sub3 p.1 p.2)|) =
      ∫ y in cube3 R, ∫ x in cube3 R, |floorDiffInterp h (g n) x y - G (sub3 x y)| := by
    have hpr : volume.restrict (cube3 R ×ˢ cube3 R) =
        (volume.restrict (cube3 R)).prod (volume.restrict (cube3 R)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hpr, integral_prod_symm _ (by rwa [← hpr])]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _), hfub]
  have hslice : ∀ y ∈ cube3 R,
      (∫ x in cube3 R, |floorDiffInterp h (g n) x y - G (sub3 x y)|) < 2 * η := by
    intro y hy
    set t : Vec3 := cellRem3 h y
    have ht_lt : norm3 t < δ := lt_of_le_of_lt (cellRem3_norm_le hh_pos y) hsqrt3_h
    have ht_lt1 : norm3 t < 1 := lt_of_lt_of_le ht_lt hδ_le1
    have hcoord : |t.1| ≤ norm3 t ∧ |t.2.1| ≤ norm3 t ∧ |t.2.2| ≤ norm3 t := by
      refine ⟨?_, ?_, ?_⟩ <;>
        (unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))
    have hmp_sub := mp_sub_right_vec3_l2 y
    have hemb_sub := (subRightEquiv_l2 y).measurableEmbedding
    have hpre_sub : (fun x : Vec3 => sub3 x y) ⁻¹' ((fun x : Vec3 => sub3 x y) '' cube3 R) = cube3 R :=
      Set.preimage_image_eq _ (subRightEquiv_l2 y).injective
    have him_sub : (fun x : Vec3 => sub3 x y) '' cube3 R ⊆ cube3 (2 * R) := by
      rintro _ ⟨x, hx, rfl⟩
      simp only [cube3, sub3, Set.mem_prod, Set.mem_Icc] at hx hy ⊢
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have him_t : (fun z : Vec3 => add3 z t) '' cube3 (2 * R) ⊆ cube3 (2 * R + 1) := by
      rintro _ ⟨z, hz, rfl⟩
      simp only [cube3, add3, Set.mem_prod, Set.mem_Icc] at hz ⊢
      exact ⟨⟨by linarith [(abs_le.mp (le_trans hcoord.1 ht_lt1.le)).1], by linarith [(abs_le.mp (le_trans hcoord.1 ht_lt1.le)).2]⟩,
        ⟨by linarith [(abs_le.mp (le_trans hcoord.2.1 ht_lt1.le)).1], by linarith [(abs_le.mp (le_trans hcoord.2.1 ht_lt1.le)).2]⟩,
        ⟨by linarith [(abs_le.mp (le_trans hcoord.2.2 ht_lt1.le)).1], by linarith [(abs_le.mp (le_trans hcoord.2.2 ht_lt1.le)).2]⟩⟩
    have hsub_c : cube3 (2 * R) ⊆ cube3 (2 * R + 1) := fun z hz => by
      simp only [cube3, Set.mem_prod, Set.mem_Icc] at hz ⊢
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hmp_t := mp_add_right_vec3_l2 t
    have hemb_t := (addRightEquiv_l2 t).measurableEmbedding
    have hpre_t : (fun z : Vec3 => add3 z t) ⁻¹' ((fun z : Vec3 => add3 z t) '' cube3 (2 * R)) = cube3 (2 * R) :=
      Set.preimage_image_eq _ (addRightEquiv_l2 t).injective
    have hshift_t : ∀ F : Vec3 → ℝ, IntegrableOn F (cube3 (2 * R + 1)) volume →
        IntegrableOn (fun z => F (add3 z t)) (cube3 (2 * R)) volume := fun F hF => by
      have h1 := (hmp_t.integrableOn_comp_preimage hemb_t (f := F) (s := (fun z : Vec3 => add3 z t) '' cube3 (2 * R))).mpr
        (hF.mono_set him_t)
      rwa [hpre_t] at h1
    have hmesh_t := hshift_t _ (hmesh_int n)
    have hG_t := hshift_t _ hG_int
    have hG_2R := hG_int.mono_set hsub_c
    have hcov : (∫ x in cube3 R, |floorDiffInterp h (g n) x y - G (sub3 x y)|) =
        ∫ z in (fun x : Vec3 => sub3 x y) '' cube3 R, |meshInterp1 1 (M n) (g n) (add3 z t) - G z| := by
      have hrew : (fun x : Vec3 => |floorDiffInterp h (g n) x y - G (sub3 x y)|) =
          fun x => |meshInterp1 1 (M n) (g n) (add3 (sub3 x y) t) - G (sub3 x y)| := by
        ext x; rw [floorDiffInterp_eq_meshInterp1 (hM_pos n) (g n) x y]
      rw [hrew]
      have heq := hmp_sub.setIntegral_preimage_emb hemb_sub
        (fun z => |meshInterp1 1 (M n) (g n) (add3 z t) - G z|) ((fun x : Vec3 => sub3 x y) '' cube3 R)
      rwa [hpre_sub] at heq
    rw [hcov]
    have hmono1 : (∫ z in (fun x : Vec3 => sub3 x y) '' cube3 R, |meshInterp1 1 (M n) (g n) (add3 z t) - G z|) ≤
        ∫ z in cube3 (2 * R), |meshInterp1 1 (M n) (g n) (add3 z t) - G z| :=
      setIntegral_mono_set ((hmesh_t.sub hG_2R).abs) (Eventually.of_forall fun _ => abs_nonneg _) him_sub.eventuallyLE
    have htri : (∫ z in cube3 (2 * R), |meshInterp1 1 (M n) (g n) (add3 z t) - G z|) ≤
        (∫ z in cube3 (2 * R), |meshInterp1 1 (M n) (g n) (add3 z t) - G (add3 z t)|) +
        (∫ z in cube3 (2 * R), |G (add3 z t) - G z|) := by
      have hd1 : IntegrableOn (fun z => |meshInterp1 1 (M n) (g n) (add3 z t) - G (add3 z t)|)
          (cube3 (2 * R)) volume := (hmesh_t.sub hG_t).abs
      have hd2 : IntegrableOn (fun z => |G (add3 z t) - G z|) (cube3 (2 * R)) volume :=
        (hG_t.sub hG_2R).abs
      rw [← integral_add hd1 hd2]
      exact setIntegral_mono_on (hmesh_t.sub hG_2R).abs (hd1.add hd2)
        (cube3_measurableSet_l2 (2 * R)) (fun z _ => abs_sub_le _ _ _)
    have ht1 : (∫ z in cube3 (2 * R), |meshInterp1 1 (M n) (g n) (add3 z t) - G (add3 z t)|) ≤
        ∫ w in cube3 (2 * R + 1), |meshInterp1 1 (M n) (g n) w - G w| := by
      have heq := hmp_t.setIntegral_preimage_emb hemb_t
        (fun w => |meshInterp1 1 (M n) (g n) w - G w|) ((fun z : Vec3 => add3 z t) '' cube3 (2 * R))
      rw [hpre_t] at heq; rw [heq]
      exact setIntegral_mono_set ((hmesh_int n).sub hG_int).abs (Eventually.of_forall fun _ => abs_nonneg _)
        him_t.eventuallyLE
    have ht2 := hδ_shift t ht_lt
    linarith
  have houter_int : IntegrableOn (fun y => ∫ x in cube3 R, |floorDiffInterp h (g n) x y - G (sub3 x y)|)
      (cube3 R) volume := by
    have hpr : volume.restrict (cube3 R ×ˢ cube3 R) =
        (volume.restrict (cube3 R)).prod (volume.restrict (cube3 R)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    have hdiff_prod : Integrable (fun p : Vec3 × Vec3 => |floorDiffInterp h (g n) p.1 p.2 - G (sub3 p.1 p.2)|)
        ((volume.restrict (cube3 R)).prod (volume.restrict (cube3 R))) := by
      change Integrable _ (volume.restrict (cube3 R ×ˢ cube3 R)) at hdiff_2var
      rwa [← hpr]
    exact hdiff_prod.integral_prod_right
  have hle_bound : (∫ y in cube3 R, ∫ x in cube3 R, |floorDiffInterp h (g n) x y - G (sub3 x y)|) ≤
      ∫ _ in cube3 R, (2 * η : ℝ) :=
    setIntegral_mono_on houter_int (integrableOn_const (hs := hvolR_ne)) (cube3_measurableSet_l2 R)
      (fun y hy => (hslice y hy).le)
  rw [setIntegral_const, Measure.real, hvolR_eq, ENNReal.toReal_ofReal hvolR_pos.le, smul_eq_mul] at hle_bound
  have heps : (2 * R) ^ 3 * (2 * η) < ε := by
    have heq : (2 * R) ^ 3 * (2 * η) = 2 * ε / 3 := by dsimp [η]; field_simp [hvolR_pos.ne']
    linarith
  linarith

/-- **Four-variable product `L¹` convergence on disjoint pairs `(x₁, x₃)` and `(x₂, x₄)` (or `(x₁, x₂)` and `(x₃, x₄)`):**
By Fubini, strong `L¹(cube3 R × cube3 R)` convergence `A_n → A` implies strong `L¹((cube3 R)⁴)`
convergence of `A_n(x₁, x₃) * A_n(x₂, x₄) → A(x₁, x₃) * A(x₂, x₄)` and of
`A_n(x₁, x₂) * A_n(x₃, x₄) → A(x₁, x₂) * A(x₃, x₄)`. -/
theorem sec4_pair4_L1_tendsto {R : ℝ} (hR : 0 < R)
    (A : ℕ → Vec3 → Vec3 → ℝ) (B : Vec3 → Vec3 → ℝ)
    (hA_int : ∀ n, IntegrableOn (fun p : Vec3 × Vec3 => A n p.1 p.2) (cube3 R ×ˢ cube3 R) volume)
    (hB_int : IntegrableOn (fun p : Vec3 × Vec3 => B p.1 p.2) (cube3 R ×ˢ cube3 R) volume)
    (hL1 : Tendsto (fun n => ∫ p in cube3 R ×ˢ cube3 R, |A n p.1 p.2 - B p.1 p.2|) atTop (nhds 0)) :
    let Q4 : Set (Vec3 × Vec3 × Vec3 × Vec3) := cube3 R ×ˢ (cube3 R ×ˢ (cube3 R ×ˢ cube3 R))
    Tendsto (fun n => ∫ x in Q4, |A n x.1 x.2.2.1 * A n x.2.1 x.2.2.2 - B x.1 x.2.2.1 * B x.2.1 x.2.2.2|)
      atTop (nhds 0) ∧
    Tendsto (fun n => ∫ x in Q4, |A n x.1 x.2.1 * A n x.2.2.1 x.2.2.2 - B x.1 x.2.1 * B x.2.2.1 x.2.2.2|)
      atTop (nhds 0) := by
  intro Q4
  set μ2 : Measure (Vec3 × Vec3) := volume.restrict (cube3 R ×ˢ cube3 R)
  have hμ2_prod : μ2 = (volume.restrict (cube3 R)).prod (volume.restrict (cube3 R)) := by
    dsimp [μ2]; rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hμR_fin : IsFiniteMeasure (volume.restrict (cube3 R)) := ⟨by simp [cube3_volume_l2 hR.le]⟩
  -- Core product convergence on `μ2.prod μ2`
  have hcore : Tendsto (fun n => ∫ q : (Vec3 × Vec3) × (Vec3 × Vec3),
      |A n q.1.1 q.1.2 * A n q.2.1 q.2.2 - B q.1.1 q.1.2 * B q.2.1 q.2.2| ∂(μ2.prod μ2))
      atTop (nhds 0) := by
    have hbound : ∀ n, (∫ q : (Vec3 × Vec3) × (Vec3 × Vec3),
        |A n q.1.1 q.1.2 * A n q.2.1 q.2.2 - B q.1.1 q.1.2 * B q.2.1 q.2.2| ∂(μ2.prod μ2)) ≤
        (∫ p, |A n p.1 p.2 - B p.1 p.2| ∂μ2) * (∫ p, |A n p.1 p.2| ∂μ2) +
        (∫ p, |B p.1 p.2| ∂μ2) * (∫ p, |A n p.1 p.2 - B p.1 p.2| ∂μ2) := by
      intro n
      have h1_int : Integrable (fun q : (Vec3 × Vec3) × (Vec3 × Vec3) =>
          |A n q.1.1 q.1.2 - B q.1.1 q.1.2| * |A n q.2.1 q.2.2|) (μ2.prod μ2) :=
        ((hA_int n).sub hB_int).abs.mul_prod (hA_int n).abs
      have h2_int : Integrable (fun q : (Vec3 × Vec3) × (Vec3 × Vec3) =>
          |B q.1.1 q.1.2| * |A n q.2.1 q.2.2 - B q.2.1 q.2.2|) (μ2.prod μ2) :=
        hB_int.abs.mul_prod ((hA_int n).sub hB_int).abs
      have hAA_int : Integrable (fun q : (Vec3 × Vec3) × (Vec3 × Vec3) =>
          A n q.1.1 q.1.2 * A n q.2.1 q.2.2) (μ2.prod μ2) := (hA_int n).mul_prod (hA_int n)
      have hBB_int : Integrable (fun q : (Vec3 × Vec3) × (Vec3 × Vec3) =>
          B q.1.1 q.1.2 * B q.2.1 q.2.2) (μ2.prod μ2) := hB_int.mul_prod hB_int
      calc ∫ q, |A n q.1.1 q.1.2 * A n q.2.1 q.2.2 - B q.1.1 q.1.2 * B q.2.1 q.2.2| ∂(μ2.prod μ2)
          ≤ ∫ q, (|A n q.1.1 q.1.2 - B q.1.1 q.1.2| * |A n q.2.1 q.2.2| +
              |B q.1.1 q.1.2| * |A n q.2.1 q.2.2 - B q.2.1 q.2.2|) ∂(μ2.prod μ2) := by
            refine integral_mono (hAA_int.sub hBB_int).abs (h1_int.add h2_int) fun q => ?_
            have hrew : A n q.1.1 q.1.2 * A n q.2.1 q.2.2 - B q.1.1 q.1.2 * B q.2.1 q.2.2 =
                (A n q.1.1 q.1.2 - B q.1.1 q.1.2) * A n q.2.1 q.2.2 +
                B q.1.1 q.1.2 * (A n q.2.1 q.2.2 - B q.2.1 q.2.2) := by ring
            rw [hrew]
            simpa only [abs_mul] using abs_add_le
              ((A n q.1.1 q.1.2 - B q.1.1 q.1.2) * A n q.2.1 q.2.2)
              (B q.1.1 q.1.2 * (A n q.2.1 q.2.2 - B q.2.1 q.2.2))
        _ = (∫ q, |A n q.1.1 q.1.2 - B q.1.1 q.1.2| * |A n q.2.1 q.2.2| ∂(μ2.prod μ2)) +
            (∫ q, |B q.1.1 q.1.2| * |A n q.2.1 q.2.2 - B q.2.1 q.2.2| ∂(μ2.prod μ2)) :=
            integral_add h1_int h2_int
        _ = (∫ p, |A n p.1 p.2 - B p.1 p.2| ∂μ2) * (∫ p, |A n p.1 p.2| ∂μ2) +
            (∫ p, |B p.1 p.2| ∂μ2) * (∫ p, |A n p.1 p.2 - B p.1 p.2| ∂μ2) := by
            rw [integral_prod_mul (f := fun p : Vec3 × Vec3 => |A n p.1 p.2 - B p.1 p.2|)
                  (g := fun p : Vec3 × Vec3 => |A n p.1 p.2|),
                integral_prod_mul (f := fun p : Vec3 × Vec3 => |B p.1 p.2|)
                  (g := fun p : Vec3 × Vec3 => |A n p.1 p.2 - B p.1 p.2|)]
    have hAn_le : ∀ n, (∫ p, |A n p.1 p.2| ∂μ2) ≤
        (∫ p, |A n p.1 p.2 - B p.1 p.2| ∂μ2) + (∫ p, |B p.1 p.2| ∂μ2) := fun n => by
      have hi1 : Integrable (fun p : Vec3 × Vec3 => |A n p.1 p.2 - B p.1 p.2|) μ2 := ((hA_int n).sub hB_int).abs
      have hi2 : Integrable (fun p : Vec3 × Vec3 => |B p.1 p.2|) μ2 := hB_int.abs
      rw [← integral_add hi1 hi2]
      refine integral_mono (hA_int n).abs (hi1.add hi2) fun p => ?_
      have h := abs_add_le (A n p.1 p.2 - B p.1 p.2) (B p.1 p.2)
      simpa [sub_add_cancel] using h
    have hrhs : Tendsto (fun n =>
        (∫ p, |A n p.1 p.2 - B p.1 p.2| ∂μ2) * ((∫ p, |A n p.1 p.2 - B p.1 p.2| ∂μ2) + (∫ p, |B p.1 p.2| ∂μ2)) +
        (∫ p, |B p.1 p.2| ∂μ2) * (∫ p, |A n p.1 p.2 - B p.1 p.2| ∂μ2)) atTop (nhds 0) := by
      have hc : Tendsto (fun _ : ℕ => ∫ p, |B p.1 p.2| ∂μ2) atTop (nhds (∫ p, |B p.1 p.2| ∂μ2)) :=
        tendsto_const_nhds
      have h := (hL1.mul (hL1.add hc)).add (hc.mul hL1)
      simpa using h
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) hrhs
    have hnn : 0 ≤ ∫ p, |A n p.1 p.2 - B p.1 p.2| ∂μ2 := integral_nonneg fun _ => abs_nonneg _
    exact le_trans (hbound n) (add_le_add (mul_le_mul_of_nonneg_left (hAn_le n) hnn) le_rfl)
  -- Two measure-preserving coordinate permutations from `volume.restrict Q4` to `μ2.prod μ2`
  have hQ4_eq : volume.restrict Q4 =
      (volume.restrict (cube3 R)).prod ((volume.restrict (cube3 R)).prod
        ((volume.restrict (cube3 R)).prod (volume.restrict (cube3 R)))) := by
    dsimp [Q4]
    rw [Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]
    rfl
  let e13 : Vec3 × Vec3 × Vec3 × Vec3 ≃ᵐ (Vec3 × Vec3) × (Vec3 × Vec3) :=
    { toFun := fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2))
      invFun := fun q => (q.1.1, q.2.1, q.1.2, q.2.2)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      measurable_toFun := (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
        ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      measurable_invFun := (measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))) }
  let e12 : Vec3 × Vec3 × Vec3 × Vec3 ≃ᵐ (Vec3 × Vec3) × (Vec3 × Vec3) :=
    { toFun := fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2))
      invFun := fun q => (q.1.1, q.1.2, q.2.1, q.2.2)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      measurable_toFun := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      measurable_invFun := (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))) }
  set μR := volume.restrict (cube3 R)
  have hmp_e12 : MeasurePreserving e12 (volume.restrict Q4) (μ2.prod μ2) := by
    rw [hQ4_eq, hμ2_prod]
    exact (measurePreserving_prodAssoc μR μR (μR.prod μR)).symm
  have hmp_e13 : MeasurePreserving e13 (volume.restrict Q4) (μ2.prod μ2) := by
    rw [hQ4_eq, hμ2_prod]
    have hswap23 : MeasurePreserving
        (fun x : Vec3 × Vec3 × Vec3 × Vec3 => (x.1, x.2.2.1, x.2.1, x.2.2.2))
        (μR.prod (μR.prod (μR.prod μR))) (μR.prod (μR.prod (μR.prod μR))) := by
      have hs1 : MeasurePreserving (fun p : Vec3 × (Vec3 × Vec3) => ((p.1, p.2.1), p.2.2))
          (μR.prod (μR.prod μR)) ((μR.prod μR).prod μR) := (measurePreserving_prodAssoc μR μR μR).symm
      have hs2 : MeasurePreserving (fun p : (Vec3 × Vec3) × Vec3 => ((p.1.2, p.1.1), p.2))
          ((μR.prod μR).prod μR) ((μR.prod μR).prod μR) :=
        Measure.measurePreserving_swap.prod (MeasurePreserving.id μR)
      have hs3 : MeasurePreserving (fun p : (Vec3 × Vec3) × Vec3 => (p.1.1, (p.1.2, p.2)))
          ((μR.prod μR).prod μR) (μR.prod (μR.prod μR)) := measurePreserving_prodAssoc μR μR μR
      exact (MeasurePreserving.id μR).prod ((hs3.comp hs2).comp hs1)
    exact ((measurePreserving_prodAssoc μR μR (μR.prod μR)).symm).comp hswap23
  constructor
  · refine hcore.congr fun n => ?_
    exact (hmp_e13.integral_comp e13.measurableEmbedding (fun q : (Vec3 × Vec3) × (Vec3 × Vec3) =>
      |A n q.1.1 q.1.2 * A n q.2.1 q.2.2 - B q.1.1 q.1.2 * B q.2.1 q.2.2|)).symm
  · refine hcore.congr fun n => ?_
    exact (hmp_e12.integral_comp e12.measurableEmbedding (fun q : (Vec3 × Vec3) × (Vec3 × Vec3) =>
      |A n q.1.1 q.1.2 * A n q.2.1 q.2.2 - B q.1.1 q.1.2 * B q.2.1 q.2.2|)).symm

/-- **Master Section 4 Closing Theorem from Lattice Huang Eq. (2.5) + Local `L¹` Pair-Product Convergence:**
Given ONE lattice sequence `(M n, g n, D_diff n)` satisfying Huang Eq. (2.5) on the lattice
(`D_diff n (a, b, c) ≤ g n (a - c) * g n b` and `D_diff n (a, b, c) ≤ g n (a - b) * g n c`),
weak `C_c` convergence `floorDCont → μ_D`, and local `L¹` convergence of the two lattice-floor
pair products `latPairProd1, latPairProd2` to `G(u₁ - u₃) G(u₂)` and `G(u₁ - u₂) G(u₃)` on
compact sets, proves unconditionally:
1. `μ_D` has no singular part: `μ_D = volume.withDensity (ofReal ∘ D_dens)`, and
2. `D_dens u := (μ_D.rnDeriv volume u).toReal` obeys both continuum pair majorants with `C_D = 1`. -/
theorem sec4_close_group6_from_lattice_huang25
    (G : Vec3 → ℝ) (hG_nonneg : ∀ x, 0 ≤ G x)
    (hF1_loc : LocallyIntegrable (fun u : Vec3 × Vec3 × Vec3 => G (sub3 u.1 u.2.2) * G u.2.1) volume)
    (hF2_loc : LocallyIntegrable (fun u : Vec3 × Vec3 × Vec3 => G (sub3 u.1 u.2.1) * G u.2.2) volume)
    (μ_D : Measure (Vec3 × Vec3 × Vec3)) [IsLocallyFiniteMeasure μ_D]
    (M : ℕ → ℕ)
    (g : ℕ → (ℤ × ℤ × ℤ) → ℝ)
    (D_diff : ℕ → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → ℝ)
    (hDn_nonneg : ∀ n x, 0 ≤ D_diff n x)
    (hhuang25_1 : ∀ n a b c, D_diff n (a, b, c) ≤ g n (subZ3 a c) * g n b)
    (hhuang25_2 : ∀ n a b c, D_diff n (a, b, c) ≤ g n (subZ3 a b) * g n c)
    (hDn_loc : ∀ n, LocallyIntegrable (floorDCont (1 / (M n : ℝ)) (D_diff n)) volume)
    (hP1_loc : ∀ n, LocallyIntegrable (latPairProd1 (1 / (M n : ℝ)) (g n)) volume)
    (hP2_loc : ∀ n, LocallyIntegrable (latPairProd2 (1 / (M n : ℝ)) (g n)) volume)
    (hD_weak : ∀ φ : Vec3 × Vec3 × Vec3 → ℝ,
      Continuous φ → HasCompactSupport φ → (∀ u, 0 ≤ φ u) →
      Tendsto (fun n => ∫ u, φ u * floorDCont (1 / (M n : ℝ)) (D_diff n) u ∂volume) atTop
        (nhds (∫ u, φ u ∂μ_D)))
    (hP1_L1loc : ∀ K : Set (Vec3 × Vec3 × Vec3), IsCompact K →
      Tendsto (fun n => ∫ u in K, |latPairProd1 (1 / (M n : ℝ)) (g n) u - G (sub3 u.1 u.2.2) * G u.2.1| ∂volume)
        atTop (nhds 0))
    (hP2_L1loc : ∀ K : Set (Vec3 × Vec3 × Vec3), IsCompact K →
      Tendsto (fun n => ∫ u in K, |latPairProd2 (1 / (M n : ℝ)) (g n) u - G (sub3 u.1 u.2.1) * G u.2.2| ∂volume)
        atTop (nhds 0)) :
    let D_dens : Vec3 × Vec3 × Vec3 → ℝ := fun u => (μ_D.rnDeriv volume u).toReal
    μ_D = volume.withDensity (fun u => ENNReal.ofReal (D_dens u)) ∧
    (∀ᵐ u : Vec3 × Vec3 × Vec3 ∂volume,
      D_dens u ≤ G (sub3 u.1 u.2.2) * G u.2.1 ∧
      D_dens u ≤ G (sub3 u.1 u.2.1) * G u.2.2) := by
  have hF1_nn : ∀ u : Vec3 × Vec3 × Vec3, 0 ≤ G (sub3 u.1 u.2.2) * G u.2.1 :=
    fun u => mul_nonneg (hG_nonneg _) (hG_nonneg _)
  have hF2_nn : ∀ u : Vec3 × Vec3 × Vec3, 0 ≤ G (sub3 u.1 u.2.1) * G u.2.2 :=
    fun u => mul_nonneg (hG_nonneg _) (hG_nonneg _)
  have hCc1 := sec4_Cc_domination_from_weak_and_L1loc μ_D
    (fun n => floorDCont (1 / (M n : ℝ)) (D_diff n))
    (fun n => latPairProd1 (1 / (M n : ℝ)) (g n))
    (fun u => G (sub3 u.1 u.2.2) * G u.2.1)
    (fun n u => hDn_nonneg n _)
    (fun n u => hhuang25_1 n _ _ _)
    hDn_loc hP1_loc hF1_loc hD_weak hP1_L1loc
  have hCc2 := sec4_Cc_domination_from_weak_and_L1loc μ_D
    (fun n => floorDCont (1 / (M n : ℝ)) (D_diff n))
    (fun n => latPairProd2 (1 / (M n : ℝ)) (g n))
    (fun u => G (sub3 u.1 u.2.1) * G u.2.2)
    (fun n u => hDn_nonneg n _)
    (fun n u => hhuang25_2 n _ _ _)
    hDn_loc hP2_loc hF2_loc hD_weak hP2_L1loc
  have hdom1 := sec4_weak_Cc_domination_to_measure_bound μ_D _ hF1_nn hF1_loc hCc1
  have hdom2 := sec4_weak_Cc_domination_to_measure_bound μ_D _ hF2_nn hF2_loc hCc2
  have hle : μ_D ≤ volume.withDensity (fun u : Vec3 × Vec3 × Vec3 => ENNReal.ofReal (G (sub3 u.1 u.2.2) * G u.2.1)) :=
    Measure.le_iff.mpr fun s hs => by rw [withDensity_apply _ hs]; exact hdom1 s hs
  have hac : μ_D ≪ volume :=
    (Measure.absolutelyContinuous_of_le hle).trans (withDensity_absolutelyContinuous _ _)
  have hae1 := rnDeriv_toReal_le_of_setwise volume μ_D _ hF1_nn hdom1
  have hae2 := rnDeriv_toReal_le_of_setwise volume μ_D _ hF2_nn hdom2
  refine ⟨?_, ?_⟩
  · have hcongr : (fun u => ENNReal.ofReal (μ_D.rnDeriv volume u).toReal) =ᵐ[volume] μ_D.rnDeriv volume := by
      filter_upwards [Measure.rnDeriv_lt_top μ_D volume] with u hu
      exact ENNReal.ofReal_toReal hu.ne
    rw [withDensity_congr_ae hcongr, Measure.withDensity_rnDeriv_eq μ_D volume hac]
  · filter_upwards [hae1, hae2] with u h1 h2
    exact ⟨h1, h2⟩

/-! #### Part 2: Four-Point Weak Convergence → Section 4 Closure (`C_D = 1`) and Unified Section 4 Closure -/

private def tent1 (t : ℝ) : ℝ := max 0 (1 - |t|)

private lemma tent1_cont : Continuous tent1 := by unfold tent1; fun_prop

private lemma tent1_nonneg (t : ℝ) : 0 ≤ tent1 t := le_max_left _ _

private lemma tent1_zero_of_not_Icc {t : ℝ} (ht : t ∉ Set.Icc (-1 : ℝ) 1) : tent1 t = 0 := by
  have hge : 1 ≤ |t| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  unfold tent1; exact max_eq_left (by linarith)

private lemma tent1_integral : ∫ t : ℝ, tent1 t = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-1 : ℝ) 1)
    (fun t ht => tent1_zero_of_not_Icc ht)]
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tent1_cont.intervalIntegrable (-1) 0) (tent1_cont.intervalIntegrable 0 1)]
  have hid : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => x) volume a b := fun a b =>
    continuous_id.intervalIntegrable a b
  have hL : (∫ t in (-1 : ℝ)..0, tent1 t) = 1 / 2 := by
    have hcongr : ∀ t ∈ Set.uIcc (-1 : ℝ) 0, tent1 t = 1 + t := fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      unfold tent1; rw [abs_of_nonpos ht.2, max_eq_right (by linarith [ht.1])]; ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add intervalIntegrable_const (hid (-1) 0),
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hR : (∫ t in (0 : ℝ)..1, tent1 t) = 1 / 2 := by
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1, tent1 t = 1 - t := fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      unfold tent1; rw [abs_of_nonneg ht.1, max_eq_right (by linarith [ht.2])]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub intervalIntegrable_const (hid 0 1),
      intervalIntegral.integral_const, integral_id]
    norm_num
  rw [hL, hR]; norm_num

private def tent3 (x : Vec3) : ℝ := tent1 x.1 * tent1 x.2.1 * tent1 x.2.2

private lemma tent3_cont : Continuous tent3 := by
  unfold tent3
  exact ((tent1_cont.comp continuous_fst).mul (tent1_cont.comp (continuous_fst.comp continuous_snd))).mul
    (tent1_cont.comp (continuous_snd.comp continuous_snd))

private lemma tent3_nonneg (x : Vec3) : 0 ≤ tent3 x :=
  mul_nonneg (mul_nonneg (tent1_nonneg _) (tent1_nonneg _)) (tent1_nonneg _)

private lemma tent3_zero_of_not_cube3 {x : Vec3} (hx : x ∉ cube3 1) : tent3 x = 0 := by
  have hnot : x.1 ∉ Set.Icc (-1 : ℝ) 1 ∨ x.2.1 ∉ Set.Icc (-1 : ℝ) 1 ∨ x.2.2 ∉ Set.Icc (-1 : ℝ) 1 := by
    by_contra hall; push Not at hall; exact hx ⟨hall.1, hall.2.1, hall.2.2⟩
  rcases hnot with h1 | h2 | h3
  · simp [tent3, tent1_zero_of_not_Icc h1]
  · simp [tent3, tent1_zero_of_not_Icc h2]
  · simp [tent3, tent1_zero_of_not_Icc h3]

private lemma tent3_hasCompactSupport : HasCompactSupport tent3 :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact (cube3 1))
    (fun x hx => by by_contra hnot; exact hx (tent3_zero_of_not_cube3 hnot))

private lemma tent3_integral : ∫ x : Vec3, tent3 x = 1 := by
  have hrew : (fun x : Vec3 => tent3 x) = fun x => tent1 x.1 * (tent1 x.2.1 * tent1 x.2.2) := by
    ext x; unfold tent3; ring
  rw [hrew, Measure.volume_eq_prod,
    integral_prod_mul (f := tent1) (g := fun p : ℝ × ℝ => tent1 p.1 * tent1 p.2),
    Measure.volume_eq_prod, integral_prod_mul (f := tent1) (g := tent1),
    tent1_integral]
  norm_num

private def diffShear4 : Vec3 × Vec3 × Vec3 × Vec3 ≃ᵐ (Vec3 × Vec3 × Vec3) × Vec3 where
  toFun x := ((sub3 x.1 x.2.2.2, sub3 x.2.1 x.2.2.2, sub3 x.2.2.1 x.2.2.2), x.2.2.2)
  invFun p := (add3 p.1.1 p.2, add3 p.1.2.1 p.2, add3 p.1.2.2 p.2, p.2)
  left_inv := fun ⟨a, b, c, d⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
  right_inv := fun ⟨⟨a, b, c⟩, d⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
  measurable_toFun := by
    change Measurable (fun x : Vec3 × Vec3 × Vec3 × Vec3 =>
      (((x.1.1 - x.2.2.2.1, x.1.2.1 - x.2.2.2.2.1, x.1.2.2 - x.2.2.2.2.2),
        (x.2.1.1 - x.2.2.2.1, x.2.1.2.1 - x.2.2.2.2.1, x.2.1.2.2 - x.2.2.2.2.2),
        (x.2.2.1.1 - x.2.2.2.1, x.2.2.1.2.1 - x.2.2.2.2.1, x.2.2.1.2.2 - x.2.2.2.2.2)), x.2.2.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
      ((p.1.1.1 + p.2.1, p.1.1.2.1 + p.2.2.1, p.1.1.2.2 + p.2.2.2),
       (p.1.2.1.1 + p.2.1, p.1.2.1.2.1 + p.2.2.1, p.1.2.1.2.2 + p.2.2.2),
       (p.1.2.2.1 + p.2.1, p.1.2.2.2.1 + p.2.2.1, p.1.2.2.2.2 + p.2.2.2), p.2))
    fun_prop

private lemma mp_diffShear4 : MeasurePreserving diffShear4 volume volume := by
  let split4 : Vec3 × Vec3 × Vec3 × Vec3 ≃ᵐ (Vec3 × Vec3 × Vec3) × Vec3 :=
    { toFun := fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2)
      invFun := fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      measurable_toFun := by
        change Measurable (fun x : Vec3 × Vec3 × Vec3 × Vec3 => ((x.1, x.2.1, x.2.2.1), x.2.2.2)); fun_prop
      measurable_invFun := by
        change Measurable (fun p : (Vec3 × Vec3 × Vec3) × Vec3 => (p.1.1, p.1.2.1, p.1.2.2, p.2)); fun_prop }
  have hmp_split4 : MeasurePreserving split4 volume volume := by
    have ha1 : MeasurePreserving (fun x : Vec3 × Vec3 × Vec3 × Vec3 => ((x.1, x.2.1), (x.2.2.1, x.2.2.2)))
        (volume.prod (volume.prod (volume.prod volume))) ((volume.prod volume).prod (volume.prod volume)) :=
      (measurePreserving_prodAssoc volume volume (volume.prod volume)).symm
    have ha2 : MeasurePreserving (fun q : (Vec3 × Vec3) × (Vec3 × Vec3) => (((q.1.1, q.1.2), q.2.1), q.2.2))
        ((volume.prod volume).prod (volume.prod volume)) (((volume.prod volume).prod volume).prod volume) :=
      (measurePreserving_prodAssoc (volume.prod volume) volume volume).symm
    have ha3 : MeasurePreserving (fun r : ((Vec3 × Vec3) × Vec3) × Vec3 => ((r.1.1.1, (r.1.1.2, r.1.2)), r.2))
        (((volume.prod volume).prod volume).prod volume) ((volume.prod (volume.prod volume)).prod volume) :=
      (measurePreserving_prodAssoc volume volume volume).prod (MeasurePreserving.id volume)
    exact (ha3.comp (ha2.comp ha1))
  let sh3 : (Vec3 × Vec3 × Vec3) × Vec3 ≃ᵐ (Vec3 × Vec3 × Vec3) × Vec3 :=
    { toFun := fun p => ((sub3 p.1.1 p.2, sub3 p.1.2.1 p.2, sub3 p.1.2.2 p.2), p.2)
      invFun := fun p => ((add3 p.1.1 p.2, add3 p.1.2.1 p.2, add3 p.1.2.2 p.2), p.2)
      left_inv := fun ⟨⟨a, b, c⟩, d⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
      right_inv := fun ⟨⟨a, b, c⟩, d⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
      measurable_toFun := by
        change Measurable (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
          (((p.1.1.1 - p.2.1, p.1.1.2.1 - p.2.2.1, p.1.1.2.2 - p.2.2.2),
            (p.1.2.1.1 - p.2.1, p.1.2.1.2.1 - p.2.2.1, p.1.2.1.2.2 - p.2.2.2),
            (p.1.2.2.1 - p.2.1, p.1.2.2.2.1 - p.2.2.1, p.1.2.2.2.2 - p.2.2.2)), p.2))
        fun_prop
      measurable_invFun := by
        change Measurable (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
          (((p.1.1.1 + p.2.1, p.1.1.2.1 + p.2.2.1, p.1.1.2.2 + p.2.2.2),
            (p.1.2.1.1 + p.2.1, p.1.2.1.2.1 + p.2.2.1, p.1.2.1.2.2 + p.2.2.2),
            (p.1.2.2.1 + p.2.1, p.1.2.2.2.1 + p.2.2.1, p.1.2.2.2.2 + p.2.2.2)), p.2))
        fun_prop }
  have hmp_sh3 : MeasurePreserving sh3 volume volume := by
    refine ⟨sh3.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply sh3.measurable hs, Measure.volume_eq_prod,
      Measure.prod_apply_symm (sh3.measurable hs), Measure.prod_apply_symm hs]
    refine lintegral_congr fun x4 => ?_
    have hmp9 : MeasurePreserving (fun u : Vec3 × Vec3 × Vec3 => (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4))
        volume volume := by
      have hp := (mp_sub_right_vec3_l2 x4).prod ((mp_sub_right_vec3_l2 x4).prod (mp_sub_right_vec3_l2 x4))
      have heq : (fun u : Vec3 × Vec3 × Vec3 => (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4)) =
          Prod.map (fun a => sub3 a x4) (Prod.map (fun b => sub3 b x4) (fun c => sub3 c x4)) := by
        ext ⟨_, _, _⟩ <;> rfl
      rwa [heq]
    exact hmp9.measure_preimage (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
  have hcomp : (diffShear4 : Vec3 × Vec3 × Vec3 × Vec3 → (Vec3 × Vec3 × Vec3) × Vec3) = sh3 ∘ split4 := rfl
  rw [hcomp]
  exact hmp_sh3.comp hmp_split4

private lemma floorD4Cont_integrableOn_Q4 {R h : ℝ} (hR : 0 ≤ R) (hh : 0 < h)
    (D_diff : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → ℝ) :
    IntegrableOn (floorD4Cont h D_diff) (cube3 R ×ˢ (cube3 R ×ˢ (cube3 R ×ˢ cube3 R))) volume := by
  let Q4 := cube3 R ×ˢ (cube3 R ×ˢ (cube3 R ×ˢ cube3 R))
  have hfin1 := floorIdx3_finite_on_cube3 hR hh
  have hfin4 : Set.Finite ((fun x : Vec3 × Vec3 × Vec3 × Vec3 =>
      (floorIdx3 h x.1, floorIdx3 h x.2.1, floorIdx3 h x.2.2.1, floorIdx3 h x.2.2.2)) '' Q4) := by
    refine (hfin1.prod (hfin1.prod (hfin1.prod hfin1))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x.1, hx.1, rfl⟩, ⟨x.2.1, hx.2.1, rfl⟩, ⟨x.2.2.1, hx.2.2.1, rfl⟩, ⟨x.2.2.2, hx.2.2.2, rfl⟩⟩
  have hfin_vals : Set.Finite ((fun x : Vec3 × Vec3 × Vec3 × Vec3 => ‖floorD4Cont h D_diff x‖) '' Q4) :=
    (hfin4.image (fun q : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) =>
      ‖D_diff (subZ3 q.1 q.2.2.2, subZ3 q.2.1 q.2.2.2, subZ3 q.2.2.1 q.2.2.2)‖)).subset (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(floorIdx3 h x.1, floorIdx3 h x.2.1, floorIdx3 h x.2.2.1, floorIdx3 h x.2.2.2), ⟨x, hx, rfl⟩, rfl⟩)
  obtain ⟨B, hB⟩ := hfin_vals.bddAbove
  have hm4 : Measurable (floorD4Cont h D_diff) := by
    have hidx : Measurable (fun x : Vec3 × Vec3 × Vec3 × Vec3 =>
        (floorIdx3 h x.1, floorIdx3 h x.2.1, floorIdx3 h x.2.2.1, floorIdx3 h x.2.2.2)) :=
      ((measurable_floorIdx3_l2 h).comp measurable_fst).prodMk
        (((measurable_floorIdx3_l2 h).comp (measurable_fst.comp measurable_snd)).prodMk
          (((measurable_floorIdx3_l2 h).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
            ((measurable_floorIdx3_l2 h).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    exact (measurable_of_countable (f := fun q : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) =>
      D_diff (subZ3 q.1 q.2.2.2, subZ3 q.2.1 q.2.2.2, subZ3 q.2.2.1 q.2.2.2))).comp hidx
  have hvol4 : volume Q4 ≠ ⊤ := by
    dsimp [Q4]
    change (volume.prod (volume.prod (volume.prod volume)))
      (cube3 R ×ˢ (cube3 R ×ˢ (cube3 R ×ˢ cube3 R))) ≠ ⊤
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (cube3_volume_ne_top_l2 hR)
      (ENNReal.mul_ne_top (cube3_volume_ne_top_l2 hR)
        (ENNReal.mul_ne_top (cube3_volume_ne_top_l2 hR) (cube3_volume_ne_top_l2 hR)))
  refine (integrableOn_const (C := B) (hs := hvol4)).mono' hm4.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem ((cube3_measurableSet_l2 R).prod
    ((cube3_measurableSet_l2 R).prod ((cube3_measurableSet_l2 R).prod (cube3_measurableSet_l2 R))))] with x hx
  exact hB ⟨x, hx, rfl⟩

/-- Scaling both numerator and denominator by `K ≥ 1` keeps the mesh step `K / (K * M) = 1 / M`
identical for `meshInterp1` and `centeredMeshInterp1`. -/
lemma meshInterp1_nat_mul {K M : ℕ} (hK : 0 < K) (g : (ℤ × ℤ × ℤ) → ℝ) :
    meshInterp1 (K : ℝ) (K * M) g = meshInterp1 1 M g := by
  ext z
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hdiv : (K : ℝ) / ((K * M : ℕ) : ℝ) = 1 / (M : ℝ) := by
    push_cast
    by_cases hM : M = 0
    · simp [hM]
    · field_simp [hKne, Nat.cast_ne_zero.mpr hM]
  unfold meshInterp1; rw [hdiv]

lemma centeredMeshInterp1_nat_mul {K M : ℕ} (hK : 0 < K) (g : (ℤ × ℤ × ℤ) → ℝ) :
    centeredMeshInterp1 (K : ℝ) (K * M) g = centeredMeshInterp1 1 M g := by
  ext z
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hdiv : (K : ℝ) / ((K * M : ℕ) : ℝ) = 1 / (M : ℝ) := by
    push_cast
    by_cases hM : M = 0
    · simp [hM]
    · field_simp [hKne, Nat.cast_ne_zero.mpr hM]
  unfold centeredMeshInterp1; rw [hdiv]

/-- Half-cell `L¹` transfer at step `1 / M n` on any cube `cube3 (2 * K)` (`K : ℕ`, `K ≥ 1`). -/
theorem sec4_meshInterp1_unit_L1_tendsto_of_centered {K : ℕ} (hK : 0 < K)
    (M : ℕ → ℕ) (hM_pos : ∀ n, 0 < M n) (hM_top : Tendsto M atTop atTop)
    (g : ℕ → (ℤ × ℤ × ℤ) → ℝ) (G : Vec3 → ℝ)
    (hG_int : IntegrableOn G (cube3 (2 * (K : ℝ) + 1)) volume)
    (hcent_int : ∀ n, IntegrableOn (centeredMeshInterp1 1 (M n) (g n)) (cube3 (2 * (K : ℝ) + 1)) volume)
    (hcent_L1 : Tendsto (fun n => ∫ w in cube3 (2 * (K : ℝ) + 1),
      |centeredMeshInterp1 1 (M n) (g n) w - G w|) atTop (nhds 0)) :
    Tendsto (fun n => ∫ z in cube3 (2 * (K : ℝ)), |meshInterp1 1 (M n) (g n) z - G z|) atTop (nhds 0) := by
  have hKM_pos : ∀ n, 0 < K * M n := fun n => Nat.mul_pos hK (hM_pos n)
  have hKM_top : Tendsto (fun n => K * M n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left (M n) hK) hM_top
  have h := sec4_meshInterp1_L1_tendsto_of_centered (N := (K : ℝ)) (Nat.cast_pos.mpr hK)
    (fun n => K * M n) hKM_pos hKM_top g G hG_int
    (fun n => by rw [centeredMeshInterp1_nat_mul hK]; exact hcent_int n)
    (by simpa only [centeredMeshInterp1_nat_mul hK] using hcent_L1)
  simpa only [meshInterp1_nat_mul hK] using h

/-- Half-cell `G²`-`L¹` transfer at step `1 / M n` on any cube `cube3 (2 * K)` (`K : ℕ`, `K ≥ 1`). -/
theorem sec4_meshInterp1_unit_sq_L1_tendsto_of_centered {K : ℕ} (hK : 0 < K)
    (M : ℕ → ℕ) (hM_pos : ∀ n, 0 < M n) (hM_top : Tendsto M atTop atTop)
    (g : ℕ → (ℤ × ℤ × ℤ) → ℝ) (G : Vec3 → ℝ)
    (hG2_int : IntegrableOn (fun z => (G z) ^ 2) (cube3 (2 * (K : ℝ) + 1)) volume)
    (hcent2_int : ∀ n, IntegrableOn (fun w => (centeredMeshInterp1 1 (M n) (g n) w) ^ 2)
      (cube3 (2 * (K : ℝ) + 1)) volume)
    (hcent2_L1 : Tendsto (fun n => ∫ w in cube3 (2 * (K : ℝ) + 1),
      |(centeredMeshInterp1 1 (M n) (g n) w) ^ 2 - (G w) ^ 2|) atTop (nhds 0)) :
    Tendsto (fun n => ∫ z in cube3 (2 * (K : ℝ)),
      |(meshInterp1 1 (M n) (g n) z) ^ 2 - (G z) ^ 2|) atTop (nhds 0) := by
  have hKM_pos : ∀ n, 0 < K * M n := fun n => Nat.mul_pos hK (hM_pos n)
  have hKM_top : Tendsto (fun n => K * M n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left (M n) hK) hM_top
  have h := sec4_meshInterp1_sq_L1_tendsto_of_centered (N := (K : ℝ)) (Nat.cast_pos.mpr hK)
    (fun n => K * M n) hKM_pos hKM_top g G hG2_int
    (fun n => by simp only [centeredMeshInterp1_nat_mul hK]; exact hcent2_int n)
    (by simpa only [centeredMeshInterp1_nat_mul hK] using hcent2_L1)
  simpa only [meshInterp1_nat_mul hK] using h

private lemma meshInterp1_integrableOn_cube3 {R : ℝ} {M : ℕ} (hR : 0 ≤ R) (hM : 0 < M)
    (g : (ℤ × ℤ × ℤ) → ℝ) :
    IntegrableOn (meshInterp1 1 M g) (cube3 R) volume := by
  have hh : 0 < 1 / (M : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr hM)
  have hfin := floorIdx3_finite_on_cube3 hR hh
  have hfin_v : Set.Finite ((fun z : Vec3 => ‖meshInterp1 1 M g z‖) '' cube3 R) :=
    (hfin.image (fun k : ℤ × ℤ × ℤ => ‖g k‖)).subset (by
      rintro _ ⟨z, hz, rfl⟩; exact ⟨floorIdx3 (1 / (M : ℝ)) z, ⟨z, hz, rfl⟩, rfl⟩)
  obtain ⟨B, hB⟩ := hfin_v.bddAbove
  have hmeas : Measurable (meshInterp1 1 M g) :=
    (measurable_of_countable (f := g)).comp (measurable_floorIdx3_l2 (1 / (M : ℝ)))
  refine (integrableOn_const (C := B) (hs := cube3_volume_ne_top_l2 hR)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (cube3_measurableSet_l2 R)] with z hz
  exact hB ⟨z, hz, rfl⟩

/-- **Section 4 Closure Directly from Four-Point Weak Convergence + Lattice Huang Eq. (2.5) + Centered `L¹` Convergence:**
Tests the translation-invariant four-point lattice density `floorD4Cont` with `Φ(x) = φ(x₁-x₄, x₂-x₄, x₃-x₄) * tent3(x₄)`
(eliminating the common translation via `∫ tent3 = 1`), derives weak `C_c` domination by both continuum
pair products with constant `1`, and concludes both:
1. `μ_D = volume.withDensity (ofReal ∘ D_dens)` (no singular part), and
2. `D_dens u ≤ G(u₁ - u₃) G(u₂)` and `D_dens u ≤ G(u₁ - u₂) G(u₃)` Lebesgue-a.e. -/
theorem sec4_close_group6_from_4pt_huang25
    (G : Vec3 → ℝ) (hG_nn : ∀ x, 0 ≤ G x)
    (hG_loc : ∀ R : ℝ, 0 < R → IntegrableOn G (cube3 R) volume)
    (hF1_loc : LocallyIntegrable (fun u : Vec3 × Vec3 × Vec3 => G (sub3 u.1 u.2.2) * G u.2.1) volume)
    (hF2_loc : LocallyIntegrable (fun u : Vec3 × Vec3 × Vec3 => G (sub3 u.1 u.2.1) * G u.2.2) volume)
    (μ_D : Measure (Vec3 × Vec3 × Vec3)) [IsLocallyFiniteMeasure μ_D]
    (M : ℕ → ℕ) (hM_pos : ∀ n, 0 < M n) (hM_top : Tendsto M atTop atTop)
    (g : ℕ → (ℤ × ℤ × ℤ) → ℝ) (hg_nn : ∀ n k, 0 ≤ g n k)
    (D_diff : ℕ → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → ℝ)
    (hDn_nn : ∀ n x, 0 ≤ D_diff n x)
    (hhuang25_1 : ∀ n a b c, D_diff n (a, b, c) ≤ g n (subZ3 a c) * g n b)
    (hhuang25_2 : ∀ n a b c, D_diff n (a, b, c) ≤ g n (subZ3 a b) * g n c)
    (hcent_int : ∀ R : ℝ, 0 < R → ∀ n, IntegrableOn (centeredMeshInterp1 1 (M n) (g n)) (cube3 R) volume)
    (hcent_L1 : ∀ R : ℝ, 0 < R →
      Tendsto (fun n => ∫ w in cube3 R, |centeredMeshInterp1 1 (M n) (g n) w - G w|) atTop (nhds 0))
    (hD4_weak : ∀ Φ : Vec3 × Vec3 × Vec3 × Vec3 → ℝ,
      Continuous Φ → HasCompactSupport Φ → (∀ x, 0 ≤ Φ x) →
      Tendsto (fun n => ∫ x, Φ x * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x ∂volume) atTop
        (nhds (∫ x4 : Vec3, ∫ u : Vec3 × Vec3 × Vec3,
          Φ (add3 u.1 x4, add3 u.2.1 x4, add3 u.2.2 x4, x4) ∂μ_D))) :
    let D_dens : Vec3 × Vec3 × Vec3 → ℝ := fun u => (μ_D.rnDeriv volume u).toReal
    μ_D = volume.withDensity (fun u => ENNReal.ofReal (D_dens u)) ∧
    (∀ᵐ u : Vec3 × Vec3 × Vec3 ∂volume,
      D_dens u ≤ G (sub3 u.1 u.2.2) * G u.2.1 ∧
      D_dens u ≤ G (sub3 u.1 u.2.1) * G u.2.2) := by
  have hF1_nn : ∀ u : Vec3 × Vec3 × Vec3, 0 ≤ G (sub3 u.1 u.2.2) * G u.2.1 :=
    fun u => mul_nonneg (hG_nn _) (hG_nn _)
  have hF2_nn : ∀ u : Vec3 × Vec3 × Vec3, 0 ≤ G (sub3 u.1 u.2.1) * G u.2.2 :=
    fun u => mul_nonneg (hG_nn _) (hG_nn _)
  have hCc_both : ∀ φ : Vec3 × Vec3 × Vec3 → ℝ, Continuous φ → HasCompactSupport φ → (∀ u, 0 ≤ φ u) →
      (∫ u, φ u ∂μ_D ≤ ∫ u, φ u * (G (sub3 u.1 u.2.2) * G u.2.1) ∂volume) ∧
      (∫ u, φ u ∂μ_D ≤ ∫ u, φ u * (G (sub3 u.1 u.2.1) * G u.2.2) ∂volume) := by
    intro φ hφ_cont hφ_supp hφ_nn
    obtain ⟨R0, hR0⟩ := hφ_supp.isCompact.isBounded.subset_closedBall (0 : Vec3 × Vec3 × Vec3)
    let K_nat : ℕ := Nat.ceil (max R0 1) + 2
    have hK_nat_pos : 0 < K_nat := by dsimp [K_nat]; omega
    set R : ℝ := (K_nat : ℝ)
    have hR_ge : max R0 1 + 1 < R := by
      dsimp [R, K_nat]; push_cast; linarith [Nat.le_ceil (max R0 (1 : ℝ))]
    have hR : 0 < R := Nat.cast_pos.mpr hK_nat_pos
    have hR1 : 0 < R + 1 := by linarith
    let Φ : Vec3 × Vec3 × Vec3 × Vec3 → ℝ := fun x =>
      φ (sub3 x.1 x.2.2.2, sub3 x.2.1 x.2.2.2, sub3 x.2.2.1 x.2.2.2) * tent3 x.2.2.2
    have hΦ_cont : Continuous Φ := by
      have hs : Continuous (fun x : Vec3 × Vec3 × Vec3 × Vec3 =>
          (sub3 x.1 x.2.2.2, sub3 x.2.1 x.2.2.2, sub3 x.2.2.1 x.2.2.2)) := by
        unfold sub3; fun_prop
      exact (hφ_cont.comp hs).mul (tent3_cont.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have hΦ_nn : ∀ x, 0 ≤ Φ x := fun x => mul_nonneg (hφ_nn _) (tent3_nonneg _)
    let Q4 : Set (Vec3 × Vec3 × Vec3 × Vec3) :=
      cube3 (R + 1) ×ˢ (cube3 (R + 1) ×ˢ (cube3 (R + 1) ×ˢ cube3 (R + 1)))
    have hQ4_meas : MeasurableSet Q4 :=
      (cube3_measurableSet_l2 (R + 1)).prod ((cube3_measurableSet_l2 (R + 1)).prod
        ((cube3_measurableSet_l2 (R + 1)).prod (cube3_measurableSet_l2 (R + 1))))
    have hΦ_zero : ∀ x, x ∉ Q4 → Φ x = 0 := fun x hx => by
      by_cases hx4 : x.2.2.2 ∈ cube3 1
      · have hnot_u : (sub3 x.1 x.2.2.2, sub3 x.2.1 x.2.2.2, sub3 x.2.2.1 x.2.2.2) ∉ tsupport φ := by
          intro hmem
          have hb := hR0 hmem
          rw [Metric.mem_closedBall, dist_zero_right] at hb
          have hnorm_coord : ∀ a : Vec3, ‖a‖ ≤ R0 → a ∈ cube3 R := fun a ha => by
            have h1 : |a.1| ≤ R := le_trans (le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le a) ha)
              (by linarith [le_max_left R0 (1 : ℝ)])
            have h2 : |a.2.1| ≤ R := le_trans (le_trans (by simpa [Real.norm_eq_abs] using le_trans (norm_fst_le a.2) (norm_snd_le a)) ha)
              (by linarith [le_max_left R0 (1 : ℝ)])
            have h3 : |a.2.2| ≤ R := le_trans (le_trans (by simpa [Real.norm_eq_abs] using le_trans (norm_snd_le a.2) (norm_snd_le a)) ha)
              (by linarith [le_max_left R0 (1 : ℝ)])
            exact ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩
          set u_vec : Vec3 × Vec3 × Vec3 := (sub3 x.1 x.2.2.2, sub3 x.2.1 x.2.2.2, sub3 x.2.2.1 x.2.2.2)
          have hu1 : sub3 x.1 x.2.2.2 ∈ cube3 R := hnorm_coord _ (le_trans (norm_fst_le u_vec) hb)
          have hu2 : sub3 x.2.1 x.2.2.2 ∈ cube3 R :=
            hnorm_coord _ (le_trans (le_trans (norm_fst_le u_vec.2) (norm_snd_le u_vec)) hb)
          have hu3 : sub3 x.2.2.1 x.2.2.2 ∈ cube3 R :=
            hnorm_coord _ (le_trans (le_trans (norm_snd_le u_vec.2) (norm_snd_le u_vec)) hb)
          have hadd_in : ∀ a b : Vec3, sub3 a b ∈ cube3 R → b ∈ cube3 1 → a ∈ cube3 (R + 1) := by
            intro a b hab hb1
            simp only [cube3, sub3, Set.mem_prod, Set.mem_Icc] at hab hb1 ⊢
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          have hx4_in : x.2.2.2 ∈ cube3 (R + 1) := by
            simp only [cube3, Set.mem_prod, Set.mem_Icc] at hx4 ⊢
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          exact hx ⟨hadd_in x.1 x.2.2.2 hu1 hx4, hadd_in x.2.1 x.2.2.2 hu2 hx4,
            hadd_in x.2.2.1 x.2.2.2 hu3 hx4, hx4_in⟩
        simp [Φ, image_eq_zero_of_notMem_tsupport hnot_u]
      · simp [Φ, tent3_zero_of_not_cube3 hx4]
    have hQ4_compact : IsCompact Q4 :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
        ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
          ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
            (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))))
    have hΦ_supp : HasCompactSupport Φ :=
      HasCompactSupport.of_support_subset_isCompact hQ4_compact (fun x hx => by by_contra hnot; exact hx (hΦ_zero x hnot))
    obtain ⟨MΦ0, hMΦ0⟩ := hQ4_compact.exists_bound_of_continuousOn hΦ_cont.continuousOn
    set MΦ : ℝ := max MΦ0 1
    have hMΦ_pos : 0 < MΦ := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hΦ_le : ∀ x ∈ Q4, Φ x ≤ MΦ := fun x hx =>
      le_trans (by simpa [Real.norm_of_nonneg (hΦ_nn x)] using hMΦ0 x hx) (le_max_left _ _)
    have hlhs_tendsto : Tendsto (fun n => ∫ x, Φ x * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x ∂volume)
        atTop (nhds (∫ u, φ u ∂μ_D)) := by
      have h1 := hD4_weak Φ hΦ_cont hΦ_supp hΦ_nn
      have hlim_eq : (∫ x4 : Vec3, ∫ u : Vec3 × Vec3 × Vec3,
          Φ (add3 u.1 x4, add3 u.2.1 x4, add3 u.2.2 x4, x4) ∂μ_D) = ∫ u, φ u ∂μ_D := by
        have hinner : ∀ x4 : Vec3, (∫ u : Vec3 × Vec3 × Vec3,
            Φ (add3 u.1 x4, add3 u.2.1 x4, add3 u.2.2 x4, x4) ∂μ_D) =
            tent3 x4 * ∫ u, φ u ∂μ_D := fun x4 => by
          have hsub_add : ∀ a : Vec3, sub3 (add3 a x4) x4 = a := fun a => by
            unfold add3 sub3; ext <;> dsimp only <;> ring
          simp only [Φ, hsub_add]
          rw [integral_mul_const, mul_comm]
        simp_rw [hinner, integral_mul_const, tent3_integral, one_mul]
      rwa [hlim_eq] at h1
    -- `meshInterp1` `L¹` convergence on `cube3 (2 * (R + 1) + 1) ⊆ cube3 (2 * (K_nat + 2))`
    let K2 : ℕ := K_nat + 2
    have hK2_pos : 0 < K2 := by dsimp [K2]; omega
    have hsub_K2 : cube3 (2 * (R + 1) + 1) ⊆ cube3 (2 * (K2 : ℝ)) := fun z hz => by
      have hle : 2 * (R + 1) + 1 ≤ 2 * (K2 : ℝ) := by dsimp [R, K2]; push_cast; linarith
      simp only [cube3, Set.mem_prod, Set.mem_Icc] at hz ⊢
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hmesh_K2 := sec4_meshInterp1_unit_L1_tendsto_of_centered hK2_pos M hM_pos hM_top g G
      (hG_loc (2 * (K2 : ℝ) + 1) (by positivity))
      (fun n => hcent_int (2 * (K2 : ℝ) + 1) (by positivity) n)
      (hcent_L1 (2 * (K2 : ℝ) + 1) (by positivity))
    have hmesh_L1 : Tendsto (fun n => ∫ w in cube3 (2 * (R + 1) + 1),
        |meshInterp1 1 (M n) (g n) w - G w|) atTop (nhds 0) :=
      squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
        (fun n => setIntegral_mono_set
          (((meshInterp1_integrableOn_cube3 (by positivity) (hM_pos n) (g n)).sub
            (hG_loc (2 * (K2 : ℝ)) (by positivity))).abs)
          (Eventually.of_forall fun _ => abs_nonneg _) hsub_K2.eventuallyLE)
        hmesh_K2
    have hfd_L1 := sec4_floorDiff_L1_tendsto hR1 M hM_pos hM_top g G
      (hG_loc (2 * (R + 1) + 1) (by positivity))
      (fun n => meshInterp1_integrableOn_cube3 (by positivity) (hM_pos n) (g n))
      hmesh_L1
    have hG_2var : IntegrableOn (fun p : Vec3 × Vec3 => G (sub3 p.1 p.2)) (cube3 (R + 1) ×ˢ cube3 (R + 1)) volume := by
      let sh : Vec3 × Vec3 ≃ᵐ Vec3 × Vec3 :=
        { toFun := fun p => (sub3 p.1 p.2, p.2)
          invFun := fun p => (add3 p.1 p.2, p.2)
          left_inv := fun ⟨a, b⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
          right_inv := fun ⟨a, b⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
          measurable_toFun := by
            change Measurable (fun p : Vec3 × Vec3 =>
              ((p.1.1 - p.2.1, p.1.2.1 - p.2.2.1, p.1.2.2 - p.2.2.2), p.2)); fun_prop
          measurable_invFun := by
            change Measurable (fun p : Vec3 × Vec3 =>
              ((p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 + p.2.2.2), p.2)); fun_prop }
      have hmp_sh : MeasurePreserving sh volume volume := by
        refine ⟨sh.measurable, ?_⟩
        ext s hs
        rw [Measure.map_apply sh.measurable hs, Measure.volume_eq_prod,
          Measure.prod_apply_symm (sh.measurable hs), Measure.prod_apply_symm hs]
        refine lintegral_congr fun y => ?_
        exact (mp_sub_right_vec3_l2 y).measure_preimage
          (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
      have hprod_G : IntegrableOn (fun q : Vec3 × Vec3 => G q.1) (cube3 (2 * (R + 1)) ×ˢ cube3 (R + 1)) volume := by
        unfold IntegrableOn
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        simpa only [mul_one] using (hG_loc (2 * (R + 1)) (by positivity)).mul_prod
          (integrableOn_const (C := (1 : ℝ)) (hs := cube3_volume_ne_top_l2 hR1.le))
      have him_sub : sh '' (cube3 (R + 1) ×ˢ cube3 (R + 1)) ⊆ cube3 (2 * (R + 1)) ×ˢ cube3 (R + 1) := by
        rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        simp only [sh, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, cube3, sub3, Set.mem_prod, Set.mem_Icc] at hx hy ⊢
        exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hy⟩
      have hpre := (hmp_sh.integrableOn_comp_preimage sh.measurableEmbedding
        (f := fun q : Vec3 × Vec3 => G q.1) (s := sh '' (cube3 (R + 1) ×ˢ cube3 (R + 1)))).mpr
        (hprod_G.mono_set him_sub)
      rwa [Set.preimage_image_eq _ sh.injective] at hpre
    have hpair4 := sec4_pair4_L1_tendsto hR1 (fun n => floorDiffInterp (1 / (M n : ℝ)) (g n))
      (fun x y => G (sub3 x y))
      (fun n => floorDiffInterp_integrableOn_cube3_prod hR1.le (div_pos zero_lt_one (Nat.cast_pos.mpr (hM_pos n))) (g n))
      hG_2var hfd_L1
    -- Helper: from `Q4` `L¹` convergence `P_n → P` and `D4_n ≤ P_n`, deduce `∫ φ ∂μ_D ≤ ∫ Φ * P`
    have hpass : ∀ (P_n : ℕ → Vec3 × Vec3 × Vec3 × Vec3 → ℝ) (P : Vec3 × Vec3 × Vec3 × Vec3 → ℝ),
        (∀ n x, 0 ≤ P_n n x) → (∀ n x, floorD4Cont (1 / (M n : ℝ)) (D_diff n) x ≤ P_n n x) →
        (∀ n, IntegrableOn (P_n n) Q4 volume) → IntegrableOn P Q4 volume →
        Tendsto (fun n => ∫ x in Q4, |P_n n x - P x|) atTop (nhds 0) →
        ∫ u, φ u ∂μ_D ≤ ∫ x, Φ x * P x ∂volume := by
      intro P_n P hPn_nn hle_Pn hPn_int hP_int hPn_L1
      have hlim_Pn : Tendsto (fun n => ∫ x, Φ x * P_n n x ∂volume) atTop (nhds (∫ x, Φ x * P x ∂volume)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
          (by simpa using hPn_L1.const_mul MΦ)
        have hset1 : (∫ x in Q4, Φ x * P_n n x ∂volume) = ∫ x, Φ x * P_n n x ∂volume :=
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hΦ_zero x hx])
        have hset2 : (∫ x in Q4, Φ x * P x ∂volume) = ∫ x, Φ x * P x ∂volume :=
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hΦ_zero x hx])
        rw [← hset1, ← hset2]
        have hi1 : IntegrableOn (fun x => Φ x * P_n n x) Q4 volume :=
          ((hPn_int n).const_mul MΦ).mono' (hΦ_cont.aestronglyMeasurable.restrict.mul (hPn_int n).1)
            ((ae_restrict_mem hQ4_meas).mono fun x hx => by
              rw [Real.norm_of_nonneg (mul_nonneg (hΦ_nn x) (hPn_nn n x))]
              exact mul_le_mul_of_nonneg_right (hΦ_le x hx) (hPn_nn n x))
        have hi2 : IntegrableOn (fun x => Φ x * P x) Q4 volume :=
          (hP_int.abs.const_mul MΦ).mono' (hΦ_cont.aestronglyMeasurable.restrict.mul hP_int.1)
            ((ae_restrict_mem hQ4_meas).mono fun x hx => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦ_nn x)]
              exact mul_le_mul_of_nonneg_right (hΦ_le x hx) (abs_nonneg _))
        rw [← integral_sub hi1 hi2, Real.norm_eq_abs]
        calc |∫ x in Q4, (Φ x * P_n n x - Φ x * P x)|
            ≤ ∫ x in Q4, |Φ x * P_n n x - Φ x * P x| := abs_integral_le_integral_abs
          _ ≤ ∫ x in Q4, MΦ * |P_n n x - P x| := by
              refine setIntegral_mono_on (hi1.sub hi2).abs (((hPn_int n).sub hP_int).abs.const_mul MΦ) hQ4_meas
                fun x hx => ?_
              rw [← mul_sub, abs_mul, abs_of_nonneg (hΦ_nn x)]
              exact mul_le_mul_of_nonneg_right (hΦ_le x hx) (abs_nonneg _)
          _ = MΦ * ∫ x in Q4, |P_n n x - P x| := integral_const_mul _ _
      refine le_of_tendsto_of_tendsto hlhs_tendsto hlim_Pn (Eventually.of_forall fun n => ?_)
      dsimp only
      have hsetD : (∫ x in Q4, Φ x * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x ∂volume) =
          ∫ x, Φ x * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hΦ_zero x hx])
      have hsetP : (∫ x in Q4, Φ x * P_n n x ∂volume) = ∫ x, Φ x * P_n n x ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hΦ_zero x hx])
      rw [← hsetD, ← hsetP]
      have hDn_int := floorD4Cont_integrableOn_Q4 hR1.le (div_pos zero_lt_one (Nat.cast_pos.mpr (hM_pos n))) (D_diff n)
      have hiD : IntegrableOn (fun x => Φ x * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x) Q4 volume :=
        (hDn_int.const_mul MΦ).mono' (hΦ_cont.aestronglyMeasurable.restrict.mul hDn_int.1)
          ((ae_restrict_mem hQ4_meas).mono fun x hx => by
            have hDx : 0 ≤ floorD4Cont (1 / (M n : ℝ)) (D_diff n) x := hDn_nn n _
            rw [Real.norm_of_nonneg (mul_nonneg (hΦ_nn x) hDx)]
            exact mul_le_mul_of_nonneg_right (hΦ_le x hx) hDx)
      have hiP : IntegrableOn (fun x => Φ x * P_n n x) Q4 volume :=
        ((hPn_int n).const_mul MΦ).mono' (hΦ_cont.aestronglyMeasurable.restrict.mul (hPn_int n).1)
          ((ae_restrict_mem hQ4_meas).mono fun x hx => by
            rw [Real.norm_of_nonneg (mul_nonneg (hΦ_nn x) (hPn_nn n x))]
            exact mul_le_mul_of_nonneg_right (hΦ_le x hx) (hPn_nn n x))
      exact setIntegral_mono_on hiD hiP hQ4_meas fun x _ => mul_le_mul_of_nonneg_left (hle_Pn n x) (hΦ_nn x)
    -- Integrability of the two pair-product functions on `Q4`
    have hQ4_prod : volume.restrict Q4 =
        (volume.restrict (cube3 (R + 1))).prod ((volume.restrict (cube3 (R + 1))).prod
          ((volume.restrict (cube3 (R + 1))).prod (volume.restrict (cube3 (R + 1))))) := by
      dsimp [Q4]; rw [Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]; rfl
    have hμR_fin : IsFiniteMeasure (volume.restrict (cube3 (R + 1))) := ⟨by simp [cube3_volume_l2 hR1.le]⟩
    set μ2 : Measure (Vec3 × Vec3) := volume.restrict (cube3 (R + 1) ×ˢ cube3 (R + 1))
    have hμ2_prod : μ2 = (volume.restrict (cube3 (R + 1))).prod (volume.restrict (cube3 (R + 1))) := by
      dsimp [μ2]; rw [Measure.volume_eq_prod, Measure.prod_restrict]
    let e13 : Vec3 × Vec3 × Vec3 × Vec3 ≃ᵐ (Vec3 × Vec3) × (Vec3 × Vec3) :=
      { toFun := fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2))
        invFun := fun q => (q.1.1, q.2.1, q.1.2, q.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        measurable_toFun := (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
          ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        measurable_invFun := (measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))) }
    let e12 : Vec3 × Vec3 × Vec3 × Vec3 ≃ᵐ (Vec3 × Vec3) × (Vec3 × Vec3) :=
      { toFun := fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2))
        invFun := fun q => (q.1.1, q.1.2, q.2.1, q.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        measurable_toFun := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        measurable_invFun := (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk
            ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))) }
    set μR := volume.restrict (cube3 (R + 1))
    have hmp_e12 : MeasurePreserving e12 (volume.restrict Q4) (μ2.prod μ2) := by
      rw [hQ4_prod, hμ2_prod]; exact (measurePreserving_prodAssoc μR μR (μR.prod μR)).symm
    have hmp_e13 : MeasurePreserving e13 (volume.restrict Q4) (μ2.prod μ2) := by
      rw [hQ4_prod, hμ2_prod]
      have hswap23 : MeasurePreserving
          (fun x : Vec3 × Vec3 × Vec3 × Vec3 => (x.1, x.2.2.1, x.2.1, x.2.2.2))
          (μR.prod (μR.prod (μR.prod μR))) (μR.prod (μR.prod (μR.prod μR))) := by
        have hs1 : MeasurePreserving (fun p : Vec3 × (Vec3 × Vec3) => ((p.1, p.2.1), p.2.2))
            (μR.prod (μR.prod μR)) ((μR.prod μR).prod μR) := (measurePreserving_prodAssoc μR μR μR).symm
        have hs2 : MeasurePreserving (fun p : (Vec3 × Vec3) × Vec3 => ((p.1.2, p.1.1), p.2))
            ((μR.prod μR).prod μR) ((μR.prod μR).prod μR) :=
          Measure.measurePreserving_swap.prod (MeasurePreserving.id μR)
        have hs3 : MeasurePreserving (fun p : (Vec3 × Vec3) × Vec3 => (p.1.1, (p.1.2, p.2)))
            ((μR.prod μR).prod μR) (μR.prod (μR.prod μR)) := measurePreserving_prodAssoc μR μR μR
        exact (MeasurePreserving.id μR).prod ((hs3.comp hs2).comp hs1)
      exact ((measurePreserving_prodAssoc μR μR (μR.prod μR)).symm).comp hswap23
    have hsubZ3_cancel : ∀ a b c : ℤ × ℤ × ℤ, subZ3 (subZ3 a c) (subZ3 b c) = subZ3 a b := by
      intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩; unfold subZ3; ext <;> dsimp only <;> ring
    have hshear_eval : ∀ (F : Vec3 × Vec3 × Vec3 → ℝ),
        (∫ x : Vec3 × Vec3 × Vec3 × Vec3,
          Φ x * F (sub3 x.1 x.2.2.2, sub3 x.2.1 x.2.2.2, sub3 x.2.2.1 x.2.2.2) ∂volume) =
        ∫ u : Vec3 × Vec3 × Vec3, φ u * F u ∂volume := by
      intro F
      have h1 := mp_diffShear4.integral_comp diffShear4.measurableEmbedding
        (fun p : (Vec3 × Vec3 × Vec3) × Vec3 => (φ p.1 * F p.1) * tent3 p.2)
      have hcomp_eq : (fun x : Vec3 × Vec3 × Vec3 × Vec3 =>
          (φ (diffShear4 x).1 * F (diffShear4 x).1) * tent3 (diffShear4 x).2) =
          fun x => Φ x * F (sub3 x.1 x.2.2.2, sub3 x.2.1 x.2.2.2, sub3 x.2.2.1 x.2.2.2) := by
        ext x; dsimp only [diffShear4, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Φ]; ring
      rw [hcomp_eq] at h1
      rw [h1, Measure.volume_eq_prod, integral_prod_mul (f := fun u => φ u * F u) (g := tent3),
        tent3_integral, mul_one]
    constructor
    · have hbound1 := hpass
        (fun n x => floorDiffInterp (1 / (M n : ℝ)) (g n) x.1 x.2.2.1 * floorDiffInterp (1 / (M n : ℝ)) (g n) x.2.1 x.2.2.2)
        (fun x => G (sub3 x.1 x.2.2.1) * G (sub3 x.2.1 x.2.2.2))
        (fun n _ => mul_nonneg (hg_nn n _) (hg_nn n _))
        (fun n x => by
          have h := hhuang25_1 n (subZ3 (floorIdx3 (1 / (M n : ℝ)) x.1) (floorIdx3 (1 / (M n : ℝ)) x.2.2.2))
            (subZ3 (floorIdx3 (1 / (M n : ℝ)) x.2.1) (floorIdx3 (1 / (M n : ℝ)) x.2.2.2))
            (subZ3 (floorIdx3 (1 / (M n : ℝ)) x.2.2.1) (floorIdx3 (1 / (M n : ℝ)) x.2.2.2))
          rw [hsubZ3_cancel] at h; exact h)
        (fun n => (hmp_e13.integrable_comp_emb e13.measurableEmbedding).mpr
          ((floorDiffInterp_integrableOn_cube3_prod hR1.le (div_pos zero_lt_one (Nat.cast_pos.mpr (hM_pos n))) (g n)).mul_prod
            (floorDiffInterp_integrableOn_cube3_prod hR1.le (div_pos zero_lt_one (Nat.cast_pos.mpr (hM_pos n))) (g n))))
        ((hmp_e13.integrable_comp_emb e13.measurableEmbedding).mpr (hG_2var.mul_prod hG_2var))
        hpair4.1
      have hrew1 : (fun x : Vec3 × Vec3 × Vec3 × Vec3 => Φ x * (G (sub3 x.1 x.2.2.1) * G (sub3 x.2.1 x.2.2.2))) =
          fun x => Φ x * (G (sub3 (sub3 x.1 x.2.2.2) (sub3 x.2.2.1 x.2.2.2)) * G (sub3 x.2.1 x.2.2.2)) := by
        ext x
        have heq : sub3 x.1 x.2.2.1 = sub3 (sub3 x.1 x.2.2.2) (sub3 x.2.2.1 x.2.2.2) := by
          unfold sub3; ext <;> dsimp only <;> ring
        rw [heq]
      rw [hrew1, hshear_eval (fun u => G (sub3 u.1 u.2.2) * G u.2.1)] at hbound1
      exact hbound1
    · have hbound2 := hpass
        (fun n x => floorDiffInterp (1 / (M n : ℝ)) (g n) x.1 x.2.1 * floorDiffInterp (1 / (M n : ℝ)) (g n) x.2.2.1 x.2.2.2)
        (fun x => G (sub3 x.1 x.2.1) * G (sub3 x.2.2.1 x.2.2.2))
        (fun n _ => mul_nonneg (hg_nn n _) (hg_nn n _))
        (fun n x => by
          have h := hhuang25_2 n (subZ3 (floorIdx3 (1 / (M n : ℝ)) x.1) (floorIdx3 (1 / (M n : ℝ)) x.2.2.2))
            (subZ3 (floorIdx3 (1 / (M n : ℝ)) x.2.1) (floorIdx3 (1 / (M n : ℝ)) x.2.2.2))
            (subZ3 (floorIdx3 (1 / (M n : ℝ)) x.2.2.1) (floorIdx3 (1 / (M n : ℝ)) x.2.2.2))
          rw [hsubZ3_cancel] at h; exact h)
        (fun n => (hmp_e12.integrable_comp_emb e12.measurableEmbedding).mpr
          ((floorDiffInterp_integrableOn_cube3_prod hR1.le (div_pos zero_lt_one (Nat.cast_pos.mpr (hM_pos n))) (g n)).mul_prod
            (floorDiffInterp_integrableOn_cube3_prod hR1.le (div_pos zero_lt_one (Nat.cast_pos.mpr (hM_pos n))) (g n))))
        ((hmp_e12.integrable_comp_emb e12.measurableEmbedding).mpr (hG_2var.mul_prod hG_2var))
        hpair4.2
      have hrew2 : (fun x : Vec3 × Vec3 × Vec3 × Vec3 => Φ x * (G (sub3 x.1 x.2.1) * G (sub3 x.2.2.1 x.2.2.2))) =
          fun x => Φ x * (G (sub3 (sub3 x.1 x.2.2.2) (sub3 x.2.1 x.2.2.2)) * G (sub3 x.2.2.1 x.2.2.2)) := by
        ext x
        have heq : sub3 x.1 x.2.1 = sub3 (sub3 x.1 x.2.2.2) (sub3 x.2.1 x.2.2.2) := by
          unfold sub3; ext <;> dsimp only <;> ring
        rw [heq]
      rw [hrew2, hshear_eval (fun u => G (sub3 u.1 u.2.1) * G u.2.2)] at hbound2
      exact hbound2
  have hdom1 := sec4_weak_Cc_domination_to_measure_bound μ_D _ hF1_nn hF1_loc
    (fun φ h1 h2 h3 => (hCc_both φ h1 h2 h3).1)
  have hdom2 := sec4_weak_Cc_domination_to_measure_bound μ_D _ hF2_nn hF2_loc
    (fun φ h1 h2 h3 => (hCc_both φ h1 h2 h3).2)
  have hle : μ_D ≤ volume.withDensity (fun u : Vec3 × Vec3 × Vec3 => ENNReal.ofReal (G (sub3 u.1 u.2.2) * G u.2.1)) :=
    Measure.le_iff.mpr fun s hs => by rw [withDensity_apply _ hs]; exact hdom1 s hs
  have hac : μ_D ≪ volume :=
    (Measure.absolutelyContinuous_of_le hle).trans (withDensity_absolutelyContinuous _ _)
  have hae1 := rnDeriv_toReal_le_of_setwise volume μ_D _ hF1_nn hdom1
  have hae2 := rnDeriv_toReal_le_of_setwise volume μ_D _ hF2_nn hdom2
  refine ⟨?_, ?_⟩
  · have hcongr : (fun u => ENNReal.ofReal (μ_D.rnDeriv volume u).toReal) =ᵐ[volume] μ_D.rnDeriv volume := by
      filter_upwards [Measure.rnDeriv_lt_top μ_D volume] with u hu
      exact ENNReal.ofReal_toReal hu.ne
    rw [withDensity_congr_ae hcongr, Measure.withDensity_rnDeriv_eq μ_D volume hac]
  · filter_upwards [hae1, hae2] with u h1 h2
    exact ⟨h1, h2⟩

end

end IsingNontrivialScattering.Proofs
