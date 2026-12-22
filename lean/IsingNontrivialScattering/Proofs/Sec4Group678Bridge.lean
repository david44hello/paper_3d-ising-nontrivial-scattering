-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.Main
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec4CoordMonotoneAndL2
public import IsingNontrivialScattering.Proofs.Sec4ContinuumEq44
public import IsingNontrivialScattering.Proofs.Sec4CenteredMeshBridge
public import IsingNontrivialScattering.Proofs.Sec4LatticeToContinuumBridge
public import IsingNontrivialScattering.Proofs.Sec4PairMajorants
public import IsingNontrivialScattering.Proofs.Sec4WeakMajorantAndQuadric
public import IsingNontrivialScattering.Proofs.Sec4TestedUrsell4
import Mathlib.MeasureTheory.Covering.DensityTheorem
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

/-! ### Section 4.1 & 4.3: End-to-End Bridge for Coordinate Monotonicity, Box-Average Convergence,
Pair Majorants, Weighted Eq. (4.4), and Tested-Field Four-Point Ursell Identity

Completes the four remaining links in Section 4:
1. **Lattice coordinate monotonicity from finite reflection-symmetric ferromagnetic Ising boxes**
   (`sec4_latCoordNonincreasing_of_reflection_boxes`): derives `LatCoordNonincreasing g` directly
   from `sec4_reflection_plane_monotonicity` (`Sec4CoordMonotoneAndL2.lean`) + axis-reflection symmetry.
2. **Limit power majorant, open-octant box-average convergence, and strong local `L¹`/`L²`/`G²`-`L¹`
   convergence from two-point weak `C_c` convergence** (`sec4_G_majorant_and_centered_L1_sqL1`):
   derives `|G u| ≤ C_p * |u|^{-p}` a.e.,
   approximates open-octant boxes by inner/outer continuous trapezoid ramps, invokes Mathlib's
   Lebesgue differentiation theorem (`IsUnifLocDoublingMeasure.ae_tendsto_average`), and derives
   strong `L¹`, `L²`, and `G²`-`L¹` convergence on every `cube3 R`.
3. **Unified pair-majorant + weighted Eq. (4.4) closure** (`sec4_close_group6_and_7_unified`):
   from ONE shared lattice sequence `(M, g, D_diff)` at mesh `1 / M n`, derives both
   `μ_D = volume.withDensity (ofReal ∘ D_dens)` + continuum pair majorants (`C_D = 1`) AND
   the continuum Eq. (4.4) for every `N : ℕ` (using `N * M n` cells for `N ≥ 1`).
4. **Measure-form tested-field Ursell identity** (`sec4_close_group8_from_muD_def`):
   combines `μ_D = volume.withDensity (ofReal ∘ D_dens)` with the `μ_D`-integral four-point Ursell
   definition and `Sec4TestedUrsell4.sec4_tested_ursell4_ampConv`. -/

/-! #### Part 1: Lattice Coordinate Monotonicity from Reflection-Symmetric Finite Ising Boxes -/

private lemma le_of_reflectionBoxLimitPair {g : (ℤ × ℤ × ℤ) → ℝ} {k_far k_near : ℤ × ℤ × ℤ}
    (h : IsReflectionBoxLimitPair g k_far k_near) : g k_far ≤ g k_near := by
  rcases h with ⟨L, E_int, E_cross, _, _, _, _, _, u_int, v_int, β_int, w_cross, β_cross,
    x, y, c, hβi, hβc, hc, hlim_far, hlim_near⟩
  refine le_of_tendsto_of_tendsto hlim_far hlim_near (Eventually.of_forall fun m => ?_)
  dsimp only [reflectionBoxTwoPt]
  exact mul_le_mul_of_nonneg_left
    (sec4_reflection_plane_monotonicity (u_int m) (v_int m) (β_int m) (hβi m)
      (w_cross m) (β_cross m) (hβc m) (x m) (y m)).2 (hc m)

/-- **Derive `LatCoordNonincreasing g` from axis-reflection symmetry and finite reflection-symmetric
ferromagnetic Ising box exhaustion (`sec4_reflection_plane_monotonicity`).** -/
theorem sec4_latCoordNonincreasing_of_reflection_boxes
    (g : (ℤ × ℤ × ℤ) → ℝ)
    (hsym1 : ∀ a b c : ℤ, g (-a, b, c) = g (a, b, c))
    (hsym2 : ∀ a b c : ℤ, g (a, -b, c) = g (a, b, c))
    (hsym3 : ∀ a b c : ℤ, g (a, b, -c) = g (a, b, c))
    (hstep1 : ∀ a b c : ℤ, 0 ≤ a → IsReflectionBoxLimitPair g (a + 1, b, c) (a, b, c))
    (hstep2 : ∀ a b c : ℤ, 0 ≤ b → IsReflectionBoxLimitPair g (a, b + 1, c) (a, b, c))
    (hstep3 : ∀ a b c : ℤ, 0 ≤ c → IsReflectionBoxLimitPair g (a, b, c + 1) (a, b, c)) :
    LatCoordNonincreasing g := by
  have habs_eq : ∀ p : ℤ × ℤ × ℤ, g p = g (|p.1|, |p.2.1|, |p.2.2|) := fun ⟨p1, p2, p3⟩ => by
    have h1 : ∀ t : ℤ, ∀ x y : ℤ, g (t, x, y) = g (|t|, x, y) := fun t x y => by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_neg ht, hsym1]
    have h2 : ∀ t : ℤ, ∀ x y : ℤ, g (x, t, y) = g (x, |t|, y) := fun t x y => by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_neg ht, hsym2]
    have h3 : ∀ t : ℤ, ∀ x y : ℤ, g (x, y, t) = g (x, y, |t|) := fun t x y => by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_neg ht, hsym3]
    rw [h1 p1 p2 p3, h2 p2 |p1| p3, h3 p3 |p1| |p2|]
  have hmono1 : ∀ (a₁ b₁ b c : ℤ), 0 ≤ a₁ → a₁ ≤ b₁ → g (b₁, b, c) ≤ g (a₁, b, c) := by
    intro a₁ b₁ b c ha₁ hab
    obtain ⟨k, hk⟩ : ∃ k : ℕ, b₁ = a₁ + (k : ℤ) := ⟨(b₁ - a₁).toNat, by omega⟩
    subst hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : g (a₁ + ((k + 1 : ℕ) : ℤ), b, c) ≤ g (a₁ + (k : ℤ), b, c) := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
        exact le_of_reflectionBoxLimitPair (hstep1 (a₁ + (k : ℤ)) b c (by omega))
      exact le_trans h1 (ih (by omega))
  have hmono2 : ∀ (a a₂ b₂ c : ℤ), 0 ≤ a₂ → a₂ ≤ b₂ → g (a, b₂, c) ≤ g (a, a₂, c) := by
    intro a a₂ b₂ c ha₂ hab
    obtain ⟨k, hk⟩ : ∃ k : ℕ, b₂ = a₂ + (k : ℤ) := ⟨(b₂ - a₂).toNat, by omega⟩
    subst hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : g (a, a₂ + ((k + 1 : ℕ) : ℤ), c) ≤ g (a, a₂ + (k : ℤ), c) := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
        exact le_of_reflectionBoxLimitPair (hstep2 a (a₂ + (k : ℤ)) c (by omega))
      exact le_trans h1 (ih (by omega))
  have hmono3 : ∀ (a b a₃ b₃ : ℤ), 0 ≤ a₃ → a₃ ≤ b₃ → g (a, b, b₃) ≤ g (a, b, a₃) := by
    intro a b a₃ b₃ ha₃ hab
    obtain ⟨k, hk⟩ : ∃ k : ℕ, b₃ = a₃ + (k : ℤ) := ⟨(b₃ - a₃).toNat, by omega⟩
    subst hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : g (a, b, a₃ + ((k + 1 : ℕ) : ℤ)) ≤ g (a, b, a₃ + (k : ℤ)) := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
        exact le_of_reflectionBoxLimitPair (hstep3 a b (a₃ + (k : ℤ)) (by omega))
      exact le_trans h1 (ih (by omega))
  intro a b h1 h2 h3
  rw [habs_eq a, habs_eq b]
  exact le_trans (hmono1 |a.1| |b.1| |b.2.1| |b.2.2| (abs_nonneg _) h1)
    (le_trans (hmono2 |a.1| |a.2.1| |b.2.1| |b.2.2| (abs_nonneg _) h2)
      (hmono3 |a.1| |a.2.1| |a.2.2| |b.2.2| (abs_nonneg _) h3))

/-! #### Part 2: Limit Power Majorant, Box-Average Convergence, and Strong Local `L¹`/`L²`/`G²`-`L¹` Convergence -/

private lemma cube3_measurableSet_b (R : ℝ) : MeasurableSet (cube3 R) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

private lemma cube3_volume_b {R : ℝ} (hR : 0 ≤ R) :
    volume (cube3 R) = ENNReal.ofReal ((2 * R) ^ 3) := by
  unfold cube3
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

private lemma cube3_volume_ne_top_b {R : ℝ} (hR : 0 ≤ R) : volume (cube3 R) ≠ ⊤ := by
  rw [cube3_volume_b hR]; exact ENNReal.ofReal_ne_top

/-- Power majorant `|u|^{-p}` (`0 ≤ p < 3/2`) is locally integrable (and locally `L²`) on `Vec3`. -/
private lemma rpow_neg_locallyIntegrable {C_p p : ℝ} (hCp : 0 ≤ C_p) (hp0 : 0 ≤ p) (hp : p < 3 / 2) :
    LocallyIntegrable (fun u : Vec3 => C_p * (norm3 u) ^ (-p)) volume := by
  intro x
  let R : ℝ := max (max |x.1| |x.2.1|) |x.2.2| + 2
  have hR : 0 < R := by dsimp [R]; positivity
  let openBox : Set Vec3 := Set.Ioo (-R) R ×ˢ (Set.Ioo (-R) R ×ˢ Set.Ioo (-R) R)
  have hopen : IsOpen openBox := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hx_mem : x ∈ openBox := by
    have h1 : |x.1| < R := by dsimp [R]; linarith [le_max_left (max |x.1| |x.2.1|) |x.2.2|, le_max_left |x.1| |x.2.1|]
    have h2 : |x.2.1| < R := by dsimp [R]; linarith [le_max_left (max |x.1| |x.2.1|) |x.2.2|, le_max_right |x.1| |x.2.1|]
    have h3 : |x.2.2| < R := by dsimp [R]; linarith [le_max_right (max |x.1| |x.2.1|) |x.2.2|]
    exact ⟨abs_lt.mp h1, abs_lt.mp h2, abs_lt.mp h3⟩
  have hsub : openBox ⊆ cube3 R := fun u hu =>
    ⟨⟨hu.1.1.le, hu.1.2.le⟩, ⟨hu.2.1.1.le, hu.2.1.2.le⟩, ⟨hu.2.2.1.le, hu.2.2.2.le⟩⟩
  refine ⟨cube3 R, Filter.mem_of_superset (hopen.mem_nhds hx_mem) hsub, ?_⟩
  have hr2 : IntegrableOn (fun u : Vec3 => (norm3 u) ^ (-2 * p)) (cube3 R) volume :=
    sec4_integrableOn_norm3_rpow_cube3 hp0 hp hR
  have hmeas : AEStronglyMeasurable (fun u : Vec3 => C_p * (norm3 u) ^ (-p)) (volume.restrict (cube3 R)) := by
    have hcn : Continuous (fun u : Vec3 => norm3 u) := by unfold norm3 normSq3 dot3; fun_prop
    exact (measurable_const.mul (hcn.measurable.pow_const (-p))).aestronglyMeasurable
  refine ((integrableOn_const (C := C_p) (hs := cube3_volume_ne_top_b hR.le)).add (hr2.const_mul C_p)).mono' hmeas
    (Eventually.of_forall fun u => ?_)
  have hnn : 0 ≤ (norm3 u) ^ (-p) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  rw [Real.norm_of_nonneg (mul_nonneg hCp hnn)]
  have hnorm_nn : 0 ≤ norm3 u := Real.sqrt_nonneg _
  have hsq : ((norm3 u) ^ (-p)) ^ 2 = (norm3 u) ^ (-2 * p) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnorm_nn]; congr 1; push_cast; ring
  dsimp only [Pi.add_apply]
  have h1 : (norm3 u) ^ (-p) ≤ 1 + (norm3 u) ^ (-2 * p) := by
    rw [← hsq]; nlinarith [sq_nonneg ((norm3 u) ^ (-p) - 1)]
  have h2 := mul_le_mul_of_nonneg_left h1 hCp
  linarith

/-- **Derive `|G u| ≤ C_p * |u|^{-p}` a.e. from uniform power majorant on `G_n` + weak `C_c` convergence.** -/
theorem sec4_derive_G_power_majorant_of_weak
    (G_n : ℕ → Vec3 → ℝ) (G : Vec3 → ℝ) {C_p p : ℝ}
    (hCp : 0 ≤ C_p) (hp0 : 0 ≤ p) (hp : p < 3 / 2)
    (_hG_meas : AEStronglyMeasurable G volume) (hG_nn : ∀ u, 0 ≤ G u)
    (hG_loc : LocallyIntegrable G volume)
    (hGn_meas : ∀ n, AEStronglyMeasurable (G_n n) volume)
    (hGn_maj : ∀ n, ∀ᵐ u : Vec3 ∂volume, |G_n n u| ≤ C_p * (norm3 u) ^ (-p))
    (hG_weak : ∀ φ : Vec3 → ℝ, Continuous φ → HasCompactSupport φ → (∀ u, 0 ≤ φ u) →
      Tendsto (fun n => ∫ u, φ u * G_n n u ∂volume) atTop (nhds (∫ u, φ u * G u ∂volume))) :
    ∀ᵐ u : Vec3 ∂volume, |G u| ≤ C_p * (norm3 u) ^ (-p) := by
  let maj : Vec3 → ℝ := fun u => C_p * (norm3 u) ^ (-p)
  have hmaj_loc : LocallyIntegrable maj volume := rpow_neg_locallyIntegrable hCp hp0 hp
  have hCc : ∀ φ : Vec3 → ℝ, Continuous φ → HasCompactSupport φ → (∀ u, 0 ≤ φ u) →
      ∫ u, φ u * G u ∂volume ≤ ∫ u, φ u * maj u ∂volume := by
    intro φ hφ_cont hφ_supp hφ_nn
    refine le_of_tendsto (hG_weak φ hφ_cont hφ_supp hφ_nn) (Eventually.of_forall fun n => ?_)
    have hφ_maj : Integrable (fun u => φ u * maj u) volume := by
      simpa only [smul_eq_mul] using hmaj_loc.integrable_smul_left_of_hasCompactSupport hφ_cont hφ_supp
    have hφ_Gn : Integrable (fun u => φ u * G_n n u) volume := by
      refine hφ_maj.mono' (hφ_cont.aestronglyMeasurable.mul (hGn_meas n)) ?_
      filter_upwards [hGn_maj n] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn u)]
      exact mul_le_mul_of_nonneg_left hu (hφ_nn u)
    refine integral_mono_ae hφ_Gn hφ_maj ?_
    filter_upwards [hGn_maj n] with u hu
    exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hu) (hφ_nn u)
  -- Embed `Vec3` into `Vec3 × Vec3 × Vec3` via `tent3` (or directly use Lebesgue differentiation on closed balls!)
  have hdiff_loc : LocallyIntegrable (fun u : Vec3 => maj u - G u) volume := hmaj_loc.sub hG_loc
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure Vec3)) hdiff_loc 1
  filter_upwards [hleb] with u hu
  rw [abs_of_nonneg (hG_nn u)]
  have hlim' : Tendsto (fun r : ℝ => ⨍ y in Metric.closedBall u r, (maj y - G y) ∂volume)
      (nhdsWithin 0 (Ioi 0)) (nhds (maj u - G u)) :=
    hu (fun _ => u) id tendsto_id (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp [Metric.mem_closedBall, hr.le])
  have hnn : 0 ≤ maj u - G u := by
    refine ge_of_tendsto hlim' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [setAverage_eq, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ?_
    -- Approximate `1_{closedBall u r}` from inside by continuous ramps `φ_k y := max 0 (min 1 ((k+1) * (r - dist y u)))`
    let φ_k : ℕ → Vec3 → ℝ := fun k y => max 0 (min 1 (((k : ℝ) + 1) * (r - dist y u)))
    have hφk_cont : ∀ k, Continuous (φ_k k) := fun k => by unfold φ_k; fun_prop
    have hφk_nn : ∀ k y, 0 ≤ φ_k k y := fun _ _ => le_max_left _ _
    have hφk_le1 : ∀ k y, φ_k k y ≤ 1 := fun _ _ => max_le zero_le_one (min_le_left _ _)
    have hφk_zero : ∀ k y, y ∉ Metric.closedBall u r → φ_k k y = 0 := fun k y hy => by
      rw [Metric.mem_closedBall, not_le] at hy
      have hnp : ((k : ℝ) + 1) * (r - dist y u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      unfold φ_k; rw [min_eq_right (by linarith), max_eq_left hnp]
    have hφk_supp : ∀ k, HasCompactSupport (φ_k k) := fun k =>
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall u r)
        (fun y hy => by by_contra h; exact hy (hφk_zero k y h))
    have hφk_tendsto : ∀ y ∈ Metric.ball u r, Tendsto (fun k => φ_k k y) atTop (nhds 1) := by
      intro y hy
      rw [Metric.mem_ball] at hy
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / (r - dist y u))
      have hev : ∀ᶠ k : ℕ in atTop, φ_k k y = 1 := by
        filter_upwards [Filter.eventually_ge_atTop K] with k hk
        have h1 : 1 ≤ ((k : ℝ) + 1) * (r - dist y u) := by
          have hkK : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hpos : 0 < r - dist y u := by linarith
          have hm := mul_lt_mul_of_pos_right (lt_of_lt_of_le hK (by linarith : (K : ℝ) ≤ (k : ℝ) + 1)) hpos
          rw [div_mul_cancel₀ _ hpos.ne'] at hm; exact hm.le
        unfold φ_k; rw [min_eq_left h1, max_eq_right zero_le_one]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    have hball_ae : (Metric.ball u r : Set Vec3) =ᵐ[volume] Metric.closedBall u r := by
      have h1 : Metric.ball u r = Set.Ioo (u.1 - r) (u.1 + r) ×ˢ (Set.Ioo (u.2.1 - r) (u.2.1 + r) ×ˢ Set.Ioo (u.2.2 - r) (u.2.2 + r)) := by
        ext v
        simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt, Set.mem_prod, Set.mem_Ioo]
        constructor
        · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have h2 : Metric.closedBall u r = Set.Icc (u.1 - r) (u.1 + r) ×ˢ (Set.Icc (u.2.1 - r) (u.2.1 + r) ×ˢ Set.Icc (u.2.2 - r) (u.2.2 + r)) := by
        ext v
        simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le, Set.mem_prod, Set.mem_Icc]
        constructor
        · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      rw [h1, h2]
      have hae1 : ∀ a : ℝ, (Set.Ioo (a - r) (a + r) : Set ℝ) =ᵐ[volume] Set.Icc (a - r) (a + r) := fun _ => Ioo_ae_eq_Icc
      have h23 : (Set.Ioo (u.2.1 - r) (u.2.1 + r) ×ˢ Set.Ioo (u.2.2 - r) (u.2.2 + r) : Set (ℝ × ℝ)) =ᵐ[volume]
          Set.Icc (u.2.1 - r) (u.2.1 + r) ×ˢ Set.Icc (u.2.2 - r) (u.2.2 + r) := by
        rw [Measure.volume_eq_prod]
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hae1 u.2.1),
          Measure.quasiMeasurePreserving_snd.ae (hae1 u.2.2)] with p hp1 hp2
        change (p.1 ∈ Set.Ioo _ _ ∧ p.2 ∈ Set.Ioo _ _) = (p.1 ∈ Set.Icc _ _ ∧ p.2 ∈ Set.Icc _ _)
        rw [hp1, hp2]
      change _ =ᵐ[volume.prod volume] _
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hae1 u.1),
        Measure.quasiMeasurePreserving_snd.ae h23] with p hp1 hp2
      change (p.1 ∈ Set.Ioo _ _ ∧ p.2 ∈ _) = (p.1 ∈ Set.Icc _ _ ∧ p.2 ∈ _)
      rw [hp1, hp2]
    have hdiff_int : IntegrableOn (fun y => maj y - G y) (Metric.closedBall u r) volume :=
      hdiff_loc.integrableOn_isCompact (isCompact_closedBall u r)
    have hdom : Tendsto (fun k => ∫ y in Metric.closedBall u r, φ_k k y * (maj y - G y) ∂volume)
        atTop (nhds (∫ y in Metric.closedBall u r, (maj y - G y) ∂volume)) := by
      refine tendsto_integral_of_dominated_convergence (fun y => |maj y - G y|)
        (fun k => (hφk_cont k).aestronglyMeasurable.restrict.mul hdiff_int.1)
        hdiff_int.abs (fun k => Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφk_nn k y)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hφk_le1 k y)) ?_
      have hmem : ∀ᵐ y ∂(volume.restrict (Metric.closedBall u r)), y ∈ Metric.ball u r := by
        rw [← Measure.restrict_congr_set hball_ae]; exact ae_restrict_mem Metric.isOpen_ball.measurableSet
      filter_upwards [hmem] with y hy
      simpa using (hφk_tendsto y hy).mul (tendsto_const_nhds (x := maj y - G y))
    refine ge_of_tendsto hdom (Eventually.of_forall fun k => ?_)
    have hset : (∫ y in Metric.closedBall u r, φ_k k y * (maj y - G y) ∂volume) =
        ∫ y, φ_k k y * (maj y - G y) ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hφk_zero k y hy])
    rw [hset]
    have h1 : Integrable (fun y => φ_k k y * maj y) volume := by
      simpa only [smul_eq_mul] using hmaj_loc.integrable_smul_left_of_hasCompactSupport (hφk_cont k) (hφk_supp k)
    have h2 : Integrable (fun y => φ_k k y * G y) volume := by
      simpa only [smul_eq_mul] using hG_loc.integrable_smul_left_of_hasCompactSupport (hφk_cont k) (hφk_supp k)
    have hsub : (fun y => φ_k k y * (maj y - G y)) = fun y => φ_k k y * maj y - φ_k k y * G y := by ext y; ring
    rw [hsub, integral_sub h1 h2]
    linarith [hCc (φ_k k) (hφk_cont k) (hφk_supp k) (hφk_nn k)]
  linarith

/-- 1D continuous trapezoid ramp supported in `[a - δ, b + δ]` equal to `1` on `[a, b]`. -/
private def trap1 (a b δ t : ℝ) : ℝ :=
  min 1 (max 0 (min ((t - (a - δ)) / δ) (((b + δ) - t) / δ)))

private lemma trap1_cont (a b δ : ℝ) : Continuous (trap1 a b δ) := by
  unfold trap1; fun_prop

private lemma trap1_bounds (a b δ t : ℝ) : 0 ≤ trap1 a b δ t ∧ trap1 a b δ t ≤ 1 := by
  unfold trap1
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma trap1_eq_one_of_mem {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Set.Icc a b) :
    trap1 a b δ t = 1 := by
  unfold trap1
  have h1 : 1 ≤ (t - (a - δ)) / δ := by rw [one_le_div hδ]; linarith [ht.1]
  have h2 : 1 ≤ (b + δ - t) / δ := by rw [one_le_div hδ]; linarith [ht.2]
  have hm : 1 ≤ min ((t - (a - δ)) / δ) ((b + δ - t) / δ) := le_min h1 h2
  rw [max_eq_right (le_trans zero_le_one hm), min_eq_left hm]

private lemma trap1_eq_zero_of_not_mem {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ∉ Set.Icc (a - δ) (b + δ)) :
    trap1 a b δ t = 0 := by
  unfold trap1
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  have hle0 : min ((t - (a - δ)) / δ) ((b + δ - t) / δ) ≤ 0 := by
    rcases ht with h1 | h2
    · exact le_trans (min_le_left _ _) (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    · exact le_trans (min_le_right _ _) (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  rw [max_eq_left hle0, min_eq_right zero_le_one]

/-- **Box-average convergence from weak `C_c` convergence + uniform local bound on any compact box
away from the origin.** -/
theorem sec4_box_avg_tendsto_of_weak_and_bound
    (G_n : ℕ → Vec3 → ℝ) (G : Vec3 → ℝ)
    (hGn_nn : ∀ n u, 0 ≤ G_n n u) (hG_nn : ∀ u, 0 ≤ G u)
    (hGn_meas : ∀ n, AEStronglyMeasurable (G_n n) volume) (hG_meas : AEStronglyMeasurable G volume)
    (hG_weak : ∀ φ : Vec3 → ℝ, Continuous φ → HasCompactSupport φ → (∀ u, 0 ≤ φ u) →
      Tendsto (fun n => ∫ u, φ u * G_n n u ∂volume) atTop (nhds (∫ u, φ u * G u ∂volume)))
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h1 : a₁ < b₁) (h2 : a₂ < b₂) (h3 : a₃ < b₃)
    {η₀ M_B : ℝ} (hη₀ : 0 < η₀) (hMB : 0 ≤ M_B)
    (hGn_bd : ∀ n, ∀ᵐ u : Vec3 ∂(volume.restrict
      (Set.Icc (a₁ - η₀) (b₁ + η₀) ×ˢ (Set.Icc (a₂ - η₀) (b₂ + η₀) ×ˢ Set.Icc (a₃ - η₀) (b₃ + η₀)))),
      G_n n u ≤ M_B)
    (hG_bd : ∀ᵐ u : Vec3 ∂(volume.restrict
      (Set.Icc (a₁ - η₀) (b₁ + η₀) ×ˢ (Set.Icc (a₂ - η₀) (b₂ + η₀) ×ˢ Set.Icc (a₃ - η₀) (b₃ + η₀)))),
      G u ≤ M_B) :
    let B : Set Vec3 := Set.Icc a₁ b₁ ×ˢ (Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃)
    Tendsto (fun n => ∫ u in B, G_n n u ∂volume) atTop (nhds (∫ u in B, G u ∂volume)) := by
  intro B
  let Bbig : Set Vec3 := Set.Icc (a₁ - η₀) (b₁ + η₀) ×ˢ (Set.Icc (a₂ - η₀) (b₂ + η₀) ×ˢ Set.Icc (a₃ - η₀) (b₃ + η₀))
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hBbig_meas : MeasurableSet Bbig := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hbox_vol : ∀ (p₁ q₁ p₂ q₂ p₃ q₃ : ℝ), p₁ ≤ q₁ → p₂ ≤ q₂ → p₃ ≤ q₃ →
      volume (Set.Icc p₁ q₁ ×ˢ (Set.Icc p₂ q₂ ×ˢ Set.Icc p₃ q₃)) =
        ENNReal.ofReal ((q₁ - p₁) * (q₂ - p₂) * (q₃ - p₃)) := fun p₁ q₁ p₂ q₂ p₃ q₃ hp1 hp2 hp3 => by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hBbig_fin : volume Bbig ≠ ⊤ := by
    rw [hbox_vol _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)]; exact ENNReal.ofReal_ne_top
  have hGn_int_big : ∀ n, IntegrableOn (G_n n) Bbig volume := fun n =>
    (integrableOn_const (C := M_B) (hs := hBbig_fin)).mono' (hGn_meas n).restrict
      ((hGn_bd n).mono fun u hu => by rw [Real.norm_of_nonneg (hGn_nn n u)]; exact hu)
  have hG_int_big : IntegrableOn G Bbig volume :=
    (integrableOn_const (C := M_B) (hs := hBbig_fin)).mono' hG_meas.restrict
      (hG_bd.mono fun u hu => by rw [Real.norm_of_nonneg (hG_nn u)]; exact hu)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `δ > 0` small enough that both outer collar `B_out \ B` and inner collar `B \ B_in` have volume `< ε / (3 * (M_B + 1))`
  let Lmax : ℝ := max (b₁ - a₁ + 2 * η₀) (max (b₂ - a₂ + 2 * η₀) (b₃ - a₃ + 2 * η₀)) + 1
  have hLmax_pos : 0 < Lmax := by
    dsimp [Lmax]; linarith [le_max_left (b₁ - a₁ + 2 * η₀) (max (b₂ - a₂ + 2 * η₀) (b₃ - a₃ + 2 * η₀))]
  set δ : ℝ := min (min η₀ (min ((b₁ - a₁) / 4) (min ((b₂ - a₂) / 4) ((b₃ - a₃) / 4))))
    (ε / (100 * (M_B + 1) * Lmax ^ 2))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    refine lt_min (lt_min hη₀ (lt_min (by linarith) (lt_min (by linarith) (by linarith)))) (by positivity)
  have hδ_η : δ ≤ η₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_1 : δ ≤ (b₁ - a₁) / 4 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_2 : δ ≤ (b₂ - a₂) / 4 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδ_3 : δ ≤ (b₃ - a₃) / 4 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hδ_eps : δ ≤ ε / (100 * (M_B + 1) * Lmax ^ 2) := min_le_right _ _
  let φ_out : Vec3 → ℝ := fun u => trap1 a₁ b₁ δ u.1 * trap1 a₂ b₂ δ u.2.1 * trap1 a₃ b₃ δ u.2.2
  let φ_in : Vec3 → ℝ := fun u => trap1 (a₁ + δ) (b₁ - δ) δ u.1 * trap1 (a₂ + δ) (b₂ - δ) δ u.2.1 * trap1 (a₃ + δ) (b₃ - δ) δ u.2.2
  let Bout : Set Vec3 := Set.Icc (a₁ - δ) (b₁ + δ) ×ˢ (Set.Icc (a₂ - δ) (b₂ + δ) ×ˢ Set.Icc (a₃ - δ) (b₃ + δ))
  let Bin : Set Vec3 := Set.Icc (a₁ + δ) (b₁ - δ) ×ˢ (Set.Icc (a₂ + δ) (b₂ - δ) ×ˢ Set.Icc (a₃ + δ) (b₃ - δ))
  have hBout_sub : Bout ⊆ Bbig := fun u hu =>
    ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩,
     ⟨by linarith [hu.2.1.1], by linarith [hu.2.1.2]⟩,
     ⟨by linarith [hu.2.2.1], by linarith [hu.2.2.2]⟩⟩
  have hB_sub_out : B ⊆ Bout := fun u hu =>
    ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩,
     ⟨by linarith [hu.2.1.1], by linarith [hu.2.1.2]⟩,
     ⟨by linarith [hu.2.2.1], by linarith [hu.2.2.2]⟩⟩
  have hBin_sub_B : Bin ⊆ B := fun u hu =>
    ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩,
     ⟨by linarith [hu.2.1.1], by linarith [hu.2.1.2]⟩,
     ⟨by linarith [hu.2.2.1], by linarith [hu.2.2.2]⟩⟩
  have hφout_cont : Continuous φ_out :=
    (((trap1_cont a₁ b₁ δ).comp continuous_fst).mul ((trap1_cont a₂ b₂ δ).comp (continuous_fst.comp continuous_snd))).mul
      ((trap1_cont a₃ b₃ δ).comp (continuous_snd.comp continuous_snd))
  have hφin_cont : Continuous φ_in :=
    (((trap1_cont (a₁ + δ) (b₁ - δ) δ).comp continuous_fst).mul
      ((trap1_cont (a₂ + δ) (b₂ - δ) δ).comp (continuous_fst.comp continuous_snd))).mul
      ((trap1_cont (a₃ + δ) (b₃ - δ) δ).comp (continuous_snd.comp continuous_snd))
  have hφout_bounds : ∀ u, 0 ≤ φ_out u ∧ φ_out u ≤ 1 := fun u => by
    have t1 := trap1_bounds a₁ b₁ δ u.1; have t2 := trap1_bounds a₂ b₂ δ u.2.1; have t3 := trap1_bounds a₃ b₃ δ u.2.2
    refine ⟨mul_nonneg (mul_nonneg t1.1 t2.1) t3.1, ?_⟩
    have m1 := mul_le_mul t1.2 t2.2 t2.1 zero_le_one
    have m2 := mul_le_mul m1 t3.2 t3.1 (by linarith)
    linarith
  have hφin_bounds : ∀ u, 0 ≤ φ_in u ∧ φ_in u ≤ 1 := fun u => by
    have t1 := trap1_bounds (a₁ + δ) (b₁ - δ) δ u.1
    have t2 := trap1_bounds (a₂ + δ) (b₂ - δ) δ u.2.1
    have t3 := trap1_bounds (a₃ + δ) (b₃ - δ) δ u.2.2
    refine ⟨mul_nonneg (mul_nonneg t1.1 t2.1) t3.1, ?_⟩
    have m1 := mul_le_mul t1.2 t2.2 t2.1 zero_le_one
    have m2 := mul_le_mul m1 t3.2 t3.1 (by linarith)
    linarith
  have hφout_zero : ∀ u, u ∉ Bout → φ_out u = 0 := fun u hu => by
    have hnot : u.1 ∉ Set.Icc (a₁ - δ) (b₁ + δ) ∨ u.2.1 ∉ Set.Icc (a₂ - δ) (b₂ + δ) ∨ u.2.2 ∉ Set.Icc (a₃ - δ) (b₃ + δ) := by
      by_contra h; push Not at h; exact hu ⟨h.1, h.2.1, h.2.2⟩
    rcases hnot with h | h | h
    · simp [φ_out, trap1_eq_zero_of_not_mem hδ_pos h]
    · simp [φ_out, trap1_eq_zero_of_not_mem hδ_pos h]
    · simp [φ_out, trap1_eq_zero_of_not_mem hδ_pos h]
  have hφin_zero : ∀ u, u ∉ B → φ_in u = 0 := fun u hu => by
    have hnot : u.1 ∉ Set.Icc a₁ b₁ ∨ u.2.1 ∉ Set.Icc a₂ b₂ ∨ u.2.2 ∉ Set.Icc a₃ b₃ := by
      by_contra h; push Not at h; exact hu ⟨h.1, h.2.1, h.2.2⟩
    rcases hnot with h | h | h
    · have h' : u.1 ∉ Set.Icc (a₁ + δ - δ) (b₁ - δ + δ) := by simpa using h
      simp [φ_in, trap1_eq_zero_of_not_mem hδ_pos h']
    · have h' : u.2.1 ∉ Set.Icc (a₂ + δ - δ) (b₂ - δ + δ) := by simpa using h
      simp [φ_in, trap1_eq_zero_of_not_mem hδ_pos h']
    · have h' : u.2.2 ∉ Set.Icc (a₃ + δ - δ) (b₃ - δ + δ) := by simpa using h
      simp [φ_in, trap1_eq_zero_of_not_mem hδ_pos h']
  have hφout_one : ∀ u ∈ B, φ_out u = 1 := fun u hu => by
    simp [φ_out, trap1_eq_one_of_mem hδ_pos hu.1, trap1_eq_one_of_mem hδ_pos hu.2.1, trap1_eq_one_of_mem hδ_pos hu.2.2]
  have hφin_one : ∀ u ∈ Bin, φ_in u = 1 := fun u hu => by
    simp [φ_in, trap1_eq_one_of_mem hδ_pos hu.1, trap1_eq_one_of_mem hδ_pos hu.2.1, trap1_eq_one_of_mem hδ_pos hu.2.2]
  have hφout_supp : HasCompactSupport φ_out :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      (fun u hu => by by_contra h; exact hu (hφout_zero u h))
  have hφin_supp : HasCompactSupport φ_in :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      (fun u hu => by by_contra h; exact hu (hφin_zero u h))
  -- Collar volume bounds: `volume (Bout \ B) ≤ 14 * δ * Lmax²` and `volume (B \ Bin) ≤ 14 * δ * Lmax²`
  have hL1 : b₁ - a₁ + 2 * δ ≤ Lmax := by
    dsimp [Lmax]; linarith [le_max_left (b₁ - a₁ + 2 * η₀) (max (b₂ - a₂ + 2 * η₀) (b₃ - a₃ + 2 * η₀))]
  have hL2 : b₂ - a₂ + 2 * δ ≤ Lmax := by
    dsimp [Lmax]; linarith [le_max_right (b₁ - a₁ + 2 * η₀) (max (b₂ - a₂ + 2 * η₀) (b₃ - a₃ + 2 * η₀)),
      le_max_left (b₂ - a₂ + 2 * η₀) (b₃ - a₃ + 2 * η₀)]
  have hL3 : b₃ - a₃ + 2 * δ ≤ Lmax := by
    dsimp [Lmax]; linarith [le_max_right (b₁ - a₁ + 2 * η₀) (max (b₂ - a₂ + 2 * η₀) (b₃ - a₃ + 2 * η₀)),
      le_max_right (b₂ - a₂ + 2 * η₀) (b₃ - a₃ + 2 * η₀)]
  have hcollar_out : M_B * (volume (Bout \ B)).toReal < ε / 3 := by
    have hvol_diff : (volume (Bout \ B)).toReal =
        (b₁ - a₁ + 2 * δ) * (b₂ - a₂ + 2 * δ) * (b₃ - a₃ + 2 * δ) - (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) := by
      have hB_fin : volume B ≠ ⊤ := by rw [hbox_vol _ _ _ _ _ _ h1.le h2.le h3.le]; exact ENNReal.ofReal_ne_top
      have hnn1 : 0 ≤ (b₁ + δ - (a₁ - δ)) * (b₂ + δ - (a₂ - δ)) * (b₃ + δ - (a₃ - δ)) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have hnn2 : 0 ≤ (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      rw [measure_sdiff hB_sub_out hB_meas.nullMeasurableSet hB_fin,
        ENNReal.toReal_sub_of_le (measure_mono hB_sub_out) (by rw [hbox_vol _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)]; exact ENNReal.ofReal_ne_top),
        hbox_vol _ _ _ _ _ _ (by linarith) (by linarith) (by linarith),
        hbox_vol _ _ _ _ _ _ h1.le h2.le h3.le,
        ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2]
      ring
    rw [hvol_diff]
    have hdiff_le : (b₁ - a₁ + 2 * δ) * (b₂ - a₂ + 2 * δ) * (b₃ - a₃ + 2 * δ) - (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) ≤
        26 * δ * Lmax ^ 2 := by
      have ha : 0 ≤ b₁ - a₁ := by linarith
      have hb : 0 ≤ b₂ - a₂ := by linarith
      have hc : 0 ≤ b₃ - a₃ := by linarith
      have h2δ : 2 * δ ≤ Lmax := by linarith
      have h1a : b₁ - a₁ ≤ Lmax := by linarith
      have h2b : b₂ - a₂ ≤ Lmax := by linarith
      have h3c : b₃ - a₃ ≤ Lmax := by linarith
      have hexp : (b₁ - a₁ + 2 * δ) * (b₂ - a₂ + 2 * δ) * (b₃ - a₃ + 2 * δ) - (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) =
          2 * δ * ((b₁ - a₁) * (b₂ - a₂) + (b₁ - a₁) * (b₃ - a₃) + (b₂ - a₂) * (b₃ - a₃) +
            2 * δ * (b₁ - a₁ + b₂ - a₂ + b₃ - a₃) + 4 * δ ^ 2) := by ring
      rw [hexp]
      have hm1 : (b₁ - a₁) * (b₂ - a₂) ≤ Lmax ^ 2 := by rw [sq]; exact mul_le_mul h1a h2b hb hLmax_pos.le
      have hm2 : (b₁ - a₁) * (b₃ - a₃) ≤ Lmax ^ 2 := by rw [sq]; exact mul_le_mul h1a h3c hc hLmax_pos.le
      have hm3 : (b₂ - a₂) * (b₃ - a₃) ≤ Lmax ^ 2 := by rw [sq]; exact mul_le_mul h2b h3c hc hLmax_pos.le
      have hm4 : 2 * δ * (b₁ - a₁ + b₂ - a₂ + b₃ - a₃) ≤ 3 * Lmax ^ 2 := by
        have hs : b₁ - a₁ + b₂ - a₂ + b₃ - a₃ ≤ 3 * Lmax := by linarith
        calc 2 * δ * (b₁ - a₁ + b₂ - a₂ + b₃ - a₃) ≤ Lmax * (3 * Lmax) :=
              mul_le_mul h2δ hs (by linarith) hLmax_pos.le
          _ = 3 * Lmax ^ 2 := by ring
      have hm5 : 4 * δ ^ 2 ≤ Lmax ^ 2 := by
        calc 4 * δ ^ 2 = (2 * δ) ^ 2 := by ring
          _ ≤ Lmax ^ 2 := pow_le_pow_left₀ (by linarith) h2δ 2
      have hsum_le : (b₁ - a₁) * (b₂ - a₂) + (b₁ - a₁) * (b₃ - a₃) + (b₂ - a₂) * (b₃ - a₃) +
          2 * δ * (b₁ - a₁ + b₂ - a₂ + b₃ - a₃) + 4 * δ ^ 2 ≤ 7 * Lmax ^ 2 := by linarith
      calc 2 * δ * _ ≤ 2 * δ * (7 * Lmax ^ 2) := mul_le_mul_of_nonneg_left hsum_le (by linarith)
        _ ≤ 26 * δ * Lmax ^ 2 := by
          have : 0 ≤ δ * Lmax ^ 2 := by positivity
          linarith
    have hstep : M_B * (26 * δ * Lmax ^ 2) < ε / 3 := by
      have hpos : 0 < 100 * (M_B + 1) * Lmax ^ 2 := by positivity
      have h1 : 100 * (M_B + 1) * Lmax ^ 2 * δ ≤ ε := (le_div_iff₀' hpos).mp hδ_eps
      have h2 : M_B * (26 * δ * Lmax ^ 2) ≤ 26 * (M_B + 1) * Lmax ^ 2 * δ := by
        have : 0 ≤ δ * Lmax ^ 2 := by positivity
        nlinarith
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdiff_le hMB) hstep
  have hcollar_in : M_B * (volume (B \ Bin)).toReal < ε / 3 := by
    have hBin_meas : MeasurableSet Bin := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
    have hBin_fin : volume Bin ≠ ⊤ := by rw [hbox_vol _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)]; exact ENNReal.ofReal_ne_top
    have hvol_diff : (volume (B \ Bin)).toReal =
        (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) - (b₁ - a₁ - 2 * δ) * (b₂ - a₂ - 2 * δ) * (b₃ - a₃ - 2 * δ) := by
      have hnn1 : 0 ≤ (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have hnn2 : 0 ≤ (b₁ - δ - (a₁ + δ)) * (b₂ - δ - (a₂ + δ)) * (b₃ - δ - (a₃ + δ)) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      rw [measure_sdiff hBin_sub_B hBin_meas.nullMeasurableSet hBin_fin,
        ENNReal.toReal_sub_of_le (measure_mono hBin_sub_B) (by rw [hbox_vol _ _ _ _ _ _ h1.le h2.le h3.le]; exact ENNReal.ofReal_ne_top),
        hbox_vol _ _ _ _ _ _ h1.le h2.le h3.le,
        hbox_vol _ _ _ _ _ _ (by linarith) (by linarith) (by linarith),
        ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2]
      ring
    rw [hvol_diff]
    have hdiff_le : (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) - (b₁ - a₁ - 2 * δ) * (b₂ - a₂ - 2 * δ) * (b₃ - a₃ - 2 * δ) ≤
        26 * δ * Lmax ^ 2 := by
      set x := b₁ - a₁ - 2 * δ; set y := b₂ - a₂ - 2 * δ; set z := b₃ - a₃ - 2 * δ
      have hx0 : 0 ≤ x := by dsimp [x]; linarith
      have hy0 : 0 ≤ y := by dsimp [y]; linarith
      have hz0 : 0 ≤ z := by dsimp [z]; linarith
      have h2δ : 2 * δ ≤ Lmax := by linarith
      have hxL : x ≤ Lmax := by dsimp [x]; linarith
      have hyL : y ≤ Lmax := by dsimp [y]; linarith
      have hzL : z ≤ Lmax := by dsimp [z]; linarith
      have hexp : (x + 2 * δ) * (y + 2 * δ) * (z + 2 * δ) - x * y * z =
          2 * δ * (x * y + x * z + y * z + 2 * δ * (x + y + z) + 4 * δ ^ 2) := by ring
      have heq : (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) - (b₁ - a₁ - 2 * δ) * (b₂ - a₂ - 2 * δ) * (b₃ - a₃ - 2 * δ) =
          (x + 2 * δ) * (y + 2 * δ) * (z + 2 * δ) - x * y * z := by dsimp [x, y, z]; ring
      rw [heq, hexp]
      have hm1 : x * y ≤ Lmax ^ 2 := by rw [sq]; exact mul_le_mul hxL hyL hy0 hLmax_pos.le
      have hm2 : x * z ≤ Lmax ^ 2 := by rw [sq]; exact mul_le_mul hxL hzL hz0 hLmax_pos.le
      have hm3 : y * z ≤ Lmax ^ 2 := by rw [sq]; exact mul_le_mul hyL hzL hz0 hLmax_pos.le
      have hm4 : 2 * δ * (x + y + z) ≤ 3 * Lmax ^ 2 := by
        calc 2 * δ * (x + y + z) ≤ Lmax * (3 * Lmax) := mul_le_mul h2δ (by linarith) (by linarith) hLmax_pos.le
          _ = 3 * Lmax ^ 2 := by ring
      have hm5 : 4 * δ ^ 2 ≤ Lmax ^ 2 := by
        calc 4 * δ ^ 2 = (2 * δ) ^ 2 := by ring
          _ ≤ Lmax ^ 2 := pow_le_pow_left₀ (by linarith) h2δ 2
      have hsum_le : x * y + x * z + y * z + 2 * δ * (x + y + z) + 4 * δ ^ 2 ≤ 7 * Lmax ^ 2 := by linarith
      calc 2 * δ * _ ≤ 2 * δ * (7 * Lmax ^ 2) := mul_le_mul_of_nonneg_left hsum_le (by linarith)
        _ ≤ 26 * δ * Lmax ^ 2 := by
          have : 0 ≤ δ * Lmax ^ 2 := by positivity
          linarith
    have hstep : M_B * (26 * δ * Lmax ^ 2) < ε / 3 := by
      have hpos : 0 < 100 * (M_B + 1) * Lmax ^ 2 := by positivity
      have h1 : 100 * (M_B + 1) * Lmax ^ 2 * δ ≤ ε := (le_div_iff₀' hpos).mp hδ_eps
      have h2 : M_B * (26 * δ * Lmax ^ 2) ≤ 26 * (M_B + 1) * Lmax ^ 2 * δ := by
        have : 0 ≤ δ * Lmax ^ 2 := by positivity
        nlinarith
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdiff_le hMB) hstep
  -- Compare `∫ φ_out * G` and `∫ φ_in * G` to `∫_B G`, and apply `hG_weak`
  have hG_out_le : (∫ u, φ_out u * G u ∂volume) ≤ (∫ u in B, G u ∂volume) + M_B * (volume (Bout \ B)).toReal := by
    have hBout_meas : MeasurableSet Bout := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
    have hset : (∫ u in Bout, φ_out u * G u ∂volume) = ∫ u, φ_out u * G u ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by simp [hφout_zero u hu])
    rw [← hset]
    have hG_Bout : IntegrableOn G Bout volume := hG_int_big.mono_set hBout_sub
    have hφG_Bout : IntegrableOn (fun u => φ_out u * G u) Bout volume :=
      hG_Bout.mono' (hφout_cont.aestronglyMeasurable.restrict.mul hG_Bout.1) (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (mul_nonneg (hφout_bounds u).1 (hG_nn u))]
        exact mul_le_of_le_one_left (hG_nn u) (hφout_bounds u).2)
    have hunion : Bout = B ∪ (Bout \ B) := (Set.union_sdiff_cancel hB_sub_out).symm
    have hle1 : (∫ u in Bout, φ_out u * G u ∂volume) ≤ ∫ u in Bout, G u ∂volume :=
      setIntegral_mono_on hφG_Bout hG_Bout hBout_meas fun u _ => mul_le_of_le_one_left (hG_nn u) (hφout_bounds u).2
    have hsplit : (∫ u in Bout, G u ∂volume) = (∫ u in B, G u ∂volume) + ∫ u in Bout \ B, G u ∂volume := by
      conv_lhs => rw [hunion]
      exact setIntegral_union disjoint_sdiff_self_right (hBout_meas.diff hB_meas)
        (hG_Bout.mono_set hB_sub_out) (hG_Bout.mono_set Set.sdiff_subset)
    have hdiff_le : (∫ u in Bout \ B, G u ∂volume) ≤ M_B * (volume (Bout \ B)).toReal := by
      have hfin_d : volume (Bout \ B) ≠ ⊤ :=
        ne_top_of_le_ne_top hBbig_fin (measure_mono (Set.sdiff_subset.trans hBout_sub))
      have hae_d : ∀ᵐ u ∂(volume.restrict (Bout \ B)), G u ≤ M_B :=
        ae_mono (Measure.restrict_mono (Set.sdiff_subset.trans hBout_sub) le_rfl) hG_bd
      have h1 := integral_mono_ae (hG_Bout.mono_set Set.sdiff_subset) (integrableOn_const (C := M_B) (hs := hfin_d)) hae_d
      rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm] at h1; exact h1
    linarith
  have hG_in_ge : (∫ u in B, G u ∂volume) - M_B * (volume (B \ Bin)).toReal ≤ ∫ u, φ_in u * G u ∂volume := by
    have hBin_meas : MeasurableSet Bin := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
    have hset : (∫ u in B, φ_in u * G u ∂volume) = ∫ u, φ_in u * G u ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by simp [hφin_zero u hu])
    rw [← hset]
    have hG_B : IntegrableOn G B volume := hG_int_big.mono_set (hB_sub_out.trans hBout_sub)
    have hφG_B : IntegrableOn (fun u => φ_in u * G u) B volume :=
      hG_B.mono' (hφin_cont.aestronglyMeasurable.restrict.mul hG_B.1) (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (mul_nonneg (hφin_bounds u).1 (hG_nn u))]
        exact mul_le_of_le_one_left (hG_nn u) (hφin_bounds u).2)
    have hge1 : (∫ u in Bin, G u ∂volume) ≤ ∫ u in B, φ_in u * G u ∂volume := by
      calc (∫ u in Bin, G u ∂volume) = ∫ u in Bin, φ_in u * G u ∂volume :=
            setIntegral_congr_fun hBin_meas fun u hu => by rw [hφin_one u hu, one_mul]
        _ ≤ ∫ u in B, φ_in u * G u ∂volume :=
            setIntegral_mono_set hφG_B (Eventually.of_forall fun u => mul_nonneg (hφin_bounds u).1 (hG_nn u)) hBin_sub_B.eventuallyLE
    have hunion : B = Bin ∪ (B \ Bin) := (Set.union_sdiff_cancel hBin_sub_B).symm
    have hsplit : (∫ u in B, G u ∂volume) = (∫ u in Bin, G u ∂volume) + ∫ u in B \ Bin, G u ∂volume := by
      conv_lhs => rw [hunion]
      exact setIntegral_union disjoint_sdiff_self_right (hB_meas.diff hBin_meas)
        (hG_B.mono_set hBin_sub_B) (hG_B.mono_set Set.sdiff_subset)
    have hdiff_le : (∫ u in B \ Bin, G u ∂volume) ≤ M_B * (volume (B \ Bin)).toReal := by
      have hfin_d : volume (B \ Bin) ≠ ⊤ :=
        ne_top_of_le_ne_top hBbig_fin (measure_mono (Set.sdiff_subset.trans (hB_sub_out.trans hBout_sub)))
      have hae_d : ∀ᵐ u ∂(volume.restrict (B \ Bin)), G u ≤ M_B :=
        ae_mono (Measure.restrict_mono (Set.sdiff_subset.trans (hB_sub_out.trans hBout_sub)) le_rfl) hG_bd
      have h1 := integral_mono_ae (hG_B.mono_set Set.sdiff_subset) (integrableOn_const (C := M_B) (hs := hfin_d)) hae_d
      rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm] at h1; exact h1
    linarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hG_weak φ_out hφout_cont hφout_supp fun u => (hφout_bounds u).1) (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hG_weak φ_in hφin_cont hφin_supp fun u => (hφin_bounds u).1) (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have hn2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, abs_lt] at hn1 hn2
  have hGn_upper : (∫ u in B, G_n n u ∂volume) ≤ ∫ u, φ_out u * G_n n u ∂volume := by
    have hset : (∫ u in Bout, φ_out u * G_n n u ∂volume) = ∫ u, φ_out u * G_n n u ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by simp [hφout_zero u hu])
    rw [← hset]
    have hGn_Bout : IntegrableOn (G_n n) Bout volume := (hGn_int_big n).mono_set hBout_sub
    have hφGn_Bout : IntegrableOn (fun u => φ_out u * G_n n u) Bout volume :=
      hGn_Bout.mono' (hφout_cont.aestronglyMeasurable.restrict.mul hGn_Bout.1) (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (mul_nonneg (hφout_bounds u).1 (hGn_nn n u))]
        exact mul_le_of_le_one_left (hGn_nn n u) (hφout_bounds u).2)
    calc (∫ u in B, G_n n u ∂volume) = ∫ u in B, φ_out u * G_n n u ∂volume :=
          setIntegral_congr_fun hB_meas fun u hu => by rw [hφout_one u hu, one_mul]
      _ ≤ ∫ u in Bout, φ_out u * G_n n u ∂volume :=
          setIntegral_mono_set hφGn_Bout (Eventually.of_forall fun u => mul_nonneg (hφout_bounds u).1 (hGn_nn n u)) hB_sub_out.eventuallyLE
  have hGn_lower : (∫ u, φ_in u * G_n n u ∂volume) ≤ ∫ u in B, G_n n u ∂volume := by
    have hset : (∫ u in B, φ_in u * G_n n u ∂volume) = ∫ u, φ_in u * G_n n u ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by simp [hφin_zero u hu])
    rw [← hset]
    have hGn_B : IntegrableOn (G_n n) B volume := (hGn_int_big n).mono_set (hB_sub_out.trans hBout_sub)
    have hφGn_B : IntegrableOn (fun u => φ_in u * G_n n u) B volume :=
      hGn_B.mono' (hφin_cont.aestronglyMeasurable.restrict.mul hGn_B.1) (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (mul_nonneg (hφin_bounds u).1 (hGn_nn n u))]
        exact mul_le_of_le_one_left (hGn_nn n u) (hφin_bounds u).2)
    exact setIntegral_mono_on hφGn_B hGn_B hB_meas fun u _ => mul_le_of_le_one_left (hGn_nn n u) (hφin_bounds u).2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Lebesgue differentiation on open-octant `innerBox` and `outerBox` for any locally integrable `G : Vec3 → ℝ`:**
derived unconditionally from Mathlib's `IsUnifLocDoublingMeasure.ae_tendsto_average` (`K = 1`)
since `innerBox u δ` and `outerBox u δ` are exact `closedBall`s in the sup-norm metric on `Vec3 = ℝ × ℝ × ℝ`. -/
theorem sec4_ae_octant_lebesgue_diff (G : Vec3 → ℝ) (hG_loc : LocallyIntegrable G volume) :
    ∀ᵐ u : Vec3 ∂volume,
      u.1 ≠ 0 ∧ u.2.1 ≠ 0 ∧ u.2.2 ≠ 0 ∧
      Tendsto (fun δ => δ⁻¹ ^ 3 * ∫ v in innerBox u δ, G v) (nhdsWithin 0 (Ioi 0)) (nhds (G u)) ∧
      Tendsto (fun δ => δ⁻¹ ^ 3 * ∫ v in outerBox u δ, G v) (nhdsWithin 0 (Ioi 0)) (nhds (G u)) := by
  have hae_open : ∀ᵐ u : Vec3 ∂volume, u.1 ≠ 0 ∧ u.2.1 ≠ 0 ∧ u.2.2 ≠ 0 := by
    rw [ae_iff]
    have hset : { u : Vec3 | ¬ (u.1 ≠ 0 ∧ u.2.1 ≠ 0 ∧ u.2.2 ≠ 0) } =
        { u : Vec3 | u.1 = 0 ∨ u.2.1 = 0 ∨ u.2.2 = 0 } := by ext u; simp only [Set.mem_ofPred_eq]; tauto
    rw [hset]; exact sec4_octant_boundary_measure_zero
  have hae_leb := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure Vec3)) hG_loc 1
  filter_upwards [hae_open, hae_leb] with u ⟨hu1, hu2, hu3⟩ hleb
  refine ⟨hu1, hu2, hu3, ?_, ?_⟩
  · let c_in : ℝ → Vec3 := fun δ =>
      (if 0 < u.1 then u.1 - δ / 2 else u.1 + δ / 2,
       if 0 < u.2.1 then u.2.1 - δ / 2 else u.2.1 + δ / 2,
       if 0 < u.2.2 then u.2.2 - δ / 2 else u.2.2 + δ / 2)
    have hhalf_tendsto : Tendsto (fun δ : ℝ => δ / 2) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h : Tendsto (fun δ : ℝ => δ / 2) (nhds 0) (nhds (0 / 2)) :=
          (continuous_id.div_const 2).continuousAt
        rw [zero_div] at h; exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ hδ; exact half_pos hδ
    have hu_mem : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), u ∈ Metric.closedBall (c_in δ) (1 * (δ / 2)) := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [one_mul, Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff]
      refine ⟨?_, ?_, ?_⟩ <;> (dsimp [c_in]; split_ifs <;> rw [Real.dist_eq] <;> simp [abs_of_pos (half_pos hδ)])
    have hball_eq : ∀ δ : ℝ, 0 < δ → Metric.closedBall (c_in δ) (δ / 2) = innerBox u δ := fun δ hδ => by
      ext v
      simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, innerBox, innerIcc,
        Set.mem_prod, c_in]
      have h1d : ∀ (a t : ℝ), |t - (if 0 < a then a - δ / 2 else a + δ / 2)| ≤ δ / 2 ↔
          t ∈ (if 0 < a then Set.Icc (a - δ) a else Set.Icc a (a + δ)) := fun a t => by
        split_ifs <;> simp only [Set.mem_Icc, abs_le] <;> constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨(h1d u.1 v.1).mp h1, (h1d u.2.1 v.2.1).mp h2, (h1d u.2.2 v.2.2).mp h3⟩,
        fun ⟨h1, h2, h3⟩ => ⟨(h1d u.1 v.1).mpr h1, (h1d u.2.1 v.2.1).mpr h2, (h1d u.2.2 v.2.2).mpr h3⟩⟩
    have havg := hleb c_in (fun δ => δ / 2) hhalf_tendsto hu_mem
    refine havg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [hball_eq δ hδ, setAverage_eq, smul_eq_mul, Measure.real]
    have hvol : volume (innerBox u δ) = ENNReal.ofReal (δ ^ 3) := by
      unfold innerBox innerIcc
      rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
      have hv1 : ∀ a : ℝ, volume (if 0 < a then Set.Icc (a - δ) a else Set.Icc a (a + δ)) = ENNReal.ofReal δ := fun a => by
        split_ifs <;> simp [Real.volume_Icc]
      rw [hv1, hv1, hv1, ← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_mul hδ.le]; congr 1; ring
    rw [hvol, ENNReal.toReal_ofReal (pow_nonneg hδ.le 3), inv_pow]
  · let c_out : ℝ → Vec3 := fun δ =>
      (if 0 < u.1 then u.1 + δ / 2 else u.1 - δ / 2,
       if 0 < u.2.1 then u.2.1 + δ / 2 else u.2.1 - δ / 2,
       if 0 < u.2.2 then u.2.2 + δ / 2 else u.2.2 - δ / 2)
    have hhalf_tendsto : Tendsto (fun δ : ℝ => δ / 2) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h : Tendsto (fun δ : ℝ => δ / 2) (nhds 0) (nhds (0 / 2)) :=
          (continuous_id.div_const 2).continuousAt
        rw [zero_div] at h; exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ hδ; exact half_pos hδ
    have hu_mem : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), u ∈ Metric.closedBall (c_out δ) (1 * (δ / 2)) := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [one_mul, Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff]
      refine ⟨?_, ?_, ?_⟩ <;> (dsimp [c_out]; split_ifs <;> rw [Real.dist_eq] <;> simp [abs_of_pos (half_pos hδ)])
    have hball_eq : ∀ δ : ℝ, 0 < δ → Metric.closedBall (c_out δ) (δ / 2) = outerBox u δ := fun δ hδ => by
      ext v
      simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, outerBox, outerIcc,
        Set.mem_prod, c_out]
      have h1d : ∀ (a t : ℝ), |t - (if 0 < a then a + δ / 2 else a - δ / 2)| ≤ δ / 2 ↔
          t ∈ (if 0 < a then Set.Icc a (a + δ) else Set.Icc (a - δ) a) := fun a t => by
        split_ifs <;> simp only [Set.mem_Icc, abs_le] <;> constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨(h1d u.1 v.1).mp h1, (h1d u.2.1 v.2.1).mp h2, (h1d u.2.2 v.2.2).mp h3⟩,
        fun ⟨h1, h2, h3⟩ => ⟨(h1d u.1 v.1).mpr h1, (h1d u.2.1 v.2.1).mpr h2, (h1d u.2.2 v.2.2).mpr h3⟩⟩
    have havg := hleb c_out (fun δ => δ / 2) hhalf_tendsto hu_mem
    refine havg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [hball_eq δ hδ, setAverage_eq, smul_eq_mul, Measure.real]
    have hvol : volume (outerBox u δ) = ENNReal.ofReal (δ ^ 3) := by
      unfold outerBox outerIcc
      rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
      have hv1 : ∀ a : ℝ, volume (if 0 < a then Set.Icc a (a + δ) else Set.Icc (a - δ) a) = ENNReal.ofReal δ := fun a => by
        split_ifs <;> simp [Real.volume_Icc]
      rw [hv1, hv1, hv1, ← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_mul hδ.le]; congr 1; ring
    rw [hvol, ENNReal.toReal_ofReal (pow_nonneg hδ.le 3), inv_pow]

/-- **Full Section 4 Derivation (with proved `L¹`/`L²` and box-average convergence and a proved power majorant):**
From `LatCoordNonincreasing (g n)` (derived via `sec4_latCoordNonincreasing_of_reflection_boxes`),
uniform `p < 3/2` power majorant on `centeredMeshInterp1 1 (M n) (g n)`, and weak `C_c` convergence
`centeredMeshInterp1 1 (M n) (g n) → G`, derives:
1. `∀ᵐ u, |G u| ≤ C_p * (norm3 u) ^ (-p)`,
2. `IntegrableOn (centeredMeshInterp1 1 (M n) (g n)) (cube3 R)` and `IntegrableOn G (cube3 R)` & `G²` for all `R > 0`,
3. Strong `L¹(cube3 R)`, `L²(cube3 R)`, and `G²`-`L¹(cube3 R)` convergence of `centeredMeshInterp1 1 (M n) (g n) → G` for every `R > 0`. -/
theorem sec4_G_majorant_and_centered_L1_sqL1
    (M : ℕ → ℕ) (hM_pos : ∀ n, 0 < M n)
    (g : ℕ → (ℤ × ℤ × ℤ) → ℝ) (hg_nn : ∀ n k, 0 ≤ g n k)
    (hg_mono : ∀ n, LatCoordNonincreasing (g n))
    (G : Vec3 → ℝ) (hG_meas : AEStronglyMeasurable G volume) (hG_nn : ∀ u, 0 ≤ G u)
    (hG_loc : LocallyIntegrable G volume)
    {C_p p : ℝ} (hCp : 0 ≤ C_p) (hp0 : 0 ≤ p) (hp : p < 3 / 2)
    (hcent_maj : ∀ n, ∀ᵐ u : Vec3 ∂volume, |centeredMeshInterp1 1 (M n) (g n) u| ≤ C_p * (norm3 u) ^ (-p))
    (hG_weak : ∀ φ : Vec3 → ℝ, Continuous φ → HasCompactSupport φ → (∀ u, 0 ≤ φ u) →
      Tendsto (fun n => ∫ u, φ u * centeredMeshInterp1 1 (M n) (g n) u ∂volume) atTop
        (nhds (∫ u, φ u * G u ∂volume))) :
    (∀ᵐ u : Vec3 ∂volume, |G u| ≤ C_p * (norm3 u) ^ (-p)) ∧
    (∀ R : ℝ, 0 < R →
      IntegrableOn G (cube3 R) volume ∧
      IntegrableOn (fun z => (G z) ^ 2) (cube3 R) volume ∧
      (∀ n, IntegrableOn (centeredMeshInterp1 1 (M n) (g n)) (cube3 R) volume) ∧
      (∀ n, IntegrableOn (fun z => (centeredMeshInterp1 1 (M n) (g n) z) ^ 2) (cube3 R) volume) ∧
      Tendsto (fun n => ∫ z in cube3 R, |centeredMeshInterp1 1 (M n) (g n) z - G z|) atTop (nhds 0) ∧
      Tendsto (fun n => ∫ z in cube3 R, |(centeredMeshInterp1 1 (M n) (g n) z) ^ 2 - (G z) ^ 2|) atTop (nhds 0)) := by
  have hsym_meas : Measurable symMeshIdx := by
    unfold symMeshIdx
    exact Measurable.ite (measurableSet_Ici : MeasurableSet {t : ℝ | 0 ≤ t})
      (Int.floor_mono.measurable.comp (measurable_id.add measurable_const))
      ((Int.floor_mono.measurable.comp (measurable_id.neg.add measurable_const)).neg)
  have hcent_meas : ∀ n, Measurable (centeredMeshInterp1 1 (M n) (g n)) := fun n => by
    unfold centeredMeshInterp1
    have h1 : Measurable (fun z : Vec3 => (symMeshIdx (z.1 / (1 / (M n : ℝ))),
        symMeshIdx (z.2.1 / (1 / (M n : ℝ))), symMeshIdx (z.2.2 / (1 / (M n : ℝ))))) :=
      (hsym_meas.comp (measurable_fst.div_const _)).prodMk
        ((hsym_meas.comp ((measurable_fst.comp measurable_snd).div_const _)).prodMk
          (hsym_meas.comp ((measurable_snd.comp measurable_snd).div_const _)))
    exact (measurable_of_countable (f := g n)).comp h1
  have hG_maj : ∀ᵐ u : Vec3 ∂volume, |G u| ≤ C_p * (norm3 u) ^ (-p) :=
    sec4_derive_G_power_majorant_of_weak (fun n => centeredMeshInterp1 1 (M n) (g n)) G
      hCp hp0 hp hG_meas hG_nn hG_loc (fun n => (hcent_meas n).aestronglyMeasurable) hcent_maj hG_weak
  have hG_L1_L2 : ∀ R : ℝ, 0 < R → IntegrableOn G (cube3 R) volume ∧ IntegrableOn (fun z => (G z) ^ 2) (cube3 R) volume := by
    intro R hR
    have hr2 := sec4_integrableOn_norm3_rpow_cube3 hp0 hp hR
    have h2 : IntegrableOn (fun z => (G z) ^ 2) (cube3 R) volume := by
      refine (hr2.const_mul (C_p ^ 2)).mono' (hG_meas.pow 2).restrict ?_
      filter_upwards [ae_restrict_of_ae hG_maj] with u hu
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (G u)]
      have hnorm_nn : 0 ≤ norm3 u := Real.sqrt_nonneg _
      have hsq : ((norm3 u) ^ (-p)) ^ 2 = (norm3 u) ^ (-2 * p) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnorm_nn]; congr 1; push_cast; ring
      calc |G u| ^ 2 ≤ (C_p * (norm3 u) ^ (-p)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
        _ = C_p ^ 2 * (norm3 u) ^ (-2 * p) := by rw [mul_pow, hsq]
    have h1 : IntegrableOn G (cube3 R) volume := by
      refine ((integrableOn_const (C := (1 : ℝ)) (hs := cube3_volume_ne_top_b hR.le)).add h2).mono' hG_meas.restrict
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (|G u| - 1), sq_abs (G u)])
    exact ⟨h1, h2⟩
  have hcent_L1_L2 : ∀ R : ℝ, 0 < R → ∀ n,
      IntegrableOn (centeredMeshInterp1 1 (M n) (g n)) (cube3 R) volume ∧
      IntegrableOn (fun z => (centeredMeshInterp1 1 (M n) (g n) z) ^ 2) (cube3 R) volume := by
    intro R hR n
    have hr2 := sec4_integrableOn_norm3_rpow_cube3 hp0 hp hR
    have h2 : IntegrableOn (fun z => (centeredMeshInterp1 1 (M n) (g n) z) ^ 2) (cube3 R) volume := by
      refine (hr2.const_mul (C_p ^ 2)).mono' ((hcent_meas n).aestronglyMeasurable.pow 2).restrict ?_
      filter_upwards [ae_restrict_of_ae (hcent_maj n)] with u hu
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have hnorm_nn : 0 ≤ norm3 u := Real.sqrt_nonneg _
      have hsq : ((norm3 u) ^ (-p)) ^ 2 = (norm3 u) ^ (-2 * p) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnorm_nn]; congr 1; push_cast; ring
      calc |centeredMeshInterp1 1 (M n) (g n) u| ^ 2 ≤ (C_p * (norm3 u) ^ (-p)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hu 2
        _ = C_p ^ 2 * (norm3 u) ^ (-2 * p) := by rw [mul_pow, hsq]
    have h1 : IntegrableOn (centeredMeshInterp1 1 (M n) (g n)) (cube3 R) volume := by
      refine ((integrableOn_const (C := (1 : ℝ)) (hs := cube3_volume_ne_top_b hR.le)).add h2).mono'
        (hcent_meas n).aestronglyMeasurable.restrict (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (|centeredMeshInterp1 1 (M n) (g n) u| - 1), sq_abs (centeredMeshInterp1 1 (M n) (g n) u)])
    exact ⟨h1, h2⟩
  -- Pointwise a.e. convergence from `sec4_octant_squeeze_tendsto` + `sec4_box_avg_tendsto_of_weak_and_bound` + `sec4_ae_octant_lebesgue_diff`
  have hae_pt : ∀ᵐ u : Vec3 ∂volume,
      Tendsto (fun n => centeredMeshInterp1 1 (M n) (g n) u) atTop (nhds (G u)) := by
    filter_upwards [sec4_ae_octant_lebesgue_diff G hG_loc] with u ⟨hu1, hu2, hu3, hleb_in, hleb_out⟩
    have hbox_conv : ∀ {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h1 : a₁ < b₁) (h2 : a₂ < b₂) (h3 : a₃ < b₃)
        {r₀ : ℝ} (hr₀ : 0 < r₀)
        (haway : ∀ v ∈ Set.Icc (a₁ - r₀ / 2) (b₁ + r₀ / 2) ×ˢ (Set.Icc (a₂ - r₀ / 2) (b₂ + r₀ / 2) ×ˢ Set.Icc (a₃ - r₀ / 2) (b₃ + r₀ / 2)),
          r₀ / 2 ≤ norm3 v),
        Tendsto (fun n => ∫ v in Set.Icc a₁ b₁ ×ˢ (Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃),
          centeredMeshInterp1 1 (M n) (g n) v ∂volume)
          atTop (nhds (∫ v in Set.Icc a₁ b₁ ×ˢ (Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃), G v ∂volume)) := by
      intro a₁ b₁ a₂ b₂ a₃ b₃ h1 h2 h3 r₀ hr₀ haway
      let Bbig := Set.Icc (a₁ - r₀ / 2) (b₁ + r₀ / 2) ×ˢ (Set.Icc (a₂ - r₀ / 2) (b₂ + r₀ / 2) ×ˢ Set.Icc (a₃ - r₀ / 2) (b₃ + r₀ / 2))
      have hBbig_m : MeasurableSet Bbig := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
      have hbd_fn : ∀ (F : Vec3 → ℝ), (∀ v, 0 ≤ F v) → (∀ᵐ v ∂volume, |F v| ≤ C_p * (norm3 v) ^ (-p)) →
          ∀ᵐ v ∂(volume.restrict Bbig), F v ≤ C_p * (r₀ / 2) ^ (-p) := by
        intro F hF_nn hF_maj
        filter_upwards [ae_restrict_of_ae hF_maj, ae_restrict_mem hBbig_m] with v hv hmem
        rw [abs_of_nonneg (hF_nn v)] at hv
        have hrpow : (norm3 v) ^ (-p) ≤ (r₀ / 2) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hr₀) (haway v hmem) (by linarith)
        exact le_trans hv (mul_le_mul_of_nonneg_left hrpow hCp)
      exact sec4_box_avg_tendsto_of_weak_and_bound (fun n => centeredMeshInterp1 1 (M n) (g n)) G
        (fun n _ => hg_nn n _) hG_nn (fun n => (hcent_meas n).aestronglyMeasurable) hG_meas hG_weak
        h1 h2 h3 (half_pos hr₀) (mul_nonneg hCp (Real.rpow_nonneg (half_pos hr₀).le _))
        (fun n => hbd_fn _ (fun _ => hg_nn n _) (hcent_maj n)) (hbd_fn _ hG_nn hG_maj)
    refine sec4_octant_squeeze_tendsto (fun n => centeredMeshInterp1 1 (M n) (g n)) G
      (fun n => sec4_centeredMeshInterp1_coordNonincreasing zero_lt_one (hM_pos n) (g n) (hg_mono n))
      hu1 hu2 hu3 ?_ ?_ ?_ ?_ hleb_in hleb_out
    · intro n δ hδ _ _ _
      let R := max (max |u.1| |u.2.1|) |u.2.2| + δ + 1
      refine (hcent_L1_L2 R (by dsimp [R]; positivity) n).1.mono_set fun v hv => ?_
      have ha1 : |u.1| ≤ R - δ - 1 := by dsimp [R]; linarith [le_max_left (max |u.1| |u.2.1|) |u.2.2|, le_max_left |u.1| |u.2.1|]
      have ha2 : |u.2.1| ≤ R - δ - 1 := by dsimp [R]; linarith [le_max_left (max |u.1| |u.2.1|) |u.2.2|, le_max_right |u.1| |u.2.1|]
      have ha3 : |u.2.2| ≤ R - δ - 1 := by dsimp [R]; linarith [le_max_right (max |u.1| |u.2.1|) |u.2.2|]
      have h1d' : ∀ a t : ℝ, |a| ≤ R - δ - 1 → t ∈ innerIcc a δ → t ∈ Set.Icc (-R) R := fun a t ha ht => by
        have hab := abs_le.mp ha
        unfold innerIcc at ht; split_ifs at ht <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨h1d' u.1 v.1 ha1 hv.1, h1d' u.2.1 v.2.1 ha2 hv.2.1, h1d' u.2.2 v.2.2 ha3 hv.2.2⟩
    · intro n δ hδ _ _ _
      let R := max (max |u.1| |u.2.1|) |u.2.2| + δ + 1
      refine (hcent_L1_L2 R (by dsimp [R]; positivity) n).1.mono_set fun v hv => ?_
      have ha1 : |u.1| ≤ R - δ - 1 := by dsimp [R]; linarith [le_max_left (max |u.1| |u.2.1|) |u.2.2|, le_max_left |u.1| |u.2.1|]
      have ha2 : |u.2.1| ≤ R - δ - 1 := by dsimp [R]; linarith [le_max_left (max |u.1| |u.2.1|) |u.2.2|, le_max_right |u.1| |u.2.1|]
      have ha3 : |u.2.2| ≤ R - δ - 1 := by dsimp [R]; linarith [le_max_right (max |u.1| |u.2.1|) |u.2.2|]
      have h1d' : ∀ a t : ℝ, |a| ≤ R - δ - 1 → t ∈ outerIcc a δ → t ∈ Set.Icc (-R) R := fun a t ha ht => by
        have hab := abs_le.mp ha
        unfold outerIcc at ht; split_ifs at ht <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨h1d' u.1 v.1 ha1 hv.1, h1d' u.2.1 v.2.1 ha2 hv.2.1, h1d' u.2.2 v.2.2 ha3 hv.2.2⟩
    · intro δ hδ hδ1 hδ2 hδ3
      unfold innerBox innerIcc
      set r₀ : ℝ := |u.1| - δ
      have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
      have hnorm_ge : ∀ v : Vec3, r₀ / 2 ≤ |v.1| → r₀ / 2 ≤ norm3 v := fun v hv =>
        le_trans hv (by unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))
      split_ifs with h1p h2p h3p <;>
        exact hbox_conv (by linarith) (by linarith) (by linarith) hr₀ (fun v hv => hnorm_ge v (by
          dsimp [r₀] at hv ⊢
          first
          | (rw [abs_of_pos h1p] at *; rw [abs_of_pos (by linarith [hv.1.1])]; linarith [hv.1.1])
          | (have h1n : u.1 < 0 := lt_of_le_of_ne (not_lt.mp h1p) hu1
             rw [abs_of_neg h1n] at *; rw [abs_of_neg (by linarith [hv.1.2])]; linarith [hv.1.2])))
    · intro δ hδ hδ1 hδ2 hδ3
      unfold outerBox outerIcc
      set r₀ : ℝ := |u.1|
      have hr₀ : 0 < r₀ := abs_pos.mpr hu1
      have hnorm_ge : ∀ v : Vec3, r₀ / 2 ≤ |v.1| → r₀ / 2 ≤ norm3 v := fun v hv =>
        le_trans hv (by unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))
      split_ifs with h1p h2p h3p <;>
        exact hbox_conv (by linarith) (by linarith) (by linarith) hr₀ (fun v hv => hnorm_ge v (by
          dsimp [r₀] at hv ⊢
          first
          | (rw [abs_of_pos h1p] at *; rw [abs_of_pos (by linarith [hv.1.1])]; linarith [hv.1.1])
          | (have h1n : u.1 < 0 := lt_of_le_of_ne (not_lt.mp h1p) hu1
             rw [abs_of_neg h1n] at *; rw [abs_of_neg (by linarith [hv.1.2])]; linarith [hv.1.2])))
  refine ⟨hG_maj, fun R hR => ?_⟩
  have hconv := sec4_monotone_local_L2_and_sq_L1_convergence
    (fun n => centeredMeshInterp1 1 (M n) (g n)) G hCp hp0 hp hR
    (fun n => (hcent_meas n).aestronglyMeasurable.restrict) hG_meas.restrict
    (fun n => ae_restrict_of_ae (hcent_maj n)) (ae_restrict_of_ae hG_maj) (ae_restrict_of_ae hae_pt)
  have hL1 := sec4_L1_tendsto_of_L2_tendsto hR (fun n => centeredMeshInterp1 1 (M n) (g n)) G
    (fun n => by
      refine (((hcent_L1_L2 R hR n).2.const_mul 2).add ((hG_L1_L2 R hR).2.const_mul 2)).mono'
        (((hcent_meas n).aestronglyMeasurable.restrict.sub hG_meas.restrict).pow 2)
        (Eventually.of_forall fun u => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (centeredMeshInterp1 1 (M n) (g n) u + G u)]))
    (fun n => (hcent_meas n).aestronglyMeasurable.restrict) hG_meas.restrict hconv.1
  exact ⟨(hG_L1_L2 R hR).1, (hG_L1_L2 R hR).2, fun n => (hcent_L1_L2 R hR n).1,
    fun n => (hcent_L1_L2 R hR n).2, hL1, hconv.2⟩

/-! #### Part 3: Unified Section 4 + Section 4 Closure from One Shared Lattice Sequence (`N * M n` Cells) -/

private lemma meshIdx1_eq_floor_add_shift {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {t : ℝ} (ht : t ∈ Set.Ico (-(N : ℝ)) (N : ℝ)) :
    ((meshIdx1 (N : ℝ) (N * M) (Nat.mul_pos hN hM) t).1 : ℤ) =
      ⌊t / (1 / (M : ℝ))⌋ + ((N * M : ℕ) : ℤ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hstep : (N : ℝ) / ((N * M : ℕ) : ℝ) = 1 / (M : ℝ) := by
    push_cast; field_simp [hN_pos.ne', hM_pos.ne']
  have hdiv : (t + (N : ℝ)) / ((N : ℝ) / ((N * M : ℕ) : ℝ)) =
      t / (1 / (M : ℝ)) + (((N * M : ℕ) : ℤ) : ℝ) := by
    rw [hstep]; push_cast; field_simp [hM_pos.ne']
  have hfl : ⌊(t + (N : ℝ)) / ((N : ℝ) / ((N * M : ℕ) : ℝ))⌋ =
      ⌊t / (1 / (M : ℝ))⌋ + ((N * M : ℕ) : ℤ) := by
    rw [hdiv, Int.floor_add_intCast]
  have hh_pos : 0 < (N : ℝ) / ((N * M : ℕ) : ℝ) := by rw [hstep]; positivity
  have hge0 : 0 ≤ (t + (N : ℝ)) / ((N : ℝ) / ((N * M : ℕ) : ℝ)) :=
    div_nonneg (by linarith [ht.1]) hh_pos.le
  have hlt2NM : (t + (N : ℝ)) / ((N : ℝ) / ((N * M : ℕ) : ℝ)) < ((2 * (N * M) : ℕ) : ℝ) := by
    rw [hstep, div_lt_iff₀ (by positivity)]
    push_cast; have : (2 * (N : ℝ) * (M : ℝ)) * (1 / (M : ℝ)) = 2 * (N : ℝ) := by field_simp [hM_pos.ne']
    linarith [ht.2]
  have hfl_nn : 0 ≤ ⌊(t + (N : ℝ)) / ((N : ℝ) / ((N * M : ℕ) : ℝ))⌋ := Int.floor_nonneg.mpr hge0
  have hfl_lt : ⌊(t + (N : ℝ)) / ((N : ℝ) / ((N * M : ℕ) : ℝ))⌋ < ((2 * (N * M) : ℕ) : ℤ) := by
    have h1 : (⌊(t + (N : ℝ)) / ((N : ℝ) / ((N * M : ℕ) : ℝ))⌋ : ℝ) < ((2 * (N * M) : ℕ) : ℝ) :=
      lt_of_le_of_lt (Int.floor_le _) hlt2NM
    exact_mod_cast h1
  have hmin : min (2 * (N * M) - 1) (Int.toNat ⌊(t + (N : ℝ)) / ((N : ℝ) / ((N * M : ℕ) : ℝ))⌋) =
      Int.toNat ⌊(t + (N : ℝ)) / ((N : ℝ) / ((N * M : ℕ) : ℝ))⌋ := by omega
  unfold meshIdx1
  dsimp only
  rw [hmin, Int.toNat_of_nonneg hfl_nn, hfl]

private lemma meshCellIdx_sub_ae_eq_floorIdx3 {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    ∀ᵐ x : Vec3 ∂(volume.restrict (cube3 (N : ℝ))),
      meshCellToZ3 (meshCellIdx (N : ℝ) (N * M) (Nat.mul_pos hN hM) x) =
        ((floorIdx3 (1 / (M : ℝ)) x).1 + ((N * M : ℕ) : ℤ),
         (floorIdx3 (1 / (M : ℝ)) x).2.1 + ((N * M : ℕ) : ℤ),
         (floorIdx3 (1 / (M : ℝ)) x).2.2 + ((N * M : ℕ) : ℤ)) := by
  let S : Set Vec3 := Set.Ico (-(N : ℝ)) (N : ℝ) ×ˢ (Set.Ico (-(N : ℝ)) (N : ℝ) ×ˢ Set.Ico (-(N : ℝ)) (N : ℝ))
  have hS_ae : S =ᵐ[volume] cube3 (N : ℝ) := by
    have h1 : (Set.Ico (-(N : ℝ)) (N : ℝ) : Set ℝ) =ᵐ[volume] Set.Icc (-(N : ℝ)) (N : ℝ) := Ico_ae_eq_Icc
    have h2 : (Set.Ico (-(N : ℝ)) (N : ℝ) ×ˢ Set.Ico (-(N : ℝ)) (N : ℝ) : Set (ℝ × ℝ)) =ᵐ[volume]
        Set.Icc (-(N : ℝ)) (N : ℝ) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ) := by
      have ha : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), (p.1 ∈ Set.Ico (-(N : ℝ)) (N : ℝ)) = (p.1 ∈ Set.Icc (-(N : ℝ)) (N : ℝ)) :=
        Measure.quasiMeasurePreserving_fst.ae h1
      have hb : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), (p.2 ∈ Set.Ico (-(N : ℝ)) (N : ℝ)) = (p.2 ∈ Set.Icc (-(N : ℝ)) (N : ℝ)) :=
        Measure.quasiMeasurePreserving_snd.ae h1
      rw [Measure.volume_eq_prod]
      filter_upwards [ha, hb] with p hpa hpb
      change (p.1 ∈ Set.Ico (-(N : ℝ)) (N : ℝ) ∧ p.2 ∈ Set.Ico (-(N : ℝ)) (N : ℝ)) =
        (p.1 ∈ Set.Icc (-(N : ℝ)) (N : ℝ) ∧ p.2 ∈ Set.Icc (-(N : ℝ)) (N : ℝ))
      rw [hpa, hpb]
    have ha : ∀ᵐ p : Vec3 ∂(volume.prod volume), (p.1 ∈ Set.Ico (-(N : ℝ)) (N : ℝ)) = (p.1 ∈ Set.Icc (-(N : ℝ)) (N : ℝ)) :=
      Measure.quasiMeasurePreserving_fst.ae h1
    have hb : ∀ᵐ p : Vec3 ∂(volume.prod volume), (p.2 ∈ Set.Ico (-(N : ℝ)) (N : ℝ) ×ˢ Set.Ico (-(N : ℝ)) (N : ℝ)) =
        (p.2 ∈ Set.Icc (-(N : ℝ)) (N : ℝ) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ)) :=
      Measure.quasiMeasurePreserving_snd.ae h2
    change S =ᵐ[volume.prod volume] cube3 (N : ℝ)
    filter_upwards [ha, hb] with p hpa hpb
    change (p.1 ∈ Set.Ico (-(N : ℝ)) (N : ℝ) ∧ p.2 ∈ Set.Ico (-(N : ℝ)) (N : ℝ) ×ˢ Set.Ico (-(N : ℝ)) (N : ℝ)) =
      (p.1 ∈ Set.Icc (-(N : ℝ)) (N : ℝ) ∧ p.2 ∈ Set.Icc (-(N : ℝ)) (N : ℝ) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ))
    rw [hpa, hpb]
  have hmem : ∀ᵐ x : Vec3 ∂(volume.restrict (cube3 (N : ℝ))), x ∈ S := by
    have h1 := ae_restrict_mem (μ := volume) (measurableSet_Ico.prod (measurableSet_Ico.prod measurableSet_Ico) : MeasurableSet S)
    rwa [Measure.restrict_congr_set hS_ae] at h1
  filter_upwards [hmem] with x hx
  unfold meshCellToZ3 meshCellIdx floorIdx3
  dsimp only
  rw [meshIdx1_eq_floor_add_shift hN hM hx.1,
    meshIdx1_eq_floor_add_shift hN hM hx.2.1,
    meshIdx1_eq_floor_add_shift hN hM hx.2.2]

private lemma cube3_locallyIntegrable_pair (G : Vec3 → ℝ) (hG_loc : ∀ R : ℝ, 0 < R → IntegrableOn G (cube3 R) volume) :
    LocallyIntegrable (fun u : Vec3 × Vec3 × Vec3 => G (sub3 u.1 u.2.2) * G u.2.1) volume ∧
    LocallyIntegrable (fun u : Vec3 × Vec3 × Vec3 => G (sub3 u.1 u.2.1) * G u.2.2) volume := by
  have h1 : LocallyIntegrable (fun u : Vec3 × Vec3 × Vec3 => G (sub3 u.1 u.2.2) * G u.2.1) volume := by
    intro x
    let R : ℝ := max (max (max |x.1.1| |x.1.2.1|) (max |x.1.2.2| |x.2.1.1|))
      (max (max |x.2.1.2.1| |x.2.1.2.2|) (max |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|))) + 2
    have hR : 0 < R := by dsimp [R]; positivity
    let openBox : Set (Vec3 × Vec3 × Vec3) :=
      (Set.Ioo (-R) R ×ˢ (Set.Ioo (-R) R ×ˢ Set.Ioo (-R) R)) ×ˢ
      ((Set.Ioo (-R) R ×ˢ (Set.Ioo (-R) R ×ˢ Set.Ioo (-R) R)) ×ˢ
       (Set.Ioo (-R) R ×ˢ (Set.Ioo (-R) R ×ˢ Set.Ioo (-R) R)))
    let closedBox : Set (Vec3 × Vec3 × Vec3) := cube3 R ×ˢ (cube3 R ×ˢ cube3 R)
    have hopen : IsOpen openBox :=
      (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).prod
        ((isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).prod (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)))
    have hx_mem : x ∈ openBox := by
      have ha : |x.1.1| ≤ R - 2 := by dsimp [R]; linarith [le_max_left (max (max |x.1.1| |x.1.2.1|) (max |x.1.2.2| |x.2.1.1|)) (max (max |x.2.1.2.1| |x.2.1.2.2|) (max |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|))), le_max_left (max |x.1.1| |x.1.2.1|) (max |x.1.2.2| |x.2.1.1|), le_max_left |x.1.1| |x.1.2.1|]
      have hb : |x.1.2.1| ≤ R - 2 := by dsimp [R]; linarith [le_max_left (max (max |x.1.1| |x.1.2.1|) (max |x.1.2.2| |x.2.1.1|)) (max (max |x.2.1.2.1| |x.2.1.2.2|) (max |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|))), le_max_left (max |x.1.1| |x.1.2.1|) (max |x.1.2.2| |x.2.1.1|), le_max_right |x.1.1| |x.1.2.1|]
      have hc : |x.1.2.2| ≤ R - 2 := by dsimp [R]; linarith [le_max_left (max (max |x.1.1| |x.1.2.1|) (max |x.1.2.2| |x.2.1.1|)) (max (max |x.2.1.2.1| |x.2.1.2.2|) (max |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|))), le_max_right (max |x.1.1| |x.1.2.1|) (max |x.1.2.2| |x.2.1.1|), le_max_left |x.1.2.2| |x.2.1.1|]
      have hd : |x.2.1.1| ≤ R - 2 := by dsimp [R]; linarith [le_max_left (max (max |x.1.1| |x.1.2.1|) (max |x.1.2.2| |x.2.1.1|)) (max (max |x.2.1.2.1| |x.2.1.2.2|) (max |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|))), le_max_right (max |x.1.1| |x.1.2.1|) (max |x.1.2.2| |x.2.1.1|), le_max_right |x.1.2.2| |x.2.1.1|]
      have he : |x.2.1.2.1| ≤ R - 2 := by dsimp [R]; linarith [le_max_right (max (max |x.1.1| |x.1.2.1|) (max |x.1.2.2| |x.2.1.1|)) (max (max |x.2.1.2.1| |x.2.1.2.2|) (max |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|))), le_max_left (max |x.2.1.2.1| |x.2.1.2.2|) (max |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|)), le_max_left |x.2.1.2.1| |x.2.1.2.2|]
      have hf : |x.2.1.2.2| ≤ R - 2 := by dsimp [R]; linarith [le_max_right (max (max |x.1.1| |x.1.2.1|) (max |x.1.2.2| |x.2.1.1|)) (max (max |x.2.1.2.1| |x.2.1.2.2|) (max |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|))), le_max_left (max |x.2.1.2.1| |x.2.1.2.2|) (max |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|)), le_max_right |x.2.1.2.1| |x.2.1.2.2|]
      have hg : |x.2.2.1| ≤ R - 2 := by dsimp [R]; linarith [le_max_right (max (max |x.1.1| |x.1.2.1|) (max |x.1.2.2| |x.2.1.1|)) (max (max |x.2.1.2.1| |x.2.1.2.2|) (max |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|))), le_max_right (max |x.2.1.2.1| |x.2.1.2.2|) (max |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|)), le_max_left |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|)]
      have hh : |x.2.2.2.1| ≤ R - 2 := by dsimp [R]; linarith [le_max_right (max (max |x.1.1| |x.1.2.1|) (max |x.1.2.2| |x.2.1.1|)) (max (max |x.2.1.2.1| |x.2.1.2.2|) (max |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|))), le_max_right (max |x.2.1.2.1| |x.2.1.2.2|) (max |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|)), le_max_right |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|), le_max_left |x.2.2.2.1| |x.2.2.2.2|]
      have hi : |x.2.2.2.2| ≤ R - 2 := by dsimp [R]; linarith [le_max_right (max (max |x.1.1| |x.1.2.1|) (max |x.1.2.2| |x.2.1.1|)) (max (max |x.2.1.2.1| |x.2.1.2.2|) (max |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|))), le_max_right (max |x.2.1.2.1| |x.2.1.2.2|) (max |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|)), le_max_right |x.2.2.1| (max |x.2.2.2.1| |x.2.2.2.2|), le_max_right |x.2.2.2.1| |x.2.2.2.2|]
      exact ⟨⟨abs_lt.mp (by linarith), abs_lt.mp (by linarith), abs_lt.mp (by linarith)⟩,
        ⟨abs_lt.mp (by linarith), abs_lt.mp (by linarith), abs_lt.mp (by linarith)⟩,
        ⟨abs_lt.mp (by linarith), abs_lt.mp (by linarith), abs_lt.mp (by linarith)⟩⟩
    have hsub : openBox ⊆ closedBox := fun u hu =>
      ⟨⟨⟨hu.1.1.1.le, hu.1.1.2.le⟩, ⟨hu.1.2.1.1.le, hu.1.2.1.2.le⟩, ⟨hu.1.2.2.1.le, hu.1.2.2.2.le⟩⟩,
       ⟨⟨hu.2.1.1.1.le, hu.2.1.1.2.le⟩, ⟨hu.2.1.2.1.1.le, hu.2.1.2.1.2.le⟩, ⟨hu.2.1.2.2.1.le, hu.2.1.2.2.2.le⟩⟩,
       ⟨⟨hu.2.2.1.1.le, hu.2.2.1.2.le⟩, ⟨hu.2.2.2.1.1.le, hu.2.2.2.1.2.le⟩, ⟨hu.2.2.2.2.1.le, hu.2.2.2.2.2.le⟩⟩⟩
    refine ⟨closedBox, Filter.mem_of_superset (hopen.mem_nhds hx_mem) hsub, ?_⟩
    let sh13 : (Vec3 × Vec3 × Vec3) ≃ᵐ (Vec3 × Vec3 × Vec3) :=
      { toFun := fun u => (sub3 u.1 u.2.2, u.2.1, u.2.2)
        invFun := fun v => (add3 v.1 v.2.2, v.2.1, v.2.2)
        left_inv := fun ⟨a, b, c⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
        right_inv := fun ⟨a, b, c⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
        measurable_toFun := by
          change Measurable (fun u : Vec3 × Vec3 × Vec3 =>
            ((u.1.1 - u.2.2.1, u.1.2.1 - u.2.2.2.1, u.1.2.2 - u.2.2.2.2), u.2.1, u.2.2)); fun_prop
        measurable_invFun := by
          change Measurable (fun v : Vec3 × Vec3 × Vec3 =>
            ((v.1.1 + v.2.2.1, v.1.2.1 + v.2.2.2.1, v.1.2.2 + v.2.2.2.2), v.2.1, v.2.2)); fun_prop }
    have hmp_sub : ∀ c : Vec3, MeasurePreserving (fun v : Vec3 => sub3 v c) volume volume := fun c => by
      have h1 := measurePreserving_sub_right (volume : Measure ℝ) c.1
      have h2 := measurePreserving_sub_right (volume : Measure ℝ) c.2.1
      have h3 := measurePreserving_sub_right (volume : Measure ℝ) c.2.2
      have hp : MeasurePreserving (Prod.map (fun a : ℝ => a - c.1)
          (Prod.map (fun a : ℝ => a - c.2.1) (fun a : ℝ => a - c.2.2))) volume volume := by
        simpa only [Measure.volume_eq_prod] using h1.prod (h2.prod h3)
      have heq : (fun v : Vec3 => sub3 v c) =
          Prod.map (fun a : ℝ => a - c.1) (Prod.map (fun a : ℝ => a - c.2.1) (fun a : ℝ => a - c.2.2)) := by
        ext ⟨_, _, _⟩ <;> rfl
      rwa [heq]
    have hmp_sh13 : MeasurePreserving sh13 volume volume := by
      refine ⟨sh13.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply sh13.measurable hs, Measure.volume_eq_prod,
        Measure.prod_apply_symm (sh13.measurable hs), Measure.prod_apply_symm hs]
      refine lintegral_congr fun p => ?_
      have hpre : (fun x : Vec3 => (x, p)) ⁻¹' (sh13 ⁻¹' s) =
          (fun v : Vec3 => sub3 v p.2) ⁻¹' ((fun x : Vec3 => (x, p)) ⁻¹' s) := rfl
      rw [hpre]
      exact (hmp_sub p.2).measure_preimage (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
    have hprod_int : IntegrableOn (fun v : Vec3 × Vec3 × Vec3 => G v.1 * G v.2.1)
        (cube3 (2 * R) ×ˢ (cube3 R ×ˢ cube3 R)) volume := by
      have h23 : IntegrableOn (fun p : Vec3 × Vec3 => G p.1 * (1 : ℝ)) (cube3 R ×ˢ cube3 R) volume := by
        unfold IntegrableOn
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact (hG_loc R hR).mul_prod (integrableOn_const (C := (1 : ℝ)) (hs := cube3_volume_ne_top_b hR.le))
      have h123 : IntegrableOn (fun v : Vec3 × Vec3 × Vec3 => G v.1 * (G v.2.1 * (1 : ℝ)))
          (cube3 (2 * R) ×ˢ (cube3 R ×ˢ cube3 R)) volume := by
        unfold IntegrableOn
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact (hG_loc (2 * R) (by positivity)).mul_prod h23
      simpa only [mul_one] using h123
    have him_sub : sh13 '' closedBox ⊆ cube3 (2 * R) ×ˢ (cube3 R ×ˢ cube3 R) := by
      rintro _ ⟨u, hu, rfl⟩
      simp only [sh13, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, closedBox, cube3, sub3, Set.mem_prod, Set.mem_Icc] at hu ⊢
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hu.2.1, hu.2.2⟩
    have hpre := (hmp_sh13.integrableOn_comp_preimage sh13.measurableEmbedding
      (f := fun v : Vec3 × Vec3 × Vec3 => G v.1 * G v.2.1) (s := sh13 '' closedBox)).mpr
      (hprod_int.mono_set him_sub)
    rwa [Set.preimage_image_eq _ sh13.injective] at hpre
  refine ⟨h1, ?_⟩
  let swap23 : (Vec3 × Vec3 × Vec3) ≃ₜ (Vec3 × Vec3 × Vec3) :=
    (Homeomorph.refl Vec3).prodCongr (Homeomorph.prodComm Vec3 Vec3)
  have hmp_swap : MeasurePreserving swap23 volume volume := by
    have h : MeasurePreserving (Prod.map id Prod.swap)
        (volume : Measure (Vec3 × Vec3 × Vec3)) volume := by
      simpa only [Measure.volume_eq_prod] using
        (MeasurePreserving.id (volume : Measure Vec3)).prod
          (Measure.measurePreserving_swap (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3)))
    have heq : (swap23 : Vec3 × Vec3 × Vec3 → Vec3 × Vec3 × Vec3) = Prod.map id Prod.swap := by
      ext ⟨_, _, _⟩ <;> rfl
    rwa [heq]
  intro x
  obtain ⟨s, hs, hs_int⟩ := h1 (swap23 x)
  refine ⟨swap23 ⁻¹' s, swap23.continuous.continuousAt hs, ?_⟩
  exact (hmp_swap.integrableOn_comp_preimage swap23.toMeasurableEquiv.measurableEmbedding).mpr hs_int

private def tent1_b (t : ℝ) : ℝ := max 0 (1 - |t|)
private lemma tent1_b_cont : Continuous tent1_b := by unfold tent1_b; fun_prop
private lemma tent1_b_nn (t : ℝ) : 0 ≤ tent1_b t := le_max_left _ _
private lemma tent1_b_zero {t : ℝ} (ht : t ∉ Set.Icc (-1 : ℝ) 1) : tent1_b t = 0 := by
  have hge : 1 ≤ |t| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  unfold tent1_b; exact max_eq_left (by linarith)

private lemma tent1_b_integral : ∫ t : ℝ, tent1_b t = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-1 : ℝ) 1)
    (fun t ht => tent1_b_zero ht)]
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tent1_b_cont.intervalIntegrable (-1) 0) (tent1_b_cont.intervalIntegrable 0 1)]
  have hid : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => x) volume a b := fun a b =>
    continuous_id.intervalIntegrable a b
  have hL : (∫ t in (-1 : ℝ)..0, tent1_b t) = 1 / 2 := by
    have hcongr : ∀ t ∈ Set.uIcc (-1 : ℝ) 0, tent1_b t = 1 + t := fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      unfold tent1_b; rw [abs_of_nonpos ht.2, max_eq_right (by linarith [ht.1])]; ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add intervalIntegrable_const (hid (-1) 0),
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hR : (∫ t in (0 : ℝ)..1, tent1_b t) = 1 / 2 := by
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1, tent1_b t = 1 - t := fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      unfold tent1_b; rw [abs_of_nonneg ht.1, max_eq_right (by linarith [ht.2])]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub intervalIntegrable_const (hid 0 1),
      intervalIntegral.integral_const, integral_id]
    norm_num
  rw [hL, hR]; norm_num

private def tent3_b (x : Vec3) : ℝ := tent1_b x.1 * tent1_b x.2.1 * tent1_b x.2.2
private lemma tent3_b_cont : Continuous tent3_b :=
  ((tent1_b_cont.comp continuous_fst).mul (tent1_b_cont.comp (continuous_fst.comp continuous_snd))).mul
    (tent1_b_cont.comp (continuous_snd.comp continuous_snd))
private lemma tent3_b_nn (x : Vec3) : 0 ≤ tent3_b x :=
  mul_nonneg (mul_nonneg (tent1_b_nn _) (tent1_b_nn _)) (tent1_b_nn _)
private lemma tent3_b_zero {x : Vec3} (hx : x ∉ cube3 1) : tent3_b x = 0 := by
  have hnot : x.1 ∉ Set.Icc (-1 : ℝ) 1 ∨ x.2.1 ∉ Set.Icc (-1 : ℝ) 1 ∨ x.2.2 ∉ Set.Icc (-1 : ℝ) 1 := by
    by_contra hall; push Not at hall; exact hx ⟨hall.1, hall.2.1, hall.2.2⟩
  rcases hnot with h | h | h <;> simp [tent3_b, tent1_b_zero h]
private lemma tent3_b_integral : ∫ x : Vec3, tent3_b x = 1 := by
  have hrew : (fun x : Vec3 => tent3_b x) = fun x => tent1_b x.1 * (tent1_b x.2.1 * tent1_b x.2.2) := by
    ext x; unfold tent3_b; ring
  rw [hrew, Measure.volume_eq_prod,
    integral_prod_mul (f := tent1_b) (g := fun p : ℝ × ℝ => tent1_b p.1 * tent1_b p.2),
    Measure.volume_eq_prod, integral_prod_mul (f := tent1_b) (g := tent1_b), tent1_b_integral]
  norm_num

/-- **Derive 1-variable difference-space weak `C_c` convergence of `centeredMeshInterp1` from
2-point weak `C_c` convergence of `floorDiffInterp` (testing the common translation with `tent3_b` of integral `1`).** -/
theorem sec4_G_weak_from_2pt_weak
    (M : ℕ → ℕ) (hM_pos : ∀ n, 0 < M n) (hM_top : Tendsto M atTop atTop)
    (g : ℕ → (ℤ × ℤ × ℤ) → ℝ) (_hg_nn : ∀ n k, 0 ≤ g n k)
    (G : Vec3 → ℝ)
    {C_p p : ℝ} (hCp : 0 ≤ C_p) (hp0 : 0 ≤ p) (hp : p < 3 / 2)
    (hcent_maj : ∀ n, ∀ᵐ u : Vec3 ∂volume, |centeredMeshInterp1 1 (M n) (g n) u| ≤ C_p * (norm3 u) ^ (-p))
    (hG2_weak : ∀ Φ : Vec3 × Vec3 → ℝ, Continuous Φ → HasCompactSupport Φ → (∀ p, 0 ≤ Φ p) →
      Tendsto (fun n => ∫ p : Vec3 × Vec3, Φ p * floorDiffInterp (1 / (M n : ℝ)) (g n) p.1 p.2 ∂volume)
        atTop (nhds (∫ p : Vec3 × Vec3, Φ p * G (sub3 p.1 p.2) ∂volume))) :
    ∀ φ : Vec3 → ℝ, Continuous φ → HasCompactSupport φ → (∀ u, 0 ≤ φ u) →
      Tendsto (fun n => ∫ u : Vec3, φ u * centeredMeshInterp1 1 (M n) (g n) u ∂volume)
        atTop (nhds (∫ u : Vec3, φ u * G u ∂volume)) := by
  intro φ hφ_cont hφ_supp hφ_nn
  obtain ⟨R0, hR0⟩ := hφ_supp.isCompact.isBounded.subset_closedBall (0 : Vec3)
  set R : ℝ := max R0 1 + 2
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right R0 (1 : ℝ)]
  have hφ_zero : ∀ u, u ∉ cube3 R → φ u = 0 := fun u hu => by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hb := hR0 hmem; rw [Metric.mem_closedBall, dist_zero_right] at hb
    have h1 : |u.1| ≤ R := le_trans (le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le u) hb)
      (by dsimp [R]; linarith [le_max_left R0 (1 : ℝ)])
    have h2 : |u.2.1| ≤ R := le_trans (le_trans (by simpa [Real.norm_eq_abs] using le_trans (norm_fst_le u.2) (norm_snd_le u)) hb)
      (by dsimp [R]; linarith [le_max_left R0 (1 : ℝ)])
    have h3 : |u.2.2| ≤ R := le_trans (le_trans (by simpa [Real.norm_eq_abs] using le_trans (norm_snd_le u.2) (norm_snd_le u)) hb)
      (by dsimp [R]; linarith [le_max_left R0 (1 : ℝ)])
    exact hu ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩
  let Φ : Vec3 × Vec3 → ℝ := fun q => φ (sub3 q.1 q.2) * tent3_b q.2
  have hΦ_cont : Continuous Φ :=
    (hφ_cont.comp (by unfold sub3; fun_prop)).mul (tent3_b_cont.comp continuous_snd)
  have hΦ_nn : ∀ q, 0 ≤ Φ q := fun q => mul_nonneg (hφ_nn _) (tent3_b_nn _)
  have hΦ_zero : ∀ q, q ∉ cube3 (R + 1) ×ˢ cube3 1 → Φ q = 0 := fun q hq => by
    by_cases hq2 : q.2 ∈ cube3 1
    · have hnot : sub3 q.1 q.2 ∉ cube3 R := fun h1 => hq ⟨by
        simp only [cube3, sub3, Set.mem_prod, Set.mem_Icc] at h1 hq2 ⊢
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hq2⟩
      simp [Φ, hφ_zero _ hnot]
    · simp [Φ, tent3_b_zero hq2]
  have hΦ_supp : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
      (fun q hq => by by_contra h; exact hq (hΦ_zero q h))
  have hweak2 := hG2_weak Φ hΦ_cont hΦ_supp hΦ_nn
  -- Evaluate the limit integral via shear `(x, y) ↦ (x - y, y)` and `∫ tent3_b = 1`
  let sh : Vec3 × Vec3 ≃ᵐ Vec3 × Vec3 :=
    { toFun := fun q => (sub3 q.1 q.2, q.2)
      invFun := fun q => (add3 q.1 q.2, q.2)
      left_inv := fun ⟨a, b⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
      right_inv := fun ⟨a, b⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
      measurable_toFun := by
        change Measurable (fun q : Vec3 × Vec3 => ((q.1.1 - q.2.1, q.1.2.1 - q.2.2.1, q.1.2.2 - q.2.2.2), q.2)); fun_prop
      measurable_invFun := by
        change Measurable (fun q : Vec3 × Vec3 => ((q.1.1 + q.2.1, q.1.2.1 + q.2.2.1, q.1.2.2 + q.2.2.2), q.2)); fun_prop }
  have hmp_sub : ∀ y : Vec3, MeasurePreserving (fun x : Vec3 => sub3 x y) volume volume := fun y => by
    have h1 := measurePreserving_sub_right (volume : Measure ℝ) y.1
    have h2 := measurePreserving_sub_right (volume : Measure ℝ) y.2.1
    have h3 := measurePreserving_sub_right (volume : Measure ℝ) y.2.2
    have hp : MeasurePreserving (Prod.map (fun a : ℝ => a - y.1) (Prod.map (fun a : ℝ => a - y.2.1) (fun a : ℝ => a - y.2.2))) volume volume := by
      simpa only [Measure.volume_eq_prod] using h1.prod (h2.prod h3)
    have heq : (fun x : Vec3 => sub3 x y) = Prod.map (fun a : ℝ => a - y.1) (Prod.map (fun a : ℝ => a - y.2.1) (fun a : ℝ => a - y.2.2)) := by
      ext ⟨_, _, _⟩ <;> rfl
    rwa [heq]
  have hmp_sh : MeasurePreserving sh volume volume := by
    refine ⟨sh.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply sh.measurable hs, Measure.volume_eq_prod,
      Measure.prod_apply_symm (sh.measurable hs), Measure.prod_apply_symm hs]
    refine lintegral_congr fun y => ?_
    have hpre : (fun x : Vec3 => (x, y)) ⁻¹' (sh ⁻¹' s) =
        (fun x : Vec3 => sub3 x y) ⁻¹' ((fun x : Vec3 => (x, y)) ⁻¹' s) := rfl
    rw [hpre]
    exact (hmp_sub y).measure_preimage (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
  have hlim_eq : (∫ q : Vec3 × Vec3, Φ q * G (sub3 q.1 q.2) ∂volume) = ∫ u : Vec3, φ u * G u ∂volume := by
    have hc := hmp_sh.integral_comp sh.measurableEmbedding (fun q : Vec3 × Vec3 => (φ q.1 * G q.1) * tent3_b q.2)
    have hcomp_eq : (fun q : Vec3 × Vec3 => (φ (sh q).1 * G (sh q).1) * tent3_b (sh q).2) =
        fun q => Φ q * G (sub3 q.1 q.2) := by
      ext q; dsimp only [sh, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Φ]; ring
    rw [hcomp_eq] at hc
    rw [hc, Measure.volume_eq_prod, integral_prod_mul (f := fun u => φ u * G u) (g := tent3_b),
      tent3_b_integral, mul_one]
  rw [hlim_eq] at hweak2
  -- Show the difference between the 2-point integral and 1-variable centered integral tends to `0`
  have hmaj_int : IntegrableOn (fun u : Vec3 => C_p * (norm3 u) ^ (-p)) (cube3 (R + 1)) volume :=
    (rpow_neg_locallyIntegrable hCp hp0 hp).integrableOn_isCompact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  set I_maj : ℝ := ∫ u in cube3 (R + 1), C_p * (norm3 u) ^ (-p) ∂volume
  have hImaj_nn : 0 ≤ I_maj := integral_nonneg fun _ => mul_nonneg hCp (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hsym_meas : Measurable symMeshIdx := by
    unfold symMeshIdx
    exact Measurable.ite (measurableSet_Ici : MeasurableSet {t : ℝ | 0 ≤ t})
      (Int.floor_mono.measurable.comp (measurable_id.add measurable_const))
      ((Int.floor_mono.measurable.comp (measurable_id.neg.add measurable_const)).neg)
  have hcent_meas : ∀ n, Measurable (centeredMeshInterp1 1 (M n) (g n)) := fun n => by
    unfold centeredMeshInterp1
    have h1 : Measurable (fun z : Vec3 => (symMeshIdx (z.1 / (1 / (M n : ℝ))),
        symMeshIdx (z.2.1 / (1 / (M n : ℝ))), symMeshIdx (z.2.2 / (1 / (M n : ℝ))))) :=
      (hsym_meas.comp (measurable_fst.div_const _)).prodMk
        ((hsym_meas.comp ((measurable_fst.comp measurable_snd).div_const _)).prodMk
          (hsym_meas.comp ((measurable_snd.comp measurable_snd).div_const _)))
    exact (measurable_of_countable (f := g n)).comp h1
  have hdiff_zero : Tendsto (fun n =>
      (∫ u : Vec3, φ u * centeredMeshInterp1 1 (M n) (g n) u ∂volume) -
      (∫ q : Vec3 × Vec3, Φ q * floorDiffInterp (1 / (M n : ℝ)) (g n) q.1 q.2 ∂volume)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have huc : UniformContinuous φ := hφ_supp.uniformContinuous_of_continuous hφ_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / (I_maj + 1)) (by positivity)
    have hM_real : Tendsto (fun n => (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM_top
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp hM_real (max 4 (3 * Real.sqrt 3 / min δ 1) + 1))
    refine ⟨N0, fun n hn => ?_⟩
    have hM_gt : max 4 (3 * Real.sqrt 3 / min δ 1) < (M n : ℝ) := by have := hN0 n hn; linarith
    have hM_pos_r : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (hM_pos n)
    set h : ℝ := 1 / (M n : ℝ)
    have hh_pos : 0 < h := div_pos zero_lt_one hM_pos_r
    have h3h_lt : 2 * Real.sqrt 3 * h < min δ 1 := by
      have h1 : 3 * Real.sqrt 3 / min δ 1 < (M n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
      have hm_pos : 0 < min δ 1 := lt_min hδ_pos one_pos
      have h1' : 3 * Real.sqrt 3 < (M n : ℝ) * min δ 1 := (div_lt_iff₀ hm_pos).mp h1
      dsimp [h]; rw [mul_one_div, div_lt_iff₀ hM_pos_r]
      have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    -- Integrate `Φ q * floorDiffInterp` via Fubini over `y` (inner `x`)
    have hΦ_fd_int : Integrable (fun q : Vec3 × Vec3 => Φ q * floorDiffInterp h (g n) q.1 q.2) volume := by
      rw [← integrableOn_univ]
      have hcompl : ∀ q ∉ cube3 (R + 1) ×ˢ cube3 1, Φ q * floorDiffInterp h (g n) q.1 q.2 = 0 := fun q hq => by
        simp [hΦ_zero q hq]
      rw [integrableOn_univ, ← integrableOn_iff_integrable_of_support_subset
        (s := cube3 (R + 1) ×ˢ cube3 1) (fun q hq => by by_contra h; exact hq (hcompl q h))]
      have hfin1 : Set.Finite ((fun t : ℝ => ⌊t / h⌋) '' Set.Icc (-(R + 1)) (R + 1)) :=
        (Set.finite_Icc ⌊(-(R + 1)) / h⌋ ⌊(R + 1) / h⌋).subset
          (by rintro _ ⟨t, ht, rfl⟩; exact ⟨Int.floor_mono (div_le_div_of_nonneg_right ht.1 hh_pos.le), Int.floor_mono (div_le_div_of_nonneg_right ht.2 hh_pos.le)⟩)
      have hfin3 : Set.Finite (floorIdx3 h '' cube3 (R + 1)) :=
        (hfin1.prod (hfin1.prod hfin1)).subset (by rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z.1, hz.1, rfl⟩, ⟨z.2.1, hz.2.1, rfl⟩, ⟨z.2.2, hz.2.2, rfl⟩⟩)
      have hfin_pair : Set.Finite ((fun q : Vec3 × Vec3 => (floorIdx3 h q.1, floorIdx3 h q.2)) '' (cube3 (R + 1) ×ˢ cube3 1)) :=
        (hfin3.prod hfin3).subset (by
          rintro _ ⟨q, hq, rfl⟩
          have hq2 : q.2 ∈ cube3 (R + 1) := by
            simp only [cube3, Set.mem_prod, Set.mem_Icc] at hq ⊢
            exact ⟨⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩,
              ⟨by linarith [hq.2.2.1.1], by linarith [hq.2.2.1.2]⟩, ⟨by linarith [hq.2.2.2.1], by linarith [hq.2.2.2.2]⟩⟩
          exact ⟨⟨q.1, hq.1, rfl⟩, ⟨q.2, hq2, rfl⟩⟩)
      have hB1_sub : (fun q : Vec3 × Vec3 => ‖floorDiffInterp h (g n) q.1 q.2‖) '' (cube3 (R + 1) ×ˢ cube3 1) ⊆
          (fun p : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) => ‖g n (subZ3 p.1 p.2)‖) ''
            ((fun q : Vec3 × Vec3 => (floorIdx3 h q.1, floorIdx3 h q.2)) '' (cube3 (R + 1) ×ˢ cube3 1)) := by
        rintro _ ⟨q, hq, rfl⟩
        exact ⟨(floorIdx3 h q.1, floorIdx3 h q.2), ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨B1, hB1⟩ := ((hfin_pair.image (fun p => ‖g n (subZ3 p.1 p.2)‖)).subset hB1_sub).bddAbove
      have hK_prod : IsCompact (cube3 (R + 1) ×ˢ cube3 1) :=
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      obtain ⟨B2, hB2⟩ := hK_prod.exists_bound_of_continuousOn hΦ_cont.continuousOn
      have hm1 : Measurable (fun t : ℝ => ⌊t / h⌋) := Int.floor_mono.measurable.comp (measurable_id.div_const _)
      have hm3 : Measurable (floorIdx3 h) := (hm1.comp measurable_fst).prodMk
        ((hm1.comp (measurable_fst.comp measurable_snd)).prodMk (hm1.comp (measurable_snd.comp measurable_snd)))
      have hm_fd : Measurable (fun q : Vec3 × Vec3 => floorDiffInterp h (g n) q.1 q.2) :=
        (measurable_of_countable (f := fun p : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) => g n (subZ3 p.1 p.2))).comp
          ((hm3.comp measurable_fst).prodMk (hm3.comp measurable_snd))
      have hvol : volume (cube3 (R + 1) ×ˢ cube3 1) ≠ ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_ne_top (cube3_volume_ne_top_b (by linarith)) (cube3_volume_ne_top_b zero_le_one)
      refine (integrableOn_const (C := max B2 0 * max B1 0) (hs := hvol)).mono'
        (hΦ_cont.aestronglyMeasurable.restrict.mul hm_fd.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem ((cube3_measurableSet_b (R + 1)).prod (cube3_measurableSet_b 1))] with q hq
      rw [norm_mul]
      exact mul_le_mul (le_trans (hB2 q hq) (le_max_left _ _)) (le_trans (hB1 ⟨q, hq, rfl⟩) (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
    have hslice_bound : ∀ y : Vec3,
        |(∫ w : Vec3, φ w * centeredMeshInterp1 1 (M n) (g n) w ∂volume) -
         (∫ x : Vec3, φ (sub3 x y) * floorDiffInterp h (g n) x y ∂volume)| ≤ (ε / (I_maj + 1)) * I_maj := by
      intro y
      set t : Vec3 := add3 (cellRem3 h y) (-(h / 2), -(h / 2), -(h / 2))
      have ht_norm : norm3 t < min δ 1 := by
        have h1 := cellRem3_norm_le hh_pos y
        have h2 : norm3 (-(h / 2), -(h / 2), -(h / 2)) = Real.sqrt 3 * (h / 2) := by
          unfold norm3 normSq3 dot3; dsimp only
          have hsq : -(h / 2) * -(h / 2) + -(h / 2) * -(h / 2) + -(h / 2) * -(h / 2) = 3 * (h / 2) ^ 2 := by ring
          rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
        have htri : norm3 t ≤ norm3 (cellRem3 h y) + norm3 (-(h / 2), -(h / 2), -(h / 2)) := by
          set a := cellRem3 h y; set b : Vec3 := (-(h / 2), -(h / 2), -(h / 2))
          have hcs_sq : (dot3 a b) ^ 2 ≤ normSq3 a * normSq3 b := by
            unfold normSq3 dot3
            nlinarith [sq_nonneg (a.1 * b.2.1 - a.2.1 * b.1), sq_nonneg (a.1 * b.2.2 - a.2.2 * b.1),
              sq_nonneg (a.2.1 * b.2.2 - a.2.2 * b.2.1)]
          have hcs : dot3 a b ≤ norm3 a * norm3 b := by
            unfold norm3; rw [← Real.sqrt_mul (by unfold normSq3 dot3; nlinarith)]
            exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs_sq)
          have hsq : normSq3 (add3 a b) ≤ (norm3 a + norm3 b) ^ 2 := by
            have ha : norm3 a ^ 2 = normSq3 a := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
            have hb : norm3 b ^ 2 = normSq3 b := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
            have hexp : normSq3 (add3 a b) = normSq3 a + normSq3 b + 2 * dot3 a b := by unfold normSq3 dot3 add3; ring
            nlinarith
          unfold norm3
          calc Real.sqrt (normSq3 (add3 a b)) ≤ Real.sqrt ((norm3 a + norm3 b) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = norm3 a + norm3 b := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        have hsq3h : 0 ≤ Real.sqrt 3 * h := by positivity
        linarith
      have ht_coord : |t.1| < min δ 1 ∧ |t.2.1| < min δ 1 ∧ |t.2.2| < min δ 1 := by
        refine ⟨?_, ?_, ?_⟩ <;>
          exact lt_of_le_of_lt (by unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)) ht_norm
      -- Rewrite `∫ x, φ(x - y) * floorDiffInterp h (g n) x y` as `∫ w, φ(w - t) * centeredMeshInterp1 1 (M n) (g n) w`
      let e_x : Vec3 ≃ᵐ Vec3 :=
        { toFun := fun x => add3 (sub3 x y) t
          invFun := fun w => add3 (sub3 w t) y
          left_inv := fun x => by unfold add3 sub3; ext <;> dsimp only <;> ring
          right_inv := fun w => by unfold add3 sub3; ext <;> dsimp only <;> ring
          measurable_toFun := by
            change Measurable (fun x : Vec3 => (x.1 - y.1 + t.1, x.2.1 - y.2.1 + t.2.1, x.2.2 - y.2.2 + t.2.2)); fun_prop
          measurable_invFun := by
            change Measurable (fun w : Vec3 => (w.1 - t.1 + y.1, w.2.1 - t.2.1 + y.2.1, w.2.2 - t.2.2 + y.2.2)); fun_prop }
      have hmp_add : MeasurePreserving (fun z : Vec3 => add3 z t) volume volume := by
        have h1 := measurePreserving_add_right (volume : Measure ℝ) t.1
        have h2 := measurePreserving_add_right (volume : Measure ℝ) t.2.1
        have h3 := measurePreserving_add_right (volume : Measure ℝ) t.2.2
        have hp : MeasurePreserving (Prod.map (fun a : ℝ => a + t.1) (Prod.map (fun a : ℝ => a + t.2.1) (fun a : ℝ => a + t.2.2))) volume volume := by
          simpa only [Measure.volume_eq_prod] using h1.prod (h2.prod h3)
        have heq : (fun z : Vec3 => add3 z t) = Prod.map (fun a : ℝ => a + t.1) (Prod.map (fun a : ℝ => a + t.2.1) (fun a : ℝ => a + t.2.2)) := by
          ext ⟨_, _, _⟩ <;> rfl
        rwa [heq]
      have hmp_ex : MeasurePreserving e_x volume volume := hmp_add.comp (hmp_sub y)
      have hae_shift : ∀ᵐ x : Vec3 ∂volume,
          floorDiffInterp h (g n) x y = centeredMeshInterp1 1 (M n) (g n) (e_x x) := by
        have hq := (hmp_add.comp (hmp_sub y)).quasiMeasurePreserving
        have hq0 := (measurePreserving_add_right (volume : Measure ℝ) (cellRem3 h y).1).prod
          ((measurePreserving_add_right (volume : Measure ℝ) (cellRem3 h y).2.1).prod
            (measurePreserving_add_right (volume : Measure ℝ) (cellRem3 h y).2.2))
        have hmp_rem : MeasurePreserving (fun z : Vec3 => add3 z (cellRem3 h y)) volume volume := by
          have hp : MeasurePreserving (Prod.map (fun a : ℝ => a + (cellRem3 h y).1)
              (Prod.map (fun a : ℝ => a + (cellRem3 h y).2.1) (fun a : ℝ => a + (cellRem3 h y).2.2))) volume volume := by
            simpa only [Measure.volume_eq_prod] using hq0
          have heq : (fun z : Vec3 => add3 z (cellRem3 h y)) =
              Prod.map (fun a : ℝ => a + (cellRem3 h y).1)
                (Prod.map (fun a : ℝ => a + (cellRem3 h y).2.1) (fun a : ℝ => a + (cellRem3 h y).2.2)) := by
            ext ⟨_, _, _⟩ <;> rfl
          rwa [heq]
        have hae := (hmp_rem.comp (hmp_sub y)).quasiMeasurePreserving.ae
          (sec4_meshInterp1_ae_eq_centered_shift zero_lt_one (hM_pos n) (g n))
        filter_upwards [hae] with x hx
        rw [floorDiffInterp_eq_meshInterp1 (hM_pos n) (g n) x y]
        have h1 : add3 (add3 (sub3 x y) (cellRem3 h y)) (-(h / 2), -(h / 2), -(h / 2)) = e_x x := by
          simp only [e_x, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, add3, sub3, t]
          exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
        rw [← h1]
        exact hx
      have hrew_x : (∫ x : Vec3, φ (sub3 x y) * floorDiffInterp h (g n) x y ∂volume) =
          ∫ w : Vec3, φ (sub3 w t) * centeredMeshInterp1 1 (M n) (g n) w ∂volume := by
        rw [integral_congr_ae (hae_shift.mono fun x hx => by rw [hx])]
        have hc := hmp_ex.integral_comp e_x.measurableEmbedding
          (fun w : Vec3 => φ (sub3 w t) * centeredMeshInterp1 1 (M n) (g n) w)
        rw [← hc]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have hst : sub3 (e_x x) t = sub3 x y := by
          simp only [e_x, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, add3, sub3]
          exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
        dsimp only; rw [hst]
      rw [hrew_x]
      have hφ_sub_zero : ∀ w, w ∉ cube3 (R + 1) → φ (sub3 w t) = 0 := fun w hw => by
        apply hφ_zero
        intro hmem
        apply hw
        have ha1 := abs_lt.mp (lt_of_lt_of_le ht_coord.1 (min_le_right _ _))
        have ha2 := abs_lt.mp (lt_of_lt_of_le ht_coord.2.1 (min_le_right _ _))
        have ha3 := abs_lt.mp (lt_of_lt_of_le ht_coord.2.2 (min_le_right _ _))
        simp only [cube3, sub3, Set.mem_prod, Set.mem_Icc] at hmem ⊢
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hφ_R1_zero : ∀ w, w ∉ cube3 (R + 1) → φ w = 0 := fun w hw =>
        hφ_zero w (fun hmem => hw (by
          simp only [cube3, Set.mem_prod, Set.mem_Icc] at hmem ⊢
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩))
      have hs1 : (∫ w in cube3 (R + 1), φ w * centeredMeshInterp1 1 (M n) (g n) w ∂volume) =
          ∫ w : Vec3, φ w * centeredMeshInterp1 1 (M n) (g n) w ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by simp [hφ_R1_zero w hw])
      have hs2 : (∫ w in cube3 (R + 1), φ (sub3 w t) * centeredMeshInterp1 1 (M n) (g n) w ∂volume) =
          ∫ w : Vec3, φ (sub3 w t) * centeredMeshInterp1 1 (M n) (g n) w ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by simp [hφ_sub_zero w hw])
      rw [← hs1, ← hs2]
      obtain ⟨Mφ0, hMφ0⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact (cube3 R)).exists_bound_of_continuousOn hφ_cont.continuousOn
      have hφ_bd : ∀ z : Vec3, |φ z| ≤ max Mφ0 1 := fun z => by
        by_cases hz : z ∈ cube3 R
        · exact le_trans (by simpa [Real.norm_eq_abs] using hMφ0 z hz) (le_max_left _ _)
        · rw [hφ_zero z hz, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
      have hi1 : IntegrableOn (fun w => φ w * centeredMeshInterp1 1 (M n) (g n) w) (cube3 (R + 1)) volume :=
        (hmaj_int.const_mul (max Mφ0 1)).mono' (hφ_cont.aestronglyMeasurable.restrict.mul (hcent_meas n).aestronglyMeasurable.restrict)
          ((ae_restrict_of_ae (hcent_maj n)).mono fun w hw => by
            rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hφ_bd w) hw (abs_nonneg _) (by positivity))
      have hi2 : IntegrableOn (fun w => φ (sub3 w t) * centeredMeshInterp1 1 (M n) (g n) w) (cube3 (R + 1)) volume :=
        (hmaj_int.const_mul (max Mφ0 1)).mono'
          ((hφ_cont.comp (by unfold sub3; fun_prop)).aestronglyMeasurable.restrict.mul (hcent_meas n).aestronglyMeasurable.restrict)
          ((ae_restrict_of_ae (hcent_maj n)).mono fun w hw => by
            rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hφ_bd _) hw (abs_nonneg _) (by positivity))
      rw [← integral_sub hi1 hi2]
      calc |∫ w in cube3 (R + 1), (φ w * centeredMeshInterp1 1 (M n) (g n) w - φ (sub3 w t) * centeredMeshInterp1 1 (M n) (g n) w)|
          ≤ ∫ w in cube3 (R + 1), |φ w * centeredMeshInterp1 1 (M n) (g n) w - φ (sub3 w t) * centeredMeshInterp1 1 (M n) (g n) w| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ w in cube3 (R + 1), (ε / (I_maj + 1)) * (C_p * (norm3 w) ^ (-p)) := by
            refine integral_mono_ae (hi1.sub hi2).abs (hmaj_int.const_mul (ε / (I_maj + 1))) ?_
            filter_upwards [ae_restrict_of_ae (hcent_maj n)] with w hw
            rw [← sub_mul, abs_mul]
            have hdw : dist w (sub3 w t) < δ := by
              rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
              have h1 : |w.1 - (w.1 - t.1)| = |t.1| := by congr 1; ring
              have h2 : |w.2.1 - (w.2.1 - t.2.1)| = |t.2.1| := by congr 1; ring
              have h3 : |w.2.2 - (w.2.2 - t.2.2)| = |t.2.2| := by congr 1; ring
              exact ⟨by rw [Real.dist_eq]; dsimp [sub3]; rw [h1]; exact lt_of_lt_of_le ht_coord.1 (min_le_left _ _),
                by rw [Real.dist_eq]; dsimp [sub3]; rw [h2]; exact lt_of_lt_of_le ht_coord.2.1 (min_le_left _ _),
                by rw [Real.dist_eq]; dsimp [sub3]; rw [h3]; exact lt_of_lt_of_le ht_coord.2.2 (min_le_left _ _)⟩
            have hφ_diff : |φ w - φ (sub3 w t)| < ε / (I_maj + 1) := by simpa [Real.dist_eq] using hδ hdw
            exact mul_le_mul hφ_diff.le hw (abs_nonneg _) (by positivity)
        _ = (ε / (I_maj + 1)) * I_maj := integral_const_mul _ _
    -- Combine across `y` using `∫ tent3_b y = 1`
    have hfub : (∫ q : Vec3 × Vec3, Φ q * floorDiffInterp h (g n) q.1 q.2 ∂volume) =
        ∫ y : Vec3, tent3_b y * (∫ x : Vec3, φ (sub3 x y) * floorDiffInterp h (g n) x y ∂volume) ∂volume := by
      rw [Measure.volume_eq_prod, integral_prod_symm _ hΦ_fd_int]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      have hrew : (fun x : Vec3 => Φ (x, y) * floorDiffInterp h (g n) x y) =
          fun x => tent3_b y * (φ (sub3 x y) * floorDiffInterp h (g n) x y) := by
        ext x; dsimp [Φ]; ring
      rw [hrew, integral_const_mul]
    have htent_int : Integrable tent3_b volume :=
      tent3_b_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
          (fun y hy => by by_contra h; exact hy (tent3_b_zero h)))
    have hconst_eq : (∫ u : Vec3, φ u * centeredMeshInterp1 1 (M n) (g n) u ∂volume) =
        ∫ y : Vec3, tent3_b y * (∫ u : Vec3, φ u * centeredMeshInterp1 1 (M n) (g n) u ∂volume) ∂volume := by
      rw [integral_mul_const, tent3_b_integral, one_mul]
    have houter_int : Integrable (fun y : Vec3 => tent3_b y * ∫ x : Vec3, φ (sub3 x y) * floorDiffInterp h (g n) x y ∂volume) volume := by
      have h1 := hΦ_fd_int.integral_prod_right
      refine h1.congr (Eventually.of_forall fun y => ?_)
      dsimp only
      have hrew : (fun x : Vec3 => Φ (x, y) * floorDiffInterp h (g n) x y) =
          fun x => tent3_b y * (φ (sub3 x y) * floorDiffInterp h (g n) x y) := by ext x; dsimp [Φ]; ring
      rw [hrew, integral_const_mul]
    rw [Real.dist_eq, sub_zero, hfub, hconst_eq, ← integral_sub (htent_int.mul_const _) houter_int]
    calc |∫ y : Vec3, (tent3_b y * (∫ u, φ u * centeredMeshInterp1 1 (M n) (g n) u) -
            tent3_b y * (∫ x, φ (sub3 x y) * floorDiffInterp h (g n) x y))|
        ≤ ∫ y : Vec3, |tent3_b y * (∫ u, φ u * centeredMeshInterp1 1 (M n) (g n) u) -
            tent3_b y * (∫ x, φ (sub3 x y) * floorDiffInterp h (g n) x y)| := abs_integral_le_integral_abs
      _ ≤ ∫ y : Vec3, tent3_b y * ((ε / (I_maj + 1)) * I_maj) := by
          refine integral_mono ((htent_int.mul_const _).sub houter_int).abs (htent_int.mul_const _) fun y => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (tent3_b_nn y)]
          exact mul_le_mul_of_nonneg_left (hslice_bound y) (tent3_b_nn y)
      _ = (ε / (I_maj + 1)) * I_maj := by rw [integral_mul_const, tent3_b_integral, one_mul]
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith
  have hsum := hdiff_zero.add hweak2
  rw [zero_add] at hsum
  exact hsum.congr fun n => by ring

/-- Helper: uniform integral bound on `floorD4Cont` over `cube3 N ^ 4` from `hhuang25_1` and centered `L¹`. -/
private lemma sec4_D4_cube_bound
    {N : ℕ} (hN : 0 < N)
    (G : Vec3 → ℝ) (hG_loc : ∀ R : ℝ, 0 < R → IntegrableOn G (cube3 R) volume)
    (M : ℕ → ℕ) (hM_pos : ∀ n, 0 < M n) (hM_top : Tendsto M atTop atTop)
    (g : ℕ → (ℤ × ℤ × ℤ) → ℝ)
    (D_diff : ℕ → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → ℝ)
    (hDn_nn : ∀ n x, 0 ≤ D_diff n x)
    (hhuang25_1 : ∀ n a b c, D_diff n (a, b, c) ≤ g n (subZ3 a c) * g n b)
    (hcent_int : ∀ R : ℝ, 0 < R → ∀ n, IntegrableOn (centeredMeshInterp1 1 (M n) (g n)) (cube3 R) volume)
    (hcent_L1 : ∀ R : ℝ, 0 < R → Tendsto (fun n => ∫ z in cube3 R, |centeredMeshInterp1 1 (M n) (g n) z - G z|) atTop (nhds 0)) :
    let QN : Set Vec3 := cube3 (N : ℝ)
    let Q4 : Set (Vec3 × Vec3 × Vec3 × Vec3) := QN ×ˢ (QN ×ˢ (QN ×ˢ QN))
    ∃ C_D4 : ℝ, 0 < C_D4 ∧ ∀ᶠ n in atTop,
      ∫ x in Q4, floorD4Cont (1 / (M n : ℝ)) (D_diff n) x ∂volume ≤ C_D4 := by
  intro QN Q4
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hQN_meas : MeasurableSet QN := cube3_measurableSet_b (N : ℝ)
  have hQ4_meas : MeasurableSet Q4 := hQN_meas.prod (hQN_meas.prod (hQN_meas.prod hQN_meas))
  have hmesh_int_cube : ∀ (R : ℝ), 0 < R → ∀ n, IntegrableOn (meshInterp1 1 (M n) (g n)) (cube3 R) volume := by
    intro R hR n
    have hh : 0 < 1 / (M n : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr (hM_pos n))
    have h1d : Set.Finite ((fun t : ℝ => ⌊t / (1 / (M n : ℝ))⌋) '' Set.Icc (-R) R) :=
      (Set.finite_Icc ⌊(-R) / (1 / (M n : ℝ))⌋ ⌊R / (1 / (M n : ℝ))⌋).subset
        (by rintro _ ⟨t, ht, rfl⟩; exact ⟨Int.floor_mono (div_le_div_of_nonneg_right ht.1 hh.le), Int.floor_mono (div_le_div_of_nonneg_right ht.2 hh.le)⟩)
    have h3d : Set.Finite (floorIdx3 (1 / (M n : ℝ)) '' cube3 R) :=
      (h1d.prod (h1d.prod h1d)).subset (by rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z.1, hz.1, rfl⟩, ⟨z.2.1, hz.2.1, rfl⟩, ⟨z.2.2, hz.2.2, rfl⟩⟩)
    have hsub : (fun z : Vec3 => ‖meshInterp1 1 (M n) (g n) z‖) '' cube3 R ⊆
        (fun k => ‖g n k‖) '' (floorIdx3 (1 / (M n : ℝ)) '' cube3 R) := by
      rintro _ ⟨z, hz, rfl⟩; exact ⟨floorIdx3 (1 / (M n : ℝ)) z, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨B, hB⟩ := ((h3d.image (fun k => ‖g n k‖)).subset hsub).bddAbove
    have hm : Measurable (meshInterp1 1 (M n) (g n)) := by
      have hm1 : Measurable (fun t : ℝ => ⌊t / (1 / (M n : ℝ))⌋) := Int.floor_mono.measurable.comp (measurable_id.div_const _)
      exact (measurable_of_countable (f := g n)).comp ((hm1.comp measurable_fst).prodMk
        ((hm1.comp (measurable_fst.comp measurable_snd)).prodMk (hm1.comp (measurable_snd.comp measurable_snd))))
    exact (integrableOn_const (C := B) (hs := cube3_volume_ne_top_b hR.le)).mono'
      hm.aestronglyMeasurable ((ae_restrict_mem (cube3_measurableSet_b _)).mono fun z hz => hB ⟨z, hz, rfl⟩)
  have hmesh_2N1 : Tendsto (fun n => ∫ w in cube3 (2 * (N : ℝ) + 1),
      |meshInterp1 1 (M n) (g n) w - G w|) atTop (nhds 0) := by
    let K2 : ℕ := N + 1
    have hK2 : 0 < K2 := by dsimp [K2]; omega
    have hsub : cube3 (2 * (N : ℝ) + 1) ⊆ cube3 (2 * (K2 : ℝ)) := fun z hz => by
      have hle : 2 * (N : ℝ) + 1 ≤ 2 * (K2 : ℝ) := by dsimp [K2]; push_cast; linarith
      simp only [cube3, Set.mem_prod, Set.mem_Icc] at hz ⊢
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hK2_L1 := sec4_meshInterp1_unit_L1_tendsto_of_centered hK2 M hM_pos hM_top g G
      (hG_loc (2 * (K2 : ℝ) + 1) (by positivity))
      (hcent_int (2 * (K2 : ℝ) + 1) (by positivity))
      (hcent_L1 (2 * (K2 : ℝ) + 1) (by positivity))
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) hK2_L1
    exact setIntegral_mono_set ((hmesh_int_cube (2 * (K2 : ℝ)) (by positivity) n).sub (hG_loc (2 * (K2 : ℝ)) (by positivity))).abs
      (Eventually.of_forall fun _ => abs_nonneg _) hsub.eventuallyLE
  have hfd_L1 := sec4_floorDiff_L1_tendsto hN_pos M hM_pos hM_top g G
    (hG_loc (2 * (N : ℝ) + 1) (by positivity))
    (hmesh_int_cube (2 * (N : ℝ) + 1) (by positivity))
    hmesh_2N1
  have hG_2var : IntegrableOn (fun p : Vec3 × Vec3 => G (sub3 p.1 p.2)) (QN ×ˢ QN) volume := by
    let sh : Vec3 × Vec3 ≃ᵐ Vec3 × Vec3 :=
      { toFun := fun p => (sub3 p.1 p.2, p.2)
        invFun := fun p => (add3 p.1 p.2, p.2)
        left_inv := fun ⟨a, b⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
        right_inv := fun ⟨a, b⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
        measurable_toFun := by
          change Measurable (fun p : Vec3 × Vec3 => ((p.1.1 - p.2.1, p.1.2.1 - p.2.2.1, p.1.2.2 - p.2.2.2), p.2)); fun_prop
        measurable_invFun := by
          change Measurable (fun p : Vec3 × Vec3 => ((p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 + p.2.2.2), p.2)); fun_prop }
    have hmp_sub : ∀ y : Vec3, MeasurePreserving (fun x : Vec3 => sub3 x y) volume volume := fun y => by
      have h1 := measurePreserving_sub_right (volume : Measure ℝ) y.1
      have h2 := measurePreserving_sub_right (volume : Measure ℝ) y.2.1
      have h3 := measurePreserving_sub_right (volume : Measure ℝ) y.2.2
      have hp : MeasurePreserving (Prod.map (fun a : ℝ => a - y.1) (Prod.map (fun a : ℝ => a - y.2.1) (fun a : ℝ => a - y.2.2))) volume volume := by
        simpa only [Measure.volume_eq_prod] using h1.prod (h2.prod h3)
      have heq : (fun x : Vec3 => sub3 x y) = Prod.map (fun a : ℝ => a - y.1) (Prod.map (fun a : ℝ => a - y.2.1) (fun a : ℝ => a - y.2.2)) := by
        ext ⟨_, _, _⟩ <;> rfl
      rwa [heq]
    have hmp_sh : MeasurePreserving sh volume volume := by
      refine ⟨sh.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply sh.measurable hs, Measure.volume_eq_prod,
        Measure.prod_apply_symm (sh.measurable hs), Measure.prod_apply_symm hs]
      refine lintegral_congr fun y => (hmp_sub y).measure_preimage
        (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
    have hprod_G : IntegrableOn (fun q : Vec3 × Vec3 => G q.1) (cube3 (2 * (N : ℝ)) ×ˢ QN) volume := by
      unfold IntegrableOn; rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      simpa only [mul_one] using (hG_loc (2 * (N : ℝ)) (by positivity)).mul_prod
        (integrableOn_const (C := (1 : ℝ)) (hs := cube3_volume_ne_top_b hN_pos.le))
    have him_sub : sh '' (QN ×ˢ QN) ⊆ cube3 (2 * (N : ℝ)) ×ˢ QN := by
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      simp only [sh, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, QN, cube3, sub3, Set.mem_prod, Set.mem_Icc] at hx hy ⊢
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hy⟩
    have hpre := (hmp_sh.integrableOn_comp_preimage sh.measurableEmbedding
      (f := fun q : Vec3 × Vec3 => G q.1) (s := sh '' (QN ×ˢ QN))).mpr (hprod_G.mono_set him_sub)
    rwa [Set.preimage_image_eq _ sh.injective] at hpre
  have hfd_int : ∀ n, IntegrableOn (fun p : Vec3 × Vec3 => floorDiffInterp (1 / (M n : ℝ)) (g n) p.1 p.2) (QN ×ˢ QN) volume := fun n => by
    have hh : 0 < 1 / (M n : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr (hM_pos n))
    have h1d : Set.Finite ((fun t : ℝ => ⌊t / (1 / (M n : ℝ))⌋) '' Set.Icc (-(N : ℝ)) (N : ℝ)) :=
      (Set.finite_Icc ⌊(-(N : ℝ)) / (1 / (M n : ℝ))⌋ ⌊(N : ℝ) / (1 / (M n : ℝ))⌋).subset
        (by rintro _ ⟨t, ht, rfl⟩; exact ⟨Int.floor_mono (div_le_div_of_nonneg_right ht.1 hh.le), Int.floor_mono (div_le_div_of_nonneg_right ht.2 hh.le)⟩)
    have h3d : Set.Finite (floorIdx3 (1 / (M n : ℝ)) '' QN) :=
      (h1d.prod (h1d.prod h1d)).subset (by rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z.1, hz.1, rfl⟩, ⟨z.2.1, hz.2.1, rfl⟩, ⟨z.2.2, hz.2.2, rfl⟩⟩)
    have hfin2 : Set.Finite ((fun p : Vec3 × Vec3 => (floorIdx3 (1 / (M n : ℝ)) p.1, floorIdx3 (1 / (M n : ℝ)) p.2)) '' (QN ×ˢ QN)) :=
      (h3d.prod h3d).subset (by rintro _ ⟨p, hp, rfl⟩; exact ⟨⟨p.1, hp.1, rfl⟩, ⟨p.2, hp.2, rfl⟩⟩)
    have hsub2 : (fun p : Vec3 × Vec3 => ‖floorDiffInterp (1 / (M n : ℝ)) (g n) p.1 p.2‖) '' (QN ×ˢ QN) ⊆
        (fun q : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) => ‖g n (subZ3 q.1 q.2)‖) ''
          ((fun p : Vec3 × Vec3 => (floorIdx3 (1 / (M n : ℝ)) p.1, floorIdx3 (1 / (M n : ℝ)) p.2)) '' (QN ×ˢ QN)) := by
      rintro _ ⟨p, hp, rfl⟩; exact ⟨(floorIdx3 (1 / (M n : ℝ)) p.1, floorIdx3 (1 / (M n : ℝ)) p.2), ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨B, hB⟩ := ((hfin2.image (fun q => ‖g n (subZ3 q.1 q.2)‖)).subset hsub2).bddAbove
    have hm1 : Measurable (fun t : ℝ => ⌊t / (1 / (M n : ℝ))⌋) := Int.floor_mono.measurable.comp (measurable_id.div_const _)
    have hm3 : Measurable (floorIdx3 (1 / (M n : ℝ))) := (hm1.comp measurable_fst).prodMk
      ((hm1.comp (measurable_fst.comp measurable_snd)).prodMk (hm1.comp (measurable_snd.comp measurable_snd)))
    have hm : Measurable (fun p : Vec3 × Vec3 => floorDiffInterp (1 / (M n : ℝ)) (g n) p.1 p.2) :=
      (measurable_of_countable (f := fun q : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) => g n (subZ3 q.1 q.2))).comp
        ((hm3.comp measurable_fst).prodMk (hm3.comp measurable_snd))
    have hvol : volume (QN ×ˢ QN) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (cube3_volume_ne_top_b hN_pos.le) (cube3_volume_ne_top_b hN_pos.le)
    exact (integrableOn_const (C := B) (hs := hvol)).mono' hm.aestronglyMeasurable
      ((ae_restrict_mem (hQN_meas.prod hQN_meas)).mono fun p hp => hB ⟨p, hp, rfl⟩)
  have hpair4 := (sec4_pair4_L1_tendsto hN_pos (fun n => floorDiffInterp (1 / (M n : ℝ)) (g n))
    (fun x y => G (sub3 x y)) hfd_int hG_2var hfd_L1).1
  let I_lim : ℝ := (∫ p in QN ×ˢ QN, G (sub3 p.1 p.2)) ^ 2
  refine ⟨I_lim + 2, by positivity, ?_⟩
  filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hpair4 1 one_pos)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hn
  have hQ4_eq : volume.restrict Q4 =
      (volume.restrict QN).prod ((volume.restrict QN).prod ((volume.restrict QN).prod (volume.restrict QN))) := by
    dsimp [Q4]; rw [Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]; rfl
  have : IsFiniteMeasure (volume.restrict QN) := ⟨by rw [Measure.restrict_apply_univ]; exact (cube3_volume_ne_top_b hN_pos.le).lt_top⟩
  set μ2 : Measure (Vec3 × Vec3) := volume.restrict (QN ×ˢ QN)
  have hμ2_prod : μ2 = (volume.restrict QN).prod (volume.restrict QN) := by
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
  set μN := volume.restrict QN
  have hmp_e13 : MeasurePreserving e13 (volume.restrict Q4) (μ2.prod μ2) := by
    rw [hQ4_eq, hμ2_prod]
    have hswap23 : MeasurePreserving
        (fun x : Vec3 × Vec3 × Vec3 × Vec3 => (x.1, x.2.2.1, x.2.1, x.2.2.2))
        (μN.prod (μN.prod (μN.prod μN))) (μN.prod (μN.prod (μN.prod μN))) := by
      have hs1 : MeasurePreserving (fun p : Vec3 × (Vec3 × Vec3) => ((p.1, p.2.1), p.2.2))
          (μN.prod (μN.prod μN)) ((μN.prod μN).prod μN) := (measurePreserving_prodAssoc μN μN μN).symm
      have hs2 : MeasurePreserving (fun p : (Vec3 × Vec3) × Vec3 => ((p.1.2, p.1.1), p.2))
          ((μN.prod μN).prod μN) ((μN.prod μN).prod μN) := Measure.measurePreserving_swap.prod (MeasurePreserving.id μN)
      have hs3 : MeasurePreserving (fun p : (Vec3 × Vec3) × Vec3 => (p.1.1, (p.1.2, p.2)))
          ((μN.prod μN).prod μN) (μN.prod (μN.prod μN)) := measurePreserving_prodAssoc μN μN μN
      exact (MeasurePreserving.id μN).prod ((hs3.comp hs2).comp hs1)
    exact ((measurePreserving_prodAssoc μN μN (μN.prod μN)).symm).comp hswap23
  have hP_int : IntegrableOn (fun x : Vec3 × Vec3 × Vec3 × Vec3 =>
      floorDiffInterp (1 / (M n : ℝ)) (g n) x.1 x.2.2.1 * floorDiffInterp (1 / (M n : ℝ)) (g n) x.2.1 x.2.2.2) Q4 volume :=
    (hmp_e13.integrable_comp_emb e13.measurableEmbedding).mpr ((hfd_int n).mul_prod (hfd_int n))
  have hG4_int : IntegrableOn (fun x : Vec3 × Vec3 × Vec3 × Vec3 =>
      G (sub3 x.1 x.2.2.1) * G (sub3 x.2.1 x.2.2.2)) Q4 volume :=
    (hmp_e13.integrable_comp_emb e13.measurableEmbedding).mpr (hG_2var.mul_prod hG_2var)
  have hG4_eval : (∫ x in Q4, G (sub3 x.1 x.2.2.1) * G (sub3 x.2.1 x.2.2.2)) = I_lim := by
    have hc := hmp_e13.integral_comp e13.measurableEmbedding
      (fun q : (Vec3 × Vec3) × (Vec3 × Vec3) => G (sub3 q.1.1 q.1.2) * G (sub3 q.2.1 q.2.2))
    change (∫ x,
      (fun q : (Vec3 × Vec3) × (Vec3 × Vec3) => G (sub3 q.1.1 q.1.2) * G (sub3 q.2.1 q.2.2)) (e13 x) ∂(volume.restrict Q4)) = I_lim
    rw [hc, integral_prod_mul (f := fun p : Vec3 × Vec3 => G (sub3 p.1 p.2))
      (g := fun p : Vec3 × Vec3 => G (sub3 p.1 p.2))]
    dsimp only [I_lim, μ2]; ring
  have hsubZ3_cancel : ∀ a b c : ℤ × ℤ × ℤ, subZ3 (subZ3 a c) (subZ3 b c) = subZ3 a b := by
    intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩; unfold subZ3; ext <;> dsimp only <;> ring
  have hD_int_Q4 : IntegrableOn (floorD4Cont (1 / (M n : ℝ)) (D_diff n)) Q4 volume := by
    have hm1 : Measurable (fun t : ℝ => ⌊t / (1 / (M n : ℝ))⌋) := Int.floor_mono.measurable.comp (measurable_id.div_const _)
    have hm3 : Measurable (floorIdx3 (1 / (M n : ℝ))) := (hm1.comp measurable_fst).prodMk
      ((hm1.comp (measurable_fst.comp measurable_snd)).prodMk (hm1.comp (measurable_snd.comp measurable_snd)))
    have hm4 : Measurable (floorD4Cont (1 / (M n : ℝ)) (D_diff n)) :=
      (measurable_of_countable (f := fun q : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) =>
        D_diff n (subZ3 q.1 q.2.2.2, subZ3 q.2.1 q.2.2.2, subZ3 q.2.2.1 q.2.2.2))).comp
        ((hm3.comp measurable_fst).prodMk (((hm3.comp (measurable_fst.comp measurable_snd)).prodMk
          ((hm3.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
            (hm3.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))
    refine hP_int.mono' hm4.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hDx : 0 ≤ floorD4Cont (1 / (M n : ℝ)) (D_diff n) x := hDn_nn n _
    rw [Real.norm_of_nonneg hDx]
    have h := hhuang25_1 n (subZ3 (floorIdx3 (1 / (M n : ℝ)) x.1) (floorIdx3 (1 / (M n : ℝ)) x.2.2.2))
      (subZ3 (floorIdx3 (1 / (M n : ℝ)) x.2.1) (floorIdx3 (1 / (M n : ℝ)) x.2.2.2))
      (subZ3 (floorIdx3 (1 / (M n : ℝ)) x.2.2.1) (floorIdx3 (1 / (M n : ℝ)) x.2.2.2))
    rw [hsubZ3_cancel] at h; exact h
  have h1 : (∫ x in Q4, floorD4Cont (1 / (M n : ℝ)) (D_diff n) x ∂volume) ≤
      ∫ x in Q4, floorDiffInterp (1 / (M n : ℝ)) (g n) x.1 x.2.2.1 * floorDiffInterp (1 / (M n : ℝ)) (g n) x.2.1 x.2.2.2 :=
    setIntegral_mono_on hD_int_Q4 hP_int hQ4_meas fun x _ => by
      have h := hhuang25_1 n (subZ3 (floorIdx3 (1 / (M n : ℝ)) x.1) (floorIdx3 (1 / (M n : ℝ)) x.2.2.2))
        (subZ3 (floorIdx3 (1 / (M n : ℝ)) x.2.1) (floorIdx3 (1 / (M n : ℝ)) x.2.2.2))
        (subZ3 (floorIdx3 (1 / (M n : ℝ)) x.2.2.1) (floorIdx3 (1 / (M n : ℝ)) x.2.2.2))
      rw [hsubZ3_cancel] at h; exact h
  have h2 : (∫ x in Q4, floorDiffInterp (1 / (M n : ℝ)) (g n) x.1 x.2.2.1 * floorDiffInterp (1 / (M n : ℝ)) (g n) x.2.1 x.2.2.2) -
      (∫ x in Q4, G (sub3 x.1 x.2.2.1) * G (sub3 x.2.1 x.2.2.2)) ≤
      ∫ x in Q4, |floorDiffInterp (1 / (M n : ℝ)) (g n) x.1 x.2.2.1 * floorDiffInterp (1 / (M n : ℝ)) (g n) x.2.1 x.2.2.2 -
        G (sub3 x.1 x.2.2.1) * G (sub3 x.2.1 x.2.2.2)| := by
    rw [← integral_sub hP_int hG4_int]
    exact le_trans (le_abs_self _) abs_integral_le_integral_abs
  linarith [hG4_eval]

/-- Helper: rewrite the sampled iterated integral over `cube3 N` as a single `Q4` integral against `floorD4Cont`. -/
private lemma sec4_sampled_iter_eq_Q4
    {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (D_diff : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → ℝ)
    (f : Fin 4 → Vec3 → ℝ) :
    let QN : Set Vec3 := cube3 (N : ℝ)
    let Q4 : Set (Vec3 × Vec3 × Vec3 × Vec3) := QN ×ˢ (QN ×ˢ (QN ×ˢ QN))
    let idx := meshCellIdx (N : ℝ) (N * M) (Nat.mul_pos hN hM)
    let Φ_n : Vec3 × Vec3 × Vec3 × Vec3 → ℝ := fun x =>
      f 0 (meshCellOrigin (N : ℝ) (N * M) (idx x.1)) *
      f 1 (meshCellOrigin (N : ℝ) (N * M) (idx x.2.1)) *
      f 2 (meshCellOrigin (N : ℝ) (N * M) (idx x.2.2.1)) *
      f 3 (meshCellOrigin (N : ℝ) (N * M) (idx x.2.2.2))
    (∫ x4 in QN, ∫ u in QN ×ˢ (QN ×ˢ QN),
      meshD4OfDiff D_diff ![idx u.1, idx u.2.1, idx u.2.2, idx x4] *
        (f 0 (meshCellOrigin (N : ℝ) (N * M) (idx u.1)) *
         f 1 (meshCellOrigin (N : ℝ) (N * M) (idx u.2.1)) *
         f 2 (meshCellOrigin (N : ℝ) (N * M) (idx u.2.2)) *
         f 3 (meshCellOrigin (N : ℝ) (N * M) (idx x4)))) =
    ∫ x in Q4, Φ_n x * floorD4Cont (1 / (M : ℝ)) D_diff x ∂volume := by
  intro QN Q4 idx Φ_n
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNM_pos : 0 < N * M := Nat.mul_pos hN hM
  have hvol_prod : ∀ {α β : Type} [MeasureSpace α] [MeasureSpace β]
      [SFinite (volume : Measure α)] [SFinite (volume : Measure β)] {A : Set α} {B : Set β},
      volume A ≠ ⊤ → volume B ≠ ⊤ → volume (A ×ˢ B) ≠ ⊤ := fun hA hB => by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_ne_top hA hB
  have hvol4 : volume Q4 ≠ ⊤ :=
    hvol_prod (cube3_volume_ne_top_b hN_pos.le)
      (hvol_prod (cube3_volume_ne_top_b hN_pos.le)
        (hvol_prod (cube3_volume_ne_top_b hN_pos.le) (cube3_volume_ne_top_b hN_pos.le)))
  have hQ4_eq : volume.restrict Q4 =
      (volume.restrict QN).prod ((volume.restrict QN).prod ((volume.restrict QN).prod (volume.restrict QN))) := by
    dsimp [Q4]; rw [Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]; rfl
  have : IsFiniteMeasure (volume.restrict QN) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (cube3_volume_ne_top_b hN_pos.le).lt_top⟩
  let rot : Vec3 × (Vec3 × Vec3 × Vec3) ≃ᵐ Vec3 × Vec3 × Vec3 × Vec3 :=
    { toFun := fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1)
      invFun := fun x => (x.2.2.2, (x.1, x.2.1, x.2.2.1))
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl
      measurable_toFun := by
        change Measurable (fun p : Vec3 × (Vec3 × Vec3 × Vec3) => (p.2.1, p.2.2.1, p.2.2.2, p.1)); fun_prop
      measurable_invFun := by
        change Measurable (fun x : Vec3 × Vec3 × Vec3 × Vec3 => (x.2.2.2, (x.1, x.2.1, x.2.2.1))); fun_prop }
  set μN := volume.restrict QN
  have hmp_rot : MeasurePreserving rot (μN.prod (μN.prod (μN.prod μN))) (volume.restrict Q4) := by
    rw [hQ4_eq]
    have h1 : MeasurePreserving (fun p : Vec3 × (Vec3 × Vec3 × Vec3) => ((p.2.1, p.2.2.1, p.2.2.2), p.1))
        (μN.prod (μN.prod (μN.prod μN))) ((μN.prod (μN.prod μN)).prod μN) := Measure.measurePreserving_swap
    have h2 : MeasurePreserving (fun q : (Vec3 × Vec3 × Vec3) × Vec3 => (q.1.1, ((q.1.2.1, q.1.2.2), q.2)))
        ((μN.prod (μN.prod μN)).prod μN) (μN.prod ((μN.prod μN).prod μN)) :=
      measurePreserving_prodAssoc μN (μN.prod μN) μN
    have h3 : MeasurePreserving (fun r : Vec3 × ((Vec3 × Vec3) × Vec3) => (r.1, (r.2.1.1, (r.2.1.2, r.2.2))))
        (μN.prod ((μN.prod μN).prod μN)) (μN.prod (μN.prod (μN.prod μN))) :=
      (MeasurePreserving.id μN).prod (measurePreserving_prodAssoc μN μN μN)
    exact (h3.comp (h2.comp h1))
  have hm_idx : Measurable idx := by
    have hm1 : Measurable (meshIdx1 (N : ℝ) (N * M) hNM_pos) := by
      unfold meshIdx1
      have hfl : Measurable (fun t : ℝ => ⌊(t + (N : ℝ)) / ((N : ℝ) / ((N * M : ℕ) : ℝ))⌋) :=
        Int.floor_mono.measurable.comp ((measurable_id.add measurable_const).div_const _)
      exact (measurable_of_countable (f := fun z : ℤ =>
        (⟨min (2 * (N * M) - 1) (Int.toNat z), by omega⟩ : Fin (2 * (N * M))))).comp hfl
    exact (hm1.comp measurable_fst).prodMk ((hm1.comp (measurable_fst.comp measurable_snd)).prodMk
      (hm1.comp (measurable_snd.comp measurable_snd)))
  have hFn_int : Integrable (fun x : Vec3 × Vec3 × Vec3 × Vec3 =>
      meshD4OfDiff D_diff ![idx x.1, idx x.2.1, idx x.2.2.1, idx x.2.2.2] * Φ_n x) (volume.restrict Q4) := by
    let Ψ : MeshCell (N * M) × MeshCell (N * M) × MeshCell (N * M) × MeshCell (N * M) → ℝ := fun q =>
      meshD4OfDiff D_diff ![q.1, q.2.1, q.2.2.1, q.2.2.2] *
        (f 0 (meshCellOrigin (N : ℝ) (N * M) q.1) * f 1 (meshCellOrigin (N : ℝ) (N * M) q.2.1) *
         f 2 (meshCellOrigin (N : ℝ) (N * M) q.2.2.1) * f 3 (meshCellOrigin (N : ℝ) (N * M) q.2.2.2))
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ q, ‖Ψ q‖ ≤ B :=
      ⟨∑ q, ‖Ψ q‖, fun q => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ q)⟩
    have hm : Measurable (fun x : Vec3 × Vec3 × Vec3 × Vec3 => Ψ (idx x.1, idx x.2.1, idx x.2.2.1, idx x.2.2.2)) :=
      (measurable_of_countable (f := Ψ)).comp ((hm_idx.comp measurable_fst).prodMk
        (((hm_idx.comp (measurable_fst.comp measurable_snd)).prodMk
          ((hm_idx.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
            (hm_idx.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))
    exact (integrableOn_const (C := B) (hs := hvol4)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun x => hB (idx x.1, idx x.2.1, idx x.2.2.1, idx x.2.2.2))
  have hrot_int := (hmp_rot.integrable_comp_emb rot.measurableEmbedding).mpr hFn_int
  have hprod_rest : volume.restrict (QN ×ˢ (QN ×ˢ QN)) = μN.prod (μN.prod μN) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]; rfl
  have h1 : (∫ x4 in QN, ∫ u in QN ×ˢ (QN ×ˢ QN),
        meshD4OfDiff D_diff ![idx u.1, idx u.2.1, idx u.2.2, idx x4] *
          (f 0 (meshCellOrigin (N : ℝ) (N * M) (idx u.1)) *
           f 1 (meshCellOrigin (N : ℝ) (N * M) (idx u.2.1)) *
           f 2 (meshCellOrigin (N : ℝ) (N * M) (idx u.2.2)) *
           f 3 (meshCellOrigin (N : ℝ) (N * M) (idx x4)))) =
      ∫ x in Q4, meshD4OfDiff D_diff ![idx x.1, idx x.2.1, idx x.2.2.1, idx x.2.2.2] * Φ_n x := by
    simp_rw [hprod_rest]
    change (∫ x4, (∫ u,
      ((fun x : Vec3 × Vec3 × Vec3 × Vec3 =>
        meshD4OfDiff D_diff ![idx x.1, idx x.2.1, idx x.2.2.1, idx x.2.2.2] * Φ_n x) ∘ rot) (x4, u) ∂(μN.prod (μN.prod μN))) ∂μN) = _
    rw [← integral_prod _ hrot_int]
    exact hmp_rot.integral_comp rot.measurableEmbedding
      (fun x : Vec3 × Vec3 × Vec3 × Vec3 => meshD4OfDiff D_diff ![idx x.1, idx x.2.1, idx x.2.2.1, idx x.2.2.2] * Φ_n x)
  rw [h1]
  have hae1 := meshCellIdx_sub_ae_eq_floorIdx3 hN hM
  have hq1 : ∀ᵐ x ∂(volume.restrict Q4),
      meshCellToZ3 (idx x.1) = ((floorIdx3 (1 / (M : ℝ)) x.1).1 + ((N * M : ℕ) : ℤ),
        (floorIdx3 (1 / (M : ℝ)) x.1).2.1 + ((N * M : ℕ) : ℤ),
        (floorIdx3 (1 / (M : ℝ)) x.1).2.2 + ((N * M : ℕ) : ℤ)) := by
    rw [hQ4_eq]; exact Measure.quasiMeasurePreserving_fst.ae hae1
  have hq2 : ∀ᵐ x ∂(volume.restrict Q4),
      meshCellToZ3 (idx x.2.1) = ((floorIdx3 (1 / (M : ℝ)) x.2.1).1 + ((N * M : ℕ) : ℤ),
        (floorIdx3 (1 / (M : ℝ)) x.2.1).2.1 + ((N * M : ℕ) : ℤ),
        (floorIdx3 (1 / (M : ℝ)) x.2.1).2.2 + ((N * M : ℕ) : ℤ)) := by
    rw [hQ4_eq]; exact (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae hae1
  have hq3 : ∀ᵐ x ∂(volume.restrict Q4),
      meshCellToZ3 (idx x.2.2.1) = ((floorIdx3 (1 / (M : ℝ)) x.2.2.1).1 + ((N * M : ℕ) : ℤ),
        (floorIdx3 (1 / (M : ℝ)) x.2.2.1).2.1 + ((N * M : ℕ) : ℤ),
        (floorIdx3 (1 / (M : ℝ)) x.2.2.1).2.2 + ((N * M : ℕ) : ℤ)) := by
    rw [hQ4_eq]
    exact (Measure.quasiMeasurePreserving_fst.comp (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)).ae hae1
  have hq4 : ∀ᵐ x ∂(volume.restrict Q4),
      meshCellToZ3 (idx x.2.2.2) = ((floorIdx3 (1 / (M : ℝ)) x.2.2.2).1 + ((N * M : ℕ) : ℤ),
        (floorIdx3 (1 / (M : ℝ)) x.2.2.2).2.1 + ((N * M : ℕ) : ℤ),
        (floorIdx3 (1 / (M : ℝ)) x.2.2.2).2.2 + ((N * M : ℕ) : ℤ)) := by
    rw [hQ4_eq]
    exact (Measure.quasiMeasurePreserving_snd.comp (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)).ae hae1
  refine integral_congr_ae ?_
  filter_upwards [hq1, hq2, hq3, hq4] with x h1 h2 h3 h4
  have hcancel : ∀ a b : ℤ × ℤ × ℤ, ∀ c : ℤ,
      subZ3 (a.1 + c, a.2.1 + c, a.2.2 + c) (b.1 + c, b.2.1 + c, b.2.2 + c) = subZ3 a b := fun a b c => by
    unfold subZ3; ext <;> dsimp only <;> ring
  unfold meshD4OfDiff floorD4Cont
  change D_diff (subZ3 (meshCellToZ3 (idx x.1)) (meshCellToZ3 (idx x.2.2.2)),
      subZ3 (meshCellToZ3 (idx x.2.1)) (meshCellToZ3 (idx x.2.2.2)),
      subZ3 (meshCellToZ3 (idx x.2.2.1)) (meshCellToZ3 (idx x.2.2.2))) * Φ_n x = _
  rw [h1, h2, h3, h4, hcancel, hcancel, hcancel, mul_comm]

/-- Helper for `sec4_close_group6_and_7_unified`: sampled cell-origin 4-point product convergence
from `hD4_weak` + `μ_D = volume.withDensity (ofReal ∘ D_dens)` + `hhuang25_1`. -/
private theorem sec4_sampled_prod4_tendsto
    {N : ℕ} (hN : 0 < N)
    (G : Vec3 → ℝ) (hG_loc : ∀ R : ℝ, 0 < R → IntegrableOn G (cube3 R) volume)
    (μ_D : Measure (Vec3 × Vec3 × Vec3))
    (M : ℕ → ℕ) (hM_pos : ∀ n, 0 < M n) (hM_top : Tendsto M atTop atTop)
    (g : ℕ → (ℤ × ℤ × ℤ) → ℝ)
    (D_diff : ℕ → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → ℝ)
    (hDn_nn : ∀ n x, 0 ≤ D_diff n x)
    (hhuang25_1 : ∀ n a b c, D_diff n (a, b, c) ≤ g n (subZ3 a c) * g n b)
    (hcent_int : ∀ R : ℝ, 0 < R → ∀ n, IntegrableOn (centeredMeshInterp1 1 (M n) (g n)) (cube3 R) volume)
    (hcent_L1 : ∀ R : ℝ, 0 < R → Tendsto (fun n => ∫ z in cube3 R, |centeredMeshInterp1 1 (M n) (g n) z - G z|) atTop (nhds 0))
    (hμD_eq : μ_D = volume.withDensity (fun u => ENNReal.ofReal (μ_D.rnDeriv volume u).toReal))
    (hD4_weak : ∀ Φ : Vec3 × Vec3 × Vec3 × Vec3 → ℝ,
      Continuous Φ → HasCompactSupport Φ → (∀ x, 0 ≤ Φ x) →
      Tendsto (fun n => ∫ x, Φ x * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x ∂volume) atTop
        (nhds (∫ x4 : Vec3, ∫ u : Vec3 × Vec3 × Vec3,
          Φ (add3 u.1 x4, add3 u.2.1 x4, add3 u.2.2 x4, x4) ∂μ_D))) :
    let D_dens : Vec3 × Vec3 × Vec3 → ℝ := fun u => (μ_D.rnDeriv volume u).toReal
    ∀ f : Fin 4 → Vec3 → ℝ, (∀ i, Continuous (f i)) → (∀ i x, 0 ≤ f i x) →
      (∀ i x, x ∉ cube3 (N : ℝ) → f i x = 0) →
      Tendsto (fun n =>
        let idx := meshCellIdx (N : ℝ) (N * M n) (Nat.mul_pos hN (hM_pos n))
        ∫ x4 in cube3 (N : ℝ), ∫ u in cube3 (N : ℝ) ×ˢ (cube3 (N : ℝ) ×ˢ cube3 (N : ℝ)),
          meshD4OfDiff (D_diff n) ![idx u.1, idx u.2.1, idx u.2.2, idx x4] *
            (f 0 (meshCellOrigin (N : ℝ) (N * M n) (idx u.1)) *
             f 1 (meshCellOrigin (N : ℝ) (N * M n) (idx u.2.1)) *
             f 2 (meshCellOrigin (N : ℝ) (N * M n) (idx u.2.2)) *
             f 3 (meshCellOrigin (N : ℝ) (N * M n) (idx x4))))
        atTop (nhds (∫ x4 in cube3 (N : ℝ), ∫ u in cube3 (N : ℝ) ×ˢ (cube3 (N : ℝ) ×ˢ cube3 (N : ℝ)),
          D_dens (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4) *
            (f 0 u.1 * f 1 u.2.1 * f 2 u.2.2 * f 3 x4))) := by
  intro D_dens f hf_c hf_nn hf_s
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNM_pos : ∀ n, 0 < N * M n := fun n => Nat.mul_pos hN (hM_pos n)
  let QN : Set Vec3 := cube3 (N : ℝ)
  let Q4 : Set (Vec3 × Vec3 × Vec3 × Vec3) := QN ×ˢ (QN ×ˢ (QN ×ˢ QN))
  have hQN_compact : IsCompact QN := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hQN_meas : MeasurableSet QN := cube3_measurableSet_b (N : ℝ)
  have hQ4_meas : MeasurableSet Q4 := hQN_meas.prod (hQN_meas.prod (hQN_meas.prod hQN_meas))
  have hvol_prod : ∀ {α β : Type} [MeasureSpace α] [MeasureSpace β]
      [SFinite (volume : Measure α)] [SFinite (volume : Measure β)] {A : Set α} {B : Set β},
      volume A ≠ ⊤ → volume B ≠ ⊤ → volume (A ×ˢ B) ≠ ⊤ := fun hA hB => by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_ne_top hA hB
  have hvol4 : volume Q4 ≠ ⊤ :=
    hvol_prod (cube3_volume_ne_top_b hN_pos.le)
      (hvol_prod (cube3_volume_ne_top_b hN_pos.le)
        (hvol_prod (cube3_volume_ne_top_b hN_pos.le) (cube3_volume_ne_top_b hN_pos.le)))
  let Φ : Vec3 × Vec3 × Vec3 × Vec3 → ℝ := fun x => f 0 x.1 * f 1 x.2.1 * f 2 x.2.2.1 * f 3 x.2.2.2
  have hΦ_cont : Continuous Φ :=
    (((hf_c 0).comp continuous_fst).mul ((hf_c 1).comp (continuous_fst.comp continuous_snd))).mul
      (((hf_c 2).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).mul
        ((hf_c 3).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))) |>.congr (fun _ => by dsimp [Φ]; ring)
  have hΦ_nn : ∀ x, 0 ≤ Φ x := fun x => mul_nonneg (mul_nonneg (mul_nonneg (hf_nn 0 _) (hf_nn 1 _)) (hf_nn 2 _)) (hf_nn 3 _)
  have hΦ_zero : ∀ x, x ∉ Q4 → Φ x = 0 := fun x hx => by
    have hnot : x.1 ∉ QN ∨ x.2.1 ∉ QN ∨ x.2.2.1 ∉ QN ∨ x.2.2.2 ∉ QN := by
      by_contra h; push Not at h; exact hx ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    rcases hnot with h | h | h | h
    · simp [Φ, hf_s 0 _ h]
    · simp [Φ, hf_s 1 _ h]
    · simp [Φ, hf_s 2 _ h]
    · simp [Φ, hf_s 3 _ h]
  have hΦ_supp : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact (hQN_compact.prod (hQN_compact.prod (hQN_compact.prod hQN_compact)))
      (fun x hx => by by_contra h; exact hx (hΦ_zero x h))
  -- (a) Target integral equals `hD4_weak` limit via `hμD_eq`
  have hlim_eq : (∫ x4 : Vec3, ∫ u : Vec3 × Vec3 × Vec3,
      Φ (add3 u.1 x4, add3 u.2.1 x4, add3 u.2.2 x4, x4) ∂μ_D) =
      ∫ x4 in QN, ∫ u in QN ×ˢ (QN ×ˢ QN),
        D_dens (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4) *
          (f 0 u.1 * f 1 u.2.1 * f 2 u.2.2 * f 3 x4) := by
    have hwith : ∀ x4 : Vec3, (∫ u : Vec3 × Vec3 × Vec3,
        Φ (add3 u.1 x4, add3 u.2.1 x4, add3 u.2.2 x4, x4) ∂μ_D) =
        ∫ u : Vec3 × Vec3 × Vec3,
          D_dens u * Φ (add3 u.1 x4, add3 u.2.1 x4, add3 u.2.2 x4, x4) ∂volume := fun x4 => by
      conv_lhs => rw [hμD_eq]
      rw [integral_withDensity_eq_integral_toReal_smul
        (Measure.measurable_rnDeriv μ_D volume).ennreal_toReal.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, smul_eq_mul]
    simp_rw [hwith]
    have hshift_x4 : ∀ x4 : Vec3, (∫ u : Vec3 × Vec3 × Vec3,
        D_dens u * Φ (add3 u.1 x4, add3 u.2.1 x4, add3 u.2.2 x4, x4) ∂volume) =
        ∫ u : Vec3 × Vec3 × Vec3,
          D_dens (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4) * Φ (u.1, u.2.1, u.2.2, x4) ∂volume := fun x4 => by
      let sh : (Vec3 × Vec3 × Vec3) ≃ᵐ (Vec3 × Vec3 × Vec3) :=
        { toFun := fun u => (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4)
          invFun := fun u => (add3 u.1 x4, add3 u.2.1 x4, add3 u.2.2 x4)
          left_inv := fun ⟨a, b, c⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
          right_inv := fun ⟨a, b, c⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
          measurable_toFun := by
            change Measurable (fun u : Vec3 × Vec3 × Vec3 =>
              ((u.1.1 - x4.1, u.1.2.1 - x4.2.1, u.1.2.2 - x4.2.2),
               (u.2.1.1 - x4.1, u.2.1.2.1 - x4.2.1, u.2.1.2.2 - x4.2.2),
               (u.2.2.1 - x4.1, u.2.2.2.1 - x4.2.1, u.2.2.2.2 - x4.2.2))); fun_prop
          measurable_invFun := by
            change Measurable (fun u : Vec3 × Vec3 × Vec3 =>
              ((u.1.1 + x4.1, u.1.2.1 + x4.2.1, u.1.2.2 + x4.2.2),
               (u.2.1.1 + x4.1, u.2.1.2.1 + x4.2.1, u.2.1.2.2 + x4.2.2),
               (u.2.2.1 + x4.1, u.2.2.2.1 + x4.2.1, u.2.2.2.2 + x4.2.2))); fun_prop }
      have hmp_sub : MeasurePreserving (fun v : Vec3 => sub3 v x4) volume volume := by
        have h1 := measurePreserving_sub_right (volume : Measure ℝ) x4.1
        have h2 := measurePreserving_sub_right (volume : Measure ℝ) x4.2.1
        have h3 := measurePreserving_sub_right (volume : Measure ℝ) x4.2.2
        have hp : MeasurePreserving (Prod.map (fun a : ℝ => a - x4.1)
            (Prod.map (fun a : ℝ => a - x4.2.1) (fun a : ℝ => a - x4.2.2))) volume volume := by
          simpa only [Measure.volume_eq_prod] using h1.prod (h2.prod h3)
        have heq : (fun v : Vec3 => sub3 v x4) =
            Prod.map (fun a : ℝ => a - x4.1) (Prod.map (fun a : ℝ => a - x4.2.1) (fun a : ℝ => a - x4.2.2)) := by
          ext ⟨_, _, _⟩ <;> rfl
        rwa [heq]
      have hmp_sh : MeasurePreserving sh volume volume := by
        have hp : MeasurePreserving (Prod.map (fun v : Vec3 => sub3 v x4)
            (Prod.map (fun v : Vec3 => sub3 v x4) (fun v : Vec3 => sub3 v x4))) volume volume := by
          simpa only [Measure.volume_eq_prod] using hmp_sub.prod (hmp_sub.prod hmp_sub)
        have heq : (sh : Vec3 × Vec3 × Vec3 → Vec3 × Vec3 × Vec3) =
            Prod.map (fun v : Vec3 => sub3 v x4) (Prod.map (fun v : Vec3 => sub3 v x4) (fun v : Vec3 => sub3 v x4)) := by
          ext ⟨_, _, _⟩ <;> rfl
        rwa [heq]
      have hcomp := hmp_sh.integral_comp sh.measurableEmbedding
        (fun u : Vec3 × Vec3 × Vec3 => D_dens u * Φ (add3 u.1 x4, add3 u.2.1 x4, add3 u.2.2 x4, x4))
      rw [← hcomp]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      have hadd_sub : ∀ a : Vec3, add3 (sub3 a x4) x4 = a := fun a => by
        unfold add3 sub3; ext <;> dsimp only <;> ring
      dsimp only [sh, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [hadd_sub, hadd_sub, hadd_sub]
    simp_rw [hshift_x4]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := QN) (fun x4 hx4 => by
      have hz : ∀ u : Vec3 × Vec3 × Vec3, Φ (u.1, u.2.1, u.2.2, x4) = 0 := fun u => by simp [Φ, hf_s 3 _ hx4]
      simp [hz])]
    refine setIntegral_congr_fun hQN_meas fun x4 _ => ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := QN ×ˢ (QN ×ˢ QN)) (fun u hu => by
      have hnot : u.1 ∉ QN ∨ u.2.1 ∉ QN ∨ u.2.2 ∉ QN := by
        by_contra h; push Not at h; exact hu ⟨h.1, h.2.1, h.2.2⟩
      have hz : Φ (u.1, u.2.1, u.2.2, x4) = 0 := by
        rcases hnot with h | h | h
        · simp [Φ, hf_s 0 _ h]
        · simp [Φ, hf_s 1 _ h]
        · simp [Φ, hf_s 2 _ h]
      simp [hz])]
  -- (b) Bound `∫_{Q4} floorD4Cont` uniformly via `sec4_D4_cube_bound`
  have hD4_int_bound := sec4_D4_cube_bound hN G hG_loc M hM_pos hM_top g D_diff hDn_nn hhuang25_1 hcent_int hcent_L1
  -- (c) Uniform continuity of `Φ_n - Φ` on `Q4` -> sampled integral has same limit as `hD4_weak Φ`
  have hweak_Φ := hD4_weak Φ hΦ_cont hΦ_supp hΦ_nn
  rw [hlim_eq] at hweak_Φ
  have hΦ_uc : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Q4,
      let idx := meshCellIdx (N : ℝ) (N * M n) (hNM_pos n)
      let orig := fun z => meshCellOrigin (N : ℝ) (N * M n) (idx z)
      |f 0 (orig x.1) * f 1 (orig x.2.1) * f 2 (orig x.2.2.1) * f 3 (orig x.2.2.2) - Φ x| < ε := by
    intro ε hε
    have huc : UniformContinuous Φ := hΦ_supp.uniformContinuous_of_continuous hΦ_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc ε hε
    have ht : Tendsto (fun n => 1 / (M n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hM_top)
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht δ hδ_pos)] with n hn x hx
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos zero_lt_one (Nat.cast_pos.mpr (hM_pos n)))] at hn
    have hstep : (N : ℝ) / ((N * M n : ℕ) : ℝ) = 1 / (M n : ℝ) := by
      push_cast; field_simp [hN_pos.ne', (Nat.cast_pos.mpr (hM_pos n)).ne']
    have hd1 : ∀ z ∈ QN, dist (meshCellOrigin (N : ℝ) (N * M n) (meshCellIdx (N : ℝ) (N * M n) (hNM_pos n) z)) z ≤ 1 / (M n : ℝ) := by
      intro z hz
      have h1d : ∀ (t : ℝ), t ∈ Set.Icc (-(N : ℝ)) (N : ℝ) →
          |(-(N : ℝ) + ((meshIdx1 (N : ℝ) (N * M n) (hNM_pos n) t).1 : ℝ) * ((N : ℝ) / ((N * M n : ℕ) : ℝ))) - t| ≤
            1 / (M n : ℝ) := by
        intro t ht
        rw [hstep]
        have hh : 0 < 1 / (M n : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr (hM_pos n))
        by_cases ht_lt : t < (N : ℝ)
        · have heq := meshIdx1_eq_floor_add_shift hN (hM_pos n) ⟨ht.1, ht_lt⟩
          have hcast : ((meshIdx1 (N : ℝ) (N * M n) (hNM_pos n) t).1 : ℝ) =
              (⌊t / (1 / (M n : ℝ))⌋ : ℝ) + ((N * M n : ℕ) : ℝ) := by exact_mod_cast heq
          rw [hcast]
          have hNM_mul : ((N * M n : ℕ) : ℝ) * (1 / (M n : ℝ)) = (N : ℝ) := by
            push_cast; field_simp [(Nat.cast_pos.mpr (hM_pos n)).ne']
          have hsimp : -(N : ℝ) + ((⌊t / (1 / (M n : ℝ))⌋ : ℝ) + ((N * M n : ℕ) : ℝ)) * (1 / (M n : ℝ)) - t =
              (⌊t / (1 / (M n : ℝ))⌋ : ℝ) * (1 / (M n : ℝ)) - t := by linarith [hNM_mul]
          rw [hsimp]
          have hlo : (⌊t / (1 / (M n : ℝ))⌋ : ℝ) * (1 / (M n : ℝ)) ≤ t := (le_div_iff₀ hh).mp (Int.floor_le _)
          have hhi : t < ((⌊t / (1 / (M n : ℝ))⌋ : ℝ) + 1) * (1 / (M n : ℝ)) := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
          rw [abs_of_nonpos (by linarith)]; linarith
        · have ht_eq : t = (N : ℝ) := le_antisymm ht.2 (not_lt.mp ht_lt)
          subst ht_eq
          have hdiv2 : ((N : ℝ) + (N : ℝ)) / ((N : ℝ) / ((N * M n : ℕ) : ℝ)) = ((2 * (N * M n) : ℤ) : ℝ) := by
            rw [hstep]; push_cast; field_simp [(Nat.cast_pos.mpr (hM_pos n)).ne']; ring
          have hfl : ⌊((N : ℝ) + (N : ℝ)) / ((N : ℝ) / ((N * M n : ℕ) : ℝ))⌋ = (2 * (N * M n) : ℤ) := by
            rw [hdiv2, Int.floor_intCast]
          have hidx_v : (meshIdx1 (N : ℝ) (N * M n) (hNM_pos n) (N : ℝ)).1 = 2 * (N * M n) - 1 := by
            simp only [meshIdx1, hfl]
            have : (2 * (N * M n) : ℤ).toNat = 2 * (N * M n) := by omega
            rw [this]; omega
          rw [hidx_v]
          have hge1 : 1 ≤ 2 * (N * M n) := by have := hNM_pos n; omega
          rw [Nat.cast_sub hge1]; push_cast
          have hval : -(N : ℝ) + (2 * ((N : ℝ) * (M n : ℝ)) - 1) * (1 / (M n : ℝ)) - (N : ℝ) = -(1 / (M n : ℝ)) := by
            field_simp [(Nat.cast_pos.mpr (hM_pos n)).ne']; ring
          rw [hval, abs_neg, abs_of_pos hh]
      rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff]
      exact ⟨by rw [Real.dist_eq]; exact h1d z.1 hz.1,
             by rw [Real.dist_eq]; exact h1d z.2.1 hz.2.1,
             by rw [Real.dist_eq]; exact h1d z.2.2 hz.2.2⟩
    have hd4 : dist (meshCellOrigin (N : ℝ) (N * M n) (meshCellIdx (N : ℝ) (N * M n) (hNM_pos n) x.1),
        meshCellOrigin (N : ℝ) (N * M n) (meshCellIdx (N : ℝ) (N * M n) (hNM_pos n) x.2.1),
        meshCellOrigin (N : ℝ) (N * M n) (meshCellIdx (N : ℝ) (N * M n) (hNM_pos n) x.2.2.1),
        meshCellOrigin (N : ℝ) (N * M n) (meshCellIdx (N : ℝ) (N * M n) (hNM_pos n) x.2.2.2)) x < δ := by
      exact max_lt (lt_of_le_of_lt (hd1 x.1 hx.1) hn)
        (max_lt (lt_of_le_of_lt (hd1 x.2.1 hx.2.1) hn)
          (max_lt (lt_of_le_of_lt (hd1 x.2.2.1 hx.2.2.1) hn) (lt_of_le_of_lt (hd1 x.2.2.2 hx.2.2.2) hn)))
    simpa only [Real.dist_eq, Φ] using hδ hd4
  have hdiff_zero : Tendsto (fun n =>
      (let idx := meshCellIdx (N : ℝ) (N * M n) (hNM_pos n)
       ∫ x4 in QN, ∫ u in QN ×ˢ (QN ×ˢ QN),
         meshD4OfDiff (D_diff n) ![idx u.1, idx u.2.1, idx u.2.2, idx x4] *
           (f 0 (meshCellOrigin (N : ℝ) (N * M n) (idx u.1)) *
            f 1 (meshCellOrigin (N : ℝ) (N * M n) (idx u.2.1)) *
            f 2 (meshCellOrigin (N : ℝ) (N * M n) (idx u.2.2)) *
            f 3 (meshCellOrigin (N : ℝ) (N * M n) (idx x4)))) -
      (∫ x, Φ x * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x ∂volume)) atTop (nhds 0) := by
    obtain ⟨C_D4, hCD4_pos, hD4_bd⟩ := hD4_int_bound
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [← Filter.eventually_atTop]
    filter_upwards [hD4_bd, hΦ_uc (ε / (2 * C_D4)) (by positivity)] with n hn_D4 hn_uc
    dsimp only
    set idx := meshCellIdx (N : ℝ) (N * M n) (hNM_pos n)
    let Φ_n : Vec3 × Vec3 × Vec3 × Vec3 → ℝ := fun x =>
      f 0 (meshCellOrigin (N : ℝ) (N * M n) (idx x.1)) *
      f 1 (meshCellOrigin (N : ℝ) (N * M n) (idx x.2.1)) *
      f 2 (meshCellOrigin (N : ℝ) (N * M n) (idx x.2.2.1)) *
      f 3 (meshCellOrigin (N : ℝ) (N * M n) (idx x.2.2.2))
    have hset_Φ : (∫ x in Q4, Φ x * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x ∂volume) =
        ∫ x, Φ x * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hΦ_zero x hx])
    have hm_idx : Measurable idx := by
      have hm1 : Measurable (meshIdx1 (N : ℝ) (N * M n) (hNM_pos n)) := by
        unfold meshIdx1
        have hfl : Measurable (fun t : ℝ => ⌊(t + (N : ℝ)) / ((N : ℝ) / ((N * M n : ℕ) : ℝ))⌋) :=
          Int.floor_mono.measurable.comp ((measurable_id.add measurable_const).div_const _)
        exact (measurable_of_countable (f := fun z : ℤ =>
          (⟨min (2 * (N * M n) - 1) (Int.toNat z), by have := hNM_pos n; omega⟩ : Fin (2 * (N * M n))))).comp hfl
      exact (hm1.comp measurable_fst).prodMk ((hm1.comp (measurable_fst.comp measurable_snd)).prodMk
        (hm1.comp (measurable_snd.comp measurable_snd)))
    have hiter_eq := sec4_sampled_iter_eq_Q4 hN (hM_pos n) (D_diff n) f
    dsimp only at hiter_eq
    rw [hiter_eq, ← hset_Φ]
    have hD4_int : IntegrableOn (floorD4Cont (1 / (M n : ℝ)) (D_diff n)) Q4 volume := by
      have hm1 : Measurable (fun t : ℝ => ⌊t / (1 / (M n : ℝ))⌋) := Int.floor_mono.measurable.comp (measurable_id.div_const _)
      have hm3 : Measurable (floorIdx3 (1 / (M n : ℝ))) := (hm1.comp measurable_fst).prodMk
        ((hm1.comp (measurable_fst.comp measurable_snd)).prodMk (hm1.comp (measurable_snd.comp measurable_snd)))
      have hm4 : Measurable (floorD4Cont (1 / (M n : ℝ)) (D_diff n)) :=
        (measurable_of_countable (f := fun q : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) =>
          D_diff n (subZ3 q.1 q.2.2.2, subZ3 q.2.1 q.2.2.2, subZ3 q.2.2.1 q.2.2.2))).comp
          ((hm3.comp measurable_fst).prodMk (((hm3.comp (measurable_fst.comp measurable_snd)).prodMk
            ((hm3.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
              (hm3.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))
      have hh : 0 < 1 / (M n : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr (hM_pos n))
      have h1d : Set.Finite ((fun t : ℝ => ⌊t / (1 / (M n : ℝ))⌋) '' Set.Icc (-(N : ℝ)) (N : ℝ)) :=
        (Set.finite_Icc _ _).subset (by rintro _ ⟨t, ht, rfl⟩; exact ⟨Int.floor_mono (div_le_div_of_nonneg_right ht.1 hh.le), Int.floor_mono (div_le_div_of_nonneg_right ht.2 hh.le)⟩)
      have h3d : Set.Finite (floorIdx3 (1 / (M n : ℝ)) '' QN) :=
        (h1d.prod (h1d.prod h1d)).subset (by rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z.1, hz.1, rfl⟩, ⟨z.2.1, hz.2.1, rfl⟩, ⟨z.2.2, hz.2.2, rfl⟩⟩)
      have hfin4 : Set.Finite ((fun x : Vec3 × Vec3 × Vec3 × Vec3 =>
          (floorIdx3 (1 / (M n : ℝ)) x.1, floorIdx3 (1 / (M n : ℝ)) x.2.1,
           floorIdx3 (1 / (M n : ℝ)) x.2.2.1, floorIdx3 (1 / (M n : ℝ)) x.2.2.2)) '' Q4) :=
        (h3d.prod (h3d.prod (h3d.prod h3d))).subset (by rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x.1, hx.1, rfl⟩, ⟨x.2.1, hx.2.1, rfl⟩, ⟨x.2.2.1, hx.2.2.1, rfl⟩, ⟨x.2.2.2, hx.2.2.2, rfl⟩⟩)
      have hsub4 : (fun x : Vec3 × Vec3 × Vec3 × Vec3 => ‖floorD4Cont (1 / (M n : ℝ)) (D_diff n) x‖) '' Q4 ⊆
          (fun q : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) =>
            ‖D_diff n (subZ3 q.1 q.2.2.2, subZ3 q.2.1 q.2.2.2, subZ3 q.2.2.1 q.2.2.2)‖) ''
            ((fun x : Vec3 × Vec3 × Vec3 × Vec3 =>
              (floorIdx3 (1 / (M n : ℝ)) x.1, floorIdx3 (1 / (M n : ℝ)) x.2.1,
               floorIdx3 (1 / (M n : ℝ)) x.2.2.1, floorIdx3 (1 / (M n : ℝ)) x.2.2.2)) '' Q4) := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨(floorIdx3 (1 / (M n : ℝ)) x.1, floorIdx3 (1 / (M n : ℝ)) x.2.1,
          floorIdx3 (1 / (M n : ℝ)) x.2.2.1, floorIdx3 (1 / (M n : ℝ)) x.2.2.2), ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨B, hB⟩ := ((hfin4.image (fun q => ‖D_diff n (subZ3 q.1 q.2.2.2, subZ3 q.2.1 q.2.2.2, subZ3 q.2.2.1 q.2.2.2)‖)).subset hsub4).bddAbove
      exact (integrableOn_const (C := B) (hs := hvol4)).mono' hm4.aestronglyMeasurable
        ((ae_restrict_mem hQ4_meas).mono fun x hx => hB ⟨x, hx, rfl⟩)
    obtain ⟨MΦ, hMΦ⟩ := (hQN_compact.prod (hQN_compact.prod (hQN_compact.prod hQN_compact))).exists_bound_of_continuousOn hΦ_cont.continuousOn
    have hΦ_D4 : IntegrableOn (fun x => Φ x * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x) Q4 volume :=
      (hD4_int.const_mul (max MΦ 1)).mono' (hΦ_cont.aestronglyMeasurable.restrict.mul hD4_int.1)
        ((ae_restrict_mem hQ4_meas).mono fun x hx => by
          have hDx : 0 ≤ floorD4Cont (1 / (M n : ℝ)) (D_diff n) x := hDn_nn n _
          rw [Real.norm_of_nonneg (mul_nonneg (hΦ_nn x) hDx)]
          exact mul_le_mul_of_nonneg_right (le_trans (by simpa [Real.norm_of_nonneg (hΦ_nn x)] using hMΦ x hx) (le_max_left _ _)) hDx)
    have hΦn_D4 : IntegrableOn (fun x => Φ_n x * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x) Q4 volume := by
      have hm_f : ∀ i : Fin 4, Measurable (fun z : Vec3 => f i (meshCellOrigin (N : ℝ) (N * M n) (idx z))) := fun i =>
        (measurable_of_countable (f := fun j : MeshCell (N * M n) => f i (meshCellOrigin (N : ℝ) (N * M n) j))).comp hm_idx
      have hm_Φn : Measurable Φ_n :=
        ((((hm_f 0).comp measurable_fst).mul ((hm_f 1).comp (measurable_fst.comp measurable_snd))).mul
          ((hm_f 2).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))).mul
            ((hm_f 3).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      refine (hD4_int.const_mul (max MΦ 1 + ε / (2 * C_D4))).mono' (hm_Φn.aestronglyMeasurable.restrict.mul hD4_int.1)
        ((ae_restrict_mem hQ4_meas).mono fun x hx => by
          have hDx : 0 ≤ floorD4Cont (1 / (M n : ℝ)) (D_diff n) x := hDn_nn n _
          have hΦn_nn : 0 ≤ Φ_n x := mul_nonneg (mul_nonneg (mul_nonneg (hf_nn 0 _) (hf_nn 1 _)) (hf_nn 2 _)) (hf_nn 3 _)
          rw [Real.norm_of_nonneg (mul_nonneg hΦn_nn hDx)]
          have h1 := hn_uc x hx
          have h2 := le_trans (by simpa [Real.norm_of_nonneg (hΦ_nn x)] using hMΦ x hx) (le_max_left MΦ 1)
          have h3 : Φ_n x ≤ max MΦ 1 + ε / (2 * C_D4) := by linarith [(abs_lt.mp h1).2]
          exact mul_le_mul_of_nonneg_right h3 hDx)
    rw [Real.dist_eq, sub_zero, ← integral_sub hΦn_D4 hΦ_D4]
    calc |∫ x in Q4, (Φ_n x * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x - Φ x * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x)|
        ≤ ∫ x in Q4, |Φ_n x * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x - Φ x * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in Q4, (ε / (2 * C_D4)) * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x := by
          refine setIntegral_mono_on (hΦn_D4.sub hΦ_D4).abs (hD4_int.const_mul (ε / (2 * C_D4))) hQ4_meas fun x hx => ?_
          have hDx : 0 ≤ floorD4Cont (1 / (M n : ℝ)) (D_diff n) x := hDn_nn n _
          rw [← sub_mul, abs_mul, abs_of_nonneg hDx]
          exact mul_le_mul_of_nonneg_right (hn_uc x hx).le hDx
      _ = (ε / (2 * C_D4)) * ∫ x in Q4, floorD4Cont (1 / (M n : ℝ)) (D_diff n) x := integral_const_mul _ _
      _ ≤ (ε / (2 * C_D4)) * C_D4 := mul_le_mul_of_nonneg_left hn_D4 (by positivity)
      _ = ε / 2 := by field_simp [hCD4_pos.ne']
      _ < ε := half_lt_self hε
  have hsum := hdiff_zero.add hweak_Φ
  rw [zero_add] at hsum
  exact hsum.congr (fun n => by dsimp only; ring)

/-- **Master Unified Section 4 + Section 4 Closure from ONE Shared Lattice Sequence `(M, g, D_diff)`:**
Takes the outside inputs for ONE shared lattice sequence at mesh `1 / M n`:
- `g n` axis-reflection symmetric and obtained by finite reflection-symmetric ferromagnetic Ising boxes
  (`IsReflectionBoxLimitPair`),
- uniform `p < 3/2` power majorant on `centeredMeshInterp1 1 (M n) (g n)` + two-point weak `C_c` convergence
  `hG2_weak` of `floorDiffInterp (1 / M n) (g n)` to `G(x - y)`,
- lattice Huang Eq. (2.5) (`C = 1`) and lattice Huang Eq. (2.13) on `MeshCell (N * M n)` for every `N ≥ 1`,
- four-point weak `C_c` convergence `hD4_weak` to `μ_D`.

Derives ALL FOUR Section 4 conclusions simultaneously:
1. Limit power majorant `∀ᵐ u, |G u| ≤ C_p * |u|^{-p}`,
2. Absolute continuity `μ_D = volume.withDensity (ofReal ∘ D_dens)` (no singular part),
3. Continuum pair majorants `D_dens u ≤ G(u₁-u₃) G(u₂)` and `D_dens u ≤ G(u₁-u₂) G(u₃)` a.e. (`C_D = 1`),
4. Continuum weighted four-current inequality Eq. (4.4) for ALL `q : Fin 4 → Vec3` and ALL `N : ℕ`. -/
theorem sec4_close_group6_and_7_unified
    (pairings : Finset Pairing4)
    (G : Vec3 → ℝ) (hG_meas : AEStronglyMeasurable G volume)
    (hG_nn : ∀ x, 0 ≤ G x) (hG_even : ∀ x, G (neg3 x) = G x)
    (hG_loc_meas : LocallyIntegrable G volume)
    (μ_D : Measure (Vec3 × Vec3 × Vec3)) [IsLocallyFiniteMeasure μ_D]
    (M : ℕ → ℕ) (hM_pos : ∀ n, 0 < M n) (hM_top : Tendsto M atTop atTop)
    (g : ℕ → (ℤ × ℤ × ℤ) → ℝ) (hg_nn : ∀ n k, 0 ≤ g n k)
    (hg_sym1 : ∀ (n : ℕ) (a b c : ℤ), g n (-a, b, c) = g n (a, b, c))
    (hg_sym2 : ∀ (n : ℕ) (a b c : ℤ), g n (a, -b, c) = g n (a, b, c))
    (hg_sym3 : ∀ (n : ℕ) (a b c : ℤ), g n (a, b, -c) = g n (a, b, c))
    (hg_step1 : ∀ (n : ℕ) (a b c : ℤ), 0 ≤ a → IsReflectionBoxLimitPair (g n) (a + 1, b, c) (a, b, c))
    (hg_step2 : ∀ (n : ℕ) (a b c : ℤ), 0 ≤ b → IsReflectionBoxLimitPair (g n) (a, b + 1, c) (a, b, c))
    (hg_step3 : ∀ (n : ℕ) (a b c : ℤ), 0 ≤ c → IsReflectionBoxLimitPair (g n) (a, b, c + 1) (a, b, c))
    {C_p p : ℝ} (hCp : 0 ≤ C_p) (hp0 : 0 ≤ p) (hp : p < 3 / 2)
    (hcent_maj : ∀ n, ∀ᵐ u : Vec3 ∂volume, |centeredMeshInterp1 1 (M n) (g n) u| ≤ C_p * (norm3 u) ^ (-p))
    (hG2_weak : ∀ Φ : Vec3 × Vec3 → ℝ, Continuous Φ → HasCompactSupport Φ → (∀ q, 0 ≤ Φ q) →
      Tendsto (fun n => ∫ q : Vec3 × Vec3, Φ q * floorDiffInterp (1 / (M n : ℝ)) (g n) q.1 q.2 ∂volume)
        atTop (nhds (∫ q : Vec3 × Vec3, Φ q * G (sub3 q.1 q.2) ∂volume)))
    (D_diff : ℕ → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → ℝ)
    (hDn_nn : ∀ n x, 0 ≤ D_diff n x)
    (hhuang25_1 : ∀ n a b c, D_diff n (a, b, c) ≤ g n (subZ3 a c) * g n b)
    (hhuang25_2 : ∀ n a b c, D_diff n (a, b, c) ≤ g n (subZ3 a b) * g n c)
    (hhuang213 : ∀ (N : ℕ), 0 < N →
      ∀ (w : Vec3 → ℝ), Continuous w → (∀ u, 0 ≤ w u) → (∀ u, u ∉ cube3 (N : ℝ) → w u = 0) →
      ∀ n (x : Fin 4 → MeshCell (N * M n)),
        let G_lat : MeshCell (N * M n) → MeshCell (N * M n) → ℝ := fun a b =>
          g n (subZ3 (meshCellToZ3 b) (meshCellToZ3 a))
        let w_lat : MeshCell (N * M n) → ℝ := fun j => w (meshCellOrigin (N : ℝ) (N * M n) j)
        (∑ u : MeshCell (N * M n), w_lat u * G_lat u (x 0) * G_lat u (x 1) * G_lat u (x 2) * G_lat u (x 3)) ^ 2 ≤
          meshD4OfDiff (D_diff n) x * ∑ π ∈ pairings, ∑ u : MeshCell (N * M n), ∑ v : MeshCell (N * M n),
            w_lat u * w_lat v * G_lat u v ^ 2 * latSitePairingH G_lat x u v π)
    (hD4_weak : ∀ Φ : Vec3 × Vec3 × Vec3 × Vec3 → ℝ,
      Continuous Φ → HasCompactSupport Φ → (∀ x, 0 ≤ Φ x) →
      Tendsto (fun n => ∫ x, Φ x * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x ∂volume) atTop
        (nhds (∫ x4 : Vec3, ∫ u : Vec3 × Vec3 × Vec3,
          Φ (add3 u.1 x4, add3 u.2.1 x4, add3 u.2.2 x4, x4) ∂μ_D))) :
    let D_dens : Vec3 × Vec3 × Vec3 → ℝ := fun u => (μ_D.rnDeriv volume u).toReal
    (∀ᵐ u : Vec3 ∂volume, |G u| ≤ C_p * (norm3 u) ^ (-p)) ∧
    μ_D = volume.withDensity (fun u => ENNReal.ofReal (D_dens u)) ∧
    (∀ᵐ u : Vec3 × Vec3 × Vec3 ∂volume,
      D_dens u ≤ G (sub3 u.1 u.2.2) * G u.2.1 ∧
      D_dens u ≤ G (sub3 u.1 u.2.1) * G u.2.2) ∧
    (∀ (q : Fin 4 → Vec3) (N : ℕ),
      (∫ u in cube3 (N : ℝ), ∏ i : Fin 4, cubeConv G (N : ℝ) (q i) u) ^ 2 ≤
        cubeDN D_dens q (N : ℝ) * cubeRN pairings G q (N : ℝ)) := by
  intro D_dens
  -- (1) Derive `LatCoordNonincreasing (g n)` from reflection-symmetric finite Ising boxes
  have hg_mono : ∀ n, LatCoordNonincreasing (g n) := fun n =>
    sec4_latCoordNonincreasing_of_reflection_boxes (g n)
      (hg_sym1 n) (hg_sym2 n) (hg_sym3 n) (hg_step1 n) (hg_step2 n) (hg_step3 n)
  -- (1b) Derive 1-variable difference-space weak convergence `hG_weak` from 2-point `hG2_weak` via `tent3_b`
  have hG_weak := sec4_G_weak_from_2pt_weak M hM_pos hM_top g hg_nn G hCp hp0 hp hcent_maj hG2_weak
  -- (2) Derive `G` power majorant + centered `L¹` and `G²`-`L¹` convergence on every `cube3 R`
  obtain ⟨hG_maj, hcent_all⟩ := sec4_G_majorant_and_centered_L1_sqL1 M hM_pos g hg_nn hg_mono
    G hG_meas hG_nn hG_loc_meas hCp hp0 hp hcent_maj hG_weak
  have hG_loc : ∀ R : ℝ, 0 < R → IntegrableOn G (cube3 R) volume := fun R hR => (hcent_all R hR).1
  have hG2_loc : ∀ R : ℝ, 0 < R → IntegrableOn (fun z => (G z) ^ 2) (cube3 R) volume := fun R hR => (hcent_all R hR).2.1
  have hF_loc := cube3_locallyIntegrable_pair G hG_loc
  -- (3) Close Section 4: `μ_D = volume.withDensity (ofReal ∘ D_dens)` + pair majorants with `C_D = 1`
  obtain ⟨hμD_eq, hD_pair⟩ := sec4_close_group6_from_4pt_huang25 G hG_nn hG_loc hF_loc.1 hF_loc.2
    μ_D M hM_pos hM_top g hg_nn D_diff hDn_nn hhuang25_1 hhuang25_2
    (fun R hR => (hcent_all R hR).2.2.1) (fun R hR => (hcent_all R hR).2.2.2.2.1) hD4_weak
  refine ⟨hG_maj, hμD_eq, hD_pair, ?_⟩
  -- (4) The continuum Eq. (4.4) for all `N : ℕ` via `sec4_derive_hhuang_weighted_eq44` with `N * M n` cells
  have hD_meas : AEStronglyMeasurable D_dens volume :=
    (Measure.measurable_rnDeriv μ_D volume).ennreal_toReal.aestronglyMeasurable
  have hD_nn : ∀ u, 0 ≤ D_dens u := fun _ => ENNReal.toReal_nonneg
  have hD_poly : ∃ C_D : ℝ, 0 ≤ C_D ∧ ∀ᵐ u : Vec3 × Vec3 × Vec3 ∂volume,
      D_dens u ≤ C_D * (1 + norm3 (sub3 u.1 u.2.2) + norm3 u.2.1) ^ 2 * (G (sub3 u.1 u.2.2) * G u.2.1) := by
    refine ⟨1, zero_le_one, hD_pair.mono fun u hu => ?_⟩
    have hpoly : (1 : ℝ) ≤ (1 + norm3 (sub3 u.1 u.2.2) + norm3 u.2.1) ^ 2 := by
      have hn1 : 0 ≤ norm3 (sub3 u.1 u.2.2) := Real.sqrt_nonneg _
      have hn2 : 0 ≤ norm3 u.2.1 := Real.sqrt_nonneg _
      nlinarith
    have hGG : 0 ≤ G (sub3 u.1 u.2.2) * G u.2.1 := mul_nonneg (hG_nn _) (hG_nn _)
    calc D_dens u ≤ G (sub3 u.1 u.2.2) * G u.2.1 := hu.1
      _ = 1 * 1 * (G (sub3 u.1 u.2.2) * G u.2.1) := by ring
      _ ≤ 1 * (1 + norm3 (sub3 u.1 u.2.2) + norm3 u.2.1) ^ 2 * (G (sub3 u.1 u.2.2) * G u.2.1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly zero_le_one) hGG
  refine sec4_derive_hhuang_weighted_eq44 pairings G hG_nn hG_even hG_loc hG2_loc D_dens hD_meas hD_nn hD_poly ?_
  intro N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNM_pos : ∀ n, 0 < N * M n := fun n => Nat.mul_pos hN (hM_pos n)
  have hNM_top : Tendsto (fun n => N * M n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left (M n) hN) hM_top
  refine ⟨fun n => N * M n, hNM_pos, hNM_top, g, hg_nn, fun n => meshD4OfDiff (D_diff n),
    fun n _ => hDn_nn n _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [meshInterp1_nat_mul hN]
    -- Direct integrability of finite-valued piecewise-constant `meshInterp1 1 (M n) (g n)`
    have hh : 0 < 1 / (M n : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr (hM_pos n))
    have hfin : Set.Finite ((fun z : Vec3 => ‖meshInterp1 1 (M n) (g n) z‖) '' cube3 (2 * (N : ℝ))) := by
      have h1d : Set.Finite ((fun t : ℝ => ⌊t / (1 / (M n : ℝ))⌋) '' Set.Icc (-(2 * (N : ℝ))) (2 * (N : ℝ))) :=
        (Set.finite_Icc _ _).subset (by rintro _ ⟨t, ht, rfl⟩; exact ⟨Int.floor_mono (div_le_div_of_nonneg_right ht.1 hh.le), Int.floor_mono (div_le_div_of_nonneg_right ht.2 hh.le)⟩)
      have h3d : Set.Finite (floorIdx3 (1 / (M n : ℝ)) '' cube3 (2 * (N : ℝ))) :=
        (h1d.prod (h1d.prod h1d)).subset (by rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z.1, hz.1, rfl⟩, ⟨z.2.1, hz.2.1, rfl⟩, ⟨z.2.2, hz.2.2, rfl⟩⟩)
      exact (h3d.image (fun k => ‖g n k‖)).subset (by rintro _ ⟨z, hz, rfl⟩; exact ⟨floorIdx3 (1 / (M n : ℝ)) z, ⟨z, hz, rfl⟩, rfl⟩)
    obtain ⟨B, hB⟩ := hfin.bddAbove
    have hm : Measurable (meshInterp1 1 (M n) (g n)) := by
      have hm1 : Measurable (fun t : ℝ => ⌊t / (1 / (M n : ℝ))⌋) := Int.floor_mono.measurable.comp (measurable_id.div_const _)
      exact (measurable_of_countable (f := g n)).comp ((hm1.comp measurable_fst).prodMk
        ((hm1.comp (measurable_fst.comp measurable_snd)).prodMk (hm1.comp (measurable_snd.comp measurable_snd))))
    exact (integrableOn_const (C := B) (hs := cube3_volume_ne_top_b (by positivity))).mono'
      hm.aestronglyMeasurable ((ae_restrict_mem (cube3_measurableSet_b _)).mono fun z hz => hB ⟨z, hz, rfl⟩)
  · intro n
    rw [meshInterp1_nat_mul hN]
    have hh : 0 < 1 / (M n : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr (hM_pos n))
    have hfin : Set.Finite ((fun z : Vec3 => ‖(meshInterp1 1 (M n) (g n) z) ^ 2‖) '' cube3 (2 * (N : ℝ))) := by
      have h1d : Set.Finite ((fun t : ℝ => ⌊t / (1 / (M n : ℝ))⌋) '' Set.Icc (-(2 * (N : ℝ))) (2 * (N : ℝ))) :=
        (Set.finite_Icc _ _).subset (by rintro _ ⟨t, ht, rfl⟩; exact ⟨Int.floor_mono (div_le_div_of_nonneg_right ht.1 hh.le), Int.floor_mono (div_le_div_of_nonneg_right ht.2 hh.le)⟩)
      have h3d : Set.Finite (floorIdx3 (1 / (M n : ℝ)) '' cube3 (2 * (N : ℝ))) :=
        (h1d.prod (h1d.prod h1d)).subset (by rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z.1, hz.1, rfl⟩, ⟨z.2.1, hz.2.1, rfl⟩, ⟨z.2.2, hz.2.2, rfl⟩⟩)
      exact (h3d.image (fun k => ‖(g n k) ^ 2‖)).subset (by rintro _ ⟨z, hz, rfl⟩; exact ⟨floorIdx3 (1 / (M n : ℝ)) z, ⟨z, hz, rfl⟩, rfl⟩)
    obtain ⟨B, hB⟩ := hfin.bddAbove
    have hm : Measurable (fun z => (meshInterp1 1 (M n) (g n) z) ^ 2) := by
      have hm1 : Measurable (fun t : ℝ => ⌊t / (1 / (M n : ℝ))⌋) := Int.floor_mono.measurable.comp (measurable_id.div_const _)
      exact ((measurable_of_countable (f := g n)).comp ((hm1.comp measurable_fst).prodMk
        ((hm1.comp (measurable_fst.comp measurable_snd)).prodMk (hm1.comp (measurable_snd.comp measurable_snd))))).pow_const 2
    exact (integrableOn_const (C := B) (hs := cube3_volume_ne_top_b (by positivity))).mono'
      hm.aestronglyMeasurable ((ae_restrict_mem (cube3_measurableSet_b _)).mono fun z hz => hB ⟨z, hz, rfl⟩)
  · simp_rw [meshInterp1_nat_mul hN]
    exact sec4_meshInterp1_unit_L1_tendsto_of_centered hN M hM_pos hM_top g G
      (hG_loc (2 * (N : ℝ) + 1) (by positivity))
      (fun n => (hcent_all (2 * (N : ℝ) + 1) (by positivity)).2.2.1 n)
      (hcent_all (2 * (N : ℝ) + 1) (by positivity)).2.2.2.2.1
  · simp_rw [meshInterp1_nat_mul hN]
    exact sec4_meshInterp1_unit_sq_L1_tendsto_of_centered hN M hM_pos hM_top g G
      (hG2_loc (2 * (N : ℝ) + 1) (by positivity))
      (fun n => (hcent_all (2 * (N : ℝ) + 1) (by positivity)).2.2.2.1 n)
      (hcent_all (2 * (N : ℝ) + 1) (by positivity)).2.2.2.2.2
  · intro w hw_c hw_nn hw_s n x
    exact hhuang213 N hN w hw_c hw_nn hw_s n x
  · exact sec4_sampled_prod4_tendsto hN G hG_loc μ_D M hM_pos hM_top g D_diff hDn_nn hhuang25_1
      (fun R hR => (hcent_all R hR).2.2.1) (fun R hR => (hcent_all R hR).2.2.2.2.1) hμD_eq hD4_weak

/-! #### Part 4: Section 4 Closure from Measure-Form `hD_def` + Section 4 Absolute Continuity -/

/-- Smoothness order `C^∞` without opening `ContDiff` scope (avoids clashing with `ω`). -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- **Section 4 Closure from `μ_D`-Integral Four-Point Ursell Definition + Section 4 Absolute Continuity:**
Given `μ_D = volume.withDensity (ofReal ∘ D_dens)` (proved by Section 4) and the measure-form
defining identity of `μ_D` on smooth compactly supported tests `f : Fin 4 → Vec3 → ℝ`,
converts the `μ_D` integral to the Lebesgue `D_dens` integral and applies `sec4_tested_ursell4_ampConv`
to prove `|smearedUrsell4 K D_dens u| = |ursell4 P (fun i ω => φ (fun z => K (sub3 (fourVec0 u i) z)) ω)|`. -/
theorem sec4_close_group8_from_muD_def
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m : ℝ) (oddMasses : Finset ℝ) (b : Vec3 → ℝ)
    (hb_sm : ContDiff ℝ ∞ b) (hb_supp : HasCompactSupport b)
    (μ_D : Measure (Vec3 × Vec3 × Vec3)) [IsLocallyFiniteMeasure μ_D]
    (hμD_ac : μ_D = volume.withDensity (fun u => ENNReal.ofReal (μ_D.rnDeriv volume u).toReal))
    (φ : (Vec3 → ℝ) → Ω → ℝ)
    (hD_def_mu : ∀ f : Fin 4 → Vec3 → ℝ,
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) →
      ursell4 P (fun i ω => φ (f i) ω) =
        -(2 : ℝ) * ∫ x4 : Vec3, ∫ u : Vec3 × Vec3 × Vec3,
          f 0 (add3 u.1 x4) * f 1 (add3 u.2.1 x4) * f 2 (add3 u.2.2 x4) * f 3 x4 ∂μ_D) :
    let K : Vec3 → ℝ := ampKernel m oddMasses.toList b
    let D_dens : Vec3 × Vec3 × Vec3 → ℝ := fun u => (μ_D.rnDeriv volume u).toReal
    let a₀ : (Fin 4 → Vec3) → Fin 4 → Ω → ℝ := fun x i ω => φ (fun z => K (sub3 (x i) z)) ω
    ∀ u : Vec3 × Vec3 × Vec3,
      smearedUrsell4 K D_dens u = ursell4 P (a₀ (fourVec0 u)) ∧
      |smearedUrsell4 K D_dens u| = |ursell4 P (a₀ (fourVec0 u))| := by
  intro K D_dens a₀
  have hD_loc_int : ∀ f : Fin 4 → Vec3 → ℝ,
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) →
      Integrable (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
        D_dens p.1 *
          (f 0 (add3 p.1.1 p.2) * f 1 (add3 p.1.2.1 p.2) * f 2 (add3 p.1.2.2 p.2) * f 3 p.2)) volume := by
    intro f hf
    have hsupp_one : ∀ i : Fin 4, ∃ R : ℝ, 0 < R ∧ ∀ z : Vec3, z ∉ cube3 R → f i z = 0 := by
      intro i
      obtain ⟨C, hC⟩ := (hf i).2.isCompact.isBounded.subset_closedBall (0 : Vec3)
      refine ⟨max C 1, by positivity, fun z hz => ?_⟩
      refine image_eq_zero_of_notMem_tsupport fun hmem => hz ?_
      have hd : dist z (0 : Vec3) ≤ C := by simpa [Metric.mem_closedBall] using hC hmem
      have hd' : dist z (0 : Vec3) ≤ max C 1 := le_trans hd (le_max_left _ _)
      rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff] at hd'
      simp only [cube3, Set.mem_prod, Set.mem_Icc, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero] at hd' ⊢
      exact ⟨abs_le.mp hd'.1, abs_le.mp hd'.2.1, abs_le.mp hd'.2.2⟩
    choose Rf hRf_pos hRf_zero using hsupp_one
    let R : ℝ := max (max (Rf 0) (Rf 1)) (max (Rf 2) (Rf 3))
    have hR_pos : 0 < R := lt_of_lt_of_le (hRf_pos 0) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hR_ge : ∀ i : Fin 4, Rf i ≤ R := fun i => by
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hf_zero_R : ∀ i : Fin 4, ∀ z : Vec3, z ∉ cube3 R → f i z = 0 := fun i z hz =>
      hRf_zero i z fun hmem => hz (by
        have hle := hR_ge i
        simp only [cube3, Set.mem_prod, Set.mem_Icc] at hmem ⊢
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    have hQR_comp : IsCompact (cube3 R) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hbd_one : ∀ i : Fin 4, ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Vec3, |f i z| ≤ B := by
      intro i
      obtain ⟨B, hB⟩ := hQR_comp.exists_bound_of_continuousOn (hf i).1.continuous.continuousOn
      refine ⟨max B 0, le_max_right _ _, fun z => ?_⟩
      by_cases hz : z ∈ cube3 R
      · exact le_trans (by simpa [Real.norm_eq_abs] using hB z hz) (le_max_left _ _)
      · rw [hf_zero_R i z hz, abs_zero]; exact le_max_right _ _
    choose Bf hBf_nn hBf using hbd_one
    let B : ℝ := max (max (Bf 0) (Bf 1)) (max (Bf 2) (Bf 3))
    have hB_nn : 0 ≤ B := le_trans (hBf_nn 0) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hB_ge : ∀ i : Fin 4, ∀ z : Vec3, |f i z| ≤ B := fun i z => le_trans (hBf i z) (by
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _))
    let U : Set (Vec3 × Vec3 × Vec3) := cube3 (2 * R) ×ˢ (cube3 (2 * R) ×ˢ cube3 (2 * R))
    let V : Set Vec3 := cube3 R
    have hU_comp : IsCompact U :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
        ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
          (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
    have hU_meas : MeasurableSet U :=
      (cube3_measurableSet_b _).prod ((cube3_measurableSet_b _).prod (cube3_measurableSet_b _))
    have hV_meas : MeasurableSet V := cube3_measurableSet_b _
    have hD_int_U : IntegrableOn D_dens U volume := by
      refine ⟨(Measure.measurable_rnDeriv μ_D volume).ennreal_toReal.aestronglyMeasurable.restrict, ?_⟩
      have hμU_lt : μ_D U < ⊤ := hU_comp.measure_lt_top
      have hlint : ∫⁻ u in U, ENNReal.ofReal (D_dens u) ∂volume < ⊤ := by
        rw [← withDensity_apply _ hU_meas]
        change (volume.withDensity (fun u => ENNReal.ofReal (μ_D.rnDeriv volume u).toReal)) U < ⊤
        rwa [← hμD_ac]
      unfold HasFiniteIntegral
      have hD_nn : ∀ u, 0 ≤ D_dens u := fun _ => ENNReal.toReal_nonneg
      simp_rw [Real.enorm_eq_ofReal (hD_nn _)]
      exact hlint
    have hdom_on : IntegrableOn (fun p : (Vec3 × Vec3 × Vec3) × Vec3 => D_dens p.1 * B ^ 4) (U ×ˢ V) volume := by
      unfold IntegrableOn
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hD_int_U.mul_prod (integrableOn_const (C := B ^ 4) (hs := cube3_volume_ne_top_b hR_pos.le))
    have hdom : Integrable ((U ×ˢ V).indicator (fun p : (Vec3 × Vec3 × Vec3) × Vec3 => D_dens p.1 * B ^ 4)) volume :=
      hdom_on.integrable_indicator (hU_meas.prod hV_meas)
    have hadd_cont : ∀ i : Fin 3, Continuous (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
        add3 (match i with | 0 => p.1.1 | 1 => p.1.2.1 | 2 => p.1.2.2) p.2) := by
      intro i
      fin_cases i
      · change Continuous (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
          (p.1.1.1 + p.2.1, p.1.1.2.1 + p.2.2.1, p.1.1.2.2 + p.2.2.2)); fun_prop
      · change Continuous (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
          (p.1.2.1.1 + p.2.1, p.1.2.1.2.1 + p.2.2.1, p.1.2.1.2.2 + p.2.2.2)); fun_prop
      · change Continuous (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
          (p.1.2.2.1 + p.2.1, p.1.2.2.2.1 + p.2.2.1, p.1.2.2.2.2 + p.2.2.2)); fun_prop
    have hf_prod_cont : Continuous (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
        f 0 (add3 p.1.1 p.2) * f 1 (add3 p.1.2.1 p.2) * f 2 (add3 p.1.2.2 p.2) * f 3 p.2) :=
      ((((hf 0).1.continuous.comp (hadd_cont 0)).mul ((hf 1).1.continuous.comp (hadd_cont 1))).mul
        ((hf 2).1.continuous.comp (hadd_cont 2))).mul ((hf 3).1.continuous.comp continuous_snd)
    have hg_meas : AEStronglyMeasurable (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
        D_dens p.1 * (f 0 (add3 p.1.1 p.2) * f 1 (add3 p.1.2.1 p.2) * f 2 (add3 p.1.2.2 p.2) * f 3 p.2)) volume :=
      ((Measure.measurable_rnDeriv μ_D volume).ennreal_toReal.comp measurable_fst).aestronglyMeasurable.mul
        hf_prod_cont.aestronglyMeasurable
    refine hdom.mono' hg_meas (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ U ×ˢ V
    · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have h4 : |f 0 (add3 p.1.1 p.2) * f 1 (add3 p.1.2.1 p.2) * f 2 (add3 p.1.2.2 p.2) * f 3 p.2| ≤ B ^ 4 := by
        rw [abs_mul, abs_mul, abs_mul]
        calc |f 0 (add3 p.1.1 p.2)| * |f 1 (add3 p.1.2.1 p.2)| * |f 2 (add3 p.1.2.2 p.2)| * |f 3 p.2|
            ≤ B * B * B * B := by
              gcongr
              · exact hB_ge 0 _
              · exact hB_ge 1 _
              · exact hB_ge 2 _
              · exact hB_ge 3 _
          _ = B ^ 4 := by ring
      exact mul_le_mul_of_nonneg_left h4 ENNReal.toReal_nonneg
    · rw [Set.indicator_of_notMem hp]
      have hzero : f 0 (add3 p.1.1 p.2) * f 1 (add3 p.1.2.1 p.2) * f 2 (add3 p.1.2.2 p.2) * f 3 p.2 = 0 := by
        by_cases hv : p.2 ∈ V
        · have hu : p.1 ∉ U := fun hu => hp ⟨hu, hv⟩
          have hnot : p.1.1 ∉ cube3 (2 * R) ∨ p.1.2.1 ∉ cube3 (2 * R) ∨ p.1.2.2 ∉ cube3 (2 * R) := by
            by_contra h; push Not at h; exact hu ⟨h.1, h.2.1, h.2.2⟩
          have hsub_in : ∀ w : Vec3, add3 w p.2 ∈ cube3 R → w ∈ cube3 (2 * R) := fun w hw => by
            simp only [V, cube3, add3, Set.mem_prod, Set.mem_Icc] at hv hw ⊢
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          rcases hnot with h | h | h
          · simp [hf_zero_R 0 _ (fun hw => h (hsub_in _ hw))]
          · simp [hf_zero_R 1 _ (fun hw => h (hsub_in _ hw))]
          · simp [hf_zero_R 2 _ (fun hw => h (hsub_in _ hw))]
        · simp [hf_zero_R 3 _ hv]
      simp [hzero]
  have hD_def_dens : ∀ f : Fin 4 → Vec3 → ℝ,
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) →
      ursell4 P (fun i ω => φ (f i) ω) =
        -(2 : ℝ) * ∫ z : Vec3 × Vec3 × Vec3 × Vec3,
          f 0 z.1 * f 1 z.2.1 * f 2 z.2.2.1 * f 3 z.2.2.2 *
            D_dens (sub3 z.1 z.2.2.2, sub3 z.2.1 z.2.2.2, sub3 z.2.2.1 z.2.2.2) := by
    intro f hf
    rw [hD_def_mu f hf]
    congr 1
    have hwith : ∀ x4 : Vec3, (∫ u : Vec3 × Vec3 × Vec3,
        f 0 (add3 u.1 x4) * f 1 (add3 u.2.1 x4) * f 2 (add3 u.2.2 x4) * f 3 x4 ∂μ_D) =
        ∫ u : Vec3 × Vec3 × Vec3,
          D_dens u * (f 0 (add3 u.1 x4) * f 1 (add3 u.2.1 x4) * f 2 (add3 u.2.2 x4) * f 3 x4) ∂volume := fun x4 => by
      conv_lhs => rw [hμD_ac]
      rw [integral_withDensity_eq_integral_toReal_smul
        (Measure.measurable_rnDeriv μ_D volume).ennreal_toReal.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, smul_eq_mul]
    simp_rw [hwith]
    rw [← integral_prod_symm _ (hD_loc_int f hf)]
    -- Apply inverse of `diffShear4` (measure-preserving!)
    let sh : Vec3 × Vec3 × Vec3 × Vec3 ≃ᵐ (Vec3 × Vec3 × Vec3) × Vec3 :=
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
    have hmp_sub : ∀ c : Vec3, MeasurePreserving (fun v : Vec3 => sub3 v c) volume volume := fun c => by
      have h1 := measurePreserving_sub_right (volume : Measure ℝ) c.1
      have h2 := measurePreserving_sub_right (volume : Measure ℝ) c.2.1
      have h3 := measurePreserving_sub_right (volume : Measure ℝ) c.2.2
      have hp : MeasurePreserving (Prod.map (fun a : ℝ => a - c.1)
          (Prod.map (fun a : ℝ => a - c.2.1) (fun a : ℝ => a - c.2.2))) volume volume := by
        simpa only [Measure.volume_eq_prod] using h1.prod (h2.prod h3)
      have heq : (fun v : Vec3 => sub3 v c) =
          Prod.map (fun a : ℝ => a - c.1) (Prod.map (fun a : ℝ => a - c.2.1) (fun a : ℝ => a - c.2.2)) := by
        ext ⟨_, _, _⟩ <;> rfl
      rwa [heq]
    have hmp_sh : MeasurePreserving sh volume volume := by
      let split4 : Vec3 × Vec3 × Vec3 × Vec3 ≃ᵐ (Vec3 × Vec3 × Vec3) × Vec3 :=
        { toFun := fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2)
          invFun := fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
          measurable_toFun := by change Measurable (fun x : Vec3 × Vec3 × Vec3 × Vec3 => ((x.1, x.2.1, x.2.2.1), x.2.2.2)); fun_prop
          measurable_invFun := by change Measurable (fun p : (Vec3 × Vec3 × Vec3) × Vec3 => (p.1.1, p.1.2.1, p.1.2.2, p.2)); fun_prop }
      have hmp_split4 : MeasurePreserving split4 volume volume :=
        (((measurePreserving_prodAssoc volume volume volume).prod (MeasurePreserving.id volume)).comp
          (((measurePreserving_prodAssoc (volume.prod volume) volume volume).symm).comp
            (measurePreserving_prodAssoc volume volume (volume.prod volume)).symm))
      let sh3 : (Vec3 × Vec3 × Vec3) × Vec3 ≃ᵐ (Vec3 × Vec3 × Vec3) × Vec3 :=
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
    rw [← Measure.volume_eq_prod, ← hmp_sh.integral_comp sh.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hadd_sub : ∀ a b : Vec3, add3 (sub3 a b) b = a := fun a b => by
      unfold add3 sub3; ext <;> dsimp only <;> ring
    dsimp only [sh, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [hadd_sub, hadd_sub, hadd_sub]; ring
  have htested := sec4_tested_ursell4_ampConv P m oddMasses b hb_sm hb_supp D_dens φ hD_def_dens
  intro u
  have hsmear_eq : smearedUrsell4 K D_dens u = -(2 : ℝ) * ampConv4 K D_dens u := by
    unfold smearedUrsell4 ampConv4
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hsub : ∀ a b c : Vec3, sub3 (sub3 a b) (neg3 c) = sub3 a (sub3 b c) := fun a b c => by
      unfold sub3 neg3; ext <;> dsimp only <;> ring
    rw [hsub, hsub, hsub]; ring
  have hU : smearedUrsell4 K D_dens u = ursell4 P (a₀ (fourVec0 u)) := by
    rw [hsmear_eq]; exact htested.2.1 u
  exact ⟨hU, congrArg abs hU⟩

end

end IsingNontrivialScattering.Proofs
