-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec6FiniteTimeJump
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators ContDiff Classical
open Filter Topology MeasureTheory

/-! ### Section 6.3–6.4: Smooth Disjoint-Velocity Partition of Unity & Disjoint-Arc Free Inner Product

Provides:
1. `sec6_disjoint_velocity_partition_of_unity`: decomposes any smooth compactly supported `(P, k)`
   profile supported away from `k = 0` (hence on any physical patch `4 m² < E² - |P|²`) into
   finitely many smooth compactly supported pieces with disjoint two-particle velocities.
2. `sec6_freePair_zero_of_disjoint_arcs`: shows `freePair m Z g f = 0` whenever `f` and `g` have
   rest-frame relative-momentum directions inside open arcs `U, V` disjoint modulo the antipodal map. -/

private noncomputable def relVel (m : ℝ) (p : Vec2) : Vec2 :=
  smul2 (omega m p)⁻¹ p

private lemma omega_pos_of_pos {m : ℝ} (hm : 0 < m) (p : Vec2) : 0 < omega m p := by
  unfold omega normSq2 dot2
  exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])

private lemma omega_sq (m : ℝ) (p : Vec2) :
    omega m p ^ 2 = m ^ 2 + normSq2 p := by
  unfold omega
  exact Real.sq_sqrt (by unfold normSq2 dot2; nlinarith [sq_nonneg p.1, sq_nonneg p.2])

private lemma relVel_injective {m : ℝ} (hm : 0 < m) : Function.Injective (relVel m) := by
  intro p q hpq
  have hp_pos : 0 < omega m p := omega_pos_of_pos hm p
  have hq_pos : 0 < omega m q := omega_pos_of_pos hm q
  have hns : normSq2 (relVel m p) = normSq2 (relVel m q) := congrArg normSq2 hpq
  have hval : ∀ r : Vec2, normSq2 (relVel m r) = normSq2 r / (m ^ 2 + normSq2 r) := fun r => by
    have hr_pos : 0 < omega m r := omega_pos_of_pos hm r
    have hsq : omega m r ^ 2 = m ^ 2 + normSq2 r := omega_sq m r
    unfold relVel smul2 normSq2 dot2 at *
    have h1 : (omega m r)⁻¹ * r.1 * ((omega m r)⁻¹ * r.1) +
        (omega m r)⁻¹ * r.2 * ((omega m r)⁻¹ * r.2) =
        (r.1 * r.1 + r.2 * r.2) / (omega m r) ^ 2 := by
      field_simp [ne_of_gt hr_pos]
    rw [h1, hsq]
  rw [hval p, hval q] at hns
  have hp_den : 0 < m ^ 2 + normSq2 p := by unfold normSq2 dot2; nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have hq_den : 0 < m ^ 2 + normSq2 q := by unfold normSq2 dot2; nlinarith [sq_nonneg q.1, sq_nonneg q.2]
  have hcross : normSq2 p * (m ^ 2 + normSq2 q) = normSq2 q * (m ^ 2 + normSq2 p) := by
    rwa [div_eq_div_iff (ne_of_gt hp_den) (ne_of_gt hq_den)] at hns
  have hns_eq : normSq2 p = normSq2 q := by
    have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
    nlinarith
  have hom_eq : omega m p = omega m q := by
    unfold omega; rw [hns_eq]
  have h1 := congrArg Prod.fst hpq
  have h2 := congrArg Prod.snd hpq
  dsimp [relVel, smul2] at h1 h2
  rw [hom_eq] at h1 h2
  have hinv_ne : (omega m q)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hq_pos)
  exact Prod.ext (mul_left_cancel₀ hinv_ne h1) (mul_left_cancel₀ hinv_ne h2)

private lemma continuous_omega {m : ℝ} : Continuous (omega m) := by
  unfold omega normSq2 dot2
  fun_prop

private lemma continuous_relVel {m : ℝ} (hm : 0 < m) : Continuous (relVel m) := by
  unfold relVel smul2
  have hne : ∀ p : Vec2, omega m p ≠ 0 := fun p => ne_of_gt (omega_pos_of_pos hm p)
  exact Continuous.prodMk
    ((continuous_omega.inv₀ hne).mul continuous_fst)
    ((continuous_omega.inv₀ hne).mul continuous_snd)

private lemma continuous_p1 : Continuous (fun q : Vec2 × Vec2 => add2 (smul2 (1 / 2) q.1) q.2) := by
  unfold add2 smul2; fun_prop

private lemma continuous_p2 : Continuous (fun q : Vec2 × Vec2 => sub2 (smul2 (1 / 2) q.1) q.2) := by
  unfold sub2 smul2; fun_prop

private noncomputable def boxBump4 (q₀ : Vec2 × Vec2) (r : ℝ) (hr : 0 < r) (q : Vec2 × Vec2) : ℝ :=
  let b1 : ContDiffBump q₀.1.1 := ⟨r / 2, r, by positivity, by linarith⟩
  let b2 : ContDiffBump q₀.1.2 := ⟨r / 2, r, by positivity, by linarith⟩
  let b3 : ContDiffBump q₀.2.1 := ⟨r / 2, r, by positivity, by linarith⟩
  let b4 : ContDiffBump q₀.2.2 := ⟨r / 2, r, by positivity, by linarith⟩
  b1 q.1.1 * b2 q.1.2 * b3 q.2.1 * b4 q.2.2

private lemma boxBump4_contDiff (q₀ : Vec2 × Vec2) (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (boxBump4 q₀ r hr) := by
  unfold boxBump4
  dsimp only
  have h1 : ContDiff ℝ ∞ (fun q : Vec2 × Vec2 => q.1.1) := contDiff_fst.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun q : Vec2 × Vec2 => q.1.2) := contDiff_snd.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ (fun q : Vec2 × Vec2 => q.2.1) := contDiff_fst.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ (fun q : Vec2 × Vec2 => q.2.2) := contDiff_snd.comp contDiff_snd
  exact (((ContDiffBump.contDiff _).comp h1).mul ((ContDiffBump.contDiff _).comp h2)).mul
    ((ContDiffBump.contDiff _).comp h3) |>.mul ((ContDiffBump.contDiff _).comp h4)

private lemma boxBump4_nonneg (q₀ : Vec2 × Vec2) (r : ℝ) (hr : 0 < r) (q : Vec2 × Vec2) :
    0 ≤ boxBump4 q₀ r hr q := by
  unfold boxBump4; dsimp only
  exact mul_nonneg (mul_nonneg (mul_nonneg (ContDiffBump.nonneg _) (ContDiffBump.nonneg _))
    (ContDiffBump.nonneg _)) (ContDiffBump.nonneg _)

private lemma boxBump4_eq_one_of_mem_ball (q₀ : Vec2 × Vec2) (r : ℝ) (hr : 0 < r)
    {q : Vec2 × Vec2} (hq : q ∈ Metric.ball q₀ (r / 2)) :
    boxBump4 q₀ r hr q = 1 := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hq
  unfold boxBump4; dsimp only
  have h1 : (⟨r / 2, r, by positivity, by linarith⟩ : ContDiffBump q₀.1.1) q.1.1 = 1 :=
    ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall.mpr hq.1.1.le)
  have h2 : (⟨r / 2, r, by positivity, by linarith⟩ : ContDiffBump q₀.1.2) q.1.2 = 1 :=
    ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall.mpr hq.1.2.le)
  have h3 : (⟨r / 2, r, by positivity, by linarith⟩ : ContDiffBump q₀.2.1) q.2.1 = 1 :=
    ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall.mpr hq.2.1.le)
  have h4 : (⟨r / 2, r, by positivity, by linarith⟩ : ContDiffBump q₀.2.2) q.2.2 = 1 :=
    ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall.mpr hq.2.2.le)
  rw [h1, h2, h3, h4]; ring

private lemma boxBump4_zero_of_not_mem_closedBall (q₀ : Vec2 × Vec2) (r : ℝ) (hr : 0 < r)
    {q : Vec2 × Vec2} (hq : q ∉ Metric.closedBall q₀ r) :
    boxBump4 q₀ r hr q = 0 := by
  rw [Metric.mem_closedBall, not_le, Prod.dist_eq, lt_max_iff, Prod.dist_eq, Prod.dist_eq,
    lt_max_iff, lt_max_iff] at hq
  unfold boxBump4; dsimp only
  rcases hq with (h | h) | (h | h)
  · rw [ContDiffBump.zero_of_le_dist (⟨r / 2, r, by positivity, by linarith⟩ : ContDiffBump q₀.1.1) h.le]; ring
  · rw [ContDiffBump.zero_of_le_dist (⟨r / 2, r, by positivity, by linarith⟩ : ContDiffBump q₀.1.2) h.le]; ring
  · rw [ContDiffBump.zero_of_le_dist (⟨r / 2, r, by positivity, by linarith⟩ : ContDiffBump q₀.2.1) h.le]; ring
  · rw [ContDiffBump.zero_of_le_dist (⟨r / 2, r, by positivity, by linarith⟩ : ContDiffBump q₀.2.2) h.le]; ring

/-- Smooth finite partition of unity decomposing any smooth compactly supported `(P, k)` profile
`f` supported on `{ (P, k) | k ≠ 0 }` (which includes every physical patch `4 m² < E² - |P|²`)
into finitely many smooth compactly supported pieces `pieces i`, each supported inside `tsupport f`
and having disjoint two-particle velocities `p₁ = P/2 + k` vs `p₂ = P/2 - k`. -/
theorem sec6_disjoint_velocity_partition_of_unity
    (m : ℝ) (hm : 0 < m)
    (f : Vec2 × Vec2 → ℝ) (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (hk_ne : ∀ P k : Vec2, (P, k) ∈ tsupport f → k ≠ (0, 0)) :
    ∃ (N : ℕ) (pieces : Fin N → Vec2 × Vec2 → ℝ),
      (∀ i, ContDiff ℝ ∞ (pieces i) ∧ HasCompactSupport (pieces i) ∧
        tsupport (pieces i) ⊆ tsupport f) ∧
      (∀ i, DisjointVelocities m
        ((fun q : Vec2 × Vec2 => add2 (smul2 (1 / 2) q.1) q.2) '' tsupport (pieces i))
        ((fun q : Vec2 × Vec2 => sub2 (smul2 (1 / 2) q.1) q.2) '' tsupport (pieces i))) ∧
      (∀ q : Vec2 × Vec2, f q = ∑ i : Fin N, pieces i q) := by
  -- Step 1: Around each `q₀ ∈ tsupport f`, choose `r(q₀) > 0` so `closedBall q₀ r` has disjoint velocities.
  have hloc : ∀ q₀ : Vec2 × Vec2, q₀ ∈ tsupport f →
      ∃ r : ℝ, 0 < r ∧
        ∀ q₁ ∈ Metric.closedBall q₀ r, ∀ q₂ ∈ Metric.closedBall q₀ r,
          relVel m (add2 (smul2 (1 / 2) q₁.1) q₁.2) ≠
            relVel m (sub2 (smul2 (1 / 2) q₂.1) q₂.2) := by
    intro q₀ hq₀
    have hk0 : q₀.2 ≠ (0, 0) := hk_ne q₀.1 q₀.2 hq₀
    have hp_ne : add2 (smul2 (1 / 2) q₀.1) q₀.2 ≠ sub2 (smul2 (1 / 2) q₀.1) q₀.2 := by
      intro heq
      apply hk0
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp [add2, sub2, smul2] at h1 h2
      exact Prod.ext (by linarith) (by linarith)
    have hv_ne : relVel m (add2 (smul2 (1 / 2) q₀.1) q₀.2) ≠
        relVel m (sub2 (smul2 (1 / 2) q₀.1) q₀.2) :=
      fun h => hp_ne (relVel_injective hm h)
    set d₀ : ℝ := dist (relVel m (add2 (smul2 (1 / 2) q₀.1) q₀.2))
      (relVel m (sub2 (smul2 (1 / 2) q₀.1) q₀.2))
    have hd₀ : 0 < d₀ := dist_pos.mpr hv_ne
    have hc1 : ContinuousAt (fun q : Vec2 × Vec2 => relVel m (add2 (smul2 (1 / 2) q.1) q.2)) q₀ :=
      ((continuous_relVel hm).comp continuous_p1).continuousAt
    have hc2 : ContinuousAt (fun q : Vec2 × Vec2 => relVel m (sub2 (smul2 (1 / 2) q.1) q.2)) q₀ :=
      ((continuous_relVel hm).comp continuous_p2).continuousAt
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hc1 (d₀ / 3) (by positivity)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hc2 (d₀ / 3) (by positivity)
    refine ⟨min δ₁ δ₂ / 2, by positivity, fun q₁ hq₁ q₂ hq₂ heq => ?_⟩
    have hq₁' : dist q₁ q₀ < δ₁ :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp hq₁) (by linarith [min_le_left δ₁ δ₂, lt_min hδ₁ hδ₂])
    have hq₂' : dist q₂ q₀ < δ₂ :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp hq₂) (by linarith [min_le_right δ₁ δ₂, lt_min hδ₁ hδ₂])
    have hv1 : dist (relVel m (add2 (smul2 (1 / 2) q₁.1) q₁.2))
        (relVel m (add2 (smul2 (1 / 2) q₀.1) q₀.2)) < d₀ / 3 := h1 hq₁'
    have hv2 : dist (relVel m (sub2 (smul2 (1 / 2) q₂.1) q₂.2))
        (relVel m (sub2 (smul2 (1 / 2) q₀.1) q₀.2)) < d₀ / 3 := h2 hq₂'
    have htri : d₀ ≤ dist (relVel m (add2 (smul2 (1 / 2) q₀.1) q₀.2))
        (relVel m (add2 (smul2 (1 / 2) q₁.1) q₁.2)) +
      dist (relVel m (add2 (smul2 (1 / 2) q₁.1) q₁.2))
        (relVel m (sub2 (smul2 (1 / 2) q₀.1) q₀.2)) := dist_triangle _ _ _
    rw [dist_comm (relVel m (add2 (smul2 (1 / 2) q₀.1) q₀.2)), heq] at htri
    rw [heq] at hv1
    linarith
  -- Step 2: Compactness of `tsupport f` extracts a finite cover.
  choose r hr_pos hr_disj using fun q₀ : tsupport f => hloc q₀.1 q₀.2
  have hcov : tsupport f ⊆ ⋃ q₀ : tsupport f, Metric.ball q₀.1 (r q₀ / 2) :=
    fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨q, hq⟩))⟩
  obtain ⟨t, ht_cov⟩ := hf_supp.elim_finite_subcover
    (fun q₀ : tsupport f => Metric.ball q₀.1 (r q₀ / 2))
    (fun _ => Metric.isOpen_ball) hcov
  let e : Fin t.card ≃ t := t.equivFin.symm
  let b : Fin t.card → Vec2 × Vec2 → ℝ := fun i =>
    boxBump4 (e i).1.1 (r (e i).1) (hr_pos (e i).1)
  let S : Vec2 × Vec2 → ℝ := fun q => ∑ i : Fin t.card, b i q
  have hb_sm : ∀ i, ContDiff ℝ ∞ (b i) := fun i => boxBump4_contDiff _ _ _
  have hb_nn : ∀ i q, 0 ≤ b i q := fun i q => boxBump4_nonneg _ _ _ q
  have hS_sm : ContDiff ℝ ∞ S := ContDiff.sum fun i _ => hb_sm i
  have hS_pos : ∀ q ∈ tsupport f, 0 < S q := by
    intro q hq
    have hmem := ht_cov hq
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨q₀, hq₀_t, hq_ball⟩ := hmem
    let i₀ : Fin t.card := e.symm ⟨q₀, hq₀_t⟩
    have hi₀ : e i₀ = ⟨q₀, hq₀_t⟩ := e.apply_symm_apply _
    have hb1 : b i₀ q = 1 := by
      dsimp only [b]; rw [hi₀]
      exact boxBump4_eq_one_of_mem_ball q₀.1 (r q₀) (hr_pos q₀) hq_ball
    have hle : b i₀ q ≤ S q :=
      Finset.single_le_sum (fun i _ => hb_nn i q) (Finset.mem_univ i₀)
    linarith
  let pieces : Fin t.card → Vec2 × Vec2 → ℝ := fun i q =>
    if 0 < S q then (b i q / S q) * f q else 0
  refine ⟨t.card, pieces, ?_, ?_, ?_⟩
  · intro i
    have htsupp_sub : tsupport (pieces i) ⊆ tsupport f := by
      refine closure_minimal ?_ (isClosed_tsupport f)
      intro q hq
      rw [Function.mem_support] at hq
      by_contra hf0
      apply hq
      have hfq : f q = 0 := image_eq_zero_of_notMem_tsupport hf0
      simp [pieces, hfq]
    have hpi_sm : ContDiff ℝ ∞ (pieces i) := by
      rw [contDiff_iff_contDiffAt]
      intro q
      by_cases hqU : 0 < S q
      · have hopen : IsOpen { x : Vec2 × Vec2 | 0 < S x } :=
          isOpen_lt continuous_const hS_sm.continuous
        have heq : pieces i =ᶠ[nhds q] fun x => (b i x / S x) * f x := by
          filter_upwards [hopen.mem_nhds hqU] with x hx
          simp [pieces, hx]
        have hcd : ContDiffAt ℝ ∞ (fun x => (b i x / S x) * f x) q :=
          (((hb_sm i).contDiffAt).div hS_sm.contDiffAt (ne_of_gt hqU)).mul hf_sm.contDiffAt
        exact hcd.congr_of_eventuallyEq heq
      · have hnot : q ∉ tsupport f := fun h => hqU (hS_pos q h)
        have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
        have heq : pieces i =ᶠ[nhds q] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hnot] with x hx
          have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
          simp [pieces, hfx]
        exact contDiffAt_const.congr_of_eventuallyEq heq
    have hpi_supp : HasCompactSupport (pieces i) :=
      hf_supp.of_isClosed_subset (isClosed_tsupport (pieces i)) htsupp_sub
    exact ⟨hpi_sm, hpi_supp, htsupp_sub⟩
  · intro i
    have htsupp_ball : tsupport (pieces i) ⊆ Metric.closedBall (e i).1.1 (r (e i).1) := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro q hq
      rw [Function.mem_support] at hq
      by_contra hnot
      apply hq
      have hb0 : b i q = 0 := boxBump4_zero_of_not_mem_closedBall _ _ _ hnot
      simp [pieces, hb0]
    intro p₁ hp₁ p₂ hp₂
    obtain ⟨q₁, hq₁, rfl⟩ := hp₁
    obtain ⟨q₂, hq₂, rfl⟩ := hp₂
    exact hr_disj (e i).1 q₁ (htsupp_ball hq₁) q₂ (htsupp_ball hq₂)
  · intro q
    by_cases hqU : 0 < S q
    · have hsum : (∑ i : Fin t.card, pieces i q) = ((∑ i : Fin t.card, b i q) / S q) * f q := by
        simp only [pieces, hqU, ↓reduceIte, ← Finset.sum_mul, ← Finset.sum_div]
      rw [hsum, div_self (ne_of_gt hqU), one_mul]
    · have hnot : q ∉ tsupport f := fun h => hqU (hS_pos q h)
      have hfq : f q = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [pieces, hqU, hfq]

private lemma invBoostRel_neg_k (m : ℝ) (P k : Vec2) :
    invBoostRel m P (neg2 k) = neg2 (invBoostRel m P k) := by
  have hu : omega m (add2 (smul2 (1 / 2) P) (neg2 k)) + omega m (sub2 (smul2 (1 / 2) P) (neg2 k)) =
      omega m (add2 (smul2 (1 / 2) P) k) + omega m (sub2 (smul2 (1 / 2) P) k) := by
    have h1 : add2 (smul2 (1 / 2) P) (neg2 k) = sub2 (smul2 (1 / 2) P) k := by
      unfold add2 sub2 neg2 smul2; ext <;> ring
    have h2 : sub2 (smul2 (1 / 2) P) (neg2 k) = add2 (smul2 (1 / 2) P) k := by
      unfold add2 sub2 neg2 smul2; ext <;> ring
    rw [h1, h2, add_comm]
  have hd : dot2 P (neg2 k) = -dot2 P k := by unfold dot2 neg2; ring
  unfold invBoostRel
  dsimp only
  rw [hu, hd]
  unfold neg2
  ext <;> ring

private lemma invBoostDir_neg_k (m : ℝ) (P k : Vec2) :
    invBoostDir m P (neg2 k) = neg2 (invBoostDir m P k) := by
  unfold invBoostDir
  dsimp only
  rw [invBoostRel_neg_k]
  have hnorm : norm2 (neg2 (invBoostRel m P k)) = norm2 (invBoostRel m P k) := by
    unfold norm2 normSq2 dot2 neg2; congr 1; ring
  rw [hnorm]
  unfold smul2 neg2
  ext <;> ring

/-- Vanishing of the bosonic two-particle free inner product `freePair m Z g f` when `f` and `g`
have rest-frame relative-momentum directions supported in arcs `U, V ⊆ UnitCircle` that are
disjoint modulo the antipodal map. -/
theorem sec6_freePair_zero_of_disjoint_arcs
    (m Z : ℝ) (U V : Set UnitCircle)
    (f g : Vec2 × Vec2 → ℂ)
    (hf : ∀ p ∈ tsupport f, ∃ n ∈ U,
      invBoostDir m (add2 p.1 p.2) (smul2 (1 / 2) (sub2 p.1 p.2)) = n.1)
    (hg : ∀ p ∈ tsupport g, ∃ n ∈ V,
      invBoostDir m (add2 p.1 p.2) (smul2 (1 / 2) (sub2 p.1 p.2)) = n.1)
    (hdisj : DisjointModAntipodal U V) :
    freePair m Z g f = 0 := by
  unfold freePair
  have hzero : ∀ p : Vec2 × Vec2,
      starRingEnd ℂ (g p) * (f p + f (p.2, p.1)) *
        (((Z ^ 2 / ((2 * Real.pi) ^ 4 * 4 * omega m p.1 * omega m p.2) : ℝ) : ℂ)) = 0 := by
    intro p
    by_cases hgp : g p = 0
    · simp [hgp]
    · have hpg : p ∈ tsupport g := subset_tsupport g hgp
      obtain ⟨ng, hngV, hng_eq⟩ := hg p hpg
      have hfp : f p = 0 := by
        by_contra hne
        obtain ⟨nf, hnfU, hnf_eq⟩ := hf p (subset_tsupport f hne)
        have hEq : nf = ng := Subtype.ext (hnf_eq.symm.trans hng_eq)
        exact (hdisj nf hnfU).1 (hEq ▸ hngV)
      have hfp_sw : f (p.2, p.1) = 0 := by
        by_contra hne
        obtain ⟨nf, hnfU, hnf_eq⟩ := hf (p.2, p.1) (subset_tsupport f hne)
        have hP : add2 p.2 p.1 = add2 p.1 p.2 := by unfold add2; ext <;> ring
        have hk : smul2 (1 / 2) (sub2 p.2 p.1) = neg2 (smul2 (1 / 2) (sub2 p.1 p.2)) := by
          unfold smul2 sub2 neg2; ext <;> ring
        rw [hP, hk, invBoostDir_neg_k, hng_eq] at hnf_eq
        have hEq : antipodal nf = ng := by
          apply Subtype.ext
          change neg2 nf.1 = ng.1
          rw [← hnf_eq]
          unfold neg2; ext <;> ring
        exact (hdisj nf hnfU).2 (hEq ▸ hngV)
      simp [hfp, hfp_sw]
  simp_rw [hzero]
  exact integral_zero _ _

end IsingNontrivialScattering.Proofs
