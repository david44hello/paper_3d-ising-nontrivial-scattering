-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec4FourCurrent
import IsingNontrivialScattering.Proofs.Sec6BoostedWiring
import IsingNontrivialScattering.Proofs.Sec6Continuation
import IsingNontrivialScattering.Proofs.Sec6CookLimit
import IsingNontrivialScattering.Proofs.Sec6DisjointVelocityPartition
import IsingNontrivialScattering.Proofs.Sec6HilbertFourPoint
import IsingNontrivialScattering.Proofs.Sec6JointAnalytic
import IsingNontrivialScattering.Proofs.Sec6JumpFromHilbert
import IsingNontrivialScattering.Proofs.Sec6LSZDoubleJoin
import IsingNontrivialScattering.Proofs.Sec6LSZFromFixedDisk
import IsingNontrivialScattering.Proofs.Sec6Oscillatory
import IsingNontrivialScattering.Proofs.Sec6PoleFormulaAndSep
import IsingNontrivialScattering.Proofs.Sec6SubthresholdJoin

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators ContDiff Classical
open Filter Topology MeasureTheory

/-! ### Section 6.3–6.4 & Section 1: Final Join (`sec6_cook_limit_on_patch`,
`sec6_boundary_zero_on_arcs`, `prop_lszphysical`, `cor_lszangles`, `thm_main_scattering`)

Closes Proposition 6.3, Corollary 6.4, and Theorem 1.1 from `FixedDiskSystem`, `FourCurrentLatticeLimit`,
`FourCurrentTestedField`, `SourceSlabLimit`, `PairSpectralLimit` and `SpinPairFieldLimit` (each theorem names the ones it takes) with concrete momentum-space packets `PacketIn`. -/

private lemma isSmoothCompactProfile_weighted {m s c : ℝ} (hm : 0 < m)
    (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η)
    (f : Vec2 × Vec2 → ℂ) (hf : IsSmoothCompactProfile f) :
    IsSmoothCompactProfile (weightedAsymptoticProfile m s c η f) := by
  have hω : ContDiff ℝ ∞ (omega m) := by
    unfold omega normSq2 dot2
    refine ContDiff.sqrt (by fun_prop) (fun p => ne_of_gt (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]))
  have hlin : ContDiff ℝ ∞ (fun p : Vec2 × Vec2 => (add2 p.1 p.2, smul2 (1 / 2) (sub2 p.1 p.2))) := by
    unfold add2 sub2 smul2; fun_prop
  have h1 : ContDiff ℝ ∞ (fun p : Vec2 × Vec2 => omega m p.1) := hω.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : Vec2 × Vec2 => omega m p.2) := hω.comp contDiff_snd
  have hsm : ContDiff ℝ ∞ (weightedAsymptoticProfile m s c η f) := by
    have hη' : ContDiff ℝ ∞ (fun p : Vec2 × Vec2 => η (omega m p.1 + omega m p.2)) :=
      hη.comp (h1.add h2)
    have hexp' : ContDiff ℝ ∞ (fun p : Vec2 × Vec2 =>
        Complex.exp (-(((c * (omega m p.1 + omega m p.2) + ((omega m p.1 - omega m p.2) / 2) * s : ℝ) : ℂ)))) :=
      Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.mul (h1.add h2)).add (((h1.sub h2).div_const 2).mul contDiff_const))).neg)
    have hf' : ContDiff ℝ ∞ (fun p : Vec2 × Vec2 => f (add2 p.1 p.2, smul2 (1 / 2) (sub2 p.1 p.2))) :=
      hf.1.comp hlin
    exact (hη'.mul hexp').mul hf'
  let hequiv : Homeomorph (Vec2 × Vec2) (Vec2 × Vec2) :=
    { toFun := fun p => (add2 p.1 p.2, smul2 (1 / 2) (sub2 p.1 p.2))
      invFun := fun q => (add2 (smul2 (1 / 2) q.1) q.2, sub2 (smul2 (1 / 2) q.1) q.2)
      left_inv := fun ⟨p₁, p₂⟩ => by
        apply Prod.ext <;> (apply Prod.ext <;> (dsimp [add2, sub2, smul2]; ring))
      right_inv := fun ⟨P, k⟩ => by
        apply Prod.ext <;> (apply Prod.ext <;> (dsimp [add2, sub2, smul2]; ring))
      continuous_toFun := by unfold add2 sub2 smul2; fun_prop
      continuous_invFun := by unfold add2 sub2 smul2; fun_prop }
  have hsupp_fcomp : HasCompactSupport (fun p : Vec2 × Vec2 =>
      f (add2 p.1 p.2, smul2 (1 / 2) (sub2 p.1 p.2))) :=
    hf.2.comp_homeomorph hequiv
  exact ⟨hsm, hsupp_fcomp.mul_left⟩

private lemma Wout_zero {S : FourCurrentSystem} {SL : SourceSlabLimit S.source}
    (SP : SpinPairFieldLimit S SL) : SP.Wout (fun _ => 0) = 0 := by
  have h0 : IsSmoothCompactProfile (fun _ : Vec2 × Vec2 => (0 : ℂ)) :=
    ⟨contDiff_const, HasCompactSupport.zero⟩
  have h := SP.hWout_smul 0 (fun _ => 0) h0
  simpa using h

private lemma Win_zero {S : FourCurrentSystem} {SL : SourceSlabLimit S.source}
    (SP : SpinPairFieldLimit S SL) : SP.Win (fun _ => 0) = 0 := by
  have h0 : IsSmoothCompactProfile (fun _ : Vec2 × Vec2 => (0 : ℂ)) :=
    ⟨contDiff_const, HasCompactSupport.zero⟩
  have h := SP.hWin_smul 0 (fun _ => 0) h0
  simpa using h

/-- Named Join Lemma 1 (`sec6_cook_limit_on_patch`): extends Lemma 6.2 (`sec6_cook_limit_of_spinPair`)
to every smooth compactly supported real `(P, k)` profile supported away from `k = 0` (hence on
every physical patch) via `sec6_disjoint_velocity_partition_of_unity` and additivity of
`evolvedOrderedPair`, `SP.Wout`, and `SP.Win`. -/
theorem sec6_cook_limit_on_patch
    (S : FourCurrentSystem) (SL : SourceSlabLimit S.source) (SP : SpinPairFieldLimit S SL)
    (s c : ℝ) (hs : 2 < s) (hc : s / 2 + 1 < c) :
    ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (η : ℝ → ℂ), ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioo (2 * S.m - h₀) (2 * S.m + h₀) →
      ∀ (f : Vec2 × Vec2 → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        (∀ P k : Vec2, (P, k) ∈ tsupport f → k ≠ (0, 0)) →
        Tendsto (fun τ : ℝ => evolvedOrderedPair SP s c η τ (fun q => (f q : ℂ))) atTop
          (nhds (SP.Wout (weightedAsymptoticProfile S.m s c η (fun q => (f q : ℂ))))) ∧
        Tendsto (fun τ : ℝ => evolvedOrderedPair SP s c η τ (fun q => (f q : ℂ))) atBot
          (nhds (SP.Win (weightedAsymptoticProfile S.m s c η (fun q => (f q : ℂ))))) := by
  obtain ⟨h₁, hh₁, hcook⟩ := sec6_cook_limit_of_spinPair S SL SP s c hs hc
  refine ⟨min h₁ S.m, lt_min hh₁ S.hm_pos, fun η hη hηc hηs f hf_sm hf_supp hk_ne => ?_⟩
  have hηs' : tsupport η ⊆ Set.Ioo (2 * S.m - h₁) (2 * S.m + h₁) :=
    hηs.trans (Set.Ioo_subset_Ioo (by linarith [min_le_left h₁ S.m]) (by linarith [min_le_left h₁ S.m]))
  have hη0 : η 0 = 0 := by
    by_contra hne
    have hmem := hηs (subset_tsupport _ hne)
    linarith [hmem.1, min_le_right h₁ S.m, S.hm_pos]
  obtain ⟨N, pieces, hpieces_reg, hpieces_disj, hpieces_sum⟩ :=
    sec6_disjoint_velocity_partition_of_unity S.m S.hm_pos f hf_sm hf_supp hk_ne
  let piecesC : Fin N → Vec2 × Vec2 → ℂ := fun i q => (pieces i q : ℂ)
  have hpiecesC_prof : ∀ i, IsSmoothCompactProfile (piecesC i) := fun i =>
    ⟨Complex.ofRealCLM.contDiff.comp (hpieces_reg i).1,
     (hpieces_reg i).2.1.comp_left Complex.ofReal_zero⟩
  have hpiecesC_tsupp : ∀ i, tsupport (piecesC i) = tsupport (pieces i) := fun i => by
    unfold tsupport
    congr 1; ext q; simp [piecesC]
  have hpieces_lim : ∀ i : Fin N,
      Tendsto (fun τ : ℝ => evolvedOrderedPair SP s c η τ (piecesC i)) atTop
        (nhds (SP.Wout (weightedAsymptoticProfile S.m s c η (piecesC i)))) ∧
      Tendsto (fun τ : ℝ => evolvedOrderedPair SP s c η τ (piecesC i)) atBot
        (nhds (SP.Win (weightedAsymptoticProfile S.m s c η (piecesC i)))) := fun i => by
    refine hcook η hη hηc hηs' (piecesC i) (hpiecesC_prof i) ?_
    rw [hpiecesC_tsupp i]
    exact hpieces_disj i
  have hfeq : (fun q : Vec2 × Vec2 => (f q : ℂ)) = fun q => ∑ i ∈ (Finset.univ : Finset (Fin N)), piecesC i q := by
    funext q; rw [hpieces_sum q]; simp [piecesC]
  have hev_sum : ∀ (t : Finset (Fin N)) (τ : ℝ),
      evolvedOrderedPair SP s c η τ (fun q => ∑ i ∈ t, piecesC i q) =
        ∑ i ∈ t, evolvedOrderedPair SP s c η τ (piecesC i) := by
    intro t τ
    induction t using Finset.induction_on with
    | empty =>
      simpa using sec6_evolvedOrderedPair_zero S SL SP s c hs hc η hη hηc hη0 τ
    | @insert a s' ha ih =>
      have hs'_prof : IsSmoothCompactProfile (fun q => ∑ i ∈ s', piecesC i q) := by
        refine ⟨ContDiff.sum fun i _ => (hpiecesC_prof i).1, ?_⟩
        have hsub : tsupport (fun q => ∑ i ∈ s', piecesC i q) ⊆ ⋃ i ∈ s', tsupport (piecesC i) := by
          refine closure_minimal ?_ (s'.finite_toSet.isClosed_biUnion fun i _ => isClosed_tsupport _)
          intro q hq
          rw [Function.mem_support] at hq
          by_contra hnot
          apply hq
          simp only [Set.mem_iUnion, not_exists] at hnot
          exact Finset.sum_eq_zero fun i hi => image_eq_zero_of_notMem_tsupport (hnot i hi)
        exact (s'.isCompact_biUnion fun i _ => (hpiecesC_prof i).2).of_isClosed_subset
          (isClosed_tsupport _) hsub
      have hfun : (fun q => ∑ i ∈ insert a s', piecesC i q) =
          fun q => piecesC a q + ∑ i ∈ s', piecesC i q := by
        funext q; exact Finset.sum_insert ha
      rw [hfun, sec6_evolvedOrderedPair_add S SL SP s c hs hc η hη hηc hη0 τ _ _ (hpiecesC_prof a) hs'_prof,
        ih, Finset.sum_insert ha]
  have hw_sum : ∀ (t : Finset (Fin N)),
      SP.Wout (weightedAsymptoticProfile S.m s c η (fun q => ∑ i ∈ t, piecesC i q)) =
        ∑ i ∈ t, SP.Wout (weightedAsymptoticProfile S.m s c η (piecesC i)) ∧
      SP.Win (weightedAsymptoticProfile S.m s c η (fun q => ∑ i ∈ t, piecesC i q)) =
        ∑ i ∈ t, SP.Win (weightedAsymptoticProfile S.m s c η (piecesC i)) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have hw0 : weightedAsymptoticProfile S.m s c η (fun _ => 0) = fun _ => 0 := by
        funext p; simp [weightedAsymptoticProfile]
      simp [hw0, Wout_zero, Win_zero]
    | @insert a s' ha ih =>
      have hs'_prof : IsSmoothCompactProfile (fun q => ∑ i ∈ s', piecesC i q) := by
        refine ⟨ContDiff.sum fun i _ => (hpiecesC_prof i).1, ?_⟩
        have hsub : tsupport (fun q => ∑ i ∈ s', piecesC i q) ⊆ ⋃ i ∈ s', tsupport (piecesC i) := by
          refine closure_minimal ?_ (s'.finite_toSet.isClosed_biUnion fun i _ => isClosed_tsupport _)
          intro q hq; rw [Function.mem_support] at hq; by_contra hnot; apply hq
          simp only [Set.mem_iUnion, not_exists] at hnot
          exact Finset.sum_eq_zero fun i hi => image_eq_zero_of_notMem_tsupport (hnot i hi)
        exact (s'.isCompact_biUnion fun i _ => (hpiecesC_prof i).2).of_isClosed_subset
          (isClosed_tsupport _) hsub
      have hw_add : weightedAsymptoticProfile S.m s c η (fun q => ∑ i ∈ insert a s', piecesC i q) =
          fun p => weightedAsymptoticProfile S.m s c η (piecesC a) p +
            weightedAsymptoticProfile S.m s c η (fun q => ∑ i ∈ s', piecesC i q) p := by
        funext p; simp only [weightedAsymptoticProfile, Finset.sum_insert ha]; ring
      rw [hw_add, SP.hWout_add _ _ (isSmoothCompactProfile_weighted S.hm_pos η hη _ (hpiecesC_prof a))
          (isSmoothCompactProfile_weighted S.hm_pos η hη _ hs'_prof),
        SP.hWin_add _ _ (isSmoothCompactProfile_weighted S.hm_pos η hη _ (hpiecesC_prof a))
          (isSmoothCompactProfile_weighted S.hm_pos η hη _ hs'_prof),
        ih.1, ih.2, Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨rfl, rfl⟩
  rw [hfeq]
  have h1 : (fun τ : ℝ => evolvedOrderedPair SP s c η τ (fun q => ∑ i ∈ Finset.univ, piecesC i q)) =
      fun τ => ∑ i ∈ Finset.univ, evolvedOrderedPair SP s c η τ (piecesC i) :=
    funext fun τ => hev_sum Finset.univ τ
  rw [h1, (hw_sum Finset.univ).1, (hw_sum Finset.univ).2]
  exact ⟨tendsto_finsetSum Finset.univ fun i _ => (hpieces_lim i).1,
         tendsto_finsetSum Finset.univ fun i _ => (hpieces_lim i).2⟩

private lemma physicalPatch_rP_le {m ε₀ rP₀ : ℝ} {I₀ : Set ℝ}
    (hm : 0 < m) (hε₀ : 0 < ε₀) (hε1 : ε₀ ≤ 1) (hpatch : IsPhysicalPatch m ε₀ I₀ rP₀) :
    rP₀ ^ 2 ≤ ε₀ * (4 * m + 1) := by
  obtain ⟨_, ⟨E, hE⟩, hIsub, hrP0, hkin⟩ := hpatch
  have hE_lt : E < 2 * m + ε₀ := (hIsub hE).2
  have hE_gt : 2 * m < E := (hIsub hE).1
  by_contra hgt
  have hlt : ε₀ * (4 * m + 1) < rP₀ ^ 2 := lt_of_not_ge hgt
  have hr_pos : 0 < Real.sqrt (ε₀ * (4 * m + 1)) := Real.sqrt_pos.mpr (by positivity)
  have hr_lt : Real.sqrt (ε₀ * (4 * m + 1)) < rP₀ := by
    have h1 : Real.sqrt (ε₀ * (4 * m + 1)) < Real.sqrt (rP₀ ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) hlt
    rwa [Real.sqrt_sq hrP0.le] at h1
  let P : Vec2 := (Real.sqrt (ε₀ * (4 * m + 1)), 0)
  have hP_ball : P ∈ ball2 rP₀ := by
    change norm2 P < rP₀
    have hnp : norm2 P = Real.sqrt (ε₀ * (4 * m + 1)) := by
      unfold norm2 normSq2 dot2 P
      rw [mul_zero, add_zero, Real.mul_self_sqrt (by positivity)]
    rw [hnp]; exact hr_lt
  have hP_nsq : normSq2 P = ε₀ * (4 * m + 1) := by
    unfold normSq2 dot2 P
    have : Real.sqrt (ε₀ * (4 * m + 1)) * Real.sqrt (ε₀ * (4 * m + 1)) = ε₀ * (4 * m + 1) :=
      Real.mul_self_sqrt (by positivity)
    linarith
  have h4 := hkin E hE P hP_ball
  rw [hP_nsq] at h4
  nlinarith

private lemma physicalPatch_k_ne_zero {m ε₀ rP₀ : ℝ} {I₀ : Set ℝ}
    (_hm : 0 < m) (hpatch : IsPhysicalPatch m ε₀ I₀ rP₀)
    {P k : Vec2} (hP : P ∈ ball2 rP₀)
    (hOm : omega m (add2 (smul2 (1 / 2) P) k) + omega m (sub2 (smul2 (1 / 2) P) k) ∈ I₀) :
    k ≠ (0, 0) := by
  intro hk0
  subst hk0
  have h4 := hpatch.2.2.2.2 _ hOm P hP
  have h1 : add2 (smul2 (1 / 2) P) (0, 0) = smul2 (1 / 2) P := by unfold add2 smul2; ext <;> ring
  have h2 : sub2 (smul2 (1 / 2) P) (0, 0) = smul2 (1 / 2) P := by unfold sub2 smul2; ext <;> ring
  rw [h1, h2] at h4
  have hns : normSq2 (smul2 (1 / 2) P) = normSq2 P / 4 := by
    unfold normSq2 dot2 smul2; ring
  have hsq : omega m (smul2 (1 / 2) P) ^ 2 = m ^ 2 + normSq2 P / 4 := by
    unfold omega; rw [hns]
    exact Real.sq_sqrt (by unfold normSq2 dot2; nlinarith [sq_nonneg P.1, sq_nonneg P.2])
  nlinarith

private lemma physicalPatch_norm_k_lt {m ε₀ r_F : ℝ} (hm : 0 < m) (hε₀ : 0 < ε₀) (hε1 : ε₀ ≤ 1)
    (hrF : 0 < r_F) (hεF : ε₀ * (2 * m + 1) ≤ r_F ^ 2)
    {P k : Vec2}
    (hOm : omega m (add2 (smul2 (1 / 2) P) k) + omega m (sub2 (smul2 (1 / 2) P) k) < 2 * m + ε₀) :
    norm2 k < r_F := by
  set p₁ : Vec2 := add2 (smul2 (1 / 2) P) k
  set p₂ : Vec2 := sub2 (smul2 (1 / 2) P) k
  have hnn1 : 0 ≤ normSq2 p₁ := by unfold normSq2 dot2; nlinarith [sq_nonneg p₁.1, sq_nonneg p₁.2]
  have hnn2 : 0 ≤ normSq2 p₂ := by unfold normSq2 dot2; nlinarith [sq_nonneg p₂.1, sq_nonneg p₂.2]
  have hm1 : m ≤ omega m p₁ := by
    unfold omega; calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
      _ ≤ Real.sqrt (m ^ 2 + normSq2 p₁) := Real.sqrt_le_sqrt (by linarith)
  have hm2 : m ≤ omega m p₂ := by
    unfold omega; calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
      _ ≤ Real.sqrt (m ^ 2 + normSq2 p₂) := Real.sqrt_le_sqrt (by linarith)
  have hlt1 : omega m p₁ < m + ε₀ := by linarith
  have hlt2 : omega m p₂ < m + ε₀ := by linarith
  have hsq1 : m ^ 2 + normSq2 p₁ < (m + ε₀) ^ 2 := by
    have h := Real.sq_sqrt (show 0 ≤ m ^ 2 + normSq2 p₁ by nlinarith)
    have hpos : 0 ≤ omega m p₁ := by linarith
    nlinarith [show omega m p₁ ^ 2 = m ^ 2 + normSq2 p₁ from h]
  have hsq2 : m ^ 2 + normSq2 p₂ < (m + ε₀) ^ 2 := by
    have h := Real.sq_sqrt (show 0 ≤ m ^ 2 + normSq2 p₂ by nlinarith)
    have hpos : 0 ≤ omega m p₂ := by linarith
    nlinarith [show omega m p₂ ^ 2 = m ^ 2 + normSq2 p₂ from h]
  have hpara : normSq2 p₁ + normSq2 p₂ = normSq2 P / 2 + 2 * normSq2 k := by
    unfold p₁ p₂ normSq2 dot2 add2 sub2 smul2; ring
  have hPnn : 0 ≤ normSq2 P := by unfold normSq2 dot2; nlinarith [sq_nonneg P.1, sq_nonneg P.2]
  have hk_sq_lt : normSq2 k < r_F ^ 2 := by nlinarith
  have hknn : 0 ≤ normSq2 k := by unfold normSq2 dot2; nlinarith [sq_nonneg k.1, sq_nonneg k.2]
  calc norm2 k = Real.sqrt (normSq2 k) := rfl
    _ < Real.sqrt (r_F ^ 2) := Real.sqrt_lt_sqrt hknn hk_sq_lt
    _ = r_F := Real.sqrt_sq hrF.le

/-- Named Join Lemma 2 (`sec6_boundary_zero_on_arcs`): for any `S : LSZDoubleSystem`, vanishing
of connected scattering on open rest-frame arcs `U, V` forces `S.upperBoundaryZeroAt I₀ rP₀ n₁ n₂`
for every `n₁ ∈ U, n₂ ∈ V`. -/
theorem sec6_boundary_zero_on_arcs
    (S : LSZDoubleSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (T : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (SP : SpinPairFieldLimit S.fourCurrent SL) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (I₀ : Set ℝ) (rP₀ : ℝ) (U V : Set UnitCircle),
        IsPhysicalPatch S.m ε₀ I₀ rP₀ → IsOpen U → IsOpen V →
        (∀ f g : Vec2 × Vec2 → ℂ,
          PacketIn S.m I₀ rP₀ U f → PacketIn S.m I₀ rP₀ V g → SP.connectedAmp g f = 0) →
        ∀ n₁ ∈ U, ∀ n₂ ∈ V, S.upperBoundaryZeroAt I₀ rP₀ n₁ n₂ := by
  obtain ⟨r_k, r', B₁, C_A, ρ₀, hrk_pos, _, hr'_pos, _, _, _, _,
      _, _, _, _, _, hclause_c, _, _, _, _⟩ := lem_lszdouble_of_system S E T SL
  let r_F : ℝ := min r_k r'
  have hrF_pos : 0 < r_F := lt_min hrk_pos hr'_pos
  have hFTest_holo : ∀ (k k' : Vec2), norm2 k < r_F → norm2 k' < r_F →
      ∀ (φ : Vec2 → ℂ), Measurable φ → (∃ M_φ : ℝ, ∀ P : Vec2, ‖φ P‖ ≤ M_φ) →
        (∀ P : Vec2, ¬ norm2 P < r_F → φ P = 0) →
        DifferentiableOn ℂ (fun z => S.FTest z φ (ofRealVec2 k) (ofRealVec2 k'))
          (slitDisk (2 * S.m) r_F) := by
    intro k k' hk hk' φ hφm ⟨M_φ, hM⟩ hφs
    have hM' : ∀ P : Vec2, ‖φ P‖ ≤ max M_φ 0 := fun P => (hM P).trans (le_max_left _ _)
    have hφs' : ∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0 := fun P hP =>
      hφs P (fun hlt => hP (lt_of_lt_of_le hlt (min_le_left _ _)))
    exact (hclause_c k k' (lt_of_lt_of_le hk (min_le_left _ _))
      (lt_of_lt_of_le hk' (min_le_left _ _)) φ (max M_φ 0) (le_max_right _ _) hφm hM' hφs').2
  have hFTest_sub : ∀ (z : ℝ), 0 < z → z < 2 * S.m → 2 * S.m - z < r_F →
      ∀ (k k' : Vec2), norm2 k < r_F → norm2 k' < r_F →
      ∀ (φ : Vec2 → ℂ), Measurable φ → (∃ M_φ : ℝ, ∀ P : Vec2, ‖φ P‖ ≤ M_φ) →
        (∀ P : Vec2, ¬ norm2 P < r_F → φ P = 0) →
        S.FTest (z : ℂ) φ (ofRealVec2 k) (ofRealVec2 k') =
          ∫ P : Vec2, φ P * ∫ p : ℝ × Vec2 × Vec2,
            Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * ((dot2 k p.2.1 - dot2 k' p.2.2 : ℝ) : ℂ)) *
              fixedDiskCT (UpsiDensOf S.fourCurrent) p.1 P S.s p.2.1 S.s' p.2.2 := by
    intro z hz0 hz2m hclose k k' hk hk' φ hφm ⟨M_φ, hM⟩ hφs
    have hM' : ∀ P : Vec2, ‖φ P‖ ≤ max M_φ 0 := fun P => (hM P).trans (le_max_left _ _)
    have hφs' : ∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0 := fun P hP =>
      hφs P (fun hlt => hP (lt_of_lt_of_le hlt (min_le_left _ _)))
    have heq := (hclause_c k k' (lt_of_lt_of_le hk (min_le_left _ _))
      (lt_of_lt_of_le hk' (min_le_left _ _)) φ (max M_φ 0) (le_max_right _ _) hφm hM' hφs').1
      z hz0 hz2m hclose
    rw [← heq]
    congr 1; funext P; congr 1
    unfold FVal FixedDiskSystem.FVal UpsiDensOf
    congr 1; funext p; congr 2
    unfold cdot2 ofRealVec2 dot2
    push_cast; ring
  let c : ℝ := max (S.s / 2) (S.s' / 2) + 2
  have hc_s : S.s / 2 + 1 < c := by dsimp [c]; linarith [le_max_left (S.s / 2) (S.s' / 2)]
  have hc_s' : S.s' / 2 + 1 < c := by dsimp [c]; linarith [le_max_right (S.s / 2) (S.s' / 2)]
  obtain ⟨h₀_t4, rP_t4, hh0_t4, hrP_t4, hT4⟩ :=
    sec6_testedJump_tendsto_hilbert_jump S E SL SP r_F hrF_pos hFTest_holo hFTest_sub
  obtain ⟨eps_t5, rP_t5, heps_t5, hrP_t5, hT5⟩ := sec6_testedJump_pole_representation S
  obtain ⟨eps_t6, rP_t6, heps_t6, hrP_t6, hT6⟩ := sec6_packet_separation_of_lszDouble S
  obtain ⟨eps_an, rP_an, heps_an, _, hrP_an, hall_int, _, _⟩ := sec6_lsz_boosted_all_analyticity S
  obtain ⟨h₀_s, hh0_s, hCook_s⟩ := sec6_cook_limit_on_patch S.fourCurrent SL SP S.s c S.hs_gt hc_s
  obtain ⟨h₀_s', hh0_s', hCook_s'⟩ := sec6_cook_limit_on_patch S.fourCurrent SL SP S.s' c S.hs'_gt hc_s'
  let rP_min : ℝ := min rP_t4 (min rP_t5 (min rP_t6 rP_an))
  have hrP_min : 0 < rP_min := lt_min hrP_t4 (lt_min hrP_t5 (lt_min hrP_t6 hrP_an))
  let ε₁ : ℝ := min (min eps_t5 eps_t6) (min eps_an (min h₀_t4 (min h₀_s h₀_s')))
  have hε₁_pos : 0 < ε₁ :=
    lt_min (lt_min heps_t5 heps_t6) (lt_min heps_an (lt_min hh0_t4 (lt_min hh0_s hh0_s')))
  let ε₂ : ℝ := min 1 (min S.m (min (rP_min ^ 2 / (4 * S.m + 1)) (r_F ^ 2 / (2 * S.m + 1))))
  have hε₂_pos : 0 < ε₂ :=
    lt_min zero_lt_one (lt_min S.hm_pos (lt_min (div_pos (sq_pos_of_pos hrP_min) (by linarith [S.hm_pos]))
      (div_pos (sq_pos_of_pos hrF_pos) (by linarith [S.hm_pos]))))
  let ε₀ : ℝ := min ε₁ ε₂
  have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos hε₂_pos
  refine ⟨ε₀, hε₀_pos, fun I₀ rP₀ U V hpatch hU_open hV_open hall_zero n₁ hn₁ n₂ hn₂ => ?_⟩
  have hε0_le_1 : ε₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε0_le_t5 : ε₀ ≤ eps_t5 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε0_le_t6 : ε₀ ≤ eps_t6 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε0_le_an : ε₀ ≤ eps_an := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε0_le_t4 : ε₀ ≤ h₀_t4 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε0_le_s : ε₀ ≤ h₀_s :=
    (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hε0_le_s' : ε₀ ≤ h₀_s' :=
    (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hε0_rP : ε₀ * (4 * S.m + 1) ≤ rP_min ^ 2 := by
    have h1 : ε₀ ≤ rP_min ^ 2 / (4 * S.m + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact (le_div_iff₀ (by linarith [S.hm_pos])).mp h1
  have hε0_rF : ε₀ * (2 * S.m + 1) ≤ r_F ^ 2 := by
    have h1 : ε₀ ≤ r_F ^ 2 / (2 * S.m + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact (le_div_iff₀ (by linarith [S.hm_pos])).mp h1
  have hrP0_le_min : rP₀ ≤ rP_min := by
    have hsq := (physicalPatch_rP_le S.hm_pos hε₀_pos hε0_le_1 hpatch).trans hε0_rP
    have hrP0_pos : 0 < rP₀ := hpatch.2.2.2.1
    nlinarith
  have hrP0_t4 : rP₀ ≤ rP_t4 := hrP0_le_min.trans (min_le_left _ _)
  have hrP0_t5 : rP₀ ≤ rP_t5 := hrP0_le_min.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrP0_t6 : rP₀ ≤ rP_t6 := hrP0_le_min.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrP0_an : rP₀ ≤ rP_an := hrP0_le_min.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hpatch_t5 : IsPhysicalPatch S.m eps_t5 I₀ rP₀ :=
    ⟨hpatch.1, hpatch.2.1, hpatch.2.2.1.trans (Set.Ioo_subset_Ioo_right (by linarith)), hpatch.2.2.2.1, hpatch.2.2.2.2⟩
  have hpatch_t6 : IsPhysicalPatch S.m eps_t6 I₀ rP₀ :=
    ⟨hpatch.1, hpatch.2.1, hpatch.2.2.1.trans (Set.Ioo_subset_Ioo_right (by linarith)), hpatch.2.2.2.1, hpatch.2.2.2.2⟩
  have hpatch_an : IsPhysicalPatch S.m eps_an I₀ rP₀ :=
    ⟨hpatch.1, hpatch.2.1, hpatch.2.2.1.trans (Set.Ioo_subset_Ioo_right (by linarith)), hpatch.2.2.2.1, hpatch.2.2.2.2⟩
  have hU0_zero :
      ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I₀ →
      ∀ (f g : Vec2 × Vec2 → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ContDiff ℝ ∞ g → HasCompactSupport g →
        (∀ P k, (P, k) ∈ tsupport f → P ∈ ball2 rP₀ ∧
          omega S.m (add2 (smul2 (1 / 2) P) k) + omega S.m (sub2 (smul2 (1 / 2) P) k) ∈ I₀ ∧
          ∃ n ∈ U, invBoostDir S.m P k = n.1) →
        (∀ P k, (P, k) ∈ tsupport g → P ∈ ball2 rP₀ ∧
          omega S.m (add2 (smul2 (1 / 2) P) k) + omega S.m (sub2 (smul2 (1 / 2) P) k) ∈ I₀ ∧
          ∃ n ∈ V, invBoostDir S.m P k = n.1) →
        (∫ θ₁ in Set.Ioc (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioc (-Real.pi) Real.pi,
          let W : ℝ → Vec2 → ℝ → ℝ := fun E P θ => η E * Real.exp (-c * E) * boostJac S.m E P θ
          upperBoundary S (fun E P => W E P θ₁ * W E P θ₂ *
            f (P, boostK S.m E P (Real.cos θ₁, Real.sin θ₁)) *
            g (P, boostK S.m E P (Real.cos θ₂, Real.sin θ₂))) θ₁ θ₂) = 0 := by
    intro η hη_sm hη_supp hη_sub f g hf_sm hf_supp hg_sm hg_supp hf_loc hg_loc
    obtain ⟨U_t, D_t, hU_sm, hU_supp, hD_sm, hD_supp, hU0_eq, hT5_lim⟩ :=
      hT5 I₀ rP₀ hrP0_t5 hpatch_t5 c η hη_sm hη_supp hη_sub f g hf_sm hf_supp hg_sm hg_supp
        (fun P k hpk => ⟨(hf_loc P k hpk).1, (hf_loc P k hpk).2.1⟩)
        (fun P k hpk => ⟨(hg_loc P k hpk).1, (hg_loc P k hpk).2.1⟩)
    rw [← hU0_eq]
    have hη_t4 : tsupport η ⊆ Set.Ioo (2 * S.m) (2 * S.m + h₀_t4) :=
      hη_sub.trans (hpatch.2.2.1.trans (Set.Ioo_subset_Ioo_right (by linarith)))
    have hT4_lim := hT4 c hc_s hc_s' η hη_sm hη_supp hη_t4 f g hf_sm hf_supp hg_sm hg_supp
      (fun P k hpk =>
        ⟨lt_of_lt_of_le (hf_loc P k hpk).1 hrP0_t4,
         physicalPatch_norm_k_lt S.hm_pos hε₀_pos hε0_le_1 hrF_pos hε0_rF
           (hpatch.2.2.1 (hf_loc P k hpk).2.1).2,
         (hpatch.2.2.1.trans (Set.Ioo_subset_Ioo_right (by linarith))) (hf_loc P k hpk).2.1⟩)
      (fun P k hpk =>
        ⟨lt_of_lt_of_le (hg_loc P k hpk).1 hrP0_t4,
         physicalPatch_norm_k_lt S.hm_pos hε₀_pos hε0_le_1 hrF_pos hε0_rF
           (hpatch.2.2.1 (hg_loc P k hpk).2.1).2,
         (hpatch.2.2.1.trans (Set.Ioo_subset_Ioo_right (by linarith))) (hg_loc P k hpk).2.1⟩)
    let ηC : ℝ → ℂ := fun x => (η x : ℂ)
    let fC : Vec2 × Vec2 → ℂ := fun q => (f q : ℂ)
    let gC : Vec2 × Vec2 → ℂ := fun q => (g q : ℂ)
    let f₀ : Vec2 × Vec2 → ℂ := weightedAsymptoticProfile S.m S.s c ηC fC
    let g₀ : Vec2 × Vec2 → ℂ := weightedAsymptoticProfile S.m S.s' c ηC gC
    have hEq_tau : ∀ τ : ℝ,
        ((2 * Real.pi : ℂ) ^ 6 * (2 * Real.pi * Complex.I))⁻¹ *
          (poleMinus2D U_t τ - polePlus2D D_t τ) =
        inner ℂ (evolvedOrderedPair SP S.s' c ηC τ gC)
          (evolvedOrderedPair SP S.s c ηC (-τ) fC) -
        freePair S.m S.fourCurrent.Z g₀ f₀ := fun τ =>
      tendsto_nhds_unique (hT5_lim τ) (hT4_lim τ)
    have hηC_sm : ContDiff ℝ ∞ ηC := Complex.ofRealCLM.contDiff.comp hη_sm
    have hηC_supp : HasCompactSupport ηC := hη_supp.comp_left Complex.ofReal_zero
    have hηC_tsupp : tsupport ηC = tsupport η := by
      unfold tsupport; congr 1; ext x; simp [ηC]
    have hf_kne : ∀ P k : Vec2, (P, k) ∈ tsupport f → k ≠ (0, 0) := fun P k hpk =>
      physicalPatch_k_ne_zero S.hm_pos hpatch (hf_loc P k hpk).1 (hf_loc P k hpk).2.1
    have hg_kne : ∀ P k : Vec2, (P, k) ∈ tsupport g → k ≠ (0, 0) := fun P k hpk =>
      physicalPatch_k_ne_zero S.hm_pos hpatch (hg_loc P k hpk).1 (hg_loc P k hpk).2.1
    have hlim_g : Tendsto (fun τ : ℝ => evolvedOrderedPair SP S.s' c ηC τ gC) atTop (nhds (SP.Wout g₀)) := by
      have h := (hCook_s' ηC hηC_sm hηC_supp (by
        rw [hηC_tsupp, S.hm_eq]
        exact hη_sub.trans (hpatch.2.2.1.trans (Set.Ioo_subset_Ioo (by linarith) (by linarith))))
        g hg_sm hg_supp hg_kne).1
      simpa [g₀, S.hm_eq] using h
    have hlim_f : Tendsto (fun τ : ℝ => evolvedOrderedPair SP S.s c ηC (-τ) fC) atTop (nhds (SP.Win f₀)) := by
      have h := (hCook_s ηC hηC_sm hηC_supp (by
        rw [hηC_tsupp, S.hm_eq]
        exact hη_sub.trans (hpatch.2.2.1.trans (Set.Ioo_subset_Ioo (by linarith) (by linarith))))
        f hf_sm hf_supp hf_kne).2
      have hcomp := h.comp tendsto_neg_atTop_atBot
      simpa [f₀, fC, S.hm_eq, Function.comp_def] using hcomp
    have hRHS_lim : Tendsto (fun τ : ℝ =>
        inner ℂ (evolvedOrderedPair SP S.s' c ηC τ gC)
          (evolvedOrderedPair SP S.s c ηC (-τ) fC) -
        freePair S.m S.fourCurrent.Z g₀ f₀) atTop
        (nhds (SP.connectedAmp g₀ f₀)) := by
      have hinner : Tendsto (fun τ : ℝ =>
          inner ℂ (evolvedOrderedPair SP S.s' c ηC τ gC)
            (evolvedOrderedPair SP S.s c ηC (-τ) fC)) atTop (nhds (inner ℂ (SP.Wout g₀) (SP.Win f₀))) :=
        hlim_g.inner hlim_f
      simpa [SpinPairFieldLimit.connectedAmp, S.hm_eq] using hinner.sub_const _
    have hf₀_pack : PacketIn S.m I₀ rP₀ U f₀ := by
      refine ⟨isSmoothCompactProfile_weighted S.hm_pos ηC hηC_sm fC
        ⟨Complex.ofRealCLM.contDiff.comp hf_sm, hf_supp.comp_left Complex.ofReal_zero⟩, ?_⟩
      intro p hp
      have hmap : Continuous (fun q : Vec2 × Vec2 => (add2 q.1 q.2, smul2 (1 / 2) (sub2 q.1 q.2))) := by
        unfold add2 sub2 smul2; fun_prop
      have hmem_f : (add2 p.1 p.2, smul2 (1 / 2) (sub2 p.1 p.2)) ∈ tsupport f := by
        have hsub : tsupport f₀ ⊆ (fun q : Vec2 × Vec2 => (add2 q.1 q.2, smul2 (1 / 2) (sub2 q.1 q.2))) ⁻¹' tsupport f := by
          refine closure_minimal ?_ ((isClosed_tsupport f).preimage hmap)
          intro q hq; rw [Function.mem_support] at hq
          by_contra hnot; apply hq
          have h0 : f (add2 q.1 q.2, smul2 (1 / 2) (sub2 q.1 q.2)) = 0 := image_eq_zero_of_notMem_tsupport hnot
          change (ηC _ * Complex.exp _ * (f (add2 q.1 q.2, smul2 (1 / 2) (sub2 q.1 q.2)) : ℂ)) = 0
          rw [h0, Complex.ofReal_zero, mul_zero]
        exact hsub hp
      have hloc := hf_loc (add2 p.1 p.2) (smul2 (1 / 2) (sub2 p.1 p.2)) hmem_f
      have e1 : add2 (smul2 (1 / 2) (add2 p.1 p.2)) (smul2 (1 / 2) (sub2 p.1 p.2)) = p.1 := by
        ext <;> simp only [add2, sub2, smul2] <;> ring
      have e2 : sub2 (smul2 (1 / 2) (add2 p.1 p.2)) (smul2 (1 / 2) (sub2 p.1 p.2)) = p.2 := by
        ext <;> simp only [add2, sub2, smul2] <;> ring
      rw [e1, e2] at hloc
      exact ⟨hloc.2.1, hloc.1, hloc.2.2⟩
    have hg₀_pack : PacketIn S.m I₀ rP₀ V g₀ := by
      refine ⟨isSmoothCompactProfile_weighted S.hm_pos ηC hηC_sm gC
        ⟨Complex.ofRealCLM.contDiff.comp hg_sm, hg_supp.comp_left Complex.ofReal_zero⟩, ?_⟩
      intro p hp
      have hmap : Continuous (fun q : Vec2 × Vec2 => (add2 q.1 q.2, smul2 (1 / 2) (sub2 q.1 q.2))) := by
        unfold add2 sub2 smul2; fun_prop
      have hmem_g : (add2 p.1 p.2, smul2 (1 / 2) (sub2 p.1 p.2)) ∈ tsupport g := by
        have hsub : tsupport g₀ ⊆ (fun q : Vec2 × Vec2 => (add2 q.1 q.2, smul2 (1 / 2) (sub2 q.1 q.2))) ⁻¹' tsupport g := by
          refine closure_minimal ?_ ((isClosed_tsupport g).preimage hmap)
          intro q hq; rw [Function.mem_support] at hq
          by_contra hnot; apply hq
          have h0 : g (add2 q.1 q.2, smul2 (1 / 2) (sub2 q.1 q.2)) = 0 := image_eq_zero_of_notMem_tsupport hnot
          change (ηC _ * Complex.exp _ * (g (add2 q.1 q.2, smul2 (1 / 2) (sub2 q.1 q.2)) : ℂ)) = 0
          rw [h0, Complex.ofReal_zero, mul_zero]
        exact hsub hp
      have hloc := hg_loc (add2 p.1 p.2) (smul2 (1 / 2) (sub2 p.1 p.2)) hmem_g
      have e1 : add2 (smul2 (1 / 2) (add2 p.1 p.2)) (smul2 (1 / 2) (sub2 p.1 p.2)) = p.1 := by
        ext <;> simp only [add2, sub2, smul2] <;> ring
      have e2 : sub2 (smul2 (1 / 2) (add2 p.1 p.2)) (smul2 (1 / 2) (sub2 p.1 p.2)) = p.2 := by
        ext <;> simp only [add2, sub2, smul2] <;> ring
      rw [e1, e2] at hloc
      exact ⟨hloc.2.1, hloc.1, hloc.2.2⟩
    have hamp0 : SP.connectedAmp g₀ f₀ = 0 := hall_zero f₀ g₀ hf₀_pack hg₀_pack
    have hLHS_lim : Tendsto (fun τ : ℝ =>
        ((2 * Real.pi : ℂ) ^ 6 * (2 * Real.pi * Complex.I))⁻¹ *
          (poleMinus2D U_t τ - polePlus2D D_t τ)) atTop
        (nhds (((2 * Real.pi : ℂ) ^ 6 * (2 * Real.pi * Complex.I))⁻¹ *
          ((2 * Real.pi * Complex.I) ^ 2 * U_t (0, 0) - 0))) := by
      have hU_lim := (sec6_iterated_pole_asymptotics U_t hU_sm hU_supp).2.1
      have hD_lim := (sec6_iterated_pole_asymptotics D_t hD_sm hD_supp).2.2
      exact (hU_lim.sub hD_lim).const_mul _
    have hEq_lim : ((2 * Real.pi : ℂ) ^ 6 * (2 * Real.pi * Complex.I))⁻¹ *
        ((2 * Real.pi * Complex.I) ^ 2 * U_t (0, 0) - 0) = 0 := by
      have h1 : ((2 * Real.pi : ℂ) ^ 6 * (2 * Real.pi * Complex.I))⁻¹ *
          ((2 * Real.pi * Complex.I) ^ 2 * U_t (0, 0) - 0) = SP.connectedAmp g₀ f₀ :=
        tendsto_nhds_unique hLHS_lim (by simpa only [← hEq_tau] using hRHS_lim)
      rw [h1, hamp0]
    have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    have h2pii_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero h2pi_ne Complex.I_ne_zero
    have hpref_ne : ((2 * Real.pi : ℂ) ^ 6 * (2 * Real.pi * Complex.I))⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero (pow_ne_zero 6 h2pi_ne) h2pii_ne)
    have hsub0 : (2 * Real.pi * Complex.I) ^ 2 * U_t (0, 0) = 0 := by
      simpa using (mul_eq_zero.mp hEq_lim).resolve_left hpref_ne
    exact (mul_eq_zero.mp hsub0).resolve_left (pow_ne_zero 2 h2pii_ne)
  intro χ hχ_sm hχ_supp hχ_sub φ hφ_sm hφ_supp hφ_sub θ₁ θ₂ hθ₁ hθ₂
  exact ⟨hall_int I₀ rP₀ hrP0_an hpatch_an χ hχ_sm hχ_supp hχ_sub φ hφ_sm hφ_supp hφ_sub θ₁ θ₂,
    hT6 I₀ rP₀ c U V hrP0_t6 hpatch_t6 hU_open hV_open hU0_zero
      n₁ hn₁ n₂ hn₂ χ hχ_sm hχ_supp hχ_sub φ hφ_sm hφ_supp hφ_sub θ₁ θ₂ hθ₁ hθ₂⟩

private lemma shrink_to_physical_patch_final {m eps0 rP : ℝ} {I : Set ℝ}
    (hm : 0 < m) (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (hI_sub : I ⊆ Set.Ioo (2 * m) (2 * m + eps0)) (hrP : 0 < rP) :
    ∃ (I₀ : Set ℝ) (rP₀ : ℝ),
      I₀ ⊆ I ∧ rP₀ ≤ rP ∧ IsPhysicalPatch m eps0 I₀ rP₀ := by
  obtain ⟨E₀, hE₀⟩ := hI_ne
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hI_open E₀ hE₀
  have hE₀_gt : 2 * m < E₀ := (hI_sub hE₀).1
  let δ' : ℝ := min (δ / 2) ((E₀ - 2 * m) / 2)
  have hδ'_pos : 0 < δ' := lt_min (by positivity) (by linarith)
  let I₀ : Set ℝ := Set.Ioo (E₀ - δ') (E₀ + δ')
  have hI₀_sub_I : I₀ ⊆ I := by
    intro E hE; apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : δ' ≤ δ / 2 := min_le_left _ _
    constructor <;> linarith [hE.1, hE.2]
  have hElow_gt : 2 * m < E₀ - δ' := by linarith [min_le_right (δ / 2) ((E₀ - 2 * m) / 2)]
  have hgap_pos : 0 < (E₀ - δ') ^ 2 - 4 * m ^ 2 := by nlinarith
  let rP₀ : ℝ := min rP (Real.sqrt ((E₀ - δ') ^ 2 - 4 * m ^ 2))
  have hrP₀_pos : 0 < rP₀ := lt_min hrP (Real.sqrt_pos.mpr hgap_pos)
  refine ⟨I₀, rP₀, hI₀_sub_I, min_le_left _ _, isOpen_Ioo, ⟨E₀, by linarith, by linarith⟩,
    Set.Subset.trans hI₀_sub_I hI_sub, hrP₀_pos, ?_⟩
  intro E hE P hP
  have hP_lt_sqrt : norm2 P < Real.sqrt ((E₀ - δ') ^ 2 - 4 * m ^ 2) :=
    lt_of_lt_of_le hP (min_le_right _ _)
  have hP_sq_nn : 0 ≤ normSq2 P := by unfold normSq2 dot2; nlinarith [sq_nonneg P.1, sq_nonneg P.2]
  have hnormSq_lt : normSq2 P < (E₀ - δ') ^ 2 - 4 * m ^ 2 := by
    have hsq := pow_lt_pow_left₀ hP_lt_sqrt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    dsimp only [norm2] at hsq
    rw [Real.sq_sqrt hP_sq_nn, Real.sq_sqrt hgap_pos.le] at hsq; exact hsq
  have hE_sq : (E₀ - δ') ^ 2 < E ^ 2 := by nlinarith [hE.1]
  linarith

/-- Proposition 6.3 (concrete `PacketIn`, constructing `S : LSZDoubleSystem` from `F` via
Proposition 5.1 so `hradius` is not a hypothesis). -/
theorem prop_lszphysical_final
    (F : FixedDiskSystem) (E : FourCurrentLatticeLimit F.fourCurrent)
    (T : FourCurrentTestedField F.fourCurrent) (SL : SourceSlabLimit F.fourCurrent.source)
    (PS : PairSpectralLimit F SL) (SP : SpinPairFieldLimit F.fourCurrent SL)
    (s s' : ℝ) (hs : 2 < s) (hs' : 2 < s') :
    ∃ S : LSZDoubleSystem, S.fixedDisk = F ∧ S.s = s ∧ S.s' = s' ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (I₀ : Set ℝ) (rP₀ : ℝ), IsPhysicalPatch F.fourCurrent.m ε₀ I₀ rP₀ →
          (∀ f g : Vec2 × Vec2 → ℂ,
            PacketIn F.fourCurrent.m I₀ rP₀ Set.univ f →
            PacketIn F.fourCurrent.m I₀ rP₀ Set.univ g →
            SP.connectedAmp g f = 0) →
          ∀ n n' : UnitCircle, S.upperBoundaryZeroAt I₀ rP₀ n n' := by
  obtain ⟨S, hF, hs_eq, hs'_eq⟩ := lszDoubleSystem_of_fixedDisk F E T SL PS s s' hs hs'
  subst hF
  obtain ⟨ε₀, hε₀_pos, hbd⟩ := sec6_boundary_zero_on_arcs S E T SL SP
  refine ⟨S, rfl, hs_eq, hs'_eq, ε₀, hε₀_pos, fun I₀ rP₀ hpatch hall n n' => ?_⟩
  rw [S.hm_eq] at hpatch hall
  exact hbd I₀ rP₀ Set.univ Set.univ hpatch isOpen_univ isOpen_univ hall n (Set.mem_univ _) n' (Set.mem_univ _)

/-- Corollary 6.4 (concrete `PacketIn`, directly from `FixedDiskSystem` + `PairSpectralLimit` +
`SpinPairFieldLimit`). -/
theorem cor_lszangles_final
    (F : FixedDiskSystem) (E : FourCurrentLatticeLimit F.fourCurrent)
    (T : FourCurrentTestedField F.fourCurrent) (SL : SourceSlabLimit F.fourCurrent.source)
    (PS : PairSpectralLimit F SL) (SP : SpinPairFieldLimit F.fourCurrent SL) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (I : Set ℝ) (rP : ℝ) (U V : Set UnitCircle),
        IsOpen I → I.Nonempty → I ⊆ Set.Ioo (2 * F.fourCurrent.m) (2 * F.fourCurrent.m + ε₀) →
        0 < rP → IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ f g : Vec2 × Vec2 → ℂ,
          PacketIn F.fourCurrent.m I rP U f ∧
          PacketIn F.fourCurrent.m I rP V g ∧
          SP.connectedAmp g f ≠ 0 ∧
          (DisjointModAntipodal U V →
            freePair F.fourCurrent.m F.fourCurrent.Z g f = 0 ∧
            inner ℂ (SP.Wout g) (SP.Win f) ≠ 0) := by
  obtain ⟨S, hF, _, _⟩ := lszDoubleSystem_of_fixedDisk F E T SL PS 3 3 (by norm_num) (by norm_num)
  subst hF
  obtain ⟨eps_bd, heps_bd, hbd_arcs⟩ := sec6_boundary_zero_on_arcs S E T SL SP
  obtain ⟨eps_eff, rP_eff, heps_eff, _, hrP_eff, hall_int, hbd_holo, hslit_local⟩ :=
    sec6_lsz_boosted_all_analyticity S
  obtain ⟨r_z, hr_z_pos, hsub_dens⟩ := sec6_subthreshold_density_of_lszDouble S E T SL
  let ε₀ : ℝ := min eps_bd (min eps_eff (min r_z S.m))
  have hε₀_pos : 0 < ε₀ := lt_min heps_bd (lt_min heps_eff (lt_min hr_z_pos S.hm_pos))
  refine ⟨ε₀, hε₀_pos, fun I rP U V hI_open hI_ne hI_sub hrP hU_open hU_ne hV_open hV_ne => ?_⟩
  rw [S.hm_eq] at hI_sub ⊢
  obtain ⟨I₀, rP₀, hI₀_sub, hrP₀_le, hpatch⟩ :=
    shrink_to_physical_patch_final S.hm_pos hI_open hI_ne hI_sub (lt_min hrP hrP_eff)
  have hrP₀_le_rP : rP₀ ≤ rP := hrP₀_le.trans (min_le_left _ _)
  have hrP₀_le_eff : rP₀ ≤ rP_eff := hrP₀_le.trans (min_le_right _ _)
  have hpatch_bd : IsPhysicalPatch S.m eps_bd I₀ rP₀ :=
    ⟨hpatch.1, hpatch.2.1, hpatch.2.2.1.trans (Set.Ioo_subset_Ioo_right (by linarith [min_le_left eps_bd (min eps_eff (min r_z S.m))])),
      hpatch.2.2.2.1, hpatch.2.2.2.2⟩
  have hpatch_eff : IsPhysicalPatch S.m eps_eff I₀ rP₀ :=
    ⟨hpatch.1, hpatch.2.1, hpatch.2.2.1.trans (Set.Ioo_subset_Ioo_right
      (by linarith [(min_le_right eps_bd (min eps_eff (min r_z S.m))).trans (min_le_left _ _)])),
      hpatch.2.2.2.1, hpatch.2.2.2.2⟩
  have hball_sub : ball2 rP₀ ⊆ ball2 rP := fun P hP => lt_of_lt_of_le hP hrP₀_le_rP
  by_contra hnone
  have hall_zero : ∀ f g : Vec2 × Vec2 → ℂ,
      PacketIn S.m I₀ rP₀ U f → PacketIn S.m I₀ rP₀ V g → SP.connectedAmp g f = 0 := by
    intro f g hf hg
    by_contra hne
    apply hnone
    have hf' : PacketIn S.m I rP U f :=
      ⟨hf.1, fun p hp => ⟨hI₀_sub (hf.2 p hp).1, hball_sub (hf.2 p hp).2.1, (hf.2 p hp).2.2⟩⟩
    have hg' : PacketIn S.m I rP V g :=
      ⟨hg.1, fun p hp => ⟨hI₀_sub (hg.2 p hp).1, hball_sub (hg.2 p hp).2.1, (hg.2 p hp).2.2⟩⟩
    refine ⟨f, g, hf', hg', hne, fun hdisj => ?_⟩
    have hfree : freePair S.m S.fourCurrent.Z g f = 0 :=
      sec6_freePair_zero_of_disjoint_arcs S.m S.fourCurrent.Z U V f g
        (fun p hp => (hf.2 p hp).2.2) (fun p hp => (hg.2 p hp).2.2) hdisj
    refine ⟨hfree, fun hphys => hne ?_⟩
    unfold SpinPairFieldLimit.connectedAmp
    rw [hphys, S.hm_eq, hfree, sub_zero]
  have hbd_UV : ∀ n ∈ U, ∀ n' ∈ V, S.upperBoundaryZeroAt I₀ rP₀ n n' :=
    hbd_arcs I₀ rP₀ U V hpatch_bd hU_open hV_open hall_zero
  -- Step 1: Angular strip uniqueness across `S¹ × S¹`
  have htheta_cont : Continuous thetaToUnit :=
    Continuous.subtype_mk (Real.continuous_cos.prodMk Real.continuous_sin) _
  have htheta_surj : Function.Surjective thetaToUnit := by
    intro ⟨⟨x, y⟩, hxy⟩
    have hnorm : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = 1 := by
      have hsq : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simpa [onUnitCircle, normSq2, dot2] using hxy
      nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * Complex.I)]
    refine ⟨Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I), Subtype.ext (Prod.ext ?_ ?_)⟩
    · dsimp only [thetaToUnit]
      have h1 := Complex.cos_arg (show (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 by
        intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm)
      simpa [hnorm] using h1
    · dsimp only [thetaToUnit]
      have h2 := Complex.sin_arg ((x : ℂ) + (y : ℂ) * Complex.I)
      simpa [hnorm] using h2
  let U₀ : Set ℝ := thetaToUnit ⁻¹' U
  let V₀ : Set ℝ := thetaToUnit ⁻¹' V
  have hU₀_open : IsOpen U₀ := hU_open.preimage htheta_cont
  have hV₀_open : IsOpen V₀ := hV_open.preimage htheta_cont
  have hU₀_ne : U₀.Nonempty := by obtain ⟨n, hn⟩ := hU_ne; obtain ⟨θ, rfl⟩ := htheta_surj n; exact ⟨θ, hn⟩
  have hV₀_ne : V₀.Nonempty := by obtain ⟨n, hn⟩ := hV_ne; obtain ⟨θ, rfl⟩ := htheta_surj n; exact ⟨θ, hn⟩
  let e : UnitCircle := thetaToUnit 0
  have hbd_ee : S.upperBoundaryZeroAt I₀ rP₀ e e := by
    intro χ hχ_diff hχ_supp hχ_sub φ hφ_diff hφ_supp hφ_sub θ₁ θ₂ _ _
    obtain ⟨bdLimit, δ, hδ_pos, hlim, hdiff2, hdiff1⟩ :=
      hbd_holo I₀ rP₀ hrP₀_le_eff hpatch_eff χ hχ_diff hχ_supp hχ_sub φ hφ_diff hφ_supp hφ_sub
    have hzero_UV : ∀ t₁ ∈ U₀, ∀ t₂ ∈ V₀, bdLimit (t₁ : ℂ) (t₂ : ℂ) = 0 := fun t₁ ht₁ t₂ ht₂ =>
      tendsto_nhds_unique (hlim t₁ t₂)
        (hbd_UV (thetaToUnit t₁) ht₁ (thetaToUnit t₂) ht₂ χ hχ_diff hχ_supp hχ_sub
          φ hφ_diff hφ_supp hφ_sub t₁ t₂ rfl rfl).2
    have hbd0 : bdLimit (θ₁ : ℂ) (θ₂ : ℂ) = 0 :=
      sec6_angular_strip_uniqueness hδ_pos bdLimit hdiff2 hdiff1
        hU₀_open hU₀_ne hV₀_open hV₀_ne hzero_UV θ₁ θ₂
    exact ⟨hall_int I₀ rP₀ hrP₀_le_eff hpatch_eff χ hχ_diff hχ_supp hχ_sub φ hφ_diff hφ_supp hφ_sub θ₁ θ₂,
      by simpa [hbd0] using hlim θ₁ θ₂⟩
  -- Step 2: Slit-disk `∂̄ = 0` continuation to subthreshold `z`
  have hε0_le_eff : ε₀ ≤ eps_eff := (min_le_right _ _).trans (min_le_left _ _)
  have hε0_le_rz : ε₀ ≤ r_z := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε0_le_m : ε₀ ≤ S.m := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let z : ℝ := 2 * S.m - ε₀ / 2
  have hz0 : 0 < z := by dsimp [z]; linarith [S.hm_pos]
  have hz2m : z < 2 * S.m := by dsimp [z]; linarith
  have hz_slit : (z : ℂ) ∈ slitDisk (2 * S.m) eps_eff := by
    refine ⟨?_, fun hbad => ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : (z : ℂ) - ((2 * S.m : ℝ) : ℂ) = ((-(ε₀ / 2) : ℝ) : ℂ) := by dsimp [z]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      linarith
    · have hre : ((z : ℂ)).re = 2 * S.m - ε₀ / 2 := by simp [z]
      linarith [hbad.2]
  have hATest_zero : ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
      lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J χ (z : ℂ) (0 : ℂ) (0 : ℂ) = 0 := by
    intro χ hχ_diff hχ_supp hχ_sub
    obtain ⟨hf_diff, a, b, E₀, δ₀, hδ₀_pos, hbox_ab, hab_sub, hbox_ball,
        B_loc, μ_loc, hfin_loc, h_hol, ρ_sp, hh_cont, hρ_int, hf_eq⟩ :=
      hslit_local I₀ rP₀ 0 hrP₀_le_eff hpatch_eff χ hχ_diff hχ_supp hχ_sub
    have hf_int := @sec6_local_cauchy_splitting_implies_box_L1 S.m B_loc E₀ δ₀ hδ₀_pos
      μ_loc hfin_loc h_hol hh_cont ρ_sp hρ_int
      (fun w => lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J χ w (0 : ℂ) (0 : ℂ)) hf_eq
    exact sec6_dbar_box_continuation S.m eps_eff a b E₀ δ₀ heps_eff hδ₀_pos hbox_ab hbox_ball
      (fun w => lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J χ w (0 : ℂ) (0 : ℂ))
      hf_diff hf_int
      (fun φ hφ_diff hφ_supp hφ_sub =>
        (hbd_ee χ hχ_diff hχ_supp hχ_sub φ hφ_diff hφ_supp (hφ_sub.trans hab_sub) 0 0 rfl rfl).2)
      (z : ℂ) hz_slit
  -- Step 3: Continuous subthreshold density testing + Proposition 4.2 strict negative sign
  obtain ⟨rP_sub, hrP_sub_pos, hcont_sub, hdens_eq, hEq63⟩ :=
    hsub_dens z hz0 hz2m (by dsimp [z]; linarith) 0
  let rP_loc : ℝ := min rP₀ rP_sub
  have hrP_loc_pos : 0 < rP_loc := lt_min hpatch.2.2.2.1 hrP_sub_pos
  have hball_sub_rP0 : ball2 rP_loc ⊆ ball2 rP₀ := fun P hP =>
    show norm2 P < rP₀ from lt_of_lt_of_le (show norm2 P < rP_loc from hP) (min_le_left _ _)
  have hball_sub_rPsub : ball2 rP_loc ⊆ ball2 rP_sub := fun P hP =>
    show norm2 P < rP_sub from lt_of_lt_of_le (show norm2 P < rP_loc from hP) (min_le_right _ _)
  have hball_open : IsOpen (ball2 rP_loc) :=
    isOpen_lt (by unfold norm2 normSq2 dot2; fun_prop) continuous_const
  have hzero_in_ball : ((0 : ℝ), (0 : ℝ)) ∈ ball2 rP_loc := by
    change norm2 (0, 0) < rP_loc
    have : norm2 (0, 0) = 0 := by unfold norm2 normSq2 dot2; simp
    rw [this]; exact hrP_loc_pos
  have hADens0 : lszDoubleADensity S.m S.s S.s'
      (fun _ P u v k k' => JSliceEuclidean z P k k' S.fourCurrent.Uj_dens u v)
      (z : ℂ) (0, 0) (boostKSub S.m z (0, 0) e.1) (boostKSub S.m z (0, 0) e.1) = 0 :=
    sec6_continuous_eq_zero_of_integral_test_eq_zero hball_open (hcont_sub.mono hball_sub_rPsub)
      (fun χ hχ_diff hχ_supp hχ_sub => by
        rw [← hdens_eq χ hχ_diff hχ_supp (hχ_sub.trans hball_sub_rPsub)]
        exact hATest_zero χ hχ_diff hχ_supp (hχ_sub.trans hball_sub_rP0))
      (0, 0) hzero_in_ball
  have hpref_ne : (1 : ℂ) / (16 * ((z / 2 : ℝ) : ℂ) ^ 4) ≠ 0 := by
    have hz2_ne : ((z / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hz2_ne))
  have hJ0_C : (S.fourCurrent.intJ z e.1 : ℂ) = 0 := by
    have hmul : (1 / (16 * ((z / 2 : ℝ) : ℂ) ^ 4)) * (S.fourCurrent.intJ z e.1 : ℂ) = 0 := by
      rw [← hEq63]; exact hADens0
    exact (mul_eq_zero.mp hmul).resolve_left hpref_ne
  have hJ0 : S.fourCurrent.intJ z e.1 = 0 := Complex.ofReal_eq_zero.mp hJ0_C
  have hstrict := prop_strict S.fourCurrent E T SL z e.1 hz0 (by rwa [S.hm_eq]) e.2
  have hneg : S.fourCurrent.intJ z e.1 < 0 := by
    rw [hstrict.1]; exact lt_of_le_of_lt hstrict.2.1 hstrict.2.2
  linarith

/-- Theorem 1.1 (concrete `PacketIn`, directly from `FixedDiskSystem` + `PairSpectralLimit` +
`SpinPairFieldLimit`, with `∃ f, IsSmoothCompactProfile f ∧ SP.Wout f ≠ SP.Win f`). -/
theorem thm_main_scattering_final
    (F : FixedDiskSystem) (E : FourCurrentLatticeLimit F.fourCurrent)
    (T : FourCurrentTestedField F.fourCurrent) (SL : SourceSlabLimit F.fourCurrent.source)
    (PS : PairSpectralLimit F SL) (SP : SpinPairFieldLimit F.fourCurrent SL) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (I : Set ℝ) (rP : ℝ) (U V : Set UnitCircle),
        IsOpen I → I.Nonempty → I ⊆ Set.Ioo (2 * F.fourCurrent.m) (2 * F.fourCurrent.m + ε₀) →
        0 < rP → IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ f g : Vec2 × Vec2 → ℂ,
          PacketIn F.fourCurrent.m I rP U f ∧
          PacketIn F.fourCurrent.m I rP V g ∧
          SP.connectedAmp g f ≠ 0 ∧
          (DisjointModAntipodal U V →
            freePair F.fourCurrent.m F.fourCurrent.Z g f = 0 ∧
            inner ℂ (SP.Wout g) (SP.Win f) ≠ 0)) ∧
    ∃ f : Vec2 × Vec2 → ℂ, IsSmoothCompactProfile f ∧ SP.Wout f ≠ SP.Win f := by
  have hcor := cor_lszangles_final F E T SL PS SP
  refine ⟨hcor, ?_⟩
  obtain ⟨ε₀, hε₀_pos, h⟩ := hcor
  let I : Set ℝ := Set.Ioo (2 * F.fourCurrent.m) (2 * F.fourCurrent.m + ε₀)
  have hI_ne : I.Nonempty := ⟨2 * F.fourCurrent.m + ε₀ / 2, by linarith, by linarith⟩
  have hU_ne : (Set.univ : Set UnitCircle).Nonempty := ⟨thetaToUnit 0, Set.mem_univ _⟩
  obtain ⟨f, g, hf, hg, hamp, _⟩ :=
    h I 1 Set.univ Set.univ isOpen_Ioo hI_ne Set.Subset.rfl zero_lt_one
      isOpen_univ hU_ne isOpen_univ hU_ne
  refine ⟨g, hg.1, fun heq => hamp ?_⟩
  unfold SpinPairFieldLimit.connectedAmp
  rw [heq, SP.hWin_inner g f hg.1 hf.1, sub_self]

end IsingNontrivialScattering.Proofs
