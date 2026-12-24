-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec3Group5Join
import IsingNontrivialScattering.Proofs.Sec3SlabDerive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators
open Filter Topology

private lemma normSq2_nonneg (x : Vec2) : 0 ≤ normSq2 x := by
  unfold normSq2 dot2
  nlinarith

private lemma norm2_nonneg (x : Vec2) : 0 ≤ norm2 x :=
  Real.sqrt_nonneg _

private lemma normSq3_nonneg (x : Vec3) : 0 ≤ normSq3 x := by
  unfold normSq3 dot3
  nlinarith

private lemma norm3_nonneg (x : Vec3) : 0 ≤ norm3 x :=
  Real.sqrt_nonneg _

private lemma dist3_nonneg (x y : Vec3) : 0 ≤ dist3 x y :=
  norm3_nonneg _

private lemma dist3_symm (x y : Vec3) : dist3 x y = dist3 y x := by
  unfold dist3 norm3 normSq3 dot3 sub3
  congr 1
  ring

private lemma abs_sub_fst_le_dist3 (x y : Vec3) : |x.1 - y.1| ≤ dist3 x y := by
  unfold dist3 norm3 normSq3 dot3 sub3
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  nlinarith

private lemma norm2_spatial_sub_le_dist3 (x y : Vec3) :
    norm2 (sub2 (x.2.1, x.2.2) (y.2.1, y.2.2)) ≤ dist3 x y := by
  unfold norm2 normSq2 dot2 sub2 dist3 norm3 normSq3 dot3 sub3
  apply Real.sqrt_le_sqrt
  nlinarith

private lemma dist3_self (v : Vec3) : dist3 v v = 0 := by
  simp [dist3, norm3, normSq3, dot3, sub3]

private lemma dist3_le_fourDiam (x : Fin 4 → Vec3) (i j : Fin 4) :
    dist3 (x i) (x j) ≤ fourDiam x := by
  have hzero : 0 ≤ fourDiam x := by
    unfold fourDiam
    exact le_trans (dist3_nonneg (x 0) (x 1)) (le_max_of_le_left (le_max_left _ _))
  unfold fourDiam
  fin_cases i <;> fin_cases j
  · rw [dist3_self]; exact hzero
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  · rw [dist3_symm]; exact le_max_of_le_left (le_max_left _ _)
  · rw [dist3_self]; exact hzero
  · exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · rw [dist3_symm]; exact le_max_of_le_left (le_max_right _ _)
  · rw [dist3_symm]; exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  · rw [dist3_self]; exact hzero
  · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  · rw [dist3_symm]; exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  · rw [dist3_symm]; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · rw [dist3_symm]; exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  · rw [dist3_self]; exact hzero

private lemma fourDiam_nonneg (x : Fin 4 → Vec3) : 0 ≤ fourDiam x :=
  le_trans (dist3_nonneg (x 0) (x 1)) (dist3_le_fourDiam x 0 1)

private lemma exists_pair_eq_fourDiam (x : Fin 4 → Vec3) :
    ∃ i j : Fin 4, dist3 (x i) (x j) = fourDiam x := by
  unfold fourDiam
  rcases max_choice (max (dist3 (x 0) (x 1)) (dist3 (x 0) (x 2)))
      (max (max (dist3 (x 0) (x 3)) (dist3 (x 1) (x 2)))
        (max (dist3 (x 1) (x 3)) (dist3 (x 2) (x 3)))) with h | h
  · rw [h]
    rcases max_choice (dist3 (x 0) (x 1)) (dist3 (x 0) (x 2)) with h1 | h1
    · exact ⟨0, 1, h1.symm⟩
    · exact ⟨0, 2, h1.symm⟩
  · rw [h]
    rcases max_choice (max (dist3 (x 0) (x 3)) (dist3 (x 1) (x 2)))
        (max (dist3 (x 1) (x 3)) (dist3 (x 2) (x 3))) with h1 | h1
    · rw [h1]
      rcases max_choice (dist3 (x 0) (x 3)) (dist3 (x 1) (x 2)) with h2 | h2
      · exact ⟨0, 3, h2.symm⟩
      · exact ⟨1, 2, h2.symm⟩
    · rw [h1]
      rcases max_choice (dist3 (x 1) (x 3)) (dist3 (x 2) (x 3)) with h2 | h2
      · exact ⟨1, 3, h2.symm⟩
      · exact ⟨2, 3, h2.symm⟩

private lemma sort4_ordered (a b c d : ℝ) :
    let s := sort4 a b c d
    s.1 ≤ s.2.1 ∧ s.2.1 ≤ s.2.2.1 ∧ s.2.2.1 ≤ s.2.2.2 ∧
    s.1 ≤ a ∧ s.1 ≤ b ∧ s.1 ≤ c ∧ s.1 ≤ d ∧
    a ≤ s.2.2.2 ∧ b ≤ s.2.2.2 ∧ c ≤ s.2.2.2 ∧ d ≤ s.2.2.2 := by
  unfold sort4
  dsimp only
  refine ⟨?_, min_le_max, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_min
    · exact le_trans (min_le_left _ _) (le_max_left _ _)
    · exact le_min (le_trans (min_le_left _ _) (min_le_max))
        (le_trans (min_le_right _ _) (min_le_max))
  · apply max_le
    · exact max_le (le_trans min_le_max (le_max_left _ _))
        (le_trans min_le_max (le_max_right _ _))
    · exact le_trans (min_le_left _ _) (le_max_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

private lemma projGaps_nonneg_and_sum (e : Vec3) (x : Fin 4 → Vec3) (i j : Fin 4) :
    let g := projGaps e x
    0 ≤ g.1 ∧ 0 ≤ g.2.1 ∧ 0 ≤ g.2.2 ∧
    dot3 e (x i) - dot3 e (x j) ≤ g.1 + g.2.1 + g.2.2 := by
  unfold projGaps
  dsimp only
  have ho := sort4_ordered (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))
  dsimp only at ho
  rcases ho with ⟨h12, h23, h34, hmin0, hmin1, hmin2, hmin3, hmax0, hmax1, hmax2, hmax3⟩
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hsum :
      (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.1 -
        (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).1 +
      ((sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.2.1 -
        (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.1) +
      ((sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.2.2 -
        (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.2.1) =
      (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.2.2 -
        (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).1 := by ring
  rw [hsum]
  have hi : dot3 e (x i) ≤
      (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.2.2 := by
    fin_cases i <;> assumption
  have hj : (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).1 ≤
      dot3 e (x j) := by
    fin_cases j <;> assumption
  linarith

theorem sec3_filter_poly_properties (m : ℝ) (hm : 0 < m) (D : Finset ℝ)
    (hD : ∀ l ∈ D, m < l) :
    filterPoly m D (-(m ^ 2)) = 1 ∧
    (∀ l : ℝ, (l = m ∨ l ∈ D) → (m ^ 2 - l ^ 2) * filterPoly m D (-(l ^ 2)) = 0) ∧
    Tendsto (fun r : ℝ => filterPoly m D (-(r ^ 2 * m ^ 2))) (nhds 1) (nhds 1) := by
  have hval : filterPoly m D (-(m ^ 2)) = 1 := by
    unfold filterPoly
    apply Finset.prod_eq_one
    intro l hl
    have hml : m < l := hD l hl
    have hpos : 0 < l ^ 2 - m ^ 2 := by nlinarith
    have hne : l ^ 2 - m ^ 2 ≠ 0 := ne_of_gt hpos
    rw [show -(m ^ 2) + l ^ 2 = l ^ 2 - m ^ 2 by ring, div_self hne]
  refine ⟨hval, ?_, ?_⟩
  · intro l hl
    rcases hl with rfl | hlD
    · ring
    · unfold filterPoly
      have hzero : ∏ x ∈ D, (-(l ^ 2) + x ^ 2) / (x ^ 2 - m ^ 2) = 0 := by
        apply Finset.prod_eq_zero hlD
        simp
      rw [hzero, mul_zero]
  · have hcont : Continuous (fun r : ℝ => filterPoly m D (-(r ^ 2 * m ^ 2))) := by
      unfold filterPoly
      apply continuous_finsetProd
      intro l _
      fun_prop
    have hlim := hcont.tendsto 1
    simpa [one_pow, one_mul, hval] using hlim

theorem sec3_pair_coords_geometry :
    (∀ (T s s' : ℝ) (X y y' : Vec2),
      |T| + (|s| + |s'|) / 2 ≤ fourDiam (pairCoords T s s' X y y') ∧
      max (norm2 X) ((norm2 y + norm2 y') / 2) ≤ fourDiam (pairCoords T s s' X y y')) ∧
    (∀ (m z : ℝ) (e : Vec2), 0 < m → 0 < z → z < 2 * m → onUnitCircle e →
      let q := subthresholdMomenta m z e
      q 0 = neg3 (q 2) ∧ q 1 = neg3 (q 3) ∧
      (∀ i : Fin 4, norm3 (q i) = m) ∧
      (∀ i j : Fin 4, i ≠ j → norm3 (add3 (q i) (q j)) < 2 * m)) := by
  constructor
  · intro T s s' X y y'
    let x := pairCoords T s s' X y y'
    constructor
    · have h20 : |T + s / 2 + s' / 2| ≤ fourDiam x := by
        have h1 : (x 2).1 - (x 0).1 = T + s / 2 + s' / 2 := by
          simp [x, pairCoords]; ring
        rw [← h1]
        exact le_trans (abs_sub_fst_le_dist3 (x 2) (x 0)) (dist3_le_fourDiam x 2 0)
      have h30 : |T + s / 2 - s' / 2| ≤ fourDiam x := by
        have h1 : (x 3).1 - (x 0).1 = T + s / 2 - s' / 2 := by
          simp [x, pairCoords]; ring
        rw [← h1]
        exact le_trans (abs_sub_fst_le_dist3 (x 3) (x 0)) (dist3_le_fourDiam x 3 0)
      have h21 : |T - s / 2 + s' / 2| ≤ fourDiam x := by
        have h1 : (x 2).1 - (x 1).1 = T - s / 2 + s' / 2 := by
          simp [x, pairCoords]; ring
        rw [← h1]
        exact le_trans (abs_sub_fst_le_dist3 (x 2) (x 1)) (dist3_le_fourDiam x 2 1)
      have h31 : |T - s / 2 - s' / 2| ≤ fourDiam x := by
        have h1 : (x 3).1 - (x 1).1 = T - s / 2 - s' / 2 := by
          simp [x, pairCoords]; ring
        rw [← h1]
        exact le_trans (abs_sub_fst_le_dist3 (x 3) (x 1)) (dist3_le_fourDiam x 3 1)
      rcases le_total 0 T with hT | hT <;>
        rcases le_total 0 s with hs | hs <;>
        rcases le_total 0 s' with hs' | hs'
      · rw [abs_of_nonneg hT, abs_of_nonneg hs, abs_of_nonneg hs']
        exact le_trans (by linarith [le_abs_self (T + s / 2 + s' / 2)]) h20
      · rw [abs_of_nonneg hT, abs_of_nonneg hs, abs_of_nonpos hs']
        exact le_trans (by linarith [le_abs_self (T + s / 2 - s' / 2)]) h30
      · rw [abs_of_nonneg hT, abs_of_nonpos hs, abs_of_nonneg hs']
        exact le_trans (by linarith [le_abs_self (T - s / 2 + s' / 2)]) h21
      · rw [abs_of_nonneg hT, abs_of_nonpos hs, abs_of_nonpos hs']
        exact le_trans (by linarith [le_abs_self (T - s / 2 - s' / 2)]) h31
      · rw [abs_of_nonpos hT, abs_of_nonneg hs, abs_of_nonneg hs']
        exact le_trans (by linarith [neg_le_abs (T - s / 2 - s' / 2)]) h31
      · rw [abs_of_nonpos hT, abs_of_nonneg hs, abs_of_nonpos hs']
        exact le_trans (by linarith [neg_le_abs (T - s / 2 + s' / 2)]) h21
      · rw [abs_of_nonpos hT, abs_of_nonpos hs, abs_of_nonneg hs']
        exact le_trans (by linarith [neg_le_abs (T + s / 2 - s' / 2)]) h30
      · rw [abs_of_nonpos hT, abs_of_nonpos hs, abs_of_nonpos hs']
        exact le_trans (by linarith [neg_le_abs (T + s / 2 + s' / 2)]) h20
    · apply max_le
      · have hd20 : norm2 (sub2 ((x 2).2.1, (x 2).2.2) ((x 0).2.1, (x 0).2.2)) ≤ fourDiam x :=
          le_trans (norm2_spatial_sub_le_dist3 (x 2) (x 0)) (dist3_le_fourDiam x 2 0)
        have hd31 : norm2 (sub2 ((x 3).2.1, (x 3).2.2) ((x 1).2.1, (x 1).2.2)) ≤ fourDiam x :=
          le_trans (norm2_spatial_sub_le_dist3 (x 3) (x 1)) (dist3_le_fourDiam x 3 1)
        have hpar : 2 * normSq2 X ≤
            normSq2 (sub2 ((x 2).2.1, (x 2).2.2) ((x 0).2.1, (x 0).2.2)) +
            normSq2 (sub2 ((x 3).2.1, (x 3).2.2) ((x 1).2.1, (x 1).2.2)) := by
          simp only [x, pairCoords, normSq2, dot2, sub2]
          nlinarith [sq_nonneg (y'.1 - y.1), sq_nonneg (y'.2 - y.2)]
        rcases le_total (normSq2 (sub2 ((x 2).2.1, (x 2).2.2) ((x 0).2.1, (x 0).2.2)))
            (normSq2 (sub2 ((x 3).2.1, (x 3).2.2) ((x 1).2.1, (x 1).2.2))) with hle | hle
        · have hX : normSq2 X ≤ normSq2 (sub2 ((x 3).2.1, (x 3).2.2) ((x 1).2.1, (x 1).2.2)) := by
            linarith
          exact le_trans (Real.sqrt_le_sqrt hX) hd31
        · have hX : normSq2 X ≤ normSq2 (sub2 ((x 2).2.1, (x 2).2.2) ((x 0).2.1, (x 0).2.2)) := by
            linarith
          exact le_trans (Real.sqrt_le_sqrt hX) hd20
      · have hy : norm2 y ≤ fourDiam x := by
          have heq : sub2 ((x 0).2.1, (x 0).2.2) ((x 1).2.1, (x 1).2.2) = y := by
            ext <;> simp [x, pairCoords, sub2]
          rw [← heq]
          exact le_trans (norm2_spatial_sub_le_dist3 (x 0) (x 1)) (dist3_le_fourDiam x 0 1)
        have hy' : norm2 y' ≤ fourDiam x := by
          have heq : sub2 ((x 2).2.1, (x 2).2.2) ((x 3).2.1, (x 3).2.2) = y' := by
            ext <;> simp [x, pairCoords, sub2]
          rw [← heq]
          exact le_trans (norm2_spatial_sub_le_dist3 (x 2) (x 3)) (dist3_le_fourDiam x 2 3)
        linarith
  · intro m z e hm hz0 hz2m he
    have he1 : e.1 * e.1 + e.2 * e.2 = 1 := he
    have hrad_pos : 0 < m ^ 2 - z ^ 2 / 4 := by nlinarith
    have hkappa_sq : subthresholdKappa m z ^ 2 = m ^ 2 - z ^ 2 / 4 :=
      Real.sq_sqrt (le_of_lt hrad_pos)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [subthresholdMomenta, neg3]; ext <;> ring
    · simp only [subthresholdMomenta, neg3]; ext <;> ring
    · intro i
      unfold norm3
      have hsq : normSq3 (subthresholdMomenta m z e i) = m ^ 2 := by
        fin_cases i <;>
        · simp only [subthresholdMomenta, normSq3, dot3]
          nlinarith [he1, hkappa_sq]
      rw [hsq, Real.sqrt_sq (le_of_lt hm)]
    · intro i j hij
      unfold norm3
      rw [Real.sqrt_lt' (by linarith)]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [subthresholdMomenta, add3, normSq3, dot3]; nlinarith
      · simp only [subthresholdMomenta, add3, normSq3, dot3]; nlinarith
      · simp only [subthresholdMomenta, add3, normSq3, dot3]; nlinarith [he1, hkappa_sq]
      · simp only [subthresholdMomenta, add3, normSq3, dot3]; nlinarith
      · exact absurd rfl hij
      · simp only [subthresholdMomenta, add3, normSq3, dot3]; nlinarith [he1, hkappa_sq]
      · simp only [subthresholdMomenta, add3, normSq3, dot3]; nlinarith
      · simp only [subthresholdMomenta, add3, normSq3, dot3]; nlinarith
      · simp only [subthresholdMomenta, add3, normSq3, dot3]; nlinarith [he1, hkappa_sq]
      · exact absurd rfl hij
      · simp only [subthresholdMomenta, add3, normSq3, dot3]; nlinarith
      · simp only [subthresholdMomenta, add3, normSq3, dot3]; nlinarith [he1, hkappa_sq]
      · simp only [subthresholdMomenta, add3, normSq3, dot3]; nlinarith
      · simp only [subthresholdMomenta, add3, normSq3, dot3]; nlinarith
      · exact absurd rfl hij

theorem lem_productgap (S : SourceDecaySystem) (SL : SourceSlabLimit S) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (x : Fin 4 → Vec3) (e : Vec3), normSq3 e = 1 →
        let g := projGaps e x
        S.UjDerivAbs k x ≤ C * (1 + fourDiam x) ^ 2 *
          Real.exp (-S.M * (g.1 + g.2.2) - 2 * S.m * g.2.1)) ∧
      (∀ x : Fin 4 → Vec3,
        S.UjDerivAbs k x ≤ C * (1 + fourDiam x) ^ 2 * Real.exp (-2 * S.m * fourDiam x)) := by
  obtain ⟨C₂, B_slab, hC₂, hB_slab, hcov, hslab_no_mid, hslab_mid⟩ :=
    sec3_derive_hcov_and_slab_bounds S SL
  obtain ⟨C, hC_pos, hbound_u⟩ :=
    sec3_derive_axis_gamma_bound S.P S.m S.M S.hm_pos S.hM_lower S.a S.C₀ C₂ B_slab
      S.hC₀ hC₂ hB_slab S.ha_meas S.ha_int S.ha_mom hcov hslab_no_mid hslab_mid k
  have hbound : ∀ γ : ℝ, 0 < γ → γ < S.m → ∀ (x : Fin 4 → Vec3) (e : Vec3), normSq3 e = 1 →
      let g := projGaps e x
      S.UjDerivAbs k x ≤ C * (1 + fourDiam x) ^ 2 *
        Real.exp (-S.M * (g.1 + g.2.2) - 2 * γ * g.2.1) :=
    fun γ hγ0 hγm x e he => hbound_u γ hγ0 hγm x e he
  have haxis : ∀ (x : Fin 4 → Vec3) (e : Vec3), normSq3 e = 1 →
      let g := projGaps e x
      S.UjDerivAbs k x ≤ C * (1 + fourDiam x) ^ 2 *
        Real.exp (-S.M * (g.1 + g.2.2) - 2 * S.m * g.2.1) := by
    intro x e he
    dsimp only
    let γ : ℕ → ℝ := fun n => S.m * (1 - 1 / ((n : ℝ) + 2))
    have hγ_lim : Tendsto γ atTop (nhds S.m) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
        have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h0.congr (fun n => ?_)
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have h2 : Tendsto (fun n : ℕ => S.m * (1 - 1 / ((n : ℝ) + 2))) atTop (nhds (S.m * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
      simpa [γ] using h2
    have hcont : Continuous (fun g0 : ℝ =>
        C * (1 + fourDiam x) ^ 2 *
          Real.exp (-S.M * ((projGaps e x).1 + (projGaps e x).2.2) -
            2 * g0 * (projGaps e x).2.1)) := by
      fun_prop
    have hrhs_lim := (hcont.tendsto S.m).comp hγ_lim
    apply ge_of_tendsto hrhs_lim
    refine Eventually.of_forall (fun n => ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one hn_pos]
      linarith
    have hpos1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hγ_pos : 0 < γ n := mul_pos S.hm_pos (by linarith)
    have hγ_lt : γ n < S.m := by
      dsimp only [γ]
      nlinarith [S.hm_pos]
    exact hbound (γ n) hγ_pos hγ_lt x e he
  refine ⟨C, hC_pos, haxis, ?_⟩
  intro x
  have hd_nonneg : 0 ≤ fourDiam x := fourDiam_nonneg x
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
  · have hunit : normSq3 (1, 0, 0) = 1 := by simp [normSq3, dot3]
    have h1 := haxis x (1, 0, 0) hunit
    dsimp only at h1
    have hg := projGaps_nonneg_and_sum (1, 0, 0) x 0 0
    dsimp only at hg
    have hexp : -S.M * ((projGaps (1, 0, 0) x).1 + (projGaps (1, 0, 0) x).2.2) -
        2 * S.m * (projGaps (1, 0, 0) x).2.1 ≤ -2 * S.m * fourDiam x := by
      rw [← hd0]
      nlinarith [S.hm_pos, S.hM_lower, hg.1, hg.2.1, hg.2.2.1]
    exact le_trans h1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity))
  · obtain ⟨i, j, hij⟩ := exists_pair_eq_fourDiam x
    let d := fourDiam x
    let e := smul3 (1 / d) (sub3 (x i) (x j))
    have hsub_sq : normSq3 (sub3 (x i) (x j)) = d ^ 2 := by
      have h1 : Real.sqrt (normSq3 (sub3 (x i) (x j))) = d := hij
      rw [← h1, Real.sq_sqrt (normSq3_nonneg _)]
    have he_unit : normSq3 e = 1 := by
      have h1 : normSq3 e = (1 / d) ^ 2 * normSq3 (sub3 (x i) (x j)) := by
        simp only [e, smul3, normSq3, dot3]
        ring
      rw [h1, hsub_sq]
      have hd_ne : d ≠ 0 := ne_of_gt hd_pos
      field_simp [hd_ne]
    have hdot : dot3 e (x i) - dot3 e (x j) = d := by
      have h1 : dot3 e (x i) - dot3 e (x j) = (1 / d) * normSq3 (sub3 (x i) (x j)) := by
        simp only [e, smul3, sub3, normSq3, dot3]
        ring
      rw [h1, hsub_sq]
      have hd_ne : d ≠ 0 := ne_of_gt hd_pos
      field_simp [hd_ne]
    have h1 := haxis x e he_unit
    dsimp only at h1
    have hg := projGaps_nonneg_and_sum e x i j
    dsimp only at hg
    have hexp : -S.M * ((projGaps e x).1 + (projGaps e x).2.2) -
        2 * S.m * (projGaps e x).2.1 ≤ -2 * S.m * fourDiam x := by
      have hsum : d ≤ (projGaps e x).1 + (projGaps e x).2.1 + (projGaps e x).2.2 := by
        linarith [hg.2.2.2]
      nlinarith [S.hm_pos, S.hM_lower, hg.1, hg.2.2.1]
    exact le_trans h1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity))

end IsingNontrivialScattering.Proofs
