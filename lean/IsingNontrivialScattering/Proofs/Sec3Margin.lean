-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators
open MeasureTheory

/-! ### Section 3: Strict Diameter Decay Margin and `pairCoords` Unit Jacobian

We prove two core unconditional geometric results of Section 3:
1. **Strict diameter decay margin (following Eq. (3.2)):** For `0 < m`, `2m < M`, `0 < z < 2m`,
   unit `e ∈ S¹`, and `q = subthresholdMomenta m z e`, there exists `η > 0` such that for
   every `x : Fin 4 → Vec3`, there is a unit axis `u ∈ S²` with
   `∑_i q_i · x_i + η * fourDiam x ≤ M * (g₁ + g₃) + 2m * g₂`,
   and similarly with uniform margin `η' > 0` on an open neighborhood of translation-invariant
   weights `q'` satisfying `∑_i q'_i = 0`.
2. **Unit Jacobian of Eq. (3.2) (`pairCoords`):** The `9 × 9` linear map from
   `(T, s, s', X, y, y')` to the three difference vectors `(x₀ - x₃, x₁ - x₃, x₂ - x₃)`
   (and the `12 × 12` full-coordinate map including the center-of-mass mean) has `|det| = 1`,
   hence preserves `9`-dimensional Lebesgue measure on difference space. -/

/-! #### Part 1: Elementary `Vec3` Inner-Product and Projection Helpers -/

private lemma dot3_comm (a b : Vec3) : dot3 a b = dot3 b a := by
  unfold dot3; ring

private lemma dot3_add_left (a b c : Vec3) : dot3 (add3 a b) c = dot3 a c + dot3 b c := by
  unfold dot3 add3; ring

private lemma dot3_add_right (a b c : Vec3) : dot3 a (add3 b c) = dot3 a b + dot3 a c := by
  unfold dot3 add3; ring

private lemma dot3_sub_left (a b c : Vec3) : dot3 (sub3 a b) c = dot3 a c - dot3 b c := by
  unfold dot3 sub3; ring

private lemma dot3_sub_right (a b c : Vec3) : dot3 a (sub3 b c) = dot3 a b - dot3 a c := by
  unfold dot3 sub3; ring

private lemma dot3_smul_left (r : ℝ) (a b : Vec3) : dot3 (smul3 r a) b = r * dot3 a b := by
  unfold dot3 smul3; ring

private lemma dot3_smul_right (r : ℝ) (a b : Vec3) : dot3 a (smul3 r b) = r * dot3 a b := by
  unfold dot3 smul3; ring

private lemma normSq3_nonneg (a : Vec3) : 0 ≤ normSq3 a := by
  unfold normSq3 dot3
  nlinarith [sq_nonneg a.1, sq_nonneg a.2.1, sq_nonneg a.2.2]

private lemma norm3_nonneg (a : Vec3) : 0 ≤ norm3 a := Real.sqrt_nonneg _

private lemma norm3_sq (a : Vec3) : norm3 a ^ 2 = normSq3 a :=
  Real.sq_sqrt (normSq3_nonneg a)

private lemma normSq3_smul (r : ℝ) (a : Vec3) : normSq3 (smul3 r a) = r ^ 2 * normSq3 a := by
  unfold normSq3 dot3 smul3; ring

private lemma normSq3_sub_comm (a b : Vec3) : normSq3 (sub3 a b) = normSq3 (sub3 b a) := by
  unfold normSq3 dot3 sub3; ring

private lemma dist3_symm (a b : Vec3) : dist3 a b = dist3 b a := by
  unfold dist3 norm3; rw [normSq3_sub_comm]

private lemma dist3_nonneg (a b : Vec3) : 0 ≤ dist3 a b := norm3_nonneg _

private lemma abs_dot3_le (a b : Vec3) : |dot3 a b| ≤ norm3 a * norm3 b := by
  have hsq : dot3 a b ^ 2 ≤ normSq3 a * normSq3 b := by
    unfold normSq3 dot3
    nlinarith [sq_nonneg (a.1 * b.2.1 - a.2.1 * b.1),
               sq_nonneg (a.1 * b.2.2 - a.2.2 * b.1),
               sq_nonneg (a.2.1 * b.2.2 - a.2.2 * b.2.1)]
  have hmul : 0 ≤ norm3 a * norm3 b := mul_nonneg (norm3_nonneg a) (norm3_nonneg b)
  rw [← abs_of_nonneg hmul]
  exact sq_le_sq.mp (by rw [mul_pow, norm3_sq, norm3_sq]; exact hsq)

private lemma norm3_sub_le (a b : Vec3) : norm3 (sub3 a b) ≤ norm3 a + norm3 b := by
  have h1 : 0 ≤ norm3 a + norm3 b := add_nonneg (norm3_nonneg a) (norm3_nonneg b)
  have hcs := abs_dot3_le a b
  have hsq : normSq3 (sub3 a b) ≤ (norm3 a + norm3 b) ^ 2 := by
    have hexp : normSq3 (sub3 a b) = normSq3 a + normSq3 b - 2 * dot3 a b := by
      unfold normSq3 dot3 sub3; ring
    rw [hexp, add_sq, norm3_sq, norm3_sq]
    linarith [neg_abs_le (dot3 a b)]
  exact (Real.sqrt_le_iff).mpr ⟨h1, hsq⟩

/-- Component of `v` perpendicular to a unit vector `u`. -/
private def perp3 (u v : Vec3) : Vec3 := sub3 v (smul3 (dot3 u v) u)

private lemma dot3_perp3_unit (u v : Vec3) (hu : normSq3 u = 1) :
    dot3 u (perp3 u v) = 0 := by
  unfold perp3
  rw [dot3_sub_right, dot3_smul_right]
  change dot3 u v - dot3 u v * normSq3 u = 0
  rw [hu, mul_one, sub_self]

private lemma pythagoras_perp3 (u v : Vec3) (hu : normSq3 u = 1) :
    normSq3 v = dot3 u v ^ 2 + normSq3 (perp3 u v) := by
  have h1 : normSq3 (perp3 u v) = normSq3 v - 2 * dot3 u v ^ 2 + dot3 u v ^ 2 * normSq3 u := by
    unfold perp3 normSq3 dot3 sub3 smul3; ring
  rw [h1, hu, mul_one]; ring

private lemma dot3_decomp_unit (u a b : Vec3) (hu : normSq3 u = 1) :
    dot3 a b = dot3 u a * dot3 u b + dot3 (perp3 u a) (perp3 u b) := by
  have h1 : dot3 (perp3 u a) (perp3 u b) =
      dot3 a b - 2 * (dot3 u a * dot3 u b) + dot3 u a * dot3 u b * normSq3 u := by
    unfold perp3 normSq3 dot3 sub3 smul3; ring
  rw [h1, hu, mul_one]; ring

private lemma norm3_perp3_le (u v : Vec3) (hu : normSq3 u = 1) :
    norm3 (perp3 u v) ≤ norm3 v := by
  unfold norm3
  apply Real.sqrt_le_sqrt
  have h := pythagoras_perp3 u v hu
  nlinarith [sq_nonneg (dot3 u v)]

private lemma perp3_sub (u a b : Vec3) :
    perp3 u (sub3 a b) = sub3 (perp3 u a) (perp3 u b) := by
  unfold perp3 sub3 smul3 dot3
  ext <;> dsimp <;> ring

/-! #### Diameter and Sorting-Network Helpers -/

private lemma dist3_le_fourDiam (x : Fin 4 → Vec3) (i j : Fin 4) :
    dist3 (x i) (x j) ≤ fourDiam x := by
  have h01 : dist3 (x 0) (x 1) ≤ fourDiam x := le_trans (le_max_left _ _) (le_max_left _ _)
  have h02 : dist3 (x 0) (x 2) ≤ fourDiam x := le_trans (le_max_right _ _) (le_max_left _ _)
  have h03 : dist3 (x 0) (x 3) ≤ fourDiam x :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have h12 : dist3 (x 1) (x 2) ≤ fourDiam x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have h13 : dist3 (x 1) (x 3) ≤ fourDiam x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have h23 : dist3 (x 2) (x 3) ≤ fourDiam x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hself : ∀ a : Vec3, dist3 a a = 0 := fun a => by
    unfold dist3 norm3 normSq3 dot3 sub3; simp
  have hnn : 0 ≤ fourDiam x := le_trans (dist3_nonneg (x 0) (x 1)) h01
  fin_cases i <;> fin_cases j
  · rw [hself]; exact hnn
  · exact h01
  · exact h02
  · exact h03
  · rw [dist3_symm]; exact h01
  · rw [hself]; exact hnn
  · exact h12
  · exact h13
  · rw [dist3_symm]; exact h02
  · rw [dist3_symm]; exact h12
  · rw [hself]; exact hnn
  · exact h23
  · rw [dist3_symm]; exact h03
  · rw [dist3_symm]; exact h13
  · rw [dist3_symm]; exact h23
  · rw [hself]; exact hnn

private lemma fourDiam_nonneg (x : Fin 4 → Vec3) : 0 ≤ fourDiam x :=
  le_trans (dist3_nonneg (x 0) (x 1)) (dist3_le_fourDiam x 0 1)

private lemma exists_diam_pair (x : Fin 4 → Vec3) :
    ∃ a b : Fin 4, dist3 (x a) (x b) = fourDiam x := by
  unfold fourDiam
  rcases max_choice (max (dist3 (x 0) (x 1)) (dist3 (x 0) (x 2)))
      (max (max (dist3 (x 0) (x 3)) (dist3 (x 1) (x 2)))
        (max (dist3 (x 1) (x 3)) (dist3 (x 2) (x 3)))) with h | h <;> rw [h]
  · rcases max_choice (dist3 (x 0) (x 1)) (dist3 (x 0) (x 2)) with h1 | h1 <;> rw [h1]
    · exact ⟨0, 1, rfl⟩
    · exact ⟨0, 2, rfl⟩
  · rcases max_choice (max (dist3 (x 0) (x 3)) (dist3 (x 1) (x 2)))
        (max (dist3 (x 1) (x 3)) (dist3 (x 2) (x 3))) with h1 | h1 <;> rw [h1]
    · rcases max_choice (dist3 (x 0) (x 3)) (dist3 (x 1) (x 2)) with h2 | h2 <;> rw [h2]
      · exact ⟨0, 3, rfl⟩
      · exact ⟨1, 2, rfl⟩
    · rcases max_choice (dist3 (x 1) (x 3)) (dist3 (x 2) (x 3)) with h2 | h2 <;> rw [h2]
      · exact ⟨1, 3, rfl⟩
      · exact ⟨2, 3, rfl⟩

private lemma sort4_ordered (a b c d : ℝ) :
    let s := sort4 a b c d
    s.1 ≤ s.2.1 ∧ s.2.1 ≤ s.2.2.1 ∧ s.2.2.1 ≤ s.2.2.2 := by
  dsimp only [sort4]
  refine ⟨?_, min_le_max, ?_⟩
  · exact le_min (le_trans (min_le_left _ _) (le_max_left _ _))
      (le_min (le_trans (min_le_left _ _) (min_le_max))
        (le_trans (min_le_right _ _) (min_le_max)))
  · exact max_le (max_le (le_trans min_le_max (le_max_left _ _))
      (le_trans min_le_max (le_max_right _ _)))
      (le_trans (min_le_left _ _) (le_max_left _ _))

private lemma sort4_endpoints (a b c d : ℝ) :
    (sort4 a b c d).1 = min (min a b) (min c d) ∧
    (sort4 a b c d).2.2.2 = max (max a b) (max c d) := ⟨rfl, rfl⟩

private lemma sort4_mem (a b c d : ℝ) :
    let s := sort4 a b c d
    ∀ t, (t = a ∨ t = b ∨ t = c ∨ t = d) →
      (t = s.1 ∨ t = s.2.1 ∨ t = s.2.2.1 ∨ t = s.2.2.2) := by
  intro s t ht
  dsimp only [s, sort4]
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *]
  all_goals
    rcases le_total a c with hac | hca <;> rcases le_total b d with hbd | hdb <;>
      rcases le_total b c with hbc | hcb <;> rcases le_total a d with had | hda <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *]
    all_goals rcases ht with rfl | rfl | rfl | rfl <;> tauto

private lemma projGaps_nonneg (u : Vec3) (x : Fin 4 → Vec3) :
    0 ≤ (projGaps u x).1 ∧ 0 ≤ (projGaps u x).2.1 ∧ 0 ≤ (projGaps u x).2.2 := by
  have ⟨h1, h2, h3⟩ := sort4_ordered (dot3 u (x 0)) (dot3 u (x 1)) (dot3 u (x 2)) (dot3 u (x 3))
  exact ⟨sub_nonneg.mpr h1, sub_nonneg.mpr h2, sub_nonneg.mpr h3⟩

private lemma projGaps_sum (u : Vec3) (x : Fin 4 → Vec3) :
    (projGaps u x).1 + (projGaps u x).2.1 + (projGaps u x).2.2 =
      max (max (dot3 u (x 0)) (dot3 u (x 1))) (max (dot3 u (x 2)) (dot3 u (x 3))) -
      min (min (dot3 u (x 0)) (dot3 u (x 1))) (min (dot3 u (x 2)) (dot3 u (x 3))) := by
  unfold projGaps
  have ⟨h1, h4⟩ := sort4_endpoints (dot3 u (x 0)) (dot3 u (x 1)) (dot3 u (x 2)) (dot3 u (x 3))
  dsimp only
  linarith

private lemma proj_near_endpoint (u : Vec3) (x : Fin 4 → Vec3) (k : Fin 4) :
    let s := sort4 (dot3 u (x 0)) (dot3 u (x 1)) (dot3 u (x 2)) (dot3 u (x 3))
    let g := projGaps u x
    dot3 u (x k) - s.1 ≤ g.1 + g.2.2 ∨ s.2.2.2 - dot3 u (x k) ≤ g.1 + g.2.2 := by
  intro s g
  have hmem : dot3 u (x k) = s.1 ∨ dot3 u (x k) = s.2.1 ∨
      dot3 u (x k) = s.2.2.1 ∨ dot3 u (x k) = s.2.2.2 := by
    apply sort4_mem
    fin_cases k <;> simp
  have ⟨hg1, _, hg3⟩ := projGaps_nonneg u x
  rcases hmem with h | h | h | h
  · left; rw [h, sub_self]; linarith
  · left; rw [h]; change g.1 ≤ g.1 + g.2.2; linarith
  · right; rw [h]; change g.2.2 ≤ g.1 + g.2.2; linarith
  · right; rw [h, sub_self]; linarith

/-! #### Part 2: Strict Diameter Decay Margin (Exact and Translation-Invariant Neighborhood) -/

private lemma subthreshold_pair_norm_sum_le (m z : ℝ) (e : Vec2)
    (hz0 : 0 < z) (he : onUnitCircle e)
    (u : Vec3) (hu : normSq3 u = 1) :
    let q := subthresholdMomenta m z e
    |dot3 (q 0) u| + |dot3 (q 1) u| ≤ max z (2 * subthresholdKappa m z) := by
  intro q
  have hκ_nonneg : 0 ≤ subthresholdKappa m z := Real.sqrt_nonneg _
  have hsum_norm : norm3 (add3 (q 0) (q 1)) = z := by
    unfold norm3 normSq3 dot3 add3 q subthresholdMomenta
    have hval : (-z / 2 + -z / 2) * (-z / 2 + -z / 2) +
        (-(subthresholdKappa m z * e.1) + subthresholdKappa m z * e.1) *
          (-(subthresholdKappa m z * e.1) + subthresholdKappa m z * e.1) +
        (-(subthresholdKappa m z * e.2) + subthresholdKappa m z * e.2) *
          (-(subthresholdKappa m z * e.2) + subthresholdKappa m z * e.2) = z ^ 2 := by ring
    dsimp only at hval ⊢
    rw [show (-z / 2 + -z / 2) * (-z / 2 + -z / 2) +
        (-(subthresholdKappa m z) * e.1 + subthresholdKappa m z * e.1) *
          (-(subthresholdKappa m z) * e.1 + subthresholdKappa m z * e.1) +
        (-(subthresholdKappa m z) * e.2 + subthresholdKappa m z * e.2) *
          (-(subthresholdKappa m z) * e.2 + subthresholdKappa m z * e.2) = z ^ 2 by ring]
    exact Real.sqrt_sq (le_of_lt hz0)
  have hdiff_norm : norm3 (sub3 (q 0) (q 1)) = 2 * subthresholdKappa m z := by
    unfold norm3 normSq3 dot3 sub3 q subthresholdMomenta
    have he1 : e.1 * e.1 + e.2 * e.2 = 1 := he
    have : (-z / 2 - -z / 2) * (-z / 2 - -z / 2) +
        (-subthresholdKappa m z * e.1 - subthresholdKappa m z * e.1) *
          (-subthresholdKappa m z * e.1 - subthresholdKappa m z * e.1) +
        (-subthresholdKappa m z * e.2 - subthresholdKappa m z * e.2) *
          (-subthresholdKappa m z * e.2 - subthresholdKappa m z * e.2) =
        (2 * subthresholdKappa m z) ^ 2 := by
      calc _ = 4 * subthresholdKappa m z ^ 2 * (e.1 * e.1 + e.2 * e.2) := by ring
        _ = 4 * subthresholdKappa m z ^ 2 * 1 := by rw [he1]
        _ = (2 * subthresholdKappa m z) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by linarith)]
  have hu_norm : norm3 u = 1 := by unfold norm3; rw [hu, Real.sqrt_one]
  have h1 : |dot3 (q 0) u + dot3 (q 1) u| ≤ z := by
    rw [← dot3_add_left]
    calc |dot3 (add3 (q 0) (q 1)) u| ≤ norm3 (add3 (q 0) (q 1)) * norm3 u := abs_dot3_le _ _
      _ = z := by rw [hsum_norm, hu_norm, mul_one]
  have h2 : |dot3 (q 0) u - dot3 (q 1) u| ≤ 2 * subthresholdKappa m z := by
    rw [← dot3_sub_left]
    calc |dot3 (sub3 (q 0) (q 1)) u| ≤ norm3 (sub3 (q 0) (q 1)) * norm3 u := abs_dot3_le _ _
      _ = 2 * subthresholdKappa m z := by rw [hdiff_norm, hu_norm, mul_one]
  have habs : |dot3 (q 0) u| + |dot3 (q 1) u| =
      max |dot3 (q 0) u + dot3 (q 1) u| |dot3 (q 0) u - dot3 (q 1) u| := by
    rcases le_total 0 (dot3 (q 0) u) with h0 | h0 <;>
      rcases le_total 0 (dot3 (q 1) u) with h1' | h1'
    · rw [abs_of_nonneg h0, abs_of_nonneg h1', abs_of_nonneg (add_nonneg h0 h1')]
      exact (max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)).symm
    · rw [abs_of_nonneg h0, abs_of_nonpos h1', abs_of_nonneg (sub_nonneg.mpr (le_trans h1' h0))]
      exact (max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)).symm
    · rw [abs_of_nonpos h0, abs_of_nonneg h1', abs_of_nonpos (sub_nonpos.mpr (le_trans h0 h1'))]
      have hle : |dot3 (q 0) u + dot3 (q 1) u| ≤ -(dot3 (q 0) u - dot3 (q 1) u) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [max_eq_right hle]; ring
    · rw [abs_of_nonpos h0, abs_of_nonpos h1', abs_of_nonpos (add_nonpos h0 h1')]
      have hle : |dot3 (q 0) u - dot3 (q 1) u| ≤ -(dot3 (q 0) u + dot3 (q 1) u) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [max_eq_left hle]; ring
  rw [habs]
  exact max_le_max h1 h2

private lemma subthreshold_norm_eq_m (m z : ℝ) (e : Vec2)
    (hm : 0 < m) (hz0 : 0 < z) (hz2m : z < 2 * m) (he : onUnitCircle e) (i : Fin 4) :
    norm3 (subthresholdMomenta m z e i) = m := by
  have hsq : m ^ 2 - z ^ 2 / 4 ≥ 0 := by nlinarith
  have hκsq : subthresholdKappa m z ^ 2 = m ^ 2 - z ^ 2 / 4 := Real.sq_sqrt hsq
  have he1 : e.1 * e.1 + e.2 * e.2 = 1 := he
  unfold norm3 normSq3 dot3 subthresholdMomenta
  fin_cases i
  all_goals
    dsimp only
    conv_rhs => rw [← Real.sqrt_sq (le_of_lt hm)]
    congr 1
    calc _ = z ^ 2 / 4 + subthresholdKappa m z ^ 2 * (e.1 * e.1 + e.2 * e.2) := by ring
      _ = z ^ 2 / 4 + (m ^ 2 - z ^ 2 / 4) * 1 := by rw [hκsq, he1]
      _ = m ^ 2 := by ring

/-- **Section 3 (Strict Diameter Decay Margin Following Eq. (3.2), Unconditional):**
For `0 < m`, `2m < M`, `0 < z < 2m`, unit `e ∈ S¹`, and `q = subthresholdMomenta m z e`:
1. There exists `η > 0` such that for every `x : Fin 4 → Vec3`, there is a unit axis
   `u ∈ S²` (`normSq3 u = 1`) with
   `∑_i q_i · x_i + η * fourDiam x ≤ M * (g₁ + g₃) + 2m * g₂`.
2. Moreover, there exist `δ > 0` and `η' > 0` such that for EVERY translation-invariant
   weight tuple `q' : Fin 4 → Vec3` satisfying `q' 0 + q' 1 + q' 2 + q' 3 = 0` and
   `∀ i, dist3 (q' i) (q i) < δ`, the same strict margin holds with `η'`. -/
theorem sec3_strict_diameter_margin
    (m M z : ℝ) (e : Vec2)
    (hm : 0 < m) (hM : 2 * m < M) (hz0 : 0 < z) (hz2m : z < 2 * m) (he : onUnitCircle e) :
    let q := subthresholdMomenta m z e
    (∃ η : ℝ, 0 < η ∧ ∀ x : Fin 4 → Vec3, ∃ u : Vec3, normSq3 u = 1 ∧
      let g := projGaps u x
      (∑ i : Fin 4, dot3 (q i) (x i)) + η * fourDiam x ≤
        M * (g.1 + g.2.2) + 2 * m * g.2.1) ∧
    (∃ δ η' : ℝ, 0 < δ ∧ 0 < η' ∧
      ∀ q' : Fin 4 → Vec3,
        add3 (add3 (q' 0) (q' 1)) (add3 (q' 2) (q' 3)) = (0, 0, 0) →
        (∀ i : Fin 4, dist3 (q' i) (q i) < δ) →
        ∀ x : Fin 4 → Vec3, ∃ u : Vec3, normSq3 u = 1 ∧
          let g := projGaps u x
          (∑ i : Fin 4, dot3 (q' i) (x i)) + η' * fourDiam x ≤
            M * (g.1 + g.2.2) + 2 * m * g.2.1) := by
  intro q
  have hκ_lt : 2 * subthresholdKappa m z < 2 * m := by
    have hsq : subthresholdKappa m z ^ 2 = m ^ 2 - z ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
    have hlt : subthresholdKappa m z ^ 2 < m ^ 2 := by nlinarith
    have h1 : subthresholdKappa m z < m := by nlinarith [Real.sqrt_nonneg (m ^ 2 - z ^ 2 / 4)]
    linarith
  set α : ℝ := 2 * m - max z (2 * subthresholdKappa m z)
  have hα_pos : 0 < α := by
    simp only [α, sub_pos, max_lt_iff]
    exact ⟨hz2m, hκ_lt⟩
  set c₀ : ℝ := α ^ 2 / (128 * m ^ 2)
  have hc₀_pos : 0 < c₀ := div_pos (sq_pos_of_pos hα_pos) (by positivity)
  set η : ℝ := min (α / 2) ((M - 2 * m) * c₀)
  have hη_pos : 0 < η := lt_min (by linarith) (mul_pos (by linarith) hc₀_pos)
  have hmain : ∀ x : Fin 4 → Vec3, ∃ u : Vec3, normSq3 u = 1 ∧
      let g := projGaps u x
      (∑ i : Fin 4, dot3 (q i) (x i)) + η * fourDiam x ≤
        M * (g.1 + g.2.2) + 2 * m * g.2.1 := by
    intro x
    set d := fourDiam x
    have hd_nonneg : 0 ≤ d := fourDiam_nonneg x
    -- Pairing formula `∑ q_i · x_i = q₀ · (x₀ - x₂) + q₁ · (x₁ - x₃)`
    have hpair : (∑ i : Fin 4, dot3 (q i) (x i)) =
        dot3 (q 0) (sub3 (x 0) (x 2)) + dot3 (q 1) (sub3 (x 1) (x 3)) := by
      rw [Fin.sum_univ_four]
      have hq2 : q 2 = neg3 (q 0) := by unfold q subthresholdMomenta neg3; ext <;> dsimp <;> ring
      have hq3 : q 3 = neg3 (q 1) := by unfold q subthresholdMomenta neg3; ext <;> dsimp <;> ring
      rw [hq2, hq3]
      unfold dot3 sub3 neg3; ring
    by_cases hd0 : d = 0
    · refine ⟨(1, 0, 0), by unfold normSq3 dot3; ring, ?_⟩
      have hdist0 : ∀ i j : Fin 4, x i = x j := by
        intro i j
        have hle : dist3 (x i) (x j) ≤ 0 := hd0 ▸ dist3_le_fourDiam x i j
        have hsq0 : normSq3 (sub3 (x i) (x j)) = 0 := by
          have := norm3_sq (sub3 (x i) (x j))
          have hge := normSq3_nonneg (sub3 (x i) (x j))
          have h0 : dist3 (x i) (x j) = 0 := le_antisymm hle (dist3_nonneg _ _)
          unfold dist3 at h0
          nlinarith
        unfold normSq3 dot3 sub3 at hsq0
        have c1 : (x i).1 - (x j).1 = 0 := by nlinarith [sq_nonneg ((x i).2.1 - (x j).2.1), sq_nonneg ((x i).2.2 - (x j).2.2)]
        have c2 : (x i).2.1 - (x j).2.1 = 0 := by nlinarith [sq_nonneg ((x i).1 - (x j).1), sq_nonneg ((x i).2.2 - (x j).2.2)]
        have c3 : (x i).2.2 - (x j).2.2 = 0 := by nlinarith [sq_nonneg ((x i).1 - (x j).1), sq_nonneg ((x i).2.1 - (x j).2.1)]
        ext <;> linarith
      rw [hpair, hdist0 0 2, hdist0 1 3, hd0]
      have hz0' : sub3 (x 2) (x 2) = (0, 0, 0) := by unfold sub3; ext <;> dsimp <;> ring
      have hz1' : sub3 (x 3) (x 3) = (0, 0, 0) := by unfold sub3; ext <;> dsimp <;> ring
      rw [hz0', hz1']
      have hdot0 : ∀ a : Vec3, dot3 a (0, 0, 0) = 0 := fun a => by unfold dot3; ring
      rw [hdot0, hdot0]
      have ⟨hg1, hg2, hg3⟩ := projGaps_nonneg (1, 0, 0) x
      nlinarith
    · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
      obtain ⟨a, b, hab⟩ := exists_diam_pair x
      let u : Vec3 := smul3 d⁻¹ (sub3 (x b) (x a))
      have hu : normSq3 u = 1 := by
        unfold u
        rw [normSq3_smul]
        have hba : normSq3 (sub3 (x b) (x a)) = d ^ 2 := by
          rw [normSq3_sub_comm, ← norm3_sq]
          exact congrArg (· ^ 2) hab
        rw [hba]
        field_simp [ne_of_gt hd_pos]
      have hu_norm : norm3 u = 1 := by unfold norm3; rw [hu, Real.sqrt_one]
      refine ⟨u, hu, ?_⟩
      set g := projGaps u x
      set s := g.1 + g.2.2
      have ⟨hg1, hg2, hg3⟩ := projGaps_nonneg u x
      have hs_nonneg : 0 ≤ s := add_nonneg hg1 hg3
      -- Check `t_b - t_a = d` and `g.1 + g.2.1 + g.2.2 = d`
      have htb_ta : dot3 u (x b) - dot3 u (x a) = d := by
        rw [← dot3_sub_right]
        unfold u
        rw [dot3_smul_left]
        have hba : normSq3 (sub3 (x b) (x a)) = d ^ 2 := by
          rw [normSq3_sub_comm, ← norm3_sq]
          exact congrArg (· ^ 2) hab
        change d⁻¹ * normSq3 (sub3 (x b) (x a)) = d
        rw [hba]; field_simp [ne_of_gt hd_pos]
      have hproj_le : ∀ i j : Fin 4, dot3 u (x i) - dot3 u (x j) ≤ d := by
        intro i j
        rw [← dot3_sub_right]
        calc dot3 u (sub3 (x i) (x j))
            ≤ |dot3 u (sub3 (x i) (x j))| := le_abs_self _
          _ ≤ norm3 u * dist3 (x i) (x j) := abs_dot3_le u (sub3 (x i) (x j))
          _ = dist3 (x i) (x j) := by rw [hu_norm, one_mul]
          _ ≤ d := dist3_le_fourDiam x i j
      have hmin_eq : min (min (dot3 u (x 0)) (dot3 u (x 1)))
          (min (dot3 u (x 2)) (dot3 u (x 3))) = dot3 u (x a) := by
        apply le_antisymm
        · fin_cases a
          · exact le_trans (min_le_left _ _) (min_le_left _ _)
          · exact le_trans (min_le_left _ _) (min_le_right _ _)
          · exact le_trans (min_le_right _ _) (min_le_left _ _)
          · exact le_trans (min_le_right _ _) (min_le_right _ _)
        · refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
          · linarith [hproj_le b 0]
          · linarith [hproj_le b 1]
          · linarith [hproj_le b 2]
          · linarith [hproj_le b 3]
      have hmax_eq : max (max (dot3 u (x 0)) (dot3 u (x 1)))
          (max (dot3 u (x 2)) (dot3 u (x 3))) = dot3 u (x b) := by
        apply le_antisymm
        · refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
          · linarith [hproj_le 0 a]
          · linarith [hproj_le 1 a]
          · linarith [hproj_le 2 a]
          · linarith [hproj_le 3 a]
        · fin_cases b
          · exact le_trans (le_max_left _ _) (le_max_left _ _)
          · exact le_trans (le_max_right _ _) (le_max_left _ _)
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
      have hgsum : g.1 + g.2.1 + g.2.2 = d := by
        rw [projGaps_sum, hmax_eq, hmin_eq, htb_ta]
      have hdecay_eq : M * (g.1 + g.2.2) + 2 * m * g.2.1 = 2 * m * d + (M - 2 * m) * s := by
        have : g.2.1 = d - s := by linarith
        rw [this]; ring
      dsimp only
      rw [hdecay_eq, hpair]
      have hq0_norm : norm3 (q 0) = m := subthreshold_norm_eq_m m z e hm hz0 hz2m he 0
      have hq1_norm : norm3 (q 1) = m := subthreshold_norm_eq_m m z e hm hz0 hz2m he 1
      -- Case split on `s ≥ c₀ * d` vs `s < c₀ * d`
      by_cases hs_big : c₀ * d ≤ s
      · have hW_le : dot3 (q 0) (sub3 (x 0) (x 2)) + dot3 (q 1) (sub3 (x 1) (x 3)) ≤ 2 * m * d := by
          have h0 : dot3 (q 0) (sub3 (x 0) (x 2)) ≤ m * d :=
            calc dot3 (q 0) (sub3 (x 0) (x 2))
                ≤ |dot3 (q 0) (sub3 (x 0) (x 2))| := le_abs_self _
              _ ≤ norm3 (q 0) * dist3 (x 0) (x 2) := abs_dot3_le _ _
              _ ≤ m * d := by rw [hq0_norm]; exact mul_le_mul_of_nonneg_left (dist3_le_fourDiam x 0 2) (le_of_lt hm)
          have h1 : dot3 (q 1) (sub3 (x 1) (x 3)) ≤ m * d :=
            calc dot3 (q 1) (sub3 (x 1) (x 3))
                ≤ |dot3 (q 1) (sub3 (x 1) (x 3))| := le_abs_self _
              _ ≤ norm3 (q 1) * dist3 (x 1) (x 3) := abs_dot3_le _ _
              _ ≤ m * d := by rw [hq1_norm]; exact mul_le_mul_of_nonneg_left (dist3_le_fourDiam x 1 3) (le_of_lt hm)
          linarith
        have hη_le : η ≤ (M - 2 * m) * c₀ := min_le_right _ _
        have hmargin : η * d ≤ (M - 2 * m) * s := by
          calc η * d ≤ ((M - 2 * m) * c₀) * d := mul_le_mul_of_nonneg_right hη_le hd_nonneg
            _ = (M - 2 * m) * (c₀ * d) := by ring
            _ ≤ (M - 2 * m) * s := mul_le_mul_of_nonneg_left hs_big (by linarith)
        linarith
      · push Not at hs_big
        -- Perpendicular distance bound `norm3 (perp3 u (x k - x a)) ≤ √(2 d s)`
        have hperp_ba : perp3 u (sub3 (x b) (x a)) = (0, 0, 0) := by
          unfold perp3
          rw [dot3_sub_right, htb_ta]
          unfold u smul3 sub3
          ext <;> dsimp <;> field_simp [ne_of_gt hd_pos] <;> ring
        have hperp_eq : ∀ k : Fin 4, perp3 u (sub3 (x k) (x b)) = perp3 u (sub3 (x k) (x a)) := by
          intro k
          have hsub : sub3 (x k) (x b) = sub3 (sub3 (x k) (x a)) (sub3 (x b) (x a)) := by
            unfold sub3; ext <;> dsimp <;> ring
          rw [hsub, perp3_sub, hperp_ba]
          unfold sub3; ext <;> dsimp <;> ring
        have hperp_bound : ∀ k : Fin 4, norm3 (perp3 u (sub3 (x k) (x a))) ≤ Real.sqrt (2 * d * s) := by
          intro k
          have hnear := proj_near_endpoint u x k
          dsimp only at hnear
          have hs1 : (sort4 (dot3 u (x 0)) (dot3 u (x 1)) (dot3 u (x 2)) (dot3 u (x 3))).1 =
              dot3 u (x a) := by rw [(sort4_endpoints _ _ _ _).1, hmin_eq]
          have hs4 : (sort4 (dot3 u (x 0)) (dot3 u (x 1)) (dot3 u (x 2)) (dot3 u (x 3))).2.2.2 =
              dot3 u (x b) := by rw [(sort4_endpoints _ _ _ _).2, hmax_eq]
          rw [hs1, hs4] at hnear
          have hs_le_d : s ≤ d := by linarith
          unfold norm3
          apply Real.sqrt_le_sqrt
          rcases hnear with hleft | hright
          · have htbk : d - s ≤ dot3 u (x b) - dot3 u (x k) := by linarith
            have hds_nn : 0 ≤ d - s := by linarith
            have hpy := pythagoras_perp3 u (sub3 (x k) (x b)) hu
            rw [hperp_eq k] at hpy
            have hdist_le : normSq3 (sub3 (x k) (x b)) ≤ d ^ 2 := by
              rw [← norm3_sq]; exact pow_le_pow_left₀ (dist3_nonneg _ _) (dist3_le_fourDiam x k b) 2
            have hdot_sq : (d - s) ^ 2 ≤ dot3 u (sub3 (x k) (x b)) ^ 2 := by
              have hneg : dot3 u (sub3 (x k) (x b)) = -(dot3 u (x b) - dot3 u (x k)) := by
                rw [dot3_sub_right]; ring
              rw [hneg, neg_sq]
              exact pow_le_pow_left₀ hds_nn htbk 2
            have hss : 0 ≤ s ^ 2 := sq_nonneg s
            linarith [show (d - s) ^ 2 = d ^ 2 - 2 * d * s + s ^ 2 by ring]
          · have htak : d - s ≤ dot3 u (x k) - dot3 u (x a) := by linarith
            have hds_nn : 0 ≤ d - s := by linarith
            have hpy := pythagoras_perp3 u (sub3 (x k) (x a)) hu
            have hdist_le : normSq3 (sub3 (x k) (x a)) ≤ d ^ 2 := by
              rw [← norm3_sq]; exact pow_le_pow_left₀ (dist3_nonneg _ _) (dist3_le_fourDiam x k a) 2
            have hdot_sq : (d - s) ^ 2 ≤ dot3 u (sub3 (x k) (x a)) ^ 2 := by
              rw [dot3_sub_right]
              exact pow_le_pow_left₀ hds_nn htak 2
            have hss : 0 ≤ s ^ 2 := sq_nonneg s
            linarith [show (d - s) ^ 2 = d ^ 2 - 2 * d * s + s ^ 2 by ring]
        have hperp_diff : ∀ k l : Fin 4, norm3 (perp3 u (sub3 (x k) (x l))) ≤ 2 * Real.sqrt (2 * d * s) := by
          intro k l
          have hsub : sub3 (x k) (x l) = sub3 (sub3 (x k) (x a)) (sub3 (x l) (x a)) := by
            unfold sub3; ext <;> dsimp <;> ring
          rw [hsub, perp3_sub]
          calc norm3 (sub3 (perp3 u (sub3 (x k) (x a))) (perp3 u (sub3 (x l) (x a))))
              ≤ norm3 (perp3 u (sub3 (x k) (x a))) + norm3 (perp3 u (sub3 (x l) (x a))) := norm3_sub_le _ _
            _ ≤ Real.sqrt (2 * d * s) + Real.sqrt (2 * d * s) := add_le_add (hperp_bound k) (hperp_bound l)
            _ = 2 * Real.sqrt (2 * d * s) := by ring
        have hterm0 : dot3 (q 0) (sub3 (x 0) (x 2)) ≤
            |dot3 (q 0) u| * d + 2 * m * Real.sqrt (2 * d * s) := by
          rw [dot3_decomp_unit u (q 0) (sub3 (x 0) (x 2)) hu, dot3_comm u (q 0)]
          have h1 : dot3 (q 0) u * dot3 u (sub3 (x 0) (x 2)) ≤ |dot3 (q 0) u| * d := by
            have habs_v : |dot3 u (sub3 (x 0) (x 2))| ≤ d := by
              calc |dot3 u (sub3 (x 0) (x 2))|
                  ≤ norm3 u * dist3 (x 0) (x 2) := abs_dot3_le _ _
                _ = dist3 (x 0) (x 2) := by rw [hu_norm, one_mul]
                _ ≤ d := dist3_le_fourDiam x 0 2
            calc dot3 (q 0) u * dot3 u (sub3 (x 0) (x 2))
                ≤ |dot3 (q 0) u * dot3 u (sub3 (x 0) (x 2))| := le_abs_self _
              _ = |dot3 (q 0) u| * |dot3 u (sub3 (x 0) (x 2))| := abs_mul _ _
              _ ≤ |dot3 (q 0) u| * d := mul_le_mul_of_nonneg_left habs_v (abs_nonneg _)
          have h2 : dot3 (perp3 u (q 0)) (perp3 u (sub3 (x 0) (x 2))) ≤
              2 * m * Real.sqrt (2 * d * s) := by
            calc dot3 (perp3 u (q 0)) (perp3 u (sub3 (x 0) (x 2)))
                ≤ |dot3 (perp3 u (q 0)) (perp3 u (sub3 (x 0) (x 2)))| := le_abs_self _
              _ ≤ norm3 (perp3 u (q 0)) * norm3 (perp3 u (sub3 (x 0) (x 2))) := abs_dot3_le _ _
              _ ≤ m * (2 * Real.sqrt (2 * d * s)) :=
                  mul_le_mul (le_trans (norm3_perp3_le u (q 0) hu) (le_of_eq hq0_norm))
                    (hperp_diff 0 2) (norm3_nonneg _) (le_of_lt hm)
              _ = 2 * m * Real.sqrt (2 * d * s) := by ring
          linarith
        have hterm1 : dot3 (q 1) (sub3 (x 1) (x 3)) ≤
            |dot3 (q 1) u| * d + 2 * m * Real.sqrt (2 * d * s) := by
          rw [dot3_decomp_unit u (q 1) (sub3 (x 1) (x 3)) hu, dot3_comm u (q 1)]
          have h1 : dot3 (q 1) u * dot3 u (sub3 (x 1) (x 3)) ≤ |dot3 (q 1) u| * d := by
            have habs_v : |dot3 u (sub3 (x 1) (x 3))| ≤ d := by
              calc |dot3 u (sub3 (x 1) (x 3))|
                  ≤ norm3 u * dist3 (x 1) (x 3) := abs_dot3_le _ _
                _ = dist3 (x 1) (x 3) := by rw [hu_norm, one_mul]
                _ ≤ d := dist3_le_fourDiam x 1 3
            calc dot3 (q 1) u * dot3 u (sub3 (x 1) (x 3))
                ≤ |dot3 (q 1) u * dot3 u (sub3 (x 1) (x 3))| := le_abs_self _
              _ = |dot3 (q 1) u| * |dot3 u (sub3 (x 1) (x 3))| := abs_mul _ _
              _ ≤ |dot3 (q 1) u| * d := mul_le_mul_of_nonneg_left habs_v (abs_nonneg _)
          have h2 : dot3 (perp3 u (q 1)) (perp3 u (sub3 (x 1) (x 3))) ≤
              2 * m * Real.sqrt (2 * d * s) := by
            calc dot3 (perp3 u (q 1)) (perp3 u (sub3 (x 1) (x 3)))
                ≤ |dot3 (perp3 u (q 1)) (perp3 u (sub3 (x 1) (x 3)))| := le_abs_self _
              _ ≤ norm3 (perp3 u (q 1)) * norm3 (perp3 u (sub3 (x 1) (x 3))) := abs_dot3_le _ _
              _ ≤ m * (2 * Real.sqrt (2 * d * s)) :=
                  mul_le_mul (le_trans (norm3_perp3_le u (q 1) hu) (le_of_eq hq1_norm))
                    (hperp_diff 1 3) (norm3_nonneg _) (le_of_lt hm)
              _ = 2 * m * Real.sqrt (2 * d * s) := by ring
          linarith
        have hqsum := subthreshold_pair_norm_sum_le m z e hz0 he u hu
        have hsqrt_le : 4 * m * Real.sqrt (2 * d * s) ≤ (α / 2) * d := by
          have hsq : (4 * m * Real.sqrt (2 * d * s)) ^ 2 ≤ ((α / 2) * d) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have h1 : 2 * d * s ≤ 2 * d * (c₀ * d) :=
              mul_le_mul_of_nonneg_left (le_of_lt hs_big) (by positivity)
            have h2 : (4 * m) ^ 2 * (2 * d * (c₀ * d)) = ((α / 2) * d) ^ 2 := by
              unfold c₀; field_simp [ne_of_gt hm]; ring
            calc (4 * m) ^ 2 * (2 * d * s)
                ≤ (4 * m) ^ 2 * (2 * d * (c₀ * d)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
              _ = ((α / 2) * d) ^ 2 := h2
          have hnn1 : 0 ≤ 4 * m * Real.sqrt (2 * d * s) := by positivity
          have hnn2 : 0 ≤ (α / 2) * d := by positivity
          exact le_of_sq_le_sq hsq hnn2
        have hη_le : η ≤ α / 2 := min_le_left _ _
        have hmargin : η * d ≤ (α / 2) * d := mul_le_mul_of_nonneg_right hη_le hd_nonneg
        have hpar : (|dot3 (q 0) u| + |dot3 (q 1) u|) * d ≤ (2 * m - α) * d := by
          apply mul_le_mul_of_nonneg_right _ hd_nonneg
          linarith [hqsum]
        have hMs : 0 ≤ (M - 2 * m) * s := mul_nonneg (by linarith) hs_nonneg
        linarith
  refine ⟨⟨η, hη_pos, hmain⟩, ⟨η / 6, η / 2, by linarith, by linarith, ?_⟩⟩
  intro q' hq'_sum hq'_close x
  obtain ⟨u, hu, hux⟩ := hmain x
  refine ⟨u, hu, ?_⟩
  -- Using `∑ (q'_i - q_i) = 0`, shift all `x_i` by `x 3`
  have hq_sum : add3 (add3 (q 0) (q 1)) (add3 (q 2) (q 3)) = (0, 0, 0) := by
    unfold q subthresholdMomenta add3; ext <;> dsimp <;> ring
  have hshift : (∑ i : Fin 4, dot3 (q' i) (x i)) - (∑ i : Fin 4, dot3 (q i) (x i)) =
      ∑ i : Fin 4, dot3 (sub3 (q' i) (q i)) (sub3 (x i) (x 3)) := by
    have hzero : (∑ i : Fin 4, dot3 (sub3 (q' i) (q i)) (x 3)) = 0 := by
      rw [Fin.sum_univ_four]
      have h1 := congrArg Prod.fst hq'_sum
      have h2 := congrArg (fun p : Vec3 => p.2.1) hq'_sum
      have h3 := congrArg (fun p : Vec3 => p.2.2) hq'_sum
      have k1 := congrArg Prod.fst hq_sum
      have k2 := congrArg (fun p : Vec3 => p.2.1) hq_sum
      have k3 := congrArg (fun p : Vec3 => p.2.2) hq_sum
      unfold add3 at h1 h2 h3 k1 k2 k3
      unfold dot3 sub3
      dsimp at h1 h2 h3 k1 k2 k3
      linear_combination (x 3).1 * (h1 - k1) + (x 3).2.1 * (h2 - k2) + (x 3).2.2 * (h3 - k3)
    rw [← Finset.sum_sub_distrib]
    have hrew : (∑ i : Fin 4, (dot3 (q' i) (x i) - dot3 (q i) (x i))) =
        (∑ i : Fin 4, dot3 (sub3 (q' i) (q i)) (sub3 (x i) (x 3))) +
        (∑ i : Fin 4, dot3 (sub3 (q' i) (q i)) (x 3)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dot3_sub_right, dot3_sub_left, dot3_sub_left]; ring
    rw [hrew, hzero, add_zero]
  have hpert : (∑ i : Fin 4, dot3 (sub3 (q' i) (q i)) (sub3 (x i) (x 3))) ≤
      (η / 2) * fourDiam x := by
    rw [Fin.sum_univ_four]
    have h3 : dot3 (sub3 (q' 3) (q 3)) (sub3 (x 3) (x 3)) = 0 := by unfold dot3 sub3; ring
    have hterm : ∀ i : Fin 4, dot3 (sub3 (q' i) (q i)) (sub3 (x i) (x 3)) ≤ (η / 6) * fourDiam x := by
      intro i
      calc dot3 (sub3 (q' i) (q i)) (sub3 (x i) (x 3))
          ≤ |dot3 (sub3 (q' i) (q i)) (sub3 (x i) (x 3))| := le_abs_self _
        _ ≤ dist3 (q' i) (q i) * dist3 (x i) (x 3) := abs_dot3_le _ _
        _ ≤ (η / 6) * fourDiam x :=
            mul_le_mul (le_of_lt (hq'_close i)) (dist3_le_fourDiam x i 3) (dist3_nonneg _ _) (by linarith)
    linarith [hterm 0, hterm 1, hterm 2]
  linarith

/-! #### Part 3: Unit Jacobian (`|det| = 1`) of `pairCoords` Eq. (3.2)

The Jacobian matrices `pairCoordsTimeDiffMatrix`, `pairCoordsSpaceDiffMatrix`, and
`pairCoordsDiffMatrix9` are defined in `Defs/Core.lean`. -/

/-- **Section 3 (`pairCoords` Unit Jacobian, Eq. (3.2)):**
The time-difference block has `det = -1`, each spatial-difference block has `det = 1`,
and the full `9 × 9` difference-coordinate linear map of Eq. (3.2) has `|det| = 1`
(hence preserves `9`-dimensional Lebesgue measure on difference space). -/
theorem sec3_paircoords_jacobian :
    pairCoordsTimeDiffMatrix.det = -1 ∧
    pairCoordsSpaceDiffMatrix.det = 1 ∧
    |pairCoordsDiffMatrix9.det| = 1 := by
  have ht : pairCoordsTimeDiffMatrix.det = -1 := by
    simp [pairCoordsTimeDiffMatrix, Matrix.det_fin_three]; norm_num
  have hs : pairCoordsSpaceDiffMatrix.det = 1 := by
    simp [pairCoordsSpaceDiffMatrix, Matrix.det_fin_three]; norm_num
  -- Decompose `pairCoordsDiffMatrix9` via `Matrix.det_fromBlocks_zero₁₂` on `Fin 3 ⊕ Fin 6`
  have hdet9 : pairCoordsDiffMatrix9.det = -1 := by
    let e1 : Fin 3 ⊕ Fin 6 ≃ Fin 9 :=
      { toFun := Sum.elim (fun a => ⟨a.1, by omega⟩) (fun b => ⟨b.1 + 3, by omega⟩)
        invFun := fun i => if h : i.1 < 3 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 3, by omega⟩
        left_inv := fun x => by
          rcases x with a | b
          · simp [a.2]
          · have hb : ¬ (b.1 + 3 < 3) := by omega
            simp [hb]
        right_inv := fun i => by
          by_cases h : i.1 < 3
          · simp [h]
          · simp only [h, ↓reduceDIte, Sum.elim_inr]
            ext; dsimp; omega }
    let e2 : Fin 3 ⊕ Fin 3 ≃ Fin 6 :=
      { toFun := Sum.elim (fun a => ⟨a.1, by omega⟩) (fun b => ⟨b.1 + 3, by omega⟩)
        invFun := fun i => if h : i.1 < 3 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 3, by omega⟩
        left_inv := fun x => by
          rcases x with a | b
          · simp [a.2]
          · have hb : ¬ (b.1 + 3 < 3) := by omega
            simp [hb]
        right_inv := fun i => by
          by_cases h : i.1 < 3
          · simp [h]
          · simp only [h, ↓reduceDIte, Sum.elim_inr]
            ext; dsimp; omega }
    let M6 : Matrix (Fin 6) (Fin 6) ℝ :=
      Matrix.reindex e2 e2 (Matrix.fromBlocks pairCoordsSpaceDiffMatrix 0 0 pairCoordsSpaceDiffMatrix)
    have hM6 : M6.det = 1 := by
      rw [Matrix.det_reindex_self e2, Matrix.det_fromBlocks_zero₁₂, hs, mul_one]
    have hM9_eq : pairCoordsDiffMatrix9 =
        Matrix.reindex e1 e1 (Matrix.fromBlocks pairCoordsTimeDiffMatrix 0 0 M6) := by
      ext i j
      simp only [pairCoordsDiffMatrix9, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        e1, M6, e2]
      by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
      · simp [hi, hj]
      · simp [hi, hj]
      · by_cases hi2 : i.1 < 6
        · have hnot : ¬ (3 ≤ j.1 ∧ j.1 < 6) := by omega
          simp [hi, hj, hi2, hnot]
        · have hnot : ¬ 6 ≤ j.1 := by omega
          simp [hi, hj, hi2, hnot]
      · by_cases hi2 : i.1 < 6 <;> by_cases hj2 : j.1 < 6
        · have hi3 : i.1 - 3 < 3 := by omega
          have hj3 : j.1 - 3 < 3 := by omega
          have hjge : 3 ≤ j.1 := by omega
          simp [hi, hj, hi2, hj2, hi3, hj3, hjge]
        · have hi3 : i.1 - 3 < 3 := by omega
          have hj3 : ¬ j.1 - 3 < 3 := by omega
          simp [hi, hj, hi2, hj2, hi3, hj3]
        · have hi3 : ¬ i.1 - 3 < 3 := by omega
          have hj3 : j.1 - 3 < 3 := by omega
          have hjge : ¬ 6 ≤ j.1 := by omega
          simp [hi, hj, hi2, hi3, hj3, hjge]
        · have hi3 : ¬ i.1 - 3 < 3 := by omega
          have hj3 : ¬ j.1 - 3 < 3 := by omega
          have hjge : 6 ≤ j.1 := by omega
          have heqi : i.1 - 3 - 3 = i.1 - 6 := by omega
          have heqj : j.1 - 3 - 3 = j.1 - 6 := by omega
          simp [hi, hj, hi2, hi3, hj3, hjge, heqi, heqj]
    rw [hM9_eq, Matrix.det_reindex_self e1, Matrix.det_fromBlocks_zero₁₂, ht, hM6, mul_one]
  exact ⟨ht, hs, by rw [hdet9]; norm_num⟩

/-- Exact algebraic match between `pairCoordsDiffMatrix9` and the three differences
`(x₀ - x₃, x₁ - x₃, x₂ - x₃)` of `pairCoords T s s' X y y'`. -/
theorem sec3_paircoords_diff_linear
    (T s s' : ℝ) (X y y' : Vec2) :
    let x := pairCoords T s s' X y y'
    let v : Fin 9 → ℝ := ![T, s, s', X.1, y.1, y'.1, X.2, y.2, y'.2]
    let w := pairCoordsDiffMatrix9.mulVec v
    w 0 = (x 0).1 - (x 3).1 ∧ w 1 = (x 1).1 - (x 3).1 ∧ w 2 = (x 2).1 - (x 3).1 ∧
    w 3 = (x 0).2.1 - (x 3).2.1 ∧ w 4 = (x 1).2.1 - (x 3).2.1 ∧ w 5 = (x 2).2.1 - (x 3).2.1 ∧
    w 6 = (x 0).2.2 - (x 3).2.2 ∧ w 7 = (x 1).2.2 - (x 3).2.2 ∧ w 8 = (x 2).2.2 - (x 3).2.2 := by
  dsimp only [pairCoords, Matrix.mulVec, dotProduct, pairCoordsDiffMatrix9,
    pairCoordsTimeDiffMatrix, pairCoordsSpaceDiffMatrix]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [Fin.sum_univ_succ, Matrix.of_apply]; try ring)

end

end IsingNontrivialScattering.Proofs
