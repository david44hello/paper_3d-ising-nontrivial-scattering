-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec3SourceDecay
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open MeasureTheory Filter Topology Set

/-! ### Section 5: Proposition 5.1 Reflection-Norm Bounds (`W(s, y)`) and `C_T` Spatial Integral

Formalizes the `lem_productgap`-driven analytic estimates in the proof of Proposition 5.1
(Section 5, Proposition 5.1), proving four estimates used for Proposition 5.1 from `SourceDecaySystem` and `SourceSlabLimit`
(`lem_productgap`), `sec3_pair_coords_geometry` and the hypotheses listed below:
1. Reflected 4-point configuration `reflectedPairCoords a s y` (`sec5_reflectedPairCoords_geometry`):
   for `|s| / 2 ≤ a`, proves `fourDiam x ≤ 4 a + |y|`, exact time-axis gaps
   `projGaps (1, 0, 0) x = (|s|, 2 a - |s|, |s|)`, spatial lower bound `|y| ≤ fourDiam x`,
   and both across-plane distance sums `≥ 4 a`;
2. Reflection-vector bounds (`sec5_derive_WNorm_bounds`): derives both
   the time bound and the space bound for `WNorm` from
   `SourceDecaySystem` and `SourceSlabLimit` (`lem_productgap`), 2-point covariance decay `C₂ exp(-M dist3)`, and the
   spectral-cutoff + reflected-norm inequality for `W(s, y) = e^{a H} Π V_a(s, y)`;
3. 2D spatial `X`-integral of `|U_j(pairCoords T s s' X y y')|` (`sec5_CT_X_integral_bound`):
   proves integrability in `X ∈ ℝ²` and the uniform bound
   `K_area * ∫ X, S.UjDerivAbs 0 (pairCoords T s s' X y y') ≤ C_ρ exp(-(2 m - ρ) max(|T| + S/2, Y/2))`
   for every `0 < ρ < m`;
4. Remainder diameter and negative-time bounds (`sec5_derive_DT_diam_and_neg_bounds`): derives
   both the diameter bound for `D_T` (for `T ≥ 0`, given the triangle split `D_T = C_T - lowtime`)
   and the negative-time bound (for `T < 0`, with `ρ_neg = m / 4`).

In this file the spectral-cutoff reflected-norm inequality for `W(s, y) = e^{a H} Π V_a(s, y)`
(`WNorm s y ^ 2 ≤ e^{2 B a} (S.UjDerivAbs 0 x + |cov(x₀,x₃) cov(x₁,x₂)| + |cov(x₀,x₂) cov(x₁,x₃)|)`),
2-point covariance decay `|cov u v| ≤ C₂ e^{-M dist3(u,v)}`, fixed-slice measurability of
`X ↦ S.UjDerivAbs 0 (pairCoords T s s' X y y')`, the positive-time triangle split
`DT_TV ≤ K_area ∫ |U_j| d²X + C_sub WNorm(s,y) WNorm(s',y') e^{-2mT}`, the negative-time
domination `‖D_T‖ ≤ K_area ∫ |U_j| d²X`, and the separate positive-time high-energy bound
are hypotheses of the lemmas. `prop_fixedisk` does not assume them. Its inputs are
the structures in its statement. -/

/-! #### Part 1: Reflected Four-Point Geometry and `WNorm` Bounds -/

private lemma dist3_le_abs_time_add_norm2 (u v : Vec3) :
    dist3 u v ≤ |u.1 - v.1| + norm2 (sub2 (u.2.1, u.2.2) (v.2.1, v.2.2)) := by
  unfold dist3 norm3 normSq3 dot3 sub3 norm2 normSq2 dot2 sub2
  have hsp_nn : 0 ≤ (u.2.1 - v.2.1) * (u.2.1 - v.2.1) + (u.2.2 - v.2.2) * (u.2.2 - v.2.2) := by
    nlinarith
  have hsqrt_nn : 0 ≤ Real.sqrt ((u.2.1 - v.2.1) * (u.2.1 - v.2.1) + (u.2.2 - v.2.2) * (u.2.2 - v.2.2)) :=
    Real.sqrt_nonneg _
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq := Real.sq_sqrt hsp_nn
  nlinarith [sq_abs (u.1 - v.1), abs_nonneg (u.1 - v.1), hsqrt_nn]

private lemma abs_time_le_dist3 (u v : Vec3) : |u.1 - v.1| ≤ dist3 u v := by
  unfold dist3 norm3 normSq3 dot3 sub3
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma norm2_neg2 (y : Vec2) : norm2 (neg2 y) = norm2 y := by
  unfold norm2 normSq2 dot2 neg2
  congr 1; ring

private lemma norm2_zero : norm2 (0, 0) = 0 := by
  simp [norm2, normSq2, dot2]

theorem sec5_reflectedPairCoords_geometry (a s : ℝ) (y : Vec2) (ha : |s| / 2 ≤ a) :
    let x := reflectedPairCoords a s y
    fourDiam x ≤ 4 * a + norm2 y ∧
    projGaps (1, 0, 0) x = (|s|, 2 * a - |s|, |s|) ∧
    norm2 y ≤ fourDiam x ∧
    4 * a ≤ dist3 (x 0) (x 3) + dist3 (x 1) (x 2) ∧
    4 * a ≤ dist3 (x 0) (x 2) + dist3 (x 1) (x 3) := by
  intro x
  have hs_nn : 0 ≤ |s| := abs_nonneg s
  have ha_nn : 0 ≤ a := by linarith
  have hy_nn : 0 ≤ norm2 y := Real.sqrt_nonneg _
  have hsub01 : sub2 ((x 0).2.1, (x 0).2.2) ((x 1).2.1, (x 1).2.2) = y := by
    ext <;> simp [x, reflectedPairCoords, pairCoords, sub2]
  have hsub02 : sub2 ((x 0).2.1, (x 0).2.2) ((x 2).2.1, (x 2).2.2) = (0, 0) := by
    ext <;> simp [x, reflectedPairCoords, pairCoords, sub2]
  have hsub03 : sub2 ((x 0).2.1, (x 0).2.2) ((x 3).2.1, (x 3).2.2) = y := by
    ext <;> simp [x, reflectedPairCoords, pairCoords, sub2]
  have hsub12 : sub2 ((x 1).2.1, (x 1).2.2) ((x 2).2.1, (x 2).2.2) = neg2 y := by
    ext <;> simp [x, reflectedPairCoords, pairCoords, sub2, neg2] <;> ring
  have hsub13 : sub2 ((x 1).2.1, (x 1).2.2) ((x 3).2.1, (x 3).2.2) = (0, 0) := by
    ext <;> simp [x, reflectedPairCoords, pairCoords, sub2]
  have hsub23 : sub2 ((x 2).2.1, (x 2).2.2) ((x 3).2.1, (x 3).2.2) = y := by
    ext <;> simp [x, reflectedPairCoords, pairCoords, sub2]
  have hd01 : dist3 (x 0) (x 1) ≤ 4 * a + norm2 y := by
    have h := dist3_le_abs_time_add_norm2 (x 0) (x 1)
    rw [hsub01] at h
    have ht : |(x 0).1 - (x 1).1| = |s| := by
      simp only [x, reflectedPairCoords, pairCoords]
      rw [show -(2 * a) / 2 - s / 2 - (-(2 * a) / 2 + s / 2) = -s by ring, abs_neg]
    linarith
  have hd02 : dist3 (x 0) (x 2) ≤ 4 * a + norm2 y := by
    have h := dist3_le_abs_time_add_norm2 (x 0) (x 2)
    rw [hsub02, norm2_zero] at h
    have ht : |(x 0).1 - (x 2).1| = 2 * a + s := by
      simp only [x, reflectedPairCoords, pairCoords]
      rw [show -(2 * a) / 2 - s / 2 - (2 * a / 2 + s / 2) = -(2 * a + s) by ring, abs_neg,
        abs_of_nonneg (by linarith [neg_le_abs s])]
    linarith [le_abs_self s]
  have hd03 : dist3 (x 0) (x 3) ≤ 4 * a + norm2 y := by
    have h := dist3_le_abs_time_add_norm2 (x 0) (x 3)
    rw [hsub03] at h
    have ht : |(x 0).1 - (x 3).1| = 2 * a := by
      simp only [x, reflectedPairCoords, pairCoords]
      rw [show -(2 * a) / 2 - s / 2 - (2 * a / 2 - s / 2) = -(2 * a) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
    linarith
  have hd12 : dist3 (x 1) (x 2) ≤ 4 * a + norm2 y := by
    have h := dist3_le_abs_time_add_norm2 (x 1) (x 2)
    rw [hsub12, norm2_neg2] at h
    have ht : |(x 1).1 - (x 2).1| = 2 * a := by
      simp only [x, reflectedPairCoords, pairCoords]
      rw [show -(2 * a) / 2 + s / 2 - (2 * a / 2 + s / 2) = -(2 * a) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
    linarith
  have hd13 : dist3 (x 1) (x 3) ≤ 4 * a + norm2 y := by
    have h := dist3_le_abs_time_add_norm2 (x 1) (x 3)
    rw [hsub13, norm2_zero] at h
    have ht : |(x 1).1 - (x 3).1| = 2 * a - s := by
      simp only [x, reflectedPairCoords, pairCoords]
      rw [show -(2 * a) / 2 + s / 2 - (2 * a / 2 - s / 2) = -(2 * a - s) by ring, abs_neg,
        abs_of_nonneg (by linarith [le_abs_self s])]
    linarith [neg_le_abs s]
  have hd23 : dist3 (x 2) (x 3) ≤ 4 * a + norm2 y := by
    have h := dist3_le_abs_time_add_norm2 (x 2) (x 3)
    rw [hsub23] at h
    have ht : |(x 2).1 - (x 3).1| = |s| := by
      simp only [x, reflectedPairCoords, pairCoords]
      rw [show 2 * a / 2 + s / 2 - (2 * a / 2 - s / 2) = s by ring]
    linarith
  have hdiam_le : fourDiam x ≤ 4 * a + norm2 y := by
    unfold fourDiam
    exact max_le (max_le hd01 hd02) (max_le (max_le hd03 hd12) (max_le hd13 hd23))
  have hproj : projGaps (1, 0, 0) x = (|s|, 2 * a - |s|, |s|) := by
    unfold projGaps sort4
    have hdot0 : dot3 (1, 0, 0) (x 0) = -a - s / 2 := by
      simp [x, reflectedPairCoords, pairCoords, dot3]; ring
    have hdot1 : dot3 (1, 0, 0) (x 1) = -a + s / 2 := by
      simp [x, reflectedPairCoords, pairCoords, dot3]; ring
    have hdot2 : dot3 (1, 0, 0) (x 2) = a + s / 2 := by
      simp [x, reflectedPairCoords, pairCoords, dot3]
    have hdot3 : dot3 (1, 0, 0) (x 3) = a - s / 2 := by
      simp [x, reflectedPairCoords, pairCoords, dot3]
    rw [hdot0, hdot1, hdot2, hdot3]
    by_cases hs : 0 ≤ s
    · have habs : |s| = s := abs_of_nonneg hs
      have h1 : min (-a - s / 2) (-a + s / 2) = -a - s / 2 := min_eq_left (by linarith)
      have h2 : max (-a - s / 2) (-a + s / 2) = -a + s / 2 := max_eq_right (by linarith)
      have h3 : min (a + s / 2) (a - s / 2) = a - s / 2 := min_eq_right (by linarith)
      have h4 : max (a + s / 2) (a - s / 2) = a + s / 2 := max_eq_left (by linarith)
      dsimp only
      rw [h1, h2, h3, h4,
        min_eq_left (by linarith : -a - s / 2 ≤ a - s / 2),
        max_eq_right (by linarith : -a - s / 2 ≤ a - s / 2),
        min_eq_left (by linarith : -a + s / 2 ≤ a + s / 2),
        max_eq_right (by linarith : -a + s / 2 ≤ a + s / 2),
        min_eq_right (by linarith : -a + s / 2 ≤ a - s / 2),
        max_eq_left (by linarith : -a + s / 2 ≤ a - s / 2), habs]
      ext <;> ring
    · push Not at hs
      have habs : |s| = -s := abs_of_neg hs
      have h1 : min (-a - s / 2) (-a + s / 2) = -a + s / 2 := min_eq_right (by linarith)
      have h2 : max (-a - s / 2) (-a + s / 2) = -a - s / 2 := max_eq_left (by linarith)
      have h3 : min (a + s / 2) (a - s / 2) = a + s / 2 := min_eq_left (by linarith)
      have h4 : max (a + s / 2) (a - s / 2) = a - s / 2 := max_eq_right (by linarith)
      dsimp only
      rw [h1, h2, h3, h4,
        min_eq_left (by linarith : -a + s / 2 ≤ a + s / 2),
        max_eq_right (by linarith : -a + s / 2 ≤ a + s / 2),
        min_eq_left (by linarith : -a - s / 2 ≤ a - s / 2),
        max_eq_right (by linarith : -a - s / 2 ≤ a - s / 2),
        min_eq_right (by linarith : -a - s / 2 ≤ a + s / 2),
        max_eq_left (by linarith : -a - s / 2 ≤ a + s / 2), habs]
      ext <;> ring
  have hy_le_diam : norm2 y ≤ fourDiam x := by
    have hy_le_01 : norm2 y ≤ dist3 (x 0) (x 1) := by
      unfold norm2 normSq2 dot2 dist3 norm3 normSq3 dot3 sub3
      apply Real.sqrt_le_sqrt
      simp only [x, reflectedPairCoords, pairCoords]
      nlinarith
    exact le_trans hy_le_01 (le_max_of_le_left (le_max_left _ _))
  have hcrossA : 4 * a ≤ dist3 (x 0) (x 3) + dist3 (x 1) (x 2) := by
    have h03 : 2 * a ≤ dist3 (x 0) (x 3) := by
      have h := abs_time_le_dist3 (x 0) (x 3)
      simp only [x, reflectedPairCoords, pairCoords] at h
      rw [show -(2 * a) / 2 - s / 2 - (2 * a / 2 - s / 2) = -(2 * a) by ring, abs_neg,
        abs_of_nonneg (by linarith)] at h
      exact h
    have h12 : 2 * a ≤ dist3 (x 1) (x 2) := by
      have h := abs_time_le_dist3 (x 1) (x 2)
      simp only [x, reflectedPairCoords, pairCoords] at h
      rw [show -(2 * a) / 2 + s / 2 - (2 * a / 2 + s / 2) = -(2 * a) by ring, abs_neg,
        abs_of_nonneg (by linarith)] at h
      exact h
    linarith
  have hcrossB : 4 * a ≤ dist3 (x 0) (x 2) + dist3 (x 1) (x 3) := by
    have h02 : 2 * a + s ≤ dist3 (x 0) (x 2) := by
      have h := abs_time_le_dist3 (x 0) (x 2)
      simp only [x, reflectedPairCoords, pairCoords] at h
      rw [show -(2 * a) / 2 - s / 2 - (2 * a / 2 + s / 2) = -(2 * a + s) by ring, abs_neg,
        abs_of_nonneg (by linarith [neg_le_abs s])] at h
      exact h
    have h13 : 2 * a - s ≤ dist3 (x 1) (x 3) := by
      have h := abs_time_le_dist3 (x 1) (x 3)
      simp only [x, reflectedPairCoords, pairCoords] at h
      rw [show -(2 * a) / 2 + s / 2 - (2 * a / 2 - s / 2) = -(2 * a - s) by ring, abs_neg,
        abs_of_nonneg (by linarith [le_abs_self s])] at h
      exact h
    linarith
  exact ⟨hdiam_le, hproj, hy_le_diam, hcrossA, hcrossB⟩

/-- Derives BOTH `FixedDiskSystem.hWNorm_time_bound` and `FixedDiskSystem.hWNorm_space_bound`
from `SourceDecaySystem` and `SourceSlabLimit` (`lem_productgap`), 2-point covariance decay, and the
spectral-cutoff reflected-norm inequality (Section 5, Proposition 5.1). -/
theorem sec5_derive_WNorm_bounds (S : SourceDecaySystem) (SL : SourceSlabLimit S) (B : ℝ)
    (WNorm : ℝ → Vec2 → ℝ) (cov : Vec3 → Vec3 → ℝ) (C₂ : ℝ) (hC₂ : 0 ≤ C₂)
    (hcov : ∀ u v : Vec3, |cov u v| ≤ C₂ * Real.exp (-S.M * dist3 u v))
    (hW_refl : ∀ (s : ℝ) (y : Vec2) (a : ℝ), |s| / 2 + 2 ≤ a →
      let x := reflectedPairCoords a s y
      WNorm s y ^ 2 ≤ Real.exp (2 * B * a) *
        (S.UjDerivAbs 0 x + |cov (x 0) (x 3) * cov (x 1) (x 2)| +
          |cov (x 0) (x 2) * cov (x 1) (x 3)|)) :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ s : ℝ, ∀ y : Vec2, ∀ a : ℝ, |s| / 2 + 2 ≤ a →
      WNorm s y ^ 2 ≤ C₁ * (1 + a + norm2 y) ^ 2 *
        Real.exp (2 * B * a - 2 * S.M * |s| - 2 * S.m * (2 * a - |s|))) ∧
    (∃ C₂' : ℝ, 0 < C₂' ∧ ∀ s : ℝ, ∀ y : Vec2, ∀ a : ℝ, |s| / 2 + 2 ≤ a →
      2 * S.m * norm2 y ≤ 4 * S.M * a →
      WNorm s y ^ 2 ≤ C₂' * (1 + a + norm2 y) ^ 2 *
        Real.exp (2 * B * a - 2 * S.m * norm2 y)) := by
  obtain ⟨C, hC_pos, haxis, hdiam⟩ := lem_productgap S SL 0
  have hM_pos : 0 < S.M := by linarith [S.hm_pos, S.hM_lower]
  have hK_pos : 0 < 16 * C + 2 * C₂ ^ 2 := by positivity
  have hcov_sum : ∀ (s : ℝ) (y : Vec2) (a : ℝ), |s| / 2 + 2 ≤ a →
      let x := reflectedPairCoords a s y
      |cov (x 0) (x 3) * cov (x 1) (x 2)| + |cov (x 0) (x 2) * cov (x 1) (x 3)| ≤
        2 * C₂ ^ 2 * Real.exp (-4 * S.M * a) := by
    intro s y a ha x
    have hgeom := sec5_reflectedPairCoords_geometry a s y (by linarith)
    have hA : |cov (x 0) (x 3) * cov (x 1) (x 2)| ≤ C₂ ^ 2 * Real.exp (-4 * S.M * a) := by
      rw [abs_mul]
      calc
        |cov (x 0) (x 3)| * |cov (x 1) (x 2)|
            ≤ (C₂ * Real.exp (-S.M * dist3 (x 0) (x 3))) *
              (C₂ * Real.exp (-S.M * dist3 (x 1) (x 2))) :=
          mul_le_mul (hcov _ _) (hcov _ _) (abs_nonneg _) (by positivity)
        _ = C₂ ^ 2 * Real.exp (-S.M * (dist3 (x 0) (x 3) + dist3 (x 1) (x 2))) := by
          calc
            _ = C₂ ^ 2 * (Real.exp (-S.M * dist3 (x 0) (x 3)) *
                  Real.exp (-S.M * dist3 (x 1) (x 2))) := by ring
            _ = C₂ ^ 2 * Real.exp (-S.M * dist3 (x 0) (x 3) + -S.M * dist3 (x 1) (x 2)) := by
              rw [← Real.exp_add]
            _ = _ := by congr 2; ring
        _ ≤ C₂ ^ 2 * Real.exp (-4 * S.M * a) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hgeom.2.2.2.1])) (sq_nonneg C₂)
    have hB : |cov (x 0) (x 2) * cov (x 1) (x 3)| ≤ C₂ ^ 2 * Real.exp (-4 * S.M * a) := by
      rw [abs_mul]
      calc
        |cov (x 0) (x 2)| * |cov (x 1) (x 3)|
            ≤ (C₂ * Real.exp (-S.M * dist3 (x 0) (x 2))) *
              (C₂ * Real.exp (-S.M * dist3 (x 1) (x 3))) :=
          mul_le_mul (hcov _ _) (hcov _ _) (abs_nonneg _) (by positivity)
        _ = C₂ ^ 2 * Real.exp (-S.M * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3))) := by
          calc
            _ = C₂ ^ 2 * (Real.exp (-S.M * dist3 (x 0) (x 2)) *
                  Real.exp (-S.M * dist3 (x 1) (x 3))) := by ring
            _ = C₂ ^ 2 * Real.exp (-S.M * dist3 (x 0) (x 2) + -S.M * dist3 (x 1) (x 3)) := by
              rw [← Real.exp_add]
            _ = _ := by congr 2; ring
        _ ≤ C₂ ^ 2 * Real.exp (-4 * S.M * a) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hgeom.2.2.2.2])) (sq_nonneg C₂)
    linarith
  have hpoly_sq : ∀ (s : ℝ) (y : Vec2) (a : ℝ), |s| / 2 + 2 ≤ a →
      (1 + fourDiam (reflectedPairCoords a s y)) ^ 2 ≤ 16 * (1 + a + norm2 y) ^ 2 := by
    intro s y a ha
    have hgeom := sec5_reflectedPairCoords_geometry a s y (by linarith)
    have ha_nn : 0 ≤ a := by linarith [abs_nonneg s]
    have hy_nn : 0 ≤ norm2 y := Real.sqrt_nonneg _
    have hdiam_nn : 0 ≤ fourDiam (reflectedPairCoords a s y) := le_trans hy_nn hgeom.2.2.1
    have hlin : 1 + fourDiam (reflectedPairCoords a s y) ≤ 4 * (1 + a + norm2 y) := by
      linarith [hgeom.1]
    calc
      (1 + fourDiam (reflectedPairCoords a s y)) ^ 2
          ≤ (4 * (1 + a + norm2 y)) ^ 2 := pow_le_pow_left₀ (by linarith) hlin 2
      _ = 16 * (1 + a + norm2 y) ^ 2 := by ring
  refine ⟨⟨16 * C + 2 * C₂ ^ 2, hK_pos, ?_⟩, ⟨16 * C + 2 * C₂ ^ 2, hK_pos, ?_⟩⟩
  · intro s y a ha
    let x := reflectedPairCoords a s y
    have ha_nn : 0 ≤ a := by linarith [abs_nonneg s]
    have hy_nn : 0 ≤ norm2 y := Real.sqrt_nonneg _
    have h1_le_poly : (1 : ℝ) ≤ (1 + a + norm2 y) ^ 2 := by nlinarith
    have hgeom := sec5_reflectedPairCoords_geometry a s y (by linarith)
    have hunit : normSq3 (1, 0, 0) = 1 := by simp [normSq3, dot3]
    have hUj := haxis x (1, 0, 0) hunit
    dsimp only at hUj
    rw [hgeom.2.1] at hUj
    have hUj_bd : S.UjDerivAbs 0 x ≤ 16 * C * (1 + a + norm2 y) ^ 2 *
        Real.exp (-2 * S.M * |s| - 2 * S.m * (2 * a - |s|)) := by
      have hexp_eq : -S.M * (|s| + |s|) - 2 * S.m * (2 * a - |s|) =
          -2 * S.M * |s| - 2 * S.m * (2 * a - |s|) := by ring
      rw [hexp_eq] at hUj
      calc
        S.UjDerivAbs 0 x
            ≤ C * (1 + fourDiam x) ^ 2 * Real.exp (-2 * S.M * |s| - 2 * S.m * (2 * a - |s|)) := hUj
        _ ≤ C * (16 * (1 + a + norm2 y) ^ 2) * Real.exp (-2 * S.M * |s| - 2 * S.m * (2 * a - |s|)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpoly_sq s y a ha) hC_pos.le)
            (Real.exp_pos _).le
        _ = 16 * C * (1 + a + norm2 y) ^ 2 * Real.exp (-2 * S.M * |s| - 2 * S.m * (2 * a - |s|)) := by ring
    have hcov_exp : Real.exp (-4 * S.M * a) ≤ Real.exp (-2 * S.M * |s| - 2 * S.m * (2 * a - |s|)) :=
      Real.exp_le_exp.mpr (by nlinarith [S.hM_lower, S.hm_pos])
    have hcov_bd : |cov (x 0) (x 3) * cov (x 1) (x 2)| + |cov (x 0) (x 2) * cov (x 1) (x 3)| ≤
        2 * C₂ ^ 2 * (1 + a + norm2 y) ^ 2 * Real.exp (-2 * S.M * |s| - 2 * S.m * (2 * a - |s|)) := by
      calc
        _ ≤ 2 * C₂ ^ 2 * Real.exp (-4 * S.M * a) := hcov_sum s y a ha
        _ ≤ 2 * C₂ ^ 2 * Real.exp (-2 * S.M * |s| - 2 * S.m * (2 * a - |s|)) :=
          mul_le_mul_of_nonneg_left hcov_exp (by positivity)
        _ = 2 * C₂ ^ 2 * 1 * Real.exp (-2 * S.M * |s| - 2 * S.m * (2 * a - |s|)) := by ring
        _ ≤ 2 * C₂ ^ 2 * (1 + a + norm2 y) ^ 2 * Real.exp (-2 * S.M * |s| - 2 * S.m * (2 * a - |s|)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_poly (by positivity))
            (Real.exp_pos _).le
    have hinner :
        S.UjDerivAbs 0 x + |cov (x 0) (x 3) * cov (x 1) (x 2)| + |cov (x 0) (x 2) * cov (x 1) (x 3)| ≤
          (16 * C + 2 * C₂ ^ 2) * (1 + a + norm2 y) ^ 2 *
            Real.exp (-2 * S.M * |s| - 2 * S.m * (2 * a - |s|)) := by
      have hdist :
          (16 * C + 2 * C₂ ^ 2) * (1 + a + norm2 y) ^ 2 *
            Real.exp (-2 * S.M * |s| - 2 * S.m * (2 * a - |s|)) =
          16 * C * (1 + a + norm2 y) ^ 2 * Real.exp (-2 * S.M * |s| - 2 * S.m * (2 * a - |s|)) +
          2 * C₂ ^ 2 * (1 + a + norm2 y) ^ 2 * Real.exp (-2 * S.M * |s| - 2 * S.m * (2 * a - |s|)) := by
        ring
      linarith only [hUj_bd, hcov_bd, hdist]
    calc
      WNorm s y ^ 2
          ≤ Real.exp (2 * B * a) * (S.UjDerivAbs 0 x + |cov (x 0) (x 3) * cov (x 1) (x 2)| +
              |cov (x 0) (x 2) * cov (x 1) (x 3)|) := hW_refl s y a ha
      _ ≤ Real.exp (2 * B * a) * ((16 * C + 2 * C₂ ^ 2) * (1 + a + norm2 y) ^ 2 *
            Real.exp (-2 * S.M * |s| - 2 * S.m * (2 * a - |s|))) :=
        mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le
      _ = (16 * C + 2 * C₂ ^ 2) * (1 + a + norm2 y) ^ 2 *
            (Real.exp (2 * B * a) * Real.exp (-2 * S.M * |s| - 2 * S.m * (2 * a - |s|))) := by ring
      _ = (16 * C + 2 * C₂ ^ 2) * (1 + a + norm2 y) ^ 2 *
            Real.exp (2 * B * a - 2 * S.M * |s| - 2 * S.m * (2 * a - |s|)) := by
        rw [← Real.exp_add]; congr 2; ring
  · intro s y a ha hcross
    let x := reflectedPairCoords a s y
    have ha_nn : 0 ≤ a := by linarith [abs_nonneg s]
    have hy_nn : 0 ≤ norm2 y := Real.sqrt_nonneg _
    have h1_le_poly : (1 : ℝ) ≤ (1 + a + norm2 y) ^ 2 := by nlinarith
    have hgeom := sec5_reflectedPairCoords_geometry a s y (by linarith)
    have hUj_bd : S.UjDerivAbs 0 x ≤ 16 * C * (1 + a + norm2 y) ^ 2 *
        Real.exp (-2 * S.m * norm2 y) := by
      have hexp_y : Real.exp (-2 * S.m * fourDiam x) ≤ Real.exp (-2 * S.m * norm2 y) :=
        Real.exp_le_exp.mpr (by nlinarith [S.hm_pos, hgeom.2.2.1])
      calc
        S.UjDerivAbs 0 x
            ≤ C * (1 + fourDiam x) ^ 2 * Real.exp (-2 * S.m * fourDiam x) := hdiam x
        _ ≤ C * (16 * (1 + a + norm2 y) ^ 2) * Real.exp (-2 * S.m * norm2 y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hpoly_sq s y a ha) hC_pos.le)
            hexp_y (Real.exp_pos _).le (by positivity)
        _ = 16 * C * (1 + a + norm2 y) ^ 2 * Real.exp (-2 * S.m * norm2 y) := by ring
    have hcov_exp : Real.exp (-4 * S.M * a) ≤ Real.exp (-2 * S.m * norm2 y) :=
      Real.exp_le_exp.mpr (by linarith)
    have hcov_bd : |cov (x 0) (x 3) * cov (x 1) (x 2)| + |cov (x 0) (x 2) * cov (x 1) (x 3)| ≤
        2 * C₂ ^ 2 * (1 + a + norm2 y) ^ 2 * Real.exp (-2 * S.m * norm2 y) := by
      calc
        _ ≤ 2 * C₂ ^ 2 * Real.exp (-4 * S.M * a) := hcov_sum s y a ha
        _ ≤ 2 * C₂ ^ 2 * Real.exp (-2 * S.m * norm2 y) :=
          mul_le_mul_of_nonneg_left hcov_exp (by positivity)
        _ = 2 * C₂ ^ 2 * 1 * Real.exp (-2 * S.m * norm2 y) := by ring
        _ ≤ 2 * C₂ ^ 2 * (1 + a + norm2 y) ^ 2 * Real.exp (-2 * S.m * norm2 y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_poly (by positivity))
            (Real.exp_pos _).le
    have hinner :
        S.UjDerivAbs 0 x + |cov (x 0) (x 3) * cov (x 1) (x 2)| + |cov (x 0) (x 2) * cov (x 1) (x 3)| ≤
          (16 * C + 2 * C₂ ^ 2) * (1 + a + norm2 y) ^ 2 * Real.exp (-2 * S.m * norm2 y) := by
      have hdist :
          (16 * C + 2 * C₂ ^ 2) * (1 + a + norm2 y) ^ 2 * Real.exp (-2 * S.m * norm2 y) =
          16 * C * (1 + a + norm2 y) ^ 2 * Real.exp (-2 * S.m * norm2 y) +
          2 * C₂ ^ 2 * (1 + a + norm2 y) ^ 2 * Real.exp (-2 * S.m * norm2 y) := by ring
      linarith only [hUj_bd, hcov_bd, hdist]
    calc
      WNorm s y ^ 2
          ≤ Real.exp (2 * B * a) * (S.UjDerivAbs 0 x + |cov (x 0) (x 3) * cov (x 1) (x 2)| +
              |cov (x 0) (x 2) * cov (x 1) (x 3)|) := hW_refl s y a ha
      _ ≤ Real.exp (2 * B * a) * ((16 * C + 2 * C₂ ^ 2) * (1 + a + norm2 y) ^ 2 *
            Real.exp (-2 * S.m * norm2 y)) :=
        mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le
      _ = (16 * C + 2 * C₂ ^ 2) * (1 + a + norm2 y) ^ 2 *
            (Real.exp (2 * B * a) * Real.exp (-2 * S.m * norm2 y)) := by ring
      _ = (16 * C + 2 * C₂ ^ 2) * (1 + a + norm2 y) ^ 2 *
            Real.exp (2 * B * a - 2 * S.m * norm2 y) := by
        rw [← Real.exp_add]; congr 2; ring

/-! #### Part 2: 2D Spatial `X`-Integral of `|U_j|` (`‖C_T‖_{TV}`), Diameter and Negative-Time Bounds -/

private lemma sq_one_add_mul_exp_neg_le_s5 {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (1 + x) ^ 2 * Real.exp (-α * x) ≤ (max 1 (2 / α)) ^ 2 := by
  have hM2 : 2 / α ≤ max 1 (2 / α) := le_max_right _ _
  have hlin : 1 + x ≤ max 1 (2 / α) * (1 + (α / 2) * x) := by
    have hM1 : (1 : ℝ) ≤ max 1 (2 / α) := le_max_left _ _
    have hx_le : x ≤ max 1 (2 / α) * ((α / 2) * x) := by
      have h1 : (2 / α) * ((α / 2) * x) = x := by field_simp [ne_of_gt hα]
      calc x = (2 / α) * ((α / 2) * x) := h1.symm
        _ ≤ max 1 (2 / α) * ((α / 2) * x) := mul_le_mul_of_nonneg_right hM2 (by positivity)
    linarith
  have hexp1 : 1 + (α / 2) * x ≤ Real.exp ((α / 2) * x) := by
    linarith [Real.add_one_le_exp ((α / 2) * x)]
  have hexp_sq : (1 + (α / 2) * x) ^ 2 ≤ Real.exp (α * x) := by
    calc (1 + (α / 2) * x) ^ 2 ≤ (Real.exp ((α / 2) * x)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hexp1 2
      _ = Real.exp ((2 : ℕ) * ((α / 2) * x)) := (Real.exp_nat_mul _ 2).symm
      _ = Real.exp (α * x) := by congr 1; push_cast; ring
  have hsq : (1 + x) ^ 2 ≤ (max 1 (2 / α)) ^ 2 * Real.exp (α * x) := by
    calc (1 + x) ^ 2 ≤ (max 1 (2 / α) * (1 + (α / 2) * x)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hlin 2
      _ = (max 1 (2 / α)) ^ 2 * (1 + (α / 2) * x) ^ 2 := by ring
      _ ≤ (max 1 (2 / α)) ^ 2 * Real.exp (α * x) :=
          mul_le_mul_of_nonneg_left hexp_sq (sq_nonneg _)
  calc (1 + x) ^ 2 * Real.exp (-α * x)
      ≤ ((max 1 (2 / α)) ^ 2 * Real.exp (α * x)) * Real.exp (-α * x) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ = (max 1 (2 / α)) ^ 2 * (Real.exp (α * x) * Real.exp (-α * x)) := by ring
    _ = (max 1 (2 / α)) ^ 2 * Real.exp (α * x + -α * x) := by rw [← Real.exp_add]
    _ = (max 1 (2 / α)) ^ 2 := by simp

private lemma integrable_exp_neg_mul_abs_s5 {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : ℝ => Real.exp (-α * |x|)) := by
  have hpos : IntegrableOn (fun x : ℝ => Real.exp (-α * x)) (Ioi (0 : ℝ)) := by
    let F : ℝ → ℝ := fun x => -Real.exp (-α * x) / α
    have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-α * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -α * t) (-α) x := by
        simpa using (hasDerivAt_id x).const_mul (-α)
      have h2 := (h1.exp.neg).div_const α
      have hval : -(Real.exp (-α * x) * -α) / α = Real.exp (-α * x) := by
        rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ (ne_of_gt hα)]
      rwa [hval] at h2
    have ht : Tendsto F atTop (nhds 0) := by
      have h1 := Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (show -α < 0 by linarith) tendsto_id)
      simpa [F] using (h1.neg).div_const α
    exact integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => (Real.exp_pos _).le) ht
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-α * |x|)) (Ioi (0 : ℝ)) :=
    hpos.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hIic : IntegrableOn (fun x : ℝ => Real.exp (-α * |x|)) (Iic (0 : ℝ)) := by
    have h1 := hIoi.comp_neg
    have hset : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
    rw [hset] at h1
    have h2 : IntegrableOn (fun x : ℝ => Real.exp (-α * |x|)) (Iio (0 : ℝ)) :=
      h1.congr_fun (fun x _ => by simp [abs_neg]) measurableSet_Iio
    exact h2.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma integrable_exp_neg_mul_norm2_s5 {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : Vec2 => Real.exp (-α * norm2 y)) := by
  have h1 := integrable_exp_neg_mul_abs_s5 (show 0 < α / 2 by positivity)
  have hprod : Integrable (fun y : Vec2 => Real.exp (-(α / 2) * |y.1|) * Real.exp (-(α / 2) * |y.2|)) :=
    h1.mul_prod h1
  refine hprod.mono' (Continuous.aestronglyMeasurable (by unfold norm2 normSq2 dot2; fun_prop)) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1y : |y.1| ≤ norm2 y := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have h2y : |y.2| ≤ norm2 y := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  nlinarith

/-- Spatial `X`-integral of `|U_j(pairCoords T s s' X y y')|` from `lem_productgap` and
`sec3_pair_coords_geometry` (Section 5, Proposition 5.1). -/
theorem sec5_CT_X_integral_bound (S : SourceDecaySystem) (SL : SourceSlabLimit S)
    (K_area : ℝ) (hK : 0 ≤ K_area)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρm : ρ < S.m) :
    ∃ C_ρ : ℝ, 0 < C_ρ ∧ ∀ (T s s' : ℝ) (y y' : Vec2),
      AEStronglyMeasurable (fun X : Vec2 => S.UjDerivAbs 0 (pairCoords T s s' X y y')) volume →
      Integrable (fun X : Vec2 => S.UjDerivAbs 0 (pairCoords T s s' X y y')) volume ∧
      K_area * (∫ X : Vec2, S.UjDerivAbs 0 (pairCoords T s s' X y y')) ≤
        C_ρ * Real.exp (-(2 * S.m - ρ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) := by
  obtain ⟨C, hC_pos, _, hdiam⟩ := lem_productgap S SL 0
  have hρ2 : 0 < ρ / 2 := by positivity
  have hX_int : Integrable (fun X : Vec2 => Real.exp (-(ρ / 2) * norm2 X)) :=
    integrable_exp_neg_mul_norm2_s5 hρ2
  set I_X : ℝ := ∫ X : Vec2, Real.exp (-(ρ / 2) * norm2 X)
  have hIX_nn : 0 ≤ I_X := integral_nonneg fun _ => (Real.exp_pos _).le
  set M_poly : ℝ := (max 1 (4 / ρ)) ^ 2
  have hMpoly_pos : 0 < M_poly := by
    have h1 : (0 : ℝ) < max 1 (4 / ρ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp only [M_poly]; positivity
  set C_ρ : ℝ := K_area * C * M_poly * I_X + 1
  have hCρ_pos : 0 < C_ρ := by dsimp only [C_ρ]; positivity
  refine ⟨C_ρ, hCρ_pos, fun T s s' y y' hmeas => ?_⟩
  set M_0 : ℝ := max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)
  have hpt : ∀ X : Vec2,
      S.UjDerivAbs 0 (pairCoords T s s' X y y') ≤
        (C * M_poly * Real.exp (-(2 * S.m - ρ) * M_0)) * Real.exp (-(ρ / 2) * norm2 X) := by
    intro X
    have hgeom := sec3_pair_coords_geometry.1 T s s' X y y'
    set d := fourDiam (pairCoords T s s' X y y')
    have hM0_le : M_0 ≤ d := max_le hgeom.1 (le_trans (le_max_right _ _) hgeom.2)
    have hX_le : norm2 X ≤ d := le_trans (le_max_left _ _) hgeom.2
    have hd_nn : 0 ≤ d := le_trans (Real.sqrt_nonneg _) hX_le
    have habs := sq_one_add_mul_exp_neg_le_s5 hρ2 hd_nn
    have h4ρ : 2 / (ρ / 2) = 4 / ρ := by field_simp [ne_of_gt hρ0]; ring
    rw [h4ρ] at habs
    have hexp_split : -2 * S.m * d = -(ρ / 2) * d + (-(2 * S.m - ρ) * d + -(ρ / 2) * d) := by ring
    have h1 : Real.exp (-(2 * S.m - ρ) * d) ≤ Real.exp (-(2 * S.m - ρ) * M_0) :=
      Real.exp_le_exp.mpr (by nlinarith [S.hm_pos, hρm, hM0_le])
    have h2 : Real.exp (-(ρ / 2) * d) ≤ Real.exp (-(ρ / 2) * norm2 X) :=
      Real.exp_le_exp.mpr (by nlinarith [hρ2, hX_le])
    calc
      S.UjDerivAbs 0 (pairCoords T s s' X y y')
          ≤ C * (1 + d) ^ 2 * Real.exp (-2 * S.m * d) := hdiam (pairCoords T s s' X y y')
      _ = C * ((1 + d) ^ 2 * Real.exp (-(ρ / 2) * d)) *
            (Real.exp (-(2 * S.m - ρ) * d) * Real.exp (-(ρ / 2) * d)) := by
          rw [hexp_split, Real.exp_add, Real.exp_add]; ring
      _ ≤ C * M_poly * (Real.exp (-(2 * S.m - ρ) * M_0) * Real.exp (-(ρ / 2) * norm2 X)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left habs hC_pos.le)
            (mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)
      _ = (C * M_poly * Real.exp (-(2 * S.m - ρ) * M_0)) * Real.exp (-(ρ / 2) * norm2 X) := by
          ring
  have hdom_int : Integrable (fun X : Vec2 =>
      (C * M_poly * Real.exp (-(2 * S.m - ρ) * M_0)) * Real.exp (-(ρ / 2) * norm2 X)) volume :=
    hX_int.const_mul _
  have hint : Integrable (fun X : Vec2 => S.UjDerivAbs 0 (pairCoords T s s' X y y')) volume := by
    refine hdom_int.mono' hmeas (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ S.UjDerivAbs 0 (pairCoords T s s' X y y') from abs_nonneg _)]
    exact hpt X
  refine ⟨hint, ?_⟩
  have hint_le : ∫ X : Vec2, S.UjDerivAbs 0 (pairCoords T s s' X y y') ≤
      (C * M_poly * Real.exp (-(2 * S.m - ρ) * M_0)) * I_X := by
    calc
      ∫ X : Vec2, S.UjDerivAbs 0 (pairCoords T s s' X y y')
          ≤ ∫ X : Vec2, (C * M_poly * Real.exp (-(2 * S.m - ρ) * M_0)) *
              Real.exp (-(ρ / 2) * norm2 X) := integral_mono hint hdom_int hpt
      _ = (C * M_poly * Real.exp (-(2 * S.m - ρ) * M_0)) * I_X := integral_const_mul _ _
  calc
    K_area * (∫ X : Vec2, S.UjDerivAbs 0 (pairCoords T s s' X y y'))
        ≤ K_area * ((C * M_poly * Real.exp (-(2 * S.m - ρ) * M_0)) * I_X) :=
      mul_le_mul_of_nonneg_left hint_le hK
    _ = (K_area * C * M_poly * I_X) * Real.exp (-(2 * S.m - ρ) * M_0) := by ring
    _ ≤ C_ρ * Real.exp (-(2 * S.m - ρ) * M_0) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      dsimp only [C_ρ]; linarith

/-- Derives both the diameter bound for `D_T` (for `T ≥ 0`) and the negative-time bound
(for `T < 0`, with `ρ_neg = S.m / 4`) from `SourceDecaySystem` and `SourceSlabLimit` (`lem_productgap`),
measurability in `X` and the `C_T` spatial-integral TV upper bound (Section 5, Proposition 5.1). -/
theorem sec5_derive_DT_diam_and_neg_bounds {V : Type*} [NormedAddCommGroup V]
    (S : SourceDecaySystem) (SL : SourceSlabLimit S) (K_area : ℝ) (hK : 0 ≤ K_area)
    (D_T : ℝ → ℝ → Vec2 → ℝ → Vec2 → V)
    (DT_TV : ℝ → ℝ → Vec2 → ℝ → Vec2 → ℝ)
    (WNorm : ℝ → Vec2 → ℝ) (hWNorm_nonneg : ∀ s y, 0 ≤ WNorm s y)
    (hUj_meas : ∀ (T s s' : ℝ) (y y' : Vec2),
      AEStronglyMeasurable (fun X : Vec2 => S.UjDerivAbs 0 (pairCoords T s s' X y y')) volume)
    (hDT_pos_tri : ∃ C_sub : ℝ, 0 ≤ C_sub ∧ ∀ (T s s' : ℝ) (y y' : Vec2), 0 ≤ T →
      DT_TV T s y s' y' ≤ K_area * (∫ X : Vec2, S.UjDerivAbs 0 (pairCoords T s s' X y y')) +
        C_sub * WNorm s y * WNorm s' y' * Real.exp (-2 * S.m * T))
    (hD_neg_le : ∀ (T s s' : ℝ) (y y' : Vec2), T < 0 →
      ‖D_T T s y s' y'‖ ≤ K_area * (∫ X : Vec2, S.UjDerivAbs 0 (pairCoords T s s' X y y'))) :
    (∀ ρ : ℝ, 0 < ρ → ρ < S.m → ∃ C_ρ : ℝ, 0 < C_ρ ∧ ∀ (T s s' : ℝ) (y y' : Vec2), 0 ≤ T →
      DT_TV T s y s' y' ≤
        C_ρ * Real.exp (-(2 * S.m - ρ) * max (T + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) +
        C_ρ * WNorm s y * WNorm s' y' * Real.exp (-2 * S.m * T)) ∧
    (∃ C_neg ρ_neg : ℝ, 0 < C_neg ∧ 0 < ρ_neg ∧ ρ_neg < S.m ∧
      ∀ (T s s' : ℝ) (y y' : Vec2), T < 0 →
        ‖D_T T s y s' y'‖ ≤ C_neg * Real.exp (S.m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y'))) := by
  constructor
  · intro ρ hρ0 hρm
    obtain ⟨C_sub, _, htri⟩ := hDT_pos_tri
    obtain ⟨C_int, hCint_pos, hCT⟩ := sec5_CT_X_integral_bound S SL K_area hK ρ hρ0 hρm
    refine ⟨max C_int C_sub, lt_of_lt_of_le hCint_pos (le_max_left _ _), fun T s s' y y' hT => ?_⟩
    have h1 := (hCT T s s' y y' (hUj_meas T s s' y y')).2
    rw [abs_of_nonneg hT] at h1
    have h1' : K_area * (∫ X : Vec2, S.UjDerivAbs 0 (pairCoords T s s' X y y')) ≤
        max C_int C_sub *
          Real.exp (-(2 * S.m - ρ) * max (T + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) :=
      le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have h2' : C_sub * WNorm s y * WNorm s' y' * Real.exp (-2 * S.m * T) ≤
        max C_int C_sub * WNorm s y * WNorm s' y' * Real.exp (-2 * S.m * T) := by
      have hnn : 0 ≤ WNorm s y * WNorm s' y' * Real.exp (-2 * S.m * T) :=
        mul_nonneg (mul_nonneg (hWNorm_nonneg s y) (hWNorm_nonneg s' y')) (Real.exp_pos _).le
      have hmul := mul_le_mul_of_nonneg_right (le_max_right C_int C_sub) hnn
      linarith only [hmul,
        show C_sub * (WNorm s y * WNorm s' y' * Real.exp (-2 * S.m * T)) =
          C_sub * WNorm s y * WNorm s' y' * Real.exp (-2 * S.m * T) by ring,
        show max C_int C_sub * (WNorm s y * WNorm s' y' * Real.exp (-2 * S.m * T)) =
          max C_int C_sub * WNorm s y * WNorm s' y' * Real.exp (-2 * S.m * T) by ring]
    linarith only [htri T s s' y y' hT, h1', h2']
  · obtain ⟨C_neg, hCneg_pos, hCT⟩ :=
      sec5_CT_X_integral_bound S SL K_area hK (S.m / 2) (by linarith [S.hm_pos]) (by linarith [S.hm_pos])
    refine ⟨C_neg, S.m / 4, hCneg_pos, by linarith [S.hm_pos], by linarith [S.hm_pos],
      fun T s s' y y' hT => ?_⟩
    have h1 := (hCT T s s' y y' (hUj_meas T s s' y y')).2
    rw [abs_of_neg hT] at h1
    set M_0 := max (-T + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)
    have hconv : S.m * (-T + (|s| + |s'|) / 2) + (S.m / 2) * ((norm2 y + norm2 y') / 2) ≤
        (2 * S.m - S.m / 2) * M_0 := by
      have hl : S.m * (-T + (|s| + |s'|) / 2) ≤ S.m * M_0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) S.hm_pos.le
      have hr : (S.m / 2) * ((norm2 y + norm2 y') / 2) ≤ (S.m / 2) * M_0 :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith [S.hm_pos])
      linarith only [hl, hr, show (2 * S.m - S.m / 2) * M_0 = S.m * M_0 + (S.m / 2) * M_0 by ring]
    have hexp_le : -(2 * S.m - S.m / 2) * M_0 ≤
        S.m * T - (S.m / 4) * (|s| + |s'| + norm2 y + norm2 y') := by
      have hs_nn : 0 ≤ |s| + |s'| := add_nonneg (abs_nonneg s) (abs_nonneg s')
      have hs_half : (S.m / 4) * (|s| + |s'|) ≤ (S.m / 2) * (|s| + |s'|) :=
        mul_le_mul_of_nonneg_right (by linarith [S.hm_pos]) hs_nn
      linarith only [hconv, hs_half]
    calc
      ‖D_T T s y s' y'‖
          ≤ K_area * (∫ X : Vec2, S.UjDerivAbs 0 (pairCoords T s s' X y y')) :=
        hD_neg_le T s s' y y' hT
      _ ≤ C_neg * Real.exp (-(2 * S.m - S.m / 2) * M_0) := h1
      _ ≤ C_neg * Real.exp (S.m * T - (S.m / 4) * (|s| + |s'| + norm2 y + norm2 y')) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hCneg_pos.le

end

end IsingNontrivialScattering.Proofs
