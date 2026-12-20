-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces

@[expose] public section

namespace IsingNontrivialScattering.Proofs

private lemma norm2_nonneg (y : Vec2) : 0 ≤ norm2 y :=
  Real.sqrt_nonneg _

/-- Elementary quadratic absorption by an exponential: for `α > 0` and `x ≥ 0`,
`(1 + x)² * exp(-α x) ≤ (max 1 (2 / α))²`. -/
private lemma sq_one_add_mul_exp_neg_le {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (1 + x) ^ 2 * Real.exp (-α * x) ≤ (max 1 (2 / α)) ^ 2 := by
  have hM2 : 2 / α ≤ max 1 (2 / α) := le_max_right _ _
  have hlin : 1 + x ≤ max 1 (2 / α) * (1 + (α / 2) * x) := by
    have hM1 : (1 : ℝ) ≤ max 1 (2 / α) := le_max_left _ _
    have hx_le : x ≤ max 1 (2 / α) * ((α / 2) * x) := by
      have h1 : (2 / α) * ((α / 2) * x) = x := by
        field_simp [ne_of_gt hα]
      calc x = (2 / α) * ((α / 2) * x) := h1.symm
        _ ≤ max 1 (2 / α) * ((α / 2) * x) := mul_le_mul_of_nonneg_right hM2 (by positivity)
    linarith
  have hexp1 : 1 + (α / 2) * x ≤ Real.exp ((α / 2) * x) := by
    linarith [Real.add_one_le_exp ((α / 2) * x)]
  have hexp_sq : (1 + (α / 2) * x) ^ 2 ≤ Real.exp (α * x) := by
    have hnonneg : 0 ≤ 1 + (α / 2) * x := by positivity
    calc (1 + (α / 2) * x) ^ 2 ≤ (Real.exp ((α / 2) * x)) ^ 2 :=
          pow_le_pow_left₀ hnonneg hexp1 2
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

/-- Part 1 of Section 5: two-regime reflection-depth optimization (`a = |s|/2 + 2` vs
`a = η |y|` with `η = m / (2 B)`) yielding `‖W(s, y)‖ ≤ C_W exp(-c_W(|s| + |y|))`. -/
private lemma sec5_W_decay (S : FixedDiskSystem) :
    ∃ C_W c_W : ℝ, 0 < C_W ∧ 0 < c_W ∧
      ∀ s : ℝ, ∀ y : Vec2, S.WNorm s y ≤ C_W * Real.exp (-c_W * (|s| + norm2 y)) := by
  have hm : 0 < S.m := S.hm_pos
  have hB_pos : 0 < S.B := by linarith [S.hB_lower]
  have hM_pos : 0 < S.M := by linarith [S.hB_upper]
  obtain ⟨C₁, hC₁, htime⟩ := S.hWNorm_time_bound
  obtain ⟨C₂, hC₂, hspace⟩ := S.hWNorm_space_bound
  let η : ℝ := S.m / (2 * S.B)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have h2Bη : 2 * S.B * η = S.m := by dsimp [η]; field_simp [ne_of_gt hB_pos]
  let C₀ : ℝ := 2 / η
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  have hηC₀ : η * C₀ = 2 := by dsimp [C₀]; field_simp [ne_of_gt hη_pos]
  let δ₁ : ℝ := (2 * S.M - S.B) / 2
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith [S.hB_upper, hB_pos]
  let c₁ : ℝ := δ₁ / (2 * (1 + C₀))
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let c₂ : ℝ := S.m / (4 * (1 + 1 / C₀))
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  let K₁ : ℝ := C₁ * (3 + C₀) ^ 2 * (max 1 (2 / δ₁)) ^ 2 *
    Real.exp (4 * (S.B - 2 * S.m) + δ₁ * C₀ / (1 + C₀))
  have hK₁_pos : 0 < K₁ := by
    have hmax : 0 < max 1 (2 / δ₁) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp [K₁]; positivity
  let K₂ : ℝ := C₂ * (1 + η) ^ 2 * (max 1 (4 / S.m)) ^ 2
  have hK₂_pos : 0 < K₂ := by
    have hmax : 0 < max 1 (4 / S.m) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp [K₂]; positivity
  let C_W : ℝ := Real.sqrt (max K₁ K₂)
  let c_W : ℝ := min c₁ c₂
  have hCW_pos : 0 < C_W := Real.sqrt_pos.mpr (lt_of_lt_of_le hK₁_pos (le_max_left _ _))
  have hcW_pos : 0 < c_W := lt_min hc₁_pos hc₂_pos
  refine ⟨C_W, c_W, hCW_pos, hcW_pos, fun s y => ?_⟩
  have hy0 : 0 ≤ norm2 y := norm2_nonneg y
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hsq_bound : S.WNorm s y ^ 2 ≤ max K₁ K₂ * Real.exp (-2 * c_W * (|s| + norm2 y)) := by
    by_cases hreg : norm2 y ≤ C₀ * (1 + |s|)
    · -- Regime 1: `a = |s| / 2 + 2`
      have hbase := htime s y (|s| / 2 + 2) le_rfl
      have hpoly : 1 + (|s| / 2 + 2) + norm2 y ≤ (3 + C₀) * (1 + |s|) := by linarith
      have hpoly_sq : (1 + (|s| / 2 + 2) + norm2 y) ^ 2 ≤ (3 + C₀) ^ 2 * (1 + |s|) ^ 2 := by
        calc (1 + (|s| / 2 + 2) + norm2 y) ^ 2
            ≤ ((3 + C₀) * (1 + |s|)) ^ 2 := pow_le_pow_left₀ (by linarith) hpoly 2
          _ = (3 + C₀) ^ 2 * (1 + |s|) ^ 2 := by ring
      have hexp_eq :
          2 * S.B * (|s| / 2 + 2) - 2 * S.M * |s| - 2 * S.m * (2 * (|s| / 2 + 2) - |s|) =
            -δ₁ * |s| + (-δ₁ * |s| + 4 * (S.B - 2 * S.m)) := by
        dsimp [δ₁]; ring
      have habs := sq_one_add_mul_exp_neg_le hδ₁_pos hs0
      have hlin_y : -δ₁ * |s| ≤ -(2 * c₁ * (|s| + norm2 y)) + δ₁ * C₀ / (1 + C₀) := by
        have hden : 0 < 1 + C₀ := by linarith
        have hsum : |s| + norm2 y ≤ C₀ + (1 + C₀) * |s| := by linarith
        have h1 : 2 * c₁ * (|s| + norm2 y) = (δ₁ / (1 + C₀)) * (|s| + norm2 y) := by
          dsimp [c₁]; field_simp [ne_of_gt hden]
        have h2 : (δ₁ / (1 + C₀)) * (|s| + norm2 y) ≤
            (δ₁ / (1 + C₀)) * (C₀ + (1 + C₀) * |s|) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        have h3 : (δ₁ / (1 + C₀)) * (C₀ + (1 + C₀) * |s|) =
            δ₁ * C₀ / (1 + C₀) + δ₁ * |s| := by
          field_simp [ne_of_gt hden]
        linarith
      have hcW_le : -(2 * c₁ * (|s| + norm2 y)) ≤ -2 * c_W * (|s| + norm2 y) := by
        have hc : c_W ≤ c₁ := min_le_left _ _
        have hnonneg : 0 ≤ |s| + norm2 y := by linarith
        have hmul := mul_le_mul_of_nonneg_right hc hnonneg
        linarith
      have hexp_tail :
          -δ₁ * |s| + 4 * (S.B - 2 * S.m) ≤
            4 * (S.B - 2 * S.m) + δ₁ * C₀ / (1 + C₀) + (-2 * c_W * (|s| + norm2 y)) := by
        linarith
      calc S.WNorm s y ^ 2
          ≤ C₁ * (1 + (|s| / 2 + 2) + norm2 y) ^ 2 *
              Real.exp (-δ₁ * |s| + (-δ₁ * |s| + 4 * (S.B - 2 * S.m))) := by
            rwa [hexp_eq] at hbase
        _ = C₁ * (1 + (|s| / 2 + 2) + norm2 y) ^ 2 * Real.exp (-δ₁ * |s|) *
              Real.exp (-δ₁ * |s| + 4 * (S.B - 2 * S.m)) := by
            rw [Real.exp_add]; ring
        _ ≤ C₁ * ((3 + C₀) ^ 2 * (1 + |s|) ^ 2) * Real.exp (-δ₁ * |s|) *
              Real.exp (-δ₁ * |s| + 4 * (S.B - 2 * S.m)) := by
            gcongr
        _ = C₁ * (3 + C₀) ^ 2 * ((1 + |s|) ^ 2 * Real.exp (-δ₁ * |s|)) *
              Real.exp (-δ₁ * |s| + 4 * (S.B - 2 * S.m)) := by ring
        _ ≤ C₁ * (3 + C₀) ^ 2 * (max 1 (2 / δ₁)) ^ 2 *
              Real.exp (4 * (S.B - 2 * S.m) + δ₁ * C₀ / (1 + C₀) +
                (-2 * c_W * (|s| + norm2 y))) := by
            gcongr
        _ = K₁ * Real.exp (-2 * c_W * (|s| + norm2 y)) := by
            rw [Real.exp_add]; dsimp [K₁]; ring
        _ ≤ max K₁ K₂ * Real.exp (-2 * c_W * (|s| + norm2 y)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · -- Regime 2: `a = η * norm2 y` (verifying both admissibility and `2 m |y| ≤ 4 M a`)
      push Not at hreg
      have hadm : |s| / 2 + 2 ≤ η * norm2 y := by
        have h1 : η * (C₀ * (1 + |s|)) < η * norm2 y := mul_lt_mul_of_pos_left hreg hη_pos
        have h2 : η * (C₀ * (1 + |s|)) = 2 * (1 + |s|) := by rw [← mul_assoc, hηC₀]
        linarith
      have hcross : 2 * S.m * norm2 y ≤ 4 * S.M * (η * norm2 y) := by
        have hBM : 2 * S.B * η ≤ 2 * S.M * η := by
          exact mul_le_mul_of_nonneg_right (by linarith [S.hB_upper]) hη_pos.le
        have h1 : S.m ≤ 2 * S.M * η := by linarith
        have h2 : 2 * S.m ≤ 4 * S.M * η := by linarith
        have h3 := mul_le_mul_of_nonneg_right h2 hy0
        linarith
      have hbase := hspace s y (η * norm2 y) hadm hcross
      have hpoly : 1 + η * norm2 y + norm2 y ≤ (1 + η) * (1 + norm2 y) := by linarith
      have hpoly_sq : (1 + η * norm2 y + norm2 y) ^ 2 ≤ (1 + η) ^ 2 * (1 + norm2 y) ^ 2 := by
        calc (1 + η * norm2 y + norm2 y) ^ 2
            ≤ ((1 + η) * (1 + norm2 y)) ^ 2 := pow_le_pow_left₀ (by positivity) hpoly 2
          _ = (1 + η) ^ 2 * (1 + norm2 y) ^ 2 := by ring
      have hexp_eq :
          2 * S.B * (η * norm2 y) - 2 * S.m * norm2 y =
            -(S.m / 2) * norm2 y + (-(S.m / 2) * norm2 y) := by
        have hmul : 2 * S.B * (η * norm2 y) = S.m * norm2 y := by
          rw [← mul_assoc, h2Bη]
        linarith
      have habs := sq_one_add_mul_exp_neg_le (show 0 < S.m / 2 by positivity) hy0
      have h4m : 2 / (S.m / 2) = 4 / S.m := by field_simp [ne_of_gt hm]; ring
      rw [h4m] at habs
      have hlin_s : -(S.m / 2) * norm2 y ≤ -(2 * c₂ * (|s| + norm2 y)) := by
        have hs_lt : |s| ≤ (1 / C₀) * norm2 y := by
          have h1 : C₀ * |s| ≤ norm2 y := by linarith
          calc |s| = (1 / C₀) * (C₀ * |s|) := by field_simp [ne_of_gt hC₀_pos]
            _ ≤ (1 / C₀) * norm2 y := mul_le_mul_of_nonneg_left h1 (by positivity)
        have hsum : |s| + norm2 y ≤ (1 + 1 / C₀) * norm2 y := by linarith
        have hden : 0 < 1 + 1 / C₀ := by positivity
        have h1 : 2 * c₂ * (|s| + norm2 y) = (S.m / (2 * (1 + 1 / C₀))) * (|s| + norm2 y) := by
          dsimp [c₂]; field_simp [ne_of_gt hden]; ring
        have h2 : (S.m / (2 * (1 + 1 / C₀))) * (|s| + norm2 y) ≤
            (S.m / (2 * (1 + 1 / C₀))) * ((1 + 1 / C₀) * norm2 y) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        have h3 : (S.m / (2 * (1 + 1 / C₀))) * ((1 + 1 / C₀) * norm2 y) =
            (S.m / 2) * norm2 y := by
          field_simp [ne_of_gt hden]
        linarith
      have hcW_le : -(2 * c₂ * (|s| + norm2 y)) ≤ -2 * c_W * (|s| + norm2 y) := by
        have hc : c_W ≤ c₂ := min_le_right _ _
        have hnonneg : 0 ≤ |s| + norm2 y := by linarith
        have hmul := mul_le_mul_of_nonneg_right hc hnonneg
        linarith
      have hexp_tail : -(S.m / 2) * norm2 y ≤ -2 * c_W * (|s| + norm2 y) := by linarith
      calc S.WNorm s y ^ 2
          ≤ C₂ * (1 + η * norm2 y + norm2 y) ^ 2 *
              Real.exp (-(S.m / 2) * norm2 y + (-(S.m / 2) * norm2 y)) := by
            rwa [hexp_eq] at hbase
        _ = C₂ * (1 + η * norm2 y + norm2 y) ^ 2 * Real.exp (-(S.m / 2) * norm2 y) *
              Real.exp (-(S.m / 2) * norm2 y) := by
            rw [Real.exp_add]; ring
        _ ≤ C₂ * ((1 + η) ^ 2 * (1 + norm2 y) ^ 2) * Real.exp (-(S.m / 2) * norm2 y) *
              Real.exp (-(S.m / 2) * norm2 y) := by
            gcongr
        _ = C₂ * (1 + η) ^ 2 * ((1 + norm2 y) ^ 2 * Real.exp (-(S.m / 2) * norm2 y)) *
              Real.exp (-(S.m / 2) * norm2 y) := by ring
        _ ≤ C₂ * (1 + η) ^ 2 * (max 1 (4 / S.m)) ^ 2 *
              Real.exp (-2 * c_W * (|s| + norm2 y)) := by
            gcongr
        _ = K₂ * Real.exp (-2 * c_W * (|s| + norm2 y)) := by rfl
        _ ≤ max K₁ K₂ * Real.exp (-2 * c_W * (|s| + norm2 y)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hsqrt := Real.sqrt_le_sqrt hsq_bound
  rw [Real.sqrt_sq (S.hWNorm_nonneg s y)] at hsqrt
  rw [Real.sqrt_mul (le_trans hK₁_pos.le (le_max_left _ _))] at hsqrt
  have hexp_sqrt : Real.sqrt (Real.exp (-2 * c_W * (|s| + norm2 y))) =
      Real.exp (-c_W * (|s| + norm2 y)) := by
    have h2 : -2 * c_W * (|s| + norm2 y) =
        (-c_W * (|s| + norm2 y)) + (-c_W * (|s| + norm2 y)) := by ring
    rw [h2, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  rwa [hexp_sqrt] at hsqrt

/-- Linear convex lower bound on `max (T + S/2) (Y/2)` in the outer region `S ≥ α T ∨ Y ≥ 4 T`. -/
private lemma outer_max_lb {α T Ssum Ysum : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T) (hS0 : 0 ≤ Ssum) (hY0 : 0 ≤ Ysum)
    (houter : α * T ≤ Ssum ∨ 4 * T ≤ Ysum) :
    (1 + 3 * α / 32) * T + (α / 16) * (Ssum + Ysum) ≤ max (T + Ssum / 2) (Ysum / 2) := by
  have case_S : α * T ≤ Ssum →
      (1 + 3 * α / 32) * T + (α / 16) * (Ssum + Ysum) ≤ max (T + Ssum / 2) (Ysum / 2) := by
    intro hS_big
    have h1 : 0 ≤ 1 - α / 8 := by linarith
    have h2 : 0 ≤ α / 8 := by positivity
    have hconv : (1 - α / 8) * (T + Ssum / 2) + (α / 8) * (Ysum / 2) ≤
        max (T + Ssum / 2) (Ysum / 2) := by
      have hl : (1 - α / 8) * (T + Ssum / 2) ≤ (1 - α / 8) * max (T + Ssum / 2) (Ysum / 2) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) h1
      have hr : (α / 8) * (Ysum / 2) ≤ (α / 8) * max (T + Ssum / 2) (Ysum / 2) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) h2
      linarith
    have haux : (1 + 3 * α / 32) * T + (α / 16) * (Ssum + Ysum) ≤
        (1 - α / 8) * (T + Ssum / 2) + (α / 8) * (Ysum / 2) := by
      have hT_term : (7 / 32) * (α * T) ≤ (7 / 32) * Ssum := by linarith
      have hS_term : (7 / 32) * Ssum ≤ (1 / 2 - α / 16) * Ssum - (7 / 32) * Ssum → True := fun _ => trivial
      have h16 : (1 - α / 8) * (Ssum / 2) - (α / 16) * Ssum = (1 / 2 - α / 8) * Ssum := by ring
      have hcoeff : 7 / 32 ≤ 1 / 2 - α / 8 := by linarith
      have hS_ge : (7 / 32) * Ssum ≤ (1 / 2 - α / 8) * Ssum :=
        mul_le_mul_of_nonneg_right hcoeff hS0
      linarith
    exact le_trans haux hconv
  rcases houter with hS_big | hY_big
  · exact case_S hS_big
  · by_cases hS_small : Ssum ≤ T
    · have hr : Ysum / 2 ≤ max (T + Ssum / 2) (Ysum / 2) := le_max_right _ _
      have haux : (1 + 3 * α / 32) * T + (α / 16) * (Ssum + Ysum) ≤ Ysum / 2 := by
        have hαT : α * T ≤ T := by nlinarith
        have hαS : α * Ssum ≤ T := by nlinarith
        have hαY : α * Ysum ≤ Ysum := by nlinarith
        linarith
      exact le_trans haux hr
    · push Not at hS_small
      have hS_big : α * T ≤ Ssum := by nlinarith
      exact case_S hS_big

/-- Part 2 of Section 5: two-region remainder exponential TV bound Eq. (5.4). -/
private lemma sec5_DT_decay (S : FixedDiskSystem)
    (C_W c_W : ℝ) (hCW_pos : 0 < C_W) (hcW_pos : 0 < c_W)
    (hW : ∀ s : ℝ, ∀ y : Vec2, S.WNorm s y ≤ C_W * Real.exp (-c_W * (|s| + norm2 y))) :
    ∃ C_D ε : ℝ, 0 < C_D ∧ 0 < ε ∧
      ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
        S.DT_TV T s y s' y' ≤
          C_D * Real.exp (-(2 * S.m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y')) := by
  have hm : 0 < S.m := S.hm_pos
  have hB_pos : 0 < S.B := by linarith [S.hB_lower]
  obtain ⟨C_B, hCB_pos, hhigh⟩ := S.hDT_high_energy_bound
  let α : ℝ := min 1 ((S.B - 2 * S.m) / S.B)
  have hα_pos : 0 < α := lt_min zero_lt_one (by
    have : 0 < S.B - 2 * S.m := by linarith [S.hB_lower]
    positivity)
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hα_leB : α ≤ (S.B - 2 * S.m) / S.B := min_le_right _ _
  let ρ : ℝ := min (S.m / 2) (S.m * α / 32)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_lt_m : ρ < S.m := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρ_le_small : ρ ≤ S.m * α / 32 := min_le_right _ _
  obtain ⟨C_ρ, hCρ_pos, hdiam⟩ := S.hDT_diam_bound ρ hρ_pos hρ_lt_m
  let ε₁ : ℝ := min (S.m * α / 32) (min (c_W * α / 2) (c_W / 2))
  let ε : ℝ := min ε₁ ((S.B - 2 * S.m) / 20)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε_pos : 0 < ε := lt_min hε₁_pos (by linarith [S.hB_lower])
  let C_D : ℝ := max (C_ρ + C_ρ * C_W ^ 2) C_B
  have hCD_pos : 0 < C_D := lt_of_lt_of_le hCB_pos (le_max_right _ _)
  have hε_le_mα : ε ≤ S.m * α / 32 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le_cWα : ε ≤ c_W * α / 2 :=
    le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_le_cW2 : ε ≤ c_W / 2 :=
    le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hε_le_B : ε ≤ (S.B - 2 * S.m) / 20 := min_le_right _ _
  have h2m_sub_ρ_ge : 3 * S.m / 2 ≤ 2 * S.m - ρ := by
    have : ρ ≤ S.m / 2 := min_le_left _ _
    linarith
  have h2m_sub_ρ_pos : 0 < 2 * S.m - ρ := by linarith
  have hT_coeff : 2 * S.m + ε ≤ (2 * S.m - ρ) * (1 + 3 * α / 32) := by
    have h1 : (2 * S.m - ρ) * (1 + 3 * α / 32) = 2 * S.m - ρ + (2 * S.m - ρ) * (3 * α / 32) := by ring
    have h2 : (3 * S.m / 2) * (3 * α / 32) ≤ (2 * S.m - ρ) * (3 * α / 32) :=
      mul_le_mul_of_nonneg_right h2m_sub_ρ_ge (by positivity)
    linarith
  have hSY_coeff : ε ≤ (2 * S.m - ρ) * (α / 16) := by
    have h1 : (3 * S.m / 2) * (α / 16) ≤ (2 * S.m - ρ) * (α / 16) :=
      mul_le_mul_of_nonneg_right h2m_sub_ρ_ge (by positivity)
    linarith
  have hBα : S.B * α ≤ S.B - 2 * S.m := by
    have := mul_le_mul_of_nonneg_left hα_leB hB_pos.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hB_pos)] at this
  refine ⟨C_D, ε, hCD_pos, hε_pos, fun T s s' y y' hT => ?_⟩
  let Ssum : ℝ := |s| + |s'|
  let Ysum : ℝ := norm2 y + norm2 y'
  have hS0 : 0 ≤ Ssum := add_nonneg (abs_nonneg s) (abs_nonneg s')
  have hY0 : 0 ≤ Ysum := add_nonneg (norm2_nonneg y) (norm2_nonneg y')
  have hsum_eq : |s| + |s'| + norm2 y + norm2 y' = Ssum + Ysum := by dsimp [Ssum, Ysum]; ring
  rw [hsum_eq]
  by_cases houter : α * T ≤ Ssum ∨ 4 * T ≤ Ysum
  · have hbase := hdiam T s s' y y' hT
    have hmax_lb := outer_max_lb hα_pos hα_le1 hT hS0 hY0 houter
    have hterm1_exp :
        -(2 * S.m - ρ) * max (T + Ssum / 2) (Ysum / 2) ≤
          -(2 * S.m + ε) * T - ε * (Ssum + Ysum) := by
      have h1 : (2 * S.m + ε) * T ≤ (2 * S.m - ρ) * (1 + 3 * α / 32) * T :=
        mul_le_mul_of_nonneg_right hT_coeff hT
      have h2 : ε * (Ssum + Ysum) ≤ (2 * S.m - ρ) * (α / 16) * (Ssum + Ysum) :=
        mul_le_mul_of_nonneg_right hSY_coeff (by linarith)
      have h3 : (2 * S.m - ρ) * ((1 + 3 * α / 32) * T + (α / 16) * (Ssum + Ysum)) ≤
          (2 * S.m - ρ) * max (T + Ssum / 2) (Ysum / 2) :=
        mul_le_mul_of_nonneg_left hmax_lb h2m_sub_ρ_pos.le
      linarith
    have hSY_ge : α * T ≤ Ssum + Ysum := by
      rcases houter with hS_big | hY_big
      · linarith
      · have hαT : α * T ≤ T := by nlinarith
        linarith
    have hWprod : S.WNorm s y * S.WNorm s' y' * Real.exp (-2 * S.m * T) ≤
        C_W ^ 2 * Real.exp (-(2 * S.m + ε) * T - ε * (Ssum + Ysum)) := by
      have hmul : S.WNorm s y * S.WNorm s' y' ≤
          (C_W * Real.exp (-c_W * (|s| + norm2 y))) *
            (C_W * Real.exp (-c_W * (|s'| + norm2 y'))) :=
        mul_le_mul (hW s y) (hW s' y') (S.hWNorm_nonneg s' y') (by positivity)
      have hcomb :
          (C_W * Real.exp (-c_W * (|s| + norm2 y))) *
            (C_W * Real.exp (-c_W * (|s'| + norm2 y'))) * Real.exp (-2 * S.m * T) =
          C_W ^ 2 * Real.exp (-2 * S.m * T - c_W * (Ssum + Ysum)) := by
        have : Real.exp (-c_W * (|s| + norm2 y)) * Real.exp (-c_W * (|s'| + norm2 y')) *
            Real.exp (-2 * S.m * T) = Real.exp (-2 * S.m * T - c_W * (Ssum + Ysum)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1; dsimp [Ssum, Ysum]; ring
        calc (C_W * Real.exp (-c_W * (|s| + norm2 y))) *
              (C_W * Real.exp (-c_W * (|s'| + norm2 y'))) * Real.exp (-2 * S.m * T)
            = C_W ^ 2 * (Real.exp (-c_W * (|s| + norm2 y)) *
                Real.exp (-c_W * (|s'| + norm2 y')) * Real.exp (-2 * S.m * T)) := by ring
          _ = C_W ^ 2 * Real.exp (-2 * S.m * T - c_W * (Ssum + Ysum)) := by rw [this]
      have hexp2 : -2 * S.m * T - c_W * (Ssum + Ysum) ≤
          -(2 * S.m + ε) * T - ε * (Ssum + Ysum) := by
        have h1 : ε * T ≤ (c_W / 2) * (α * T) := by
          have : ε ≤ c_W * α / 2 := hε_le_cWα
          have hmul1 := mul_le_mul_of_nonneg_right this hT
          linarith
        have h2 : (c_W / 2) * (α * T) ≤ (c_W / 2) * (Ssum + Ysum) :=
          mul_le_mul_of_nonneg_left hSY_ge (by positivity)
        have h3 : ε * (Ssum + Ysum) ≤ (c_W / 2) * (Ssum + Ysum) :=
          mul_le_mul_of_nonneg_right hε_le_cW2 (by linarith)
        linarith
      calc S.WNorm s y * S.WNorm s' y' * Real.exp (-2 * S.m * T)
          ≤ (C_W * Real.exp (-c_W * (|s| + norm2 y))) *
              (C_W * Real.exp (-c_W * (|s'| + norm2 y'))) * Real.exp (-2 * S.m * T) :=
            mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        _ = C_W ^ 2 * Real.exp (-2 * S.m * T - c_W * (Ssum + Ysum)) := hcomb
        _ ≤ C_W ^ 2 * Real.exp (-(2 * S.m + ε) * T - ε * (Ssum + Ysum)) := by gcongr
    calc S.DT_TV T s y s' y'
        ≤ C_ρ * Real.exp (-(2 * S.m - ρ) * max (T + Ssum / 2) (Ysum / 2)) +
            C_ρ * (S.WNorm s y * S.WNorm s' y' * Real.exp (-2 * S.m * T)) := by
          dsimp [Ssum, Ysum]; linarith
      _ ≤ C_ρ * Real.exp (-(2 * S.m + ε) * T - ε * (Ssum + Ysum)) +
            C_ρ * (C_W ^ 2 * Real.exp (-(2 * S.m + ε) * T - ε * (Ssum + Ysum))) := by gcongr
      _ = (C_ρ + C_ρ * C_W ^ 2) * Real.exp (-(2 * S.m + ε) * T - ε * (Ssum + Ysum)) := by ring
      _ ≤ C_D * Real.exp (-(2 * S.m + ε) * T - ε * (Ssum + Ysum)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at houter
    obtain ⟨hS_lt, hY_lt⟩ := houter
    have hbase := hhigh T s s' y y' hT
    have hexp_inner :
        -S.B * (T - Ssum / 2) ≤ -(2 * S.m + ε) * T - ε * (Ssum + Ysum) := by
      have h1 : S.B * (T - α * T / 2) ≤ S.B * (T - Ssum / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hB_pos.le
      have h2 : (2 * S.m + (S.B - 2 * S.m) / 2) * T ≤ S.B * (T - α * T / 2) := by
        have hmul := mul_le_mul_of_nonneg_right hBα hT
        linarith
      have h3 : Ssum + Ysum ≤ 5 * T := by
        have hαT : α * T ≤ T := by nlinarith
        linarith
      have h4 : ε * (Ssum + Ysum) ≤ ε * (5 * T) :=
        mul_le_mul_of_nonneg_left h3 hε_pos.le
      have h5 : 6 * ε * T ≤ ((S.B - 2 * S.m) / 2) * T :=
        mul_le_mul_of_nonneg_right (by linarith) hT
      linarith
    calc S.DT_TV T s y s' y'
        ≤ C_B * Real.exp (-S.B * (T - Ssum / 2)) := hbase
      _ ≤ C_B * Real.exp (-(2 * S.m + ε) * T - ε * (Ssum + Ysum)) := by gcongr
      _ ≤ C_D * Real.exp (-(2 * S.m + ε) * T - ε * (Ssum + Ysum)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

theorem sec5_two_regime_decay (S : FixedDiskSystem) :
    (∃ C_W c_W : ℝ, 0 < C_W ∧ 0 < c_W ∧
      ∀ s : ℝ, ∀ y : Vec2, S.WNorm s y ≤ C_W * Real.exp (-c_W * (|s| + norm2 y))) ∧
    (∃ C_D ε : ℝ, 0 < C_D ∧ 0 < ε ∧
      ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
        S.DT_TV T s y s' y' ≤
          C_D * Real.exp (-(2 * S.m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y'))) := by
  have hW := sec5_W_decay S
  obtain ⟨C_W, c_W, hCW_pos, hcW_pos, hWb⟩ := hW
  exact ⟨⟨C_W, c_W, hCW_pos, hcW_pos, hWb⟩, sec5_DT_decay S C_W c_W hCW_pos hcW_pos hWb⟩

theorem prop_fixedisk (S : FixedDiskSystem) :
    ∃ r C c : ℝ, 0 < r ∧ 0 < C ∧ 0 < c ∧
      S.RHolomorphicOn r ∧ S.nuHolomorphicOn r ∧
      (∀ z : ℂ, ∀ s s' : ℝ, ∀ k k' : CVec2,
        ‖z - (2 * S.m : ℂ)‖ < r → imNorm2 k < r → imNorm2 k' < r →
        (z.im ≠ 0 ∨ z.re < 2 * S.m) →
        S.JVal z s k s' k' = S.addMeas (S.RVal z s k s' k') (S.CauchyVal z s k s' k')) ∧
      (∀ z : ℂ, ∀ s s' : ℝ, ∀ k k' : CVec2,
        ‖z - (2 * S.m : ℂ)‖ < r / 2 → imNorm2 k < r / 2 → imNorm2 k' < r / 2 →
        S.RTV z s k s' k' + S.nuTV s k s' k' ≤ C * Real.exp (-c * (|s| + |s'|))) :=
  let h := sec5_two_regime_decay S
  S.hlaplace_fourier_from_decay h.1 h.2

end IsingNontrivialScattering.Proofs
