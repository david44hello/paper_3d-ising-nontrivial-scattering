-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Proofs.Sec2DyadicDerive
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators
open Filter Topology

/-! ### Section 2.2: Twisted-Seam Doubling Deduction (Eq. (2.3) from Eq. (2.1) / Zenodo 25438636 Lemma 4.3 & `L, 2L` Seam Ratios)

Formalizes the complete Section 2.2 derivation (Proposition 2.1(b), Eq. (2.3)):
1. Superadditivity of `p`-th powers (`p ≥ 1`) for finite nonnegative spectra (`sec2_rpow_sum_le_sum_rpow`)
   and rotated-seam trace decay `0 ≤ A(s) - 1 ≤ (A(L) - 1)^{s/L}` for `s ≥ L`;
2. Short-clock seam-ratio elimination at `s = L, 2L` using Eq. (2.1) (Zenodo 25438636 Lemma 4.3:
   `0 ≤ R^0 - 1 ≤ e^{-c s}`), `|R^1 - 1| ≤ R^0 - 1`, and normalized spectrum `0 ≤ μ k ≤ 1`
   (`sec2_seam_trace_exp_decay`);
3. Rotated-direction Perron cancellation and original-direction linear Perron-ratio elimination
   on `[L, w]` (`sec2_single_direction_log_doubling`);
4. Two-direction doubling via `sec2_square_trace_doubling` yielding Eq. (2.3)
   `|R^ε_{2w, 2w}(t) - R^ε_{w, w}(t)^4| ≤ 960 * exp(-(c / 2) * w)` for `L ≤ t ≤ w`
   (`sec2_twisted_seam_eq23`) and its direct bridge to both the short-time trace
   bound (with `M_R0 = 2`) and the trace doubling of Eq. (2.3)
   (`sec2_derive_heq23_from_twisted_seam`, `sec2_derive_hshort_trace_and_heq23_from_twisted_seam`). -/

/-- Step 1(a): For any finite nonnegative family `μ : κ → ℝ` and exponent `p ≥ 1`,
`∑ k, (μ k) ^ p ≤ (∑ k, μ k) ^ p`. -/
theorem sec2_rpow_sum_le_sum_rpow {κ : Type*} [Fintype κ] (μ : κ → ℝ)
    (hμ : ∀ k, 0 ≤ μ k) {p : ℝ} (hp : 1 ≤ p) :
    (∑ k : κ, (μ k) ^ p) ≤ (∑ k : κ, μ k) ^ p := by
  set S : ℝ := ∑ k : κ, μ k
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => hμ k
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hzero : ∀ k : κ, μ k = 0 := fun k => by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hμ i)).mp hS0.symm
      exact h1 k (Finset.mem_univ k)
    rw [← hS0, Real.zero_rpow (ne_of_gt hp_pos)]
    have hsum0 : (∑ k : κ, (μ k) ^ p) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hzero k, Real.zero_rpow (ne_of_gt hp_pos)]
    rw [hsum0]
  · have hSp_pos : 0 < S ^ p := Real.rpow_pos_of_pos hS_pos p
    have hterm : ∀ k : κ, (μ k) ^ p / S ^ p ≤ μ k / S := by
      intro k
      have hk_le : μ k ≤ S :=
        Finset.single_le_sum (fun i _ => hμ i) (Finset.mem_univ k)
      have hratio_nn : 0 ≤ μ k / S := div_nonneg (hμ k) hS_pos.le
      have hratio_le : μ k / S ≤ 1 := (div_le_one hS_pos).mpr hk_le
      rw [← Real.div_rpow (hμ k) hS_pos.le p]
      calc (μ k / S) ^ p ≤ (μ k / S) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' hratio_nn hratio_le zero_le_one hp
        _ = μ k / S := Real.rpow_one _
    have hsum_le : (∑ k : κ, (μ k) ^ p) / S ^ p ≤ 1 := by
      rw [Finset.sum_div]
      calc (∑ k : κ, (μ k) ^ p / S ^ p)
          ≤ ∑ k : κ, μ k / S := Finset.sum_le_sum fun k _ => hterm k
        _ = (∑ k : κ, μ k) / S := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self (ne_of_gt hS_pos)
    exact (div_le_one hSp_pos).mp hsum_le

/-- Step 1(b): Raising the non-vacuum spectral sum at clock `L` to the power `s / L` (`s ≥ L ≥ 1`)
yields `∑ k, (μ k) ^ s ≤ (∑ k, (μ k) ^ L) ^ ((s : ℝ) / (L : ℝ))`. -/
theorem sec2_seam_sum_rpow_bound {κ : Type*} [Fintype κ] (μ : κ → ℝ)
    (hμ : ∀ k, 0 ≤ μ k) {L s : ℕ} (hL : 1 ≤ L) (hLs : L ≤ s) :
    (∑ k : κ, (μ k) ^ s) ≤ (∑ k : κ, (μ k) ^ L) ^ ((s : ℝ) / (L : ℝ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hL)
  have hp : 1 ≤ (s : ℝ) / (L : ℝ) := (one_le_div hL_pos).mpr (Nat.cast_le.mpr hLs)
  have hstep := sec2_rpow_sum_le_sum_rpow (fun k => (μ k) ^ L) (fun k => pow_nonneg (hμ k) L) hp
  refine le_trans (le_of_eq ?_) hstep
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Real.rpow_natCast (μ k) L, ← Real.rpow_mul (hμ k),
    mul_div_cancel₀ _ (ne_of_gt hL_pos), Real.rpow_natCast]

/-- Step 2: Short-clock (`s = L, 2L`) twisted-seam elimination + exponentiation (`s ≥ L`).
From `a ^ s * (1 + ∑ k, μ_k ^ s) = R0_vt s * (R1_sv s / R0_sv s)` at `s ∈ {L, 2L}` with
`0 ≤ R0 - 1 ≤ e^{-c L}`, `|R1 - 1| ≤ R0 - 1`, `0 ≤ μ k ≤ 1`, and `e^{-(c/2) L} ≤ 1/10`,
deduces `0 ≤ ∑ k, (μ k) ^ s ≤ e^{-(c/2) s}` for EVERY `s ≥ L`. -/
theorem sec2_seam_trace_exp_decay {κ : Type*} [Fintype κ]
    (c a : ℝ) (hc : 0 < c) (ha : 0 < a)
    (L : ℕ) (hL : 1 ≤ L)
    (hL_large : Real.exp (-(c / 2) * (L : ℝ)) ≤ 1 / 10)
    (μ : κ → ℝ) (hμ : ∀ k, 0 ≤ μ k ∧ μ k ≤ 1)
    (R0_vt_L R0_vt_2L R0_Lv R1_Lv R0_2Lv R1_2Lv : ℝ)
    (hR0_vt_L : 0 ≤ R0_vt_L - 1 ∧ R0_vt_L - 1 ≤ Real.exp (-c * (L : ℝ)))
    (hR0_vt_2L : 0 ≤ R0_vt_2L - 1 ∧ R0_vt_2L - 1 ≤ Real.exp (-c * (L : ℝ)))
    (hR0_Lv : 0 ≤ R0_Lv - 1 ∧ R0_Lv - 1 ≤ Real.exp (-c * (L : ℝ)))
    (hR1_Lv : |R1_Lv - 1| ≤ R0_Lv - 1)
    (hR0_2Lv : 0 ≤ R0_2Lv - 1 ∧ R0_2Lv - 1 ≤ Real.exp (-c * (L : ℝ)))
    (hR1_2Lv : |R1_2Lv - 1| ≤ R0_2Lv - 1)
    (heq_L : a ^ L * (1 + ∑ k : κ, (μ k) ^ L) = R0_vt_L * (R1_Lv / R0_Lv))
    (heq_2L : a ^ (2 * L) * (1 + ∑ k : κ, (μ k) ^ (2 * L)) = R0_vt_2L * (R1_2Lv / R0_2Lv)) :
    ∀ s : ℕ, L ≤ s →
      0 ≤ (∑ k : κ, (μ k) ^ s) ∧ (∑ k : κ, (μ k) ^ s) ≤ Real.exp (-(c / 2) * (s : ℝ)) := by
  set η : ℝ := Real.exp (-(c / 2) * (L : ℝ))
  set δ : ℝ := Real.exp (-c * (L : ℝ))
  have hη_pos : 0 < η := Real.exp_pos _
  have hδ_eq : δ = η ^ 2 := by
    dsimp only [δ, η]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hδ_le : δ ≤ 1 / 100 := by rw [hδ_eq]; nlinarith
  have hδ_nn : 0 ≤ δ := Real.exp_pos _ |>.le
  -- Uniform short-clock ratio bounds: `1 - 2 δ ≤ r0 * (q1 / q0) ≤ 1 + δ`
  have hratio_bounds : ∀ r0 q0 q1 : ℝ,
      (0 ≤ r0 - 1 ∧ r0 - 1 ≤ δ) → (0 ≤ q0 - 1 ∧ q0 - 1 ≤ δ) → |q1 - 1| ≤ q0 - 1 →
      1 - 2 * δ ≤ r0 * (q1 / q0) ∧ r0 * (q1 / q0) ≤ 1 + δ := by
    intro r0 q0 q1 hr0 hq0 hq1
    have hq0_pos : 0 < q0 := by linarith
    have hq1_le_q0 : q1 ≤ q0 := by linarith [(abs_le.mp hq1).2]
    have hq1_ge : 1 - δ ≤ q1 := by linarith [(abs_le.mp hq1).1]
    have hq1_div_le : q1 / q0 ≤ 1 := (div_le_one hq0_pos).mpr hq1_le_q0
    have hq1_div_ge : 1 - 2 * δ ≤ q1 / q0 := by
      rw [le_div_iff₀ hq0_pos]
      nlinarith
    refine ⟨?_, ?_⟩
    · have hq1_div_nn : 0 ≤ q1 / q0 := by linarith
      calc 1 - 2 * δ ≤ 1 * (q1 / q0) := by linarith
        _ ≤ r0 * (q1 / q0) := mul_le_mul_of_nonneg_right (by linarith) hq1_div_nn
    · calc r0 * (q1 / q0) ≤ r0 * 1 := mul_le_mul_of_nonneg_left hq1_div_le (by linarith)
        _ ≤ 1 + δ := by linarith
  have hbL := hratio_bounds R0_vt_L R0_Lv R1_Lv hR0_vt_L hR0_Lv hR1_Lv
  have hb2L := hratio_bounds R0_vt_2L R0_2Lv R1_2Lv hR0_vt_2L hR0_2Lv hR1_2Lv
  rw [← heq_L] at hbL
  rw [← heq_2L] at hb2L
  set A_L : ℝ := 1 + ∑ k : κ, (μ k) ^ L
  set A_2L : ℝ := 1 + ∑ k : κ, (μ k) ^ (2 * L)
  have hAL_ge : 1 ≤ A_L := by
    dsimp only [A_L]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => pow_nonneg (hμ k).1 L]
  have hA2L_le_AL : A_2L ≤ A_L := by
    dsimp only [A_2L, A_L]
    have hsum : (∑ k : κ, (μ k) ^ (2 * L)) ≤ ∑ k : κ, (μ k) ^ L := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [two_mul, pow_add]
      have hpow_le : (μ k) ^ L ≤ 1 := pow_le_one₀ (hμ k).1 (hμ k).2
      have hpow_nn : 0 ≤ (μ k) ^ L := pow_nonneg (hμ k).1 L
      nlinarith
    linarith
  have haL_pos : 0 < a ^ L := pow_pos ha L
  have ha2L_eq : a ^ (2 * L) = a ^ L * a ^ L := by rw [two_mul, pow_add]
  have haL_ge : (1 - 2 * δ) / (1 + δ) ≤ a ^ L := by
    rw [div_le_iff₀ (by linarith : 0 < 1 + δ)]
    have hstep1 : a ^ L * (a ^ L * A_L) ≥ 1 - 2 * δ := by
      calc 1 - 2 * δ ≤ a ^ (2 * L) * A_2L := hb2L.1
        _ = a ^ L * (a ^ L * A_2L) := by rw [ha2L_eq]; ring
        _ ≤ a ^ L * (a ^ L * A_L) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA2L_le_AL haL_pos.le) haL_pos.le
    have hstep2 : a ^ L * (a ^ L * A_L) ≤ a ^ L * (1 + δ) :=
      mul_le_mul_of_nonneg_left hbL.2 haL_pos.le
    linarith
  have hAL_le : A_L ≤ (1 + δ) ^ 2 / (1 - 2 * δ) := by
    have h12d_pos : 0 < 1 - 2 * δ := by linarith
    have hprod_ge : ((1 - 2 * δ) / (1 + δ)) * A_L ≤ 1 + δ :=
      le_trans (mul_le_mul_of_nonneg_right haL_ge (by linarith)) hbL.2
    rw [le_div_iff₀ h12d_pos]
    have hmul := mul_le_mul_of_nonneg_right hprod_ge (by linarith : 0 ≤ 1 + δ)
    have hsimp : (1 - 2 * δ) / (1 + δ) * A_L * (1 + δ) = A_L * (1 - 2 * δ) := by
      field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]
    rw [hsimp] at hmul
    nlinarith
  have hsumL_le_10δ : (∑ k : κ, (μ k) ^ L) ≤ 10 * δ := by
    have h12d_pos : 0 < 1 - 2 * δ := by linarith
    have hsub : A_L - 1 ≤ 10 * δ := by
      have h1 : (1 + δ) ^ 2 / (1 - 2 * δ) - 1 ≤ 10 * δ := by
        rw [sub_le_iff_le_add, div_le_iff₀ h12d_pos]
        nlinarith
      linarith
    dsimp only [A_L] at hsub; linarith
  have hsumL_le_η : (∑ k : κ, (μ k) ^ L) ≤ η := by
    calc (∑ k : κ, (μ k) ^ L) ≤ 10 * δ := hsumL_le_10δ
      _ = (10 * η) * η := by rw [hδ_eq]; ring
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
      _ = η := one_mul _
  intro s hLs
  refine ⟨Finset.sum_nonneg fun k _ => pow_nonneg (hμ k).1 s, ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hL)
  have hp_nn : 0 ≤ (s : ℝ) / (L : ℝ) := div_nonneg (Nat.cast_nonneg s) hL_pos.le
  have hrpow_η : η ^ ((s : ℝ) / (L : ℝ)) = Real.exp (-(c / 2) * (s : ℝ)) := by
    dsimp only [η]
    rw [← Real.exp_mul]
    congr 1
    field_simp [ne_of_gt hL_pos]
  calc (∑ k : κ, (μ k) ^ s)
      ≤ (∑ k : κ, (μ k) ^ L) ^ ((s : ℝ) / (L : ℝ)) :=
        sec2_seam_sum_rpow_bound μ (fun k => (hμ k).1) hL hLs
    _ ≤ η ^ ((s : ℝ) / (L : ℝ)) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => pow_nonneg (hμ k).1 L) hsumL_le_η hp_nn
    _ = Real.exp (-(c / 2) * (s : ℝ)) := hrpow_η

/-- Auxiliary log bound near `1`: if `|x - 1| ≤ η` with `0 ≤ η ≤ 1 / 2`, then `0 < x` and
`|Real.log x| ≤ 2 * η`. -/
private lemma abs_log_le_two_mul_of_abs_sub_le {x η : ℝ} (hη : η ≤ 1 / 2) (hx : |x - 1| ≤ η) :
    0 < x ∧ |Real.log x| ≤ 2 * η := by
  have hx_ge : 1 - η ≤ x := by linarith [(abs_le.mp hx).1]
  have hx_le : x ≤ 1 + η := by linarith [(abs_le.mp hx).2]
  have hx_pos : 0 < x := by linarith
  have hη_nn : 0 ≤ η := le_trans (abs_nonneg _) hx
  refine ⟨hx_pos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hinv : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
    rw [Real.log_inv] at hinv
    have hsub : x⁻¹ - 1 ≤ 2 * η := by
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' hx_pos]
      nlinarith
    linarith
  · calc Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
      _ ≤ η := by linarith
      _ ≤ 2 * η := by linarith

/-- Step 3: Single spatial direction log-ratio doubling (`(w, v) → (2w, v)`).
Cancels the rotated-direction Perron eigenvalue `Λ` at `s = w, 2w` and directly eliminates the
original-direction Perron ratio `λ_{2w,v} / λ_{w,v}²` on `[L, w]` across `t ≤ w`. -/
theorem sec2_single_direction_log_doubling
    (c : ℝ) (hc : 0 < c) (L t w : ℕ) (hL : 1 ≤ L) (hLt : L ≤ t) (htw : t ≤ w)
    (hL_half : Real.exp (-c * (w : ℝ)) ≤ 1 / 2)
    (Z_w_t Z_2w_t Z_w_w Z_2w_w : ℝ)
    (R_w_t R_2w_t R_w_w R_2w_w : ℝ)
    (hR_w_t_pos : 0 < R_w_t) (hR_2w_t_pos : 0 < R_2w_t)
    (lam_w lam_2w : ℝ) (hlam_w : 0 < lam_w) (hlam_2w : 0 < lam_2w)
    (hZ_w_t : Z_w_t = lam_w ^ t * R_w_t)
    (hZ_2w_t : Z_2w_t = lam_2w ^ t * R_2w_t)
    (hZ_w_w : Z_w_w = lam_w ^ w * R_w_w)
    (hZ_2w_w : Z_2w_w = lam_2w ^ w * R_2w_w)
    (hR_w_w_near : |R_w_w - 1| ≤ Real.exp (-c * (w : ℝ)))
    (hR_2w_w_near : |R_2w_w - 1| ≤ Real.exp (-c * (w : ℝ)))
    (Λ_t Λ_w : ℝ) (hΛ_t : 0 < Λ_t) (hΛ_w : 0 < Λ_w)
    (A_t_w A_t_2w A_w_w A_w_2w : ℝ)
    (hrot_t_w : Z_w_t = Λ_t ^ w * A_t_w)
    (hrot_t_2w : Z_2w_t = Λ_t ^ (2 * w) * A_t_2w)
    (hrot_w_w : Z_w_w = Λ_w ^ w * A_w_w)
    (hrot_w_2w : Z_2w_w = Λ_w ^ (2 * w) * A_w_2w)
    (hA_t_w : 1 ≤ A_t_w ∧ A_t_w - 1 ≤ Real.exp (-(c / 2) * (w : ℝ)))
    (hA_t_2w : 1 ≤ A_t_2w ∧ A_t_2w - 1 ≤ Real.exp (-(c / 2) * (w : ℝ)))
    (hA_w_w : 1 ≤ A_w_w ∧ A_w_w - 1 ≤ Real.exp (-(c / 2) * (w : ℝ)))
    (hA_w_2w : 1 ≤ A_w_2w ∧ A_w_2w - 1 ≤ Real.exp (-(c / 2) * (w : ℝ))) :
    |Real.log R_2w_t - 2 * Real.log R_w_t| ≤ 10 * Real.exp (-(c / 2) * (w : ℝ)) := by
  have hlog_w_w := abs_log_le_two_mul_of_abs_sub_le hL_half hR_w_w_near
  have hlog_2w_w := abs_log_le_two_mul_of_abs_sub_le hL_half hR_2w_w_near
  set η_w : ℝ := Real.exp (-(c / 2) * (w : ℝ))
  have hexp_le : Real.exp (-c * (w : ℝ)) ≤ η_w :=
    Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) w])
  -- Rotated Perron cancellation: `|log Z(2w) - 2 log Z(w)| ≤ 2 η_w`
  have hseam_cancel : ∀ (Z1 Z2 Λ A1 A2 : ℝ), 0 < Λ →
      Z1 = Λ ^ w * A1 → Z2 = Λ ^ (2 * w) * A2 →
      (1 ≤ A1 ∧ A1 - 1 ≤ η_w) → (1 ≤ A2 ∧ A2 - 1 ≤ η_w) →
      |Real.log Z2 - 2 * Real.log Z1| ≤ 2 * η_w := by
    intro Z1 Z2 Λ A1 A2 hΛ hZ1 hZ2 hA1 hA2
    have hA1_pos : 0 < A1 := by linarith
    have hA2_pos : 0 < A2 := by linarith
    have hl1 := sec2_seam_log_bound A1 η_w hA1.1 hA1.2
    have hl2 := sec2_seam_log_bound A2 η_w hA2.1 hA2.2
    rw [hZ1, hZ2, Real.log_mul (pow_pos hΛ (2 * w)).ne' hA2_pos.ne',
      Real.log_mul (pow_pos hΛ w).ne' hA1_pos.ne', Real.log_pow, Real.log_pow]
    have hrew : ((2 * w : ℕ) : ℝ) * Real.log Λ + Real.log A2 -
        2 * ((w : ℝ) * Real.log Λ + Real.log A1) = Real.log A2 - 2 * Real.log A1 := by
      push_cast; ring
    rw [hrew]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hBt : |Real.log Z_2w_t - 2 * Real.log Z_w_t| ≤ 2 * η_w :=
    hseam_cancel Z_w_t Z_2w_t Λ_t A_t_w A_t_2w hΛ_t hrot_t_w hrot_t_2w hA_t_w hA_t_2w
  have hBw : |Real.log Z_2w_w - 2 * Real.log Z_w_w| ≤ 2 * η_w :=
    hseam_cancel Z_w_w Z_2w_w Λ_w A_w_w A_w_2w hΛ_w hrot_w_w hrot_w_2w hA_w_w hA_w_2w
  -- Original-direction log relation `D(s) + s * c_P = B(s)` at `s = t` and `s = w`
  set c_P : ℝ := Real.log lam_2w - 2 * Real.log lam_w
  have horig_t : (Real.log R_2w_t - 2 * Real.log R_w_t) + (t : ℝ) * c_P =
      Real.log Z_2w_t - 2 * Real.log Z_w_t := by
    rw [hZ_2w_t, hZ_w_t, Real.log_mul (pow_pos hlam_2w t).ne' hR_2w_t_pos.ne',
      Real.log_mul (pow_pos hlam_w t).ne' hR_w_t_pos.ne', Real.log_pow, Real.log_pow]
    dsimp only [c_P]; ring
  have horig_w : (Real.log R_2w_w - 2 * Real.log R_w_w) + (w : ℝ) * c_P =
      Real.log Z_2w_w - 2 * Real.log Z_w_w := by
    rw [hZ_2w_w, hZ_w_w, Real.log_mul (pow_pos hlam_2w w).ne' hlog_2w_w.1.ne',
      Real.log_mul (pow_pos hlam_w w).ne' hlog_w_w.1.ne', Real.log_pow, Real.log_pow]
    dsimp only [c_P]; ring
  have hDw : |Real.log R_2w_w - 2 * Real.log R_w_w| ≤ 6 * η_w := by
    calc |Real.log R_2w_w - 2 * Real.log R_w_w|
        = |Real.log R_2w_w + -(2 * Real.log R_w_w)| := by ring_nf
      _ ≤ |Real.log R_2w_w| + |-(2 * Real.log R_w_w)| := abs_add_le _ _
      _ = |Real.log R_2w_w| + 2 * |Real.log R_w_w| := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * Real.exp (-c * (w : ℝ)) + 2 * (2 * Real.exp (-c * (w : ℝ))) := by
          linarith [hlog_2w_w.2, hlog_w_w.2]
      _ ≤ 6 * η_w := by linarith
  -- Direct linear Perron-ratio elimination on `[L, w]` (uniform across `t < w` and `t = w`)
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_ne : (w : ℝ) ≠ 0 := ne_of_gt hw_pos
  have hcP_eq : c_P = ((Real.log Z_2w_w - 2 * Real.log Z_w_w) -
      (Real.log R_2w_w - 2 * Real.log R_w_w)) / (w : ℝ) := by
    field_simp [hw_ne]; linarith [horig_w]
  have hDt_eq : Real.log R_2w_t - 2 * Real.log R_w_t =
      (Real.log Z_2w_t - 2 * Real.log Z_w_t) +
      ((t : ℝ) / (w : ℝ)) * ((Real.log R_2w_w - 2 * Real.log R_w_w) -
        (Real.log Z_2w_w - 2 * Real.log Z_w_w)) := by
    rw [hcP_eq] at horig_t
    field_simp [hw_ne] at horig_t ⊢
    linarith
  have hfrac_nn : 0 ≤ (t : ℝ) / (w : ℝ) := div_nonneg (Nat.cast_nonneg t) hw_pos.le
  have hfrac_le : (t : ℝ) / (w : ℝ) ≤ 1 := (div_le_one hw_pos).mpr (Nat.cast_le.mpr htw)
  rw [hDt_eq]
  have hdiff : |(Real.log R_2w_w - 2 * Real.log R_w_w) - (Real.log Z_2w_w - 2 * Real.log Z_w_w)| ≤
      6 * η_w + 2 * η_w := by
    calc _ = |(Real.log R_2w_w - 2 * Real.log R_w_w) + -(Real.log Z_2w_w - 2 * Real.log Z_w_w)| := by ring_nf
      _ ≤ |Real.log R_2w_w - 2 * Real.log R_w_w| + |-(Real.log Z_2w_w - 2 * Real.log Z_w_w)| := abs_add_le _ _
      _ = |Real.log R_2w_w - 2 * Real.log R_w_w| + |Real.log Z_2w_w - 2 * Real.log Z_w_w| := by rw [abs_neg]
      _ ≤ 6 * η_w + 2 * η_w := add_le_add hDw hBw
  calc |(Real.log Z_2w_t - 2 * Real.log Z_w_t) +
          ((t : ℝ) / (w : ℝ)) * ((Real.log R_2w_w - 2 * Real.log R_w_w) -
            (Real.log Z_2w_w - 2 * Real.log Z_w_w))|
      ≤ |Real.log Z_2w_t - 2 * Real.log Z_w_t| +
        |((t : ℝ) / (w : ℝ)) * ((Real.log R_2w_w - 2 * Real.log R_w_w) -
          (Real.log Z_2w_w - 2 * Real.log Z_w_w))| := abs_add_le _ _
    _ = |Real.log Z_2w_t - 2 * Real.log Z_w_t| +
        ((t : ℝ) / (w : ℝ)) * |(Real.log R_2w_w - 2 * Real.log R_w_w) -
          (Real.log Z_2w_w - 2 * Real.log Z_w_w)| := by rw [abs_mul, abs_of_nonneg hfrac_nn]
    _ ≤ 2 * η_w + 1 * (6 * η_w + 2 * η_w) :=
        add_le_add hBt (mul_le_mul hfrac_le hdiff (abs_nonneg _) zero_le_one)
    _ = 10 * η_w := by ring

/-- Auxiliary exponential bound: for `0 ≤ x ≤ 1 / 2`, `Real.exp x - 1 ≤ 2 * x`. -/
private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h1x_pos : 0 < 1 - x := by linarith
  have hexp_le : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [show Real.exp x = (Real.exp (-x))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact inv_anti₀ h1x_pos h1
  have hinv_sub : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' h1x_pos]
    nlinarith
  linarith

/-- **Section 2.2 (Eq. (2.3) Twisted-Seam Doubling from Eq. (2.1) & Positive Rotated Seam Spectrum):**
Unconditional deduction of both untwisted (`R0`) and twisted (`R1`) Eq. (2.3) doubling bounds
`|R^ε_{2w, 2w}(t) - R^ε_{w, w}(t)⁴| ≤ 960 * exp(-(c / 2) * w)` for `L ≤ t ≤ w` directly from:
1. Original-direction Perron factorizations `Z^ε(u, v, s) = lam(u, v)^s * R^ε(u, v, s)` (same `lam` for `ε = 0, 1`);
2. Eq. (2.1) short-clock bound `0 ≤ R^0(u, v, s) - 1 ≤ exp(-c s)` and `|R^1(u, v, s) - 1| ≤ R^0(u, v, s) - 1`;
3. Spatial symmetry `R^ε(2w, w, t) = R^ε(w, 2w, t)`;
4. Rotated untwisted & twisted positive-spectrum seam factorizations at `s ∈ {L, 2L, w, 2w}`. -/
theorem sec2_twisted_seam_eq23
    (c : ℝ) (hc : 0 < c) (L t w : ℕ) (hL : 1 ≤ L) (hLt : L ≤ t) (htw : t ≤ w)
    (hL_large : Real.exp (-(c / 2) * (L : ℝ)) ≤ 1 / 60)
    (Z0 Z1 R0 R1 : ℕ → ℕ → ℕ → ℝ) (lam : ℕ → ℕ → ℝ)
    (hlam_pos : ∀ u v, L ≤ u → u ≤ 2 * w → L ≤ v → v ≤ 2 * w → 0 < lam u v)
    (hZ0_orig : ∀ u v s, L ≤ u → u ≤ 2 * w → L ≤ v → v ≤ 2 * w → L ≤ s → s ≤ 2 * w →
      Z0 u v s = (lam u v) ^ s * R0 u v s)
    (hZ1_orig : ∀ u v s, L ≤ u → u ≤ 2 * w → L ≤ v → v ≤ 2 * w → L ≤ s → s ≤ 2 * w →
      Z1 u v s = (lam u v) ^ s * R1 u v s)
    (hR0_eq21 : ∀ u v s, L ≤ u → u ≤ 2 * w → L ≤ v → v ≤ 2 * w → L ≤ s → s ≤ 2 * w →
      0 ≤ R0 u v s - 1 ∧ R0 u v s - 1 ≤ Real.exp (-c * (s : ℝ)))
    (hR1_dom : ∀ u v s, L ≤ u → u ≤ 2 * w → L ≤ v → v ≤ 2 * w → L ≤ s → s ≤ 2 * w →
      |R1 u v s - 1| ≤ R0 u v s - 1)
    (hsym0 : R0 (2 * w) w t = R0 w (2 * w) t)
    (hsym1 : R1 (2 * w) w t = R1 w (2 * w) t)
    (hrot0 : ∀ v s_t, (v = w ∨ v = 2 * w) → (s_t = t ∨ s_t = w) →
      ∃ Λ0 : ℝ, 0 < Λ0 ∧
        ∀ s ∈ ({L, 2 * L, w, 2 * w} : Finset ℕ), Z0 s v s_t = Λ0 ^ s * R0 v s_t s)
    (hrot1 : ∀ v s_t, (v = w ∨ v = 2 * w) → (s_t = t ∨ s_t = w) →
      ∃ (Λ1 : ℝ) (κ : Type) (_ : Fintype κ) (μ : κ → ℝ),
        0 < Λ1 ∧ (∀ k, 0 ≤ μ k ∧ μ k ≤ 1) ∧
        ∀ s ∈ ({L, 2 * L, w, 2 * w} : Finset ℕ),
          Z1 s v s_t = Λ1 ^ s * (1 + ∑ k : κ, (μ k) ^ s)) :
    |R0 (2 * w) (2 * w) t - R0 w w t ^ 4| ≤ 960 * Real.exp (-(c / 2) * (w : ℝ)) ∧
    |R1 (2 * w) (2 * w) t - R1 w w t ^ 4| ≤ 960 * Real.exp (-(c / 2) * (w : ℝ)) := by
  have hLw : L ≤ w := le_trans hLt htw
  have hL_10 : Real.exp (-(c / 2) * (L : ℝ)) ≤ 1 / 10 := by linarith
  have hexp_cL : Real.exp (-c * (L : ℝ)) ≤ 1 / 3600 := by
    have hsq : Real.exp (-c * (L : ℝ)) = Real.exp (-(c / 2) * (L : ℝ)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq]; nlinarith [Real.exp_pos (-(c / 2) * (L : ℝ))]
  have hexp_cw_le : Real.exp (-c * (w : ℝ)) ≤ Real.exp (-c * (L : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [Nat.cast_le (α := ℝ).mpr hLw])
  have hexp_cw_half : Real.exp (-c * (w : ℝ)) ≤ 1 / 2 := by linarith
  have hexp_half_w_le : Real.exp (-(c / 2) * (w : ℝ)) ≤ 1 / 60 :=
    le_trans (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_le (α := ℝ).mpr hLw])) hL_large
  -- Helper: bounds `0 < R0 ≤ 2` and `0 < R1 ≤ 2` everywhere on `[L, 2w]³`
  have hR0_pos_le : ∀ u v s, L ≤ u → u ≤ 2 * w → L ≤ v → v ≤ 2 * w → L ≤ s → s ≤ 2 * w →
      0 < R0 u v s ∧ R0 u v s ≤ 2 := fun u v s hu1 hu2 hv1 hv2 hs1 hs2 => by
    have h := hR0_eq21 u v s hu1 hu2 hv1 hv2 hs1 hs2
    have hes : Real.exp (-c * (s : ℝ)) ≤ Real.exp (-c * (L : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_le (α := ℝ).mpr hs1])
    exact ⟨by linarith, by linarith⟩
  have hR1_pos_le : ∀ u v s, L ≤ u → u ≤ 2 * w → L ≤ v → v ≤ 2 * w → L ≤ s → s ≤ 2 * w →
      0 < R1 u v s ∧ R1 u v s ≤ 2 := fun u v s hu1 hu2 hv1 hv2 hs1 hs2 => by
    have h0 := hR0_eq21 u v s hu1 hu2 hv1 hv2 hs1 hs2
    have h1 := hR1_dom u v s hu1 hu2 hv1 hv2 hs1 hs2
    have hes : Real.exp (-c * (s : ℝ)) ≤ Real.exp (-c * (L : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_le (α := ℝ).mpr hs1])
    exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
  -- Untwisted single-direction log doubling for `v ∈ {w, 2w}`
  have hdir0 : ∀ v : ℕ, (v = w ∨ v = 2 * w) →
      |Real.log (R0 (2 * w) v t) - 2 * Real.log (R0 w v t)| ≤ 10 * Real.exp (-(c / 2) * (w : ℝ)) := by
    intro v hv
    have hv1 : L ≤ v := by rcases hv with rfl | rfl <;> omega
    have hv2 : v ≤ 2 * w := by rcases hv with rfl | rfl <;> omega
    obtain ⟨Λ_t, hΛ_t, hΛ_t_eq⟩ := hrot0 v t hv (Or.inl rfl)
    obtain ⟨Λ_w, hΛ_w, hΛ_w_eq⟩ := hrot0 v w hv (Or.inr rfl)
    have hA_bound : ∀ s_t s, (s_t = t ∨ s_t = w) → (s = w ∨ s = 2 * w) →
        1 ≤ R0 v s_t s ∧ R0 v s_t s - 1 ≤ Real.exp (-(c / 2) * (w : ℝ)) := by
      intro s_t s hst hs
      have hst1 : L ≤ s_t := by rcases hst with rfl | rfl <;> omega
      have hst2 : s_t ≤ 2 * w := by rcases hst with rfl | rfl <;> omega
      have hs1 : L ≤ s := by rcases hs with rfl | rfl <;> omega
      have hs2 : s ≤ 2 * w := by rcases hs with rfl | rfl <;> omega
      have h := hR0_eq21 v s_t s hv1 hv2 hst1 hst2 hs1 hs2
      have hsw : w ≤ s := by rcases hs with rfl | rfl <;> omega
      have hexp : Real.exp (-c * (s : ℝ)) ≤ Real.exp (-(c / 2) * (w : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [Nat.cast_le (α := ℝ).mpr hsw, Nat.cast_nonneg (α := ℝ) w])
      exact ⟨by linarith, le_trans h.2 hexp⟩
    refine sec2_single_direction_log_doubling c hc L t w hL hLt htw hexp_cw_half
      (Z0 w v t) (Z0 (2 * w) v t) (Z0 w v w) (Z0 (2 * w) v w)
      (R0 w v t) (R0 (2 * w) v t) (R0 w v w) (R0 (2 * w) v w)
      (hR0_pos_le w v t hLw (by omega) hv1 hv2 hLt (by omega)).1
      (hR0_pos_le (2 * w) v t (by omega) le_rfl hv1 hv2 hLt (by omega)).1
      (lam w v) (lam (2 * w) v)
      (hlam_pos w v hLw (by omega) hv1 hv2)
      (hlam_pos (2 * w) v (by omega) le_rfl hv1 hv2)
      (hZ0_orig w v t hLw (by omega) hv1 hv2 hLt (by omega))
      (hZ0_orig (2 * w) v t (by omega) le_rfl hv1 hv2 hLt (by omega))
      (hZ0_orig w v w hLw (by omega) hv1 hv2 hLw (by omega))
      (hZ0_orig (2 * w) v w (by omega) le_rfl hv1 hv2 hLw (by omega))
      ?_ ?_ Λ_t Λ_w hΛ_t hΛ_w (R0 v t w) (R0 v t (2 * w)) (R0 v w w) (R0 v w (2 * w))
      (hΛ_t_eq w (by simp)) (hΛ_t_eq (2 * w) (by simp))
      (hΛ_w_eq w (by simp)) (hΛ_w_eq (2 * w) (by simp))
      (hA_bound t w (Or.inl rfl) (Or.inl rfl))
      (hA_bound t (2 * w) (Or.inl rfl) (Or.inr rfl))
      (hA_bound w w (Or.inr rfl) (Or.inl rfl))
      (hA_bound w (2 * w) (Or.inr rfl) (Or.inr rfl))
    · have h := hR0_eq21 w v w hLw (by omega) hv1 hv2 hLw (by omega)
      rw [abs_of_nonneg h.1]; exact h.2
    · have h := hR0_eq21 (2 * w) v w (by omega) le_rfl hv1 hv2 hLw (by omega)
      rw [abs_of_nonneg h.1]; exact h.2
  -- Twisted single-direction log doubling for `v ∈ {w, 2w}` (via Step 2 `sec2_seam_trace_exp_decay`)
  have hdir1 : ∀ v : ℕ, (v = w ∨ v = 2 * w) →
      |Real.log (R1 (2 * w) v t) - 2 * Real.log (R1 w v t)| ≤ 10 * Real.exp (-(c / 2) * (w : ℝ)) := by
    intro v hv
    have hv1 : L ≤ v := by rcases hv with rfl | rfl <;> omega
    have hv2 : v ≤ 2 * w := by rcases hv with rfl | rfl <;> omega
    -- Extract the rotated twisted trace bound at `s_t ∈ {t, w}`
    have hseam1 : ∀ s_t : ℕ, (s_t = t ∨ s_t = w) →
        ∃ (Λ1 A_w A_2w : ℝ), 0 < Λ1 ∧
          Z1 w v s_t = Λ1 ^ w * A_w ∧ Z1 (2 * w) v s_t = Λ1 ^ (2 * w) * A_2w ∧
          (1 ≤ A_w ∧ A_w - 1 ≤ Real.exp (-(c / 2) * (w : ℝ))) ∧
          (1 ≤ A_2w ∧ A_2w - 1 ≤ Real.exp (-(c / 2) * (w : ℝ))) := by
      intro s_t hst
      have hst1 : L ≤ s_t := by rcases hst with rfl | rfl <;> omega
      have hst2 : s_t ≤ 2 * w := by rcases hst with rfl | rfl <;> omega
      obtain ⟨Λ0, hΛ0, hΛ0_eq⟩ := hrot0 v s_t hv hst
      obtain ⟨Λ1, κ, hfin, μ, hΛ1, hμ, hΛ1_eq⟩ := hrot1 v s_t hv hst
      let : Fintype κ := hfin
      set a : ℝ := Λ1 / Λ0
      have ha_pos : 0 < a := div_pos hΛ1 hΛ0
      have hratio_eq : ∀ s : ℕ, s ∈ ({L, 2 * L} : Finset ℕ) →
          a ^ s * (1 + ∑ k : κ, (μ k) ^ s) = R0 v s_t s * (R1 s v s_t / R0 s v s_t) := by
        intro s hs_mem
        have hs1 : L ≤ s := by simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem; rcases hs_mem with rfl | rfl <;> omega
        have hs2 : s ≤ 2 * w := by simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem; rcases hs_mem with rfl | rfl <;> omega
        have hs_mem4 : s ∈ ({L, 2 * L, w, 2 * w} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem ⊢
          rcases hs_mem with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        have hZ1_rot := hΛ1_eq s hs_mem4
        have hZ0_rot := hΛ0_eq s hs_mem4
        have hZ1_or := hZ1_orig s v s_t hs1 hs2 hv1 hv2 hst1 hst2
        have hZ0_or := hZ0_orig s v s_t hs1 hs2 hv1 hv2 hst1 hst2
        have hlam_p : 0 < (lam s v) ^ s_t := pow_pos (hlam_pos s v hs1 hs2 hv1 hv2) s_t
        have hR0_sv_p : 0 < R0 s v s_t := (hR0_pos_le s v s_t hs1 hs2 hv1 hv2 hst1 hst2).1
        have hR0_vt_p : 0 < R0 v s_t s := (hR0_pos_le v s_t s hv1 hv2 hst1 hst2 hs1 hs2).1
        have hΛ0_p : 0 < Λ0 ^ s := pow_pos hΛ0 s
        have hZ1_div_Z0 : Z1 s v s_t / Z0 s v s_t = R1 s v s_t / R0 s v s_t := by
          rw [hZ1_or, hZ0_or]
          exact mul_div_mul_left _ _ hlam_p.ne'
        rw [← hZ1_div_Z0, hZ1_rot, hZ0_rot]
        dsimp only [a]
        rw [div_pow]
        field_simp [hΛ0_p.ne', hR0_vt_p.ne']
      have hR0_le_L : ∀ u1 u2 s1, L ≤ u1 → u1 ≤ 2 * w → L ≤ u2 → u2 ≤ 2 * w → L ≤ s1 → s1 ≤ 2 * w →
          0 ≤ R0 u1 u2 s1 - 1 ∧ R0 u1 u2 s1 - 1 ≤ Real.exp (-c * (L : ℝ)) := fun u1 u2 s1 a1 a2 b1 b2 c1 c2 => by
        have h := hR0_eq21 u1 u2 s1 a1 a2 b1 b2 c1 c2
        exact ⟨h.1, le_trans h.2 (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_le (α := ℝ).mpr c1]))⟩
      have hdecay := sec2_seam_trace_exp_decay c a hc ha_pos L hL hL_10 μ hμ
        (R0 v s_t L) (R0 v s_t (2 * L)) (R0 L v s_t) (R1 L v s_t) (R0 (2 * L) v s_t) (R1 (2 * L) v s_t)
        (hR0_le_L v s_t L hv1 hv2 hst1 hst2 le_rfl (by omega))
        (hR0_le_L v s_t (2 * L) hv1 hv2 hst1 hst2 (by omega) (by omega))
        (hR0_le_L L v s_t le_rfl (by omega) hv1 hv2 hst1 hst2)
        (hR1_dom L v s_t le_rfl (by omega) hv1 hv2 hst1 hst2)
        (hR0_le_L (2 * L) v s_t (by omega) (by omega) hv1 hv2 hst1 hst2)
        (hR1_dom (2 * L) v s_t (by omega) (by omega) hv1 hv2 hst1 hst2)
        (hratio_eq L (by simp)) (hratio_eq (2 * L) (by simp))
      have hdw := hdecay w hLw
      have hd2w := hdecay (2 * w) (by omega)
      have hexp2w : Real.exp (-(c / 2) * ((2 * w : ℕ) : ℝ)) ≤ Real.exp (-(c / 2) * (w : ℝ)) :=
        Real.exp_le_exp.mpr (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) w])
      refine ⟨Λ1, 1 + ∑ k : κ, (μ k) ^ w, 1 + ∑ k : κ, (μ k) ^ (2 * w), hΛ1,
        hΛ1_eq w (by simp), hΛ1_eq (2 * w) (by simp),
        ⟨by linarith [hdw.1], by linarith [hdw.2]⟩,
        ⟨by linarith [hd2w.1], by linarith [hd2w.2, hexp2w]⟩⟩
    obtain ⟨Λ_t, At_w, At_2w, hΛ_t, hrt_w, hrt_2w, hAt_w, hAt_2w⟩ := hseam1 t (Or.inl rfl)
    obtain ⟨Λ_w, Aw_w, Aw_2w, hΛ_w, hrw_w, hrw_2w, hAw_w, hAw_2w⟩ := hseam1 w (Or.inr rfl)
    refine sec2_single_direction_log_doubling c hc L t w hL hLt htw hexp_cw_half
      (Z1 w v t) (Z1 (2 * w) v t) (Z1 w v w) (Z1 (2 * w) v w)
      (R1 w v t) (R1 (2 * w) v t) (R1 w v w) (R1 (2 * w) v w)
      (hR1_pos_le w v t hLw (by omega) hv1 hv2 hLt (by omega)).1
      (hR1_pos_le (2 * w) v t (by omega) le_rfl hv1 hv2 hLt (by omega)).1
      (lam w v) (lam (2 * w) v)
      (hlam_pos w v hLw (by omega) hv1 hv2)
      (hlam_pos (2 * w) v (by omega) le_rfl hv1 hv2)
      (hZ1_orig w v t hLw (by omega) hv1 hv2 hLt (by omega))
      (hZ1_orig (2 * w) v t (by omega) le_rfl hv1 hv2 hLt (by omega))
      (hZ1_orig w v w hLw (by omega) hv1 hv2 hLw (by omega))
      (hZ1_orig (2 * w) v w (by omega) le_rfl hv1 hv2 hLw (by omega))
      ?_ ?_ Λ_t Λ_w hΛ_t hΛ_w At_w At_2w Aw_w Aw_2w
      hrt_w hrt_2w hrw_w hrw_2w hAt_w hAt_2w hAw_w hAw_2w
    · exact le_trans (hR1_dom w v w hLw (by omega) hv1 hv2 hLw (by omega))
        (hR0_eq21 w v w hLw (by omega) hv1 hv2 hLw (by omega)).2
    · exact le_trans (hR1_dom (2 * w) v w (by omega) le_rfl hv1 hv2 hLw (by omega))
        (hR0_eq21 (2 * w) v w (by omega) le_rfl hv1 hv2 hLw (by omega)).2
  -- Combine both spatial directions using symmetry + `sec2_square_trace_doubling`
  have hexp_bound : 16 * (Real.exp (3 * (10 * Real.exp (-(c / 2) * (w : ℝ)))) - 1) ≤
      960 * Real.exp (-(c / 2) * (w : ℝ)) := by
    have hx0 : 0 ≤ 3 * (10 * Real.exp (-(c / 2) * (w : ℝ))) := by positivity
    have hx1 : 3 * (10 * Real.exp (-(c / 2) * (w : ℝ))) ≤ 1 / 2 := by linarith
    have h := exp_sub_one_le_two_mul hx0 hx1
    linarith
  have h0_1 := hdir0 w (Or.inl rfl)
  have h0_2 := hdir0 (2 * w) (Or.inr rfl)
  rw [← hsym0] at h0_2
  have h1_1 := hdir1 w (Or.inl rfl)
  have h1_2 := hdir1 (2 * w) (Or.inr rfl)
  rw [← hsym1] at h1_2
  have hsq0 := sec2_square_trace_doubling (R0 w w t) (R0 (2 * w) w t) (R0 (2 * w) (2 * w) t)
    (10 * Real.exp (-(c / 2) * (w : ℝ)))
    (hR0_pos_le w w t hLw (by omega) hLw (by omega) hLt (by omega)).1
    (hR0_pos_le w w t hLw (by omega) hLw (by omega) hLt (by omega)).2
    (hR0_pos_le (2 * w) (2 * w) t (by omega) le_rfl (by omega) le_rfl hLt (by omega)).1
    (hR0_pos_le (2 * w) (2 * w) t (by omega) le_rfl (by omega) le_rfl hLt (by omega)).2
    (by positivity) h0_1 h0_2
  have hsq1 := sec2_square_trace_doubling (R1 w w t) (R1 (2 * w) w t) (R1 (2 * w) (2 * w) t)
    (10 * Real.exp (-(c / 2) * (w : ℝ)))
    (hR1_pos_le w w t hLw (by omega) hLw (by omega) hLt (by omega)).1
    (hR1_pos_le w w t hLw (by omega) hLw (by omega) hLt (by omega)).2
    (hR1_pos_le (2 * w) (2 * w) t (by omega) le_rfl (by omega) le_rfl hLt (by omega)).1
    (hR1_pos_le (2 * w) (2 * w) t (by omega) le_rfl (by omega) le_rfl hLt (by omega)).2
    (by positivity) h1_1 h1_2
  exact ⟨le_trans hsq0 hexp_bound, le_trans hsq1 hexp_bound⟩

/-- **Bridge to the trace doubling of Eq. (2.3):**
For any mesh-indexed family of finite-volume Ising partition functions on `[L j, 2^{j+1}]³`
matching `traceR0 (energy R j) t` and `traceR1 (parity R j) (energy R j) t` on squares
`(2^j, 2^j)` and `(2^{j+1}, 2^{j+1})`, with `L j → ∞`, `sec2_twisted_seam_eq23` directly
produces the `heq23_doubling` hypothesis of `sec2_derive_dyadic_odd_step`. -/
theorem sec2_derive_heq23_from_twisted_seam
    (ι : ℝ → ℕ → Type) [∀ R j, Fintype (ι R j)]
    (parity : ∀ R j, ι R j → SpinParity) (energy : ∀ R j, ι R j → ℝ)
    (L : ℕ → ℕ) (hL_pos : ∀ j, 1 ≤ L j) (hL_tendsto : Tendsto L atTop atTop)
    (c : ℝ) (hc : 0 < c)
    (hseam_family : ∃ J₀ : ℕ, ∀ j ≥ J₀, ∃ R₀ : ℝ, ∀ R ≥ R₀,
      let w := 2 ^ j
      ∃ (Z0 Z1 R0 R1 : ℕ → ℕ → ℕ → ℝ) (lam : ℕ → ℕ → ℝ),
        (∀ t ∈ Finset.Icc (L j) w,
          R0 w w t = traceR0 (energy R j) t ∧
          R0 (2 * w) (2 * w) t = traceR0 (energy R (j + 1)) t ∧
          R1 w w t = traceR1 (parity R j) (energy R j) t ∧
          R1 (2 * w) (2 * w) t = traceR1 (parity R (j + 1)) (energy R (j + 1)) t ∧
          R0 (2 * w) w t = R0 w (2 * w) t ∧
          R1 (2 * w) w t = R1 w (2 * w) t) ∧
        (∀ u v, L j ≤ u → u ≤ 2 * w → L j ≤ v → v ≤ 2 * w → 0 < lam u v) ∧
        (∀ u v s, L j ≤ u → u ≤ 2 * w → L j ≤ v → v ≤ 2 * w → L j ≤ s → s ≤ 2 * w →
          Z0 u v s = (lam u v) ^ s * R0 u v s ∧
          Z1 u v s = (lam u v) ^ s * R1 u v s ∧
          0 ≤ R0 u v s - 1 ∧ R0 u v s - 1 ≤ Real.exp (-c * (s : ℝ)) ∧
          |R1 u v s - 1| ≤ R0 u v s - 1) ∧
        (∀ t ∈ Finset.Icc (L j) w, ∀ v s_t, (v = w ∨ v = 2 * w) → (s_t = t ∨ s_t = w) →
          (∃ Λ0 : ℝ, 0 < Λ0 ∧
            ∀ s ∈ ({L j, 2 * L j, w, 2 * w} : Finset ℕ), Z0 s v s_t = Λ0 ^ s * R0 v s_t s) ∧
          (∃ (Λ1 : ℝ) (κ : Type) (_ : Fintype κ) (μ : κ → ℝ),
            0 < Λ1 ∧ (∀ k, 0 ≤ μ k ∧ μ k ≤ 1) ∧
            ∀ s ∈ ({L j, 2 * L j, w, 2 * w} : Finset ℕ),
              Z1 s v s_t = Λ1 ^ s * (1 + ∑ k : κ, (μ k) ^ s)))) :
    ∃ C_tr c' : ℝ, 0 ≤ C_tr ∧ 0 < c' ∧ ∃ J_t : ℕ, ∀ j ≥ J_t, ∃ R_t : ℝ, ∀ R ≥ R_t,
      ∀ t ∈ Finset.Icc (L j) (2 ^ j),
        |traceR0 (energy R (j + 1)) t - (traceR0 (energy R j) t) ^ 4| ≤
          C_tr * Real.exp (-c' * ((2 : ℝ) ^ j)) ∧
        |traceR1 (parity R (j + 1)) (energy R (j + 1)) t -
          (traceR1 (parity R j) (energy R j) t) ^ 4| ≤
          C_tr * Real.exp (-c' * ((2 : ℝ) ^ j)) := by
  obtain ⟨J₀, hfam⟩ := hseam_family
  -- Choose `J₁` so `Real.exp (-(c / 2) * L j) ≤ 1 / 60` for all `j ≥ J₁`
  have hL_ev : ∃ J₁ : ℕ, ∀ j ≥ J₁, Real.exp (-(c / 2) * (L j : ℝ)) ≤ 1 / 60 := by
    have hlim : Tendsto (fun j : ℕ => Real.exp (-(c / 2) * (L j : ℝ))) atTop (nhds 0) := by
      have hneg : Tendsto (fun j : ℕ => -(c / 2) * (L j : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith)
          (tendsto_natCast_atTop_atTop.comp hL_tendsto)
      exact Real.tendsto_exp_atBot.comp hneg
    have hev := hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 60))
    exact Filter.eventually_atTop.mp hev
  obtain ⟨J₁, hJ₁⟩ := hL_ev
  refine ⟨960, c / 2, by norm_num, by positivity, max J₀ J₁, fun j hj => ?_⟩
  obtain ⟨R₀, hR₀⟩ := hfam j (le_trans (le_max_left J₀ J₁) hj)
  refine ⟨R₀, fun R hR t ht => ?_⟩
  obtain ⟨Z0, Z1, R0, R1, lam, hmatch, hlam_p, hbox, hrot⟩ := hR₀ R hR
  have hmt := hmatch t ht
  have ht_mem := Finset.mem_Icc.mp ht
  have heq23 := sec2_twisted_seam_eq23 c hc (L j) t (2 ^ j) (hL_pos j) ht_mem.1 ht_mem.2
    (hJ₁ j (le_trans (le_max_right J₀ J₁) hj)) Z0 Z1 R0 R1 lam hlam_p
    (fun u v s a1 a2 b1 b2 c1 c2 => (hbox u v s a1 a2 b1 b2 c1 c2).1)
    (fun u v s a1 a2 b1 b2 c1 c2 => (hbox u v s a1 a2 b1 b2 c1 c2).2.1)
    (fun u v s a1 a2 b1 b2 c1 c2 => ⟨(hbox u v s a1 a2 b1 b2 c1 c2).2.2.1, (hbox u v s a1 a2 b1 b2 c1 c2).2.2.2.1⟩)
    (fun u v s a1 a2 b1 b2 c1 c2 => (hbox u v s a1 a2 b1 b2 c1 c2).2.2.2.2)
    hmt.2.2.2.2.1 hmt.2.2.2.2.2
    (fun v s_t hv hst => (hrot t ht v s_t hv hst).1)
    (fun v s_t hv hst => (hrot t ht v s_t hv hst).2)
  rw [hmt.1, hmt.2.1, hmt.2.2.1, hmt.2.2.2.1] at heq23
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using heq23

/-- **Combined Bridge to the Short-Time Trace Bound (`M_R0 = 2`) and `heq23_doubling`:**
When `L j ≤ K * j + K` (`hL_lin`) and `L j → ∞` (`hL_tendsto`), eventually `L j ≤ 2 ^ j` (so
`Finset.Icc (L j) (2 ^ j)` is nonempty) and the same `hseam_family` box at `t = L j` directly
supplies `traceR0 (energy R j) (L j) ≤ 2` (`hshort_trace` with `M_R0 = 2`) alongside `heq23_doubling`. -/
theorem sec2_derive_hshort_trace_and_heq23_from_twisted_seam
    (ι : ℝ → ℕ → Type) [∀ R j, Fintype (ι R j)]
    (parity : ∀ R j, ι R j → SpinParity) (energy : ∀ R j, ι R j → ℝ)
    (L : ℕ → ℕ) (hL_pos : ∀ j, 1 ≤ L j)
    (hL_lin : ∃ K : ℕ, ∀ j, L j ≤ K * j + K)
    (hL_tendsto : Tendsto L atTop atTop)
    (c : ℝ) (hc : 0 < c)
    (hseam_family : ∃ J₀ : ℕ, ∀ j ≥ J₀, ∃ R₀ : ℝ, ∀ R ≥ R₀,
      let w := 2 ^ j
      ∃ (Z0 Z1 R0 R1 : ℕ → ℕ → ℕ → ℝ) (lam : ℕ → ℕ → ℝ),
        (∀ t ∈ Finset.Icc (L j) w,
          R0 w w t = traceR0 (energy R j) t ∧
          R0 (2 * w) (2 * w) t = traceR0 (energy R (j + 1)) t ∧
          R1 w w t = traceR1 (parity R j) (energy R j) t ∧
          R1 (2 * w) (2 * w) t = traceR1 (parity R (j + 1)) (energy R (j + 1)) t ∧
          R0 (2 * w) w t = R0 w (2 * w) t ∧
          R1 (2 * w) w t = R1 w (2 * w) t) ∧
        (∀ u v, L j ≤ u → u ≤ 2 * w → L j ≤ v → v ≤ 2 * w → 0 < lam u v) ∧
        (∀ u v s, L j ≤ u → u ≤ 2 * w → L j ≤ v → v ≤ 2 * w → L j ≤ s → s ≤ 2 * w →
          Z0 u v s = (lam u v) ^ s * R0 u v s ∧
          Z1 u v s = (lam u v) ^ s * R1 u v s ∧
          0 ≤ R0 u v s - 1 ∧ R0 u v s - 1 ≤ Real.exp (-c * (s : ℝ)) ∧
          |R1 u v s - 1| ≤ R0 u v s - 1) ∧
        (∀ t ∈ Finset.Icc (L j) w, ∀ v s_t, (v = w ∨ v = 2 * w) → (s_t = t ∨ s_t = w) →
          (∃ Λ0 : ℝ, 0 < Λ0 ∧
            ∀ s ∈ ({L j, 2 * L j, w, 2 * w} : Finset ℕ), Z0 s v s_t = Λ0 ^ s * R0 v s_t s) ∧
          (∃ (Λ1 : ℝ) (κ : Type) (_ : Fintype κ) (μ : κ → ℝ),
            0 < Λ1 ∧ (∀ k, 0 ≤ μ k ∧ μ k ≤ 1) ∧
            ∀ s ∈ ({L j, 2 * L j, w, 2 * w} : Finset ℕ),
              Z1 s v s_t = Λ1 ^ s * (1 + ∑ k : κ, (μ k) ^ s)))) :
    (∃ M_R0 : ℝ, 1 ≤ M_R0 ∧ ∃ J_s : ℕ, ∀ j ≥ J_s, ∃ R_s : ℝ, ∀ R ≥ R_s,
      traceR0 (energy R j) (L j) ≤ M_R0) ∧
    (∃ C_tr c' : ℝ, 0 ≤ C_tr ∧ 0 < c' ∧ ∃ J_t : ℕ, ∀ j ≥ J_t, ∃ R_t : ℝ, ∀ R ≥ R_t,
      ∀ t ∈ Finset.Icc (L j) (2 ^ j),
        |traceR0 (energy R (j + 1)) t - (traceR0 (energy R j) t) ^ 4| ≤
          C_tr * Real.exp (-c' * ((2 : ℝ) ^ j)) ∧
        |traceR1 (parity R (j + 1)) (energy R (j + 1)) t -
          (traceR1 (parity R j) (energy R j) t) ^ 4| ≤
          C_tr * Real.exp (-c' * ((2 : ℝ) ^ j))) := by
  refine ⟨?_, sec2_derive_heq23_from_twisted_seam ι parity energy L hL_pos hL_tendsto c hc hseam_family⟩
  obtain ⟨K, hK⟩ := hL_lin
  obtain ⟨J₀, hfam⟩ := hseam_family
  -- Eventually `L j ≤ 2 ^ j` since `L j ≤ K * j + K` and `2 ^ j` grows quadratically faster
  have hL_le_pow : ∃ J_p : ℕ, ∀ j ≥ J_p, L j ≤ 2 ^ j := by
    have hpow_ge : ∀ j : ℕ, j ^ 2 ≤ 2 ^ (j + 4) := by
      intro j
      induction j with
      | zero => norm_num
      | succ n ih =>
        have hstep : 2 ^ (n + 1 + 4) = 2 * 2 ^ (n + 4) := by rw [show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ']
        rw [hstep]
        have hlin : 2 * n + 1 ≤ n ^ 2 + 16 := by
          rcases n with _ | _ | n' <;> nlinarith
        have h16 : 16 ≤ 2 ^ (n + 4) := by
          have : 2 ^ 4 ≤ 2 ^ (n + 4) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        nlinarith
    refine ⟨max (2 * K + 8) 16, fun j hj => ?_⟩
    have hj1 : 2 * K + 8 ≤ j := le_trans (le_max_left _ _) hj
    have hj2 : 16 ≤ j := le_trans (le_max_right _ _) hj
    have hsub : (j - 4) ^ 2 ≤ 2 ^ j := by
      have h := hpow_ge (j - 4)
      rwa [show j - 4 + 4 = j by omega] at h
    have hquad : K * j + K ≤ (j - 4) ^ 2 := by
      set m := j - 4
      have hj_eq : j = m + 4 := by omega
      have hm1 : 2 * K + 4 ≤ m := by omega
      have hm2 : 12 ≤ m := by omega
      rw [hj_eq]
      nlinarith
    exact le_trans (hK j) (le_trans hquad hsub)
  obtain ⟨J_p, hJp⟩ := hL_le_pow
  refine ⟨2, by norm_num, max J₀ J_p, fun j hj => ?_⟩
  obtain ⟨R₀, hR₀⟩ := hfam j (le_trans (le_max_left J₀ J_p) hj)
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨Z0, Z1, R0, R1, lam, hmatch, _, hbox, _⟩ := hR₀ R hR
  have hLw : L j ≤ 2 ^ j := hJp j (le_trans (le_max_right J₀ J_p) hj)
  have hmem : L j ∈ Finset.Icc (L j) (2 ^ j) := Finset.mem_Icc.mpr ⟨le_rfl, hLw⟩
  have hmt := (hmatch (L j) hmem).1
  have hb := (hbox (2 ^ j) (2 ^ j) (L j) hLw (by omega) hLw (by omega) le_rfl (by omega)).2.2.2.1
  have hexp_le1 : Real.exp (-c * (L j : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (L j)])
  linarith

end

end IsingNontrivialScattering.Proofs
