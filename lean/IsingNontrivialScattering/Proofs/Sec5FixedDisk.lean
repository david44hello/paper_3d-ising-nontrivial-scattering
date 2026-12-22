-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec5PairSpectralJoin
import IsingNontrivialScattering.Proofs.Sec5Laplace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open MeasureTheory Filter Topology Metric Set

private lemma norm2_nonneg (y : Vec2) : 0 ≤ norm2 y :=
  Real.sqrt_nonneg _

private lemma fd_WNorm_nonneg {S : FixedDiskSystem} {SL : SourceSlabLimit S.fourCurrent.source}
    (PS : PairSpectralLimit S SL) (s : ℝ) (y : Vec2) : 0 ≤ PS.WNorm s y :=
  Real.sqrt_nonneg _

private lemma sec5_W_decay (S : FixedDiskSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (TF : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) :
    ∃ C_W c_W : ℝ, 0 < C_W ∧ 0 < c_W ∧
      ∀ s : ℝ, ∀ y : Vec2, PS.WNorm s y ≤ C_W * Real.exp (-c_W * (|s| + norm2 y)) := by
  obtain ⟨-, hW_nonneg, htime, hspace, -⟩ :=
    sec5_derive_fixedDisk_bounds_from_pairSpectral S E TF SL PS
  exact sec5_W_decay_scalar S.m S.B S.M S.hm_pos S.hB_lower S.hB_upper PS.WNorm hW_nonneg
    htime hspace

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
private lemma sec5_DT_decay_of_bounds (S : FixedDiskSystem)
    (WNorm : ℝ → Vec2 → ℝ) (hWNorm_nn : ∀ s y, 0 ≤ WNorm s y)
    (hDT_diam : ∀ ρ : ℝ, 0 < ρ → ρ < S.m → ∃ C_ρ : ℝ, 0 < C_ρ ∧ ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
      (∫ P : Vec2, ‖S.d_T T P s y s' y'‖ ∂S.μ_R) ≤
        C_ρ * Real.exp (-(2 * S.m - ρ) * max (T + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) +
        C_ρ * WNorm s y * WNorm s' y' * Real.exp (-2 * S.m * T))
    (hDT_high : ∃ C_B : ℝ, 0 < C_B ∧ ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
      (∫ P : Vec2, ‖S.d_T T P s y s' y'‖ ∂S.μ_R) ≤ C_B * Real.exp (-S.B * (T - (|s| + |s'|) / 2)))
    (C_W c_W : ℝ) (hCW_pos : 0 < C_W) (hcW_pos : 0 < c_W)
    (hW : ∀ s : ℝ, ∀ y : Vec2, WNorm s y ≤ C_W * Real.exp (-c_W * (|s| + norm2 y))) :
    ∃ C_D ε : ℝ, 0 < C_D ∧ 0 < ε ∧
      ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
        S.DT_TV T s y s' y' ≤
          C_D * Real.exp (-(2 * S.m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y')) := by
  have hm : 0 < S.m := S.hm_pos
  have hB_pos : 0 < S.B := by linarith [S.hB_lower]
  obtain ⟨C_B, hCB_pos, hhigh⟩ := hDT_high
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
  obtain ⟨C_ρ, hCρ_pos, hdiam⟩ := hDT_diam ρ hρ_pos hρ_lt_m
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
    have hWprod : WNorm s y * WNorm s' y' * Real.exp (-2 * S.m * T) ≤
        C_W ^ 2 * Real.exp (-(2 * S.m + ε) * T - ε * (Ssum + Ysum)) := by
      have hmul : WNorm s y * WNorm s' y' ≤
          (C_W * Real.exp (-c_W * (|s| + norm2 y))) *
            (C_W * Real.exp (-c_W * (|s'| + norm2 y'))) :=
        mul_le_mul (hW s y) (hW s' y') (hWNorm_nn s' y') (by positivity)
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
      calc WNorm s y * WNorm s' y' * Real.exp (-2 * S.m * T)
          ≤ (C_W * Real.exp (-c_W * (|s| + norm2 y))) *
              (C_W * Real.exp (-c_W * (|s'| + norm2 y'))) * Real.exp (-2 * S.m * T) :=
            mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        _ = C_W ^ 2 * Real.exp (-2 * S.m * T - c_W * (Ssum + Ysum)) := hcomb
        _ ≤ C_W ^ 2 * Real.exp (-(2 * S.m + ε) * T - ε * (Ssum + Ysum)) := by gcongr
    calc S.DT_TV T s y s' y'
        ≤ C_ρ * Real.exp (-(2 * S.m - ρ) * max (T + Ssum / 2) (Ysum / 2)) +
            C_ρ * (WNorm s y * WNorm s' y' * Real.exp (-2 * S.m * T)) := by
          change (∫ P : Vec2, ‖S.d_T T P s y s' y'‖ ∂S.μ_R) ≤ _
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

/-- Two-regime reflection-depth decay of `PS.WNorm` and the resulting exponential total-variation
decay of `S.d_T`, derived from the joint spectral representation. -/
theorem sec5_two_regime_decay (S : FixedDiskSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (T : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) :
    (∃ C_W c_W : ℝ, 0 < C_W ∧ 0 < c_W ∧
      ∀ s : ℝ, ∀ y : Vec2, PS.WNorm s y ≤ C_W * Real.exp (-c_W * (|s| + norm2 y))) ∧
    (∃ C_D ε : ℝ, 0 < C_D ∧ 0 < ε ∧
      ∀ T_t s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T_t →
        S.DT_TV T_t s y s' y' ≤
          C_D * Real.exp (-(2 * S.m + ε) * T_t - ε * (|s| + |s'| + norm2 y + norm2 y'))) := by
  obtain ⟨C_W, c_W, hCW_pos, hcW_pos, hWb⟩ := sec5_W_decay S E T SL PS
  obtain ⟨-, hW_nn, -, -, -, hDT_diam, hDT_high, -⟩ :=
    sec5_derive_fixedDisk_bounds_from_pairSpectral S E T SL PS
  exact ⟨⟨C_W, c_W, hCW_pos, hcW_pos, hWb⟩,
    sec5_DT_decay_of_bounds S PS.WNorm hW_nn hDT_diam hDT_high C_W c_W hCW_pos hcW_pos hWb⟩

/-! ### Measure-Valued Proposition 5.1 Helpers: Integrability, Phase CLMs, Joint Fréchet Holomorphy -/

private lemma fd_integrable_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : ℝ => Real.exp (-α * |x|)) := by
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-α * |x|)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).congr_fun
      (fun x hx => by dsimp only; rw [abs_of_pos hx]) measurableSet_Ioi
  have hIio : IntegrableOn (fun x : ℝ => Real.exp (-α * |x|)) (Iio (0 : ℝ)) := by
    have hneg := hIoi.comp_neg
    rw [show -Ioi (0 : ℝ) = Iio (0 : ℝ) by ext x; simp] at hneg
    exact hneg.congr_fun (fun x _ => by simp [abs_neg]) measurableSet_Iio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact (hIio.congr_set_ae Iio_ae_eq_Iic.symm).union hIoi

private lemma fd_integrable_exp_neg_mul_norm2 {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : Vec2 => Real.exp (-α * norm2 y)) := by
  have h1 := fd_integrable_exp_neg_mul_abs (half_pos hα)
  refine (h1.mul_prod h1).mono' (Continuous.aestronglyMeasurable (by unfold norm2 normSq2 dot2; fun_prop)) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1y : |y.1| ≤ norm2 y := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have h2y : |y.2| ≤ norm2 y := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  nlinarith

private lemma fd_integrable_abs_mul_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : ℝ => |x| * Real.exp (-α * |x|)) := by
  refine ((fd_integrable_exp_neg_mul_abs (half_pos hα)).const_mul (2 / α)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : (α / 2) * |x| ≤ Real.exp ((α / 2) * |x|) := by linarith [Real.add_one_le_exp ((α / 2) * |x|)]
  have hx_le : |x| ≤ (2 / α) * Real.exp ((α / 2) * |x|) := by
    have h1 := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 / α by positivity)
    have h2 : (2 / α) * ((α / 2) * |x|) = |x| := by field_simp [ne_of_gt hα]
    linarith
  calc |x| * Real.exp (-α * |x|)
      ≤ ((2 / α) * Real.exp ((α / 2) * |x|)) * Real.exp (-α * |x|) :=
        mul_le_mul_of_nonneg_right hx_le (Real.exp_pos _).le
    _ = (2 / α) * (Real.exp ((α / 2) * |x|) * Real.exp (-α * |x|)) := by ring
    _ = (2 / α) * Real.exp (-(α / 2) * |x|) := by rw [← Real.exp_add]; congr 2; ring

private lemma fd_integrable_norm2_mul_exp_neg_mul_norm2 {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : Vec2 => norm2 y * Real.exp (-α * norm2 y)) := by
  refine ((fd_integrable_exp_neg_mul_norm2 (half_pos hα)).const_mul (2 / α)).mono'
    (Continuous.aestronglyMeasurable (by unfold norm2 normSq2 dot2; fun_prop)) ?_
  filter_upwards with y
  have hy0 : 0 ≤ norm2 y := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg hy0 (Real.exp_pos _).le)]
  have hexp : (α / 2) * norm2 y ≤ Real.exp ((α / 2) * norm2 y) := by
    linarith [Real.add_one_le_exp ((α / 2) * norm2 y)]
  have hy_le : norm2 y ≤ (2 / α) * Real.exp ((α / 2) * norm2 y) := by
    have h1 := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 / α by positivity)
    have h2 : (2 / α) * ((α / 2) * norm2 y) = norm2 y := by field_simp [ne_of_gt hα]
    linarith
  calc norm2 y * Real.exp (-α * norm2 y)
      ≤ ((2 / α) * Real.exp ((α / 2) * norm2 y)) * Real.exp (-α * norm2 y) :=
        mul_le_mul_of_nonneg_right hy_le (Real.exp_pos _).le
    _ = (2 / α) * (Real.exp ((α / 2) * norm2 y) * Real.exp (-α * norm2 y)) := by ring
    _ = (2 / α) * Real.exp (-(α / 2) * norm2 y) := by rw [← Real.exp_add]; congr 2; ring

private lemma fd_norm_cexp_I_cdot2_le (k : CVec2) (y : Vec2) :
    ‖Complex.exp (Complex.I * cdot2 k (ofRealVec2 y))‖ ≤ Real.exp (imNorm2 k * norm2 y) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : (Complex.I * cdot2 k (ofRealVec2 y)).re = -(k.1.im * y.1 + k.2.im * y.2) := by
    unfold cdot2 ofRealVec2; simp [Complex.mul_re, Complex.add_re]
  rw [hre]
  have hcs_sq : (-(k.1.im * y.1 + k.2.im * y.2)) ^ 2 ≤ normSq2 (k.1.im, k.2.im) * normSq2 y := by
    unfold normSq2 dot2; nlinarith [sq_nonneg (k.1.im * y.2 - k.2.im * y.1)]
  unfold imNorm2 norm2
  rw [← Real.sqrt_mul (by unfold normSq2 dot2; nlinarith)]
  exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs_sq)

private lemma fd_norm_cexp_neg_I_cdot2_le (k' : CVec2) (y' : Vec2) :
    ‖Complex.exp (-(Complex.I * cdot2 k' (ofRealVec2 y')))‖ ≤ Real.exp (imNorm2 k' * norm2 y') := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : (-(Complex.I * cdot2 k' (ofRealVec2 y'))).re = k'.1.im * y'.1 + k'.2.im * y'.2 := by
    unfold cdot2 ofRealVec2; simp [Complex.mul_re, Complex.add_re]
  rw [hre]
  have hcs_sq : (k'.1.im * y'.1 + k'.2.im * y'.2) ^ 2 ≤ normSq2 (k'.1.im, k'.2.im) * normSq2 y' := by
    unfold normSq2 dot2; nlinarith [sq_nonneg (k'.1.im * y'.2 - k'.2.im * y'.1)]
  unfold imNorm2 norm2
  rw [← Real.sqrt_mul (by unfold normSq2 dot2; nlinarith)]
  exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs_sq)

private noncomputable def fd_phaseCLM3 (p : ℝ × Vec2 × Vec2) : (ℂ × CVec2 × CVec2) →L[ℂ] ℂ :=
  ((p.1 : ℂ) • ContinuousLinearMap.fst ℂ ℂ (CVec2 × CVec2)) +
  ((Complex.I * (p.2.1.1 : ℂ)) •
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp ((ContinuousLinearMap.fst ℂ CVec2 CVec2).comp
      (ContinuousLinearMap.snd ℂ ℂ (CVec2 × CVec2))))) +
  ((Complex.I * (p.2.1.2 : ℂ)) •
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp ((ContinuousLinearMap.fst ℂ CVec2 CVec2).comp
      (ContinuousLinearMap.snd ℂ ℂ (CVec2 × CVec2))))) -
  ((Complex.I * (p.2.2.1 : ℂ)) •
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp ((ContinuousLinearMap.snd ℂ CVec2 CVec2).comp
      (ContinuousLinearMap.snd ℂ ℂ (CVec2 × CVec2))))) -
  ((Complex.I * (p.2.2.2 : ℂ)) •
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp ((ContinuousLinearMap.snd ℂ CVec2 CVec2).comp
      (ContinuousLinearMap.snd ℂ ℂ (CVec2 × CVec2)))))

private noncomputable def fd_phaseCLM2 (p : Vec2 × Vec2) : (CVec2 × CVec2) →L[ℂ] ℂ :=
  ((Complex.I * (p.1.1 : ℂ)) • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))) +
  ((Complex.I * (p.1.2 : ℂ)) • ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))) -
  ((Complex.I * (p.2.1 : ℂ)) • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2))) -
  ((Complex.I * (p.2.2 : ℂ)) • ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2)))

private lemma fd_phaseCLM3_apply (p : ℝ × Vec2 × Vec2) (w : ℂ × CVec2 × CVec2) :
    fd_phaseCLM3 p w = w.1 * (p.1 : ℂ) + Complex.I * cdot2 w.2.1 (ofRealVec2 p.2.1) -
      Complex.I * cdot2 w.2.2 (ofRealVec2 p.2.2) := by
  change (p.1 : ℂ) * w.1 + (Complex.I * (p.2.1.1 : ℂ)) * w.2.1.1 +
      (Complex.I * (p.2.1.2 : ℂ)) * w.2.1.2 - (Complex.I * (p.2.2.1 : ℂ)) * w.2.2.1 -
      (Complex.I * (p.2.2.2 : ℂ)) * w.2.2.2 = _
  unfold cdot2 ofRealVec2; ring

private lemma fd_phaseCLM2_apply (p : Vec2 × Vec2) (w : CVec2 × CVec2) :
    fd_phaseCLM2 p w = Complex.I * cdot2 w.1 (ofRealVec2 p.1) - Complex.I * cdot2 w.2 (ofRealVec2 p.2) := by
  change (Complex.I * (p.1.1 : ℂ)) * w.1.1 + (Complex.I * (p.1.2 : ℂ)) * w.1.2 -
      (Complex.I * (p.2.1 : ℂ)) * w.2.1 - (Complex.I * (p.2.2 : ℂ)) * w.2.2 = _
  unfold cdot2 ofRealVec2; ring

private lemma fd_norm_phaseCLM3_le (p : ℝ × Vec2 × Vec2) :
    ‖fd_phaseCLM3 p‖ ≤ |p.1| + 2 * norm2 p.2.1 + 2 * norm2 p.2.2 := by
  have hnn : 0 ≤ |p.1| + 2 * norm2 p.2.1 + 2 * norm2 p.2.2 := by
    have h1 : 0 ≤ norm2 p.2.1 := Real.sqrt_nonneg _
    have h2 : 0 ≤ norm2 p.2.2 := Real.sqrt_nonneg _
    linarith [abs_nonneg p.1]
  refine ContinuousLinearMap.opNorm_le_bound _ hnn (fun w => ?_)
  rw [fd_phaseCLM3_apply]
  have hw1 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  have hw21 : ‖w.2.1.1‖ ≤ ‖w‖ := le_trans (norm_fst_le _) (le_trans (norm_fst_le _) (norm_snd_le w))
  have hw22 : ‖w.2.1.2‖ ≤ ‖w‖ := le_trans (norm_snd_le _) (le_trans (norm_fst_le _) (norm_snd_le w))
  have hw31 : ‖w.2.2.1‖ ≤ ‖w‖ := le_trans (norm_fst_le _) (le_trans (norm_snd_le _) (norm_snd_le w))
  have hw32 : ‖w.2.2.2‖ ≤ ‖w‖ := le_trans (norm_snd_le _) (le_trans (norm_snd_le _) (norm_snd_le w))
  have hy1 : |p.2.1.1| ≤ norm2 p.2.1 := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hy2 : |p.2.1.2| ≤ norm2 p.2.1 := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hy'1 : |p.2.2.1| ≤ norm2 p.2.2 := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hy'2 : |p.2.2.2| ≤ norm2 p.2.2 := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hrew : w.1 * (p.1 : ℂ) + Complex.I * cdot2 w.2.1 (ofRealVec2 p.2.1) -
      Complex.I * cdot2 w.2.2 (ofRealVec2 p.2.2) =
      w.1 * (p.1 : ℂ) + Complex.I * (w.2.1.1 * (p.2.1.1 : ℂ)) + Complex.I * (w.2.1.2 * (p.2.1.2 : ℂ)) -
      Complex.I * (w.2.2.1 * (p.2.2.1 : ℂ)) - Complex.I * (w.2.2.2 * (p.2.2.2 : ℂ)) := by
    unfold cdot2 ofRealVec2; ring
  rw [hrew]
  have htri : ‖w.1 * (p.1 : ℂ) + Complex.I * (w.2.1.1 * (p.2.1.1 : ℂ)) +
      Complex.I * (w.2.1.2 * (p.2.1.2 : ℂ)) - Complex.I * (w.2.2.1 * (p.2.2.1 : ℂ)) -
      Complex.I * (w.2.2.2 * (p.2.2.2 : ℂ))‖ ≤
      ‖w.1‖ * |p.1| + ‖w.2.1.1‖ * |p.2.1.1| + ‖w.2.1.2‖ * |p.2.1.2| +
      ‖w.2.2.1‖ * |p.2.2.1| + ‖w.2.2.2‖ * |p.2.2.2| := by
    have h1 := norm_sub_le (w.1 * (p.1 : ℂ) + Complex.I * (w.2.1.1 * (p.2.1.1 : ℂ)) +
      Complex.I * (w.2.1.2 * (p.2.1.2 : ℂ)) - Complex.I * (w.2.2.1 * (p.2.2.1 : ℂ)))
      (Complex.I * (w.2.2.2 * (p.2.2.2 : ℂ)))
    have h2 := norm_sub_le (w.1 * (p.1 : ℂ) + Complex.I * (w.2.1.1 * (p.2.1.1 : ℂ)) +
      Complex.I * (w.2.1.2 * (p.2.1.2 : ℂ))) (Complex.I * (w.2.2.1 * (p.2.2.1 : ℂ)))
    have h3 := norm_add_le (w.1 * (p.1 : ℂ) + Complex.I * (w.2.1.1 * (p.2.1.1 : ℂ)))
      (Complex.I * (w.2.1.2 * (p.2.1.2 : ℂ)))
    have h4 := norm_add_le (w.1 * (p.1 : ℂ)) (Complex.I * (w.2.1.1 * (p.2.1.1 : ℂ)))
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1 h2 h3 h4
    linarith
  have hle1 : ‖w.1‖ * |p.1| ≤ ‖w‖ * |p.1| := mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
  have hle2 : ‖w.2.1.1‖ * |p.2.1.1| ≤ ‖w‖ * norm2 p.2.1 :=
    mul_le_mul hw21 hy1 (abs_nonneg _) (norm_nonneg _)
  have hle3 : ‖w.2.1.2‖ * |p.2.1.2| ≤ ‖w‖ * norm2 p.2.1 :=
    mul_le_mul hw22 hy2 (abs_nonneg _) (norm_nonneg _)
  have hle4 : ‖w.2.2.1‖ * |p.2.2.1| ≤ ‖w‖ * norm2 p.2.2 :=
    mul_le_mul hw31 hy'1 (abs_nonneg _) (norm_nonneg _)
  have hle5 : ‖w.2.2.2‖ * |p.2.2.2| ≤ ‖w‖ * norm2 p.2.2 :=
    mul_le_mul hw32 hy'2 (abs_nonneg _) (norm_nonneg _)
  linarith

private lemma fd_norm_phaseCLM2_le (p : Vec2 × Vec2) :
    ‖fd_phaseCLM2 p‖ ≤ 2 * norm2 p.1 + 2 * norm2 p.2 := by
  have hnn : 0 ≤ 2 * norm2 p.1 + 2 * norm2 p.2 := by
    have h1 : 0 ≤ norm2 p.1 := Real.sqrt_nonneg _
    have h2 : 0 ≤ norm2 p.2 := Real.sqrt_nonneg _
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ hnn (fun w => ?_)
  rw [fd_phaseCLM2_apply]
  have hw11 : ‖w.1.1‖ ≤ ‖w‖ := le_trans (norm_fst_le _) (norm_fst_le w)
  have hw12 : ‖w.1.2‖ ≤ ‖w‖ := le_trans (norm_snd_le _) (norm_fst_le w)
  have hw21 : ‖w.2.1‖ ≤ ‖w‖ := le_trans (norm_fst_le _) (norm_snd_le w)
  have hw22 : ‖w.2.2‖ ≤ ‖w‖ := le_trans (norm_snd_le _) (norm_snd_le w)
  have hy1 : |p.1.1| ≤ norm2 p.1 := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hy2 : |p.1.2| ≤ norm2 p.1 := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hy'1 : |p.2.1| ≤ norm2 p.2 := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hy'2 : |p.2.2| ≤ norm2 p.2 := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hrew : Complex.I * cdot2 w.1 (ofRealVec2 p.1) - Complex.I * cdot2 w.2 (ofRealVec2 p.2) =
      Complex.I * (w.1.1 * (p.1.1 : ℂ)) + Complex.I * (w.1.2 * (p.1.2 : ℂ)) -
      Complex.I * (w.2.1 * (p.2.1 : ℂ)) - Complex.I * (w.2.2 * (p.2.2 : ℂ)) := by
    unfold cdot2 ofRealVec2; ring
  rw [hrew]
  have htri : ‖Complex.I * (w.1.1 * (p.1.1 : ℂ)) + Complex.I * (w.1.2 * (p.1.2 : ℂ)) -
      Complex.I * (w.2.1 * (p.2.1 : ℂ)) - Complex.I * (w.2.2 * (p.2.2 : ℂ))‖ ≤
      ‖w.1.1‖ * |p.1.1| + ‖w.1.2‖ * |p.1.2| + ‖w.2.1‖ * |p.2.1| + ‖w.2.2‖ * |p.2.2| := by
    have h1 := norm_sub_le (Complex.I * (w.1.1 * (p.1.1 : ℂ)) + Complex.I * (w.1.2 * (p.1.2 : ℂ)) -
      Complex.I * (w.2.1 * (p.2.1 : ℂ))) (Complex.I * (w.2.2 * (p.2.2 : ℂ)))
    have h2 := norm_sub_le (Complex.I * (w.1.1 * (p.1.1 : ℂ)) + Complex.I * (w.1.2 * (p.1.2 : ℂ)))
      (Complex.I * (w.2.1 * (p.2.1 : ℂ)))
    have h3 := norm_add_le (Complex.I * (w.1.1 * (p.1.1 : ℂ))) (Complex.I * (w.1.2 * (p.1.2 : ℂ)))
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1 h2 h3
    linarith
  have hle1 : ‖w.1.1‖ * |p.1.1| ≤ ‖w‖ * norm2 p.1 :=
    mul_le_mul hw11 hy1 (abs_nonneg _) (norm_nonneg _)
  have hle2 : ‖w.1.2‖ * |p.1.2| ≤ ‖w‖ * norm2 p.1 :=
    mul_le_mul hw12 hy2 (abs_nonneg _) (norm_nonneg _)
  have hle3 : ‖w.2.1‖ * |p.2.1| ≤ ‖w‖ * norm2 p.2 :=
    mul_le_mul hw21 hy'1 (abs_nonneg _) (norm_nonneg _)
  have hle4 : ‖w.2.2‖ * |p.2.2| ≤ ‖w‖ * norm2 p.2 :=
    mul_le_mul hw22 hy'2 (abs_nonneg _) (norm_nonneg _)
  linarith

private lemma fd_differentiableOn_integral_cexp_joint
    {α W : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {U : Set W} (hU : IsOpen U)
    (L : α → W →L[ℂ] ℂ) (f : α → ℂ) (M : α → ℝ)
    (hL_meas : ∀ w : W, AEStronglyMeasurable (fun p => L p w) μ)
    (hL_op_meas : AEStronglyMeasurable L μ)
    (hf_meas : AEStronglyMeasurable f μ)
    (hM_int : Integrable M μ)
    (hbound : ∀ w ∈ U, ∀ p : α, ‖Complex.exp (L p w) * f p‖ ≤ M p)
    (hbound' : ∀ w ∈ U, ∀ p : α, ‖L p‖ * ‖Complex.exp (L p w) * f p‖ ≤ M p) :
    DifferentiableOn ℂ (fun w : W => ∫ p, Complex.exp (L p w) * f p ∂μ) U := by
  intro w₀ hw₀
  have hnhds : U ∈ 𝓝 w₀ := hU.mem_nhds hw₀
  let G : W → α → ℂ := fun w p => Complex.exp (L p w) * f p
  let G' : W → α → W →L[ℂ] ℂ := fun w p => (Complex.exp (L p w) * f p) • L p
  have hmeas_G : ∀ w : W, AEStronglyMeasurable (G w) μ := fun w =>
    (Complex.continuous_exp.comp_aestronglyMeasurable (hL_meas w)).mul hf_meas
  have hmeas_G' : AEStronglyMeasurable (G' w₀) μ := (hmeas_G w₀).smul hL_op_meas
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := G) (F' := G') hnhds
    (Eventually.of_forall hmeas_G)
    (hM_int.mono' (hmeas_G w₀) (Eventually.of_forall (hbound w₀ hw₀)))
    hmeas_G' (bound := M)
    (Eventually.of_forall fun p w hw => by
      dsimp only [G']
      rw [norm_smul, mul_comm]
      exact hbound' w hw p)
    hM_int
    (Eventually.of_forall fun p w _ => by
      have h1 : HasFDerivAt (fun z : W => L p z) (L p) w := (L p).hasFDerivAt
      have h2 : HasFDerivAt (fun z : W => Complex.exp (L p z)) (Complex.exp (L p w) • L p) w :=
        (Complex.hasDerivAt_exp (L p w)).comp_hasFDerivAt w h1
      have h3 := h2.mul_const (f p)
      convert h3 using 1
      ext dw
      simp [G', smul_eq_mul]; ring)).differentiableAt.differentiableWithinAt

private lemma fd_weightR_nonneg (m r : ℝ) (p : ℝ × Vec2 × Vec2) :
    0 ≤ fixedDiskWeightR m r p := by
  unfold fixedDiskWeightR
  have h1 : 0 ≤ norm2 p.2.1 := Real.sqrt_nonneg _
  have h2 : 0 ≤ norm2 p.2.2 := Real.sqrt_nonneg _
  have h3 : 0 ≤ |p.1| := abs_nonneg _
  positivity

private lemma fd_weightS_nonneg (r : ℝ) (p : Vec2 × Vec2) :
    0 ≤ fixedDiskWeightS r p := by
  unfold fixedDiskWeightS
  have h1 : 0 ≤ norm2 p.1 := Real.sqrt_nonneg _
  have h2 : 0 ≤ norm2 p.2 := Real.sqrt_nonneg _
  positivity

private lemma fd_norm_exp_phase3_le {m r : ℝ} {w : ℂ × CVec2 × CVec2}
    (hz : ‖w.1 - (2 * m : ℂ)‖ < r) (hk : imNorm2 w.2.1 < r) (hk' : imNorm2 w.2.2 < r)
    (p : ℝ × Vec2 × Vec2) :
    ‖Complex.exp (fd_phaseCLM3 p w)‖ ≤
      Real.exp ((2 * m + r) * max p.1 0 + (2 * m - r) * min p.1 0 +
        r * (norm2 p.2.1 + norm2 p.2.2)) := by
  rw [fd_phaseCLM3_apply, sub_eq_add_neg, add_assoc, Complex.exp_add, Complex.exp_add,
    norm_mul, norm_mul]
  have hre_abs : |w.1.re - 2 * m| ≤ r := by
    have h1 : |w.1.re - 2 * m| = |(w.1 - (2 * m : ℂ)).re| := by simp
    rw [h1]
    exact (Complex.abs_re_le_norm _).trans hz.le
  have hre_lo : 2 * m - r ≤ w.1.re := by linarith [(abs_le.mp hre_abs).1]
  have hre_hi : w.1.re ≤ 2 * m + r := by linarith [(abs_le.mp hre_abs).2]
  have hT_re : (w.1 * (p.1 : ℂ)).re ≤ (2 * m + r) * max p.1 0 + (2 * m - r) * min p.1 0 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    by_cases hT : 0 ≤ p.1
    · rw [max_eq_left hT, min_eq_right hT, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right hre_hi hT
    · push Not at hT
      rw [max_eq_right hT.le, min_eq_left hT.le, mul_zero, zero_add]
      nlinarith
  have h1 : ‖Complex.exp (w.1 * (p.1 : ℂ))‖ ≤
      Real.exp ((2 * m + r) * max p.1 0 + (2 * m - r) * min p.1 0) := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hT_re
  have hy1 : 0 ≤ norm2 p.2.1 := Real.sqrt_nonneg _
  have hy2 : 0 ≤ norm2 p.2.2 := Real.sqrt_nonneg _
  have h2 : ‖Complex.exp (Complex.I * cdot2 w.2.1 (ofRealVec2 p.2.1))‖ ≤
      Real.exp (r * norm2 p.2.1) :=
    (fd_norm_cexp_I_cdot2_le w.2.1 p.2.1).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk.le hy1))
  have h3 : ‖Complex.exp (-(Complex.I * cdot2 w.2.2 (ofRealVec2 p.2.2)))‖ ≤
      Real.exp (r * norm2 p.2.2) :=
    (fd_norm_cexp_neg_I_cdot2_le w.2.2 p.2.2).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk'.le hy2))
  calc ‖Complex.exp (w.1 * (p.1 : ℂ))‖ *
        (‖Complex.exp (Complex.I * cdot2 w.2.1 (ofRealVec2 p.2.1))‖ *
          ‖Complex.exp (-(Complex.I * cdot2 w.2.2 (ofRealVec2 p.2.2)))‖)
      ≤ Real.exp ((2 * m + r) * max p.1 0 + (2 * m - r) * min p.1 0) *
        (Real.exp (r * norm2 p.2.1) * Real.exp (r * norm2 p.2.2)) := by gcongr
    _ = Real.exp ((2 * m + r) * max p.1 0 + (2 * m - r) * min p.1 0 +
          r * (norm2 p.2.1 + norm2 p.2.2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private lemma fd_norm_exp_phase3_mul_le {m r : ℝ} {w : ℂ × CVec2 × CVec2}
    (hz : ‖w.1 - (2 * m : ℂ)‖ < r) (hk : imNorm2 w.2.1 < r) (hk' : imNorm2 w.2.2 < r)
    (p : ℝ × Vec2 × Vec2) (c : ℂ) :
    ‖Complex.exp (fd_phaseCLM3 p w) * c‖ ≤ fixedDiskWeightR m r p * ‖c‖ ∧
    ‖fd_phaseCLM3 p‖ * ‖Complex.exp (fd_phaseCLM3 p w) * c‖ ≤ fixedDiskWeightR m r p * ‖c‖ := by
  have hexp := fd_norm_exp_phase3_le hz hk hk' p
  have hpre1 : (1 : ℝ) ≤ 1 + |p.1| + 2 * norm2 p.2.1 + 2 * norm2 p.2.2 := by
    have h1 : 0 ≤ norm2 p.2.1 := Real.sqrt_nonneg _
    have h2 : 0 ≤ norm2 p.2.2 := Real.sqrt_nonneg _
    linarith [abs_nonneg p.1]
  have hpre2 : ‖fd_phaseCLM3 p‖ ≤ 1 + |p.1| + 2 * norm2 p.2.1 + 2 * norm2 p.2.2 :=
    (fd_norm_phaseCLM3_le p).trans (by linarith)
  unfold fixedDiskWeightR
  rw [norm_mul]
  constructor
  · calc ‖Complex.exp (fd_phaseCLM3 p w)‖ * ‖c‖
        ≤ (1 * Real.exp ((2 * m + r) * max p.1 0 + (2 * m - r) * min p.1 0 +
            r * (norm2 p.2.1 + norm2 p.2.2))) * ‖c‖ := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ ≤ _ := by gcongr
  · calc ‖fd_phaseCLM3 p‖ * (‖Complex.exp (fd_phaseCLM3 p w)‖ * ‖c‖)
        = (‖fd_phaseCLM3 p‖ * ‖Complex.exp (fd_phaseCLM3 p w)‖) * ‖c‖ := by ring
      _ ≤ ((1 + |p.1| + 2 * norm2 p.2.1 + 2 * norm2 p.2.2) *
          Real.exp ((2 * m + r) * max p.1 0 + (2 * m - r) * min p.1 0 +
            r * (norm2 p.2.1 + norm2 p.2.2))) * ‖c‖ := by gcongr

private lemma fd_norm_exp_phase2_mul_le {r : ℝ} {u : CVec2 × CVec2}
    (hk : imNorm2 u.1 < r) (hk' : imNorm2 u.2 < r)
    (p : Vec2 × Vec2) (c : ℂ) :
    ‖Complex.exp (fd_phaseCLM2 p u) * c‖ ≤ fixedDiskWeightS r p * ‖c‖ ∧
    ‖fd_phaseCLM2 p‖ * ‖Complex.exp (fd_phaseCLM2 p u) * c‖ ≤ fixedDiskWeightS r p * ‖c‖ := by
  have hy1 : 0 ≤ norm2 p.1 := Real.sqrt_nonneg _
  have hy2 : 0 ≤ norm2 p.2 := Real.sqrt_nonneg _
  have hexp : ‖Complex.exp (fd_phaseCLM2 p u)‖ ≤ Real.exp (r * (norm2 p.1 + norm2 p.2)) := by
    rw [fd_phaseCLM2_apply, sub_eq_add_neg, Complex.exp_add, norm_mul]
    have h1 := (fd_norm_cexp_I_cdot2_le u.1 p.1).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk.le hy1))
    have h2 := (fd_norm_cexp_neg_I_cdot2_le u.2 p.2).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk'.le hy2))
    calc _ ≤ Real.exp (r * norm2 p.1) * Real.exp (r * norm2 p.2) := by gcongr
      _ = Real.exp (r * (norm2 p.1 + norm2 p.2)) := by rw [← Real.exp_add]; congr 1; ring
  have hpre1 : (1 : ℝ) ≤ 1 + 2 * norm2 p.1 + 2 * norm2 p.2 := by linarith
  have hpre2 : ‖fd_phaseCLM2 p‖ ≤ 1 + 2 * norm2 p.1 + 2 * norm2 p.2 :=
    (fd_norm_phaseCLM2_le p).trans (by linarith)
  unfold fixedDiskWeightS
  rw [norm_mul]
  constructor
  · calc ‖Complex.exp (fd_phaseCLM2 p u)‖ * ‖c‖
        ≤ (1 * Real.exp (r * (norm2 p.1 + norm2 p.2))) * ‖c‖ := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ ≤ _ := by gcongr
  · calc ‖fd_phaseCLM2 p‖ * (‖Complex.exp (fd_phaseCLM2 p u)‖ * ‖c‖)
        = (‖fd_phaseCLM2 p‖ * ‖Complex.exp (fd_phaseCLM2 p u)‖) * ‖c‖ := by ring
      _ ≤ ((1 + 2 * norm2 p.1 + 2 * norm2 p.2) * Real.exp (r * (norm2 p.1 + norm2 p.2))) * ‖c‖ := by gcongr

private lemma fd_dT_meas_P (S : FixedDiskSystem) (T s s' : ℝ) (y y' : Vec2) :
    Measurable (fun P : Vec2 => S.d_T T P s y s' y') :=
  S.hd_meas.comp (show Measurable (fun P : Vec2 => (T, P, s, y, s', y')) by fun_prop)

private lemma fd_dT_meas_p (S : FixedDiskSystem) (P : Vec2) (s s' : ℝ) :
    Measurable (fun p : ℝ × Vec2 × Vec2 => S.d_T p.1 P s p.2.1 s' p.2.2) :=
  S.hd_meas.comp (show Measurable (fun p : ℝ × Vec2 × Vec2 => (p.1, P, s, p.2.1, s', p.2.2)) by fun_prop)

private lemma fd_dT_meas_Pp (S : FixedDiskSystem) (s s' : ℝ) :
    Measurable (fun x : Vec2 × (ℝ × Vec2 × Vec2) => S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2) :=
  S.hd_meas.comp
    (show Measurable (fun x : Vec2 × (ℝ × Vec2 × Vec2) => (x.2.1, x.1, s, x.2.2.1, s', x.2.2.2)) by fun_prop)

private lemma fd_dT_meas_pP (S : FixedDiskSystem) (s s' : ℝ) :
    Measurable (fun x : (ℝ × Vec2 × Vec2) × Vec2 => S.d_T x.1.1 x.2 s x.1.2.1 s' x.1.2.2) :=
  S.hd_meas.comp
    (show Measurable (fun x : (ℝ × Vec2 × Vec2) × Vec2 => (x.1.1, x.2, s, x.1.2.1, s', x.1.2.2)) by fun_prop)

private lemma fd_ρS_meas_q (S : FixedDiskSystem) (s s' : ℝ) (y y' : Vec2) :
    Measurable (fun q : ℝ × Vec2 => S.ρ_S q s y s' y') :=
  S.hρ_meas.comp (show Measurable (fun q : ℝ × Vec2 => (q, s, y, s', y')) by fun_prop)

private lemma fd_ρS_meas_p (S : FixedDiskSystem) (q : ℝ × Vec2) (s s' : ℝ) :
    Measurable (fun p : Vec2 × Vec2 => S.ρ_S q s p.1 s' p.2) :=
  S.hρ_meas.comp (show Measurable (fun p : Vec2 × Vec2 => (q, s, p.1, s', p.2)) by fun_prop)

private lemma fd_ρS_meas_qp (S : FixedDiskSystem) (s s' : ℝ) :
    Measurable (fun x : (ℝ × Vec2) × (Vec2 × Vec2) => S.ρ_S x.1 s x.2.1 s' x.2.2) :=
  S.hρ_meas.comp
    (show Measurable (fun x : (ℝ × Vec2) × (Vec2 × Vec2) => (x.1, s, x.2.1, s', x.2.2)) by fun_prop)

private lemma fd_ρS_meas_pq (S : FixedDiskSystem) (s s' : ℝ) :
    Measurable (fun x : (ℝ × Vec2 × Vec2) × (ℝ × Vec2) => S.ρ_S x.2 s x.1.2.1 s' x.1.2.2) :=
  S.hρ_meas.comp
    (show Measurable (fun x : (ℝ × Vec2 × Vec2) × (ℝ × Vec2) => (x.2, s, x.1.2.1, s', x.1.2.2)) by fun_prop)

private lemma fd_cT_integrableOn (S : FixedDiskSystem)
    (E : FourCurrentLatticeLimit S.fourCurrent) (TF : FourCurrentTestedField S.fourCurrent)
    (SL : SourceSlabLimit S.fourCurrent.source) (PS : PairSpectralLimit S SL)
    (T s s' : ℝ) (y y' : Vec2) :
    IntegrableOn (fun P : Vec2 => fixedDiskCT S.fourCurrent.Uj_dens T P s y s' y')
      (ball2 S.rP) volume :=
  (sec5_derive_fixedDisk_bounds_from_pairSpectral S E TF SL PS).1 T s s' y y'

/-- Derived `L¹(ball2 S.rP)` bound on `S.c_T` obtained by testing `S.hsub_id` with the measurable
phase `star(c_T) / ‖c_T‖` on `ball2 S.rP`. -/
private lemma fd_cT_L1_bound (S : FixedDiskSystem)
    (WNorm : ℝ → Vec2 → ℝ)
    (hc_int : ∀ T s s' : ℝ, ∀ y y' : Vec2,
      IntegrableOn (fun P : Vec2 => fixedDiskCT S.fourCurrent.Uj_dens T P s y s' y') (ball2 S.rP) volume)
    (C_ν : ℝ) (_hCν_pos : 0 < C_ν)
    (hρ_tv : ∀ s s' : ℝ, ∀ y y' : Vec2,
      (∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2), ‖S.ρ_S q s y s' y'‖ ∂S.μ_S) ≤
        C_ν * WNorm s y * WNorm s' y')
    (T s s' : ℝ) (y y' : Vec2) :
    (∫ P in ball2 S.rP, ‖S.c_T T P s y s' y'‖) ≤
      S.DT_TV T s y s' y' +
      if 0 ≤ T then C_ν * Real.exp (-2 * S.m * T) * WNorm s y * WNorm s' y' else 0 := by
  have hc_meas : Measurable (fun P : Vec2 => S.c_T T P s y s' y') :=
    fixedDiskCT_measurable_P S.fourCurrent T s s' y y'
  let φ : Vec2 → ℂ := fun P =>
    if norm2 P < S.rP then
      if S.c_T T P s y s' y' = 0 then 0
      else starRingEnd ℂ (S.c_T T P s y s' y') / ((‖S.c_T T P s y s' y'‖ : ℝ) : ℂ)
    else 0
  have hφ_meas : Measurable φ := by
    dsimp only [φ]
    refine Measurable.ite (isOpen_lt (by unfold norm2 normSq2 dot2; fun_prop) continuous_const).measurableSet
      (Measurable.ite (hc_meas (measurableSet_singleton 0)) measurable_const
        ((Complex.continuous_conj.measurable.comp hc_meas).div
          (Complex.continuous_ofReal.measurable.comp hc_meas.norm)))
      measurable_const
  have hφ_bd : ∀ P : Vec2, ‖φ P‖ ≤ 1 := by
    intro P
    dsimp only [φ]
    split_ifs with h1 h2
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h2)]
    · simp
  have hφ_supp : ∀ P : Vec2, ¬ norm2 P < S.rP → φ P = 0 := fun P hP => by simp [φ, hP]
  have hsub := S.hsub_id T s s' y y' φ hφ_meas ⟨1, hφ_bd⟩ hφ_supp
  have hball_meas : MeasurableSet (ball2 S.rP) :=
    (isOpen_lt (by unfold norm2 normSq2 dot2; fun_prop) continuous_const).measurableSet
  have hLHS_eq : (∫ P in ball2 S.rP, φ P * S.c_T T P s y s' y') =
      Complex.ofReal (∫ P in ball2 S.rP, ‖S.c_T T P s y s' y'‖) := by
    have hcomm : Complex.ofReal (∫ P in ball2 S.rP, ‖S.c_T T P s y s' y'‖) =
        ∫ P in ball2 S.rP, Complex.ofReal ‖S.c_T T P s y s' y'‖ :=
      (Complex.ofRealCLM.integral_comp_comm (hc_int T s s' y y').norm).symm
    rw [hcomm]
    refine setIntegral_congr_fun hball_meas (fun P hP => ?_)
    have hP' : norm2 P < S.rP := hP
    dsimp only [φ]
    rw [ite_eq_left hP']
    by_cases hc0 : S.c_T T P s y s' y' = 0
    · simp [hc0]
    · rw [ite_eq_right hc0]
      have hne : ((‖S.c_T T P s y s' y'‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0)
      have hmul : starRingEnd ℂ (S.c_T T P s y s' y') * S.c_T T P s y s' y' =
          ((‖S.c_T T P s y s' y'‖ : ℝ) : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [div_mul_eq_mul_div, hmul, sq, mul_div_cancel_right₀ _ hne]
  have hrearr : (∫ P in ball2 S.rP, φ P * S.c_T T P s y s' y') =
      (∫ P : Vec2, φ P * S.d_T T P s y s' y' ∂S.μ_R) +
      if 0 ≤ T then
        ∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2),
          φ q.2 * ((Real.exp (-T * q.1) : ℝ) : ℂ) * S.ρ_S q s y s' y' ∂S.μ_S
      else 0 := by
    change (∫ P in ball2 S.rP, φ P * fixedDiskCT S.fourCurrent.Uj_dens T P s y s' y') = _
    linear_combination -hsub
  have hnorm_lhs : ‖∫ P in ball2 S.rP, φ P * S.c_T T P s y s' y'‖ =
      ∫ P in ball2 S.rP, ‖S.c_T T P s y s' y'‖ := by
    rw [hLHS_eq, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hnorm_d : ‖∫ P : Vec2, φ P * S.d_T T P s y s' y' ∂S.μ_R‖ ≤ S.DT_TV T s y s' y' := by
    calc ‖∫ P : Vec2, φ P * S.d_T T P s y s' y' ∂S.μ_R‖
        ≤ ∫ P : Vec2, ‖φ P * S.d_T T P s y s' y'‖ ∂S.μ_R := norm_integral_le_integral_norm _
      _ ≤ ∫ P : Vec2, ‖S.d_T T P s y s' y'‖ ∂S.μ_R := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (S.hd_int T s s' y y').norm (Eventually.of_forall fun P => ?_)
        dsimp only
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hφ_bd P)
  have hnorm_ρ : ‖if 0 ≤ T then
        ∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2),
          φ q.2 * ((Real.exp (-T * q.1) : ℝ) : ℂ) * S.ρ_S q s y s' y' ∂S.μ_S
      else 0‖ ≤
      if 0 ≤ T then C_ν * Real.exp (-2 * S.m * T) * WNorm s y * WNorm s' y' else 0 := by
    split_ifs with hT
    · calc ‖∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2),
              φ q.2 * ((Real.exp (-T * q.1) : ℝ) : ℂ) * S.ρ_S q s y s' y' ∂S.μ_S‖
          ≤ ∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2),
              ‖φ q.2 * ((Real.exp (-T * q.1) : ℝ) : ℂ) * S.ρ_S q s y s' y'‖ ∂S.μ_S :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2),
              Real.exp (-2 * S.m * T) * ‖S.ρ_S q s y s' y'‖ ∂S.μ_S := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              ((S.hρ_int s s' y y').norm.const_mul _) ?_
            filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            have h1 : ‖φ q.2‖ * Real.exp (-T * q.1) ≤ Real.exp (-2 * S.m * T) :=
              (mul_le_of_le_one_left (Real.exp_pos _).le (hφ_bd q.2)).trans
                (Real.exp_le_exp.mpr (by nlinarith [hq.1.1]))
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = Real.exp (-2 * S.m * T) *
              ∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2), ‖S.ρ_S q s y s' y'‖ ∂S.μ_S :=
            integral_const_mul _ _
        _ ≤ Real.exp (-2 * S.m * T) * (C_ν * WNorm s y * WNorm s' y') :=
            mul_le_mul_of_nonneg_left (hρ_tv s s' y y') (Real.exp_pos _).le
        _ = C_ν * Real.exp (-2 * S.m * T) * WNorm s y * WNorm s' y' := by ring
    · simp
  calc ∫ P in ball2 S.rP, ‖S.c_T T P s y s' y'‖
      = ‖∫ P in ball2 S.rP, φ P * S.c_T T P s y s' y'‖ := hnorm_lhs.symm
    _ ≤ ‖∫ P : Vec2, φ P * S.d_T T P s y s' y' ∂S.μ_R‖ +
        ‖if 0 ≤ T then
          ∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2),
            φ q.2 * ((Real.exp (-T * q.1) : ℝ) : ℂ) * S.ρ_S q s y s' y' ∂S.μ_S
        else 0‖ := by rw [hrearr]; exact norm_add_le _ _
    _ ≤ _ := add_le_add hnorm_d hnorm_ρ

private noncomputable def fd_gR (r : ℝ) (p : ℝ × Vec2 × Vec2) : ℝ :=
  (1 + |p.1| + 2 * norm2 p.2.1 + 2 * norm2 p.2.2) *
    Real.exp (-r * |p.1|) * Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2)

private noncomputable def fd_gS (r : ℝ) (p : Vec2 × Vec2) : ℝ :=
  (1 + 2 * norm2 p.1 + 2 * norm2 p.2) * Real.exp (-r * norm2 p.1) * Real.exp (-r * norm2 p.2)

private lemma fd_gR_nonneg (r : ℝ) (p : ℝ × Vec2 × Vec2) : 0 ≤ fd_gR r p := by
  unfold fd_gR
  have h1 : 0 ≤ norm2 p.2.1 := Real.sqrt_nonneg _
  have h2 : 0 ≤ norm2 p.2.2 := Real.sqrt_nonneg _
  have h3 : 0 ≤ |p.1| := abs_nonneg _
  positivity

private lemma fd_gS_nonneg (r : ℝ) (p : Vec2 × Vec2) : 0 ≤ fd_gS r p := by
  unfold fd_gS
  have h1 : 0 ≤ norm2 p.1 := Real.sqrt_nonneg _
  have h2 : 0 ≤ norm2 p.2 := Real.sqrt_nonneg _
  positivity

private lemma fd_gR_integrable {r : ℝ} (hr : 0 < r) : Integrable (fd_gR r) volume := by
  have ht0 := fd_integrable_exp_neg_mul_abs hr
  have ht1 := fd_integrable_abs_mul_exp_neg_mul_abs hr
  have hy0 := fd_integrable_exp_neg_mul_norm2 hr
  have hy1 := fd_integrable_norm2_mul_exp_neg_mul_norm2 hr
  have ht01 : Integrable (fun t : ℝ => (1 + |t|) * Real.exp (-r * |t|)) volume :=
    (ht0.add ht1).congr (Eventually.of_forall fun t => by simp only [Pi.add_apply]; ring)
  have hy1_2 : Integrable (fun y : Vec2 => 2 * norm2 y * Real.exp (-r * norm2 y)) volume :=
    (hy1.const_mul 2).congr (Eventually.of_forall fun y => by ring)
  have hA : Integrable (fun p : ℝ × Vec2 × Vec2 =>
      (1 + |p.1|) * Real.exp (-r * |p.1|) *
        (Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2))) volume :=
    ht01.mul_prod (hy0.mul_prod hy0)
  have hB : Integrable (fun p : ℝ × Vec2 × Vec2 =>
      Real.exp (-r * |p.1|) *
        (2 * norm2 p.2.1 * Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2))) volume :=
    ht0.mul_prod (hy1_2.mul_prod hy0)
  have hC : Integrable (fun p : ℝ × Vec2 × Vec2 =>
      Real.exp (-r * |p.1|) *
        (Real.exp (-r * norm2 p.2.1) * (2 * norm2 p.2.2 * Real.exp (-r * norm2 p.2.2)))) volume :=
    ht0.mul_prod (hy0.mul_prod hy1_2)
  exact ((hA.add hB).add hC).congr (Eventually.of_forall fun p => by
    simp only [fd_gR, Pi.add_apply]; ring)

private lemma fd_gS_integrable {r : ℝ} (hr : 0 < r) : Integrable (fd_gS r) volume := by
  have hy0 := fd_integrable_exp_neg_mul_norm2 hr
  have hy1 := fd_integrable_norm2_mul_exp_neg_mul_norm2 hr
  have hy1_2 : Integrable (fun y : Vec2 => 2 * norm2 y * Real.exp (-r * norm2 y)) volume :=
    (hy1.const_mul 2).congr (Eventually.of_forall fun y => by ring)
  have hA := hy0.mul_prod hy0
  have hB := hy1_2.mul_prod hy0
  have hC := hy0.mul_prod hy1_2
  exact ((hA.add hB).add hC).congr (Eventually.of_forall fun p => by
    simp only [fd_gS, Pi.add_apply]; ring)

private lemma fd_DT_weight_le (S : FixedDiskSystem)
    {C_D ε C_neg ρ_neg r : ℝ}
    (hCD_pos : 0 < C_D) (_hCneg_pos : 0 < C_neg) (hr_pos : 0 < r)
    (hr_ε : r ≤ ε / 2) (hr_ρ : r ≤ ρ_neg / 2) (hr_m : r ≤ S.m / 2)
    (hDT : ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
      S.DT_TV T s y s' y' ≤ C_D * Real.exp (-(2 * S.m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y')))
    (hD_neg : ∀ T s s' : ℝ, ∀ y y' : Vec2, T < 0 →
      (∫ P : Vec2, ‖S.d_T T P s y s' y'‖ ∂S.μ_R) ≤
        C_neg * Real.exp (S.m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y')))
    (s s' : ℝ) (p : ℝ × Vec2 × Vec2) :
    fixedDiskWeightR S.m r p * S.DT_TV p.1 s p.2.1 s' p.2.2 ≤
      max C_D C_neg * Real.exp (-r * (|s| + |s'|)) * fd_gR r p := by
  rcases p with ⟨T, y, y'⟩
  have hy0 : 0 ≤ norm2 y := Real.sqrt_nonneg _
  have hy'0 : 0 ≤ norm2 y' := Real.sqrt_nonneg _
  have hs0 : 0 ≤ |s| + |s'| := add_nonneg (abs_nonneg s) (abs_nonneg s')
  have hpre_nn : 0 ≤ 1 + |T| + 2 * norm2 y + 2 * norm2 y' := by linarith [abs_nonneg T]
  unfold fixedDiskWeightR fd_gR
  by_cases hT : 0 ≤ T
  · have hbase := hDT T s s' y y' hT
    rw [max_eq_left hT, min_eq_right hT, mul_zero, add_zero]
    have habs : |T| = T := abs_of_nonneg hT
    have hexp_le : (2 * S.m + r) * T + r * (norm2 y + norm2 y') +
        (-(2 * S.m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y')) ≤
        -r * (|s| + |s'|) + (-r * |T| + -r * norm2 y + -r * norm2 y') := by
      rw [habs]; nlinarith [hr_pos, hr_ε, hT, hy0, hy'0, hs0]
    have hmul_exp :
        Real.exp ((2 * S.m + r) * T + r * (norm2 y + norm2 y')) *
          Real.exp (-(2 * S.m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y')) =
        Real.exp ((2 * S.m + r) * T + r * (norm2 y + norm2 y') +
          (-(2 * S.m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y'))) :=
      (Real.exp_add _ _).symm
    have hrhs_exp :
        Real.exp (-r * (|s| + |s'|) + (-r * |T| + -r * norm2 y + -r * norm2 y')) =
        Real.exp (-r * (|s| + |s'|)) * Real.exp (-r * |T|) *
          Real.exp (-r * norm2 y) * Real.exp (-r * norm2 y') := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
    calc (1 + |T| + 2 * norm2 y + 2 * norm2 y') *
          Real.exp ((2 * S.m + r) * T + r * (norm2 y + norm2 y')) * S.DT_TV T s y s' y'
        ≤ (1 + |T| + 2 * norm2 y + 2 * norm2 y') *
          Real.exp ((2 * S.m + r) * T + r * (norm2 y + norm2 y')) *
          (C_D * Real.exp (-(2 * S.m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y'))) := by gcongr
      _ = C_D * (1 + |T| + 2 * norm2 y + 2 * norm2 y') *
          (Real.exp ((2 * S.m + r) * T + r * (norm2 y + norm2 y')) *
            Real.exp (-(2 * S.m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y'))) := by ring
      _ = C_D * (1 + |T| + 2 * norm2 y + 2 * norm2 y') *
          Real.exp ((2 * S.m + r) * T + r * (norm2 y + norm2 y') +
            (-(2 * S.m + ε) * T - ε * (|s| + |s'| + norm2 y + norm2 y'))) := by rw [hmul_exp]
      _ ≤ max C_D C_neg * (1 + |T| + 2 * norm2 y + 2 * norm2 y') *
          Real.exp (-r * (|s| + |s'|) + (-r * |T| + -r * norm2 y + -r * norm2 y')) := by
          have hle1 : C_D ≤ max C_D C_neg := le_max_left _ _
          gcongr
      _ = max C_D C_neg * Real.exp (-r * (|s| + |s'|)) *
          ((1 + |T| + 2 * norm2 y + 2 * norm2 y') *
            Real.exp (-r * |T|) * Real.exp (-r * norm2 y) * Real.exp (-r * norm2 y')) := by
          rw [hrhs_exp]; ring
  · push Not at hT
    have hbase : S.DT_TV T s y s' y' ≤
        C_neg * Real.exp (S.m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y')) :=
      hD_neg T s s' y y' hT
    rw [max_eq_right hT.le, min_eq_left hT.le, mul_zero, zero_add]
    have habs : |T| = -T := abs_of_neg hT
    have hexp_le : (2 * S.m - r) * T + r * (norm2 y + norm2 y') +
        (S.m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y')) ≤
        -r * (|s| + |s'|) + (-r * |T| + -r * norm2 y + -r * norm2 y') := by
      rw [habs]; nlinarith [hr_pos, hr_ρ, hr_m, hT, hy0, hy'0, hs0, S.hm_pos]
    have hmul_exp :
        Real.exp ((2 * S.m - r) * T + r * (norm2 y + norm2 y')) *
          Real.exp (S.m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y')) =
        Real.exp ((2 * S.m - r) * T + r * (norm2 y + norm2 y') +
          (S.m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y'))) :=
      (Real.exp_add _ _).symm
    have hrhs_exp :
        Real.exp (-r * (|s| + |s'|) + (-r * |T| + -r * norm2 y + -r * norm2 y')) =
        Real.exp (-r * (|s| + |s'|)) * Real.exp (-r * |T|) *
          Real.exp (-r * norm2 y) * Real.exp (-r * norm2 y') := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
    calc (1 + |T| + 2 * norm2 y + 2 * norm2 y') *
          Real.exp ((2 * S.m - r) * T + r * (norm2 y + norm2 y')) * S.DT_TV T s y s' y'
        ≤ (1 + |T| + 2 * norm2 y + 2 * norm2 y') *
          Real.exp ((2 * S.m - r) * T + r * (norm2 y + norm2 y')) *
          (C_neg * Real.exp (S.m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y'))) := by gcongr
      _ = C_neg * (1 + |T| + 2 * norm2 y + 2 * norm2 y') *
          (Real.exp ((2 * S.m - r) * T + r * (norm2 y + norm2 y')) *
            Real.exp (S.m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y'))) := by ring
      _ = C_neg * (1 + |T| + 2 * norm2 y + 2 * norm2 y') *
          Real.exp ((2 * S.m - r) * T + r * (norm2 y + norm2 y') +
            (S.m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y'))) := by rw [hmul_exp]
      _ ≤ max C_D C_neg * (1 + |T| + 2 * norm2 y + 2 * norm2 y') *
          Real.exp (-r * (|s| + |s'|) + (-r * |T| + -r * norm2 y + -r * norm2 y')) := by
          have hle1 : C_neg ≤ max C_D C_neg := le_max_right _ _
          gcongr
      _ = max C_D C_neg * Real.exp (-r * (|s| + |s'|)) *
          ((1 + |T| + 2 * norm2 y + 2 * norm2 y') *
            Real.exp (-r * |T|) * Real.exp (-r * norm2 y) * Real.exp (-r * norm2 y')) := by
          rw [hrhs_exp]; ring

private lemma fd_rho_weight_le (S : FixedDiskSystem)
    (WNorm : ℝ → Vec2 → ℝ) (hWNorm_nn : ∀ s y, 0 ≤ WNorm s y)
    {C_W c_W C_ν r : ℝ} (hCW_pos : 0 < C_W) (hCν_pos : 0 < C_ν) (hr_pos : 0 < r) (hr_cW : r ≤ c_W / 2)
    (hW : ∀ s : ℝ, ∀ y : Vec2, WNorm s y ≤ C_W * Real.exp (-c_W * (|s| + norm2 y)))
    (hρ_tv : ∀ s s' : ℝ, ∀ y y' : Vec2,
      (∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2), ‖S.ρ_S q s y s' y'‖ ∂S.μ_S) ≤
        C_ν * WNorm s y * WNorm s' y')
    (s s' : ℝ) (p : Vec2 × Vec2) :
    fixedDiskWeightS r p *
      (∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2), ‖S.ρ_S q s p.1 s' p.2‖ ∂S.μ_S) ≤
      C_ν * C_W ^ 2 * Real.exp (-r * (|s| + |s'|)) * fd_gS r p := by
  rcases p with ⟨y, y'⟩
  have hy0 : 0 ≤ norm2 y := Real.sqrt_nonneg _
  have hy'0 : 0 ≤ norm2 y' := Real.sqrt_nonneg _
  have hs0 : 0 ≤ |s| + |s'| := add_nonneg (abs_nonneg s) (abs_nonneg s')
  have hpre_nn : 0 ≤ 1 + 2 * norm2 y + 2 * norm2 y' := by linarith
  have hWprod : WNorm s y * WNorm s' y' ≤
      C_W ^ 2 * Real.exp (-c_W * (|s| + |s'| + norm2 y + norm2 y')) := by
    have h1 := mul_le_mul (hW s y) (hW s' y') (hWNorm_nn s' y') (by positivity)
    calc WNorm s y * WNorm s' y'
        ≤ (C_W * Real.exp (-c_W * (|s| + norm2 y))) *
          (C_W * Real.exp (-c_W * (|s'| + norm2 y'))) := h1
      _ = C_W ^ 2 * (Real.exp (-c_W * (|s| + norm2 y)) * Real.exp (-c_W * (|s'| + norm2 y'))) := by ring
      _ = C_W ^ 2 * Real.exp (-c_W * (|s| + |s'| + norm2 y + norm2 y')) := by
        rw [← Real.exp_add]; congr 2; ring
  have hexp_le : r * (norm2 y + norm2 y') + (-c_W * (|s| + |s'| + norm2 y + norm2 y')) ≤
      -r * (|s| + |s'|) + (-r * norm2 y + -r * norm2 y') := by
    nlinarith [hr_pos, hr_cW, hy0, hy'0, hs0]
  have hmul_exp :
      Real.exp (r * (norm2 y + norm2 y')) * Real.exp (-c_W * (|s| + |s'| + norm2 y + norm2 y')) =
      Real.exp (r * (norm2 y + norm2 y') + (-c_W * (|s| + |s'| + norm2 y + norm2 y'))) :=
    (Real.exp_add _ _).symm
  have hrhs_exp :
      Real.exp (-r * (|s| + |s'|) + (-r * norm2 y + -r * norm2 y')) =
      Real.exp (-r * (|s| + |s'|)) * Real.exp (-r * norm2 y) * Real.exp (-r * norm2 y') := by
    rw [Real.exp_add, Real.exp_add]; ring
  unfold fixedDiskWeightS fd_gS
  calc (1 + 2 * norm2 y + 2 * norm2 y') * Real.exp (r * (norm2 y + norm2 y')) *
        (∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2), ‖S.ρ_S q s y s' y'‖ ∂S.μ_S)
      ≤ (1 + 2 * norm2 y + 2 * norm2 y') * Real.exp (r * (norm2 y + norm2 y')) *
        (C_ν * (C_W ^ 2 * Real.exp (-c_W * (|s| + |s'| + norm2 y + norm2 y')))) := by
        have h1 : (∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2), ‖S.ρ_S q s y s' y'‖ ∂S.μ_S) ≤
            C_ν * (C_W ^ 2 * Real.exp (-c_W * (|s| + |s'| + norm2 y + norm2 y'))) :=
          (hρ_tv s s' y y').trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hWprod hCν_pos.le)
        gcongr
    _ = C_ν * C_W ^ 2 * (1 + 2 * norm2 y + 2 * norm2 y') *
        (Real.exp (r * (norm2 y + norm2 y')) * Real.exp (-c_W * (|s| + |s'| + norm2 y + norm2 y'))) := by ring
    _ = C_ν * C_W ^ 2 * (1 + 2 * norm2 y + 2 * norm2 y') *
        Real.exp (r * (norm2 y + norm2 y') + (-c_W * (|s| + |s'| + norm2 y + norm2 y'))) := by rw [hmul_exp]
    _ ≤ C_ν * C_W ^ 2 * (1 + 2 * norm2 y + 2 * norm2 y') *
        Real.exp (-r * (|s| + |s'|) + (-r * norm2 y + -r * norm2 y')) := by gcongr
    _ = C_ν * C_W ^ 2 * Real.exp (-r * (|s| + |s'|)) *
        ((1 + 2 * norm2 y + 2 * norm2 y') * Real.exp (-r * norm2 y) * Real.exp (-r * norm2 y')) := by
        rw [hrhs_exp]; ring

private lemma fd_tonelli_R (S : FixedDiskSystem) {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r)
    (hDT_w : ∀ s s' : ℝ, ∀ p : ℝ × Vec2 × Vec2,
      fixedDiskWeightR S.m r p * S.DT_TV p.1 s p.2.1 s' p.2.2 ≤
        K * Real.exp (-r * (|s| + |s'|)) * fd_gR r p)
    (s s' : ℝ) :
    Integrable (fun x : Vec2 × (ℝ × Vec2 × Vec2) =>
      fixedDiskWeightR S.m r x.2 * ‖S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2‖) (S.μ_R.prod volume) ∧
    (∫ x : Vec2 × (ℝ × Vec2 × Vec2),
      fixedDiskWeightR S.m r x.2 * ‖S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2‖ ∂(S.μ_R.prod volume)) ≤
      (K * ∫ p : ℝ × Vec2 × Vec2, fd_gR r p) * Real.exp (-r * (|s| + |s'|)) ∧
    ∀ᵐ P : Vec2 ∂S.μ_R,
      (∫⁻ p : ℝ × Vec2 × Vec2,
        ENNReal.ofReal (fixedDiskWeightR S.m r p * ‖S.d_T p.1 P s p.2.1 s' p.2.2‖)) ≠ ⊤ := by
  have hwR_cont : Continuous (fixedDiskWeightR S.m r) := by
    unfold fixedDiskWeightR norm2 normSq2 dot2; fun_prop
  let f : Vec2 × (ℝ × Vec2 × Vec2) → ℝ := fun x =>
    fixedDiskWeightR S.m r x.2 * ‖S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2‖
  have hf_meas : Measurable f :=
    (hwR_cont.measurable.comp measurable_snd).mul (fd_dT_meas_Pp S s s').norm
  have hf_nn : ∀ x, 0 ≤ f x := fun x => mul_nonneg (fd_weightR_nonneg S.m r x.2) (norm_nonneg _)
  have hgR_int := fd_gR_integrable hr
  have hIR_nn : 0 ≤ ∫ p : ℝ × Vec2 × Vec2, fd_gR r p := integral_nonneg (fd_gR_nonneg r)
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂(S.μ_R.prod volume) ≤
      ENNReal.ofReal ((K * ∫ p : ℝ × Vec2 × Vec2, fd_gR r p) * Real.exp (-r * (|s| + |s'|))) := by
    rw [lintegral_prod_symm _ hf_meas.ennreal_ofReal.aemeasurable]
    have hinner : ∀ p : ℝ × Vec2 × Vec2,
        ∫⁻ P : Vec2, ENNReal.ofReal (f (P, p)) ∂S.μ_R =
          ENNReal.ofReal (fixedDiskWeightR S.m r p * S.DT_TV p.1 s p.2.1 s' p.2.2) := by
      intro p
      have hmul : (fun P : Vec2 => ENNReal.ofReal (f (P, p))) =
          fun P => ENNReal.ofReal (fixedDiskWeightR S.m r p) *
            ENNReal.ofReal ‖S.d_T p.1 P s p.2.1 s' p.2.2‖ := by
        ext P; exact ENNReal.ofReal_mul (fd_weightR_nonneg S.m r p)
      rw [hmul, lintegral_const_mul _ (fd_dT_meas_P S p.1 s s' p.2.1 p.2.2).norm.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal (S.hd_int p.1 s s' p.2.1 p.2.2).norm
          (Eventually.of_forall fun _ => norm_nonneg _),
        ← ENNReal.ofReal_mul (fd_weightR_nonneg S.m r p)]
      rfl
    simp_rw [hinner]
    calc ∫⁻ p : ℝ × Vec2 × Vec2, ENNReal.ofReal (fixedDiskWeightR S.m r p * S.DT_TV p.1 s p.2.1 s' p.2.2)
        ≤ ∫⁻ p : ℝ × Vec2 × Vec2, ENNReal.ofReal (K * Real.exp (-r * (|s| + |s'|)) * fd_gR r p) :=
          lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hDT_w s s' p)
      _ = ENNReal.ofReal (∫ p : ℝ × Vec2 × Vec2, K * Real.exp (-r * (|s| + |s'|)) * fd_gR r p) :=
          (ofReal_integral_eq_lintegral_ofReal (hgR_int.const_mul _)
            (Eventually.of_forall fun p => mul_nonneg (by positivity) (fd_gR_nonneg r p))).symm
      _ = ENNReal.ofReal ((K * ∫ p : ℝ × Vec2 × Vec2, fd_gR r p) * Real.exp (-r * (|s| + |s'|))) := by
          rw [integral_const_mul]; congr 1; ring
  have hfin : HasFiniteIntegral f (S.μ_R.prod volume) := by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf_nn)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hint : Integrable f (S.μ_R.prod volume) := ⟨hf_meas.aestronglyMeasurable, hfin⟩
  have hbd : (∫ x, f x ∂(S.μ_R.prod volume)) ≤
      (K * ∫ p : ℝ × Vec2 × Vec2, fd_gR r p) * Real.exp (-r * (|s| + |s'|)) := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf_nn),
      ENNReal.toReal_ofReal (integral_nonneg hf_nn),
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hK hIR_nn) (Real.exp_pos _).le)] at hle
    exact hle
  have hgood : ∀ᵐ P : Vec2 ∂S.μ_R,
      (∫⁻ p : ℝ × Vec2 × Vec2,
        ENNReal.ofReal (fixedDiskWeightR S.m r p * ‖S.d_T p.1 P s p.2.1 s' p.2.2‖)) ≠ ⊤ := by
    have hlt : (∫⁻ P : Vec2, ∫⁻ p : ℝ × Vec2 × Vec2, ENNReal.ofReal (f (P, p)) ∂volume ∂S.μ_R) < ⊤ := by
      rw [← lintegral_prod _ hf_meas.ennreal_ofReal.aemeasurable]
      exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
    exact (ae_lt_top hf_meas.ennreal_ofReal.lintegral_prod_right' hlt.ne).mono fun _ h => h.ne
  exact ⟨hint, hbd, hgood⟩

private lemma fd_tonelli_S (S : FixedDiskSystem) {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r)
    (hρ_w : ∀ s s' : ℝ, ∀ p : Vec2 × Vec2,
      fixedDiskWeightS r p *
        (∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2), ‖S.ρ_S q s p.1 s' p.2‖ ∂S.μ_S) ≤
        K * Real.exp (-r * (|s| + |s'|)) * fd_gS r p)
    (s s' : ℝ) :
    let μS' : Measure (ℝ × Vec2) := S.μ_S.restrict (Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2))
    Integrable (fun x : (ℝ × Vec2) × (Vec2 × Vec2) =>
      fixedDiskWeightS r x.2 * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖) (μS'.prod volume) ∧
    (∫ x : (ℝ × Vec2) × (Vec2 × Vec2),
      fixedDiskWeightS r x.2 * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖ ∂(μS'.prod volume)) ≤
      (K * ∫ p : Vec2 × Vec2, fd_gS r p) * Real.exp (-r * (|s| + |s'|)) ∧
    ∀ᵐ q : ℝ × Vec2 ∂μS',
      (∫⁻ p : Vec2 × Vec2, ENNReal.ofReal (fixedDiskWeightS r p * ‖S.ρ_S q s p.1 s' p.2‖)) ≠ ⊤ := by
  dsimp only
  let μS' : Measure (ℝ × Vec2) := S.μ_S.restrict (Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2))
  have hwS_cont : Continuous (fixedDiskWeightS r) := by
    unfold fixedDiskWeightS norm2 normSq2 dot2; fun_prop
  let f : (ℝ × Vec2) × (Vec2 × Vec2) → ℝ := fun x =>
    fixedDiskWeightS r x.2 * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖
  have hf_meas : Measurable f :=
    (hwS_cont.measurable.comp measurable_snd).mul (fd_ρS_meas_qp S s s').norm
  have hf_nn : ∀ x, 0 ≤ f x := fun x => mul_nonneg (fd_weightS_nonneg r x.2) (norm_nonneg _)
  have hgS_int := fd_gS_integrable hr
  have hIS_nn : 0 ≤ ∫ p : Vec2 × Vec2, fd_gS r p := integral_nonneg (fd_gS_nonneg r)
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂(μS'.prod volume) ≤
      ENNReal.ofReal ((K * ∫ p : Vec2 × Vec2, fd_gS r p) * Real.exp (-r * (|s| + |s'|))) := by
    rw [lintegral_prod_symm _ hf_meas.ennreal_ofReal.aemeasurable]
    have hinner : ∀ p : Vec2 × Vec2,
        ∫⁻ q : ℝ × Vec2, ENNReal.ofReal (f (q, p)) ∂μS' =
          ENNReal.ofReal (fixedDiskWeightS r p *
            ∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2), ‖S.ρ_S q s p.1 s' p.2‖ ∂S.μ_S) := by
      intro p
      have hmul : (fun q : ℝ × Vec2 => ENNReal.ofReal (f (q, p))) =
          fun q => ENNReal.ofReal (fixedDiskWeightS r p) *
            ENNReal.ofReal ‖S.ρ_S q s p.1 s' p.2‖ := by
        ext q; exact ENNReal.ofReal_mul (fd_weightS_nonneg r p)
      rw [hmul, lintegral_const_mul _ (fd_ρS_meas_q S s s' p.1 p.2).norm.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal (S.hρ_int s s' p.1 p.2).norm
          (Eventually.of_forall fun _ => norm_nonneg _),
        ← ENNReal.ofReal_mul (fd_weightS_nonneg r p)]
    simp_rw [hinner]
    calc ∫⁻ p : Vec2 × Vec2, ENNReal.ofReal (fixedDiskWeightS r p *
            ∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2), ‖S.ρ_S q s p.1 s' p.2‖ ∂S.μ_S)
        ≤ ∫⁻ p : Vec2 × Vec2, ENNReal.ofReal (K * Real.exp (-r * (|s| + |s'|)) * fd_gS r p) :=
          lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hρ_w s s' p)
      _ = ENNReal.ofReal (∫ p : Vec2 × Vec2, K * Real.exp (-r * (|s| + |s'|)) * fd_gS r p) :=
          (ofReal_integral_eq_lintegral_ofReal (hgS_int.const_mul _)
            (Eventually.of_forall fun p => mul_nonneg (by positivity) (fd_gS_nonneg r p))).symm
      _ = ENNReal.ofReal ((K * ∫ p : Vec2 × Vec2, fd_gS r p) * Real.exp (-r * (|s| + |s'|))) := by
          rw [integral_const_mul]; congr 1; ring
  have hfin : HasFiniteIntegral f (μS'.prod volume) := by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf_nn)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hint : Integrable f (μS'.prod volume) := ⟨hf_meas.aestronglyMeasurable, hfin⟩
  have hbd : (∫ x, f x ∂(μS'.prod volume)) ≤
      (K * ∫ p : Vec2 × Vec2, fd_gS r p) * Real.exp (-r * (|s| + |s'|)) := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf_nn),
      ENNReal.toReal_ofReal (integral_nonneg hf_nn),
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hK hIS_nn) (Real.exp_pos _).le)] at hle
    exact hle
  have hgood : ∀ᵐ q : ℝ × Vec2 ∂μS',
      (∫⁻ p : Vec2 × Vec2, ENNReal.ofReal (fixedDiskWeightS r p * ‖S.ρ_S q s p.1 s' p.2‖)) ≠ ⊤ := by
    have hlt : (∫⁻ q : ℝ × Vec2, ∫⁻ p : Vec2 × Vec2, ENNReal.ofReal (f (q, p)) ∂volume ∂μS') < ⊤ := by
      rw [← lintegral_prod _ hf_meas.ennreal_ofReal.aemeasurable]
      exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
    exact (ae_lt_top hf_meas.ennreal_ofReal.lintegral_prod_right' hlt.ne).mono fun _ h => h.ne
  exact ⟨hint, hbd, hgood⟩

private lemma fd_RDens_measurable (S : FixedDiskSystem) (r : ℝ) :
    Measurable (fun q : ℂ × Vec2 × ℝ × ℝ × CVec2 × CVec2 =>
      S.RDens r q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) := by
  have hwR_cont : Continuous (fixedDiskWeightR S.m r) := by
    unfold fixedDiskWeightR norm2 normSq2 dot2; fun_prop
  have hd_full : Measurable (fun x : (ℂ × Vec2 × ℝ × ℝ × CVec2 × CVec2) × (ℝ × Vec2 × Vec2) =>
      S.d_T x.2.1 x.1.2.1 x.1.2.2.1 x.2.2.1 x.1.2.2.2.1 x.2.2.2) :=
    S.hd_meas.comp (show Measurable (fun x : (ℂ × Vec2 × ℝ × ℝ × CVec2 × CVec2) × (ℝ × Vec2 × Vec2) =>
      (x.2.1, x.1.2.1, x.1.2.2.1, x.2.2.1, x.1.2.2.2.1, x.2.2.2)) by fun_prop)
  unfold FixedDiskSystem.RDens
  have hcond : MeasurableSet { q : ℂ × Vec2 × ℝ × ℝ × CVec2 × CVec2 |
      (∫⁻ p : ℝ × Vec2 × Vec2,
        ENNReal.ofReal (fixedDiskWeightR S.m r p *
          ‖S.d_T p.1 q.2.1 q.2.2.1 p.2.1 q.2.2.2.1 p.2.2‖)) ≠ ⊤ } := by
    have hm_in : Measurable (fun x : (ℂ × Vec2 × ℝ × ℝ × CVec2 × CVec2) × (ℝ × Vec2 × Vec2) =>
        ENNReal.ofReal (fixedDiskWeightR S.m r x.2 *
          ‖S.d_T x.2.1 x.1.2.1 x.1.2.2.1 x.2.2.1 x.1.2.2.2.1 x.2.2.2‖)) :=
      ((hwR_cont.measurable.comp measurable_snd).mul hd_full.norm).ennreal_ofReal
    exact (measurableSet_singleton (⊤ : ENNReal)).compl.preimage hm_in.lintegral_prod_right'
  have hint_m : Measurable (fun q : ℂ × Vec2 × ℝ × ℝ × CVec2 × CVec2 =>
      ∫ p : ℝ × Vec2 × Vec2,
        Complex.exp (q.1 * (p.1 : ℂ) + Complex.I * cdot2 q.2.2.2.2.1 (ofRealVec2 p.2.1) -
          Complex.I * cdot2 q.2.2.2.2.2 (ofRealVec2 p.2.2)) *
        S.d_T p.1 q.2.1 q.2.2.1 p.2.1 q.2.2.2.1 p.2.2) := by
    have hph : Measurable (fun x : (ℂ × Vec2 × ℝ × ℝ × CVec2 × CVec2) × (ℝ × Vec2 × Vec2) =>
        Complex.exp (x.1.1 * (x.2.1 : ℂ) + Complex.I * cdot2 x.1.2.2.2.2.1 (ofRealVec2 x.2.2.1) -
          Complex.I * cdot2 x.1.2.2.2.2.2 (ofRealVec2 x.2.2.2))) := by
      unfold cdot2 ofRealVec2; fun_prop
    exact (hph.mul hd_full).stronglyMeasurable.integral_prod_right'.measurable
  exact Measurable.ite hcond hint_m measurable_const

private lemma fd_nuDens_measurable (S : FixedDiskSystem) (r : ℝ) :
    Measurable (fun q : (ℝ × Vec2) × ℝ × ℝ × CVec2 × CVec2 =>
      S.nuDens r q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  have hwS_cont : Continuous (fixedDiskWeightS r) := by
    unfold fixedDiskWeightS norm2 normSq2 dot2; fun_prop
  have hρ_full : Measurable (fun x : ((ℝ × Vec2) × ℝ × ℝ × CVec2 × CVec2) × (Vec2 × Vec2) =>
      S.ρ_S x.1.1 x.1.2.1 x.2.1 x.1.2.2.1 x.2.2) :=
    S.hρ_meas.comp (show Measurable (fun x : ((ℝ × Vec2) × ℝ × ℝ × CVec2 × CVec2) × (Vec2 × Vec2) =>
      (x.1.1, x.1.2.1, x.2.1, x.1.2.2.1, x.2.2)) by fun_prop)
  unfold FixedDiskSystem.nuDens
  have hcond : MeasurableSet { q : (ℝ × Vec2) × ℝ × ℝ × CVec2 × CVec2 |
      (∫⁻ p : Vec2 × Vec2,
        ENNReal.ofReal (fixedDiskWeightS r p * ‖S.ρ_S q.1 q.2.1 p.1 q.2.2.1 p.2‖)) ≠ ⊤ } := by
    have hm_in : Measurable (fun x : ((ℝ × Vec2) × ℝ × ℝ × CVec2 × CVec2) × (Vec2 × Vec2) =>
        ENNReal.ofReal (fixedDiskWeightS r x.2 * ‖S.ρ_S x.1.1 x.1.2.1 x.2.1 x.1.2.2.1 x.2.2‖)) :=
      ((hwS_cont.measurable.comp measurable_snd).mul hρ_full.norm).ennreal_ofReal
    exact (measurableSet_singleton (⊤ : ENNReal)).compl.preimage hm_in.lintegral_prod_right'
  have hint_m : Measurable (fun q : (ℝ × Vec2) × ℝ × ℝ × CVec2 × CVec2 =>
      ∫ p : Vec2 × Vec2,
        Complex.exp (Complex.I * cdot2 q.2.2.2.1 (ofRealVec2 p.1) -
          Complex.I * cdot2 q.2.2.2.2 (ofRealVec2 p.2)) *
        S.ρ_S q.1 q.2.1 p.1 q.2.2.1 p.2) := by
    have hph : Measurable (fun x : ((ℝ × Vec2) × ℝ × ℝ × CVec2 × CVec2) × (Vec2 × Vec2) =>
        Complex.exp (Complex.I * cdot2 x.1.2.2.2.1 (ofRealVec2 x.2.1) -
          Complex.I * cdot2 x.1.2.2.2.2 (ofRealVec2 x.2.2))) := by
      unfold cdot2 ofRealVec2; fun_prop
    exact (hph.mul hρ_full).stronglyMeasurable.integral_prod_right'.measurable
  exact Measurable.ite hcond hint_m measurable_const

private lemma fd_RDens_pointwise_holo (S : FixedDiskSystem) (r : ℝ) (P : Vec2) (s s' : ℝ) :
    DifferentiableOn ℂ (fun w : ℂ × CVec2 × CVec2 => S.RDens r w.1 P s s' w.2.1 w.2.2)
      { w : ℂ × CVec2 × CVec2 |
        ‖w.1 - (2 * S.m : ℂ)‖ < r ∧ imNorm2 w.2.1 < r ∧ imNorm2 w.2.2 < r } := by
  have hcont_imNorm2 : Continuous imNorm2 := by unfold imNorm2 norm2 normSq2 dot2; fun_prop
  have hU_open : IsOpen { w : ℂ × CVec2 × CVec2 |
      ‖w.1 - (2 * S.m : ℂ)‖ < r ∧ imNorm2 w.2.1 < r ∧ imNorm2 w.2.2 < r } :=
    (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).inter
      ((isOpen_lt (hcont_imNorm2.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
        (isOpen_lt (hcont_imNorm2.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hL3_cont : Continuous fd_phaseCLM3 := by unfold fd_phaseCLM3; fun_prop
  have hwR_cont : Continuous (fixedDiskWeightR S.m r) := by
    unfold fixedDiskWeightR norm2 normSq2 dot2; fun_prop
  by_cases hgood : (∫⁻ p : ℝ × Vec2 × Vec2,
      ENNReal.ofReal (fixedDiskWeightR S.m r p * ‖S.d_T p.1 P s p.2.1 s' p.2.2‖)) ≠ ⊤
  · have hd_m := fd_dT_meas_p S P s s'
    have hM_int : Integrable (fun p : ℝ × Vec2 × Vec2 =>
        fixedDiskWeightR S.m r p * ‖S.d_T p.1 P s p.2.1 s' p.2.2‖) volume :=
      ⟨(hwR_cont.measurable.mul hd_m.norm).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p =>
          mul_nonneg (fd_weightR_nonneg S.m r p) (norm_nonneg _))]
        exact lt_top_iff_ne_top.mpr hgood⟩
    have hdiff := fd_differentiableOn_integral_cexp_joint hU_open fd_phaseCLM3
      (fun p => S.d_T p.1 P s p.2.1 s' p.2.2)
      (fun p => fixedDiskWeightR S.m r p * ‖S.d_T p.1 P s p.2.1 s' p.2.2‖)
      (fun w => ((ContinuousLinearMap.apply ℂ ℂ w).continuous.comp hL3_cont).aestronglyMeasurable)
      hL3_cont.aestronglyMeasurable hd_m.aestronglyMeasurable hM_int
      (fun w hw p => (fd_norm_exp_phase3_mul_le hw.1 hw.2.1 hw.2.2 p _).1)
      (fun w hw p => (fd_norm_exp_phase3_mul_le hw.1 hw.2.1 hw.2.2 p _).2)
    refine hdiff.congr fun w _ => ?_
    unfold FixedDiskSystem.RDens
    rw [ite_eq_left hgood]
    exact integral_congr_ae (Eventually.of_forall fun p => by dsimp only; rw [fd_phaseCLM3_apply])
  · refine (differentiableOn_const (0 : ℂ)).congr fun w _ => ?_
    unfold FixedDiskSystem.RDens
    rw [ite_eq_right hgood]

private lemma fd_nuDens_pointwise_holo (S : FixedDiskSystem) (r : ℝ) (q : ℝ × Vec2) (s s' : ℝ) :
    DifferentiableOn ℂ (fun w : CVec2 × CVec2 => S.nuDens r q s s' w.1 w.2)
      { w : CVec2 × CVec2 | imNorm2 w.1 < r ∧ imNorm2 w.2 < r } := by
  have hcont_imNorm2 : Continuous imNorm2 := by unfold imNorm2 norm2 normSq2 dot2; fun_prop
  have hU_open : IsOpen { w : CVec2 × CVec2 | imNorm2 w.1 < r ∧ imNorm2 w.2 < r } :=
    (isOpen_lt (hcont_imNorm2.comp continuous_fst) continuous_const).inter
      (isOpen_lt (hcont_imNorm2.comp continuous_snd) continuous_const)
  have hL2_cont : Continuous fd_phaseCLM2 := by unfold fd_phaseCLM2; fun_prop
  have hwS_cont : Continuous (fixedDiskWeightS r) := by
    unfold fixedDiskWeightS norm2 normSq2 dot2; fun_prop
  by_cases hgood : (∫⁻ p : Vec2 × Vec2,
      ENNReal.ofReal (fixedDiskWeightS r p * ‖S.ρ_S q s p.1 s' p.2‖)) ≠ ⊤
  · have hρ_m := fd_ρS_meas_p S q s s'
    have hM_int : Integrable (fun p : Vec2 × Vec2 =>
        fixedDiskWeightS r p * ‖S.ρ_S q s p.1 s' p.2‖) volume :=
      ⟨(hwS_cont.measurable.mul hρ_m.norm).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p =>
          mul_nonneg (fd_weightS_nonneg r p) (norm_nonneg _))]
        exact lt_top_iff_ne_top.mpr hgood⟩
    have hdiff := fd_differentiableOn_integral_cexp_joint hU_open fd_phaseCLM2
      (fun p => S.ρ_S q s p.1 s' p.2)
      (fun p => fixedDiskWeightS r p * ‖S.ρ_S q s p.1 s' p.2‖)
      (fun u => ((ContinuousLinearMap.apply ℂ ℂ u).continuous.comp hL2_cont).aestronglyMeasurable)
      hL2_cont.aestronglyMeasurable hρ_m.aestronglyMeasurable hM_int
      (fun u hu p => (fd_norm_exp_phase2_mul_le hu.1 hu.2 p _).1)
      (fun u hu p => (fd_norm_exp_phase2_mul_le hu.1 hu.2 p _).2)
    refine hdiff.congr fun u _ => ?_
    unfold FixedDiskSystem.nuDens
    rw [ite_eq_left hgood]
    exact integral_congr_ae (Eventually.of_forall fun p => by dsimp only; rw [fd_phaseCLM2_apply])
  · refine (differentiableOn_const (0 : ℂ)).congr fun u _ => ?_
    unfold FixedDiskSystem.nuDens
    rw [ite_eq_right hgood]

private lemma fd_tested_R_holo (S : FixedDiskSystem) (r : ℝ) (s s' : ℝ)
    (hd_int : Integrable (fun x : Vec2 × (ℝ × Vec2 × Vec2) =>
      fixedDiskWeightR S.m r x.2 * ‖S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2‖) (S.μ_R.prod volume))
    (hgood : ∀ᵐ P : Vec2 ∂S.μ_R,
      (∫⁻ p : ℝ × Vec2 × Vec2,
        ENNReal.ofReal (fixedDiskWeightR S.m r p * ‖S.d_T p.1 P s p.2.1 s' p.2.2‖)) ≠ ⊤)
    (φ : Vec2 → ℂ) (hφ_meas : Measurable φ) (M_φ : ℝ) (hφ_bd : ∀ P : Vec2, ‖φ P‖ ≤ M_φ) :
    DifferentiableOn ℂ (fun w : ℂ × CVec2 × CVec2 =>
        ∫ P : Vec2, φ P * S.RDens r w.1 P s s' w.2.1 w.2.2 ∂S.μ_R)
      { w : ℂ × CVec2 × CVec2 |
        ‖w.1 - (2 * S.m : ℂ)‖ < r ∧ imNorm2 w.2.1 < r ∧ imNorm2 w.2.2 < r } := by
  have hcont_imNorm2 : Continuous imNorm2 := by unfold imNorm2 norm2 normSq2 dot2; fun_prop
  have hU_open : IsOpen { w : ℂ × CVec2 × CVec2 |
      ‖w.1 - (2 * S.m : ℂ)‖ < r ∧ imNorm2 w.2.1 < r ∧ imNorm2 w.2.2 < r } :=
    (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).inter
      ((isOpen_lt (hcont_imNorm2.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
        (isOpen_lt (hcont_imNorm2.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hL3_cont : Continuous fd_phaseCLM3 := by unfold fd_phaseCLM3; fun_prop
  have hMφ_nn : 0 ≤ M_φ := le_trans (norm_nonneg _) (hφ_bd (0, 0))
  have hcoef_meas : Measurable (fun x : Vec2 × (ℝ × Vec2 × Vec2) =>
      φ x.1 * S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2) :=
    (hφ_meas.comp measurable_fst).mul (fd_dT_meas_Pp S s s')
  have hdiff_prod := fd_differentiableOn_integral_cexp_joint (μ := S.μ_R.prod volume) hU_open
    (fun x : Vec2 × (ℝ × Vec2 × Vec2) => fd_phaseCLM3 x.2)
    (fun x : Vec2 × (ℝ × Vec2 × Vec2) => φ x.1 * S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2)
    (fun x : Vec2 × (ℝ × Vec2 × Vec2) =>
      M_φ * (fixedDiskWeightR S.m r x.2 * ‖S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2‖))
    (fun w => ((ContinuousLinearMap.apply ℂ ℂ w).continuous.comp (hL3_cont.comp continuous_snd)).aestronglyMeasurable)
    (hL3_cont.comp continuous_snd).aestronglyMeasurable hcoef_meas.aestronglyMeasurable
    (hd_int.const_mul M_φ)
    (fun w hw x => by
      have h1 := (fd_norm_exp_phase3_mul_le hw.1 hw.2.1 hw.2.2 x.2
        (φ x.1 * S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2)).1
      rw [norm_mul (φ x.1)] at h1
      calc _ ≤ fixedDiskWeightR S.m r x.2 * (‖φ x.1‖ * ‖S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2‖) := h1
        _ ≤ fixedDiskWeightR S.m r x.2 * (M_φ * ‖S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2‖) := by
          have := fd_weightR_nonneg S.m r x.2; gcongr; exact hφ_bd x.1
        _ = _ := by ring)
    (fun w hw x => by
      have h1 := (fd_norm_exp_phase3_mul_le hw.1 hw.2.1 hw.2.2 x.2
        (φ x.1 * S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2)).2
      rw [norm_mul (φ x.1)] at h1
      calc _ ≤ fixedDiskWeightR S.m r x.2 * (‖φ x.1‖ * ‖S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2‖) := h1
        _ ≤ fixedDiskWeightR S.m r x.2 * (M_φ * ‖S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2‖) := by
          have := fd_weightR_nonneg S.m r x.2; gcongr; exact hφ_bd x.1
        _ = _ := by ring)
  refine hdiff_prod.congr fun w hw => ?_
  have hint_w : Integrable (fun x : Vec2 × (ℝ × Vec2 × Vec2) =>
      Complex.exp (fd_phaseCLM3 x.2 w) * (φ x.1 * S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2))
      (S.μ_R.prod volume) := by
    refine (hd_int.const_mul M_φ).mono'
      ((Complex.continuous_exp.comp ((ContinuousLinearMap.apply ℂ ℂ w).continuous.comp
        (hL3_cont.comp continuous_snd))).aestronglyMeasurable.mul hcoef_meas.aestronglyMeasurable) ?_
    filter_upwards with x
    have h1 := (fd_norm_exp_phase3_mul_le hw.1 hw.2.1 hw.2.2 x.2
      (φ x.1 * S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2)).1
    rw [norm_mul (φ x.1)] at h1
    calc _ ≤ fixedDiskWeightR S.m r x.2 * (‖φ x.1‖ * ‖S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2‖) := h1
      _ ≤ fixedDiskWeightR S.m r x.2 * (M_φ * ‖S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2‖) := by
        have := fd_weightR_nonneg S.m r x.2; gcongr; exact hφ_bd x.1
      _ = _ := by ring
  rw [integral_prod _ hint_w]
  refine integral_congr_ae (hgood.mono fun P hP => ?_)
  dsimp only [FixedDiskSystem.RDens]
  rw [ite_eq_left hP, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only; rw [fd_phaseCLM3_apply]; ring

private lemma fd_tested_S_holo (S : FixedDiskSystem) (r : ℝ) (s s' : ℝ)
    (hρ_int : Integrable (fun x : (ℝ × Vec2) × (Vec2 × Vec2) =>
      fixedDiskWeightS r x.2 * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖)
      ((S.μ_S.restrict (Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2))).prod volume))
    (hgood : ∀ᵐ q : ℝ × Vec2 ∂(S.μ_S.restrict (Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2))),
      (∫⁻ p : Vec2 × Vec2, ENNReal.ofReal (fixedDiskWeightS r p * ‖S.ρ_S q s p.1 s' p.2‖)) ≠ ⊤)
    (φ : Vec2 → ℂ) (hφ_meas : Measurable φ) (M_φ : ℝ) (hφ_bd : ∀ P : Vec2, ‖φ P‖ ≤ M_φ) :
    DifferentiableOn ℂ (fun w : ℂ × CVec2 × CVec2 =>
        ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
          φ q.2 * S.nuDens r q s s' w.2.1 w.2.2 / ((q.1 : ℂ) - w.1) ∂S.μ_S)
      { w : ℂ × CVec2 × CVec2 |
        w.1 ∉ (Complex.ofReal '' Set.Icc (2 * S.m) S.B) ∧
          imNorm2 w.2.1 < r ∧ imNorm2 w.2.2 < r } := by
  let μS' : Measure (ℝ × Vec2) := S.μ_S.restrict (Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2))
  have hcont_imNorm2 : Continuous imNorm2 := by unfold imNorm2 norm2 normSq2 dot2; fun_prop
  have hL2_cont : Continuous fd_phaseCLM2 := by unfold fd_phaseCLM2; fun_prop
  have hMφ_nn : 0 ≤ M_φ := le_trans (norm_nonneg _) (hφ_bd (0, 0))
  intro w₀ hw₀
  have hK_closed : IsClosed (Complex.ofReal '' Icc (2 * S.m) S.B) :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  obtain ⟨d, hd_pos, hball_compl⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl w₀.1 hw₀.1
  let δ : ℝ := d / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hdist_lb : ∀ z ∈ ball w₀.1 δ, ∀ E ∈ Icc (2 * S.m) S.B, δ ≤ ‖(E : ℂ) - z‖ := by
    intro z hz E hE
    have hE_not : (E : ℂ) ∉ ball w₀.1 d := fun hmem => hball_compl hmem ⟨E, hE, rfl⟩
    rw [mem_ball, not_lt] at hE_not
    have hz_lt : dist z w₀.1 < δ := mem_ball.mp hz
    have htri := dist_triangle (E : ℂ) z w₀.1
    rw [Complex.dist_eq (E : ℂ) z] at htri
    dsimp [δ] at hz_lt ⊢
    linarith
  let U_loc : Set (ℂ × CVec2 × CVec2) :=
    { w : ℂ × CVec2 × CVec2 | w.1 ∈ ball w₀.1 δ ∧ imNorm2 w.2.1 < r ∧ imNorm2 w.2.2 < r }
  have hU_loc : IsOpen U_loc :=
    (isOpen_ball.preimage continuous_fst).inter
      ((isOpen_lt (hcont_imNorm2.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
        (isOpen_lt (hcont_imNorm2.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hw₀_loc : w₀ ∈ U_loc := ⟨mem_ball_self hδ_pos, hw₀.2.1, hw₀.2.2⟩
  have hnhds : U_loc ∈ 𝓝 w₀ := hU_loc.mem_nhds hw₀_loc
  let fstCLM : (ℂ × CVec2 × CVec2) →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (CVec2 × CVec2)
  let sndCLM : (ℂ × CVec2 × CVec2) →L[ℂ] (CVec2 × CVec2) := ContinuousLinearMap.snd ℂ ℂ (CVec2 × CVec2)
  let G : (ℂ × CVec2 × CVec2) → (ℝ × Vec2) × (Vec2 × Vec2) → ℂ := fun w x =>
    ((x.1.1 : ℂ) - w.1)⁻¹ * Complex.exp (fd_phaseCLM2 x.2 w.2) * (φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2)
  let G' : (ℂ × CVec2 × CVec2) → (ℝ × Vec2) × (Vec2 × Vec2) → (ℂ × CVec2 × CVec2) →L[ℂ] ℂ := fun w x =>
    ((((x.1.1 : ℂ) - w.1) ^ 2)⁻¹ * Complex.exp (fd_phaseCLM2 x.2 w.2) *
      (φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2)) • fstCLM +
    (((x.1.1 : ℂ) - w.1)⁻¹ * Complex.exp (fd_phaseCLM2 x.2 w.2) *
      (φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2)) • ((fd_phaseCLM2 x.2).comp sndCLM)
  have hq_mem : ∀ᵐ x : (ℝ × Vec2) × (Vec2 × Vec2) ∂(μS'.prod volume), x.1.1 ∈ Icc (2 * S.m) S.B :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ))).mono
      fun _ hx => hx.1
  have hcoef_meas : Measurable (fun x : (ℝ × Vec2) × (Vec2 × Vec2) =>
      φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2) :=
    (hφ_meas.comp (measurable_snd.comp measurable_fst)).mul (fd_ρS_meas_qp S s s')
  have hmeas_G : ∀ w : ℂ × CVec2 × CVec2, AEStronglyMeasurable (G w) (μS'.prod volume) := fun w => by
    have h1 : Measurable (fun x : (ℝ × Vec2) × (Vec2 × Vec2) => ((x.1.1 : ℂ) - w.1)⁻¹) := by fun_prop
    have h2 : Measurable (fun x : (ℝ × Vec2) × (Vec2 × Vec2) => Complex.exp (fd_phaseCLM2 x.2 w.2)) :=
      (Complex.continuous_exp.comp ((ContinuousLinearMap.apply ℂ ℂ w.2).continuous.comp
        (hL2_cont.comp continuous_snd))).measurable
    exact ((h1.mul h2).mul hcoef_meas).aestronglyMeasurable
  have hmeas_G' : AEStronglyMeasurable (G' w₀) (μS'.prod volume) := by
    have h1 : Measurable (fun x : (ℝ × Vec2) × (Vec2 × Vec2) => (((x.1.1 : ℂ) - w₀.1) ^ 2)⁻¹) := by fun_prop
    have h2 : Measurable (fun x : (ℝ × Vec2) × (Vec2 × Vec2) => ((x.1.1 : ℂ) - w₀.1)⁻¹) := by fun_prop
    have h3 : Measurable (fun x : (ℝ × Vec2) × (Vec2 × Vec2) => Complex.exp (fd_phaseCLM2 x.2 w₀.2)) :=
      (Complex.continuous_exp.comp ((ContinuousLinearMap.apply ℂ ℂ w₀.2).continuous.comp
        (hL2_cont.comp continuous_snd))).measurable
    have hcomp : Continuous (fun x : (ℝ × Vec2) × (Vec2 × Vec2) => (fd_phaseCLM2 x.2).comp sndCLM) :=
      ((ContinuousLinearMap.compL ℂ (ℂ × CVec2 × CVec2) (CVec2 × CVec2) ℂ).flip sndCLM).continuous.comp
        (hL2_cont.comp continuous_snd)
    exact (((h1.mul h3).mul hcoef_meas).aestronglyMeasurable.smul aestronglyMeasurable_const).add
      (((h2.mul h3).mul hcoef_meas).aestronglyMeasurable.smul hcomp.aestronglyMeasurable)
  let K_dom : ℝ := ((δ ^ 2)⁻¹ + δ⁻¹) * M_φ
  have hdom_int : Integrable (fun x : (ℝ × Vec2) × (Vec2 × Vec2) =>
      K_dom * (fixedDiskWeightS r x.2 * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖)) (μS'.prod volume) :=
    hρ_int.const_mul K_dom
  have hG_int_loc : ∀ w ∈ U_loc, Integrable (G w) (μS'.prod volume) := by
    intro w hw
    refine (hρ_int.const_mul (δ⁻¹ * M_φ)).mono' (hmeas_G w) ?_
    filter_upwards [hq_mem] with x hx
    dsimp only [G]
    rw [mul_assoc, norm_mul, norm_inv]
    have hinv : ‖(x.1.1 : ℂ) - w.1‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ_pos (hdist_lb w.1 hw.1 x.1.1 hx)
    have h2 := (fd_norm_exp_phase2_mul_le hw.2.1 hw.2.2 x.2 (φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2)).1
    rw [norm_mul (φ x.1.2)] at h2
    calc ‖(x.1.1 : ℂ) - w.1‖⁻¹ *
          ‖Complex.exp (fd_phaseCLM2 x.2 w.2) * (φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2)‖
        ≤ δ⁻¹ * (fixedDiskWeightS r x.2 * (‖φ x.1.2‖ * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖)) :=
          mul_le_mul hinv h2 (norm_nonneg _) (by positivity)
      _ ≤ δ⁻¹ * (fixedDiskWeightS r x.2 * (M_φ * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖)) := by
          have := fd_weightS_nonneg r x.2; gcongr; exact hφ_bd x.1.2
      _ = _ := by ring
  have hderiv_prod : HasFDerivAt (fun w => ∫ x, G w x ∂(μS'.prod volume))
      (∫ x, G' w₀ x ∂(μS'.prod volume)) w₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := G) (F' := G') hnhds
      (Eventually.of_forall hmeas_G) (hG_int_loc w₀ hw₀_loc) hmeas_G'
      (bound := fun x => K_dom * (fixedDiskWeightS r x.2 * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖))
      ?_ hdom_int ?_
    · filter_upwards [hq_mem] with x hx w hw
      dsimp only [G']
      have hlb : δ ≤ ‖(x.1.1 : ℂ) - w.1‖ := hdist_lb w.1 hw.1 x.1.1 hx
      have hinv1 : ‖(x.1.1 : ℂ) - w.1‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ_pos hlb
      have hinv2 : ‖((x.1.1 : ℂ) - w.1) ^ 2‖⁻¹ ≤ (δ ^ 2)⁻¹ := by
        rw [norm_pow]; exact inv_anti₀ (pow_pos hδ_pos 2) (pow_le_pow_left₀ hδ_pos.le hlb 2)
      have hfst_n : ‖fstCLM‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simpa [fstCLM] using norm_fst_le v)
      have hsnd_n : ‖sndCLM‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simpa [sndCLM] using norm_snd_le v)
      have hp1 := (fd_norm_exp_phase2_mul_le hw.2.1 hw.2.2 x.2 (φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2)).1
      have hp2 := (fd_norm_exp_phase2_mul_le hw.2.1 hw.2.2 x.2 (φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2)).2
      have hfw_nn : 0 ≤ fixedDiskWeightS r x.2 := fd_weightS_nonneg r x.2
      have ht1 : ‖((((x.1.1 : ℂ) - w.1) ^ 2)⁻¹ * Complex.exp (fd_phaseCLM2 x.2 w.2) *
          (φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2)) • fstCLM‖ ≤
          (δ ^ 2)⁻¹ * M_φ * (fixedDiskWeightS r x.2 * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖) := by
        rw [norm_smul, mul_assoc, norm_mul, norm_inv]
        calc ‖((x.1.1 : ℂ) - w.1) ^ 2‖⁻¹ *
              ‖Complex.exp (fd_phaseCLM2 x.2 w.2) * (φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2)‖ * ‖fstCLM‖
            ≤ ((δ ^ 2)⁻¹ * (fixedDiskWeightS r x.2 * ‖φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2‖)) * 1 :=
              mul_le_mul (mul_le_mul hinv2 hp1 (norm_nonneg _) (by positivity)) hfst_n (norm_nonneg _) (by positivity)
          _ ≤ (δ ^ 2)⁻¹ * (fixedDiskWeightS r x.2 * (M_φ * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖)) := by
              rw [mul_one, norm_mul]; gcongr; exact hφ_bd x.1.2
          _ = _ := by ring
      have ht2 : ‖(((x.1.1 : ℂ) - w.1)⁻¹ * Complex.exp (fd_phaseCLM2 x.2 w.2) *
          (φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2)) • ((fd_phaseCLM2 x.2).comp sndCLM)‖ ≤
          δ⁻¹ * M_φ * (fixedDiskWeightS r x.2 * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖) := by
        rw [norm_smul, mul_assoc, norm_mul, norm_inv]
        have hcomp_n : ‖(fd_phaseCLM2 x.2).comp sndCLM‖ ≤ ‖fd_phaseCLM2 x.2‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hsnd_n)
        calc ‖(x.1.1 : ℂ) - w.1‖⁻¹ *
              ‖Complex.exp (fd_phaseCLM2 x.2 w.2) * (φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2)‖ *
              ‖(fd_phaseCLM2 x.2).comp sndCLM‖
            ≤ δ⁻¹ * (‖fd_phaseCLM2 x.2‖ *
                ‖Complex.exp (fd_phaseCLM2 x.2 w.2) * (φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2)‖) := by
              have hreorder : ‖(x.1.1 : ℂ) - w.1‖⁻¹ *
                  ‖Complex.exp (fd_phaseCLM2 x.2 w.2) * (φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2)‖ *
                  ‖(fd_phaseCLM2 x.2).comp sndCLM‖ =
                  ‖(x.1.1 : ℂ) - w.1‖⁻¹ * (‖(fd_phaseCLM2 x.2).comp sndCLM‖ *
                    ‖Complex.exp (fd_phaseCLM2 x.2 w.2) * (φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2)‖) := by ring
              rw [hreorder]
              exact mul_le_mul hinv1 (mul_le_mul_of_nonneg_right hcomp_n (norm_nonneg _))
                (by positivity) (by positivity)
          _ ≤ δ⁻¹ * (fixedDiskWeightS r x.2 * ‖φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2‖) :=
              mul_le_mul_of_nonneg_left hp2 (by positivity)
          _ ≤ δ⁻¹ * (fixedDiskWeightS r x.2 * (M_φ * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖)) := by
              rw [norm_mul]; gcongr; exact hφ_bd x.1.2
          _ = _ := by ring
      calc ‖G' w x‖ ≤ _ := norm_add_le _ _
        _ ≤ (δ ^ 2)⁻¹ * M_φ * (fixedDiskWeightS r x.2 * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖) +
            δ⁻¹ * M_φ * (fixedDiskWeightS r x.2 * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖) := add_le_add ht1 ht2
        _ = K_dom * (fixedDiskWeightS r x.2 * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖) := by dsimp [K_dom]; ring
    · filter_upwards [hq_mem] with x hx w hw
      have hne : (x.1.1 : ℂ) - w.1 ≠ 0 := by
        intro h0; have := hdist_lb w.1 hw.1 x.1.1 hx; rw [h0, norm_zero] at this; linarith
      have hd_inv1 : HasDerivAt (fun z : ℂ => ((x.1.1 : ℂ) - z)⁻¹) ((((x.1.1 : ℂ) - w.1) ^ 2)⁻¹) w.1 := by
        have h1 : HasDerivAt (fun z : ℂ => (x.1.1 : ℂ) - z) (-1) w.1 :=
          (hasDerivAt_id w.1).const_sub (x.1.1 : ℂ)
        have h2 := h1.inv hne
        have hval : -(-1 : ℂ) / ((x.1.1 : ℂ) - w.1) ^ 2 = (((x.1.1 : ℂ) - w.1) ^ 2)⁻¹ := by
          rw [neg_neg, one_div]
        rwa [hval] at h2
      have hd_inv : HasFDerivAt (fun v : ℂ × CVec2 × CVec2 => ((x.1.1 : ℂ) - v.1)⁻¹)
          ((((x.1.1 : ℂ) - w.1) ^ 2)⁻¹ • fstCLM) w :=
        hd_inv1.comp_hasFDerivAt w fstCLM.hasFDerivAt
      have hd_exp : HasFDerivAt (fun v : ℂ × CVec2 × CVec2 => Complex.exp (fd_phaseCLM2 x.2 v.2))
          (Complex.exp (fd_phaseCLM2 x.2 w.2) • ((fd_phaseCLM2 x.2).comp sndCLM)) w :=
        (Complex.hasDerivAt_exp _).comp_hasFDerivAt w ((fd_phaseCLM2 x.2).comp sndCLM).hasFDerivAt
      have hd_prod := (hd_inv.mul hd_exp).mul_const (φ x.1.2 * S.ρ_S x.1 s x.2.1 s' x.2.2)
      convert hd_prod using 1
      apply ContinuousLinearMap.ext
      intro dw
      simp [G', fstCLM, sndCLM, smul_eq_mul]; ring
  have hev_eq : (fun w : ℂ × CVec2 × CVec2 =>
      ∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2),
        φ q.2 * S.nuDens r q s s' w.2.1 w.2.2 / ((q.1 : ℂ) - w.1) ∂S.μ_S) =ᶠ[𝓝 w₀]
      (fun w => ∫ x, G w x ∂(μS'.prod volume)) := by
    filter_upwards [hnhds] with w hw
    change (∫ q, φ q.2 * S.nuDens r q s s' w.2.1 w.2.2 / ((q.1 : ℂ) - w.1) ∂μS') = _
    rw [integral_prod _ (hG_int_loc w hw)]
    refine integral_congr_ae (hgood.mono fun q hq => ?_)
    dsimp only [FixedDiskSystem.nuDens]
    rw [ite_eq_left hq, div_eq_mul_inv, mul_right_comm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only [G]; rw [fd_phaseCLM2_apply]; ring
  exact (hderiv_prod.congr_of_eventuallyEq hev_eq).differentiableAt.differentiableWithinAt

private lemma fd_L1_bounds (S : FixedDiskSystem) {r C_R C_S : ℝ}
    (z : ℂ) (s s' : ℝ) (k k' : CVec2)
    (hz : ‖z - (2 * S.m : ℂ)‖ < r) (hk : imNorm2 k < r) (hk' : imNorm2 k' < r)
    (hd_int : Integrable (fun x : Vec2 × (ℝ × Vec2 × Vec2) =>
      fixedDiskWeightR S.m r x.2 * ‖S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2‖) (S.μ_R.prod volume))
    (hd_bd : (∫ x : Vec2 × (ℝ × Vec2 × Vec2),
      fixedDiskWeightR S.m r x.2 * ‖S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2‖ ∂(S.μ_R.prod volume)) ≤
      C_R * Real.exp (-r * (|s| + |s'|)))
    (hρ_int : Integrable (fun x : (ℝ × Vec2) × (Vec2 × Vec2) =>
      fixedDiskWeightS r x.2 * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖)
      ((S.μ_S.restrict (Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2))).prod volume))
    (hρ_bd : (∫ x : (ℝ × Vec2) × (Vec2 × Vec2),
      fixedDiskWeightS r x.2 * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖
        ∂((S.μ_S.restrict (Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2))).prod volume)) ≤
      C_S * Real.exp (-r * (|s| + |s'|))) :
    Integrable (fun P : Vec2 => S.RDens r z P s s' k k') S.μ_R ∧
    IntegrableOn (fun q : ℝ × Vec2 => S.nuDens r q s s' k k')
      (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)) S.μ_S ∧
    (∫ P : Vec2, ‖S.RDens r z P s s' k k'‖ ∂S.μ_R) +
      (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), ‖S.nuDens r q s s' k k'‖ ∂S.μ_S) ≤
      (C_R + C_S) * Real.exp (-r * (|s| + |s'|)) := by
  let μS' : Measure (ℝ × Vec2) := S.μ_S.restrict (Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2))
  have hwR_cont : Continuous (fixedDiskWeightR S.m r) := by
    unfold fixedDiskWeightR norm2 normSq2 dot2; fun_prop
  have hwS_cont : Continuous (fixedDiskWeightS r) := by
    unfold fixedDiskWeightS norm2 normSq2 dot2; fun_prop
  have hR_meas : AEStronglyMeasurable (fun P : Vec2 => S.RDens r z P s s' k k') S.μ_R :=
    ((fd_RDens_measurable S r).comp
      (show Measurable (fun P : Vec2 => (z, P, s, s', k, k')) by fun_prop)).aestronglyMeasurable
  have hR_dom : ∀ P : Vec2, ‖S.RDens r z P s s' k k'‖ ≤
      ∫ p : ℝ × Vec2 × Vec2, fixedDiskWeightR S.m r p * ‖S.d_T p.1 P s p.2.1 s' p.2.2‖ := by
    intro P
    unfold FixedDiskSystem.RDens
    split_ifs with hgood
    · have hM_int : Integrable (fun p : ℝ × Vec2 × Vec2 =>
          fixedDiskWeightR S.m r p * ‖S.d_T p.1 P s p.2.1 s' p.2.2‖) volume :=
        ⟨(hwR_cont.measurable.mul (fd_dT_meas_p S P s s').norm).aestronglyMeasurable, by
          rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p =>
            mul_nonneg (fd_weightR_nonneg S.m r p) (norm_nonneg _))]
          exact lt_top_iff_ne_top.mpr hgood⟩
      calc ‖∫ p : ℝ × Vec2 × Vec2, Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
              Complex.I * cdot2 k' (ofRealVec2 p.2.2)) * S.d_T p.1 P s p.2.1 s' p.2.2‖
          ≤ ∫ p : ℝ × Vec2 × Vec2, ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
              Complex.I * cdot2 k' (ofRealVec2 p.2.2)) * S.d_T p.1 P s p.2.1 s' p.2.2‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ p : ℝ × Vec2 × Vec2, fixedDiskWeightR S.m r p * ‖S.d_T p.1 P s p.2.1 s' p.2.2‖ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hM_int
              (Eventually.of_forall fun p => by
                dsimp only
                rw [← fd_phaseCLM3_apply p (z, k, k')]
                exact (fd_norm_exp_phase3_mul_le (w := (z, k, k')) hz hk hk' p _).1)
    · rw [norm_zero]
      exact integral_nonneg fun p => mul_nonneg (fd_weightR_nonneg S.m r p) (norm_nonneg _)
  have hR_dom_int := hd_int.integral_prod_left
  have hR_int : Integrable (fun P : Vec2 => S.RDens r z P s s' k k') S.μ_R :=
    hR_dom_int.mono' hR_meas (Eventually.of_forall hR_dom)
  have hR_bd : (∫ P : Vec2, ‖S.RDens r z P s s' k k'‖ ∂S.μ_R) ≤ C_R * Real.exp (-r * (|s| + |s'|)) := by
    calc ∫ P : Vec2, ‖S.RDens r z P s s' k k'‖ ∂S.μ_R
        ≤ ∫ P : Vec2, ∫ p : ℝ × Vec2 × Vec2,
            fixedDiskWeightR S.m r p * ‖S.d_T p.1 P s p.2.1 s' p.2.2‖ ∂volume ∂S.μ_R :=
          integral_mono hR_int.norm hR_dom_int hR_dom
      _ = ∫ x : Vec2 × (ℝ × Vec2 × Vec2),
            fixedDiskWeightR S.m r x.2 * ‖S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2‖ ∂(S.μ_R.prod volume) :=
          (integral_prod _ hd_int).symm
      _ ≤ C_R * Real.exp (-r * (|s| + |s'|)) := hd_bd
  have hS_meas : AEStronglyMeasurable (fun q : ℝ × Vec2 => S.nuDens r q s s' k k') μS' :=
    ((fd_nuDens_measurable S r).comp
      (show Measurable (fun q : ℝ × Vec2 => (q, s, s', k, k')) by fun_prop)).aestronglyMeasurable
  have hS_dom : ∀ q : ℝ × Vec2, ‖S.nuDens r q s s' k k'‖ ≤
      ∫ p : Vec2 × Vec2, fixedDiskWeightS r p * ‖S.ρ_S q s p.1 s' p.2‖ := by
    intro q
    unfold FixedDiskSystem.nuDens
    split_ifs with hgood
    · have hM_int : Integrable (fun p : Vec2 × Vec2 =>
          fixedDiskWeightS r p * ‖S.ρ_S q s p.1 s' p.2‖) volume :=
        ⟨(hwS_cont.measurable.mul (fd_ρS_meas_p S q s s').norm).aestronglyMeasurable, by
          rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p =>
            mul_nonneg (fd_weightS_nonneg r p) (norm_nonneg _))]
          exact lt_top_iff_ne_top.mpr hgood⟩
      calc ‖∫ p : Vec2 × Vec2, Complex.exp (Complex.I * cdot2 k (ofRealVec2 p.1) -
              Complex.I * cdot2 k' (ofRealVec2 p.2)) * S.ρ_S q s p.1 s' p.2‖
          ≤ ∫ p : Vec2 × Vec2, ‖Complex.exp (Complex.I * cdot2 k (ofRealVec2 p.1) -
              Complex.I * cdot2 k' (ofRealVec2 p.2)) * S.ρ_S q s p.1 s' p.2‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ p : Vec2 × Vec2, fixedDiskWeightS r p * ‖S.ρ_S q s p.1 s' p.2‖ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hM_int
              (Eventually.of_forall fun p => by
                dsimp only
                rw [← fd_phaseCLM2_apply p (k, k')]
                exact (fd_norm_exp_phase2_mul_le (u := (k, k')) hk hk' p _).1)
    · rw [norm_zero]
      exact integral_nonneg fun p => mul_nonneg (fd_weightS_nonneg r p) (norm_nonneg _)
  have hS_dom_int := hρ_int.integral_prod_left
  have hS_int : IntegrableOn (fun q : ℝ × Vec2 => S.nuDens r q s s' k k')
      (Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2)) S.μ_S :=
    hS_dom_int.mono' hS_meas (Eventually.of_forall hS_dom)
  have hS_bd : (∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2), ‖S.nuDens r q s s' k k'‖ ∂S.μ_S) ≤
      C_S * Real.exp (-r * (|s| + |s'|)) := by
    calc ∫ q, ‖S.nuDens r q s s' k k'‖ ∂μS'
        ≤ ∫ q, ∫ p : Vec2 × Vec2, fixedDiskWeightS r p * ‖S.ρ_S q s p.1 s' p.2‖ ∂volume ∂μS' :=
          integral_mono hS_int.norm hS_dom_int hS_dom
      _ = ∫ x : (ℝ × Vec2) × (Vec2 × Vec2),
            fixedDiskWeightS r x.2 * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖ ∂(μS'.prod volume) :=
          (integral_prod _ hρ_int).symm
      _ ≤ C_S * Real.exp (-r * (|s| + |s'|)) := hρ_bd
  refine ⟨hR_int, hS_int, ?_⟩
  linarith

private lemma fd_lhp_tested_identity (S : FixedDiskSystem)
    (WNorm : ℝ → Vec2 → ℝ) (hWNorm_nn : ∀ s y, 0 ≤ WNorm s y)
    (hc_int : ∀ T s s' : ℝ, ∀ y y' : Vec2,
      IntegrableOn (fun P : Vec2 => fixedDiskCT S.fourCurrent.Uj_dens T P s y s' y') (ball2 S.rP) volume)
    {C_W c_W C_ν K_R r : ℝ}
    (hCW_pos : 0 < C_W) (hCν_pos : 0 < C_ν) (hKR_nn : 0 ≤ K_R) (hr_pos : 0 < r) (hr_cW : r ≤ c_W / 2)
    (hW : ∀ s : ℝ, ∀ y : Vec2, WNorm s y ≤ C_W * Real.exp (-c_W * (|s| + norm2 y)))
    (hρ_tv : ∀ s s' : ℝ, ∀ y y' : Vec2,
      (∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2), ‖S.ρ_S q s y s' y'‖ ∂S.μ_S) ≤
        C_ν * WNorm s y * WNorm s' y')
    (hDT_w : ∀ s s' : ℝ, ∀ p : ℝ × Vec2 × Vec2,
      fixedDiskWeightR S.m r p * S.DT_TV p.1 s p.2.1 s' p.2.2 ≤
        K_R * Real.exp (-r * (|s| + |s'|)) * fd_gR r p)
    (z : ℂ) (s s' : ℝ) (k k' : CVec2)
    (hz : ‖z - (2 * S.m : ℂ)‖ < r) (hre : z.re < 2 * S.m) (hk : imNorm2 k < r) (hk' : imNorm2 k' < r)
    (hd_int : Integrable (fun x : Vec2 × (ℝ × Vec2 × Vec2) =>
      fixedDiskWeightR S.m r x.2 * ‖S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2‖) (S.μ_R.prod volume))
    (hgoodR : ∀ᵐ P : Vec2 ∂S.μ_R,
      (∫⁻ p : ℝ × Vec2 × Vec2,
        ENNReal.ofReal (fixedDiskWeightR S.m r p * ‖S.d_T p.1 P s p.2.1 s' p.2.2‖)) ≠ ⊤)
    (hρ_int : Integrable (fun x : (ℝ × Vec2) × (Vec2 × Vec2) =>
      fixedDiskWeightS r x.2 * ‖S.ρ_S x.1 s x.2.1 s' x.2.2‖)
      ((S.μ_S.restrict (Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2))).prod volume))
    (hgoodS : ∀ᵐ q : ℝ × Vec2 ∂(S.μ_S.restrict (Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2))),
      (∫⁻ p : Vec2 × Vec2, ENNReal.ofReal (fixedDiskWeightS r p * ‖S.ρ_S q s p.1 s' p.2‖)) ≠ ⊤) :
    Integrable (fun p : Vec2 × (ℝ × Vec2 × Vec2) =>
      Complex.exp (z * (p.2.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 p.2.2.2)) *
      S.c_T p.2.1 p.1 s p.2.2.1 s' p.2.2.2) ((volume.restrict (ball2 S.rP)).prod volume) ∧
    ∀ (φ : Vec2 → ℂ), Measurable φ → (∃ M_φ : ℝ, ∀ P : Vec2, ‖φ P‖ ≤ M_φ) →
      (∀ P : Vec2, ¬ norm2 P < S.rP → φ P = 0) →
      (∫ P in ball2 S.rP, φ P * S.JVal z P s k s' k') =
        (∫ P : Vec2, φ P * S.RDens r z P s s' k k' ∂S.μ_R) +
        (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
          φ q.2 * S.nuDens r q s s' k k' / ((q.1 : ℂ) - z) ∂S.μ_S) := by
  let μS' : Measure (ℝ × Vec2) := S.μ_S.restrict (Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2))
  have hc_prod_meas : Measurable (fun x : Vec2 × (ℝ × Vec2 × Vec2) =>
      Complex.exp (z * (x.2.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 x.2.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 x.2.2.2)) * S.c_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2) := by
    have hph : Measurable (fun x : Vec2 × (ℝ × Vec2 × Vec2) =>
        Complex.exp (z * (x.2.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 x.2.2.1) -
          Complex.I * cdot2 k' (ofRealVec2 x.2.2.2))) := by
      unfold cdot2 ofRealVec2; fun_prop
    have hc_m : Measurable (fun x : Vec2 × (ℝ × Vec2 × Vec2) => S.c_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2) :=
      (fixedDiskCT_measurable S.fourCurrent).comp
        (show Measurable (fun x : Vec2 × (ℝ × Vec2 × Vec2) => (x.2.1, x.1, s, x.2.2.1, s', x.2.2.2)) by fun_prop)
    exact hph.mul hc_m
  have hphase_re_bound : ∀ p : ℝ × Vec2 × Vec2,
      ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 p.2.2))‖ ≤
      Real.exp (z.re * p.1 + r * (norm2 p.2.1 + norm2 p.2.2)) := by
    intro ⟨T, y, y'⟩
    rw [sub_eq_add_neg, add_assoc, Complex.exp_add, Complex.exp_add, norm_mul, norm_mul]
    have h1 : ‖Complex.exp (z * (T : ℂ))‖ = Real.exp (z.re * T) := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hy1 : 0 ≤ norm2 y := Real.sqrt_nonneg _
    have hy2 : 0 ≤ norm2 y' := Real.sqrt_nonneg _
    have h2 := (fd_norm_cexp_I_cdot2_le k y).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk.le hy1))
    have h3 := (fd_norm_cexp_neg_I_cdot2_le k' y').trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk'.le hy2))
    rw [h1]
    calc Real.exp (z.re * T) * (‖Complex.exp (Complex.I * cdot2 k (ofRealVec2 y))‖ *
          ‖Complex.exp (-(Complex.I * cdot2 k' (ofRealVec2 y')))‖)
        ≤ Real.exp (z.re * T) * (Real.exp (r * norm2 y) * Real.exp (r * norm2 y')) := by gcongr
      _ = Real.exp (z.re * T + r * (norm2 y + norm2 y')) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hT_low_int : Integrable (fun T : ℝ => if 0 ≤ T then Real.exp ((z.re - 2 * S.m) * T) else 0) volume := by
    have hind : (fun T : ℝ => if 0 ≤ T then Real.exp ((z.re - 2 * S.m) * T) else 0) =
        (Ici (0 : ℝ)).indicator (fun T => Real.exp ((z.re - 2 * S.m) * T)) := by
      ext T; simp [Set.indicator_apply]
    rw [hind, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_mul_Ioi (by linarith) 0
  have hlow_int : Integrable (fun p : ℝ × Vec2 × Vec2 =>
      (if 0 ≤ p.1 then Real.exp ((z.re - 2 * S.m) * p.1) else 0) *
        (Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2))) volume :=
    hT_low_int.mul_prod ((fd_integrable_exp_neg_mul_norm2 hr_pos).mul_prod (fd_integrable_exp_neg_mul_norm2 hr_pos))
  have hc_prod_int : Integrable (fun x : Vec2 × (ℝ × Vec2 × Vec2) =>
      Complex.exp (z * (x.2.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 x.2.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 x.2.2.2)) * S.c_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2)
      ((volume.restrict (ball2 S.rP)).prod volume) := by
    refine ⟨hc_prod_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, lintegral_prod_symm _ hc_prod_meas.norm.ennreal_ofReal.aemeasurable]
    have hinner : ∀ p : ℝ × Vec2 × Vec2,
        ∫⁻ P : Vec2, ENNReal.ofReal ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
            Complex.I * cdot2 k' (ofRealVec2 p.2.2)) * S.c_T p.1 P s p.2.1 s' p.2.2‖
            ∂(volume.restrict (ball2 S.rP)) ≤
          ENNReal.ofReal (K_R * Real.exp (-r * (|s| + |s'|)) * fd_gR r p +
            C_ν * C_W ^ 2 * Real.exp (-c_W * (|s| + |s'|)) *
              ((if 0 ≤ p.1 then Real.exp ((z.re - 2 * S.m) * p.1) else 0) *
                (Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2)))) := by
      intro p
      have hph_nn : 0 ≤ ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
          Complex.I * cdot2 k' (ofRealVec2 p.2.2))‖ := norm_nonneg _
      have hmul : (fun P : Vec2 => ENNReal.ofReal ‖Complex.exp (z * (p.1 : ℂ) +
            Complex.I * cdot2 k (ofRealVec2 p.2.1) - Complex.I * cdot2 k' (ofRealVec2 p.2.2)) *
            S.c_T p.1 P s p.2.1 s' p.2.2‖) =
          fun P => ENNReal.ofReal ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
            Complex.I * cdot2 k' (ofRealVec2 p.2.2))‖ * ENNReal.ofReal ‖S.c_T p.1 P s p.2.1 s' p.2.2‖ := by
        ext P; rw [norm_mul, ENNReal.ofReal_mul hph_nn]
      rw [hmul]
      change (∫⁻ P : Vec2, ENNReal.ofReal ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
          Complex.I * cdot2 k' (ofRealVec2 p.2.2))‖ *
          ENNReal.ofReal ‖fixedDiskCT S.fourCurrent.Uj_dens p.1 P s p.2.1 s' p.2.2‖
          ∂(volume.restrict (ball2 S.rP))) ≤ _
      rw [lintegral_const_mul _ (fixedDiskCT_measurable_P S.fourCurrent p.1 s s' p.2.1 p.2.2).norm.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal (hc_int p.1 s s' p.2.1 p.2.2).norm
          (Eventually.of_forall fun _ => norm_nonneg _),
        ← ENNReal.ofReal_mul hph_nn]
      apply ENNReal.ofReal_le_ofReal
      have hcL1 := fd_cT_L1_bound S WNorm hc_int C_ν hCν_pos hρ_tv p.1 s s' p.2.1 p.2.2
      have hph_wR : ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
          Complex.I * cdot2 k' (ofRealVec2 p.2.2))‖ ≤ fixedDiskWeightR S.m r p := by
        have h1 := (fd_norm_exp_phase3_mul_le (w := (z, k, k')) hz hk hk' p (1 : ℂ)).1
        rw [mul_one, norm_one, mul_one, fd_phaseCLM3_apply] at h1
        exact h1
      have hterm1 : ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
            Complex.I * cdot2 k' (ofRealVec2 p.2.2))‖ * S.DT_TV p.1 s p.2.1 s' p.2.2 ≤
          K_R * Real.exp (-r * (|s| + |s'|)) * fd_gR r p :=
        (mul_le_mul_of_nonneg_right hph_wR (integral_nonneg fun _ => norm_nonneg _)).trans
          (hDT_w s s' p)
      have hterm2 : ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
            Complex.I * cdot2 k' (ofRealVec2 p.2.2))‖ *
          (if 0 ≤ p.1 then C_ν * Real.exp (-2 * S.m * p.1) * WNorm s p.2.1 * WNorm s' p.2.2 else 0) ≤
          C_ν * C_W ^ 2 * Real.exp (-c_W * (|s| + |s'|)) *
            ((if 0 ≤ p.1 then Real.exp ((z.re - 2 * S.m) * p.1) else 0) *
              (Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2))) := by
        split_ifs with hT
        · have hy1 : 0 ≤ norm2 p.2.1 := Real.sqrt_nonneg _
          have hy2 : 0 ≤ norm2 p.2.2 := Real.sqrt_nonneg _
          have hW1 := hW s p.2.1
          have hW2 := hW s' p.2.2
          have hph := hphase_re_bound p
          have hexp : z.re * p.1 + r * (norm2 p.2.1 + norm2 p.2.2) + (-2 * S.m * p.1) +
              (-c_W * (|s| + norm2 p.2.1)) + (-c_W * (|s'| + norm2 p.2.2)) ≤
              -c_W * (|s| + |s'|) + (z.re - 2 * S.m) * p.1 + (-r * norm2 p.2.1 + -r * norm2 p.2.2) := by
            nlinarith [hr_cW, hy1, hy2]
          have hlhs_exp :
              Real.exp (z.re * p.1 + r * (norm2 p.2.1 + norm2 p.2.2)) * Real.exp (-2 * S.m * p.1) *
                Real.exp (-c_W * (|s| + norm2 p.2.1)) * Real.exp (-c_W * (|s'| + norm2 p.2.2)) =
              Real.exp (z.re * p.1 + r * (norm2 p.2.1 + norm2 p.2.2) + (-2 * S.m * p.1) +
                (-c_W * (|s| + norm2 p.2.1)) + (-c_W * (|s'| + norm2 p.2.2))) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          have hrhs_exp :
              Real.exp (-c_W * (|s| + |s'|) + (z.re - 2 * S.m) * p.1 +
                (-r * norm2 p.2.1 + -r * norm2 p.2.2)) =
              Real.exp (-c_W * (|s| + |s'|)) * Real.exp ((z.re - 2 * S.m) * p.1) *
                Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
          calc ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
                  Complex.I * cdot2 k' (ofRealVec2 p.2.2))‖ *
                (C_ν * Real.exp (-2 * S.m * p.1) * WNorm s p.2.1 * WNorm s' p.2.2)
              ≤ Real.exp (z.re * p.1 + r * (norm2 p.2.1 + norm2 p.2.2)) *
                (C_ν * Real.exp (-2 * S.m * p.1) * (C_W * Real.exp (-c_W * (|s| + norm2 p.2.1))) *
                  (C_W * Real.exp (-c_W * (|s'| + norm2 p.2.2)))) := by
                have hnn_W1 : 0 ≤ WNorm s p.2.1 := hWNorm_nn _ _
                have hnn_W2 : 0 ≤ WNorm s' p.2.2 := hWNorm_nn _ _
                gcongr
            _ = C_ν * C_W ^ 2 *
                (Real.exp (z.re * p.1 + r * (norm2 p.2.1 + norm2 p.2.2)) * Real.exp (-2 * S.m * p.1) *
                  Real.exp (-c_W * (|s| + norm2 p.2.1)) * Real.exp (-c_W * (|s'| + norm2 p.2.2))) := by ring
            _ = C_ν * C_W ^ 2 * Real.exp (z.re * p.1 + r * (norm2 p.2.1 + norm2 p.2.2) +
                  (-2 * S.m * p.1) + (-c_W * (|s| + norm2 p.2.1)) + (-c_W * (|s'| + norm2 p.2.2))) := by
                rw [hlhs_exp]
            _ ≤ C_ν * C_W ^ 2 * Real.exp (-c_W * (|s| + |s'|) + (z.re - 2 * S.m) * p.1 +
                  (-r * norm2 p.2.1 + -r * norm2 p.2.2)) := by gcongr
            _ = C_ν * C_W ^ 2 * Real.exp (-c_W * (|s| + |s'|)) *
                  (Real.exp ((z.re - 2 * S.m) * p.1) *
                    (Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2))) := by
                rw [hrhs_exp]; ring
        · simp
      calc ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
              Complex.I * cdot2 k' (ofRealVec2 p.2.2))‖ * (∫ P in ball2 S.rP, ‖S.c_T p.1 P s p.2.1 s' p.2.2‖)
          ≤ ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
              Complex.I * cdot2 k' (ofRealVec2 p.2.2))‖ *
            (S.DT_TV p.1 s p.2.1 s' p.2.2 +
              if 0 ≤ p.1 then C_ν * Real.exp (-2 * S.m * p.1) * WNorm s p.2.1 * WNorm s' p.2.2 else 0) :=
            mul_le_mul_of_nonneg_left hcL1 hph_nn
        _ = ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
              Complex.I * cdot2 k' (ofRealVec2 p.2.2))‖ * S.DT_TV p.1 s p.2.1 s' p.2.2 +
            ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
              Complex.I * cdot2 k' (ofRealVec2 p.2.2))‖ *
              (if 0 ≤ p.1 then C_ν * Real.exp (-2 * S.m * p.1) * WNorm s p.2.1 * WNorm s' p.2.2 else 0) :=
            mul_add _ _ _
        _ ≤ _ := add_le_add hterm1 hterm2
    have hdom_sum : Integrable (fun p : ℝ × Vec2 × Vec2 =>
        K_R * Real.exp (-r * (|s| + |s'|)) * fd_gR r p +
          C_ν * C_W ^ 2 * Real.exp (-c_W * (|s| + |s'|)) *
            ((if 0 ≤ p.1 then Real.exp ((z.re - 2 * S.m) * p.1) else 0) *
              (Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2)))) volume :=
      ((fd_gR_integrable hr_pos).const_mul _).add (hlow_int.const_mul _)
    calc ∫⁻ p : ℝ × Vec2 × Vec2, ∫⁻ P : Vec2,
            ENNReal.ofReal ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
              Complex.I * cdot2 k' (ofRealVec2 p.2.2)) * S.c_T p.1 P s p.2.1 s' p.2.2‖
              ∂(volume.restrict (ball2 S.rP))
        ≤ ∫⁻ p : ℝ × Vec2 × Vec2, ENNReal.ofReal (K_R * Real.exp (-r * (|s| + |s'|)) * fd_gR r p +
            C_ν * C_W ^ 2 * Real.exp (-c_W * (|s| + |s'|)) *
              ((if 0 ≤ p.1 then Real.exp ((z.re - 2 * S.m) * p.1) else 0) *
                (Real.exp (-r * norm2 p.2.1) * Real.exp (-r * norm2 p.2.2)))) :=
          lintegral_mono hinner
      _ < ⊤ := by
          rw [← hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => by
            have h2 : 0 ≤ fd_gR r p := fd_gR_nonneg r p
            have h3 : 0 ≤ (if 0 ≤ p.1 then Real.exp ((z.re - 2 * S.m) * p.1) else 0) := by
              split_ifs <;> positivity
            positivity)]
          exact hdom_sum.hasFiniteIntegral
  refine ⟨hc_prod_int, ?_⟩
  intro φ hφ_meas ⟨M_φ, hφ_bd⟩ hφ_supp
  have hMφ_nn : 0 ≤ M_φ := le_trans (norm_nonneg _) (hφ_bd (0, 0))
  have hφc_int : Integrable (fun x : Vec2 × (ℝ × Vec2 × Vec2) =>
      φ x.1 * (Complex.exp (z * (x.2.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 x.2.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 x.2.2.2)) * S.c_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2))
      ((volume.restrict (ball2 S.rP)).prod volume) := by
    refine (hc_prod_int.norm.const_mul M_φ).mono'
      ((hφ_meas.comp measurable_fst).aestronglyMeasurable.mul hc_prod_meas.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hφ_bd x.1) (norm_nonneg _)
  have hφd_int : Integrable (fun x : (ℝ × Vec2 × Vec2) × Vec2 =>
      Complex.exp (z * (x.1.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 x.1.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 x.1.2.2)) * (φ x.2 * S.d_T x.1.1 x.2 s x.1.2.1 s' x.1.2.2))
      (volume.prod S.μ_R) := by
    refine (hd_int.const_mul M_φ).swap.mono' ?_ ?_
    · have hph : Measurable (fun x : (ℝ × Vec2 × Vec2) × Vec2 =>
          Complex.exp (z * (x.1.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 x.1.2.1) -
            Complex.I * cdot2 k' (ofRealVec2 x.1.2.2))) := by
        unfold cdot2 ofRealVec2; fun_prop
      exact (hph.mul ((hφ_meas.comp measurable_snd).mul (fd_dT_meas_pP S s s'))).aestronglyMeasurable
    · filter_upwards with x
      rw [← fd_phaseCLM3_apply x.1 (z, k, k')]
      have h1 := (fd_norm_exp_phase3_mul_le (w := (z, k, k')) hz hk hk' x.1 (φ x.2 * S.d_T x.1.1 x.2 s x.1.2.1 s' x.1.2.2)).1
      rw [norm_mul (φ x.2)] at h1
      calc _ ≤ fixedDiskWeightR S.m r x.1 * (‖φ x.2‖ * ‖S.d_T x.1.1 x.2 s x.1.2.1 s' x.1.2.2‖) := h1
        _ ≤ fixedDiskWeightR S.m r x.1 * (M_φ * ‖S.d_T x.1.1 x.2 s x.1.2.1 s' x.1.2.2‖) := by
          have := fd_weightR_nonneg S.m r x.1; gcongr; exact hφ_bd x.2
        _ = ((fun x : Vec2 × (ℝ × Vec2 × Vec2) =>
            M_φ * (fixedDiskWeightR S.m r x.2 * ‖S.d_T x.2.1 x.1 s x.2.2.1 s' x.2.2.2‖)) ∘ Prod.swap) x := by
          dsimp only [Function.comp_apply, Prod.swap]; ring
  let K_ρ : (ℝ × Vec2 × Vec2) × (ℝ × Vec2) → ℂ := fun x =>
    (if 0 ≤ x.1.1 then Complex.exp ((z - (x.2.1 : ℂ)) * (x.1.1 : ℂ)) else 0) *
    (Complex.exp (Complex.I * cdot2 k (ofRealVec2 x.1.2.1) - Complex.I * cdot2 k' (ofRealVec2 x.1.2.2)) *
      (φ x.2.2 * S.ρ_S x.2 s x.1.2.1 s' x.1.2.2))
  have hKρ_int : Integrable K_ρ (volume.prod μS') := by
    have hbase_swap : Integrable (fun y : (Vec2 × Vec2) × (ℝ × Vec2) =>
        M_φ * (fixedDiskWeightS r y.1 * ‖S.ρ_S y.2 s y.1.1 s' y.1.2‖)) (volume.prod μS') :=
      (hρ_int.const_mul M_φ).swap
    have hdom_assoc : Integrable (fun x : (ℝ × Vec2 × Vec2) × (ℝ × Vec2) =>
        (if 0 ≤ x.1.1 then Real.exp ((z.re - 2 * S.m) * x.1.1) else 0) *
        (M_φ * (fixedDiskWeightS r x.1.2 * ‖S.ρ_S x.2 s x.1.2.1 s' x.1.2.2‖))) (volume.prod μS') := by
      have hprod3 := hT_low_int.mul_prod hbase_swap
      let e : (ℝ × Vec2 × Vec2) × (ℝ × Vec2) ≃ᵐ ℝ × (Vec2 × Vec2) × (ℝ × Vec2) :=
        MeasurableEquiv.prodAssoc
      have hmp := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure (Vec2 × Vec2)) μS'
      have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod3
      rw [Measure.volume_eq_prod]
      exact hcomp
    have hK_meas : Measurable K_ρ := by
      have h1 : Measurable (fun x : (ℝ × Vec2 × Vec2) × (ℝ × Vec2) =>
          if 0 ≤ x.1.1 then Complex.exp ((z - (x.2.1 : ℂ)) * (x.1.1 : ℂ)) else 0) :=
        Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop) measurable_const
      have h2 : Measurable (fun x : (ℝ × Vec2 × Vec2) × (ℝ × Vec2) =>
          Complex.exp (Complex.I * cdot2 k (ofRealVec2 x.1.2.1) - Complex.I * cdot2 k' (ofRealVec2 x.1.2.2))) := by
        unfold cdot2 ofRealVec2; fun_prop
      have h3 : Measurable (fun x : (ℝ × Vec2 × Vec2) × (ℝ × Vec2) => φ x.2.2 * S.ρ_S x.2 s x.1.2.1 s' x.1.2.2) :=
        (hφ_meas.comp (measurable_snd.comp measurable_snd)).mul (fd_ρS_meas_pq S s s')
      exact h1.mul (h2.mul h3)
    have hq_mem : ∀ᵐ x : (ℝ × Vec2 × Vec2) × (ℝ × Vec2) ∂(volume.prod μS'), x.2.1 ∈ Icc (2 * S.m) S.B :=
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ))).mono
        fun _ hx => hx.1
    refine hdom_assoc.mono' hK_meas.aestronglyMeasurable ?_
    filter_upwards [hq_mem] with x hx
    dsimp only [K_ρ]
    rw [norm_mul]
    have hlap : ‖if 0 ≤ x.1.1 then Complex.exp ((z - (x.2.1 : ℂ)) * (x.1.1 : ℂ)) else 0‖ ≤
        if 0 ≤ x.1.1 then Real.exp ((z.re - 2 * S.m) * x.1.1) else 0 := by
      split_ifs with hT
      · rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        nlinarith [hx.1]
      · simp
    have hsp := (fd_norm_exp_phase2_mul_le (u := (k, k')) hk hk' x.1.2 (φ x.2.2 * S.ρ_S x.2 s x.1.2.1 s' x.1.2.2)).1
    rw [fd_phaseCLM2_apply, norm_mul (φ x.2.2)] at hsp
    have hsp2 : ‖Complex.exp (Complex.I * cdot2 k (ofRealVec2 x.1.2.1) -
          Complex.I * cdot2 k' (ofRealVec2 x.1.2.2)) * (φ x.2.2 * S.ρ_S x.2 s x.1.2.1 s' x.1.2.2)‖ ≤
        M_φ * (fixedDiskWeightS r x.1.2 * ‖S.ρ_S x.2 s x.1.2.1 s' x.1.2.2‖) := by
      calc _ ≤ fixedDiskWeightS r x.1.2 * (‖φ x.2.2‖ * ‖S.ρ_S x.2 s x.1.2.1 s' x.1.2.2‖) := hsp
        _ ≤ fixedDiskWeightS r x.1.2 * (M_φ * ‖S.ρ_S x.2 s x.1.2.1 s' x.1.2.2‖) := by
          have := fd_weightS_nonneg r x.1.2; gcongr; exact hφ_bd x.2.2
        _ = _ := by ring
    exact mul_le_mul hlap hsp2 (norm_nonneg _) (by split_ifs <;> positivity)
  have hstep1 : (∫ P in ball2 S.rP, φ P * S.JVal z P s k s' k') =
      (∫ p : ℝ × Vec2 × Vec2, ∫ P : Vec2,
        Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
          Complex.I * cdot2 k' (ofRealVec2 p.2.2)) * (φ P * S.d_T p.1 P s p.2.1 s' p.2.2) ∂S.μ_R) +
      (∫ p : ℝ × Vec2 × Vec2, ∫ q : ℝ × Vec2, K_ρ (p, q) ∂μS') := by
    have hswap_lhs : (∫ P in ball2 S.rP, φ P * S.JVal z P s k s' k') =
        ∫ p : ℝ × Vec2 × Vec2, Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
          Complex.I * cdot2 k' (ofRealVec2 p.2.2)) *
          (∫ P in ball2 S.rP, φ P * S.c_T p.1 P s p.2.1 s' p.2.2) := by
      calc (∫ P in ball2 S.rP, φ P * S.JVal z P s k s' k')
          = ∫ P in ball2 S.rP, ∫ p : ℝ × Vec2 × Vec2,
              φ P * (Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
                Complex.I * cdot2 k' (ofRealVec2 p.2.2)) * S.c_T p.1 P s p.2.1 s' p.2.2) := by
            refine integral_congr_ae (Eventually.of_forall fun P => ?_)
            dsimp only [FixedDiskSystem.JVal]; rw [← integral_const_mul]
        _ = ∫ p : ℝ × Vec2 × Vec2, ∫ P in ball2 S.rP,
              φ P * (Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
                Complex.I * cdot2 k' (ofRealVec2 p.2.2)) * S.c_T p.1 P s p.2.1 s' p.2.2) :=
            integral_integral_swap hφc_int
        _ = _ := by
            refine integral_congr_ae (Eventually.of_forall fun p => ?_)
            dsimp only; rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun P => by dsimp only; ring)
    rw [hswap_lhs, ← integral_add hφd_int.integral_prod_left hKρ_int.integral_prod_left]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    have hsub := S.hsub_id p.1 s s' p.2.1 p.2.2 φ hφ_meas ⟨M_φ, hφ_bd⟩ hφ_supp
    have hc_eq : (∫ P in ball2 S.rP, φ P * S.c_T p.1 P s p.2.1 s' p.2.2) =
        (∫ P : Vec2, φ P * S.d_T p.1 P s p.2.1 s' p.2.2 ∂S.μ_R) +
        if 0 ≤ p.1 then
          ∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2),
            φ q.2 * ((Real.exp (-p.1 * q.1) : ℝ) : ℂ) * S.ρ_S q s p.2.1 s' p.2.2 ∂S.μ_S
        else 0 := by
      change (∫ P in ball2 S.rP, φ P * fixedDiskCT S.fourCurrent.Uj_dens p.1 P s p.2.1 s' p.2.2) = _
      linear_combination -hsub
    rw [hc_eq, mul_add]
    congr 1
    · rw [← integral_const_mul]
    · by_cases hT : 0 ≤ p.1
      · rw [ite_eq_left hT]
        change _ = ∫ q, K_ρ (p, q) ∂μS'
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        dsimp only [K_ρ]
        rw [ite_eq_left hT]
        have hexp_comb : Complex.exp (z * (p.1 : ℂ)) * ((Real.exp (-p.1 * q.1) : ℝ) : ℂ) =
            Complex.exp ((z - (q.1 : ℂ)) * (p.1 : ℂ)) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
        have hsplit : Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
            Complex.I * cdot2 k' (ofRealVec2 p.2.2)) =
            Complex.exp (z * (p.1 : ℂ)) *
            Complex.exp (Complex.I * cdot2 k (ofRealVec2 p.2.1) - Complex.I * cdot2 k' (ofRealVec2 p.2.2)) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [hsplit]
        calc Complex.exp (z * (p.1 : ℂ)) *
              Complex.exp (Complex.I * cdot2 k (ofRealVec2 p.2.1) - Complex.I * cdot2 k' (ofRealVec2 p.2.2)) *
              (φ q.2 * ((Real.exp (-p.1 * q.1) : ℝ) : ℂ) * S.ρ_S q s p.2.1 s' p.2.2)
            = (Complex.exp (z * (p.1 : ℂ)) * ((Real.exp (-p.1 * q.1) : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * cdot2 k (ofRealVec2 p.2.1) - Complex.I * cdot2 k' (ofRealVec2 p.2.2)) *
                (φ q.2 * S.ρ_S q s p.2.1 s' p.2.2)) := by ring
          _ = _ := by rw [hexp_comb]
      · simp [K_ρ, hT]
  have hstep2 : (∫ p : ℝ × Vec2 × Vec2, ∫ P : Vec2,
        Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
          Complex.I * cdot2 k' (ofRealVec2 p.2.2)) * (φ P * S.d_T p.1 P s p.2.1 s' p.2.2) ∂S.μ_R) =
      ∫ P : Vec2, φ P * S.RDens r z P s s' k k' ∂S.μ_R := by
    rw [integral_integral_swap hφd_int]
    refine integral_congr_ae (hgoodR.mono fun P hP => ?_)
    dsimp only [FixedDiskSystem.RDens]
    rw [ite_eq_left hP, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => by dsimp only; ring)
  have hstep3 : (∫ p : ℝ × Vec2 × Vec2, ∫ q : ℝ × Vec2, K_ρ (p, q) ∂μS') =
      ∫ q in Icc (2 * S.m) S.B ×ˢ (univ : Set Vec2),
        φ q.2 * S.nuDens r q s s' k k' / ((q.1 : ℂ) - z) ∂S.μ_S := by
    rw [integral_integral_swap hKρ_int]
    change (∫ q : ℝ × Vec2, ∫ p : ℝ × Vec2 × Vec2, K_ρ (p, q) ∂volume ∂μS') =
      ∫ q : ℝ × Vec2, φ q.2 * S.nuDens r q s s' k k' / ((q.1 : ℂ) - z) ∂μS'
    have hq_mem : ∀ᵐ q : ℝ × Vec2 ∂μS', q.1 ∈ Icc (2 * S.m) S.B :=
      (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun _ hq => hq.1
    refine integral_congr_ae ((hgoodS.and hq_mem).mono fun q ⟨hq_good, hq_Icc⟩ => ?_)
    have hprod := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Vec2 × Vec2)))
      (fun T : ℝ => if 0 ≤ T then Complex.exp ((z - (q.1 : ℂ)) * (T : ℂ)) else 0)
      (fun y : Vec2 × Vec2 => Complex.exp (Complex.I * cdot2 k (ofRealVec2 y.1) -
        Complex.I * cdot2 k' (ofRealVec2 y.2)) * (φ q.2 * S.ρ_S q s y.1 s' y.2))
    change (∫ p : ℝ × Vec2 × Vec2,
      (if 0 ≤ p.1 then Complex.exp ((z - (q.1 : ℂ)) * (p.1 : ℂ)) else 0) *
      (Complex.exp (Complex.I * cdot2 k (ofRealVec2 p.2.1) - Complex.I * cdot2 k' (ofRealVec2 p.2.2)) *
        (φ q.2 * S.ρ_S q s p.2.1 s' p.2.2))) = _
    rw [Measure.volume_eq_prod, hprod]
    have hT_eval : (∫ T : ℝ, if 0 ≤ T then Complex.exp ((z - (q.1 : ℂ)) * (T : ℂ)) else 0) =
        ((q.1 : ℂ) - z)⁻¹ := by
      have hind : (fun T : ℝ => if 0 ≤ T then Complex.exp ((z - (q.1 : ℂ)) * (T : ℂ)) else 0) =
          (Ici (0 : ℝ)).indicator (fun T => Complex.exp ((z - (q.1 : ℂ)) * (T : ℂ))) := by
        ext T; simp [Set.indicator_apply]
      rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
      have hlap := sec5_halfline_laplace_cauchy (V := ℂ) (lt_of_lt_of_le hre hq_Icc.1) (1 : ℂ)
      simpa [smul_eq_mul] using hlap
    rw [hT_eval]
    dsimp only [FixedDiskSystem.nuDens]
    rw [ite_eq_left hq_good, div_eq_mul_inv, mul_comm _ (((q.1 : ℂ) - z)⁻¹)]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only; ring)
  rw [hstep1, hstep2, hstep3]

/-- Proposition 5.1 continuation engine given explicit scalar decay estimates (used both by
`prop_fixedisk` via `PairSpectralLimit` and by synthetic non-vacuity witnesses). -/
theorem prop_fixedisk_of_decay (S : FixedDiskSystem)
    (WNorm : ℝ → Vec2 → ℝ) (hWNorm_nn : ∀ s y, 0 ≤ WNorm s y)
    (hc_int : ∀ T s s' : ℝ, ∀ y y' : Vec2,
      IntegrableOn (fun P : Vec2 => fixedDiskCT S.fourCurrent.Uj_dens T P s y s' y') (ball2 S.rP) volume)
    (htime : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ s : ℝ, ∀ y : Vec2, ∀ a : ℝ, |s| / 2 + 2 ≤ a →
      WNorm s y ^ 2 ≤ C₁ * (1 + a + norm2 y) ^ 2 *
        Real.exp (2 * S.B * a - 2 * S.M * |s| - 2 * S.m * (2 * a - |s|)))
    (hspace : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ s : ℝ, ∀ y : Vec2, ∀ a : ℝ, |s| / 2 + 2 ≤ a →
      2 * S.m * norm2 y ≤ 4 * S.M * a →
      WNorm s y ^ 2 ≤ C₂ * (1 + a + norm2 y) ^ 2 * Real.exp (2 * S.B * a - 2 * S.m * norm2 y))
    (hρ_tv_ex : ∃ C_ν : ℝ, 0 < C_ν ∧ ∀ s s' : ℝ, ∀ y y' : Vec2,
      (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), ‖S.ρ_S q s y s' y'‖ ∂S.μ_S) ≤
        C_ν * WNorm s y * WNorm s' y')
    (hDT_diam : ∀ ρ : ℝ, 0 < ρ → ρ < S.m → ∃ C_ρ : ℝ, 0 < C_ρ ∧ ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
      (∫ P : Vec2, ‖S.d_T T P s y s' y'‖ ∂S.μ_R) ≤
        C_ρ * Real.exp (-(2 * S.m - ρ) * max (T + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) +
        C_ρ * WNorm s y * WNorm s' y' * Real.exp (-2 * S.m * T))
    (hDT_high : ∃ C_B : ℝ, 0 < C_B ∧ ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
      (∫ P : Vec2, ‖S.d_T T P s y s' y'‖ ∂S.μ_R) ≤ C_B * Real.exp (-S.B * (T - (|s| + |s'|) / 2)))
    (hD_neg_ex : ∃ C_neg ρ_neg : ℝ, 0 < C_neg ∧ 0 < ρ_neg ∧ ρ_neg < S.m ∧
      ∀ T s s' : ℝ, ∀ y y' : Vec2, T < 0 →
        (∫ P : Vec2, ‖S.d_T T P s y s' y'‖ ∂S.μ_R) ≤
          C_neg * Real.exp (S.m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y'))) :
    ∃ r C c : ℝ, 0 < r ∧ r ≤ S.rP ∧ 0 < C ∧ 0 < c ∧ S.IsRadius r C c := by
  obtain ⟨C_W, c_W, hCW_pos, hcW_pos, hW⟩ :=
    sec5_W_decay_scalar S.m S.B S.M S.hm_pos S.hB_lower S.hB_upper WNorm hWNorm_nn htime hspace
  obtain ⟨C_D, ε, hCD_pos, hε_pos, hDT⟩ :=
    sec5_DT_decay_of_bounds S WNorm hWNorm_nn hDT_diam hDT_high C_W c_W hCW_pos hcW_pos hW
  obtain ⟨C_ν, hCν_pos, hρ_tv⟩ := hρ_tv_ex
  obtain ⟨C_neg, ρ_neg, hCneg_pos, hρ_pos, -, hD_neg⟩ := hD_neg_ex
  set r : ℝ := min (min (min (ε / 2) (c_W / 2)) (min (ρ_neg / 2) (S.m / 2))) S.rP
  have hr_pos : 0 < r :=
    lt_min (lt_min (lt_min (half_pos hε_pos) (half_pos hcW_pos))
      (lt_min (half_pos hρ_pos) (half_pos S.hm_pos))) S.hrP_pos
  have hr_rP : r ≤ S.rP := min_le_right _ _
  have hr_ε : r ≤ ε / 2 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hr_cW : r ≤ c_W / 2 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hr_ρ : r ≤ ρ_neg / 2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr_m : r ≤ S.m / 2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hKR_nn : 0 ≤ max C_D C_neg := le_trans hCD_pos.le (le_max_left _ _)
  have hDT_w := fd_DT_weight_le S hCD_pos hCneg_pos hr_pos hr_ε hr_ρ hr_m hDT hD_neg
  have hρ_w := fd_rho_weight_le S WNorm hWNorm_nn hCW_pos hCν_pos hr_pos hr_cW hW hρ_tv
  have htonR := fd_tonelli_R S hKR_nn hr_pos hDT_w
  have htonS := fd_tonelli_S S (by positivity : 0 ≤ C_ν * C_W ^ 2) hr_pos hρ_w
  let C_R : ℝ := max C_D C_neg * ∫ p : ℝ × Vec2 × Vec2, fd_gR r p
  let C_S : ℝ := C_ν * C_W ^ 2 * ∫ p : Vec2 × Vec2, fd_gS r p
  let C : ℝ := C_R + C_S + 1
  have hIR_nn : 0 ≤ ∫ p : ℝ × Vec2 × Vec2, fd_gR r p := integral_nonneg (fd_gR_nonneg r)
  have hIS_nn : 0 ≤ ∫ p : Vec2 × Vec2, fd_gS r p := integral_nonneg (fd_gS_nonneg r)
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ C_R := mul_nonneg hKR_nn hIR_nn
    have h2 : 0 ≤ C_S := mul_nonneg (by positivity) hIS_nn
    dsimp [C]; linarith
  refine ⟨r, C, r, hr_pos, hr_rP, hC_pos, hr_pos, fd_RDens_measurable S r, fd_nuDens_measurable S r,
    fd_RDens_pointwise_holo S r, fd_nuDens_pointwise_holo S r, ?_, ?_, ?_⟩
  · intro s s' φ hφ ⟨M_φ, hφ_bd⟩
    exact ⟨fd_tested_R_holo S r s s' (htonR s s').1 (htonR s s').2.2 φ hφ M_φ hφ_bd,
      fd_tested_S_holo S r s s' (htonS s s').1 (htonS s s').2.2 φ hφ M_φ hφ_bd⟩
  · intro z s s' k k' hz hk hk'
    obtain ⟨h1, h2, h3⟩ := fd_L1_bounds S z s s' k k' hz hk hk'
      (htonR s s').1 (htonR s s').2.1 (htonS s s').1 (htonS s s').2.1
    refine ⟨h1, h2, h3.trans ?_⟩
    have hexp_pos : 0 < Real.exp (-r * (|s| + |s'|)) := Real.exp_pos _
    dsimp [C, C_R, C_S]; nlinarith
  · intro z s s' k k' hz hre hk hk'
    exact fd_lhp_tested_identity S WNorm hWNorm_nn hc_int hCW_pos hCν_pos hKR_nn hr_pos hr_cW hW hρ_tv hDT_w
      z s s' k k' hz hre hk hk' (htonR s s').1 (htonR s s').2.2 (htonS s s').1 (htonS s s').2.2

/-- Proposition 5.1: tested splitting of `S.JVal` for `z.re < 2m` on `|z - 2m| < r`, `|Im k|, |Im k'| < r` (`r ≤ S.rP`)
into `S.RDens r`, holomorphic there, and a Cauchy integral of `S.nuDens r` over `[2m, B]`, holomorphic off this interval. -/
theorem prop_fixedisk (S : FixedDiskSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (T : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) :
    ∃ r C c : ℝ, 0 < r ∧ r ≤ S.rP ∧ 0 < C ∧ 0 < c ∧ S.IsRadius r C c := by
  obtain ⟨hc_int, hW_nn, htime, hspace, hρ_tv, hDT_diam, hDT_high, hD_neg⟩ :=
    sec5_derive_fixedDisk_bounds_from_pairSpectral S E T SL PS
  exact prop_fixedisk_of_decay S PS.WNorm hW_nn hc_int htime hspace hρ_tv hDT_diam hDT_high hD_neg

end IsingNontrivialScattering.Proofs
