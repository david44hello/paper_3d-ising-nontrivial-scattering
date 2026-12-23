-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec2OddSpectrum
import IsingNontrivialScattering.Proofs.Sec3Group5Join
import IsingNontrivialScattering.Proofs.Sec3SourceDecay
import IsingNontrivialScattering.Proofs.Sec4AmputationAndLattice
import IsingNontrivialScattering.Proofs.Sec4Group678Bridge
import IsingNontrivialScattering.Proofs.Sec5MeasureFourierInversion
import IsingNontrivialScattering.Proofs.Sec5PairSmallAndCT
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Section 5: Derivation of `FixedDiskSystem` Decay Bounds from `PairSpectralLimit`

Derives `c_T` integrability on `ball2 rP`, the reflection-vector time and space bounds for
`PS.WNorm`, the low-energy spectral TV bound for `ρ_S`, the positive-time diameter and
high-energy TV bounds for `d_T`, and the negative-time TV bound for `d_T` directly from
`PairSpectralLimit`, `FourCurrentLatticeLimit`, `FourCurrentTestedField`, `SourceSlabLimit`,
`prop_oddspectrum_even_gap`, `lem_productgap`, `sec5_derive_WNorm_bounds`,
`sec5_CT_X_integral_bound`, and `sec5_measure_fourier_inversion`. -/

/-! #### Part 1: Scalar Reflection-Depth Optimization -/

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

/-- Scalar Part 1 of Section 5: two-regime reflection-depth optimization (`a = |s|/2 + 2` vs
`a = η |y|` with `η = m / (2 B)`) yielding `WNorm s y ≤ C_W exp(-c_W(|s| + |y|))`. -/
theorem sec5_W_decay_scalar (m B M : ℝ) (hm : 0 < m) (hB_lower : 2 * m < B) (hB_upper : B < M)
    (WNorm : ℝ → Vec2 → ℝ) (hWNorm_nonneg : ∀ s y, 0 ≤ WNorm s y)
    (hWNorm_time_bound : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ s : ℝ, ∀ y : Vec2, ∀ a : ℝ, |s| / 2 + 2 ≤ a →
      WNorm s y ^ 2 ≤ C₁ * (1 + a + norm2 y) ^ 2 *
        Real.exp (2 * B * a - 2 * M * |s| - 2 * m * (2 * a - |s|)))
    (hWNorm_space_bound : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ s : ℝ, ∀ y : Vec2, ∀ a : ℝ, |s| / 2 + 2 ≤ a →
      2 * m * norm2 y ≤ 4 * M * a →
      WNorm s y ^ 2 ≤ C₂ * (1 + a + norm2 y) ^ 2 * Real.exp (2 * B * a - 2 * m * norm2 y)) :
    ∃ C_W c_W : ℝ, 0 < C_W ∧ 0 < c_W ∧
      ∀ s : ℝ, ∀ y : Vec2, WNorm s y ≤ C_W * Real.exp (-c_W * (|s| + norm2 y)) := by
  have hB_pos : 0 < B := by linarith
  have hM_pos : 0 < M := by linarith
  obtain ⟨C₁, hC₁, htime⟩ := hWNorm_time_bound
  obtain ⟨C₂, hC₂, hspace⟩ := hWNorm_space_bound
  let η : ℝ := m / (2 * B)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have h2Bη : 2 * B * η = m := by dsimp [η]; field_simp [ne_of_gt hB_pos]
  let C₀ : ℝ := 2 / η
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  have hηC₀ : η * C₀ = 2 := by dsimp [C₀]; field_simp [ne_of_gt hη_pos]
  let δ₁ : ℝ := (2 * M - B) / 2
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith
  let c₁ : ℝ := δ₁ / (2 * (1 + C₀))
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let c₂ : ℝ := m / (4 * (1 + 1 / C₀))
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  let K₁ : ℝ := C₁ * (3 + C₀) ^ 2 * (max 1 (2 / δ₁)) ^ 2 *
    Real.exp (4 * (B - 2 * m) + δ₁ * C₀ / (1 + C₀))
  have hK₁_pos : 0 < K₁ := by
    have hmax : 0 < max 1 (2 / δ₁) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp [K₁]; positivity
  let K₂ : ℝ := C₂ * (1 + η) ^ 2 * (max 1 (4 / m)) ^ 2
  have hK₂_pos : 0 < K₂ := by
    have hmax : 0 < max 1 (4 / m) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp [K₂]; positivity
  let C_W : ℝ := Real.sqrt (max K₁ K₂)
  let c_W : ℝ := min c₁ c₂
  have hCW_pos : 0 < C_W := Real.sqrt_pos.mpr (lt_of_lt_of_le hK₁_pos (le_max_left _ _))
  have hcW_pos : 0 < c_W := lt_min hc₁_pos hc₂_pos
  refine ⟨C_W, c_W, hCW_pos, hcW_pos, fun s y => ?_⟩
  have hy0 : 0 ≤ norm2 y := norm2_nonneg y
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hsq_bound : WNorm s y ^ 2 ≤ max K₁ K₂ * Real.exp (-2 * c_W * (|s| + norm2 y)) := by
    by_cases hreg : norm2 y ≤ C₀ * (1 + |s|)
    · have hbase := htime s y (|s| / 2 + 2) le_rfl
      have hpoly : 1 + (|s| / 2 + 2) + norm2 y ≤ (3 + C₀) * (1 + |s|) := by linarith
      have hpoly_sq : (1 + (|s| / 2 + 2) + norm2 y) ^ 2 ≤ (3 + C₀) ^ 2 * (1 + |s|) ^ 2 := by
        calc (1 + (|s| / 2 + 2) + norm2 y) ^ 2
            ≤ ((3 + C₀) * (1 + |s|)) ^ 2 := pow_le_pow_left₀ (by linarith) hpoly 2
          _ = (3 + C₀) ^ 2 * (1 + |s|) ^ 2 := by ring
      have hexp_eq :
          2 * B * (|s| / 2 + 2) - 2 * M * |s| - 2 * m * (2 * (|s| / 2 + 2) - |s|) =
            -δ₁ * |s| + (-δ₁ * |s| + 4 * (B - 2 * m)) := by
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
          -δ₁ * |s| + 4 * (B - 2 * m) ≤
            4 * (B - 2 * m) + δ₁ * C₀ / (1 + C₀) + (-2 * c_W * (|s| + norm2 y)) := by
        linarith
      calc WNorm s y ^ 2
          ≤ C₁ * (1 + (|s| / 2 + 2) + norm2 y) ^ 2 *
              Real.exp (-δ₁ * |s| + (-δ₁ * |s| + 4 * (B - 2 * m))) := by
            rwa [hexp_eq] at hbase
        _ = C₁ * (1 + (|s| / 2 + 2) + norm2 y) ^ 2 * Real.exp (-δ₁ * |s|) *
              Real.exp (-δ₁ * |s| + 4 * (B - 2 * m)) := by
            rw [Real.exp_add]; ring
        _ ≤ C₁ * ((3 + C₀) ^ 2 * (1 + |s|) ^ 2) * Real.exp (-δ₁ * |s|) *
              Real.exp (-δ₁ * |s| + 4 * (B - 2 * m)) := by
            gcongr
        _ = C₁ * (3 + C₀) ^ 2 * ((1 + |s|) ^ 2 * Real.exp (-δ₁ * |s|)) *
              Real.exp (-δ₁ * |s| + 4 * (B - 2 * m)) := by ring
        _ ≤ C₁ * (3 + C₀) ^ 2 * (max 1 (2 / δ₁)) ^ 2 *
              Real.exp (4 * (B - 2 * m) + δ₁ * C₀ / (1 + C₀) +
                (-2 * c_W * (|s| + norm2 y))) := by
            gcongr
        _ = K₁ * Real.exp (-2 * c_W * (|s| + norm2 y)) := by
            rw [Real.exp_add]; dsimp [K₁]; ring
        _ ≤ max K₁ K₂ * Real.exp (-2 * c_W * (|s| + norm2 y)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · push Not at hreg
      have hadm : |s| / 2 + 2 ≤ η * norm2 y := by
        have h1 : η * (C₀ * (1 + |s|)) < η * norm2 y := mul_lt_mul_of_pos_left hreg hη_pos
        have h2 : η * (C₀ * (1 + |s|)) = 2 * (1 + |s|) := by rw [← mul_assoc, hηC₀]
        linarith
      have hcross : 2 * m * norm2 y ≤ 4 * M * (η * norm2 y) := by
        have hBM : 2 * B * η ≤ 2 * M * η :=
          mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
        have h1 : m ≤ 2 * M * η := by linarith
        have h2 : 2 * m ≤ 4 * M * η := by linarith
        have h3 := mul_le_mul_of_nonneg_right h2 hy0
        linarith
      have hbase := hspace s y (η * norm2 y) hadm hcross
      have hpoly : 1 + η * norm2 y + norm2 y ≤ (1 + η) * (1 + norm2 y) := by linarith
      have hpoly_sq : (1 + η * norm2 y + norm2 y) ^ 2 ≤ (1 + η) ^ 2 * (1 + norm2 y) ^ 2 := by
        calc (1 + η * norm2 y + norm2 y) ^ 2
            ≤ ((1 + η) * (1 + norm2 y)) ^ 2 := pow_le_pow_left₀ (by positivity) hpoly 2
          _ = (1 + η) ^ 2 * (1 + norm2 y) ^ 2 := by ring
      have hexp_eq :
          2 * B * (η * norm2 y) - 2 * m * norm2 y =
            -(m / 2) * norm2 y + (-(m / 2) * norm2 y) := by
        have hmul : 2 * B * (η * norm2 y) = m * norm2 y := by
          rw [← mul_assoc, h2Bη]
        linarith
      have habs := sq_one_add_mul_exp_neg_le (show 0 < m / 2 by positivity) hy0
      have h4m : 2 / (m / 2) = 4 / m := by field_simp [ne_of_gt hm]; ring
      rw [h4m] at habs
      have hlin_s : -(m / 2) * norm2 y ≤ -(2 * c₂ * (|s| + norm2 y)) := by
        have hs_lt : |s| ≤ (1 / C₀) * norm2 y := by
          have h1 : C₀ * |s| ≤ norm2 y := by linarith
          calc |s| = (1 / C₀) * (C₀ * |s|) := by field_simp [ne_of_gt hC₀_pos]
            _ ≤ (1 / C₀) * norm2 y := mul_le_mul_of_nonneg_left h1 (by positivity)
        have hsum : |s| + norm2 y ≤ (1 + 1 / C₀) * norm2 y := by linarith
        have hden : 0 < 1 + 1 / C₀ := by positivity
        have h1 : 2 * c₂ * (|s| + norm2 y) = (m / (2 * (1 + 1 / C₀))) * (|s| + norm2 y) := by
          dsimp [c₂]; field_simp [ne_of_gt hden]; ring
        have h2 : (m / (2 * (1 + 1 / C₀))) * (|s| + norm2 y) ≤
            (m / (2 * (1 + 1 / C₀))) * ((1 + 1 / C₀) * norm2 y) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        have h3 : (m / (2 * (1 + 1 / C₀))) * ((1 + 1 / C₀) * norm2 y) =
            (m / 2) * norm2 y := by
          field_simp [ne_of_gt hden]
        linarith
      have hcW_le : -(2 * c₂ * (|s| + norm2 y)) ≤ -2 * c_W * (|s| + norm2 y) := by
        have hc : c_W ≤ c₂ := min_le_right _ _
        have hnonneg : 0 ≤ |s| + norm2 y := by linarith
        have hmul := mul_le_mul_of_nonneg_right hc hnonneg
        linarith
      have hexp_tail : -(m / 2) * norm2 y ≤ -2 * c_W * (|s| + norm2 y) := by linarith
      calc WNorm s y ^ 2
          ≤ C₂ * (1 + η * norm2 y + norm2 y) ^ 2 *
              Real.exp (-(m / 2) * norm2 y + (-(m / 2) * norm2 y)) := by
            rwa [hexp_eq] at hbase
        _ = C₂ * (1 + η * norm2 y + norm2 y) ^ 2 * Real.exp (-(m / 2) * norm2 y) *
              Real.exp (-(m / 2) * norm2 y) := by
            rw [Real.exp_add]; ring
        _ ≤ C₂ * ((1 + η) ^ 2 * (1 + norm2 y) ^ 2) * Real.exp (-(m / 2) * norm2 y) *
              Real.exp (-(m / 2) * norm2 y) := by
            gcongr
        _ = C₂ * (1 + η) ^ 2 * ((1 + norm2 y) ^ 2 * Real.exp (-(m / 2) * norm2 y)) *
              Real.exp (-(m / 2) * norm2 y) := by ring
        _ ≤ C₂ * (1 + η) ^ 2 * (max 1 (4 / m)) ^ 2 *
              Real.exp (-2 * c_W * (|s| + norm2 y)) := by
            gcongr
        _ = K₂ * Real.exp (-2 * c_W * (|s| + norm2 y)) := by rfl
        _ ≤ max K₁ K₂ * Real.exp (-2 * c_W * (|s| + norm2 y)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hsqrt := Real.sqrt_le_sqrt hsq_bound
  rw [Real.sqrt_sq (hWNorm_nonneg s y)] at hsqrt
  rw [Real.sqrt_mul (le_trans hK₁_pos.le (le_max_left _ _))] at hsqrt
  have hexp_sqrt : Real.sqrt (Real.exp (-2 * c_W * (|s| + norm2 y))) =
      Real.exp (-c_W * (|s| + norm2 y)) := by
    have h2 : -2 * c_W * (|s| + norm2 y) =
        (-c_W * (|s| + norm2 y)) + (-c_W * (|s| + norm2 y)) := by ring
    rw [h2, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  rwa [hexp_sqrt] at hsqrt

/-! #### Part 2: Joint Measurability of `Uj_dens` and `fixedDiskCT` -/

/-- Unconditional joint measurability of `fc.Uj_dens` for any `FourCurrentSystem`. -/
theorem fourCurrent_Uj_measurable (fc : FourCurrentSystem) : Measurable fc.Uj_dens := by
  let K : Vec3 → ℝ := ampKernel fc.m fc.oddMasses.toList fc.b
  have hK_cont : Continuous K :=
    (sec4_laplace_ampKernel fc.m fc.oddMasses fc.b fc.hb_sm fc.hb_supp).1.continuous
  have hD_meas : Measurable fc.D_dens :=
    (Measure.measurable_rnDeriv fc.μ_D volume).ennreal_toReal
  have hF_meas : Measurable (fun p : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) =>
      K p.2.1 * K p.2.2.1 * K p.2.2.2.1 * K p.2.2.2.2 *
        (-2 * fc.D_dens (sub3 (sub3 p.1.1 p.2.1) (neg3 p.2.2.2.2),
          sub3 (sub3 p.1.2.1 p.2.2.1) (neg3 p.2.2.2.2),
          sub3 (sub3 p.1.2.2 p.2.2.2.1) (neg3 p.2.2.2.2)))) := by
    have hK1 : Measurable (fun p : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) => K p.2.1) :=
      hK_cont.measurable.comp (measurable_fst.comp measurable_snd)
    have hK2 : Measurable (fun p : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) => K p.2.2.1) :=
      hK_cont.measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have hK3 : Measurable (fun p : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) => K p.2.2.2.1) :=
      hK_cont.measurable.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hK4 : Measurable (fun p : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) => K p.2.2.2.2) :=
      hK_cont.measurable.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have harg : Measurable (fun p : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) =>
        (sub3 (sub3 p.1.1 p.2.1) (neg3 p.2.2.2.2),
         sub3 (sub3 p.1.2.1 p.2.2.1) (neg3 p.2.2.2.2),
         sub3 (sub3 p.1.2.2 p.2.2.2.1) (neg3 p.2.2.2.2))) := by
      change Measurable (fun p : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) =>
        (((p.1.1.1 - p.2.1.1 - -p.2.2.2.2.1, p.1.1.2.1 - p.2.1.2.1 - -p.2.2.2.2.2.1, p.1.1.2.2 - p.2.1.2.2 - -p.2.2.2.2.2.2),
          (p.1.2.1.1 - p.2.2.1.1 - -p.2.2.2.2.1, p.1.2.1.2.1 - p.2.2.1.2.1 - -p.2.2.2.2.2.1, p.1.2.1.2.2 - p.2.2.1.2.2 - -p.2.2.2.2.2.2),
          (p.1.2.2.1 - p.2.2.2.1.1 - -p.2.2.2.2.1, p.1.2.2.2.1 - p.2.2.2.1.2.1 - -p.2.2.2.2.2.1, p.1.2.2.2.2 - p.2.2.2.1.2.2 - -p.2.2.2.2.2.2))))
      fun_prop
    exact (((hK1.mul hK2).mul hK3).mul hK4).mul (measurable_const.mul (hD_meas.comp harg))
  exact hF_meas.stronglyMeasurable.integral_prod_right'.measurable

/-- Unconditional joint measurability of `fixedDiskCT fc.Uj_dens` in all 6 variables. -/
theorem fixedDiskCT_measurable (fc : FourCurrentSystem) :
    Measurable (fun q : ℝ × Vec2 × ℝ × Vec2 × ℝ × Vec2 =>
      fixedDiskCT fc.Uj_dens q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) := by
  have hUj := fourCurrent_Uj_measurable fc
  have hpair : Measurable (fun p : (ℝ × Vec2 × ℝ × Vec2 × ℝ × Vec2) × Vec2 =>
      pairCoordsDiffFun ((p.1.1, p.1.2.2.1, p.1.2.2.2.2.1), (p.2, p.1.2.2.2.1, p.1.2.2.2.2.2))) := by
    unfold pairCoordsDiffFun pairCoords sub3
    dsimp only
    fun_prop
  have hphase : Measurable (fun p : (ℝ × Vec2 × ℝ × Vec2 × ℝ × Vec2) × Vec2 =>
      Complex.exp (-Complex.I * ((dot2 p.1.2.1 p.2 : ℝ) : ℂ))) := by
    unfold dot2; fun_prop
  have hF : Measurable (fun p : (ℝ × Vec2 × ℝ × Vec2 × ℝ × Vec2) × Vec2 =>
      Complex.exp (-Complex.I * ((dot2 p.1.2.1 p.2 : ℝ) : ℂ)) *
        (fc.Uj_dens (pairCoordsDiffFun ((p.1.1, p.1.2.2.1, p.1.2.2.2.2.1),
          (p.2, p.1.2.2.2.1, p.1.2.2.2.2.2))) : ℂ)) :=
    hphase.mul (Complex.continuous_ofReal.measurable.comp (hUj.comp hpair))
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

theorem fixedDiskCT_measurable_P (fc : FourCurrentSystem) (T s s' : ℝ) (y y' : Vec2) :
    Measurable (fun P : Vec2 => fixedDiskCT fc.Uj_dens T P s y s' y') :=
  (fixedDiskCT_measurable fc).comp
    (show Measurable (fun P : Vec2 => (T, P, s, y, s', y')) by fun_prop)

/-! #### Part 3: Balls, Phases, and Fourier Transforms of Integrable Densities -/

private lemma psj_measurableSet_ball2 (r : ℝ) : MeasurableSet (ball2 r) :=
  (isOpen_lt (by unfold norm2 normSq2 dot2; fun_prop) continuous_const).measurableSet

private lemma psj_volume_ball2_lt_top (r : ℝ) : volume (ball2 r) < ⊤ := by
  refine (measure_mono (fun P hP => ?_)).trans_lt
    (measure_closedBall_lt_top (x := (0 : Vec2)) (r := r))
  have hP' : Real.sqrt (P.1 * P.1 + P.2 * P.2) < r := hP
  rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le ((Real.abs_le_sqrt ?_).trans hP'.le) ((Real.abs_le_sqrt ?_).trans hP'.le)
  · nlinarith [mul_self_nonneg P.2]
  · nlinarith [mul_self_nonneg P.1]

private lemma psj_norm_exp_I (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t

private lemma psj_norm_exp_neg_I (t : ℝ) : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
  rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma psj_phase_mul_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : ℂ}
    (hc : ∀ t : ℝ, ‖Complex.exp (c * (t : ℂ))‖ = 1) {θ : α → ℝ} (hθ : Measurable θ)
    {g : α → ℂ} (hg : Integrable g μ) :
    Integrable (fun q => Complex.exp (c * ((θ q : ℝ) : ℂ)) * g q) μ :=
  hg.bdd_mul (c := 1)
    (Complex.measurable_exp.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp hθ))).aestronglyMeasurable
    (Eventually.of_forall fun q => (hc (θ q)).le)

private lemma psj_phase_transform_continuous {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : ℂ}
    (hc : ∀ t : ℝ, ‖Complex.exp (c * (t : ℂ))‖ = 1) {θ : Vec2 → α → ℝ}
    (hθm : ∀ X, Measurable (θ X)) (hθc : ∀ q, Continuous fun X => θ X q)
    {g : α → ℂ} (hg : Integrable g μ) :
    Continuous (fun X : Vec2 => ∫ q, Complex.exp (c * ((θ X q : ℝ) : ℂ)) * g q ∂μ) := by
  refine continuous_of_dominated (bound := fun q => ‖g q‖)
    (fun X => (psj_phase_mul_integrable hc (hθm X) hg).aestronglyMeasurable)
    (fun X => Eventually.of_forall fun q => ?_) hg.norm (Eventually.of_forall fun q => ?_)
  · rw [norm_mul, hc, one_mul]
  · exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (hθc q)))).mul continuous_const

private lemma psj_norm_phase_transform_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : ℂ}
    (hc : ∀ t : ℝ, ‖Complex.exp (c * (t : ℂ))‖ = 1) (θ : α → ℝ) (g : α → ℂ) :
    ‖∫ q, Complex.exp (c * ((θ q : ℝ) : ℂ)) * g q ∂μ‖ ≤ ∫ q, ‖g q‖ ∂μ := by
  refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall fun q => ?_))
  dsimp only
  rw [norm_mul, hc, one_mul]

/-- `X ↦ exp (-α |X|)` is integrable on `ℝ²`. -/
private lemma psj_integrable_exp_neg_mul_norm2 {α : ℝ} (hα : 0 < α) :
    Integrable (fun X : Vec2 => Real.exp (-α * norm2 X)) := by
  have hα2 : 0 < α / 2 := half_pos hα
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-(α / 2) * |x|)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα2) 0).congr_fun
      (fun x hx => by dsimp only; rw [abs_of_pos hx]) measurableSet_Ioi
  have hIio : IntegrableOn (fun x : ℝ => Real.exp (-(α / 2) * |x|)) (Set.Iio (0 : ℝ)) := by
    have hneg := hIoi.comp_neg
    rw [show -Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) by ext x; simp] at hneg
    exact hneg.congr_fun (fun x _ => by simp [abs_neg]) measurableSet_Iio
  have h1 : Integrable (fun x : ℝ => Real.exp (-(α / 2) * |x|)) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact (hIio.congr_set_ae Iio_ae_eq_Iic.symm).union hIoi
  refine (h1.mul_prod h1).mono'
    (Continuous.aestronglyMeasurable (by unfold norm2 normSq2 dot2; fun_prop)) ?_
  filter_upwards with X
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1X : |X.1| ≤ norm2 X := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have h2X : |X.2| ≤ norm2 X := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  nlinarith

/-! #### Part 4: Ursell and Pair Covariances of the Amputated Source Field -/

/-- Signed translation-invariant identity `ursell4 (a 0 x) = Uj_dens (x₀ - x₃, x₁ - x₃, x₂ - x₃)`
at every configuration `x`. -/
private lemma psj_ursell4_eq_Uj (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : FourCurrentTestedField S) (x : Fin 4 → Vec3) :
    ursell4 S.source.P (S.source.a 0 x) =
      S.Uj_dens (sub3 (x 0) (x 3), sub3 (x 1) (x 3), sub3 (x 2) (x 3)) := by
  let K : Vec3 → ℝ := ampKernel S.m S.oddMasses.toList S.b
  let u : Vec3 × Vec3 × Vec3 := (sub3 (x 0) (x 3), sub3 (x 1) (x 3), sub3 (x 2) (x 3))
  have hμD_ac : S.μ_D = volume.withDensity (fun v => ENNReal.ofReal (S.D_dens v)) :=
    (sec4_close_group6_and_7_unified S.pairings S.G S.hG_meas S.hG_nonneg S.hG_even S.hG_loc
      S.μ_D E.M E.hM_pos E.hM_top E.g E.hg_nn E.hg_sym1 E.hg_sym2 E.hg_sym3
      E.hg_step1 E.hg_step2 E.hg_step3 E.hCp E.hp0 E.hp E.hcent_maj E.hG2_weak
      E.D_diff E.hDn_nn E.hhuang25_1 E.hhuang25_2 E.hhuang213 E.hD4_weak).2.1
  have hK := sec4_laplace_ampKernel S.m S.oddMasses S.b S.hb_sm S.hb_supp
  have htest : ∀ v : Fin 4 → Vec3, ∀ i : Fin 4,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => K (sub3 (v i) z)) ∧
        HasCompactSupport (fun z => K (sub3 (v i) z)) := fun v i =>
    ⟨hK.1.comp (contDiff_const.sub contDiff_id),
      hK.2.1.comp_homeomorph (Homeomorph.subLeft (v i))⟩
  have ha0 : ∀ v : Fin 4 → Vec3,
      (fun i w => T.φ (fun z => K (sub3 (v i) z)) w) = S.source.a 0 v := fun v => by
    funext i w; exact (T.hsource_a0 v i w).symm
  have hx := T.hD_def_mu (fun i z => K (sub3 (x i) z)) (htest x)
  have hu := T.hD_def_mu (fun i z => K (sub3 (fourVec0 u i) z)) (htest (fourVec0 u))
  rw [ha0 x] at hx
  rw [ha0 (fourVec0 u)] at hu
  have h8 : S.Uj_dens u = ursell4 S.source.P (S.source.a 0 (fourVec0 u)) := by
    have h := (sec4_close_group8_from_muD_def S.source.P S.m S.oddMasses S.b S.hb_sm S.hb_supp
      S.μ_D hμD_ac T.φ T.hD_def_mu u).1
    dsimp only at h
    rw [show (fun i w => T.φ (fun z => ampKernel S.m S.oddMasses.toList S.b
      (sub3 (fourVec0 u i) z)) w) = S.source.a 0 (fourVec0 u) from ha0 (fourVec0 u)] at h
    exact h
  change _ = S.Uj_dens u
  rw [h8]
  refine hx.trans (Eq.trans ?_ hu.symm)
  congr 1
  have hHaar2 : (volume : Measure Vec2).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hHaar3 : (volume : Measure Vec3).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [← integral_add_right_eq_self (fun x4 : Vec3 => ∫ v : Vec3 × Vec3 × Vec3,
    K (sub3 (x 0) (add3 v.1 x4)) * K (sub3 (x 1) (add3 v.2.1 x4)) *
      K (sub3 (x 2) (add3 v.2.2 x4)) * K (sub3 (x 3) x4) ∂S.μ_D) (x 3)]
  refine integral_congr_ae (Eventually.of_forall fun x4 => ?_)
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have hshift : ∀ p q : Vec3, sub3 p (add3 q (x4 + x 3)) = sub3 (sub3 p (x 3)) (add3 q x4) := by
    intro p q
    ext <;> simp only [sub3, add3, Prod.fst_add, Prod.snd_add] <;> ring
  have hlast : sub3 (x 3) (x4 + x 3) = sub3 (0, 0, 0) x4 := by
    ext <;> simp only [sub3, Prod.fst_add, Prod.snd_add] <;> ring
  dsimp only
  rw [hshift, hshift, hshift, hlast]
  rfl

/-- Decomposition of the pair covariance into the connected part and the two crossed pairings. -/
private lemma psj_pairCov_eq (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : FourCurrentTestedField S) (x : Fin 4 → Vec3) :
    S.source.pairCov x =
      S.Uj_dens (sub3 (x 0) (x 3), sub3 (x 1) (x 3), sub3 (x 2) (x 3)) +
        ((∫ w, S.source.a 0 x 0 w * S.source.a 0 x 2 w ∂S.source.P) *
            (∫ w, S.source.a 0 x 1 w * S.source.a 0 x 3 w ∂S.source.P) +
          (∫ w, S.source.a 0 x 0 w * S.source.a 0 x 3 w ∂S.source.P) *
            (∫ w, S.source.a 0 x 1 w * S.source.a 0 x 2 w ∂S.source.P)) := by
  rw [← psj_ursell4_eq_Uj S E T x]
  unfold SourceDecaySystem.pairCov ursell4
  ring

private lemma psj_abs_Uj_eq (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : FourCurrentTestedField S) (τ s s' : ℝ) (X y y' : Vec2) :
    |S.Uj_dens (pairCoordsDiffFun ((τ, s, s'), (X, y, y')))| =
      S.source.UjDerivAbs 0 (pairCoords τ s s' X y y') :=
  congrArg abs (psj_ursell4_eq_Uj S E T (pairCoords τ s s' X y y')).symm

private lemma psj_Uj_slice_measurable (S : FourCurrentSystem) (τ s s' : ℝ) (y y' : Vec2) :
    Measurable (fun X : Vec2 => S.Uj_dens (pairCoordsDiffFun ((τ, s, s'), (X, y, y')))) := by
  refine (fourCurrent_Uj_measurable S).comp ?_
  unfold pairCoordsDiffFun pairCoords sub3
  dsimp only
  fun_prop

/-- The crossed pairings are dominated by the two-point decay across the time gap. -/
private lemma psj_cross_le (S : SourceDecaySystem) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hcov : ∀ x i j, i ≠ j →
      |∫ w, S.a 0 x i w * S.a 0 x j w ∂S.P| ≤ C₂ * Real.exp (-S.M * dist3 (x i) (x j)))
    (x : Fin 4 → Vec3) {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l) :
    |(∫ w, S.a 0 x i w * S.a 0 x j w ∂S.P) * (∫ w, S.a 0 x k w * S.a 0 x l w ∂S.P)| ≤
      C₂ ^ 2 * Real.exp (-S.M * (dist3 (x i) (x j) + dist3 (x k) (x l))) := by
  rw [abs_mul]
  calc _ ≤ (C₂ * Real.exp (-S.M * dist3 (x i) (x j))) * (C₂ * Real.exp (-S.M * dist3 (x k) (x l))) :=
        mul_le_mul (hcov x i j hij) (hcov x k l hkl) (abs_nonneg _) (by positivity)
    _ = C₂ ^ 2 * (Real.exp (-S.M * dist3 (x i) (x j)) * Real.exp (-S.M * dist3 (x k) (x l))) := by
        ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

private lemma psj_two_norm3_le (u v : Vec3) (τ : ℝ) (X : Vec2)
    (h1 : u.1 + v.1 = -2 * τ) (h2 : u.2.1 + v.2.1 = -2 * X.1) (h3 : u.2.2 + v.2.2 = -2 * X.2) :
    τ + norm2 X ≤ norm3 u + norm3 v := by
  have hu : 0 ≤ normSq3 u := by unfold normSq3 dot3; nlinarith
  have hv : 0 ≤ normSq3 v := by unfold normSq3 dot3; nlinarith
  have hX : 0 ≤ normSq2 X := by unfold normSq2 dot2; nlinarith
  have hcs : dot3 u v ≤ norm3 u * norm3 v := by
    unfold norm3
    rw [← Real.sqrt_mul hu]
    refine Real.le_sqrt_of_sq_le ?_
    unfold normSq3 dot3
    nlinarith [sq_nonneg (u.1 * v.2.1 - u.2.1 * v.1), sq_nonneg (u.1 * v.2.2 - u.2.2 * v.1),
      sq_nonneg (u.2.1 * v.2.2 - u.2.2 * v.2.1)]
  have hsum : normSq3 u + normSq3 v + 2 * dot3 u v = 4 * τ ^ 2 + 4 * normSq2 X := by
    have e : normSq3 u + normSq3 v + 2 * dot3 u v =
        (u.1 + v.1) ^ 2 + (u.2.1 + v.2.1) ^ 2 + (u.2.2 + v.2.2) ^ 2 := by
      unfold normSq3 dot3; ring
    rw [e, h1, h2, h3]; unfold normSq2 dot2; ring
  have hu2 : norm3 u ^ 2 = normSq3 u := Real.sq_sqrt hu
  have hv2 : norm3 v ^ 2 = normSq3 v := Real.sq_sqrt hv
  have hX2 : norm2 X ^ 2 = normSq2 X := Real.sq_sqrt hX
  have hu0 : 0 ≤ norm3 u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ norm3 v := Real.sqrt_nonneg _
  refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
  nlinarith [sq_nonneg (τ - norm2 X), sq_nonneg (τ + norm2 X)]

/-- Both crossed pairings span the time gap `τ` and the center-of-mass separation `X`. -/
private lemma psj_cross_geometry (τ s s' : ℝ) (X y y' : Vec2) :
    τ + norm2 X ≤ dist3 (pairCoords τ s s' X y y' 0) (pairCoords τ s s' X y y' 2) +
        dist3 (pairCoords τ s s' X y y' 1) (pairCoords τ s s' X y y' 3) ∧
    τ + norm2 X ≤ dist3 (pairCoords τ s s' X y y' 0) (pairCoords τ s s' X y y' 3) +
        dist3 (pairCoords τ s s' X y y' 1) (pairCoords τ s s' X y y' 2) := by
  constructor <;>
  · refine psj_two_norm3_le _ _ τ X ?_ ?_ ?_ <;> simp only [sub3, pairCoords] <;> ring

/-! #### Part 5: Reflected Spectral Measures and Pair Kernels -/

private lemma psj_measurableSet_window (S : FixedDiskSystem) :
    MeasurableSet (Set.Icc (2 * S.m) S.B ×ˢ ball2 S.rP) :=
  measurableSet_Icc.prod (psj_measurableSet_ball2 _)

private lemma psj_WNorm_nonneg (S : FixedDiskSystem) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) (s : ℝ) (y : Vec2) : 0 ≤ PS.WNorm s y :=
  Real.sqrt_nonneg _

private lemma psj_WNorm_sq (S : FixedDiskSystem) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) (s : ℝ) (y : Vec2) :
    PS.WNorm s y ^ 2 = ∫ q in Set.Icc (2 * S.m) S.B ×ˢ ball2 S.rP,
      Real.exp (2 * (|s| / 2 + 2) * q.1) ∂(PS.ν (|s| / 2 + 2) s y) :=
  Real.sq_sqrt (integral_nonneg fun _ => (Real.exp_pos _).le)

/-- Reflection-depth shift: the cut-off reflected norm is dominated by the pair covariance at any
admissible reflection depth `a`. -/
private lemma psj_WNorm_sq_le (S : FixedDiskSystem) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) (s : ℝ) (y : Vec2) (a : ℝ) (ha : |s| / 2 + 2 ≤ a) :
    PS.WNorm s y ^ 2 ≤
      Real.exp (2 * S.B * a) * S.fourCurrent.source.pairCov (reflectedPairCoords a s y) := by
  have hfin := PS.instFinν a s y ha
  have ha0 : 0 ≤ a := by linarith [abs_nonneg s]
  have hE := psj_measurableSet_window S
  have hshift := PS.hν_shift (|s| / 2 + 2) (a - (|s| / 2 + 2)) s y le_rfl (by linarith)
  rw [show |s| / 2 + 2 + (a - (|s| / 2 + 2)) = a by ring] at hshift
  have heq : ∫ q in Set.Icc (2 * S.m) S.B ×ˢ ball2 S.rP, Real.exp (2 * a * q.1) ∂(PS.ν a s y) =
      PS.WNorm s y ^ 2 := by
    rw [psj_WNorm_sq, hshift, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hE]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]
    congr 1; ring
  rw [← heq, ← PS.hν_mass a s y ha]
  have hbd : ∀ q ∈ Set.Icc (2 * S.m) S.B ×ˢ ball2 S.rP,
      ‖Real.exp (2 * a * q.1)‖ ≤ Real.exp (2 * S.B * a) := fun q hq => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by nlinarith [hq.1.2])
  refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const
    (measure_lt_top _ _) hbd).trans ?_)
  exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) (Real.exp_pos _).le

/-- Cauchy–Schwarz for the pair kernel with exponential weights on a measurable window `A`. -/
private lemma psj_kappa_cs (S : FixedDiskSystem) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) {a s : ℝ} {y : Vec2} {a' s' : ℝ} {y' : Vec2}
    (ha : |s| / 2 + 2 ≤ a) (ha' : |s'| / 2 + 2 ≤ a')
    {A : Set (ℝ × Vec2)} (hA : MeasurableSet A) (b b' K : ℝ)
    (hK : ∀ q ∈ A, Real.exp (2 * b * q.1) ≤ K) (hK' : ∀ q ∈ A, Real.exp (2 * b' * q.1) ≤ K) :
    IntegrableOn (fun q => Real.exp ((b + b') * q.1) * ‖PS.κ a s y a' s' y' q‖) A PS.σ ∧
    (∫ q in A, Real.exp ((b + b') * q.1) * ‖PS.κ a s y a' s' y' q‖ ∂PS.σ) ≤
      Real.sqrt (∫ q in A, Real.exp (2 * b * q.1) ∂(PS.ν a s y)) *
        Real.sqrt (∫ q in A, Real.exp (2 * b' * q.1) ∂(PS.ν a' s' y')) := by
  have hfin := PS.instFinν a s y ha
  have hfin' := PS.instFinν a' s' y' ha'
  let f : ℝ → ℝ × Vec2 → ℝ := fun c => A.indicator (fun q => Real.exp (c * q.1))
  have hf_meas : ∀ c, Measurable (f c) := fun c =>
    (show Measurable (fun q : ℝ × Vec2 => Real.exp (c * q.1)) by fun_prop).indicator hA
  have hf_nn : ∀ c q, 0 ≤ f c q := fun c q =>
    Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) q
  have hf_sq : ∀ c, (fun q => f c q ^ 2) = A.indicator (fun q => Real.exp (2 * c * q.1)) := by
    intro c; funext q
    by_cases hq : q ∈ A
    · simp only [f, Set.indicator_of_mem hq]
      rw [sq, ← Real.exp_add]; congr 1; ring
    · simp [f, Set.indicator_of_notMem hq]
  have hf_int : ∀ c, (∀ q ∈ A, Real.exp (2 * c * q.1) ≤ K) → ∀ μ : Measure (ℝ × Vec2),
      IsFiniteMeasure μ → Integrable (fun q => f c q ^ 2) μ := by
    intro c hc μ hμ
    rw [hf_sq c]
    refine IntegrableOn.integrable_indicator ?_ hA
    refine Measure.integrableOn_of_bounded (M := K) (measure_ne_top _ _)
      (show Measurable (fun q : ℝ × Vec2 => Real.exp (2 * c * q.1)) by
        fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hA] with q hq
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hc q hq
  have hprod : (fun q => f b q * f b' q * ‖PS.κ a s y a' s' y' q‖) =
      A.indicator (fun q => Real.exp ((b + b') * q.1) * ‖PS.κ a s y a' s' y' q‖) := by
    funext q
    by_cases hq : q ∈ A
    · simp only [f, Set.indicator_of_mem hq]
      rw [← Real.exp_add, add_mul]
    · simp [f, Set.indicator_of_notMem hq]
  obtain ⟨h1, h2⟩ := PS.hκ_cs a s y a' s' y' ha ha' (f b) (f b') (hf_meas b) (hf_meas b')
    (hf_nn b) (hf_nn b') (hf_int b hK _ hfin) (hf_int b' hK' _ hfin')
  rw [hprod] at h1 h2
  rw [hf_sq, hf_sq, integral_indicator hA, integral_indicator hA, integral_indicator hA] at h2
  exact ⟨(integrable_indicator_iff hA).mp h1, h2⟩

/-- Even-sector mass gap: the reflected spectral measures give no mass to energies below `2m`. -/
private lemma psj_nu_low_zero (S : FixedDiskSystem) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) {a s : ℝ} (y : Vec2) (ha : |s| / 2 + 2 ≤ a) :
    PS.ν a s y { q | q.1 < 2 * S.m } = 0 := by
  have hm_eq : SL.oddSys.m = S.m := SL.hodd_m.trans (S.fourCurrent.hsource_m.trans S.hfc_m)
  refine measure_mono_null (fun q hq => ?_) (PS.hν_supp a s y ha)
  rintro ⟨h0, _, hspec⟩
  have hgap := prop_oddspectrum_even_gap SL.oddSys PS.evenRow _ hspec
  rw [hm_eq] at hgap
  have hle : Real.sqrt (q.1 ^ 2 - normSq2 q.2) ≤ q.1 := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq h0)
    have : 0 ≤ normSq2 q.2 := by unfold normSq2 dot2; nlinarith
    linarith
  have hq' : q.1 < 2 * S.m := hq
  linarith

private lemma psj_kappa_low_zero (S : FixedDiskSystem) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) {a s a' s' : ℝ} (y y' : Vec2)
    (ha : |s| / 2 + 2 ≤ a) (ha' : |s'| / 2 + 2 ≤ a') :
    ∀ᵐ q ∂PS.σ, q.1 < 2 * S.m → PS.κ a s y a' s' y' q = 0 := by
  have hA : MeasurableSet { q : ℝ × Vec2 | q.1 < 2 * S.m } :=
    measurableSet_lt measurable_fst measurable_const
  obtain ⟨h1, h2⟩ := psj_kappa_cs S SL PS (y := y) (y' := y') ha ha' hA 0 0 1
    (fun q _ => by simp) (fun q _ => by simp)
  rw [Measure.restrict_eq_zero.mpr (psj_nu_low_zero S SL PS y ha), integral_zero_measure,
    Real.sqrt_zero, zero_mul] at h2
  have h0 := (integral_eq_zero_iff_of_nonneg
    (fun q => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) h1).mp
    (le_antisymm h2 (integral_nonneg fun q => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))
  filter_upwards [(ae_restrict_iff' hA).mp h0] with q hq hlt
  have h := hq hlt
  simpa [(Real.exp_pos _).ne'] using h

/-- On the energy window `[2m, B]`, the subtraction measure is the joint spectral measure
restricted to the momentum ball. -/
private lemma psj_muS_restrict (S : FixedDiskSystem) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) :
    S.μ_S.restrict (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)) =
      PS.σ.restrict (Set.Icc (2 * S.m) S.B ×ˢ ball2 S.rP) := by
  rw [PS.hμS_eq, Measure.restrict_restrict (measurableSet_Icc.prod MeasurableSet.univ),
    Set.inter_eq_self_of_subset_right (Set.prod_mono subset_rfl (Set.subset_univ _))]

/-- Low-energy total-variation bound for the subtracted spectral density. -/
private lemma psj_rho_tv (S : FixedDiskSystem) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) (s s' : ℝ) (y y' : Vec2) :
    (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), ‖S.ρ_S q s y s' y'‖ ∂S.μ_S) ≤
      (2 * Real.pi) ^ 2 * PS.WNorm s y * PS.WNorm s' y' := by
  have hE := psj_measurableSet_window S
  have hB : 0 < S.B := by linarith [S.hB_lower, S.hm_pos]
  have ha : 0 ≤ |s| / 2 + 2 := by positivity
  have ha' : 0 ≤ |s'| / 2 + 2 := by positivity
  have hres := psj_muS_restrict S SL PS
  have hae := PS.hρS_eq s s' y y'
  dsimp only at hae
  rw [PS.hμS_eq] at hae
  obtain ⟨-, h2⟩ := psj_kappa_cs S SL PS (y := y) (y' := y') (le_refl (|s| / 2 + 2))
    (le_refl (|s'| / 2 + 2)) hE (|s| / 2 + 2) (|s'| / 2 + 2)
    (Real.exp (2 * (|s| / 2 + 2 + (|s'| / 2 + 2)) * S.B))
    (fun q hq => Real.exp_le_exp.mpr (by nlinarith [hq.1.2, mul_nonneg ha' hB.le]))
    (fun q hq => Real.exp_le_exp.mpr (by nlinarith [hq.1.2, mul_nonneg ha hB.le]))
  rw [← psj_WNorm_sq, ← psj_WNorm_sq, Real.sqrt_sq (psj_WNorm_nonneg S SL PS s y),
    Real.sqrt_sq (psj_WNorm_nonneg S SL PS s' y')] at h2
  rw [hres]
  calc (∫ q in Set.Icc (2 * S.m) S.B ×ˢ ball2 S.rP, ‖S.ρ_S q s y s' y'‖ ∂PS.σ)
      = ∫ q in Set.Icc (2 * S.m) S.B ×ˢ ball2 S.rP, (2 * Real.pi) ^ 2 *
          (Real.exp ((|s| / 2 + 2 + (|s'| / 2 + 2)) * q.1) *
            ‖PS.κ (|s| / 2 + 2) s y (|s'| / 2 + 2) s' y' q‖) ∂PS.σ := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with q hq
        rw [hq, norm_mul, norm_mul, ← Complex.ofReal_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, mul_assoc]
    _ ≤ (2 * Real.pi) ^ 2 * (PS.WNorm s y * PS.WNorm s' y') := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-! #### Part 6: Unimodular Phase Testing of `hsub_id` -/

/-- The unimodular phase of `d_T`, cut off to the momentum ball, recovers its total variation. -/
private lemma psj_dT_phase (S : FixedDiskSystem) (τ s s' : ℝ) (y y' : Vec2) :
    ∃ φ : Vec2 → ℂ, Measurable φ ∧ (∀ P, ‖φ P‖ ≤ 1) ∧ (∀ P, ¬ norm2 P < S.rP → φ P = 0) ∧
      (∫ P, φ P * S.d_T τ P s y s' y' ∂S.μ_R) =
        ((∫ P, ‖S.d_T τ P s y s' y'‖ ∂S.μ_R : ℝ) : ℂ) := by
  have hd : Measurable (fun P : Vec2 => S.d_T τ P s y s' y') :=
    S.hd_meas.comp (show Measurable (fun P : Vec2 => (τ, P, s, y, s', y')) by fun_prop)
  let ψ : Vec2 → ℂ := fun P =>
    starRingEnd ℂ (S.d_T τ P s y s' y') / ((‖S.d_T τ P s y s' y'‖ : ℝ) : ℂ)
  have hψ : Measurable ψ := (Complex.continuous_conj.measurable.comp hd).div
    (Complex.continuous_ofReal.measurable.comp hd.norm)
  have hψ_bd : ∀ P, ‖ψ P‖ ≤ 1 := fun P => by
    simp only [ψ]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  have hψ_mul : ∀ P, ψ P * S.d_T τ P s y s' y' = ((‖S.d_T τ P s y s' y'‖ : ℝ) : ℂ) := fun P => by
    simp only [ψ]
    by_cases h0 : S.d_T τ P s y s' y' = 0
    · simp [h0]
    · have hne : ((‖S.d_T τ P s y s' y'‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hne]
  refine ⟨(ball2 S.rP).indicator ψ, hψ.indicator (psj_measurableSet_ball2 _), fun P => ?_,
    fun P hP => Set.indicator_of_notMem (s := ball2 S.rP) hP _, ?_⟩
  · exact (norm_indicator_le_norm_self _ _).trans (hψ_bd P)
  · rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    have hball : ∀ᵐ P ∂S.μ_R, P ∈ ball2 S.rP := by
      rw [ae_iff]; exact S.hμR_supp
    filter_upwards [hball] with P hP
    rw [Set.indicator_of_mem hP]
    exact hψ_mul P

private lemma psj_CT_norm_le (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : FourCurrentTestedField S) (τ s s' : ℝ) (y y' P : Vec2) :
    ‖fixedDiskCT S.Uj_dens τ P s y s' y'‖ ≤
      ∫ X : Vec2, S.source.UjDerivAbs 0 (pairCoords τ s s' X y y') := by
  refine (psj_norm_phase_transform_le psj_norm_exp_neg_I (fun X : Vec2 => dot2 P X) _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  dsimp only
  rw [Complex.norm_real, Real.norm_eq_abs, psj_abs_Uj_eq S E T]

private lemma psj_CT_integrableOn (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : FourCurrentTestedField S) (r τ s s' : ℝ) (y y' : Vec2) :
    IntegrableOn (fun P : Vec2 => fixedDiskCT S.Uj_dens τ P s y s' y') (ball2 r) volume :=
  Measure.integrableOn_of_bounded (psj_volume_ball2_lt_top r).ne
    (fixedDiskCT_measurable_P S τ s s' y y').aestronglyMeasurable
    (Eventually.of_forall fun P => psj_CT_norm_le S E T τ s s' y y' P)

/-- A bounded density tested on the momentum ball by a phase of modulus at most one. -/
private lemma psj_norm_ball_test_le {φ G : Vec2 → ℂ} {K r : ℝ} (hφ : ∀ P, ‖φ P‖ ≤ 1)
    (hG : ∀ P, ‖G P‖ ≤ K) :
    ‖∫ P in ball2 r, φ P * G P‖ ≤ (volume (ball2 r)).toReal * K := by
  rw [mul_comm]
  refine norm_setIntegral_le_of_norm_le_const (psj_volume_ball2_lt_top r) fun P _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hφ P)).trans (hG P)

/-- Low-energy triangle split of `d_T`: the continuum term plus the subtracted spectral term. -/
private lemma psj_dT_le (S : FixedDiskSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (T : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) (τ s s' : ℝ) (y y' : Vec2) :
    (∫ P, ‖S.d_T τ P s y s' y'‖ ∂S.μ_R) ≤
      (volume (ball2 S.rP)).toReal *
          (∫ X : Vec2, S.fourCurrent.source.UjDerivAbs 0 (pairCoords τ s s' X y y')) +
        if 0 ≤ τ then
          (2 * Real.pi) ^ 2 * PS.WNorm s y * PS.WNorm s' y' * Real.exp (-2 * S.m * τ) else 0 := by
  obtain ⟨φ, hφm, hφ1, hφs, hφd⟩ := psj_dT_phase S τ s s' y y'
  have hsub := S.hsub_id τ s s' y y' φ hφm ⟨1, hφ1⟩ hφs
  rw [hφd] at hsub
  have hnn : 0 ≤ ∫ P, ‖S.d_T τ P s y s' y'‖ ∂S.μ_R := integral_nonneg fun _ => norm_nonneg _
  have hnorm := congrArg norm hsub
  rw [Complex.norm_real, Real.norm_of_nonneg hnn] at hnorm
  rw [hnorm]
  refine (norm_sub_le _ _).trans (add_le_add
    (psj_norm_ball_test_le hφ1 (psj_CT_norm_le S.fourCurrent E T τ s s' y y')) ?_)
  split_ifs with hτ
  · refine (norm_integral_le_integral_norm _).trans ?_
    calc _ ≤ ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
            Real.exp (-2 * S.m * τ) * ‖S.ρ_S q s y s' y'‖ ∂S.μ_S := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((S.hρ_int s s' y y').norm.const_mul _) ?_
          filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (Real.exp_pos _).le
            (hφ1 q.2)).trans (Real.exp_le_exp.mpr (by nlinarith [hq.1.1]))) (norm_nonneg _)
      _ ≤ Real.exp (-2 * S.m * τ) * ((2 * Real.pi) ^ 2 * PS.WNorm s y * PS.WNorm s' y') := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (psj_rho_tv S SL PS s s' y y') (Real.exp_pos _).le
      _ = _ := by ring
  · simp

/-! #### Part 7: High-Energy Representation at Separated Times -/

/-- The damped pair kernel at time separation `τ`. -/
private noncomputable def psjKernel {S : FixedDiskSystem} {SL : SourceSlabLimit S.fourCurrent.source}
    (PS : PairSpectralLimit S SL) (τ s s' : ℝ) (y y' : Vec2) (q : ℝ × Vec2) : ℂ :=
  Complex.exp (-(((τ - (|s| / 2 + 2) - (|s'| / 2 + 2)) * q.1 : ℝ) : ℂ)) *
    PS.κ (|s| / 2 + 2) s y (|s'| / 2 + 2) s' y' q

private lemma psj_norm_kernel {S : FixedDiskSystem} {SL : SourceSlabLimit S.fourCurrent.source}
    (PS : PairSpectralLimit S SL) (τ s s' : ℝ) (y y' : Vec2) (q : ℝ × Vec2) :
    ‖psjKernel PS τ s s' y y' q‖ =
      Real.exp (-((τ - (|s| / 2 + 2) - (|s'| / 2 + 2)) * q.1)) *
        ‖PS.κ (|s| / 2 + 2) s y (|s'| / 2 + 2) s' y' q‖ := by
  unfold psjKernel
  rw [norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma psj_kernel_integrable {S : FixedDiskSystem}
    {SL : SourceSlabLimit S.fourCurrent.source} (PS : PairSpectralLimit S SL)
    {τ s s' : ℝ} (y y' : Vec2) (hτ : |s| / 2 + 2 + (|s'| / 2 + 2) ≤ τ) :
    Integrable (psjKernel PS τ s s' y y') PS.σ := by
  have hκ := PS.hκ_int (|s| / 2 + 2) s y (|s'| / 2 + 2) s' y' le_rfl le_rfl
  refine hκ.mono ((show Measurable (fun q : ℝ × Vec2 =>
    Complex.exp (-(((τ - (|s| / 2 + 2) - (|s'| / 2 + 2)) * q.1 : ℝ) : ℂ))) by
      fun_prop).aestronglyMeasurable.mul hκ.aestronglyMeasurable) ?_
  filter_upwards [psj_kappa_low_zero S SL PS y y' (le_refl (|s| / 2 + 2))
    (le_refl (|s'| / 2 + 2))] with q hq
  rw [psj_norm_kernel]
  by_cases hlt : q.1 < 2 * S.m
  · rw [hq hlt, norm_zero, mul_zero]
  · refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
    have h1 : 0 ≤ q.1 := by linarith [S.hm_pos, not_lt.mp hlt]
    have h2 : 0 ≤ τ - (|s| / 2 + 2) - (|s'| / 2 + 2) := by linarith
    linarith [mul_nonneg h2 h1]

/-- The pair covariance is the spatial Fourier transform of the damped pair kernel. -/
private lemma psj_kernel_transform {S : FixedDiskSystem}
    {SL : SourceSlabLimit S.fourCurrent.source} (PS : PairSpectralLimit S SL)
    {τ s s' : ℝ} (y y' : Vec2) (hτ : |s| / 2 + 2 + (|s'| / 2 + 2) ≤ τ) (X : Vec2) :
    (∫ q, Complex.exp (Complex.I * ((dot2 q.2 X : ℝ) : ℂ)) * psjKernel PS τ s s' y y' q ∂PS.σ) =
      (S.fourCurrent.source.pairCov (pairCoords τ s s' X y y') : ℂ) := by
  rw [PS.hpairCov_eq (|s| / 2 + 2) s y (|s'| / 2 + 2) s' y' τ X le_rfl le_rfl hτ]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only [psjKernel]
  rw [Complex.exp_add]; ring

/-- High-energy tail of the damped pair kernel in terms of the reflected pair covariances. -/
private lemma psj_kernel_tail {S : FixedDiskSystem}
    {SL : SourceSlabLimit S.fourCurrent.source} (PS : PairSpectralLimit S SL)
    {τ s s' : ℝ} (y y' : Vec2) (hτ : |s| / 2 + 2 + (|s'| / 2 + 2) ≤ τ) {C₄ : ℝ} (hC₄ : 0 ≤ C₄)
    (hcov : ∀ a t : ℝ, ∀ x : Vec2,
      S.fourCurrent.source.pairCov (reflectedPairCoords a t x) ≤ C₄) :
    (∫ q in { q : ℝ × Vec2 | S.B < q.1 }, ‖psjKernel PS τ s s' y y' q‖ ∂PS.σ) ≤
      C₄ * Real.exp (-S.B * (τ - (|s| / 2 + 2) - (|s'| / 2 + 2))) := by
  have hA : MeasurableSet { q : ℝ × Vec2 | S.B < q.1 } :=
    measurableSet_lt measurable_const measurable_fst
  set δ : ℝ := τ - (|s| / 2 + 2) - (|s'| / 2 + 2) with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have hexp : ∀ q ∈ { q : ℝ × Vec2 | S.B < q.1 },
      Real.exp (2 * (-(δ / 2)) * q.1) ≤ Real.exp (-S.B * δ) := fun q hq =>
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hq) hδ0])
  obtain ⟨-, h2⟩ := psj_kappa_cs S SL PS (y := y) (y' := y') (le_refl (|s| / 2 + 2))
    (le_refl (|s'| / 2 + 2)) hA (-(δ / 2)) (-(δ / 2)) (Real.exp (-S.B * δ)) hexp hexp
  have hmass : ∀ (t : ℝ) (x : Vec2),
      (∫ q in { q : ℝ × Vec2 | S.B < q.1 }, Real.exp (2 * (-(δ / 2)) * q.1)
        ∂(PS.ν (|t| / 2 + 2) t x)) ≤ C₄ * Real.exp (-S.B * δ) := by
    intro t x
    have hfin := PS.instFinν (|t| / 2 + 2) t x le_rfl
    refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const
      (C := Real.exp (-S.B * δ)) (measure_lt_top _ _) fun q hq => ?_).trans ?_)
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hexp q hq
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      refine (measureReal_mono (Set.subset_univ _)).trans ?_
      exact (PS.hν_mass (|t| / 2 + 2) t x le_rfl).trans_le (hcov _ _ _)
  have hK0 : 0 ≤ C₄ * Real.exp (-S.B * δ) := mul_nonneg hC₄ (Real.exp_pos _).le
  calc (∫ q in { q : ℝ × Vec2 | S.B < q.1 }, ‖psjKernel PS τ s s' y y' q‖ ∂PS.σ)
      = ∫ q in { q : ℝ × Vec2 | S.B < q.1 }, Real.exp ((-(δ / 2) + -(δ / 2)) * q.1) *
          ‖PS.κ (|s| / 2 + 2) s y (|s'| / 2 + 2) s' y' q‖ ∂PS.σ := by
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        dsimp only
        rw [psj_norm_kernel, ← hδ]
        congr 2; ring
    _ ≤ _ := h2
    _ ≤ Real.sqrt (C₄ * Real.exp (-S.B * δ)) * Real.sqrt (C₄ * Real.exp (-S.B * δ)) :=
        mul_le_mul (Real.sqrt_le_sqrt (hmass s y)) (Real.sqrt_le_sqrt (hmass s' y'))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hK0

/-- The subtracted spectral term is the `[2m, B]` window of the damped pair kernel. -/
private lemma psj_low_term {S : FixedDiskSystem}
    {SL : SourceSlabLimit S.fourCurrent.source} (PS : PairSpectralLimit S SL)
    (τ s s' : ℝ) (y y' : Vec2) (φ : Vec2 → ℂ) :
    (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
      φ q.2 * ((Real.exp (-τ * q.1) : ℝ) : ℂ) * S.ρ_S q s y s' y' ∂S.μ_S) =
      ((2 * Real.pi : ℂ) ^ 2) * ∫ q in Set.Icc (2 * S.m) S.B ×ˢ ball2 S.rP,
        φ q.2 * psjKernel PS τ s s' y y' q ∂PS.σ := by
  have hae := PS.hρS_eq s s' y y'
  dsimp only at hae
  rw [PS.hμS_eq] at hae
  rw [psj_muS_restrict S SL PS, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hae] with q hq
  have hexp : ((Real.exp (-τ * q.1) : ℝ) : ℂ) *
      Complex.exp ((((|s| / 2 + 2 + (|s'| / 2 + 2)) * q.1 : ℝ) : ℂ)) =
      Complex.exp (-(((τ - (|s| / 2 + 2) - (|s'| / 2 + 2)) * q.1 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hq]
  unfold psjKernel
  rw [← hexp]; ring

/-- Removing the `[2m, B]` window leaves exactly the energies above `B`. -/
private lemma psj_window_split {S : FixedDiskSystem}
    {SL : SourceSlabLimit S.fourCurrent.source} (PS : PairSpectralLimit S SL)
    {τ s s' : ℝ} (y y' : Vec2) (hτ : |s| / 2 + 2 + (|s'| / 2 + 2) ≤ τ)
    {φ : Vec2 → ℂ} (hφm : Measurable φ) (hφ1 : ∀ P, ‖φ P‖ ≤ 1)
    (hφs : ∀ P, ¬ norm2 P < S.rP → φ P = 0) :
    (∫ q, φ q.2 * psjKernel PS τ s s' y y' q ∂PS.σ) -
        (∫ q in Set.Icc (2 * S.m) S.B ×ˢ ball2 S.rP, φ q.2 * psjKernel PS τ s s' y y' q ∂PS.σ) =
      ∫ q in { q : ℝ × Vec2 | S.B < q.1 }, φ q.2 * psjKernel PS τ s s' y y' q ∂PS.σ := by
  have hE := psj_measurableSet_window S
  have hA : MeasurableSet { q : ℝ × Vec2 | S.B < q.1 } :=
    measurableSet_lt measurable_const measurable_fst
  have hint : Integrable (fun q => φ q.2 * psjKernel PS τ s s' y y' q) PS.σ :=
    (psj_kernel_integrable PS y y' hτ).bdd_mul (c := 1)
      (hφm.comp measurable_snd).aestronglyMeasurable (Eventually.of_forall fun q => hφ1 q.2)
  rw [← integral_indicator hE, ← integral_indicator hA, ← integral_sub hint (hint.indicator hE)]
  refine integral_congr_ae ?_
  filter_upwards [psj_kappa_low_zero S SL PS y y' (le_refl (|s| / 2 + 2))
    (le_refl (|s'| / 2 + 2))] with q hq
  by_cases hB : S.B < q.1
  · have h1 : q ∉ Set.Icc (2 * S.m) S.B ×ˢ ball2 S.rP := fun h => absurd h.1.2 (not_le.mpr hB)
    rw [Set.indicator_of_notMem h1, Set.indicator_of_mem (show q ∈ { q : ℝ × Vec2 | S.B < q.1 }
      from hB), sub_zero]
  · rw [Set.indicator_of_notMem (show q ∉ { q : ℝ × Vec2 | S.B < q.1 } from hB)]
    by_cases hlow : q.1 < 2 * S.m
    · have h0 : psjKernel PS τ s s' y y' q = 0 := by unfold psjKernel; rw [hq hlow, mul_zero]
      simp [h0]
    · by_cases hP : norm2 q.2 < S.rP
      · rw [Set.indicator_of_mem (show q ∈ Set.Icc (2 * S.m) S.B ×ˢ ball2 S.rP from
          ⟨⟨not_lt.mp hlow, not_lt.mp hB⟩, hP⟩), sub_self]
      · simp [hφs q.2 hP]

/-! #### Part 8: Pair Covariance Bounds and the Two High-Energy Time Regimes -/

/-- The pair covariance is dominated by the connected part and the crossed two-point majorants. -/
private lemma psj_pairCov_le (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : FourCurrentTestedField S) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hcov : ∀ x i j, i ≠ j →
      |∫ w, S.source.a 0 x i w * S.source.a 0 x j w ∂S.source.P| ≤
        C₂ * Real.exp (-S.source.M * dist3 (x i) (x j)))
    (s s' τ : ℝ) (X y y' : Vec2) :
    let x := pairCoords τ s s' X y y'
    S.source.pairCov x ≤ S.source.UjDerivAbs 0 x +
      |C₂ * Real.exp (-S.source.M * dist3 (x 0) (x 3)) *
        (C₂ * Real.exp (-S.source.M * dist3 (x 1) (x 2)))| +
      |C₂ * Real.exp (-S.source.M * dist3 (x 0) (x 2)) *
        (C₂ * Real.exp (-S.source.M * dist3 (x 1) (x 3)))| := by
  intro x
  have hmaj : ∀ u v u' v' : Vec3,
      |C₂ * Real.exp (-S.source.M * dist3 u v) * (C₂ * Real.exp (-S.source.M * dist3 u' v'))| =
        C₂ ^ 2 * Real.exp (-S.source.M * (dist3 u v + dist3 u' v')) := by
    intro u v u' v'
    rw [abs_of_nonneg (by positivity), mul_add, Real.exp_add]; ring
  have h1 := (le_abs_self _).trans (psj_cross_le S.source hC₂ hcov x
    (show (0 : Fin 4) ≠ 2 by decide) (show (1 : Fin 4) ≠ 3 by decide))
  have h2 := (le_abs_self _).trans (psj_cross_le S.source hC₂ hcov x
    (show (0 : Fin 4) ≠ 3 by decide) (show (1 : Fin 4) ≠ 2 by decide))
  have h3 : S.Uj_dens (sub3 (x 0) (x 3), sub3 (x 1) (x 3), sub3 (x 2) (x 3)) ≤
      S.source.UjDerivAbs 0 x := by
    rw [← psj_ursell4_eq_Uj S E T x]; exact le_abs_self _
  rw [hmaj, hmaj, psj_pairCov_eq S E T x]
  linarith

/-- Uniform bound on the reflected pair covariances. -/
private lemma psj_pairCov_bounded (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : FourCurrentTestedField S) (SL : SourceSlabLimit S.source) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hcov : ∀ x i j, i ≠ j →
      |∫ w, S.source.a 0 x i w * S.source.a 0 x j w ∂S.source.P| ≤
        C₂ * Real.exp (-S.source.M * dist3 (x i) (x j))) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ a t : ℝ, ∀ x : Vec2,
      S.source.pairCov (reflectedPairCoords a t x) ≤ C₄ := by
  obtain ⟨C, hC, -, hdiam⟩ := lem_productgap S.source SL 0
  have hm := S.source.hm_pos
  have hM : 0 < S.source.M := by linarith [S.source.hM_lower]
  refine ⟨C * (max 1 (2 / (2 * S.source.m))) ^ 2 + C₂ ^ 2 + C₂ ^ 2, by positivity,
    fun a t x => ?_⟩
  have hU : S.source.UjDerivAbs 0 (reflectedPairCoords a t x) ≤
      C * (max 1 (2 / (2 * S.source.m))) ^ 2 := by
    have hd0 : 0 ≤ fourDiam (reflectedPairCoords a t x) :=
      (norm2_nonneg (0, 0)).trans ((le_max_left _ _).trans
        (sec3_pair_coords_geometry.1 (2 * a) t t (0, 0) x x).2)
    refine (hdiam _).trans ?_
    rw [mul_assoc, show -2 * S.source.m = -(2 * S.source.m) by ring]
    exact mul_le_mul_of_nonneg_left (sq_one_add_mul_exp_neg_le (by linarith) hd0) hC.le
  have hle : ∀ u v u' v' : Vec3,
      |C₂ * Real.exp (-S.source.M * dist3 u v) * (C₂ * Real.exp (-S.source.M * dist3 u' v'))| ≤
        C₂ ^ 2 := by
    intro u v u' v'
    have h1 : ∀ p q : Vec3, Real.exp (-S.source.M * dist3 p q) ≤ 1 := fun p q =>
      Real.exp_le_one_iff.mpr (by
        nlinarith [mul_nonneg hM.le (show 0 ≤ dist3 p q from Real.sqrt_nonneg _)])
    rw [abs_of_nonneg (by positivity), sq]
    exact mul_le_mul (mul_le_of_le_one_right hC₂ (h1 u v)) (mul_le_of_le_one_right hC₂ (h1 u' v'))
      (by positivity) hC₂
  refine (psj_pairCov_le S E T hC₂ hcov t t (2 * a) (0, 0) x x).trans ?_
  exact add_le_add (add_le_add hU (hle _ _ _ _)) (hle _ _ _ _)

/-- Separated times: after the `[2m, B]` window cancels against the subtraction, `d_T` is the
high-energy tail minus the Fourier transform of the crossed pairings. -/
private lemma psj_high_energy_separated (S : FixedDiskSystem)
    (E : FourCurrentLatticeLimit S.fourCurrent) (T : FourCurrentTestedField S.fourCurrent)
    (SL : SourceSlabLimit S.fourCurrent.source) (PS : PairSpectralLimit S SL)
    {C₂ C₄ : ℝ} (hC₂ : 0 ≤ C₂)
    (hcov : ∀ x i j, i ≠ j →
      |∫ w, S.fourCurrent.source.a 0 x i w * S.fourCurrent.source.a 0 x j w
        ∂S.fourCurrent.source.P| ≤
        C₂ * Real.exp (-S.fourCurrent.source.M * dist3 (x i) (x j)))
    (hC₄ : 0 ≤ C₄)
    (hpair : ∀ a t : ℝ, ∀ x : Vec2,
      S.fourCurrent.source.pairCov (reflectedPairCoords a t x) ≤ C₄)
    {τ s s' : ℝ} (y y' : Vec2) (hτ : |s| / 2 + 2 + (|s'| / 2 + 2) ≤ τ) :
    (∫ P, ‖S.d_T τ P s y s' y'‖ ∂S.μ_R) ≤
      (2 * Real.pi) ^ 2 * (C₄ * Real.exp (-S.B * (τ - (|s| / 2 + 2) - (|s'| / 2 + 2)))) +
        (volume (ball2 S.rP)).toReal *
          (2 * C₂ ^ 2 * Real.exp (-S.M * τ) * ∫ X : Vec2, Real.exp (-S.M * norm2 X)) := by
  have hτ0 : 0 ≤ τ := by linarith [abs_nonneg s, abs_nonneg s']
  have hM : 0 < S.M := by linarith [S.hm_pos, S.hB_lower, S.hB_upper]
  obtain ⟨φ, hφm, hφ1, hφs, hφd⟩ := psj_dT_phase S τ s s' y y'
  have hκ' := psj_kernel_integrable PS y y' hτ
  let pc : Vec2 → ℝ := fun X => S.fourCurrent.source.pairCov (pairCoords τ s s' X y y')
  let U : Vec2 → ℝ := fun X =>
    S.fourCurrent.Uj_dens (pairCoordsDiffFun ((τ, s, s'), (X, y, y')))
  let Cr : Vec2 → ℝ := fun X => pc X - U X
  have hF : ∀ X, (∫ q, Complex.exp (Complex.I * ((dot2 q.2 X : ℝ) : ℂ)) *
      psjKernel PS τ s s' y y' q ∂PS.σ) = (pc X : ℂ) := psj_kernel_transform PS y y' hτ
  have hpc_cont : Continuous (fun X => (pc X : ℂ)) := by
    have h := psj_phase_transform_continuous psj_norm_exp_I (μ := PS.σ)
      (θ := fun X q => dot2 q.2 X) (fun X => by unfold dot2; fun_prop)
      (fun q => by unfold dot2; fun_prop) hκ'
    simpa only [hF] using h
  have hpc_meas : Measurable pc := Complex.measurable_re.comp hpc_cont.measurable
  have hU_meas : Measurable U := psj_Uj_slice_measurable S.fourCurrent τ s s' y y'
  have hU_int : Integrable U volume := by
    obtain ⟨_, _, h⟩ := sec5_CT_X_integral_bound S.fourCurrent.source SL 0 le_rfl
      (S.fourCurrent.source.m / 2) (half_pos S.fourCurrent.source.hm_pos)
      (half_lt_self S.fourCurrent.source.hm_pos)
    have habs : ∀ X, S.fourCurrent.source.UjDerivAbs 0 (pairCoords τ s s' X y y') = ‖U X‖ :=
      fun X => (psj_abs_Uj_eq S.fourCurrent E T τ s s' X y y').symm
    have h' := h τ s s' y y'
    simp only [habs] at h'
    exact (integrable_norm_iff hU_meas.aestronglyMeasurable).mp
      (h' hU_meas.norm.aestronglyMeasurable).1
  have hCr_bd : ∀ X, ‖Cr X‖ ≤
      2 * C₂ ^ 2 * Real.exp (-S.M * τ) * Real.exp (-S.M * norm2 X) := by
    intro X
    have hdec := psj_pairCov_eq S.fourCurrent E T (pairCoords τ s s' X y y')
    have hgeom := psj_cross_geometry τ s s' X y y'
    have hexp : ∀ d : ℝ, τ + norm2 X ≤ d → C₂ ^ 2 * Real.exp (-S.fourCurrent.source.M * d) ≤
        C₂ ^ 2 * (Real.exp (-S.M * τ) * Real.exp (-S.M * norm2 X)) := by
      intro d hd
      rw [S.hfc_M, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)
    have h1 := (psj_cross_le S.fourCurrent.source hC₂ hcov (pairCoords τ s s' X y y')
      (show (0 : Fin 4) ≠ 2 by decide) (show (1 : Fin 4) ≠ 3 by decide)).trans
        (hexp _ hgeom.1)
    have h2 := (psj_cross_le S.fourCurrent.source hC₂ hcov (pairCoords τ s s' X y y')
      (show (0 : Fin 4) ≠ 3 by decide) (show (1 : Fin 4) ≠ 2 by decide)).trans
        (hexp _ hgeom.2)
    have hCr : Cr X = _ := sub_eq_of_eq_add' hdec
    rw [hCr, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    ring
  have hexp_int := (psj_integrable_exp_neg_mul_norm2 hM).const_mul
    (2 * C₂ ^ 2 * Real.exp (-S.M * τ))
  have hCr_int : Integrable Cr volume := hexp_int.mono'
    (hpc_meas.sub hU_meas).aestronglyMeasurable (Eventually.of_forall hCr_bd)
  have hpc_eq : ∀ X, (pc X : ℂ) = (U X : ℂ) + (Cr X : ℂ) := fun X => by
    simp only [Cr]; push_cast; ring
  have hpc_int : Integrable (fun X => (pc X : ℂ)) volume := by
    simp only [hpc_eq]; exact hU_int.ofReal.add hCr_int.ofReal
  let H : Vec2 → ℂ := fun P =>
    ∫ X : Vec2, Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) * (Cr X : ℂ)
  have hdot : ∀ P : Vec2, Measurable (fun X : Vec2 => dot2 P X) := fun P => by
    unfold dot2; fun_prop
  have hH_cont : Continuous H := psj_phase_transform_continuous psj_norm_exp_neg_I
    (θ := fun P X => dot2 P X) hdot (fun X => by unfold dot2; fun_prop) hCr_int.ofReal
  have hH_bd : ∀ P, ‖H P‖ ≤
      2 * C₂ ^ 2 * Real.exp (-S.M * τ) * ∫ X : Vec2, Real.exp (-S.M * norm2 X) := by
    intro P
    refine (psj_norm_phase_transform_le psj_norm_exp_neg_I (fun X : Vec2 => dot2 P X) _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono hCr_int.ofReal.norm hexp_int fun X => ?_
    dsimp only
    rw [Complex.norm_real]
    exact hCr_bd X
  have hG : ∀ P, (∫ X : Vec2, Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) * (pc X : ℂ)) =
      fixedDiskCT S.fourCurrent.Uj_dens τ P s y s' y' + H P := by
    intro P
    simp only [hpc_eq, mul_add]
    exact integral_add (psj_phase_mul_integrable psj_norm_exp_neg_I (hdot P) hU_int.ofReal)
      (psj_phase_mul_integrable psj_norm_exp_neg_I (hdot P) hCr_int.ofReal)
  have hinv := sec5_measure_fourier_inversion PS.σ _ hκ' (by simpa only [hF] using hpc_int)
    S.rP S.hrP_pos φ hφm ⟨1, hφ1⟩ hφs
  simp only [hF, hG, mul_add] at hinv
  have hφ_ae : ∀ᵐ P ∂(volume.restrict (ball2 S.rP)), ‖φ P‖ ≤ 1 := Eventually.of_forall hφ1
  have hH_on : IntegrableOn H (ball2 S.rP) volume := Measure.integrableOn_of_bounded
    (psj_volume_ball2_lt_top _).ne hH_cont.aestronglyMeasurable (Eventually.of_forall hH_bd)
  rw [integral_add
    ((psj_CT_integrableOn S.fourCurrent E T S.rP τ s s' y y').bdd_mul
      hφm.aestronglyMeasurable hφ_ae)
    (hH_on.bdd_mul hφm.aestronglyMeasurable hφ_ae)] at hinv
  have hsub := S.hsub_id τ s s' y y' φ hφm ⟨1, hφ1⟩ hφs
  rw [hφd, ite_eq_left hτ0, psj_low_term PS τ s s' y y' φ] at hsub
  have hsplit := psj_window_split PS y y' hτ hφm hφ1 hφs
  have hfinal : ((∫ P, ‖S.d_T τ P s y s' y'‖ ∂S.μ_R : ℝ) : ℂ) =
      ((2 * Real.pi : ℂ) ^ 2) *
          (∫ q in { q : ℝ × Vec2 | S.B < q.1 }, φ q.2 * psjKernel PS τ s s' y y' q ∂PS.σ) -
        ∫ P in ball2 S.rP, φ P * H P := by
    rw [hsub, ← hsplit]
    linear_combination -hinv
  have hnorm := congrArg norm hfinal
  rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hnorm
  rw [hnorm]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (psj_norm_ball_test_le hφ1 hH_bd))
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (psj_kernel_tail PS y y' hτ hC₄ hpair)
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    hκ'.norm.integrableOn (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 q.2)

/-- Positive-time high-energy bound, joining separated times with the bounded overlap regime. -/
private lemma psj_high_energy_all_times (S : FixedDiskSystem)
    (E : FourCurrentLatticeLimit S.fourCurrent) (T : FourCurrentTestedField S.fourCurrent)
    (SL : SourceSlabLimit S.fourCurrent.source) (PS : PairSpectralLimit S SL)
    {C₂ C₄ C_W C_ρ : ℝ} (hC₂ : 0 ≤ C₂)
    (hcov : ∀ x i j, i ≠ j →
      |∫ w, S.fourCurrent.source.a 0 x i w * S.fourCurrent.source.a 0 x j w
        ∂S.fourCurrent.source.P| ≤
        C₂ * Real.exp (-S.fourCurrent.source.M * dist3 (x i) (x j)))
    (hC₄ : 0 ≤ C₄)
    (hpair : ∀ a t : ℝ, ∀ x : Vec2,
      S.fourCurrent.source.pairCov (reflectedPairCoords a t x) ≤ C₄)
    (hCW : 0 < C_W) (hW : ∀ s y, PS.WNorm s y ≤ C_W) (hCρ : 0 < C_ρ)
    (hhalf : ∀ (τ s s' : ℝ) (y y' : Vec2), 0 ≤ τ →
      (∫ P, ‖S.d_T τ P s y s' y'‖ ∂S.μ_R) ≤
        C_ρ * Real.exp (-(2 * S.m - S.m / 2) *
          max (τ + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) +
        C_ρ * PS.WNorm s y * PS.WNorm s' y' * Real.exp (-2 * S.m * τ)) :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ τ s s' : ℝ, ∀ y y' : Vec2, 0 ≤ τ →
      (∫ P : Vec2, ‖S.d_T τ P s y s' y'‖ ∂S.μ_R) ≤
        C_B * Real.exp (-S.B * (τ - (|s| + |s'|) / 2)) := by
  have hm : 0 < S.m := S.hm_pos
  have hB : 0 < S.B := by linarith [S.hB_lower]
  have hW0 := psj_WNorm_nonneg S SL PS
  set I_X : ℝ := ∫ X : Vec2, Real.exp (-S.M * norm2 X) with hIX
  have hIX0 : 0 ≤ I_X := integral_nonneg fun _ => (Real.exp_pos _).le
  set V : ℝ := (volume (ball2 S.rP)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set K₁ : ℝ := (2 * Real.pi) ^ 2 * C₄ * Real.exp (4 * S.B)
  set K₂ : ℝ := V * (2 * C₂ ^ 2 * I_X)
  set K₃ : ℝ := (C_ρ + C_ρ * C_W * C_W) * Real.exp (4 * S.B)
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hK₃ : 0 < K₃ := by positivity
  refine ⟨K₁ + K₂ + K₃, by positivity, fun τ s s' y y' hτ => ?_⟩
  have hs : 0 ≤ (|s| + |s'|) / 2 := by positivity
  set D : ℝ := Real.exp (-S.B * (τ - (|s| + |s'|) / 2)) with hD
  have hD0 : 0 < D := Real.exp_pos _
  by_cases hsep : |s| / 2 + 2 + (|s'| / 2 + 2) ≤ τ
  · refine (psj_high_energy_separated S E T SL PS hC₂ hcov hC₄ hpair y y' hsep).trans ?_
    have h1 : Real.exp (-S.B * (τ - (|s| / 2 + 2) - (|s'| / 2 + 2))) =
        Real.exp (4 * S.B) * D := by
      rw [hD, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-S.M * τ) ≤ D := Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_right S.hB_upper.le hτ, mul_nonneg hB.le hs])
    rw [h1]
    have h3 : V * (2 * C₂ ^ 2 * Real.exp (-S.M * τ) * I_X) ≤ K₂ * D := by
      calc _ = K₂ * Real.exp (-S.M * τ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hK₂
    have h4 : (2 * Real.pi) ^ 2 * (C₄ * (Real.exp (4 * S.B) * D)) = K₁ * D := by ring
    rw [h4, add_mul, add_mul]
    linarith [mul_pos hK₃ hD0]
  · have hmax : 0 ≤ max (τ + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2) :=
      le_max_of_le_left (by linarith)
    have h1 : Real.exp (-(2 * S.m - S.m / 2) *
        max (τ + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : Real.exp (-2 * S.m * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hWW : C_ρ * PS.WNorm s y * PS.WNorm s' y' ≤ C_ρ * C_W * C_W :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hW s y) hCρ.le) (hW s' y') (hW0 s' y')
        (by positivity)
    have hWW0 : 0 ≤ C_ρ * PS.WNorm s y * PS.WNorm s' y' :=
      mul_nonneg (mul_nonneg hCρ.le (hW0 s y)) (hW0 s' y')
    have h3 : 1 ≤ Real.exp (4 * S.B) * D := by
      rw [hD, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [not_le.mp hsep])
    have h4 : (∫ P : Vec2, ‖S.d_T τ P s y s' y'‖ ∂S.μ_R) ≤ C_ρ + C_ρ * C_W * C_W :=
      (hhalf τ s s' y y' hτ).trans (add_le_add (mul_le_of_le_one_right hCρ.le h1)
        ((mul_le_of_le_one_right hWW0 h2).trans hWW))
    have h5 : C_ρ + C_ρ * C_W * C_W ≤ K₃ * D := by
      have h := mul_le_mul_of_nonneg_left h3
        (show 0 ≤ C_ρ + C_ρ * C_W * C_W by positivity)
      calc _ = (C_ρ + C_ρ * C_W * C_W) * 1 := (mul_one _).symm
        _ ≤ _ := h
        _ = _ := by ring
    rw [add_mul, add_mul]
    linarith [mul_nonneg hK₁ hD0.le, mul_nonneg hK₂ hD0.le]

/-! #### Part 9: Assembly -/

/-- Complete derivation of the six quantitative decay bounds and `c_T` integrability for
Proposition 5.1 directly from `PairSpectralLimit` and the Section 2–4 scaling-limit inputs. -/
theorem sec5_derive_fixedDisk_bounds_from_pairSpectral
    (S : FixedDiskSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (T : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) :
    (∀ T_t s s' : ℝ, ∀ y y' : Vec2,
      IntegrableOn (fun P : Vec2 => fixedDiskCT S.fourCurrent.Uj_dens T_t P s y s' y') (ball2 S.rP) volume) ∧
    (∀ s y, 0 ≤ PS.WNorm s y) ∧
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ s : ℝ, ∀ y : Vec2, ∀ a : ℝ, |s| / 2 + 2 ≤ a →
      PS.WNorm s y ^ 2 ≤ C₁ * (1 + a + norm2 y) ^ 2 *
        Real.exp (2 * S.B * a - 2 * S.M * |s| - 2 * S.m * (2 * a - |s|))) ∧
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ s : ℝ, ∀ y : Vec2, ∀ a : ℝ, |s| / 2 + 2 ≤ a →
      2 * S.m * norm2 y ≤ 4 * S.M * a →
      PS.WNorm s y ^ 2 ≤ C₂ * (1 + a + norm2 y) ^ 2 *
        Real.exp (2 * S.B * a - 2 * S.m * norm2 y)) ∧
    (∃ C_ν : ℝ, 0 < C_ν ∧ ∀ s s' : ℝ, ∀ y y' : Vec2,
      (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), ‖S.ρ_S q s y s' y'‖ ∂S.μ_S) ≤
        C_ν * PS.WNorm s y * PS.WNorm s' y') ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < S.m → ∃ C_ρ : ℝ, 0 < C_ρ ∧ ∀ T_t s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T_t →
      (∫ P : Vec2, ‖S.d_T T_t P s y s' y'‖ ∂S.μ_R) ≤
        C_ρ * Real.exp (-(2 * S.m - ρ) * max (T_t + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) +
        C_ρ * PS.WNorm s y * PS.WNorm s' y' * Real.exp (-2 * S.m * T_t)) ∧
    (∃ C_B : ℝ, 0 < C_B ∧ ∀ T_t s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T_t →
      (∫ P : Vec2, ‖S.d_T T_t P s y s' y'‖ ∂S.μ_R) ≤
        C_B * Real.exp (-S.B * (T_t - (|s| + |s'|) / 2))) ∧
    (∃ C_neg ρ_neg : ℝ, 0 < C_neg ∧ 0 < ρ_neg ∧ ρ_neg < S.m ∧
      ∀ T_t s s' : ℝ, ∀ y y' : Vec2, T_t < 0 →
        (∫ P : Vec2, ‖S.d_T T_t P s y s' y'‖ ∂S.μ_R) ≤
          C_neg * Real.exp (S.m * T_t - ρ_neg * (|s| + |s'| + norm2 y + norm2 y'))) := by
  have hm_src : S.fourCurrent.source.m = S.m := S.fourCurrent.hsource_m.trans S.hfc_m
  have hM_src : S.fourCurrent.source.M = S.M := S.hfc_M
  have hm : 0 < S.m := S.hm_pos
  have hB : 0 < S.B := by linarith [S.hB_lower]
  have hM : 0 < S.M := hB.trans S.hB_upper
  have hW0 : ∀ s y, 0 ≤ PS.WNorm s y := psj_WNorm_nonneg S SL PS
  obtain ⟨C₂f, -, hC₂f, -, hcovf, -⟩ := sec3_derive_hcov_and_slab_bounds S.fourCurrent.source SL
  have hC₂ : 0 ≤ C₂f 0 := hC₂f 0
  have hcov := hcovf 0
  obtain ⟨C₄, hC₄, hpair⟩ := psj_pairCov_bounded S.fourCurrent E T SL hC₂ hcov
  obtain ⟨htime, hspace⟩ := sec5_derive_WNorm_bounds S.fourCurrent.source SL S.B PS.WNorm
    (fun u v => C₂f 0 * Real.exp (-S.fourCurrent.source.M * dist3 u v)) (C₂f 0) hC₂
    (fun u v => (abs_of_nonneg (mul_nonneg hC₂ (Real.exp_pos _).le)).le)
    (fun s y a ha => (psj_WNorm_sq_le S SL PS s y a ha).trans (mul_le_mul_of_nonneg_left
      (psj_pairCov_le S.fourCurrent E T hC₂ hcov s s (2 * a) (0, 0) y y) (Real.exp_pos _).le))
  rw [hM_src, hm_src] at htime hspace
  have hUj_meas : ∀ (τ s s' : ℝ) (y y' : Vec2), AEStronglyMeasurable
      (fun X : Vec2 => S.fourCurrent.source.UjDerivAbs 0 (pairCoords τ s s' X y y')) volume := by
    intro τ s s' y y'
    simp only [← psj_abs_Uj_eq S.fourCurrent E T]
    exact (psj_Uj_slice_measurable S.fourCurrent τ s s' y y').norm.aestronglyMeasurable
  obtain ⟨hdiam, C_neg, ρ_neg, hCneg, hρ_neg, hρ_neg_lt, hneg⟩ :=
    sec5_derive_DT_diam_and_neg_bounds S.fourCurrent.source SL (volume (ball2 S.rP)).toReal
      ENNReal.toReal_nonneg (fun τ s y s' y' => ∫ P, ‖S.d_T τ P s y s' y'‖ ∂S.μ_R)
      (fun τ s y s' y' => ∫ P, ‖S.d_T τ P s y s' y'‖ ∂S.μ_R) PS.WNorm hW0 hUj_meas
      ⟨(2 * Real.pi) ^ 2, by positivity, fun τ s s' y y' hτ => by
        have h := psj_dT_le S E T SL PS τ s s' y y'
        rwa [ite_eq_left hτ, ← hm_src] at h⟩
      (fun τ s s' y y' hτ => by
        have h := psj_dT_le S E T SL PS τ s s' y y'
        rw [ite_eq_right (not_le.mpr hτ), add_zero] at h
        rwa [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)])
  rw [hm_src] at hdiam hneg hρ_neg_lt
  refine ⟨fun τ s s' y y' => psj_CT_integrableOn S.fourCurrent E T S.rP τ s s' y y', hW0, htime,
    hspace, ⟨(2 * Real.pi) ^ 2, by positivity, psj_rho_tv S SL PS⟩, hdiam, ?_,
    C_neg, ρ_neg, hCneg, hρ_neg, hρ_neg_lt, fun τ s s' y y' hτ =>
      (Real.le_norm_self _).trans (hneg τ s s' y y' hτ)⟩
  obtain ⟨C_W, c_W, hCW, hcW, hW⟩ :=
    sec5_W_decay_scalar S.m S.B S.M hm S.hB_lower S.hB_upper PS.WNorm hW0 htime hspace
  obtain ⟨C_ρ, hCρ, hhalf⟩ := hdiam (S.m / 2) (by linarith) (by linarith)
  exact psj_high_energy_all_times S E T SL PS hC₂ hcov hC₄ hpair hCW
    (fun s y => (hW s y).trans (mul_le_of_le_one_right hCW.le (Real.exp_le_one_iff.mpr (by
      nlinarith [add_nonneg (abs_nonneg s) (norm2_nonneg y)])))) hCρ hhalf

end IsingNontrivialScattering.Proofs
