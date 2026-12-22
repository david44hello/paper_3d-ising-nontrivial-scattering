-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec5PairSmallAndCT
import IsingNontrivialScattering.Proofs.Sec5FixedDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Section 5: Reflected Low-Energy Subtraction, Spectral TV Bound & High-Energy Disjoint-Slab Decay -/

-- `hm` and `hB` belong to the stated interface; the estimate itself does not need them.
set_option linter.unusedVariables false in
/-- Spectral-measure total-variation and Laplace-weighted decay on `[2m, B]`:
from pointwise norm domination `‖mu E s y s' y'‖ ≤ C_ν * WNorm s y * WNorm s' y'` on
`E ∈ [2m, B]`, deduce both the total-variation bound and the `exp(-2m T)` decay of the
subtracted low-energy transform `∫_{E ∈ [2m, B]} exp(-T E) • mu E s y s' y' ∂μ_E` for `T ≥ 0`. -/
theorem sec5_spectral_measure_tv_and_laplace_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m B C_ν : ℝ) (hm : 0 < m) (hB : 2 * m < B) (hC_ν : 0 < C_ν)
    (μ_E : Measure ℝ) [IsFiniteMeasure μ_E]
    (WNorm : ℝ → Vec2 → ℝ) (hWNorm_nonneg : ∀ s y, 0 ≤ WNorm s y)
    (mu : ℝ → ℝ → Vec2 → ℝ → Vec2 → V)
    (hmu_meas : ∀ s s' y y', AEStronglyMeasurable (fun E : ℝ => mu E s y s' y') (μ_E.restrict (Set.Icc (2 * m) B)))
    (hmu_bound : ∀ E ∈ Set.Icc (2 * m) B, ∀ s s' : ℝ, ∀ y y' : Vec2,
      ‖mu E s y s' y'‖ ≤ C_ν * WNorm s y * WNorm s' y') :
    let M_E := (μ_E (Set.Icc (2 * m) B)).toReal
    (∀ s s' : ℝ, ∀ y y' : Vec2,
      ∫ E in Set.Icc (2 * m) B, ‖mu E s y s' y'‖ ∂μ_E ≤ C_ν * M_E * WNorm s y * WNorm s' y') ∧
    (∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
      ‖∫ E in Set.Icc (2 * m) B, Real.exp (-T * E) • mu E s y s' y' ∂μ_E‖ ≤
        C_ν * M_E * WNorm s y * WNorm s' y' * Real.exp (-2 * m * T)) := by
  intro M_E
  have hconst : ∀ c : ℝ, ∫ _E in Set.Icc (2 * m) B, c ∂μ_E = M_E * c := fun c => by
    rw [setIntegral_const, smul_eq_mul]; rfl
  have hW_nn : ∀ s s' : ℝ, ∀ y y' : Vec2, 0 ≤ C_ν * WNorm s y * WNorm s' y' := fun s s' y y' =>
    mul_nonneg (mul_nonneg hC_ν.le (hWNorm_nonneg s y)) (hWNorm_nonneg s' y')
  refine ⟨fun s s' y y' => ?_, fun T s s' y y' hT => ?_⟩
  · have hint : IntegrableOn (fun E : ℝ => mu E s y s' y') (Set.Icc (2 * m) B) μ_E :=
      Integrable.mono' (integrable_const (C_ν * WNorm s y * WNorm s' y')) (hmu_meas s s' y y')
        ((ae_restrict_iff' measurableSet_Icc).mpr
          (ae_of_all _ fun E hE => hmu_bound E hE s s' y y'))
    calc ∫ E in Set.Icc (2 * m) B, ‖mu E s y s' y'‖ ∂μ_E
        ≤ ∫ _E in Set.Icc (2 * m) B, C_ν * WNorm s y * WNorm s' y' ∂μ_E :=
          setIntegral_mono_on hint.norm (integrable_const _) measurableSet_Icc
            fun E hE => hmu_bound E hE s s' y y'
      _ = C_ν * M_E * WNorm s y * WNorm s' y' := by rw [hconst]; ring
  · have hpt : ∀ E ∈ Set.Icc (2 * m) B, ‖Real.exp (-T * E) • mu E s y s' y'‖ ≤
        Real.exp (-2 * m * T) * (C_ν * WNorm s y * WNorm s' y') := by
      intro E hE
      have hexp : Real.exp (-T * E) ≤ Real.exp (-2 * m * T) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hE.1 hT])
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul hexp (hmu_bound E hE s s' y y') (norm_nonneg _) (Real.exp_pos _).le
    calc ‖∫ E in Set.Icc (2 * m) B, Real.exp (-T * E) • mu E s y s' y' ∂μ_E‖
        ≤ ∫ _E in Set.Icc (2 * m) B,
            Real.exp (-2 * m * T) * (C_ν * WNorm s y * WNorm s' y') ∂μ_E :=
          norm_integral_le_of_norm_le (integrable_const _)
            ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hpt))
      _ = C_ν * M_E * WNorm s y * WNorm s' y' * Real.exp (-2 * m * T) := by rw [hconst]; ring

-- `hChi` belongs to the stated interface; the estimate itself does not need it.
set_option linter.unusedVariables false in
/-- Large-`T` disjoint-slab high-energy bound:
combining the disjoint-slab decomposition `D_T = High_T - Cross1_T - Cross2_T` for
`T ≥ (|s| + |s'|)/2 + 4` (with high-energy spectral decay `B` and crossing covariance decay `2M > B`)
and the overlapping-slab uniform bound for `0 ≤ T < (|s| + |s'|)/2 + 4` yields
`‖D_T‖ ≤ C_B * exp(-B * (T - (|s| + |s'|)/2))` for ALL `T ≥ 0`. -/
theorem sec5_large_T_disjoint_slab_high_energy_bound
    {V : Type*} [NormedAddCommGroup V]
    (m B M : ℝ) (hm : 0 < m) (hB_lower : 2 * m < B) (hB_upper : B < M)
    (D_T High_T Cross1_T Cross2_T : ℝ → ℝ → Vec2 → ℝ → Vec2 → V)
    (C_hi C_cr C_ov : ℝ) (hChi : 0 < C_hi) (hCcr : 0 < C_cr) (hCov : 0 < C_ov)
    (hdecomp : ∀ T s s' : ℝ, ∀ y y' : Vec2, (|s| + |s'|) / 2 + 4 ≤ T →
      D_T T s y s' y' = High_T T s y s' y' - Cross1_T T s y s' y' - Cross2_T T s y s' y')
    (hHigh : ∀ T s s' : ℝ, ∀ y y' : Vec2, (|s| + |s'|) / 2 + 4 ≤ T →
      ‖High_T T s y s' y'‖ ≤ C_hi * Real.exp (-B * (T - (|s| + |s'|) / 2 - 4)))
    (hCross1 : ∀ T s s' : ℝ, ∀ y y' : Vec2, (|s| + |s'|) / 2 + 4 ≤ T →
      ‖Cross1_T T s y s' y'‖ ≤ C_cr * Real.exp (-2 * M * (T - (|s| + |s'|) / 2 - 4)))
    (hCross2 : ∀ T s s' : ℝ, ∀ y y' : Vec2, (|s| + |s'|) / 2 + 4 ≤ T →
      ‖Cross2_T T s y s' y'‖ ≤ C_cr * Real.exp (-2 * M * (T - (|s| + |s'|) / 2 - 4)))
    (hOverlap : ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T → T < (|s| + |s'|) / 2 + 4 →
      ‖D_T T s y s' y'‖ ≤ C_ov) :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
      ‖D_T T s y s' y'‖ ≤ C_B * Real.exp (-B * (T - (|s| + |s'|) / 2)) := by
  have hB_pos : 0 < B := by linarith
  refine ⟨max ((C_hi + 2 * C_cr) * Real.exp (4 * B)) (C_ov * Real.exp (4 * B)),
    lt_of_lt_of_le (by positivity) (le_max_right _ _), fun T s s' y y' hT => ?_⟩
  have hsplit : Real.exp (-B * (T - (|s| + |s'|) / 2 - 4)) =
      Real.exp (4 * B) * Real.exp (-B * (T - (|s| + |s'|) / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rcases le_or_gt ((|s| + |s'|) / 2 + 4) T with hfar | hnear
  · have hcross : Real.exp (-2 * M * (T - (|s| + |s'|) / 2 - 4)) ≤
        Real.exp (-B * (T - (|s| + |s'|) / 2 - 4)) :=
      Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ T - (|s| + |s'|) / 2 - 4 by linarith])
    have h1 := (hCross1 T s s' y y' hfar).trans (mul_le_mul_of_nonneg_left hcross hCcr.le)
    have h2 := (hCross2 T s s' y y' hfar).trans (mul_le_mul_of_nonneg_left hcross hCcr.le)
    calc ‖D_T T s y s' y'‖
        ≤ ‖High_T T s y s' y'‖ + ‖Cross1_T T s y s' y'‖ + ‖Cross2_T T s y s' y'‖ := by
          rw [hdecomp T s s' y y' hfar]
          exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ (C_hi + 2 * C_cr) * Real.exp (-B * (T - (|s| + |s'|) / 2 - 4)) := by
          linarith [hHigh T s s' y y' hfar]
      _ = (C_hi + 2 * C_cr) * Real.exp (4 * B) * Real.exp (-B * (T - (|s| + |s'|) / 2)) := by
          rw [hsplit]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hone : 1 ≤ Real.exp (4 * B) * Real.exp (-B * (T - (|s| + |s'|) / 2)) := by
      rw [← hsplit]
      exact Real.one_le_exp (by nlinarith)
    calc ‖D_T T s y s' y'‖ ≤ C_ov * 1 := by rw [mul_one]; exact hOverlap T s s' y y' hT hnear
      _ ≤ C_ov * (Real.exp (4 * B) * Real.exp (-B * (T - (|s| + |s'|) / 2))) :=
          mul_le_mul_of_nonneg_left hone hCov.le
      _ = C_ov * Real.exp (4 * B) * Real.exp (-B * (T - (|s| + |s'|) / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- In the reflected configuration the two equal-position pairs `(x 0, x 2)` and `(x 1, x 3)` are
separated in time only, so their distances sum to exactly `4 a`. -/
private lemma reflectedPairCoords_dist_sum (a s : ℝ) (y : Vec2) (ha : |s| / 2 ≤ a) :
    dist3 (reflectedPairCoords a s y 0) (reflectedPairCoords a s y 2) +
      dist3 (reflectedPairCoords a s y 1) (reflectedPairCoords a s y 3) = 4 * a := by
  have hs := abs_le.mp (show |s| ≤ 2 * a by linarith)
  have h02 : dist3 (reflectedPairCoords a s y 0) (reflectedPairCoords a s y 2) = 2 * a + s := by
    rw [← Real.sqrt_sq (show 0 ≤ 2 * a + s by linarith [hs.1])]
    simp only [dist3, norm3, normSq3, dot3, sub3, reflectedPairCoords, pairCoords]
    congr 1; ring
  have h13 : dist3 (reflectedPairCoords a s y 1) (reflectedPairCoords a s y 3) = 2 * a - s := by
    rw [← Real.sqrt_sq (show 0 ≤ 2 * a - s by linarith [hs.2])]
    simp only [dist3, norm3, normSq3, dot3, sub3, reflectedPairCoords, pairCoords]
    congr 1; ring
  rw [h02, h13]; ring

/-- Reflection-vector bounds from a reflected-norm inequality with arbitrary nonnegative
coefficients `C_cov` and `C_conn`: rescale `WNorm` by `(1 + C_conn)^(-1/2)` and represent the
disconnected term by the covariance majorant `C_cov^(1/2) exp(-M dist3)`. -/
private lemma WNorm_bounds_of_reflection (S : SourceDecaySystem) (SL : SourceSlabLimit S)
    (B : ℝ) (WNorm : ℝ → Vec2 → ℝ)
    (C_cov C_conn : ℝ) (hC_cov : 0 ≤ C_cov) (hC_conn : 0 ≤ C_conn)
    (hW_refl : ∀ (s : ℝ) (y : Vec2) (a : ℝ), |s| / 2 + 2 ≤ a →
      WNorm s y ^ 2 ≤ Real.exp (2 * B * a) *
        (C_cov * Real.exp (-4 * S.M * a) + C_conn * S.UjDerivAbs 0 (reflectedPairCoords a s y))) :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ s : ℝ, ∀ y : Vec2, ∀ a : ℝ, |s| / 2 + 2 ≤ a →
      WNorm s y ^ 2 ≤ C₁ * (1 + a + norm2 y) ^ 2 *
        Real.exp (2 * B * a - 2 * S.M * |s| - 2 * S.m * (2 * a - |s|))) ∧
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ s : ℝ, ∀ y : Vec2, ∀ a : ℝ, |s| / 2 + 2 ≤ a →
      2 * S.m * norm2 y ≤ 4 * S.M * a →
      WNorm s y ^ 2 ≤ C₂ * (1 + a + norm2 y) ^ 2 * Real.exp (2 * B * a - 2 * S.m * norm2 y)) := by
  have hK : 0 < 1 + C_conn := by linarith
  have hsq : ∀ s y, (WNorm s y / Real.sqrt (1 + C_conn)) ^ 2 = WNorm s y ^ 2 / (1 + C_conn) :=
    fun s y => by rw [div_pow, Real.sq_sqrt hK.le]
  let cov : Vec3 → Vec3 → ℝ := fun u v => Real.sqrt C_cov * Real.exp (-S.M * dist3 u v)
  have hcov_nn : ∀ u v, 0 ≤ cov u v := fun u v =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  obtain ⟨⟨C₁, hC₁, h₁⟩, ⟨C₂, hC₂, h₂⟩⟩ := Proofs.sec5_derive_WNorm_bounds S SL B
    (fun s y => WNorm s y / Real.sqrt (1 + C_conn)) cov (Real.sqrt C_cov) (Real.sqrt_nonneg _)
    (fun u v => (abs_of_nonneg (hcov_nn u v)).le) (by
      intro s y a ha x
      have hdisc : |cov (x 0) (x 2) * cov (x 1) (x 3)| = C_cov * Real.exp (-4 * S.M * a) := by
        rw [abs_of_nonneg (mul_nonneg (hcov_nn _ _) (hcov_nn _ _))]
        calc cov (x 0) (x 2) * cov (x 1) (x 3)
            = (Real.sqrt C_cov * Real.sqrt C_cov) *
                (Real.exp (-S.M * dist3 (x 0) (x 2)) * Real.exp (-S.M * dist3 (x 1) (x 3))) := by
              dsimp only [cov]; ring
          _ = C_cov * Real.exp (-S.M * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3))) := by
              rw [Real.mul_self_sqrt hC_cov, ← Real.exp_add, mul_add]
          _ = C_cov * Real.exp (-4 * S.M * a) := by
              rw [reflectedPairCoords_dist_sum a s y (by linarith)]
              congr 2; ring
      have hU : 0 ≤ S.UjDerivAbs 0 x := abs_nonneg _
      have hE : 0 ≤ C_cov * Real.exp (-4 * S.M * a) := mul_nonneg hC_cov (Real.exp_pos _).le
      have hinner : C_cov * Real.exp (-4 * S.M * a) + C_conn * S.UjDerivAbs 0 x ≤
          (S.UjDerivAbs 0 x + |cov (x 0) (x 3) * cov (x 1) (x 2)| +
            |cov (x 0) (x 2) * cov (x 1) (x 3)|) * (1 + C_conn) := by
        rw [hdisc]
        nlinarith [mul_nonneg hC_conn hE, mul_nonneg hK.le
          (abs_nonneg (cov (x 0) (x 3) * cov (x 1) (x 2)))]
      rw [hsq, div_le_iff₀ hK, mul_assoc]
      exact (hW_refl s y a ha).trans (mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le))
  refine ⟨⟨C₁ * (1 + C_conn), by positivity, fun s y a ha => ?_⟩,
    ⟨C₂ * (1 + C_conn), by positivity, fun s y a ha hya => ?_⟩⟩
  · have h := h₁ s y a ha
    rw [hsq, div_le_iff₀ hK] at h
    linarith only [h]
  · have h := h₂ s y a ha hya
    rw [hsq, div_le_iff₀ hK] at h
    linarith only [h]

/-- Uniform bound on `WNorm` from its two quantitative decay estimates via
`Proofs.sec5_W_decay_scalar`. -/
private lemma WNorm_uniform_bound (m B M : ℝ) (hm : 0 < m) (hB_lower : 2 * m < B)
    (hB_upper : B < M) (WNorm : ℝ → Vec2 → ℝ) (hWNorm_nonneg : ∀ s y, 0 ≤ WNorm s y)
    (htime : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ s : ℝ, ∀ y : Vec2, ∀ a : ℝ, |s| / 2 + 2 ≤ a →
      WNorm s y ^ 2 ≤ C₁ * (1 + a + norm2 y) ^ 2 *
        Real.exp (2 * B * a - 2 * M * |s| - 2 * m * (2 * a - |s|)))
    (hspace : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ s : ℝ, ∀ y : Vec2, ∀ a : ℝ, |s| / 2 + 2 ≤ a →
      2 * m * norm2 y ≤ 4 * M * a →
      WNorm s y ^ 2 ≤ C₂ * (1 + a + norm2 y) ^ 2 * Real.exp (2 * B * a - 2 * m * norm2 y)) :
    ∃ C_W : ℝ, 0 < C_W ∧ ∀ s : ℝ, ∀ y : Vec2, WNorm s y ≤ C_W := by
  obtain ⟨C_W, c_W, hCW, hcW, hW⟩ :=
    Proofs.sec5_W_decay_scalar m B M hm hB_lower hB_upper WNorm hWNorm_nonneg htime hspace
  refine ⟨C_W, hCW, fun s y => (hW s y).trans (mul_le_of_le_one_right hCW.le ?_)⟩
  have hsum : 0 ≤ |s| + norm2 y := add_nonneg (abs_nonneg s) (Real.sqrt_nonneg _)
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- Combined Section 5 assembly: from `SourceDecaySystem` and `SourceSlabLimit`, reflection vector bounds
(`Sec5PairSmallAndCT`), low-energy spectral measure domination on `[2m, B]`, and disjoint-slab high-energy + crossing
bounds, produce all six quantitative decay bounds simultaneously: time and space bounds for `WNorm`, the diameter,
high-energy and negative-time bounds for `D_T`, and the norm bound for the spectral densities. -/
theorem sec5_assemble_reflected_bounds
    (S : SourceDecaySystem) (SL : SourceSlabLimit S) (B : ℝ) (hB_lower : 2 * S.m < B) (hB_upper : B < S.M)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ_E : Measure ℝ) [IsFiniteMeasure μ_E]
    (WNorm : ℝ → Vec2 → ℝ) (hWNorm_nonneg : ∀ s y, 0 ≤ WNorm s y)
    (C_cov C_conn : ℝ) (hC_cov : 0 ≤ C_cov) (hC_conn : 0 ≤ C_conn)
    (hW_refl : ∀ (s : ℝ) (y : Vec2) (a : ℝ), |s| / 2 + 2 ≤ a →
      WNorm s y ^ 2 ≤ Real.exp (2 * B * a) *
        (C_cov * Real.exp (-4 * S.M * a) + C_conn * S.UjDerivAbs 0 (reflectedPairCoords a s y)))
    (C_T D_T High_T Cross1_T Cross2_T : ℝ → ℝ → Vec2 → ℝ → Vec2 → V)
    (mu : ℝ → ℝ → Vec2 → ℝ → Vec2 → V)
    (hmu_meas : ∀ s s' y y', AEStronglyMeasurable (fun E : ℝ => mu E s y s' y') (μ_E.restrict (Set.Icc (2 * S.m) B)))
    (C_ν : ℝ) (hC_ν : 0 < C_ν)
    (hmu_bound : ∀ E ∈ Set.Icc (2 * S.m) B, ∀ s s' : ℝ, ∀ y y' : Vec2,
      ‖mu E s y s' y'‖ ≤ C_ν * WNorm s y * WNorm s' y')
    (hDT_pos : ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
      D_T T s y s' y' = C_T T s y s' y' - ∫ E in Set.Icc (2 * S.m) B, Real.exp (-T * E) • mu E s y s' y' ∂μ_E)
    (hDT_neg : ∀ T s s' : ℝ, ∀ y y' : Vec2, T < 0 → D_T T s y s' y' = C_T T s y s' y')
    (K_area : ℝ) (hK : 0 ≤ K_area)
    (hCT_le_X : ∀ T s s' : ℝ, ∀ y y' : Vec2,
      ‖C_T T s y s' y'‖ ≤ K_area * ∫ X : Vec2, S.UjDerivAbs 0 (pairCoords T s s' X y y'))
    (hUj_meas : ∀ T s s' : ℝ, ∀ y y' : Vec2,
      AEStronglyMeasurable (fun X : Vec2 => S.UjDerivAbs 0 (pairCoords T s s' X y y')) volume)
    (C_hi C_cr : ℝ) (hChi : 0 < C_hi) (hCcr : 0 < C_cr)
    (hdecomp : ∀ T s s' : ℝ, ∀ y y' : Vec2, (|s| + |s'|) / 2 + 4 ≤ T →
      D_T T s y s' y' = High_T T s y s' y' - Cross1_T T s y s' y' - Cross2_T T s y s' y')
    (hHigh : ∀ T s s' : ℝ, ∀ y y' : Vec2, (|s| + |s'|) / 2 + 4 ≤ T →
      ‖High_T T s y s' y'‖ ≤ C_hi * Real.exp (-B * (T - (|s| + |s'|) / 2 - 4)))
    (hCross1 : ∀ T s s' : ℝ, ∀ y y' : Vec2, (|s| + |s'|) / 2 + 4 ≤ T →
      ‖Cross1_T T s y s' y'‖ ≤ C_cr * Real.exp (-2 * S.M * (T - (|s| + |s'|) / 2 - 4)))
    (hCross2 : ∀ T s s' : ℝ, ∀ y y' : Vec2, (|s| + |s'|) / 2 + 4 ≤ T →
      ‖Cross2_T T s y s' y'‖ ≤ C_cr * Real.exp (-2 * S.M * (T - (|s| + |s'|) / 2 - 4))) :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ s : ℝ, ∀ y : Vec2, ∀ a : ℝ, |s| / 2 + 2 ≤ a →
      WNorm s y ^ 2 ≤ C₁ * (1 + a + norm2 y) ^ 2 * Real.exp (2 * B * a - 2 * S.M * |s| - 2 * S.m * (2 * a - |s|))) ∧
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ s : ℝ, ∀ y : Vec2, ∀ a : ℝ, |s| / 2 + 2 ≤ a → 2 * S.m * norm2 y ≤ 4 * S.M * a →
      WNorm s y ^ 2 ≤ C₂ * (1 + a + norm2 y) ^ 2 * Real.exp (2 * B * a - 2 * S.m * norm2 y)) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < S.m → ∃ C_ρ : ℝ, 0 < C_ρ ∧ ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
      ‖D_T T s y s' y'‖ ≤ C_ρ * Real.exp (-(2 * S.m - ρ) * max (T + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) +
        C_ρ * WNorm s y * WNorm s' y' * Real.exp (-2 * S.m * T)) ∧
    (∃ C_B : ℝ, 0 < C_B ∧ ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T →
      ‖D_T T s y s' y'‖ ≤ C_B * Real.exp (-B * (T - (|s| + |s'|) / 2))) ∧
    (∃ C_neg ρ_neg : ℝ, 0 < C_neg ∧ 0 < ρ_neg ∧ ρ_neg < S.m ∧ ∀ T s s' : ℝ, ∀ y y' : Vec2, T < 0 →
      ‖D_T T s y s' y'‖ ≤ C_neg * Real.exp (S.m * T - ρ_neg * (|s| + |s'| + norm2 y + norm2 y'))) ∧
    (∃ C_μ : ℝ, 0 < C_μ ∧ ∀ E ∈ Set.Icc (2 * S.m) B, ∀ s s' : ℝ, ∀ y y' : Vec2,
      ‖mu E s y s' y'‖ ≤ C_μ * WNorm s y * WNorm s' y') := by
  have hm := S.hm_pos
  obtain ⟨htime, hspace⟩ :=
    WNorm_bounds_of_reflection S SL B WNorm C_cov C_conn hC_cov hC_conn hW_refl
  obtain ⟨C_W, hCW, hW_le⟩ :=
    WNorm_uniform_bound S.m B S.M hm hB_lower hB_upper WNorm hWNorm_nonneg htime hspace
  have hlow := (sec5_spectral_measure_tv_and_laplace_bound S.m B C_ν hm hB_lower hC_ν μ_E
    WNorm hWNorm_nonneg mu hmu_meas hmu_bound).2
  obtain ⟨hdiam, hneg⟩ := Proofs.sec5_derive_DT_diam_and_neg_bounds S SL K_area hK D_T
    (fun T s y s' y' => ‖D_T T s y s' y'‖) WNorm hWNorm_nonneg hUj_meas
    ⟨C_ν * (μ_E (Set.Icc (2 * S.m) B)).toReal, mul_nonneg hC_ν.le ENNReal.toReal_nonneg,
      fun T s s' y y' hT => by
        rw [hDT_pos T s s' y y' hT]
        exact (norm_sub_le _ _).trans
          (add_le_add (hCT_le_X T s s' y y') (hlow T s s' y y' hT))⟩
    (fun T s s' y y' hT => by rw [hDT_neg T s s' y y' hT]; exact hCT_le_X T s s' y y')
  obtain ⟨C_ρ, hCρ, hhalf⟩ := hdiam (S.m / 2) (by linarith) (by linarith)
  have hoverlap : ∀ T s s' : ℝ, ∀ y y' : Vec2, 0 ≤ T → T < (|s| + |s'|) / 2 + 4 →
      ‖D_T T s y s' y'‖ ≤ C_ρ + C_ρ * C_W * C_W := by
    intro T s s' y y' hT _
    have hmax : 0 ≤ max (T + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2) :=
      le_max_of_le_left (by positivity)
    have h1 : Real.exp (-(2 * S.m - S.m / 2) *
        max (T + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : Real.exp (-2 * S.m * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hWW : C_ρ * WNorm s y * WNorm s' y' ≤ C_ρ * C_W * C_W :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hW_le s y) hCρ.le) (hW_le s' y')
        (hWNorm_nonneg s' y') (by positivity)
    have hWW_nn : 0 ≤ C_ρ * WNorm s y * WNorm s' y' :=
      mul_nonneg (mul_nonneg hCρ.le (hWNorm_nonneg s y)) (hWNorm_nonneg s' y')
    exact (hhalf T s s' y y' hT).trans (add_le_add (mul_le_of_le_one_right hCρ.le h1)
      ((mul_le_of_le_one_right hWW_nn h2).trans hWW))
  exact ⟨htime, hspace, hdiam,
    sec5_large_T_disjoint_slab_high_energy_bound S.m B S.M hm hB_lower hB_upper D_T High_T
      Cross1_T Cross2_T C_hi C_cr (C_ρ + C_ρ * C_W * C_W) hChi hCcr (by positivity) hdecomp
      hHigh hCross1 hCross2 hoverlap,
    hneg, ⟨C_ν, hC_ν, hmu_bound⟩⟩

end
end IsingNontrivialScattering
