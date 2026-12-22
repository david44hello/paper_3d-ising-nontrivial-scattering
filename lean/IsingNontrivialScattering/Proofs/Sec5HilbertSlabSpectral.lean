-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators
open MeasureTheory

/-! ### Section 5: Hilbert-Space Spectral Complement Decay, Tensor Crossing Decay & PVM TV Bound -/

/-- Damped spectral integral bound on a measurable energy set bounded below by `a`:
if `a ≤ E` on `S` and `ρ` has `L¹` norm at most `C` on `S`, then
`‖∫_S exp(-τ E) * ρ E ∂μ‖ ≤ C * exp(-a * τ)` for every `τ ≥ 0`. -/
private theorem norm_damped_setIntegral_le
    {S : Set ℝ} (hS : MeasurableSet S) {a C : ℝ} (ha : ∀ E ∈ S, a ≤ E)
    {μ : Measure ℝ} {ρ : ℝ → ℂ} (hρ_int : IntegrableOn ρ S μ)
    (hρ_l1 : ∫ E in S, ‖ρ E‖ ∂μ ≤ C) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖∫ E in S, ((Real.exp (-τ * E) : ℝ) : ℂ) * ρ E ∂μ‖ ≤ C * Real.exp (-a * τ) := by
  have hpoint : ∀ E ∈ S, ‖((Real.exp (-τ * E) : ℝ) : ℂ) * ρ E‖ ≤
      Real.exp (-a * τ) * ‖ρ E‖ := by
    intro E hE
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hmul : a * τ ≤ E * τ := mul_le_mul_of_nonneg_right (ha E hE) hτ
    calc -τ * E = -(E * τ) := by ring
      _ ≤ -(a * τ) := neg_le_neg hmul
      _ = -a * τ := by ring
  calc ‖∫ E in S, ((Real.exp (-τ * E) : ℝ) : ℂ) * ρ E ∂μ‖
      ≤ ∫ E in S, Real.exp (-a * τ) * ‖ρ E‖ ∂μ :=
        norm_integral_le_of_norm_le (hρ_int.norm.const_mul _)
          (ae_restrict_of_forall_mem hS hpoint)
    _ = Real.exp (-a * τ) * ∫ E in S, ‖ρ E‖ ∂μ := integral_const_mul _ _
    _ ≤ Real.exp (-a * τ) * C := mul_le_mul_of_nonneg_left hρ_l1 (Real.exp_pos _).le
    _ = C * Real.exp (-a * τ) := mul_comm _ _

/-- High-energy spectral complement `(1 - Π)` decay for `H > B`:
for a complex integrable spectral density `ρ` on `(B, ∞)` with `L¹` norm at most `N_u * N_v`,
the damped matrix element `∫_{E > B} exp(-τ E) * ρ E ∂μ` has norm at most
`N_u * N_v * exp(-B * τ)` for every `τ ≥ 0`. -/
theorem sec5_spectral_complement_high_energy
    (B N_u N_v : ℝ) (hNu : 0 ≤ N_u) (hNv : 0 ≤ N_v)
    (μ : Measure ℝ) (ρ : ℝ → ℂ)
    (hρ_int : IntegrableOn ρ (Set.Ioi B) μ)
    (hρ_l1 : ∫ E in Set.Ioi B, ‖ρ E‖ ∂μ ≤ N_u * N_v)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    ‖∫ E in Set.Ioi B, ((Real.exp (-τ * E) : ℝ) : ℂ) * ρ E ∂μ‖ ≤
      N_u * N_v * Real.exp (-B * τ) := by
  -- The estimate does not need the signs of the two norms; kept as stated hypotheses.
  have _ := And.intro hNu hNv
  exact norm_damped_setIntegral_le measurableSet_Ioi (fun _ hE => le_of_lt hE) hρ_int hρ_l1 hτ

/-- Tensor-product crossing covariance decay at rate `2M`:
given two single-field spectral matrix elements supported on `E ≥ M` with `L¹` spectral norms
at most `C₁` and `C₂`, their product decays at least as `C₁ * C₂ * exp(-2 * M * τ)` for `τ ≥ 0`. -/
theorem sec5_tensor_crossing_product_decay
    (M C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (μ₁ μ₂ : Measure ℝ) (ρ₁ ρ₂ : ℝ → ℂ)
    (hρ₁_int : IntegrableOn ρ₁ (Set.Ici M) μ₁)
    (hρ₂_int : IntegrableOn ρ₂ (Set.Ici M) μ₂)
    (hρ₁_l1 : ∫ E in Set.Ici M, ‖ρ₁ E‖ ∂μ₁ ≤ C₁)
    (hρ₂_l1 : ∫ E in Set.Ici M, ‖ρ₂ E‖ ∂μ₂ ≤ C₂)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    ‖(∫ E in Set.Ici M, ((Real.exp (-τ * E) : ℝ) : ℂ) * ρ₁ E ∂μ₁) *
     (∫ E in Set.Ici M, ((Real.exp (-τ * E) : ℝ) : ℂ) * ρ₂ E ∂μ₂)‖ ≤
      C₁ * C₂ * Real.exp (-2 * M * τ) := by
  -- The estimate does not need the sign of `C₂`; kept as stated hypotheses.
  have _ := hC₂
  have hf₁ := norm_damped_setIntegral_le measurableSet_Ici (fun _ hE => hE) hρ₁_int hρ₁_l1 hτ
  have hf₂ := norm_damped_setIntegral_le measurableSet_Ici (fun _ hE => hE) hρ₂_int hρ₂_l1 hτ
  have hexp : Real.exp (-M * τ) * Real.exp (-M * τ) = Real.exp (-2 * M * τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [norm_mul]
  calc _ ≤ (C₁ * Real.exp (-M * τ)) * (C₂ * Real.exp (-M * τ)) :=
        mul_le_mul hf₁ hf₂ (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * (Real.exp (-M * τ) * Real.exp (-M * τ)) := by ring
    _ = C₁ * C₂ * Real.exp (-2 * M * τ) := by rw [hexp]

/-- Total-variation bound from orthogonality of a joint projection-valued spectral measure:
if on every finite pairwise-disjoint measurable partition `{A_k}` the complex spectral pairing `μ`
between two vectors of norms `W₁, W₂ ≥ 0` satisfies `‖μ (A_k)‖ ≤ p₁ k * p₂ k` with
`∑ k, (p₁ k) ^ 2 ≤ W₁ ^ 2` and `∑ k, (p₂ k) ^ 2 ≤ W₂ ^ 2`, then
`∑ k, ‖μ (A_k)‖ ≤ W₁ * W₂`. -/
theorem sec5_orthogonal_pvm_tv_bound
    {ι : Type*} [Fintype ι]
    (μ_val : ι → ℂ) (p₁ p₂ : ι → ℝ) (W₁ W₂ : ℝ)
    (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂)
    (hp₁ : ∀ k, 0 ≤ p₁ k) (hp₂ : ∀ k, 0 ≤ p₂ k)
    (hcs : ∀ k, ‖μ_val k‖ ≤ p₁ k * p₂ k)
    (horth₁ : ∑ k : ι, (p₁ k) ^ 2 ≤ W₁ ^ 2)
    (horth₂ : ∑ k : ι, (p₂ k) ^ 2 ≤ W₂ ^ 2) :
    ∑ k : ι, ‖μ_val k‖ ≤ W₁ * W₂ := by
  -- The estimate does not need the signs of `p₁` and `p₂`; kept as stated hypotheses.
  have _ := And.intro hp₁ hp₂
  have hsq : (∑ k : ι, p₁ k * p₂ k) ^ 2 ≤ (W₁ * W₂) ^ 2 :=
    calc (∑ k : ι, p₁ k * p₂ k) ^ 2
        ≤ (∑ k : ι, (p₁ k) ^ 2) * ∑ k : ι, (p₂ k) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ W₁ ^ 2 * W₂ ^ 2 :=
          mul_le_mul horth₁ horth₂ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ = (W₁ * W₂) ^ 2 := by ring
  calc ∑ k : ι, ‖μ_val k‖ ≤ ∑ k : ι, p₁ k * p₂ k := Finset.sum_le_sum fun k _ => hcs k
    _ ≤ W₁ * W₂ := (abs_le_of_sq_le_sq' hsq (mul_nonneg hW₁ hW₂)).2

end
end IsingNontrivialScattering
