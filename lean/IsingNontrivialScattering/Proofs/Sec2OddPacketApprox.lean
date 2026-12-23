-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators
open Matrix

/-! ### Section 2.2: Section 2.2 Gram Frobenius-to-Trace-Norm Bound, Rounded-Time Heat Error & Odd Packet Approximation -/

/-- The trace of the square of a Hermitian matrix is the sum of its squared eigenvalues. -/
private theorem trace_mul_self_eq_sum_eigenvalues_sq
    {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (hHerm : H.IsHermitian) :
    (H * H).trace = ∑ i : Fin N, ((hHerm.eigenvalues i ^ 2 : ℝ) : ℂ) := by
  conv_lhs => rw [hHerm.spectral_theorem]
  rw [← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc,
    Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq]

/-- The trace of the square of a Hermitian matrix is its squared Frobenius norm. -/
private theorem trace_mul_self_eq_sum_norm_sq
    {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (hHerm : H.IsHermitian) :
    (H * H).trace = ∑ i : Fin N, ∑ j : Fin N, ((‖H i j‖ ^ 2 : ℝ) : ℂ) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hHerm.apply j i, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- For a Hermitian matrix, the squared eigenvalues sum to the squared Frobenius norm. -/
private theorem sum_eigenvalues_sq_eq_sum_norm_sq
    {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (hHerm : H.IsHermitian) :
    ∑ i : Fin N, hHerm.eigenvalues i ^ 2 = ∑ i : Fin N, ∑ j : Fin N, ‖H i j‖ ^ 2 := by
  have htrace := (trace_mul_self_eq_sum_eigenvalues_sq H hHerm).symm.trans
    (trace_mul_self_eq_sum_norm_sq H hHerm)
  exact_mod_cast htrace

/-- Frobenius-to-trace-norm Gram error bound (Section 2.2):
for ANY Hermitian `N × N` matrix `H = G - 1`, Cauchy–Schwarz between `1` and `|λ_i(H)|` plus
`∑ |λ_i(H)|^2 = ∑_{i,j} ‖H i j‖^2` yields
  `∑ i : Fin N, |hHerm.eigenvalues i| ≤ Real.sqrt (N : ℝ) * Real.sqrt (∑ i : Fin N, ∑ j : Fin N, ‖H i j‖ ^ 2)`.
In particular, if `∑ i, ∑ j, ‖(G - 1) i j‖ ^ 2 ≤ ε₁ ^ 2 * N`, then
  `∑ i : Fin N, |hHerm.eigenvalues i| ≤ ε₁ * N`! -/
theorem sec2_gram_trace_norm_le_frobenius
    {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (hHerm : H.IsHermitian)
    (ε₁ : ℝ) (hε₁ : 0 ≤ ε₁)
    (hfrob : ∑ i : Fin N, ∑ j : Fin N, ‖H i j‖ ^ 2 ≤ ε₁ ^ 2 * (N : ℝ)) :
    ∑ i : Fin N, |hHerm.eigenvalues i| ≤ ε₁ * (N : ℝ) := by
  have hCS : (∑ i : Fin N, |hHerm.eigenvalues i|) ^ 2 ≤
      (N : ℝ) * ∑ i : Fin N, |hHerm.eigenvalues i| ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun i => |hHerm.eigenvalues i|)
  simp only [sq_abs, sum_eigenvalues_sq_eq_sum_norm_sq H hHerm] at hCS
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (∑ i : Fin N, |hHerm.eigenvalues i|) ^ 2
      ≤ (N : ℝ) * ∑ i : Fin N, ∑ j : Fin N, ‖H i j‖ ^ 2 := hCS
    _ ≤ (N : ℝ) * (ε₁ ^ 2 * (N : ℝ)) := by gcongr
    _ = (ε₁ * (N : ℝ)) ^ 2 := by ring

/-- Rounded-time mesh heat-kernel comparison (`Section 2.2` / Zenodo 25438636 §2.1):
for `t ≥ 0`, `R > 0`, and `E ≥ 0`, letting `t_R := (Nat.floor (R * t) : ℝ) / R`, we have
`t - 1 / R < t_R ≤ t` and
  `0 ≤ Real.exp (-t_R * E) - Real.exp (-t * E)` and
  `Real.exp (-t * E) ≤ Real.exp (-t_R * E) ≤ Real.exp (E / R) * Real.exp (-t * E)`. -/
theorem sec2_rounded_time_heat_comparison
    (t R E : ℝ) (ht : 0 ≤ t) (hR : 0 < R) (hE : 0 ≤ E) :
    let t_R : ℝ := (Nat.floor (R * t) : ℝ) / R
    t - 1 / R < t_R ∧ t_R ≤ t ∧
    Real.exp (-t * E) ≤ Real.exp (-t_R * E) ∧
    Real.exp (-t_R * E) ≤ Real.exp (E / R) * Real.exp (-t * E) := by
  intro t_R
  have hlower : t - 1 / R < t_R := by
    have hfloor := Nat.lt_floor_add_one (R * t)
    rw [lt_div_iff₀ hR, sub_mul, one_div_mul_cancel hR.ne']
    linarith
  have hupper : t_R ≤ t := by
    have hfloor := Nat.floor_le (mul_nonneg hR.le ht)
    rw [div_le_iff₀ hR]
    linarith
  refine ⟨hlower, hupper, Real.exp_le_exp.mpr ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hupper hE]
  · rw [← Real.exp_add, Real.exp_le_exp]
    have hscaled := mul_le_mul_of_nonneg_right hlower.le hE
    have hexpand : (t - 1 / R) * E = t * E - E / R := by ring
    linarith

/-- Odd projection preserves or improves approximation to any odd vector `ψ`:
if `J` is an involutive linear isometry (`J² = id`, `‖J x‖ = ‖x‖`), `J ψ = -ψ`, and
`P_odd x = (1/2) • (x - J x)`, then `P_odd ψ = ψ`, `J (P_odd φ) = -(P_odd φ)`, and
`‖P_odd φ - ψ‖ ≤ ‖φ - ψ‖`! -/
theorem sec2_odd_projection_preserves_approx
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : H →ₗ[ℝ] H) (hJ_invol : ∀ x, J (J x) = x) (hJ_norm : ∀ x, ‖J x‖ = ‖x‖)
    (ψ φ : H) (hψ_odd : J ψ = -ψ) :
    let P_odd : H →ₗ[ℝ] H := ((1 / 2 : ℝ) • (LinearMap.id - J))
    P_odd ψ = ψ ∧ J (P_odd φ) = -(P_odd φ) ∧ ‖P_odd φ - ψ‖ ≤ ‖φ - ψ‖ := by
  intro P_odd
  have hP : ∀ x, P_odd x = (1 / 2 : ℝ) • (x - J x) := fun _ => rfl
  have hfix : P_odd ψ = ψ := by
    rw [hP, hψ_odd]
    module
  have hodd : J (P_odd φ) = -(P_odd φ) := by
    rw [hP, map_smul, map_sub, hJ_invol]
    module
  refine ⟨hfix, hodd, ?_⟩
  calc ‖P_odd φ - ψ‖ = ‖P_odd (φ - ψ)‖ := by rw [map_sub, hfix]
    _ = (1 / 2 : ℝ) * ‖(φ - ψ) - J (φ - ψ)‖ := by
        rw [hP, norm_smul, Real.norm_of_nonneg (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * (‖φ - ψ‖ + ‖J (φ - ψ)‖) := by
        gcongr
        exact norm_sub_le _ _
    _ = ‖φ - ψ‖ := by
        rw [hJ_norm]
        ring

end
end IsingNontrivialScattering
