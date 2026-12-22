-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec6Oscillatory
import IsingNontrivialScattering.Proofs.Sec6FiniteTimeJump

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.3: Polydisk-Series Assembly of `jumpAtTau` Pole Representation -/

/-- Assembly theorem for the pole representation of `jumpAtTau`:
suppose `upper_i, lower_i : ℝ × ℝ → ℂ` are indexed by a countable type `ι` (polydisk multi-indices),
each smooth (`ContDiff ℝ ∞`) and supported inside `[-R, R]²`, with summable `C^k` bounds `M k i`,
and suppose `jumpAtTau τ` is the summable coefficient series
  `∑' i, ((2 * π) ^ 6 * (2 * π * I))⁻¹ * (poleMinus2D (upper_i i) τ - polePlus2D (lower_i i) τ)`
while `upperBoundaryPairing = ∑' i, upper_i i (0, 0)`.
Then setting `upperTest p := ∑' i, upper_i i p` and `lowerTest p := ∑' i, lower_i i p` satisfies
all six conjuncts of the finite-`τ` double-pole jump representation:
  `ContDiff ℝ ∞ upperTest`, `HasCompactSupport upperTest`,
  `ContDiff ℝ ∞ lowerTest`, `HasCompactSupport lowerTest`,
  `upperTest (0, 0) = upperBoundaryPairing`, and
  `∀ τ, jumpAtTau τ = ((2 * π) ^ 6 * (2 * π * I))⁻¹ * (poleMinus2D upperTest τ - polePlus2D lowerTest τ)`. -/
theorem sec6_jumpAtTau_from_polydisk_pole_series
    {ι : Type*} [Countable ι]
    (R : ℝ) (hR : 0 < R)
    (upper_i lower_i : ι → ℝ × ℝ → ℂ)
    (hu_sm : ∀ i, ContDiff ℝ ∞ (upper_i i))
    (hl_sm : ∀ i, ContDiff ℝ ∞ (lower_i i))
    (hu_supp : ∀ i p, R < max |p.1| |p.2| → upper_i i p = 0)
    (hl_supp : ∀ i p, R < max |p.1| |p.2| → lower_i i p = 0)
    (M : ℕ → ι → ℝ) (hM_sum : ∀ k : ℕ, Summable (M k))
    (hu_bd : ∀ k i p, ‖iteratedFDeriv ℝ k (upper_i i) p‖ ≤ M k i)
    (hl_bd : ∀ k i p, ‖iteratedFDeriv ℝ k (lower_i i) p‖ ≤ M k i)
    (upperBoundaryPairing : ℂ) (jumpAtTau : ℝ → ℂ)
    (hbp : upperBoundaryPairing = ∑' i, upper_i i (0, 0))
    (hjump : ∀ τ : ℝ, jumpAtTau τ = ∑' i,
      ((2 * Real.pi : ℂ) ^ 6 * (2 * Real.pi * Complex.I))⁻¹ *
        (poleMinus2D (upper_i i) τ - polePlus2D (lower_i i) τ)) :
    let upperTest : ℝ × ℝ → ℂ := fun p => ∑' i, upper_i i p
    let lowerTest : ℝ × ℝ → ℂ := fun p => ∑' i, lower_i i p
    ContDiff ℝ ∞ upperTest ∧ HasCompactSupport upperTest ∧
    ContDiff ℝ ∞ lowerTest ∧ HasCompactSupport lowerTest ∧
    upperTest (0, 0) = upperBoundaryPairing ∧
    ∀ τ : ℝ, jumpAtTau τ = ((2 * Real.pi : ℂ) ^ 6 * (2 * Real.pi * Complex.I))⁻¹ *
      (poleMinus2D upperTest τ - polePlus2D lowerTest τ) := by
  intro upperTest lowerTest
  obtain ⟨hU_sm, hU_supp, hU_zero, hU_minus, -⟩ :=
    sec6_pole2D_series_commute R hR upper_i hu_sm hu_supp M hM_sum hu_bd
  obtain ⟨hL_sm, hL_supp, -, -, hL_plus⟩ :=
    sec6_pole2D_series_commute R hR lower_i hl_sm hl_supp M hM_sum hl_bd
  refine ⟨hU_sm, hU_supp, hL_sm, hL_supp, hU_zero.trans hbp.symm, fun τ => ?_⟩
  rw [hjump τ, tsum_mul_left, (hU_minus τ).1.tsum_sub (hL_plus τ).1,
    ← (hU_minus τ).2, ← (hL_plus τ).2]

end
end IsingNontrivialScattering
