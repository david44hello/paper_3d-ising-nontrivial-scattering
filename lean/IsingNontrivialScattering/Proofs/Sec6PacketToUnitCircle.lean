-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.3: Local Diffeomorphism Chart `thetaToUnit` & `UnitCircle` Arc Support Lift -/

/-- The angular parametrization `thetaToUnit` is continuous. -/
private lemma continuous_thetaToUnit_aux : Continuous thetaToUnit :=
  Continuous.subtype_mk (Real.continuous_cos.prodMk Real.continuous_sin) _

/-- Two angles less than a full turn apart with the same image on the unit circle are equal. -/
private lemma thetaToUnit_eq_of_abs_sub_lt {θ₁ θ₂ : ℝ}
    (heq : thetaToUnit θ₁ = thetaToUnit θ₂) (hlt : |θ₁ - θ₂| < 2 * Real.pi) : θ₁ = θ₂ := by
  have hpair : (Real.cos θ₁, Real.sin θ₁) = (Real.cos θ₂, Real.sin θ₂) :=
    congrArg Subtype.val heq
  have hcos : Real.cos θ₁ = Real.cos θ₂ := congrArg Prod.fst hpair
  have hsin : Real.sin θ₁ = Real.sin θ₂ := congrArg Prod.snd hpair
  have hone : Real.cos (θ₁ - θ₂) = 1 := by
    rw [Real.cos_sub, hcos, hsin, ← sq, ← sq]
    exact Real.cos_sq_add_sin_sq θ₂
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hlt
  exact sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).mp hone)

/-- Local injectivity & arc-chart lift for `thetaToUnit : ℝ → UnitCircle`:
for any `θ₀ : ℝ` and any open arc `U : Set UnitCircle` with `thetaToUnit θ₀ ∈ U`, there exists
`δ ∈ (0, π / 2)` such that:
1. `Set.Ioo (θ₀ - δ) (θ₀ + δ) ⊆ thetaToUnit ⁻¹' U`;
2. `thetaToUnit` is injective on `Set.Icc (θ₀ - δ) (θ₀ + δ)` (in fact, `thetaToUnit θ₁ = thetaToUnit θ₂ → θ₁ = θ₂`);
3. Any function `ψ : ℝ → ℝ` supported inside `Set.Ioo (θ₀ - δ) (θ₀ + δ)` pushes forward to a
   well-defined function `ψ_circ : UnitCircle → ℝ` with `ψ_circ (thetaToUnit θ) = ψ θ` for all
   `θ ∈ Set.Icc (θ₀ - δ) (θ₀ + δ)` and `{ n : UnitCircle | ψ_circ n ≠ 0 } ⊆ U`! -/
theorem sec6_unitCircle_local_arc_chart
    (U : Set UnitCircle) (hU : IsOpen U) (θ₀ : ℝ) (hθ₀ : thetaToUnit θ₀ ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi / 2 ∧
      Set.Ioo (θ₀ - δ) (θ₀ + δ) ⊆ thetaToUnit ⁻¹' U ∧
      Set.InjOn thetaToUnit (Set.Icc (θ₀ - δ) (θ₀ + δ)) ∧
      ∀ ψ : ℝ → ℝ, tsupport ψ ⊆ Set.Ioo (θ₀ - δ) (θ₀ + δ) →
        ∃ ψ_circ : UnitCircle → ℝ,
          (∀ θ ∈ Set.Icc (θ₀ - δ) (θ₀ + δ), ψ_circ (thetaToUnit θ) = ψ θ) ∧
          (∀ n : UnitCircle, n ∉ U → ψ_circ n = 0) := by
  classical
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (hU.preimage continuous_thetaToUnit_aux) θ₀ hθ₀
  have hpi : 0 < Real.pi := Real.pi_pos
  have hδr : min r (Real.pi / 4) ≤ r := min_le_left _ _
  have hδpi : min r (Real.pi / 4) ≤ Real.pi / 4 := min_le_right _ _
  have hδpos : 0 < min r (Real.pi / 4) := lt_min hr (by linarith)
  generalize min r (Real.pi / 4) = δ at hδr hδpi hδpos
  have hsub : Set.Ioo (θ₀ - δ) (θ₀ + δ) ⊆ thetaToUnit ⁻¹' U := by
    intro θ hθ
    refine hball ?_
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hinj : Set.InjOn thetaToUnit (Set.Icc (θ₀ - δ) (θ₀ + δ)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    refine thetaToUnit_eq_of_abs_sub_lt heq (abs_lt.mpr ⟨?_, ?_⟩)
    · linarith [hθ₁.1, hθ₂.2]
    · linarith [hθ₁.2, hθ₂.1]
  refine ⟨δ, hδpos, by linarith, hsub, hinj, fun ψ hψ => ?_⟩
  refine ⟨fun n => if h : ∃ θ ∈ Set.Icc (θ₀ - δ) (θ₀ + δ), thetaToUnit θ = n
    then ψ h.choose else 0, fun θ hθ => ?_, fun n hn => ?_⟩
  · have hex : ∃ θ' ∈ Set.Icc (θ₀ - δ) (θ₀ + δ), thetaToUnit θ' = thetaToUnit θ :=
      ⟨θ, hθ, rfl⟩
    have hchoose : hex.choose = θ := hinj hex.choose_spec.1 hθ hex.choose_spec.2
    simp only [dite_eq_left hex, hchoose]
  · by_cases hex : ∃ θ ∈ Set.Icc (θ₀ - δ) (θ₀ + δ), thetaToUnit θ = n
    · simp only [dite_eq_left hex]
      refine image_eq_zero_of_notMem_tsupport fun hmem => hn ?_
      have hU' : thetaToUnit hex.choose ∈ U := hsub (hψ hmem)
      rwa [hex.choose_spec.2] at hU'
    · simp only [dite_eq_right hex]

/-- Exact bridge from `L (fun E P => φ E * χ P) θ₁ θ₂ = 0` to distributional packet separation's
`Tendsto (fun ε => ∫ x, (φ x : ℂ) * ATested χ (x + iε) θ₁ θ₂) (nhdsWithin 0 (Ioi 0)) (nhds 0)`
conclusion once `L` is the `ε ↓ 0` boundary limit of `∫ x, φ x * ATested χ (x + iε) θ₁ θ₂`! -/
theorem sec6_boundary_limit_zero_of_functional_zero
    (ATested : (Vec2 → ℝ) → ℂ → ℂ → ℂ → ℂ)
    (L : (ℝ → Vec2 → ℝ) → ℝ → ℝ → ℂ)
    (I₀ : Set ℝ) (rP₀ : ℝ) (U V : Set UnitCircle)
    (hlim : ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I₀ →
      ∀ θ₁ θ₂ : ℝ, thetaToUnit θ₁ ∈ U → thetaToUnit θ₂ ∈ V →
        Tendsto (fun ε : ℝ => ∫ x : ℝ, (φ x : ℂ) * ATested χ ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (L (fun E P => φ E * χ P) θ₁ θ₂)))
    (hzero : ∀ θ₁ θ₂ : ℝ, thetaToUnit θ₁ ∈ U → thetaToUnit θ₂ ∈ V →
      ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I₀ →
        L (fun E P => φ E * χ P) θ₁ θ₂ = 0) :
    ∀ n₁ ∈ U, ∀ n₂ ∈ V, ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I₀ →
      ∀ θ₁ θ₂ : ℝ, thetaToUnit θ₁ = n₁ → thetaToUnit θ₂ = n₂ →
        Tendsto (fun ε : ℝ => ∫ x : ℝ, (φ x : ℂ) * ATested χ ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro n₁ hn₁ n₂ hn₂ χ hχ hχc hχs φ hφ hφc hφs θ₁ θ₂ hθ₁ hθ₂
  have hU : thetaToUnit θ₁ ∈ U := hθ₁ ▸ hn₁
  have hV : thetaToUnit θ₂ ∈ V := hθ₂ ▸ hn₂
  have hT := hlim χ hχ hχc hχs φ hφ hφc hφs θ₁ θ₂ hU hV
  rwa [hzero θ₁ θ₂ hU hV χ hχ hχc hχs φ hφ hφc hφs] at hT

end
end IsingNontrivialScattering
