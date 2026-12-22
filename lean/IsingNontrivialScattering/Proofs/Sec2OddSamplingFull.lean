-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Section 2.2: Section 2.2 Continuum Odd-Packet Extraction from `¬ FiniteIsolatedShells` -/

/-- A point of `spec` below `y₀` is isolated in `spec` as soon as `spec` has only finitely many
points below `y₀`. -/
private theorem sec2_isolated_of_finite_below (spec : Set ℝ) (y₀ μ : ℝ) (hμ : μ < y₀)
    (hfin : (spec ∩ Set.Iio y₀).Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ' ∈ spec, |μ' - μ| < δ → μ' = μ := by
  have hopen : IsOpen ((spec ∩ Set.Iio y₀) \ {μ})ᶜ :=
    (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen μ (fun hmem => hmem.2 rfl)
  refine ⟨min ε (y₀ - μ), lt_min hε (sub_pos.mpr hμ), fun μ' hμ' hdist => ?_⟩
  by_contra hne
  have hbelow : μ' < y₀ := by
    have hgap := (le_abs_self (μ' - μ)).trans_lt (hdist.trans_le (min_le_right _ _))
    linarith
  have hnear : μ' ∈ Metric.ball μ ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hdist.trans_le (min_le_left _ _)
  exact hball hnear ⟨⟨hμ', hbelow⟩, hne⟩

/-- If the shells are not finite and isolated up to `b < y₀`, then either infinitely many shells
lie below `y₀`, or one shell at a mass at most `b` has infinite multiplicity. -/
private theorem sec2_infinite_below_or_infinite_mult (spec : Set ℝ) (mult : ℝ → ℕ∞) (b y₀ : ℝ)
    (hby₀ : b < y₀) (hnot_fin : ¬ FiniteIsolatedShells spec mult b) :
    (spec ∩ Set.Iio y₀).Infinite ∨ ∃ μ ∈ spec, μ ≤ b ∧ mult μ = ⊤ := by
  by_contra hcon
  rw [not_or, Set.not_infinite] at hcon
  obtain ⟨hfin, hmult⟩ := hcon
  refine hnot_fin ⟨hfin.subset fun μ hμ => ⟨hμ.1, lt_of_le_of_lt hμ.2 hby₀⟩, fun μ hμ => ⟨?_, ?_⟩⟩
  · exact sec2_isolated_of_finite_below spec y₀ μ (lt_of_le_of_lt hμ.2 hby₀) hfin
  · exact lt_top_iff_ne_top.mpr fun htop => hmult ⟨μ, hμ.1, hμ.2, htop⟩

/-- Section 2.2 continuum packet extraction:
if `¬ FiniteIsolatedShells oddSpec oddMult b` (`m ≤ b < y₀`), then AT LEAST ONE of three
alternatives holds:
1. `oddSpec ∩ Set.Iic b` is infinite (hence contains an injective sequence `μ : ℕ → ℝ` in
   `oddSpec ∩ Set.Iic b`);
2. Some `μ ∈ oddSpec ∩ Set.Iic b` is NOT isolated in `oddSpec` (hence `oddSpec ∩ Set.Ioo (μ - δ) (μ + δ)`
   contains infinitely many distinct points in `oddSpec ∩ Set.Iio y₀` for `δ = y₀ - b > 0`, giving
   an injective sequence `μ_k : ℕ → ℝ` in `oddSpec ∩ Set.Iio y₀`);
3. Some `μ ∈ oddSpec ∩ Set.Iic b` has `oddMult μ = ⊤` (infinite multiplicity at a single mass `μ ≤ b`).
In ALL THREE cases, given a spectral subspace assignment producing `oddMult μ` pairwise-orthogonal
unit vectors at each `μ ∈ oddSpec` (orthogonal across distinct shells) with energy `≤ y₀`, prove
that for EVERY `n : ℕ` there exist `n` pairwise-orthogonal unit vectors `ψ : Fin n → H` in the
odd subspace whose heat expectations satisfy `Real.exp (-t * y₀) ≤ heatForm t (ψ r)` for all `t ≥ 0`! -/
theorem sec2_extract_n_orthonormal_odd_packets
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m b y₀ : ℝ) (hm : 0 < m) (hmb : m ≤ b) (hby₀ : b < y₀)
    (oddSpec : Set ℝ) (oddMult : ℝ → ℕ∞)
    (hnot_fin : ¬ FiniteIsolatedShells oddSpec oddMult b)
    (heatForm : ℝ → H → ℝ)
    (hshell_vecs : ∀ μ ∈ oddSpec, μ < y₀ →
      ∀ k : ℕ, (k : ℕ∞) ≤ oddMult μ →
        ∃ e : Fin k → H,
          (∀ r, ‖e r‖ = 1) ∧
          (∀ r₁ r₂, r₁ ≠ r₂ → @inner ℝ H _ (e r₁) (e r₂) = 0) ∧
          (∀ r, ∀ t ≥ 0, Real.exp (-t * y₀) ≤ heatForm t (e r)))
    (hdistinct_vecs : ∀ (S : Finset ℝ), (∀ μ ∈ S, μ ∈ oddSpec ∧ μ < y₀) →
      ∃ e : S → H,
        (∀ r, ‖e r‖ = 1) ∧
        (∀ r₁ r₂, r₁ ≠ r₂ → @inner ℝ H _ (e r₁) (e r₂) = 0) ∧
        (∀ r, ∀ t ≥ 0, Real.exp (-t * y₀) ≤ heatForm t (e r)))
    (hoddMult_pos : ∀ μ ∈ oddSpec, (1 : ℕ∞) ≤ oddMult μ) :
    ∀ n : ℕ, ∃ ψ : Fin n → H,
      (∀ r, ‖ψ r‖ = 1) ∧
      (∀ r₁ r₂, r₁ ≠ r₂ → @inner ℝ H _ (ψ r₁) (ψ r₂) = 0) ∧
      (∀ r, ∀ t ≥ 0, Real.exp (-t * y₀) ≤ heatForm t (ψ r)) := by
  -- The mass-range and positive-multiplicity hypotheses are not needed for this conclusion.
  have _ := And.intro hm (And.intro hmb hoddMult_pos)
  intro n
  rcases sec2_infinite_below_or_infinite_mult oddSpec oddMult b y₀ hby₀ hnot_fin with
    hinf | ⟨μ, hμ, hμb, htop⟩
  · obtain ⟨S, hS, hcard⟩ := hinf.exists_subset_card_eq n
    obtain ⟨e, hnorm, horth, hheat⟩ := hdistinct_vecs S fun μ hμ => hS hμ
    let idx : Fin n ≃ S := (S.equivFinOfCardEq hcard).symm
    exact ⟨fun r => e (idx r), fun r => hnorm (idx r),
      fun r₁ r₂ hne => horth _ _ (idx.injective.ne hne), fun r => hheat (idx r)⟩
  · exact hshell_vecs μ hμ (lt_of_le_of_lt hμb hby₀) n (htop ▸ le_top)

end
end IsingNontrivialScattering
