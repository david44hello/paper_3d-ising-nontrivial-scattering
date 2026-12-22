-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Defs.IsingBackground
public import IsingNontrivialScattering.Proofs.Sec2EvenGap
public import IsingNontrivialScattering.Proofs.Sec2EvenTransfer

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators
open Filter Topology MeasureTheory
open IsingBackground

/-! ### Section 2.1: The Even Gap Doubling from `IsingBackground` -/

/-- Energy gap from decay on a dense set of even cylinder vectors: the rounded-mesh lattice
comparison gives `semigroupForm t v ≤ ‖v‖² · exp(-2γ t)` for `v ∈ D`, continuity extends it to
every `v`, and the spectral witnesses turn it into `2γ ≤ q.1` on the joint spectral support. -/
private theorem even_energy_gap_of_lattice_comparison
    {H : Type*} [NormedAddCommGroup H] (γ : ℝ) (hγ : 0 < γ)
    (D : Set H) (hD_dense : Dense D) (semigroupForm : ℝ → H → ℝ)
    (hform_cont : ∀ t ≥ 0, Continuous (semigroupForm t))
    (hlat_compare : ∀ v ∈ D, ∀ t : ℝ, 0 ≤ t →
      ∃ (C_fin N_fin : ℕ → ℕ → ℝ) (W_bound : ℕ),
        (∀ w ≥ W_bound, ∃ R₀ : ℕ, ∀ R ≥ R₀,
          C_fin w R ≤ N_fin w R * Real.exp (-2 * γ * ((Nat.floor ((R : ℝ) * t) : ℝ) / (R : ℝ)))) ∧
        (∀ ε > 0, ∃ W₀ : ℕ, ∀ w ≥ W₀, ∃ R₀ : ℕ, ∀ R ≥ R₀, |C_fin w R - semigroupForm t v| < ε) ∧
        (∀ ε > 0, ∃ W₀ : ℕ, ∀ w ≥ W₀, ∃ R₀ : ℕ, ∀ R ≥ R₀, |N_fin w R - ‖v‖ ^ 2| < ε))
    (jointSpec : Set (ℝ × Vec2))
    (hspec_witness : ∀ q ∈ jointSpec, ∃ (v : H) (ν : Measure ℝ),
      IsFiniteMeasure ν ∧ ν (Set.Iio 0) = 0 ∧
      (∀ ε > 0, 0 < ν (Set.Ioo (q.1 - ε) (q.1 + ε))) ∧
      (∀ t ≥ 0, semigroupForm t v = ∫ E : ℝ, Real.exp (-t * E) ∂ν)) :
    ∀ q ∈ jointSpec, 2 * γ ≤ q.1 := by
  have hdense_decay : ∀ v ∈ D, ∀ t : ℝ, 0 ≤ t →
      semigroupForm t v ≤ ‖v‖ ^ 2 * Real.exp (-2 * γ * t) := by
    intro v hv t ht
    obtain ⟨C_fin, N_fin, W_bound, hbound, hC_lim, hN_lim⟩ := hlat_compare v hv t ht
    refine sec2_rounded_mesh_continuum_decay γ t _ _ hγ ht
      (fun w => C_fin (w + W_bound)) (fun w => N_fin (w + W_bound))
      (fun w => hbound (w + W_bound) (Nat.le_add_left _ _)) ?_ ?_ (sq_nonneg _)
    · intro ε hε
      obtain ⟨W₀, hW₀⟩ := hC_lim ε hε
      exact ⟨W₀, fun w hw => hW₀ (w + W_bound) (le_add_right hw)⟩
    · intro ε hε
      obtain ⟨W₀, hW₀⟩ := hN_lim ε hε
      exact ⟨W₀, fun w hw => hW₀ (w + W_bound) (le_add_right hw)⟩
  have hdecay : ∀ v : H, ∀ t : ℝ, 0 ≤ t →
      semigroupForm t v ≤ ‖v‖ ^ 2 * Real.exp (-2 * γ * t) := by
    intro v t ht
    have hclosed : IsClosed {u : H | semigroupForm t u ≤ ‖u‖ ^ 2 * Real.exp (-2 * γ * t)} :=
      isClosed_le (hform_cont t ht) (by fun_prop)
    exact hclosed.closure_subset_iff.mpr (fun u hu => hdense_decay u hu t ht) (hD_dense v)
  intro q hq
  refine Proofs.sec2_even_cylinder_doubling_from_spectral_measures (Prod.fst '' jointSpec) γ ?_
    q.1 ⟨q, hq, rfl⟩
  rintro _ ⟨p, hp, rfl⟩ δ hδ
  obtain ⟨v, ν, hfin, hneg, hcharge, hform⟩ := hspec_witness p hp
  refine ⟨ν, hfin, ‖v‖ ^ 2, fun n => (n : ℝ), hneg, hcharge δ hδ, fun n => Nat.cast_nonneg n,
    tendsto_natCast_atTop_atTop, fun n => ?_⟩
  have hrestrict : ν.restrict (Set.Ici (0 : ℝ)) = ν := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    simp only [Set.mem_Ici, not_le]
    exact hneg
  have hbound := hdecay v n (Nat.cast_nonneg n)
  rw [hform n (Nat.cast_nonneg n)] at hbound
  rw [hrestrict]
  simpa only [neg_mul, mul_comm (n : ℝ)] using hbound

/-- Lorentz covariance upgrades a positive energy gap to an invariant-mass gap: a lightlike point
could be boosted to arbitrarily small energy, so every point is timelike, and boosting a timelike
point to its rest frame turns its invariant mass into an energy. -/
private theorem invariant_mass_gap_of_energy_gap
    (jointSpec : Set (ℝ × Vec2)) (gap : ℝ) (hgap_pos : 0 < gap)
    (hcone : ∀ q ∈ jointSpec, normSq2 q.2 ≤ q.1 ^ 2)
    (henergy : ∀ q ∈ jointSpec, gap ≤ q.1)
    (hboost_timelike : ∀ q ∈ jointSpec, 0 < q.1 → normSq2 q.2 < q.1 ^ 2 →
      (Real.sqrt (q.1 ^ 2 - normSq2 q.2), ((0 : ℝ), (0 : ℝ))) ∈ jointSpec)
    (hboost_lightlike : ∀ q ∈ jointSpec, normSq2 q.2 = q.1 ^ 2 → ∀ η : ℝ, 0 < η →
      (Real.exp (-η) * q.1, smul2 (Real.exp (-η)) q.2) ∈ jointSpec) :
    ∀ q ∈ jointSpec, gap ≤ Real.sqrt (q.1 ^ 2 - normSq2 q.2) := by
  intro q hq
  have hq_pos : 0 < q.1 := hgap_pos.trans_le (henergy q hq)
  refine henergy _ (hboost_timelike q hq hq_pos ((hcone q hq).lt_of_ne fun hlight => ?_))
  have hboosted : gap ≤ Real.exp (-(q.1 / gap)) * q.1 :=
    henergy _ (hboost_lightlike q hq hlight (q.1 / gap) (div_pos hq_pos hgap_pos))
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)] at hboosted
  have hexp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (q.1 / gap)) hgap_pos.le
  rw [mul_add, mul_div_cancel₀ _ hgap_pos.ne', mul_one] at hexp
  linarith

/-- End-to-end Section 2.1 theorem: starting from `Base : ZeroFieldIsingThermalLimit`
(carrying the even joint spectral support `Base.evenJointSpec` in the forward light cone)
plus the lattice-to-continuum reflected even-cylinder comparison (taking `R → ∞` then `w → ∞`
with rounded mesh time `⌊R t⌋ / R`, valid for sufficiently large widths `w ≥ W₀`!) and Lorentz
invariance of `Base.evenJointSpec`, prove that EVERY nonvacuum even invariant mass
`μ = Real.sqrt (q.1 ^ 2 - normSq2 q.2)` (`q ∈ Base.evenJointSpec`) satisfies:
1. `∀ γ : ℝ, 0 < γ → γ < Base.m → 2 * γ ≤ μ` (the even gap doubling),
2. `2 * Base.m ≤ μ`! -/
theorem sec2_group1_end_to_end_even_mass_gap
    (Base : ZeroFieldIsingThermalLimit)
    (D : Set Base.PhysSpace)
    (hD_dense : @Dense Base.PhysSpace Base.instNormed.toUniformSpace.toTopologicalSpace D)
    (semigroupForm : ℝ → Base.PhysSpace → ℝ)
    (hform_cont : ∀ t ≥ 0, @Continuous Base.PhysSpace ℝ Base.instNormed.toUniformSpace.toTopologicalSpace _ (semigroupForm t))
    (hlat_compare : ∀ γ : ℝ, 0 < γ → γ < Base.m → ∀ v ∈ D, ∀ t : ℝ, 0 ≤ t →
      ∃ (C_fin N_fin : ℕ → ℕ → ℝ) (W_bound : ℕ),
        (∀ w ≥ W_bound, ∃ R₀ : ℕ, ∀ R ≥ R₀,
          C_fin w R ≤ N_fin w R * Real.exp (-2 * γ * ((Nat.floor ((R : ℝ) * t) : ℝ) / (R : ℝ)))) ∧
        (∀ ε > 0, ∃ W₀ : ℕ, ∀ w ≥ W₀, ∃ R₀ : ℕ, ∀ R ≥ R₀, |C_fin w R - semigroupForm t v| < ε) ∧
        (∀ ε > 0, ∃ W₀ : ℕ, ∀ w ≥ W₀, ∃ R₀ : ℕ, ∀ R ≥ R₀,
          |N_fin w R - (@Norm.norm Base.PhysSpace Base.instNormed.toNorm v) ^ 2| < ε))
    (hboost_timelike : ∀ q ∈ Base.evenJointSpec, 0 < q.1 → normSq2 q.2 < q.1 ^ 2 →
      (Real.sqrt (q.1 ^ 2 - normSq2 q.2), ((0 : ℝ), (0 : ℝ))) ∈ Base.evenJointSpec)
    (hboost_lightlike : ∀ q ∈ Base.evenJointSpec, normSq2 q.2 = q.1 ^ 2 → ∀ η : ℝ, 0 < η →
      (Real.exp (-η) * q.1, smul2 (Real.exp (-η)) q.2) ∈ Base.evenJointSpec)
    (hspec_witness : ∀ q ∈ Base.evenJointSpec, ∃ (v : Base.PhysSpace) (ν : Measure ℝ),
      IsFiniteMeasure ν ∧ ν (Set.Iio 0) = 0 ∧
      (∀ ε > 0, 0 < ν (Set.Ioo (q.1 - ε) (q.1 + ε))) ∧
      (∀ t ≥ 0, semigroupForm t v = ∫ E : ℝ, Real.exp (-t * E) ∂ν)) :
    let evenMasses : Set ℝ := { μ : ℝ | ∃ q ∈ Base.evenJointSpec, μ = Real.sqrt (q.1 ^ 2 - normSq2 q.2) }
    (∀ γ : ℝ, 0 < γ → γ < Base.m → ∀ μ ∈ evenMasses, 2 * γ ≤ μ) ∧
    (∀ μ ∈ evenMasses, 2 * Base.m ≤ μ) := by
  intro evenMasses
  have hgap : ∀ γ : ℝ, 0 < γ → γ < Base.m → ∀ μ ∈ evenMasses, 2 * γ ≤ μ := by
    rintro γ hγ hγm _ ⟨q, hq, rfl⟩
    exact invariant_mass_gap_of_energy_gap Base.evenJointSpec (2 * γ) (by linarith)
      (fun p hp => (Base.heven_cone p hp).2)
      (@even_energy_gap_of_lattice_comparison Base.PhysSpace Base.instNormed γ hγ D hD_dense
        semigroupForm hform_cont (hlat_compare γ hγ hγm) Base.evenJointSpec hspec_witness)
      hboost_timelike hboost_lightlike q hq
  refine ⟨hgap, fun μ hμ => ?_⟩
  by_contra hlt
  push Not at hlt
  have hmax : max 0 (μ / 2) < Base.m := max_lt Base.hm_pos (by linarith)
  have hle₀ := le_max_left 0 (μ / 2)
  have hle₁ := le_max_right 0 (μ / 2)
  linarith [hgap ((max 0 (μ / 2) + Base.m) / 2) (by linarith) (by linarith) μ hμ]

end
end IsingNontrivialScattering
