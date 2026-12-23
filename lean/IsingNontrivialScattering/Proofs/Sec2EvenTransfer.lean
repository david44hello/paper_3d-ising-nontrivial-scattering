-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec2EvenGap

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Section 2.1: Even Spectral Transfer (Row Conditioning, Continuum Limit, Lorentz Mass Bound) -/

/-- Conditioning a positive-time even observable on the reflection row of a finite-volume
self-adjoint row transfer operator with nonvacuum even gap `2γ`: after subtracting the vacuum
expectation, the `k`-step reflected correlation is bounded by `‖F‖_OS² · exp(-2γ · k / R)`. -/
theorem sec2_periodic_row_reflection_decay
    {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (c : ι → ℝ) (i₀ : ι) (γ R : ℝ)
    (hR : 0 < R) (hE0 : E i₀ = 0)
    (hE_gap : ∀ i, i ≠ i₀ → 2 * γ ≤ E i)
    (k : ℕ) :
    0 ≤ (∑ i : ι, (c i) ^ 2 * Real.exp (-((k : ℝ) / R) * E i)) - (c i₀) ^ 2 ∧
    (∑ i : ι, (c i) ^ 2 * Real.exp (-((k : ℝ) / R) * E i)) - (c i₀) ^ 2 ≤
      (∑ i : ι, (c i) ^ 2) * Real.exp (-2 * γ * ((k : ℝ) / R)) := by
  classical
  have hkR : 0 ≤ (k : ℝ) / R := div_nonneg (Nat.cast_nonneg k) hR.le
  have hsplit : (∑ i : ι, (c i) ^ 2 * Real.exp (-((k : ℝ) / R) * E i)) - (c i₀) ^ 2 =
      ∑ i ∈ Finset.univ.erase i₀, (c i) ^ 2 * Real.exp (-((k : ℝ) / R) * E i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hE0, mul_zero, Real.exp_zero, mul_one,
      add_sub_cancel_left]
  rw [hsplit]
  refine ⟨Finset.sum_nonneg fun i _ => by positivity, ?_⟩
  calc ∑ i ∈ Finset.univ.erase i₀, (c i) ^ 2 * Real.exp (-((k : ℝ) / R) * E i)
      ≤ ∑ i ∈ Finset.univ.erase i₀, (c i) ^ 2 * Real.exp (-2 * γ * ((k : ℝ) / R)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
        have hgap := mul_le_mul_of_nonneg_left (hE_gap i (Finset.ne_of_mem_erase hi)) hkR
        linarith
    _ ≤ ∑ i : ι, (c i) ^ 2 * Real.exp (-2 * γ * ((k : ℝ) / R)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun i _ _ => by positivity
    _ = (∑ i : ι, (c i) ^ 2) * Real.exp (-2 * γ * ((k : ℝ) / R)) := (Finset.sum_mul _ _ _).symm

/-- Rounded-mesh continuum limit (`R → ∞` then `w → ∞`) of the reflected even correlation bound:
for fixed `t ≥ 0` and mesh-rounded steps `k(R) = ⌊R * t⌋₊`, the finite-volume bound transfers
to the continuum reflected correlation with exponent `-2γ t`. -/
theorem sec2_rounded_mesh_continuum_decay
    (γ t C_inf N_inf : ℝ) (hγ : 0 < γ) (ht : 0 ≤ t)
    (C_fin N_fin : ℕ → ℕ → ℝ)
    (hbound : ∀ w, ∃ R₀ : ℕ, ∀ R ≥ R₀,
      C_fin w R ≤ N_fin w R * Real.exp (-2 * γ * ((Nat.floor ((R : ℝ) * t) : ℝ) / (R : ℝ))))
    (hC_lim : ∀ ε > 0, ∃ W₀ : ℕ, ∀ w ≥ W₀, ∃ R₀ : ℕ, ∀ R ≥ R₀, |C_fin w R - C_inf| < ε)
    (hN_lim : ∀ ε > 0, ∃ W₀ : ℕ, ∀ w ≥ W₀, ∃ R₀ : ℕ, ∀ R ≥ R₀, |N_fin w R - N_inf| < ε)
    (hN_nonneg : 0 ≤ N_inf) :
    C_inf ≤ N_inf * Real.exp (-2 * γ * t) := by
  have _ := hγ
  have _ := hN_nonneg
  have hmesh : Tendsto (fun R : ℕ => (Nat.floor ((R : ℝ) * t) : ℝ) / (R : ℝ)) atTop (𝓝 t) := by
    have hfloor := (tendsto_nat_floor_mul_div_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine hfloor.congr fun R => ?_
    simp only [Function.comp_apply, mul_comm t]
  have hexp : Tendsto
      (fun R : ℕ => Real.exp (-2 * γ * ((Nat.floor ((R : ℝ) * t) : ℝ) / (R : ℝ)))) atTop
      (𝓝 (Real.exp (-2 * γ * t))) :=
    (Real.continuous_exp.tendsto _).comp (hmesh.const_mul (-2 * γ))
  have hstep : ∀ ε > 0, C_inf ≤ (N_inf + ε) * Real.exp (-2 * γ * t) + ε := by
    intro ε hε
    obtain ⟨W₁, hW₁⟩ := hC_lim ε hε
    obtain ⟨W₂, hW₂⟩ := hN_lim ε hε
    obtain ⟨R₁, hR₁⟩ := hW₁ (max W₁ W₂) (le_max_left _ _)
    obtain ⟨R₂, hR₂⟩ := hW₂ (max W₁ W₂) (le_max_right _ _)
    obtain ⟨R₃, hR₃⟩ := hbound (max W₁ W₂)
    refine ge_of_tendsto ((hexp.const_mul (N_inf + ε)).add_const ε) ?_
    filter_upwards [eventually_ge_atTop R₁, eventually_ge_atTop R₂, eventually_ge_atTop R₃]
      with R h₁ h₂ h₃
    have hC := (abs_lt.mp (hR₁ R h₁)).1
    have hN := (abs_lt.mp (hR₂ R h₂)).2
    have hmul := mul_le_mul_of_nonneg_right (show N_fin (max W₁ W₂) R ≤ N_inf + ε by linarith)
      (Real.exp_pos (-2 * γ * ((Nat.floor ((R : ℝ) * t) : ℝ) / (R : ℝ)))).le
    linarith [hR₃ R h₃]
  have hlim : Tendsto (fun ε : ℝ => (N_inf + ε) * Real.exp (-2 * γ * t) + ε) (𝓝[>] 0)
      (𝓝 (N_inf * Real.exp (-2 * γ * t))) := by
    have hcont : Continuous fun ε : ℝ => (N_inf + ε) * Real.exp (-2 * γ * t) + ε := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => hstep ε hε)

/-- Dense even-cylinder transfer for positive-energy spectral measures: the reflected decay bound
extends by continuity from a dense set of even cylinder vectors to all nonvacuum even states. If
every `μ ∈ evenSpec` is charged by the spectral measure of some state, and these measures vanish on
negative energies, then `2γ ≤ μ` for all `0 < γ < m`, and `γ ↑ m` gives `2m ≤ μ`. -/
theorem sec2_dense_even_cylinder_transfer
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℝ) (hm : 0 < m)
    (D : Set H) (hD_dense : Dense D)
    (semigroupForm : ℝ → H → ℝ)
    (hform_cont : ∀ t ≥ 0, Continuous (semigroupForm t))
    (hD_decay : ∀ γ : ℝ, 0 < γ → γ < m → ∀ v ∈ D, ∀ t : ℝ, 0 ≤ t →
      semigroupForm t v ≤ ‖v‖ ^ 2 * Real.exp (-2 * γ * t))
    (evenSpec : Set ℝ)
    (hspec_witness : ∀ μ ∈ evenSpec, ∃ (v : H) (ν : Measure ℝ),
      IsFiniteMeasure ν ∧ ν (Set.Iio 0) = 0 ∧ 0 < ν (Set.Icc (μ - 1) (μ + 1)) ∧
      (∀ ε > 0, 0 < ν (Set.Ioo (μ - ε) (μ + ε))) ∧
      (∀ t ≥ 0, semigroupForm t v = ∫ E : ℝ, Real.exp (-t * E) ∂ν) ∧
      ‖v‖ ^ 2 = (ν Set.univ).toReal) :
    (∀ γ : ℝ, 0 < γ → γ < m → ∀ μ ∈ evenSpec, 2 * γ ≤ μ) ∧
    (∀ μ ∈ evenSpec, 2 * m ≤ μ) := by
  have hall : ∀ γ : ℝ, 0 < γ → γ < m → ∀ v : H, ∀ t : ℝ, 0 ≤ t →
      semigroupForm t v ≤ ‖v‖ ^ 2 * Real.exp (-2 * γ * t) := by
    intro γ hγ hγm v t ht
    have hclosed : IsClosed {u : H | semigroupForm t u ≤ ‖u‖ ^ 2 * Real.exp (-2 * γ * t)} :=
      isClosed_le (hform_cont t ht) (by fun_prop)
    exact hclosed.closure_subset_iff.mpr (fun u hu => hD_decay γ hγ hγm u hu t ht) (hD_dense v)
  have hgap : ∀ γ : ℝ, 0 < γ → γ < m → ∀ μ ∈ evenSpec, 2 * γ ≤ μ := by
    intro γ hγ hγm
    refine Proofs.sec2_even_cylinder_doubling_from_spectral_measures evenSpec γ ?_
    intro μ hμ δ hδ
    obtain ⟨v, ν, hfin, hneg, -, hcharge, hform, -⟩ := hspec_witness μ hμ
    refine ⟨ν, hfin, ‖v‖ ^ 2, fun n => (n : ℝ), hneg, hcharge δ hδ, fun n => Nat.cast_nonneg n,
      tendsto_natCast_atTop_atTop, fun n => ?_⟩
    have hrestrict : ν.restrict (Set.Ici (0 : ℝ)) = ν := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      rw [ae_iff]
      simp only [Set.mem_Ici, not_le]
      exact hneg
    have hbound := hall γ hγ hγm v n (Nat.cast_nonneg n)
    rw [hform n (Nat.cast_nonneg n)] at hbound
    rw [hrestrict]
    simpa only [neg_mul, mul_comm (n : ℝ)] using hbound
  refine ⟨hgap, fun μ hμ => ?_⟩
  by_contra hlt
  push Not at hlt
  have hmax : max 0 (μ / 2) < m := max_lt hm (by linarith)
  have hle₀ := le_max_left 0 (μ / 2)
  have hle₁ := le_max_right 0 (μ / 2)
  linarith [hgap ((max 0 (μ / 2) + m) / 2) (by linarith) (by linarith) μ hμ]

end
end IsingNontrivialScattering
