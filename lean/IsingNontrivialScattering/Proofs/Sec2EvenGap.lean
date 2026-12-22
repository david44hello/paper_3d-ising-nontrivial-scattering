-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Proofs.Sec2Switching
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators
open Filter Topology MeasureTheory Set

/-! ### Section 2.1: Even-Sector `2γ` Spectral Gap Deduction

Formalizes selected Section 2.1 deductions (Section 2.1, Proposition 2.1(a)). In this file the
convergence, the eigenfunction identity and the odd bounds are hypotheses of the lemmas.
`prop_oddspectrum_even_gap` does not assume them. Its inputs are
the structures in its statement.
1. Even-monomial covariance doubling (`sec2_even_monomial_cov_doubling`): combining the finite-graph
   random-current switching inequality Eq. (2.2) (`sec2_random_current_switching_eq22`) with
   `e^{-γ t}` odd-correlation decay yields `0 ≤ Cov(σ_A, σ_B) ≤ |A| |B| C₁ C₂ e^{-2γ t}`;
2. Bilinear extension to finite linear combinations of even observables
   (`sec2_even_lincomb_cov_doubling`, `sec2_ising_lincomb_cov_doubling`) with non-uniform constants;
3. Stationary row-chain eigenfunction `2γ` gap (`sec2_stationary_eigenfunction_gap_doubling`,
   `sec2_cylinder_exhaustion_eigenfunction_gap`), passing actual finite-graph Eq. (2.2)
   (`sec2_random_current_switching_eq22`) through per-`k` free exhaustion in time first (requiring
   no uniform-in-exhaustion decay) and then applying the cylinder spectral odd-decay bounds and
   `k → ∞` at fixed `(R, w)`;
4. Continuum reflected spectral-measure Laplace-decay support lemmas
   (`sec2_spectral_measure_gap_of_exp_decay`, `sec2_even_cylinder_doubling_from_spectral_measures`);
   note that tying the Borel measures to actual vacuum-subtracted observables, dense tests, and
   Lorentz covariance (energy gap → invariant mass gap) remains outside these support lemmas. -/

/-- **Step 1 (Even-Monomial Covariance Doubling from Eq. (2.2)):**
From `sec2_random_current_switching_eq22` on a finite zero-field ferromagnet (`β ≥ 0`) and
odd-correlation bounds `|⟨σ_i σ_j⟩| ≤ C₁ e^{-γ t}` and
`|⟨σ_{A \ {i}} σ_{B \ {j}}⟩| ≤ C₂ e^{-γ t}` for all `i ∈ A, j ∈ B` (`Disjoint A B`), deduces
`0 ≤ isingCov u v β A B ≤ |A| |B| C₁ C₂ e^{-2 γ t}`. -/
theorem sec2_even_monomial_cov_doubling
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (β : E → ℝ) (hβ : ∀ e, 0 ≤ β e)
    (A B : Finset V) (hAB : Disjoint A B)
    (γ t C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁)
    (hodd1 : ∀ i ∈ A, ∀ j ∈ B, |isingExpect u v β {i, j}| ≤ C₁ * Real.exp (-γ * t))
    (hodd2 : ∀ i ∈ A, ∀ j ∈ B,
      |isingExpect u v β ((A.erase i) ∪ (B.erase j))| ≤ C₂ * Real.exp (-γ * t)) :
    0 ≤ isingCov u v β A B ∧
    isingCov u v β A B ≤
      (A.card * B.card : ℝ) * (C₁ * C₂) * Real.exp (-2 * γ * t) := by
  obtain ⟨hnn, hle⟩ := sec2_random_current_switching_eq22 u v β hβ A B hAB
  refine ⟨hnn, le_trans hle ?_⟩
  have hterm : ∀ i ∈ A, ∀ j ∈ B,
      isingExpect u v β {i, j} * isingExpect u v β ((A.erase i) ∪ (B.erase j)) ≤
        (C₁ * C₂) * Real.exp (-2 * γ * t) := by
    intro i hi j hj
    have h1 := hodd1 i hi j hj
    have h2 := hodd2 i hi j hj
    have hprod :
        |isingExpect u v β {i, j}| * |isingExpect u v β ((A.erase i) ∪ (B.erase j))| ≤
          (C₁ * Real.exp (-γ * t)) * (C₂ * Real.exp (-γ * t)) :=
      mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hC₁ (Real.exp_pos _).le)
    have hrew : (C₁ * Real.exp (-γ * t)) * (C₂ * Real.exp (-γ * t)) =
        (C₁ * C₂) * Real.exp (-2 * γ * t) := by
      have he : Real.exp (-γ * t) * Real.exp (-γ * t) = Real.exp (-2 * γ * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (C₁ * Real.exp (-γ * t)) * (C₂ * Real.exp (-γ * t))
          = (C₁ * C₂) * (Real.exp (-γ * t) * Real.exp (-γ * t)) := by ring
        _ = (C₁ * C₂) * Real.exp (-2 * γ * t) := by rw [he]
    calc isingExpect u v β {i, j} * isingExpect u v β ((A.erase i) ∪ (B.erase j))
        ≤ |isingExpect u v β {i, j} * isingExpect u v β ((A.erase i) ∪ (B.erase j))| := le_abs_self _
      _ = |isingExpect u v β {i, j}| * |isingExpect u v β ((A.erase i) ∪ (B.erase j))| := abs_mul _ _
      _ ≤ (C₁ * Real.exp (-γ * t)) * (C₂ * Real.exp (-γ * t)) := hprod
      _ = (C₁ * C₂) * Real.exp (-2 * γ * t) := hrew
  calc (∑ i ∈ A, ∑ j ∈ B,
          isingExpect u v β {i, j} * isingExpect u v β ((A.erase i) ∪ (B.erase j)))
      ≤ ∑ _i ∈ A, ∑ _j ∈ B, (C₁ * C₂) * Real.exp (-2 * γ * t) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
    _ = (A.card * B.card : ℝ) * (C₁ * C₂) * Real.exp (-2 * γ * t) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Step 2(a) (Bilinear Covariance Decay for Finite Linear Combinations):**
Non-uniform constants `C a b` on pairs `(a, b)` combine into a finite weighted constant
`∑ a, ∑ b, |c a| * |d b| * C a b` times `e^{-2 γ t}`. -/
theorem sec2_even_lincomb_cov_doubling
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (c : ι₁ → ℝ) (d : ι₂ → ℝ) (cov C : ι₁ → ι₂ → ℝ) (γ t : ℝ)
    (hcov : ∀ a b, |cov a b| ≤ C a b * Real.exp (-2 * γ * t)) :
    |∑ a : ι₁, ∑ b : ι₂, c a * d b * cov a b| ≤
      (∑ a : ι₁, ∑ b : ι₂, |c a| * |d b| * C a b) * Real.exp (-2 * γ * t) := by
  calc |∑ a : ι₁, ∑ b : ι₂, c a * d b * cov a b|
      ≤ ∑ a : ι₁, |∑ b : ι₂, c a * d b * cov a b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : ι₁, ∑ b : ι₂, |c a * d b * cov a b| :=
        Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : ι₁, ∑ b : ι₂, (|c a| * |d b| * C a b) * Real.exp (-2 * γ * t) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul, abs_mul]
        calc |c a| * |d b| * |cov a b|
            ≤ |c a| * |d b| * (C a b * Real.exp (-2 * γ * t)) :=
              mul_le_mul_of_nonneg_left (hcov a b) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = |c a| * |d b| * C a b * Real.exp (-2 * γ * t) := by ring
    _ = (∑ a : ι₁, ∑ b : ι₂, |c a| * |d b| * C a b) * Real.exp (-2 * γ * t) := by
        simp_rw [← Finset.sum_mul]

/-- Concrete finite-graph Ising expectation of a linear combination of spin monomials. -/
def isingLinExpect {V E ι : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype ι]
    (u v : E → V) (β : E → ℝ) (c : ι → ℝ) (A : ι → Finset V) : ℝ :=
  (∑ σ : V → Bool, (∑ a : ι, c a * spinMonomial (A a) σ) * isingWeight u v β σ) /
    isingZ u v β ∅

/-- Concrete finite-graph Ising covariance of two linear combinations of spin monomials. -/
def isingLinCov {V E ι₁ ι₂ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype ι₁] [Fintype ι₂]
    (u v : E → V) (β : E → ℝ) (c : ι₁ → ℝ) (A : ι₁ → Finset V)
    (d : ι₂ → ℝ) (B : ι₂ → Finset V) : ℝ :=
  (∑ σ : V → Bool,
    ((∑ a : ι₁, c a * spinMonomial (A a) σ) * (∑ b : ι₂, d b * spinMonomial (B b) σ)) *
      isingWeight u v β σ) / isingZ u v β ∅ -
  isingLinExpect u v β c A * isingLinExpect u v β d B

private lemma spinMonomial_union_of_disjoint {V : Type*} [DecidableEq V]
    {A B : Finset V} (hAB : Disjoint A B) (σ : V → Bool) :
    spinMonomial A σ * spinMonomial B σ = spinMonomial (A ∪ B) σ := by
  unfold spinMonomial
  exact (Finset.prod_union hAB).symm

private lemma isingLinExpect_eq {V E ι : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype ι]
    (u v : E → V) (β : E → ℝ) (f : ι → ℝ) (S : ι → Finset V) :
    isingLinExpect u v β f S = ∑ a : ι, f a * isingExpect u v β (S a) := by
  unfold isingLinExpect isingExpect isingZ
  have hnum :
      (∑ σ : V → Bool, (∑ a : ι, f a * spinMonomial (S a) σ) * isingWeight u v β σ) =
      ∑ a : ι, f a * ∑ σ : V → Bool, spinMonomial (S a) σ * isingWeight u v β σ := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum]
  rw [hnum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- **Step 2(b) (Concrete Finite-Graph Ising Bilinear Covariance Expansion & `2γ` Bound):**
For finite linear combinations of spin monomials on pairwise-disjoint finite sets `A a`, `B b`,
the Ising covariance expands bilinearly as `∑ a, ∑ b, c a * d b * isingCov u v β (A a) (B b)` and
satisfies the doubled `e^{-2 γ t}` bound from Eq. (2.2) and odd `e^{-γ t}` decay. -/
theorem sec2_ising_lincomb_cov_doubling
    {V E ι₁ ι₂ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι₁] [Fintype ι₂]
    (u v : E → V) (β : E → ℝ) (hβ : ∀ e, 0 ≤ β e)
    (c : ι₁ → ℝ) (A : ι₁ → Finset V) (d : ι₂ → ℝ) (B : ι₂ → Finset V)
    (hdisj : ∀ a b, Disjoint (A a) (B b))
    (γ t : ℝ) (C₁ C₂ : ι₁ → ι₂ → ℝ) (hC₁ : ∀ a b, 0 ≤ C₁ a b)
    (hodd1 : ∀ a b, ∀ i ∈ A a, ∀ j ∈ B b,
      |isingExpect u v β {i, j}| ≤ C₁ a b * Real.exp (-γ * t))
    (hodd2 : ∀ a b, ∀ i ∈ A a, ∀ j ∈ B b,
      |isingExpect u v β (((A a).erase i) ∪ ((B b).erase j))| ≤ C₂ a b * Real.exp (-γ * t)) :
    isingLinCov u v β c A d B = ∑ a : ι₁, ∑ b : ι₂, c a * d b * isingCov u v β (A a) (B b) ∧
    |isingLinCov u v β c A d B| ≤
      (∑ a : ι₁, ∑ b : ι₂,
        |c a| * |d b| * (((A a).card * (B b).card : ℝ) * (C₁ a b * C₂ a b))) *
        Real.exp (-2 * γ * t) := by
  have hprod_exp :
      (∑ σ : V → Bool,
        ((∑ a : ι₁, c a * spinMonomial (A a) σ) * (∑ b : ι₂, d b * spinMonomial (B b) σ)) *
          isingWeight u v β σ) / isingZ u v β ∅ =
      ∑ a : ι₁, ∑ b : ι₂, c a * d b * isingExpect u v β (A a ∪ B b) := by
    unfold isingExpect isingZ
    have hnum :
        (∑ σ : V → Bool,
          ((∑ a : ι₁, c a * spinMonomial (A a) σ) * (∑ b : ι₂, d b * spinMonomial (B b) σ)) *
            isingWeight u v β σ) =
        ∑ a : ι₁, ∑ b : ι₂,
          c a * d b * ∑ σ : V → Bool, spinMonomial (A a ∪ B b) σ * isingWeight u v β σ := by
      have hinner : ∀ σ : V → Bool,
          ((∑ a : ι₁, c a * spinMonomial (A a) σ) * (∑ b : ι₂, d b * spinMonomial (B b) σ)) *
            isingWeight u v β σ =
          ∑ a : ι₁, ∑ b : ι₂,
            c a * d b * (spinMonomial (A a ∪ B b) σ * isingWeight u v β σ) := by
        intro σ
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← spinMonomial_union_of_disjoint (hdisj a b) σ]
        ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum]
    rw [hnum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hcov_eq : isingLinCov u v β c A d B =
      ∑ a : ι₁, ∑ b : ι₂, c a * d b * isingCov u v β (A a) (B b) := by
    unfold isingLinCov isingCov
    rw [hprod_exp, isingLinExpect_eq u v β c A, isingLinExpect_eq u v β d B,
      Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  refine ⟨hcov_eq, ?_⟩
  rw [hcov_eq]
  refine sec2_even_lincomb_cov_doubling c d
    (fun a b => isingCov u v β (A a) (B b))
    (fun a b => ((A a).card * (B b).card : ℝ) * (C₁ a b * C₂ a b)) γ t fun a b => ?_
  have hb := sec2_even_monomial_cov_doubling u v β hβ (A a) (B b) (hdisj a b)
    γ t (C₁ a b) (C₂ a b) (hC₁ a b) (hodd1 a b) (hodd2 a b)
  rw [abs_of_nonneg hb.1]
  exact hb.2

/-- **Step 3 (Stationary Eigenfunction `2γ` Spectral Gap):**
For any nonconstant stationary even eigenfunction (`0 < var_f`) with eigenvalue `μ` whose
`k`-step correlation decays at rate `e^{-2 γ t_k}` along any diverging sequence `t_k → +∞`
(e.g. `t_k = k / R` with `R, w` fixed and `k → ∞`), deduces `2 * γ ≤ μ`. -/
theorem sec2_stationary_eigenfunction_gap_doubling
    (μ γ var_f C_f : ℝ) (hvar : 0 < var_f)
    (t : ℕ → ℝ) (ht_top : Tendsto t atTop atTop)
    (hdecay : ∀ᶠ k : ℕ in atTop,
      Real.exp (-μ * t k) * var_f ≤ C_f * Real.exp (-2 * γ * t k)) :
    2 * γ ≤ μ := by
  by_contra hlt
  push Not at hlt
  set ε : ℝ := 2 * γ - μ
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hbound : ∀ᶠ k : ℕ in atTop, var_f ≤ C_f * Real.exp (-ε * t k) := by
    filter_upwards [hdecay] with k hk
    have hmul := mul_le_mul_of_nonneg_left hk (Real.exp_pos (μ * t k)).le
    have hL : Real.exp (μ * t k) * (Real.exp (-μ * t k) * var_f) = var_f := by
      rw [← mul_assoc, ← Real.exp_add]
      have : μ * t k + -μ * t k = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have hR : Real.exp (μ * t k) * (C_f * Real.exp (-2 * γ * t k)) = C_f * Real.exp (-ε * t k) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; dsimp only [ε]; ring
    linarith
  have hlim : Tendsto (fun k : ℕ => C_f * Real.exp (-ε * t k)) atTop (nhds 0) := by
    have hneg : Tendsto (fun k : ℕ => -ε * t k) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) ht_top
    have hexp : Tendsto (fun k : ℕ => Real.exp (-ε * t k)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using hexp.const_mul C_f
  have hle0 : var_f ≤ 0 := ge_of_tendsto hlim hbound
  linarith

/-- Specialization of Step 3 to fixed mesh `R > 0` and integer step separation `k : ℕ`. -/
theorem sec2_stationary_eigenfunction_gap_lattice
    (μ γ R var_f C_f : ℝ) (hR : 0 < R) (hvar : 0 < var_f)
    (hdecay : ∀ k : ℕ,
      Real.exp (-μ * (k : ℝ) / R) * var_f ≤ C_f * Real.exp (-2 * γ * (k : ℝ) / R)) :
    2 * γ ≤ μ := by
  refine sec2_stationary_eigenfunction_gap_doubling μ γ var_f C_f hvar
    (fun k => (k : ℝ) / R) ?_ (Eventually.of_forall fun k => ?_)
  · have hmul : (fun k : ℕ => (k : ℝ) / R) = fun k : ℕ => R⁻¹ * (k : ℝ) := by
      ext k; rw [div_eq_inv_mul]
    rw [hmul]
    exact Tendsto.const_mul_atTop (inv_pos.mpr hR) tendsto_natCast_atTop_atTop
  · have h1 : -μ * ((k : ℝ) / R) = -μ * (k : ℝ) / R := by ring
    have h2 : -2 * γ * ((k : ℝ) / R) = -2 * γ * (k : ℝ) / R := by ring
    rw [h1, h2]
    exact hdecay k

/-- **Step 3(b) (Per-`k` Free Exhaustion of Finite-Graph Eq. (2.2) → Cylinder Eigenfunction `2γ` Gap):**
Follows Section 2.1 (Proposition 2.1(a)): for fixed `R > 0`, fixed finite row-monomial basis
`ι` (coefficients `c : ι → ℝ`, finite site sets `S_A a`, `S_B b`), and each fixed separation `k ≥ 1`:
1. Take any free-exhaustion sequence `n : ℕ` of finite ferromagnetic Ising graphs `(V_n, E_n, β_n ≥ 0)`
   with injective embeddings of the two separated rows (`Disjoint (A_n a) (B_n b)`), on which
   `sec2_random_current_switching_eq22` holds identically;
2. Let `n → ∞` at fixed `k` so finite-graph expectations converge to infinite-cylinder correlations
   (NO uniform finite-graph decay required!), transferring Eq. (2.2) to the infinite cylinder;
3. Apply the infinite-cylinder odd spectral-theorem decay (`e^{-γ k / R}`) to each limiting factor
   and let `k → ∞` to deduce `2 * γ ≤ μ`. -/
theorem sec2_cylinder_exhaustion_eigenfunction_gap
    {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (α β_idx : ι → Type*) [∀ a, Fintype (α a)] [∀ b, Fintype (β_idx b)]
    (C₁ C₂ : ι → ι → ℝ) (hC₁ : ∀ a b, 0 ≤ C₁ a b)
    (μ γ R var_f : ℝ) (hR : 0 < R) (hvar : 0 < var_f)
    (hexh : ∀ k : ℕ, 1 ≤ k →
      ∃ (V E : ℕ → Type*)
        (_ : ∀ n, Fintype (V n)) (_ : ∀ n, DecidableEq (V n))
        (_ : ∀ n, Fintype (E n)) (_ : ∀ n, DecidableEq (E n))
        (u v : ∀ n, E n → V n) (J : ∀ n, E n → ℝ)
        (embA : ∀ n a, α a ↪ V n) (embB : ∀ n b, β_idx b ↪ V n)
        (cov_cyl : ι → ι → ℝ)
        (G_cyl odd_cyl : ∀ a b, α a → β_idx b → ℝ),
        (∀ n e, 0 ≤ J n e) ∧
        (∀ n a b, Disjoint (Finset.univ.map (embA n a)) (Finset.univ.map (embB n b))) ∧
        (∑ a : ι, ∑ b : ι, c a * c b * cov_cyl a b = Real.exp (-μ * (k : ℝ) / R) * var_f) ∧
        (∀ a b, Tendsto
          (fun n => isingCov (u n) (v n) (J n)
            (Finset.univ.map (embA n a)) (Finset.univ.map (embB n b)))
          atTop (nhds (cov_cyl a b))) ∧
        (∀ a b i j,
          Tendsto
            (fun n => isingExpect (u n) (v n) (J n) {embA n a i, embB n b j})
            atTop (nhds (G_cyl a b i j)) ∧
          Tendsto
            (fun n => isingExpect (u n) (v n) (J n)
              (((Finset.univ.map (embA n a)).erase (embA n a i)) ∪
               ((Finset.univ.map (embB n b)).erase (embB n b j))))
            atTop (nhds (odd_cyl a b i j))) ∧
        (∀ a b i j,
          |G_cyl a b i j| ≤ C₁ a b * Real.exp (-γ * (k : ℝ) / R) ∧
          |odd_cyl a b i j| ≤ C₂ a b * Real.exp (-γ * (k : ℝ) / R))) :
    2 * γ ≤ μ := by
  let C_f : ℝ := ∑ a : ι, ∑ b : ι,
    |c a| * |c b| * (((Fintype.card (α a) * Fintype.card (β_idx b) : ℕ) : ℝ) * (C₁ a b * C₂ a b))
  refine sec2_stationary_eigenfunction_gap_doubling μ γ var_f C_f hvar
    (fun k => (k : ℝ) / R) ?_ ?_
  · have hmul : (fun k : ℕ => (k : ℝ) / R) = fun k : ℕ => R⁻¹ * (k : ℝ) := by
      ext k; rw [div_eq_inv_mul]
    rw [hmul]
    exact Tendsto.const_mul_atTop (inv_pos.mpr hR) tendsto_natCast_atTop_atTop
  · filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨V, E, hFV, hDV, hFE, hDE, u, v, J, embA, embB, cov_cyl, G_cyl, odd_cyl,
      hJ_nn, hdisj, hvar_eq, hcov_lim, hexp_lim, hcyl_odd⟩ := hexh k hk
    let : ∀ n, Fintype (V n) := hFV
    let : ∀ n, DecidableEq (V n) := hDV
    let : ∀ n, Fintype (E n) := hFE
    let : ∀ n, DecidableEq (E n) := hDE
    have hcov_cyl_bound : ∀ a b,
        |cov_cyl a b| ≤
          (((Fintype.card (α a) * Fintype.card (β_idx b) : ℕ) : ℝ) * (C₁ a b * C₂ a b)) *
            Real.exp (-2 * γ * ((k : ℝ) / R)) := by
      intro a b
      -- Pass finite-graph Eq. (2.2) to the infinite cylinder as `n → ∞` at fixed `k`
      have hfin_eq22 : ∀ n : ℕ,
          0 ≤ isingCov (u n) (v n) (J n) (Finset.univ.map (embA n a)) (Finset.univ.map (embB n b)) ∧
          isingCov (u n) (v n) (J n) (Finset.univ.map (embA n a)) (Finset.univ.map (embB n b)) ≤
            ∑ i : α a, ∑ j : β_idx b,
              isingExpect (u n) (v n) (J n) {embA n a i, embB n b j} *
              isingExpect (u n) (v n) (J n)
                (((Finset.univ.map (embA n a)).erase (embA n a i)) ∪
                 ((Finset.univ.map (embB n b)).erase (embB n b j))) := by
        intro n
        have hsw := sec2_random_current_switching_eq22 (u n) (v n) (J n) (hJ_nn n)
          (Finset.univ.map (embA n a)) (Finset.univ.map (embB n b)) (hdisj n a b)
        refine ⟨hsw.1, le_trans hsw.2 (le_of_eq ?_)⟩
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_map]
      have hcov_nn : 0 ≤ cov_cyl a b :=
        ge_of_tendsto (hcov_lim a b) (Eventually.of_forall fun n => (hfin_eq22 n).1)
      have hrhs_lim : Tendsto
          (fun n => ∑ i : α a, ∑ j : β_idx b,
            isingExpect (u n) (v n) (J n) {embA n a i, embB n b j} *
            isingExpect (u n) (v n) (J n)
              (((Finset.univ.map (embA n a)).erase (embA n a i)) ∪
               ((Finset.univ.map (embB n b)).erase (embB n b j))))
          atTop (nhds (∑ i : α a, ∑ j : β_idx b, G_cyl a b i j * odd_cyl a b i j)) :=
        tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          (hexp_lim a b i j).1.mul (hexp_lim a b i j).2
      have hcyl_eq22 : cov_cyl a b ≤ ∑ i : α a, ∑ j : β_idx b, G_cyl a b i j * odd_cyl a b i j :=
        le_of_tendsto_of_tendsto (hcov_lim a b) hrhs_lim (Eventually.of_forall fun n => (hfin_eq22 n).2)
      -- Now apply the infinite-cylinder odd spectral decay bounds to each summand
      have hterm : ∀ i : α a, ∀ j : β_idx b,
          G_cyl a b i j * odd_cyl a b i j ≤ (C₁ a b * C₂ a b) * Real.exp (-2 * γ * ((k : ℝ) / R)) := by
        intro i j
        obtain ⟨h1, h2⟩ := hcyl_odd a b i j
        have hprod := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (hC₁ a b) (Real.exp_pos _).le)
        have hexp : Real.exp (-γ * (k : ℝ) / R) * Real.exp (-γ * (k : ℝ) / R) =
            Real.exp (-2 * γ * ((k : ℝ) / R)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc G_cyl a b i j * odd_cyl a b i j
            ≤ |G_cyl a b i j * odd_cyl a b i j| := le_abs_self _
          _ = |G_cyl a b i j| * |odd_cyl a b i j| := abs_mul _ _
          _ ≤ (C₁ a b * Real.exp (-γ * (k : ℝ) / R)) * (C₂ a b * Real.exp (-γ * (k : ℝ) / R)) := hprod
          _ = (C₁ a b * C₂ a b) * (Real.exp (-γ * (k : ℝ) / R) * Real.exp (-γ * (k : ℝ) / R)) := by ring
          _ = (C₁ a b * C₂ a b) * Real.exp (-2 * γ * ((k : ℝ) / R)) := by rw [hexp]
      rw [abs_of_nonneg hcov_nn]
      calc cov_cyl a b ≤ ∑ i : α a, ∑ j : β_idx b, G_cyl a b i j * odd_cyl a b i j := hcyl_eq22
        _ ≤ ∑ _i : α a, ∑ _j : β_idx b, (C₁ a b * C₂ a b) * Real.exp (-2 * γ * ((k : ℝ) / R)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = (((Fintype.card (α a) * Fintype.card (β_idx b) : ℕ) : ℝ) * (C₁ a b * C₂ a b)) *
              Real.exp (-2 * γ * ((k : ℝ) / R)) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]; ring
    have hbilin := sec2_even_lincomb_cov_doubling c c cov_cyl
      (fun a b => ((Fintype.card (α a) * Fintype.card (β_idx b) : ℕ) : ℝ) * (C₁ a b * C₂ a b))
      γ ((k : ℝ) / R) hcov_cyl_bound
    rw [hvar_eq] at hbilin
    have h1 : -μ * ((k : ℝ) / R) = -μ * (k : ℝ) / R := by ring
    rw [h1]
    exact le_trans (le_abs_self _) hbilin

/-- **Step 4(a) (Continuum Reflected Spectral-Measure `2γ` Gap — Support Lemma):**
For any finite non-negative Borel measure `ν` on `ℝ`, if its Laplace transform on `[0, ∞)`
decays as `∫ μ in [0, ∞), e^{-μ t_n} dν ≤ C e^{-2 γ t_n}` along any nonnegative sequence
`t_n → +∞`, then `ν` assigns zero measure to `[0, 2γ)`. -/
theorem sec2_spectral_measure_gap_of_exp_decay
    (ν : Measure ℝ) [IsFiniteMeasure ν] (γ C : ℝ)
    (t : ℕ → ℝ) (ht_nn : ∀ n, 0 ≤ t n) (ht_top : Tendsto t atTop atTop)
    (hdecay : ∀ n : ℕ,
      ∫ μ in Set.Ici (0 : ℝ), Real.exp (-μ * t n) ∂ν ≤ C * Real.exp (-2 * γ * t n)) :
    ν (Set.Ico (0 : ℝ) (2 * γ)) = 0 := by
  have hsub_zero : ∀ k : ℕ, ν (Set.Icc (0 : ℝ) (2 * γ - 1 / ((k : ℝ) + 1))) = 0 := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    set E : Set ℝ := Set.Icc (0 : ℝ) (2 * γ - ε)
    have hE_meas : MeasurableSet E := measurableSet_Icc
    have hE_sub : E ⊆ Set.Ici (0 : ℝ) := fun x hx => hx.1
    have hbound : ∀ n : ℕ, (ν E).toReal ≤ C * Real.exp (-ε * t n) := by
      intro n
      have hint_Ici : IntegrableOn (fun μ : ℝ => Real.exp (-μ * t n)) (Set.Ici (0 : ℝ)) ν := by
        refine (integrableOn_const (C := (1 : ℝ)) (measure_ne_top ν _)).mono'
          (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with μ hμ
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [ht_nn n, Set.mem_Ici.mp hμ])
      have hconst_le : ∫ _ in E, Real.exp (-(2 * γ - ε) * t n) ∂ν ≤
          ∫ μ in E, Real.exp (-μ * t n) ∂ν := by
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top ν _))
          (hint_Ici.mono_set hE_sub) hE_meas fun μ hμ => ?_
        exact Real.exp_le_exp.mpr (by nlinarith [ht_nn n, hμ.2])
      have hE_le_Ici : ∫ μ in E, Real.exp (-μ * t n) ∂ν ≤
          ∫ μ in Set.Ici (0 : ℝ), Real.exp (-μ * t n) ∂ν :=
        setIntegral_mono_set hint_Ici
          (ae_of_all _ fun μ => (Real.exp_pos _).le) (Eventually.of_forall hE_sub)
      have hconst_val : (∫ _ in E, Real.exp (-(2 * γ - ε) * t n) ∂ν) =
          (ν E).toReal * Real.exp (-(2 * γ - ε) * t n) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      have hcomb : (ν E).toReal * Real.exp (-(2 * γ - ε) * t n) ≤ C * Real.exp (-2 * γ * t n) :=
        le_trans (by rw [← hconst_val]; exact hconst_le) (le_trans hE_le_Ici (hdecay n))
      have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos ((2 * γ - ε) * t n)).le
      have hL : (ν E).toReal * Real.exp (-(2 * γ - ε) * t n) * Real.exp ((2 * γ - ε) * t n) =
          (ν E).toReal := by
        rw [mul_assoc, ← Real.exp_add]
        have : -(2 * γ - ε) * t n + (2 * γ - ε) * t n = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
      have hR : C * Real.exp (-2 * γ * t n) * Real.exp ((2 * γ - ε) * t n) =
          C * Real.exp (-ε * t n) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
      linarith
    have hlim : Tendsto (fun n : ℕ => C * Real.exp (-ε * t n)) atTop (nhds 0) := by
      have hneg : Tendsto (fun n : ℕ => -ε * t n) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) ht_top
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul C
    have htoReal_le : (ν E).toReal ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hbound)
    have htoReal_eq : (ν E).toReal = 0 := le_antisymm htoReal_le ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff (ν E)).mp htoReal_eq |>.resolve_right (measure_ne_top ν E)
  have hunion : Set.Ico (0 : ℝ) (2 * γ) ⊆ ⋃ k : ℕ, Set.Icc (0 : ℝ) (2 * γ - 1 / ((k : ℝ) + 1)) := by
    intro μ hμ
    rw [Set.mem_iUnion]
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hμ.2)
    exact ⟨k, hμ.1, by linarith⟩
  exact measure_mono_null hunion (measure_iUnion_null hsub_zero)

/-- **Step 4(b) (Spectral-Measure Support Lemma for `2γ` Lower Bound):**
Support lemma: if every `μ ∈ evenSpec` has every open neighborhood charged by some non-negative
finite Borel spectral measure supported on `[0, ∞)` satisfying the `e^{-2 γ t}` Laplace bound along
a diverging sequence `t_n → +∞`, then `∀ μ ∈ evenSpec, 2 * γ ≤ μ`.
(Note: for `γ ≥ 0` or nonnegative `evenSpec`, as an unstructured premise `hcharge` is equivalent to
`∀ μ ∈ evenSpec, 2γ ≤ μ`; applying this to the physical even sector requires tying `ν` to
vacuum-subtracted reflected observables, density of cylinder tests, and Lorentz covariance for
the invariant mass bound.) -/
theorem sec2_even_cylinder_doubling_from_spectral_measures
    (evenSpec : Set ℝ) (γ : ℝ)
    (hcharge : ∀ μ ∈ evenSpec, ∀ δ : ℝ, 0 < δ →
      ∃ (ν : Measure ℝ) (_ : IsFiniteMeasure ν) (C : ℝ) (t : ℕ → ℝ),
        ν (Set.Iio (0 : ℝ)) = 0 ∧
        0 < ν (Set.Ioo (μ - δ) (μ + δ)) ∧
        (∀ n, 0 ≤ t n) ∧ Tendsto t atTop atTop ∧
        (∀ n : ℕ,
          ∫ x in Set.Ici (0 : ℝ), Real.exp (-x * t n) ∂ν ≤ C * Real.exp (-2 * γ * t n))) :
    ∀ μ ∈ evenSpec, 2 * γ ≤ μ := by
  intro μ hμ
  by_contra hlt
  push Not at hlt
  obtain ⟨ν, hfin, C, t, hneg0, hpos, ht_nn, ht_top, hdecay⟩ :=
    hcharge μ hμ (2 * γ - μ) (sub_pos.mpr hlt)
  let : IsFiniteMeasure ν := hfin
  have hgap0 : ν (Set.Ico (0 : ℝ) (2 * γ)) = 0 :=
    sec2_spectral_measure_gap_of_exp_decay ν γ C t ht_nn ht_top hdecay
  have hsub : Set.Ioo (μ - (2 * γ - μ)) (μ + (2 * γ - μ)) ⊆
      Set.Iio (0 : ℝ) ∪ Set.Ico (0 : ℝ) (2 * γ) := by
    intro x hx
    rcases lt_or_ge x 0 with hx0 | hx0
    · exact Or.inl hx0
    · exact Or.inr ⟨hx0, by linarith [hx.2]⟩
  have hzero : ν (Set.Ioo (μ - (2 * γ - μ)) (μ + (2 * γ - μ))) = 0 :=
    measure_mono_null hsub (measure_union_null hneg0 hgap0)
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

end

end IsingNontrivialScattering.Proofs
