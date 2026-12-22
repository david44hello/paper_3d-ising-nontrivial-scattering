-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Relation

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators
open Relation

/-! ### Section 2.1: Finite-Graph Random-Current Switching and Eq. (2.2)

We prove Eq. (2.2) of the paper completely unconditionally on any finite zero-field
Ising ferromagnet `(V, E, u, v, β)` with nonnegative edge couplings `β e ≥ 0`:
for any two disjoint vertex sets `A, B ⊆ V`,
```
  0 ≤ Cov(σ_A, σ_B) ≤ ∑_{i ∈ A} ∑_{j ∈ B} ⟨σ_i σ_j⟩ ⟨σ_{A \ {i}} σ_{B \ {j}}⟩.
```
The proof uses the exact random-current expansion in edge multiplicities `n : E → ℕ`,
the `ZMod 2`-linear boundary map on labeled copies of the total multigraph `m = n₁ + n₂`,
the switching involution `S ↦ S ∆ S₀`, and connected-component parity.
Core finite-graph Ising definitions (`spinVal`, `spinMonomial`, `isingWeight`, `isingZ`,
`isingExpect`, `isingCov`) are imported from `Defs/Core.lean`. -/

/-! #### Spin Monomial Algebra and Orthogonality -/

private lemma spinVal_sq (b : Bool) : spinVal b ^ 2 = 1 := by
  cases b <;> norm_num [spinVal]

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma spinVal_pow_mod2 (b : Bool) (k : ℕ) :
    spinVal b ^ k = if (k : ZMod 2) = 0 then 1 else spinVal b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    rcases zmod2_eq_zero_or_one (k : ZMod 2) with hk0 | hk1
    · have hsucc : ((k + 1 : ℕ) : ZMod 2) = 1 := by push_cast; rw [hk0, zero_add]
      have hne : ((k + 1 : ℕ) : ZMod 2) ≠ 0 := by rw [hsucc]; decide
      simp [hk0]
    · have hne : (k : ZMod 2) ≠ 0 := by rw [hk1]; decide
      have hsucc : ((k + 1 : ℕ) : ZMod 2) = 0 := by push_cast; rw [hk1]; decide
      simp only [hne, ↓reduceIte, hsucc]
      cases b <;> norm_num [spinVal]

private lemma spinMonomial_symmDiff {V : Type*} [DecidableEq V]
    (A B : Finset V) (σ : V → Bool) :
    spinMonomial A σ * spinMonomial B σ = spinMonomial (symmDiff A B) σ := by
  unfold spinMonomial
  have h1 : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
  have h2 : Disjoint (B \ A) (A ∩ B) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter B A
  have h3 : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have hA : (∏ x ∈ A, spinVal (σ x)) =
      (∏ x ∈ A \ B, spinVal (σ x)) * (∏ x ∈ A ∩ B, spinVal (σ x)) := by
    rw [← Finset.prod_union h1, Finset.sdiff_union_inter]
  have hB : (∏ x ∈ B, spinVal (σ x)) =
      (∏ x ∈ B \ A, spinVal (σ x)) * (∏ x ∈ A ∩ B, spinVal (σ x)) := by
    rw [← Finset.prod_union h2, Finset.inter_comm A B, Finset.sdiff_union_inter]
  have hsq : (∏ x ∈ A ∩ B, spinVal (σ x)) * (∏ x ∈ A ∩ B, spinVal (σ x)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun x _ => ?_
    rw [← sq]; exact spinVal_sq (σ x)
  calc
    (∏ x ∈ A, spinVal (σ x)) * (∏ x ∈ B, spinVal (σ x))
      = ((∏ x ∈ A \ B, spinVal (σ x)) * (∏ x ∈ A ∩ B, spinVal (σ x))) *
          ((∏ x ∈ B \ A, spinVal (σ x)) * (∏ x ∈ A ∩ B, spinVal (σ x))) := by rw [hA, hB]
    _ = (∏ x ∈ A \ B, spinVal (σ x)) * (∏ x ∈ B \ A, spinVal (σ x)) *
          ((∏ x ∈ A ∩ B, spinVal (σ x)) * (∏ x ∈ A ∩ B, spinVal (σ x))) := by ring
    _ = (∏ x ∈ A \ B, spinVal (σ x)) * (∏ x ∈ B \ A, spinVal (σ x)) := by rw [hsq, mul_one]
    _ = ∏ x ∈ (A \ B) ∪ (B \ A), spinVal (σ x) := (Finset.prod_union h3).symm
    _ = ∏ x ∈ symmDiff A B, spinVal (σ x) := by rw [Finset.symmDiff_def]

private lemma sum_spinMonomial {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (∑ σ : V → Bool, spinMonomial S σ) = if S = ∅ then (2 : ℝ) ^ Fintype.card V else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp [spinMonomial]
  · simp only [hS, ↓reduceIte]
    obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    let flip : (V → Bool) → (V → Bool) := fun σ x => if x = x₀ then !(σ x) else σ x
    have hflip_inv : ∀ σ, flip (flip σ) = σ := by
      intro σ; ext x; by_cases hx : x = x₀ <;> simp [flip, hx]
    have hflip_neg : ∀ σ, spinMonomial S (flip σ) = -spinMonomial S σ := by
      intro σ
      unfold spinMonomial
      rw [← Finset.mul_prod_erase _ _ hx₀, ← Finset.mul_prod_erase _ _ hx₀]
      have hrest : ∏ x ∈ S.erase x₀, spinVal (flip σ x) = ∏ x ∈ S.erase x₀, spinVal (σ x) := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hne : x ≠ x₀ := Finset.ne_of_mem_erase hx
        simp [flip, hne]
      rw [hrest]
      have hhead : spinVal (flip σ x₀) = -spinVal (σ x₀) := by
        cases h : σ x₀ <;> simp [flip, spinVal, h]
      rw [hhead, neg_mul]
    have hsum_eq : ∑ σ : V → Bool, spinMonomial S (flip σ) = ∑ σ : V → Bool, spinMonomial S σ :=
      Fintype.sum_equiv (Equiv.ofBijective flip ⟨Function.Involutive.injective hflip_inv,
        Function.Involutive.surjective hflip_inv⟩) _ _ (fun _ => rfl)
    have hneg : ∑ σ : V → Bool, spinMonomial S (flip σ) = -∑ σ : V → Bool, spinMonomial S σ := by
      simp_rw [hflip_neg, Finset.sum_neg_distrib]
    linarith

private lemma isingZ_empty_pos {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (u v : E → V) (β : E → ℝ) : 0 < isingZ u v β ∅ := by
  unfold isingZ
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ => true, Finset.mem_univ _⟩
  refine Finset.sum_pos (fun σ _ => ?_) hne
  simp only [spinMonomial, Finset.prod_empty, one_mul]
  exact Finset.prod_pos fun e _ => Real.exp_pos _

/-! #### Current Multiplicity, `ZMod 2` Boundary, and Labeled Multigraphs -/

/-- Edge multiplicity weight `∏_e β_e^{n_e} / n_e!`. -/
def currWeight {E : Type*} [Fintype E] (β : E → ℝ) (n : E → ℕ) : ℝ :=
  ∏ e : E, β e ^ n e / ((n e).factorial : ℝ)

private lemma currWeight_nonneg {E : Type*} [Fintype E] (β : E → ℝ)
    (hβ : ∀ e, 0 ≤ β e) (n : E → ℕ) : 0 ≤ currWeight β n :=
  Finset.prod_nonneg fun e _ => div_nonneg (pow_nonneg (hβ e) _) (Nat.cast_nonneg _)

/-- Parity degree (in `ZMod 2`) of vertex `x` under current `n : E → ℕ`. -/
def vertexDegMod2 {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (n : E → ℕ) (x : V) : ZMod 2 :=
  ∑ e : E, (n e : ZMod 2) * ((if u e = x then (1 : ZMod 2) else 0) +
    (if v e = x then (1 : ZMod 2) else 0))

/-- Source boundary `∂n` (set of odd-degree vertices) of a current `n : E → ℕ`. -/
def currBdry {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (u v : E → V) (n : E → ℕ) : Finset V :=
  Finset.univ.filter fun x => vertexDegMod2 u v n x ≠ 0

private lemma vertexDegMod2_add {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (n₁ n₂ : E → ℕ) (x : V) :
    vertexDegMod2 u v (n₁ + n₂) x = vertexDegMod2 u v n₁ x + vertexDegMod2 u v n₂ x := by
  unfold vertexDegMod2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Pi.add_apply, Nat.cast_add, add_mul]

private lemma zmod2_add_ne_zero_iff (a b : ZMod 2) :
    a + b ≠ 0 ↔ (a ≠ 0 ∧ b = 0) ∨ (b ≠ 0 ∧ a = 0) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma currBdry_add {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (u v : E → V) (n₁ n₂ : E → ℕ) :
    currBdry u v (n₁ + n₂) = symmDiff (currBdry u v n₁) (currBdry u v n₂) := by
  ext x
  simp only [currBdry, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
    vertexDegMod2_add, not_not]
  exact zmod2_add_ne_zero_iff _ _

private lemma prod_edge_spin_pow {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (u v : E → V) (n : E → ℕ) (σ : V → Bool) :
    (∏ e : E, (spinVal (σ (u e)) * spinVal (σ (v e))) ^ n e) =
      spinMonomial (currBdry u v n) σ := by
  have h1 : ∀ e : E, (spinVal (σ (u e)) * spinVal (σ (v e))) ^ n e =
      ∏ x : V, spinVal (σ x) ^ (n e * ((if u e = x then 1 else 0) + (if v e = x then 1 else 0))) := by
    intro e
    have hu : (∏ x : V, spinVal (σ x) ^ (n e * (if u e = x then 1 else 0))) =
        spinVal (σ (u e)) ^ n e := by
      rw [Finset.prod_eq_single (u e)]
      · simp
      · intro x _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hv : (∏ x : V, spinVal (σ x) ^ (n e * (if v e = x then 1 else 0))) =
        spinVal (σ (v e)) ^ n e := by
      rw [Finset.prod_eq_single (v e)]
      · simp
      · intro x _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [mul_pow, ← hu, ← hv, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← pow_add, mul_add]
  simp_rw [h1]
  rw [Finset.prod_comm]
  unfold spinMonomial currBdry
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]
  rw [spinVal_pow_mod2]
  have hcast : ((∑ e : E, n e * ((if u e = x then 1 else 0) + (if v e = x then 1 else 0)) : ℕ) : ZMod 2) =
      vertexDegMod2 u v n x := by
    unfold vertexDegMod2
    push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hux : u e = x <;> by_cases hvx : v e = x <;> simp [hux, hvx]
  rw [hcast]
  by_cases h0 : vertexDegMod2 u v n x = 0 <;> simp [h0]

/-! #### Finite-Box Random-Current Approximation of `isingZ` -/

/-- Box of currents `n : E → ℕ` bounded by `N` on every edge. -/
private def currBox {E : Type*} [Fintype E] [DecidableEq E] (N : ℕ) : Finset (E → ℕ) :=
  Fintype.piFinset fun _ : E => Finset.range (N + 1)

/-- Truncated random-current approximation of `isingZ u v β A` on `currBox N`. -/
private def isingZTrunc {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (β : E → ℝ) (A : Finset V) (N : ℕ) : ℝ :=
  ∑ n ∈ currBox N, if currBdry u v n = A then (2 : ℝ) ^ Fintype.card V * currWeight β n else 0

private lemma tendsto_exp_partial_sum (x : ℝ) :
    Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), x ^ k / (k.factorial : ℝ))
      Filter.atTop (nhds (Real.exp x)) := by
  have h : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  exact h.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)

private lemma tendsto_isingZTrunc {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (β : E → ℝ) (A : Finset V) :
    Filter.Tendsto (isingZTrunc u v β A) Filter.atTop (nhds (isingZ u v β A)) := by
  have hrew : ∀ N : ℕ, isingZTrunc u v β A N =
      ∑ σ : V → Bool, spinMonomial A σ *
        ∏ e : E, ∑ k ∈ Finset.range (N + 1),
          (β e * (spinVal (σ (u e)) * spinVal (σ (v e)))) ^ k / (k.factorial : ℝ) := by
    intro N
    have hprod_sum : ∀ σ : V → Bool,
        (∏ e : E, ∑ k ∈ Finset.range (N + 1),
          (β e * (spinVal (σ (u e)) * spinVal (σ (v e)))) ^ k / (k.factorial : ℝ)) =
        ∑ n ∈ currBox N, currWeight β n * spinMonomial (currBdry u v n) σ := by
      intro σ
      unfold currBox
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold currWeight
      rw [← prod_edge_spin_pow u v n σ, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [div_mul_eq_mul_div, ← mul_pow]
    simp_rw [hprod_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold isingZTrunc
    refine Finset.sum_congr rfl fun n _ => ?_
    have hinner : (∑ σ : V → Bool, spinMonomial A σ * (currWeight β n * spinMonomial (currBdry u v n) σ)) =
        currWeight β n * ∑ σ : V → Bool, spinMonomial (symmDiff A (currBdry u v n)) σ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← spinMonomial_symmDiff]; ring
    rw [hinner, sum_spinMonomial]
    have hsd : symmDiff A (currBdry u v n) = ∅ ↔ currBdry u v n = A := by
      rw [← Finset.bot_eq_empty, symmDiff_eq_bot, eq_comm]
    by_cases h : currBdry u v n = A
    · simp [h, mul_comm]
    · simp [h, mt hsd.mp h]
  have hfn : isingZTrunc u v β A = fun N =>
      ∑ σ : V → Bool, spinMonomial A σ *
        ∏ e : E, ∑ k ∈ Finset.range (N + 1),
          (β e * (spinVal (σ (u e)) * spinVal (σ (v e)))) ^ k / (k.factorial : ℝ) :=
    funext hrew
  rw [hfn]
  unfold isingZ isingWeight
  refine tendsto_finsetSum Finset.univ fun σ _ => ?_
  refine Filter.Tendsto.const_mul (spinMonomial A σ) ?_
  exact tendsto_finsetProd Finset.univ fun e _ =>
    tendsto_exp_partial_sum (β e * (spinVal (σ (u e)) * spinVal (σ (v e))))

/-! #### Labeled Multigraphs, Switching Bijection, and Component Parity -/

/-- Labeled edge copies of a total current `m : E → ℕ`. -/
abbrev LabEdge {E : Type*} (m : E → ℕ) := Σ e : E, Fin (m e)

/-- Edge multiplicity vector of a subset `S` of labeled edges of `m`. -/
def subMult {E : Type*} [DecidableEq E] (m : E → ℕ) (S : Finset (LabEdge m)) (e : E) : ℕ :=
  (S.filter fun p => p.1 = e).card

/-- Parity boundary `∂S` of a subset `S` of labeled edges of `m`. -/
def subBdry {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (m : E → ℕ) (S : Finset (LabEdge m)) : Finset V :=
  currBdry u v (subMult m S)

/-- Number of sub-multigraphs `S ⊆ G_m` with boundary `∂S = C`. -/
def splitCount {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (m : E → ℕ) (C : Finset V) : ℕ :=
  ((Finset.univ : Finset (Finset (LabEdge m))).filter fun S => subBdry u v m S = C).card

private lemma subMult_le {E : Type*} [DecidableEq E] (m : E → ℕ) (S : Finset (LabEdge m)) (e : E) :
    subMult m S e ≤ m e := by
  unfold subMult
  let f : (S.filter fun p => p.1 = e) → Fin (m e) := fun ⟨⟨e', k⟩, hk⟩ =>
    have he : e' = e := (Finset.mem_filter.mp hk).2
    cast (congrArg (fun x => Fin (m x)) he) k
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨e₁, k₁⟩, h₁⟩ ⟨⟨e₂, k₂⟩, h₂⟩ heq
    have he₁ : e₁ = e := (Finset.mem_filter.mp h₁).2
    have he₂ : e₂ = e := (Finset.mem_filter.mp h₂).2
    subst he₁; subst he₂
    simp only [f, cast_eq] at heq
    subst heq; rfl
  have hcard := Fintype.card_le_of_injective f hf_inj
  simpa using hcard

private lemma subMult_univ {E : Type*} [DecidableEq E] [Fintype E] (m : E → ℕ) (e : E) :
    subMult m Finset.univ e = m e := by
  unfold subMult
  have : ((Finset.univ : Finset (LabEdge m)).filter fun p => p.1 = e) =
      Finset.univ.map ⟨fun k : Fin (m e) => (⟨e, k⟩ : LabEdge m),
        fun a b h => by cases h; rfl⟩ := by
    ext ⟨e', k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro rfl; exact ⟨k, rfl⟩
    · rintro ⟨k', hk'⟩; cases hk'; rfl
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma subBdry_univ {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (m : E → ℕ) : subBdry u v m Finset.univ = currBdry u v m := by
  unfold subBdry
  congr 1; ext e; exact subMult_univ m e

private lemma subBdry_empty {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (m : E → ℕ) : subBdry u v m ∅ = ∅ := by
  ext x
  simp [subBdry, currBdry, vertexDegMod2, subMult]

private lemma subMult_symmDiff_mod2 {E : Type*} [DecidableEq E]
    (m : E → ℕ) (S₁ S₂ : Finset (LabEdge m)) (e : E) :
    ((subMult m (symmDiff S₁ S₂) e : ℕ) : ZMod 2) =
      (subMult m S₁ e : ZMod 2) + (subMult m S₂ e : ZMod 2) := by
  unfold subMult
  have h1 : (symmDiff S₁ S₂).filter (fun p => p.1 = e) =
      symmDiff (S₁.filter (fun p => p.1 = e)) (S₂.filter (fun p => p.1 = e)) := by
    ext p; simp [Finset.mem_symmDiff]; tauto
  rw [h1]
  set A := S₁.filter (fun p => p.1 = e)
  set B := S₂.filter (fun p => p.1 = e)
  have hcard : (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
    have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
    have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
    rw [hsd, Finset.card_union_of_disjoint hdisj]
    have hA := Finset.card_sdiff_add_card_inter A B
    have hB := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at hB
    omega
  have hcast := congrArg (Nat.cast (R := ZMod 2)) hcard
  push_cast at hcast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, add_zero] at hcast
  exact hcast

private lemma subBdry_symmDiff {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (m : E → ℕ) (S₁ S₂ : Finset (LabEdge m)) :
    subBdry u v m (symmDiff S₁ S₂) = symmDiff (subBdry u v m S₁) (subBdry u v m S₂) := by
  ext x
  simp only [subBdry, currBdry, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
    not_not]
  have hdeg : vertexDegMod2 u v (subMult m (symmDiff S₁ S₂)) x =
      vertexDegMod2 u v (subMult m S₁) x + vertexDegMod2 u v (subMult m S₂) x := by
    unfold vertexDegMod2
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [subMult_symmDiff_mod2, add_mul]
  rw [hdeg]
  exact zmod2_add_ne_zero_iff _ _

/-- **Switching Lemma**: Whenever `C` is realizable as `subBdry m S₀`, the number of
sub-multigraphs with boundary `C` equals the number with empty boundary. -/
private lemma splitCount_eq_empty_of_exists {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (m : E → ℕ) (C : Finset V)
    (hC : ∃ S₀ : Finset (LabEdge m), subBdry u v m S₀ = C) :
    splitCount u v m C = splitCount u v m ∅ := by
  obtain ⟨S₀, hS₀⟩ := hC
  unfold splitCount
  refine Finset.card_bij (fun S _ => symmDiff S S₀) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    rw [subBdry_symmDiff, hS, hS₀, symmDiff_self, Finset.bot_eq_empty]
  · intro S₁ _ S₂ _ h
    calc S₁ = symmDiff (symmDiff S₁ S₀) S₀ := by simp
      _ = symmDiff (symmDiff S₂ S₀) S₀ := by rw [h]
      _ = S₂ := by simp
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    refine ⟨symmDiff T S₀, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [subBdry_symmDiff, hT, hS₀, ← Finset.bot_eq_empty, bot_symmDiff]

private lemma subBdry_singleton {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (m : E → ℕ) (p : LabEdge m) :
    subBdry u v m {p} = symmDiff ({u p.1} : Finset V) ({v p.1} : Finset V) := by
  ext x
  have hmult : ∀ e : E, subMult m {p} e = if p.1 = e then 1 else 0 := by
    intro e
    unfold subMult
    by_cases h : p.1 = e
    · subst h
      have hfilt : ({p} : Finset (LabEdge m)).filter (fun q => q.1 = p.1) = {p} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨And.left, fun hq => ⟨hq, hq ▸ rfl⟩⟩
      simp [hfilt]
    · simp [h]
  simp only [subBdry, currBdry, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_symmDiff, Finset.mem_singleton]
  have hdeg : vertexDegMod2 u v (subMult m {p}) x =
      (if u p.1 = x then (1 : ZMod 2) else 0) + (if v p.1 = x then (1 : ZMod 2) else 0) := by
    unfold vertexDegMod2
    rw [Finset.sum_eq_single p.1]
    · simp [hmult]
    · intro e _ hne; simp [hmult, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdeg]
  by_cases hu : x = u p.1 <;> by_cases hv : x = v p.1
  · subst hu; simp only [hv, ↓reduceIte, not_true_eq_false, and_false, or_self, iff_false, not_not]
    decide
  · subst hu; simp only [↓reduceIte, hv, Ne.symm hv, add_zero, ne_eq, not_false_eq_true, and_self,
      false_and, or_false, iff_true]
    decide
  · subst hv; simp only [hu, Ne.symm hu, ↓reduceIte, zero_add, ne_eq, not_false_eq_true, and_self,
      false_and, or_true, iff_true]
    decide
  · simp [hu, hv, Ne.symm hu, Ne.symm hv]

/-- Adjacency relation on `V` induced by edges with positive multiplicity in `m`. -/
private def mAdj {V E : Type*} (u v : E → V) (m : E → ℕ) (x y : V) : Prop :=
  ∃ p : LabEdge m, (u p.1 = x ∧ v p.1 = y) ∨ (u p.1 = y ∧ v p.1 = x)

private lemma mAdj_symm {V E : Type*} (u v : E → V) (m : E → ℕ) {x y : V}
    (h : mAdj u v m x y) : mAdj u v m y x := by
  obtain ⟨p, hp | hp⟩ := h
  · exact ⟨p, Or.inr hp⟩
  · exact ⟨p, Or.inl hp⟩

/-- Connected-component reachability in the multigraph `G_m`. -/
private def mReach {V E : Type*} (u v : E → V) (m : E → ℕ) : V → V → Prop :=
  ReflTransGen (mAdj u v m)

private lemma mReach_symm {V E : Type*} (u v : E → V) (m : E → ℕ) {x y : V}
    (h : mReach u v m x y) : mReach u v m y x := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih => exact ReflTransGen.head (mAdj_symm u v m hstep) ih

private lemma symmDiff_singleton_cancel {V : Type*} [DecidableEq V] (x b c : V) :
    symmDiff (symmDiff ({x} : Finset V) {b}) (symmDiff {b} {c}) = symmDiff {x} {c} := by
  calc symmDiff (symmDiff ({x} : Finset V) {b}) (symmDiff {b} {c})
      = symmDiff ({x} : Finset V) (symmDiff {b} (symmDiff {b} {c})) := by rw [symmDiff_assoc]
    _ = symmDiff ({x} : Finset V) (symmDiff (symmDiff {b} {b}) {c}) := by rw [symmDiff_assoc]
    _ = symmDiff ({x} : Finset V) {c} := by rw [symmDiff_self, bot_symmDiff]

private lemma exists_path_subBdry {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (m : E → ℕ) {x y : V}
    (h : mReach u v m x y) :
    ∃ P : Finset (LabEdge m), subBdry u v m P = symmDiff ({x} : Finset V) ({y} : Finset V) := by
  induction h with
  | refl =>
    exact ⟨∅, by rw [subBdry_empty, symmDiff_self, Finset.bot_eq_empty]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨p, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hbc
    · refine ⟨symmDiff P {p}, ?_⟩
      rw [subBdry_symmDiff, hP, subBdry_singleton, h1, h2]
      exact symmDiff_singleton_cancel x b c
    · refine ⟨symmDiff P {p}, ?_⟩
      rw [subBdry_symmDiff, hP, subBdry_singleton, h1, h2, symmDiff_comm ({c} : Finset V) {b}]
      exact symmDiff_singleton_cancel x b c

private lemma exists_subBdry_of_even_components {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (m : E → ℕ)
    [DecidableRel (mReach u v m)] (C : Finset V)
    (heven : ∀ x₀ : V, Even ((Finset.univ.filter fun x => mReach u v m x₀ x) ∩ C).card) :
    ∃ S : Finset (LabEdge m), subBdry u v m S = C := by
  induction hcard : C.card using Nat.strong_induction_on generalizing C with
  | _ k ih =>
    by_cases hC : C = ∅
    · subst hC; exact ⟨∅, subBdry_empty u v m⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hC
      set K := Finset.univ.filter (fun z => mReach u v m x z)
      have hxK : x ∈ K ∩ C := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ReflTransGen.refl⟩, hx⟩
      have hpos : 0 < (K ∩ C).card := Finset.card_pos.mpr ⟨x, hxK⟩
      have hev := heven x
      have hne1 : 1 < (K ∩ C).card := by
        obtain ⟨r, hr⟩ := hev; dsimp only [K] at hpos ⊢; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hne1
      obtain ⟨y, hy, hxy⟩ : ∃ y ∈ K ∩ C, y ≠ x := by
        by_cases hax : a = x
        · exact ⟨b, hb, fun hbx => hab (hax.trans hbx.symm)⟩
        · exact ⟨a, ha, hax⟩
      have hreach : mReach u v m x y := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
      have hyC : y ∈ C := (Finset.mem_inter.mp hy).2
      obtain ⟨P, hP⟩ := exists_path_subBdry u v m hreach
      have hPxy : subBdry u v m P = ({x, y} : Finset V) := by
        rw [hP]
        ext z
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp
        · rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, hxy.symm⟩
          · exact Or.inr ⟨rfl, hxy⟩
      set C' := (C.erase x).erase y
      have hC'_card : C'.card < k := by
        rw [← hcard]
        have hy' : y ∈ C.erase x := Finset.mem_erase.mpr ⟨hxy, hyC⟩
        have h1 : (C.erase x).card < C.card := Finset.card_erase_lt_of_mem hx
        have h2 : C'.card < (C.erase x).card := Finset.card_erase_lt_of_mem hy'
        omega
      have hC'_even : ∀ x₀ : V,
          Even ((Finset.univ.filter fun z => mReach u v m x₀ z) ∩ C').card := by
        intro x₀
        set K₀ := Finset.univ.filter (fun z => mReach u v m x₀ z)
        by_cases hx0 : mReach u v m x₀ x
        · have hy0 : mReach u v m x₀ y := ReflTransGen.trans hx0 hreach
          have hsub : K₀ ∩ C' = ((K₀ ∩ C).erase x).erase y := by
            ext z; simp only [C', Finset.mem_inter, Finset.mem_erase]; tauto
          rw [hsub]
          have hx0K : x ∈ K₀ ∩ C := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩, hx⟩
          have hy0K : y ∈ (K₀ ∩ C).erase x := Finset.mem_erase.mpr ⟨hxy,
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩, hyC⟩⟩
          have hc1 : ((K₀ ∩ C).erase x).card + 1 = (K₀ ∩ C).card := Finset.card_erase_add_one hx0K
          have hc2 : (((K₀ ∩ C).erase x).erase y).card + 1 = ((K₀ ∩ C).erase x).card :=
            Finset.card_erase_add_one hy0K
          obtain ⟨r, hr⟩ := heven x₀
          have hr' : (K₀ ∩ C).card = r + r := hr
          refine ⟨r - 1, ?_⟩; omega
        · have hy0 : ¬ mReach u v m x₀ y := fun h => hx0 (ReflTransGen.trans h (mReach_symm u v m hreach))
          have heq : K₀ ∩ C' = K₀ ∩ C := by
            ext z
            simp only [C', K₀, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase]
            constructor
            · rintro ⟨hz, _, _, hzC⟩; exact ⟨hz, hzC⟩
            · rintro ⟨hz, hzC⟩
              exact ⟨hz, fun hzy => hy0 (hzy ▸ hz), fun hzx => hx0 (hzx ▸ hz), hzC⟩
          rw [heq]; exact heven x₀
      obtain ⟨S', hS'⟩ := ih C'.card hC'_card C' hC'_even rfl
      refine ⟨symmDiff P S', ?_⟩
      rw [subBdry_symmDiff, hPxy, hS']
      ext z
      simp only [C', Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      by_cases hzx : z = x <;> by_cases hzy : z = y
      · exact absurd (hzy.symm.trans hzx) hxy
      · simp [hzx, hx]
      · simp [hzy, hyC]
      · simp [hzx, hzy]

private lemma even_component_inter_currBdry {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (m : E → ℕ)
    [DecidableRel (mReach u v m)] (x₀ : V) :
    Even ((Finset.univ.filter fun x => mReach u v m x₀ x) ∩ currBdry u v m).card := by
  set K := Finset.univ.filter (fun x => mReach u v m x₀ x)
  have hsum_zero : ∑ x ∈ K, vertexDegMod2 u v m x = 0 := by
    unfold vertexDegMod2
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases hme : m e = 0
    · simp [hme]
    · let hp : LabEdge m := ⟨e, ⟨0, Nat.pos_of_ne_zero hme⟩⟩
      have huv : u e ∈ K ↔ v e ∈ K := by
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hu; exact ReflTransGen.tail hu ⟨hp, Or.inl ⟨rfl, rfl⟩⟩
        · intro hv; exact ReflTransGen.tail hv ⟨hp, Or.inr ⟨rfl, rfl⟩⟩
      rw [← Finset.mul_sum]
      have hinner : ∑ x ∈ K, ((if u e = x then (1 : ZMod 2) else 0) +
          (if v e = x then (1 : ZMod 2) else 0)) = 0 := by
        rw [Finset.sum_add_distrib]
        have h1 : (∑ x ∈ K, if u e = x then (1 : ZMod 2) else 0) = if u e ∈ K then 1 else 0 := by
          simp [Finset.sum_ite_eq]
        have h2 : (∑ x ∈ K, if v e = x then (1 : ZMod 2) else 0) = if v e ∈ K then 1 else 0 := by
          simp [Finset.sum_ite_eq]
        rw [h1, h2]
        by_cases hv : v e ∈ K
        · have hu : u e ∈ K := huv.mpr hv
          simp only [hu, hv, ↓reduceIte]; decide
        · have hu : u e ∉ K := fun h => hv (huv.mp h)
          simp [hu, hv]
      rw [hinner, mul_zero]
  have hcard_mod : ((K ∩ currBdry u v m).card : ZMod 2) = 0 := by
    have hval : ∀ x ∈ K, vertexDegMod2 u v m x = if x ∈ currBdry u v m then 1 else 0 := by
      intro x _
      simp only [currBdry, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_eq_zero_or_one (vertexDegMod2 u v m x) with h0 | h1
      · simp [h0]
      · simp [h1]
    have hsum : ∑ x ∈ K, vertexDegMod2 u v m x = ((K ∩ currBdry u v m).card : ZMod 2) := by
      have h1 : ∑ x ∈ K, vertexDegMod2 u v m x =
          ∑ x ∈ K, if x ∈ currBdry u v m then (1 : ZMod 2) else 0 := Finset.sum_congr rfl hval
      rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter]
    rw [← hsum, hsum_zero]
  exact ZMod.natCast_eq_zero_iff_even.mp hcard_mod

/-- Key combinatorial inequality on a fixed total multigraph `m` with `∂m = A ∪ B` (`A ∩ B = ∅`):
`0 ≤ splitCount m (A ∪ B) - splitCount m A ≤ ∑_{i ∈ A} ∑_{j ∈ B} splitCount m {i, j}`. -/
private lemma splitCount_cov_bound {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (m : E → ℕ)
    (A B : Finset V) (hAB : Disjoint A B) (hm : currBdry u v m = A ∪ B) :
    splitCount u v m A ≤ splitCount u v m (A ∪ B) ∧
    splitCount u v m (A ∪ B) - splitCount u v m A ≤
      ∑ i ∈ A, ∑ j ∈ B, splitCount u v m {i, j} := by
  classical
  have hAB_eq : splitCount u v m (A ∪ B) = splitCount u v m ∅ :=
    splitCount_eq_empty_of_exists u v m (A ∪ B) ⟨Finset.univ, by rw [subBdry_univ, hm]⟩
  by_cases hA : ∃ S₀ : Finset (LabEdge m), subBdry u v m S₀ = A
  · have hA_eq : splitCount u v m A = splitCount u v m ∅ :=
      splitCount_eq_empty_of_exists u v m A hA
    rw [hAB_eq, hA_eq, Nat.sub_self]
    exact ⟨le_rfl, Nat.zero_le _⟩
  · have hA_zero : splitCount u v m A = 0 := by
      unfold splitCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S _ hS; exact hA ⟨S, hS⟩
    rw [hA_zero, Nat.sub_zero, hAB_eq]
    refine ⟨Nat.zero_le _, ?_⟩
    have hnot_even : ¬ ∀ x₀ : V,
        Even ((Finset.univ.filter fun x => mReach u v m x₀ x) ∩ A).card :=
      fun hev => hA (exists_subBdry_of_even_components u v m A hev)
    push Not at hnot_even
    obtain ⟨x₀, hoddA⟩ := hnot_even
    set K := Finset.univ.filter (fun x => mReach u v m x₀ x)
    have hoddA' : Odd (K ∩ A).card := Nat.not_even_iff_odd.mp hoddA
    have hevAB : Even (K ∩ (A ∪ B)).card := by
      rw [← hm]; exact even_component_inter_currBdry u v m x₀
    have hdisjK : Disjoint (K ∩ A) (K ∩ B) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hAB
    have hunionK : K ∩ (A ∪ B) = (K ∩ A) ∪ (K ∩ B) := Finset.inter_union_distrib_left K A B
    have hcard_add : (K ∩ (A ∪ B)).card = (K ∩ A).card + (K ∩ B).card := by
      rw [hunionK, Finset.card_union_of_disjoint hdisjK]
    have hoddB : Odd (K ∩ B).card := by
      obtain ⟨r, hr⟩ := hevAB
      obtain ⟨s, hs⟩ := hoddA'
      exact ⟨r - s - 1, by omega⟩
    have hposA : 0 < (K ∩ A).card := by obtain ⟨s, hs⟩ := hoddA'; omega
    have hposB : 0 < (K ∩ B).card := by obtain ⟨s, hs⟩ := hoddB; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hposA
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hposB
    have hiK : mReach u v m x₀ i := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
    have hiA : i ∈ A := (Finset.mem_inter.mp hi).2
    have hjK : mReach u v m x₀ j := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
    have hjB : j ∈ B := (Finset.mem_inter.mp hj).2
    have hij_ne : i ≠ j := fun h => Finset.disjoint_left.mp hAB hiA (h ▸ hjB)
    have hij_reach : mReach u v m i j := ReflTransGen.trans (mReach_symm u v m hiK) hjK
    obtain ⟨P, hP⟩ := exists_path_subBdry u v m hij_reach
    have hPij : subBdry u v m P = ({i, j} : Finset V) := by
      rw [hP]
      ext z
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, hij_ne⟩
        · exact Or.inr ⟨rfl, hij_ne.symm⟩
    have hij_eq : splitCount u v m {i, j} = splitCount u v m ∅ :=
      splitCount_eq_empty_of_exists u v m {i, j} ⟨P, hPij⟩
    rw [← hij_eq]
    have hinner : splitCount u v m {i, j} ≤ ∑ j' ∈ B, splitCount u v m {i, j'} :=
      Finset.single_le_sum (f := fun j' => splitCount u v m {i, j'})
        (fun _ _ => Nat.zero_le _) hjB
    exact hinner.trans (Finset.single_le_sum
      (f := fun i' => ∑ j' ∈ B, splitCount u v m {i', j'})
      (fun _ _ => Nat.zero_le _) hiA)

/-! #### Grouping Double Currents by Total Multiplicity `m = n₁ + n₂` -/

private lemma card_subsets_with_subMult {E : Type*} [Fintype E] [DecidableEq E]
    (m n : E → ℕ) (_hle : ∀ e, n e ≤ m e) :
    ((Finset.univ : Finset (Finset (LabEdge m))).filter fun S => subMult m S = n).card =
      ∏ e : E, Nat.choose (m e) (n e) := by
  let fiber : (e : E) → Type _ := fun e =>
    { s : Finset (Fin (m e)) // s.card = n e }
  let toFiber : { S : Finset (LabEdge m) // subMult m S = n } → ((e : E) → fiber e) :=
    fun ⟨S, hS⟩ e =>
      ⟨(Finset.univ : Finset (Fin (m e))).filter fun k => (⟨e, k⟩ : LabEdge m) ∈ S, by
        have heq : ((Finset.univ : Finset (Fin (m e))).filter fun k => (⟨e, k⟩ : LabEdge m) ∈ S).card =
            subMult m S e := by
          unfold subMult
          refine Finset.card_bij (fun k _ => (⟨e, k⟩ : LabEdge m)) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            exact ⟨hk, trivial⟩
          · intro k₁ _ k₂ _ h; cases h; rfl
          · rintro ⟨e', k⟩ h
            simp only [Finset.mem_filter] at h
            rcases h with ⟨hmem, rfl⟩
            exact ⟨k, by simp [hmem], rfl⟩
        rw [heq, hS]⟩
  let fromFiber : ((e : E) → fiber e) → { S : Finset (LabEdge m) // subMult m S = n } :=
    fun f =>
      ⟨Finset.univ.filter fun p : LabEdge m => p.2 ∈ (f p.1).1, by
        ext e
        unfold subMult
        have heq : ((Finset.univ.filter fun p : LabEdge m => p.2 ∈ (f p.1).1).filter
            fun p => p.1 = e).card = (f e).1.card := by
          refine Finset.card_bij (fun p hp =>
              cast (congrArg (fun x => Fin (m x)) (Finset.mem_filter.mp hp).2) p.2) ?_ ?_ ?_
          · rintro ⟨e', k⟩ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
            rcases h with ⟨hk, rfl⟩
            simpa using hk
          · rintro ⟨e₁, k₁⟩ h₁ ⟨e₂, k₂⟩ h₂ heq
            have he₁ : e₁ = e := (Finset.mem_filter.mp h₁).2
            have he₂ : e₂ = e := (Finset.mem_filter.mp h₂).2
            subst he₁; subst he₂
            simp only [cast_eq] at heq
            subst heq; rfl
          · intro k hk
            exact ⟨⟨e, k⟩, by simp [hk], by simp⟩
        rw [heq, (f e).2]⟩
  have hbij : { S : Finset (LabEdge m) // subMult m S = n } ≃ ((e : E) → fiber e) :=
    { toFun := toFiber
      invFun := fromFiber
      left_inv := fun ⟨S, hS⟩ => by
        apply Subtype.ext; ext ⟨e, k⟩; simp [toFiber, fromFiber]
      right_inv := fun f => by
        ext e k; simp [toFiber, fromFiber] }
  have hcard1 : ((Finset.univ : Finset (Finset (LabEdge m))).filter fun S => subMult m S = n).card =
      Fintype.card { S : Finset (LabEdge m) // subMult m S = n } := by
    rw [Fintype.card_subtype]
  rw [hcard1, Fintype.card_congr hbij, Fintype.card_pi]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hpow : Fintype.card (fiber e) = (Finset.powersetCard (n e) (Finset.univ : Finset (Fin (m e)))).card := by
    rw [Fintype.card_subtype]
    congr 1; ext s; simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma currWeight_mul_split_identity {E : Type*} [Fintype E] [DecidableEq E]
    (β : E → ℝ) (n₁ n₂ : E → ℕ) :
    currWeight β n₁ * currWeight β n₂ =
      currWeight β (n₁ + n₂) * ∏ e : E, (Nat.choose (n₁ e + n₂ e) (n₁ e) : ℝ) := by
  unfold currWeight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [Pi.add_apply]
  have hch : (Nat.choose (n₁ e + n₂ e) (n₁ e) : ℝ) *
      ((n₁ e).factorial : ℝ) * ((n₂ e).factorial : ℝ) =
      (((n₁ e + n₂ e).factorial : ℕ) : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (n₁ e) (n₂ e))
    rw [Nat.add_sub_cancel_left] at hnat
    exact_mod_cast hnat
  have hf1 : ((n₁ e).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((n₂ e).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf12 : (((n₁ e + n₂ e).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [pow_add]
  field_simp [hf1, hf2, hf12]
  linear_combination (β e ^ n₁ e * β e ^ n₂ e) * hch.symm

private lemma splitCount_eq_sum_choose {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (m : E → ℕ) (C : Finset V) :
    splitCount u v m C =
      ∑ n₁ ∈ Fintype.piFinset (fun e => Finset.range (m e + 1)),
        if currBdry u v n₁ = C then ∏ e : E, Nat.choose (m e) (n₁ e) else 0 := by
  set box : Finset (E → ℕ) := Fintype.piFinset fun e => Finset.range (m e + 1)
  unfold splitCount
  have hpart : ((Finset.univ : Finset (Finset (LabEdge m))).filter fun S => subBdry u v m S = C).card =
      ∑ n₁ ∈ box, (((Finset.univ : Finset (Finset (LabEdge m))).filter
        fun S => subBdry u v m S = C).filter fun S => subMult m S = n₁).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext S
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hS
        refine ⟨subMult m S, Fintype.mem_piFinset.mpr fun e =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (subMult_le m S e)), hS, rfl⟩
      · rintro ⟨_, _, hS, _⟩; exact hS
    · intro n₁ _ n₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
  have hle : ∀ e, n₁ e ≤ m e := fun e =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hn₁ e))
  by_cases h1 : currBdry u v n₁ = C
  · simp only [h1, ↓reduceIte]
    rw [← card_subsets_with_subMult m n₁ hle]
    congr 1; ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨by change currBdry u v (subMult m S) = C; rw [h, h1], h⟩⟩
  · simp only [h1, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hmS
    have hS' : currBdry u v (subMult m S) = C := (Finset.mem_filter.mp hS).2
    rw [hmS] at hS'
    exact h1 hS'

/-- Finite-box total-current sum `S_C(M)` grouped by `m ∈ currBox M` with `∂m = symmDiff C D`. -/
private def splitBoxSum {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (β : E → ℝ) (totalBdry C : Finset V) (M : ℕ) : ℝ :=
  ∑ m ∈ currBox M,
    if currBdry u v m = totalBdry then
      ((2 : ℝ) ^ Fintype.card V) ^ 2 * currWeight β m * (splitCount u v m C : ℝ)
    else 0

/-- Exact finite-fiber evaluation of the double-current sum for a fixed total current `m`. -/
private lemma fiber_sum_eq_splitCount {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (β : E → ℝ) (C D : Finset V) (m : E → ℕ) :
    (∑ n₁ ∈ Fintype.piFinset (fun e => Finset.range (m e + 1)),
      (if currBdry u v n₁ = C then (2 : ℝ) ^ Fintype.card V * currWeight β n₁ else 0) *
      (if currBdry u v (fun e => m e - n₁ e) = D then
        (2 : ℝ) ^ Fintype.card V * currWeight β (fun e => m e - n₁ e) else 0)) =
    if currBdry u v m = symmDiff C D then
      ((2 : ℝ) ^ Fintype.card V) ^ 2 * currWeight β m * (splitCount u v m C : ℝ)
    else 0 := by
  set box : Finset (E → ℕ) := Fintype.piFinset fun e => Finset.range (m e + 1)
  have h1 : (∑ n₁ ∈ box,
      (if currBdry u v n₁ = C then (2 : ℝ) ^ Fintype.card V * currWeight β n₁ else 0) *
      (if currBdry u v (fun e => m e - n₁ e) = D then
        (2 : ℝ) ^ Fintype.card V * currWeight β (fun e => m e - n₁ e) else 0)) =
      ∑ n₁ ∈ box,
        if currBdry u v n₁ = C ∧ currBdry u v (fun e => m e - n₁ e) = D then
          ((2 : ℝ) ^ Fintype.card V) ^ 2 * currWeight β m *
            ∏ e : E, (Nat.choose (m e) (n₁ e) : ℝ)
        else 0 := by
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    have hle : ∀ e, n₁ e ≤ m e := fun e =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hn₁ e))
    have hadd : n₁ + (fun e => m e - n₁ e) = m := by ext e; exact Nat.add_sub_of_le (hle e)
    by_cases hC : currBdry u v n₁ = C <;> by_cases hD : currBdry u v (fun e => m e - n₁ e) = D
    · simp only [hC, hD, and_self, ↓reduceIte]
      have hw := currWeight_mul_split_identity β n₁ (fun e => m e - n₁ e)
      rw [hadd] at hw
      have hch : (∏ e : E, (Nat.choose (n₁ e + (m e - n₁ e)) (n₁ e) : ℝ)) =
          ∏ e : E, (Nat.choose (m e) (n₁ e) : ℝ) :=
        Finset.prod_congr rfl fun e _ => by rw [Nat.add_sub_of_le (hle e)]
      rw [hch] at hw
      calc (2 : ℝ) ^ Fintype.card V * currWeight β n₁ *
            ((2 : ℝ) ^ Fintype.card V * currWeight β (fun e => m e - n₁ e))
          = ((2 : ℝ) ^ Fintype.card V) ^ 2 * (currWeight β n₁ * currWeight β (fun e => m e - n₁ e)) := by ring
        _ = ((2 : ℝ) ^ Fintype.card V) ^ 2 * currWeight β m * ∏ e : E, (Nat.choose (m e) (n₁ e) : ℝ) := by
            rw [hw]; ring
    · simp [hC, hD]
    · simp [hC, hD]
    · simp [hC, hD]
  rw [h1]
  by_cases hmCD : currBdry u v m = symmDiff C D
  · simp only [hmCD, ↓reduceIte]
    rw [splitCount_eq_sum_choose u v m C]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    have hle : ∀ e, n₁ e ≤ m e := fun e =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hn₁ e))
    have hadd : n₁ + (fun e => m e - n₁ e) = m := by ext e; exact Nat.add_sub_of_le (hle e)
    by_cases hC : currBdry u v n₁ = C
    · have hD : currBdry u v (fun e => m e - n₁ e) = D := by
        have hbd := currBdry_add u v n₁ (fun e => m e - n₁ e)
        rw [hadd, hmCD, hC] at hbd
        calc currBdry u v (fun e => m e - n₁ e)
            = symmDiff C (symmDiff C (currBdry u v (fun e => m e - n₁ e))) := by
              rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff]
          _ = symmDiff C (symmDiff C D) := by rw [← hbd]
          _ = D := by rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff]
      simp [hC, hD]
    · simp [hC]
  · simp only [hmCD, ↓reduceIte]
    refine Finset.sum_eq_zero fun n₁ hn₁ => ?_
    have hle : ∀ e, n₁ e ≤ m e := fun e =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hn₁ e))
    have hadd : n₁ + (fun e => m e - n₁ e) = m := by ext e; exact Nat.add_sub_of_le (hle e)
    split_ifs with h
    · exfalso
      have hbd := currBdry_add u v n₁ (fun e => m e - n₁ e)
      rw [hadd, h.1, h.2] at hbd
      exact hmCD hbd
    · rfl

/-- Squeeze convergence of the finite-box multigraph sum `splitBoxSum`:
for every `N`, `splitBoxSum (symmDiff C D) C N ≤ isingZTrunc C N * isingZTrunc D N ≤ splitBoxSum (symmDiff C D) C (2 * N)`,
so `splitBoxSum (symmDiff C D) C M → isingZ C * isingZ D` as `M → ∞`. -/
private lemma tendsto_splitBoxSum {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (β : E → ℝ) (hβ : ∀ e, 0 ≤ β e)
    (C D : Finset V) :
    Filter.Tendsto (splitBoxSum u v β (symmDiff C D) C) Filter.atTop
      (nhds (isingZ u v β C * isingZ u v β D)) := by
  let term : (E → ℕ) × (E → ℕ) → ℝ := fun p =>
    (if currBdry u v p.1 = C then (2 : ℝ) ^ Fintype.card V * currWeight β p.1 else 0) *
    (if currBdry u v p.2 = D then (2 : ℝ) ^ Fintype.card V * currWeight β p.2 else 0)
  have hterm_nn : ∀ p, 0 ≤ term p := fun p => by
    dsimp only [term]
    refine mul_nonneg ?_ ?_
    · split_ifs
      · exact mul_nonneg (pow_nonneg (by norm_num) _) (currWeight_nonneg β hβ p.1)
      · exact le_rfl
    · split_ifs
      · exact mul_nonneg (pow_nonneg (by norm_num) _) (currWeight_nonneg β hβ p.2)
      · exact le_rfl
  -- For any `M`, `splitBoxSum M` equals the sum of `term` over `pairBox M := { (n₁, n₂) | n₁ + n₂ ∈ currBox M }`
  let pairEmb (m : E → ℕ) : (E → ℕ) ↪ (E → ℕ) × (E → ℕ) :=
    ⟨fun n₁ => (n₁, fun e => m e - n₁ e), fun a b h => congrArg Prod.fst h⟩
  let pairBox (M : ℕ) : Finset ((E → ℕ) × (E → ℕ)) :=
    (currBox M).biUnion fun m =>
      (Fintype.piFinset fun e => Finset.range (m e + 1)).map (pairEmb m)
  have hsplit_eq : ∀ M : ℕ, splitBoxSum u v β (symmDiff C D) C M = ∑ p ∈ pairBox M, term p := by
    intro M
    unfold pairBox
    rw [Finset.sum_biUnion]
    · unfold splitBoxSum
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_map]
      exact (fiber_sum_eq_splitCount u v β C D m).symm
    · intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_map.mp hp1
      obtain ⟨n₂, hn₂, hEq⟩ := Finset.mem_map.mp hp2
      have hfst : n₂ = n₁ := congrArg Prod.fst hEq
      have hsnd : (fun e => m₂ e - n₂ e) = (fun e => m₁ e - n₁ e) := congrArg Prod.snd hEq
      apply hne; ext e
      have hle1 : n₁ e ≤ m₁ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hn₁ e))
      have hle2 : n₂ e ≤ m₂ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hn₂ e))
      have he : m₂ e - n₂ e = m₁ e - n₁ e := congrFun hsnd e
      have hn : n₂ e = n₁ e := congrFun hfst e
      omega
  have hprod_eq : ∀ N : ℕ,
      isingZTrunc u v β C N * isingZTrunc u v β D N =
        ∑ p ∈ (currBox N) ×ˢ (currBox N), term p := by
    intro N
    unfold isingZTrunc
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  -- Key inclusions: `pairBox N ⊆ currBox N ×ˢ currBox N ⊆ pairBox (2 * N)`
  have hsub_le : ∀ N : ℕ, pairBox N ⊆ (currBox N) ×ˢ (currBox N) := by
    intro N p hp
    obtain ⟨m, hm, hp'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_map.mp hp'
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun e => ?_,
      Fintype.mem_piFinset.mpr fun e => ?_⟩
    · have hmN : m e ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hm e))
      have hle : n₁ e ≤ m e := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hn₁ e))
      exact Finset.mem_range.mpr (show n₁ e < N + 1 by omega)
    · have hmN : m e ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hm e))
      exact Finset.mem_range.mpr (show m e - n₁ e < N + 1 by omega)
  have hsub_ge : ∀ N : ℕ, (currBox N) ×ˢ (currBox N) ⊆ pairBox (2 * N) := by
    intro N ⟨n₁, n₂⟩ hp
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_product.mp hp
    refine Finset.mem_biUnion.mpr ⟨n₁ + n₂, Fintype.mem_piFinset.mpr fun e => ?_, ?_⟩
    · have h1 : n₁ e ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hn₁ e))
      have h2 : n₂ e ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hn₂ e))
      exact Finset.mem_range.mpr (by simp only [Pi.add_apply]; omega)
    · refine Finset.mem_map.mpr ⟨n₁, Fintype.mem_piFinset.mpr fun e =>
        Finset.mem_range.mpr (by simp only [Pi.add_apply]; omega), ?_⟩
      apply Prod.ext
      · rfl
      · ext e; simp only [pairEmb, Function.Embedding.coeFn_mk, Pi.add_apply]; omega
  -- Monotonicity of `splitBoxSum` in `M`
  have hmono : Monotone (splitBoxSum u v β (symmDiff C D) C) := by
    intro M₁ M₂ hM
    rw [hsplit_eq M₁, hsplit_eq M₂]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hterm_nn p)
    intro p hp
    obtain ⟨m, hm, hp'⟩ := Finset.mem_biUnion.mp hp
    refine Finset.mem_biUnion.mpr ⟨m, Fintype.mem_piFinset.mpr fun e => ?_, hp'⟩
    have h1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hm e)
    exact Finset.mem_range.mpr (by omega)
  -- Squeeze: `isingZTrunc C (M / 2) * isingZTrunc D (M / 2) ≤ splitBoxSum M ≤ isingZTrunc C M * isingZTrunc D M`
  have hlo : ∀ M : ℕ,
      isingZTrunc u v β C (M / 2) * isingZTrunc u v β D (M / 2) ≤
        splitBoxSum u v β (symmDiff C D) C M := by
    intro M
    calc isingZTrunc u v β C (M / 2) * isingZTrunc u v β D (M / 2)
        = ∑ p ∈ currBox (M / 2) ×ˢ currBox (M / 2), term p := hprod_eq (M / 2)
      _ ≤ ∑ p ∈ pairBox (2 * (M / 2)), term p :=
          Finset.sum_le_sum_of_subset_of_nonneg (hsub_ge (M / 2)) (fun p _ _ => hterm_nn p)
      _ = splitBoxSum u v β (symmDiff C D) C (2 * (M / 2)) := (hsplit_eq _).symm
      _ ≤ splitBoxSum u v β (symmDiff C D) C M := hmono (by omega)
  have hhi : ∀ M : ℕ,
      splitBoxSum u v β (symmDiff C D) C M ≤
        isingZTrunc u v β C M * isingZTrunc u v β D M := by
    intro M
    rw [hsplit_eq M, hprod_eq M]
    exact Finset.sum_le_sum_of_subset_of_nonneg (hsub_le M) (fun p _ _ => hterm_nn p)
  have hlim : Filter.Tendsto (fun N => isingZTrunc u v β C N * isingZTrunc u v β D N)
      Filter.atTop (nhds (isingZ u v β C * isingZ u v β D)) :=
    (tendsto_isingZTrunc u v β C).mul (tendsto_isingZTrunc u v β D)
  have hdiv2 : Filter.Tendsto (fun M : ℕ => M / 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b; refine ⟨2 * b, fun n hn => by omega⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim.comp hdiv2) hlim hlo hhi

/-! #### Main Theorem: Finite-Graph Random-Current Switching Eq. (2.2) -/

/-- **Section 2.1, Eq. (2.2) (Unconditional on Any Finite Zero-Field Ising Ferromagnet):**
For any finite graph `(V, E, u, v)` with nonnegative couplings `β : E → ℝ` (`0 ≤ β e`)
and any two disjoint vertex sets `A, B ⊆ V` (in particular any disjoint even sets),
```
  0 ≤ Cov(σ_A, σ_B) ≤ ∑_{i ∈ A} ∑_{j ∈ B} ⟨σ_i σ_j⟩ ⟨σ_{A \ {i}} σ_{B \ {j}}⟩.
``` -/
theorem sec2_random_current_switching_eq22
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (β : E → ℝ) (hβ : ∀ e, 0 ≤ β e)
    (A B : Finset V) (hAB : Disjoint A B) :
    0 ≤ isingCov u v β A B ∧
    isingCov u v β A B ≤
      ∑ i ∈ A, ∑ j ∈ B,
        isingExpect u v β {i, j} * isingExpect u v β ((A.erase i) ∪ (B.erase j)) := by
  have hZ0_pos : 0 < isingZ u v β ∅ := isingZ_empty_pos u v β
  have hZ0_sq_pos : 0 < isingZ u v β ∅ ^ 2 := sq_pos_of_pos hZ0_pos
  have hAB_sd : symmDiff (A ∪ B) ∅ = A ∪ B := by simp [← Finset.bot_eq_empty]
  have hAB_sd' : symmDiff A B = A ∪ B := by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_union]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact Or.inl h; exact Or.inr h]
    · rintro (h | h)
      · exact Or.inl ⟨h, Finset.disjoint_left.mp hAB h⟩
      · exact Or.inr ⟨h, Finset.disjoint_right.mp hAB h⟩
  have h_top : Filter.Tendsto (splitBoxSum u v β (A ∪ B) (A ∪ B)) Filter.atTop
      (nhds (isingZ u v β (A ∪ B) * isingZ u v β ∅)) := by
    simpa [hAB_sd] using tendsto_splitBoxSum u v β hβ (A ∪ B) ∅
  have h_sub : Filter.Tendsto (splitBoxSum u v β (A ∪ B) A) Filter.atTop
      (nhds (isingZ u v β A * isingZ u v β B)) := by
    simpa [hAB_sd'] using tendsto_splitBoxSum u v β hβ A B
  have h_diff := h_top.sub h_sub
  have h_ij : ∀ i ∈ A, ∀ j ∈ B,
      Filter.Tendsto (splitBoxSum u v β (A ∪ B) {i, j}) Filter.atTop
        (nhds (isingZ u v β {i, j} * isingZ u v β ((A.erase i) ∪ (B.erase j)))) := by
    intro i hi j hj
    have hij_ne : i ≠ j := fun h => Finset.disjoint_left.mp hAB hi (h ▸ hj)
    have hnotB : i ∉ B := Finset.disjoint_left.mp hAB hi
    have hnotA : j ∉ A := Finset.disjoint_right.mp hAB hj
    have hsd : symmDiff ({i, j} : Finset V) ((A.erase i) ∪ (B.erase j)) = A ∪ B := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_union, Finset.mem_erase]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hij_ne, hnotB]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hij_ne.symm, hnotA]
        · simp [hxi, hxj]
    simpa [hsd] using tendsto_splitBoxSum u v β hβ {i, j} ((A.erase i) ∪ (B.erase j))
  have h_rhs : Filter.Tendsto (fun M => ∑ i ∈ A, ∑ j ∈ B, splitBoxSum u v β (A ∪ B) {i, j} M)
      Filter.atTop
      (nhds (∑ i ∈ A, ∑ j ∈ B, isingZ u v β {i, j} * isingZ u v β ((A.erase i) ∪ (B.erase j)))) :=
    tendsto_finsetSum A fun i hi => tendsto_finsetSum B fun j hj => h_ij i hi j hj
  -- Pointwise finite-box lower and upper bounds for every `M : ℕ`
  have hbox_nn : ∀ M : ℕ, 0 ≤ splitBoxSum u v β (A ∪ B) (A ∪ B) M - splitBoxSum u v β (A ∪ B) A M := by
    intro M
    unfold splitBoxSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun m _ => ?_
    by_cases hm : currBdry u v m = A ∪ B
    · simp only [hm, ↓reduceIte]
      have h1 : (splitCount u v m A : ℝ) ≤ (splitCount u v m (A ∪ B) : ℝ) :=
        Nat.cast_le.mpr (splitCount_cov_bound u v m A B hAB hm).1
      have hw : 0 ≤ ((2 : ℝ) ^ Fintype.card V) ^ 2 * currWeight β m :=
        mul_nonneg (sq_nonneg _) (currWeight_nonneg β hβ m)
      nlinarith
    · simp [hm]
  have hbox_le : ∀ M : ℕ,
      splitBoxSum u v β (A ∪ B) (A ∪ B) M - splitBoxSum u v β (A ∪ B) A M ≤
        ∑ i ∈ A, ∑ j ∈ B, splitBoxSum u v β (A ∪ B) {i, j} M := by
    intro M
    unfold splitBoxSum
    rw [← Finset.sum_sub_distrib]
    have hrhs_swap : (∑ i ∈ A, ∑ j ∈ B, ∑ m ∈ currBox M,
        if currBdry u v m = A ∪ B then
          ((2 : ℝ) ^ Fintype.card V) ^ 2 * currWeight β m * (splitCount u v m {i, j} : ℝ)
        else 0) =
        ∑ m ∈ currBox M,
          if currBdry u v m = A ∪ B then
            ((2 : ℝ) ^ Fintype.card V) ^ 2 * currWeight β m *
              ((∑ i ∈ A, ∑ j ∈ B, splitCount u v m {i, j} : ℕ) : ℝ)
          else 0 := by
      have hswap1 : ∀ i ∈ A, (∑ j ∈ B, ∑ m ∈ currBox M,
          if currBdry u v m = A ∪ B then
            ((2 : ℝ) ^ Fintype.card V) ^ 2 * currWeight β m * (splitCount u v m {i, j} : ℝ)
          else 0) =
          ∑ m ∈ currBox M, ∑ j ∈ B,
            if currBdry u v m = A ∪ B then
              ((2 : ℝ) ^ Fintype.card V) ^ 2 * currWeight β m * (splitCount u v m {i, j} : ℝ)
            else 0 := fun i _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : currBdry u v m = A ∪ B
      · simp only [hm, ↓reduceIte, Nat.cast_sum, Finset.mul_sum]
      · simp [hm]
    rw [hrhs_swap]
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hm : currBdry u v m = A ∪ B
    · simp only [hm, ↓reduceIte]
      have ⟨h1, h2⟩ := splitCount_cov_bound u v m A B hAB hm
      have hdiff_nat : (splitCount u v m (A ∪ B) : ℝ) - (splitCount u v m A : ℝ) =
          ((splitCount u v m (A ∪ B) - splitCount u v m A : ℕ) : ℝ) :=
        (Nat.cast_sub h1).symm
      have h2r : ((splitCount u v m (A ∪ B) - splitCount u v m A : ℕ) : ℝ) ≤
          ((∑ i ∈ A, ∑ j ∈ B, splitCount u v m {i, j} : ℕ) : ℝ) := Nat.cast_le.mpr h2
      have hw : 0 ≤ ((2 : ℝ) ^ Fintype.card V) ^ 2 * currWeight β m :=
        mul_nonneg (sq_nonneg _) (currWeight_nonneg β hβ m)
      nlinarith
    · simp [hm]
  have h_unnorm_nonneg : 0 ≤ isingZ u v β (A ∪ B) * isingZ u v β ∅ - isingZ u v β A * isingZ u v β B :=
    ge_of_tendsto h_diff (Filter.Eventually.of_forall hbox_nn)
  have h_unnorm_le :
      isingZ u v β (A ∪ B) * isingZ u v β ∅ - isingZ u v β A * isingZ u v β B ≤
        ∑ i ∈ A, ∑ j ∈ B, isingZ u v β {i, j} * isingZ u v β ((A.erase i) ∪ (B.erase j)) :=
    le_of_tendsto_of_tendsto h_diff h_rhs (Filter.Eventually.of_forall hbox_le)
  -- Divide by `Z_∅² > 0`
  have hcov_eq : isingCov u v β A B =
      (isingZ u v β (A ∪ B) * isingZ u v β ∅ - isingZ u v β A * isingZ u v β B) /
        isingZ u v β ∅ ^ 2 := by
    unfold isingCov isingExpect
    field_simp [ne_of_gt hZ0_pos]
  have hrhs_eq :
      (∑ i ∈ A, ∑ j ∈ B,
        isingExpect u v β {i, j} * isingExpect u v β ((A.erase i) ∪ (B.erase j))) =
      (∑ i ∈ A, ∑ j ∈ B, isingZ u v β {i, j} * isingZ u v β ((A.erase i) ∪ (B.erase j))) /
        isingZ u v β ∅ ^ 2 := by
    unfold isingExpect
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hcov_eq, hrhs_eq]
  exact ⟨div_nonneg h_unnorm_nonneg (le_of_lt hZ0_sq_pos),
    div_le_div_of_nonneg_right h_unnorm_le (le_of_lt hZ0_sq_pos)⟩

end

end IsingNontrivialScattering.Proofs
