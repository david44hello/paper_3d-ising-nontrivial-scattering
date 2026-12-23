-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ### Section 2.2–2.3: Twisted-Seam Ratio, Binomial Filter Concentration, and Heat-Trace Rank Bound

We prove three core unconditional theorems of Sections 2.2–2.3:
1. **Twisted-seam Perron ratio & Eq. (2.3) trace doubling (`sec2_twisted_seam_ratio_bound`):**
   From `|a^L A(L) - 1| ≤ δ`, `|a^{2L} A(2L) - 1| ≤ δ` with `1 ≤ A(2L) ≤ A(L)` (`0 < δ < 1/2`),
   deduces `a^L ≥ (1 - δ)/(1 + δ)` and `0 ≤ A(L) - 1 ≤ (3 δ + δ²) / (1 - δ)`; and from a
   nonnegative nonvacuum spectrum `A(s) = 1 + ∑_i μ_i^s`, deduces `ℓ^p` power-sum decay
   `A(s) - 1 ≤ (A(L) - 1)^{s / L}` for every real `s ≥ L`.
2. **Binomial filter concentration & dyadic recursion (`binomFilter_hoeffding_lower`,
   `binomFilter_hoeffding_upper`, `sec2_dyadic_absorb_additive`):**
   For `binomFilter D j0 x` (defined in `Defs/Core.lean`), proves:
   - `0 ≤ binomFilter D j0 x ≤ 1` on `[0, 1]`,
   - exact polynomial expansion `∑_{t ∈ [j0, D]} c_t x^t` with `ℓ¹` coefficient norm `∑ |c_t| ≤ 3^D`,
   - Hoeffding lower tail `1 - binomFilter D j0 x ≤ exp(-2 D (x - j0/D)²)` for `j0/D ≤ x ≤ 1`,
   - Hoeffding upper tail `binomFilter D j0 x ≤ exp(-2 D (j0/D - x)²)` for `0 ≤ x ≤ j0/D`,
   - `L`-successes reserved upper tail `binomFilter D j0 x ≤ D^L x^L exp(-2(D - L)((j0 - L)/(D - L) - x)²)`
     for `L ≤ j0 ≤ D`, `L < D`, `0 ≤ x ≤ (j0 - L)/(D - L)`,
   - and the dyadic odd-state recursion step feeding `sec2_dyadic_count_and_sampling`.
3. **Exact Zenodo 25438636 p. 14 / Section 2.3 heat-trace rank lower bound (`sec2_odd_sampling_trace_rank`):**
   For any finite-dimensional column map `A : Matrix (Fin M) (Fin N) ℂ`, Hermitian Gram matrix
   `G = Aᴴ * A`, spectral subset `L : Finset (Fin M)` of low-energy modes, and heat weights
   `0 ≤ μ_k ≤ 1` with `μ_k ≤ β` for `k ∉ L` (`D = Aᴴ * diag(μ) * A`), proves unconditionally:
   `((L.card : ℝ)) ≥ (D.trace).re - β * (G.trace).re - ∑ i : Fin N, |hHerm.eigenvalues i|`
   where `hHerm : (G - 1).IsHermitian` (requiring no lower bound `G ≥ c I`). -/

/-! #### Part 1: Section 2.2 Twisted-Seam Ratio and Spectral Power-Sum Decay -/

/-- **Section 2.2 (Twisted-Seam Perron Ratio Bound):**
From `|a^L A(L) - 1| ≤ δ`, `|a^{2L} A(2L) - 1| ≤ δ` with `1 ≤ A(2L) ≤ A(L)` and `0 ≤ δ < 1`,
deduces `a^L ≥ (1 - δ) / (1 + δ)` and `0 ≤ A(L) - 1 ≤ (3 δ + δ²) / (1 - δ)`. -/
theorem sec2_twisted_seam_ratio_bound
    (aL AL A2L δ : ℝ)
    (haL : 0 < aL) (hA2L_ge : 1 ≤ A2L) (hA_mono : A2L ≤ AL)
    (hδ_nn : 0 ≤ δ) (hδ_lt : δ < 1)
    (h1 : |aL * AL - 1| ≤ δ)
    (h2 : |aL ^ 2 * A2L - 1| ≤ δ) :
    (1 - δ) / (1 + δ) ≤ aL ∧
    0 ≤ AL - 1 ∧
    AL - 1 ≤ (3 * δ + δ ^ 2) / (1 - δ) := by
  have h1_ub : aL * AL ≤ 1 + δ := by linarith [(abs_le.mp h1).2]
  have h2_lb : 1 - δ ≤ aL ^ 2 * A2L := by linarith [(abs_le.mp h2).1]
  have h1p : 0 < 1 + δ := by linarith
  have h1m : 0 < 1 - δ := by linarith
  have hAL_pos : 0 < AL := by linarith
  have haL_lb : (1 - δ) / (1 + δ) ≤ aL := by
    rw [div_le_iff₀ h1p]
    have hmul : aL * (aL * AL) ≥ aL ^ 2 * A2L := by
      have : aL * (aL * AL) = aL ^ 2 * AL := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hA_mono (sq_nonneg aL)
    have hstep : aL * (1 + δ) ≥ aL * (aL * AL) :=
      mul_le_mul_of_nonneg_left h1_ub (le_of_lt haL)
    linarith
  have hAL_ub : AL ≤ (1 + δ) ^ 2 / (1 - δ) := by
    have hprod : ((1 - δ) / (1 + δ)) * AL ≤ aL * AL :=
      mul_le_mul_of_nonneg_right haL_lb (le_of_lt hAL_pos)
    have hstep : ((1 - δ) / (1 + δ)) * AL ≤ 1 + δ := le_trans hprod h1_ub
    have hmul : (1 - δ) * AL ≤ (1 + δ) ^ 2 := by
      have h' := mul_le_mul_of_nonneg_left hstep (le_of_lt h1p)
      have hlhs : (1 + δ) * ((1 - δ) / (1 + δ) * AL) = (1 - δ) * AL := by
        field_simp [ne_of_gt h1p]
      rw [hlhs] at h'
      nlinarith
    exact (le_div_iff₀ h1m).mpr (by linarith)
  refine ⟨haL_lb, by linarith, ?_⟩
  have hsub : (1 + δ) ^ 2 / (1 - δ) - 1 = (3 * δ + δ ^ 2) / (1 - δ) := by
    field_simp [ne_of_gt h1m]; ring
  linarith

/-- **Section 2.2 (Spectral Power-Sum Monotonicity):**
For any finite family of nonnegative nonvacuum eigenvalues `μ : Fin N → ℝ` (`0 ≤ μ i`) and
real exponent `p ≥ 1` (`p = s / L`), `(∑ i, (μ i)^p) ≤ (∑ i, μ i)^p`. -/
theorem sec2_spectral_power_sum_le
    {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i) (p : ℝ) (hp : 1 ≤ p) :
    (∑ i : Fin N, x i ^ p) ≤ (∑ i : Fin N, x i) ^ p := by
  set S := ∑ i : Fin N, x i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => hx i
  by_cases hS0 : S = 0
  · have hx0 : ∀ i : Fin N, x i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hx j).mp hS0 i (Finset.mem_univ i)
      exact this
    have hp0 : p ≠ 0 := by linarith
    simp [S, hS0, hx0, Real.zero_rpow hp0]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hdiv : ∀ i : Fin N, (x i / S) ^ p ≤ x i / S := by
      intro i
      have h0 : 0 ≤ x i / S := div_nonneg (hx i) (le_of_lt hS_pos)
      have h1 : x i / S ≤ 1 := (div_le_one hS_pos).mpr
        (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i))
      exact Real.rpow_le_self_of_le_one h0 h1 hp
    have hsum_le : (∑ i : Fin N, (x i / S) ^ p) ≤ 1 := by
      calc (∑ i : Fin N, (x i / S) ^ p)
          ≤ ∑ i : Fin N, (x i / S) := Finset.sum_le_sum fun i _ => hdiv i
        _ = (∑ i : Fin N, x i) / S := by rw [← Finset.sum_div]
        _ = 1 := div_self (ne_of_gt hS_pos)
    have hrew : (∑ i : Fin N, (x i / S) ^ p) = (∑ i : Fin N, x i ^ p) / S ^ p := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Real.div_rpow (hx i) hS_nn p
    rw [hrew, div_le_one (Real.rpow_pos_of_pos hS_pos p)] at hsum_le
    exact hsum_le

/-! #### Part 2: Section 2.3 Binomial Filter Concentration & Dyadic Odd-State Recursion -/

/-- Basic `[0, 1]` range of `binomFilter D j0 x` for `x ∈ [0, 1]`. -/
theorem binomFilter_mem_Icc (D j0 : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ binomFilter D j0 x ∧ binomFilter D j0 x ≤ 1 := by
  unfold binomFilter
  have hterm_nn : ∀ j : ℕ, 0 ≤ (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j) := fun j =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 j)) (pow_nonneg (by linarith) _)
  refine ⟨Finset.sum_nonneg fun j _ => hterm_nn j, ?_⟩
  have hsub : Finset.Icc j0 D ⊆ Finset.range (D + 1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  calc ∑ j ∈ Finset.Icc j0 D, (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j)
      ≤ ∑ j ∈ Finset.range (D + 1), (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hterm_nn j
    _ = (x + (1 - x)) ^ D := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = 1 := by ring_nf

/-- Exact polynomial expansion of `binomFilter D j0 x` with degrees in `[j0, D]` and
`ℓ¹` coefficient norm at most `3^D` (Section 2.3). -/
theorem binomFilter_poly_l1_bound (D j0 : ℕ) :
    ∃ c : ℕ → ℝ,
      (∀ x : ℝ, binomFilter D j0 x = ∑ t ∈ Finset.Icc j0 D, c t * x ^ t) ∧
      (∑ t ∈ Finset.Icc j0 D, |c t|) ≤ (3 : ℝ) ^ D := by
  let c : ℕ → ℝ := fun t =>
    ∑ j ∈ Finset.Icc j0 t,
      (Nat.choose D j : ℝ) * (Nat.choose (D - j) (t - j) : ℝ) * (-1 : ℝ) ^ (t - j)
  refine ⟨c, ?_, ?_⟩
  · intro x
    unfold binomFilter
    have hexp : ∀ j ∈ Finset.Icc j0 D,
        (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j) =
        ∑ t ∈ Finset.Icc j D,
          ((Nat.choose D j : ℝ) * (Nat.choose (D - j) (t - j) : ℝ) * (-1 : ℝ) ^ (t - j)) * x ^ t := by
      intro j hj
      have hjD : j ≤ D := (Finset.mem_Icc.mp hj).2
      have hpow : (1 - x) ^ (D - j) =
          ∑ r ∈ Finset.range (D - j + 1), (Nat.choose (D - j) r : ℝ) * (-1 : ℝ) ^ r * x ^ r := by
        have h1 : (1 - x) ^ (D - j) = ((-x) + 1) ^ (D - j) := by ring
        rw [h1, add_pow]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hneg : (-x) ^ r = (-1 : ℝ) ^ r * x ^ r := by rw [← mul_pow]; ring_nf
        rw [one_pow, mul_one, hneg]; ring
      rw [hpow, Finset.mul_sum]
      refine Finset.sum_bij (fun r _ => j + r) ?_ ?_ ?_ ?_
      · intro r hr
        have hr' : r ≤ D - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact Finset.mem_Icc.mpr ⟨Nat.le_add_right j r, by omega⟩
      · intro r₁ _ r₂ _ h; omega
      · intro t ht
        have ⟨hjt, htD⟩ := Finset.mem_Icc.mp ht
        refine ⟨t - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r _
        have hsub : j + r - j = r := Nat.add_sub_cancel_left j r
        rw [hsub, pow_add]; ring
    rw [Finset.sum_congr rfl hexp]
    -- Swap sums over `j ∈ [j0, D]` and `t ∈ [j, D]` into `t ∈ [j0, D]` and `j ∈ [j0, t]`
    let g : ℕ → ℕ → ℝ := fun j t =>
      ((Nat.choose D j : ℝ) * (Nat.choose (D - j) (t - j) : ℝ) * (-1 : ℝ) ^ (t - j)) * x ^ t
    have hswap : (∑ j ∈ Finset.Icc j0 D, ∑ t ∈ Finset.Icc j D, g j t) =
        ∑ t ∈ Finset.Icc j0 D, ∑ j ∈ Finset.Icc j0 t, g j t := by
      have h1 : ∀ j ∈ Finset.Icc j0 D,
          (∑ t ∈ Finset.Icc j D, g j t) =
          ∑ t ∈ Finset.Icc j0 D, if j ≤ t then g j t else 0 := by
        intro j hj
        rw [← Finset.sum_filter]
        congr 1; ext t; simp only [Finset.mem_Icc, Finset.mem_filter]
        have hj0 := (Finset.mem_Icc.mp hj).1
        omega
      have h2 : ∀ t ∈ Finset.Icc j0 D,
          (∑ j ∈ Finset.Icc j0 t, g j t) =
          ∑ j ∈ Finset.Icc j0 D, if j ≤ t then g j t else 0 := by
        intro t ht
        rw [← Finset.sum_filter]
        congr 1; ext j; simp only [Finset.mem_Icc, Finset.mem_filter]
        have htD := (Finset.mem_Icc.mp ht).2
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun t ht => (h2 t ht).symm
    rw [hswap]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [c, g, Finset.sum_mul]
  · -- `∑_{t ∈ [j0, D]} |c t| ≤ ∑_{j=0}^D C(D,j) 2^{D-j} = 3^D`
    have htri : ∀ t ∈ Finset.Icc j0 D, |c t| ≤
        ∑ j ∈ Finset.Icc j0 t, (Nat.choose D j : ℝ) * (Nat.choose (D - j) (t - j) : ℝ) := by
      intro t _
      calc |c t| ≤ ∑ j ∈ Finset.Icc j0 t,
            |(Nat.choose D j : ℝ) * (Nat.choose (D - j) (t - j) : ℝ) * (-1 : ℝ) ^ (t - j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.Icc j0 t, (Nat.choose D j : ℝ) * (Nat.choose (D - j) (t - j) : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
              abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    have hswap : (∑ t ∈ Finset.Icc j0 D,
        ∑ j ∈ Finset.Icc j0 t, (Nat.choose D j : ℝ) * (Nat.choose (D - j) (t - j) : ℝ)) =
        ∑ j ∈ Finset.Icc j0 D,
          ∑ t ∈ Finset.Icc j D, (Nat.choose D j : ℝ) * (Nat.choose (D - j) (t - j) : ℝ) := by
      have h1 : ∀ t ∈ Finset.Icc j0 D,
          (∑ j ∈ Finset.Icc j0 t, (Nat.choose D j : ℝ) * (Nat.choose (D - j) (t - j) : ℝ)) =
          ∑ j ∈ Finset.Icc j0 D, if j ≤ t then (Nat.choose D j : ℝ) * (Nat.choose (D - j) (t - j) : ℝ) else 0 := by
        intro t ht; rw [← Finset.sum_filter]; congr 1; ext j
        simp only [Finset.mem_Icc, Finset.mem_filter]; have := (Finset.mem_Icc.mp ht).2; omega
      have h2 : ∀ j ∈ Finset.Icc j0 D,
          (∑ t ∈ Finset.Icc j D, (Nat.choose D j : ℝ) * (Nat.choose (D - j) (t - j) : ℝ)) =
          ∑ t ∈ Finset.Icc j0 D, if j ≤ t then (Nat.choose D j : ℝ) * (Nat.choose (D - j) (t - j) : ℝ) else 0 := by
        intro j hj; rw [← Finset.sum_filter]; congr 1; ext t
        simp only [Finset.mem_Icc, Finset.mem_filter]; have := (Finset.mem_Icc.mp hj).1; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j hj => (h2 j hj).symm
    have hinner : ∀ j ∈ Finset.Icc j0 D,
        (∑ t ∈ Finset.Icc j D, (Nat.choose D j : ℝ) * (Nat.choose (D - j) (t - j) : ℝ)) =
        (Nat.choose D j : ℝ) * (2 : ℝ) ^ (D - j) := by
      intro j hj
      have hjD : j ≤ D := (Finset.mem_Icc.mp hj).2
      rw [← Finset.mul_sum]
      congr 1
      have hbij : (∑ t ∈ Finset.Icc j D, (Nat.choose (D - j) (t - j) : ℝ)) =
          ∑ r ∈ Finset.range (D - j + 1), (Nat.choose (D - j) r : ℝ) := by
        refine Finset.sum_bij (fun t _ => t - j) ?_ ?_ ?_ ?_
        · intro t ht; have ⟨hjt, htD⟩ := Finset.mem_Icc.mp ht; exact Finset.mem_range.mpr (by omega)
        · intro t₁ h1 t₂ h2 heq
          have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
        · intro r hr
          have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          exact ⟨j + r, Finset.mem_Icc.mpr ⟨Nat.le_add_right j r, by omega⟩, by omega⟩
        · intro t _; rfl
      rw [hbij]
      have hsum2 : (∑ r ∈ Finset.range (D - j + 1), Nat.choose (D - j) r) = 2 ^ (D - j) :=
        Nat.sum_range_choose (D - j)
      exact_mod_cast hsum2
    have hsub : Finset.Icc j0 D ⊆ Finset.range (D + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
    calc ∑ t ∈ Finset.Icc j0 D, |c t|
        ≤ ∑ t ∈ Finset.Icc j0 D,
            ∑ j ∈ Finset.Icc j0 t, (Nat.choose D j : ℝ) * (Nat.choose (D - j) (t - j) : ℝ) :=
          Finset.sum_le_sum htri
      _ = ∑ j ∈ Finset.Icc j0 D, (Nat.choose D j : ℝ) * (2 : ℝ) ^ (D - j) := by
          rw [hswap]; exact Finset.sum_congr rfl hinner
      _ ≤ ∑ j ∈ Finset.range (D + 1), (Nat.choose D j : ℝ) * (2 : ℝ) ^ (D - j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity
      _ = (1 + 2 : ℝ) ^ D := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [one_pow, one_mul, mul_comm]
      _ = (3 : ℝ) ^ D := by norm_num

/-- Bernoulli Hoeffding MGF bound: `(1 - x) + x exp(-t) ≤ exp(-x t + t² / 8)` for `x ∈ [0, 1]`, `t ≥ 0`. -/
private lemma bernoulli_hoeffding_mgf (x t : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ht : 0 ≤ t) :
    (1 - x) + x * Real.exp (-t) ≤ Real.exp (-x * t + t ^ 2 / 8) := by
  have hpos : ∀ s : ℝ, 0 < (1 - x) + x * Real.exp (-s) := fun s => by
    by_cases hx : x = 0
    · subst hx; norm_num
    · have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
      have h1 : 0 ≤ 1 - x := by linarith
      have h2 : 0 < x * Real.exp (-s) := mul_pos hxp (Real.exp_pos _)
      linarith
  let φ : ℝ → ℝ := fun s => Real.log ((1 - x) + x * Real.exp (-s)) + x * s - s ^ 2 / 8
  let φ' : ℝ → ℝ := fun s => -(x * Real.exp (-s)) / ((1 - x) + x * Real.exp (-s)) + x - s / 4
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ => (1 - x) + x * Real.exp (-r)) (-(x * Real.exp (-s))) s := by
      have ha : HasDerivAt (fun r : ℝ => -r) (-1) s := (hasDerivAt_id s).neg
      have hb : HasDerivAt (fun r : ℝ => Real.exp (-r)) (Real.exp (-s) * (-1)) s := ha.exp
      have hc : HasDerivAt (fun r : ℝ => x * Real.exp (-r)) (x * (Real.exp (-s) * (-1))) s := hb.const_mul x
      have hd := hc.const_add (1 - x)
      convert hd using 1; ring
    have hlog : HasDerivAt (fun r : ℝ => Real.log ((1 - x) + x * Real.exp (-r)))
        (-(x * Real.exp (-s)) / ((1 - x) + x * Real.exp (-s))) s :=
      h1.log (ne_of_gt (hpos s))
    have hlin : HasDerivAt (fun r : ℝ => x * r) x s := by simpa using (hasDerivAt_id s).const_mul x
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2 / 8) (s / 4) s := by
      have := (hasDerivAt_pow 2 s).div_const 8
      convert this using 1; ring
    exact (hlog.add hlin).sub hsq
  have hφ'_deriv : ∀ s : ℝ, HasDerivAt φ'
      (((1 - x) * (x * Real.exp (-s))) / ((1 - x) + x * Real.exp (-s)) ^ 2 - 1 / 4) s := by
    intro s
    have hp := ne_of_gt (hpos s)
    have hnum : HasDerivAt (fun r : ℝ => -(x * Real.exp (-r))) (x * Real.exp (-s)) s := by
      have ha : HasDerivAt (fun r : ℝ => Real.exp (-r)) (Real.exp (-s) * (-1)) s := (hasDerivAt_id s).neg.exp
      have hb := (ha.const_mul x).neg
      convert hb using 1; ring
    have hden : HasDerivAt (fun r : ℝ => (1 - x) + x * Real.exp (-r)) (-(x * Real.exp (-s))) s := by
      have ha : HasDerivAt (fun r : ℝ => Real.exp (-r)) (Real.exp (-s) * (-1)) s := (hasDerivAt_id s).neg.exp
      have hb := (ha.const_mul x).const_add (1 - x)
      convert hb using 1; ring
    have hq := hnum.div hden hp
    have hq' : HasDerivAt (fun r : ℝ => -(x * Real.exp (-r)) / ((1 - x) + x * Real.exp (-r)) + x)
        (((1 - x) * (x * Real.exp (-s))) / ((1 - x) + x * Real.exp (-s)) ^ 2) s := by
      convert hq.add_const x using 1
      field_simp [hp]; ring
    have hlin : HasDerivAt (fun r : ℝ => r / 4) (1 / 4) s := by
      simpa using (hasDerivAt_id s).div_const 4
    exact hq'.sub hlin
  have hφ'_anti : AntitoneOn φ' (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun s => (hφ'_deriv s).continuousAt).continuousOn
    · exact fun s _ => (hφ'_deriv s).differentiableAt.differentiableWithinAt
    · intro s _
      rw [(hφ'_deriv s).deriv]
      set u := 1 - x
      set v := x * Real.exp (-s)
      have huv_pos : 0 < (u + v) ^ 2 := sq_pos_of_pos (hpos s)
      have hineq : u * v / (u + v) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ huv_pos (by norm_num : (0 : ℝ) < 4)]
        nlinarith [sq_nonneg (u - v)]
      linarith
  have hφ'_0 : φ' 0 = 0 := by simp [φ']
  have hφ'_nonpos : ∀ s ∈ Set.Ici (0 : ℝ), φ' s ≤ 0 := fun s hs => by
    calc φ' s ≤ φ' 0 := hφ'_anti Set.self_mem_Ici hs hs
      _ = 0 := hφ'_0
  have hφ_anti : AntitoneOn φ (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun s => (hφ_deriv s).continuousAt).continuousOn
    · exact fun s _ => (hφ_deriv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hφ_deriv s).deriv]
      exact hφ'_nonpos s (le_of_lt hs)
  have hφ_0 : φ 0 = 0 := by simp [φ]
  have hφ_le : φ t ≤ 0 := by
    calc φ t ≤ φ 0 := hφ_anti Set.self_mem_Ici ht ht
      _ = 0 := hφ_0
  have hlog_le : Real.log ((1 - x) + x * Real.exp (-t)) ≤ -x * t + t ^ 2 / 8 := by
    dsimp only [φ] at hφ_le; linarith
  calc (1 - x) + x * Real.exp (-t)
      = Real.exp (Real.log ((1 - x) + x * Real.exp (-t))) := (Real.exp_log (hpos t)).symm
    _ ≤ Real.exp (-x * t + t ^ 2 / 8) := Real.exp_le_exp.mpr hlog_le

/-- **Section 2.3 (Binomial Filter Hoeffding Lower Tail):**
For `0 < D`, `j0 ≤ D`, and `j0 / D ≤ x ≤ 1`,
`1 - binomFilter D j0 x ≤ exp(-2 D (x - j0 / D)²)`. -/
theorem binomFilter_hoeffding_lower
    (D j0 : ℕ) (hD : 0 < D) (hj0 : j0 ≤ D)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hx_ge : (j0 : ℝ) / (D : ℝ) ≤ x) :
    1 - binomFilter D j0 x ≤ Real.exp (-2 * (D : ℝ) * (x - (j0 : ℝ) / (D : ℝ)) ^ 2) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  set p : ℝ := (j0 : ℝ) / (D : ℝ)
  set t : ℝ := 4 * (x - p)
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have htotal : (1 : ℝ) = ∑ j ∈ Finset.range (D + 1), (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j) := by
    have h1 : (1 : ℝ) = (x + (1 - x)) ^ D := by ring_nf
    conv_lhs => rw [h1]
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcompl : 1 - binomFilter D j0 x =
      ∑ j ∈ Finset.range j0, (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j) := by
    unfold binomFilter
    have hsplit : Finset.range (D + 1) = Finset.range j0 ∪ Finset.Icc j0 D := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range j0) (Finset.Icc j0 D) := by
      rw [Finset.disjoint_left]
      intro j h1 h2; simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    have htot2 : (1 : ℝ) =
        (∑ j ∈ Finset.range j0, (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j)) +
        (∑ j ∈ Finset.Icc j0 D, (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j)) := by
      rw [← Finset.sum_union hdisj, ← hsplit]; exact htotal
    linarith
  rw [hcompl]
  have hterm_le : ∀ j ∈ Finset.range j0,
      (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j) ≤
      Real.exp (t * (j0 : ℝ)) * ((Nat.choose D j : ℝ) * (x * Real.exp (-t)) ^ j * (1 - x) ^ (D - j)) := by
    intro j hj
    have hj_lt : j < j0 := Finset.mem_range.mp hj
    have hexp_ge : 1 ≤ Real.exp (t * ((j0 : ℝ) - (j : ℝ))) :=
      Real.one_le_exp (mul_nonneg ht (by exact_mod_cast (by omega : 0 ≤ (j0 : ℤ) - j)))
    have hnn : 0 ≤ (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 j)) (pow_nonneg (by linarith) _)
    have hrew : Real.exp (t * (j0 : ℝ)) * ((Nat.choose D j : ℝ) * (x * Real.exp (-t)) ^ j * (1 - x) ^ (D - j)) =
        Real.exp (t * ((j0 : ℝ) - (j : ℝ))) * ((Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j)) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have hcomb : Real.exp (t * (j0 : ℝ)) * Real.exp ((j : ℝ) * (-t)) =
          Real.exp (t * ((j0 : ℝ) - (j : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (t * (j0 : ℝ)) * ((Nat.choose D j : ℝ) * (x ^ j * Real.exp ((j : ℝ) * (-t))) * (1 - x) ^ (D - j))
          = (Real.exp (t * (j0 : ℝ)) * Real.exp ((j : ℝ) * (-t))) *
              ((Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j)) := by ring
        _ = _ := by rw [hcomb]
    rw [hrew]
    nlinarith
  have hsub : Finset.range j0 ⊆ Finset.range (D + 1) := fun j hj =>
    Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  have hsum_step :
      (∑ j ∈ Finset.range j0, (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j)) ≤
      Real.exp (t * (j0 : ℝ)) * ((1 - x) + x * Real.exp (-t)) ^ D := by
    calc ∑ j ∈ Finset.range j0, (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j)
        ≤ ∑ j ∈ Finset.range j0, Real.exp (t * (j0 : ℝ)) *
            ((Nat.choose D j : ℝ) * (x * Real.exp (-t)) ^ j * (1 - x) ^ (D - j)) :=
          Finset.sum_le_sum hterm_le
      _ = Real.exp (t * (j0 : ℝ)) *
            ∑ j ∈ Finset.range j0, (Nat.choose D j : ℝ) * (x * Real.exp (-t)) ^ j * (1 - x) ^ (D - j) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (t * (j0 : ℝ)) *
            ∑ j ∈ Finset.range (D + 1), (Nat.choose D j : ℝ) * (x * Real.exp (-t)) ^ j * (1 - x) ^ (D - j) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hx0 (le_of_lt (Real.exp_pos _))) j))
              (pow_nonneg (by linarith) _)
      _ = Real.exp (t * (j0 : ℝ)) * ((1 - x) + x * Real.exp (-t)) ^ D := by
          congr 1
          have h1 : ((1 - x) + x * Real.exp (-t)) ^ D = ((x * Real.exp (-t)) + (1 - x)) ^ D := by ring
          rw [h1, add_pow]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hmgf := bernoulli_hoeffding_mgf x t hx0 hx1 ht
  have hmgf_pow : ((1 - x) + x * Real.exp (-t)) ^ D ≤ Real.exp ((D : ℝ) * (-x * t + t ^ 2 / 8)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith [mul_nonneg hx0 (le_of_lt (Real.exp_pos (-t)))]) hmgf D
  have hfinal_exp : Real.exp (t * (j0 : ℝ)) * Real.exp ((D : ℝ) * (-x * t + t ^ 2 / 8)) =
      Real.exp (-2 * (D : ℝ) * (x - p) ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    have hj0_eq : (j0 : ℝ) = (D : ℝ) * p := by dsimp only [p]; field_simp [ne_of_gt hD_pos]
    rw [hj0_eq]
    dsimp only [t]; ring
  calc ∑ j ∈ Finset.range j0, (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j)
      ≤ Real.exp (t * (j0 : ℝ)) * ((1 - x) + x * Real.exp (-t)) ^ D := hsum_step
    _ ≤ Real.exp (t * (j0 : ℝ)) * Real.exp ((D : ℝ) * (-x * t + t ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left hmgf_pow (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-2 * (D : ℝ) * (x - p) ^ 2) := hfinal_exp

/-- **Section 2.3 (Binomial Filter Hoeffding Upper Tail):**
For `0 < D`, `j0 ≤ D`, and `0 ≤ x ≤ j0 / D`,
`binomFilter D j0 x ≤ exp(-2 D (j0 / D - x)²)`. -/
theorem binomFilter_hoeffding_upper
    (D j0 : ℕ) (hD : 0 < D) (_hj0 : j0 ≤ D)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hx_le : x ≤ (j0 : ℝ) / (D : ℝ)) :
    binomFilter D j0 x ≤ Real.exp (-2 * (D : ℝ) * ((j0 : ℝ) / (D : ℝ) - x) ^ 2) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  set p : ℝ := (j0 : ℝ) / (D : ℝ)
  set t : ℝ := 4 * (p - x)
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  -- Apply `bernoulli_hoeffding_mgf` to `1 - x`!
  have hmgf := bernoulli_hoeffding_mgf (1 - x) t (by linarith) (by linarith) ht
  have hmgf_symm : x * Real.exp t + (1 - x) ≤ Real.exp (x * t + t ^ 2 / 8) := by
    have hmul := mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos t))
    have hlhs : Real.exp t * ((1 - (1 - x)) + (1 - x) * Real.exp (-t)) = x * Real.exp t + (1 - x) := by
      have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc Real.exp t * ((1 - (1 - x)) + (1 - x) * Real.exp (-t))
          = x * Real.exp t + (1 - x) * (Real.exp t * Real.exp (-t)) := by ring
        _ = x * Real.exp t + (1 - x) := by rw [this, mul_one]
    have hrhs : Real.exp t * Real.exp (-(1 - x) * t + t ^ 2 / 8) = Real.exp (x * t + t ^ 2 / 8) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  unfold binomFilter
  have hterm_le : ∀ j ∈ Finset.Icc j0 D,
      (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j) ≤
      Real.exp (-t * (j0 : ℝ)) * ((Nat.choose D j : ℝ) * (x * Real.exp t) ^ j * (1 - x) ^ (D - j)) := by
    intro j hj
    have hj_ge : j0 ≤ j := (Finset.mem_Icc.mp hj).1
    have hexp_ge : 1 ≤ Real.exp (t * ((j : ℝ) - (j0 : ℝ))) :=
      Real.one_le_exp (mul_nonneg ht (by exact_mod_cast (by omega : 0 ≤ (j : ℤ) - j0)))
    have hnn : 0 ≤ (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 j)) (pow_nonneg (by linarith) _)
    have hrew : Real.exp (-t * (j0 : ℝ)) * ((Nat.choose D j : ℝ) * (x * Real.exp t) ^ j * (1 - x) ^ (D - j)) =
        Real.exp (t * ((j : ℝ) - (j0 : ℝ))) * ((Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j)) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have hcomb : Real.exp (-t * (j0 : ℝ)) * Real.exp ((j : ℝ) * t) =
          Real.exp (t * ((j : ℝ) - (j0 : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-t * (j0 : ℝ)) * ((Nat.choose D j : ℝ) * (x ^ j * Real.exp ((j : ℝ) * t)) * (1 - x) ^ (D - j))
          = (Real.exp (-t * (j0 : ℝ)) * Real.exp ((j : ℝ) * t)) *
              ((Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j)) := by ring
        _ = _ := by rw [hcomb]
    rw [hrew]; nlinarith
  have hsub : Finset.Icc j0 D ⊆ Finset.range (D + 1) := fun j hj =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  have hsum_step :
      (∑ j ∈ Finset.Icc j0 D, (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j)) ≤
      Real.exp (-t * (j0 : ℝ)) * (x * Real.exp t + (1 - x)) ^ D := by
    calc ∑ j ∈ Finset.Icc j0 D, (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j)
        ≤ ∑ j ∈ Finset.Icc j0 D, Real.exp (-t * (j0 : ℝ)) *
            ((Nat.choose D j : ℝ) * (x * Real.exp t) ^ j * (1 - x) ^ (D - j)) :=
          Finset.sum_le_sum hterm_le
      _ = Real.exp (-t * (j0 : ℝ)) *
            ∑ j ∈ Finset.Icc j0 D, (Nat.choose D j : ℝ) * (x * Real.exp t) ^ j * (1 - x) ^ (D - j) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-t * (j0 : ℝ)) *
            ∑ j ∈ Finset.range (D + 1), (Nat.choose D j : ℝ) * (x * Real.exp t) ^ j * (1 - x) ^ (D - j) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hx0 (le_of_lt (Real.exp_pos _))) j))
              (pow_nonneg (by linarith) _)
      _ = Real.exp (-t * (j0 : ℝ)) * (x * Real.exp t + (1 - x)) ^ D := by
          congr 1; rw [add_pow]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hmgf_pow : (x * Real.exp t + (1 - x)) ^ D ≤ Real.exp ((D : ℝ) * (x * t + t ^ 2 / 8)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith [mul_nonneg hx0 (le_of_lt (Real.exp_pos t))]) hmgf_symm D
  have hfinal_exp : Real.exp (-t * (j0 : ℝ)) * Real.exp ((D : ℝ) * (x * t + t ^ 2 / 8)) =
      Real.exp (-2 * (D : ℝ) * (p - x) ^ 2) := by
    rw [← Real.exp_add]; congr 1
    have hj0_eq : (j0 : ℝ) = (D : ℝ) * p := by dsimp only [p]; field_simp [ne_of_gt hD_pos]
    rw [hj0_eq]; dsimp only [t]; ring
  calc ∑ j ∈ Finset.Icc j0 D, (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j)
      ≤ Real.exp (-t * (j0 : ℝ)) * (x * Real.exp t + (1 - x)) ^ D := hsum_step
    _ ≤ Real.exp (-t * (j0 : ℝ)) * Real.exp ((D : ℝ) * (x * t + t ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left hmgf_pow (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-2 * (D : ℝ) * (p - x) ^ 2) := hfinal_exp

/-- Combinatorial reservation of `L` successes: `C(D, j) ≤ D^L * C(D - L, j - L)` for `L ≤ j ≤ D`. -/
private lemma choose_le_pow_mul_choose_sub : ∀ (L D j : ℕ), L ≤ j → j ≤ D →
    Nat.choose D j ≤ D ^ L * Nat.choose (D - L) (j - L)
  | 0, D, j, _, _ => by simp
  | L + 1, D, j, hLj, hjD => by
    have hD1 : 1 ≤ D := by omega
    have hj1 : 1 ≤ j := by omega
    have hstep : j * Nat.choose D j = D * Nat.choose (D - 1) (j - 1) := by
      cases D with
      | zero => omega
      | succ D' =>
        cases j with
        | zero => omega
        | succ j' =>
          simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq D' j').symm
    have h1 : Nat.choose D j ≤ D * Nat.choose (D - 1) (j - 1) := by
      calc Nat.choose D j = 1 * Nat.choose D j := (one_mul _).symm
        _ ≤ j * Nat.choose D j := Nat.mul_le_mul_right _ hj1
        _ = D * Nat.choose (D - 1) (j - 1) := hstep
    have ih := choose_le_pow_mul_choose_sub L (D - 1) (j - 1) (by omega) (by omega)
    have hpow : (D - 1) ^ L ≤ D ^ L := Nat.pow_le_pow_left (Nat.sub_le D 1) L
    calc Nat.choose D j
        ≤ D * Nat.choose (D - 1) (j - 1) := h1
      _ ≤ D * ((D - 1) ^ L * Nat.choose (D - 1 - L) (j - 1 - L)) := Nat.mul_le_mul_left D ih
      _ ≤ D * (D ^ L * Nat.choose (D - (L + 1)) (j - (L + 1))) := by
          have hsubD : D - 1 - L = D - (L + 1) := by omega
          have hsubj : j - 1 - L = j - (L + 1) := by omega
          rw [hsubD, hsubj]
          exact Nat.mul_le_mul_left D (Nat.mul_le_mul_right _ hpow)
      _ = D ^ (L + 1) * Nat.choose (D - (L + 1)) (j - (L + 1)) := by rw [pow_succ', mul_assoc]

/-- **Section 2.3 (Binomial Filter Reserved-`L` Upper Tail):**
Reserving `L` successes (`L ≤ j0 ≤ D`, `L < D`) factors out `x^L` with combinatorial
loss at most `D^L`, giving for `0 ≤ x ≤ (j0 - L) / (D - L)`:
`binomFilter D j0 x ≤ D^L * x^L * exp(-2 (D - L) ((j0 - L)/(D - L) - x)²)`. -/
theorem binomFilter_reserved_L_upper
    (D j0 L : ℕ) (hLj0 : L ≤ j0) (hj0D : j0 ≤ D) (hLD : L < D)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx_le : x ≤ ((j0 - L : ℕ) : ℝ) / ((D - L : ℕ) : ℝ)) :
    binomFilter D j0 x ≤
      (D : ℝ) ^ L * x ^ L *
        Real.exp (-2 * ((D - L : ℕ) : ℝ) * (((j0 - L : ℕ) : ℝ) / ((D - L : ℕ) : ℝ) - x) ^ 2) := by
  have hres : binomFilter D j0 x ≤ (D : ℝ) ^ L * x ^ L * binomFilter (D - L) (j0 - L) x := by
    unfold binomFilter
    rw [Finset.mul_sum]
    have hbij : (∑ k ∈ Finset.Icc (j0 - L) (D - L),
        (D : ℝ) ^ L * x ^ L * ((Nat.choose (D - L) k : ℝ) * x ^ k * (1 - x) ^ (D - L - k))) =
        ∑ j ∈ Finset.Icc j0 D,
          (D : ℝ) ^ L * (Nat.choose (D - L) (j - L) : ℝ) * x ^ j * (1 - x) ^ (D - j) := by
      refine Finset.sum_bij (fun k _ => k + L) ?_ ?_ ?_ ?_
      · intro k hk; have ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k₁ _ k₂ _ h; omega
      · intro j hj; have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
        exact ⟨j - L, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _
        have h1 : k + L - L = k := Nat.add_sub_cancel k L
        have h2 : D - (k + L) = D - L - k := by omega
        rw [h1, h2, pow_add]; ring
    rw [hbij]
    refine Finset.sum_le_sum fun j hj => ?_
    have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    have hch : (Nat.choose D j : ℝ) ≤ (D : ℝ) ^ L * (Nat.choose (D - L) (j - L) : ℝ) := by
      exact_mod_cast choose_le_pow_mul_choose_sub L D j (by omega) h2
    have hnn : 0 ≤ x ^ j * (1 - x) ^ (D - j) := mul_nonneg (pow_nonneg hx0 j) (pow_nonneg (by linarith) _)
    calc (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j)
        = (Nat.choose D j : ℝ) * (x ^ j * (1 - x) ^ (D - j)) := by ring
      _ ≤ ((D : ℝ) ^ L * (Nat.choose (D - L) (j - L) : ℝ)) * (x ^ j * (1 - x) ^ (D - j)) :=
          mul_le_mul_of_nonneg_right hch hnn
      _ = (D : ℝ) ^ L * (Nat.choose (D - L) (j - L) : ℝ) * x ^ j * (1 - x) ^ (D - j) := by ring
  have hup := binomFilter_hoeffding_upper (D - L) (j0 - L) (by omega) (by omega) x hx0 hx1 hx_le
  exact le_trans hres (mul_le_mul_of_nonneg_left hup (mul_nonneg (pow_nonneg (Nat.cast_nonneg D) L) (pow_nonneg hx0 L)))

/-- **Section 2.3 (Dyadic Odd-State Recursion Step from Binomial Filter & Eq. (2.3)):**
From the filter-inequality bound `(1 - ε) N2 ≤ 4 N1 + δ` (with `0 ≤ ε < 1/2`, `0 ≤ δ`, `0 ≤ N1`),
repackaging with `1 + N` absorbs the additive error `δ` into a multiplicative relative error
`err = (2 * ε + δ / 4) / (1 - ε)` yielding `1 + N2 ≤ 4 * (1 + err) * (1 + N1)`. -/
theorem sec2_dyadic_absorb_additive
    (N1 N2 ε δ : ℝ)
    (hN1 : 0 ≤ N1) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ0 : 0 ≤ δ)
    (hstep : (1 - ε) * N2 ≤ 4 * N1 + δ) :
    1 + N2 ≤ 4 * (1 + (ε + δ / 4) / (1 - ε)) * (1 + N1) := by
  have h1m : 0 < 1 - ε := by linarith
  have hN2_le : N2 ≤ (4 * N1 + δ) / (1 - ε) := (le_div_iff₀ h1m).mpr (by linarith)
  have hcalc : 4 * (1 + (ε + δ / 4) / (1 - ε)) * (1 + N1) - (1 + (4 * N1 + δ) / (1 - ε)) =
      (3 + ε + δ * N1) / (1 - ε) := by
    field_simp [ne_of_gt h1m]; ring
  have hpos : 0 ≤ (3 + ε + δ * N1) / (1 - ε) := by positivity
  linarith

/-! #### Part 3: Section 2.3 Exact Heat-Trace Rank Lower Bound (Zenodo 25438636 p. 14 / Section 2.3) -/

/-- **Section 2.3 (Exact Heat-Trace Rank Lower Bound, Zenodo 25438636 p. 14):**
Let `A : Matrix (Fin M) (Fin N) ℂ` represent `N` vectors in an `M`-dimensional Hilbert space
(in an eigenbasis of the finite-volume Hamiltonian `H_{R,w}`), let `L : Finset (Fin M)` be the
low-energy eigenmodes (`rank L = L.card`), and let `0 ≤ μ k ≤ 1` be the heat weights with
`μ k ≤ β` for `k ∉ L` (`0 ≤ β`). Setting `G = Aᴴ * A` and `D = Aᴴ * diag(μ) * A`, we have
```
  (L.card : ℝ) ≥ (D.trace).re - β * (G.trace).re - ∑ j : Fin N, |hHerm.eigenvalues j|
```
where `hHerm : (G - 1).IsHermitian` (requiring no lower bound `G ≥ c I`). -/
theorem sec2_odd_sampling_trace_rank
    {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (L : Finset (Fin M)) (μ : Fin M → ℝ) (β : ℝ)
    (_hμ0 : ∀ k, 0 ≤ μ k) (hμ1 : ∀ k, μ k ≤ 1)
    (hμ_high : ∀ k, k ∉ L → μ k ≤ β) (hβ : 0 ≤ β) :
    let G : Matrix (Fin N) (Fin N) ℂ := A.conjTranspose * A
    let D : Matrix (Fin N) (Fin N) ℂ := A.conjTranspose * Matrix.diagonal (fun k => (μ k : ℂ)) * A
    have hHerm : (G - 1).IsHermitian := by
      have hG : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
      exact hG.sub Matrix.isHermitian_one
    (D.trace).re - β * (G.trace).re - ∑ j : Fin N, |hHerm.eigenvalues j| ≤ (L.card : ℝ) := by
  intro G D hHerm
  -- Step 1: Express `(D.trace).re` and `(G.trace).re` as sums of squared entry norms
  have hD_tr : (D.trace).re = ∑ k : Fin M, μ k * ∑ j : Fin N, Complex.normSq (A k j) := by
    simp only [D, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnorm : ((star (A k j) * (μ k : ℂ)) * A k j).re = μ k * Complex.normSq (A k j) := by
      have h1 : (star (A k j) * (μ k : ℂ)) * A k j = (μ k : ℂ) * (star (A k j) * A k j) := by ring
      rw [h1, Complex.star_def, Complex.conj_mul', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_eq_norm_sq]
      ring
    exact hnorm
  have hG_tr : (G.trace).re = ∑ k : Fin M, ∑ j : Fin N, Complex.normSq (A k j) := by
    simp only [G, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  -- Step 2: Split `D.trace` into `k ∈ L` (weight ≤ 1) and `k ∉ L` (weight ≤ β)
  set A_L : Matrix L (Fin N) ℂ := Matrix.of fun k j => A k.1 j
  set B : Matrix (Fin N) (Fin N) ℂ := A_L.conjTranspose * A_L
  have hB_tr : (B.trace).re = ∑ k ∈ L, ∑ j : Fin N, Complex.normSq (A k j) := by
    simp only [B, A_L, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Complex.re_sum]
    rw [Finset.sum_comm, ← Finset.sum_coe_sort L]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hD_le : (D.trace).re ≤ (B.trace).re + β * (G.trace).re := by
    rw [hD_tr, hB_tr, hG_tr, Finset.mul_sum]
    have hsplit : (∑ k : Fin M, μ k * ∑ j : Fin N, Complex.normSq (A k j)) =
        (∑ k ∈ L, μ k * ∑ j : Fin N, Complex.normSq (A k j)) +
        (∑ k ∈ Finset.univ \ L, μ k * ∑ j : Fin N, Complex.normSq (A k j)) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1; ext k; simp
    rw [hsplit]
    have h1 : (∑ k ∈ L, μ k * ∑ j : Fin N, Complex.normSq (A k j)) ≤
        ∑ k ∈ L, ∑ j : Fin N, Complex.normSq (A k j) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hnn : 0 ≤ ∑ j : Fin N, Complex.normSq (A k j) :=
        Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
      nlinarith [hμ1 k]
    have h2 : (∑ k ∈ Finset.univ \ L, μ k * ∑ j : Fin N, Complex.normSq (A k j)) ≤
        ∑ k : Fin M, β * ∑ j : Fin N, Complex.normSq (A k j) := by
      calc ∑ k ∈ Finset.univ \ L, μ k * ∑ j : Fin N, Complex.normSq (A k j)
          ≤ ∑ k ∈ Finset.univ \ L, β * ∑ j : Fin N, Complex.normSq (A k j) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hnotL : k ∉ L := (Finset.mem_sdiff.mp hk).2
            have hnn : 0 ≤ ∑ j : Fin N, Complex.normSq (A k j) :=
              Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
            exact mul_le_mul_of_nonneg_right (hμ_high k hnotL) hnn
        _ ≤ ∑ k : Fin M, β * ∑ j : Fin N, Complex.normSq (A k j) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => ?_
            exact mul_nonneg hβ (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
    linarith
  -- Step 3: Prove `(B.trace).re ≤ L.card + ∑ j, |hHerm.eigenvalues j|`
  -- Using the orthonormal eigenbasis `u` of `G - 1` (`hHerm.eigenvectorBasis`) and
  -- an orthonormal basis `w` of `S = range(A_Lᴴ)` (`dim S ≤ L.card`)!
  -- Actually even simpler: apply `Matrix.IsHermitian.spectral_theorem` to `B = A_Lᴴ * A_L` (`rank ≤ L.card`)!
  -- Let `v_1, ..., v_N` be the orthonormal eigenbasis of `B` with eigenvalues `λ_i ≥ 0`:
  -- Wait: how many eigenvalues of `B` can be strictly positive? At most `L.card`!
  -- Because `B v = 0` on `ker A_L`, whose dimension is `≥ N - L.card`!
  have hB_herm : B.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A_L
  -- Every eigenvector `v = hB_herm.eigenvectorBasis i` satisfies `λ_i = ⟨v, B v⟩ ≤ ⟨v, G v⟩`
  -- and at most `L.card` indices `i` have `hB_herm.eigenvalues i > 0`!
  let posIdx : Finset (Fin N) := Finset.univ.filter fun i => 0 < hB_herm.eigenvalues i
  -- Prove `posIdx.card ≤ L.card` by showing `A_L *ᵥ (eigenvectorBasis i)` (`i ∈ posIdx`) are linearly independent in `L → ℂ`!
  have hpos_card : posIdx.card ≤ L.card := by
    have hli : LinearIndependent ℂ (fun i : posIdx => A_L.mulVec (hB_herm.eigenvectorBasis i.1).ofLp) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      -- Take inner product with `A_L.mulVec (eigenvectorBasis i)`
      have hB_vec : ∀ j : Fin N,
          B.mulVec (hB_herm.eigenvectorBasis j).ofLp =
            (hB_herm.eigenvalues j : ℂ) • (hB_herm.eigenvectorBasis j).ofLp := fun j =>
        hB_herm.mulVec_eigenvectorBasis j
      have h0 : A_L.conjTranspose.mulVec (∑ j : posIdx, c j • A_L.mulVec (hB_herm.eigenvectorBasis j.1).ofLp) = 0 := by
        rw [hc, Matrix.mulVec_zero]
      have hlin : A_L.conjTranspose.mulVec (∑ j : posIdx, c j • A_L.mulVec (hB_herm.eigenvectorBasis j.1).ofLp) =
          ∑ j : posIdx, (c j * (hB_herm.eigenvalues j.1 : ℂ)) • (hB_herm.eigenvectorBasis j.1).ofLp := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        change c j • B.mulVec (hB_herm.eigenvectorBasis j.1).ofLp = _
        rw [hB_vec j.1, smul_smul]
      rw [hlin] at h0
      have horth := hB_herm.eigenvectorBasis.orthonormal.linearIndependent
      have hcomp : LinearIndependent ℂ (fun j : posIdx => (hB_herm.eigenvectorBasis j.1).ofLp) := by
        have h1 := horth.comp (Subtype.val : posIdx → Fin N) Subtype.val_injective
        exact (LinearIndependent.map' h1 (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).toLinearMap
          (LinearEquiv.ker _))
      have hzero := (Fintype.linearIndependent_iff.mp hcomp)
        (fun j => c j * (hB_herm.eigenvalues j.1 : ℂ)) h0 i
      have hlam_pos : 0 < hB_herm.eigenvalues i.1 := (Finset.mem_filter.mp i.2).2
      have hlam_ne : (hB_herm.eigenvalues i.1 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt hlam_pos)
      exact (mul_eq_zero.mp hzero).resolve_right hlam_ne
    have hcard_le := hli.fintype_card_le_finrank
    simpa [Module.finrank_pi, Fintype.card_coe] using hcard_le
  -- All eigenvalues of `B = A_Lᴴ * A_L` are `≥ 0`
  have hstar_dot : ∀ {K : Type} [Fintype K] (w : K → ℂ),
      (star w ⬝ᵥ w).re = ∑ k : K, ‖w k‖ ^ 2 := by
    intro K _ w
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hquad_eq : ∀ {K : Type} [Fintype K] (X : Matrix K (Fin N) ℂ) (v : Fin N → ℂ),
      star v ⬝ᵥ (X.conjTranspose * X).mulVec v = star (X.mulVec v) ⬝ᵥ (X.mulVec v) := by
    intro K _ X v
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  have hB_eig_nn : ∀ i : Fin N, 0 ≤ hB_herm.eigenvalues i := by
    intro i
    set v : Fin N → ℂ := (hB_herm.eigenvectorBasis i).ofLp
    have hv_norm : (star v ⬝ᵥ v).re = 1 := by
      rw [hstar_dot v]
      have h1 := hB_herm.eigenvectorBasis.orthonormal.1 i
      have h2 := EuclideanSpace.norm_sq_eq (hB_herm.eigenvectorBasis i)
      rw [h1, one_pow] at h2
      exact h2.symm
    have hdot : (star v ⬝ᵥ B.mulVec v).re = hB_herm.eigenvalues i := by
      rw [hB_herm.mulVec_eigenvectorBasis i, dotProduct_smul, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, hv_norm]
      ring
    have hnn : 0 ≤ (star v ⬝ᵥ B.mulVec v).re := by
      rw [hquad_eq A_L v, hstar_dot]
      exact Finset.sum_nonneg fun k _ => sq_nonneg _
    linarith
  -- Trace of `B` equals `∑ i ∈ posIdx, hB_herm.eigenvalues i`
  have hB_tr_eig : (B.trace).re = ∑ i ∈ posIdx, hB_herm.eigenvalues i := by
    have htr := hB_herm.trace_eq_sum_eigenvalues
    have hre : (B.trace).re = ∑ i : Fin N, hB_herm.eigenvalues i := by
      rw [htr, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    rw [hre]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hle : hB_herm.eigenvalues i ≤ 0 := by
      simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact hi
    exact le_antisymm hle (hB_eig_nn i)
  -- For each `i ∈ posIdx`, `hB_herm.eigenvalues i = ⟨v_i, B v_i⟩ ≤ ⟨v_i, G v_i⟩ = 1 + ⟨v_i, (G - 1) v_i⟩`
  have hB_le_G : ∀ i : Fin N,
      hB_herm.eigenvalues i ≤ 1 +
        ∑ j : Fin N, |hHerm.eigenvalues j| *
          Complex.normSq (star (hHerm.eigenvectorBasis j).ofLp ⬝ᵥ (hB_herm.eigenvectorBasis i).ofLp) := by
    intro i
    set v : Fin N → ℂ := (hB_herm.eigenvectorBasis i).ofLp
    have hv_norm : (star v ⬝ᵥ v).re = 1 := by
      rw [hstar_dot v]
      have h1 := hB_herm.eigenvectorBasis.orthonormal.1 i
      have h2 := EuclideanSpace.norm_sq_eq (hB_herm.eigenvectorBasis i)
      rw [h1, one_pow] at h2; exact h2.symm
    have hBv : (star v ⬝ᵥ B.mulVec v).re = hB_herm.eigenvalues i := by
      rw [hB_herm.mulVec_eigenvectorBasis i, dotProduct_smul, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, hv_norm]; ring
    have hBG : (star v ⬝ᵥ B.mulVec v).re ≤ (star v ⬝ᵥ G.mulVec v).re := by
      have hB_eq : (star v ⬝ᵥ B.mulVec v).re = ∑ k ∈ L, ‖A.mulVec v k‖ ^ 2 := by
        rw [hquad_eq A_L v, hstar_dot, ← Finset.sum_coe_sort L]
        refine Finset.sum_congr rfl fun k _ => rfl
      have hG_eq : (star v ⬝ᵥ G.mulVec v).re = ∑ k : Fin M, ‖A.mulVec v k‖ ^ 2 := by
        rw [hquad_eq A v, hstar_dot]
      rw [hB_eq, hG_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => sq_nonneg _
    -- Expand `v` in `hHerm.eigenvectorBasis` to compute `⟨v, (G - 1) v⟩`
    have hGv_split : (star v ⬝ᵥ G.mulVec v).re = 1 + (star v ⬝ᵥ (G - 1).mulVec v).re := by
      have h1 : G.mulVec v = (G - 1).mulVec v + v := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel]
      rw [h1, dotProduct_add, Complex.add_re, hv_norm]; ring
    have hGm1 : (star v ⬝ᵥ (G - 1).mulVec v).re =
        ∑ j : Fin N, hHerm.eigenvalues j *
          Complex.normSq (star (hHerm.eigenvectorBasis j).ofLp ⬝ᵥ v) := by
      have hdecomp := hHerm.eigenvectorBasis.sum_repr' (hB_herm.eigenvectorBasis i)
      have hv_eq : v = ∑ j : Fin N,
          (star (hHerm.eigenvectorBasis j).ofLp ⬝ᵥ v) • (hHerm.eigenvectorBasis j).ofLp := by
        have hrep := congrArg WithLp.ofLp hdecomp.symm
        simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct_comm] using hrep
      have hMv : (G - 1).mulVec v = ∑ j : Fin N,
          ((star (hHerm.eigenvectorBasis j).ofLp ⬝ᵥ v) * (hHerm.eigenvalues j : ℂ)) •
            (hHerm.eigenvectorBasis j).ofLp := by
        conv_lhs => rw [hv_eq]
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_smul, hHerm.mulVec_eigenvectorBasis j]
        ext k
        simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
        ring
      rw [hMv, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dotProduct_smul, smul_eq_mul]
      have hconj : star v ⬝ᵥ (hHerm.eigenvectorBasis j).ofLp =
          star (star (hHerm.eigenvectorBasis j).ofLp ⬝ᵥ v) := by
        simp [dotProduct, star_sum, star_mul', mul_comm]
      rw [hconj]
      set c : ℂ := star (hHerm.eigenvectorBasis j).ofLp ⬝ᵥ v
      have hcalc : (c * (hHerm.eigenvalues j : ℂ)) * star c =
          (hHerm.eigenvalues j : ℂ) * (c * star c) := by ring
      rw [hcalc, Complex.star_def, Complex.mul_conj', Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.ofReal_im, Complex.normSq_eq_norm_sq]
      ring
    have hGm1_le : (star v ⬝ᵥ (G - 1).mulVec v).re ≤
        ∑ j : Fin N, |hHerm.eigenvalues j| *
          Complex.normSq (star (hHerm.eigenvectorBasis j).ofLp ⬝ᵥ v) := by
      rw [hGm1]
      refine Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (le_abs_self _) (Complex.normSq_nonneg _)
    linarith
  -- Step 4: Sum over `i ∈ posIdx` and apply Bessel's inequality `∑_{i ∈ posIdx} |⟨u_j, v_i⟩|² ≤ ‖u_j‖² = 1`!
  have hB_tr_le : (B.trace).re ≤ (L.card : ℝ) + ∑ j : Fin N, |hHerm.eigenvalues j| := by
    rw [hB_tr_eig]
    have hsum1 : (∑ i ∈ posIdx, hB_herm.eigenvalues i) ≤
        (posIdx.card : ℝ) +
          ∑ j : Fin N, |hHerm.eigenvalues j| *
            ∑ i ∈ posIdx, Complex.normSq (star (hHerm.eigenvectorBasis j).ofLp ⬝ᵥ (hB_herm.eigenvectorBasis i).ofLp) := by
      calc ∑ i ∈ posIdx, hB_herm.eigenvalues i
          ≤ ∑ i ∈ posIdx, (1 + ∑ j : Fin N, |hHerm.eigenvalues j| *
              Complex.normSq (star (hHerm.eigenvectorBasis j).ofLp ⬝ᵥ (hB_herm.eigenvectorBasis i).ofLp)) :=
            Finset.sum_le_sum fun i _ => hB_le_G i
        _ = (posIdx.card : ℝ) + ∑ i ∈ posIdx, ∑ j : Fin N, |hHerm.eigenvalues j| *
              Complex.normSq (star (hHerm.eigenvectorBasis j).ofLp ⬝ᵥ (hB_herm.eigenvectorBasis i).ofLp) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (posIdx.card : ℝ) + ∑ j : Fin N, |hHerm.eigenvalues j| *
              ∑ i ∈ posIdx, Complex.normSq (star (hHerm.eigenvectorBasis j).ofLp ⬝ᵥ (hB_herm.eigenvectorBasis i).ofLp) := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    have hbessel : ∀ j : Fin N,
        (∑ i ∈ posIdx, Complex.normSq (star (hHerm.eigenvectorBasis j).ofLp ⬝ᵥ (hB_herm.eigenvectorBasis i).ofLp)) ≤ 1 := by
      intro j
      have hparseval := hB_herm.eigenvectorBasis.sum_sq_norm_inner_right (hHerm.eigenvectorBasis j)
      have huj : ‖hHerm.eigenvectorBasis j‖ ^ 2 = 1 := by
        rw [hHerm.eigenvectorBasis.orthonormal.1 j, one_pow]
      have htot : (∑ i : Fin N, Complex.normSq (star (hHerm.eigenvectorBasis j).ofLp ⬝ᵥ
          (hB_herm.eigenvectorBasis i).ofLp)) = 1 := by
        rw [← huj, ← hparseval]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [EuclideanSpace.inner_eq_star_dotProduct, ← Complex.normSq_eq_norm_sq]
        have hconj : (hHerm.eigenvectorBasis j).ofLp ⬝ᵥ star (hB_herm.eigenvectorBasis i).ofLp =
            star (star (hHerm.eigenvectorBasis j).ofLp ⬝ᵥ (hB_herm.eigenvectorBasis i).ofLp) := by
          simp [dotProduct, star_sum, star_mul', mul_comm]
        rw [hconj, Complex.star_def, Complex.normSq_conj]
      rw [← htot]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        Complex.normSq_nonneg _
    have hsum2 : (∑ j : Fin N, |hHerm.eigenvalues j| *
        ∑ i ∈ posIdx, Complex.normSq (star (hHerm.eigenvectorBasis j).ofLp ⬝ᵥ (hB_herm.eigenvectorBasis i).ofLp)) ≤
        ∑ j : Fin N, |hHerm.eigenvalues j| := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa [mul_one] using mul_le_mul_of_nonneg_left (hbessel j) (abs_nonneg _)
    have hcard_r : (posIdx.card : ℝ) ≤ (L.card : ℝ) := Nat.cast_le.mpr hpos_card
    linarith
  linarith

end

end IsingNontrivialScattering.Proofs
