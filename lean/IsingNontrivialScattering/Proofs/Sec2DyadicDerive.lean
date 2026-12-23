-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Proofs.Sec2DyadicFilter
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators
open Filter Topology

/-- Section 2.3: Odd-quadruple `3γ` energy threshold (moved here to break circularity with `Sec2OddSpectrum`). -/
theorem sec2_odd_quadruple_threshold
    (γ : ℝ) (hγ : 0 < γ)
    (p₁ p₂ p₃ p₄ : SpinParity) (e₁ e₂ e₃ e₄ : ℝ)
    (hodd : quadParity p₁ p₂ p₃ p₄ = .odd)
    (h1 : (p₁ = .even ∧ e₁ = 0) ∨ (p₁ = .even ∧ 2 * γ ≤ e₁) ∨ (p₁ = .odd ∧ γ ≤ e₁))
    (h2 : (p₂ = .even ∧ e₂ = 0) ∨ (p₂ = .even ∧ 2 * γ ≤ e₂) ∨ (p₂ = .odd ∧ γ ≤ e₂))
    (h3 : (p₃ = .even ∧ e₃ = 0) ∨ (p₃ = .even ∧ 2 * γ ≤ e₃) ∨ (p₃ = .odd ∧ γ ≤ e₃))
    (h4 : (p₄ = .even ∧ e₄ = 0) ∨ (p₄ = .even ∧ 2 * γ ≤ e₄) ∨ (p₄ = .odd ∧ γ ≤ e₄))
    (htwo : 2 ≤ (if e₁ > 0 then 1 else 0) + (if e₂ > 0 then 1 else 0) +
                (if e₃ > 0 then 1 else 0) + (if e₄ > 0 then 1 else 0)) :
    3 * γ ≤ e₁ + e₂ + e₃ + e₄ := by
  rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
    rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩ <;>
    rcases h4 with ⟨rfl, h4⟩ | ⟨rfl, h4⟩ | ⟨rfl, h4⟩ <;>
    (try simp [quadParity, parityAdd] at hodd) <;>
    (try split_ifs at htwo <;> linarith)

private lemma twisted_trace_doubling_pos (R2 R1 η : ℝ)
    (hR1_pos : 0 < R1) (hR1_le : R1 ≤ 2)
    (hR2_pos : 0 < R2) (hR2_le : R2 ≤ 2)
    (hη : 0 ≤ η)
    (hlog : |Real.log R2 - 4 * Real.log R1| ≤ η) :
    |R2 - R1 ^ 4| ≤ 16 * (Real.exp η - 1) := by
  set u : ℝ := Real.log R2 - 4 * Real.log R1
  have hu_le : u ≤ η := (abs_le.mp hlog).2
  have hu_ge : -η ≤ u := (abs_le.mp hlog).1
  have hexp_u : Real.exp u = R2 / R1 ^ 4 := by
    rw [show u = Real.log R2 - 4 * Real.log R1 from rfl, Real.exp_sub,
      Real.exp_log hR2_pos, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hR1_pos]
  have hR1_pow_pos : 0 < R1 ^ 4 := pow_pos hR1_pos 4
  have hR1_pow_le : R1 ^ 4 ≤ 16 := by
    have h1 : R1 ^ 4 ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hR1_pos) hR1_le 4
    norm_num at h1
    exact h1
  have hR2_eq : R2 = R1 ^ 4 * Real.exp u := by
    rw [hexp_u, mul_div_cancel₀ _ (ne_of_gt hR1_pow_pos)]
  have hexp_η_ge : 1 ≤ Real.exp η := by
    simpa using Real.exp_le_exp.mpr hη
  rcases le_total (R1 ^ 4) R2 with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle), hR2_eq]
    have hfactor : Real.exp u - 1 ≤ Real.exp η - 1 := sub_le_sub_right (Real.exp_le_exp.mpr hu_le) 1
    have h1 : R1 ^ 4 * Real.exp u - R1 ^ 4 = R1 ^ 4 * (Real.exp u - 1) := by ring
    rw [h1]
    nlinarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hR1_eq : R1 ^ 4 = R2 * Real.exp (-u) := by
      rw [hR2_eq, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [hR1_eq]
    have hfactor : Real.exp (-u) - 1 ≤ Real.exp η - 1 :=
      sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) 1
    have h1 : R2 * Real.exp (-u) - R2 = R2 * (Real.exp (-u) - 1) := by ring
    rw [h1]
    nlinarith

theorem sec2_twisted_trace_doubling :
    (∀ (R2 R1 η : ℝ), 0 < R1 → R1 ≤ 2 → 0 < R2 → R2 ≤ 2 → 0 ≤ η →
      |Real.log R2 - 4 * Real.log R1| ≤ η →
      |R2 - R1 ^ 4| ≤ 16 * (Real.exp η - 1)) ∧
    (∀ (D B : ℝ → ℝ) (w t : ℝ) (c : ℝ), 0 < w →
      (∀ s, D s + s * c = B s) →
      D t = B t + (t / w) * (D w - B w)) := by
  constructor
  · intro R2 R1 η hR1_pos hR1_le hR2_pos hR2_le hη hlog
    exact twisted_trace_doubling_pos R2 R1 η hR1_pos hR1_le hR2_pos hR2_le hη hlog
  · intro D B w t c hw h
    have hw_eq := h w
    have ht_eq := h t
    have hw_ne : w ≠ 0 := ne_of_gt hw
    have hc : c = (B w - D w) / w := by
      field_simp [hw_ne]
      linarith
    rw [hc] at ht_eq
    field_simp [hw_ne] at ht_eq ⊢
    linarith

/-! ### Section 2.2–2.3: Derivation of Twisted-Seam Doubling and Dyadic Odd-State Recursion

This module proves the dyadic recursion for the odd count (both the additive step, the
mesh-uniform initial count bound, and explicit geometric summability of shifts and errors)
directly from:
1. Twisted-seam trace ratios (Section 2.2),
2. Finite-volume spectral sums `traceR0` (even + odd) and `traceR1` (even - odd) with unique
   vacuum `0`, even gap `2γ`, and odd gap `γ`,
3. The binomial filter `binomFilter D j0` (`Sec2DyadicFilter.lean`) with `D = ⌊√w⌋`,
   `h = D^{-1/8}`, `j0 = ⌈D e^{-z - h/2}⌉`, and the odd-quadruple `3γ` cutoff
   (`sec2_odd_quadruple_threshold`). -/

/-! #### Part 1: Section 2.2 Twisted-Seam Log Elimination and Square Trace Doubling -/

/-- From `1 ≤ A ≤ 1 + η`, deduces `0 ≤ log A ≤ η`. -/
theorem sec2_seam_log_bound (A η : ℝ) (hA : 1 ≤ A) (hA_ub : A - 1 ≤ η) :
    0 ≤ Real.log A ∧ Real.log A ≤ η := by
  have hA_pos : 0 < A := by linarith
  exact ⟨Real.log_nonneg hA, le_trans (Real.log_le_sub_one_of_pos hA_pos) hA_ub⟩

/-- Linear Perron-eigenvalue elimination on `[0, w]`: if `D(s) + s * c = B(s)` with
`|B(t)| ≤ η_seam`, `|B(w)| ≤ η_seam`, and `|D(w)| ≤ η_w`, then `|D(t)| ≤ 2 η_seam + η_w`
for all `0 ≤ t ≤ w` (`0 < w`). -/
theorem sec2_log_ratio_doubling
    (D B : ℝ → ℝ) (w t c η_seam η_w : ℝ)
    (hw : 0 < w) (ht0 : 0 ≤ t) (htw : t ≤ w)
    (hlin : ∀ s, D s + s * c = B s)
    (hBt : |B t| ≤ η_seam) (hBw : |B w| ≤ η_seam) (hDw : |D w| ≤ η_w) :
    |D t| ≤ 2 * η_seam + η_w := by
  have hEq := sec2_twisted_trace_doubling.2 D B w t c hw hlin
  rw [hEq]
  have hfrac_nn : 0 ≤ t / w := div_nonneg ht0 (le_of_lt hw)
  have hfrac_le : t / w ≤ 1 := (div_le_one hw).mpr htw
  have hdiff : |D w - B w| ≤ η_w + η_seam := by
    calc |D w - B w| = |D w + -B w| := by ring_nf
      _ ≤ |D w| + |-B w| := abs_add_le _ _
      _ = |D w| + |B w| := by rw [abs_neg]
      _ ≤ η_w + η_seam := add_le_add hDw hBw
  calc |B t + (t / w) * (D w - B w)|
      ≤ |B t| + |(t / w) * (D w - B w)| := abs_add_le _ _
    _ = |B t| + (t / w) * |D w - B w| := by rw [abs_mul, abs_of_nonneg hfrac_nn]
    _ ≤ η_seam + 1 * (η_w + η_seam) :=
        add_le_add hBt (mul_le_mul hfrac_le hdiff (abs_nonneg _) zero_le_one)
    _ = 2 * η_seam + η_w := by ring

/-- Combining both spatial doubling directions `(w, w) → (2w, w)` and `(2w, w) → (2w, 2w)`
yields the Eq. (2.3) trace-doubling bound `|R_{2w, 2w} - R_{w, w}⁴| ≤ 16 (exp(3 η_dir) - 1)`. -/
theorem sec2_square_trace_doubling
    (R1 Rmid R2 η_dir : ℝ)
    (hR1_pos : 0 < R1) (hR1_le : R1 ≤ 2)
    (hR2_pos : 0 < R2) (hR2_le : R2 ≤ 2)
    (hη : 0 ≤ η_dir)
    (hdir1 : |Real.log Rmid - 2 * Real.log R1| ≤ η_dir)
    (hdir2 : |Real.log R2 - 2 * Real.log Rmid| ≤ η_dir) :
    |R2 - R1 ^ 4| ≤ 16 * (Real.exp (3 * η_dir) - 1) := by
  have hlog : |Real.log R2 - 4 * Real.log R1| ≤ 3 * η_dir := by
    have hsplit : Real.log R2 - 4 * Real.log R1 =
        (Real.log R2 - 2 * Real.log Rmid) + 2 * (Real.log Rmid - 2 * Real.log R1) := by ring
    rw [hsplit]
    calc |(Real.log R2 - 2 * Real.log Rmid) + 2 * (Real.log Rmid - 2 * Real.log R1)|
        ≤ |Real.log R2 - 2 * Real.log Rmid| + |2 * (Real.log Rmid - 2 * Real.log R1)| := abs_add_le _ _
      _ = |Real.log R2 - 2 * Real.log Rmid| + 2 * |Real.log Rmid - 2 * Real.log R1| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ η_dir + 2 * η_dir := by linarith
      _ = 3 * η_dir := by ring
  exact sec2_twisted_trace_doubling.1 R2 R1 (3 * η_dir) hR1_pos hR1_le hR2_pos hR2_le
    (by linarith) hlog

/-! #### Part 2: Finite-Spectrum Heat Traces, Odd Quadruples, and Binomial Filter Step -/

/-- Mesh-uniform initial odd-state count bound `N⁻(y₁) ≤ e^{L y₁} R^0(L)` (Section 2.3). -/
theorem sec2_initial_odd_count_bound
    {ι : Type*} [Fintype ι] (parity : ι → SpinParity) (energy : ι → ℝ) (L : ℕ) (y₁ : ℝ) :
    (oddCountFin parity energy y₁ : ℝ) ≤ Real.exp ((L : ℝ) * y₁) * traceR0 energy L := by
  let S : Finset ι := Finset.univ.filter fun i => parity i = .odd ∧ energy i ≤ y₁
  have h1 : (S.card : ℝ) * Real.exp (-(L : ℝ) * y₁) ≤ traceR0 energy L := by
    calc (S.card : ℝ) * Real.exp (-(L : ℝ) * y₁)
        = ∑ _i ∈ S, Real.exp (-(L : ℝ) * y₁) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, Real.exp (-(L : ℝ) * energy i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hle : energy i ≤ y₁ := (Finset.mem_filter.mp hi).2.2
          exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) L])
      _ ≤ ∑ i : ι, Real.exp (-(L : ℝ) * energy i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun i _ _ => le_of_lt (Real.exp_pos _)
      _ = traceR0 energy L := rfl
  have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos ((L : ℝ) * y₁)))
  have hcancel : Real.exp ((L : ℝ) * y₁) * ((S.card : ℝ) * Real.exp (-(L : ℝ) * y₁)) = (S.card : ℝ) := by
    rw [show Real.exp ((L : ℝ) * y₁) * ((S.card : ℝ) * Real.exp (-(L : ℝ) * y₁)) =
        (S.card : ℝ) * (Real.exp ((L : ℝ) * y₁) * Real.exp (-(L : ℝ) * y₁)) by ring,
      ← Real.exp_add]
    simp
  rw [hcancel] at hmul
  exact hmul

private lemma paritySign_mul (p₁ p₂ : SpinParity) :
    (if p₁ = .even then (1 : ℝ) else -1) * (if p₂ = .even then (1 : ℝ) else -1) =
      if parityAdd p₁ p₂ = .even then (1 : ℝ) else -1 := by
  cases p₁ <;> cases p₂ <;> simp [parityAdd]

private lemma paritySign_quad (p₀ p₁ p₂ p₃ : SpinParity) :
    (if p₀ = .even then (1 : ℝ) else -1) * (if p₁ = .even then (1 : ℝ) else -1) *
      (if p₂ = .even then (1 : ℝ) else -1) * (if p₃ = .even then (1 : ℝ) else -1) =
      if quadParity p₀ p₁ p₂ p₃ = .even then (1 : ℝ) else -1 := by
  unfold quadParity
  rw [paritySign_mul p₀ p₁, mul_assoc, paritySign_mul p₂ p₃, paritySign_mul]

/-- Half the difference `(R^0(t) - R^1(t)) / 2` equals the odd-sector heat trace `∑_{odd} e^{-t E_i}`. -/
theorem sec2_odd_half_diff
    {ι : Type*} [Fintype ι] (parity : ι → SpinParity) (energy : ι → ℝ) (t : ℕ) :
    (traceR0 energy t - traceR1 parity energy t) / 2 =
      ∑ i ∈ Finset.univ.filter (fun i : ι => parity i = .odd), Real.exp (-(t : ℝ) * energy i) := by
  unfold traceR0 traceR1
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  have hrew : (∑ i : ι, (Real.exp (-(t : ℝ) * energy i) -
      (if parity i = .even then (1 : ℝ) else -1) * Real.exp (-(t : ℝ) * energy i)) / 2) =
      ∑ i : ι, if parity i = .odd then Real.exp (-(t : ℝ) * energy i) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hpi : parity i <;> simp
  rw [hrew, Finset.sum_filter]

/-- Half the fourth-power difference `(R^0(t)⁴ - R^1(t)⁴) / 2` equals the sum of heat weights
over all ordered quadruples `q : Fin 4 → ι` of odd total parity. -/
theorem sec2_odd_quadruple_half_diff
    {ι : Type*} [Fintype ι] (parity : ι → SpinParity) (energy : ι → ℝ) (t : ℕ) :
    (traceR0 energy t ^ 4 - traceR1 parity energy t ^ 4) / 2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin 4 → ι =>
          quadParity (parity (q 0)) (parity (q 1)) (parity (q 2)) (parity (q 3)) = .odd),
        Real.exp (-(t : ℝ) * (energy (q 0) + energy (q 1) + energy (q 2) + energy (q 3))) := by
  have hR0_4 : traceR0 energy t ^ 4 =
      ∑ q : Fin 4 → ι, Real.exp (-(t : ℝ) * (energy (q 0) + energy (q 1) + energy (q 2) + energy (q 3))) := by
    unfold traceR0
    have hpow : (∑ i : ι, Real.exp (-(t : ℝ) * energy i)) ^ 4 =
        ∏ _k : Fin 4, ∑ i : ι, Real.exp (-(t : ℝ) * energy i) := by
      simp [Finset.prod_const]
    rw [hpow, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fin.prod_univ_four, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hR1_4 : traceR1 parity energy t ^ 4 =
      ∑ q : Fin 4 → ι,
        (if quadParity (parity (q 0)) (parity (q 1)) (parity (q 2)) (parity (q 3)) = .even
          then (1 : ℝ) else -1) *
        Real.exp (-(t : ℝ) * (energy (q 0) + energy (q 1) + energy (q 2) + energy (q 3))) := by
    unfold traceR1
    have hpow : (∑ i : ι, (if parity i = .even then (1 : ℝ) else -1) * Real.exp (-(t : ℝ) * energy i)) ^ 4 =
        ∏ _k : Fin 4, ∑ i : ι, (if parity i = .even then (1 : ℝ) else -1) * Real.exp (-(t : ℝ) * energy i) := by
      simp [Finset.prod_const]
    rw [hpow, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fin.prod_univ_four]
    have hmul :
        ((if parity (q 0) = .even then (1 : ℝ) else -1) * Real.exp (-(t : ℝ) * energy (q 0))) *
        ((if parity (q 1) = .even then (1 : ℝ) else -1) * Real.exp (-(t : ℝ) * energy (q 1))) *
        ((if parity (q 2) = .even then (1 : ℝ) else -1) * Real.exp (-(t : ℝ) * energy (q 2))) *
        ((if parity (q 3) = .even then (1 : ℝ) else -1) * Real.exp (-(t : ℝ) * energy (q 3))) =
        ((if parity (q 0) = .even then (1 : ℝ) else -1) * (if parity (q 1) = .even then (1 : ℝ) else -1) *
          (if parity (q 2) = .even then (1 : ℝ) else -1) * (if parity (q 3) = .even then (1 : ℝ) else -1)) *
        (Real.exp (-(t : ℝ) * energy (q 0)) * Real.exp (-(t : ℝ) * energy (q 1)) *
          Real.exp (-(t : ℝ) * energy (q 2)) * Real.exp (-(t : ℝ) * energy (q 3))) := by ring
    rw [hmul, paritySign_quad, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [hR0_4, hR1_4, ← Finset.sum_sub_distrib, Finset.sum_div]
  have hrew : (∑ q : Fin 4 → ι,
      (Real.exp (-(t : ℝ) * (energy (q 0) + energy (q 1) + energy (q 2) + energy (q 3))) -
        (if quadParity (parity (q 0)) (parity (q 1)) (parity (q 2)) (parity (q 3)) = .even
          then (1 : ℝ) else -1) *
        Real.exp (-(t : ℝ) * (energy (q 0) + energy (q 1) + energy (q 2) + energy (q 3)))) / 2) =
      ∑ q : Fin 4 → ι,
        if quadParity (parity (q 0)) (parity (q 1)) (parity (q 2)) (parity (q 3)) = .odd
        then Real.exp (-(t : ℝ) * (energy (q 0) + energy (q 1) + energy (q 2) + energy (q 3))) else 0 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    cases hqp : quadParity (parity (q 0)) (parity (q 1)) (parity (q 2)) (parity (q 3)) <;> simp
  rw [hrew, Finset.sum_filter]

/-- Below the odd-quadruple threshold `z' < 3γ`, every odd-total-parity quadruple with total energy
`≤ z'` has three unique vacua and one odd state of energy `≤ z'`, so the count of such quadruples
equals exactly `4 * oddCountFin parity energy z'`. -/
theorem sec2_odd_quadruple_count_below_3gamma
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (parity : ι → SpinParity) (energy : ι → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (i₀ : ι) (hi₀_even : parity i₀ = .even) (hi₀_zero : energy i₀ = 0)
    (hi₀_uniq : ∀ i, energy i = 0 → i = i₀)
    (heven_gap : ∀ i, parity i = .even → energy i = 0 ∨ 2 * γ ≤ energy i)
    (hodd_gap : ∀ i, parity i = .odd → γ ≤ energy i)
    (z' : ℝ) (hz' : z' < 3 * γ) :
    (Finset.univ.filter fun q : Fin 4 → ι =>
      quadParity (parity (q 0)) (parity (q 1)) (parity (q 2)) (parity (q 3)) = .odd ∧
      energy (q 0) + energy (q 1) + energy (q 2) + energy (q 3) ≤ z').card =
      4 * oddCountFin parity energy z' := by
  let S_odd : Finset ι := Finset.univ.filter fun i => parity i = .odd ∧ energy i ≤ z'
  let S_quad : Finset (Fin 4 → ι) := Finset.univ.filter fun q : Fin 4 → ι =>
    quadParity (parity (q 0)) (parity (q 1)) (parity (q 2)) (parity (q 3)) = .odd ∧
    energy (q 0) + energy (q 1) + energy (q 2) + energy (q 3) ≤ z'
  have hcard_prod : ((Finset.univ : Finset (Fin 4)) ×ˢ S_odd).card = 4 * S_odd.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  change S_quad.card = 4 * S_odd.card
  rw [← hcard_prod]
  symm
  refine Finset.card_bij (fun (p : Fin 4 × ι) _ => Function.update (fun _ : Fin 4 => i₀) p.1 p.2) ?_ ?_ ?_
  · -- Maps into `S_quad`
    rintro ⟨k, i⟩ hp
    have hi_odd : parity i = .odd := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2.1
    have hi_le : energy i ≤ z' := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · fin_cases k <;> simp [Function.update, hi₀_even, hi_odd, quadParity, parityAdd]
    · fin_cases k <;> simp [Function.update, hi₀_zero, hi_le]
  · -- Injective
    rintro ⟨k₁, i₁⟩ hp₁ ⟨k₂, i₂⟩ hp₂ hEq
    have hi₁_odd : parity i₁ = .odd := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2.1
    have hi₁_ne : i₁ ≠ i₀ := fun h => by rw [h, hi₀_even] at hi₁_odd; exact SpinParity.noConfusion hi₁_odd
    have hk : k₁ = k₂ := by
      by_contra hne
      have hval := congrFun hEq k₁
      simp [Function.update, hne] at hval
      exact hi₁_ne hval
    subst hk
    have hval := congrFun hEq k₁
    simp [Function.update] at hval
    exact Prod.ext rfl hval
  · -- Surjective via `sec2_odd_quadruple_threshold`
    intro q hq
    have ⟨hodd, hE_le⟩ := (Finset.mem_filter.mp hq).2
    have hspec : ∀ j : Fin 4,
        (parity (q j) = .even ∧ energy (q j) = 0) ∨
        (parity (q j) = .even ∧ 2 * γ ≤ energy (q j)) ∨
        (parity (q j) = .odd ∧ γ ≤ energy (q j)) := by
      intro j
      cases hp : parity (q j)
      · rcases heven_gap (q j) hp with h0 | h2g
        · exact Or.inl ⟨rfl, h0⟩
        · exact Or.inr (Or.inl ⟨rfl, h2g⟩)
      · exact Or.inr (Or.inr ⟨rfl, hodd_gap (q j) hp⟩)
    -- Contrapositive of `sec2_odd_quadruple_threshold`: at most 1 slot has `energy (q j) > 0`
    have hlt2 : (if energy (q 0) > 0 then 1 else 0) + (if energy (q 1) > 0 then 1 else 0) +
        (if energy (q 2) > 0 then 1 else 0) + (if energy (q 3) > 0 then 1 else 0) < 2 := by
      by_contra hge2
      push Not at hge2
      have h3g := sec2_odd_quadruple_threshold γ hγ
        (parity (q 0)) (parity (q 1)) (parity (q 2)) (parity (q 3))
        (energy (q 0)) (energy (q 1)) (energy (q 2)) (energy (q 3))
        hodd (hspec 0) (hspec 1) (hspec 2) (hspec 3) hge2
      linarith
    have henergy_nn : ∀ j : Fin 4, 0 ≤ energy (q j) := fun j => by
      rcases hspec j with ⟨_, h0⟩ | ⟨_, h2g⟩ | ⟨_, hg⟩ <;> linarith
    -- At least one slot has `energy > 0` (otherwise all 4 are `i₀`, even)
    have hex_pos : ∃ k : Fin 4, 0 < energy (q k) := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ j : Fin 4, q j = i₀ := fun j =>
        hi₀_uniq (q j) (le_antisymm (hno j) (henergy_nn j))
      have hev : quadParity (parity (q 0)) (parity (q 1)) (parity (q 2)) (parity (q 3)) = .even := by
        simp [hall0, hi₀_even, quadParity, parityAdd]
      rw [hev] at hodd
      exact SpinParity.noConfusion hodd
    obtain ⟨k, hk_pos⟩ := hex_pos
    have hother0 : ∀ j : Fin 4, j ≠ k → q j = i₀ := by
      intro j hjk
      have hj_le0 : energy (q j) ≤ 0 := by
        by_contra hj_pos
        push Not at hj_pos
        fin_cases k <;> fin_cases j <;> (try exact absurd rfl hjk) <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk_pos hj_pos;
           split_ifs at hlt2 <;> linarith)
      exact hi₀_uniq (q j) (le_antisymm hj_le0 (henergy_nn j))
    have hq_eq : q = Function.update (fun _ : Fin 4 => i₀) k (q k) := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [Function.update]
      · simp [Function.update, hjk, hother0 j hjk]
    have hqk_odd : parity (q k) = .odd := by
      cases hp : parity (q k)
      · exfalso
        have hev : quadParity (parity (q 0)) (parity (q 1)) (parity (q 2)) (parity (q 3)) = .even := by
          rw [hq_eq]
          fin_cases k <;>
            (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hp ⊢;
             simp [Function.update, hi₀_even, hp, quadParity, parityAdd])
        rw [hev] at hodd; exact SpinParity.noConfusion hodd
      · rfl
    have hqk_le : energy (q k) ≤ z' := by
      have hsum_eq : energy (q 0) + energy (q 1) + energy (q 2) + energy (q 3) = energy (q k) := by
        rw [hq_eq]; fin_cases k <;> simp [Function.update, hi₀_zero]
      linarith
    exact ⟨(k, q k), Finset.mem_product.mpr ⟨Finset.mem_univ k,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqk_odd, hqk_le⟩⟩, hq_eq.symm⟩

/-- **Section 2.3 (Exact Binomial-Filter Odd-State Step from Finite-Volume Traces):**
Applies the polynomial filter `binomFilter D j0` (`Sec2DyadicFilter.lean`) to the trace-doubling
error `η_tr` between `(parity₂, energy₂)` (at width `2w`) and `(parity₁, energy₁)` (at width `w`)
to deduce the paper's additive recursion
`(1 - ε_low) N⁻_{2w}(z) ≤ 4 N⁻_w(z + h) + ε_up R^0_w(L)⁴ + 3^D η_tr`. -/
theorem sec2_dyadic_filter_step
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    (parity₁ : ι₁ → SpinParity) (energy₁ : ι₁ → ℝ)
    (parity₂ : ι₂ → SpinParity) (energy₂ : ι₂ → ℝ)
    (γ : ℝ) (hγ : 0 < γ)
    (i₀ : ι₁) (hi₀_even : parity₁ i₀ = .even) (hi₀_zero : energy₁ i₀ = 0)
    (hi₀_uniq : ∀ i, energy₁ i = 0 → i = i₀)
    (heven₁_gap : ∀ i, parity₁ i = .even → energy₁ i = 0 ∨ 2 * γ ≤ energy₁ i)
    (hodd₁_gap : ∀ i, parity₁ i = .odd → γ ≤ energy₁ i)
    (hodd₂_nn : ∀ i, parity₂ i = .odd → 0 ≤ energy₂ i)
    (D j0 L : ℕ) (hLj0 : L ≤ j0) (hj0D : j0 ≤ D) (hLD : L < D)
    (z h ε_low ε_up η_tr : ℝ) (hz_h : z + h < 3 * γ)
    (hη_tr : 0 ≤ η_tr) (_hε_low_nn : 0 ≤ ε_low) (hε_up_nn : 0 ≤ ε_up)
    (htrace_diff : ∀ t ∈ Finset.Icc j0 D,
      |traceR0 energy₂ t - traceR0 energy₁ t ^ 4| ≤ η_tr ∧
      |traceR1 parity₂ energy₂ t - traceR1 parity₁ energy₁ t ^ 4| ≤ η_tr)
    (hlow_thresh : (j0 : ℝ) / (D : ℝ) ≤ Real.exp (-z))
    (hlow_tail : Real.exp (-2 * (D : ℝ) * (Real.exp (-z) - (j0 : ℝ) / (D : ℝ)) ^ 2) ≤ ε_low)
    (hup_thresh : Real.exp (-(z + h)) ≤ ((j0 - L : ℕ) : ℝ) / ((D - L : ℕ) : ℝ))
    (hup_tail : (D : ℝ) ^ L *
      Real.exp (-2 * ((D - L : ℕ) : ℝ) *
        (((j0 - L : ℕ) : ℝ) / ((D - L : ℕ) : ℝ) - Real.exp (-(z + h))) ^ 2) ≤ ε_up) :
    (1 - ε_low) * (oddCountFin parity₂ energy₂ z : ℝ) ≤
      4 * (oddCountFin parity₁ energy₁ (z + h) : ℝ) +
        ε_up * traceR0 energy₁ L ^ 4 + (3 : ℝ) ^ D * η_tr := by
  have hD_pos : 0 < D := lt_of_le_of_lt (Nat.zero_le L) hLD
  obtain ⟨c, hc_poly, hc_l1⟩ := binomFilter_poly_l1_bound D j0
  let oddSet₂ : Finset ι₂ := Finset.univ.filter fun i => parity₂ i = .odd
  let oddQuad₁ : Finset (Fin 4 → ι₁) := Finset.univ.filter fun q : Fin 4 → ι₁ =>
    quadParity (parity₁ (q 0)) (parity₁ (q 1)) (parity₁ (q 2)) (parity₁ (q 3)) = .odd
  let E_quad : (Fin 4 → ι₁) → ℝ := fun q => energy₁ (q 0) + energy₁ (q 1) + energy₁ (q 2) + energy₁ (q 3)
  -- Step 1: Lower bound on the `2w` filtered odd trace
  have hsum2 : (∑ t ∈ Finset.Icc j0 D, c t * ((traceR0 energy₂ t - traceR1 parity₂ energy₂ t) / 2)) =
      ∑ i ∈ oddSet₂, binomFilter D j0 (Real.exp (-energy₂ i)) := by
    have hrew : ∀ t ∈ Finset.Icc j0 D,
        c t * ((traceR0 energy₂ t - traceR1 parity₂ energy₂ t) / 2) =
        ∑ i ∈ oddSet₂, c t * (Real.exp (-energy₂ i)) ^ t := by
      intro t _
      rw [sec2_odd_half_diff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Real.exp_nat_mul]; congr 2; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => (hc_poly _).symm
  have hlhs_lb : (1 - ε_low) * (oddCountFin parity₂ energy₂ z : ℝ) ≤
      ∑ i ∈ oddSet₂, binomFilter D j0 (Real.exp (-energy₂ i)) := by
    let S₂ : Finset ι₂ := Finset.univ.filter fun i => parity₂ i = .odd ∧ energy₂ i ≤ z
    have hS₂_sub : S₂ ⊆ oddSet₂ := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
    calc (1 - ε_low) * (oddCountFin parity₂ energy₂ z : ℝ)
        = ∑ _i ∈ S₂, (1 - ε_low) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
      _ ≤ ∑ i ∈ S₂, binomFilter D j0 (Real.exp (-energy₂ i)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have ⟨hodd_i, hle_i⟩ := (Finset.mem_filter.mp hi).2
          have hx0 : 0 ≤ Real.exp (-energy₂ i) := le_of_lt (Real.exp_pos _)
          have hx1 : Real.exp (-energy₂ i) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hodd₂_nn i hodd_i])
          have hx_ge : Real.exp (-z) ≤ Real.exp (-energy₂ i) := Real.exp_le_exp.mpr (by linarith)
          have hhoef := binomFilter_hoeffding_lower D j0 hD_pos hj0D (Real.exp (-energy₂ i))
            hx0 hx1 (le_trans hlow_thresh hx_ge)
          have hsq_le : (Real.exp (-z) - (j0 : ℝ) / (D : ℝ)) ^ 2 ≤
              (Real.exp (-energy₂ i) - (j0 : ℝ) / (D : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
          have hexp_le : Real.exp (-2 * (D : ℝ) * (Real.exp (-energy₂ i) - (j0 : ℝ) / (D : ℝ)) ^ 2) ≤
              Real.exp (-2 * (D : ℝ) * (Real.exp (-z) - (j0 : ℝ) / (D : ℝ)) ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) D])
          linarith
      _ ≤ ∑ i ∈ oddSet₂, binomFilter D j0 (Real.exp (-energy₂ i)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hS₂_sub fun i hi _ => ?_
          have hodd_i : parity₂ i = .odd := (Finset.mem_filter.mp hi).2
          exact (binomFilter_mem_Icc D j0 _ (le_of_lt (Real.exp_pos _))
            (Real.exp_le_one_iff.mpr (by linarith [hodd₂_nn i hodd_i]))).1
  -- Step 2: Trace-comparison transfer via `∑ |c t| ≤ 3^D`
  have htransfer :
      (∑ t ∈ Finset.Icc j0 D, c t * ((traceR0 energy₂ t - traceR1 parity₂ energy₂ t) / 2)) ≤
      (∑ t ∈ Finset.Icc j0 D, c t * ((traceR0 energy₁ t ^ 4 - traceR1 parity₁ energy₁ t ^ 4) / 2)) +
        (3 : ℝ) ^ D * η_tr := by
    have hdiff_sum :
        (∑ t ∈ Finset.Icc j0 D, c t * ((traceR0 energy₂ t - traceR1 parity₂ energy₂ t) / 2)) -
        (∑ t ∈ Finset.Icc j0 D, c t * ((traceR0 energy₁ t ^ 4 - traceR1 parity₁ energy₁ t ^ 4) / 2)) ≤
        (3 : ℝ) ^ D * η_tr := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ t ∈ Finset.Icc j0 D,
            (c t * ((traceR0 energy₂ t - traceR1 parity₂ energy₂ t) / 2) -
             c t * ((traceR0 energy₁ t ^ 4 - traceR1 parity₁ energy₁ t ^ 4) / 2))
          ≤ ∑ t ∈ Finset.Icc j0 D, |c t| * η_tr := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ⟨h0, h1⟩ := htrace_diff t ht
            have htd : |((traceR0 energy₂ t - traceR1 parity₂ energy₂ t) / 2) -
                ((traceR0 energy₁ t ^ 4 - traceR1 parity₁ energy₁ t ^ 4) / 2)| ≤ η_tr := by
              have hrew : ((traceR0 energy₂ t - traceR1 parity₂ energy₂ t) / 2) -
                  ((traceR0 energy₁ t ^ 4 - traceR1 parity₁ energy₁ t ^ 4) / 2) =
                  ((traceR0 energy₂ t - traceR0 energy₁ t ^ 4) -
                    (traceR1 parity₂ energy₂ t - traceR1 parity₁ energy₁ t ^ 4)) / 2 := by ring
              rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have htri := abs_sub (traceR0 energy₂ t - traceR0 energy₁ t ^ 4)
                (traceR1 parity₂ energy₂ t - traceR1 parity₁ energy₁ t ^ 4)
              linarith
            have hfac : c t * ((traceR0 energy₂ t - traceR1 parity₂ energy₂ t) / 2) -
                c t * ((traceR0 energy₁ t ^ 4 - traceR1 parity₁ energy₁ t ^ 4) / 2) =
                c t * (((traceR0 energy₂ t - traceR1 parity₂ energy₂ t) / 2) -
                  ((traceR0 energy₁ t ^ 4 - traceR1 parity₁ energy₁ t ^ 4) / 2)) := by ring
            rw [hfac]
            calc c t * (((traceR0 energy₂ t - traceR1 parity₂ energy₂ t) / 2) -
                    ((traceR0 energy₁ t ^ 4 - traceR1 parity₁ energy₁ t ^ 4) / 2))
                ≤ |c t * (((traceR0 energy₂ t - traceR1 parity₂ energy₂ t) / 2) -
                    ((traceR0 energy₁ t ^ 4 - traceR1 parity₁ energy₁ t ^ 4) / 2))| := le_abs_self _
              _ = |c t| * |((traceR0 energy₂ t - traceR1 parity₂ energy₂ t) / 2) -
                    ((traceR0 energy₁ t ^ 4 - traceR1 parity₁ energy₁ t ^ 4) / 2)| := abs_mul _ _
              _ ≤ |c t| * η_tr := mul_le_mul_of_nonneg_left htd (abs_nonneg _)
        _ = (∑ t ∈ Finset.Icc j0 D, |c t|) * η_tr := (Finset.sum_mul _ _ _).symm
        _ ≤ (3 : ℝ) ^ D * η_tr := mul_le_mul_of_nonneg_right hc_l1 hη_tr
    linarith
  -- Step 3: Upper bound on the `w` filtered odd-quadruple trace
  have hsum1 : (∑ t ∈ Finset.Icc j0 D, c t * ((traceR0 energy₁ t ^ 4 - traceR1 parity₁ energy₁ t ^ 4) / 2)) =
      ∑ q ∈ oddQuad₁, binomFilter D j0 (Real.exp (-E_quad q)) := by
    have hrew : ∀ t ∈ Finset.Icc j0 D,
        c t * ((traceR0 energy₁ t ^ 4 - traceR1 parity₁ energy₁ t ^ 4) / 2) =
        ∑ q ∈ oddQuad₁, c t * (Real.exp (-E_quad q)) ^ t := by
      intro t _
      rw [sec2_odd_quadruple_half_diff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Real.exp_nat_mul]; congr 2; dsimp only [E_quad]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => (hc_poly _).symm
  have hE_nn : ∀ q : Fin 4 → ι₁, 0 ≤ E_quad q := by
    intro q
    have h1 : ∀ j : Fin 4, 0 ≤ energy₁ (q j) := fun j => by
      cases hp : parity₁ (q j)
      · rcases heven₁_gap (q j) hp with h0 | h2g <;> linarith
      · linarith [hodd₁_gap (q j) hp]
    dsimp only [E_quad]; linarith [h1 0, h1 1, h1 2, h1 3]
  let lowQuad : Finset (Fin 4 → ι₁) := oddQuad₁.filter fun q => E_quad q ≤ z + h
  let highQuad : Finset (Fin 4 → ι₁) := oddQuad₁.filter fun q => ¬ (E_quad q ≤ z + h)
  have hsplit_quad : (∑ q ∈ oddQuad₁, binomFilter D j0 (Real.exp (-E_quad q))) =
      (∑ q ∈ lowQuad, binomFilter D j0 (Real.exp (-E_quad q))) +
      (∑ q ∈ highQuad, binomFilter D j0 (Real.exp (-E_quad q))) :=
    (Finset.sum_filter_add_sum_filter_not oddQuad₁ (fun q => E_quad q ≤ z + h) _).symm
  have hlow_ub : (∑ q ∈ lowQuad, binomFilter D j0 (Real.exp (-E_quad q))) ≤
      4 * (oddCountFin parity₁ energy₁ (z + h) : ℝ) := by
    have hcard_eq : lowQuad.card = 4 * oddCountFin parity₁ energy₁ (z + h) := by
      have hset_eq : lowQuad = Finset.univ.filter fun q : Fin 4 → ι₁ =>
          quadParity (parity₁ (q 0)) (parity₁ (q 1)) (parity₁ (q 2)) (parity₁ (q 3)) = .odd ∧
          energy₁ (q 0) + energy₁ (q 1) + energy₁ (q 2) + energy₁ (q 3) ≤ z + h := by
        ext q; simp [lowQuad, oddQuad₁, E_quad]
      rw [hset_eq]
      exact sec2_odd_quadruple_count_below_3gamma parity₁ energy₁ γ hγ i₀ hi₀_even hi₀_zero
        hi₀_uniq heven₁_gap hodd₁_gap (z + h) hz_h
    calc ∑ q ∈ lowQuad, binomFilter D j0 (Real.exp (-E_quad q))
        ≤ ∑ _q ∈ lowQuad, (1 : ℝ) := by
          refine Finset.sum_le_sum fun q _ =>
            (binomFilter_mem_Icc D j0 _ (le_of_lt (Real.exp_pos _))
              (Real.exp_le_one_iff.mpr (by linarith [hE_nn q]))).2
      _ = (lowQuad.card : ℝ) := by simp
      _ = 4 * (oddCountFin parity₁ energy₁ (z + h) : ℝ) := by rw [hcard_eq]; push_cast; ring
  have hhigh_ub : (∑ q ∈ highQuad, binomFilter D j0 (Real.exp (-E_quad q))) ≤
      ε_up * traceR0 energy₁ L ^ 4 := by
    have hR0_L4 : traceR0 energy₁ L ^ 4 = ∑ q : Fin 4 → ι₁, Real.exp (-(L : ℝ) * E_quad q) := by
      unfold traceR0
      have hpow : (∑ i : ι₁, Real.exp (-(L : ℝ) * energy₁ i)) ^ 4 =
          ∏ _k : Fin 4, ∑ i : ι₁, Real.exp (-(L : ℝ) * energy₁ i) := by simp [Finset.prod_const]
      rw [hpow, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Fin.prod_univ_four, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp only [E_quad]; ring
    calc ∑ q ∈ highQuad, binomFilter D j0 (Real.exp (-E_quad q))
        ≤ ∑ q ∈ highQuad, ε_up * Real.exp (-(L : ℝ) * E_quad q) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hgt : z + h < E_quad q := not_le.mp (Finset.mem_filter.mp hq).2
          have hx0 : 0 ≤ Real.exp (-E_quad q) := le_of_lt (Real.exp_pos _)
          have hx1 : Real.exp (-E_quad q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hE_nn q])
          have hx_le_zh : Real.exp (-E_quad q) ≤ Real.exp (-(z + h)) := Real.exp_le_exp.mpr (by linarith)
          have hres := binomFilter_reserved_L_upper D j0 L hLj0 hj0D hLD (Real.exp (-E_quad q))
            hx0 hx1 (le_trans hx_le_zh hup_thresh)
          have hpow_exp : (Real.exp (-E_quad q)) ^ L = Real.exp (-(L : ℝ) * E_quad q) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [hpow_exp] at hres
          have hsq_le : (((j0 - L : ℕ) : ℝ) / ((D - L : ℕ) : ℝ) - Real.exp (-(z + h))) ^ 2 ≤
              (((j0 - L : ℕ) : ℝ) / ((D - L : ℕ) : ℝ) - Real.exp (-E_quad q)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
          have hexp_le :
              Real.exp (-2 * ((D - L : ℕ) : ℝ) *
                (((j0 - L : ℕ) : ℝ) / ((D - L : ℕ) : ℝ) - Real.exp (-E_quad q)) ^ 2) ≤
              Real.exp (-2 * ((D - L : ℕ) : ℝ) *
                (((j0 - L : ℕ) : ℝ) / ((D - L : ℕ) : ℝ) - Real.exp (-(z + h))) ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (D - L)])
          have hcoeff_le : (D : ℝ) ^ L *
              Real.exp (-2 * ((D - L : ℕ) : ℝ) *
                (((j0 - L : ℕ) : ℝ) / ((D - L : ℕ) : ℝ) - Real.exp (-E_quad q)) ^ 2) ≤ ε_up :=
            le_trans (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (Nat.cast_nonneg D) L)) hup_tail
          have hrearr : (D : ℝ) ^ L * Real.exp (-(L : ℝ) * E_quad q) *
              Real.exp (-2 * ((D - L : ℕ) : ℝ) *
                (((j0 - L : ℕ) : ℝ) / ((D - L : ℕ) : ℝ) - Real.exp (-E_quad q)) ^ 2) =
              ((D : ℝ) ^ L * Real.exp (-2 * ((D - L : ℕ) : ℝ) *
                (((j0 - L : ℕ) : ℝ) / ((D - L : ℕ) : ℝ) - Real.exp (-E_quad q)) ^ 2)) *
              Real.exp (-(L : ℝ) * E_quad q) := by ring
          rw [hrearr] at hres
          exact le_trans hres (mul_le_mul_of_nonneg_right hcoeff_le (le_of_lt (Real.exp_pos _)))
      _ = ε_up * ∑ q ∈ highQuad, Real.exp (-(L : ℝ) * E_quad q) := (Finset.mul_sum _ _ _).symm
      _ ≤ ε_up * ∑ q : Fin 4 → ι₁, Real.exp (-(L : ℝ) * E_quad q) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun q _ _ => le_of_lt (Real.exp_pos _)) hε_up_nn
      _ = ε_up * traceR0 energy₁ L ^ 4 := by rw [hR0_L4]
  linarith

/-! #### Part 3: Explicit Dyadic Parameter Schedule (`D = ⌊√w⌋`, `h = D^{-1/8}`) & Summability -/

private lemma one_sub_exp_neg_ge_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) := by
  -- `e^u ≥ 1 + u`, and `1 - e^{-u} = (e^u - 1) / e^u ≥ u / e^u`; even simpler:
  -- `e^{-u} ≤ 1 / (1 + u)` (from `1 + u ≤ e^u`), and for `0 ≤ u ≤ 1`, `1 / (1 + u) ≤ 1 - u / 2`!
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpos : 0 < 1 + u := by linarith
  have hinv : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hpos h1
  have hrat : 1 / (1 + u) ≤ 1 - u / 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

private lemma nat_sqrt_pow2_ge (n : ℕ) : 2 ^ (n / 2) ≤ Nat.sqrt (2 ^ n) := by
  rw [Nat.le_sqrt]
  have h1 : 2 ^ (n / 2) * 2 ^ (n / 2) = 2 ^ (n / 2 + n / 2) := (pow_add 2 _ _).symm
  rw [h1]
  exact Nat.pow_le_pow_right (by omega) (by omega)

private lemma nat_sqrt_pow2_le (n : ℕ) : Nat.sqrt (2 ^ n) ≤ 2 ^ n := by
  have h1 := Nat.sqrt_le (2 ^ n)
  have hpos : 1 ≤ Nat.sqrt (2 ^ n) := Nat.le_sqrt.mpr (by have := Nat.one_le_two_pow (n := n); omega)
  nlinarith

private lemma geom_sum_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  rw [geom_sum_eq (ne_of_lt hr1)]
  have h1mr : 0 < 1 - r := by linarith
  have hrm1 : r - 1 ≠ 0 := by linarith
  have hpow_nn : 0 ≤ r ^ n := pow_nonneg hr0 n
  have hrew : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    field_simp [hrm1, ne_of_gt h1mr]; ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1mr)

private lemma rpow_neg_eighth_le (D : ℕ) (n : ℕ) (hD : 2 ^ (n / 2) ≤ D) :
    (D : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ (n - 1) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n / 2) := by positivity
  have hD_ge : (2 : ℝ) ^ (n / 2) ≤ (D : ℝ) := by exact_mod_cast hD
  have h1 : (D : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ((2 : ℝ) ^ (n / 2)) ^ (-(1 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos h2pos hD_ge (by norm_num)
  have h2 : ((2 : ℝ) ^ (n / 2)) ^ (-(1 / 8 : ℝ)) = (2 : ℝ) ^ (-(1 / 8 : ℝ) * ((n / 2 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have h3 : ((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ (n - 1) =
      (2 : ℝ) ^ (-(1 / 16 : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h2] at h1
  rw [h3]
  refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_)
  have hnat : n - 1 ≤ 2 * (n / 2) := by omega
  have hreal : ((n - 1 : ℕ) : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

private lemma dyadic_filter_params_check
    (D Lk : ℕ) (z y y₁ c_low c_up c_exp : ℝ)
    (hy_pos : 0 < y) (hyz : y ≤ z)
    (hc_low_eq : c_low = Real.exp (-y₁) / 8)
    (hc_up_eq : c_up = Real.exp (-(y₁ + 1)) / 4)
    (hc_exp_eq : c_exp = min (2 * c_low ^ 2) (c_up ^ 2 / 2))
    (hD_2L : 2 * Lk + 2 ≤ D)
    (hLk_exp : (Lk : ℝ) ≤ (D : ℝ) * Real.exp (-(y₁ + 1)))
    (h : ℝ) (hh_eq : h = (D : ℝ) ^ (-(1 / 8 : ℝ)))
    (hh_le1 : h ≤ 1) (hzs : z + h ≤ y₁)
    (h1D : 1 / (D : ℝ) ≤ c_low * h)
    (hLD_le : (Lk : ℝ) / (D : ℝ) ≤ c_up * h)
    (hDL_abs : (D : ℝ) ^ Lk * Real.exp (-c_exp * (D : ℝ) ^ (3 / 4 : ℝ)) ≤
      Real.exp (-(c_exp / 2) * (D : ℝ) ^ (3 / 4 : ℝ))) :
    let j0 := Nat.ceil ((D : ℝ) * Real.exp (-z - h / 2))
    Lk ≤ j0 ∧ j0 ≤ D ∧ Lk < D ∧
    (j0 : ℝ) / (D : ℝ) ≤ Real.exp (-z) ∧
    Real.exp (-2 * (D : ℝ) * (Real.exp (-z) - (j0 : ℝ) / (D : ℝ)) ^ 2) ≤
      Real.exp (-c_exp * (D : ℝ) ^ (3 / 4 : ℝ)) ∧
    Real.exp (-(z + h)) ≤ ((j0 - Lk : ℕ) : ℝ) / ((D - Lk : ℕ) : ℝ) ∧
    (D : ℝ) ^ Lk *
      Real.exp (-2 * ((D - Lk : ℕ) : ℝ) *
        (((j0 - Lk : ℕ) : ℝ) / ((D - Lk : ℕ) : ℝ) - Real.exp (-(z + h))) ^ 2) ≤
      Real.exp (-(c_exp / 2) * (D : ℝ) ^ (3 / 4 : ℝ)) := by
  intro j0
  have hLD : Lk < D := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_nn : 0 ≤ h := by rw [hh_eq]; exact Real.rpow_nonneg (Nat.cast_nonneg D) _
  have hc_low : 0 < c_low := by rw [hc_low_eq]; positivity
  have hc_up : 0 < c_up := by rw [hc_up_eq]; positivity
  have hLj0 : Lk ≤ j0 := by
    have h2 : Real.exp (-(y₁ + 1)) ≤ Real.exp (-z - h / 2) := Real.exp_le_exp.mpr (by linarith)
    have h3 : (Lk : ℝ) ≤ (j0 : ℝ) :=
      le_trans (le_trans hLk_exp (mul_le_mul_of_nonneg_left h2 (le_of_lt hD_pos))) (Nat.le_ceil _)
    exact_mod_cast h3
  have hj0D : j0 ≤ D := by
    refine Nat.ceil_le.mpr ?_
    have hexp_le1 : Real.exp (-z - h / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have hD_pow : (D : ℝ) * h ^ 2 = (D : ℝ) ^ (3 / 4 : ℝ) := by
    calc (D : ℝ) * h ^ 2
        = (D : ℝ) ^ (1 : ℝ) * (D : ℝ) ^ (-(1 / 8 : ℝ) * (2 : ℕ)) := by
            rw [hh_eq, Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hD_pos)]
      _ = (D : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hD_pos]; norm_num
  have hlow_margin : c_low * h ≤ Real.exp (-z) - (j0 : ℝ) / (D : ℝ) := by
    have hj0_ub : (j0 : ℝ) < (D : ℝ) * Real.exp (-z - h / 2) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hdiv_ub : (j0 : ℝ) / (D : ℝ) ≤ Real.exp (-z - h / 2) + 1 / (D : ℝ) := by
      have h1 := div_le_div_of_nonneg_right (le_of_lt hj0_ub) (le_of_lt hD_pos)
      have h2 : ((D : ℝ) * Real.exp (-z - h / 2) + 1) / (D : ℝ) =
          Real.exp (-z - h / 2) + 1 / (D : ℝ) := by field_simp [ne_of_gt hD_pos]
      linarith
    have hdiff_exp : 2 * c_low * h ≤ Real.exp (-z) - Real.exp (-z - h / 2) := by
      have hfac : Real.exp (-z) - Real.exp (-z - h / 2) =
          Real.exp (-z) * (1 - Real.exp (-(h / 2))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        have hsub : -z + -(h / 2) = -z - h / 2 := by ring
        rw [hsub]
      rw [hfac]
      have h1 := one_sub_exp_neg_ge_half (by linarith : 0 ≤ h / 2) (by linarith : h / 2 ≤ 1)
      have h2 : Real.exp (-y₁) ≤ Real.exp (-z) := Real.exp_le_exp.mpr (by linarith)
      have h3 := mul_le_mul h2 h1 (by linarith) (le_of_lt (Real.exp_pos _))
      rw [hc_low_eq]; linarith
    linarith
  have hlow_thresh : (j0 : ℝ) / (D : ℝ) ≤ Real.exp (-z) := by
    have := mul_nonneg (le_of_lt hc_low) hh_nn; linarith
  have hlow_tail : Real.exp (-2 * (D : ℝ) * (Real.exp (-z) - (j0 : ℝ) / (D : ℝ)) ^ 2) ≤
      Real.exp (-c_exp * (D : ℝ) ^ (3 / 4 : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : (c_low * h) ^ 2 ≤ (Real.exp (-z) - (j0 : ℝ) / (D : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (le_of_lt hc_low) hh_nn) hlow_margin 2
    have hc_le : c_exp ≤ 2 * c_low ^ 2 := by rw [hc_exp_eq]; exact min_le_left _ _
    have hcalc : (2 * c_low ^ 2) * (D : ℝ) ^ (3 / 4 : ℝ) = 2 * (D : ℝ) * (c_low * h) ^ 2 := by
      rw [← hD_pow]; ring
    have h1 := mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg (le_of_lt hD_pos) (3 / 4 : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 2 * (D : ℝ))
    linarith
  have hup_margin : c_up * h ≤ ((j0 - Lk : ℕ) : ℝ) / ((D - Lk : ℕ) : ℝ) - Real.exp (-(z + h)) := by
    have hfrac_ge : (j0 : ℝ) / (D : ℝ) - (Lk : ℝ) / (D : ℝ) ≤ ((j0 - Lk : ℕ) : ℝ) / ((D - Lk : ℕ) : ℝ) := by
      rw [Nat.cast_sub hLj0, Nat.cast_sub (le_of_lt hLD), ← sub_div]
      have hsub_pos : (0 : ℝ) < (D : ℝ) - (Lk : ℝ) := by
        have : (Lk : ℝ) < (D : ℝ) := Nat.cast_lt.mpr hLD; linarith
      exact div_le_div_of_nonneg_left
        (by have : (Lk : ℝ) ≤ (j0 : ℝ) := Nat.cast_le.mpr hLj0; linarith)
        hsub_pos (by have : (0 : ℝ) ≤ (Lk : ℝ) := Nat.cast_nonneg Lk; linarith)
    have hj0_lb : Real.exp (-z - h / 2) ≤ (j0 : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ hD_pos, mul_comm]; exact Nat.le_ceil _
    have hdiff_exp : 2 * c_up * h ≤ Real.exp (-z - h / 2) - Real.exp (-(z + h)) := by
      have hfac : Real.exp (-z - h / 2) - Real.exp (-(z + h)) =
          Real.exp (-(z + h)) * (Real.exp (h / 2) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        have hadd : -(z + h) + h / 2 = -z - h / 2 := by ring
        rw [hadd]
      rw [hfac]
      have h1 : h / 2 ≤ Real.exp (h / 2) - 1 := by linarith [Real.add_one_le_exp (h / 2)]
      have h2 : Real.exp (-(y₁ + 1)) ≤ Real.exp (-(z + h)) := Real.exp_le_exp.mpr (by linarith)
      have h3 := mul_le_mul h2 h1 (by linarith) (le_of_lt (Real.exp_pos _))
      rw [hc_up_eq]; linarith
    linarith
  have hup_thresh : Real.exp (-(z + h)) ≤ ((j0 - Lk : ℕ) : ℝ) / ((D - Lk : ℕ) : ℝ) := by
    have := mul_nonneg (le_of_lt hc_up) hh_nn; linarith
  have hup_tail : (D : ℝ) ^ Lk *
      Real.exp (-2 * ((D - Lk : ℕ) : ℝ) *
        (((j0 - Lk : ℕ) : ℝ) / ((D - Lk : ℕ) : ℝ) - Real.exp (-(z + h))) ^ 2) ≤
      Real.exp (-(c_exp / 2) * (D : ℝ) ^ (3 / 4 : ℝ)) := by
    have hstep1 : Real.exp (-2 * ((D - Lk : ℕ) : ℝ) *
        (((j0 - Lk : ℕ) : ℝ) / ((D - Lk : ℕ) : ℝ) - Real.exp (-(z + h))) ^ 2) ≤
        Real.exp (-c_exp * (D : ℝ) ^ (3 / 4 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hDL_half : (D : ℝ) / 2 ≤ ((D - Lk : ℕ) : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hLD)]
        have : (2 * Lk : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 2 * Lk ≤ D)
        linarith
      have hsq : (c_up * h) ^ 2 ≤
          (((j0 - Lk : ℕ) : ℝ) / ((D - Lk : ℕ) : ℝ) - Real.exp (-(z + h))) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (le_of_lt hc_up) hh_nn) hup_margin 2
      have hc_le : c_exp ≤ c_up ^ 2 / 2 := by rw [hc_exp_eq]; exact min_le_right _ _
      have h1 := mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg (le_of_lt hD_pos) (3 / 4 : ℝ))
      have h2 : (c_up ^ 2 / 2) * (D : ℝ) ^ (3 / 4 : ℝ) ≤ (D : ℝ) * (c_up * h) ^ 2 := by
        rw [← hD_pow]
        have hnn : 0 ≤ (D : ℝ) * (c_up * h) ^ 2 := mul_nonneg (le_of_lt hD_pos) (sq_nonneg _)
        have hhalf : (c_up ^ 2 / 2) * ((D : ℝ) * h ^ 2) = (1 / 2) * ((D : ℝ) * (c_up * h) ^ 2) := by ring
        linarith
      have h3 := mul_le_mul (by linarith : (D : ℝ) ≤ 2 * ((D - Lk : ℕ) : ℝ)) hsq (sq_nonneg _) (by positivity)
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hstep1 (pow_nonneg (le_of_lt hD_pos) Lk)) hDL_abs
  exact ⟨hLj0, hj0D, hLD, hlow_thresh, hlow_tail, hup_thresh, hup_tail⟩

/-- **Section 2.3 (Complete Derivation of the Dyadic Recursion for the Odd Count with Width-Dependent Clock `L j`):**
From finite-volume spectral families `(ι R j, parity R j, energy R j)` satisfying — eventually in
dyadic width `j` and then large mesh `R` — the odd gap `γ`, even gap `2γ`, unique vacuum `0`, a
width-dependent short-clock bound `R^0_{w, w}(L j) ≤ M_R0` (with linear `L j ≤ K * j + K`, matching
`L(w) = ⌈K log w⌉` of Zenodo 25438636 Lemma 4.3), and Eq. (2.3) twisted-trace doubling on `[L j, 2^j]`,
**constructs and proves** all data of the dyadic recursion (with explicit
`D_k = ⌊√(2^{j₀ + k})⌋`, `shift k = D_k^{-1/8}`, explicit summable `ε k`, `δ k`, and the
mesh-uniform initial count bound `C₀ = e^{L(j₀) y₁} M_R0` using only `L j₀`). -/
theorem sec2_derive_dyadic_odd_step
    (m b γ : ℝ) (_hm : 0 < m) (hmb : m ≤ b) (hb3g : b < 3 * γ) (hg_lt : γ < m)
    (ι : ℝ → ℕ → Type*) [∀ R j, Fintype (ι R j)] [∀ R j, DecidableEq (ι R j)]
    (parity : ∀ R j, ι R j → SpinParity)
    (energy : ∀ R j, ι R j → ℝ)
    (hspec : ∃ J_g : ℕ, ∀ j ≥ J_g, ∃ R_g : ℝ, ∀ R ≥ R_g, ∃ i₀ : ι R j,
      parity R j i₀ = .even ∧ energy R j i₀ = 0 ∧
      (∀ i, energy R j i = 0 → i = i₀) ∧
      (∀ i, parity R j i = .even → energy R j i = 0 ∨ 2 * γ ≤ energy R j i) ∧
      (∀ i, parity R j i = .odd → γ ≤ energy R j i))
    (L : ℕ → ℕ) (hL_pos : ∀ j, 1 ≤ L j) (hL_lin : ∃ K : ℕ, ∀ j, L j ≤ K * j + K)
    (M_R0 C_tr c' : ℝ) (hMR0 : 1 ≤ M_R0) (hCtr : 0 ≤ C_tr) (hc' : 0 < c')
    (hshort : ∃ J_s : ℕ, ∀ j ≥ J_s, ∃ R_s : ℝ, ∀ R ≥ R_s, traceR0 (energy R j) (L j) ≤ M_R0)
    (heq23 : ∃ J_t : ℕ, ∀ j ≥ J_t, ∃ R_t : ℝ, ∀ R ≥ R_t,
      ∀ t ∈ Finset.Icc (L j) (2 ^ j),
        |traceR0 (energy R (j + 1)) t - traceR0 (energy R j) t ^ 4| ≤
          C_tr * Real.exp (-c' * ((2 : ℝ) ^ j)) ∧
        |traceR1 (parity R (j + 1)) (energy R (j + 1)) t -
          traceR1 (parity R j) (energy R j) t ^ 4| ≤
          C_tr * Real.exp (-c' * ((2 : ℝ) ^ j))) :
    ∃ y y₁ : ℝ, b < y ∧ y < y₁ ∧ y₁ < 3 * m ∧
    ∃ j₀ : ℕ, ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∃ shift ε δ : ℕ → ℝ,
      (∀ k, 0 ≤ shift k) ∧ (∀ k, 0 ≤ ε k ∧ ε k < 1 / 2) ∧ (∀ k, 0 ≤ δ k) ∧
      (∃ S_tot : ℝ, S_tot < y₁ - y ∧ ∀ n : ℕ, ∑ k ∈ Finset.range n, shift k ≤ S_tot) ∧
      (∃ E_tot : ℝ, ∀ n : ℕ, ∑ k ∈ Finset.range n, (ε k + δ k / 4) ≤ E_tot) ∧
      (∀ n : ℕ, ∃ R₀ : ℝ, ∀ R ≥ R₀,
        (oddCountFin (parity R j₀) (energy R j₀) y₁ : ℝ) ≤ C₀ ∧
        ∀ k < n, ∀ z, y ≤ z → z + shift k ≤ y₁ →
          (1 - ε k) * (oddCountFin (parity R (j₀ + k + 1)) (energy R (j₀ + k + 1)) z : ℝ) ≤
            4 * (oddCountFin (parity R (j₀ + k)) (energy R (j₀ + k)) (z + shift k) : ℝ) + δ k) := by
  obtain ⟨J_g, hspec_ev⟩ := hspec
  obtain ⟨K_L, hK_L⟩ := hL_lin
  obtain ⟨J_s, hshort_ev⟩ := hshort
  obtain ⟨J_t, heq23_ev⟩ := heq23
  have hγ_pos : 0 < γ := by linarith
  let y : ℝ := (2 * b + 3 * γ) / 3
  let y₁ : ℝ := (b + 2 * (3 * γ)) / 3
  have hby : b < y := by dsimp only [y]; linarith
  have hyy₁ : y < y₁ := by dsimp only [y, y₁]; linarith
  have hy₁3g : y₁ < 3 * γ := by dsimp only [y₁]; linarith
  have hy₁3m : y₁ < 3 * m := by linarith
  have hy_pos : 0 < y := by linarith
  let c_low : ℝ := Real.exp (-y₁) / 8
  let c_up : ℝ := Real.exp (-(y₁ + 1)) / 4
  have hc_low : 0 < c_low := by dsimp only [c_low]; positivity
  have hc_up : 0 < c_up := by dsimp only [c_up]; positivity
  let c_exp : ℝ := min (2 * c_low ^ 2) (c_up ^ 2 / 2)
  have hc_exp : 0 < c_exp := lt_min (by positivity) (by positivity)
  let r_h : ℝ := (2 : ℝ) ^ (-(1 / 16 : ℝ))
  have hr_h0 : 0 < r_h := by dsimp only [r_h]; positivity
  have hr_h1 : r_h < 1 := by
    dsimp only [r_h]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hrh_tend : Tendsto (fun j : ℕ => r_h ^ j) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hr_h0) hr_h1
  let K_r : ℝ := ((K_L : ℝ) + 1)
  have hKr_pos : 0 < K_r := by dsimp only [K_r]; positivity
  -- Key polynomial-vs-root comparison: for `j ≥ 64`, `j ≤ D^{1/4}` (where `D = ⌊√(2^j)⌋`)
  have hj_le_D14 : ∀ j : ℕ, 64 ≤ j → (j : ℝ) ≤ (Nat.sqrt (2 ^ j) : ℝ) ^ (1 / 4 : ℝ) := by
    intro j hj
    have hnat : ∀ k : ℕ, 8 ≤ k → 8 * k + 7 ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
    have hk8 : 8 ≤ j / 8 := by omega
    have hjle : j ≤ 8 * (j / 8) + 7 := by omega
    have h1 : (j : ℝ) ≤ (2 : ℝ) ^ (j / 8) := by exact_mod_cast le_trans hjle (hnat (j / 8) hk8)
    have h2 : (2 : ℝ) ^ (j / 8) ≤ ((2 : ℝ) ^ (j / 2)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) (j / 8), ← Real.rpow_natCast (2 : ℝ) (j / 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
      have hnat2 : 4 * (j / 8) ≤ j / 2 := by omega
      have hreal2 : (4 : ℝ) * ((j / 8 : ℕ) : ℝ) ≤ ((j / 2 : ℕ) : ℝ) := by exact_mod_cast hnat2
      linarith
    have h3 : ((2 : ℝ) ^ (j / 2)) ^ (1 / 4 : ℝ) ≤ (Nat.sqrt (2 ^ j) : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast nat_sqrt_pow2_ge j) (by norm_num)
    exact le_trans h1 (le_trans h2 h3)
  have hLj_le_D14 : ∀ j : ℕ, 64 ≤ j → (L j : ℝ) ≤ 2 * K_r * (Nat.sqrt (2 ^ j) : ℝ) ^ (1 / 4 : ℝ) := by
    intro j hj
    have hL1 : (L j : ℝ) ≤ (K_L : ℝ) * (j : ℝ) + (K_L : ℝ) := by exact_mod_cast hK_L j
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    have h1 : (L j : ℝ) ≤ 2 * K_r * (j : ℝ) := by dsimp only [K_r]; nlinarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left (hj_le_D14 j hj) (by positivity))
  -- Extract a single large `j₀ ≥ max 64 (max J_g (max J_s J_t))` satisfying all asymptotic bounds
  have hj0_exists : ∃ j₀ : ℕ, max 64 (max J_g (max J_s J_t)) ≤ j₀ ∧
      r_h ^ (j₀ - 1) / (1 - r_h) < min (y₁ - y) (min 1 (3 * γ - y₁)) ∧
      (∀ j ≥ j₀,
        let D := Nat.sqrt (2 ^ j)
        let h := (D : ℝ) ^ (-(1 / 8 : ℝ))
        (2 * L j + 2 ≤ D) ∧
        ((L j : ℝ) ≤ (D : ℝ) * Real.exp (-(y₁ + 1))) ∧
        (1 / (D : ℝ) ≤ c_low * h) ∧
        ((L j : ℝ) / (D : ℝ) ≤ c_up * h) ∧
        (Real.exp (-c_exp * (D : ℝ) ^ (3 / 4 : ℝ)) < 1 / 2) ∧
        ((D : ℝ) ^ (L j) * Real.exp (-c_exp * (D : ℝ) ^ (3 / 4 : ℝ)) ≤
          Real.exp (-(c_exp / 2) * (D : ℝ) ^ (3 / 4 : ℝ))) ∧
        ((D : ℝ) * Real.log 3 ≤ (c' / 2) * (2 : ℝ) ^ j) ∧
        ((j : ℝ) ≤ (D : ℝ) ^ (3 / 4 : ℝ)) ∧
        ((j : ℝ) ≤ (2 : ℝ) ^ j)) := by
    have hD_top : Tendsto (fun j : ℕ => (Nat.sqrt (2 ^ j) : ℝ)) atTop atTop := by
      have h2_top : Tendsto (fun j : ℕ => (2 : ℝ) ^ (j / 2)) atTop atTop := by
        refine tendsto_atTop_atTop.mpr fun B => ?_
        obtain ⟨N, hN⟩ := exists_nat_gt B
        refine ⟨2 * N, fun j hj => ?_⟩
        have h1 : N ≤ j / 2 := by omega
        have h2 : (N : ℝ) ≤ ((j / 2 : ℕ) : ℝ) := Nat.cast_le.mpr h1
        have h3 : ((j / 2 : ℕ) : ℝ) < (2 : ℝ) ^ (j / 2) := by
          exact_mod_cast Nat.lt_two_pow_self (n := j / 2)
        linarith
      exact tendsto_atTop_mono (fun j => by exact_mod_cast nat_sqrt_pow2_ge j) h2_top
    have hD14_top : Tendsto (fun j : ℕ => (Nat.sqrt (2 ^ j) : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hD_top
    have hD58_top : Tendsto (fun j : ℕ => (Nat.sqrt (2 ^ j) : ℝ) ^ (5 / 8 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 8)).comp hD_top
    have hD34_top : Tendsto (fun j : ℕ => (Nat.sqrt (2 ^ j) : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hD_top
    have hD78_top : Tendsto (fun j : ℕ => (Nat.sqrt (2 ^ j) : ℝ) ^ (7 / 8 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp hD_top
    have htarget_pos : 0 < min (y₁ - y) (min 1 (3 * γ - y₁)) :=
      lt_min (by linarith) (lt_min zero_lt_one (by linarith))
    have hc1 : ∀ᶠ j : ℕ in atTop,
        r_h ^ (j - 1) / (1 - r_h) < min (y₁ - y) (min 1 (3 * γ - y₁)) := by
      have hlim : Tendsto (fun j : ℕ => r_h ^ (j - 1) / (1 - r_h)) atTop (nhds 0) := by
        have hsub : Tendsto (fun j : ℕ => j - 1) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun j hj => by omega⟩
        simpa using (hrh_tend.comp hsub).div_const (1 - r_h)
      exact hlim.eventually (gt_mem_nhds htarget_pos)
    have hc2 : ∀ᶠ j : ℕ in atTop, 2 * L j + 2 ≤ Nat.sqrt (2 ^ j) := by
      filter_upwards [eventually_ge_atTop 64, hD_top.eventually (eventually_ge_atTop (1 : ℝ)),
        hD34_top.eventually (eventually_ge_atTop (4 * K_r + 2))] with j hj64 hD1 hD34
      set D : ℝ := (Nat.sqrt (2 ^ j) : ℝ)
      have hD_pos : 0 < D := by linarith
      have h14_ge1 : 1 ≤ D ^ (1 / 4 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
      have hprod : D ^ (1 / 4 : ℝ) * D ^ (3 / 4 : ℝ) = D := by
        rw [← Real.rpow_add hD_pos]; norm_num
      have hLj := hLj_le_D14 j hj64
      have hineq : ((2 * L j + 2 : ℕ) : ℝ) ≤ (Nat.sqrt (2 ^ j) : ℝ) := by
        push_cast
        calc 2 * (L j : ℝ) + 2
            ≤ 4 * K_r * D ^ (1 / 4 : ℝ) + 2 * D ^ (1 / 4 : ℝ) := by linarith
          _ = (4 * K_r + 2) * D ^ (1 / 4 : ℝ) := by ring
          _ ≤ D ^ (3 / 4 : ℝ) * D ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right hD34 (by positivity)
          _ = D := by rw [mul_comm, hprod]
      exact_mod_cast hineq
    have hc3 : ∀ᶠ j : ℕ in atTop, (L j : ℝ) ≤ (Nat.sqrt (2 ^ j) : ℝ) * Real.exp (-(y₁ + 1)) := by
      filter_upwards [eventually_ge_atTop 64, hD_top.eventually (eventually_ge_atTop (1 : ℝ)),
        hD34_top.eventually (eventually_ge_atTop (2 * K_r * Real.exp (y₁ + 1)))] with j hj64 hD1 hD34
      set D : ℝ := (Nat.sqrt (2 ^ j) : ℝ)
      have hD_pos : 0 < D := by linarith
      have hprod : D ^ (1 / 4 : ℝ) * D ^ (3 / 4 : ℝ) = D := by
        rw [← Real.rpow_add hD_pos]; norm_num
      have h1 : 2 * K_r ≤ D ^ (3 / 4 : ℝ) * Real.exp (-(y₁ + 1)) := by
        have hm1 := mul_le_mul_of_nonneg_right hD34 (le_of_lt (Real.exp_pos (-(y₁ + 1))))
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm1
        exact hm1
      calc (L j : ℝ) ≤ 2 * K_r * D ^ (1 / 4 : ℝ) := hLj_le_D14 j hj64
        _ ≤ (D ^ (3 / 4 : ℝ) * Real.exp (-(y₁ + 1))) * D ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hD_pos) _)
        _ = (D ^ (1 / 4 : ℝ) * D ^ (3 / 4 : ℝ)) * Real.exp (-(y₁ + 1)) := by ring
        _ = D * Real.exp (-(y₁ + 1)) := by rw [hprod]
    have hc4 : ∀ᶠ j : ℕ in atTop,
        1 / (Nat.sqrt (2 ^ j) : ℝ) ≤ c_low * (Nat.sqrt (2 ^ j) : ℝ) ^ (-(1 / 8 : ℝ)) := by
      filter_upwards [hD_top.eventually (eventually_ge_atTop (1 : ℝ)),
        hD78_top.eventually (eventually_ge_atTop (1 / c_low))] with j hD1 hD78
      have hD_pos : (0 : ℝ) < (Nat.sqrt (2 ^ j) : ℝ) := by linarith
      have h1 : 1 ≤ c_low * (Nat.sqrt (2 ^ j) : ℝ) ^ (7 / 8 : ℝ) := by
        have h := (div_le_iff₀ hc_low).mp hD78; linarith
      have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hD_pos)
      have hrhs : c_low * (Nat.sqrt (2 ^ j) : ℝ) ^ (7 / 8 : ℝ) / (Nat.sqrt (2 ^ j) : ℝ) =
          c_low * (Nat.sqrt (2 ^ j) : ℝ) ^ (-(1 / 8 : ℝ)) := by
        rw [mul_div_assoc]; congr 1
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hD_pos]; norm_num
      rwa [hrhs] at hdiv
    have hc5 : ∀ᶠ j : ℕ in atTop,
        (L j : ℝ) / (Nat.sqrt (2 ^ j) : ℝ) ≤ c_up * (Nat.sqrt (2 ^ j) : ℝ) ^ (-(1 / 8 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 64, hD_top.eventually (eventually_ge_atTop (1 : ℝ)),
        hD58_top.eventually (eventually_ge_atTop (2 * K_r / c_up))] with j hj64 hD1 hD58
      set D : ℝ := (Nat.sqrt (2 ^ j) : ℝ)
      have hD_pos : 0 < D := by linarith
      have hprod : D ^ (1 / 4 : ℝ) * D ^ (5 / 8 : ℝ) = D ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_add hD_pos]; norm_num
      have h1 : (L j : ℝ) ≤ c_up * D ^ (7 / 8 : ℝ) := by
        have h2 : 2 * K_r ≤ c_up * D ^ (5 / 8 : ℝ) := by
          have h := (div_le_iff₀ hc_up).mp hD58; linarith
        calc (L j : ℝ) ≤ 2 * K_r * D ^ (1 / 4 : ℝ) := hLj_le_D14 j hj64
          _ ≤ (c_up * D ^ (5 / 8 : ℝ)) * D ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (le_of_lt hD_pos) _)
          _ = c_up * (D ^ (1 / 4 : ℝ) * D ^ (5 / 8 : ℝ)) := by ring
          _ = c_up * D ^ (7 / 8 : ℝ) := by rw [hprod]
      have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hD_pos)
      have hrhs : c_up * D ^ (7 / 8 : ℝ) / D = c_up * D ^ (-(1 / 8 : ℝ)) := by
        rw [mul_div_assoc]; congr 1
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hD_pos]; norm_num
      rwa [hrhs] at hdiv
    have hc6 : ∀ᶠ j : ℕ in atTop, Real.exp (-c_exp * (Nat.sqrt (2 ^ j) : ℝ) ^ (3 / 4 : ℝ)) < 1 / 2 := by
      have hlim : Tendsto (fun j : ℕ => Real.exp (-c_exp * (Nat.sqrt (2 ^ j) : ℝ) ^ (3 / 4 : ℝ)))
          atTop (nhds 0) := by
        have hbot : Tendsto (fun j : ℕ => -c_exp * (Nat.sqrt (2 ^ j) : ℝ) ^ (3 / 4 : ℝ)) atTop atBot := by
          have h1 := tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc_exp hD34_top)
          refine h1.congr fun j => ?_
          dsimp only [Function.comp_apply]; ring
        exact Real.tendsto_exp_atBot.comp hbot
      exact hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hc7 : ∀ᶠ j : ℕ in atTop,
        (Nat.sqrt (2 ^ j) : ℝ) ^ (L j) * Real.exp (-c_exp * (Nat.sqrt (2 ^ j) : ℝ) ^ (3 / 4 : ℝ)) ≤
          Real.exp (-(c_exp / 2) * (Nat.sqrt (2 ^ j) : ℝ) ^ (3 / 4 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 64, hD_top.eventually (eventually_ge_atTop (1 : ℝ)),
        hD14_top.eventually (eventually_ge_atTop (16 * K_r / c_exp))] with j hj64 hD1 hD14
      set D : ℝ := (Nat.sqrt (2 ^ j) : ℝ)
      have hD_pos : 0 < D := by linarith
      have hlog_le : Real.log D ≤ 4 * D ^ (1 / 4 : ℝ) := by
        have h1 : Real.log (D ^ (1 / 4 : ℝ)) ≤ D ^ (1 / 4 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hD_pos _)
        rw [Real.log_rpow hD_pos] at h1
        linarith
      have hD_prod : D ^ (1 / 4 : ℝ) * (D ^ (1 / 4 : ℝ) * D ^ (1 / 4 : ℝ)) = D ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]; norm_num
      have hLlog : (L j : ℝ) * Real.log D ≤ (c_exp / 2) * D ^ (3 / 4 : ℝ) := by
        have h1 : 8 * K_r ≤ (c_exp / 2) * D ^ (1 / 4 : ℝ) := by
          have h := (div_le_iff₀ hc_exp).mp hD14; linarith
        calc (L j : ℝ) * Real.log D
            ≤ (2 * K_r * D ^ (1 / 4 : ℝ)) * (4 * D ^ (1 / 4 : ℝ)) :=
              mul_le_mul (hLj_le_D14 j hj64) hlog_le (Real.log_nonneg hD1) (by positivity)
          _ = (8 * K_r) * (D ^ (1 / 4 : ℝ) * D ^ (1 / 4 : ℝ)) := by ring
          _ ≤ ((c_exp / 2) * D ^ (1 / 4 : ℝ)) * (D ^ (1 / 4 : ℝ) * D ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (c_exp / 2) * (D ^ (1 / 4 : ℝ) * (D ^ (1 / 4 : ℝ) * D ^ (1 / 4 : ℝ))) := by ring
          _ = (c_exp / 2) * D ^ (3 / 4 : ℝ) := by rw [hD_prod]
      have hDL : D ^ (L j) ≤ Real.exp ((c_exp / 2) * D ^ (3 / 4 : ℝ)) := by
        calc D ^ (L j) = Real.exp (Real.log (D ^ (L j))) := (Real.exp_log (pow_pos hD_pos _)).symm
          _ = Real.exp ((L j : ℝ) * Real.log D) := by rw [Real.log_pow]
          _ ≤ Real.exp ((c_exp / 2) * D ^ (3 / 4 : ℝ)) := Real.exp_le_exp.mpr hLlog
      calc D ^ (L j) * Real.exp (-c_exp * D ^ (3 / 4 : ℝ))
          ≤ Real.exp ((c_exp / 2) * D ^ (3 / 4 : ℝ)) * Real.exp (-c_exp * D ^ (3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hDL (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-(c_exp / 2) * D ^ (3 / 4 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hc8 : ∀ᶠ j : ℕ in atTop,
        (Nat.sqrt (2 ^ j) : ℝ) * Real.log 3 ≤ (c' / 2) * (2 : ℝ) ^ j := by
      filter_upwards [hD_top.eventually (eventually_ge_atTop (2 * Real.log 3 / c'))] with j hj
      have h1 : Real.log 3 ≤ (c' / 2) * (Nat.sqrt (2 ^ j) : ℝ) := by
        have h := (div_le_iff₀ hc').mp hj; linarith
      have hsq : (Nat.sqrt (2 ^ j) : ℝ) * (Nat.sqrt (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j := by
        exact_mod_cast Nat.sqrt_le (2 ^ j)
      calc (Nat.sqrt (2 ^ j) : ℝ) * Real.log 3
          ≤ (Nat.sqrt (2 ^ j) : ℝ) * ((c' / 2) * (Nat.sqrt (2 ^ j) : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = (c' / 2) * ((Nat.sqrt (2 ^ j) : ℝ) * (Nat.sqrt (2 ^ j) : ℝ)) := by ring
        _ ≤ (c' / 2) * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_left hsq (by linarith)
    have hc9 : ∀ᶠ j : ℕ in atTop, (j : ℝ) ≤ (Nat.sqrt (2 ^ j) : ℝ) ^ (3 / 4 : ℝ) := by
      filter_upwards [eventually_ge_atTop 64, hD_top.eventually (eventually_ge_atTop (1 : ℝ))] with j hj64 hD1
      exact le_trans (hj_le_D14 j hj64) (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num))
    have hall := (((((((hc1.and hc2).and hc3).and hc4).and hc5).and hc6).and hc7).and hc8).and hc9
    obtain ⟨J, hJ⟩ := eventually_atTop.mp hall
    let J_base : ℕ := max 64 (max J_g (max J_s J_t))
    refine ⟨max J J_base, le_max_right J J_base, (hJ (max J J_base) (le_max_left J J_base)).1.1.1.1.1.1.1.1,
      fun j hj => ?_⟩
    have hjJ : J ≤ j := le_trans (le_max_left J J_base) hj
    have h := hJ j hjJ
    exact ⟨h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
      h.1.1.1.2, h.1.1.2, h.1.2, h.2, by exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := j))⟩
  obtain ⟨j₀, hj0_base, hj0_geom, hj0_all⟩ := hj0_exists
  have hj0_64 : 64 ≤ j₀ := le_trans (le_max_left _ _) hj0_base
  have hj0_Jg : J_g ≤ j₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj0_base
  have hj0_Js : J_s ≤ j₀ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hj0_base
  have hj0_Jt : J_t ≤ j₀ := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hj0_base
  let D_seq : ℕ → ℕ := fun k => Nat.sqrt (2 ^ (j₀ + k))
  let shift : ℕ → ℝ := fun k => (D_seq k : ℝ) ^ (-(1 / 8 : ℝ))
  let ε : ℕ → ℝ := fun k => Real.exp (-c_exp * (D_seq k : ℝ) ^ (3 / 4 : ℝ))
  let δ : ℕ → ℝ := fun k =>
    Real.exp (-(c_exp / 2) * (D_seq k : ℝ) ^ (3 / 4 : ℝ)) * M_R0 ^ 4 +
      C_tr * Real.exp (-(c' / 2) * (2 : ℝ) ^ (j₀ + k))
  let C₀ : ℝ := Real.exp ((L j₀ : ℝ) * y₁) * M_R0
  refine ⟨y, y₁, hby, hyy₁, hy₁3m, j₀, C₀, by positivity, shift, ε, δ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `0 ≤ shift k`
    intro k
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · -- `0 ≤ ε k ∧ ε k < 1 / 2`
    intro k
    exact ⟨le_of_lt (Real.exp_pos _), (hj0_all (j₀ + k) (Nat.le_add_right j₀ k)).2.2.2.2.1⟩
  · -- `0 ≤ δ k`
    intro k; dsimp only [δ]; positivity
  · -- Summable `shift` with total `< y₁ - y`
    refine ⟨r_h ^ (j₀ - 1) / (1 - r_h), lt_of_lt_of_le hj0_geom (min_le_left _ _), fun n => ?_⟩
    calc ∑ k ∈ Finset.range n, shift k
        ≤ ∑ k ∈ Finset.range n, r_h ^ (j₀ - 1 + k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hsub : j₀ + k - 1 = j₀ - 1 + k := by omega
          have h1 := rpow_neg_eighth_le (D_seq k) (j₀ + k) (nat_sqrt_pow2_ge (j₀ + k))
          rwa [hsub] at h1
      _ = r_h ^ (j₀ - 1) * ∑ k ∈ Finset.range n, r_h ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => pow_add r_h (j₀ - 1) k
      _ ≤ r_h ^ (j₀ - 1) * (1 / (1 - r_h)) :=
          mul_le_mul_of_nonneg_left (geom_sum_range_le (le_of_lt hr_h0) hr_h1 n) (pow_nonneg (le_of_lt hr_h0) _)
      _ = r_h ^ (j₀ - 1) / (1 - r_h) := by ring
  · -- Summable `ε k + δ k / 4`
    let r₁ : ℝ := Real.exp (-c_exp)
    let r₂ : ℝ := Real.exp (-(c_exp / 2))
    let r₃ : ℝ := Real.exp (-(c' / 2))
    have hr1_lt : r₁ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hr2_lt : r₂ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hr3_lt : r₃ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine ⟨1 / (1 - r₁) + (M_R0 ^ 4 / 4) * (1 / (1 - r₂)) + (C_tr / 4) * (1 / (1 - r₃)), fun n => ?_⟩
    have hterm : ∀ k : ℕ, ε k + δ k / 4 ≤ r₁ ^ k + (M_R0 ^ 4 / 4) * r₂ ^ k + (C_tr / 4) * r₃ ^ k := by
      intro k
      have hk := hj0_all (j₀ + k) (Nat.le_add_right j₀ k)
      have hD34_ge_k : (k : ℝ) ≤ (D_seq k : ℝ) ^ (3 / 4 : ℝ) := by
        have hjk : (k : ℝ) ≤ ((j₀ + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left k j₀
        exact le_trans hjk hk.2.2.2.2.2.2.2.1
      have h2j_ge_k : (k : ℝ) ≤ (2 : ℝ) ^ (j₀ + k) := by
        have hjk : (k : ℝ) ≤ ((j₀ + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left k j₀
        exact le_trans hjk hk.2.2.2.2.2.2.2.2
      have hε_le : ε k ≤ r₁ ^ k := by
        dsimp only [ε, r₁]; rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hδ1_le : Real.exp (-(c_exp / 2) * (D_seq k : ℝ) ^ (3 / 4 : ℝ)) ≤ r₂ ^ k := by
        dsimp only [r₂]; rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hδ2_le : Real.exp (-(c' / 2) * (2 : ℝ) ^ (j₀ + k)) ≤ r₃ ^ k := by
        dsimp only [r₃]; rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by nlinarith)
      dsimp only [δ]
      have h1 : Real.exp (-(c_exp / 2) * (D_seq k : ℝ) ^ (3 / 4 : ℝ)) * M_R0 ^ 4 / 4 ≤
          (M_R0 ^ 4 / 4) * r₂ ^ k := by
        have := mul_le_mul_of_nonneg_right hδ1_le (by positivity : (0 : ℝ) ≤ M_R0 ^ 4 / 4)
        linarith
      have h2 : C_tr * Real.exp (-(c' / 2) * (2 : ℝ) ^ (j₀ + k)) / 4 ≤ (C_tr / 4) * r₃ ^ k := by
        have := mul_le_mul_of_nonneg_left hδ2_le (by positivity : (0 : ℝ) ≤ C_tr / 4)
        linarith
      linarith
    calc ∑ k ∈ Finset.range n, (ε k + δ k / 4)
        ≤ ∑ k ∈ Finset.range n, (r₁ ^ k + (M_R0 ^ 4 / 4) * r₂ ^ k + (C_tr / 4) * r₃ ^ k) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = (∑ k ∈ Finset.range n, r₁ ^ k) + (M_R0 ^ 4 / 4) * (∑ k ∈ Finset.range n, r₂ ^ k) +
            (C_tr / 4) * (∑ k ∈ Finset.range n, r₃ ^ k) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 1 / (1 - r₁) + (M_R0 ^ 4 / 4) * (1 / (1 - r₂)) + (C_tr / 4) * (1 / (1 - r₃)) := by
          have hs1 := geom_sum_range_le (le_of_lt (Real.exp_pos _)) hr1_lt n
          have hs2 := geom_sum_range_le (le_of_lt (Real.exp_pos _)) hr2_lt n
          have hs3 := geom_sum_range_le (le_of_lt (Real.exp_pos _)) hr3_lt n
          nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ M_R0) 4]
  · -- Mesh threshold `R₀(n)` giving initial bound `≤ C₀` (at `L j₀`) and step `∀ k < n` (at `L (j₀ + k)`)
    intro n
    have hRg_ex : ∃ R_g_max : ℝ, ∀ k ≤ n, ∀ R ≥ R_g_max, ∃ i₀ : ι R (j₀ + k),
        parity R (j₀ + k) i₀ = .even ∧ energy R (j₀ + k) i₀ = 0 ∧
        (∀ i, energy R (j₀ + k) i = 0 → i = i₀) ∧
        (∀ i, parity R (j₀ + k) i = .even → energy R (j₀ + k) i = 0 ∨ 2 * γ ≤ energy R (j₀ + k) i) ∧
        (∀ i, parity R (j₀ + k) i = .odd → γ ≤ energy R (j₀ + k) i) := by
      choose Rg hRg using fun k : ℕ => hspec_ev (j₀ + k) (le_trans hj0_Jg (Nat.le_add_right j₀ k))
      refine ⟨(Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ Rg, fun k hk R hR => ?_⟩
      exact hRg k R (le_trans (Finset.le_sup' Rg (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) hR)
    have hRs_ex : ∃ R_s_max : ℝ, ∀ k ≤ n, ∀ R ≥ R_s_max, traceR0 (energy R (j₀ + k)) (L (j₀ + k)) ≤ M_R0 := by
      choose Rs hRs using fun k : ℕ => hshort_ev (j₀ + k) (le_trans hj0_Js (Nat.le_add_right j₀ k))
      refine ⟨(Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ Rs, fun k hk R hR => ?_⟩
      exact hRs k R (le_trans (Finset.le_sup' Rs (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) hR)
    have hRt_ex : ∃ R_t_max : ℝ, ∀ k < n, ∀ R ≥ R_t_max,
        ∀ t ∈ Finset.Icc (L (j₀ + k)) (2 ^ (j₀ + k)),
          |traceR0 (energy R (j₀ + k + 1)) t - traceR0 (energy R (j₀ + k)) t ^ 4| ≤
            C_tr * Real.exp (-c' * ((2 : ℝ) ^ (j₀ + k))) ∧
          |traceR1 (parity R (j₀ + k + 1)) (energy R (j₀ + k + 1)) t -
            traceR1 (parity R (j₀ + k)) (energy R (j₀ + k)) t ^ 4| ≤
            C_tr * Real.exp (-c' * ((2 : ℝ) ^ (j₀ + k))) := by
      choose Rt hRt using fun k : ℕ => heq23_ev (j₀ + k) (le_trans hj0_Jt (Nat.le_add_right j₀ k))
      refine ⟨(Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ Rt, fun k hk R hR => ?_⟩
      exact hRt k R (le_trans (Finset.le_sup' Rt (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_lt hk)))) hR)
    obtain ⟨R_g_max, hRg_max⟩ := hRg_ex
    obtain ⟨R_s_max, hRs_max⟩ := hRs_ex
    obtain ⟨R_t_max, hRt_max⟩ := hRt_ex
    refine ⟨max R_g_max (max R_s_max R_t_max), fun R hR => ⟨?_, ?_⟩⟩
    · have hinit_tr := hRs_max 0 (Nat.zero_le n) R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR)
      simpa [C₀] using le_trans (sec2_initial_odd_count_bound (parity R j₀) (energy R j₀) (L j₀) y₁)
        (mul_le_mul_of_nonneg_left hinit_tr (le_of_lt (Real.exp_pos _)))
    · intro k hk z hyz hzs
      have hk_props := hj0_all (j₀ + k) (Nat.le_add_right j₀ k)
      dsimp only at hk_props
      set D := Nat.sqrt (2 ^ (j₀ + k))
      set h := (D : ℝ) ^ (-(1 / 8 : ℝ))
      set Lk := L (j₀ + k)
      have hLk_pos : 1 ≤ Lk := hL_pos (j₀ + k)
      have hD_2L : 2 * Lk + 2 ≤ D := hk_props.1
      have hLD : Lk < D := by omega
      have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
      have hh_le1 : h ≤ 1 := by
        have h1 := rpow_neg_eighth_le D (j₀ + k) (nat_sqrt_pow2_ge (j₀ + k))
        have hsub : j₀ + k - 1 = j₀ - 1 + k := by omega
        rw [hsub, pow_add] at h1
        have hpow_le : r_h ^ k ≤ 1 := pow_le_one₀ (le_of_lt hr_h0) (le_of_lt hr_h1)
        have hden : 1 - r_h ≤ 1 := by linarith [hr_h0]
        have h2 : r_h ^ (j₀ - 1) ≤ r_h ^ (j₀ - 1) / (1 - r_h) :=
          le_div_self (pow_nonneg (le_of_lt hr_h0) _) (by linarith [hr_h1]) hden
        have h3 : r_h ^ (j₀ - 1) / (1 - r_h) < 1 :=
          lt_of_lt_of_le hj0_geom (le_trans (min_le_right _ _) (min_le_left _ _))
        calc h ≤ r_h ^ (j₀ - 1) * r_h ^ k := h1
          _ ≤ r_h ^ (j₀ - 1) * 1 := mul_le_mul_of_nonneg_left hpow_le (pow_nonneg (le_of_lt hr_h0) _)
          _ ≤ 1 := by linarith [h2, h3]
      let j0 : ℕ := Nat.ceil ((D : ℝ) * Real.exp (-z - h / 2))
      have hparams := dyadic_filter_params_check D Lk z y y₁ c_low c_up c_exp
        hy_pos hyz rfl rfl rfl hk_props.1 hk_props.2.1 h rfl hh_le1 hzs
        hk_props.2.2.1 hk_props.2.2.2.1 hk_props.2.2.2.2.2.1
      obtain ⟨hLj0, hj0D, hLD, hlow_thresh, hlow_tail, hup_thresh, hup_tail⟩ := hparams
      obtain ⟨i₀, hi₀_even, hi₀_zero, hi₀_uniq, heven₁_gap, hodd₁_gap⟩ :=
        hRg_max k (le_of_lt hk) R (le_trans (le_max_left _ _) hR)
      obtain ⟨_, _, _, _, _, hodd₂_gap⟩ :=
        hRg_max (k + 1) hk R (le_trans (le_max_left _ _) hR)
      have hodd₂_gap' : ∀ i : ι R (j₀ + k + 1), parity R (j₀ + k + 1) i = .odd →
          γ ≤ energy R (j₀ + k + 1) i := hodd₂_gap
      have hodd₂_nn : ∀ i, parity R (j₀ + k + 1) i = .odd → 0 ≤ energy R (j₀ + k + 1) i :=
        fun i hi => by linarith [hodd₂_gap' i hi, hγ_pos]
      have htrace_sub : ∀ t ∈ Finset.Icc j0 D,
          |traceR0 (energy R (j₀ + k + 1)) t - traceR0 (energy R (j₀ + k)) t ^ 4| ≤
            C_tr * Real.exp (-c' * ((2 : ℝ) ^ (j₀ + k))) ∧
          |traceR1 (parity R (j₀ + k + 1)) (energy R (j₀ + k + 1)) t -
            traceR1 (parity R (j₀ + k)) (energy R (j₀ + k)) t ^ 4| ≤
            C_tr * Real.exp (-c' * ((2 : ℝ) ^ (j₀ + k))) := by
        intro t ht
        have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
        have hD_le_w : D ≤ 2 ^ (j₀ + k) := nat_sqrt_pow2_le (j₀ + k)
        exact hRt_max k hk R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR) t
          (Finset.mem_Icc.mpr ⟨le_trans hLj0 ht1, le_trans ht2 hD_le_w⟩)
      have hstep := sec2_dyadic_filter_step
        (parity R (j₀ + k)) (energy R (j₀ + k))
        (parity R (j₀ + k + 1)) (energy R (j₀ + k + 1))
        γ hγ_pos i₀ hi₀_even hi₀_zero hi₀_uniq heven₁_gap hodd₁_gap hodd₂_nn
        D j0 Lk hLj0 hj0D hLD z h (ε k) (Real.exp (-(c_exp / 2) * (D : ℝ) ^ (3 / 4 : ℝ)))
        (C_tr * Real.exp (-c' * ((2 : ℝ) ^ (j₀ + k))))
        (lt_of_le_of_lt hzs hy₁3g) (by positivity) (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
        htrace_sub hlow_thresh hlow_tail hup_thresh hup_tail
      have hR0_le : traceR0 (energy R (j₀ + k)) Lk ^ 4 ≤ M_R0 ^ 4 := by
        have hnn : 0 ≤ traceR0 (energy R (j₀ + k)) Lk :=
          Finset.sum_nonneg fun i _ => le_of_lt (Real.exp_pos _)
        exact pow_le_pow_left₀ hnn
          (hRs_max k (le_of_lt hk) R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR)) 4
      have h3D_le : (3 : ℝ) ^ D * (C_tr * Real.exp (-c' * (2 : ℝ) ^ (j₀ + k))) ≤
          C_tr * Real.exp (-(c' / 2) * (2 : ℝ) ^ (j₀ + k)) := by
        have h3D_exp : (3 : ℝ) ^ D = Real.exp ((D : ℝ) * Real.log 3) := by
          rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 3) D), Real.log_pow]
        rw [h3D_exp, show Real.exp ((D : ℝ) * Real.log 3) * (C_tr * Real.exp (-c' * (2 : ℝ) ^ (j₀ + k))) =
            C_tr * (Real.exp ((D : ℝ) * Real.log 3) * Real.exp (-c' * (2 : ℝ) ^ (j₀ + k))) by ring,
          ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCtr
        have hDlog := hk_props.2.2.2.2.2.2.1
        linarith
      have hterm1 : Real.exp (-(c_exp / 2) * (D : ℝ) ^ (3 / 4 : ℝ)) * traceR0 (energy R (j₀ + k)) Lk ^ 4 ≤
          Real.exp (-(c_exp / 2) * (D : ℝ) ^ (3 / 4 : ℝ)) * M_R0 ^ 4 :=
        mul_le_mul_of_nonneg_left hR0_le (le_of_lt (Real.exp_pos _))
      have hfin : (1 - ε k) * (oddCountFin (parity R (j₀ + k + 1)) (energy R (j₀ + k + 1)) z : ℝ) ≤
          4 * (oddCountFin (parity R (j₀ + k)) (energy R (j₀ + k)) (z + h) : ℝ) +
          (Real.exp (-(c_exp / 2) * (D : ℝ) ^ (3 / 4 : ℝ)) * M_R0 ^ 4 +
            C_tr * Real.exp (-(c' / 2) * (2 : ℝ) ^ (j₀ + k))) := by
        linarith [hstep, hterm1, h3D_le]
      exact hfin

end

end IsingNontrivialScattering.Proofs
