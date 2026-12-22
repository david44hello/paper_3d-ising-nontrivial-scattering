-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators Matrix
open Filter Topology MeasureTheory

/-! ### Section 2.2: Fourier-Box Orthonormal Translates, Trace-Norm Gram Perturbation & Sampling Column Count -/

/-- Orthogonality of the exponentials `t ↦ exp(i π k t / a)`, `k ∈ ℤ`, on the interval `[-a, a]`. -/
private theorem integral_Icc_exp_mul_exp (a : ℝ) (ha : 0 < a) (k₁ k₂ : ℤ) :
    ∫ t in Set.Icc (-a) a,
      Complex.exp (-Complex.I * ((Real.pi / a * (k₁ : ℝ) * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / a * (k₂ : ℝ) * t : ℝ) : ℂ)) =
      if k₁ = k₂ then ((2 * a : ℝ) : ℂ) else 0 := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set freq : ℂ := Complex.I * (Real.pi / a) * ((k₂ : ℂ) - k₁) with hfreq
  have hintegrand : ∀ t : ℝ,
      Complex.exp (-Complex.I * ((Real.pi / a * (k₁ : ℝ) * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / a * (k₂ : ℝ) * t : ℝ) : ℂ)) =
      Complex.exp (freq * t) := fun t => by
    rw [← Complex.exp_add, hfreq]
    congr 1
    push_cast
    ring
  simp only [hintegrand]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with hk
  · have hzero : freq = 0 := by rw [hfreq, hk]; ring
    simp only [hzero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, sub_neg_eq_add,
      Complex.real_smul, mul_one]
    norm_num [two_mul]
  · have hdiff : ((k₂ : ℂ) - k₁) ≠ 0 := sub_ne_zero.mpr fun h => hk (by exact_mod_cast h.symm)
    have hfreq_ne : freq ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero (div_ne_zero hpiC haC)) hdiff
    have hperiod : Complex.exp (freq * (a : ℝ)) = Complex.exp (freq * ((-a : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨k₂ - k₁, ?_⟩
      rw [hfreq]
      push_cast
      field_simp
      ring
    rw [integral_exp_mul_complex hfreq_ne, hperiod, sub_self, zero_div]

/-- The momentum box `[-a, a]²` has area `4 a²`. -/
private theorem volume_real_momentum_box (a : ℝ) (ha : 0 < a) :
    (volume : Measure Vec2).real (Set.Icc (-a) a ×ˢ Set.Icc (-a) a) = 4 * a ^ 2 := by
  rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- Exact orthonormality of `(π/a)ℤ²`-translates on the momentum box `B = [-a, a]²` and
uniform heat lower bound for invariant masses `λ ∈ [0, b']` with `b'² + 2a² ≤ y₀²`. -/
theorem sec2_fourier_box_orthonormal_translates
    (a : ℝ) (ha : 0 < a) :
    let B : Set Vec2 := Set.Icc (-a) a ×ˢ Set.Icc (-a) a
    let site : ℤ × ℤ → Vec2 := fun m => (Real.pi / a * (m.1 : ℝ), Real.pi / a * (m.2 : ℝ))
    (∀ m₁ m₂ : ℤ × ℤ,
      (∫ p in B, Complex.exp (-Complex.I * ((dot2 (site m₁) p : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((dot2 (site m₂) p : ℝ) : ℂ))) / ((4 * a ^ 2 : ℝ) : ℂ) =
        if m₁ = m₂ then 1 else 0) ∧
    (∀ (b' y₀ t lam : ℝ), 0 ≤ b' → 0 ≤ y₀ → b' ^ 2 + 2 * a ^ 2 ≤ y₀ ^ 2 →
      0 ≤ t → 0 ≤ lam → lam ≤ b' →
      Real.exp (-t * y₀) ≤ (∫ p in B, Real.exp (-t * Real.sqrt (lam ^ 2 + normSq2 p))) / (4 * a ^ 2)) := by
  intro B site
  constructor
  · intro m₁ m₂
    have hfactor : ∀ p : Vec2,
        Complex.exp (-Complex.I * ((dot2 (site m₁) p : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((dot2 (site m₂) p : ℝ) : ℂ)) =
        (Complex.exp (-Complex.I * ((Real.pi / a * (m₁.1 : ℝ) * p.1 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.pi / a * (m₂.1 : ℝ) * p.1 : ℝ) : ℂ))) *
        (Complex.exp (-Complex.I * ((Real.pi / a * (m₁.2 : ℝ) * p.2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.pi / a * (m₂.2 : ℝ) * p.2 : ℝ) : ℂ))) := fun p => by
      simp only [← Complex.exp_add, dot2, site]
      congr 1
      push_cast
      ring
    have hprod := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun t : ℝ => Complex.exp (-Complex.I * ((Real.pi / a * (m₁.1 : ℝ) * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / a * (m₂.1 : ℝ) * t : ℝ) : ℂ)))
      (fun t : ℝ => Complex.exp (-Complex.I * ((Real.pi / a * (m₁.2 : ℝ) * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / a * (m₂.2 : ℝ) * t : ℝ) : ℂ)))
      (Set.Icc (-a) a) (Set.Icc (-a) a)
    simp only [hfactor]
    rw [Measure.volume_eq_prod, hprod, integral_Icc_exp_mul_exp a ha,
      integral_Icc_exp_mul_exp a ha]
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    by_cases hfst : m₁.1 = m₂.1
    · by_cases hsnd : m₁.2 = m₂.2
      · rw [ite_eq_left hfst, ite_eq_left hsnd, ite_eq_left (Prod.ext hfst hsnd)]
        push_cast
        field_simp
        ring
      · rw [ite_eq_right hsnd, ite_eq_right fun h => hsnd (congrArg Prod.snd h), mul_zero, zero_div]
    · rw [ite_eq_right hfst, ite_eq_right fun h => hfst (congrArg Prod.fst h), zero_mul, zero_div]
  · intro b' y₀ t lam _ hy₀ hbox ht hlam hlam_le
    have hcompact : IsCompact B := isCompact_Icc.prod isCompact_Icc
    have hcont : Continuous fun p : Vec2 => Real.exp (-t * Real.sqrt (lam ^ 2 + normSq2 p)) := by
      unfold normSq2 dot2
      fun_prop
    have hpoint : ∀ p ∈ B, Real.exp (-t * y₀) ≤
        Real.exp (-t * Real.sqrt (lam ^ 2 + normSq2 p)) := by
      intro p hp
      have hfst : p.1 ^ 2 ≤ a ^ 2 := sq_le_sq' hp.1.1 hp.1.2
      have hsnd : p.2 ^ 2 ≤ a ^ 2 := sq_le_sq' hp.2.1 hp.2.2
      have hmass : lam ^ 2 ≤ b' ^ 2 := pow_le_pow_left₀ hlam hlam_le 2
      have hsqrt : Real.sqrt (lam ^ 2 + normSq2 p) ≤ y₀ := by
        refine Real.sqrt_le_iff.mpr ⟨hy₀, ?_⟩
        unfold normSq2 dot2
        linarith
      refine Real.exp_le_exp.mpr ?_
      linarith [mul_le_mul_of_nonneg_left hsqrt ht]
    have hbound := setIntegral_ge_of_const_le_real (μ := (volume : Measure Vec2))
      hcompact.measurableSet hcompact.measure_ne_top hpoint (hcont.continuousOn.integrableOn_compact hcompact)
    rw [volume_real_momentum_box a ha] at hbound
    rwa [le_div_iff₀ (by positivity)]

/-- Every row of a unitary matrix is a unit vector. -/
private theorem sum_norm_sq_row_eq_one {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    (hW : W * star W = 1) (i : Fin N) : ∑ k : Fin N, ‖W i k‖ ^ 2 = 1 := by
  have hentry : (W * star W) i i = 1 := by rw [hW, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hentry
  have hterm : ∀ k : Fin N, W i k * (star W) k i = ((‖W i k‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hterm] at hentry
  exact_mod_cast hentry

/-- In its own eigenbasis, a Hermitian matrix has its eigenvalues on the diagonal. -/
private theorem star_eigenvector_mul_mul_apply_self {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (k : Fin N) :
    (star (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) * H *
      (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)) k k = (hH.eigenvalues k : ℂ) := by
  have hdiag := hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hdiag
  rw [hdiag, Matrix.diagonal_apply_eq]
  rfl

/-- Variational trace-norm bound: in any orthonormal basis, the diagonal entries of a Hermitian
matrix have absolute sum at most the sum of its absolute eigenvalues. -/
private theorem sum_norm_diag_le_sum_abs_eigenvalues {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (Q : Matrix (Fin N) (Fin N) ℂ) (hQ : Q * star Q = 1) :
    ∑ k : Fin N, ‖(star Q * H * Q) k k‖ ≤ ∑ i : Fin N, |hH.eigenvalues i| := by
  set P : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) with hP
  set W : Matrix (Fin N) (Fin N) ℂ := star P * Q with hW
  have hP_unit : star P * P = 1 := Unitary.coe_star_mul_self _
  have hW_unit : W * star W = 1 := by
    rw [hW, star_mul, star_star, mul_assoc, ← mul_assoc Q, hQ, one_mul, hP_unit]
  have hspec : H = P * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * star P := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hconj : star Q * H * Q =
      star W * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * W := by
    conv_lhs => rw [hspec]
    rw [hW, star_mul, star_star]
    simp only [mul_assoc]
  have hentry : ∀ k : Fin N, ‖(star Q * H * Q) k k‖ ≤
      ∑ i : Fin N, ‖W i k‖ ^ 2 * |hH.eigenvalues i| := fun k => by
    rw [hconj, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)
    rw [Matrix.mul_diagonal, Matrix.star_apply, norm_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_eq_abs]
    ring
  calc ∑ k : Fin N, ‖(star Q * H * Q) k k‖
      ≤ ∑ k : Fin N, ∑ i : Fin N, ‖W i k‖ ^ 2 * |hH.eigenvalues i| :=
        Finset.sum_le_sum fun k _ => hentry k
    _ = ∑ i : Fin N, (∑ k : Fin N, ‖W i k‖ ^ 2) * |hH.eigenvalues i| := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ = ∑ i : Fin N, |hH.eigenvalues i| := by
        simp only [sum_norm_sq_row_eq_one W hW_unit, one_mul]

/-- The diagonal of a Gram matrix after a change of basis consists of the squared norms of the
correspondingly recombined vectors. -/
private theorem star_mul_gram_mul_apply_self {H_C : Type*} [NormedAddCommGroup H_C]
    [InnerProductSpace ℂ H_C] {N : ℕ} (V : Fin N → H_C) (Q : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin N) :
    (star Q * Matrix.of (fun i j => @inner ℂ H_C _ (V i) (V j)) * Q) k k =
      ((‖∑ j : Fin N, Q j k • V j‖ ^ 2 : ℝ) : ℂ) := by
  have hnorm := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ j : Fin N, Q j k • V j)
  rw [inner_sum] at hnorm
  simp only [sum_inner, inner_smul_left, inner_smul_right] at hnorm
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.star_apply]
  push_cast
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hnorm
  rw [mul_comm]
  rfl

/-- Recombining a finite family of vectors by a unitary matrix preserves the sum of the squared
norms. -/
private theorem sum_norm_sq_recombine {H_C : Type*} [NormedAddCommGroup H_C]
    [InnerProductSpace ℂ H_C] {N : ℕ} (V : Fin N → H_C) (Q : Matrix (Fin N) (Fin N) ℂ)
    (hQ : Q * star Q = 1) :
    ∑ k : Fin N, ‖∑ j : Fin N, Q j k • V j‖ ^ 2 = ∑ i : Fin N, ‖V i‖ ^ 2 := by
  set G : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => @inner ℂ H_C _ (V i) (V j)
  have hcyclic : (star Q * G * Q).trace = G.trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, hQ, one_mul]
  have hleft : (star Q * G * Q).trace =
      ((∑ k : Fin N, ‖∑ j : Fin N, Q j k • V j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ => star_mul_gram_mul_apply_self V Q k
  have hright : G.trace = ((∑ i : Fin N, ‖V i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (V i)
  exact_mod_cast hleft.symm.trans (hcyclic.trans hright)

/-- Comparison of squared norms: if `u` is a unit vector, then
`|‖v‖² - 1| ≤ 2 ‖v - u‖ + ‖v - u‖²`. -/
private theorem abs_norm_sq_sub_one_le {H_C : Type*} [NormedAddCommGroup H_C] (u v : H_C)
    (hu : ‖u‖ ^ 2 = 1) : |‖v‖ ^ 2 - 1| ≤ 2 * ‖v - u‖ + ‖v - u‖ ^ 2 := by
  have hu_one : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).mp hu
  have hupper : ‖v‖ ≤ 1 + ‖v - u‖ := by
    linarith [norm_sub_norm_le v u]
  have hlower : 1 - ‖v - u‖ ≤ ‖v‖ := by
    linarith [norm_sub_norm_le u v, norm_sub_rev u v]
  have hdist := norm_nonneg (v - u)
  have hnorm := norm_nonneg v
  rw [abs_le]
  constructor <;> nlinarith

/-- Hermitian trace-norm triangle inequality and Hilbert–Schmidt Gram perturbation bound:
1. For any two Hermitian `N × N` complex matrices `H₁, H₂`,
   `∑ i, |(h₁.add h₂).eigenvalues i| ≤ ∑ i, |h₁.eigenvalues i| + ∑ i, |h₂.eigenvalues i|`;
2. If `U : Fin N → H_C` is an orthonormal family in a complex Hilbert space `H_C` and
   `V : Fin N → H_C` satisfies `‖V i - U i‖ ≤ ε` (`0 ≤ ε`) for all `i : Fin N`, then the Gram
   matrix `G_V i j := inner ℂ (V i) (V j)` is Hermitian and satisfies
   `∑ i, |(hG_V.sub Matrix.isHermitian_one).eigenvalues i| ≤ (2 + ε) * ε * (N : ℝ)`. -/
theorem sec2_trace_norm_triangle_and_gram_perturbation :
    (∀ {N : ℕ} (H₁ H₂ : Matrix (Fin N) (Fin N) ℂ)
      (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian),
      ∑ i : Fin N, |(h₁.add h₂).eigenvalues i| ≤
        ∑ i : Fin N, |h₁.eigenvalues i| + ∑ i : Fin N, |h₂.eigenvalues i|) ∧
    (∀ {H_C : Type*} [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
      {N : ℕ} (U V : Fin N → H_C) (ε : ℝ), 0 ≤ ε →
      (∀ i j : Fin N, @inner ℂ H_C _ (U i) (U j) = if i = j then 1 else 0) →
      (∀ i : Fin N, ‖V i - U i‖ ≤ ε) →
      let G_V : Matrix (Fin N) (Fin N) ℂ := fun i j => @inner ℂ H_C _ (V i) (V j)
      ∃ hG : G_V.IsHermitian,
        ∑ i : Fin N, |(hG.sub Matrix.isHermitian_one).eigenvalues i| ≤ (2 + ε) * ε * (N : ℝ)) := by
  constructor
  · intro N H₁ H₂ h₁ h₂
    set Q : Matrix (Fin N) (Fin N) ℂ :=
      ((h₁.add h₂).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) with hQdef
    have hQ : Q * star Q = 1 := Unitary.coe_mul_star_self _
    have hentry : ∀ k : Fin N, |(h₁.add h₂).eigenvalues k| ≤
        ‖(star Q * H₁ * Q) k k‖ + ‖(star Q * H₂ * Q) k k‖ := fun k => by
      have hdiag := star_eigenvector_mul_mul_apply_self (h₁.add h₂) k
      rw [← hQdef, mul_add, add_mul, Matrix.add_apply] at hdiag
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hdiag]
      exact norm_add_le _ _
    calc ∑ k : Fin N, |(h₁.add h₂).eigenvalues k|
        ≤ ∑ k : Fin N, (‖(star Q * H₁ * Q) k k‖ + ‖(star Q * H₂ * Q) k k‖) :=
          Finset.sum_le_sum fun k _ => hentry k
      _ = ∑ k : Fin N, ‖(star Q * H₁ * Q) k k‖ + ∑ k : Fin N, ‖(star Q * H₂ * Q) k k‖ :=
          Finset.sum_add_distrib
      _ ≤ ∑ i : Fin N, |h₁.eigenvalues i| + ∑ i : Fin N, |h₂.eigenvalues i| :=
          add_le_add (sum_norm_diag_le_sum_abs_eigenvalues h₁ Q hQ)
            (sum_norm_diag_le_sum_abs_eigenvalues h₂ Q hQ)
  · intro H_C _ _ N U V ε hε hU hVU G_V
    have hG : G_V.IsHermitian := Matrix.IsHermitian.ext fun i j => inner_conj_symm (V i) (V j)
    refine ⟨hG, ?_⟩
    set hHerm : (G_V - 1).IsHermitian := hG.sub Matrix.isHermitian_one
    set Q : Matrix (Fin N) (Fin N) ℂ :=
      (hHerm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) with hQdef
    have hQ : Q * star Q = 1 := Unitary.coe_mul_star_self _
    have hQ' : star Q * Q = 1 := Unitary.coe_star_mul_self _
    -- Recombine the perturbed, the orthonormal and the difference families in the eigenbasis.
    set dist : Fin N → ℝ := fun k => ‖∑ j : Fin N, Q j k • (V j - U j)‖ with hdist
    have hGU : Matrix.of (fun i j => @inner ℂ H_C _ (U i) (U j)) = 1 :=
      Matrix.ext fun i j => by rw [Matrix.of_apply, hU, Matrix.one_apply]
    have hunit : ∀ k : Fin N, ‖∑ j : Fin N, Q j k • U j‖ ^ 2 = 1 := fun k => by
      have hdiag := star_mul_gram_mul_apply_self U Q k
      rw [hGU, mul_one, hQ', Matrix.one_apply_eq] at hdiag
      exact_mod_cast hdiag.symm
    have heigen : ∀ k : Fin N, |hHerm.eigenvalues k| ≤ 2 * dist k + dist k ^ 2 := fun k => by
      have hdiag := star_eigenvector_mul_mul_apply_self hHerm k
      have hgram : (star Q * G_V * Q) k k = ((‖∑ j : Fin N, Q j k • V j‖ ^ 2 : ℝ) : ℂ) :=
        star_mul_gram_mul_apply_self V Q k
      rw [← hQdef, mul_sub, sub_mul, mul_one, hQ', Matrix.sub_apply, Matrix.one_apply_eq,
        hgram] at hdiag
      have hreal : hHerm.eigenvalues k = ‖∑ j : Fin N, Q j k • V j‖ ^ 2 - 1 := by
        exact_mod_cast hdiag.symm
      have hsub : ∑ j : Fin N, Q j k • (V j - U j) =
          ∑ j : Fin N, Q j k • V j - ∑ j : Fin N, Q j k • U j := by
        simp only [smul_sub, Finset.sum_sub_distrib]
      rw [hreal, hdist]
      simp only [hsub]
      exact abs_norm_sq_sub_one_le _ _ (hunit k)
    have hsq : ∑ k : Fin N, dist k ^ 2 ≤ ε ^ 2 * (N : ℝ) := by
      rw [hdist, sum_norm_sq_recombine (fun j => V j - U j) Q hQ]
      calc ∑ i : Fin N, ‖V i - U i‖ ^ 2 ≤ ∑ _i : Fin N, ε ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hVU i) 2
        _ = ε ^ 2 * (N : ℝ) := by simp [mul_comm]
    have hlin : ∑ k : Fin N, dist k ≤ ε * (N : ℝ) := by
      have hCS : (∑ k : Fin N, dist k) ^ 2 ≤ (N : ℝ) * ∑ k : Fin N, dist k ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := dist)
      refine le_of_sq_le_sq ?_ (by positivity)
      calc (∑ k : Fin N, dist k) ^ 2 ≤ (N : ℝ) * (ε ^ 2 * (N : ℝ)) :=
            hCS.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg N))
        _ = (ε * (N : ℝ)) ^ 2 := by ring
    calc ∑ k : Fin N, |hHerm.eigenvalues k| ≤ ∑ k : Fin N, (2 * dist k + dist k ^ 2) :=
          Finset.sum_le_sum fun k _ => heigen k
      _ = 2 * ∑ k : Fin N, dist k + ∑ k : Fin N, dist k ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (2 + ε) * ε * (N : ℝ) := by linarith

/-- Sampling-lattice column count inside `[-w/8, w/8]²`:
for any box half-width `a > 0`, there exist `k_mult : ℕ` (depending only on `a`) and `W₀ : ℕ`
such that for every `n ≥ 1` and every `j : ℕ` with `W₀ ≤ 2 ^ j`, letting `w := 2 ^ j` and
`K_w := Nat.floor (a * (w : ℝ) / (8 * Real.pi))`:
1. `1 ≤ K_w`;
2. Every integer shift `m : Fin (2 * K_w + 1) × Fin (2 * K_w + 1)` centered at `K_w` gives a
   sampling point `((Real.pi / a) * ((m.1 : ℤ) - (K_w : ℤ)), (Real.pi / a) * ((m.2 : ℤ) - (K_w : ℤ)))`
   lying in `[-w/8, w/8]²`;
3. `n * 4 ^ j ≤ (k_mult * n) * (2 * K_w + 1) ^ 2` (so dropping surplus columns yields an explicit
   injection `Fin (n * 4 ^ j) ↪ Fin (k_mult * n) × (Fin (2 * K_w + 1) × Fin (2 * K_w + 1))`). -/
theorem sec2_odd_sampling_lattice_column_count
    (a : ℝ) (ha : 0 < a) :
    ∃ (k_mult W₀ : ℕ), 1 ≤ k_mult ∧
      ∀ (n j : ℕ), 1 ≤ n → W₀ ≤ 2 ^ j →
        let w : ℕ := 2 ^ j
        let K_w : ℕ := Nat.floor (a * (w : ℝ) / (8 * Real.pi))
        1 ≤ K_w ∧
        (∀ m : Fin (2 * K_w + 1) × Fin (2 * K_w + 1),
          |(Real.pi / a) * (((m.1 : ℕ) : ℝ) - (K_w : ℝ))| ≤ (w : ℝ) / 8 ∧
          |(Real.pi / a) * (((m.2 : ℕ) : ℝ) - (K_w : ℝ))| ≤ (w : ℝ) / 8) ∧
        Nonempty (Fin (n * 4 ^ j) ↪ Fin (k_mult * n) × (Fin (2 * K_w + 1) × Fin (2 * K_w + 1))) := by
  have hpi := Real.pi_pos
  refine ⟨Nat.ceil ((8 * Real.pi / a) ^ 2) + 1, Nat.ceil (8 * Real.pi / a) + 1,
    Nat.le_add_left 1 _, fun n j _ hj => ?_⟩
  intro w K_w
  have hw_cast : (w : ℝ) = 2 ^ j := by simp [w]
  -- The threshold on `w` makes the floor argument at least one.
  have hw_large : 8 * Real.pi / a ≤ (w : ℝ) := by
    have hceil := Nat.le_ceil (8 * Real.pi / a)
    have hj' : ((Nat.ceil (8 * Real.pi / a) + 1 : ℕ) : ℝ) ≤ (w : ℝ) := Nat.cast_le.mpr hj
    push_cast at hj'
    linarith
  have harg_one : 1 ≤ a * (w : ℝ) / (8 * Real.pi) := by
    rw [one_le_div (by positivity)]
    rw [div_le_iff₀ ha] at hw_large
    linarith
  have hK_le : (K_w : ℝ) ≤ a * (w : ℝ) / (8 * Real.pi) := Nat.floor_le (by linarith)
  have hK_lt : a * (w : ℝ) / (8 * Real.pi) < (K_w : ℝ) + 1 := Nat.lt_floor_add_one _
  -- Every centered index gives a point of the sampling window.
  have hwindow : ∀ i : Fin (2 * K_w + 1),
      |(Real.pi / a) * (((i : ℕ) : ℝ) - (K_w : ℝ))| ≤ (w : ℝ) / 8 := fun i => by
    have hi : ((i : ℕ) : ℝ) ≤ 2 * (K_w : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have hi_nonneg : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcenter : |((i : ℕ) : ℝ) - (K_w : ℝ)| ≤ a * (w : ℝ) / (8 * Real.pi) :=
      (abs_le.mpr ⟨by linarith, by linarith⟩ : _ ≤ (K_w : ℝ)).trans hK_le
    rw [abs_mul, abs_of_pos (div_pos hpi ha)]
    calc Real.pi / a * |((i : ℕ) : ℝ) - (K_w : ℝ)|
        ≤ Real.pi / a * (a * (w : ℝ) / (8 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hcenter (div_pos hpi ha).le
      _ = (w : ℝ) / 8 := by field_simp
  -- The number of available columns is at least `n * 4 ^ j`.
  have hsquare : (w : ℝ) ^ 2 ≤
      ((Nat.ceil ((8 * Real.pi / a) ^ 2) + 1 : ℕ) : ℝ) * (2 * (K_w : ℝ) + 1) ^ 2 := by
    have hmult : (8 * Real.pi / a) ^ 2 ≤ ((Nat.ceil ((8 * Real.pi / a) ^ 2) + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil ((8 * Real.pi / a) ^ 2)]
    have hcols : a * (w : ℝ) / (8 * Real.pi) ≤ 2 * (K_w : ℝ) + 1 := by
      linarith [(Nat.cast_nonneg K_w : (0 : ℝ) ≤ (K_w : ℝ))]
    calc (w : ℝ) ^ 2 = (8 * Real.pi / a) ^ 2 * (a * (w : ℝ) / (8 * Real.pi)) ^ 2 := by
          field_simp
      _ ≤ _ := mul_le_mul hmult (pow_le_pow_left₀ (by linarith) hcols 2) (sq_nonneg _)
          (Nat.cast_nonneg _)
  have hcount : 4 ^ j ≤ (Nat.ceil ((8 * Real.pi / a) ^ 2) + 1) * (2 * K_w + 1) ^ 2 := by
    have hfour : (4 : ℝ) ^ j = (w : ℝ) ^ 2 := by
      rw [hw_cast, ← pow_mul, mul_comm j 2, pow_mul]
      norm_num
    rw [← hfour] at hsquare
    exact_mod_cast hsquare
  refine ⟨Nat.one_le_floor_iff _ |>.mpr harg_one, fun m => ⟨hwindow m.1, hwindow m.2⟩, ?_⟩
  refine Function.Embedding.nonempty_of_card_le ?_
  simp only [Fintype.card_prod, Fintype.card_fin]
  calc n * 4 ^ j ≤ n * ((Nat.ceil ((8 * Real.pi / a) ^ 2) + 1) * (2 * K_w + 1) ^ 2) :=
        Nat.mul_le_mul_left n hcount
    _ = (Nat.ceil ((8 * Real.pi / a) ^ 2) + 1) * n * ((2 * K_w + 1) * (2 * K_w + 1)) := by ring

end
end IsingNontrivialScattering
