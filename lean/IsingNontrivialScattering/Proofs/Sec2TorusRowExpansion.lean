-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec2OriginalAxisFlipTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators Matrix Classical

/-! ### Section 2.1: Concrete Torus Even-Row Reflected Correlation Spectral Expansion & `2γ` Decay -/

/-! #### Eigenbasis expansion for a symmetric matrix cut by a commuting projection -/

section Expansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Parseval's identity in the eigenbasis of a real symmetric matrix, for dot products. -/
private lemma dotProduct_eq_sum_eigenbasis {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x y : ι → ℝ) :
    x ⬝ᵥ y = ∑ i, ((hA.eigenvectorBasis i : ι → ℝ) ⬝ᵥ x) * ((hA.eigenvectorBasis i : ι → ℝ) ⬝ᵥ y) := by
  have h := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [dotProduct_comm x y, ← h]
  exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_comm y]

omit [DecidableEq ι] in
/-- A symmetric matrix moves across the dot product. -/
private lemma dotProduct_mulVec_symm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x y : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  have hAt : Aᵀ = A := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAt]

variable {T P : Matrix ι ι ℝ}

/-- The kernel eigenvectors of `T * P` are orthogonal to the range of `P`. -/
private lemma eigenbasis_coeff_eq_zero (hT : T.PosDef) (hP : P.IsHermitian)
    (hE : (T * P).IsHermitian) {x : ι → ℝ} (hx : P *ᵥ x = x) {i : ι} (hi : hE.eigenvalues i = 0) :
    (hE.eigenvectorBasis i : ι → ℝ) ⬝ᵥ x = 0 := by
  have hv := hE.mulVec_eigenvectorBasis i
  rw [hi, zero_smul, ← Matrix.mulVec_mulVec] at hv
  have hPv : P *ᵥ (hE.eigenvectorBasis i : ι → ℝ) = 0 := by
    by_contra hne
    have h := hT.dotProduct_mulVec_pos hne
    rw [hv, dotProduct_zero] at h
    exact lt_irrefl _ h
  rw [← hx, dotProduct_mulVec_symm hP, hPv, zero_dotProduct]

/-- The nonzero eigenvalues of `T * P` are positive. -/
private lemma eigenvalue_pos_of_ne_zero (hT : T.PosDef) (hP : P.IsHermitian) (hPP : P * P = P)
    (hE : (T * P).IsHermitian) {i : ι} (hi : hE.eigenvalues i ≠ 0) : 0 < hE.eigenvalues i := by
  have hv := hE.mulVec_eigenvectorBasis i
  have hv0 : (hE.eigenvectorBasis i : ι → ℝ) ≠ 0 := fun h =>
    hE.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h j)
  have hcomm : P * T = T * P := by
    have h := hE.eq
    rwa [Matrix.conjTranspose_mul, hP.eq, hT.isHermitian.eq] at h
  have hPE : P * (T * P) = T * P := by rw [← mul_assoc, hcomm, mul_assoc, hPP]
  have hPv : P *ᵥ (hE.eigenvectorBasis i : ι → ℝ) = hE.eigenvectorBasis i := by
    refine smul_right_injective _ hi ?_
    change hE.eigenvalues i • (P *ᵥ _) = hE.eigenvalues i • _
    rw [← Matrix.mulVec_smul, ← hv, Matrix.mulVec_mulVec, hPE]
  rw [← Matrix.mulVec_mulVec, hPv] at hv
  have h := hT.dotProduct_mulVec_pos hv0
  rw [star_trivial, hv, dotProduct_smul, smul_eq_mul] at h
  exact pos_of_mul_pos_left h (Finset.sum_nonneg fun j _ => mul_self_nonneg _)

/-- On the range of `P`, the powers of `a • T` act diagonally in the eigenbasis of `T * P`. -/
private lemma eigenbasis_coeff_pow (hT : T.PosDef) (hP : P.IsHermitian)
    (hE : (T * P).IsHermitian) (a : ℝ) (i : ι) (k : ℕ) (x : ι → ℝ) (hx : P *ᵥ x = x) :
    (hE.eigenvectorBasis i : ι → ℝ) ⬝ᵥ ((a • T) ^ k *ᵥ x) =
      (a * hE.eigenvalues i) ^ k * ((hE.eigenvectorBasis i : ι → ℝ) ⬝ᵥ x) := by
  have hcomm : P * T = T * P := by
    have h := hE.eq
    rwa [Matrix.conjTranspose_mul, hP.eq, hT.isHermitian.eq] at h
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hTx : T *ᵥ x = (T * P) *ᵥ x := by rw [← Matrix.mulVec_mulVec, hx]
    have hPx : P *ᵥ ((a • T) *ᵥ x) = (a • T) *ᵥ x := by
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hcomm, ← hTx]
    rw [pow_succ, ← Matrix.mulVec_mulVec, ih _ hPx, Matrix.smul_mulVec, dotProduct_smul, hTx,
      dotProduct_mulVec_symm hE, hE.mulVec_eigenvectorBasis, smul_dotProduct, smul_eq_mul,
      smul_eq_mul]
    ring

/-- Spectral expansion of `x ⬝ᵥ (a • T) ^ k *ᵥ x` over the nonzero eigenvalues of `T * P`, for `x`
in the range of `P`. -/
private lemma dotProduct_pow_mulVec_eq_sum (hT : T.PosDef) (hP : P.IsHermitian)
    (hE : (T * P).IsHermitian) (a : ℝ) (k : ℕ) {x : ι → ℝ} (hx : P *ᵥ x = x) :
    x ⬝ᵥ ((a • T) ^ k *ᵥ x) = ∑ i : {i // hE.eigenvalues i ≠ 0},
      ((hE.eigenvectorBasis i.1 : ι → ℝ) ⬝ᵥ x) ^ 2 * (a * hE.eigenvalues i.1) ^ k := by
  rw [dotProduct_eq_sum_eigenbasis hE, ← Finset.sum_subtype
    (Finset.univ.filter fun i => hE.eigenvalues i ≠ 0) (by simp)
    fun i => ((hE.eigenvectorBasis i : ι → ℝ) ⬝ᵥ x) ^ 2 * (a * hE.eigenvalues i) ^ k,
    Finset.sum_filter_of_ne (p := fun i => hE.eigenvalues i ≠ 0) fun i _ hne hi => hne ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [eigenbasis_coeff_pow hT hP hE a i k x hx]
    ring
  · rw [eigenbasis_coeff_eq_zero hT hP hE hx hi, zero_pow two_ne_zero, zero_mul]

end Expansion

/-! #### The even projection of the torus slice -/

private lemma torusSliceFlip_mulVec (nx ny : ℕ) (v : ((Fin nx × Fin ny) → Bool) → ℝ)
    (σ : (Fin nx × Fin ny) → Bool) : (torusSliceFlip nx ny *ᵥ v) σ = v (fun p => !σ p) := by
  simp [torusSliceFlip, Matrix.mulVec, dotProduct]

private lemma torusSliceFlip_isHermitian (nx ny : ℕ) : (torusSliceFlip nx ny).IsHermitian := by
  have hflip : ∀ σ τ : (Fin nx × Fin ny) → Bool, σ = (fun p => !τ p) → τ = fun p => !σ p :=
    fun σ τ h => by funext p; simp [h]
  ext σ τ
  simp only [Matrix.conjTranspose_apply, star_trivial, torusSliceFlip, Matrix.of_apply]
  exact if_congr ⟨hflip σ τ, hflip τ σ⟩ rfl rfl

private lemma torusSliceFlip_mul_self (nx ny : ℕ) :
    torusSliceFlip nx ny * torusSliceFlip nx ny = 1 := by
  refine Matrix.ext_of_mulVec_single fun τ => ?_
  funext σ
  rw [← Matrix.mulVec_mulVec, torusSliceFlip_mulVec, torusSliceFlip_mulVec, Matrix.one_mulVec]
  simp

/-- The projection `(1 + J) / 2` onto flip-invariant slice vectors. -/
private def torusEvenProj (nx ny : ℕ) :
    Matrix ((Fin nx × Fin ny) → Bool) ((Fin nx × Fin ny) → Bool) ℝ :=
  (1 / 2 : ℝ) • (1 + (1 : ℝ) • torusSliceFlip nx ny)

private lemma torusEvenProj_isHermitian (nx ny : ℕ) : (torusEvenProj nx ny).IsHermitian := by
  rw [Matrix.IsHermitian, torusEvenProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, (torusSliceFlip_isHermitian nx ny).eq,
    star_trivial, star_trivial]

private lemma torusEvenProj_mul_self (nx ny : ℕ) :
    torusEvenProj nx ny * torusEvenProj nx ny = torusEvenProj nx ny := by
  have h : (1 + torusSliceFlip nx ny) * (1 + torusSliceFlip nx ny) =
      (2 : ℝ) • (1 + torusSliceFlip nx ny) := by
    rw [mul_add, add_mul, add_mul, torusSliceFlip_mul_self, mul_one, mul_one, one_mul, two_smul]
    abel
  rw [torusEvenProj, one_smul, smul_mul_smul_comm, h, smul_smul]
  norm_num

private lemma torusEvenProj_mulVec (nx ny : ℕ) {F : ((Fin nx × Fin ny) → Bool) → ℝ}
    (hF : ∀ σ, F (fun p => !σ p) = F σ) : torusEvenProj nx ny *ᵥ F = F := by
  funext σ
  rw [torusEvenProj, one_smul, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, Pi.add_apply, torusSliceFlip_mulVec, hF, smul_eq_mul]
  ring

private lemma torusZTransfer_posDef (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (β : ℝ)
    (hβ : 0 < β) : (torusZTransfer nx ny β).PosDef := by
  have h := (sec2_rotated_torus_partition_spectral nx ny β hβ
    (sliceIntraEnergy nx ny hnx hny false β)).1
  convert h using 1
  ext σ τ
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, torusZTransfer, Matrix.of_apply,
    intraRowHalfWeight, interRowMatrix, torusSliceIntra, sliceIntraEnergy, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, one_mul]

/-- The normalized `k`-step weight of an eigenvalue `r` is the exponential of its energy. -/
private lemma ratio_pow_eq_exp {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) {R : ℕ} (hR : 1 ≤ R)
    (k : ℕ) : (lam⁻¹ * r) ^ k =
      Real.exp (-((k : ℝ) / (R : ℝ)) * (-(R : ℝ) * Real.log (r / lam))) := by
  have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : -((k : ℝ) / (R : ℝ)) * (-(R : ℝ) * Real.log (r / lam)) = k * Real.log (r / lam) := by
    field_simp
  rw [he, Real.exp_nat_mul, Real.exp_log (div_pos hr hlam), div_eq_inv_mul]

/-- Concrete torus even-row spectral expansion and `2γ` decay (`Section 2.1`, Section 2.1 continuum step):
for EVERY `1 ≤ nx, ny, R_nat`, `0 < β`, `0 < γ`, if `i₀ : TorusSpecIdx nx ny β` is an even ground
state (`torusSpecParity i₀ = .even`, `torusSpecEnergy R_nat nx ny β i₀ = 0`) and EVERY nonvacuum
even state `i ≠ i₀` (`torusSpecParity i = .even`) has doubled energy
`2 * γ ≤ torusSpecEnergy R_nat nx ny β i`, then for EVERY flip-invariant slice vector
`F : ((Fin nx × Fin ny) → Bool) → ℝ` (`∀ σ, F (fun p => !σ p) = F σ`) and EVERY step `k : ℕ`:
1. Exact Parseval & reflected-correlation expansion in the orthonormal eigenbasis of the concrete
   even parity block `torusParityBlock nx ny β 1` (`c i := e_i ⬝ᵥ F`):
     `F ⬝ᵥ F = ∑ i : {i // torusEvenEig nx ny β i ≠ 0}, (c i) ^ 2` and
     `torusReflectedCorr nx ny k β F = ∑ i : {i // torusEvenEig nx ny β i ≠ 0}, (c i) ^ 2 * Real.exp (-((k : ℝ) / R_nat) * torusSpecEnergy R_nat nx ny β (Sum.inl i))`;
2. Exact vacuum subtraction and `2γ` exponential decay:
     `0 ≤ torusReflectedCorr nx ny k β F - torusVacInnerSq nx ny β F` and
     `torusReflectedCorr nx ny k β F - torusVacInnerSq nx ny β F ≤ (F ⬝ᵥ F) * Real.exp (-2 * γ * ((k : ℝ) / R_nat))`! -/
theorem sec2_torus_even_row_reflected_decay
    (nx ny R_nat : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (hR : 1 ≤ R_nat)
    (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ)
    (i₀ : TorusSpecIdx nx ny β)
    (hi₀_ev : torusSpecParity i₀ = .even)
    (hi₀_en : torusSpecEnergy R_nat nx ny β i₀ = 0)
    (heven_gap : ∀ i, torusSpecParity i = .even → i ≠ i₀ →
      2 * γ ≤ torusSpecEnergy R_nat nx ny β i)
    (F : ((Fin nx × Fin ny) → Bool) → ℝ)
    (hF_even : ∀ σ, F (fun p => !σ p) = F σ) :
    let c : {i // torusEvenEig nx ny β i ≠ 0} → ℝ := fun i =>
      (fun σ => (torusParityBlock_isHermitian nx ny β 1).eigenvectorBasis i.1 σ) ⬝ᵥ F
    F ⬝ᵥ F = ∑ i : {i // torusEvenEig nx ny β i ≠ 0}, (c i) ^ 2 ∧
    ∀ k : ℕ,
      torusReflectedCorr nx ny k β F =
        ∑ i : {i // torusEvenEig nx ny β i ≠ 0},
          (c i) ^ 2 * Real.exp (-((k : ℝ) / (R_nat : ℝ)) * torusSpecEnergy R_nat nx ny β (Sum.inl i)) ∧
      0 ≤ torusReflectedCorr nx ny k β F - torusVacInnerSq nx ny β F ∧
      torusReflectedCorr nx ny k β F - torusVacInnerSq nx ny β F ≤
        (F ⬝ᵥ F) * Real.exp (-2 * γ * ((k : ℝ) / (R_nat : ℝ))) := by
  intro c
  have hT := torusZTransfer_posDef nx ny hnx hny β hβ
  have hP := torusEvenProj_isHermitian nx ny
  have hE : (torusZTransfer nx ny β * torusEvenProj nx ny).IsHermitian :=
    torusParityBlock_isHermitian nx ny β 1
  have hPF := torusEvenProj_mulVec nx ny hF_even
  have hlam : 0 < torusLamTop nx ny β :=
    (sec2_torusIsingZ_concrete_parity_spectrum nx ny hnx hny β hβ).1
  have hpos : ∀ i : {i // torusEvenEig nx ny β i ≠ 0}, 0 < torusEvenEig nx ny β i.1 := fun i =>
    eigenvalue_pos_of_ne_zero hT hP (torusEvenProj_mul_self nx ny) hE i.2
  have hnorm : F ⬝ᵥ F = ∑ i, (c i) ^ 2 := by
    have h := dotProduct_pow_mulVec_eq_sum hT hP hE 1 0 hPF
    simp only [pow_zero, Matrix.one_mulVec, mul_one] at h
    exact h
  have hcorr : ∀ k : ℕ, torusReflectedCorr nx ny k β F = ∑ i, (c i) ^ 2 *
      Real.exp (-((k : ℝ) / (R_nat : ℝ)) * torusSpecEnergy R_nat nx ny β (Sum.inl i)) := fun k => by
    refine (dotProduct_pow_mulVec_eq_sum hT hP hE (torusLamTop nx ny β)⁻¹ k hPF).trans ?_
    exact Finset.sum_congr rfl fun i _ => congrArg _ (ratio_pow_eq_exp (hpos i) hlam hR k)
  obtain ⟨a, rfl⟩ : ∃ a, i₀ = Sum.inl a := by
    rcases i₀ with a | b
    · exact ⟨a, rfl⟩
    · simp [torusSpecParity] at hi₀_ev
  have hR0 : (R_nat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- the ground state sits at the top eigenvalue, and nothing else does
  have ha : torusEvenEig nx ny β a.1 = torusLamTop nx ny β := by
    have hlog : Real.log (torusEvenEig nx ny β a.1 / torusLamTop nx ny β) = 0 :=
      (mul_eq_zero.mp hi₀_en).resolve_left (neg_ne_zero.mpr hR0)
    have h := Real.exp_log (div_pos (hpos a) hlam)
    rw [hlog, Real.exp_zero] at h
    exact (div_eq_one_iff_eq hlam.ne').mp h.symm
  have hgap : ∀ i : {i // torusEvenEig nx ny β i ≠ 0}, i ≠ a →
      2 * γ ≤ torusSpecEnergy R_nat nx ny β (Sum.inl i) := fun i hi =>
    heven_gap (Sum.inl i) rfl fun h => hi (Sum.inl_injective h)
  have hvac : torusVacInnerSq nx ny β F = (c a) ^ 2 := by
    have hfilter : (Finset.univ.filter fun i => torusEvenEig nx ny β i = torusLamTop nx ny β) =
        {a.1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hi => ?_, fun hi => hi ▸ ha⟩
      by_contra hne
      have h := hgap ⟨i, hi ▸ hlam.ne'⟩ fun h => hne (congrArg Subtype.val h)
      simp only [torusSpecEnergy, Sum.elim_inl, hi, div_self hlam.ne', Real.log_one, mul_zero] at h
      linarith
    rw [torusVacInnerSq, hfilter, Finset.sum_singleton]
  refine ⟨hnorm, fun k => ⟨hcorr k, ?_⟩⟩
  have hsub : torusReflectedCorr nx ny k β F - torusVacInnerSq nx ny β F =
      ∑ i ∈ Finset.univ.erase a, (c i) ^ 2 *
        Real.exp (-((k : ℝ) / (R_nat : ℝ)) * torusSpecEnergy R_nat nx ny β (Sum.inl i)) := by
    rw [hcorr k, hvac, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hi₀_en, mul_zero,
      Real.exp_zero, mul_one, add_sub_cancel_left]
  have hkR : 0 ≤ (k : ℝ) / (R_nat : ℝ) := by positivity
  rw [hsub]
  refine ⟨Finset.sum_nonneg fun i _ => by positivity, ?_⟩
  calc _ ≤ ∑ i ∈ Finset.univ.erase a, (c i) ^ 2 * Real.exp (-2 * γ * ((k : ℝ) / (R_nat : ℝ))) := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        refine Real.exp_le_exp.mpr ?_
        nlinarith [mul_le_mul_of_nonneg_left (hgap i (Finset.ne_of_mem_erase hi)) hkR]
    _ ≤ ∑ i, (c i) ^ 2 * Real.exp (-2 * γ * ((k : ℝ) / (R_nat : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ => by positivity
    _ = (F ⬝ᵥ F) * Real.exp (-2 * γ * ((k : ℝ) / (R_nat : ℝ))) := by rw [hnorm, Finset.sum_mul]

end
end IsingNontrivialScattering
