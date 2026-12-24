-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec2OriginalAxisFlipTrace
public import IsingNontrivialScattering.Proofs.Sec2TorusRowExpansion
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators Matrix Classical

/-! ### Section 2.2: Concrete Torus Odd-Block Eigenbasis Gram & Reflected-Heat Matrix Expansion -/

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

/-- Parseval's identity over the nonzero eigenvalues of `T * P`, for vectors in the range of `P`. -/
private lemma dotProduct_eq_sum_nonzero (hT : T.PosDef) (hP : P.IsHermitian)
    (hE : (T * P).IsHermitian) {x : ι → ℝ} (hx : P *ᵥ x = x) (y : ι → ℝ) :
    x ⬝ᵥ y = ∑ i : {i // hE.eigenvalues i ≠ 0},
      ((hE.eigenvectorBasis i.1 : ι → ℝ) ⬝ᵥ x) * ((hE.eigenvectorBasis i.1 : ι → ℝ) ⬝ᵥ y) := by
  rw [dotProduct_eq_sum_eigenbasis hE, ← Finset.sum_subtype
    (Finset.univ.filter fun i => hE.eigenvalues i ≠ 0) (by simp)
    fun i => ((hE.eigenvectorBasis i : ι → ℝ) ⬝ᵥ x) * ((hE.eigenvectorBasis i : ι → ℝ) ⬝ᵥ y),
    Finset.sum_filter_of_ne (p := fun i => hE.eigenvalues i ≠ 0) fun i _ hne hi => hne ?_]
  rw [eigenbasis_coeff_eq_zero hT hP hE hx hi, zero_mul]

/-- Spectral expansion of `x ⬝ᵥ (a • T) ^ k *ᵥ x` over the nonzero eigenvalues of `T * P`, for `x`
in the range of `P`. -/
private lemma dotProduct_pow_mulVec_eq_sum (hT : T.PosDef) (hP : P.IsHermitian)
    (hE : (T * P).IsHermitian) (a : ℝ) (k : ℕ) {x : ι → ℝ} (hx : P *ᵥ x = x) :
    x ⬝ᵥ ((a • T) ^ k *ᵥ x) = ∑ i : {i // hE.eigenvalues i ≠ 0},
      ((hE.eigenvectorBasis i.1 : ι → ℝ) ⬝ᵥ x) ^ 2 * (a * hE.eigenvalues i.1) ^ k := by
  rw [dotProduct_eq_sum_nonzero hT hP hE hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eigenbasis_coeff_pow hT hP hE a i k x hx]
  ring

end Expansion

/-- Real part of the trace of `Aᴴ * diagonal μ * A` for a complex matrix with real entries. -/
private lemma trace_conjTranspose_diagonal_mul_re {M N : ℕ} (c : Fin M → Fin N → ℝ)
    (μ : Fin M → ℝ) :
    (((Matrix.of fun k l => (c k l : ℂ)).conjTranspose *
      Matrix.diagonal (fun k => (μ k : ℂ)) * Matrix.of fun k l => (c k l : ℂ)).trace).re =
      ∑ l, ∑ k, (c k l) ^ 2 * μ k := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-! #### The odd projection of the torus slice -/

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

/-- The projection `(1 - J) / 2` onto flip-odd slice vectors. -/
private def torusOddProj (nx ny : ℕ) :
    Matrix ((Fin nx × Fin ny) → Bool) ((Fin nx × Fin ny) → Bool) ℝ :=
  (1 / 2 : ℝ) • (1 + (-1 : ℝ) • torusSliceFlip nx ny)

private lemma torusOddProj_isHermitian (nx ny : ℕ) : (torusOddProj nx ny).IsHermitian := by
  rw [Matrix.IsHermitian, torusOddProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, (torusSliceFlip_isHermitian nx ny).eq,
    star_trivial, star_trivial]

private lemma torusOddProj_mul_self (nx ny : ℕ) :
    torusOddProj nx ny * torusOddProj nx ny = torusOddProj nx ny := by
  have h : (1 + (-1 : ℝ) • torusSliceFlip nx ny) * (1 + (-1 : ℝ) • torusSliceFlip nx ny) =
      (2 : ℝ) • (1 + (-1 : ℝ) • torusSliceFlip nx ny) := by
    rw [mul_add, add_mul, add_mul, smul_mul_smul_comm, torusSliceFlip_mul_self, mul_one, mul_one,
      one_mul, two_smul, neg_one_mul, neg_neg, one_smul]
    abel
  rw [torusOddProj, smul_mul_smul_comm, h, smul_smul]
  norm_num

private lemma torusOddProj_mulVec (nx ny : ℕ) {F : ((Fin nx × Fin ny) → Bool) → ℝ}
    (hF : ∀ σ, F (fun p => !σ p) = -F σ) : torusOddProj nx ny *ᵥ F = F := by
  funext σ
  rw [torusOddProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.smul_apply, Pi.add_apply, Pi.smul_apply, torusSliceFlip_mulVec, hF, smul_eq_mul, smul_eq_mul]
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

/-- Concrete odd-block eigenbasis Gram and heat-trace representation on `torusZTransfer`:
for any positive lattice sizes `nx, ny, R_nat ≥ 1`, inverse temperature `β > 0`, and any family
of `N` spin-odd slice vectors `F : Fin N → ((Fin nx × Fin ny) → Bool) → ℝ`
(`∀ l σ, F l (fun p => !σ p) = -F l σ`), there exist `M : ℕ`, an injection
`emb : Fin M ↪ { i : TorusSpecIdx nx ny β // torusSpecParity i = .odd }`, and a complex matrix
`A : Matrix (Fin M) (Fin N) ℂ` such that:
1. Every odd mode `k : Fin M` has nonnegative energy
   `0 ≤ torusSpecEnergy R_nat nx ny β (emb k).1`;
2. The Gram matrix `Aᴴ * A` has entries `(Aᴴ * A) l₁ l₂ = ((F l₁ ⬝ᵥ F l₂ : ℝ) : ℂ)`;
3. For every discrete step `k_step : ℕ`, with weights
   `μ k := Real.exp (-((k_step : ℝ) / (R_nat : ℝ)) * torusSpecEnergy R_nat nx ny β (emb k).1)`,
   the reflected heat trace equals
   `((Aᴴ * Matrix.diagonal (fun k => (μ k : ℂ)) * A).trace).re = ∑ l : Fin N, torusReflectedCorr nx ny k_step β (F l)`;
4. For every continuum time `t ≥ 0`, setting `k_step := Nat.floor ((R_nat : ℝ) * t) + 1` and
   `μ_t k := Real.exp (-t * torusSpecEnergy R_nat nx ny β (emb k).1)`,
   `∑ l : Fin N, torusReflectedCorr nx ny k_step β (F l) ≤ ((Aᴴ * Matrix.diagonal (fun k => (μ_t k : ℂ)) * A).trace).re`. -/
theorem sec2_torus_odd_block_gram_and_heat
    (nx ny R_nat N : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (hR : 1 ≤ R_nat)
    (β : ℝ) (hβ : 0 < β)
    (F : Fin N → ((Fin nx × Fin ny) → Bool) → ℝ)
    (hF_odd : ∀ l σ, F l (fun p => !σ p) = -F l σ) :
    ∃ (M : ℕ) (emb : Fin M ↪ { i : TorusSpecIdx nx ny β // torusSpecParity i = .odd })
      (A : Matrix (Fin M) (Fin N) ℂ),
      (∀ k : Fin M, 0 ≤ torusSpecEnergy R_nat nx ny β (emb k).1) ∧
      (∀ l₁ l₂ : Fin N, (A.conjTranspose * A) l₁ l₂ = ((F l₁ ⬝ᵥ F l₂ : ℝ) : ℂ)) ∧
      (∀ k_step : ℕ,
        let μ : Fin M → ℝ := fun k =>
          Real.exp (-((k_step : ℝ) / (R_nat : ℝ)) * torusSpecEnergy R_nat nx ny β (emb k).1)
        ((A.conjTranspose * Matrix.diagonal (fun k => (μ k : ℂ)) * A).trace).re =
          ∑ l : Fin N, torusReflectedCorr nx ny k_step β (F l)) ∧
      (∀ t : ℝ, 0 ≤ t →
        let k_step : ℕ := Nat.floor ((R_nat : ℝ) * t) + 1
        let μ_t : Fin M → ℝ := fun k =>
          Real.exp (-t * torusSpecEnergy R_nat nx ny β (emb k).1)
        ∑ l : Fin N, torusReflectedCorr nx ny k_step β (F l) ≤
          ((A.conjTranspose * Matrix.diagonal (fun k => (μ_t k : ℂ)) * A).trace).re) := by
  have hT := torusZTransfer_posDef nx ny hnx hny β hβ
  have hP := torusOddProj_isHermitian nx ny
  have hO : (torusZTransfer nx ny β * torusOddProj nx ny).IsHermitian :=
    torusParityBlock_isHermitian nx ny β (-1)
  have hPF := fun l => torusOddProj_mulVec nx ny (hF_odd l)
  have hspec := sec2_torusIsingZ_concrete_parity_spectrum nx ny hnx hny β hβ
  have hlam : 0 < torusLamTop nx ny β := hspec.1
  have hpos : ∀ i : {i // torusOddEig nx ny β i ≠ 0}, 0 < torusOddEig nx ny β i.1 := fun i =>
    eigenvalue_pos_of_ne_zero hT hP (torusOddProj_mul_self nx ny) hO i.2
  let e : Fin (Fintype.card {i // torusOddEig nx ny β i ≠ 0}) ≃ {i // torusOddEig nx ny β i ≠ 0} :=
    (Fintype.equivFin _).symm
  let emb : Fin (Fintype.card {i // torusOddEig nx ny β i ≠ 0}) ↪
      {i : TorusSpecIdx nx ny β // torusSpecParity i = .odd} :=
    ⟨fun k => ⟨Sum.inr (e k), rfl⟩, fun _ _ h =>
      e.injective (Sum.inr_injective (congrArg Subtype.val h))⟩
  let c : Fin (Fintype.card {i // torusOddEig nx ny β i ≠ 0}) → Fin N → ℝ := fun k l =>
    (hO.eigenvectorBasis (e k).1 : ((Fin nx × Fin ny) → Bool) → ℝ) ⬝ᵥ F l
  have henergy : ∀ k, 0 ≤ torusSpecEnergy R_nat nx ny β (emb k).1 := fun k =>
    hspec.2.2.1 R_nat (emb k).1
  have hgram : ∀ l₁ l₂, F l₁ ⬝ᵥ F l₂ = ∑ k, c k l₁ * c k l₂ := fun l₁ l₂ =>
    (dotProduct_eq_sum_nonzero hT hP hO (hPF l₁) (F l₂)).trans (e.sum_comp _).symm
  have hcorr : ∀ (k_step : ℕ) (l : Fin N), torusReflectedCorr nx ny k_step β (F l) =
      ∑ k, (c k l) ^ 2 * Real.exp (-((k_step : ℝ) / (R_nat : ℝ)) *
        torusSpecEnergy R_nat nx ny β (emb k).1) := fun k_step l => by
    refine (dotProduct_pow_mulVec_eq_sum hT hP hO (torusLamTop nx ny β)⁻¹ k_step (hPF l)).trans
      ((e.sum_comp _).symm.trans (Finset.sum_congr rfl fun k _ => ?_))
    exact congrArg _ (ratio_pow_eq_exp (hpos (e k)) hlam hR k_step)
  refine ⟨_, emb, Matrix.of fun k l => (c k l : ℂ), henergy, fun l₁ l₂ => ?_, fun k_step => ?_,
    fun t _ => ?_⟩
  · rw [hgram, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_mul]
  · intro μ
    rw [trace_conjTranspose_diagonal_mul_re]
    exact Finset.sum_congr rfl fun l _ => (hcorr k_step l).symm
  · intro k_step μ_t
    rw [trace_conjTranspose_diagonal_mul_re]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [hcorr]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ?_) (henergy k))
    have hR0 : (0 : ℝ) < R_nat := Nat.cast_pos.mpr hR
    rw [le_div_iff₀ hR0, mul_comm]
    exact_mod_cast (Nat.lt_floor_add_one ((R_nat : ℝ) * t)).le

end
end IsingNontrivialScattering
