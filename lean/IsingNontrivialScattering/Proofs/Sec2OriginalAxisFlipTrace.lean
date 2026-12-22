-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec2RotatedPartition
public import IsingNontrivialScattering.Proofs.Sec2TorusRotationEquiv
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Star.Real

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators
open Matrix

/-! ### Section 2.1–2.2: Original-Axis Closing-Bond Flip-Trace Identity & Universal `|R¹ - 1| ≤ R⁰ - 1` -/

/-- Spin-flip involution on a 2D slice `SliceSpin nx ny = (Fin nx × Fin ny) → Bool`. -/
def sliceFlip {nx ny : ℕ} (σ : SliceSpin nx ny) : SliceSpin nx ny := fun p => !σ p

/-- Spin-flip permutation matrix `J_flip` on `SliceSpin nx ny`. -/
def sliceFlipMatrix (nx ny : ℕ) : Matrix (SliceSpin nx ny) (SliceSpin nx ny) ℝ :=
  Matrix.of fun σ τ => if τ = sliceFlip σ then 1 else 0

/-- Original-axis (`z`-direction) transfer matrix `T_z nx ny β` on a 2D `(x, y)`-slice `SliceSpin nx ny`
for `1 ≤ nx, ny` and `β > 0`. -/
def zTransferMatrix (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (β : ℝ) :
    Matrix (SliceSpin nx ny) (SliceSpin nx ny) ℝ :=
  let d := intraRowHalfWeight nx ny (sliceIntraEnergy nx ny hnx hny false β)
  Matrix.diagonal d * interRowMatrix nx ny β * Matrix.diagonal d

/-! #### Twisted path sums for powers of a matrix -/

private lemma sum_fin_cons {ι : Type*} [Fintype ι] {n : ℕ} (F : (Fin (n + 1) → ι) → ℝ) :
    ∑ cfg, F cfg = ∑ i, ∑ c : Fin n → ι, F (Fin.cons i c) := by
  rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  rfl

private lemma pow_succ_apply_eq_path_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (n : ℕ) (i j : ι) :
    (T ^ (n + 1)) i j =
      ∑ c : Fin n → ι, ∏ a : Fin (n + 1),
        T ((Fin.cons i c : Fin (n + 1) → ι) a) ((Fin.snoc c j : Fin (n + 1) → ι) a) := by
  induction n generalizing i with
  | zero => simp [Fin.snoc]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, sum_fin_cons]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fin.prod_univ_succ (n := n + 1), ← Fin.cons_snoc_eq_snoc_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]

/-- Cyclic path sum in which the closing step ends at `g` of the initial state. -/
private lemma sum_pow_succ_apply_twist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (g : ι → ι) (n : ℕ) :
    ∑ i, (T ^ (n + 1)) i (g i) = ∑ cfg : Fin (n + 1) → ι, ∏ a : Fin (n + 1),
      T (cfg a) (if a = Fin.last n then g (cfg (a + 1)) else cfg (a + 1)) := by
  rw [sum_fin_cons]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ_apply_eq_path_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.prod_congr rfl fun a _ => ?_
  congr 1
  refine Fin.lastCases ?_ (fun b => ?_) a
  · simp
  · rw [ite_eq_right (Fin.castSucc_lt_last b).ne, Fin.snoc_castSucc, Fin.coeSucc_eq_succ, Fin.cons_succ]

private lemma prod_succ_shift {n : ℕ} (f : Fin (n + 1) → ℝ) : ∏ a, f (a + 1) = ∏ a, f a :=
  Fintype.prod_equiv (Equiv.addRight (1 : Fin (n + 1))) _ _ fun _ => rfl

private lemma prod_rotate {nx ny nz : ℕ} (F : Fin nx → Fin ny → Fin nz → ℝ) :
    ∏ a, ∏ b, ∏ c, F a b c = ∏ c, ∏ a, ∏ b, F a b c := by
  rw [Finset.prod_comm (f := fun c a => ∏ b, F a b c)]
  exact Finset.prod_congr rfl fun a _ => Finset.prod_comm

/-! #### The slice flip and the transfer matrix -/

private lemma spinVal_not (b : Bool) : spinVal (!b) = -spinVal b := by
  cases b <;> simp [spinVal]

private lemma sliceFlip_sliceFlip {nx ny : ℕ} (σ : SliceSpin nx ny) :
    sliceFlip (sliceFlip σ) = σ := by
  funext p
  simp [sliceFlip]

private lemma sliceIntraEnergy_flip (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (seam : Bool) (β : ℝ)
    (σ : SliceSpin nx ny) :
    sliceIntraEnergy nx ny hnx hny seam β (sliceFlip σ) =
      sliceIntraEnergy nx ny hnx hny seam β σ := by
  simp only [sliceIntraEnergy, sliceFlip, spinVal_not, neg_mul_neg]

private lemma zTransferMatrix_apply (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (β : ℝ)
    (σ τ : SliceSpin nx ny) :
    zTransferMatrix nx ny hnx hny β σ τ =
      intraRowHalfWeight nx ny (sliceIntraEnergy nx ny hnx hny false β) σ *
        interRowMatrix nx ny β σ τ *
        intraRowHalfWeight nx ny (sliceIntraEnergy nx ny hnx hny false β) τ := by
  simp only [zTransferMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]

private lemma intraRowHalfWeight_flip (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (β : ℝ)
    (σ : SliceSpin nx ny) :
    intraRowHalfWeight nx ny (sliceIntraEnergy nx ny hnx hny false β) (sliceFlip σ) =
      intraRowHalfWeight nx ny (sliceIntraEnergy nx ny hnx hny false β) σ := by
  rw [intraRowHalfWeight, intraRowHalfWeight, sliceIntraEnergy_flip]

private lemma zTransferMatrix_flip_flip (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (β : ℝ)
    (σ τ : SliceSpin nx ny) :
    zTransferMatrix nx ny hnx hny β (sliceFlip σ) (sliceFlip τ) =
      zTransferMatrix nx ny hnx hny β σ τ := by
  rw [zTransferMatrix_apply, zTransferMatrix_apply, intraRowHalfWeight_flip,
    intraRowHalfWeight_flip]
  simp only [interRowMatrix, Matrix.of_apply, sliceFlip, spinVal_not, neg_mul_neg]

private lemma zTransferMatrix_posDef (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (β : ℝ)
    (hβ : 0 < β) : (zTransferMatrix nx ny hnx hny β).PosDef :=
  (sec2_rotated_torus_partition_spectral nx ny β hβ (sliceIntraEnergy nx ny hnx hny false β)).1

private lemma zTransferMatrix_nonneg (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (β : ℝ)
    (σ τ : SliceSpin nx ny) : 0 ≤ zTransferMatrix nx ny hnx hny β σ τ := by
  rw [zTransferMatrix_apply]
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) (Real.exp_pos _).le

/-! #### Grouping the torus spins by `z`-slices -/

/-- Spin configurations on the torus, viewed as `z`-indexed families of `(x, y)`-slices. -/
private def zSliceEquiv (nx ny nz : ℕ) :
    ((Fin nx × Fin ny × Fin nz) → Bool) ≃ (Fin nz → SliceSpin nx ny) where
  toFun σ c p := σ (p.1, p.2, c)
  invFun cfg q := cfg q.2.2 (q.1, q.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma closing_bond_eq {nx ny n : ℕ} (seam : Bool) (β : ℝ) (c : Fin (n + 1)) (x : Bool)
    (τ : SliceSpin nx ny) (p : Fin nx × Fin ny) :
    Real.exp ((if seam && (c.1 + 1 = n + 1) then -1 else 1) * β * (spinVal x * spinVal (τ p))) =
      Real.exp (β * (spinVal x * spinVal
        ((if c = Fin.last n then (if seam then sliceFlip τ else τ) else τ) p))) := by
  have hc : c = Fin.last n ↔ c.1 + 1 = n + 1 := by
    rw [Fin.ext_iff, Fin.val_last]; omega
  by_cases h : c.1 + 1 = n + 1
  · cases seam
    · simp
    · simp [hc.mpr h, sliceFlip, spinVal_not]
  · simp only [mt hc.mp h, h, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, one_mul]

/-- Both seams at once: the torus partition function is the sum of the entries of `T ^ (n + 1)`
from a slice to itself (untwisted) or to its flip (twisted). -/
private lemma torusIsingZ_eq_twisted_sum (nx ny n : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny)
    (seam : Bool) (β : ℝ) :
    torusIsingZ nx ny (n + 1) seam β =
      ∑ σ, ((zTransferMatrix nx ny hnx hny β) ^ (n + 1)) σ (if seam then sliceFlip σ else σ) := by
  rw [sum_pow_succ_apply_twist _ (fun σ => if seam then sliceFlip σ else σ)]
  unfold torusIsingZ
  simp only [hnx, hny, Nat.le_add_left, and_self, ↓reduceDIte]
  refine Fintype.sum_equiv (zSliceEquiv nx ny (n + 1)) _ _ fun σ => ?_
  have hnext : ∀ a : Fin (n + 1),
      (⟨(a.1 + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ : Fin (n + 1)) = a + 1 := fun a =>
    Fin.ext (by simp [Fin.val_add])
  have hd : ∀ (c : Fin (n + 1)) (τ : SliceSpin nx ny),
      intraRowHalfWeight nx ny (sliceIntraEnergy nx ny hnx hny false β)
        (if c = Fin.last n then (if seam then sliceFlip τ else τ) else τ) =
      intraRowHalfWeight nx ny (sliceIntraEnergy nx ny hnx hny false β) τ := fun c τ => by
    split_ifs <;> simp only [intraRowHalfWeight_flip]
  simp only [zTransferMatrix_apply, hd, hnext, Finset.prod_mul_distrib]
  rw [prod_succ_shift fun c => intraRowHalfWeight nx ny (sliceIntraEnergy nx ny hnx hny false β)
      (zSliceEquiv nx ny (n + 1) σ c),
    mul_right_comm (∏ c, intraRowHalfWeight nx ny _ (zSliceEquiv nx ny (n + 1) σ c))]
  rw [prod_rotate (nx := nx) (ny := ny) (nz := n + 1),
    prod_rotate (nx := nx) (ny := ny) (nz := n + 1),
    prod_rotate (nx := nx) (ny := ny) (nz := n + 1)]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [intraRowHalfWeight, ← Real.exp_add, add_halves]
  simp only [sliceIntraEnergy, Real.exp_add, Real.exp_sum, Fintype.prod_prod_type,
    interRowMatrix, Matrix.of_apply, Finset.prod_mul_distrib]
  congr 1
  · simp [zSliceEquiv]
  · exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ =>
      closing_bond_eq seam β c _ (zSliceEquiv nx ny (n + 1) σ (c + 1)) (a, b)

private lemma trace_sliceFlipMatrix_mul (nx ny : ℕ)
    (M : Matrix (SliceSpin nx ny) (SliceSpin nx ny) ℝ) :
    (sliceFlipMatrix nx ny * M).trace = ∑ σ, M σ (sliceFlip σ) := by
  rw [Matrix.trace_mul_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single (sliceFlip σ)]
  · simp [sliceFlipMatrix, sliceFlip_sliceFlip]
  · intro τ _ hτ
    have hne : σ ≠ sliceFlip τ := fun h => hτ (by rw [h, sliceFlip_sliceFlip])
    simp [sliceFlipMatrix, hne]
  · simp

/-- Exact original-axis closing-bond transfer-matrix identities for BOTH untwisted (`seam = false`)
and spin-flip twisted (`seam = true`) 3D periodic Ising tori:
for EVERY `1 ≤ nx, ny, nz` and `β > 0`:
1. `torusIsingZ nx ny nz false β = ((zTransferMatrix nx ny hnx hny β) ^ nz).trace`;
2. `torusIsingZ nx ny nz true β = (sliceFlipMatrix nx ny * (zTransferMatrix nx ny hnx hny β) ^ nz).trace`! -/
theorem sec2_torusIsingZ_original_axis_flip_trace
    (nx ny nz : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (hnz : 1 ≤ nz) (β : ℝ) :
    torusIsingZ nx ny nz false β = ((zTransferMatrix nx ny hnx hny β) ^ nz).trace ∧
    torusIsingZ nx ny nz true β = (sliceFlipMatrix nx ny * (zTransferMatrix nx ny hnx hny β) ^ nz).trace := by
  obtain ⟨n, rfl⟩ : ∃ n, nz = n + 1 := ⟨nz - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [torusIsingZ_eq_twisted_sum nx ny n hnx hny]
    rfl
  · rw [torusIsingZ_eq_twisted_sum nx ny n hnx hny, trace_sliceFlipMatrix_mul]
    rfl

/-! #### Spectral lemmas for real symmetric matrices -/

section Spectral

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma trace_pow_eq_sum_eigenvalues_pow {T : Matrix ι ι ℝ} (hT : T.IsHermitian) (s : ℕ) :
    (T ^ s).trace = ∑ i, hT.eigenvalues i ^ s := by
  conv_lhs => rw [hT.spectral_theorem, ← map_pow, Matrix.diagonal_pow,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    Matrix.trace_diagonal]
  simp

private lemma trace_pow_eq_sum_nonzero_eigenvalues_pow {T : Matrix ι ι ℝ} (hT : T.IsHermitian)
    {s : ℕ} (hs : s ≠ 0) :
    (T ^ s).trace = ∑ i : {i // hT.eigenvalues i ≠ 0}, hT.eigenvalues i.1 ^ s := by
  rw [trace_pow_eq_sum_eigenvalues_pow hT, ← Finset.sum_subtype
    (Finset.univ.filter fun i => hT.eigenvalues i ≠ 0) (by simp) fun i => hT.eigenvalues i ^ s]
  refine (Finset.sum_filter_of_ne (p := fun i => hT.eigenvalues i ≠ 0) fun i _ hi h0 => hi ?_).symm
  rw [h0, zero_pow hs]

/-- The Rayleigh quotient of a real symmetric matrix is at most any upper bound of its
eigenvalues. -/
private lemma dotProduct_mulVec_le_of_eigenvalues_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {r : ℝ} (hr : ∀ i, hA.eigenvalues i ≤ r) (x : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ r * (x ⬝ᵥ x) := by
  have hdiag : (Matrix.diagonal fun i => r - hA.eigenvalues i).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => sub_nonneg.mpr (hr i)
  have hpsd := hdiag.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  have hsub : (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
      (Matrix.diagonal fun i => r - hA.eigenvalues i) *
      (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ = r • (1 : Matrix ι ι ℝ) - A := by
    have hspec := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hsplit : (Matrix.diagonal fun i => r - hA.eigenvalues i) =
        r • (1 : Matrix ι ι ℝ) - Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
      congr 1
      funext i
      simp
    have hunit : (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
        (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ = 1 :=
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
    rw [hsplit, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hunit]
    exact congrArg _ hspec.symm
  rw [hsub] at hpsd
  have h := hpsd.dotProduct_mulVec_nonneg x
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h
  linarith

private lemma exists_eigenvector {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ A *ᵥ v = hA.eigenvalues i • v := by
  refine ⟨hA.eigenvectorBasis i, fun h => ?_, hA.mulVec_eigenvectorBasis i⟩
  exact hA.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h j)

omit [DecidableEq ι] in
private lemma dotProduct_mulVec_le_abs {T : Matrix ι ι ℝ} (hT : ∀ i j, 0 ≤ T i j) (v : ι → ℝ) :
    v ⬝ᵥ (T *ᵥ v) ≤ (fun i => |v i|) ⬝ᵥ (T *ᵥ fun i => |v i|) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc v i * (T i j * v j) ≤ |v i * (T i j * v j)| := le_abs_self _
    _ = |v i| * (T i j * |v j|) := by rw [abs_mul, abs_mul, abs_of_nonneg (hT i j)]

/-! #### Parity blocks of a flip-invariant matrix -/

/-- The parity projection `(1 + ε J) / 2` for a symmetric involution `J` and a sign `ε`. -/
private def parityProj (J : Matrix ι ι ℝ) (ε : ℝ) : Matrix ι ι ℝ := (1 / 2 : ℝ) • (1 + ε • J)

private lemma parityProj_idem {J : Matrix ι ι ℝ} (hJJ : J * J = 1) {ε : ℝ} (hε : ε * ε = 1) :
    IsIdempotentElem (parityProj J ε) := by
  have h : (1 + ε • J) * (1 + ε • J) = (2 : ℝ) • (1 + ε • J) := by
    rw [mul_add, add_mul, add_mul, smul_mul_smul_comm, hJJ, hε, one_smul, mul_one, mul_one,
      one_mul, two_smul]
    abel
  rw [IsIdempotentElem, parityProj, smul_mul_smul_comm, h, smul_smul]
  norm_num

private lemma parityProj_commute {J T : Matrix ι ι ℝ} (hJT : J * T = T * J) (ε : ℝ) :
    Commute T (parityProj J ε) := by
  have h : Commute T J := hJT.symm
  exact (((Commute.one_right T).add_right (h.smul_right ε)).smul_right _)

private lemma parityBlock_posSemidef {J T : Matrix ι ι ℝ} (hT : T.PosDef) (hJJ : J * J = 1)
    (hJ : Jᴴ = J) (hJT : J * T = T * J) {ε : ℝ} (hε : ε * ε = 1) :
    (T * parityProj J ε).PosSemidef := by
  have hP : (parityProj J ε)ᴴ = parityProj J ε := by
    rw [parityProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      hJ, Matrix.conjTranspose_one, star_trivial, star_trivial]
  have h := hT.posSemidef.conjTranspose_mul_mul_same (parityProj J ε)
  rwa [hP, ← (parityProj_commute hJT ε).eq, mul_assoc, (parityProj_idem hJJ hε).eq] at h

private lemma trace_parityBlock_pow {J T : Matrix ι ι ℝ} (hJJ : J * J = 1)
    (hJT : J * T = T * J) {ε : ℝ} (hε : ε * ε = 1) {m : ℕ} (hm : m ≠ 0) :
    ((T * parityProj J ε) ^ m).trace = (1 / 2) * ((T ^ m).trace + ε * (J * T ^ m).trace) := by
  rw [(parityProj_commute hJT ε).mul_pow, (parityProj_idem hJJ hε).pow_eq hm, parityProj,
    mul_smul_comm, mul_add, mul_one, mul_smul_comm, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_mul_comm _ J, smul_eq_mul, smul_eq_mul]

/-- Parity block on a vector of the matching parity. -/
private lemma parityBlock_mulVec {J T : Matrix ι ι ℝ} {ε : ℝ} (hε : ε * ε = 1) {v : ι → ℝ}
    (hv : J *ᵥ v = ε • v) : (T * parityProj J ε) *ᵥ v = T *ᵥ v := by
  rw [← Matrix.mulVec_mulVec, parityProj, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, hv, smul_smul, hε, one_smul, ← two_smul ℝ v, smul_smul]
  norm_num

/-- An eigenvector of a parity block with nonzero eigenvalue has the matching parity. -/
private lemma parity_of_eigenvector {J T : Matrix ι ι ℝ} (hJJ : J * J = 1)
    (hJT : J * T = T * J) {ε r : ℝ} (hε : ε * ε = 1) (hr : r ≠ 0) {v : ι → ℝ}
    (hv : (T * parityProj J ε) *ᵥ v = r • v) : J *ᵥ v = ε • v := by
  have hJP : J * (T * parityProj J ε) = ε • (T * parityProj J ε) := by
    rw [← mul_assoc, hJT, mul_assoc, ← mul_smul_comm]
    congr 1
    rw [parityProj, mul_smul_comm, mul_add, mul_smul_comm, hJJ, mul_one, smul_comm ε (1 / 2 : ℝ),
      smul_add ε, smul_smul ε ε, hε, one_smul, add_comm]
  have h : r • (J *ᵥ v) = r • (ε • v) := by
    rw [← Matrix.mulVec_smul, ← hv, Matrix.mulVec_mulVec, hJP, Matrix.smul_mulVec, hv, smul_comm]
  exact smul_right_injective _ hr h

/-- Joint parity spectrum of a positive definite, entrywise nonnegative matrix commuting with the
permutation matrix of an involution, with an even largest eigenvalue. -/
private lemma exists_parity_spectrum [Nonempty ι] {J T : Matrix ι ι ℝ} (hT : T.PosDef)
    (hT0 : ∀ i j, 0 ≤ T i j) (f : ι → ι) (hJf : ∀ (v : ι → ℝ) (i : ι), (J *ᵥ v) i = v (f i))
    (hJJ : J * J = 1) (hJ : Jᴴ = J) (hJT : J * T = T * J) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (parity : κ → SpinParity) (ev : κ → ℝ)
      (i₀ : κ), parity i₀ = .even ∧ (∀ k, 0 < ev k) ∧ (∀ k, ev k ≤ ev i₀) ∧
      ∀ m : ℕ, m ≠ 0 → (T ^ m).trace = ∑ k, ev k ^ m ∧
        (J * T ^ m).trace = ∑ k, (if parity k = .even then (1 : ℝ) else -1) * ev k ^ m := by
  have hp : (1 : ℝ) * 1 = 1 := one_mul 1
  have hn : (-1 : ℝ) * -1 = 1 := by norm_num
  have hE := parityBlock_posSemidef hT hJJ hJ hJT hp
  have hO := parityBlock_posSemidef hT hJJ hJ hJT hn
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max hE.isHermitian.eigenvalues
  -- Rayleigh bound on flip-invariant vectors
  have hray : ∀ x : ι → ℝ, (∀ i, x (f i) = x i) →
      x ⬝ᵥ (T *ᵥ x) ≤ hE.isHermitian.eigenvalues a₀ * (x ⬝ᵥ x) := fun x hx => by
    have hJx : J *ᵥ x = (1 : ℝ) • x := by
      funext i
      rw [hJf, hx, one_smul]
    rw [← parityBlock_mulVec hp hJx]
    exact dotProduct_mulVec_le_of_eigenvalues_le hE.isHermitian ha₀ x
  have hnorm : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ x := fun x hx => by
    simpa using dotProduct_star_self_pos_iff.mpr hx
  have htop : 0 < hE.isHermitian.eigenvalues a₀ := by
    have hone : (fun _ : ι => (1 : ℝ)) ≠ 0 := fun h =>
      one_ne_zero (congrFun h (Classical.arbitrary ι))
    have h1 := hT.dotProduct_mulVec_pos hone
    rw [star_trivial] at h1
    exact pos_of_mul_pos_left (h1.trans_le (hray _ fun _ => rfl)) (hnorm _ hone).le
  have hodd : ∀ b, hO.isHermitian.eigenvalues b ≠ 0 →
      hO.isHermitian.eigenvalues b ≤ hE.isHermitian.eigenvalues a₀ := fun b hb => by
    obtain ⟨v, hv0, hv⟩ := exists_eigenvector hO.isHermitian b
    have hJv := parity_of_eigenvector hJJ hJT hn hb hv
    have hTv : T *ᵥ v = hO.isHermitian.eigenvalues b • v := by
      rw [← hv, parityBlock_mulVec hn hJv]
    have habs : ∀ i, |v (f i)| = |v i| := fun i => by
      rw [← hJf v i, hJv]
      simp
    have hsq : (fun i => |v i|) ⬝ᵥ (fun i => |v i|) = v ⬝ᵥ v := by
      simp only [dotProduct, abs_mul_abs_self]
    have h := (dotProduct_mulVec_le_abs hT0 v).trans (hray _ habs)
    rw [hTv, dotProduct_smul, smul_eq_mul, hsq] at h
    exact le_of_mul_le_mul_right h (hnorm v hv0)
  refine ⟨{i // hE.isHermitian.eigenvalues i ≠ 0} ⊕ {i // hO.isHermitian.eigenvalues i ≠ 0},
    inferInstance, inferInstance, Sum.elim (fun _ => .even) (fun _ => .odd),
    Sum.elim (fun i => hE.isHermitian.eigenvalues i.1) (fun i => hO.isHermitian.eigenvalues i.1),
    Sum.inl ⟨a₀, htop.ne'⟩, rfl, ?_, ?_, fun m hm => ?_⟩
  · rintro (i | i)
    · exact lt_of_le_of_ne (hE.eigenvalues_nonneg i.1) i.2.symm
    · exact lt_of_le_of_ne (hO.eigenvalues_nonneg i.1) i.2.symm
  · rintro (i | i)
    · exact ha₀ i.1
    · exact hodd i.1 i.2
  · have h1 := trace_parityBlock_pow hJJ hJT hp hm
    have h2 := trace_parityBlock_pow hJJ hJT hn hm
    rw [trace_pow_eq_sum_nonzero_eigenvalues_pow hE.isHermitian hm] at h1
    rw [trace_pow_eq_sum_nonzero_eigenvalues_pow hO.isHermitian hm] at h2
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_true, ite_false,
      ← Finset.mul_sum, h1, h2]
    constructor <;> ring

end Spectral

/-! #### The slice flip as a symmetric involution commuting with the transfer matrix -/

private lemma sliceFlipMatrix_mulVec (nx ny : ℕ) (v : SliceSpin nx ny → ℝ) (σ : SliceSpin nx ny) :
    (sliceFlipMatrix nx ny *ᵥ v) σ = v (sliceFlip σ) := by
  simp [sliceFlipMatrix, Matrix.mulVec, dotProduct]

private lemma sliceFlipMatrix_mul_apply (nx ny : ℕ)
    (M : Matrix (SliceSpin nx ny) (SliceSpin nx ny) ℝ) (σ τ : SliceSpin nx ny) :
    (sliceFlipMatrix nx ny * M) σ τ = M (sliceFlip σ) τ := by
  simp [sliceFlipMatrix, Matrix.mul_apply]

private lemma eq_sliceFlip_comm {nx ny : ℕ} {σ τ : SliceSpin nx ny} :
    σ = sliceFlip τ ↔ τ = sliceFlip σ :=
  ⟨fun h => by rw [h, sliceFlip_sliceFlip], fun h => by rw [h, sliceFlip_sliceFlip]⟩

private lemma sliceFlipMatrix_conjTranspose (nx ny : ℕ) :
    (sliceFlipMatrix nx ny)ᴴ = sliceFlipMatrix nx ny := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, star_trivial, sliceFlipMatrix, Matrix.of_apply,
    eq_sliceFlip_comm (σ := σ)]

private lemma sliceFlipMatrix_mul_self (nx ny : ℕ) :
    sliceFlipMatrix nx ny * sliceFlipMatrix nx ny = 1 := by
  ext σ τ
  rw [sliceFlipMatrix_mul_apply]
  simp only [sliceFlipMatrix, Matrix.of_apply, sliceFlip_sliceFlip, Matrix.one_apply, eq_comm]

private lemma sliceFlipMatrix_commute (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (β : ℝ) :
    sliceFlipMatrix nx ny * zTransferMatrix nx ny hnx hny β =
      zTransferMatrix nx ny hnx hny β * sliceFlipMatrix nx ny := by
  ext σ τ
  rw [sliceFlipMatrix_mul_apply, Matrix.mul_apply, Finset.sum_eq_single (sliceFlip τ)]
  · rw [← zTransferMatrix_flip_flip nx ny hnx hny β σ (sliceFlip τ), sliceFlip_sliceFlip]
    simp [sliceFlipMatrix, sliceFlip_sliceFlip]
  · intro ρ _ hρ
    simp [sliceFlipMatrix, mt eq_sliceFlip_comm.mp hρ]
  · simp

private lemma exp_neg_log_ratio {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) (R s : ℕ) :
    Real.exp (-(s : ℝ) * ((R : ℝ) * -Real.log (r / lam))) = (r / lam) ^ (R * s) := by
  rw [← Real.exp_log (pow_pos (div_pos hr hlam) (R * s)), Real.log_pow]
  congr 1
  push_cast
  ring

/-- Universal original-axis parity spectrum, even Perron eigenvalue, and rectangle-wide
`|R¹ - 1| ≤ R⁰ - 1` bound for EVERY 3D periodic Ising torus `(nx, ny)` and `β > 0`:
there exist a strictly positive leading eigenvalue `λ_top > 0`, a finite eigenbasis
`(κ, parity, energy)` with an even zero-energy ground state `i₀` (`parity i₀ = .even`,
`energy i₀ = 0`, `∀ i, 0 ≤ energy i`), such that for EVERY `R_nat ≥ 1` and EVERY `s ≥ 1`:
1. `torusIsingZ nx ny (R_nat * s) false β = (λ_top ^ R_nat) ^ s * traceR0 (fun i => (R_nat : ℝ) * energy i) s`;
2. `torusIsingZ nx ny (R_nat * s) true β = (λ_top ^ R_nat) ^ s * traceR1 parity (fun i => (R_nat : ℝ) * energy i) s`;
3. `0 ≤ traceR0 (fun i => (R_nat : ℝ) * energy i) s - 1`;
4. `|traceR1 parity (fun i => (R_nat : ℝ) * energy i) s - 1| ≤ traceR0 (fun i => (R_nat : ℝ) * energy i) s - 1`! -/
theorem sec2_torusIsingZ_universal_parity_spectrum_and_bound
    (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (β : ℝ) (hβ : 0 < β) :
    ∃ (lam_top : ℝ) (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (parity : κ → SpinParity) (energy : κ → ℝ) (i₀ : κ),
      0 < lam_top ∧ parity i₀ = .even ∧ energy i₀ = 0 ∧ (∀ i, 0 ≤ energy i) ∧
      ∀ (R_nat s : ℕ), 1 ≤ R_nat → 1 ≤ s →
        let R0 := traceR0 (fun i => (R_nat : ℝ) * energy i) s
        let R1 := traceR1 parity (fun i => (R_nat : ℝ) * energy i) s
        torusIsingZ nx ny (R_nat * s) false β = (lam_top ^ R_nat) ^ s * R0 ∧
        torusIsingZ nx ny (R_nat * s) true β = (lam_top ^ R_nat) ^ s * R1 ∧
        0 ≤ R0 - 1 ∧
        |R1 - 1| ≤ R0 - 1 := by
  obtain ⟨κ, hκ, hdec, parity, ev, i₀, hi₀, hpos, hmax, htr⟩ :=
    exists_parity_spectrum (zTransferMatrix_posDef nx ny hnx hny β hβ)
      (zTransferMatrix_nonneg nx ny hnx hny β) sliceFlip (sliceFlipMatrix_mulVec nx ny)
      (sliceFlipMatrix_mul_self nx ny) (sliceFlipMatrix_conjTranspose nx ny)
      (sliceFlipMatrix_commute nx ny hnx hny β)
  refine ⟨ev i₀, κ, hκ, hdec, parity, fun i => -Real.log (ev i / ev i₀), i₀, hpos i₀, hi₀,
    by simp [div_self (hpos i₀).ne'], fun i => ?_, fun R_nat s hR hs => ?_⟩
  · exact neg_nonneg.mpr (Real.log_nonpos (div_pos (hpos i) (hpos i₀)).le
      ((div_le_one (hpos i₀)).mpr (hmax i)))
  have hRs : 1 ≤ R_nat * s := Nat.mul_pos hR hs
  obtain ⟨h0, h1⟩ := sec2_torusIsingZ_original_axis_flip_trace nx ny (R_nat * s) hnx hny hRs β
  obtain ⟨ht0, ht1⟩ := htr (R_nat * s) (by omega)
  have hterm : ∀ i, (ev i₀ ^ R_nat) ^ s * (ev i / ev i₀) ^ (R_nat * s) = ev i ^ (R_nat * s) :=
    fun i => by rw [← pow_mul, ← mul_pow, mul_div_cancel₀ _ (hpos i₀).ne']
  have hone : (ev i₀ / ev i₀) ^ (R_nat * s) = 1 := by rw [div_self (hpos i₀).ne', one_pow]
  have hnonneg : ∀ i, 0 ≤ (ev i / ev i₀) ^ (R_nat * s) := fun i =>
    pow_nonneg (div_pos (hpos i) (hpos i₀)).le _
  simp only [traceR0, traceR1, exp_neg_log_ratio (hpos _) (hpos i₀)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, ht0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hterm i).symm
  · rw [h1, ht1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm, hterm]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hone, add_sub_cancel_left]
    exact Finset.sum_nonneg fun i _ => hnonneg i
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ (fun i => (ev i / ev i₀) ^ (R_nat * s)) (Finset.mem_univ i₀),
      hone, hi₀, ite_eq_left rfl, mul_one, add_sub_cancel_left, add_sub_cancel_left]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hnonneg i)]
    split_ifs <;> simp

private lemma torusZTransfer_eq_zTransferMatrix (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (β : ℝ) :
    torusZTransfer nx ny β = zTransferMatrix nx ny hnx hny β := by
  ext σ τ
  rw [zTransferMatrix_apply]
  simp only [torusZTransfer, Matrix.of_apply, intraRowHalfWeight, interRowMatrix, torusSliceIntra,
    sliceIntraEnergy, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul]

private lemma torusParityBlock_eq (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (β ε : ℝ) :
    torusParityBlock nx ny β ε = zTransferMatrix nx ny hnx hny β * parityProj (sliceFlipMatrix nx ny) ε := by
  rw [torusParityBlock, torusZTransfer_eq_zTransferMatrix nx ny hnx hny β]
  rfl

/-- Concrete parity spectrum of the explicit `z`-transfer matrix `torusZTransfer nx ny β` defined in
`PaperInterfaces`: `TorusSpecIdx`, `torusSpecParity`, `torusSpecEnergy`, and `torusLamTop` satisfy
BOTH original-axis trace identities (`false` and `true`) and universal rectangle bounds `0 ≤ R⁰ - 1`
and `|R¹ - 1| ≤ R⁰ - 1` with ZERO existential array choices. -/
theorem sec2_torusIsingZ_concrete_parity_spectrum
    (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (β : ℝ) (hβ : 0 < β) :
    0 < torusLamTop nx ny β ∧
    (∃ i₀ : TorusSpecIdx nx ny β, torusSpecParity i₀ = .even ∧
      ∀ R_nat : ℕ, torusSpecEnergy R_nat nx ny β i₀ = 0) ∧
    (∀ R_nat i, 0 ≤ torusSpecEnergy R_nat nx ny β i) ∧
    ∀ (R_nat s : ℕ), 1 ≤ R_nat → 1 ≤ s →
      let R0 := traceR0 (torusSpecEnergy R_nat nx ny β) s
      let R1 := traceR1 (@torusSpecParity nx ny β) (torusSpecEnergy R_nat nx ny β) s
      torusIsingZ nx ny (R_nat * s) false β = (torusLamTop nx ny β ^ R_nat) ^ s * R0 ∧
      torusIsingZ nx ny (R_nat * s) true β = (torusLamTop nx ny β ^ R_nat) ^ s * R1 ∧
      0 ≤ R0 - 1 ∧
      |R1 - 1| ≤ R0 - 1 := by
  classical
  have hT := zTransferMatrix_posDef nx ny hnx hny β hβ
  have hT0 := zTransferMatrix_nonneg nx ny hnx hny β
  have hJJ := sliceFlipMatrix_mul_self nx ny
  have hJ := sliceFlipMatrix_conjTranspose nx ny
  have hJT := sliceFlipMatrix_commute nx ny hnx hny β
  have hp : (1 : ℝ) * 1 = 1 := one_mul 1
  have hn : (-1 : ℝ) * -1 = 1 := by norm_num
  have hE_eq := torusParityBlock_eq nx ny hnx hny β 1
  have hO_eq := torusParityBlock_eq nx ny hnx hny β (-1)
  have hE_psd : (torusParityBlock nx ny β 1).PosSemidef := hE_eq ▸ parityBlock_posSemidef hT hJJ hJ hJT hp
  have hO_psd : (torusParityBlock nx ny β (-1)).PosSemidef := hO_eq ▸ parityBlock_posSemidef hT hJJ hJ hJT hn
  have hE_herm := torusParityBlock_isHermitian nx ny β 1
  have hO_herm := torusParityBlock_isHermitian nx ny β (-1)
  obtain ⟨a₀, -, ha₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (torusEvenEig nx ny β)
  have ha₀ : ∀ i, torusEvenEig nx ny β i ≤ torusEvenEig nx ny β a₀ := fun i => by
    rw [← ha₀_eq]; exact Finset.le_sup' (torusEvenEig nx ny β) (Finset.mem_univ i)
  have hlam_eq : torusLamTop nx ny β = torusEvenEig nx ny β a₀ := ha₀_eq
  have hray : ∀ x : SliceSpin nx ny → ℝ, (∀ i, x (sliceFlip i) = x i) →
      x ⬝ᵥ (zTransferMatrix nx ny hnx hny β *ᵥ x) ≤ torusEvenEig nx ny β a₀ * (x ⬝ᵥ x) := fun x hx => by
    have hJx : sliceFlipMatrix nx ny *ᵥ x = (1 : ℝ) • x := by
      funext i; rw [sliceFlipMatrix_mulVec, hx, one_smul]
    rw [← parityBlock_mulVec hp hJx, ← hE_eq]
    exact dotProduct_mulVec_le_of_eigenvalues_le hE_herm ha₀ x
  have hnorm : ∀ x : SliceSpin nx ny → ℝ, x ≠ 0 → 0 < x ⬝ᵥ x := fun x hx => by
    simpa using dotProduct_star_self_pos_iff.mpr hx
  have htop : 0 < torusEvenEig nx ny β a₀ := by
    have hone : (fun _ : SliceSpin nx ny => (1 : ℝ)) ≠ 0 := fun h =>
      one_ne_zero (congrFun h (Classical.arbitrary _))
    have h1 := hT.dotProduct_mulVec_pos hone
    rw [star_trivial] at h1
    exact pos_of_mul_pos_left (h1.trans_le (hray _ fun _ => rfl)) (hnorm _ hone).le
  have hodd_le : ∀ b, torusOddEig nx ny β b ≠ 0 → torusOddEig nx ny β b ≤ torusEvenEig nx ny β a₀ := fun b hb => by
    obtain ⟨v, hv0, hv⟩ := exists_eigenvector hO_herm b
    have hv' : (zTransferMatrix nx ny hnx hny β * parityProj (sliceFlipMatrix nx ny) (-1)) *ᵥ v =
        torusOddEig nx ny β b • v := by
      rw [← hO_eq]; exact hv
    have hJv := parity_of_eigenvector hJJ hJT hn hb hv'
    have hTv : zTransferMatrix nx ny hnx hny β *ᵥ v = torusOddEig nx ny β b • v := by
      rw [← hv', parityBlock_mulVec hn hJv]
    have habs : ∀ i, |v (sliceFlip i)| = |v i| := fun i => by
      rw [← sliceFlipMatrix_mulVec nx ny v i, hJv]; simp
    have hsq : (fun i => |v i|) ⬝ᵥ (fun i => |v i|) = v ⬝ᵥ v := by
      simp only [dotProduct, abs_mul_abs_self]
    have h := (dotProduct_mulVec_le_abs hT0 v).trans (hray _ habs)
    rw [hTv, dotProduct_smul, smul_eq_mul, hsq] at h
    exact le_of_mul_le_mul_right h (hnorm v hv0)
  let ev : TorusSpecIdx nx ny β → ℝ :=
    Sum.elim (fun i => torusEvenEig nx ny β i.1) (fun i => torusOddEig nx ny β i.1)
  let i₀ : TorusSpecIdx nx ny β := Sum.inl ⟨a₀, htop.ne'⟩
  have hev_pos : ∀ k, 0 < ev k := by
    rintro (i | i)
    · exact lt_of_le_of_ne (hE_psd.eigenvalues_nonneg i.1) i.2.symm
    · exact lt_of_le_of_ne (hO_psd.eigenvalues_nonneg i.1) i.2.symm
  have hev_le : ∀ k, ev k ≤ torusLamTop nx ny β := by
    rw [hlam_eq]
    rintro (i | i)
    · exact ha₀ i.1
    · exact hodd_le i.1 i.2
  have hen_eq : ∀ R_nat k, torusSpecEnergy R_nat nx ny β k =
      (R_nat : ℝ) * -Real.log (ev k / torusLamTop nx ny β) := by
    intro R_nat k; rcases k with i | i <;> simp [torusSpecEnergy, ev]
  have hlam_pos : 0 < torusLamTop nx ny β := hlam_eq ▸ htop
  refine ⟨hlam_pos, ⟨i₀, rfl, fun R_nat => ?_⟩, fun R_nat k => ?_, fun R_nat s hR hs => ?_⟩
  · simp [torusSpecEnergy, i₀, hlam_eq, div_self htop.ne']
  · rw [hen_eq]
    exact mul_nonneg (Nat.cast_nonneg R_nat) (neg_nonneg.mpr
      (Real.log_nonpos (div_pos (hev_pos k) hlam_pos).le ((div_le_one hlam_pos).mpr (hev_le k))))
  · have hRs : 1 ≤ R_nat * s := Nat.mul_pos hR hs
    have hRs_ne : R_nat * s ≠ 0 := by omega
    obtain ⟨h0, h1⟩ := sec2_torusIsingZ_original_axis_flip_trace nx ny (R_nat * s) hnx hny hRs β
    have htr1 := trace_parityBlock_pow hJJ hJT hp hRs_ne
    have htr2 := trace_parityBlock_pow hJJ hJT hn hRs_ne
    rw [← hE_eq, trace_pow_eq_sum_nonzero_eigenvalues_pow hE_herm hRs_ne] at htr1
    rw [← hO_eq, trace_pow_eq_sum_nonzero_eigenvalues_pow hO_herm hRs_ne] at htr2
    have htrZ0 : ((zTransferMatrix nx ny hnx hny β) ^ (R_nat * s)).trace = ∑ k, ev k ^ (R_nat * s) := by
      simp only [Fintype.sum_sum_type, ev, Sum.elim_inl, Sum.elim_inr]
      have h1' : (∑ i : {i // torusEvenEig nx ny β i ≠ 0}, torusEvenEig nx ny β i.1 ^ (R_nat * s)) =
          1 / 2 * ((zTransferMatrix nx ny hnx hny β ^ (R_nat * s)).trace +
            1 * (sliceFlipMatrix nx ny * zTransferMatrix nx ny hnx hny β ^ (R_nat * s)).trace) := htr1
      have h2' : (∑ i : {i // torusOddEig nx ny β i ≠ 0}, torusOddEig nx ny β i.1 ^ (R_nat * s)) =
          1 / 2 * ((zTransferMatrix nx ny hnx hny β ^ (R_nat * s)).trace +
            -1 * (sliceFlipMatrix nx ny * zTransferMatrix nx ny hnx hny β ^ (R_nat * s)).trace) := htr2
      rw [h1', h2']; ring
    have htrZ1 : (sliceFlipMatrix nx ny * (zTransferMatrix nx ny hnx hny β) ^ (R_nat * s)).trace =
        ∑ k, (if torusSpecParity k = .even then (1 : ℝ) else -1) * ev k ^ (R_nat * s) := by
      simp only [Fintype.sum_sum_type, torusSpecParity, ev, Sum.elim_inl, Sum.elim_inr,
        ↓reduceIte, reduceCtorEq, one_mul, neg_mul, Finset.sum_neg_distrib]
      have h1' : (∑ i : {i // torusEvenEig nx ny β i ≠ 0}, torusEvenEig nx ny β i.1 ^ (R_nat * s)) =
          1 / 2 * ((zTransferMatrix nx ny hnx hny β ^ (R_nat * s)).trace +
            1 * (sliceFlipMatrix nx ny * zTransferMatrix nx ny hnx hny β ^ (R_nat * s)).trace) := htr1
      have h2' : (∑ i : {i // torusOddEig nx ny β i ≠ 0}, torusOddEig nx ny β i.1 ^ (R_nat * s)) =
          1 / 2 * ((zTransferMatrix nx ny hnx hny β ^ (R_nat * s)).trace +
            -1 * (sliceFlipMatrix nx ny * zTransferMatrix nx ny hnx hny β ^ (R_nat * s)).trace) := htr2
      rw [h1', h2']; ring
    have hterm : ∀ k, (torusLamTop nx ny β ^ R_nat) ^ s * (ev k / torusLamTop nx ny β) ^ (R_nat * s) =
        ev k ^ (R_nat * s) := fun k => by
      rw [← pow_mul, ← mul_pow, mul_div_cancel₀ _ hlam_pos.ne']
    have hone : (ev i₀ / torusLamTop nx ny β) ^ (R_nat * s) = 1 := by
      simp [ev, i₀, hlam_eq, div_self htop.ne']
    have hnonneg : ∀ k, 0 ≤ (ev k / torusLamTop nx ny β) ^ (R_nat * s) := fun k =>
      pow_nonneg (div_pos (hev_pos k) hlam_pos).le _
    simp only [traceR0, traceR1, hen_eq, exp_neg_log_ratio (hev_pos _) hlam_pos]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h0, htrZ0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => (hterm k).symm
    · rw [h1, htrZ1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_left_comm, hterm]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hone, add_sub_cancel_left]
      exact Finset.sum_nonneg fun k _ => hnonneg k
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ (fun k => (ev k / torusLamTop nx ny β) ^ (R_nat * s)) (Finset.mem_univ i₀),
        hone, show torusSpecParity i₀ = .even from rfl, ite_eq_left rfl, mul_one,
        add_sub_cancel_left, add_sub_cancel_left]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, abs_of_nonneg (hnonneg k)]
      split_ifs <;> simp

end
end IsingNontrivialScattering
