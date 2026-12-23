-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec2Switching
public import IsingNontrivialScattering.Proofs.Sec2EvenGap
public import IsingNontrivialScattering.Proofs.Sec2OriginalAxisFlipTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators Matrix Classical
open Filter Topology

/-! ### Section 2.1: Finite-Volume Concrete Torus Even Spectral-Gap Doubling (`γ → 2γ`) -/

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! #### Cyclic path sums for products of matrices -/

omit [DecidableEq ι] in
private lemma sum_cons {n : ℕ} (F : (Fin (n + 1) → ι) → ℝ) :
    ∑ cfg, F cfg = ∑ i, ∑ c : Fin n → ι, F (Fin.cons i c) := by
  rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  rfl

private lemma list_prod_apply_eq_path_sum (n : ℕ) : ∀ (M : Fin (n + 1) → Matrix ι ι ℝ) (i j : ι),
    (List.ofFn M).prod i j =
      ∑ c : Fin n → ι, ∏ a : Fin (n + 1),
        M a ((Fin.cons i c : Fin (n + 1) → ι) a) ((Fin.snoc c j : Fin (n + 1) → ι) a) := by
  induction n with
  | zero => intro M i j; simp [Fin.snoc]
  | succ n ih =>
    intro M i j
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, sum_cons]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fin.prod_univ_succ (n := n + 1), ← Fin.cons_snoc_eq_snoc_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]

private lemma trace_list_prod_eq_cyclic_sum (n : ℕ) (M : Fin (n + 1) → Matrix ι ι ℝ) :
    (List.ofFn M).prod.trace =
      ∑ cfg : Fin (n + 1) → ι, ∏ a : Fin (n + 1), M a (cfg a) (cfg (a + 1)) := by
  rw [sum_cons, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, list_prod_apply_eq_path_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.prod_congr rfl fun a _ => ?_
  congr 1
  refine Fin.lastCases ?_ (fun b => ?_) a
  · simp
  · rw [Fin.snoc_castSucc, Fin.coeSucc_eq_succ, Fin.cons_succ]

/-- The trace with two diagonal insertions separated by `k + 1` steps, as a cyclic path sum. -/
private lemma trace_two_insertions (T : Matrix ι ι ℝ) (F G : ι → ℝ) (k m : ℕ) :
    (Matrix.diagonal F * T ^ (k + 1) * Matrix.diagonal G * T ^ (m + 1)).trace =
      ∑ cfg : Fin (k + 1 + m + 1) → ι, F (cfg 0) * G (cfg ⟨k + 1, by omega⟩) *
        ∏ a, T (cfg a) (cfg (a + 1)) := by
  let κ : Fin (k + 1 + m + 1) := ⟨k + 1, by omega⟩
  let M : Fin (k + 1 + m + 1) → Matrix ι ι ℝ := fun a =>
    Matrix.diagonal (fun i => (if a = 0 then F i else 1) * (if a = κ then G i else 1)) * T
  have hprod : (List.ofFn M).prod =
      Matrix.diagonal F * T ^ (k + 1) * Matrix.diagonal G * T ^ (m + 1) := by
    have h1 : (List.ofFn fun i : Fin (k + 1) => M (Fin.castAdd (m + 1) i)).prod =
        Matrix.diagonal F * T ^ (k + 1) := by
      have h0 : M (Fin.castAdd (m + 1) (0 : Fin (k + 1))) = Matrix.diagonal F * T := by
        have h00 : (Fin.castAdd (m + 1) (0 : Fin (k + 1)) : Fin (k + 1 + m + 1)) = 0 := rfl
        have h0κ : ¬ (0 : Fin (k + 1 + m + 1)) = κ := by simp [Fin.ext_iff, κ]
        simp only [M, h00, h0κ, ite_false, ite_true, mul_one]
      have hs : ∀ i : Fin k, M (Fin.castAdd (m + 1) i.succ) = T := fun i => by
        have hne0 : ¬ (Fin.castAdd (m + 1) i.succ : Fin (k + 1 + m + 1)) = 0 := by
          simp [Fin.ext_iff]
        have hneκ : ¬ (Fin.castAdd (m + 1) i.succ : Fin (k + 1 + m + 1)) = κ := by
          have hi := i.2
          rw [Fin.ext_iff]
          simp only [κ, Fin.val_castAdd, Fin.val_succ]
          omega
        simp [M, hne0, hneκ]
      rw [List.ofFn_succ, List.prod_cons, h0]
      simp only [hs, List.ofFn_const, List.prod_replicate]
      rw [mul_assoc, ← pow_succ']
    have h2 : (List.ofFn fun i : Fin (m + 1) => M (Fin.natAdd (k + 1) i)).prod =
        Matrix.diagonal G * T ^ (m + 1) := by
      have h0 : M (Fin.natAdd (k + 1) (0 : Fin (m + 1))) = Matrix.diagonal G * T := by
        have h1 : ¬ (Fin.natAdd (k + 1) (0 : Fin (m + 1)) : Fin (k + 1 + m + 1)) = 0 := by
          simp [Fin.ext_iff]
        have h2 : (Fin.natAdd (k + 1) (0 : Fin (m + 1)) : Fin (k + 1 + m + 1)) = κ := by
          simp [Fin.ext_iff, κ]
        have h3 : ¬ κ = 0 := h2 ▸ h1
        simp only [M, h2, h3, ite_false, ite_true, one_mul]
      have hs : ∀ i : Fin m, M (Fin.natAdd (k + 1) i.succ) = T := fun i => by
        have hne0 : ¬ (Fin.natAdd (k + 1) i.succ : Fin (k + 1 + m + 1)) = 0 := by
          simp [Fin.ext_iff]
        have hneκ : ¬ (Fin.natAdd (k + 1) i.succ : Fin (k + 1 + m + 1)) = κ := by
          simp [Fin.ext_iff, κ]
        simp [M, hne0, hneκ]
      rw [List.ofFn_succ, List.prod_cons, h0]
      simp only [hs, List.ofFn_const, List.prod_replicate]
      rw [mul_assoc, ← pow_succ']
    have hsplit : List.ofFn M = (List.ofFn fun i : Fin (k + 1) => M (Fin.castAdd (m + 1) i)) ++
        List.ofFn fun i : Fin (m + 1) => M (Fin.natAdd (k + 1) i) :=
      List.ofFn_add (n := k + 1) (m := m + 1)
    rw [hsplit, List.prod_append, h1, h2, mul_assoc _ (Matrix.diagonal G)]
  rw [← hprod, trace_list_prod_eq_cyclic_sum]
  refine Finset.sum_congr rfl fun cfg _ => ?_
  simp only [M, Matrix.diagonal_mul, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true]
  rfl

/-! #### Spectral formulas for real symmetric matrices -/

private lemma pow_apply_eq_sum_eigen {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (n : ℕ) (s t : ι) :
    (A ^ n) s t = ∑ i, hA.eigenvalues i ^ n *
      (hA.eigenvectorBasis i s * hA.eigenvectorBasis i t) := by
  conv_lhs => rw [hA.spectral_theorem, ← map_pow, Matrix.diagonal_pow,
    Unitary.conjStarAlgAut_apply]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial, hA.eigenvectorUnitary_apply,
    hA.eigenvectorUnitary_apply]
  simp only [Pi.pow_apply, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
  ring

private lemma eigen_orthonormal {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i j : ι) :
    ∑ s, hA.eigenvectorBasis i s * hA.eigenvectorBasis j s = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (Unitary.coe_star_mul_self hA.eigenvectorUnitary) i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa only [Matrix.star_apply, star_trivial, hA.eigenvectorUnitary_apply] using h

private lemma bilin_pow_eq_sum_eigen {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (n : ℕ)
    (v w : ι → ℝ) :
    ∑ s, ∑ t, v s * (A ^ n) s t * w t = ∑ i, hA.eigenvalues i ^ n *
      ((∑ s, hA.eigenvectorBasis i s * v s) * ∑ t, hA.eigenvectorBasis i t * w t) := by
  simp only [pow_apply_eq_sum_eigen hA, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => by ring

/-- Bessel/Parseval for the eigenbasis. -/
private lemma sum_eigen_coeff_sq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (v : ι → ℝ) :
    ∑ i, (∑ s, hA.eigenvectorBasis i s * v s) * (∑ s, hA.eigenvectorBasis i s * v s) =
      ∑ s, v s * v s := by
  have h := bilin_pow_eq_sum_eigen hA 0 v v
  simp only [pow_zero, one_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Matrix.one_apply]

/-- Contraction bound for powers of a real symmetric matrix on unit vectors. -/
private lemma abs_bilin_pow_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {lam r : ℝ}
    (hr : ∀ i, |hA.eigenvalues i / lam| ≤ r) (n : ℕ) (v w : ι → ℝ)
    (hv : ∑ s, v s * v s = 1) (hw : ∑ s, w s * w s = 1) :
    |∑ s, ∑ t, v s * ((lam⁻¹ • A) ^ n) s t * w t| ≤ r ^ n := by
  have hscale : ∑ s, ∑ t, v s * ((lam⁻¹ • A) ^ n) s t * w t =
      ∑ i, (hA.eigenvalues i / lam) ^ n *
        ((∑ s, hA.eigenvectorBasis i s * v s) * ∑ t, hA.eigenvectorBasis i t * w t) := by
    have h := congrArg (fun x => lam⁻¹ ^ n * x) (bilin_pow_eq_sum_eigen hA n v w)
    simp only [Finset.mul_sum] at h ⊢
    simp only [smul_pow, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_pow]
    refine Eq.trans (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_)
      (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    · ring
    · simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      ring
  rw [hscale]
  have hr0 : ∀ i, |(hA.eigenvalues i / lam) ^ n| ≤ r ^ n := fun i => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hr i) n
  calc |∑ i, (hA.eigenvalues i / lam) ^ n *
        ((∑ s, hA.eigenvectorBasis i s * v s) * ∑ t, hA.eigenvectorBasis i t * w t)|
      ≤ ∑ i, r ^ n * (((∑ s, hA.eigenvectorBasis i s * v s) *
          (∑ s, hA.eigenvectorBasis i s * v s) + (∑ s, hA.eigenvectorBasis i s * w s) *
          (∑ s, hA.eigenvectorBasis i s * w s)) / 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        refine mul_le_mul (hr0 i) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hr0 i))
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg ((∑ s, hA.eigenvectorBasis i s * v s) +
          ∑ s, hA.eigenvectorBasis i s * w s), sq_nonneg ((∑ s, hA.eigenvectorBasis i s * v s) -
          ∑ s, hA.eigenvectorBasis i s * w s)]
    _ = r ^ n := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, sum_eigen_coeff_sq,
          sum_eigen_coeff_sq, hv, hw]
        norm_num

end Matrices

section Limit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite-torus correlation of two slice monomials, as a transfer-matrix trace ratio. -/
private def finCorr (T : Matrix ι ι ℝ) (k m : ℕ) (F G : ι → ℝ) : ℝ :=
  (Matrix.diagonal F * T ^ (k + 1) * Matrix.diagonal G * T ^ (m + 1)).trace /
    (Matrix.diagonal 1 * T ^ (k + 1) * Matrix.diagonal 1 * T ^ (m + 1)).trace

/-! #### Infinite-cylinder correlations -/

/-- Infinite-cylinder correlation `⟨F ψ, P ^ n (G ψ)⟩` for the normalized transfer matrix `P`
and the ground state `ψ`. -/
private def cylCorr (P : Matrix ι ι ℝ) (ψ : ι → ℝ) (n : ℕ) (F G : ι → ℝ) : ℝ :=
  ∑ s, ∑ t, (F s * ψ s) * (P ^ n) s t * (G t * ψ t)

private lemma trace_diag_diag (A B : Matrix ι ι ℝ) (F G : ι → ℝ) :
    (Matrix.diagonal F * A * Matrix.diagonal G * B).trace =
      ∑ s, ∑ t, F s * A s t * G t * B t s := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun t _ => by rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The thermodynamic limit in the transfer direction at fixed separation. -/
private lemma tendsto_finCorr (T : Matrix ι ι ℝ) {lam : ℝ} (hlam : lam ≠ 0) (ψ : ι → ℝ)
    (hψ : ∑ s, ψ s * ψ s = 1) (hfix : ∀ n s, ∑ t, ((lam⁻¹ • T) ^ n) s t * ψ t = ψ s)
    (hlim : ∀ s t, Tendsto (fun n : ℕ => ((lam⁻¹ • T) ^ (n + 1)) s t) atTop (𝓝 (ψ s * ψ t)))
    (k : ℕ) (F G : ι → ℝ) :
    Tendsto (fun m => finCorr T k m F G) atTop (𝓝 (cylCorr (lam⁻¹ • T) ψ (k + 1) F G)) := by
  have hnum : ∀ F G : ι → ℝ, Tendsto (fun m : ℕ => (Matrix.diagonal F * (lam⁻¹ • T) ^ (k + 1) *
      Matrix.diagonal G * (lam⁻¹ • T) ^ (m + 1)).trace) atTop
      (𝓝 (cylCorr (lam⁻¹ • T) ψ (k + 1) F G)) := fun F G => by
    simp only [trace_diag_diag, cylCorr]
    refine tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ => ?_
    have h := (hlim t s).const_mul (F s * ((lam⁻¹ • T) ^ (k + 1)) s t * G t)
    refine h.congr' (Eventually.of_forall fun _ => rfl) |>.trans (le_of_eq ?_)
    congr 1; ring
  have hone : cylCorr (lam⁻¹ • T) ψ (k + 1) 1 1 = 1 := by
    simp only [cylCorr, Pi.one_apply, one_mul, mul_assoc, ← Finset.mul_sum, hfix, hψ]
  have hdiv := (hnum F G).div (hnum 1 1) (by rw [hone]; exact one_ne_zero)
  rw [hone, div_one] at hdiv
  refine hdiv.congr fun m => ?_
  have hscale : ∀ F G : ι → ℝ, (Matrix.diagonal F * (lam⁻¹ • T) ^ (k + 1) *
      Matrix.diagonal G * (lam⁻¹ • T) ^ (m + 1)).trace = lam⁻¹ ^ (k + 1) * lam⁻¹ ^ (m + 1) *
      (Matrix.diagonal F * T ^ (k + 1) * Matrix.diagonal G * T ^ (m + 1)).trace := fun F G => by
    simp only [trace_diag_diag, smul_pow, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [Pi.div_apply]
  rw [hscale, hscale, finCorr, mul_div_mul_left]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hlam)) (pow_ne_zero _ (inv_ne_zero hlam))

omit [DecidableEq ι] in
private lemma sum_linear_left {κ : Type*} [Fintype κ] (K : ι → ι → ℝ) (c : κ → ℝ)
    (X : κ → ι → ℝ) (ψ w : ι → ℝ) :
    ∑ s, ∑ t, ((∑ a, c a * X a s) * ψ s) * K s t * w t =
      ∑ a, c a * ∑ s, ∑ t, (X a s * ψ s) * K s t * w t := by
  symm
  simp only [Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun s _ =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun t _ => ?_))
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

private lemma cylCorr_sum_left {κ : Type*} [Fintype κ] (P : Matrix ι ι ℝ) (ψ : ι → ℝ) (n : ℕ)
    (c : κ → ℝ) (X : κ → ι → ℝ) (G : ι → ℝ) :
    cylCorr P ψ n (fun s => ∑ a, c a * X a s) G = ∑ a, c a * cylCorr P ψ n (X a) G :=
  sum_linear_left (P ^ n) c X ψ fun t => G t * ψ t

private lemma cylCorr_sum_right {κ : Type*} [Fintype κ] (P : Matrix ι ι ℝ) (ψ : ι → ℝ) (n : ℕ)
    (d : κ → ℝ) (Y : κ → ι → ℝ) (F : ι → ℝ) :
    cylCorr P ψ n F (fun t => ∑ b, d b * Y b t) = ∑ b, d b * cylCorr P ψ n F (Y b) := by
  have hswap : ∀ G : ι → ℝ, cylCorr P ψ n F G =
      ∑ t, ∑ s, (G t * ψ t) * (P ^ n) s t * (F s * ψ s) := fun G => by
    rw [cylCorr, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [hswap]
  exact sum_linear_left (fun t s => (P ^ n) s t) d Y ψ fun s => F s * ψ s

end Limit

/-! #### The periodic torus as a finite ferromagnetic graph -/

/-- Periodic successor on `Fin n`. -/
private def wrapNext {n : ℕ} (a : Fin n) : Fin n := ⟨(a.1 + 1) % n, Nat.mod_lt _ a.pos⟩

/-- The `x`-, `y`-, and `z`-bonds of the periodic torus of length `n + 1`. -/
private abbrev TorusEdge (nx ny n : ℕ) : Type :=
  (Fin (n + 1) × Fin nx × Fin ny) ⊕ (Fin (n + 1) × Fin nx × Fin ny) ⊕
    (Fin (n + 1) × Fin nx × Fin ny)

private def edgeSrc (nx ny n : ℕ) : TorusEdge nx ny n → Fin (n + 1) × Fin nx × Fin ny :=
  Sum.elim id (Sum.elim id id)

private def edgeTgt (nx ny n : ℕ) : TorusEdge nx ny n → Fin (n + 1) × Fin nx × Fin ny :=
  Sum.elim (fun q => (q.1, wrapNext q.2.1, q.2.2))
    (Sum.elim (fun q => (q.1, q.2.1, wrapNext q.2.2)) fun q => (q.1 + 1, q.2))

private lemma isingWeight_torus (nx ny n : ℕ) (β : ℝ)
    (σ : Fin (n + 1) × Fin nx × Fin ny → Bool) :
    isingWeight (edgeSrc nx ny n) (edgeTgt nx ny n) (fun _ => β) σ =
      ∏ c, torusZTransfer nx ny β (fun p => σ (c, p)) (fun p => σ (c + 1, p)) := by
  have hshift : ∏ c : Fin (n + 1), Real.exp (torusSliceIntra nx ny β (fun p => σ (c + 1, p)) / 2) =
      ∏ c : Fin (n + 1), Real.exp (torusSliceIntra nx ny β (fun p => σ (c, p)) / 2) :=
    Fintype.prod_equiv (Equiv.addRight (1 : Fin (n + 1))) _ _ fun _ => rfl
  simp only [torusZTransfer, Matrix.of_apply, Finset.prod_mul_distrib, hshift]
  rw [mul_right_comm, ← Finset.prod_mul_distrib]
  simp only [← Real.exp_add, add_halves]
  simp only [isingWeight, Fintype.prod_sum_type, edgeSrc, edgeTgt, Sum.elim_inl, Sum.elim_inr,
    id_eq, torusSliceIntra, Real.exp_add, Real.exp_sum, Finset.prod_mul_distrib,
    Fintype.prod_prod_type, wrapNext, mul_assoc]

/-- The copy of a slice subset at height `c`. -/
private def atSlice {nx ny n : ℕ} (c : Fin (n + 1)) (A : Finset (Fin nx × Fin ny)) :
    Finset (Fin (n + 1) × Fin nx × Fin ny) :=
  A.map (Function.Embedding.sectR c (Fin nx × Fin ny))

private lemma spinMonomial_atSlice {nx ny n : ℕ} (c : Fin (n + 1)) (A : Finset (Fin nx × Fin ny))
    (σ : Fin (n + 1) × Fin nx × Fin ny → Bool) :
    spinMonomial (atSlice c A) σ = spinMonomial A fun p => σ (c, p) := by
  simp only [spinMonomial, atSlice, Finset.prod_map]
  rfl

private lemma atSlice_disjoint {nx ny n : ℕ} {c d : Fin (n + 1)} (hcd : c ≠ d)
    (A B : Finset (Fin nx × Fin ny)) : Disjoint (atSlice c A) (atSlice d B) := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  simp only [atSlice, Finset.mem_map, Function.Embedding.sectR_apply] at hq hq'
  obtain ⟨p, -, rfl⟩ := hq
  obtain ⟨p', -, h⟩ := hq'
  exact hcd (congrArg Prod.fst h).symm

private lemma atSlice_erase {nx ny n : ℕ} (c : Fin (n + 1)) (A : Finset (Fin nx × Fin ny))
    (p : Fin nx × Fin ny) : (atSlice c A).erase (c, p) = atSlice c (A.erase p) := by
  simp only [atSlice, Finset.map_erase]
  rfl

private lemma isingZ_two_slices (nx ny k m : ℕ) (β : ℝ) (A B : Finset (Fin nx × Fin ny)) :
    isingZ (edgeSrc nx ny (k + 1 + m)) (edgeTgt nx ny (k + 1 + m)) (fun _ => β)
        (atSlice 0 A ∪ atSlice ⟨k + 1, by omega⟩ B) =
      (Matrix.diagonal (spinMonomial A) * torusZTransfer nx ny β ^ (k + 1) *
        Matrix.diagonal (spinMonomial B) * torusZTransfer nx ny β ^ (m + 1)).trace := by
  rw [trace_two_insertions, isingZ]
  refine Fintype.sum_equiv (Equiv.curry (Fin (k + 1 + m + 1)) (Fin nx × Fin ny) Bool) _ _
    fun σ => ?_
  have hne : (0 : Fin (k + 1 + m + 1)) ≠ ⟨k + 1, by omega⟩ := by simp [Fin.ext_iff]
  have hun : spinMonomial (atSlice 0 A ∪ atSlice ⟨k + 1, by omega⟩ B) σ =
      spinMonomial (atSlice 0 A) σ * spinMonomial (atSlice ⟨k + 1, by omega⟩ B) σ :=
    Finset.prod_union (atSlice_disjoint hne A B)
  rw [hun, spinMonomial_atSlice, spinMonomial_atSlice, isingWeight_torus]
  rfl

private lemma spinMonomial_empty {V : Type*} :
    (spinMonomial (∅ : Finset V) : (V → Bool) → ℝ) = 1 := by
  funext σ; simp [spinMonomial]

private lemma isingExpect_two_slices (nx ny k m : ℕ) (β : ℝ) (A B : Finset (Fin nx × Fin ny)) :
    isingExpect (edgeSrc nx ny (k + 1 + m)) (edgeTgt nx ny (k + 1 + m)) (fun _ => β)
        (atSlice 0 A ∪ atSlice ⟨k + 1, by omega⟩ B) =
      finCorr (torusZTransfer nx ny β) k m (spinMonomial A) (spinMonomial B) := by
  have h0 := isingZ_two_slices nx ny k m β ∅ ∅
  rw [spinMonomial_empty, show (atSlice 0 ∅ ∪ atSlice ⟨k + 1, by omega⟩ ∅ :
    Finset (Fin (k + 1 + m + 1) × Fin nx × Fin ny)) = ∅ by simp [atSlice]] at h0
  rw [isingExpect, isingZ_two_slices, h0, finCorr]

/-- Eq. (2.2) on the finite torus for two slice monomials at separation `k + 1`. -/
private lemma finCorr_switching (nx ny k m : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (A B : Finset (Fin nx × Fin ny)) :
    let C := fun A B : Finset (Fin nx × Fin ny) =>
      finCorr (torusZTransfer nx ny β) k m (spinMonomial A) (spinMonomial B)
    0 ≤ C A B - C A ∅ * C ∅ B ∧
      C A B - C A ∅ * C ∅ B ≤ ∑ i ∈ A, ∑ j ∈ B, C {i} {j} * C (A.erase i) (B.erase j) := by
  intro C
  have hne : (0 : Fin (k + 1 + m + 1)) ≠ ⟨k + 1, by omega⟩ := by simp [Fin.ext_iff]
  have h := Proofs.sec2_random_current_switching_eq22 (edgeSrc nx ny (k + 1 + m))
    (edgeTgt nx ny (k + 1 + m)) (fun _ => β) (fun _ => hβ) (atSlice 0 A)
    (atSlice ⟨k + 1, by omega⟩ B) (atSlice_disjoint hne A B)
  have hA := isingExpect_two_slices nx ny k m β A ∅
  have hB := isingExpect_two_slices nx ny k m β ∅ B
  rw [show atSlice ⟨k + 1, by omega⟩ (∅ : Finset (Fin nx × Fin ny)) = (∅ :
    Finset (Fin (k + 1 + m + 1) × Fin nx × Fin ny)) by simp [atSlice], Finset.union_empty] at hA
  rw [show atSlice 0 (∅ : Finset (Fin nx × Fin ny)) = (∅ :
    Finset (Fin (k + 1 + m + 1) × Fin nx × Fin ny)) by simp [atSlice], Finset.empty_union] at hB
  rw [isingCov, isingExpect_two_slices, hA, hB] at h
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  rw [atSlice, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [atSlice, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := isingExpect_two_slices nx ny k m β {i} {j}
  have h2 := isingExpect_two_slices nx ny k m β (A.erase i) (B.erase j)
  rw [← atSlice_erase, ← atSlice_erase] at h2
  exact congrArg₂ (· * ·) h1 h2

/-! #### Walsh expansion of functions of finitely many spins -/

private lemma walsh_kernel {V : Type*} [Fintype V] [DecidableEq V] (σ τ : V → Bool) :
    ∑ A : Finset V, spinMonomial A σ * spinMonomial A τ =
      if σ = τ then (2 : ℝ) ^ Fintype.card V else 0 := by
  have h : ∑ A : Finset V, spinMonomial A σ * spinMonomial A τ =
      ∏ x, (1 + spinVal (σ x) * spinVal (τ x)) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
    exact Finset.sum_congr rfl fun A _ => Finset.prod_mul_distrib.symm
  rw [h]
  split_ifs with hστ
  · subst hστ
    have : ∀ b, 1 + spinVal b * spinVal b = 2 := fun b => by cases b <;> norm_num [spinVal]
    simp [this]
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hστ
    refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
    cases h1 : σ x <;> cases h2 : τ x <;> simp_all [spinVal]

private lemma walsh_expansion {V : Type*} [Fintype V] [DecidableEq V] (f : (V → Bool) → ℝ) :
    f = fun σ => ∑ A : Finset V,
      (((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ τ, f τ * spinMonomial A τ) * spinMonomial A σ := by
  funext σ
  have h2 : ((2 : ℝ) ^ Fintype.card V) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h : ∑ A : Finset V, (((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ τ, f τ * spinMonomial A τ) *
      spinMonomial A σ = ((2 : ℝ) ^ Fintype.card V)⁻¹ *
        ∑ τ, f τ * ∑ A : Finset V, spinMonomial A τ * spinMonomial A σ := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  simp only [walsh_kernel, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

private lemma spinMonomial_flip {V : Type*} (A : Finset V) (σ : V → Bool) :
    spinMonomial A (fun p => !σ p) = (-1) ^ A.card * spinMonomial A σ := by
  have h : ∀ b : Bool, spinVal (!b) = -1 * spinVal b := fun b => by cases b <;> simp [spinVal]
  simp only [spinMonomial, h, Finset.prod_mul_distrib, Finset.prod_const]

private lemma spinMonomial_mul_self {V : Type*} (A : Finset V) (σ : V → Bool) :
    spinMonomial A σ * spinMonomial A σ = 1 := by
  rw [spinMonomial, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun x _ => by cases σ x <;> norm_num [spinVal]

/-- Spin-flip permutation of slice configurations. -/
private def flipEquiv (V : Type*) : (V → Bool) ≃ (V → Bool) where
  toFun σ p := !σ p
  invFun σ p := !σ p
  left_inv σ := by funext p; simp
  right_inv σ := by funext p; simp

private lemma sum_even_mul_odd {V : Type*} [Fintype V] [DecidableEq V] (f g : (V → Bool) → ℝ)
    (hf : ∀ σ, f (fun p => !σ p) = f σ) (hg : ∀ σ, g (fun p => !σ p) = -g σ) :
    ∑ σ, f σ * g σ = 0 := by
  have h : ∑ σ, f σ * g σ = ∑ σ, -(f σ * g σ) :=
    (Fintype.sum_equiv (flipEquiv V) _ _ fun σ => by
      simp only [flipEquiv, Equiv.coe_fn_mk, hf, hg]; ring)
  rw [Finset.sum_neg_distrib] at h
  linarith

/-! #### Parity blocks of the slice transfer matrix -/

private lemma spinVal_bnot (b : Bool) : spinVal (!b) = -spinVal b := by
  cases b <;> simp [spinVal]

private lemma torusZTransfer_flip (nx ny : ℕ) (β : ℝ) (σ τ : Fin nx × Fin ny → Bool) :
    torusZTransfer nx ny β (fun p => !σ p) (fun p => !τ p) = torusZTransfer nx ny β σ τ := by
  simp only [torusZTransfer, Matrix.of_apply, torusSliceIntra, spinVal_bnot, neg_mul_neg]

private lemma torusZTransfer_pos (nx ny : ℕ) (β : ℝ) (σ τ : Fin nx × Fin ny → Bool) :
    0 < torusZTransfer nx ny β σ τ :=
  mul_pos (mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ => Real.exp_pos _)) (Real.exp_pos _)

private lemma torusParityBlock_apply (nx ny : ℕ) (β ε : ℝ) (σ τ : Fin nx × Fin ny → Bool) :
    torusParityBlock nx ny β ε σ τ =
      1 / 2 * (torusZTransfer nx ny β σ τ + ε * torusZTransfer nx ny β σ fun p => !τ p) := by
  have hTJ : (torusZTransfer nx ny β * torusSliceFlip nx ny) σ τ =
      torusZTransfer nx ny β σ fun p => !τ p := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (fun p => !τ p)]
    · simp [torusSliceFlip]
    · intro ρ _ hρ
      have hne : τ ≠ fun p => !ρ p := fun h => hρ (by rw [h]; funext p; simp)
      simp [torusSliceFlip, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [torusParityBlock, mul_smul_comm, mul_add, mul_one, mul_smul_comm, Matrix.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, hTJ, smul_eq_mul, smul_eq_mul]

private lemma torusParityBlock_flip_right (nx ny : ℕ) (β : ℝ) {ε : ℝ} (hε : ε * ε = 1)
    (σ τ : Fin nx × Fin ny → Bool) :
    torusParityBlock nx ny β ε σ (fun p => !τ p) = ε * torusParityBlock nx ny β ε σ τ := by
  simp only [torusParityBlock_apply, Bool.not_not]
  linear_combination (-1 / 2 * torusZTransfer nx ny β σ fun p => !τ p) * hε

private lemma torusParityBlock_flip_left (nx ny : ℕ) (β : ℝ) {ε : ℝ} (hε : ε * ε = 1)
    (σ τ : Fin nx × Fin ny → Bool) :
    torusParityBlock nx ny β ε (fun p => !σ p) τ = ε * torusParityBlock nx ny β ε σ τ := by
  have h1 := torusZTransfer_flip nx ny β σ fun p => !τ p
  have h2 := torusZTransfer_flip nx ny β σ τ
  simp only [Bool.not_not] at h1
  rw [torusParityBlock_apply, torusParityBlock_apply, h1, h2]
  linear_combination (-1 / 2 * torusZTransfer nx ny β σ fun p => !τ p) * hε

private lemma torusParityBlock_add (nx ny : ℕ) (β : ℝ) :
    torusParityBlock nx ny β 1 + torusParityBlock nx ny β (-1) = torusZTransfer nx ny β := by
  ext σ τ
  rw [Matrix.add_apply, torusParityBlock_apply, torusParityBlock_apply]
  ring

private lemma even_mul_odd_block (nx ny : ℕ) (β : ℝ) :
    torusParityBlock nx ny β 1 * torusParityBlock nx ny β (-1) = 0 := by
  ext σ τ
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact sum_even_mul_odd _ (fun ρ => torusParityBlock nx ny β (-1) ρ τ)
    (fun ρ => by rw [torusParityBlock_flip_right nx ny β (one_mul 1), one_mul])
    fun ρ => by rw [torusParityBlock_flip_left nx ny β (by norm_num), neg_one_mul]

private lemma odd_mul_even_block (nx ny : ℕ) (β : ℝ) :
    torusParityBlock nx ny β (-1) * torusParityBlock nx ny β 1 = 0 := by
  ext σ τ
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Eq.trans (Finset.sum_congr rfl fun ρ _ => mul_comm _ _)
    (sum_even_mul_odd (fun ρ => torusParityBlock nx ny β 1 ρ τ) _ (fun ρ => ?_) fun ρ => ?_)
  · rw [torusParityBlock_flip_left nx ny β (one_mul 1), one_mul]
  · rw [torusParityBlock_flip_right nx ny β (by norm_num), neg_one_mul]

private lemma add_pow_of_mul_eq_zero {S : Type*} [Semiring S] {x y : S} (hxy : x * y = 0)
    (hyx : y * x = 0) (n : ℕ) : (x + y) ^ (n + 1) = x ^ (n + 1) + y ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, mul_add, mul_add, pow_succ x n, pow_succ y n, mul_assoc _ x y, hxy,
      mul_assoc _ y x, hyx, mul_zero, mul_zero, add_zero, zero_add, ← pow_succ, ← pow_succ,
      ← pow_succ, ← pow_succ]

private lemma transfer_pow_split (nx ny : ℕ) (β lam : ℝ) (n : ℕ)
    (σ τ : Fin nx × Fin ny → Bool) :
    ((lam⁻¹ • torusZTransfer nx ny β) ^ (n + 1)) σ τ =
      ((lam⁻¹ • torusParityBlock nx ny β 1) ^ (n + 1)) σ τ +
        ((lam⁻¹ • torusParityBlock nx ny β (-1)) ^ (n + 1)) σ τ := by
  rw [← Matrix.add_apply, ← add_pow_of_mul_eq_zero, ← smul_add, torusParityBlock_add]
  · rw [smul_mul_smul_comm, even_mul_odd_block, smul_zero]
  · rw [smul_mul_smul_comm, odd_mul_even_block, smul_zero]

/-- Between odd vectors only the odd parity block contributes. -/
private lemma bilin_transfer_pow_odd (nx ny : ℕ) (β lam : ℝ) (n : ℕ)
    (v w : (Fin nx × Fin ny → Bool) → ℝ) (hw : ∀ σ, w (fun p => !σ p) = -w σ) :
    ∑ σ, ∑ τ, v σ * ((lam⁻¹ • torusZTransfer nx ny β) ^ (n + 1)) σ τ * w τ =
      ∑ σ, ∑ τ, v σ * ((lam⁻¹ • torusParityBlock nx ny β (-1)) ^ (n + 1)) σ τ * w τ := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h0 : ∑ τ, ((lam⁻¹ • torusParityBlock nx ny β 1) ^ (n + 1)) σ τ * w τ = 0 := by
    refine sum_even_mul_odd (fun τ => ((lam⁻¹ • torusParityBlock nx ny β 1) ^ (n + 1)) σ τ) w
      (fun τ => ?_) hw
    simp only [pow_succ _ n, Matrix.mul_apply, Matrix.smul_apply,
      torusParityBlock_flip_right nx ny β (one_mul 1), one_mul]
  simp only [transfer_pow_split, mul_add, add_mul, Finset.sum_add_distrib]
  rw [add_eq_right]
  simp only [mul_assoc, ← Finset.mul_sum, h0, mul_zero]

/-! #### Eigenvectors of the even block -/

private lemma block_eigen {nx ny : ℕ} {β ε : ℝ} (i : Fin nx × Fin ny → Bool)
    (σ : Fin nx × Fin ny → Bool) :
    ∑ τ, torusParityBlock nx ny β ε σ τ *
        (torusParityBlock_isHermitian nx ny β ε).eigenvectorBasis i τ =
      (torusParityBlock_isHermitian nx ny β ε).eigenvalues i *
        (torusParityBlock_isHermitian nx ny β ε).eigenvectorBasis i σ :=
  congrFun ((torusParityBlock_isHermitian nx ny β ε).mulVec_eigenvectorBasis i) σ

private lemma even_eigenvector_flip {nx ny : ℕ} {β : ℝ} {i : Fin nx × Fin ny → Bool}
    (hi : torusEvenEig nx ny β i ≠ 0) (σ : Fin nx × Fin ny → Bool) :
    (torusParityBlock_isHermitian nx ny β 1).eigenvectorBasis i (fun p => !σ p) =
      (torusParityBlock_isHermitian nx ny β 1).eigenvectorBasis i σ := by
  refine mul_left_cancel₀ (show (torusParityBlock_isHermitian nx ny β 1).eigenvalues i ≠ 0 from hi) ?_
  rw [← block_eigen, ← block_eigen]
  simp only [torusParityBlock_flip_left nx ny β (one_mul 1), one_mul]

private lemma pow_mul_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    {v : ι → ℝ} {c : ℝ} (h : ∀ s, ∑ t, M s t * v t = c * v s) (n : ℕ) (s : ι) :
    ∑ t, (M ^ n) s t * v t = c ^ n * v s := by
  induction n generalizing s with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ' M, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, ih]
    simp only [mul_left_comm _ (c ^ n), ← Finset.mul_sum, h]
    ring

/-- Even eigenvectors are eigenvectors of every power of the normalized transfer matrix. -/
private lemma transfer_pow_even_eigen {nx ny : ℕ} {β : ℝ} {i : Fin nx × Fin ny → Bool}
    (hi : torusEvenEig nx ny β i ≠ 0) (lam : ℝ) (n : ℕ) (σ : Fin nx × Fin ny → Bool) :
    ∑ τ, ((lam⁻¹ • torusZTransfer nx ny β) ^ n) σ τ *
        (torusParityBlock_isHermitian nx ny β 1).eigenvectorBasis i τ =
      (torusEvenEig nx ny β i / lam) ^ n *
        (torusParityBlock_isHermitian nx ny β 1).eigenvectorBasis i σ := by
  refine pow_mul_eigen (fun σ => ?_) n σ
  have hO : ∑ τ, torusParityBlock nx ny β (-1) σ τ *
      (torusParityBlock_isHermitian nx ny β 1).eigenvectorBasis i τ = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun ρ _ => mul_comm _ _)
      (sum_even_mul_odd _ _ (even_eigenvector_flip hi) fun ρ => ?_)
    rw [torusParityBlock_flip_right nx ny β (by norm_num), neg_one_mul]
  simp only [← torusParityBlock_add nx ny β, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    mul_assoc, add_mul, ← Finset.mul_sum, Finset.sum_add_distrib, hO, add_zero, block_eigen]
  rw [torusEvenEig]
  ring

/-! #### Convergence to the ground-state projection -/

private lemma tendsto_smul_pow_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) {lam : ℝ} {c : ι → ℝ}
    (hc : ∀ i, Tendsto (fun n : ℕ => (hA.eigenvalues i / lam) ^ n) atTop (𝓝 (c i))) (s t : ι) :
    Tendsto (fun n : ℕ => ((lam⁻¹ • A) ^ n) s t) atTop
      (𝓝 (∑ i, c i * (hA.eigenvectorBasis i s * hA.eigenvectorBasis i t))) := by
  have h : ∀ n : ℕ, ((lam⁻¹ • A) ^ n) s t = ∑ i, (hA.eigenvalues i / lam) ^ n *
      (hA.eigenvectorBasis i s * hA.eigenvectorBasis i t) := fun n => by
    rw [smul_pow, Matrix.smul_apply, pow_apply_eq_sum_eigen hA, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv, mul_pow]
    ring
  simp only [h]
  exact tendsto_finsetSum _ fun i _ => (hc i).mul_const _

private lemma pow_apply_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : ∀ s t, 0 ≤ M s t) (n : ℕ) (s t : ι) : 0 ≤ (M ^ n) s t := by
  induction n generalizing s with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun ρ _ => mul_nonneg (hM s ρ) (ih ρ)

/-- A unit eigenvector whose rank-one projection is entrywise nonnegative has no zeros, for an
entrywise strictly positive matrix. -/
private lemma ground_state_ne_zero {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : ∀ s t, 0 < M s t) {ψ : ι → ℝ} {lam : ℝ} (hψ : ∑ s, ψ s * ψ s = 1)
    (heig : ∀ s, ∑ t, M s t * ψ t = lam * ψ s) (hnn : ∀ s t, 0 ≤ ψ s * ψ t) (s : ι) :
    ψ s ≠ 0 := by
  intro hs
  obtain ⟨t₀, ht₀⟩ : ∃ t, ψ t ≠ 0 := by
    by_contra! h
    simp [h] at hψ
  have h1 : ∑ t, M s t * (ψ t * ψ t₀) = 0 := by
    simp only [← mul_assoc, ← Finset.sum_mul, heig, hs, mul_zero, zero_mul]
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
    mul_nonneg (hM s t).le (hnn t t₀)).mp h1 t₀ (Finset.mem_univ _)
  exact mul_ne_zero (hM s t₀).ne' (mul_ne_zero ht₀ ht₀) h2

private lemma abs_ratio_eq_exp {x R : ℝ} (hx : x ≠ 0) (hR : 0 < R) :
    |x| = Real.exp (-(-R * Real.log x) / R) := by
  rw [show -(-R * Real.log x) / R = Real.log |x| by rw [Real.log_abs]; field_simp,
    Real.exp_log (abs_pos.mpr hx)]

/-! #### Covariance decay on the infinite cylinder -/

section Cylinder

variable {nx ny : ℕ} {β lam r : ℝ} {ψ : (Fin nx × Fin ny → Bool) → ℝ}

private lemma cylCorr_odd_bound (hψ : ∑ s, ψ s * ψ s = 1) (hψJ : ∀ σ, ψ (fun p => !σ p) = ψ σ)
    (hr : ∀ i, |torusOddEig nx ny β i / lam| ≤ r) (n : ℕ) {A B : Finset (Fin nx × Fin ny)}
    (hB : Odd B.card) :
    |cylCorr (lam⁻¹ • torusZTransfer nx ny β) ψ (n + 1) (spinMonomial A) (spinMonomial B)| ≤
      r ^ (n + 1) := by
  have hunit : ∀ C : Finset (Fin nx × Fin ny),
      ∑ s, (spinMonomial C s * ψ s) * (spinMonomial C s * ψ s) = 1 := fun C => by
    rw [← hψ]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_mul_mul_comm, spinMonomial_mul_self, one_mul]
  rw [cylCorr, bilin_transfer_pow_odd nx ny β lam n (fun s => spinMonomial A s * ψ s)
    (fun t => spinMonomial B t * ψ t) fun σ => by
      rw [spinMonomial_flip, hψJ, hB.neg_one_pow]; ring]
  exact abs_bilin_pow_le (torusParityBlock_isHermitian nx ny β (-1)) hr (n + 1) _ _
    (hunit A) (hunit B)

private lemma odd_card_erase {V : Type*} [DecidableEq V] {A : Finset V} (hA : Even A.card)
    {i : V} (hi : i ∈ A) : Odd (A.erase i).card := by
  have h := Finset.card_erase_add_one hi
  obtain ⟨m, hm⟩ := hA
  exact ⟨m - 1, by omega⟩

/-- Doubled decay of the infinite-cylinder covariance of two slice monomials, the second even. -/
private lemma cylCov_even_bound (hβ : 0 ≤ β) (hlam : lam ≠ 0) (hψ : ∑ s, ψ s * ψ s = 1)
    (hψJ : ∀ σ, ψ (fun p => !σ p) = ψ σ)
    (hfix : ∀ n s, ∑ t, ((lam⁻¹ • torusZTransfer nx ny β) ^ n) s t * ψ t = ψ s)
    (hlim : ∀ s t, Tendsto (fun n : ℕ => ((lam⁻¹ • torusZTransfer nx ny β) ^ (n + 1)) s t) atTop
      (𝓝 (ψ s * ψ t)))
    (hr0 : 0 ≤ r) (hr : ∀ i, |torusOddEig nx ny β i / lam| ≤ r) (k : ℕ)
    (A : Finset (Fin nx × Fin ny)) {B : Finset (Fin nx × Fin ny)} (hB : Even B.card) :
    let C := fun A B : Finset (Fin nx × Fin ny) =>
      cylCorr (lam⁻¹ • torusZTransfer nx ny β) ψ (k + 1) (spinMonomial A) (spinMonomial B)
    |C A B - C A ∅ * C ∅ B| ≤ (A.card * B.card : ℝ) * (r ^ (k + 1) * r ^ (k + 1)) := by
  intro C
  have ht : ∀ A B : Finset (Fin nx × Fin ny), Tendsto (fun m => finCorr (torusZTransfer nx ny β) k m
      (spinMonomial A) (spinMonomial B)) atTop (𝓝 (C A B)) := fun A B =>
    tendsto_finCorr (torusZTransfer nx ny β) hlam ψ hψ hfix hlim k _ _
  have hcov := (ht A B).sub ((ht A ∅).mul (ht ∅ B))
  have hsum := tendsto_finsetSum A fun i _ => tendsto_finsetSum B fun j _ =>
    (ht {i} {j}).mul (ht (A.erase i) (B.erase j))
  have h0 := ge_of_tendsto' hcov fun m => (finCorr_switching nx ny k m β hβ A B).1
  have h1 := le_of_tendsto_of_tendsto' hcov hsum fun m => (finCorr_switching nx ny k m β hβ A B).2
  rw [abs_of_nonneg h0]
  refine h1.trans ?_
  calc ∑ i ∈ A, ∑ j ∈ B, C {i} {j} * C (A.erase i) (B.erase j)
      ≤ ∑ _i ∈ A, ∑ _j ∈ B, r ^ (k + 1) * r ^ (k + 1) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (cylCorr_odd_bound hψ hψJ hr k (by simp))
          (cylCorr_odd_bound hψ hψJ hr k (odd_card_erase hB hj)) (abs_nonneg _) (pow_nonneg hr0 _)
    _ = (A.card * B.card : ℝ) * (r ^ (k + 1) * r ^ (k + 1)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- Doubled decay of the infinite-cylinder covariance of an arbitrary even slice observable. -/
private lemma cylCov_even_observable (hβ : 0 ≤ β) (hlam : lam ≠ 0) (hψ : ∑ s, ψ s * ψ s = 1)
    (hψJ : ∀ σ, ψ (fun p => !σ p) = ψ σ)
    (hfix : ∀ n s, ∑ t, ((lam⁻¹ • torusZTransfer nx ny β) ^ n) s t * ψ t = ψ s)
    (hlim : ∀ s t, Tendsto (fun n : ℕ => ((lam⁻¹ • torusZTransfer nx ny β) ^ (n + 1)) s t) atTop
      (𝓝 (ψ s * ψ t)))
    {γ R : ℝ} (hrγ : r = Real.exp (-γ / R)) (hr : ∀ i, |torusOddEig nx ny β i / lam| ≤ r)
    (f : (Fin nx × Fin ny → Bool) → ℝ) (hf : ∀ σ, f (fun p => !σ p) = f σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ,
      let C := cylCorr (lam⁻¹ • torusZTransfer nx ny β) ψ (k + 1)
      |C f f - C f 1 * C 1 f| ≤ K * Real.exp (-2 * γ * (((k + 1 : ℕ) : ℝ) / R)) := by
  let c : Finset (Fin nx × Fin ny) → ℝ := fun A =>
    ((2 : ℝ) ^ Fintype.card (Fin nx × Fin ny))⁻¹ * ∑ τ, f τ * spinMonomial A τ
  have hexp : f = fun σ => ∑ A, c A * spinMonomial A σ := walsh_expansion f
  have hc : ∀ A : Finset (Fin nx × Fin ny), ¬ Even A.card → c A = 0 := fun A hA => by
    have h := sum_even_mul_odd f (spinMonomial A) hf fun σ => by
      rw [spinMonomial_flip, (Nat.not_even_iff_odd.mp hA).neg_one_pow, neg_one_mul]
    simp only [c, h, mul_zero]
  refine ⟨∑ A, ∑ B, |c A| * |c B| * ((A.card : ℝ) * B.card),
    Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), fun k => ?_⟩
  intro C
  let cov : Finset (Fin nx × Fin ny) → Finset (Fin nx × Fin ny) → ℝ := fun A B =>
    if Even B.card then
      C (spinMonomial A) (spinMonomial B) - C (spinMonomial A) 1 * C 1 (spinMonomial B) else 0
  have hr0 : 0 ≤ r := hrγ ▸ (Real.exp_pos _).le
  have hrr : r ^ (k + 1) * r ^ (k + 1) = Real.exp (-2 * γ * (((k + 1 : ℕ) : ℝ) / R)) := by
    rw [hrγ, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hbil : C f f - C f 1 * C 1 f = ∑ A, ∑ B, c A * c B * cov A B := by
    have hff : C f f = ∑ A, ∑ B, c A * c B * C (spinMonomial A) (spinMonomial B) := by
      conv_lhs => rw [hexp]
      refine (cylCorr_sum_left _ _ _ _ _ _).trans (Finset.sum_congr rfl fun A _ => ?_)
      rw [cylCorr_sum_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun B _ => (mul_assoc _ _ _).symm
    have hf1 : C f 1 = ∑ A, c A * C (spinMonomial A) 1 := by
      conv_lhs => rw [hexp]
      exact cylCorr_sum_left _ _ _ _ _ _
    have h1f : C 1 f = ∑ B, c B * C 1 (spinMonomial B) := by
      conv_lhs => rw [hexp]
      exact cylCorr_sum_right _ _ _ _ _ _
    rw [hff, hf1, h1f, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hB : Even B.card
    · simp only [cov, ite_eq_left hB]; ring
    · rw [hc B hB]; ring
  rw [hbil]
  refine Proofs.sec2_even_lincomb_cov_doubling c c cov (fun A B => (A.card : ℝ) * B.card) γ _
    fun A B => ?_
  by_cases hB : Even B.card
  · have h := cylCov_even_bound hβ hlam hψ hψJ hfix hlim hr0 hr k A hB
    simp only [spinMonomial_empty, hrr] at h
    simpa only [cov, ite_eq_left hB] using h
  · simp only [cov, ite_eq_right hB, abs_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.exp_pos _).le

end Cylinder

/-! #### Main theorem -/

/-- Exact finite-volume even-sector spectral-gap doubling on the concrete 3D periodic torus
transfer matrix `torusZTransfer nx ny β` (Section 2.1):
for EVERY `1 ≤ nx, ny, R_nat`, EVERY `β > 0`, and EVERY `γ > 0`, if the concrete parity spectrum
`TorusSpecIdx nx ny β` of `torusZTransfer nx ny β` has an even ground state `i₀` with
`torusSpecEnergy R_nat nx ny β i₀ = 0` and ALL nonvacuum states `i ≠ i₀` have energy `≥ γ`
(Zenodo 25438636 Lemma 4.4), then EVERY nonvacuum EVEN eigenstate `i ≠ i₀` (`torusSpecParity i = .even`)
automatically has doubled energy `2 * γ ≤ torusSpecEnergy R_nat nx ny β i`!
Derived unconditionally from `Sec2Switching.sec2_random_current_switching_eq22` on finite periodic
3D tori of length `L → ∞`, the strictly positive Perron ground state of `torusZTransfer`, the
Walsh–Hadamard spin-monomial basis on `SliceSpin nx ny`, and `Sec2EvenGap`. -/
theorem sec2_torus_even_gap_doubling
    (nx ny R_nat : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (hR : 1 ≤ R_nat)
    (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ)
    (i₀ : TorusSpecIdx nx ny β)
    (hi₀_ev : torusSpecParity i₀ = .even)
    (hi₀_en : torusSpecEnergy R_nat nx ny β i₀ = 0)
    (hnonvac_gap : ∀ i, i ≠ i₀ → γ ≤ torusSpecEnergy R_nat nx ny β i) :
    ∀ i, torusSpecParity i = .even → i ≠ i₀ → 2 * γ ≤ torusSpecEnergy R_nat nx ny β i := by
  -- parity and zero energy of `i₀` already follow from `hnonvac_gap`
  have _ := hi₀_ev
  have _ := hi₀_en
  classical
  have hR' : (0 : ℝ) < R_nat := by exact_mod_cast hR
  have hlam : 0 < torusLamTop nx ny β :=
    (sec2_torusIsingZ_concrete_parity_spectrum nx ny hnx hny β hβ).1
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (torusEvenEig nx ny β)
  replace ha₀ : torusEvenEig nx ny β a₀ = torusLamTop nx ny β := ha₀.symm
  have ha₀_ne : torusEvenEig nx ny β a₀ ≠ 0 := ha₀ ▸ hlam.ne'
  -- the vacuum is the top even eigenvector
  have hi₀ : i₀ = Sum.inl ⟨a₀, ha₀_ne⟩ := by
    by_contra hne
    have h := hnonvac_gap _ (Ne.symm hne)
    simp only [torusSpecEnergy, Sum.elim_inl, ha₀, div_self hlam.ne', Real.log_one, mul_zero] at h
    exact absurd hγ (not_lt.mpr h)
  let r : ℝ := Real.exp (-γ / R_nat)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hγ) hR')
  have hratio : ∀ x : ℝ, x ≠ 0 → γ ≤ -(R_nat : ℝ) * Real.log (x / torusLamTop nx ny β) →
      |x / torusLamTop nx ny β| ≤ r := fun x hx h => by
    rw [abs_ratio_eq_exp (div_ne_zero hx hlam.ne') hR']
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) hR'.le)
  have hEr : ∀ i, i ≠ a₀ → |torusEvenEig nx ny β i / torusLamTop nx ny β| ≤ r := fun i hi => by
    by_cases h0 : torusEvenEig nx ny β i = 0
    · rw [h0, zero_div, abs_zero]; exact (Real.exp_pos _).le
    · refine hratio _ h0 (hnonvac_gap (Sum.inl ⟨i, h0⟩) fun h => hi ?_)
      rw [hi₀] at h
      exact congrArg Subtype.val (Sum.inl_injective h)
  have hOr : ∀ i, |torusOddEig nx ny β i / torusLamTop nx ny β| ≤ r := fun i => by
    by_cases h0 : torusOddEig nx ny β i = 0
    · rw [h0, zero_div, abs_zero]; exact (Real.exp_pos _).le
    · exact hratio _ h0 (hnonvac_gap (Sum.inr ⟨i, h0⟩) (by rw [hi₀]; exact Sum.inr_ne_inl))
  let hE := torusParityBlock_isHermitian nx ny β 1
  let ψ : (Fin nx × Fin ny → Bool) → ℝ := hE.eigenvectorBasis a₀
  have hψ : ∑ s, ψ s * ψ s = 1 := by rw [eigen_orthonormal hE a₀ a₀, ite_eq_left rfl]
  have hψJ : ∀ σ, ψ (fun p => !σ p) = ψ σ := even_eigenvector_flip ha₀_ne
  have hfix : ∀ n s, ∑ t, (((torusLamTop nx ny β)⁻¹ • torusZTransfer nx ny β) ^ n) s t * ψ t =
      ψ s := fun n s => by
    rw [transfer_pow_even_eigen ha₀_ne, ha₀, div_self hlam.ne', one_pow, one_mul]
  have hlim : ∀ s t, Tendsto (fun n : ℕ =>
      (((torusLamTop nx ny β)⁻¹ • torusZTransfer nx ny β) ^ (n + 1)) s t) atTop
      (𝓝 (ψ s * ψ t)) := fun s t => by
    have h1 := tendsto_smul_pow_apply hE (lam := torusLamTop nx ny β)
      (c := fun i => if i = a₀ then 1 else 0) (fun i => by
        by_cases hi : i = a₀
        · have : hE.eigenvalues i / torusLamTop nx ny β = 1 := by
            rw [hi]; exact (congrArg (· / _) ha₀).trans (div_self hlam.ne')
          simp only [this, one_pow, ite_eq_left hi]
          exact tendsto_const_nhds
        · simp only [ite_eq_right hi]
          exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one ((hEr i hi).trans_lt hr1)) s t
    have h2 := tendsto_smul_pow_apply (torusParityBlock_isHermitian nx ny β (-1))
      (lam := torusLamTop nx ny β) (c := fun _ => 0) (fun i =>
        tendsto_pow_atTop_nhds_zero_of_abs_lt_one ((hOr i).trans_lt hr1)) s t
    have h := (h1.add h2).comp (tendsto_add_atTop_nat 1)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const_zero, add_zero] at h
    exact h.congr fun n => (transfer_pow_split nx ny β _ n s t).symm
  have hψ0 : ∀ s, ψ s ≠ 0 := by
    refine ground_state_ne_zero (torusZTransfer_pos nx ny β) (lam := torusLamTop nx ny β) hψ
      (fun s => ?_) fun s t => ge_of_tendsto' (hlim s t) fun n => pow_apply_nonneg
        (fun s t => mul_nonneg (inv_pos.mpr hlam).le (torusZTransfer_pos nx ny β s t).le) _ s t
    have h := transfer_pow_even_eigen ha₀_ne 1 1 s
    simpa only [inv_one, one_smul, pow_one, div_one, ha₀] using h
  rintro (i | i) hi_ev hi
  swap
  · exact absurd hi_ev (by simp [torusSpecParity])
  have hia : i.1 ≠ a₀ := fun h => hi (by rw [hi₀]; exact congrArg Sum.inl (Subtype.ext h))
  let φ : (Fin nx × Fin ny → Bool) → ℝ := hE.eigenvectorBasis i.1
  let f : (Fin nx × Fin ny → Bool) → ℝ := fun s => φ s / ψ s
  have hfψ : ∀ s, f s * ψ s = φ s := fun s => div_mul_cancel₀ _ (hψ0 s)
  have hφ : ∑ s, φ s * φ s = 1 := by rw [eigen_orthonormal hE i.1 i.1, ite_eq_left rfl]
  have hφψ : ∑ s, φ s * ψ s = 0 := by rw [eigen_orthonormal hE i.1 a₀, ite_eq_right hia]
  have hff : ∀ n, cylCorr ((torusLamTop nx ny β)⁻¹ • torusZTransfer nx ny β) ψ n f f =
      (torusEvenEig nx ny β i.1 / torusLamTop nx ny β) ^ n := fun n => by
    simp only [cylCorr, hfψ, mul_assoc, ← Finset.mul_sum]
    simp only [φ, transfer_pow_even_eigen i.2]
    simp only [mul_left_comm _ (_ ^ n), ← Finset.mul_sum]
    exact (congrArg _ hφ).trans (mul_one _)
  have hf1 : ∀ n, cylCorr ((torusLamTop nx ny β)⁻¹ • torusZTransfer nx ny β) ψ n f 1 = 0 :=
    fun n => by
      simp only [cylCorr, hfψ, Pi.one_apply, one_mul, mul_assoc, ← Finset.mul_sum, hfix, hφψ]
  obtain ⟨K, hK0, hK⟩ := cylCov_even_observable hβ.le hlam.ne' hψ hψJ hfix hlim
    (r := r) (γ := γ) (R := R_nat) rfl hOr f fun σ => by
      simp only [f, φ, hψJ, even_eigenvector_flip i.2]
  refine Proofs.sec2_stationary_eigenfunction_gap_lattice _ γ R_nat 1 (K + 1) hR' one_pos
    fun k => ?_
  rcases k with _ | k
  · simp [hK0]
  · have h := hK k
    simp only [hff, hf1, zero_mul, sub_zero, abs_pow] at h
    rw [abs_ratio_eq_exp (div_ne_zero i.2 hlam.ne') hR', ← Real.exp_nat_mul] at h
    calc _ = Real.exp (((k + 1 : ℕ) : ℝ) * (-(-(R_nat : ℝ) *
          Real.log (torusEvenEig nx ny β i.1 / torusLamTop nx ny β)) / R_nat)) := by
          rw [mul_one]; congr 1; simp only [torusSpecEnergy, Sum.elim_inl]; ring
      _ ≤ K * Real.exp (-2 * γ * (((k + 1 : ℕ) : ℝ) / R_nat)) := h
      _ ≤ (K + 1) * Real.exp (-2 * γ * ((k + 1 : ℕ) : ℝ) / R_nat) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end
end IsingNontrivialScattering
