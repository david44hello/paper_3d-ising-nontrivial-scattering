-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.Order.Star.Real

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators
open Matrix

/-! ### Section 2.2: Exact 3D Periodic Torus Rotated-Seam Transfer Matrix & Partition Function -/

/-- A 2D spin slice on `Fin v × Fin t` (for rotated time along the first axis of length `s`). -/
abbrev SliceSpin (v t : ℕ) := (Fin v × Fin t) → Bool

/-- Inter-row Ising coupling matrix `K_inter v t β` between two adjacent slices along the
un-twisted first direction: every bond `(b, c)` between adjacent slices has positive coupling `+β`,
so `K_inter v t β σ τ = ∏ p : Fin v × Fin t, exp (β * spinVal (σ p) * spinVal (τ p))`. -/
def interRowMatrix (v t : ℕ) (β : ℝ) : Matrix (SliceSpin v t) (SliceSpin v t) ℝ :=
  Matrix.of fun σ τ => ∏ p : Fin v × Fin t, Real.exp (β * (spinVal (σ p) * spinVal (τ p)))

/-- Intra-row diagonal weight `d_row v t β seam σ > 0` for a single 2D slice `σ : SliceSpin v t`,
containing all intra-slice bonds (along `Fin v` and `Fin t`) with arbitrary bond signs `seam`
(including reversed-sign bonds along the `t`-seam). -/
def intraRowHalfWeight (v t : ℕ) (intraEnergy : SliceSpin v t → ℝ) (σ : SliceSpin v t) : ℝ :=
  Real.exp (intraEnergy σ / 2)

/-- 3D periodic torus partition function with `s ≥ 1` slices along the rotated direction,
inter-row positive coupling `β > 0`, and arbitrary intra-row energy `intraEnergy : SliceSpin v t → ℝ`
(covering BOTH untwisted `Z^0` and reversed-seam `Z^1` in Section 2.2!). -/
def torusSliceZ (s v t : ℕ) (hs : 1 ≤ s) (β : ℝ) (intraEnergy : SliceSpin v t → ℝ) : ℝ :=
  ∑ cfg : Fin s → SliceSpin v t,
    ∏ a : Fin s,
      Real.exp (intraEnergy (cfg a)) *
      (∏ p : Fin v × Fin t,
        Real.exp (β * (spinVal (cfg a p) * spinVal (cfg ⟨(a.1 + 1) % s, Nat.mod_lt _ (by omega)⟩ p))))

/-! #### Walsh diagonalization of the inter-row matrix -/

private lemma spinVal_mul_self (b : Bool) : spinVal b * spinVal b = 1 := by
  cases b <;> norm_num [spinVal]

private lemma spinVal_mul_of_ne {b c : Bool} (h : b ≠ c) : spinVal b * spinVal c = -1 := by
  cases b <;> cases c <;> simp_all [spinVal]

private lemma exp_bond_eq (β : ℝ) (b c : Bool) :
    Real.exp (β * (spinVal b * spinVal c)) =
      Real.sinh β * (spinVal b * spinVal c) + Real.cosh β := by
  by_cases h : b = c
  · subst h
    rw [spinVal_mul_self, mul_one, mul_one, Real.sinh_add_cosh]
  · rw [spinVal_mul_of_ne h, mul_neg_one, mul_neg_one, ← Real.cosh_sub_sinh]
    ring

/-- The matrix of Walsh characters `(S, σ) ↦ ∏ p ∈ S, σ p`. -/
private def walshMatrix (v t : ℕ) : Matrix (Finset (Fin v × Fin t)) (SliceSpin v t) ℝ :=
  Matrix.of fun S σ => spinMonomial S σ

private def walshWeight (v t : ℕ) (β : ℝ) (S : Finset (Fin v × Fin t)) : ℝ :=
  Real.sinh β ^ S.card * Real.cosh β ^ Sᶜ.card

private lemma walshWeight_pos (v t : ℕ) {β : ℝ} (hβ : 0 < β) (S : Finset (Fin v × Fin t)) :
    0 < walshWeight v t β S :=
  mul_pos (pow_pos (Real.sinh_pos_iff.mpr hβ) _) (pow_pos (Real.cosh_pos β) _)

private lemma interRowMatrix_eq_walsh (v t : ℕ) (β : ℝ) :
    interRowMatrix v t β =
      (walshMatrix v t)ᴴ * Matrix.diagonal (walshWeight v t β) * walshMatrix v t := by
  ext σ τ
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial, interRowMatrix,
    walshMatrix, Matrix.of_apply, exp_bond_eq]
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [walshWeight, spinMonomial, Finset.prod_mul_distrib, Finset.prod_const]
  ring

private lemma walshMatrix_orthogonal (v t : ℕ) :
    (walshMatrix v t)ᴴ * walshMatrix v t =
      (2 ^ Fintype.card (Fin v × Fin t) : ℝ) • (1 : Matrix (SliceSpin v t) (SliceSpin v t) ℝ) := by
  ext σ τ
  have hsum : ((walshMatrix v t)ᴴ * walshMatrix v t) σ τ =
      ∏ p : Fin v × Fin t, (spinVal (σ p) * spinVal (τ p) + 1) := by
    rw [Matrix.mul_apply, Fintype.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [walshMatrix, spinMonomial, Finset.prod_mul_distrib]
  rw [hsum, Matrix.smul_apply]
  by_cases h : σ = τ
  · subst h
    simp only [spinVal_mul_self, Matrix.one_apply_eq, Finset.prod_const, Finset.card_univ]
    norm_num
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h, smul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [spinVal_mul_of_ne hp]; norm_num)

private lemma walshMatrix_mulVec_injective (v t : ℕ) :
    Function.Injective (walshMatrix v t).mulVec := by
  intro x y hxy
  have h := congrArg (walshMatrix v t)ᴴ.mulVec hxy
  simp only [Matrix.mulVec_mulVec, walshMatrix_orthogonal, Matrix.smul_mulVec,
    Matrix.one_mulVec] at h
  exact smul_right_injective _ (by positivity) h

/-- For `β > 0`, the 2×2 single-bond matrix `[[e^β, e^{-β}], [e^{-β}, e^β]]` is strictly positive
definite, and hence its `(v * t)`-fold Kronecker product `interRowMatrix v t β` is strictly
positive definite (`PosDef`)! -/
theorem sec2_interRowMatrix_posDef (v t : ℕ) (β : ℝ) (hβ : 0 < β) :
    (interRowMatrix v t β).PosDef := by
  rw [interRowMatrix_eq_walsh]
  exact (Matrix.PosDef.diagonal (walshWeight_pos v t hβ)).conjTranspose_mul_mul_same
    (walshMatrix_mulVec_injective v t)

/-! #### Traces of powers as cyclic path sums -/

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

private lemma trace_pow_succ_eq_cyclic_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (n : ℕ) :
    (T ^ (n + 1)).trace = ∑ cfg : Fin (n + 1) → ι, ∏ a, T (cfg a) (cfg (a + 1)) := by
  rw [sum_fin_cons, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, pow_succ_apply_eq_path_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.prod_congr rfl fun a _ => ?_
  congr 1
  refine Fin.lastCases ?_ (fun b => ?_) a
  · simp
  · rw [Fin.snoc_castSucc, Fin.coeSucc_eq_succ, Fin.cons_succ]

private lemma prod_succ_shift {n : ℕ} (f : Fin (n + 1) → ℝ) : ∏ a, f (a + 1) = ∏ a, f a :=
  Fintype.prod_equiv (Equiv.addRight (1 : Fin (n + 1))) _ _ fun _ => rfl

private lemma torusSliceZ_eq_trace (s v t : ℕ) (hs : 1 ≤ s) (β : ℝ)
    (intraEnergy : SliceSpin v t → ℝ) :
    torusSliceZ s v t hs β intraEnergy =
      ((Matrix.diagonal (intraRowHalfWeight v t intraEnergy) * interRowMatrix v t β *
        Matrix.diagonal (intraRowHalfWeight v t intraEnergy)) ^ s).trace := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  rw [trace_pow_succ_eq_cyclic_sum, torusSliceZ]
  refine Finset.sum_congr rfl fun cfg _ => ?_
  have hnext : ∀ a : Fin (n + 1),
      (⟨(a.1 + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ : Fin (n + 1)) = a + 1 := fun a =>
    Fin.ext (by simp [Fin.val_add])
  simp only [hnext, Matrix.mul_diagonal, Matrix.diagonal_mul, Finset.prod_mul_distrib]
  rw [prod_succ_shift fun a => intraRowHalfWeight v t intraEnergy (cfg a), mul_right_comm,
    ← Finset.prod_mul_distrib (f := fun a => intraRowHalfWeight v t intraEnergy (cfg a))]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [intraRowHalfWeight, ← Real.exp_add, add_halves]

/-! #### Spectral form of the trace -/

private lemma trace_pow_eq_sum_eigenvalues_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T.IsHermitian) (s : ℕ) :
    (T ^ s).trace = ∑ i, hT.eigenvalues i ^ s := by
  conv_lhs => rw [hT.spectral_theorem, ← map_pow, Matrix.diagonal_pow,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    Matrix.trace_diagonal]
  simp

private lemma exists_normalized_spectral_sum {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ev : ι → ℝ) (hev : ∀ i, 0 < ev i) :
    ∃ (Λ₁ : ℝ) (κ : Type) (_ : Fintype κ) (μ : κ → ℝ),
      0 < Λ₁ ∧ (∀ k, 0 ≤ μ k ∧ μ k ≤ 1) ∧
      ∀ s : ℕ, ∑ i, ev i ^ s = Λ₁ ^ s * (1 + ∑ k : κ, μ k ^ s) := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max ev
  refine ⟨ev i₀, {i : ι // i ≠ i₀}, inferInstance, fun k => ev k.1 / ev i₀, hev i₀,
    fun k => ⟨(div_pos (hev _) (hev _)).le, (div_le_one (hev _)).mpr (hi₀ _)⟩, fun s => ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), mul_add, mul_one, Finset.mul_sum,
    Finset.sum_subtype (Finset.univ.erase i₀) (p := fun i => i ≠ i₀) (by simp)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_pow, mul_div_cancel₀ _ (pow_pos (hev i₀) s).ne']

/-- Exact rotated-torus transfer-matrix identity and spectral representation (`Section 2.2`,
closing Section 2.2's rotated-seam hypothesis unconditionally on finite periodic 3D Ising tori):
for EVERY `v, t : ℕ`, EVERY coupling `β > 0`, and EVERY intra-row energy function
`intraEnergy : SliceSpin v t → ℝ` (including reversed-sign bonds along any seam!),
setting `T := Matrix.diagonal (intraRowHalfWeight v t intraEnergy) * interRowMatrix v t β * Matrix.diagonal (intraRowHalfWeight v t intraEnergy)`:
1. `T.PosDef`;
2. For every `s ≥ 1`, `torusSliceZ s v t hs β intraEnergy = (T ^ s).trace`;
3. There exist `Λ₁ > 0`, a finite index type `κ`, and `μ : κ → ℝ` with `∀ k, 0 ≤ μ k ∧ μ k ≤ 1`
   such that for EVERY `s ≥ 1`,
     `torusSliceZ s v t hs β intraEnergy = Λ₁ ^ s * (1 + ∑ k : κ, (μ k) ^ s)`! -/
theorem sec2_rotated_torus_partition_spectral
    (v t : ℕ) (β : ℝ) (hβ : 0 < β) (intraEnergy : SliceSpin v t → ℝ) :
    let d := intraRowHalfWeight v t intraEnergy
    let T := Matrix.diagonal d * interRowMatrix v t β * Matrix.diagonal d
    T.PosDef ∧
    (∀ (s : ℕ) (hs : 1 ≤ s), torusSliceZ s v t hs β intraEnergy = (T ^ s).trace) ∧
    (∃ (Λ₁ : ℝ) (κ : Type) (_ : Fintype κ) (μ : κ → ℝ),
      0 < Λ₁ ∧ (∀ k, 0 ≤ μ k ∧ μ k ≤ 1) ∧
      ∀ (s : ℕ) (hs : 1 ≤ s), torusSliceZ s v t hs β intraEnergy = Λ₁ ^ s * (1 + ∑ k : κ, (μ k) ^ s)) := by
  intro d T
  have hd : ∀ σ, d σ ≠ 0 := fun σ => (Real.exp_pos _).ne'
  have hinj : Function.Injective (Matrix.diagonal d).mulVec := by
    intro x y hxy
    funext σ
    have h := congrFun hxy σ
    simp only [Matrix.mulVec_diagonal] at h
    exact mul_left_cancel₀ (hd σ) h
  have hT : T.PosDef := by
    have h := (sec2_interRowMatrix_posDef v t β hβ).conjTranspose_mul_mul_same hinj
    rwa [Matrix.diagonal_conjTranspose, star_trivial] at h
  have htrace : ∀ (s : ℕ) (hs : 1 ≤ s), torusSliceZ s v t hs β intraEnergy = (T ^ s).trace :=
    fun s hs => torusSliceZ_eq_trace s v t hs β intraEnergy
  refine ⟨hT, htrace, ?_⟩
  obtain ⟨Λ₁, κ, hκ, μ, hΛ, hμ, hsum⟩ :=
    exists_normalized_spectral_sum hT.isHermitian.eigenvalues hT.eigenvalues_pos
  exact ⟨Λ₁, κ, hκ, μ, hΛ, hμ, fun s hs => by
    rw [htrace s hs, trace_pow_eq_sum_eigenvalues_pow hT.isHermitian, hsum]⟩

end
end IsingNontrivialScattering
