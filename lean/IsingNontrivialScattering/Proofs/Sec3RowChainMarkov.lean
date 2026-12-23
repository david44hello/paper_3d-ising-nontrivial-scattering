-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec2TorusEvenGapDoubling
public import IsingNontrivialScattering.Proofs.Sec2TorusRowExpansion
public import IsingNontrivialScattering.Proofs.Sec3EndpointClipAndSlabClosure
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators Matrix Classical
open Filter Topology MeasureTheory

/-! ### Section 3: All-Four Clip Removal and Concrete Stationary Row-Chain Markov Factorization -/

/-- Clipping at a nonnegative height does not increase the absolute value. -/
private lemma abs_clipVal_le_abs {H : ℝ} (hH : 0 ≤ H) (t : ℝ) : |clipVal H t| ≤ |t| := by
  unfold clipVal
  rcases abs_cases t with ⟨ht, _⟩ | ⟨ht, _⟩ <;> rw [ht, abs_le] <;> constructor <;>
    rcases max_cases (-H) (min H t) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases min_cases H t with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith

/-- Clipping at height `H ≥ |t|` leaves `t` unchanged. -/
private lemma clipVal_of_abs_le {H t : ℝ} (hH : |t| ≤ H) : clipVal H t = t := by
  rw [clipVal, min_eq_right (abs_le.mp hH).2, max_eq_right (abs_le.mp hH).1]

/-- Dominated convergence for a finite product of clipped functions: an integrable bound on the
unclipped product also bounds every clipped product. -/
private lemma tendsto_integral_prod_clipVal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (u : Fin n → Ω → ℝ) (hu : ∀ i, AEStronglyMeasurable (u i) P)
    (g : Ω → ℝ) (hg : Integrable g P) (hug : ∀ w, ∏ i, |u i w| ≤ g w) :
    Tendsto (fun H : ℝ => ∫ w, ∏ i, clipVal H (u i w) ∂P) atTop (nhds (∫ w, ∏ i, u i w ∂P)) := by
  have hcont : ∀ H, Continuous (clipVal H) := fun H => by unfold clipVal; fun_prop
  refine tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall fun H => Finset.aestronglyMeasurable_fun_prod _ fun i _ =>
      (hcont H).comp_aestronglyMeasurable (hu i))
    ((eventually_ge_atTop 0).mono fun H hH => Eventually.of_forall fun w => ?_) hg
    (Eventually.of_forall fun w => tendsto_finsetProd _ fun i _ => ?_)
  · rw [Real.norm_eq_abs, Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
      fun i _ => abs_clipVal_le_abs hH (u i w)).trans (hug w)
  · exact tendsto_const_nhds.congr' <|
      (eventually_ge_atTop |u i w|).mono fun _ hH => (clipVal_of_abs_le hH).symm

/-- A product of `n + 1` nonnegative numbers is at most the sum of their `(n + 1)`-st powers. -/
private lemma prod_le_sum_pow {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∏ i, x i ≤ ∑ i, x i ^ (n + 1) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  calc ∏ i, x i ≤ ∏ _i : Fin (n + 1), x j :=
        Finset.prod_le_prod₀ (fun i _ => hx i) fun i hi => hj i hi
    _ = x j ^ (n + 1) := by simp
    _ ≤ ∑ i, x i ^ (n + 1) :=
        Finset.single_le_sum (f := fun i => x i ^ (n + 1)) (fun i _ => pow_nonneg (hx i) _)
          (Finset.mem_univ j)

/-- A product of two numbers is bounded by their fourth powers. -/
private lemma mul_le_fourth_powers_add_one (x y : ℝ) : x * y ≤ x ^ 4 + y ^ 4 + 1 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1), sq_nonneg (x ^ 2),
    sq_nonneg (y ^ 2)]

/-- Clip removal for a two-factor product with fourth-moment control. -/
private lemma tendsto_integral_mul_clipVal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {a a' b b' : Ω → ℝ}
    (hb : AEStronglyMeasurable b P) (hb' : AEStronglyMeasurable b' P)
    (ha : Integrable (fun w => |a w| ^ 4) P) (ha' : Integrable (fun w => |a' w| ^ 4) P)
    (hba : ∀ w, |b w| ≤ |a w|) (hba' : ∀ w, |b' w| ≤ |a' w|) :
    Tendsto (fun H : ℝ => ∫ w, clipVal H (b w) * clipVal H (b' w) ∂P)
      atTop (nhds (∫ w, b w * b' w ∂P)) := by
  have h := tendsto_integral_prod_clipVal (P := P) ![b, b'] (by simp [Fin.forall_fin_two, hb, hb'])
    (fun w => |a w| ^ 4 + |a' w| ^ 4 + 1) ((ha.add ha').add (integrable_const 1)) fun w => by
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (mul_le_mul (hba w) (hba' w) (abs_nonneg _) (abs_nonneg _)).trans
        (mul_le_fourth_powers_add_one _ _)
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- Clipping an already-clipped value at a larger height is a no-op, and clipping bounds the magnitude. -/
theorem sec3_clipVal_basic (D H t : ℝ) :
    (0 ≤ H → |clipVal H t| ≤ H) ∧
    (0 ≤ D → D ≤ H → clipVal H (clipVal D t) = clipVal D t) ∧
    clipVal H t = oddClip H t := by
  refine ⟨fun hH => ?_, fun hD hDH => ?_, rfl⟩
  · exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · refine clipVal_of_abs_le (le_trans ?_ hDH)
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- All-four `clipVal H` convergence in `L⁴(P)` and reflected `L⁶(P)` convergence for 2- and 3-factor
endpoint blocks: covers every `interiorClip` cut pattern (`0`, `1`, or `2` clipped interior insertions)
so that every continuum 4-point, 2-point, and reflected endpoint expectation is the `H → ∞` limit of
fixed bounded continuous functions of finitely many smears. -/
theorem sec3_all_four_clip_removal_L4
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Ω → ℝ)
    (hb₀ : AEStronglyMeasurable b₀ P) (hb₁ : AEStronglyMeasurable b₁ P)
    (hb₂ : AEStronglyMeasurable b₂ P) (hb₃ : AEStronglyMeasurable b₃ P)
    (hint₀ : Integrable (fun w => |a₀ w| ^ 4) P)
    (hint₁ : Integrable (fun w => |a₁ w| ^ 4) P)
    (hint₂ : Integrable (fun w => |a₂ w| ^ 4) P)
    (hint₃ : Integrable (fun w => |a₃ w| ^ 4) P)
    (hb₀_le : ∀ w, |b₀ w| ≤ |a₀ w|) (hb₁_le : ∀ w, |b₁ w| ≤ |a₁ w|)
    (hb₂_le : ∀ w, |b₂ w| ≤ |a₂ w|) (hb₃_le : ∀ w, |b₃ w| ≤ |a₃ w|) :
    Tendsto (fun H : ℝ => ∫ w : Ω,
        clipVal H (b₀ w) * clipVal H (b₁ w) * clipVal H (b₂ w) * clipVal H (b₃ w) ∂P)
      atTop (nhds (∫ w : Ω, b₀ w * b₁ w * b₂ w * b₃ w ∂P)) ∧
    Tendsto (fun H : ℝ => ∫ w : Ω, clipVal H (b₀ w) * clipVal H (b₁ w) ∂P)
      atTop (nhds (∫ w : Ω, b₀ w * b₁ w ∂P)) ∧
    Tendsto (fun H : ℝ => ∫ w : Ω, clipVal H (b₂ w) * clipVal H (b₃ w) ∂P)
      atTop (nhds (∫ w : Ω, b₂ w * b₃ w ∂P)) := by
  refine ⟨?_, tendsto_integral_mul_clipVal hb₀ hb₁ hint₀ hint₁ hb₀_le hb₁_le,
    tendsto_integral_mul_clipVal hb₂ hb₃ hint₂ hint₃ hb₂_le hb₃_le⟩
  have h := tendsto_integral_prod_clipVal (P := P) ![b₀, b₁, b₂, b₃]
    (by simp [Fin.forall_fin_succ, hb₀, hb₁, hb₂, hb₃])
    (fun w => |a₀ w| ^ 4 + |a₁ w| ^ 4 + |a₂ w| ^ 4 + |a₃ w| ^ 4)
    (((hint₀.add hint₁).add hint₂).add hint₃) fun w => by
      have hle : |a₀ w| * |a₁ w| * |a₂ w| * |a₃ w| ≤
          |a₀ w| ^ 4 + |a₁ w| ^ 4 + |a₂ w| ^ 4 + |a₃ w| ^ 4 := by
        simpa [Fin.prod_univ_four, Fin.sum_univ_four] using
          prod_le_sum_pow (n := 3) ![|a₀ w|, |a₁ w|, |a₂ w|, |a₃ w|] (by simp [Fin.forall_fin_succ])
      simp only [Fin.prod_univ_four, Matrix.cons_val]
      refine le_trans ?_ hle
      have h0 := hb₀_le w
      have h1 := hb₁_le w
      have h2 := hb₂_le w
      have h3 := hb₃_le w
      gcongr
  simpa only [Fin.prod_univ_four, Matrix.cons_val] using h

/-- Six-factor `clipVal H` convergence in `L⁶(P)` (covering reflected endpoint correlations of
singleton, pair, and triple unclipped endpoint slabs). -/
theorem sec3_six_factor_clip_removal_L6
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (u : Fin 6 → Ω → ℝ)
    (hu_meas : ∀ i, AEStronglyMeasurable (u i) P)
    (hu_int : ∀ i, Integrable (fun w => |u i w| ^ 6) P) :
    Tendsto (fun H : ℝ => ∫ w : Ω, (∏ i : Fin 6, clipVal H (u i w)) ∂P)
      atTop (nhds (∫ w : Ω, (∏ i : Fin 6, u i w) ∂P)) := by
  exact tendsto_integral_prod_clipVal u hu_meas (fun w => ∑ i, |u i w| ^ 6)
    (integrable_finsetSum _ fun i _ => hu_int i)
    fun w => prod_le_sum_pow (fun i => |u i w|) fun _ => abs_nonneg _

/-! ### Concrete Stationary Row Chain on `torusZTransfer` (definitions live in `Defs/PaperInterfaces.lean`) -/

/-! #### Path sums with prescribed end slices -/

section Slab

variable {nx ny : ℕ}

private lemma torusFlipSlice_flip (σ : TorusSlice nx ny) :
    torusFlipSlice (torusFlipSlice σ) = σ := by
  funext p; simp [torusFlipSlice]

private lemma torusFlipSlice_eq_iff (σ τ : TorusSlice nx ny) :
    torusFlipSlice σ = τ ↔ σ = torusFlipSlice τ :=
  ⟨fun h => by rw [← h, torusFlipSlice_flip], fun h => by rw [h, torusFlipSlice_flip]⟩

/-- Sum over all paths of `m + 1` slices from `a` to `b`, weighted by the transfer entries of `T`
and by the slab observable `f`. -/
private def slabMat (T : Matrix (TorusSlice nx ny) (TorusSlice nx ny) ℝ) (m : ℕ)
    (f : (Fin (m + 1) → TorusSlice nx ny) → ℝ) :
    Matrix (TorusSlice nx ny) (TorusSlice nx ny) ℝ :=
  Matrix.of fun a b => ∑ σ : Fin (m + 1) → TorusSlice nx ny,
    if σ 0 = a ∧ σ (Fin.last m) = b then
      (∏ k : Fin m, T (σ k.castSucc) (σ k.succ)) * f σ else 0

variable (T : Matrix (TorusSlice nx ny) (TorusSlice nx ny) ℝ)

/-- The path weight splits at an intermediate slice. -/
private lemma prod_transfer_split (a b : ℕ) (σ : Fin (a + b + 1) → TorusSlice nx ny) :
    ∏ k : Fin (a + b), T (σ k.castSucc) (σ k.succ) =
      (∏ k : Fin a, T (rowChainSub 0 a (by omega) σ k.castSucc)
        (rowChainSub 0 a (by omega) σ k.succ)) *
      ∏ k : Fin b, T (rowChainSub a b le_rfl σ k.castSucc) (rowChainSub a b le_rfl σ k.succ) := by
  rw [Fin.prod_univ_add]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ => ?_)
    (Finset.prod_congr rfl fun k _ => ?_) <;>
  · simp only [rowChainSub]
    congr 2 <;> ext <;> simp

/-- Markov gluing: a path sum whose observable factors across an intermediate slice is the product
of the two shorter path sums. -/
private lemma slabMat_glue {a b : ℕ} (f : (Fin (a + 1) → TorusSlice nx ny) → ℝ)
    (g : (Fin (b + 1) → TorusSlice nx ny) → ℝ) (Φ : (Fin (a + b + 1) → TorusSlice nx ny) → ℝ)
    (hΦ : ∀ σ, Φ σ = f (rowChainSub 0 a (by omega) σ) * g (rowChainSub a b le_rfl σ)) :
    slabMat T (a + b) Φ = slabMat T a f * slabMat T b g := by
  ext i j
  simp only [slabMat, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun k _ => (Fintype.sum_prod_type' _).symm, Finset.sum_comm]
  have hmid : ∀ p : (Fin (a + 1) → TorusSlice nx ny) × (Fin (b + 1) → TorusSlice nx ny),
      (∑ k, (if p.1 0 = i ∧ p.1 (Fin.last a) = k then
          (∏ l : Fin a, T (p.1 l.castSucc) (p.1 l.succ)) * f p.1 else 0) *
        (if p.2 0 = k ∧ p.2 (Fin.last b) = j then
          (∏ l : Fin b, T (p.2 l.castSucc) (p.2 l.succ)) * g p.2 else 0)) =
      if p.1 (Fin.last a) = p.2 0 then (if p.1 0 = i ∧ p.2 (Fin.last b) = j then
        ((∏ l : Fin a, T (p.1 l.castSucc) (p.1 l.succ)) * f p.1) *
          ((∏ l : Fin b, T (p.2 l.castSucc) (p.2 l.succ)) * g p.2) else 0) else 0 := fun p => by
    rw [Finset.sum_eq_single (p.1 (Fin.last a))
      (fun k _ hk => by rw [ite_eq_right fun h => hk h.2.symm, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases h1 : p.1 0 = i <;> by_cases h2 : p.2 (Fin.last b) = j <;>
      by_cases h3 : p.1 (Fin.last a) = p.2 0 <;> simp [h1, h2, h3, eq_comm]
  rw [Finset.sum_congr rfl fun p _ => hmid p]
  refine Eq.trans ?_ (Finset.sum_filter _ _)
  refine Finset.sum_nbij'
    (fun σ => (rowChainSub 0 a (by omega) σ, rowChainSub a b le_rfl σ))
    (fun p x => if h : x.1 ≤ a then p.1 ⟨x.1, by omega⟩ else p.2 ⟨x.1 - a, by omega⟩)
    (fun σ _ => ?_) (fun _ _ => Finset.mem_univ _) (fun σ _ => ?_) (fun p hp => ?_) (fun σ _ => ?_)
  · simp [rowChainSub]
  · funext x
    by_cases h : x.1 ≤ a
    · simp [rowChainSub, h]
    · simp [rowChainSub, h, Nat.add_sub_cancel' (Nat.le_of_not_le h)]
  · have hp' : p.1 (Fin.last a) = p.2 0 := (Finset.mem_filter.mp hp).2
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · simp [rowChainSub, Nat.lt_succ_iff.mp x.2]
    · by_cases h : x.1 = 0
      · have hx : x = 0 := Fin.ext h
        subst hx
        simpa [rowChainSub, Fin.last] using hp'
      · simp [rowChainSub, h]
  · refine if_congr Iff.rfl ?_ rfl
    rw [hΦ, prod_transfer_split]
    ring

/-- The unweighted path sum is a matrix power. -/
private lemma slabMat_one (l : ℕ) : slabMat T l (fun _ => 1) = T ^ l := by
  induction l with
  | zero =>
    ext i j
    rw [slabMat, Matrix.of_apply, Finset.sum_eq_single (fun _ => i)]
    · simp [Matrix.one_apply]
    · intro σ _ hσ
      refine ite_eq_right fun h => hσ (funext fun x => ?_)
      obtain rfl : x = 0 := Subsingleton.elim (α := Fin 1) x 0
      exact h.1
    · exact fun h => absurd (Finset.mem_univ _) h
  | succ l ih =>
    have hstep : slabMat T 1 (fun _ => 1) = T := by
      ext i j
      rw [slabMat, Matrix.of_apply, Finset.sum_eq_single ![i, j]]
      · simp
      · intro σ _ hσ
        refine ite_eq_right fun h => hσ (funext fun x => ?_)
        fin_cases x
        · exact h.1
        · exact h.2
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [slabMat_glue T (fun _ => 1) (fun _ => 1) _ fun _ => (one_mul 1).symm, ih, hstep, pow_succ]

/-- Two slab observables separated by `l` transfer steps. -/
private lemma slabMat_append {m l m' : ℕ} (F : (Fin (m + 1) → TorusSlice nx ny) → ℝ)
    (g : (Fin (m' + 1) → TorusSlice nx ny) → ℝ)
    (Φ : (Fin (m + l + m' + 1) → TorusSlice nx ny) → ℝ)
    (hΦ : ∀ σ, Φ σ = F (rowChainSub 0 m (by omega) σ) * g (rowChainSub (m + l) m' le_rfl σ)) :
    slabMat T (m + l + m') Φ = slabMat T m F * T ^ l * slabMat T m' g := by
  have hsub : ∀ σ : Fin (m + l + m' + 1) → TorusSlice nx ny,
      rowChainSub 0 m (by omega) (rowChainSub 0 (m + l) (by omega) σ) =
        rowChainSub 0 m (by omega) σ := fun σ => by
    funext x; simp [rowChainSub]
  rw [slabMat_glue T (fun ρ => F (rowChainSub 0 m (by omega) ρ)) g Φ fun σ => by rw [hΦ, hsub],
    slabMat_glue T F (fun _ => 1) _ fun _ => (mul_one _).symm, slabMat_one]

/-- Reversing the slices of the observable transposes the path sum. -/
private lemma slabMat_rev (hT : Tᵀ = T) {m : ℕ} (f : (Fin (m + 1) → TorusSlice nx ny) → ℝ) :
    slabMat T m (fun σ => f (rowChainRev σ)) = (slabMat T m f)ᵀ := by
  ext i j
  have hinv : ∀ σ : Fin (m + 1) → TorusSlice nx ny, rowChainRev (rowChainRev σ) = σ := fun σ => by
    funext x; simp [rowChainRev]
  simp only [slabMat, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_nbij' rowChainRev rowChainRev (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _) (fun σ _ => hinv σ) (fun σ _ => hinv σ) fun σ _ => ?_
  have hprod : ∏ k : Fin m, T (rowChainRev σ k.castSucc) (rowChainRev σ k.succ) =
      ∏ k : Fin m, T (σ k.castSucc) (σ k.succ) := by
    rw [← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [rowChainRev, Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev]
    exact congrFun (congrFun hT _) _
  rw [hprod]
  simp only [rowChainRev, Fin.rev_zero, Fin.rev_last]
  exact if_congr and_comm rfl rfl

/-- A global spin flip of both end slices is a global spin flip of the observable. -/
private lemma slabMat_flip (hT : ∀ a b, T (torusFlipSlice a) (torusFlipSlice b) = T a b) {m : ℕ}
    (f : (Fin (m + 1) → TorusSlice nx ny) → ℝ) {s : ℝ}
    (hf : ∀ τ, f (fun i => torusFlipSlice (τ i)) = s * f τ) (a b : TorusSlice nx ny) :
    slabMat T m f (torusFlipSlice a) (torusFlipSlice b) = s * slabMat T m f a b := by
  simp only [slabMat, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_nbij' (fun σ i => torusFlipSlice (σ i)) (fun σ i => torusFlipSlice (σ i))
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun σ _ => by simp only [torusFlipSlice_flip]) (fun σ _ => by simp only [torusFlipSlice_flip])
    fun σ _ => ?_
  have hσ : f σ = s * f (fun i => torusFlipSlice (σ i)) := by
    rw [← hf]
    simp only [torusFlipSlice_flip]
  rw [hσ, mul_ite, mul_zero]
  simp only [torusFlipSlice_eq_iff, hT]
  exact if_congr Iff.rfl (mul_left_comm _ _ _) rfl

/-- A bounded slab observable is dominated by the unweighted transfer power. -/
private lemma abs_slabMat_le (hT : ∀ a b, 0 ≤ T a b) {m : ℕ}
    (f : (Fin (m + 1) → TorusSlice nx ny) → ℝ) {M : ℝ} (hf : ∀ τ, |f τ| ≤ M)
    (a b : TorusSlice nx ny) : |slabMat T m f a b| ≤ M * (T ^ m) a b := by
  rw [← slabMat_one]
  simp only [slabMat, Matrix.of_apply, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  split_ifs
  · have hw : 0 ≤ ∏ k : Fin m, T (σ k.castSucc) (σ k.succ) := Finset.prod_nonneg fun _ _ => hT _ _
    rw [abs_mul, abs_of_nonneg hw, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf σ) hw
  · simp

/-- The stationary row-chain expectation is a ground-state matrix element of the path sum. -/
private lemma rowChainExpect_eq (β : ℝ) (ψ : TorusSlice nx ny → ℝ) (n : ℕ)
    (Φ : (Fin (n + 1) → TorusSlice nx ny) → ℝ) :
    rowChainExpect nx ny β ψ n Φ = ψ ⬝ᵥ (slabMat (torusNormTransfer nx ny β) n Φ *ᵥ ψ) := by
  simp only [dotProduct, Matrix.mulVec, slabMat, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [rowChainExpect, Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (σ 0), Finset.sum_eq_single (σ (Fin.last n))]
  · rw [ite_eq_left ⟨rfl, rfl⟩, rowChainWeight]
    ring
  · intro b _ hb
    rw [ite_eq_right fun h => hb h.2.symm, zero_mul, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right fun h => ha h.1.symm, zero_mul, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end Slab

/-! #### Symmetric nonnegative matrices with a positive fixed vector -/

section Contraction

variable {ι : Type*} [Fintype ι]

/-- A matrix acting on the left factor of a dot product acts by its transpose on the right. -/
private lemma dotProduct_mulVec_eq_transpose (A : Matrix ι ι ℝ) (x y : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Cauchy–Schwarz for the dot product. -/
private lemma abs_dotProduct_le_sqrt (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [← Real.sqrt_mul hxx]
  refine Real.abs_le_sqrt ?_
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

/-- Schur test: a matrix dominated entrywise by `M • S`, where `S` is nonnegative and fixes a
positive vector on both sides, has operator norm at most `M`. -/
private lemma sqrt_mulVec_self_le {S B : Matrix ι ι ℝ} {ψ : ι → ℝ} (hψ : ∀ i, 0 < ψ i)
    (hS : ∀ i j, 0 ≤ S i j) (hSψ : S *ᵥ ψ = ψ) (hSψ' : Sᵀ *ᵥ ψ = ψ) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ i j, |B i j| ≤ M * S i j) (x : ι → ℝ) :
    Real.sqrt ((B *ᵥ x) ⬝ᵥ (B *ᵥ x)) ≤ M * Real.sqrt (x ⬝ᵥ x) := by
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hrow : ∀ i, (B *ᵥ x) i * (B *ᵥ x) i ≤ M ^ 2 * ∑ j, ψ i * (S i j * (x j ^ 2 / ψ j)) := by
    intro i
    have h1 : |(B *ᵥ x) i| ≤ M * ∑ j, S i j * |x j| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hB i j) (abs_nonneg _)
    have h2 : (∑ j, S i j * |x j|) ^ 2 ≤ (∑ j, S i j * ψ j) * ∑ j, S i j * (x j ^ 2 / ψ j) :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun j _ => mul_nonneg (hS i j) (hψ j).le)
        (fun j _ => mul_nonneg (hS i j) (div_nonneg (sq_nonneg _) (hψ j).le)) fun j _ =>
          le_of_eq <| by
            have hj := (hψ j).ne'
            rw [mul_pow, sq_abs]
            field_simp
    have h3 : ∑ j, S i j * ψ j = ψ i := congrFun hSψ i
    rw [h3] at h2
    calc (B *ᵥ x) i * (B *ᵥ x) i = |(B *ᵥ x) i| ^ 2 := by rw [sq_abs, sq]
      _ ≤ (M * ∑ j, S i j * |x j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = M ^ 2 * (∑ j, S i j * |x j|) ^ 2 := mul_pow _ _ _
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left h2 (sq_nonneg M)
  have hcol : ∑ i, ∑ j, ψ i * (S i j * (x j ^ 2 / ψ j)) = x ⬝ᵥ x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : ∑ i, S i j * ψ i = ψ j := congrFun hSψ' j
    have hj := (hψ j).ne'
    calc ∑ i, ψ i * (S i j * (x j ^ 2 / ψ j)) = (∑ i, S i j * ψ i) * (x j ^ 2 / ψ j) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = x j * x j := by rw [h]; field_simp
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hxx, ← hcol, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hrow i

end Contraction

/-! #### The Perron ground state of the normalized slice transfer matrix -/

section Perron

variable {nx ny : ℕ} {β : ℝ}

private lemma torusSliceIntra_flip (σ : TorusSlice nx ny) :
    torusSliceIntra nx ny β (torusFlipSlice σ) = torusSliceIntra nx ny β σ := by
  have hsn : ∀ b : Bool, spinVal (!b) = -spinVal b := fun b => by cases b <;> simp [spinVal]
  simp only [torusSliceIntra, torusFlipSlice, hsn, neg_mul_neg]

private lemma torusNormTransfer_flip (σ τ : TorusSlice nx ny) :
    torusNormTransfer nx ny β (torusFlipSlice σ) (torusFlipSlice τ) =
      torusNormTransfer nx ny β σ τ := by
  have hsn : ∀ b : Bool, spinVal (!b) = -spinVal b := fun b => by cases b <;> simp [spinVal]
  simp only [torusNormTransfer, Matrix.smul_apply, torusZTransfer, Matrix.of_apply,
    torusSliceIntra_flip]
  simp only [torusFlipSlice, hsn, neg_mul_neg]

private lemma torusNormTransfer_transpose :
    (torusNormTransfer nx ny β)ᵀ = torusNormTransfer nx ny β := by
  ext σ τ
  simp only [Matrix.transpose_apply, torusNormTransfer, Matrix.smul_apply, torusZTransfer,
    Matrix.of_apply, mul_comm (spinVal (τ _)), smul_eq_mul]
  ring

private lemma torusNormTransfer_pos (hlam : 0 < torusLamTop nx ny β) (σ τ : TorusSlice nx ny) :
    0 < torusNormTransfer nx ny β σ τ := by
  simp only [torusNormTransfer, Matrix.smul_apply, torusZTransfer, Matrix.of_apply, smul_eq_mul]
  positivity

/-- The even parity block is the transfer matrix applied to the flip-symmetrized vector. -/
private lemma torusParityBlock_one_mulVec (v : TorusSlice nx ny → ℝ) :
    torusParityBlock nx ny β 1 *ᵥ v =
      torusZTransfer nx ny β *ᵥ fun τ => (v τ + v (torusFlipSlice τ)) / 2 := by
  rw [torusParityBlock, ← Matrix.mulVec_mulVec]
  congr 1
  funext σ
  have hflip : (torusSliceFlip nx ny *ᵥ v) σ = v (torusFlipSlice σ) := by
    simp only [torusSliceFlip, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  rw [one_smul, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    Pi.add_apply, hflip, smul_eq_mul]
  ring

/-- Every normalized eigenvector of the even parity block at the top eigenvalue is spin-even and is
fixed by the normalized transfer matrix. -/
private lemma top_even_eigenvector (hlam : 0 < torusLamTop nx ny β) {u : TorusSlice nx ny → ℝ}
    (hu : torusParityBlock nx ny β 1 *ᵥ u = torusLamTop nx ny β • u) :
    (∀ σ, u (torusFlipSlice σ) = u σ) ∧ torusNormTransfer nx ny β *ᵥ u = u := by
  have hfix : u = torusNormTransfer nx ny β *ᵥ fun τ => (u τ + u (torusFlipSlice τ)) / 2 := by
    rw [torusNormTransfer, Matrix.smul_mulVec, ← torusParityBlock_one_mulVec, hu, smul_smul,
      inv_mul_cancel₀ hlam.ne', one_smul]
  have heven : ∀ σ, u (torusFlipSlice σ) = u σ := fun σ => by
    rw [hfix]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_nbij' torusFlipSlice torusFlipSlice (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _) (fun τ _ => torusFlipSlice_flip τ)
      (fun τ _ => torusFlipSlice_flip τ) fun τ _ => ?_
    rw [← torusNormTransfer_flip σ, torusFlipSlice_flip,
      add_comm (u (torusFlipSlice τ))]
  refine ⟨heven, ?_⟩
  conv_rhs => rw [hfix]
  congr 1
  funext τ
  rw [heven]
  ring

/-- With a nonvacuum gap above `i₀`, the top even eigenvalue is attained at exactly one index. -/
private lemma exists_top_even_index_eq_singleton {R_nat : ℕ} {γ : ℝ}
    (hlam : 0 < torusLamTop nx ny β) (hγ : 0 < γ) (i₀ : TorusSpecIdx nx ny β)
    (hnonvac_gap : ∀ i, i ≠ i₀ → γ ≤ torusSpecEnergy R_nat nx ny β i) :
    ∃ a, (Finset.univ.filter fun i => torusEvenEig nx ny β i = torusLamTop nx ny β) = {a} := by
  have htop : ∀ i (hi : torusEvenEig nx ny β i = torusLamTop nx ny β),
      i₀ = Sum.inl ⟨i, hi ▸ hlam.ne'⟩ := fun i hi => by
    by_contra hne
    have h := hnonvac_gap _ (Ne.symm hne)
    simp only [torusSpecEnergy, Sum.elim_inl, hi, div_self hlam.ne', Real.log_one, mul_zero] at h
    exact absurd hγ (not_lt.mpr h)
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (torusEvenEig nx ny β)
  refine ⟨a, Finset.ext fun i => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun hi => ?_, fun hi => hi ▸ ha.symm⟩
  exact congrArg Subtype.val (Sum.inl_injective ((htop i hi).symm.trans (htop a ha.symm)))

/-- The strictly positive, normalized, spin-even ground state of the normalized slice transfer
matrix, obtained as the absolute value of the top even eigenvector. -/
private lemma exists_perron_ground_state (R_nat : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny)
    (hR : 1 ≤ R_nat) (γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) (i₀ : TorusSpecIdx nx ny β)
    (hi₀_ev : torusSpecParity i₀ = .even) (hi₀_en : torusSpecEnergy R_nat nx ny β i₀ = 0)
    (hnonvac_gap : ∀ i, i ≠ i₀ → γ ≤ torusSpecEnergy R_nat nx ny β i) :
    ∃ ψ : TorusSlice nx ny → ℝ, (∀ σ, 0 < ψ σ) ∧ (∀ σ, ψ (torusFlipSlice σ) = ψ σ) ∧
      ψ ⬝ᵥ ψ = 1 ∧ torusNormTransfer nx ny β *ᵥ ψ = ψ ∧
      ∀ w : TorusSlice nx ny → ℝ, (ψ ⬝ᵥ w) ^ 2 = torusVacInnerSq nx ny β w := by
  have hlam : 0 < torusLamTop nx ny β :=
    (sec2_torusIsingZ_concrete_parity_spectrum nx ny hnx hny β hβ).1
  obtain ⟨a, ha⟩ := exists_top_even_index_eq_singleton hlam hγ i₀ hnonvac_gap
  set u : TorusSlice nx ny → ℝ := fun σ =>
    (torusParityBlock_isHermitian nx ny β 1).eigenvectorBasis a σ with hu_def
  have hvac : ∀ w, torusVacInnerSq nx ny β w = (u ⬝ᵥ w) ^ 2 := fun w => by
    rw [torusVacInnerSq, ha, Finset.sum_singleton]
  have ha_top : torusEvenEig nx ny β a = torusLamTop nx ny β := by
    have h := Finset.mem_singleton_self a
    rw [← ha] at h
    exact (Finset.mem_filter.mp h).2
  have hu_eig : torusParityBlock nx ny β 1 *ᵥ u = torusLamTop nx ny β • u := by
    rw [← ha_top]
    exact (torusParityBlock_isHermitian nx ny β 1).mulVec_eigenvectorBasis a
  have hu_norm : u ⬝ᵥ u = 1 := by
    have h := orthonormal_iff_ite.mp
      (torusParityBlock_isHermitian nx ny β 1).eigenvectorBasis.orthonormal a a
    rwa [ite_eq_left rfl, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  obtain ⟨hu_even, hTu⟩ := top_even_eigenvector hlam hu_eig
  set T := torusNormTransfer nx ny β with hT_def
  have hTpos : ∀ σ τ, 0 < T σ τ := torusNormTransfer_pos hlam
  have hsymm : ∀ x y : TorusSlice nx ny → ℝ, x ⬝ᵥ (T *ᵥ y) = (T *ᵥ x) ⬝ᵥ y := fun x y => by
    rw [dotProduct_mulVec_eq_transpose, hT_def, torusNormTransfer_transpose]
  let ψ : TorusSlice nx ny → ℝ := fun σ => |u σ|
  have hψ_norm : ψ ⬝ᵥ ψ = 1 := by
    rw [← hu_norm]
    exact Finset.sum_congr rfl fun σ _ => abs_mul_abs_self (u σ)
  have hψ_ray : 1 ≤ ψ ⬝ᵥ (T *ᵥ ψ) := by
    have h : u ⬝ᵥ (T *ᵥ u) = 1 := by rw [hTu, hu_norm]
    rw [← h]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => ?_
    refine (le_abs_self _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_pos (hTpos σ τ)]
  let c : ℝ := u ⬝ᵥ ψ
  let v : TorusSlice nx ny → ℝ := ψ - c • u
  have hv_even : ∀ σ, v (fun p => !σ p) = v σ := fun σ => by
    change |u (torusFlipSlice σ)| - c * u (torusFlipSlice σ) = |u σ| - c * u σ
    rw [hu_even]
  have hψu : ψ ⬝ᵥ u = c := dotProduct_comm _ _
  have huv : u ⬝ᵥ v = 0 := by
    simp only [v, dotProduct_sub, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
    exact sub_self c
  have hvv : v ⬝ᵥ v = 1 - c ^ 2 := by
    have h : v ⬝ᵥ v = ψ ⬝ᵥ v - c * (u ⬝ᵥ v) := by
      simp only [v, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [h, huv]
    simp only [v, dotProduct_sub, dotProduct_smul, smul_eq_mul, hψ_norm, hψu]
    ring
  have hvTv : v ⬝ᵥ (T *ᵥ v) = ψ ⬝ᵥ (T *ᵥ ψ) - c ^ 2 := by
    have h : v ⬝ᵥ (T *ᵥ v) = ψ ⬝ᵥ (T *ᵥ v) - c * (u ⬝ᵥ (T *ᵥ v)) := by
      simp only [v, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [h, hsymm u v, hTu, huv]
    simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, hTu, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hψu]
    ring
  have hdecay := (sec2_torus_even_row_reflected_decay nx ny R_nat hnx hny hR β γ hβ hγ i₀ hi₀_ev
    hi₀_en (sec2_torus_even_gap_doubling nx ny R_nat hnx hny hR β γ hβ hγ i₀ hi₀_ev hi₀_en
      hnonvac_gap) v hv_even).2 1
  have hv_le : v ⬝ᵥ (T *ᵥ v) ≤
      (v ⬝ᵥ v) * Real.exp (-2 * γ * (((1 : ℕ) : ℝ) / (R_nat : ℝ))) := by
    have h := hdecay.2.2
    rw [hvac, huv, torusReflectedCorr, pow_one, zero_pow two_ne_zero, sub_zero] at h
    exact h
  have hexp : Real.exp (-2 * γ * (((1 : ℕ) : ℝ) / (R_nat : ℝ))) < 1 := by
    have hR0 : (0 : ℝ) < R_nat := Nat.cast_pos.mpr hR
    have h : 0 < γ * (((1 : ℕ) : ℝ) / (R_nat : ℝ)) := by positivity
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hvv0 : v ⬝ᵥ v = 0 := by
    have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun σ _ => mul_self_nonneg _
    by_contra hne
    have hlt := mul_lt_mul_of_pos_left hexp (lt_of_le_of_ne h0 (Ne.symm hne))
    linarith
  have hc : c ^ 2 = 1 := by linarith
  have hψ_eq : ψ = c • u := sub_eq_zero.mp (dotProduct_self_eq_zero.mp hvv0)
  have hTψ : T *ᵥ ψ = ψ := by rw [hψ_eq, Matrix.mulVec_smul, hTu]
  refine ⟨ψ, fun σ => ?_, fun σ => congrArg abs (hu_even σ), hψ_norm, hTψ, fun w => ?_⟩
  · obtain ⟨τ₀, hτ₀⟩ : ∃ τ, ψ τ ≠ 0 := by
      by_contra! h
      rw [show ψ = 0 from funext h, dotProduct_zero] at hψ_norm
      exact zero_ne_one hψ_norm
    rw [← hTψ]
    exact Finset.sum_pos' (fun τ _ => mul_nonneg (hTpos σ τ).le (abs_nonneg _))
      ⟨τ₀, Finset.mem_univ _, mul_pos (hTpos σ τ₀) (lt_of_le_of_ne (abs_nonneg _) hτ₀.symm)⟩
  · rw [hvac, hψ_eq, smul_dotProduct, smul_eq_mul, mul_pow, hc, one_mul]

end Perron

/-! #### End vectors and slab factorization of row-chain expectations -/

section Markov

variable {nx ny : ℕ} (β : ℝ) (ψ : TorusSlice nx ny → ℝ)

/-- Left end vector: the ground state propagated through a slab observable to its last slice. -/
private def leftVec (m : ℕ) (f : (Fin (m + 1) → TorusSlice nx ny) → ℝ) : TorusSlice nx ny → ℝ :=
  (slabMat (torusNormTransfer nx ny β) m f)ᵀ *ᵥ ψ

/-- Right end vector: the ground state propagated back through a slab observable to its first
slice. -/
private def rightVec (m : ℕ) (f : (Fin (m + 1) → TorusSlice nx ny) → ℝ) : TorusSlice nx ny → ℝ :=
  slabMat (torusNormTransfer nx ny β) m f *ᵥ ψ

private lemma torusNormTransfer_pow_transpose (l : ℕ) :
    (torusNormTransfer nx ny β ^ l)ᵀ = torusNormTransfer nx ny β ^ l := by
  rw [Matrix.transpose_pow, torusNormTransfer_transpose]

private lemma dotProduct_pow_comm (l : ℕ) (x y : TorusSlice nx ny → ℝ) :
    x ⬝ᵥ (torusNormTransfer nx ny β ^ l *ᵥ y) = (torusNormTransfer nx ny β ^ l *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec_eq_transpose, torusNormTransfer_pow_transpose]

private lemma dotProduct_pow_two_mul (l : ℕ) (x : TorusSlice nx ny → ℝ) :
    x ⬝ᵥ (torusNormTransfer nx ny β ^ (2 * l) *ᵥ x) =
      (torusNormTransfer nx ny β ^ l *ᵥ x) ⬝ᵥ (torusNormTransfer nx ny β ^ l *ᵥ x) := by
  rw [two_mul, pow_add, ← Matrix.mulVec_mulVec, dotProduct_pow_comm]

private lemma rowChainExpect_left (m : ℕ) (f : (Fin (m + 1) → TorusSlice nx ny) → ℝ) :
    rowChainExpect nx ny β ψ m f = ψ ⬝ᵥ leftVec β ψ m f := by
  rw [rowChainExpect_eq, dotProduct_mulVec_eq_transpose, dotProduct_comm, leftVec]

private lemma rowChainExpect_right (m : ℕ) (f : (Fin (m + 1) → TorusSlice nx ny) → ℝ) :
    rowChainExpect nx ny β ψ m f = ψ ⬝ᵥ rightVec β ψ m f :=
  rowChainExpect_eq β ψ m f

/-- Restricting to an initial block and then to a sub-block is restricting to that sub-block. -/
private lemma rowChainSub_sub {n N s len : ℕ} (hN : 0 + N ≤ n) (hs : s + len ≤ N)
    (σ : Fin (n + 1) → TorusSlice nx ny) :
    rowChainSub s len hs (rowChainSub 0 N hN σ) = rowChainSub s len (by omega) σ := by
  funext x; simp [rowChainSub]

/-- Two-slab factorization. -/
private lemma rowChainExpect_two (m₀ l₁ m₁ : ℕ) (f₀ : (Fin (m₀ + 1) → TorusSlice nx ny) → ℝ)
    (f₁ : (Fin (m₁ + 1) → TorusSlice nx ny) → ℝ) :
    rowChainExpect nx ny β ψ (m₀ + l₁ + m₁) (fun σ =>
        f₀ (rowChainSub 0 m₀ (by omega) σ) * f₁ (rowChainSub (m₀ + l₁) m₁ (by omega) σ)) =
      leftVec β ψ m₀ f₀ ⬝ᵥ (torusNormTransfer nx ny β ^ l₁ *ᵥ rightVec β ψ m₁ f₁) := by
  rw [rowChainExpect_eq, slabMat_append _ f₀ f₁ _ fun _ => rfl, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose, leftVec, rightVec]

/-- Three-slab factorization. -/
private lemma rowChainExpect_three (m₀ l₁ m₁ l₂ m₂ : ℕ)
    (f₀ : (Fin (m₀ + 1) → TorusSlice nx ny) → ℝ) (f₁ : (Fin (m₁ + 1) → TorusSlice nx ny) → ℝ)
    (f₂ : (Fin (m₂ + 1) → TorusSlice nx ny) → ℝ) :
    rowChainExpect nx ny β ψ (m₀ + l₁ + m₁ + l₂ + m₂) (fun σ =>
        f₀ (rowChainSub 0 m₀ (by omega) σ) * f₁ (rowChainSub (m₀ + l₁) m₁ (by omega) σ) *
          f₂ (rowChainSub (m₀ + l₁ + m₁ + l₂) m₂ (by omega) σ)) =
      leftVec β ψ m₀ f₀ ⬝ᵥ (torusNormTransfer nx ny β ^ l₁ *ᵥ
        (slabMat (torusNormTransfer nx ny β) m₁ f₁ *ᵥ
          (torusNormTransfer nx ny β ^ l₂ *ᵥ rightVec β ψ m₂ f₂))) := by
  rw [rowChainExpect_eq, slabMat_append _ (fun ρ => f₀ (rowChainSub 0 m₀ (by omega) ρ) *
      f₁ (rowChainSub (m₀ + l₁) m₁ (by omega) ρ)) f₂ _ fun σ => by simp only [rowChainSub_sub],
    slabMat_append _ f₀ f₁ _ fun _ => rfl]
  simp only [← Matrix.mulVec_mulVec]
  rw [dotProduct_mulVec_eq_transpose, leftVec, rightVec]

/-- Four-slab factorization. -/
private lemma rowChainExpect_four (m₀ l₁ m₁ l₂ m₂ l₃ m₃ : ℕ)
    (f₀ : (Fin (m₀ + 1) → TorusSlice nx ny) → ℝ) (f₁ : (Fin (m₁ + 1) → TorusSlice nx ny) → ℝ)
    (f₂ : (Fin (m₂ + 1) → TorusSlice nx ny) → ℝ) (f₃ : (Fin (m₃ + 1) → TorusSlice nx ny) → ℝ) :
    rowChainExpect nx ny β ψ (m₀ + l₁ + m₁ + l₂ + m₂ + l₃ + m₃) (fun σ =>
        f₀ (rowChainSub 0 m₀ (by omega) σ) * f₁ (rowChainSub (m₀ + l₁) m₁ (by omega) σ) *
          f₂ (rowChainSub (m₀ + l₁ + m₁ + l₂) m₂ (by omega) σ) *
          f₃ (rowChainSub (m₀ + l₁ + m₁ + l₂ + m₂ + l₃) m₃ (by omega) σ)) =
      leftVec β ψ m₀ f₀ ⬝ᵥ (torusNormTransfer nx ny β ^ l₁ *ᵥ
        (slabMat (torusNormTransfer nx ny β) m₁ f₁ *ᵥ (torusNormTransfer nx ny β ^ l₂ *ᵥ
          (slabMat (torusNormTransfer nx ny β) m₂ f₂ *ᵥ
            (torusNormTransfer nx ny β ^ l₃ *ᵥ rightVec β ψ m₃ f₃))))) := by
  rw [rowChainExpect_eq, slabMat_append _ (fun ρ => f₀ (rowChainSub 0 m₀ (by omega) ρ) *
      f₁ (rowChainSub (m₀ + l₁) m₁ (by omega) ρ) *
      f₂ (rowChainSub (m₀ + l₁ + m₁ + l₂) m₂ (by omega) ρ)) f₃ _
      fun σ => by simp only [rowChainSub_sub],
    slabMat_append _ (fun ρ => f₀ (rowChainSub 0 m₀ (by omega) ρ) *
      f₁ (rowChainSub (m₀ + l₁) m₁ (by omega) ρ)) f₂ _ fun σ => by simp only [rowChainSub_sub],
    slabMat_append _ f₀ f₁ _ fun _ => rfl]
  simp only [← Matrix.mulVec_mulVec]
  rw [dotProduct_mulVec_eq_transpose, leftVec, rightVec]

/-- The left reflected correlation is a transfer matrix element of the left end vector. -/
private lemma rowChainReflectedLeft_eq (m k : ℕ) (f : (Fin (m + 1) → TorusSlice nx ny) → ℝ) :
    rowChainReflectedLeft nx ny β ψ m k f =
      leftVec β ψ m f ⬝ᵥ (torusNormTransfer nx ny β ^ k *ᵥ leftVec β ψ m f) := by
  rw [rowChainReflectedLeft, rowChainExpect_two β ψ m k m f fun τ => f (rowChainRev τ), rightVec,
    slabMat_rev _ torusNormTransfer_transpose, leftVec]

/-- The right reflected correlation is a transfer matrix element of the right end vector. -/
private lemma rowChainReflectedRight_eq (m k : ℕ) (f : (Fin (m + 1) → TorusSlice nx ny) → ℝ) :
    rowChainReflectedRight nx ny β ψ m k f =
      rightVec β ψ m f ⬝ᵥ (torusNormTransfer nx ny β ^ k *ᵥ rightVec β ψ m f) := by
  rw [rowChainReflectedRight, rowChainExpect_two β ψ m k m (fun τ => f (rowChainRev τ)) f, leftVec,
    slabMat_rev _ torusNormTransfer_transpose, Matrix.transpose_transpose, rightVec]

/-- A slab operator and a transfer power move from the right factor to the left one. -/
private lemma dotProduct_pow_slab (l m : ℕ) (f : (Fin (m + 1) → TorusSlice nx ny) → ℝ)
    (x y : TorusSlice nx ny → ℝ) :
    x ⬝ᵥ (torusNormTransfer nx ny β ^ l *ᵥ (slabMat (torusNormTransfer nx ny β) m f *ᵥ y)) =
      ((slabMat (torusNormTransfer nx ny β) m f)ᵀ *ᵥ (torusNormTransfer nx ny β ^ l *ᵥ x)) ⬝ᵥ y := by
  rw [dotProduct_pow_comm, dotProduct_mulVec_eq_transpose]

variable {β ψ}

/-- Spin-flip parities multiply under the matrix action. -/
private lemma mulVec_flip {B : Matrix (TorusSlice nx ny) (TorusSlice nx ny) ℝ}
    {x : TorusSlice nx ny → ℝ} {s t : ℝ}
    (hB : ∀ a b, B (torusFlipSlice a) (torusFlipSlice b) = s * B a b)
    (hx : ∀ a, x (torusFlipSlice a) = t * x a) (a : TorusSlice nx ny) :
    (B *ᵥ x) (torusFlipSlice a) = s * t * (B *ᵥ x) a := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_nbij' torusFlipSlice torusFlipSlice (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _) (fun b _ => torusFlipSlice_flip b)
    (fun b _ => torusFlipSlice_flip b) fun b _ => ?_
  obtain ⟨b, rfl⟩ : ∃ b', b = torusFlipSlice b' := ⟨_, (torusFlipSlice_flip b).symm⟩
  rw [torusFlipSlice_flip, hB, hx]
  ring

private lemma pow_mulVec_flip (l : ℕ) {x : TorusSlice nx ny → ℝ} {t : ℝ}
    (hx : ∀ a, x (torusFlipSlice a) = t * x a) (a : TorusSlice nx ny) :
    (torusNormTransfer nx ny β ^ l *ᵥ x) (torusFlipSlice a) =
      t * (torusNormTransfer nx ny β ^ l *ᵥ x) a := by
  rw [← slabMat_one, mulVec_flip (slabMat_flip _ torusNormTransfer_flip _ fun _ =>
    (one_mul (1 : ℝ)).symm) hx, one_mul]

private lemma leftVec_flip (hψ : ∀ σ, ψ (torusFlipSlice σ) = ψ σ) {m : ℕ}
    {f : (Fin (m + 1) → TorusSlice nx ny) → ℝ} {s : ℝ}
    (hf : ∀ τ, f (fun i => torusFlipSlice (τ i)) = s * f τ) (a : TorusSlice nx ny) :
    leftVec β ψ m f (torusFlipSlice a) = s * leftVec β ψ m f a := by
  have h := mulVec_flip (B := (slabMat (torusNormTransfer nx ny β) m f)ᵀ) (t := 1)
    (fun a b => slabMat_flip _ torusNormTransfer_flip f hf b a)
    (fun σ => (hψ σ).trans (one_mul _).symm) a
  rwa [mul_one] at h

private lemma rightVec_flip (hψ : ∀ σ, ψ (torusFlipSlice σ) = ψ σ) {m : ℕ}
    {f : (Fin (m + 1) → TorusSlice nx ny) → ℝ} {s : ℝ}
    (hf : ∀ τ, f (fun i => torusFlipSlice (τ i)) = s * f τ) (a : TorusSlice nx ny) :
    rightVec β ψ m f (torusFlipSlice a) = s * rightVec β ψ m f a := by
  have h := mulVec_flip (B := slabMat (torusNormTransfer nx ny β) m f) (t := 1)
    (slabMat_flip _ torusNormTransfer_flip f hf)
    (fun σ => (hψ σ).trans (one_mul _).symm) a
  rwa [mul_one] at h

private lemma pow_mulVec_ground (hTψ : torusNormTransfer nx ny β *ᵥ ψ = ψ) (l : ℕ) :
    torusNormTransfer nx ny β ^ l *ᵥ ψ = ψ := by
  induction l with
  | zero => rw [pow_zero, Matrix.one_mulVec]
  | succ l ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hTψ, ih]

/-- Bounded slab observables act as bounded operators, on both sides. -/
private lemma sqrt_slab_mulVec_le (hlam : 0 < torusLamTop nx ny β) (hψ : ∀ σ, 0 < ψ σ)
    (hTψ : torusNormTransfer nx ny β *ᵥ ψ = ψ) {m : ℕ}
    {f : (Fin (m + 1) → TorusSlice nx ny) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ τ, |f τ| ≤ M)
    (x : TorusSlice nx ny → ℝ) :
    Real.sqrt ((slabMat (torusNormTransfer nx ny β) m f *ᵥ x) ⬝ᵥ
        (slabMat (torusNormTransfer nx ny β) m f *ᵥ x)) ≤ M * Real.sqrt (x ⬝ᵥ x) ∧
      Real.sqrt (((slabMat (torusNormTransfer nx ny β) m f)ᵀ *ᵥ x) ⬝ᵥ
        ((slabMat (torusNormTransfer nx ny β) m f)ᵀ *ᵥ x)) ≤ M * Real.sqrt (x ⬝ᵥ x) := by
  have hT0 : ∀ a b, 0 ≤ torusNormTransfer nx ny β a b := fun a b =>
    (torusNormTransfer_pos hlam a b).le
  have hS : ∀ a b, 0 ≤ (torusNormTransfer nx ny β ^ m) a b := fun a b => by
    have h := (abs_nonneg _).trans (abs_slabMat_le _ hT0 (fun _ => 1) (M := 1) (m := m)
      (fun _ => abs_one.le) a b)
    rwa [one_mul] at h
  have hSψ := pow_mulVec_ground hTψ m
  have hSt := torusNormTransfer_pow_transpose (nx := nx) (ny := ny) β m
  have hB := abs_slabMat_le _ hT0 f hf
  refine ⟨sqrt_mulVec_self_le hψ hS hSψ (by rw [hSt, hSψ]) hM hB x,
    sqrt_mulVec_self_le hψ hS hSψ (by rw [hSt, hSψ]) hM (fun a b => ?_) x⟩
  have h : (torusNormTransfer nx ny β ^ m) a b = (torusNormTransfer nx ny β ^ m) b a :=
    congrFun (congrFun hSt b) a
  rw [h]
  exact hB b a

/-- Covariance decay across a middle gap for spin-even slice vectors, with the vacuum contribution
written in terms of any ground state `ψ` whose squared overlaps are the vacuum overlaps. -/
private lemma abs_covariance_le (R_nat : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (hR : 1 ≤ R_nat) (γ : ℝ)
    (hβ : 0 < β) (hγ : 0 < γ) (i₀ : TorusSpecIdx nx ny β) (hi₀_ev : torusSpecParity i₀ = .even)
    (hi₀_en : torusSpecEnergy R_nat nx ny β i₀ = 0)
    (hnonvac_gap : ∀ i, i ≠ i₀ → γ ≤ torusSpecEnergy R_nat nx ny β i)
    (hvac : ∀ w : TorusSlice nx ny → ℝ, (ψ ⬝ᵥ w) ^ 2 = torusVacInnerSq nx ny β w)
    (x y : TorusSlice nx ny → ℝ) (hx : ∀ σ, x (torusFlipSlice σ) = x σ)
    (hy : ∀ σ, y (torusFlipSlice σ) = y σ) (l : ℕ) :
    |x ⬝ᵥ (torusNormTransfer nx ny β ^ l *ᵥ y) - (ψ ⬝ᵥ x) * (ψ ⬝ᵥ y)| ≤
      Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) *
        Real.exp (-2 * γ * ((l : ℝ) / (R_nat : ℝ))) := by
  obtain ⟨-, φ, hφ, hφ_vac⟩ := sec3_stationary_chain_slab_composition nx ny R_nat hnx hny hR β γ
    hβ hγ i₀ hi₀_ev hi₀_en hnonvac_gap
  have hpolar : (φ ⬝ᵥ x) * (φ ⬝ᵥ y) = (ψ ⬝ᵥ x) * (ψ ⬝ᵥ y) := by
    have h1 := (hφ_vac x hx).trans (hvac x).symm
    have h2 := (hφ_vac y hy).trans (hvac y).symm
    have h3 := (hφ_vac (x + y) fun σ => congrArg₂ (· + ·) (hx σ) (hy σ)).trans (hvac (x + y)).symm
    rw [dotProduct_add, dotProduct_add] at h3
    linarith
  rw [← hpolar]
  exact hφ x y hx hy l

end Markov

/-- Positive normalized spin-even Perron ground state `ψ₀` of `torusNormTransfer`, giving a
probability measure `rowChainExpect` and exact Markov slab bounds for all 2-, 3-, and 4-slab
cut patterns (with and without a middle cut) on the concrete `torusZTransfer`. -/
theorem sec3_torus_row_chain_markov_slab_bounds
    (nx ny R_nat : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (hR : 1 ≤ R_nat)
    (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ)
    (i₀ : TorusSpecIdx nx ny β)
    (hi₀_ev : torusSpecParity i₀ = .even)
    (hi₀_en : torusSpecEnergy R_nat nx ny β i₀ = 0)
    (hnonvac_gap : ∀ i, i ≠ i₀ → γ ≤ torusSpecEnergy R_nat nx ny β i) :
    ∃ ψ₀ : TorusSlice nx ny → ℝ,
      (∀ σ, 0 < ψ₀ σ) ∧
      (∀ σ, ψ₀ (torusFlipSlice σ) = ψ₀ σ) ∧
      (ψ₀ ⬝ᵥ ψ₀ = 1) ∧
      (torusNormTransfer nx ny β *ᵥ ψ₀ = ψ₀) ∧
      (∀ n, rowChainExpect nx ny β ψ₀ n (fun _ => 1) = 1) ∧
      -- (1) Two-slab unsubtracted bound (covers 1-cut patterns `(T,F,F)` and `(F,F,T)`)
      (∀ (m₀ l₁ m₁ : ℕ) (f₀ : (Fin (m₀ + 1) → TorusSlice nx ny) → ℝ)
          (f₁ : (Fin (m₁ + 1) → TorusSlice nx ny) → ℝ),
        |rowChainExpect nx ny β ψ₀ (m₀ + l₁ + m₁) (fun σ =>
            f₀ (rowChainSub 0 m₀ (by omega) σ) * f₁ (rowChainSub (m₀ + l₁) m₁ (by omega) σ))| ≤
          Real.sqrt (rowChainReflectedLeft nx ny β ψ₀ m₀ (2 * l₁) f₀) *
            Real.sqrt (rowChainReflectedRight nx ny β ψ₀ m₁ 0 f₁) ∧
        |rowChainExpect nx ny β ψ₀ (m₀ + l₁ + m₁) (fun σ =>
            f₀ (rowChainSub 0 m₀ (by omega) σ) * f₁ (rowChainSub (m₀ + l₁) m₁ (by omega) σ))| ≤
          Real.sqrt (rowChainReflectedLeft nx ny β ψ₀ m₀ 0 f₀) *
            Real.sqrt (rowChainReflectedRight nx ny β ψ₀ m₁ (2 * l₁) f₁)) ∧
      -- (2) Two-slab middle-cut covariance bound (covers `(F,T,F)` with spin-even `f₀, f₁`)
      (∀ (m₀ l₂ m₁ : ℕ) (f₀ : (Fin (m₀ + 1) → TorusSlice nx ny) → ℝ)
          (f₁ : (Fin (m₁ + 1) → TorusSlice nx ny) → ℝ),
        (∀ τ, f₀ (fun i => torusFlipSlice (τ i)) = f₀ τ) →
        (∀ τ, f₁ (fun i => torusFlipSlice (τ i)) = f₁ τ) →
        |rowChainExpect nx ny β ψ₀ (m₀ + l₂ + m₁) (fun σ =>
            f₀ (rowChainSub 0 m₀ (by omega) σ) * f₁ (rowChainSub (m₀ + l₂) m₁ (by omega) σ)) -
          rowChainExpect nx ny β ψ₀ m₀ f₀ * rowChainExpect nx ny β ψ₀ m₁ f₁| ≤
          Real.sqrt (rowChainReflectedLeft nx ny β ψ₀ m₀ 0 f₀) *
            Real.sqrt (rowChainReflectedRight nx ny β ψ₀ m₁ 0 f₁) *
            Real.exp (-2 * γ * ((l₂ : ℝ) / (R_nat : ℝ)))) ∧
      -- (3) Three-slab unsubtracted bound (covers `(T,F,T)` with bounded middle slab `|f₁| ≤ M₁`)
      (∀ (m₀ l₁ m₁ l₃ m₂ : ℕ)
          (f₀ : (Fin (m₀ + 1) → TorusSlice nx ny) → ℝ)
          (f₁ : (Fin (m₁ + 1) → TorusSlice nx ny) → ℝ)
          (f₂ : (Fin (m₂ + 1) → TorusSlice nx ny) → ℝ) (M₁ : ℝ),
        0 ≤ M₁ → (∀ τ, |f₁ τ| ≤ M₁) →
        |rowChainExpect nx ny β ψ₀ (m₀ + l₁ + m₁ + l₃ + m₂) (fun σ =>
            f₀ (rowChainSub 0 m₀ (by omega) σ) *
            f₁ (rowChainSub (m₀ + l₁) m₁ (by omega) σ) *
            f₂ (rowChainSub (m₀ + l₁ + m₁ + l₃) m₂ (by omega) σ))| ≤
          M₁ * Real.sqrt (rowChainReflectedLeft nx ny β ψ₀ m₀ (2 * l₁) f₀) *
            Real.sqrt (rowChainReflectedRight nx ny β ψ₀ m₂ (2 * l₃) f₂)) ∧
      -- (4) Three-slab middle-cut bounds (covers `(T,T,F)` and `(F,T,T)`)
      (∀ (m₀ l₁ m₁ l₂ m₂ : ℕ)
          (f₀ : (Fin (m₀ + 1) → TorusSlice nx ny) → ℝ)
          (f₁ : (Fin (m₁ + 1) → TorusSlice nx ny) → ℝ)
          (f₂ : (Fin (m₂ + 1) → TorusSlice nx ny) → ℝ) (M₁ : ℝ),
        0 ≤ M₁ → (∀ τ, |f₁ τ| ≤ M₁) →
        (∀ τ, f₀ (fun i => torusFlipSlice (τ i)) = -f₀ τ) →
        (∀ τ, f₁ (fun i => torusFlipSlice (τ i)) = -f₁ τ) →
        (∀ τ, f₂ (fun i => torusFlipSlice (τ i)) = f₂ τ) →
        |rowChainExpect nx ny β ψ₀ (m₀ + l₁ + m₁ + l₂ + m₂) (fun σ =>
            f₀ (rowChainSub 0 m₀ (by omega) σ) *
            f₁ (rowChainSub (m₀ + l₁) m₁ (by omega) σ) *
            f₂ (rowChainSub (m₀ + l₁ + m₁ + l₂) m₂ (by omega) σ)) -
          rowChainExpect nx ny β ψ₀ (m₀ + l₁ + m₁) (fun σ =>
            f₀ (rowChainSub 0 m₀ (by omega) σ) * f₁ (rowChainSub (m₀ + l₁) m₁ (by omega) σ)) *
            rowChainExpect nx ny β ψ₀ m₂ f₂| ≤
          M₁ * Real.sqrt (rowChainReflectedLeft nx ny β ψ₀ m₀ (2 * l₁) f₀) *
            Real.sqrt (rowChainReflectedRight nx ny β ψ₀ m₂ 0 f₂) *
            Real.exp (-2 * γ * ((l₂ : ℝ) / (R_nat : ℝ)))) ∧
      (∀ (m₀ l₂ m₁ l₃ m₂ : ℕ)
          (f₀ : (Fin (m₀ + 1) → TorusSlice nx ny) → ℝ)
          (f₁ : (Fin (m₁ + 1) → TorusSlice nx ny) → ℝ)
          (f₂ : (Fin (m₂ + 1) → TorusSlice nx ny) → ℝ) (M₁ : ℝ),
        0 ≤ M₁ → (∀ τ, |f₁ τ| ≤ M₁) →
        (∀ τ, f₀ (fun i => torusFlipSlice (τ i)) = f₀ τ) →
        (∀ τ, f₁ (fun i => torusFlipSlice (τ i)) = -f₁ τ) →
        (∀ τ, f₂ (fun i => torusFlipSlice (τ i)) = -f₂ τ) →
        |rowChainExpect nx ny β ψ₀ (m₀ + l₂ + m₁ + l₃ + m₂) (fun σ =>
            f₀ (rowChainSub 0 m₀ (by omega) σ) *
            f₁ (rowChainSub (m₀ + l₂) m₁ (by omega) σ) *
            f₂ (rowChainSub (m₀ + l₂ + m₁ + l₃) m₂ (by omega) σ)) -
          rowChainExpect nx ny β ψ₀ m₀ f₀ *
            rowChainExpect nx ny β ψ₀ (m₁ + l₃ + m₂) (fun σ =>
              f₁ (rowChainSub 0 m₁ (by omega) σ) * f₂ (rowChainSub (m₁ + l₃) m₂ (by omega) σ))| ≤
          M₁ * Real.sqrt (rowChainReflectedLeft nx ny β ψ₀ m₀ 0 f₀) *
            Real.sqrt (rowChainReflectedRight nx ny β ψ₀ m₂ (2 * l₃) f₂) *
            Real.exp (-2 * γ * ((l₂ : ℝ) / (R_nat : ℝ)))) ∧
      -- (5) Four-slab middle-cut bound (covers `(T,T,T)` with spin-odd `f₀, f₁, f₂, f₃` and `|f₁| ≤ M₁, |f₂| ≤ M₂`)
      (∀ (m₀ l₁ m₁ l₂ m₂ l₃ m₃ : ℕ)
          (f₀ : (Fin (m₀ + 1) → TorusSlice nx ny) → ℝ)
          (f₁ : (Fin (m₁ + 1) → TorusSlice nx ny) → ℝ)
          (f₂ : (Fin (m₂ + 1) → TorusSlice nx ny) → ℝ)
          (f₃ : (Fin (m₃ + 1) → TorusSlice nx ny) → ℝ) (M₁ M₂ : ℝ),
        0 ≤ M₁ → 0 ≤ M₂ → (∀ τ, |f₁ τ| ≤ M₁) → (∀ τ, |f₂ τ| ≤ M₂) →
        (∀ τ, f₀ (fun i => torusFlipSlice (τ i)) = -f₀ τ) →
        (∀ τ, f₁ (fun i => torusFlipSlice (τ i)) = -f₁ τ) →
        (∀ τ, f₂ (fun i => torusFlipSlice (τ i)) = -f₂ τ) →
        (∀ τ, f₃ (fun i => torusFlipSlice (τ i)) = -f₃ τ) →
        |rowChainExpect nx ny β ψ₀ (m₀ + l₁ + m₁ + l₂ + m₂ + l₃ + m₃) (fun σ =>
            f₀ (rowChainSub 0 m₀ (by omega) σ) *
            f₁ (rowChainSub (m₀ + l₁) m₁ (by omega) σ) *
            f₂ (rowChainSub (m₀ + l₁ + m₁ + l₂) m₂ (by omega) σ) *
            f₃ (rowChainSub (m₀ + l₁ + m₁ + l₂ + m₂ + l₃) m₃ (by omega) σ)) -
          rowChainExpect nx ny β ψ₀ (m₀ + l₁ + m₁) (fun σ =>
            f₀ (rowChainSub 0 m₀ (by omega) σ) * f₁ (rowChainSub (m₀ + l₁) m₁ (by omega) σ)) *
          rowChainExpect nx ny β ψ₀ (m₂ + l₃ + m₃) (fun σ =>
            f₂ (rowChainSub 0 m₂ (by omega) σ) * f₃ (rowChainSub (m₂ + l₃) m₃ (by omega) σ))| ≤
          M₁ * M₂ * Real.sqrt (rowChainReflectedLeft nx ny β ψ₀ m₀ (2 * l₁) f₀) *
            Real.sqrt (rowChainReflectedRight nx ny β ψ₀ m₃ (2 * l₃) f₃) *
            Real.exp (-2 * γ * ((l₂ : ℝ) / (R_nat : ℝ)))) := by
  have hlam : 0 < torusLamTop nx ny β :=
    (sec2_torusIsingZ_concrete_parity_spectrum nx ny hnx hny β hβ).1
  obtain ⟨ψ, hψ, hψ_even, hψ_norm, hTψ, hvac⟩ := exists_perron_ground_state R_nat hnx hny hR γ hβ hγ
    i₀ hi₀_ev hi₀_en hnonvac_gap
  have hcov := abs_covariance_le R_nat hnx hny hR γ hβ hγ i₀ hi₀_ev hi₀_en hnonvac_gap hvac
  have hslab := fun {m : ℕ} {f : (Fin (m + 1) → TorusSlice nx ny) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ τ, |f τ| ≤ M) => sqrt_slab_mulVec_le hlam hψ hTψ hM hf
  have heven : ∀ {m : ℕ} {f : (Fin (m + 1) → TorusSlice nx ny) → ℝ},
      (∀ τ, f (fun i => torusFlipSlice (τ i)) = f τ) →
      ∀ τ, f (fun i => torusFlipSlice (τ i)) = 1 * f τ := fun hf τ => by rw [hf, one_mul]
  have hodd : ∀ {m : ℕ} {f : (Fin (m + 1) → TorusSlice nx ny) → ℝ},
      (∀ τ, f (fun i => torusFlipSlice (τ i)) = -f τ) →
      ∀ τ, f (fun i => torusFlipSlice (τ i)) = -1 * f τ := fun hf τ => by rw [hf, neg_one_mul]
  have hL0 : ∀ (m : ℕ) (f : (Fin (m + 1) → TorusSlice nx ny) → ℝ),
      rowChainReflectedLeft nx ny β ψ m 0 f = leftVec β ψ m f ⬝ᵥ leftVec β ψ m f := fun m f => by
    rw [rowChainReflectedLeft_eq, pow_zero, Matrix.one_mulVec]
  have hR0 : ∀ (m : ℕ) (f : (Fin (m + 1) → TorusSlice nx ny) → ℝ),
      rowChainReflectedRight nx ny β ψ m 0 f = rightVec β ψ m f ⬝ᵥ rightVec β ψ m f := fun m f => by
    rw [rowChainReflectedRight_eq, pow_zero, Matrix.one_mulVec]
  -- spin-even middle vectors built from an odd bounded slab and an odd end vector
  have hmidL : ∀ (m₀ l m₁ : ℕ) (f₀ : (Fin (m₀ + 1) → TorusSlice nx ny) → ℝ)
      (f₁ : (Fin (m₁ + 1) → TorusSlice nx ny) → ℝ),
      (∀ τ, f₀ (fun i => torusFlipSlice (τ i)) = -f₀ τ) →
      (∀ τ, f₁ (fun i => torusFlipSlice (τ i)) = -f₁ τ) → ∀ σ,
      ((slabMat (torusNormTransfer nx ny β) m₁ f₁)ᵀ *ᵥ
        (torusNormTransfer nx ny β ^ l *ᵥ leftVec β ψ m₀ f₀)) (torusFlipSlice σ) =
      ((slabMat (torusNormTransfer nx ny β) m₁ f₁)ᵀ *ᵥ
        (torusNormTransfer nx ny β ^ l *ᵥ leftVec β ψ m₀ f₀)) σ := fun m₀ l m₁ f₀ f₁ h₀ h₁ σ => by
    rw [mulVec_flip (fun a b => slabMat_flip _ torusNormTransfer_flip f₁ (hodd h₁) b a)
      (pow_mulVec_flip l (leftVec_flip hψ_even (hodd h₀))), neg_one_mul, neg_neg, one_mul]
  have hmidR : ∀ (m₁ l m₂ : ℕ) (f₁ : (Fin (m₁ + 1) → TorusSlice nx ny) → ℝ)
      (f₂ : (Fin (m₂ + 1) → TorusSlice nx ny) → ℝ),
      (∀ τ, f₁ (fun i => torusFlipSlice (τ i)) = -f₁ τ) →
      (∀ τ, f₂ (fun i => torusFlipSlice (τ i)) = -f₂ τ) → ∀ σ,
      (slabMat (torusNormTransfer nx ny β) m₁ f₁ *ᵥ
        (torusNormTransfer nx ny β ^ l *ᵥ rightVec β ψ m₂ f₂)) (torusFlipSlice σ) =
      (slabMat (torusNormTransfer nx ny β) m₁ f₁ *ᵥ
        (torusNormTransfer nx ny β ^ l *ᵥ rightVec β ψ m₂ f₂)) σ := fun m₁ l m₂ f₁ f₂ h₁ h₂ σ => by
    rw [mulVec_flip (slabMat_flip _ torusNormTransfer_flip f₁ (hodd h₁))
      (pow_mulVec_flip l (rightVec_flip hψ_even (hodd h₂))), neg_one_mul, neg_neg, one_mul]
  -- the vacuum overlaps of the middle vectors are two-slab expectations
  have hvacL : ∀ (m₀ l m₁ : ℕ) (f₀ : (Fin (m₀ + 1) → TorusSlice nx ny) → ℝ)
      (f₁ : (Fin (m₁ + 1) → TorusSlice nx ny) → ℝ),
      rowChainExpect nx ny β ψ (m₀ + l + m₁) (fun σ =>
        f₀ (rowChainSub 0 m₀ (by omega) σ) * f₁ (rowChainSub (m₀ + l) m₁ (by omega) σ)) =
      ψ ⬝ᵥ ((slabMat (torusNormTransfer nx ny β) m₁ f₁)ᵀ *ᵥ
        (torusNormTransfer nx ny β ^ l *ᵥ leftVec β ψ m₀ f₀)) := fun m₀ l m₁ f₀ f₁ => by
    rw [rowChainExpect_two, rightVec, dotProduct_pow_slab, dotProduct_comm]
  have hvacR : ∀ (m₁ l m₂ : ℕ) (f₁ : (Fin (m₁ + 1) → TorusSlice nx ny) → ℝ)
      (f₂ : (Fin (m₂ + 1) → TorusSlice nx ny) → ℝ),
      rowChainExpect nx ny β ψ (m₁ + l + m₂) (fun σ =>
        f₁ (rowChainSub 0 m₁ (by omega) σ) * f₂ (rowChainSub (m₁ + l) m₂ (by omega) σ)) =
      ψ ⬝ᵥ (slabMat (torusNormTransfer nx ny β) m₁ f₁ *ᵥ
        (torusNormTransfer nx ny β ^ l *ᵥ rightVec β ψ m₂ f₂)) := fun m₁ l m₂ f₁ f₂ => by
    rw [rowChainExpect_two, leftVec, ← dotProduct_mulVec_eq_transpose]
  refine ⟨ψ, hψ, hψ_even, hψ_norm, hTψ, fun n => ?_, fun m₀ l₁ m₁ f₀ f₁ => ⟨?_, ?_⟩,
    fun m₀ l₂ m₁ f₀ f₁ h₀ h₁ => ?_, fun m₀ l₁ m₁ l₃ m₂ f₀ f₁ f₂ M₁ hM₁ hf₁ => ?_,
    fun m₀ l₁ m₁ l₂ m₂ f₀ f₁ f₂ M₁ hM₁ hf₁ h₀ h₁ h₂ => ?_,
    fun m₀ l₂ m₁ l₃ m₂ f₀ f₁ f₂ M₁ hM₁ hf₁ h₀ h₁ h₂ => ?_,
    fun m₀ l₁ m₁ l₂ m₂ l₃ m₃ f₀ f₁ f₂ f₃ M₁ M₂ hM₁ hM₂ hf₁ hf₂ h₀ h₁ h₂ h₃ => ?_⟩
  · rw [rowChainExpect_eq, slabMat_one, pow_mulVec_ground hTψ, hψ_norm]
  · rw [rowChainExpect_two, rowChainReflectedLeft_eq, dotProduct_pow_two_mul, hR0,
      dotProduct_pow_comm]
    exact abs_dotProduct_le_sqrt _ _
  · rw [rowChainExpect_two, rowChainReflectedRight_eq, dotProduct_pow_two_mul, hL0]
    exact abs_dotProduct_le_sqrt _ _
  · rw [rowChainExpect_two, rowChainExpect_left, rowChainExpect_right, hL0, hR0]
    exact hcov _ _ (fun σ => by rw [leftVec_flip hψ_even (heven h₀), one_mul])
      (fun σ => by rw [rightVec_flip hψ_even (heven h₁), one_mul]) l₂
  · rw [rowChainExpect_three, rowChainReflectedLeft_eq, rowChainReflectedRight_eq,
      dotProduct_pow_two_mul, dotProduct_pow_two_mul, dotProduct_pow_comm]
    refine (abs_dotProduct_le_sqrt _ _).trans ?_
    rw [mul_comm M₁, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hslab hM₁ hf₁ _).1 (Real.sqrt_nonneg _)
  · rw [rowChainExpect_three, dotProduct_pow_slab, hvacL, rowChainExpect_right, hR0,
      rowChainReflectedLeft_eq, dotProduct_pow_two_mul]
    refine (hcov _ _ (hmidL m₀ l₁ m₁ f₀ f₁ h₀ h₁)
      (fun σ => by rw [rightVec_flip hψ_even (heven h₂), one_mul]) l₂).trans ?_
    gcongr
    exact (hslab hM₁ hf₁ _).2
  · rw [rowChainExpect_three, hvacR, rowChainExpect_left, hL0, rowChainReflectedRight_eq,
      dotProduct_pow_two_mul]
    refine (hcov _ _ (fun σ => by rw [leftVec_flip hψ_even (heven h₀), one_mul])
      (hmidR m₁ l₃ m₂ f₁ f₂ h₁ h₂) l₂).trans ?_
    rw [mul_comm M₁, mul_assoc (Real.sqrt _) M₁]
    gcongr
    exact (hslab hM₁ hf₁ _).1
  · rw [rowChainExpect_four, dotProduct_pow_slab, hvacL, hvacR, rowChainReflectedLeft_eq,
      rowChainReflectedRight_eq, dotProduct_pow_two_mul, dotProduct_pow_two_mul]
    refine (hcov _ _ (hmidL m₀ l₁ m₁ f₀ f₁ h₀ h₁) (hmidR m₂ l₃ m₃ f₂ f₃ h₂ h₃) l₂).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine (mul_le_mul (hslab hM₁ hf₁ _).2 (hslab hM₂ hf₂ _).1 (Real.sqrt_nonneg _)
      (by positivity)).trans_eq ?_
    ring

end
end IsingNontrivialScattering
