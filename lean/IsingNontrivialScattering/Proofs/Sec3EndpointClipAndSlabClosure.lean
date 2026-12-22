-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec2TorusEvenGapDoubling
public import IsingNontrivialScattering.Proofs.Sec2TorusRowExpansion
public import IsingNontrivialScattering.Proofs.Sec3FilterIterAndSlab
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators Matrix Classical ContDiff
open Filter Topology MeasureTheory

/-! ### Section 3: Endpoint Clip Removal, Single-Field Spectral Gap from Odd Discreteness, and Concrete Torus Slab Composition -/

/-- Odd symmetric clipping map `t ↦ max (-H) (min H t)` at height `H`. -/
def clipVal (H t : ℝ) : ℝ := max (-H) (min H t)

/-- Clipping at a nonnegative height does not increase the absolute value. -/
private lemma abs_clipVal_le {H : ℝ} (hH : 0 ≤ H) (t : ℝ) : |clipVal H t| ≤ |t| := by
  unfold clipVal
  rcases abs_cases t with ⟨ht, _⟩ | ⟨ht, _⟩ <;> rw [ht, abs_le] <;> constructor <;>
    rcases max_cases (-H) (min H t) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases min_cases H t with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith

/-- Clipping at height `H ≥ |t|` leaves `t` unchanged. -/
private lemma clipVal_eq_self {H t : ℝ} (hH : |t| ≤ H) : clipVal H t = t := by
  rw [clipVal, min_eq_right (abs_le.mp hH).2, max_eq_right (abs_le.mp hH).1]

private lemma tendsto_clipVal (t : ℝ) : Tendsto (fun H : ℝ => clipVal H t) atTop (nhds t) :=
  tendsto_const_nhds.congr' <|
    (eventually_ge_atTop |t|).mono fun _ hH => (clipVal_eq_self hH).symm

private lemma aestronglyMeasurable_clipVal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → ℝ} (ha : AEStronglyMeasurable a P) (H : ℝ) :
    AEStronglyMeasurable (fun w => clipVal H (a w)) P :=
  (show Continuous (clipVal H) by unfold clipVal; fun_prop).comp_aestronglyMeasurable ha

/-- Arithmetic–geometric mean bound for a product of two nonnegative numbers by fourth powers. -/
private lemma mul_le_fourth_powers (x y : ℝ) : x * y ≤ (x ^ 4 + y ^ 4 + 2) / 4 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]

/-- Arithmetic–geometric mean bound for a product of four numbers by fourth powers. -/
private lemma mul_four_le_fourth_powers (x y z w : ℝ) :
    x * y * z * w ≤ (x ^ 4 + y ^ 4 + z ^ 4 + w ^ 4) / 4 := by
  nlinarith [sq_nonneg (x * y - z * w), sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (z ^ 2 - w ^ 2)]

/-- Endpoint clip removal in `L⁴(P)` by dominated convergence:
for any finite measure `P` and four measurable functions `a₀, a₁, a₂, a₃ : Ω → ℝ` with finite
fourth moments, and any `b₁, b₂ : Ω → ℝ` dominated by `|a₁|, |a₂|` (e.g. either unclipped or
interior-clipped by `clipVal D`), the endpoint-clipped 4-point and 2-point expectations converge
to the unclipped expectations as `H → ∞`, and `clipVal H` is odd. -/
theorem sec3_endpoint_clip_removal_L4
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (a₀ a₁ a₂ a₃ b₁ b₂ : Ω → ℝ)
    (ha₀ : AEStronglyMeasurable a₀ P) (ha₃ : AEStronglyMeasurable a₃ P)
    (hb₁ : AEStronglyMeasurable b₁ P) (hb₂ : AEStronglyMeasurable b₂ P)
    (hint₀ : Integrable (fun w => |a₀ w| ^ 4) P)
    (hint₁ : Integrable (fun w => |a₁ w| ^ 4) P)
    (hint₂ : Integrable (fun w => |a₂ w| ^ 4) P)
    (hint₃ : Integrable (fun w => |a₃ w| ^ 4) P)
    (hb₁_le : ∀ w, |b₁ w| ≤ |a₁ w|)
    (hb₂_le : ∀ w, |b₂ w| ≤ |a₂ w|) :
    (∀ H t : ℝ, 0 ≤ H → clipVal H (-t) = -clipVal H t) ∧
    Tendsto (fun H : ℝ => ∫ w : Ω, clipVal H (a₀ w) * b₁ w * b₂ w * clipVal H (a₃ w) ∂P)
      atTop (nhds (∫ w : Ω, a₀ w * b₁ w * b₂ w * a₃ w ∂P)) ∧
    Tendsto (fun H : ℝ => ∫ w : Ω, clipVal H (a₀ w) * b₁ w ∂P)
      atTop (nhds (∫ w : Ω, a₀ w * b₁ w ∂P)) ∧
    Tendsto (fun H : ℝ => ∫ w : Ω, b₂ w * clipVal H (a₃ w) ∂P)
      atTop (nhds (∫ w : Ω, b₂ w * a₃ w ∂P)) := by
  have hH0 : ∀ᶠ H : ℝ in atTop, 0 ≤ H := eventually_ge_atTop 0
  refine ⟨fun H t hH => ?_, ?_, ?_, ?_⟩
  · unfold clipVal
    rw [← neg_neg H, ← min_neg_neg, neg_neg, neg_neg, max_min_distrib_left, ← max_neg_neg]
    rw [max_eq_right (by linarith : -H ≤ H)]
  · refine tendsto_integral_filter_of_dominated_convergence
      (fun w => (|a₀ w| ^ 4 + |a₁ w| ^ 4 + |a₂ w| ^ 4 + |a₃ w| ^ 4) / 4)
      (Eventually.of_forall fun H => (((aestronglyMeasurable_clipVal ha₀ H).mul hb₁).mul hb₂).mul
        (aestronglyMeasurable_clipVal ha₃ H))
      (hH0.mono fun H hH => Eventually.of_forall fun w => ?_)
      ((((hint₀.add hint₁).add hint₂).add hint₃).div_const 4)
      (Eventually.of_forall fun w => (((tendsto_clipVal (a₀ w)).mul_const _).mul_const _).mul
        (tendsto_clipVal (a₃ w)))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    refine le_trans ?_ (mul_four_le_fourth_powers _ _ _ _)
    have h0 := abs_clipVal_le hH (a₀ w)
    have h3 := abs_clipVal_le hH (a₃ w)
    have h1 := hb₁_le w
    have h2 := hb₂_le w
    gcongr
  · refine tendsto_integral_filter_of_dominated_convergence
      (fun w => (|a₀ w| ^ 4 + |a₁ w| ^ 4 + 2) / 4)
      (Eventually.of_forall fun H => (aestronglyMeasurable_clipVal ha₀ H).mul hb₁)
      (hH0.mono fun H hH => Eventually.of_forall fun w => ?_)
      (((hint₀.add hint₁).add (integrable_const 2)).div_const 4)
      (Eventually.of_forall fun w => (tendsto_clipVal (a₀ w)).mul_const _)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_clipVal_le hH _) (hb₁_le w) (abs_nonneg _) (abs_nonneg _)).trans
      (mul_le_fourth_powers _ _)
  · refine tendsto_integral_filter_of_dominated_convergence
      (fun w => (|a₂ w| ^ 4 + |a₃ w| ^ 4 + 2) / 4)
      (Eventually.of_forall fun H => hb₂.mul (aestronglyMeasurable_clipVal ha₃ H))
      (hH0.mono fun H hH => Eventually.of_forall fun w => ?_)
      (((hint₂.add hint₃).add (integrable_const 2)).div_const 4)
      (Eventually.of_forall fun w => (tendsto_clipVal (a₃ w)).const_mul _)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hb₂_le w) (abs_clipVal_le hH _) (abs_nonneg _) (abs_nonneg _)).trans
      (mul_le_fourth_powers _ _)

/-- Single-field spectral gap `H ≥ M` derived from `FiniteIsolatedShells oddSpec oddMult M`
(Proposition 2.1(b)) and iterated half-space Klein–Gordon integration by parts (`ampKernel`):
the odd masses in `(m, M]` form a finite set `oddMasses`, and applying `ampKernel m oddMasses.toList`
to any smooth compactly supported test `g` annihilates every mass in `{m} ∪ oddMasses`, leaving
only spectral support in `[M, ∞)` and hence exponential decay `exp(-2 M d)` for all `d ≥ 0`. -/
theorem sec3_single_field_spectral_gap_from_odd_discrete
    (m M : ℝ) (hm : 0 < m) (hmM : m < M)
    (oddSpec : Set ℝ) (oddMult : ℝ → ℕ∞)
    (hodd_lower : ∀ lam ∈ oddSpec, m ≤ lam)
    (hfin_shells : FiniteIsolatedShells oddSpec oddMult M) :
    ∃ oddMasses : Finset ℝ,
      (∀ l, l ∈ oddMasses ↔ l ∈ oddSpec ∧ m < l ∧ l ≤ M) ∧
      ∀ (g : Vec3 → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ (μ_odd : Measure (ℝ × Vec2)),
        μ_odd { q : ℝ × Vec2 | q.1 ∉ oddSpec } = 0 →
        Integrable (fun q : ℝ × Vec2 =>
          ‖∫ x : Vec3, halfspaceExp (Real.sqrt (q.1 ^ 2 + normSq2 q.2)) q.2 x *
            (ampKernel m oddMasses.toList g x : ℂ)‖ ^ 2) μ_odd →
        ∀ d : ℝ, 0 ≤ d →
          (∫ q : ℝ × Vec2,
            Real.exp (-2 * d * Real.sqrt (q.1 ^ 2 + normSq2 q.2)) *
              ‖∫ x : Vec3, halfspaceExp (Real.sqrt (q.1 ^ 2 + normSq2 q.2)) q.2 x *
                (ampKernel m oddMasses.toList g x : ℂ)‖ ^ 2 ∂μ_odd) ≤
          Real.exp (-2 * M * d) *
            ∫ q : ℝ × Vec2,
              ‖∫ x : Vec3, halfspaceExp (Real.sqrt (q.1 ^ 2 + normSq2 q.2)) q.2 x *
                (ampKernel m oddMasses.toList g x : ℂ)‖ ^ 2 ∂μ_odd := by
  -- the strict ordering `m < M` is not needed: the shell set is empty otherwise
  have _ := hmM
  have hfin : (oddSpec ∩ Set.Ioc m M).Finite :=
    hfin_shells.1.subset fun x hx => ⟨hx.1, hx.2.2⟩
  have hmem : ∀ l, l ∈ hfin.toFinset ↔ l ∈ oddSpec ∩ Set.Ioc m M := fun _ => hfin.mem_toFinset
  refine ⟨hfin.toFinset, fun l => hmem l, ?_⟩
  intro g hg hgs μ_odd hsupp hint d hd
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun q => by positivity)
    (hint.const_mul _) ?_
  have hae : ∀ᵐ q ∂μ_odd, q.1 ∈ oddSpec := by rw [ae_iff]; exact hsupp
  filter_upwards [hae] with q hq
  have hmq : m ≤ q.1 := hodd_lower _ hq
  have hp0 : 0 ≤ normSq2 q.2 := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  rcases le_or_gt q.1 M with hqM | hqM
  · have hdisp : Real.sqrt (q.1 ^ 2 + normSq2 q.2) ^ 2 - normSq2 q.2 = q.1 ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have hzero := (sec3_ampKernel_halfspace_ibp_iterated m _ q.1 q.2 hdisp hm
      hfin.toFinset.toList (fun l hl => ((hmem l).mp (Finset.mem_toList.mp hl)).2.1) g hg hgs).2
      (hmq.eq_or_lt.imp Eq.symm fun hlt =>
        Finset.mem_toList.mpr ((hmem _).mpr ⟨hq, hlt, hqM⟩))
    simp only [hzero, norm_zero, zero_pow two_ne_zero, mul_zero, le_refl]
  · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    have hle : M ≤ Real.sqrt (q.1 ^ 2 + normSq2 q.2) :=
      hqM.le.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right hp0))
    nlinarith [mul_le_mul_of_nonneg_left hle hd]

section Forms

variable {ι : Type*} [Fintype ι]

/-- A real symmetric matrix moves across the dot product. -/
private lemma dotProduct_mulVec_comm_of_isHermitian {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (x y : ι → ℝ) : x ⬝ᵥ (S *ᵥ y) = (S *ᵥ x) ⬝ᵥ y := by
  have hSt : Sᵀ = S := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSt]

/-- Cauchy–Schwarz for the vacuum-subtracted symmetric form `x ⬝ᵥ S *ᵥ y - (ψ ⬝ᵥ x) * (ψ ⬝ᵥ y)`:
nonnegativity along `t • x + y` together with the diagonal bounds by `e` controls the off-diagonal
value by the geometric mean. -/
private lemma abs_vacuum_subtracted_form_le {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (ψ x y : ι → ℝ) {e : ℝ} (he : 0 ≤ e)
    (hnonneg : ∀ t : ℝ, 0 ≤ (t • x + y) ⬝ᵥ (S *ᵥ (t • x + y)) - (ψ ⬝ᵥ (t • x + y)) ^ 2)
    (hx : x ⬝ᵥ (S *ᵥ x) - (ψ ⬝ᵥ x) ^ 2 ≤ (x ⬝ᵥ x) * e)
    (hy : y ⬝ᵥ (S *ᵥ y) - (ψ ⬝ᵥ y) ^ 2 ≤ (y ⬝ᵥ y) * e) :
    |x ⬝ᵥ (S *ᵥ y) - (ψ ⬝ᵥ x) * (ψ ⬝ᵥ y)| ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) * e := by
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hyy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hsymm : y ⬝ᵥ (S *ᵥ x) = x ⬝ᵥ (S *ᵥ y) := by
    rw [dotProduct_mulVec_comm_of_isHermitian hS, dotProduct_comm]
  have hdisc := discrim_le_zero (a := x ⬝ᵥ (S *ᵥ x) - (ψ ⬝ᵥ x) ^ 2)
    (b := 2 * (x ⬝ᵥ (S *ᵥ y) - (ψ ⬝ᵥ x) * (ψ ⬝ᵥ y)))
    (c := y ⬝ᵥ (S *ᵥ y) - (ψ ⬝ᵥ y) ^ 2) fun t => by
      have h := hnonneg t
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm] at h
      linarith
  have hy0 : 0 ≤ y ⬝ᵥ (S *ᵥ y) - (ψ ⬝ᵥ y) ^ 2 := by simpa using hnonneg 0
  have hmul := mul_le_mul hx hy hy0 (mul_nonneg hxx he)
  rw [discrim] at hdisc
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hxx, Real.sq_sqrt hyy]
  nlinarith

end Forms

/-- The slice transfer matrix is real symmetric. -/
private lemma torusZTransfer_isHermitian (nx ny : ℕ) (β : ℝ) :
    (torusZTransfer nx ny β).IsHermitian := by
  have hsum : torusParityBlock nx ny β 1 + torusParityBlock nx ny β (-1) =
      torusZTransfer nx ny β := by
    rw [torusParityBlock, torusParityBlock, ← mul_add, ← smul_add, one_smul, neg_one_smul,
      add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℝ (1 : Matrix _ _ ℝ), smul_smul]
    norm_num
  rw [← hsum]
  exact (torusParityBlock_isHermitian nx ny β 1).add (torusParityBlock_isHermitian nx ny β (-1))

/-- Powers of the normalized slice transfer matrix are real symmetric. -/
private lemma normalized_transfer_pow_isHermitian (nx ny : ℕ) (β lam : ℝ) (k : ℕ) :
    ((lam⁻¹ • torusZTransfer nx ny β) ^ k).IsHermitian := by
  refine Matrix.IsHermitian.pow ?_ k
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
    (torusZTransfer_isHermitian nx ny β).eq]

/-- The squared length of a propagated slice vector is a reflected correlation at twice the depth. -/
private lemma propagated_dotProduct_self (nx ny l : ℕ) (β : ℝ)
    (u : ((Fin nx × Fin ny) → Bool) → ℝ) :
    (((torusLamTop nx ny β)⁻¹ • torusZTransfer nx ny β) ^ l *ᵥ u) ⬝ᵥ
        (((torusLamTop nx ny β)⁻¹ • torusZTransfer nx ny β) ^ l *ᵥ u) =
      torusReflectedCorr nx ny (2 * l) β u := by
  rw [← dotProduct_mulVec_comm_of_isHermitian
    (normalized_transfer_pow_isHermitian nx ny β _ l), Matrix.mulVec_mulVec, ← pow_add,
    ← two_mul, torusReflectedCorr]

/-- With a nonvacuum gap above `i₀`, the top even eigenvalue is attained at exactly one index. -/
private lemma exists_unique_top_even_index
    (nx ny R_nat : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ)
    (i₀ : TorusSpecIdx nx ny β)
    (hnonvac_gap : ∀ i, i ≠ i₀ → γ ≤ torusSpecEnergy R_nat nx ny β i) :
    ∃ a, (Finset.univ.filter fun i => torusEvenEig nx ny β i = torusLamTop nx ny β) = {a} := by
  have hlam : 0 < torusLamTop nx ny β :=
    (sec2_torusIsingZ_concrete_parity_spectrum nx ny hnx hny β hβ).1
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

/-- Concrete finite-torus Markov slab composition on `torusZTransfer`:
for positive lattice sizes `nx, ny, R_nat ≥ 1`, `β > 0`, `γ > 0`, and nonvacuum spectral gap `γ`
(whose even-sector gap is automatically doubled to `2γ` via `sec2_torus_even_gap_doubling`):
let `T := (torusLamTop nx ny β)⁻¹ • torusZTransfer nx ny β` and let `ψ₀` be the normalized Perron
ground-state eigenvector of `torusParityBlock nx ny β 1` at `i₀`. Then:
1. (No middle cut) For any slice vectors `u_L, u_R`, propagation depths `l₁, l₃ : ℕ`, and bounded
   interior slab operator `B_int` with `|x ⬝ᵥ (B_int *ᵥ y)| ≤ M_int * √(x ⬝ᵥ x) * √(y ⬝ᵥ y)`:
   `|(T ^ l₁ *ᵥ u_L) ⬝ᵥ (B_int *ᵥ (T ^ l₃ *ᵥ u_R))| ≤ M_int * √(torusReflectedCorr nx ny (2 * l₁) β u_L) * √(torusReflectedCorr nx ny (2 * l₃) β u_R)`.
2. (Middle cut) For any two spin-even slice vectors `w_L, w_R` (in particular, `w_L = B₁ *ᵥ (T ^ l₁ *ᵥ u_L)`
   and `w_R = B₂ *ᵥ (T ^ l₃ *ᵥ u_R)` with `B₁, B₂` bounded by `M₁, M₂`) and middle gap `l₂ : ℕ`:
   `|w_L ⬝ᵥ (T ^ l₂ *ᵥ w_R) - (ψ₀ ⬝ᵥ w_L) * (ψ₀ ⬝ᵥ w_R)| ≤ √(w_L ⬝ᵥ w_L) * √(w_R ⬝ᵥ w_R) * Real.exp (-2 * γ * ((l₂ : ℝ) / (R_nat : ℝ)))`. -/
theorem sec3_stationary_chain_slab_composition
    (nx ny R_nat : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (hR : 1 ≤ R_nat)
    (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ)
    (i₀ : TorusSpecIdx nx ny β)
    (hi₀_ev : torusSpecParity i₀ = .even)
    (hi₀_en : torusSpecEnergy R_nat nx ny β i₀ = 0)
    (hnonvac_gap : ∀ i, i ≠ i₀ → γ ≤ torusSpecEnergy R_nat nx ny β i) :
    let T : Matrix ((Fin nx × Fin ny) → Bool) ((Fin nx × Fin ny) → Bool) ℝ :=
      (torusLamTop nx ny β)⁻¹ • torusZTransfer nx ny β
    (∀ (u_L u_R : ((Fin nx × Fin ny) → Bool) → ℝ) (l₁ l₃ : ℕ)
      (B_int : Matrix ((Fin nx × Fin ny) → Bool) ((Fin nx × Fin ny) → Bool) ℝ) (M_int : ℝ),
      0 ≤ M_int →
      (∀ x y, |x ⬝ᵥ (B_int *ᵥ y)| ≤ M_int * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y)) →
      |(T ^ l₁ *ᵥ u_L) ⬝ᵥ (B_int *ᵥ (T ^ l₃ *ᵥ u_R))| ≤
        M_int * Real.sqrt (torusReflectedCorr nx ny (2 * l₁) β u_L) *
          Real.sqrt (torusReflectedCorr nx ny (2 * l₃) β u_R)) ∧
    (∃ ψ₀ : ((Fin nx × Fin ny) → Bool) → ℝ,
      (∀ w_L w_R : ((Fin nx × Fin ny) → Bool) → ℝ,
        (∀ σ, w_L (fun p => !σ p) = w_L σ) → (∀ σ, w_R (fun p => !σ p) = w_R σ) →
        ∀ l₂ : ℕ,
          |w_L ⬝ᵥ (T ^ l₂ *ᵥ w_R) - (ψ₀ ⬝ᵥ w_L) * (ψ₀ ⬝ᵥ w_R)| ≤
            Real.sqrt (w_L ⬝ᵥ w_L) * Real.sqrt (w_R ⬝ᵥ w_R) *
              Real.exp (-2 * γ * ((l₂ : ℝ) / (R_nat : ℝ)))) ∧
      (∀ w : ((Fin nx × Fin ny) → Bool) → ℝ,
        (∀ σ, w (fun p => !σ p) = w σ) → (ψ₀ ⬝ᵥ w) ^ 2 = torusVacInnerSq nx ny β w)) := by
  intro T
  refine ⟨fun u_L u_R l₁ l₃ B_int M_int _ hB => ?_, ?_⟩
  · have h := hB (T ^ l₁ *ᵥ u_L) (T ^ l₃ *ᵥ u_R)
    rwa [propagated_dotProduct_self, propagated_dotProduct_self] at h
  have heven_gap := sec2_torus_even_gap_doubling nx ny R_nat hnx hny hR β γ hβ hγ i₀ hi₀_ev
    hi₀_en hnonvac_gap
  have hdecay := fun F hF => (sec2_torus_even_row_reflected_decay nx ny R_nat hnx hny hR β γ hβ hγ
    i₀ hi₀_ev hi₀_en heven_gap F hF).2
  obtain ⟨a, ha⟩ := exists_unique_top_even_index nx ny R_nat hnx hny β γ hβ hγ i₀ hnonvac_gap
  let ψ₀ : ((Fin nx × Fin ny) → Bool) → ℝ := fun σ =>
    (torusParityBlock_isHermitian nx ny β 1).eigenvectorBasis a σ
  have hvac : ∀ w, torusVacInnerSq nx ny β w = (ψ₀ ⬝ᵥ w) ^ 2 := fun w => by
    rw [torusVacInnerSq, ha, Finset.sum_singleton]
  refine ⟨ψ₀, fun w_L w_R hL hR' l₂ => ?_, fun w _ => (hvac w).symm⟩
  refine abs_vacuum_subtracted_form_le (normalized_transfer_pow_isHermitian nx ny β _ l₂) ψ₀
    w_L w_R (Real.exp_pos _).le (fun t => ?_) ?_ ?_
  · rw [← hvac]
    exact (hdecay (t • w_L + w_R) (fun σ => by
      simp only [Pi.add_apply, Pi.smul_apply, hL, hR']) l₂).2.1
  · rw [← hvac]
    exact (hdecay w_L hL l₂).2.2
  · rw [← hvac]
    exact (hdecay w_R hR' l₂).2.2

end
end IsingNontrivialScattering
