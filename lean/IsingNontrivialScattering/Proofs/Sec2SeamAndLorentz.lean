-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators
open Matrix

/-! ### Sections 2.1–2.2: Lorentz Energy-to-Mass Gap Transfer & Rotated-Seam PosDef Spectral Form -/

/-- Explicit 2+1D Lorentz boost of `(E, P)` to its rest frame `(μ, (0, 0))`:
if `S ⊆ ℝ × Vec2` is closed under Lorentz boosts mapping any timelike `(E, P) ∈ S`
(`0 < E`, `normSq2 P < E ^ 2`) to `(Real.sqrt (E ^ 2 - normSq2 P), (0, 0))`, and every
`(E, P) ∈ S` satisfies `2 * γ ≤ E`, then every timelike `(E, P) ∈ S` has invariant mass
`Real.sqrt (E ^ 2 - normSq2 P) ≥ 2 * γ`. -/
theorem sec2_lorentz_energy_gap_to_mass_gap
    (S : Set (ℝ × Vec2)) (γ : ℝ)
    (hE_lb : ∀ q ∈ S, 2 * γ ≤ q.1)
    (hboost : ∀ q ∈ S, 0 < q.1 → normSq2 q.2 < q.1 ^ 2 →
      (Real.sqrt (q.1 ^ 2 - normSq2 q.2), ((0 : ℝ), (0 : ℝ))) ∈ S) :
    ∀ q ∈ S, 0 < q.1 → normSq2 q.2 < q.1 ^ 2 →
      2 * γ ≤ Real.sqrt (q.1 ^ 2 - normSq2 q.2) := by
  intro q hq hE htimelike
  exact hE_lb _ (hboost q hq hE htimelike)

/-- Polar decomposition of a planar vector: `P = r u` with `u` on the unit circle, `0 ≤ r`,
and `r ^ 2 = normSq2 P` (for `P = 0` the direction is taken to be `(1, 0)`). -/
private theorem exists_unit_polar2 (P : Vec2) :
    ∃ (u : Vec2) (r : ℝ), onUnitCircle u ∧ 0 ≤ r ∧ r ^ 2 = normSq2 P ∧
      P.1 = r * u.1 ∧ P.2 = r * u.2 := by
  have hnonneg : 0 ≤ normSq2 P := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hsq : norm2 P ^ 2 = normSq2 P := Real.sq_sqrt hnonneg
  rcases hnonneg.eq_or_lt with hzero | hpos
  · have hsum : P.1 * P.1 + P.2 * P.2 = 0 := hzero.symm
    have hP1 : P.1 = 0 := by nlinarith [mul_self_nonneg P.1, mul_self_nonneg P.2]
    have hP2 : P.2 = 0 := by nlinarith [mul_self_nonneg P.1, mul_self_nonneg P.2]
    exact ⟨(1, 0), 0, by simp [onUnitCircle, normSq2, dot2], le_rfl, by simp [← hzero],
      by simp [hP1], by simp [hP2]⟩
  · have hr : 0 < norm2 P := Real.sqrt_pos.mpr hpos
    refine ⟨smul2 (norm2 P)⁻¹ P, norm2 P, ?_, hr.le, hsq, ?_, ?_⟩
    · have hsum : norm2 P ^ 2 = P.1 * P.1 + P.2 * P.2 := hsq
      change (norm2 P)⁻¹ * P.1 * ((norm2 P)⁻¹ * P.1) + (norm2 P)⁻¹ * P.2 * ((norm2 P)⁻¹ * P.2) = 1
      field_simp
      linarith
    · simp [smul2, hr.ne']
    · simp [smul2, hr.ne']

/-- Exact 2+1D Lorentz boost formula in rapidity `η` along a unit spatial vector `u`:
for `0 < E` and `normSq2 P < E ^ 2`, choosing `u = smul2 (norm2 P)⁻¹ P` (when `P ≠ 0`) and
`cosh η = E / μ`, `sinh η = norm2 P / μ` (`μ = Real.sqrt (E ^ 2 - normSq2 P)`) gives an explicit
proper orthochronous boost (`cosh² η - sinh² η = 1`) carrying `(E, P)` to `(μ, (0, 0))`. -/
theorem sec2_explicit_boost_to_rest_frame
    (E : ℝ) (P : Vec2) (hE : 0 < E) (htimelike : normSq2 P < E ^ 2) :
    let μ := Real.sqrt (E ^ 2 - normSq2 P)
    ∃ (c s : ℝ) (u : Vec2),
      0 < μ ∧ 1 ≤ c ∧ 0 ≤ s ∧ c ^ 2 - s ^ 2 = 1 ∧ onUnitCircle u ∧
      c * E - s * dot2 u P = μ ∧
      sub2 P (smul2 (dot2 u P) u) = (0, 0) ∧
      c * dot2 u P - s * E = 0 := by
  intro μ
  obtain ⟨u, r, hu, hr, hrsq, hP1, hP2⟩ := exists_unit_polar2 P
  have hgap : 0 < E ^ 2 - normSq2 P := sub_pos.mpr htimelike
  have hμ : 0 < μ := Real.sqrt_pos.mpr hgap
  have hμsq : μ ^ 2 = E ^ 2 - r ^ 2 := by rw [hrsq]; exact Real.sq_sqrt hgap.le
  have hunit : u.1 * u.1 + u.2 * u.2 = 1 := hu
  have hdot : dot2 u P = r := by
    unfold dot2
    rw [hP1, hP2]
    linear_combination r * hunit
  have hμE : μ ≤ E := by nlinarith [sq_nonneg r]
  refine ⟨E / μ, r / μ, u, hμ, (one_le_div hμ).mpr hμE, div_nonneg hr hμ.le, ?_, hu, ?_, ?_, ?_⟩
  · field_simp
    linarith
  · rw [hdot]
    field_simp
    linarith
  · rw [hdot]
    ext
    · simp [sub2, smul2, hP1]
    · simp [sub2, smul2, hP2]
  · rw [hdot]
    ring

/-- Congruence of a positive-definite matrix by a strictly positive diagonal weight is
positive-definite. -/
private theorem posDef_diagonal_congruence {N : ℕ}
    (K : Matrix (Fin N) (Fin N) ℝ) (hK : K.PosDef) (d : Fin N → ℝ) (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d * K * Matrix.diagonal d).PosDef := by
  have hinj : Function.Injective (Matrix.diagonal d).mulVec := by
    intro x y hxy
    funext i
    have hi := congrFun hxy i
    simp only [mulVec_diagonal] at hi
    exact mul_left_cancel₀ (hd i).ne' hi
  have hcongr := hK.conjTranspose_mul_mul_same hinj
  rwa [diagonal_conjTranspose, star_trivial] at hcongr

/-- The trace of a power of a real symmetric matrix is the corresponding power sum of its
eigenvalues. -/
private theorem trace_pow_eq_sum_eigenvalues_pow {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (s : ℕ) :
    (A ^ s).trace = ∑ i, hA.eigenvalues i ^ s := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, diagonal_pow, trace_diagonal]
  rfl

/-- Factoring a nonzero distinguished entry out of a finite power sum. -/
private theorem sum_pow_eq_top_mul_one_add {N : ℕ} (ev : Fin N → ℝ) (i₀ : Fin N)
    (h₀ : ev i₀ ≠ 0) (s : ℕ) :
    ∑ i, ev i ^ s =
      ev i₀ ^ s * (1 + ∑ k : { i : Fin N // i ≠ i₀ }, (ev k.1 / ev i₀) ^ s) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => ev i ^ s) i₀, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero s h₀)]

/-- Section 2.2 rotated-seam transfer matrix spectral representation (`Section 2.2`):
let `K : Matrix (Fin N) (Fin N) ℝ` (`0 < N`) be real symmetric positive-definite (`K.PosDef`)
and let `d : Fin N → ℝ` be a strictly positive diagonal row weight (`∀ i, 0 < d i`, encoding
intra-row interactions including arbitrary reversed-sign bonds on a spatial seam).
Then the positive diagonal congruence `T := Matrix.diagonal d * K * Matrix.diagonal d` is real
symmetric positive-definite, has a strictly positive maximum eigenvalue `Λ₁ > 0`, and there exist
`i₀ : Fin N` and `μ : { i : Fin N // i ≠ i₀ } → ℝ` with `∀ k, 0 ≤ μ k ∧ μ k ≤ 1` such that for
EVERY `s : ℕ`,
  `(T ^ s).trace = Λ₁ ^ s * (1 + ∑ k : { i : Fin N // i ≠ i₀ }, (μ k) ^ s)`. -/
theorem sec2_rotated_seam_posdef_spectral
    {N : ℕ} [NeZero N]
    (K : Matrix (Fin N) (Fin N) ℝ) (hK : K.PosDef)
    (d : Fin N → ℝ) (hd : ∀ i, 0 < d i) :
    let T : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal d * K * Matrix.diagonal d
    T.PosDef ∧
    ∃ (Λ₁ : ℝ) (i₀ : Fin N) (μ : { i : Fin N // i ≠ i₀ } → ℝ),
      0 < Λ₁ ∧ (∀ k, 0 ≤ μ k ∧ μ k ≤ 1) ∧
      ∀ s : ℕ, (T ^ s).trace = Λ₁ ^ s * (1 + ∑ k : { i : Fin N // i ≠ i₀ }, (μ k) ^ s) := by
  intro T
  have hT : T.PosDef := posDef_diagonal_congruence K hK d hd
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ hT.1.eigenvalues Finset.univ_nonempty
  have hpos : 0 < hT.1.eigenvalues i₀ := hT.eigenvalues_pos i₀
  refine ⟨hT, hT.1.eigenvalues i₀, i₀,
    fun k => hT.1.eigenvalues k.1 / hT.1.eigenvalues i₀, hpos, fun k => ⟨?_, ?_⟩, fun s => ?_⟩
  · exact div_nonneg (hT.eigenvalues_pos k.1).le hpos.le
  · exact (div_le_one hpos).mpr (hmax k.1 (Finset.mem_univ _))
  · rw [trace_pow_eq_sum_eigenvalues_pow hT.1 s]
    exact sum_pow_eq_top_mul_one_add _ i₀ hpos.ne' s

end
end IsingNontrivialScattering
