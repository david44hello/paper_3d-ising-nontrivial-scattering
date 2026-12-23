-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators
open Filter Topology Matrix

/-! ### Section 2.2: Odd Projected Spatial Sampling, Gram & Heat Comparison -/

/-- If an involutive linear isometry `J` (spin reversal) commutes with a linear conditioning map
`C`, then the odd projection `P_odd x = (1/2) • (x - J x)` is an idempotent non-expansive
projection into the `-1` eigenspace of `J` that commutes with `C`. -/
theorem sec2_odd_projection_commutes_conditioning
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J C : H →ₗ[ℝ] H)
    (hJ_invol : ∀ x, J (J x) = x)
    (hJ_norm : ∀ x, ‖J x‖ = ‖x‖)
    (hcomm : ∀ x, C (J x) = J (C x)) :
    let P_odd : H →ₗ[ℝ] H := ((1 / 2 : ℝ) • (LinearMap.id - J))
    (∀ x, P_odd (P_odd x) = P_odd x) ∧
    (∀ x, J (P_odd x) = - P_odd x) ∧
    (∀ x, C (P_odd x) = P_odd (C x)) ∧
    (∀ x y, ‖P_odd x - P_odd y‖ ≤ ‖x - y‖) := by
  intro P_odd
  have hP : ∀ x, P_odd x = (1 / 2 : ℝ) • (x - J x) := fun x => rfl
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · simp only [hP, map_smul, map_sub, hJ_invol]
    module
  · simp only [hP, map_smul, map_sub, hJ_invol]
    module
  · simp only [hP, map_smul, map_sub, hcomm]
  · have hsplit : P_odd x - P_odd y = (1 / 2 : ℝ) • ((x - y) - J (x - y)) := by
      rw [← map_sub, hP]
    have htri : ‖(x - y) - J (x - y)‖ ≤ ‖x - y‖ + ‖x - y‖ :=
      (norm_sub_le _ _).trans_eq (by rw [hJ_norm])
    rw [hsplit, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith

/-- The real trace of a complex matrix `G` whose difference from the identity is Hermitian is at
most its size plus the sum of the absolute eigenvalues of `G - 1`. -/
private lemma re_trace_le_card_add_sum_abs_eigenvalues
    {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) (hHerm : (G - 1).IsHermitian) :
    (G.trace).re ≤ (N : ℝ) + ∑ i : Fin N, |hHerm.eigenvalues i| := by
  have htrace : ((G - 1).trace).re = ∑ i : Fin N, hHerm.eigenvalues i := by
    rw [hHerm.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  have hsub : ((G - 1).trace).re = (G.trace).re - (N : ℝ) := by
    simp [Matrix.trace_sub, Matrix.trace_one]
  have habs : ∑ i : Fin N, hHerm.eigenvalues i ≤ ∑ i : Fin N, |hHerm.eigenvalues i| :=
    Finset.sum_le_sum fun i _ => le_abs_self _
  linarith

/-- Uniform Gram-and-heat trace comparison on the finite-volume odd subspace:
given `N` finite-volume odd vectors stored as columns of `A : Matrix (Fin M) (Fin N) ℂ`,
if the translated heat trace `Re(tr D)` is within `ε₂ * N` of `α * N` (`α > β ≥ 0`) and
the Gram trace-norm error `∑ |λ_i(G - I)|` is at most `ε₁ * N`, then the exact inequality
of the odd sampling bound holds with constant
`c = α - β - ε₂ - (1 + β) * ε₁`. -/
theorem sec2_gram_heat_trace_comparison
    {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℂ)
    (μ : Fin M → ℝ) (α β ε₁ ε₂ c : ℝ)
    (hβ_nonneg : 0 ≤ β)
    (hε₁_nonneg : 0 ≤ ε₁)
    (hε₂_nonneg : 0 ≤ ε₂)
    (hc_le : c ≤ α - β - ε₂ - (1 + β) * ε₁)
    (hheat_lb : (α - ε₂) * (N : ℝ) ≤ ((A.conjTranspose * Matrix.diagonal (fun k => (μ k : ℂ)) * A).trace).re)
    (hgram_err :
      let G := A.conjTranspose * A
      have hHerm : (G - 1).IsHermitian := (Matrix.isHermitian_conjTranspose_mul_self A).sub Matrix.isHermitian_one
      ∑ i : Fin N, |hHerm.eigenvalues i| ≤ ε₁ * (N : ℝ)) :
    let G := A.conjTranspose * A
    let D := A.conjTranspose * Matrix.diagonal (fun k => (μ k : ℂ)) * A
    have hHerm : (G - 1).IsHermitian := (Matrix.isHermitian_conjTranspose_mul_self A).sub Matrix.isHermitian_one
    c * (N : ℝ) ≤ (D.trace).re - β * (G.trace).re - ∑ i : Fin N, |hHerm.eigenvalues i| := by
  -- The comparison holds without the sign conditions on the two error rates.
  have _ := And.intro hε₁_nonneg hε₂_nonneg
  intro G D hHerm
  have hgram : ∑ i : Fin N, |hHerm.eigenvalues i| ≤ ε₁ * (N : ℝ) := hgram_err
  have hheat : (α - ε₂) * (N : ℝ) ≤ (D.trace).re := hheat_lb
  have htrace := mul_le_mul_of_nonneg_left
    (re_trace_le_card_add_sum_abs_eigenvalues G hHerm) hβ_nonneg
  have hgram' := mul_le_mul_of_nonneg_left hgram (by linarith : (0 : ℝ) ≤ 1 + β)
  have hc := mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg (α := ℝ) N)
  linarith

/-- Finite-volume odd modes of energy at most `y`, indexed injectively by `Fin M`, are counted by
`oddCountFin`. -/
private lemma card_low_modes_le_oddCountFin
    {κ : Type} [Fintype κ] (parity : κ → SpinParity) (energy : κ → ℝ) (y : ℝ)
    {M : ℕ} (emb : Fin M ↪ { i : κ // parity i = .odd }) :
    (Finset.univ.filter fun k : Fin M => energy (emb k).1 ≤ y).card ≤
      oddCountFin parity energy y := by
  refine Finset.card_le_card_of_injOn (fun k => (emb k).1) (fun k hk => ?_)
    (fun k _ l _ hkl => emb.injective (Subtype.ext hkl))
  have hlow : energy (emb k).1 ≤ y := by simpa using hk
  simpa using And.intro (emb k).2 hlow

/-- Full derivation of the odd sampling bound from continuum odd-packet heat
lower bounds and uniform finite-volume Gram/heat approximation on the odd subspace. -/
theorem sec2_odd_sampling_gram_from_packets
    (m : ℝ) (hm : 0 < m)
    (oddSpec : Set ℝ) (oddMult : ℝ → ℕ∞)
    (ι : ℝ → ℕ → Type)
    (instFintype : ∀ R j, Fintype (ι R j))
    (instDecEq : ∀ R j, DecidableEq (ι R j))
    (parity : ∀ R j, ι R j → SpinParity)
    (energy : ∀ R j, ι R j → ℝ)
    (hpackets : ∀ b y : ℝ, m ≤ b → b < y → y < 3 * m → ¬ FiniteIsolatedShells oddSpec oddMult b →
      ∃ t α β ε₁ ε₂ : ℝ, 0 < t ∧ 0 ≤ β ∧ β < α ∧ 0 ≤ ε₁ ∧ 0 ≤ ε₂ ∧
        0 < α - β - ε₂ - (1 + β) * ε₁ ∧
        (∀ E : ℝ, y < E → Real.exp (-t * E) ≤ β) ∧
        ∀ n : ℕ, 1 ≤ n → ∃ J : ℕ, ∀ j ≥ J, ∃ R₁ : ℝ, ∀ R ≥ R₁,
          ∃ (M : ℕ) (emb : Fin M ↪ { i : ι R j // parity R j i = .odd })
            (A : Matrix (Fin M) (Fin (n * 4 ^ j)) ℂ),
            (∀ k : Fin M, 0 ≤ energy R j (emb k).1) ∧
            let μ : Fin M → ℝ := fun k => Real.exp (-t * energy R j (emb k).1)
            let G := A.conjTranspose * A
            let D := A.conjTranspose * Matrix.diagonal (fun k => (μ k : ℂ)) * A
            have hHerm : (G - 1).IsHermitian := (Matrix.isHermitian_conjTranspose_mul_self A).sub Matrix.isHermitian_one
            (α - ε₂) * ((n * 4 ^ j : ℕ) : ℝ) ≤ (D.trace).re ∧
            ∑ i : Fin (n * 4 ^ j), |hHerm.eigenvalues i| ≤ ε₁ * ((n * 4 ^ j : ℕ) : ℝ)) :
    ∀ b y : ℝ, m ≤ b → b < y → y < 3 * m → ¬ FiniteIsolatedShells oddSpec oddMult b →
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∃ J : ℕ, ∀ j ≥ J, ∃ R₁ : ℝ, ∀ R ≥ R₁,
        ∃ (M : ℕ) (A : Matrix (Fin M) (Fin (n * 4 ^ j)) ℂ) (L : Finset (Fin M)) (μ : Fin M → ℝ) (β : ℝ),
          (∀ k, 0 ≤ μ k) ∧ (∀ k, μ k ≤ 1) ∧ (∀ k, k ∉ L → μ k ≤ β) ∧ 0 ≤ β ∧
          (L.card : ℝ) ≤ (@oddCountFin (ι R j) (instFintype R j) (parity R j) (energy R j) y : ℝ) ∧
          let G := A.conjTranspose * A
          let D := A.conjTranspose * Matrix.diagonal (fun k => (μ k : ℂ)) * A
          have hHerm : (G - 1).IsHermitian := (Matrix.isHermitian_conjTranspose_mul_self A).sub Matrix.isHermitian_one
          c * ((n * 4 ^ j : ℕ) : ℝ) ≤ (D.trace).re - β * (G.trace).re - ∑ i : Fin (n * 4 ^ j), |hHerm.eigenvalues i| := by
  -- Positivity of the mass and decidable equality of the mode labels are not needed.
  have _ := hm
  have _ := instDecEq
  intro b y hmb hby hy3m hnot
  obtain ⟨t, α, β, ε₁, ε₂, ht, hβ, _, hε₁, hε₂, hgap, hcut, hfin⟩ := hpackets b y hmb hby hy3m hnot
  refine ⟨α - β - ε₂ - (1 + β) * ε₁, hgap, fun n hn => ?_⟩
  obtain ⟨J, hJ⟩ := hfin n hn
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨R₁, hR₁⟩ := hJ j hj
  refine ⟨R₁, fun R hR => ?_⟩
  obtain ⟨M, emb, A, henergy, hheat, hgram⟩ := hR₁ R hR
  let := instFintype R j
  refine ⟨M, A, Finset.univ.filter fun k : Fin M => energy R j (emb k).1 ≤ y,
    fun k => Real.exp (-t * energy R j (emb k).1), β,
    fun k => Real.exp_nonneg _, fun k => ?_, fun k hk => ?_, hβ,
    Nat.cast_le.mpr (card_low_modes_le_oddCountFin (parity R j) (energy R j) y emb),
    sec2_gram_heat_trace_comparison A _ α β ε₁ ε₂ _ hβ hε₁ hε₂ le_rfl hheat hgram⟩
  · exact Real.exp_le_one_iff.mpr (by nlinarith [henergy k])
  · exact hcut _ (by simpa using hk)

end
end IsingNontrivialScattering
