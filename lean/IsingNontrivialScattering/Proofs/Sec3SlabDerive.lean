-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open MeasureTheory

/-! ### Section 3: Lemma 3.1 (`lem_productgap`) Slab-Cut & Odd-Clipping Derivation

Formalizes the clipping, pairing, and 8-case assembly of Lemma 3.1
(Section 3) given the two active-cut clipped slab estimates, proving the
axis gap bound for `|ursell4 P (a k x)|` from:
1. Crossing-pairing & small-middle-gap elimination (`sec3_crossing_and_small_middle_pairings`):
   for ordered projections `t₀ ≤ t₁ ≤ t₂ ≤ t₃` with gaps `g₁, g₂, g₃` and 2-point covariance decay
   `C₂ exp(-M |tᵢ - tⱼ|)`, both crossing pairings decay as `exp(-M(g₁ + 2 g₂ + g₃))` and the
   direct pairing for `g₂ ≤ 4` absorbs `2γ g₂ ≤ 8m`;
2. Odd-clipping & sub-Gaussian `O(exp(-c D²))` tail bounds from Zenodo 25438636 Eq. (5.1) `L^{2q}`
   moment bounds `‖X‖_{2q} ≤ C₀ √(2q)` (`sec3_oddClip_props`, `sec3_subgaussian_clip_tail_L4`,
   `sec3_subgaussian_clip_tail_L2`, `sec3_clip_telescoping_error`, `sec3_clip_tail_le_gap_exp`),
   along with elementary Bochner Cauchy–Schwarz, 4-factor Hölder, and the real integral bilinear
   bound `|E[u f v]| ≤ M_f ‖u‖₂ ‖v‖₂` (`sec3_stationary_slab_bilinear_bound`, not itself deriving
   the active-cut propagation estimates);
3. All 8 slab-cut cases (`g₁, g₂, g₃` each `≤ 4` vs `> 4`) assembled into the uniform-in-`γ`
   four-point Ursell bound (`sec3_eight_slab_cases_assembly`) and lifted via a 5-comparator
   sorting network to the exact axis gap bound for
   `|ursell4 P (a k x)|` (`sec3_derive_axis_gamma_bound`).

In this file the lattice-cylinder row-chain transfer / continuum passage (Zenodo 25438636 Lemma 4.2 & Theorem 2.1,
single-field `e^{-M(gᵢ - 4)}` propagation, and even-sector `e^{-2γ(g₂ - 4)}` propagation) and the
identification of `|ursell4 P (a k x)|` with `UjDerivAbs k x` are hypotheses of the lemmas.
`lem_productgap` does not assume them. Its inputs are
the structures in its statement. -/

/-- Explicit Gaussian clipping decay rate `c_clip = (16 e C₀²)⁻¹` from `L^{2q}` optimization. -/
def subGaussianClipRate (C₀ : ℝ) : ℝ := 1 / (16 * Real.exp 1 * C₀ ^ 2)

/-! #### Part 1: Odd-Clipping Elementary Properties & Crossing/Small-Gap Elimination -/

theorem sec3_oddClip_props {D : ℝ} (hD : 0 ≤ D) (r : ℝ) :
    oddClip D (-r) = -oddClip D r ∧
    |oddClip D r| ≤ D ∧
    |oddClip D r| ≤ |r| ∧
    |r - oddClip D r| ≤ (if D < |r| then |r| else 0) ∧
    |r - oddClip D r| ≤ |r| := by
  unfold oddClip
  by_cases h1 : r ≤ -D
  · have hmin : min D r = r := min_eq_right (by linarith)
    have hmax : max (-D) r = -D := max_eq_left h1
    have hmin_neg : min D (-r) = D := min_eq_left (by linarith)
    have hmax_neg : max (-D) D = D := max_eq_right (by linarith)
    have habs_r : |r| = -r := abs_of_nonpos (by linarith)
    have hD_le_abs : D ≤ |r| := by rw [habs_r]; linarith
    refine ⟨by rw [hmin, hmax, hmin_neg, hmax_neg, neg_neg],
      by rw [hmin, hmax, abs_neg, abs_of_nonneg hD],
      by rw [hmin, hmax, abs_neg, abs_of_nonneg hD]; exact hD_le_abs, ?_, ?_⟩
    · rw [hmin, hmax]
      by_cases hlt : D < |r|
      · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), habs_r, abs_of_nonpos (by linarith)]; linarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
        have hr_eq : r = -D := by linarith
        simp [hr_eq]
    · rw [hmin, hmax, habs_r, abs_of_nonpos (by linarith)]; linarith
  · push Not at h1
    by_cases h2 : r ≤ D
    · have hmin : min D r = r := min_eq_right h2
      have hmax : max (-D) r = r := max_eq_right (le_of_lt h1)
      have hmin_neg : min D (-r) = -r := min_eq_right (by linarith)
      have hmax_neg : max (-D) (-r) = -r := max_eq_right (by linarith)
      have habs_le : |r| ≤ D := abs_le.mpr ⟨le_of_lt h1, h2⟩
      refine ⟨by rw [hmin, hmax, hmin_neg, hmax_neg],
        by rw [hmin, hmax]; exact habs_le,
        by rw [hmin, hmax],
        by rw [hmin, hmax, sub_self, abs_zero, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr habs_le))],
        by rw [hmin, hmax, sub_self, abs_zero]; exact abs_nonneg r⟩
    · push Not at h2
      have hmin : min D r = D := min_eq_left (le_of_lt h2)
      have hmax : max (-D) D = D := max_eq_right (by linarith)
      have hmin_neg : min D (-r) = -r := min_eq_right (by linarith)
      have hmax_neg : max (-D) (-r) = -D := max_eq_left (by linarith)
      have habs_r : |r| = r := abs_of_pos (by linarith)
      have hlt : D < |r| := by rw [habs_r]; exact h2
      refine ⟨by rw [hmin, hmax, hmin_neg, hmax_neg],
        by rw [hmin, hmax, abs_of_nonneg hD],
        by rw [hmin, hmax, abs_of_nonneg hD, habs_r]; exact le_of_lt h2,
        by rw [hmin, hmax, ite_eq_left_iff.mpr (fun h => absurd hlt h), habs_r, abs_of_pos (by linarith)]; linarith,
        by rw [hmin, hmax, habs_r, abs_of_pos (by linarith)]; linarith⟩

theorem sec3_oddClip_tail_pow_le {D : ℝ} (hD : 0 < D) (r : ℝ) {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    |r - oddClip D r| ^ p ≤ |r| ^ (p + 2 * k) / D ^ (2 * k) := by
  have hprops := sec3_oddClip_props (le_of_lt hD) r
  by_cases hlt : D < |r|
  · have hsub_le : |r - oddClip D r| ≤ |r| := hprops.2.2.2.2
    have hpow_le : |r - oddClip D r| ^ p ≤ |r| ^ p :=
      pow_le_pow_left₀ (abs_nonneg _) hsub_le p
    have hratio : (1 : ℝ) ≤ (|r| / D) ^ (2 * k) :=
      one_le_pow₀ ((one_le_div hD).mpr (le_of_lt hlt))
    calc
      |r - oddClip D r| ^ p ≤ |r| ^ p := hpow_le
      _ = |r| ^ p * 1 := (mul_one _).symm
      _ ≤ |r| ^ p * (|r| / D) ^ (2 * k) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = |r| ^ (p + 2 * k) / D ^ (2 * k) := by
        rw [div_pow, ← mul_div_assoc, ← pow_add]
  · have hzero : |r - oddClip D r| = 0 := by
      have hle := hprops.2.2.2.1
      rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)] at hle
      exact le_antisymm hle (abs_nonneg _)
    rw [hzero, zero_pow (by omega)]
    positivity

theorem sec3_crossing_and_small_middle_pairings
    (t : Fin 4 → ℝ) (ht01 : t 0 ≤ t 1) (ht12 : t 1 ≤ t 2) (ht23 : t 2 ≤ t 3)
    (m M γ C₂ : ℝ) (hm : 0 < m) (hM : 2 * m < M) (_hγ0 : 0 < γ) (hγm : γ < m) (hC₂ : 0 ≤ C₂)
    (cov : Fin 4 → Fin 4 → ℝ)
    (hcov : ∀ i j : Fin 4, i ≠ j → |cov i j| ≤ C₂ * Real.exp (-M * |t i - t j|)) :
    let g₁ := t 1 - t 0
    let g₂ := t 2 - t 1
    let g₃ := t 3 - t 2
    |cov 0 2 * cov 1 3| ≤ C₂ ^ 2 * Real.exp (-M * (g₁ + 2 * g₂ + g₃)) ∧
    |cov 0 2 * cov 1 3| ≤ C₂ ^ 2 * Real.exp (-M * (g₁ + g₃) - 2 * γ * g₂) ∧
    |cov 0 3 * cov 1 2| ≤ C₂ ^ 2 * Real.exp (-M * (g₁ + 2 * g₂ + g₃)) ∧
    |cov 0 3 * cov 1 2| ≤ C₂ ^ 2 * Real.exp (-M * (g₁ + g₃) - 2 * γ * g₂) ∧
    (g₂ ≤ 4 → |cov 0 1 * cov 2 3| ≤ C₂ ^ 2 * Real.exp (8 * m) *
      Real.exp (-M * (g₁ + g₃) - 2 * γ * g₂)) := by
  intro g₁ g₂ g₃
  have hg₂ : 0 ≤ g₂ := by dsimp only [g₂]; linarith
  have h02 : |t 0 - t 2| = g₁ + g₂ := by
    rw [abs_of_nonpos (by linarith)]; dsimp only [g₁, g₂]; ring
  have h13 : |t 1 - t 3| = g₂ + g₃ := by
    rw [abs_of_nonpos (by linarith)]; dsimp only [g₂, g₃]; ring
  have h03 : |t 0 - t 3| = g₁ + g₂ + g₃ := by
    rw [abs_of_nonpos (by linarith)]; dsimp only [g₁, g₂, g₃]; ring
  have h12 : |t 1 - t 2| = g₂ := by
    rw [abs_of_nonpos (by linarith)]; dsimp only [g₂]; ring
  have h01 : |t 0 - t 1| = g₁ := by
    rw [abs_of_nonpos (by linarith)]; dsimp only [g₁]; ring
  have h23 : |t 2 - t 3| = g₃ := by
    rw [abs_of_nonpos (by linarith)]; dsimp only [g₃]; ring
  have hcross1 : |cov 0 2 * cov 1 3| ≤ C₂ ^ 2 * Real.exp (-M * (g₁ + 2 * g₂ + g₃)) := by
    rw [abs_mul]
    calc
      |cov 0 2| * |cov 1 3|
          ≤ (C₂ * Real.exp (-M * |t 0 - t 2|)) * (C₂ * Real.exp (-M * |t 1 - t 3|)) :=
        mul_le_mul (hcov 0 2 (by decide)) (hcov 1 3 (by decide)) (abs_nonneg _) (by positivity)
      _ = C₂ ^ 2 * Real.exp (-M * (g₁ + 2 * g₂ + g₃)) := by
        rw [h02, h13]
        calc
          C₂ * Real.exp (-M * (g₁ + g₂)) * (C₂ * Real.exp (-M * (g₂ + g₃)))
              = C₂ ^ 2 * (Real.exp (-M * (g₁ + g₂)) * Real.exp (-M * (g₂ + g₃))) := by ring
          _ = C₂ ^ 2 * Real.exp (-M * (g₁ + g₂) + -M * (g₂ + g₃)) := by rw [← Real.exp_add]
          _ = C₂ ^ 2 * Real.exp (-M * (g₁ + 2 * g₂ + g₃)) := by congr 2; ring
  have hcross2 : |cov 0 3 * cov 1 2| ≤ C₂ ^ 2 * Real.exp (-M * (g₁ + 2 * g₂ + g₃)) := by
    rw [abs_mul]
    calc
      |cov 0 3| * |cov 1 2|
          ≤ (C₂ * Real.exp (-M * |t 0 - t 3|)) * (C₂ * Real.exp (-M * |t 1 - t 2|)) :=
        mul_le_mul (hcov 0 3 (by decide)) (hcov 1 2 (by decide)) (abs_nonneg _) (by positivity)
      _ = C₂ ^ 2 * Real.exp (-M * (g₁ + 2 * g₂ + g₃)) := by
        rw [h03, h12]
        calc
          C₂ * Real.exp (-M * (g₁ + g₂ + g₃)) * (C₂ * Real.exp (-M * g₂))
              = C₂ ^ 2 * (Real.exp (-M * (g₁ + g₂ + g₃)) * Real.exp (-M * g₂)) := by ring
          _ = C₂ ^ 2 * Real.exp (-M * (g₁ + g₂ + g₃) + -M * g₂) := by rw [← Real.exp_add]
          _ = C₂ ^ 2 * Real.exp (-M * (g₁ + 2 * g₂ + g₃)) := by congr 2; ring
  have hexp_cross :
      Real.exp (-M * (g₁ + 2 * g₂ + g₃)) ≤ Real.exp (-M * (g₁ + g₃) - 2 * γ * g₂) :=
    Real.exp_le_exp.mpr (by nlinarith)
  refine ⟨hcross1,
    le_trans hcross1 (mul_le_mul_of_nonneg_left hexp_cross (sq_nonneg C₂)),
    hcross2,
    le_trans hcross2 (mul_le_mul_of_nonneg_left hexp_cross (sq_nonneg C₂)), ?_⟩
  intro hg₂_le
  rw [abs_mul]
  calc
    |cov 0 1| * |cov 2 3|
        ≤ (C₂ * Real.exp (-M * |t 0 - t 1|)) * (C₂ * Real.exp (-M * |t 2 - t 3|)) :=
      mul_le_mul (hcov 0 1 (by decide)) (hcov 2 3 (by decide)) (abs_nonneg _) (by positivity)
    _ = C₂ ^ 2 * Real.exp (-M * (g₁ + g₃)) := by
      rw [h01, h23]
      calc
        C₂ * Real.exp (-M * g₁) * (C₂ * Real.exp (-M * g₃))
            = C₂ ^ 2 * (Real.exp (-M * g₁) * Real.exp (-M * g₃)) := by ring
        _ = C₂ ^ 2 * Real.exp (-M * g₁ + -M * g₃) := by rw [← Real.exp_add]
        _ = C₂ ^ 2 * Real.exp (-M * (g₁ + g₃)) := by congr 2; ring
    _ ≤ C₂ ^ 2 * Real.exp (8 * m + (-M * (g₁ + g₃) - 2 * γ * g₂)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg C₂)
      exact Real.exp_le_exp.mpr (by nlinarith)
    _ = C₂ ^ 2 * Real.exp (8 * m) * Real.exp (-M * (g₁ + g₃) - 2 * γ * g₂) := by
      rw [Real.exp_add]; ring

/-! #### Part 2: Elementary Bochner Cauchy–Schwarz, 4-Factor Hölder, Stationary Slab Norm,
and Sub-Gaussian Odd-Clipping Tail Bounds -/

theorem sec3_integral_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g : Ω → ℝ} (hf_meas : AEStronglyMeasurable f P) (hg_meas : AEStronglyMeasurable g P)
    (hf2 : Integrable (fun ω => (f ω) ^ 2) P) (hg2 : Integrable (fun ω => (g ω) ^ 2) P) :
    Integrable (fun ω => f ω * g ω) P ∧
    (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, (f ω) ^ 2 ∂P) * (∫ ω, (g ω) ^ 2 ∂P) ∧
    |∫ ω, f ω * g ω ∂P| ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂P) := by
  have hfg_int : Integrable (fun ω => f ω * g ω) P := by
    have hdom : Integrable (fun ω => (1 / 2 : ℝ) * ((f ω) ^ 2 + (g ω) ^ 2)) P :=
      (hf2.add hg2).const_mul (1 / 2 : ℝ)
    refine hdom.mono' (hf_meas.mul hg_meas) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
  set A := ∫ ω, (f ω) ^ 2 ∂P
  set B := ∫ ω, f ω * g ω ∂P
  set C := ∫ ω, (g ω) ^ 2 ∂P
  have hA_nn : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hC_nn : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∫ ω, (t * f ω - g ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    have hexpand : (fun ω => (t * f ω - g ω) ^ 2) =
        fun ω => (t ^ 2 * (f ω) ^ 2 - 2 * t * (f ω * g ω)) + (g ω) ^ 2 := by
      funext ω; ring
    have h1 : Integrable (fun ω => t ^ 2 * (f ω) ^ 2) P := hf2.const_mul (t ^ 2)
    have h2 : Integrable (fun ω => 2 * t * (f ω * g ω)) P := hfg_int.const_mul (2 * t)
    have h12 : Integrable (fun ω => t ^ 2 * (f ω) ^ 2 - 2 * t * (f ω * g ω)) P := h1.sub h2
    rw [hexpand, integral_add h12 hg2, integral_sub h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hsq : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have ht := hquad ((C + 1) / (2 * B))
        rw [hA0, mul_zero, zero_sub] at ht
        have hmul : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
          field_simp [hBne]
        linarith
      rw [hB0, hA0]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have ht := hquad (B / A)
      have hident : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp [hA0]
        ring
      rw [hident] at ht
      have hnum : 0 ≤ A * C - B ^ 2 := by
        have := mul_nonneg ht (le_of_lt hA_pos)
        rwa [div_mul_cancel₀ _ hA0] at this
      linarith
  have habs : |B| ≤ Real.sqrt A * Real.sqrt C := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hA_nn]
    exact Real.sqrt_le_sqrt hsq
  exact ⟨hfg_int, hsq, habs⟩

/-- Stationary slab bilinear-form operator-norm bound (Section 3, Lemma 3.1):
for any bounded functional `|f| ≤ M_f`, `|E[u f v]| ≤ M_f ‖u‖₂ ‖v‖₂`. -/
theorem sec3_stationary_slab_bilinear_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {u f v : Ω → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hu_meas : AEStronglyMeasurable u P) (hf_meas : AEStronglyMeasurable f P)
    (hv_meas : AEStronglyMeasurable v P)
    (hu2 : Integrable (fun ω => (u ω) ^ 2) P) (hv2 : Integrable (fun ω => (v ω) ^ 2) P)
    (hf_bound : ∀ ω, |f ω| ≤ M_f) :
    Integrable (fun ω => u ω * f ω * v ω) P ∧
    |∫ ω, u ω * f ω * v ω ∂P| ≤
      M_f * Real.sqrt (∫ ω, (u ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (v ω) ^ 2 ∂P) := by
  have hu_abs_meas : AEStronglyMeasurable (fun ω => |u ω|) P :=
    continuous_abs.comp_aestronglyMeasurable hu_meas
  have hv_abs_meas : AEStronglyMeasurable (fun ω => |v ω|) P :=
    continuous_abs.comp_aestronglyMeasurable hv_meas
  have hu2_abs : Integrable (fun ω => |u ω| ^ 2) P := by
    simpa [sq_abs] using hu2
  have hv2_abs : Integrable (fun ω => |v ω| ^ 2) P := by
    simpa [sq_abs] using hv2
  have hcs := sec3_integral_cauchy_schwarz P hu_abs_meas hv_abs_meas hu2_abs hv2_abs
  have huv_int : Integrable (fun ω => M_f * (|u ω| * |v ω|)) P := hcs.1.const_mul M_f
  have hufv_int : Integrable (fun ω => u ω * f ω * v ω) P := by
    refine huv_int.mono' ((hu_meas.mul hf_meas).mul hv_meas) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc
      |u ω| * |f ω| * |v ω| = |f ω| * (|u ω| * |v ω|) := by ring
      _ ≤ M_f * (|u ω| * |v ω|) :=
        mul_le_mul_of_nonneg_right (hf_bound ω) (by positivity)
  refine ⟨hufv_int, ?_⟩
  have hle1 : |∫ ω, u ω * f ω * v ω ∂P| ≤ ∫ ω, |u ω * f ω * v ω| ∂P := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω => u ω * f ω * v ω)
  have hle2 : ∫ ω, |u ω * f ω * v ω| ∂P ≤ ∫ ω, M_f * (|u ω| * |v ω|) ∂P := by
    refine integral_mono hufv_int.abs huv_int fun ω => ?_
    rw [abs_mul, abs_mul]
    calc
      |u ω| * |f ω| * |v ω| = |f ω| * (|u ω| * |v ω|) := by ring
      _ ≤ M_f * (|u ω| * |v ω|) :=
        mul_le_mul_of_nonneg_right (hf_bound ω) (by positivity)
  have hcs_abs : ∫ ω, |u ω| * |v ω| ∂P ≤
      Real.sqrt (∫ ω, (u ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (v ω) ^ 2 ∂P) := by
    have hnn : 0 ≤ ∫ ω, |u ω| * |v ω| ∂P := integral_nonneg fun _ => by positivity
    have h3 := hcs.2.2
    rw [abs_of_nonneg hnn] at h3
    simpa [sq_abs] using h3
  calc
    |∫ ω, u ω * f ω * v ω ∂P| ≤ ∫ ω, M_f * (|u ω| * |v ω|) ∂P := le_trans hle1 hle2
    _ = M_f * ∫ ω, |u ω| * |v ω| ∂P := integral_const_mul _ _
    _ ≤ M_f * (Real.sqrt (∫ ω, (u ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (v ω) ^ 2 ∂P)) :=
      mul_le_mul_of_nonneg_left hcs_abs hM_f
    _ = M_f * Real.sqrt (∫ ω, (u ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (v ω) ^ 2 ∂P) := by ring

theorem sec3_integral_holder4 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Fin 4 → Ω → ℝ)
    (hf_meas : ∀ i : Fin 4, AEStronglyMeasurable (f i) P)
    (hf4 : ∀ i : Fin 4, Integrable (fun ω => (f i ω) ^ 4) P) :
    Integrable (fun ω => f 0 ω * f 1 ω * f 2 ω * f 3 ω) P ∧
    |∫ ω, f 0 ω * f 1 ω * f 2 ω * f 3 ω ∂P| ^ 4 ≤
      (∫ ω, (f 0 ω) ^ 4 ∂P) * (∫ ω, (f 1 ω) ^ 4 ∂P) *
      (∫ ω, (f 2 ω) ^ 4 ∂P) * (∫ ω, (f 3 ω) ^ 4 ∂P) ∧
    |∫ ω, f 0 ω * f 1 ω * f 2 ω * f 3 ω ∂P| ≤
      (∫ ω, (f 0 ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) * (∫ ω, (f 1 ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) *
      (∫ ω, (f 2 ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) * (∫ ω, (f 3 ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) := by
  have hpair_cs : ∀ i j : Fin 4,
      Integrable (fun ω => (f i ω * f j ω) ^ 2) P ∧
      (∫ ω, (f i ω * f j ω) ^ 2 ∂P) ^ 2 ≤
        (∫ ω, (f i ω) ^ 4 ∂P) * (∫ ω, (f j ω) ^ 4 ∂P) := by
    intro i j
    have hi2_meas : AEStronglyMeasurable (fun ω => (f i ω) ^ 2) P := (hf_meas i).pow 2
    have hj2_meas : AEStronglyMeasurable (fun ω => (f j ω) ^ 2) P := (hf_meas j).pow 2
    have hi4' : Integrable (fun ω => ((f i ω) ^ 2) ^ 2) P := by
      have heq : (fun ω => ((f i ω) ^ 2) ^ 2) = fun ω => (f i ω) ^ 4 := by funext ω; ring
      rw [heq]; exact hf4 i
    have hj4' : Integrable (fun ω => ((f j ω) ^ 2) ^ 2) P := by
      have heq : (fun ω => ((f j ω) ^ 2) ^ 2) = fun ω => (f j ω) ^ 4 := by funext ω; ring
      rw [heq]; exact hf4 j
    have hcs := sec3_integral_cauchy_schwarz P hi2_meas hj2_meas hi4' hj4'
    have hmul_eq : (fun ω => (f i ω) ^ 2 * (f j ω) ^ 2) = fun ω => (f i ω * f j ω) ^ 2 := by
      funext ω; ring
    have hi_eq : (fun ω => ((f i ω) ^ 2) ^ 2) = fun ω => (f i ω) ^ 4 := by funext ω; ring
    have hj_eq : (fun ω => ((f j ω) ^ 2) ^ 2) = fun ω => (f j ω) ^ 4 := by funext ω; ring
    refine ⟨by rw [← hmul_eq]; exact hcs.1, ?_⟩
    rw [← hmul_eq, ← hi_eq, ← hj_eq]
    exact hcs.2.1
  have h01 := hpair_cs 0 1
  have h23 := hpair_cs 2 3
  have houter := sec3_integral_cauchy_schwarz P
    ((hf_meas 0).mul (hf_meas 1)) ((hf_meas 2).mul (hf_meas 3)) h01.1 h23.1
  have hassoc : (fun ω => (f 0 ω * f 1 ω) * (f 2 ω * f 3 ω)) =
      fun ω => f 0 ω * f 1 ω * f 2 ω * f 3 ω := by
    funext ω; ring
  have hint4 : Integrable (fun ω => f 0 ω * f 1 ω * f 2 ω * f 3 ω) P := by
    rw [← hassoc]; exact houter.1
  have hpow4 : |∫ ω, f 0 ω * f 1 ω * f 2 ω * f 3 ω ∂P| ^ 4 ≤
      (∫ ω, (f 0 ω) ^ 4 ∂P) * (∫ ω, (f 1 ω) ^ 4 ∂P) *
      (∫ ω, (f 2 ω) ^ 4 ∂P) * (∫ ω, (f 3 ω) ^ 4 ∂P) := by
    have hI2 : (∫ ω, f 0 ω * f 1 ω * f 2 ω * f 3 ω ∂P) ^ 2 ≤
        (∫ ω, (f 0 ω * f 1 ω) ^ 2 ∂P) * (∫ ω, (f 2 ω * f 3 ω) ^ 2 ∂P) := by
      rw [← hassoc]; exact houter.2.1
    have hnn01 : 0 ≤ ∫ ω, (f 0 ω * f 1 ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    have hnn23 : 0 ≤ ∫ ω, (f 2 ω * f 3 ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    have hA0 : 0 ≤ ∫ ω, (f 0 ω) ^ 4 ∂P := integral_nonneg fun _ => by positivity
    have hA1 : 0 ≤ ∫ ω, (f 1 ω) ^ 4 ∂P := integral_nonneg fun _ => by positivity
    have h4_eq : ∀ x : ℝ, |x| ^ 4 = (x ^ 2) ^ 2 := fun x => by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs]
    calc
      |∫ ω, f 0 ω * f 1 ω * f 2 ω * f 3 ω ∂P| ^ 4
          = ((∫ ω, f 0 ω * f 1 ω * f 2 ω * f 3 ω ∂P) ^ 2) ^ 2 := h4_eq _
      _ ≤ ((∫ ω, (f 0 ω * f 1 ω) ^ 2 ∂P) * (∫ ω, (f 2 ω * f 3 ω) ^ 2 ∂P)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hI2 2
      _ = (∫ ω, (f 0 ω * f 1 ω) ^ 2 ∂P) ^ 2 * (∫ ω, (f 2 ω * f 3 ω) ^ 2 ∂P) ^ 2 := by
        rw [mul_pow]
      _ ≤ ((∫ ω, (f 0 ω) ^ 4 ∂P) * (∫ ω, (f 1 ω) ^ 4 ∂P)) *
          ((∫ ω, (f 2 ω) ^ 4 ∂P) * (∫ ω, (f 3 ω) ^ 4 ∂P)) :=
        mul_le_mul h01.2 h23.2 (sq_nonneg _) (mul_nonneg hA0 hA1)
      _ = (∫ ω, (f 0 ω) ^ 4 ∂P) * (∫ ω, (f 1 ω) ^ 4 ∂P) *
          (∫ ω, (f 2 ω) ^ 4 ∂P) * (∫ ω, (f 3 ω) ^ 4 ∂P) := by ring
  refine ⟨hint4, hpow4, ?_⟩
  have hA_nn : ∀ i : Fin 4, 0 ≤ ∫ ω, (f i ω) ^ 4 ∂P := fun _ =>
    integral_nonneg fun _ => by positivity
  have hrpow := Real.rpow_le_rpow (by positivity) hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hlhs : (|∫ ω, f 0 ω * f 1 ω * f 2 ω * f 3 ω ∂P| ^ 4) ^ (1 / 4 : ℝ) =
      |∫ ω, f 0 ω * f 1 ω * f 2 ω * f 3 ω ∂P| := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hrhs :
      ((∫ ω, (f 0 ω) ^ 4 ∂P) * (∫ ω, (f 1 ω) ^ 4 ∂P) *
        (∫ ω, (f 2 ω) ^ 4 ∂P) * (∫ ω, (f 3 ω) ^ 4 ∂P)) ^ (1 / 4 : ℝ) =
      (∫ ω, (f 0 ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) * (∫ ω, (f 1 ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) *
      (∫ ω, (f 2 ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) * (∫ ω, (f 3 ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (mul_nonneg (mul_nonneg (hA_nn 0) (hA_nn 1)) (hA_nn 2)) (hA_nn 3),
      Real.mul_rpow (mul_nonneg (hA_nn 0) (hA_nn 1)) (hA_nn 2),
      Real.mul_rpow (hA_nn 0) (hA_nn 1)]
  rwa [hlhs, hrhs] at hrpow

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
    rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
    linarith
  rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
  nlinarith

/-- Sub-Gaussian `L^4` odd-clipping tail bound (Section 3, Lemma 3.1):
from `∫ |X|^{2q} ∂P ≤ (C₀ √(2q))^{2q}` for all `q ≥ 1`, optimizing `q ≈ D² / (2 e C₀²)` gives
`‖X - oddClip D X‖₄ ≤ 8 C₀ exp(-D² / (16 e C₀²))`. -/
theorem sec3_subgaussian_clip_tail_L4 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} {C₀ D : ℝ} (hC₀ : 0 < C₀) (hD : 0 < D)
    (hX_meas : AEStronglyMeasurable X P)
    (hX_int : ∀ q : ℕ, 1 ≤ q → Integrable (fun ω => |X ω| ^ (2 * q)) P)
    (hX_mom : ∀ q : ℕ, 1 ≤ q → ∫ ω, |X ω| ^ (2 * q) ∂P ≤ (C₀ * Real.sqrt (2 * (q : ℝ))) ^ (2 * q)) :
    Integrable (fun ω => |X ω - oddClip D (X ω)| ^ 4) P ∧
    ∫ ω, |X ω - oddClip D (X ω)| ^ 4 ∂P ≤
      (8 * C₀ * Real.exp (-subGaussianClipRate C₀ * D ^ 2)) ^ 4 ∧
    (∫ ω, |X ω - oddClip D (X ω)| ^ 4 ∂P) ^ (1 / 4 : ℝ) ≤
      8 * C₀ * Real.exp (-subGaussianClipRate C₀ * D ^ 2) := by
  have hclip_cont : Continuous (fun r : ℝ => oddClip D r) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hdiff_meas : AEStronglyMeasurable (fun ω => |X ω - oddClip D (X ω)| ^ 4) P :=
    (continuous_abs.comp_aestronglyMeasurable
      (hX_meas.sub (hclip_cont.comp_aestronglyMeasurable hX_meas))).pow 4
  have hint4 : Integrable (fun ω => |X ω - oddClip D (X ω)| ^ 4) P := by
    refine (hX_int 2 (by norm_num)).mono' hdiff_meas (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _) (sec3_oddClip_props (le_of_lt hD) (X ω)).2.2.2.2 4
  set c₁ := 1 / (4 * Real.exp 1 * C₀ ^ 2)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_le4 : Real.exp 1 ≤ 4 := exp_one_le_four
  have hc₁_pos : 0 < c₁ := by positivity
  have h4rate : (8 * C₀ * Real.exp (-subGaussianClipRate C₀ * D ^ 2)) ^ 4 =
      4096 * C₀ ^ 4 * Real.exp (-c₁ * D ^ 2) := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    have hcoeff : (8 : ℝ) ^ 4 = 4096 := by norm_num
    have hexp : (4 : ℕ) * (-subGaussianClipRate C₀ * D ^ 2) = -c₁ * D ^ 2 := by
      dsimp only [subGaussianClipRate, c₁]
      push_cast
      have hCne : C₀ ≠ 0 := ne_of_gt hC₀
      have hene : Real.exp 1 ≠ 0 := ne_of_gt he_pos
      field_simp [hCne, hene]
      ring
    rw [hcoeff, hexp]
  have hpow4 : ∫ ω, |X ω - oddClip D (X ω)| ^ 4 ∂P ≤
      (8 * C₀ * Real.exp (-subGaussianClipRate C₀ * D ^ 2)) ^ 4 := by
    rw [h4rate]
    set q : ℕ := Nat.floor (D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2))
    by_cases hq2 : 2 ≤ q
    · set k : ℕ := q - 2
      have h42k : 4 + 2 * k = 2 * q := by omega
      have hq1 : 1 ≤ q := by omega
      have hpt : ∀ ω, |X ω - oddClip D (X ω)| ^ 4 ≤ |X ω| ^ (2 * q) / D ^ (2 * k) := fun ω => by
        simpa [h42k] using sec3_oddClip_tail_pow_le hD (X ω) (p := 4) (by norm_num) k
      have hint_rhs : Integrable (fun ω => |X ω| ^ (2 * q) / D ^ (2 * k)) P :=
        (hX_int q hq1).div_const _
      have hstep1 : ∫ ω, |X ω - oddClip D (X ω)| ^ 4 ∂P ≤
          (C₀ * Real.sqrt (2 * (q : ℝ))) ^ (2 * q) / D ^ (2 * k) := by
        calc
          ∫ ω, |X ω - oddClip D (X ω)| ^ 4 ∂P
              ≤ ∫ ω, |X ω| ^ (2 * q) / D ^ (2 * k) ∂P := integral_mono hint4 hint_rhs hpt
          _ = (∫ ω, |X ω| ^ (2 * q) ∂P) / D ^ (2 * k) := integral_div _ _
          _ ≤ (C₀ * Real.sqrt (2 * (q : ℝ))) ^ (2 * q) / D ^ (2 * k) :=
            div_le_div_of_nonneg_right (hX_mom q hq1) (by positivity)
      have hrew : (C₀ * Real.sqrt (2 * (q : ℝ))) ^ (2 * q) / D ^ (2 * k) =
          D ^ 4 * (C₀ ^ 2 * (2 * (q : ℝ)) / D ^ 2) ^ q := by
        have hnum : (C₀ * Real.sqrt (2 * (q : ℝ))) ^ (2 * q) = (C₀ ^ 2 * (2 * (q : ℝ))) ^ q := by
          rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity)]
        have hden : D ^ (2 * q) = D ^ 4 * D ^ (2 * k) := by rw [← h42k, pow_add]
        rw [hnum, div_pow, ← pow_mul, hden]
        have hDne : D ≠ 0 := ne_of_gt hD
        field_simp [hDne]
      have hq_le : (q : ℝ) ≤ D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2) :=
        Nat.floor_le (by positivity)
      have hbase_le : C₀ ^ 2 * (2 * (q : ℝ)) / D ^ 2 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, div_le_iff₀ (sq_pos_of_pos hD)]
        have hmul := mul_le_mul_of_nonneg_left hq_le (by positivity : (0 : ℝ) ≤ 2 * C₀ ^ 2)
        have hsimp : 2 * C₀ ^ 2 * (D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2)) = (Real.exp 1)⁻¹ * D ^ 2 := by
          have hCne : C₀ ≠ 0 := ne_of_gt hC₀
          have hene : Real.exp 1 ≠ 0 := ne_of_gt he_pos
          field_simp [hCne, hene]
        linarith
      have hpow_exp : (C₀ ^ 2 * (2 * (q : ℝ)) / D ^ 2) ^ q ≤ Real.exp (-(q : ℝ)) := by
        calc
          (C₀ ^ 2 * (2 * (q : ℝ)) / D ^ 2) ^ q
              ≤ (Real.exp (-1)) ^ q := pow_le_pow_left₀ (by positivity) hbase_le q
          _ = Real.exp ((q : ℝ) * (-1)) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (-(q : ℝ)) := by congr 1; ring
      have hq_gt : D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2) - 1 < (q : ℝ) := by
        linarith [Nat.lt_floor_add_one (D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2))]
      have hneg_q : -(q : ℝ) ≤ 1 - 2 * c₁ * D ^ 2 := by
        have heq : 2 * c₁ * D ^ 2 = D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2) := by
          dsimp only [c₁]
          have hCne : C₀ ≠ 0 := ne_of_gt hC₀
          have hene : Real.exp 1 ≠ 0 := ne_of_gt he_pos
          field_simp [hCne, hene]
          ring
        linarith
      have hD4_absorb : D ^ 4 * Real.exp (-c₁ * D ^ 2) ≤ 64 * (Real.exp 1) ^ 2 * C₀ ^ 4 := by
        set u := c₁ * D ^ 2 / 2
        have hu_nn : 0 ≤ u := by positivity
        have hu_le : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        have hu2 : u ^ 2 ≤ Real.exp (c₁ * D ^ 2) := by
          calc
            u ^ 2 ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ hu_nn hu_le 2
            _ = Real.exp (u + u) := by rw [sq, ← Real.exp_add]
            _ = Real.exp (c₁ * D ^ 2) := by congr 1; dsimp only [u]; ring
        have hu2_eq : u ^ 2 = D ^ 4 / (64 * (Real.exp 1) ^ 2 * C₀ ^ 4) := by
          dsimp only [u, c₁]
          have hCne : C₀ ≠ 0 := ne_of_gt hC₀
          have hene : Real.exp 1 ≠ 0 := ne_of_gt he_pos
          field_simp [hCne, hene]
          ring
        rw [hu2_eq, div_le_iff₀ (by positivity)] at hu2
        have hmul := mul_le_mul_of_nonneg_right hu2 (Real.exp_pos (-c₁ * D ^ 2)).le
        have hcancel : Real.exp (c₁ * D ^ 2) * (64 * (Real.exp 1) ^ 2 * C₀ ^ 4) *
            Real.exp (-c₁ * D ^ 2) = 64 * (Real.exp 1) ^ 2 * C₀ ^ 4 := by
          calc
            Real.exp (c₁ * D ^ 2) * (64 * (Real.exp 1) ^ 2 * C₀ ^ 4) * Real.exp (-c₁ * D ^ 2)
                = (64 * (Real.exp 1) ^ 2 * C₀ ^ 4) * (Real.exp (c₁ * D ^ 2) * Real.exp (-c₁ * D ^ 2)) := by ring
            _ = (64 * (Real.exp 1) ^ 2 * C₀ ^ 4) * Real.exp (c₁ * D ^ 2 + -c₁ * D ^ 2) := by
              rw [← Real.exp_add]
            _ = 64 * (Real.exp 1) ^ 2 * C₀ ^ 4 := by simp
        linarith
      have he3_le : 64 * (Real.exp 1) ^ 3 ≤ 4096 := by
        have hpow : (Real.exp 1) ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ he_pos.le he_le4 3
        linarith
      calc
        ∫ ω, |X ω - oddClip D (X ω)| ^ 4 ∂P
            ≤ D ^ 4 * (C₀ ^ 2 * (2 * (q : ℝ)) / D ^ 2) ^ q := by rwa [← hrew]
        _ ≤ D ^ 4 * Real.exp (-(q : ℝ)) := mul_le_mul_of_nonneg_left hpow_exp (by positivity)
        _ ≤ D ^ 4 * Real.exp (1 - 2 * c₁ * D ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg_q) (by positivity)
        _ = Real.exp 1 * (D ^ 4 * Real.exp (-c₁ * D ^ 2)) * Real.exp (-c₁ * D ^ 2) := by
          rw [show (1 - 2 * c₁ * D ^ 2 : ℝ) = 1 + (-c₁ * D ^ 2) + (-c₁ * D ^ 2) by ring,
            Real.exp_add, Real.exp_add]
          ring
        _ ≤ Real.exp 1 * (64 * (Real.exp 1) ^ 2 * C₀ ^ 4) * Real.exp (-c₁ * D ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD4_absorb he_pos.le)
            (Real.exp_pos _).le
        _ = (64 * (Real.exp 1) ^ 3) * C₀ ^ 4 * Real.exp (-c₁ * D ^ 2) := by ring
        _ ≤ 4096 * C₀ ^ 4 * Real.exp (-c₁ * D ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right he3_le (by positivity))
            (Real.exp_pos _).le
    · have hlt2 : D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2) < 2 := by
        have hq_le1 : q ≤ 1 := by omega
        have hlt := Nat.lt_floor_add_one (D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2))
        have hq_cast : (q : ℝ) ≤ 1 := by exact_mod_cast hq_le1
        linarith
      have hcD_lt1 : c₁ * D ^ 2 < 1 := by
        have heq : c₁ * D ^ 2 = (D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2)) / 2 := by
          dsimp only [c₁]
          have hCne : C₀ ≠ 0 := ne_of_gt hC₀
          have hene : Real.exp 1 ≠ 0 := ne_of_gt he_pos
          field_simp [hCne, hene]
          ring
        linarith
      have hone_le : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-c₁ * D ^ 2) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      have hmom4 : ∫ ω, |X ω - oddClip D (X ω)| ^ 4 ∂P ≤ 16 * C₀ ^ 4 := by
        calc
          ∫ ω, |X ω - oddClip D (X ω)| ^ 4 ∂P
              ≤ ∫ ω, |X ω| ^ (2 * 2) ∂P :=
            integral_mono hint4 (hX_int 2 (by norm_num)) fun ω =>
              pow_le_pow_left₀ (abs_nonneg _)
                (sec3_oddClip_props (le_of_lt hD) (X ω)).2.2.2.2 4
          _ ≤ (C₀ * Real.sqrt (2 * (2 : ℕ))) ^ (2 * 2) := hX_mom 2 (by norm_num)
          _ = 16 * C₀ ^ 4 := by
            have hsqrt4 : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
              rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [hsqrt4]; ring
      calc
        ∫ ω, |X ω - oddClip D (X ω)| ^ 4 ∂P ≤ 16 * C₀ ^ 4 := hmom4
        _ = 16 * C₀ ^ 4 * 1 := (mul_one _).symm
        _ ≤ 16 * C₀ ^ 4 * (Real.exp 1 * Real.exp (-c₁ * D ^ 2)) :=
          mul_le_mul_of_nonneg_left hone_le (by positivity)
        _ = (16 * Real.exp 1) * C₀ ^ 4 * Real.exp (-c₁ * D ^ 2) := by ring
        _ ≤ 4096 * C₀ ^ 4 * Real.exp (-c₁ * D ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            (Real.exp_pos _).le
  refine ⟨hint4, hpow4, ?_⟩
  have hnn : 0 ≤ ∫ ω, |X ω - oddClip D (X ω)| ^ 4 ∂P := integral_nonneg fun _ => by positivity
  have hrpow := Real.rpow_le_rpow hnn hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hrhs : ((8 * C₀ * Real.exp (-subGaussianClipRate C₀ * D ^ 2)) ^ 4) ^ (1 / 4 : ℝ) =
      8 * C₀ * Real.exp (-subGaussianClipRate C₀ * D ^ 2) := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
    norm_num
  rwa [hrhs] at hrpow

/-- Sub-Gaussian `L^2` odd-clipping tail bound (works on any measure space, no probability
normalization needed). -/
theorem sec3_subgaussian_clip_tail_L2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} {C₀ D : ℝ} (hC₀ : 0 < C₀) (hD : 0 < D)
    (hX_meas : AEStronglyMeasurable X P)
    (hX_int : ∀ q : ℕ, 1 ≤ q → Integrable (fun ω => |X ω| ^ (2 * q)) P)
    (hX_mom : ∀ q : ℕ, 1 ≤ q → ∫ ω, |X ω| ^ (2 * q) ∂P ≤ (C₀ * Real.sqrt (2 * (q : ℝ))) ^ (2 * q)) :
    Integrable (fun ω => |X ω - oddClip D (X ω)| ^ 2) P ∧
    ∫ ω, |X ω - oddClip D (X ω)| ^ 2 ∂P ≤
      (8 * C₀ * Real.exp (-subGaussianClipRate C₀ * D ^ 2)) ^ 2 := by
  have hclip_cont : Continuous (fun r : ℝ => oddClip D r) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hdiff_meas : AEStronglyMeasurable (fun ω => |X ω - oddClip D (X ω)| ^ 2) P :=
    (continuous_abs.comp_aestronglyMeasurable
      (hX_meas.sub (hclip_cont.comp_aestronglyMeasurable hX_meas))).pow 2
  have hint2 : Integrable (fun ω => |X ω - oddClip D (X ω)| ^ 2) P := by
    refine (hX_int 1 (by norm_num)).mono' hdiff_meas (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _) (sec3_oddClip_props (le_of_lt hD) (X ω)).2.2.2.2 2
  set c₁ := 1 / (4 * Real.exp 1 * C₀ ^ 2)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_le4 : Real.exp 1 ≤ 4 := exp_one_le_four
  have hc₁_pos : 0 < c₁ := by positivity
  have hexp_le : Real.exp (-c₁ * D ^ 2) ≤ (Real.exp (-subGaussianClipRate C₀ * D ^ 2)) ^ 2 := by
    rw [sq (Real.exp _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [subGaussianClipRate, c₁]
    have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
    have hCne : C₀ ≠ 0 := ne_of_gt hC₀
    have hene : Real.exp 1 ≠ 0 := ne_of_gt he_pos
    have hdiff : (-(1 / (16 * Real.exp 1 * C₀ ^ 2)) * D ^ 2 + -(1 / (16 * Real.exp 1 * C₀ ^ 2)) * D ^ 2) -
        (-(1 / (4 * Real.exp 1 * C₀ ^ 2)) * D ^ 2) = D ^ 2 / (8 * Real.exp 1 * C₀ ^ 2) := by
      field_simp [hCne, hene]; ring
    linarith [div_nonneg hD2 (by positivity : (0 : ℝ) ≤ 8 * Real.exp 1 * C₀ ^ 2)]
  have h64 : ∫ ω, |X ω - oddClip D (X ω)| ^ 2 ∂P ≤ 64 * C₀ ^ 2 * Real.exp (-c₁ * D ^ 2) := by
    set q : ℕ := Nat.floor (D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2))
    by_cases hq1 : 1 ≤ q
    · set k : ℕ := q - 1
      have h22k : 2 + 2 * k = 2 * q := by omega
      have hpt : ∀ ω, |X ω - oddClip D (X ω)| ^ 2 ≤ |X ω| ^ (2 * q) / D ^ (2 * k) := fun ω => by
        simpa [h22k] using sec3_oddClip_tail_pow_le hD (X ω) (p := 2) (by norm_num) k
      have hint_rhs : Integrable (fun ω => |X ω| ^ (2 * q) / D ^ (2 * k)) P :=
        (hX_int q hq1).div_const _
      have hstep1 : ∫ ω, |X ω - oddClip D (X ω)| ^ 2 ∂P ≤
          (C₀ * Real.sqrt (2 * (q : ℝ))) ^ (2 * q) / D ^ (2 * k) := by
        calc
          ∫ ω, |X ω - oddClip D (X ω)| ^ 2 ∂P
              ≤ ∫ ω, |X ω| ^ (2 * q) / D ^ (2 * k) ∂P := integral_mono hint2 hint_rhs hpt
          _ = (∫ ω, |X ω| ^ (2 * q) ∂P) / D ^ (2 * k) := integral_div _ _
          _ ≤ (C₀ * Real.sqrt (2 * (q : ℝ))) ^ (2 * q) / D ^ (2 * k) :=
            div_le_div_of_nonneg_right (hX_mom q hq1) (by positivity)
      have hrew : (C₀ * Real.sqrt (2 * (q : ℝ))) ^ (2 * q) / D ^ (2 * k) =
          D ^ 2 * (C₀ ^ 2 * (2 * (q : ℝ)) / D ^ 2) ^ q := by
        have hnum : (C₀ * Real.sqrt (2 * (q : ℝ))) ^ (2 * q) = (C₀ ^ 2 * (2 * (q : ℝ))) ^ q := by
          rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity)]
        have hden : D ^ (2 * q) = D ^ 2 * D ^ (2 * k) := by rw [← h22k, pow_add]
        rw [hnum, div_pow, ← pow_mul, hden]
        have hDne : D ≠ 0 := ne_of_gt hD
        field_simp [hDne]
      have hq_le : (q : ℝ) ≤ D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2) :=
        Nat.floor_le (by positivity)
      have hbase_le : C₀ ^ 2 * (2 * (q : ℝ)) / D ^ 2 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, div_le_iff₀ (sq_pos_of_pos hD)]
        have hmul := mul_le_mul_of_nonneg_left hq_le (by positivity : (0 : ℝ) ≤ 2 * C₀ ^ 2)
        have hsimp : 2 * C₀ ^ 2 * (D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2)) = (Real.exp 1)⁻¹ * D ^ 2 := by
          have hCne : C₀ ≠ 0 := ne_of_gt hC₀
          have hene : Real.exp 1 ≠ 0 := ne_of_gt he_pos
          field_simp [hCne, hene]
        linarith
      have hpow_exp : (C₀ ^ 2 * (2 * (q : ℝ)) / D ^ 2) ^ q ≤ Real.exp (-(q : ℝ)) := by
        calc
          (C₀ ^ 2 * (2 * (q : ℝ)) / D ^ 2) ^ q
              ≤ (Real.exp (-1)) ^ q := pow_le_pow_left₀ (by positivity) hbase_le q
          _ = Real.exp ((q : ℝ) * (-1)) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (-(q : ℝ)) := by congr 1; ring
      have hneg_q : -(q : ℝ) ≤ 1 - 2 * c₁ * D ^ 2 := by
        have hlt := Nat.lt_floor_add_one (D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2))
        have heq : 2 * c₁ * D ^ 2 = D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2) := by
          dsimp only [c₁]
          have hCne : C₀ ≠ 0 := ne_of_gt hC₀
          have hene : Real.exp 1 ≠ 0 := ne_of_gt he_pos
          field_simp [hCne, hene]
          ring
        linarith
      have hD2_absorb : D ^ 2 * Real.exp (-c₁ * D ^ 2) ≤ 4 * Real.exp 1 * C₀ ^ 2 := by
        have hu : c₁ * D ^ 2 ≤ Real.exp (c₁ * D ^ 2) := by
          linarith [Real.add_one_le_exp (c₁ * D ^ 2)]
        have hmul := mul_le_mul_of_nonneg_right hu (Real.exp_pos (-c₁ * D ^ 2)).le
        have hcancel : Real.exp (c₁ * D ^ 2) * Real.exp (-c₁ * D ^ 2) = 1 := by
          rw [← Real.exp_add]; simp
        rw [hcancel] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 4 * Real.exp 1 * C₀ ^ 2)
        have hsimp : 4 * Real.exp 1 * C₀ ^ 2 * (c₁ * D ^ 2 * Real.exp (-c₁ * D ^ 2)) =
            D ^ 2 * Real.exp (-c₁ * D ^ 2) := by
          dsimp only [c₁]
          have hCne : C₀ ≠ 0 := ne_of_gt hC₀
          have hene : Real.exp 1 ≠ 0 := ne_of_gt he_pos
          field_simp [hCne, hene]
        linarith
      have he2_le : 4 * (Real.exp 1) ^ 2 ≤ 64 := by nlinarith
      calc
        ∫ ω, |X ω - oddClip D (X ω)| ^ 2 ∂P
            ≤ D ^ 2 * (C₀ ^ 2 * (2 * (q : ℝ)) / D ^ 2) ^ q := by rwa [← hrew]
        _ ≤ D ^ 2 * Real.exp (-(q : ℝ)) := mul_le_mul_of_nonneg_left hpow_exp (by positivity)
        _ ≤ D ^ 2 * Real.exp (1 - 2 * c₁ * D ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg_q) (by positivity)
        _ = Real.exp 1 * (D ^ 2 * Real.exp (-c₁ * D ^ 2)) * Real.exp (-c₁ * D ^ 2) := by
          rw [show (1 - 2 * c₁ * D ^ 2 : ℝ) = 1 + (-c₁ * D ^ 2) + (-c₁ * D ^ 2) by ring,
            Real.exp_add, Real.exp_add]
          ring
        _ ≤ Real.exp 1 * (4 * Real.exp 1 * C₀ ^ 2) * Real.exp (-c₁ * D ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD2_absorb he_pos.le)
            (Real.exp_pos _).le
        _ = (4 * (Real.exp 1) ^ 2) * C₀ ^ 2 * Real.exp (-c₁ * D ^ 2) := by ring
        _ ≤ 64 * C₀ ^ 2 * Real.exp (-c₁ * D ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right he2_le (by positivity))
            (Real.exp_pos _).le
    · have hq0 : q = 0 := by omega
      have hlt1 : D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2) < 1 := by
        have hlt := Nat.lt_floor_add_one (D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2))
        have hfl : Nat.floor (D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2)) = 0 := hq0
        rw [hfl] at hlt; simpa using hlt
      have hcD_lt1 : c₁ * D ^ 2 < 1 := by
        have heq : c₁ * D ^ 2 = (D ^ 2 / (2 * Real.exp 1 * C₀ ^ 2)) / 2 := by
          dsimp only [c₁]
          have hCne : C₀ ≠ 0 := ne_of_gt hC₀
          have hene : Real.exp 1 ≠ 0 := ne_of_gt he_pos
          field_simp [hCne, hene]
          ring
        linarith
      have hone_le : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-c₁ * D ^ 2) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      have hmom2 : ∫ ω, |X ω - oddClip D (X ω)| ^ 2 ∂P ≤ 2 * C₀ ^ 2 := by
        calc
          ∫ ω, |X ω - oddClip D (X ω)| ^ 2 ∂P
              ≤ ∫ ω, |X ω| ^ (2 * 1) ∂P :=
            integral_mono hint2 (hX_int 1 (by norm_num)) fun ω =>
              pow_le_pow_left₀ (abs_nonneg _)
                (sec3_oddClip_props (le_of_lt hD) (X ω)).2.2.2.2 2
          _ ≤ (C₀ * Real.sqrt (2 * ((1 : ℕ) : ℝ))) ^ (2 * 1) := hX_mom 1 (by norm_num)
          _ = 2 * C₀ ^ 2 := by
            rw [Nat.cast_one, mul_one, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      calc
        ∫ ω, |X ω - oddClip D (X ω)| ^ 2 ∂P ≤ 2 * C₀ ^ 2 := hmom2
        _ = 2 * C₀ ^ 2 * 1 := (mul_one _).symm
        _ ≤ 2 * C₀ ^ 2 * (Real.exp 1 * Real.exp (-c₁ * D ^ 2)) :=
          mul_le_mul_of_nonneg_left hone_le (by positivity)
        _ = (2 * Real.exp 1) * C₀ ^ 2 * Real.exp (-c₁ * D ^ 2) := by ring
        _ ≤ 64 * C₀ ^ 2 * Real.exp (-c₁ * D ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            (Real.exp_pos _).le
  refine ⟨hint2, ?_⟩
  calc
    ∫ ω, |X ω - oddClip D (X ω)| ^ 2 ∂P
        ≤ 64 * C₀ ^ 2 * Real.exp (-c₁ * D ^ 2) := h64
    _ ≤ 64 * C₀ ^ 2 * (Real.exp (-subGaussianClipRate C₀ * D ^ 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (8 * C₀ * Real.exp (-subGaussianClipRate C₀ * D ^ 2)) ^ 2 := by ring

private lemma sec3_holder4_four_bounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {g₀ g₁ g₂ g₃ : Ω → ℝ} {B₀ B₁ B₂ B₃ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hm₀ : AEStronglyMeasurable g₀ P) (hm₁ : AEStronglyMeasurable g₁ P)
    (hm₂ : AEStronglyMeasurable g₂ P) (hm₃ : AEStronglyMeasurable g₃ P)
    (hi₀ : Integrable (fun ω => (g₀ ω) ^ 4) P) (hi₁ : Integrable (fun ω => (g₁ ω) ^ 4) P)
    (hi₂ : Integrable (fun ω => (g₂ ω) ^ 4) P) (hi₃ : Integrable (fun ω => (g₃ ω) ^ 4) P)
    (hb₀ : ∫ ω, (g₀ ω) ^ 4 ∂P ≤ B₀ ^ 4) (hb₁ : ∫ ω, (g₁ ω) ^ 4 ∂P ≤ B₁ ^ 4)
    (hb₂ : ∫ ω, (g₂ ω) ^ 4 ∂P ≤ B₂ ^ 4) (hb₃ : ∫ ω, (g₃ ω) ^ 4 ∂P ≤ B₃ ^ 4) :
    Integrable (fun ω => g₀ ω * g₁ ω * g₂ ω * g₃ ω) P ∧
    |∫ ω, g₀ ω * g₁ ω * g₂ ω * g₃ ω ∂P| ≤ B₀ * B₁ * B₂ * B₃ := by
  let g : Fin 4 → Ω → ℝ := fun i => match i with
    | ⟨0, _⟩ => g₀ | ⟨1, _⟩ => g₁ | ⟨2, _⟩ => g₂ | ⟨3, _⟩ => g₃
  have hgm : ∀ i : Fin 4, AEStronglyMeasurable (g i) P := fun i => by
    fin_cases i <;> assumption
  have hgi : ∀ i : Fin 4, Integrable (fun ω => (g i ω) ^ 4) P := fun i => by
    fin_cases i <;> assumption
  have hh := sec3_integral_holder4 P g hgm hgi
  refine ⟨hh.1, ?_⟩
  have hrpow_le : ∀ (A B : ℝ), 0 ≤ A → 0 ≤ B → A ≤ B ^ 4 → A ^ (1 / 4 : ℝ) ≤ B := fun A B hA hB hAB => by
    have h1 := Real.rpow_le_rpow hA hAB (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : (B ^ 4) ^ (1 / 4 : ℝ) = B := by
      rw [← Real.rpow_natCast B 4, ← Real.rpow_mul hB]; norm_num
    rwa [h2] at h1
  have hnn₀ : 0 ≤ ∫ ω, (g₀ ω) ^ 4 ∂P := integral_nonneg fun _ => by positivity
  have hnn₁ : 0 ≤ ∫ ω, (g₁ ω) ^ 4 ∂P := integral_nonneg fun _ => by positivity
  have hnn₂ : 0 ≤ ∫ ω, (g₂ ω) ^ 4 ∂P := integral_nonneg fun _ => by positivity
  have hnn₃ : 0 ≤ ∫ ω, (g₃ ω) ^ 4 ∂P := integral_nonneg fun _ => by positivity
  have h0 := hrpow_le _ _ hnn₀ hB₀ hb₀
  have h1 := hrpow_le _ _ hnn₁ hB₁ hb₁
  have h2 := hrpow_le _ _ hnn₂ hB₂ hb₂
  have h3 := hrpow_le _ _ hnn₃ hB₃ hb₃
  have h01 := mul_le_mul h0 h1 (Real.rpow_nonneg hnn₁ _) hB₀
  have h012 := mul_le_mul h01 h2 (Real.rpow_nonneg hnn₂ _) (mul_nonneg hB₀ hB₁)
  have h0123 := mul_le_mul h012 h3 (Real.rpow_nonneg hnn₃ _) (mul_nonneg (mul_nonneg hB₀ hB₁) hB₂)
  exact le_trans hh.2.2 h0123

private lemma sec3_clip_telescoping_four {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a b : Fin 4 → Ω → ℝ) {C₀ D : ℝ} (hC₀ : 0 < C₀) (hD : 0 < D)
    (ha_meas : ∀ i : Fin 4, AEStronglyMeasurable (a i) P)
    (ha_int : ∀ i : Fin 4, ∀ q : ℕ, 1 ≤ q → Integrable (fun ω => |a i ω| ^ (2 * q)) P)
    (ha_mom : ∀ i : Fin 4, ∀ q : ℕ, 1 ≤ q →
      ∫ ω, |a i ω| ^ (2 * q) ∂P ≤ (C₀ * Real.sqrt (2 * (q : ℝ))) ^ (2 * q))
    (hb : ∀ i : Fin 4, b i = a i ∨ b i = fun ω => oddClip D (a i ω)) :
    |∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P -
      ∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P| ≤
        256 * C₀ ^ 4 * Real.exp (-subGaussianClipRate C₀ * D ^ 2) := by
  have hclip_cont : Continuous (fun r : ℝ => oddClip D r) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hb_meas : ∀ i : Fin 4, AEStronglyMeasurable (b i) P := fun i => by
    rcases hb i with h | h
    · rw [h]; exact ha_meas i
    · rw [h]; exact hclip_cont.comp_aestronglyMeasurable (ha_meas i)
  have hb_abs_le : ∀ i : Fin 4, ∀ ω, |b i ω| ≤ |a i ω| := fun i ω => by
    rcases hb i with h | h
    · rw [h]
    · rw [h]; exact (sec3_oddClip_props (le_of_lt hD) (a i ω)).2.2.1
  have hpow4_abs : ∀ (f : Ω → ℝ) (ω : Ω), (f ω) ^ 4 = |f ω| ^ 4 := fun f ω => by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  have ha4_int : ∀ i : Fin 4, Integrable (fun ω => (a i ω) ^ 4) P := fun i => by
    have heq : (fun ω => (a i ω) ^ 4) = fun ω => |a i ω| ^ (2 * 2) := by
      funext ω; exact hpow4_abs (a i) ω
    rw [heq]; exact ha_int i 2 (by norm_num)
  have ha4_bound : ∀ i : Fin 4, ∫ ω, (a i ω) ^ 4 ∂P ≤ (2 * C₀) ^ 4 := fun i => by
    have heq : (fun ω => (a i ω) ^ 4) = fun ω => |a i ω| ^ (2 * 2) := by
      funext ω; exact hpow4_abs (a i) ω
    rw [heq]
    calc
      ∫ ω, |a i ω| ^ (2 * 2) ∂P ≤ (C₀ * Real.sqrt (2 * ((2 : ℕ) : ℝ))) ^ (2 * 2) :=
        ha_mom i 2 (by norm_num)
      _ = (2 * C₀) ^ 4 := by
        have hsqrt4 : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
          rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsqrt4]; ring
  have hb4_int : ∀ i : Fin 4, Integrable (fun ω => (b i ω) ^ 4) P := fun i => by
    refine (ha4_int i).mono' ((hb_meas i).pow 4) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity), hpow4_abs (b i), hpow4_abs (a i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb_abs_le i ω) 4
  have hb4_bound : ∀ i : Fin 4, ∫ ω, (b i ω) ^ 4 ∂P ≤ (2 * C₀) ^ 4 := fun i =>
    le_trans (integral_mono (hb4_int i) (ha4_int i) fun ω => by
      rw [hpow4_abs (b i), hpow4_abs (a i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb_abs_le i ω) 4) (ha4_bound i)
  set ε := 8 * C₀ * Real.exp (-subGaussianClipRate C₀ * D ^ 2)
  have hε_nn : 0 ≤ ε := by positivity
  have h2C : 0 ≤ 2 * C₀ := by positivity
  have hdiff4 : ∀ i : Fin 4,
      Integrable (fun ω => (a i ω - b i ω) ^ 4) P ∧
      ∫ ω, (a i ω - b i ω) ^ 4 ∂P ≤ ε ^ 4 := fun i => by
    rcases hb i with h | h
    · have hzero : (fun ω => (a i ω - b i ω) ^ 4) = fun _ => (0 : ℝ) := by
        funext ω; rw [h, sub_self, zero_pow (by norm_num)]
      rw [hzero]
      exact ⟨integrable_zero _ _ _, by rw [integral_zero]; positivity⟩
    · have ht := sec3_subgaussian_clip_tail_L4 P hC₀ hD (ha_meas i) (ha_int i) (ha_mom i)
      have heq : (fun ω => (a i ω - b i ω) ^ 4) =
          fun ω => |a i ω - oddClip D (a i ω)| ^ 4 := by
        funext ω; rw [h]; exact hpow4_abs (fun ω => a i ω - oddClip D (a i ω)) ω
      rw [heq]
      exact ⟨ht.1, ht.2.1⟩
  have hdm : ∀ i : Fin 4, AEStronglyMeasurable (fun ω => a i ω - b i ω) P := fun i =>
    (ha_meas i).sub (hb_meas i)
  have hT0 := sec3_holder4_four_bounds P hε_nn h2C h2C h2C
    (hdm 0) (ha_meas 1) (ha_meas 2) (ha_meas 3)
    (hdiff4 0).1 (ha4_int 1) (ha4_int 2) (ha4_int 3)
    (hdiff4 0).2 (ha4_bound 1) (ha4_bound 2) (ha4_bound 3)
  have hT1 := sec3_holder4_four_bounds P h2C hε_nn h2C h2C
    (hb_meas 0) (hdm 1) (ha_meas 2) (ha_meas 3)
    (hb4_int 0) (hdiff4 1).1 (ha4_int 2) (ha4_int 3)
    (hb4_bound 0) (hdiff4 1).2 (ha4_bound 2) (ha4_bound 3)
  have hT2 := sec3_holder4_four_bounds P h2C h2C hε_nn h2C
    (hb_meas 0) (hb_meas 1) (hdm 2) (ha_meas 3)
    (hb4_int 0) (hb4_int 1) (hdiff4 2).1 (ha4_int 3)
    (hb4_bound 0) (hb4_bound 1) (hdiff4 2).2 (ha4_bound 3)
  have hT3 := sec3_holder4_four_bounds P h2C h2C h2C hε_nn
    (hb_meas 0) (hb_meas 1) (hb_meas 2) (hdm 3)
    (hb4_int 0) (hb4_int 1) (hb4_int 2) (hdiff4 3).1
    (hb4_bound 0) (hb4_bound 1) (hb4_bound 2) (hdiff4 3).2
  have ha_prod_int : Integrable (fun ω => a 0 ω * a 1 ω * a 2 ω * a 3 ω) P :=
    (sec3_integral_holder4 P a ha_meas ha4_int).1
  have hb_prod_int : Integrable (fun ω => b 0 ω * b 1 ω * b 2 ω * b 3 ω) P :=
    (sec3_integral_holder4 P b hb_meas hb4_int).1
  have htelesc :
      (fun ω => a 0 ω * a 1 ω * a 2 ω * a 3 ω - b 0 ω * b 1 ω * b 2 ω * b 3 ω) =
      fun ω => (((a 0 ω - b 0 ω) * a 1 ω * a 2 ω * a 3 ω) +
          (b 0 ω * (a 1 ω - b 1 ω) * a 2 ω * a 3 ω)) +
        ((b 0 ω * b 1 ω * (a 2 ω - b 2 ω) * a 3 ω) +
          (b 0 ω * b 1 ω * b 2 ω * (a 3 ω - b 3 ω))) := by
    funext ω; ring
  have h01_int : Integrable (fun ω => ((a 0 ω - b 0 ω) * a 1 ω * a 2 ω * a 3 ω) +
      (b 0 ω * (a 1 ω - b 1 ω) * a 2 ω * a 3 ω)) P := hT0.1.add hT1.1
  have h23_int : Integrable (fun ω => (b 0 ω * b 1 ω * (a 2 ω - b 2 ω) * a 3 ω) +
      (b 0 ω * b 1 ω * b 2 ω * (a 3 ω - b 3 ω))) P := hT2.1.add hT3.1
  rw [← integral_sub ha_prod_int hb_prod_int, htelesc,
    integral_add h01_int h23_int, integral_add hT0.1 hT1.1, integral_add hT2.1 hT3.1]
  have htri :
      |((∫ ω, (a 0 ω - b 0 ω) * a 1 ω * a 2 ω * a 3 ω ∂P) +
          (∫ ω, b 0 ω * (a 1 ω - b 1 ω) * a 2 ω * a 3 ω ∂P)) +
        ((∫ ω, b 0 ω * b 1 ω * (a 2 ω - b 2 ω) * a 3 ω ∂P) +
          (∫ ω, b 0 ω * b 1 ω * b 2 ω * (a 3 ω - b 3 ω) ∂P))| ≤
      (|∫ ω, (a 0 ω - b 0 ω) * a 1 ω * a 2 ω * a 3 ω ∂P| +
          |∫ ω, b 0 ω * (a 1 ω - b 1 ω) * a 2 ω * a 3 ω ∂P|) +
        (|∫ ω, b 0 ω * b 1 ω * (a 2 ω - b 2 ω) * a 3 ω ∂P| +
          |∫ ω, b 0 ω * b 1 ω * b 2 ω * (a 3 ω - b 3 ω) ∂P|) :=
    le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) (abs_add_le _ _))
  have hsum256 : ε * (2 * C₀) * (2 * C₀) * (2 * C₀) +
      2 * C₀ * ε * (2 * C₀) * (2 * C₀) +
      2 * C₀ * (2 * C₀) * ε * (2 * C₀) +
      2 * C₀ * (2 * C₀) * (2 * C₀) * ε =
      256 * C₀ ^ 4 * Real.exp (-subGaussianClipRate C₀ * D ^ 2) := by
    dsimp only [ε]; ring
  linarith only [htri, hT0.2, hT1.2, hT2.2, hT3.2, hsum256]

private lemma sec3_clip_telescoping_pair_prod {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a b : Fin 4 → Ω → ℝ) {C₀ D : ℝ} (hC₀ : 0 < C₀) (hD : 0 < D)
    (ha_meas : ∀ i : Fin 4, AEStronglyMeasurable (a i) P)
    (ha_int : ∀ i : Fin 4, ∀ q : ℕ, 1 ≤ q → Integrable (fun ω => |a i ω| ^ (2 * q)) P)
    (ha_mom : ∀ i : Fin 4, ∀ q : ℕ, 1 ≤ q →
      ∫ ω, |a i ω| ^ (2 * q) ∂P ≤ (C₀ * Real.sqrt (2 * (q : ℝ))) ^ (2 * q))
    (hb : ∀ i : Fin 4, b i = a i ∨ b i = fun ω => oddClip D (a i ω)) :
    |(∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P) -
      (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P)| ≤
        128 * C₀ ^ 4 * Real.exp (-subGaussianClipRate C₀ * D ^ 2) := by
  have hclip_cont : Continuous (fun r : ℝ => oddClip D r) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hb_meas : ∀ i : Fin 4, AEStronglyMeasurable (b i) P := fun i => by
    rcases hb i with h | h
    · rw [h]; exact ha_meas i
    · rw [h]; exact hclip_cont.comp_aestronglyMeasurable (ha_meas i)
  have hb_abs_le : ∀ i : Fin 4, ∀ ω, |b i ω| ≤ |a i ω| := fun i ω => by
    rcases hb i with h | h
    · rw [h]
    · rw [h]; exact (sec3_oddClip_props (le_of_lt hD) (a i ω)).2.2.1
  have hpow2_abs : ∀ (f : Ω → ℝ) (ω : Ω), (f ω) ^ 2 = |f ω| ^ 2 := fun f ω => (sq_abs (f ω)).symm
  have ha2_int : ∀ i : Fin 4, Integrable (fun ω => (a i ω) ^ 2) P := fun i => by
    have heq : (fun ω => (a i ω) ^ 2) = fun ω => |a i ω| ^ (2 * 1) := by
      funext ω; exact hpow2_abs (a i) ω
    rw [heq]; exact ha_int i 1 (by norm_num)
  have ha2_bound : ∀ i : Fin 4, ∫ ω, (a i ω) ^ 2 ∂P ≤ 2 * C₀ ^ 2 := fun i => by
    have heq : (fun ω => (a i ω) ^ 2) = fun ω => |a i ω| ^ (2 * 1) := by
      funext ω; exact hpow2_abs (a i) ω
    rw [heq]
    calc
      ∫ ω, |a i ω| ^ (2 * 1) ∂P ≤ (C₀ * Real.sqrt (2 * ((1 : ℕ) : ℝ))) ^ (2 * 1) :=
        ha_mom i 1 (by norm_num)
      _ = 2 * C₀ ^ 2 := by
        rw [Nat.cast_one, mul_one, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hb2_int : ∀ i : Fin 4, Integrable (fun ω => (b i ω) ^ 2) P := fun i => by
    refine (ha2_int i).mono' ((hb_meas i).pow 2) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity), hpow2_abs (b i), hpow2_abs (a i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb_abs_le i ω) 2
  have hb2_bound : ∀ i : Fin 4, ∫ ω, (b i ω) ^ 2 ∂P ≤ 2 * C₀ ^ 2 := fun i =>
    le_trans (integral_mono (hb2_int i) (ha2_int i) fun ω => by
      rw [hpow2_abs (b i), hpow2_abs (a i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb_abs_le i ω) 2) (ha2_bound i)
  set ε := 8 * C₀ * Real.exp (-subGaussianClipRate C₀ * D ^ 2)
  have hε_pos : 0 < ε := by positivity
  have hdiff2 : ∀ i : Fin 4,
      Integrable (fun ω => (a i ω - b i ω) ^ 2) P ∧
      ∫ ω, (a i ω - b i ω) ^ 2 ∂P ≤ ε ^ 2 := fun i => by
    rcases hb i with h | h
    · have hzero : (fun ω => (a i ω - b i ω) ^ 2) = fun _ => (0 : ℝ) := by
        funext ω; rw [h, sub_self, zero_pow (by norm_num)]
      rw [hzero]
      exact ⟨integrable_zero _ _ _, by rw [integral_zero]; positivity⟩
    · have ht := sec3_subgaussian_clip_tail_L2 P hC₀ hD (ha_meas i) (ha_int i) (ha_mom i)
      have heq : (fun ω => (a i ω - b i ω) ^ 2) =
          fun ω => |a i ω - oddClip D (a i ω)| ^ 2 := by
        funext ω; rw [h]; exact hpow2_abs (fun ω => a i ω - oddClip D (a i ω)) ω
      rw [heq]
      exact ⟨ht.1, ht.2⟩
  have hpair_diff : ∀ i j : Fin 4,
      |∫ ω, a i ω * a j ω ∂P - ∫ ω, b i ω * b j ω ∂P| ≤
        32 * C₀ ^ 2 * Real.exp (-subGaussianClipRate C₀ * D ^ 2) := by
    intro i j
    have haij := sec3_integral_cauchy_schwarz P (ha_meas i) (ha_meas j) (ha2_int i) (ha2_int j)
    have hbij := sec3_integral_cauchy_schwarz P (hb_meas i) (hb_meas j) (hb2_int i) (hb2_int j)
    have hdm_i : AEStronglyMeasurable (fun ω => a i ω - b i ω) P := (ha_meas i).sub (hb_meas i)
    have hdm_j : AEStronglyMeasurable (fun ω => a j ω - b j ω) P := (ha_meas j).sub (hb_meas j)
    have h1 := sec3_integral_cauchy_schwarz P hdm_i (ha_meas j) (hdiff2 i).1 (ha2_int j)
    have h2 := sec3_integral_cauchy_schwarz P (hb_meas i) hdm_j (hb2_int i) (hdiff2 j).1
    have hsub : (fun ω => a i ω * a j ω - b i ω * b j ω) =
        fun ω => (a i ω - b i ω) * a j ω + b i ω * (a j ω - b j ω) := by
      funext ω; ring
    rw [← integral_sub haij.1 hbij.1, hsub, integral_add h1.1 h2.1]
    have hsqrt_e1 : Real.sqrt (∫ ω, (a i ω - b i ω) ^ 2 ∂P) ≤ ε := by
      rw [← Real.sqrt_sq hε_pos.le]; exact Real.sqrt_le_sqrt (hdiff2 i).2
    have hsqrt_e2 : Real.sqrt (∫ ω, (a j ω - b j ω) ^ 2 ∂P) ≤ ε := by
      rw [← Real.sqrt_sq hε_pos.le]; exact Real.sqrt_le_sqrt (hdiff2 j).2
    have hsqrt_a : Real.sqrt (∫ ω, (a j ω) ^ 2 ∂P) ≤ 2 * C₀ := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * C₀)]
      exact Real.sqrt_le_sqrt (by linarith only [ha2_bound j, sq_nonneg C₀])
    have hsqrt_b : Real.sqrt (∫ ω, (b i ω) ^ 2 ∂P) ≤ 2 * C₀ := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * C₀)]
      exact Real.sqrt_le_sqrt (by linarith only [hb2_bound i, sq_nonneg C₀])
    have hb1 : |∫ ω, (a i ω - b i ω) * a j ω ∂P| ≤ ε * (2 * C₀) :=
      le_trans h1.2.2 (mul_le_mul hsqrt_e1 hsqrt_a (Real.sqrt_nonneg _) hε_pos.le)
    have hb2 : |∫ ω, b i ω * (a j ω - b j ω) ∂P| ≤ (2 * C₀) * ε :=
      le_trans h2.2.2 (mul_le_mul hsqrt_b hsqrt_e2 (Real.sqrt_nonneg _) (by positivity))
    have hε_eq : ε * (2 * C₀) + (2 * C₀) * ε =
        32 * C₀ ^ 2 * Real.exp (-subGaussianClipRate C₀ * D ^ 2) := by
      dsimp only [ε]; ring
    linarith only [hb1, hb2, hε_eq,
      abs_add_le (∫ ω, (a i ω - b i ω) * a j ω ∂P) (∫ ω, b i ω * (a j ω - b j ω) ∂P)]
  have ha_pair_bd : ∀ i j : Fin 4, |∫ ω, a i ω * a j ω ∂P| ≤ 2 * C₀ ^ 2 := fun i j => by
    have hcs := sec3_integral_cauchy_schwarz P (ha_meas i) (ha_meas j) (ha2_int i) (ha2_int j)
    calc
      |∫ ω, a i ω * a j ω ∂P|
          ≤ Real.sqrt (∫ ω, (a i ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (a j ω) ^ 2 ∂P) := hcs.2.2
      _ ≤ Real.sqrt (2 * C₀ ^ 2) * Real.sqrt (2 * C₀ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt (ha2_bound i)) (Real.sqrt_le_sqrt (ha2_bound j))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 * C₀ ^ 2 := Real.mul_self_sqrt (by positivity)
  have hb_pair_bd : ∀ i j : Fin 4, |∫ ω, b i ω * b j ω ∂P| ≤ 2 * C₀ ^ 2 := fun i j => by
    have hcs := sec3_integral_cauchy_schwarz P (hb_meas i) (hb_meas j) (hb2_int i) (hb2_int j)
    calc
      |∫ ω, b i ω * b j ω ∂P|
          ≤ Real.sqrt (∫ ω, (b i ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (b j ω) ^ 2 ∂P) := hcs.2.2
      _ ≤ Real.sqrt (2 * C₀ ^ 2) * Real.sqrt (2 * C₀ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt (hb2_bound i)) (Real.sqrt_le_sqrt (hb2_bound j))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 * C₀ ^ 2 := Real.mul_self_sqrt (by positivity)
  have hsplit :
      (∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P) -
        (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P) =
      ((∫ ω, a 0 ω * a 1 ω ∂P) - (∫ ω, b 0 ω * b 1 ω ∂P)) * (∫ ω, a 2 ω * a 3 ω ∂P) +
        (∫ ω, b 0 ω * b 1 ω ∂P) * ((∫ ω, a 2 ω * a 3 ω ∂P) - (∫ ω, b 2 ω * b 3 ω ∂P)) := by
    ring
  rw [hsplit]
  have ht1 : |((∫ ω, a 0 ω * a 1 ω ∂P) - (∫ ω, b 0 ω * b 1 ω ∂P)) *
      (∫ ω, a 2 ω * a 3 ω ∂P)| ≤
      (32 * C₀ ^ 2 * Real.exp (-subGaussianClipRate C₀ * D ^ 2)) * (2 * C₀ ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul (hpair_diff 0 1) (ha_pair_bd 2 3) (abs_nonneg _) (by positivity)
  have ht2 : |(∫ ω, b 0 ω * b 1 ω ∂P) *
      ((∫ ω, a 2 ω * a 3 ω ∂P) - (∫ ω, b 2 ω * b 3 ω ∂P))| ≤
      (2 * C₀ ^ 2) * (32 * C₀ ^ 2 * Real.exp (-subGaussianClipRate C₀ * D ^ 2)) := by
    rw [abs_mul]
    exact mul_le_mul (hb_pair_bd 0 1) (hpair_diff 2 3) (abs_nonneg _) (by positivity)
  have htri := abs_add_le
    (((∫ ω, a 0 ω * a 1 ω ∂P) - (∫ ω, b 0 ω * b 1 ω ∂P)) * (∫ ω, a 2 ω * a 3 ω ∂P))
    ((∫ ω, b 0 ω * b 1 ω ∂P) * ((∫ ω, a 2 ω * a 3 ω ∂P) - (∫ ω, b 2 ω * b 3 ω ∂P)))
  have h128 : (32 * C₀ ^ 2 * Real.exp (-subGaussianClipRate C₀ * D ^ 2)) * (2 * C₀ ^ 2) +
      (2 * C₀ ^ 2) * (32 * C₀ ^ 2 * Real.exp (-subGaussianClipRate C₀ * D ^ 2)) =
      128 * C₀ ^ 4 * Real.exp (-subGaussianClipRate C₀ * D ^ 2) := by ring
  linarith only [htri, ht1, ht2, h128]

/-- Telescoping odd-clipping error bound for both `E[a₀ a₁ a₂ a₃]` and
`E[a₀ a₁ a₂ a₃] - E[a₀ a₁] E[a₂ a₃]` via 4-factor Hölder and Cauchy–Schwarz (Section 3, Lemma 3.1). -/
theorem sec3_clip_telescoping_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a b : Fin 4 → Ω → ℝ) {C₀ D : ℝ} (hC₀ : 0 < C₀) (hD : 0 < D)
    (ha_meas : ∀ i : Fin 4, AEStronglyMeasurable (a i) P)
    (ha_int : ∀ i : Fin 4, ∀ q : ℕ, 1 ≤ q → Integrable (fun ω => |a i ω| ^ (2 * q)) P)
    (ha_mom : ∀ i : Fin 4, ∀ q : ℕ, 1 ≤ q →
      ∫ ω, |a i ω| ^ (2 * q) ∂P ≤ (C₀ * Real.sqrt (2 * (q : ℝ))) ^ (2 * q))
    (hb : ∀ i : Fin 4, b i = a i ∨ b i = fun ω => oddClip D (a i ω)) :
    |∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P -
      ∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P| ≤
        256 * C₀ ^ 4 * Real.exp (-subGaussianClipRate C₀ * D ^ 2) ∧
    |(∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P) -
      (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P)| ≤
        128 * C₀ ^ 4 * Real.exp (-subGaussianClipRate C₀ * D ^ 2) ∧
    |((∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P) -
        (∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P)) -
      ((∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P) -
        (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P))| ≤
        384 * C₀ ^ 4 * Real.exp (-subGaussianClipRate C₀ * D ^ 2) := by
  have herr4 := sec3_clip_telescoping_four P a b hC₀ hD ha_meas ha_int ha_mom hb
  have herr2 := sec3_clip_telescoping_pair_prod P a b hC₀ hD ha_meas ha_int ha_mom hb
  refine ⟨herr4, herr2, ?_⟩
  have hcomb :
      ((∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P) -
        (∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P)) -
      ((∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P) -
        (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P)) =
      ((∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P) - (∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P)) -
      ((∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P) -
        (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P)) := by
    ring
  rw [hcomb]
  have htri := abs_sub
    ((∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P) - (∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P))
    ((∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P) -
      (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P))
  linarith only [htri, herr4, herr2]

/-- Quadratic odd-clipping tail `C_err exp(-c_clip (1 + d)²)` is dominated by the target
linear-exponent bound `C_tail exp(-M(g₁ + g₃) - 2γ g₂)` uniformly in `γ ∈ (0, m)` (Section 3, Lemma 3.1). -/
theorem sec3_clip_tail_le_gap_exp
    (C_err c_clip m M γ g₁ g₂ g₃ d : ℝ)
    (hCerr : 0 ≤ C_err) (hc : 0 < c_clip) (hm : 0 < m) (hM : 2 * m < M)
    (hγ0 : 0 < γ) (hγm : γ < m)
    (_hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (_hg₃ : 0 ≤ g₃) (hd : g₁ + g₂ + g₃ ≤ d) :
    C_err * Real.exp (-c_clip * (1 + d) ^ 2) ≤
      (C_err * Real.exp (M ^ 2 / (4 * c_clip))) *
        Real.exp (-M * (g₁ + g₃) - 2 * γ * g₂) := by
  have hlin : M * (g₁ + g₃) + 2 * γ * g₂ ≤ M * (1 + d) := by nlinarith
  have hsq : -c_clip * (1 + d) ^ 2 ≤ M ^ 2 / (4 * c_clip) - M * (1 + d) := by
    have hcomp : 0 ≤ (2 * c_clip * (1 + d) - M) ^ 2 := sq_nonneg _
    have h4 : 0 < 4 * c_clip := by positivity
    rw [le_sub_iff_add_le, ← sub_nonneg]
    have hrew : M ^ 2 / (4 * c_clip) - (-c_clip * (1 + d) ^ 2 + M * (1 + d)) =
        (2 * c_clip * (1 + d) - M) ^ 2 / (4 * c_clip) := by
      field_simp [ne_of_gt hc]
      ring
    rw [hrew]
    exact div_nonneg hcomp (le_of_lt h4)
  have hexp : -c_clip * (1 + d) ^ 2 ≤
      M ^ 2 / (4 * c_clip) + (-M * (g₁ + g₃) - 2 * γ * g₂) := by linarith
  calc
    C_err * Real.exp (-c_clip * (1 + d) ^ 2)
        ≤ C_err * Real.exp (M ^ 2 / (4 * c_clip) + (-M * (g₁ + g₃) - 2 * γ * g₂)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hCerr
    _ = (C_err * Real.exp (M ^ 2 / (4 * c_clip))) *
        Real.exp (-M * (g₁ + g₃) - 2 * γ * g₂) := by
      rw [Real.exp_add]; ring

/-! #### Part 3: All 8 Slab-Cut Cases Assembly & Derivation of the Axis Gap Bound -/

private lemma interiorCount_le_two (g₁ g₂ g₃ : ℝ) : interiorCount g₁ g₂ g₃ ≤ 2 := by
  unfold interiorCount
  split_ifs <;> norm_num

private lemma sub_activeCut_le_four {g : ℝ} (_hg : 0 ≤ g) : g - activeCut g ≤ 4 := by
  unfold activeCut
  split_ifs with h
  · linarith
  · push Not at h; linarith

private lemma interiorClip_choice {Ω : Type*} (D g₁ g₂ g₃ : ℝ) (a : Fin 4 → Ω → ℝ) :
    ∀ i : Fin 4, interiorClip D g₁ g₂ g₃ a i = a i ∨
      interiorClip D g₁ g₂ g₃ a i = fun ω => oddClip D (a i ω) := by
  intro i
  fin_cases i
  · exact Or.inl rfl
  · dsimp only [interiorClip]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · dsimp only [interiorClip]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

private lemma sec3_four_moment_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {C₀ : ℝ} (hC₀ : 0 < C₀) (a : Fin 4 → Ω → ℝ)
    (ha_meas : ∀ i : Fin 4, AEStronglyMeasurable (a i) P)
    (ha_int : ∀ i : Fin 4, ∀ q : ℕ, 1 ≤ q → Integrable (fun ω => |a i ω| ^ (2 * q)) P)
    (ha_mom : ∀ i : Fin 4, ∀ q : ℕ, 1 ≤ q →
      ∫ ω, |a i ω| ^ (2 * q) ∂P ≤ (C₀ * Real.sqrt (2 * (q : ℝ))) ^ (2 * q)) :
    |∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P| ≤ 16 * C₀ ^ 4 := by
  have hpow4_abs : ∀ (i : Fin 4) (ω : Ω), (a i ω) ^ 4 = |a i ω| ^ (2 * 2) := fun i ω => by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  have ha4_int : ∀ i : Fin 4, Integrable (fun ω => (a i ω) ^ 4) P := fun i => by
    have heq : (fun ω => (a i ω) ^ 4) = fun ω => |a i ω| ^ (2 * 2) := funext (hpow4_abs i)
    rw [heq]; exact ha_int i 2 (by norm_num)
  have ha4_bd : ∀ i : Fin 4, ∫ ω, (a i ω) ^ 4 ∂P ≤ (2 * C₀) ^ 4 := fun i => by
    have heq : (fun ω => (a i ω) ^ 4) = fun ω => |a i ω| ^ (2 * 2) := funext (hpow4_abs i)
    rw [heq]
    calc
      ∫ ω, |a i ω| ^ (2 * 2) ∂P ≤ (C₀ * Real.sqrt (2 * ((2 : ℕ) : ℝ))) ^ (2 * 2) :=
        ha_mom i 2 (by norm_num)
      _ = (2 * C₀) ^ 4 := by
        have hsqrt4 : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
          rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsqrt4]; ring
  have hh4 := sec3_integral_holder4 P a ha_meas ha4_int
  have hnn : ∀ i : Fin 4, 0 ≤ ∫ ω, (a i ω) ^ 4 ∂P := fun _ =>
    integral_nonneg fun _ => by positivity
  have hsub : ∀ i : Fin 4, (∫ ω, (a i ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) ≤ 2 * C₀ := fun i => by
    have h1 := Real.rpow_le_rpow (hnn i) (ha4_bd i) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((2 * C₀) ^ 4) ^ (1 / 4 : ℝ) = 2 * C₀ := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
    rwa [h2] at h1
  have h01 := mul_le_mul (hsub 0) (hsub 1) (Real.rpow_nonneg (hnn 1) _) (by positivity)
  have h012 := mul_le_mul h01 (hsub 2) (Real.rpow_nonneg (hnn 2) _) (by positivity)
  have h0123 := mul_le_mul h012 (hsub 3) (Real.rpow_nonneg (hnn 3) _) (by positivity)
  calc
    |∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P|
        ≤ (∫ ω, (a 0 ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) * (∫ ω, (a 1 ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) *
          (∫ ω, (a 2 ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) * (∫ ω, (a 3 ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) :=
      hh4.2.2
    _ ≤ 2 * C₀ * (2 * C₀) * (2 * C₀) * (2 * C₀) := h0123
    _ = 16 * C₀ ^ 4 := by ring

/-- Full assembly across all 8 slab-cut cases (`g₁, g₂, g₃` each `≤ 4` vs `> 4`, Section 3, Lemma 3.1):
combines the crossing/small-middle pairing bounds, sub-Gaussian odd-clipping telescoping errors,
the 0-cut fourth-moment bound (`16 C₀⁴`), and the 7 active-cut clipped slab-propagation bounds
into a single uniform-in-`γ` estimate `C (1 + d)² exp(-M(g₁ + g₃) - 2γ g₂)`. -/
theorem sec3_eight_slab_cases_assembly {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (t : Fin 4 → ℝ) (ht01 : t 0 ≤ t 1) (ht12 : t 1 ≤ t 2) (ht23 : t 2 ≤ t 3)
    (d m M γ C₀ C₂ B_slab : ℝ)
    (hd : (t 1 - t 0) + (t 2 - t 1) + (t 3 - t 2) ≤ d)
    (hm : 0 < m) (hM : 2 * m < M) (hγ0 : 0 < γ) (hγm : γ < m)
    (hC₀ : 0 < C₀) (hC₂ : 0 ≤ C₂) (hB : 0 ≤ B_slab)
    (a : Fin 4 → Ω → ℝ)
    (ha_meas : ∀ i : Fin 4, AEStronglyMeasurable (a i) P)
    (ha_int : ∀ i : Fin 4, ∀ q : ℕ, 1 ≤ q → Integrable (fun ω => |a i ω| ^ (2 * q)) P)
    (ha_mom : ∀ i : Fin 4, ∀ q : ℕ, 1 ≤ q →
      ∫ ω, |a i ω| ^ (2 * q) ∂P ≤ (C₀ * Real.sqrt (2 * (q : ℝ))) ^ (2 * q))
    (hcov : ∀ i j : Fin 4, i ≠ j →
      |∫ ω, a i ω * a j ω ∂P| ≤ C₂ * Real.exp (-M * |t i - t j|))
    (hslab_no_mid :
      let g₁ := t 1 - t 0; let g₂ := t 2 - t 1; let g₃ := t 3 - t 2
      let b := interiorClip (1 + d) g₁ g₂ g₃ a
      g₂ ≤ 4 → (4 < g₁ ∨ 4 < g₃) →
        |∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P| ≤
          B_slab * (1 + d) ^ (interiorCount g₁ g₂ g₃) *
            Real.exp (-M * (activeCut g₁ + activeCut g₃)))
    (hslab_mid :
      let g₁ := t 1 - t 0; let g₂ := t 2 - t 1; let g₃ := t 3 - t 2
      let b := interiorClip (1 + d) g₁ g₂ g₃ a
      4 < g₂ →
        |(∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P) -
          (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P)| ≤
          B_slab * (1 + d) ^ (interiorCount g₁ g₂ g₃) *
            Real.exp (-M * (activeCut g₁ + activeCut g₃) - 2 * γ * activeCut g₂)) :
    let g₁ := t 1 - t 0
    let g₂ := t 2 - t 1
    let g₃ := t 3 - t 2
    |ursell4 P a| ≤
      (max (16 * C₀ ^ 4) B_slab * Real.exp (8 * M + 8 * m) +
        384 * C₀ ^ 4 * Real.exp (M ^ 2 / (4 * subGaussianClipRate C₀)) +
        (2 + Real.exp (8 * m)) * C₂ ^ 2) *
      (1 + d) ^ 2 * Real.exp (-M * (g₁ + g₃) - 2 * γ * g₂) := by
  intro g₁ g₂ g₃
  dsimp only at hslab_no_mid hslab_mid
  have hg₁ : 0 ≤ g₁ := by dsimp only [g₁]; linarith
  have hg₂ : 0 ≤ g₂ := by dsimp only [g₂]; linarith
  have hg₃ : 0 ≤ g₃ := by dsimp only [g₃]; linarith
  have hd_nn : 0 ≤ d := by linarith
  set D := 1 + d
  have hD1 : 1 ≤ D := by dsimp only [D]; linarith
  have hD_pos : 0 < D := by linarith
  have h1_le_D2 : (1 : ℝ) ≤ D ^ 2 := by nlinarith
  have hDpow_le : D ^ (interiorCount g₁ g₂ g₃) ≤ D ^ 2 :=
    pow_le_pow_right₀ hD1 (interiorCount_le_two g₁ g₂ g₃)
  have hcut_loss :
      -M * (activeCut g₁ + activeCut g₃) - 2 * γ * activeCut g₂ ≤
        (8 * M + 8 * m) + (-M * (g₁ + g₃) - 2 * γ * g₂) := by
    have h1 := sub_activeCut_le_four hg₁
    have h2 := sub_activeCut_le_four hg₂
    have h3 := sub_activeCut_le_four hg₃
    have hM_pos : 0 < M := by linarith
    nlinarith
  have hcut_exp :
      Real.exp (-M * (activeCut g₁ + activeCut g₃) - 2 * γ * activeCut g₂) ≤
        Real.exp (8 * M + 8 * m) * Real.exp (-M * (g₁ + g₃) - 2 * γ * g₂) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hcut_loss
  have hpair := sec3_crossing_and_small_middle_pairings t ht01 ht12 ht23 m M γ C₂
    hm hM hγ0 hγm hC₂ (fun i j => ∫ ω, a i ω * a j ω ∂P) hcov
  set b := interiorClip D g₁ g₂ g₃ a
  have hclip_err := sec3_clip_telescoping_error P a b hC₀ hD_pos ha_meas ha_int ha_mom
    (interiorClip_choice D g₁ g₂ g₃ a)
  have hrate_pos : 0 < subGaussianClipRate C₀ := by
    unfold subGaussianClipRate
    have := Real.exp_pos 1
    positivity
  have htail_dom := sec3_clip_tail_le_gap_exp (384 * C₀ ^ 4) (subGaussianClipRate C₀)
    m M γ g₁ g₂ g₃ d (by positivity) hrate_pos hm hM hγ0 hγm hg₁ hg₂ hg₃ hd
  set E_target := Real.exp (-M * (g₁ + g₃) - 2 * γ * g₂)
  have hE_pos : 0 < E_target := Real.exp_pos _
  have hB_le : B_slab ≤ max (16 * C₀ ^ 4) B_slab := le_max_right _ _
  have hM4_le : 16 * C₀ ^ 4 ≤ max (16 * C₀ ^ 4) B_slab := le_max_left _ _
  have hmax_nn : 0 ≤ max (16 * C₀ ^ 4) B_slab := le_trans hB hB_le
  have hsum_rhs :
      (max (16 * C₀ ^ 4) B_slab * Real.exp (8 * M + 8 * m) +
        384 * C₀ ^ 4 * Real.exp (M ^ 2 / (4 * subGaussianClipRate C₀)) +
        (2 + Real.exp (8 * m)) * C₂ ^ 2) * D ^ 2 * E_target =
      max (16 * C₀ ^ 4) B_slab * Real.exp (8 * M + 8 * m) * D ^ 2 * E_target +
        384 * C₀ ^ 4 * Real.exp (M ^ 2 / (4 * subGaussianClipRate C₀)) * D ^ 2 * E_target +
        (2 + Real.exp (8 * m)) * C₂ ^ 2 * D ^ 2 * E_target := by ring
  change |ursell4 P a| ≤
    (max (16 * C₀ ^ 4) B_slab * Real.exp (8 * M + 8 * m) +
      384 * C₀ ^ 4 * Real.exp (M ^ 2 / (4 * subGaussianClipRate C₀)) +
      (2 + Real.exp (8 * m)) * C₂ ^ 2) * D ^ 2 * E_target
  rw [hsum_rhs]
  by_cases hmid : 4 < g₂
  · -- Cases (F,T,F), (T,T,F), (F,T,T), (T,T,T): middle cut active
    have hslab := hslab_mid hmid
    have hslab_bd :
        |(∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P) -
          (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P)| ≤
        max (16 * C₀ ^ 4) B_slab * Real.exp (8 * M + 8 * m) * D ^ 2 * E_target := by
      calc
        |(∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P) -
            (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P)|
            ≤ B_slab * D ^ (interiorCount g₁ g₂ g₃) *
              Real.exp (-M * (activeCut g₁ + activeCut g₃) - 2 * γ * activeCut g₂) := hslab
        _ ≤ max (16 * C₀ ^ 4) B_slab * D ^ 2 *
              (Real.exp (8 * M + 8 * m) * E_target) :=
          mul_le_mul (mul_le_mul hB_le hDpow_le (by positivity) hmax_nn)
            hcut_exp (Real.exp_pos _).le (by positivity)
        _ = max (16 * C₀ ^ 4) B_slab * Real.exp (8 * M + 8 * m) * D ^ 2 * E_target := by ring
    have herr_bd :
        |((∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P) -
            (∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P)) -
          ((∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P) -
            (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P))| ≤
        384 * C₀ ^ 4 * Real.exp (M ^ 2 / (4 * subGaussianClipRate C₀)) * D ^ 2 * E_target := by
      calc
        _ ≤ 384 * C₀ ^ 4 * Real.exp (-subGaussianClipRate C₀ * D ^ 2) := hclip_err.2.2
        _ ≤ 384 * C₀ ^ 4 * Real.exp (M ^ 2 / (4 * subGaussianClipRate C₀)) * E_target := htail_dom
        _ = 384 * C₀ ^ 4 * Real.exp (M ^ 2 / (4 * subGaussianClipRate C₀)) * 1 * E_target := by ring
        _ ≤ 384 * C₀ ^ 4 * Real.exp (M ^ 2 / (4 * subGaussianClipRate C₀)) * D ^ 2 * E_target :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1_le_D2 (by positivity)) hE_pos.le
    have hsplit : ursell4 P a =
        (((∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P) -
            (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P)) +
          (((∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P) -
              (∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P)) -
            ((∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P) -
              (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P)))) -
        ((∫ ω, a 0 ω * a 2 ω ∂P) * (∫ ω, a 1 ω * a 3 ω ∂P) +
          (∫ ω, a 0 ω * a 3 ω ∂P) * (∫ ω, a 1 ω * a 2 ω ∂P)) := by
      unfold ursell4; ring
    have htri : |ursell4 P a| ≤
        |(∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P) -
          (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P)| +
        |((∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P) -
            (∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P)) -
          ((∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P) -
            (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P))| +
        |(∫ ω, a 0 ω * a 2 ω ∂P) * (∫ ω, a 1 ω * a 3 ω ∂P)| +
        |(∫ ω, a 0 ω * a 3 ω ∂P) * (∫ ω, a 1 ω * a 2 ω ∂P)| := by
      rw [hsplit]
      have h1 := abs_sub
        (((∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P) -
            (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P)) +
          (((∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P) -
              (∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P)) -
            ((∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P) -
              (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P))))
        ((∫ ω, a 0 ω * a 2 ω ∂P) * (∫ ω, a 1 ω * a 3 ω ∂P) +
          (∫ ω, a 0 ω * a 3 ω ∂P) * (∫ ω, a 1 ω * a 2 ω ∂P))
      have h2 := abs_add_le
        ((∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P) -
          (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P))
        (((∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P) -
            (∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P)) -
          ((∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P) -
            (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P)))
      have h3 := abs_add_le
        ((∫ ω, a 0 ω * a 2 ω ∂P) * (∫ ω, a 1 ω * a 3 ω ∂P))
        ((∫ ω, a 0 ω * a 3 ω ∂P) * (∫ ω, a 1 ω * a 2 ω ∂P))
      linarith only [h1, h2, h3]
    have hpair_bd :
        |(∫ ω, a 0 ω * a 2 ω ∂P) * (∫ ω, a 1 ω * a 3 ω ∂P)| +
          |(∫ ω, a 0 ω * a 3 ω ∂P) * (∫ ω, a 1 ω * a 2 ω ∂P)| ≤
        (2 + Real.exp (8 * m)) * C₂ ^ 2 * D ^ 2 * E_target := by
      have h1 := hpair.2.1
      have h2 := hpair.2.2.2.1
      have hpos_ex : 0 ≤ Real.exp (8 * m) * C₂ ^ 2 * E_target := by positivity
      have hsum : |(∫ ω, a 0 ω * a 2 ω ∂P) * (∫ ω, a 1 ω * a 3 ω ∂P)| +
          |(∫ ω, a 0 ω * a 3 ω ∂P) * (∫ ω, a 1 ω * a 2 ω ∂P)| ≤
          (2 + Real.exp (8 * m)) * C₂ ^ 2 * E_target := by
        linarith only [h1, h2, hpos_ex,
          show (2 + Real.exp (8 * m)) * C₂ ^ 2 * E_target =
            C₂ ^ 2 * E_target + C₂ ^ 2 * E_target + Real.exp (8 * m) * C₂ ^ 2 * E_target by ring]
      calc
        _ ≤ (2 + Real.exp (8 * m)) * C₂ ^ 2 * E_target := hsum
        _ = (2 + Real.exp (8 * m)) * C₂ ^ 2 * 1 * E_target := by ring
        _ ≤ (2 + Real.exp (8 * m)) * C₂ ^ 2 * D ^ 2 * E_target :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1_le_D2 (by positivity)) hE_pos.le
    linarith only [htri, hslab_bd, herr_bd, hpair_bd]
  · -- Cases with g₂ ≤ 4
    push Not at hmid
    have hpair_all :
        |(∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P)| +
          |(∫ ω, a 0 ω * a 2 ω ∂P) * (∫ ω, a 1 ω * a 3 ω ∂P)| +
          |(∫ ω, a 0 ω * a 3 ω ∂P) * (∫ ω, a 1 ω * a 2 ω ∂P)| ≤
        (2 + Real.exp (8 * m)) * C₂ ^ 2 * D ^ 2 * E_target := by
      have hdirect := hpair.2.2.2.2 hmid
      have h1 := hpair.2.1
      have h2 := hpair.2.2.2.1
      have hsum :
          |(∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P)| +
            |(∫ ω, a 0 ω * a 2 ω ∂P) * (∫ ω, a 1 ω * a 3 ω ∂P)| +
            |(∫ ω, a 0 ω * a 3 ω ∂P) * (∫ ω, a 1 ω * a 2 ω ∂P)| ≤
          (2 + Real.exp (8 * m)) * C₂ ^ 2 * E_target := by
        linarith only [h1, h2, hdirect,
          show (2 + Real.exp (8 * m)) * C₂ ^ 2 * E_target =
            C₂ ^ 2 * Real.exp (8 * m) * E_target + C₂ ^ 2 * E_target + C₂ ^ 2 * E_target by ring]
      calc
        _ ≤ (2 + Real.exp (8 * m)) * C₂ ^ 2 * E_target := hsum
        _ = (2 + Real.exp (8 * m)) * C₂ ^ 2 * 1 * E_target := by ring
        _ ≤ (2 + Real.exp (8 * m)) * C₂ ^ 2 * D ^ 2 * E_target :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1_le_D2 (by positivity)) hE_pos.le
    have hurs_tri : |ursell4 P a| ≤
        |∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P| +
        |(∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P)| +
        |(∫ ω, a 0 ω * a 2 ω ∂P) * (∫ ω, a 1 ω * a 3 ω ∂P)| +
        |(∫ ω, a 0 ω * a 3 ω ∂P) * (∫ ω, a 1 ω * a 2 ω ∂P)| := by
      unfold ursell4
      have h1 := abs_sub
        ((∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P) -
          (∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P) -
          (∫ ω, a 0 ω * a 2 ω ∂P) * (∫ ω, a 1 ω * a 3 ω ∂P))
        ((∫ ω, a 0 ω * a 3 ω ∂P) * (∫ ω, a 1 ω * a 2 ω ∂P))
      have h2 := abs_sub
        ((∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P) -
          (∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P))
        ((∫ ω, a 0 ω * a 2 ω ∂P) * (∫ ω, a 1 ω * a 3 ω ∂P))
      have h3 := abs_sub
        (∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P)
        ((∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P))
      linarith only [h1, h2, h3]
    by_cases houter : 4 < g₁ ∨ 4 < g₃
    · -- Cases (T,F,F), (F,F,T), (T,F,T): outer cut(s) active, no middle cut
      have hact2 : activeCut g₂ = 0 :=
        ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hmid))
      have hslab := hslab_no_mid hmid houter
      have hslab_bd : |∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P| ≤
          max (16 * C₀ ^ 4) B_slab * Real.exp (8 * M + 8 * m) * D ^ 2 * E_target := by
        have hcut_exp' : Real.exp (-M * (activeCut g₁ + activeCut g₃)) ≤
            Real.exp (8 * M + 8 * m) * E_target := by
          simpa [hact2] using hcut_exp
        calc
          |∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P|
              ≤ B_slab * D ^ (interiorCount g₁ g₂ g₃) *
                Real.exp (-M * (activeCut g₁ + activeCut g₃)) := hslab
          _ ≤ max (16 * C₀ ^ 4) B_slab * D ^ 2 *
                (Real.exp (8 * M + 8 * m) * E_target) :=
            mul_le_mul (mul_le_mul hB_le hDpow_le (by positivity) hmax_nn)
              hcut_exp' (Real.exp_pos _).le (by positivity)
          _ = max (16 * C₀ ^ 4) B_slab * Real.exp (8 * M + 8 * m) * D ^ 2 * E_target := by ring
      have herr_bd :
          |∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P -
            ∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P| ≤
          384 * C₀ ^ 4 * Real.exp (M ^ 2 / (4 * subGaussianClipRate C₀)) * D ^ 2 * E_target := by
        calc
          _ ≤ 256 * C₀ ^ 4 * Real.exp (-subGaussianClipRate C₀ * D ^ 2) := hclip_err.1
          _ ≤ 384 * C₀ ^ 4 * Real.exp (-subGaussianClipRate C₀ * D ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hC₀.le 4))
              (Real.exp_pos _).le
          _ ≤ 384 * C₀ ^ 4 * Real.exp (M ^ 2 / (4 * subGaussianClipRate C₀)) * E_target := htail_dom
          _ = 384 * C₀ ^ 4 * Real.exp (M ^ 2 / (4 * subGaussianClipRate C₀)) * 1 * E_target := by ring
          _ ≤ 384 * C₀ ^ 4 * Real.exp (M ^ 2 / (4 * subGaussianClipRate C₀)) * D ^ 2 * E_target :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1_le_D2 (by positivity)) hE_pos.le
      have h4_tri : |∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P| ≤
          |∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P| +
          |∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P - ∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P| := by
        have hrew : ∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P =
            (∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P) +
            ((∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P) -
              (∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P)) := by ring
        conv_lhs => rw [hrew]
        exact abs_add_le _ _
      linarith only [hurs_tri, h4_tri, hslab_bd, herr_bd, hpair_all]
    · -- Case (F,F,F): no cuts at all; fourth-moment bound suffices
      push Not at houter
      have hm4 : |∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P| ≤ 16 * C₀ ^ 4 :=
        sec3_four_moment_bound P hC₀ a ha_meas ha_int ha_mom
      have hone_le_exp : (1 : ℝ) ≤ Real.exp (8 * M + 8 * m) * E_target := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have hM_pos : 0 < M := by linarith only [hm, hM]
        have h1 : M * g₁ ≤ 4 * M := by
          have := mul_le_mul_of_nonneg_left houter.1 hM_pos.le; linarith only [this]
        have h3 : M * g₃ ≤ 4 * M := by
          have := mul_le_mul_of_nonneg_left houter.2 hM_pos.le; linarith only [this]
        have h2 : 2 * γ * g₂ ≤ 8 * m := by
          have hγ2 : 2 * γ ≤ 2 * m := by linarith only [hγm]
          have ha := mul_le_mul_of_nonneg_right hγ2 hg₂
          have hb := mul_le_mul_of_nonneg_left hmid (show 0 ≤ 2 * m by linarith only [hm])
          linarith only [ha, hb]
        linarith only [h1, h2, h3]
      have hm4_bd : |∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P| ≤
          max (16 * C₀ ^ 4) B_slab * Real.exp (8 * M + 8 * m) * D ^ 2 * E_target := by
        calc
          |∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P|
              ≤ max (16 * C₀ ^ 4) B_slab * 1 := by linarith only [hm4, hM4_le]
          _ ≤ max (16 * C₀ ^ 4) B_slab * (Real.exp (8 * M + 8 * m) * E_target) :=
            mul_le_mul_of_nonneg_left hone_le_exp hmax_nn
          _ = max (16 * C₀ ^ 4) B_slab * Real.exp (8 * M + 8 * m) * 1 * E_target := by ring
          _ ≤ max (16 * C₀ ^ 4) B_slab * Real.exp (8 * M + 8 * m) * D ^ 2 * E_target :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1_le_D2 (by positivity)) hE_pos.le
      have htail_nn : 0 ≤ 384 * C₀ ^ 4 * Real.exp (M ^ 2 / (4 * subGaussianClipRate C₀)) *
          D ^ 2 * E_target := by positivity
      linarith only [hurs_tri, hm4_bd, hpair_all, htail_nn]

/-! #### 5-Comparator Sorting Network & Direct Bridge to the Axis Gap Bound -/

private def swap4 (i j : Fin 4) : Fin 4 → Fin 4 :=
  fun k => if k = i then j else if k = j then i else k

private def compSwap (i j : Fin 4) (f : Fin 4 → ℝ) : Fin 4 → Fin 4 :=
  if f i ≤ f j then id else swap4 i j

private lemma swap4_involutive (i j : Fin 4) (k : Fin 4) : swap4 i j (swap4 i j k) = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

private lemma compSwap_injective (i j : Fin 4) (f : Fin 4 → ℝ) :
    Function.Injective (compSwap i j f) := by
  unfold compSwap
  split_ifs
  · exact Function.injective_id
  · exact Function.LeftInverse.injective (swap4_involutive i j)

private lemma compSwap_apply_left {i j : Fin 4} (_hij : i ≠ j) (f : Fin 4 → ℝ) :
    f (compSwap i j f i) = min (f i) (f j) := by
  unfold compSwap
  by_cases h : f i ≤ f j
  · simp [h]
  · push Not at h
    simp [not_le.mpr h, swap4, min_eq_right (le_of_lt h)]

private lemma compSwap_apply_right {i j : Fin 4} (hij : i ≠ j) (f : Fin 4 → ℝ) :
    f (compSwap i j f j) = max (f i) (f j) := by
  unfold compSwap
  by_cases h : f i ≤ f j
  · simp [h]
  · push Not at h
    simp [not_le.mpr h, swap4, hij.symm, max_eq_left (le_of_lt h)]

private lemma compSwap_apply_other {i j k : Fin 4} (hki : k ≠ i) (hkj : k ≠ j) (f : Fin 4 → ℝ) :
    f (compSwap i j f k) = f k := by
  unfold compSwap
  by_cases h : f i ≤ f j
  · simp [h]
  · simp [h, swap4, hki, hkj]

private lemma ursell4_comp_swap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a : Fin 4 → Ω → ℝ) (i j : Fin 4) :
    ursell4 P (fun k => a (swap4 i j k)) = ursell4 P a := by
  unfold ursell4
  have hcomm : ∀ p q : Fin 4, ∫ ω, a p ω * a q ω ∂P = ∫ ω, a q ω * a p ω ∂P := fun p q => by
    congr 1; funext ω; ring
  have hprod : (∫ ω, a (swap4 i j 0) ω * a (swap4 i j 1) ω *
      a (swap4 i j 2) ω * a (swap4 i j 3) ω ∂P) =
      ∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P := by
    congr 1; funext ω
    fin_cases i <;> fin_cases j <;>
      simp only [swap4, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;> ring
  rw [hprod]
  fin_cases i <;> fin_cases j <;>
    simp only [swap4, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;>
    simp only [hcomm 1 0, hcomm 2 0, hcomm 3 0, hcomm 2 1, hcomm 3 1, hcomm 3 2] <;>
    ring

private lemma ursell4_comp_compSwap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a : Fin 4 → Ω → ℝ) (i j : Fin 4) (f : Fin 4 → ℝ) :
    ursell4 P (fun k => a (compSwap i j f k)) = ursell4 P a := by
  unfold compSwap
  split_ifs
  · rfl
  · exact ursell4_comp_swap P a i j

/-- Explicit 5-comparator sorting permutation for `sort4`, preserving `ursell4` identically. -/
theorem sec3_exists_sort4_perm (f : Fin 4 → ℝ) :
    ∃ σ : Fin 4 → Fin 4,
      Function.Injective σ ∧
      let s := sort4 (f 0) (f 1) (f 2) (f 3)
      f (σ 0) = s.1 ∧ f (σ 1) = s.2.1 ∧ f (σ 2) = s.2.2.1 ∧ f (σ 3) = s.2.2.2 ∧
      f (σ 0) ≤ f (σ 1) ∧ f (σ 1) ≤ f (σ 2) ∧ f (σ 2) ≤ f (σ 3) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a : Fin 4 → Ω → ℝ),
        ursell4 P (fun k => a (σ k)) = ursell4 P a := by
  let s1 := compSwap 0 1 f
  let f1 := fun k => f (s1 k)
  let s2 := compSwap 2 3 f1
  let f2 := fun k => f1 (s2 k)
  let s3 := compSwap 0 2 f2
  let f3 := fun k => f2 (s3 k)
  let s4 := compSwap 1 3 f3
  let f4 := fun k => f3 (s4 k)
  let s5 := compSwap 1 2 f4
  let σ : Fin 4 → Fin 4 := fun k => s1 (s2 (s3 (s4 (s5 k))))
  have hf1_0 : f1 0 = min (f 0) (f 1) := compSwap_apply_left (by decide) f
  have hf1_1 : f1 1 = max (f 0) (f 1) := compSwap_apply_right (by decide) f
  have hf1_2 : f1 2 = f 2 := compSwap_apply_other (by decide) (by decide) f
  have hf1_3 : f1 3 = f 3 := compSwap_apply_other (by decide) (by decide) f
  have hf2_0 : f2 0 = min (f 0) (f 1) := by
    rw [show f2 0 = f1 0 from compSwap_apply_other (by decide) (by decide) f1, hf1_0]
  have hf2_1 : f2 1 = max (f 0) (f 1) := by
    rw [show f2 1 = f1 1 from compSwap_apply_other (by decide) (by decide) f1, hf1_1]
  have hf2_2 : f2 2 = min (f 2) (f 3) := by
    rw [show f2 2 = min (f1 2) (f1 3) from compSwap_apply_left (by decide) f1, hf1_2, hf1_3]
  have hf2_3 : f2 3 = max (f 2) (f 3) := by
    rw [show f2 3 = max (f1 2) (f1 3) from compSwap_apply_right (by decide) f1, hf1_2, hf1_3]
  have hf3_0 : f3 0 = min (min (f 0) (f 1)) (min (f 2) (f 3)) := by
    rw [show f3 0 = min (f2 0) (f2 2) from compSwap_apply_left (by decide) f2, hf2_0, hf2_2]
  have hf3_1 : f3 1 = max (f 0) (f 1) := by
    rw [show f3 1 = f2 1 from compSwap_apply_other (by decide) (by decide) f2, hf2_1]
  have hf3_2 : f3 2 = max (min (f 0) (f 1)) (min (f 2) (f 3)) := by
    rw [show f3 2 = max (f2 0) (f2 2) from compSwap_apply_right (by decide) f2, hf2_0, hf2_2]
  have hf3_3 : f3 3 = max (f 2) (f 3) := by
    rw [show f3 3 = f2 3 from compSwap_apply_other (by decide) (by decide) f2, hf2_3]
  have hf4_0 : f4 0 = min (min (f 0) (f 1)) (min (f 2) (f 3)) := by
    rw [show f4 0 = f3 0 from compSwap_apply_other (by decide) (by decide) f3, hf3_0]
  have hf4_1 : f4 1 = min (max (f 0) (f 1)) (max (f 2) (f 3)) := by
    rw [show f4 1 = min (f3 1) (f3 3) from compSwap_apply_left (by decide) f3, hf3_1, hf3_3]
  have hf4_2 : f4 2 = max (min (f 0) (f 1)) (min (f 2) (f 3)) := by
    rw [show f4 2 = f3 2 from compSwap_apply_other (by decide) (by decide) f3, hf3_2]
  have hf4_3 : f4 3 = max (max (f 0) (f 1)) (max (f 2) (f 3)) := by
    rw [show f4 3 = max (f3 1) (f3 3) from compSwap_apply_right (by decide) f3, hf3_1, hf3_3]
  have hσ0 : f (σ 0) = (sort4 (f 0) (f 1) (f 2) (f 3)).1 := by
    change f4 (s5 0) = _
    rw [compSwap_apply_other (by decide) (by decide) f4, hf4_0]; rfl
  have hσ1 : f (σ 1) = (sort4 (f 0) (f 1) (f 2) (f 3)).2.1 := by
    change f4 (s5 1) = _
    rw [compSwap_apply_left (by decide) f4, hf4_1, hf4_2, min_comm]; rfl
  have hσ2 : f (σ 2) = (sort4 (f 0) (f 1) (f 2) (f 3)).2.2.1 := by
    change f4 (s5 2) = _
    rw [compSwap_apply_right (by decide) f4, hf4_1, hf4_2, max_comm]; rfl
  have hσ3 : f (σ 3) = (sort4 (f 0) (f 1) (f 2) (f 3)).2.2.2 := by
    change f4 (s5 3) = _
    rw [compSwap_apply_other (by decide) (by decide) f4, hf4_3]; rfl
  have hinj : Function.Injective σ :=
    (compSwap_injective 0 1 f).comp <|
      (compSwap_injective 2 3 f1).comp <|
        (compSwap_injective 0 2 f2).comp <|
          (compSwap_injective 1 3 f3).comp (compSwap_injective 1 2 f4)
  refine ⟨σ, hinj, hσ0, hσ1, hσ2, hσ3, ?_, ?_, ?_, ?_⟩
  · rw [hσ0, hσ1]
    unfold sort4; dsimp only
    apply le_min
    · exact le_trans (min_le_left _ _) (le_max_left _ _)
    · exact le_min (le_trans (min_le_left _ _) min_le_max)
        (le_trans (min_le_right _ _) min_le_max)
  · rw [hσ1, hσ2]; unfold sort4; dsimp only; exact min_le_max
  · rw [hσ2, hσ3]
    unfold sort4; dsimp only
    apply max_le
    · exact max_le (le_trans min_le_max (le_max_left _ _))
        (le_trans min_le_max (le_max_right _ _))
    · exact le_trans (min_le_left _ _) (le_max_left _ _)
  · intro Ω _ P a
    calc
      ursell4 P (fun k => a (σ k))
          = ursell4 P (fun k => a (s1 (s2 (s3 (s4 k))))) :=
        ursell4_comp_compSwap P (fun k => a (s1 (s2 (s3 (s4 k))))) 1 2 f4
      _ = ursell4 P (fun k => a (s1 (s2 (s3 k)))) :=
        ursell4_comp_compSwap P (fun k => a (s1 (s2 (s3 k)))) 1 3 f3
      _ = ursell4 P (fun k => a (s1 (s2 k))) :=
        ursell4_comp_compSwap P (fun k => a (s1 (s2 k))) 0 2 f2
      _ = ursell4 P (fun k => a (s1 k)) :=
        ursell4_comp_compSwap P (fun k => a (s1 k)) 2 3 f1
      _ = ursell4 P a := ursell4_comp_compSwap P a 0 1 f

private lemma abs_dot3_sub_le_dist3 (e u v : Vec3) (he : normSq3 e = 1) :
    |dot3 e u - dot3 e v| ≤ dist3 u v := by
  have hsub : dot3 e u - dot3 e v = dot3 e (sub3 u v) := by
    unfold dot3 sub3; ring
  rw [hsub]
  have hcs : (dot3 e (sub3 u v)) ^ 2 ≤ normSq3 e * normSq3 (sub3 u v) := by
    unfold normSq3 dot3 sub3
    nlinarith [sq_nonneg (e.1 * (u.2.1 - v.2.1) - e.2.1 * (u.1 - v.1)),
      sq_nonneg (e.1 * (u.2.2 - v.2.2) - e.2.2 * (u.1 - v.1)),
      sq_nonneg (e.2.1 * (u.2.2 - v.2.2) - e.2.2 * (u.2.1 - v.2.1))]
  rw [he, one_mul] at hcs
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

private lemma dist3_le_fourDiam_slab (x : Fin 4 → Vec3) (i j : Fin 4) :
    dist3 (x i) (x j) ≤ fourDiam x := by
  have hsymm : ∀ u v : Vec3, dist3 u v = dist3 v u := fun u v => by
    unfold dist3 norm3 normSq3 dot3 sub3; congr 1; ring
  have hself : ∀ u : Vec3, dist3 u u = 0 := fun u => by
    simp [dist3, norm3, normSq3, dot3, sub3]
  have hzero : 0 ≤ fourDiam x := by
    unfold fourDiam
    exact le_trans (Real.sqrt_nonneg _) (le_max_of_le_left (le_max_left _ _))
  unfold fourDiam
  fin_cases i <;> fin_cases j
  · rw [hself]; exact hzero
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  · rw [hsymm]; exact le_max_of_le_left (le_max_left _ _)
  · rw [hself]; exact hzero
  · exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · rw [hsymm]; exact le_max_of_le_left (le_max_right _ _)
  · rw [hsymm]; exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  · rw [hself]; exact hzero
  · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  · rw [hsymm]; exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  · rw [hsymm]; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · rw [hsymm]; exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  · rw [hself]; exact hzero

/-- Direct derivation of the axis gap bound for `|ursell4 P (a k x)|`
uniformly in `γ ∈ (0, m)`, `x : Fin 4 → Vec3`, and unit axis `e : Vec3` (`normSq3 e = 1`),
from sub-Gaussian `L^{2q}` moments, Euclidean 2-point covariance decay `C₂ exp(-M |xᵢ - xⱼ|)`,
and the active-cut clipped continuum slab-propagation bounds. -/
theorem sec3_derive_axis_gamma_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m M : ℝ) (hm : 0 < m) (hM : 2 * m < M)
    (a : ℕ → (Fin 4 → Vec3) → Fin 4 → Ω → ℝ)
    (C₀ C₂ B_slab : ℕ → ℝ)
    (hC₀ : ∀ k, 0 < C₀ k) (hC₂ : ∀ k, 0 ≤ C₂ k) (hB : ∀ k, 0 ≤ B_slab k)
    (ha_meas : ∀ k x i, AEStronglyMeasurable (a k x i) P)
    (ha_int : ∀ k x i, ∀ q : ℕ, 1 ≤ q → Integrable (fun ω => |a k x i ω| ^ (2 * q)) P)
    (ha_mom : ∀ k x i, ∀ q : ℕ, 1 ≤ q →
      ∫ ω, |a k x i ω| ^ (2 * q) ∂P ≤ (C₀ k * Real.sqrt (2 * (q : ℝ))) ^ (2 * q))
    (hcov : ∀ k x i j, i ≠ j →
      |∫ ω, a k x i ω * a k x j ω ∂P| ≤ C₂ k * Real.exp (-M * dist3 (x i) (x j)))
    (hslab_no_mid :
      ∀ (k : ℕ) (x : Fin 4 → Vec3) (e : Vec3), normSq3 e = 1 →
        ∀ σ : Fin 4 → Fin 4, Function.Injective σ →
          dot3 e (x (σ 0)) = (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).1 →
          dot3 e (x (σ 1)) = (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.1 →
          dot3 e (x (σ 2)) = (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.2.1 →
          dot3 e (x (σ 3)) = (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.2.2 →
          let g := projGaps e x
          let b := interiorClip (1 + fourDiam x) g.1 g.2.1 g.2.2 (fun i => a k x (σ i))
          g.2.1 ≤ 4 → (4 < g.1 ∨ 4 < g.2.2) →
            |∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P| ≤
              B_slab k * (1 + fourDiam x) ^ (interiorCount g.1 g.2.1 g.2.2) *
                Real.exp (-M * (activeCut g.1 + activeCut g.2.2)))
    (hslab_mid :
      ∀ (k : ℕ) (γ : ℝ), 0 < γ → γ < m → ∀ (x : Fin 4 → Vec3) (e : Vec3), normSq3 e = 1 →
        ∀ σ : Fin 4 → Fin 4, Function.Injective σ →
          dot3 e (x (σ 0)) = (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).1 →
          dot3 e (x (σ 1)) = (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.1 →
          dot3 e (x (σ 2)) = (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.2.1 →
          dot3 e (x (σ 3)) = (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.2.2 →
          let g := projGaps e x
          let b := interiorClip (1 + fourDiam x) g.1 g.2.1 g.2.2 (fun i => a k x (σ i))
          4 < g.2.1 →
            |(∫ ω, b 0 ω * b 1 ω * b 2 ω * b 3 ω ∂P) -
              (∫ ω, b 0 ω * b 1 ω ∂P) * (∫ ω, b 2 ω * b 3 ω ∂P)| ≤
              B_slab k * (1 + fourDiam x) ^ (interiorCount g.1 g.2.1 g.2.2) *
                Real.exp (-M * (activeCut g.1 + activeCut g.2.2) - 2 * γ * activeCut g.2.1)) :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ < m →
      ∀ (x : Fin 4 → Vec3) (e : Vec3), normSq3 e = 1 →
        let g := projGaps e x
        |ursell4 P (a k x)| ≤ C * (1 + fourDiam x) ^ 2 *
          Real.exp (-M * (g.1 + g.2.2) - 2 * γ * g.2.1) := by
  intro k
  refine ⟨max (16 * C₀ k ^ 4) (B_slab k) * Real.exp (8 * M + 8 * m) +
      384 * C₀ k ^ 4 * Real.exp (M ^ 2 / (4 * subGaussianClipRate (C₀ k))) +
      (2 + Real.exp (8 * m)) * C₂ k ^ 2, ?_, ?_⟩
  · have hpos1 : 0 < 16 * C₀ k ^ 4 := by have := hC₀ k; positivity
    have hmax_pos : 0 < max (16 * C₀ k ^ 4) (B_slab k) := lt_of_lt_of_le hpos1 (le_max_left _ _)
    have hterm1 : 0 < max (16 * C₀ k ^ 4) (B_slab k) * Real.exp (8 * M + 8 * m) :=
      mul_pos hmax_pos (Real.exp_pos _)
    have hterm2 : 0 ≤ 384 * C₀ k ^ 4 * Real.exp (M ^ 2 / (4 * subGaussianClipRate (C₀ k))) := by
      have := hC₀ k; positivity
    have hterm3 : 0 ≤ (2 + Real.exp (8 * m)) * C₂ k ^ 2 := by positivity
    linarith
  · intro γ hγ0 hγm x e he
    dsimp only
    obtain ⟨σ, hσ_inj, hσ0, hσ1, hσ2, hσ3, ht01, ht12, ht23, hurs_eq⟩ :=
      sec3_exists_sort4_perm (fun i => dot3 e (x i))
    let t : Fin 4 → ℝ := fun i => dot3 e (x (σ i))
    have hg1_eq : t 1 - t 0 = (projGaps e x).1 := by
      unfold projGaps; dsimp only [t]; rw [hσ0, hσ1]
    have hg2_eq : t 2 - t 1 = (projGaps e x).2.1 := by
      unfold projGaps; dsimp only [t]; rw [hσ1, hσ2]
    have hg3_eq : t 3 - t 2 = (projGaps e x).2.2 := by
      unfold projGaps; dsimp only [t]; rw [hσ2, hσ3]
    have hd_sum : (t 1 - t 0) + (t 2 - t 1) + (t 3 - t 2) ≤ fourDiam x := by
      have htele : (t 1 - t 0) + (t 2 - t 1) + (t 3 - t 2) = t 3 - t 0 := by ring
      rw [htele]
      calc
        t 3 - t 0 ≤ |t 3 - t 0| := le_abs_self _
        _ ≤ dist3 (x (σ 3)) (x (σ 0)) := abs_dot3_sub_le_dist3 e (x (σ 3)) (x (σ 0)) he
        _ ≤ fourDiam x := dist3_le_fourDiam_slab x (σ 3) (σ 0)
    have hcov_t : ∀ i j : Fin 4, i ≠ j →
        |∫ ω, a k x (σ i) ω * a k x (σ j) ω ∂P| ≤ C₂ k * Real.exp (-M * |t i - t j|) := by
      intro i j hij
      have hM_pos : 0 < M := by linarith
      have hdist : |t i - t j| ≤ dist3 (x (σ i)) (x (σ j)) :=
        abs_dot3_sub_le_dist3 e (x (σ i)) (x (σ j)) he
      have hσne : σ i ≠ σ j := fun heq => hij (hσ_inj heq)
      calc
        |∫ ω, a k x (σ i) ω * a k x (σ j) ω ∂P|
            ≤ C₂ k * Real.exp (-M * dist3 (x (σ i)) (x (σ j))) := hcov k x (σ i) (σ j) hσne
        _ ≤ C₂ k * Real.exp (-M * |t i - t j|) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (hC₂ k)
    have hmain := sec3_eight_slab_cases_assembly P t ht01 ht12 ht23
      (fourDiam x) m M γ (C₀ k) (C₂ k) (B_slab k) hd_sum hm hM hγ0 hγm
      (hC₀ k) (hC₂ k) (hB k) (fun i => a k x (σ i))
      (fun i => ha_meas k x (σ i)) (fun i => ha_int k x (σ i)) (fun i => ha_mom k x (σ i))
      hcov_t
      (by
        dsimp only
        rw [hg1_eq, hg2_eq, hg3_eq]
        exact hslab_no_mid k x e he σ hσ_inj hσ0 hσ1 hσ2 hσ3)
      (by
        dsimp only
        rw [hg1_eq, hg2_eq, hg3_eq]
        exact hslab_mid k γ hγ0 hγm x e he σ hσ_inj hσ0 hσ1 hσ2 hσ3)
    dsimp only at hmain
    rw [hurs_eq P (a k x), hg1_eq, hg2_eq, hg3_eq] at hmain
    exact hmain

end

end IsingNontrivialScattering.Proofs
