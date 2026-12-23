-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Proofs.Sec6KernelIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open MeasureTheory Filter Topology Set

/-! ### Section 6.1: Four-Symbol Relative-Time Klein–Gordon Inversion (`lem:lszdouble`)

Formalizes the inversion of the four relative-time Klein–Gordon differential factors
`ω₁² - (∂_s - z/2)²`, `ω₂² - (∂_s + z/2)²`, `ω₁'² - (∂_{s'} - z/2)²`, `ω₂'² - (∂_{s'} + z/2)²`
in Lemma 6.1:
1. Exact 1D Green's function `kgGreen1D α ω r = exp(α r - ω |r|) / (2 ω)` inverts
   `kgOp1D α ω f = (ω² - α²) f + 2 α f' - f''` via improper FTC on `(-∞, s]` and `(s, ∞)`.
2. Convolution `kgGreen1D (z/2) ω₁ * kgGreen1D (-z/2) ω₂` equals `lszKernelK z ω₁ ω₂`
   (`sec6_lsz_kernel_integral_eq`).
3. Iterated 1D and 2D Fubini inversion: if `F(s, s')` solves the four-factor relative-time
   Klein–Gordon equation `L₁ L₂ L₁' L₂' F = J`, then
   `F(s, s') = ∫_{ℝ²} K_z(s - u) K'_z(s' - v) J(u, v) du dv`. -/

/-- Elementary 1D shifted Klein–Gordon Green's function `exp(α r - ω |r|) / (2 ω)`. -/
def kgGreen1D (α ω : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (α * (r : ℂ) - ω * ((|r| : ℝ) : ℂ)) / (2 * ω)

/-- Elementary 1D shifted Klein–Gordon differential operator `ω² - (∂ - α)²`. -/
def kgOp1D (α ω : ℂ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  (ω ^ 2 - α ^ 2) * f u + (2 * α) * deriv f u - deriv (deriv f) u

/-- Two-factor relative-time Klein–Gordon operator `(ω₁² - (∂ - z/2)²)(ω₂² - (∂ + z/2)²)`. -/
def kgPairOp (z ω₁ ω₂ : ℂ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  kgOp1D (z / 2) ω₁ (kgOp1D (-(z / 2)) ω₂ f) u

lemma norm_kgGreen1D (α ω : ℂ) (r : ℝ) :
    ‖kgGreen1D α ω r‖ = Real.exp (α.re * r - ω.re * |r|) / (2 * ‖ω‖) := by
  unfold kgGreen1D
  rw [norm_div, Complex.norm_exp, norm_mul, Complex.norm_ofNat]
  congr 2
  simp [Complex.sub_re, Complex.mul_re]

lemma integrable_kgGreen1D {α ω : ℂ} (hminus : 0 < (ω - α).re) (hplus : 0 < (ω + α).re) :
    Integrable (kgGreen1D α ω) volume := by
  set c : ℝ := min (ω - α).re (ω + α).re
  have hc : 0 < c := lt_min hminus hplus
  have hdec : ∀ r : ℝ, α.re * r - ω.re * |r| ≤ -c * |r| := fun r => by
    have h1 : c ≤ ω.re - α.re := by
      have hm := min_le_left (ω - α).re (ω + α).re
      rw [Complex.sub_re] at hm; exact hm
    have h2 : c ≤ ω.re + α.re := by
      have hm := min_le_right (ω - α).re (ω + α).re
      rw [Complex.add_re] at hm; exact hm
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr]; nlinarith
    · rw [abs_of_nonpos hr]; nlinarith
  have hexp_int : Integrable (fun r : ℝ => Real.exp (-c * |r|)) volume := by
    have hpos : IntegrableOn (fun r : ℝ => Real.exp (-c * r)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hneg : IntegrableOn (fun r : ℝ => Real.exp (c * r)) (Iic 0) volume := by
      have h1 := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun r : ℝ => Real.exp (-c * r)) (s := Ioi 0)
      have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio 0 := by ext x; simp
      have h2 : IntegrableOn (fun r : ℝ => Real.exp (c * r)) (Iio 0) volume := by
        have h3 := h1.mpr hpos
        rw [hpre] at h3
        exact h3.congr_fun (fun x _ => by simp only [Function.comp_apply]; congr 1; ring) measurableSet_Iio
      exact h2.congr_set_ae Iio_ae_eq_Iic.symm
    have h1 : IntegrableOn (fun r : ℝ => Real.exp (-c * |r|)) (Iic 0) volume :=
      hneg.congr_fun (fun r hr => by rw [abs_of_nonpos hr]; simp [mul_neg, neg_mul]) measurableSet_Iic
    have h2 : IntegrableOn (fun r : ℝ => Real.exp (-c * |r|)) (Ioi 0) volume :=
      hpos.congr_fun (fun r hr => by rw [abs_of_nonneg (le_of_lt hr)]) measurableSet_Ioi
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact h1.union h2
  have hmeas : AEStronglyMeasurable (kgGreen1D α ω) volume := by
    unfold kgGreen1D
    have hc_cont : Continuous (fun r : ℝ => Complex.exp (α * (r : ℂ) - ω * ((|r| : ℝ) : ℂ)) / (2 * ω)) := by
      fun_prop
    exact hc_cont.aestronglyMeasurable
  refine (hexp_int.div_const (2 * ‖ω‖)).mono' hmeas (Eventually.of_forall fun r => ?_)
  rw [norm_kgGreen1D]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hdec r)) (by positivity)

lemma integrable_kgGreen1D_sub {α ω : ℂ} (hminus : 0 < (ω - α).re) (hplus : 0 < (ω + α).re) (s : ℝ) :
    Integrable (fun u : ℝ => kgGreen1D α ω (s - u)) volume := by
  have h1 := (integrable_kgGreen1D hminus hplus).comp_sub_left s
  exact h1

/-- **1D Single-Factor Klein–Gordon Inversion (`(ω² - (∂ - α)²)⁻¹ = kgGreen1D α ω * ·`):**
For `0 < Re(ω - α)` and `0 < Re(ω + α)`, any `C²` function `f : ℝ → ℂ` with bounded `f` and `f'`,
and `kgGreen1D α ω (s - ·) * kgOp1D α ω f ∈ L¹(ℝ)`, the convolution recovers `f s` exactly. -/
theorem sec6_kgGreen1D_inverts_kgOp1D {α ω : ℂ}
    (hminus : 0 < (ω - α).re) (hplus : 0 < (ω + α).re)
    (f : ℝ → ℂ) (hf_c2 : ContDiff ℝ 2 f)
    (hf_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, ‖f u‖ ≤ M ∧ ‖deriv f u‖ ≤ M)
    (s : ℝ)
    (hint : Integrable (fun u : ℝ => kgGreen1D α ω (s - u) * kgOp1D α ω f u) volume) :
    ∫ u : ℝ, kgGreen1D α ω (s - u) * kgOp1D α ω f u = f s := by
  have hω_re : 0 < ω.re := by
    have h1 : 0 < ω.re - α.re := by simpa [Complex.sub_re] using hminus
    have h2 : 0 < ω.re + α.re := by simpa [Complex.add_re] using hplus
    linarith
  have hω_ne : ω ≠ 0 := fun h => by rw [h, Complex.zero_re] at hω_re; exact lt_irrefl 0 hω_re
  have h2ω_ne : (2 : ℂ) * ω ≠ 0 := mul_ne_zero two_ne_zero hω_ne
  obtain ⟨M, hM_nn, hM⟩ := hf_bd
  have hf_diff : ∀ u : ℝ, HasDerivAt f (deriv f u) u := fun u =>
    (hf_c2.differentiable (by norm_num) u).hasDerivAt
  have hdf_c1 : ContDiff ℝ 1 (deriv f) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp (hf_c2.of_le (by norm_num))).2.2
  have hdf_diff : ∀ u : ℝ, HasDerivAt (deriv f) (deriv (deriv f) u) u := fun u =>
    (hdf_c1.differentiable (by norm_num) u).hasDerivAt
  -- Right half-line `(s, ∞)`: `s - u < 0`, `|s - u| = u - s`
  let Φ_R : ℝ → ℂ := fun u =>
    Complex.exp ((α + ω) * ((s - u : ℝ) : ℂ)) * ((α - ω) * f u - deriv f u) / (2 * ω)
  have hΦ_R_deriv : ∀ u : ℝ, HasDerivAt Φ_R
      (Complex.exp ((α + ω) * ((s - u : ℝ) : ℂ)) / (2 * ω) * kgOp1D α ω f u) u := by
    intro u
    have hlin : HasDerivAt (fun t : ℝ => (α + ω) * ((s - t : ℝ) : ℂ)) (-(α + ω)) u := by
      have hs : HasDerivAt (fun t : ℝ => s - t) (-1 : ℝ) u := (hasDerivAt_id u).const_sub s
      have hc : HasDerivAt (fun t : ℝ => ((s - t : ℝ) : ℂ)) (-1 : ℂ) u := by simpa using hs.ofReal_comp
      simpa using hc.const_mul (α + ω)
    have hexp := hlin.cexp
    have hW : HasDerivAt (fun t : ℝ => (α - ω) * f t - deriv f t)
        ((α - ω) * deriv f u - deriv (deriv f) u) u :=
      ((hf_diff u).const_mul (α - ω)).sub (hdf_diff u)
    have hprod := (hexp.mul hW).div_const (2 * ω)
    convert hprod using 1
    unfold kgOp1D
    ring
  have hΦ_R_tendsto : Tendsto Φ_R atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C : ℝ := ((‖α - ω‖ + 1) * M) / (2 * ‖ω‖)
    have hbound : ∀ u : ℝ, ‖Φ_R u‖ ≤ Real.exp ((α + ω).re * (s - u)) * C := fun u => by
      dsimp only [Φ_R, C]
      rw [norm_div, norm_mul, Complex.norm_exp, norm_mul, Complex.norm_ofNat]
      have hre : ((α + ω) * ((s - u : ℝ) : ℂ)).re = (α + ω).re * (s - u) := by
        simp [Complex.mul_re]
      rw [hre]
      have hW : ‖(α - ω) * f u - deriv f u‖ ≤ (‖α - ω‖ + 1) * M := by
        calc ‖(α - ω) * f u - deriv f u‖
            ≤ ‖(α - ω) * f u‖ + ‖deriv f u‖ := norm_sub_le _ _
          _ = ‖α - ω‖ * ‖f u‖ + ‖deriv f u‖ := by rw [norm_mul]
          _ ≤ ‖α - ω‖ * M + M := add_le_add (mul_le_mul_of_nonneg_left (hM u).1 (norm_nonneg _)) (hM u).2
          _ = (‖α - ω‖ + 1) * M := by ring
      calc Real.exp ((α + ω).re * (s - u)) * ‖(α - ω) * f u - deriv f u‖ / (2 * ‖ω‖)
          ≤ Real.exp ((α + ω).re * (s - u)) * ((‖α - ω‖ + 1) * M) / (2 * ‖ω‖) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW (Real.exp_pos _).le) (by positivity)
        _ = Real.exp ((α + ω).re * (s - u)) * (((‖α - ω‖ + 1) * M) / (2 * ‖ω‖)) := by ring
    have hre_pos : 0 < (α + ω).re := by simpa [add_comm] using hplus
    have hexp0 : Tendsto (fun u : ℝ => Real.exp ((α + ω).re * (s - u)) * C) atTop (nhds 0) := by
      have h1 : Tendsto (fun u : ℝ => (α + ω).re * (s - u)) atTop atBot := by
        have hsub : Tendsto (fun u : ℝ => s - u) atTop atBot := by
          have h := tendsto_const_nhds (x := s) (f := atTop) |>.add_atBot tendsto_neg_atTop_atBot
          simpa [sub_eq_add_neg] using h
        exact Tendsto.const_mul_atBot hre_pos hsub
      simpa using (Real.tendsto_exp_atBot.comp h1).mul_const C
    exact squeeze_zero (fun _ => norm_nonneg _) hbound hexp0
  have hR_eq : ∀ u ∈ Ioi s, kgGreen1D α ω (s - u) * kgOp1D α ω f u =
      Complex.exp ((α + ω) * ((s - u : ℝ) : ℂ)) / (2 * ω) * kgOp1D α ω f u := by
    intro u hu
    unfold kgGreen1D
    have hneg : s - u ≤ 0 := by linarith [mem_Ioi.mp hu]
    rw [abs_of_nonpos hneg]
    congr 3; push_cast; ring
  have hint_R : IntegrableOn (fun u : ℝ => Complex.exp ((α + ω) * ((s - u : ℝ) : ℂ)) / (2 * ω) * kgOp1D α ω f u) (Ioi s) volume :=
    hint.integrableOn.congr_fun hR_eq measurableSet_Ioi
  have hIoi_val : ∫ u in Ioi s, kgGreen1D α ω (s - u) * kgOp1D α ω f u = -Φ_R s := by
    rw [setIntegral_congr_fun measurableSet_Ioi hR_eq]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hΦ_R_deriv u) hint_R hΦ_R_tendsto
    simpa using hftc
  -- Left half-line `(-∞, s]` via reflection `t = -u` (`Ioi (-s)`)
  let Φ_L : ℝ → ℂ := fun u =>
    Complex.exp ((α - ω) * ((s - u : ℝ) : ℂ)) * ((α + ω) * f u - deriv f u) / (2 * ω)
  have hΦ_L_deriv : ∀ u : ℝ, HasDerivAt Φ_L
      (Complex.exp ((α - ω) * ((s - u : ℝ) : ℂ)) / (2 * ω) * kgOp1D α ω f u) u := by
    intro u
    have hlin : HasDerivAt (fun t : ℝ => (α - ω) * ((s - t : ℝ) : ℂ)) (-(α - ω)) u := by
      have hs : HasDerivAt (fun t : ℝ => s - t) (-1 : ℝ) u := (hasDerivAt_id u).const_sub s
      have hc : HasDerivAt (fun t : ℝ => ((s - t : ℝ) : ℂ)) (-1 : ℂ) u := by simpa using hs.ofReal_comp
      simpa using hc.const_mul (α - ω)
    have hexp := hlin.cexp
    have hW : HasDerivAt (fun t : ℝ => (α + ω) * f t - deriv f t)
        ((α + ω) * deriv f u - deriv (deriv f) u) u :=
      ((hf_diff u).const_mul (α + ω)).sub (hdf_diff u)
    have hprod := (hexp.mul hW).div_const (2 * ω)
    convert hprod using 1
    unfold kgOp1D
    ring
  have hΦ_L_neg_deriv : ∀ t : ℝ, HasDerivAt (fun x => -Φ_L (-x))
      (Complex.exp ((α - ω) * ((s - (-t) : ℝ) : ℂ)) / (2 * ω) * kgOp1D α ω f (-t)) t := by
    intro t
    have h1 := ((hΦ_L_deriv (-t)).scomp t (hasDerivAt_neg t)).neg
    have hval : -((-1 : ℝ) • (Complex.exp ((α - ω) * ((s - -t : ℝ) : ℂ)) / (2 * ω) * kgOp1D α ω f (-t))) =
        Complex.exp ((α - ω) * ((s - -t : ℝ) : ℂ)) / (2 * ω) * kgOp1D α ω f (-t) := by
      rw [neg_smul, one_smul, neg_neg]
    rw [hval] at h1
    exact h1
  have hΦ_L_neg_tendsto : Tendsto (fun t : ℝ => -Φ_L (-t)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C : ℝ := ((‖α + ω‖ + 1) * M) / (2 * ‖ω‖)
    have hbound : ∀ t : ℝ, ‖-Φ_L (-t)‖ ≤ Real.exp (-(ω - α).re * (s + t)) * C := fun t => by
      rw [norm_neg]
      dsimp only [Φ_L, C]
      rw [norm_div, norm_mul, Complex.norm_exp, norm_mul, Complex.norm_ofNat]
      have hre : ((α - ω) * ((s - (-t) : ℝ) : ℂ)).re = -(ω - α).re * (s + t) := by
        simp [Complex.mul_re, Complex.sub_re]
      rw [hre]
      have hW : ‖(α + ω) * f (-t) - deriv f (-t)‖ ≤ (‖α + ω‖ + 1) * M := by
        calc ‖(α + ω) * f (-t) - deriv f (-t)‖
            ≤ ‖(α + ω) * f (-t)‖ + ‖deriv f (-t)‖ := norm_sub_le _ _
          _ = ‖α + ω‖ * ‖f (-t)‖ + ‖deriv f (-t)‖ := by rw [norm_mul]
          _ ≤ ‖α + ω‖ * M + M := add_le_add (mul_le_mul_of_nonneg_left (hM (-t)).1 (norm_nonneg _)) (hM (-t)).2
          _ = (‖α + ω‖ + 1) * M := by ring
      calc Real.exp (-(ω - α).re * (s + t)) * ‖(α + ω) * f (-t) - deriv f (-t)‖ / (2 * ‖ω‖)
          ≤ Real.exp (-(ω - α).re * (s + t)) * ((‖α + ω‖ + 1) * M) / (2 * ‖ω‖) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW (Real.exp_pos _).le) (by positivity)
        _ = Real.exp (-(ω - α).re * (s + t)) * (((‖α + ω‖ + 1) * M) / (2 * ‖ω‖)) := by ring
    have hexp0 : Tendsto (fun t : ℝ => Real.exp (-(ω - α).re * (s + t)) * C) atTop (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => -(ω - α).re * (s + t)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) (tendsto_const_nhds.add_atTop tendsto_id)
      simpa using (Real.tendsto_exp_atBot.comp h1).mul_const C
    exact squeeze_zero (fun _ => norm_nonneg _) hbound hexp0
  have hL_eq : ∀ u ∈ Iic s, kgGreen1D α ω (s - u) * kgOp1D α ω f u =
      Complex.exp ((α - ω) * ((s - u : ℝ) : ℂ)) / (2 * ω) * kgOp1D α ω f u := by
    intro u hu
    unfold kgGreen1D
    have hnn : 0 ≤ s - u := sub_nonneg.mpr (mem_Iic.mp hu)
    rw [abs_of_nonneg hnn]
    congr 3; push_cast; ring
  have hIic_val : ∫ u in Iic s, kgGreen1D α ω (s - u) * kgOp1D α ω f u = Φ_L s := by
    rw [setIntegral_congr_fun measurableSet_Iic hL_eq]
    have href := integral_comp_neg_Ioi
      (f := fun u : ℝ => Complex.exp ((α - ω) * ((s - u : ℝ) : ℂ)) / (2 * ω) * kgOp1D α ω f u) (-s)
    simp only [neg_neg] at href
    rw [← href]
    have hint_L0 : IntegrableOn
        (fun u : ℝ => Complex.exp ((α - ω) * ((s - u : ℝ) : ℂ)) / (2 * ω) * kgOp1D α ω f u) (Iic s) volume :=
      hint.integrableOn.congr_fun hL_eq measurableSet_Iic
    have hint_L_neg : IntegrableOn
        (fun t : ℝ => Complex.exp ((α - ω) * ((s - (-t) : ℝ) : ℂ)) / (2 * ω) * kgOp1D α ω f (-t)) (Ioi (-s)) volume := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (f := fun u : ℝ => Complex.exp ((α - ω) * ((s - u : ℝ) : ℂ)) / (2 * ω) * kgOp1D α ω f u)
        (s := Iio s)
      have hpre : (Neg.neg ⁻¹' Iio s) = Ioi (-s) := by ext x; simp
      have h1 := hmp.mpr (hint_L0.congr_set_ae Iio_ae_eq_Iic)
      rw [hpre] at h1
      exact h1
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hΦ_L_neg_deriv t) hint_L_neg hΦ_L_neg_tendsto
    simpa [neg_neg] using hftc
  have hsplit : (∫ u : ℝ, kgGreen1D α ω (s - u) * kgOp1D α ω f u) =
      (∫ u in Iic s, kgGreen1D α ω (s - u) * kgOp1D α ω f u) +
      (∫ u in Ioi s, kgGreen1D α ω (s - u) * kgOp1D α ω f u) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn,
      Iic_union_Ioi, setIntegral_univ]
  rw [hsplit, hIic_val, hIoi_val]
  dsimp only [Φ_L, Φ_R]
  simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  field_simp [hω_ne]
  ring

/-- **Exact Convolution Identity `kgGreen1D (z/2) ω₁ * kgGreen1D (-z/2) ω₂ = lszKernelK z ω₁ ω₂`.** -/
theorem sec6_kgGreen1D_conv_eq_lszKernelK {z ω₁ ω₂ : ℂ} (r : ℝ)
    (h1m : 0 < (ω₁ - z / 2).re) (h1p : 0 < (ω₁ + z / 2).re)
    (h2m : 0 < (ω₂ - z / 2).re) (h2p : 0 < (ω₂ + z / 2).re) :
    ∫ a : ℝ, kgGreen1D (z / 2) ω₁ (r - a) * kgGreen1D (-(z / 2)) ω₂ a =
      lszKernelK z ω₁ ω₂ r := by
  have hz2 : (z / 2).re = z.re / 2 := by simp
  have hminus : 0 < (ω₁ + ω₂ - z).re := by
    simp only [Complex.sub_re, Complex.add_re, hz2] at h1m h2m ⊢; linarith
  have hplus : 0 < (ω₁ + ω₂ + z).re := by
    simp only [Complex.add_re, hz2] at h1p h2p ⊢; linarith
  have heq : (fun a : ℝ => kgGreen1D (z / 2) ω₁ (r - a) * kgGreen1D (-(z / 2)) ω₂ a) =
      fun a : ℝ => (1 / (4 * ω₁ * ω₂)) *
        Complex.exp (z * ((r : ℂ) - (a : ℂ)) / 2 - ω₁ * ((|r - a| : ℝ) : ℂ) -
          z * (a : ℂ) / 2 - ω₂ * ((|a| : ℝ) : ℂ)) := by
    ext a
    unfold kgGreen1D
    rw [div_mul_div_comm, ← Complex.exp_add]
    have hmul : 2 * ω₁ * (2 * ω₂) = 4 * ω₁ * ω₂ := by ring
    rw [hmul, div_eq_mul_inv, mul_comm, one_div]
    congr 2; push_cast; ring
  rw [heq, integral_const_mul]
  exact sec6_lsz_kernel_integral_eq z ω₁ ω₂ r hminus hplus

/-- **1D Two-Factor Klein–Gordon Inversion (`lszKernelK z ω₁ ω₂ * kgPairOp z ω₁ ω₂ f = f`):**
For `|Re z| < 2 Re ω₁` and `|Re z| < 2 Re ω₂`, any `C⁴` function `f : ℝ → ℂ` with bounded
derivatives up to order 4 satisfies `∫ v, lszKernelK z ω₁ ω₂ (s - v) * kgPairOp z ω₁ ω₂ f v = f s`. -/
theorem sec6_lszKernelK_inverts_kgPairOp {z ω₁ ω₂ : ℂ}
    (h1m : 0 < (ω₁ - z / 2).re) (h1p : 0 < (ω₁ + z / 2).re)
    (h2m : 0 < (ω₂ - z / 2).re) (h2p : 0 < (ω₂ + z / 2).re)
    (f : ℝ → ℂ) (hf_c4 : ContDiff ℝ 4 f)
    (hf_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ,
      ‖f u‖ ≤ M ∧ ‖deriv f u‖ ≤ M ∧ ‖deriv (deriv f) u‖ ≤ M ∧
      ‖deriv (deriv (deriv f)) u‖ ≤ M ∧ ‖deriv (deriv (deriv (deriv f))) u‖ ≤ M)
    (s : ℝ) :
    ∫ v : ℝ, lszKernelK z ω₁ ω₂ (s - v) * kgPairOp z ω₁ ω₂ f v = f s := by
  obtain ⟨M, hM_nn, hM⟩ := hf_bd
  let g : ℝ → ℂ := kgOp1D (-(z / 2)) ω₂ f
  let h : ℝ → ℂ := kgPairOp z ω₁ ω₂ f
  have h2m' : 0 < (ω₂ - (-(z / 2))).re := by simpa [sub_neg_eq_add] using h2p
  have h2p' : 0 < (ω₂ + (-(z / 2))).re := by simpa [← sub_eq_add_neg] using h2m
  have hf_c2 : ContDiff ℝ 2 f := hf_c4.of_le (by norm_num)
  have hdf1_c3 : ContDiff ℝ 3 (deriv f) :=
    ((contDiff_succ_iff_deriv (n := (3 : ℕ))).mp (hf_c4.of_le (by norm_num))).2.2
  have hdf2_c2 : ContDiff ℝ 2 (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp (hdf1_c3.of_le (by norm_num))).2.2
  have hg_c2 : ContDiff ℝ 2 g := by
    change ContDiff ℝ 2 (fun u => (ω₂ ^ 2 - (-(z / 2)) ^ 2) * f u + (2 * -(z / 2)) * deriv f u - deriv (deriv f) u)
    exact ((contDiff_const.mul hf_c2).add (contDiff_const.mul (hdf1_c3.of_le (by norm_num)))).sub hdf2_c2
  have hderiv_g : ∀ u : ℝ, deriv g u =
      (ω₂ ^ 2 - (-(z / 2)) ^ 2) * deriv f u + (2 * -(z / 2)) * deriv (deriv f) u - deriv (deriv (deriv f)) u := fun u => by
    have h1 : HasDerivAt f (deriv f u) u := (hf_c2.differentiable (by norm_num) u).hasDerivAt
    have h2 : HasDerivAt (deriv f) (deriv (deriv f) u) u := (hdf1_c3.differentiable (by norm_num) u).hasDerivAt
    have h3 : HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) u) u := (hdf2_c2.differentiable (by norm_num) u).hasDerivAt
    exact (((h1.const_mul _).add (h2.const_mul _)).sub h3).deriv
  have hderiv2_g : ∀ u : ℝ, deriv (deriv g) u =
      (ω₂ ^ 2 - (-(z / 2)) ^ 2) * deriv (deriv f) u + (2 * -(z / 2)) * deriv (deriv (deriv f)) u -
        deriv (deriv (deriv (deriv f))) u := fun u => by
    have h1 : HasDerivAt (deriv f) (deriv (deriv f) u) u := (hdf1_c3.differentiable (by norm_num) u).hasDerivAt
    have h2 : HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) u) u := (hdf2_c2.differentiable (by norm_num) u).hasDerivAt
    have hdf3_c1 : ContDiff ℝ 1 (deriv (deriv (deriv f))) :=
      ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp (hdf2_c2.of_le (by norm_num))).2.2
    have h3 : HasDerivAt (deriv (deriv (deriv f))) (deriv (deriv (deriv (deriv f))) u) u :=
      (hdf3_c1.differentiable (by norm_num) u).hasDerivAt
    have hfun : deriv g = fun t => (ω₂ ^ 2 - (-(z / 2)) ^ 2) * deriv f t + (2 * -(z / 2)) * deriv (deriv f) t - deriv (deriv (deriv f)) t :=
      funext hderiv_g
    rw [hfun]
    exact (((h1.const_mul _).add (h2.const_mul _)).sub h3).deriv
  let C_g : ℝ := (‖ω₂ ^ 2 - (-(z / 2)) ^ 2‖ + ‖2 * -(z / 2)‖ + 1) * M
  have hCg_nn : 0 ≤ C_g := by positivity
  have hg_bd : ∀ u : ℝ, ‖g u‖ ≤ C_g ∧ ‖deriv g u‖ ≤ C_g ∧ ‖deriv (deriv g) u‖ ≤ C_g := fun u => by
    have hbd3 : ∀ a b c : ℂ, ‖a‖ ≤ M → ‖b‖ ≤ M → ‖c‖ ≤ M →
        ‖(ω₂ ^ 2 - (-(z / 2)) ^ 2) * a + (2 * -(z / 2)) * b - c‖ ≤ C_g := fun a b c ha hb hc => by
      dsimp only [C_g]
      calc ‖(ω₂ ^ 2 - (-(z / 2)) ^ 2) * a + (2 * -(z / 2)) * b - c‖
          ≤ ‖(ω₂ ^ 2 - (-(z / 2)) ^ 2) * a + (2 * -(z / 2)) * b‖ + ‖c‖ := norm_sub_le _ _
        _ ≤ ‖(ω₂ ^ 2 - (-(z / 2)) ^ 2) * a‖ + ‖(2 * -(z / 2)) * b‖ + ‖c‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = ‖ω₂ ^ 2 - (-(z / 2)) ^ 2‖ * ‖a‖ + ‖2 * -(z / 2)‖ * ‖b‖ + ‖c‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖ω₂ ^ 2 - (-(z / 2)) ^ 2‖ * M + ‖2 * -(z / 2)‖ * M + M :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) hc
        _ = (‖ω₂ ^ 2 - (-(z / 2)) ^ 2‖ + ‖2 * -(z / 2)‖ + 1) * M := by ring
    refine ⟨hbd3 _ _ _ (hM u).1 (hM u).2.1 (hM u).2.2.1, ?_, ?_⟩
    · rw [hderiv_g u]; exact hbd3 _ _ _ (hM u).2.1 (hM u).2.2.1 (hM u).2.2.2.1
    · rw [hderiv2_g u]; exact hbd3 _ _ _ (hM u).2.2.1 (hM u).2.2.2.1 (hM u).2.2.2.2
  let C_h : ℝ := (‖ω₁ ^ 2 - (z / 2) ^ 2‖ + ‖2 * (z / 2)‖ + 1) * C_g
  have hh_bd : ∀ u : ℝ, ‖h u‖ ≤ C_h := fun u => by
    dsimp only [h, kgPairOp, kgOp1D, C_h]
    calc ‖(ω₁ ^ 2 - (z / 2) ^ 2) * g u + (2 * (z / 2)) * deriv g u - deriv (deriv g) u‖
        ≤ ‖(ω₁ ^ 2 - (z / 2) ^ 2) * g u‖ + ‖(2 * (z / 2)) * deriv g u‖ + ‖deriv (deriv g) u‖ :=
          le_trans (norm_sub_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖ω₁ ^ 2 - (z / 2) ^ 2‖ * ‖g u‖ + ‖2 * (z / 2)‖ * ‖deriv g u‖ + ‖deriv (deriv g) u‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖ω₁ ^ 2 - (z / 2) ^ 2‖ * C_g + ‖2 * (z / 2)‖ * C_g + C_g :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hg_bd u).1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hg_bd u).2.1 (norm_nonneg _))) (hg_bd u).2.2
      _ = (‖ω₁ ^ 2 - (z / 2) ^ 2‖ + ‖2 * (z / 2)‖ + 1) * C_g := by ring
  have hh_cont : Continuous h := by
    have hg_d1 : ContDiff ℝ 1 (deriv g) :=
      ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp (hg_c2.of_le (by norm_num))).2.2
    have hg_d2 : Continuous (deriv (deriv g)) :=
      (((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp (hg_d1.of_le (by norm_num))).2.2).continuous
    change Continuous (fun u => (ω₁ ^ 2 - (z / 2) ^ 2) * g u + (2 * (z / 2)) * deriv g u - deriv (deriv g) u)
    exact ((continuous_const.mul hg_c2.continuous).add (continuous_const.mul hg_d1.continuous)).sub hg_d2
  have hg_cont : Continuous g := hg_c2.continuous
  have hg_inv : ∀ u : ℝ, ∫ v : ℝ, kgGreen1D (z / 2) ω₁ (u - v) * h v = g u := fun u => by
    have hint1 : Integrable (fun v : ℝ => kgGreen1D (z / 2) ω₁ (u - v) * h v) volume := by
      have hG1 := integrable_kgGreen1D_sub h1m h1p u
      refine (hG1.norm.mul_const C_h).mono'
        (hG1.aestronglyMeasurable.mul hh_cont.aestronglyMeasurable)
        (Eventually.of_forall fun v => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hh_bd v) (norm_nonneg _)
    exact sec6_kgGreen1D_inverts_kgOp1D h1m h1p g hg_c2 ⟨C_g, hCg_nn, fun t => ⟨(hg_bd t).1, (hg_bd t).2.1⟩⟩ u hint1
  have hf_inv : ∫ u : ℝ, kgGreen1D (-(z / 2)) ω₂ (s - u) * g u = f s := by
    have hint2 : Integrable (fun u : ℝ => kgGreen1D (-(z / 2)) ω₂ (s - u) * g u) volume := by
      have hG2 := integrable_kgGreen1D_sub h2m' h2p' s
      refine (hG2.norm.mul_const C_g).mono'
        (hG2.aestronglyMeasurable.mul hg_cont.aestronglyMeasurable)
        (Eventually.of_forall fun u => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hg_bd u).1 (norm_nonneg _)
    exact sec6_kgGreen1D_inverts_kgOp1D h2m' h2p' f hf_c2 ⟨M, hM_nn, fun t => ⟨(hM t).1, (hM t).2.1⟩⟩ s hint2
  -- Joint `L¹(ℝ × ℝ)` integrability for Fubini: change `(u, v) ↦ (s - u, u - v)` (unit Jacobian!)
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      kgGreen1D (-(z / 2)) ω₂ (s - p.1) * (kgGreen1D (z / 2) ω₁ (p.1 - p.2) * h p.2))
      (volume.prod volume) := by
    have hnorm_prod : Integrable (fun q : ℝ × ℝ =>
        ‖kgGreen1D (-(z / 2)) ω₂ q.1‖ * ‖kgGreen1D (z / 2) ω₁ q.2‖) (volume.prod volume) :=
      (integrable_kgGreen1D h2m' h2p').norm.mul_prod (integrable_kgGreen1D h1m h1p).norm
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := {
      toFun := fun p => (s - p.1, p.1 - p.2)
      invFun := fun q => (s - q.1, s - q.1 - q.2)
      left_inv := fun ⟨u, v⟩ => by ext <;> dsimp only <;> ring
      right_inv := fun ⟨a, b⟩ => by ext <;> dsimp only <;> ring
      measurable_toFun := (measurable_const.sub measurable_fst).prodMk (measurable_fst.sub measurable_snd)
      measurable_invFun := (measurable_const.sub measurable_fst).prodMk
        ((measurable_const.sub measurable_fst).sub measurable_snd)
    }
    have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
      -- Factor `e` as `(u, v) ↦ (u, u - v)` followed by `(u, b) ↦ (s - u, b)`
      have hmp1 : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.1 - p.2)) (volume.prod volume) (volume.prod volume) := by
        have hshear : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.1 - p.2))
            (volume.prod volume) (volume.prod volume) := by
          have hms : Measurable (fun p : ℝ × ℝ => (p.1, p.1 - p.2)) :=
            measurable_fst.prodMk (measurable_fst.sub measurable_snd)
          refine ⟨hms, ?_⟩
          symm
          refine Measure.prod_eq fun A B hA hB => ?_
          rw [Measure.map_apply hms (hA.prod hB), Measure.prod_apply (hms (hA.prod hB))]
          have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => (p.1, p.1 - p.2)) ⁻¹' (A ×ˢ B))) =
              A.indicator (fun _ => volume B) x := fun x => by
            by_cases hx : x ∈ A
            · simp only [Set.indicator_of_mem hx]
              have hpre : Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => (p.1, p.1 - p.2)) ⁻¹' (A ×ˢ B)) =
                  (fun y => x - y) ⁻¹' B := by ext y; simp [hx]
              rw [hpre]
              exact (Measure.measurePreserving_sub_left volume x).measure_preimage hB.nullMeasurableSet
            · simp only [Set.indicator_of_notMem hx]
              have hpre : Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => (p.1, p.1 - p.2)) ⁻¹' (A ×ˢ B)) = ∅ := by
                ext y; simp [hx]
              rw [hpre, measure_empty]
          simp_rw [hslice]
          rw [lintegral_indicator hA, setLIntegral_const, mul_comm]
        exact hshear
      have hmp2 : MeasurePreserving (fun p : ℝ × ℝ => (s - p.1, p.2)) (volume.prod volume) (volume.prod volume) :=
        (Measure.measurePreserving_sub_left volume s).prod (MeasurePreserving.id volume)
      simpa [e, Function.comp_def] using hmp2.comp hmp1
    have hdom : Integrable (fun p : ℝ × ℝ =>
        (‖kgGreen1D (-(z / 2)) ω₂ (s - p.1)‖ * ‖kgGreen1D (z / 2) ω₁ (p.1 - p.2)‖) * C_h)
        (volume.prod volume) :=
      ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hnorm_prod).mul_const C_h
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        kgGreen1D (-(z / 2)) ω₂ (s - p.1) * (kgGreen1D (z / 2) ω₁ (p.1 - p.2) * h p.2))
        (volume.prod volume) := by
      have hc1 : Continuous (fun p : ℝ × ℝ => kgGreen1D (-(z / 2)) ω₂ (s - p.1)) := by
        unfold kgGreen1D; fun_prop
      have hc2 : Continuous (fun p : ℝ × ℝ => kgGreen1D (z / 2) ω₁ (p.1 - p.2)) := by
        unfold kgGreen1D; fun_prop
      exact (hc1.mul (hc2.mul (hh_cont.comp continuous_snd))).aestronglyMeasurable
    refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh_bd p.2) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  -- Now swap integrals and apply `sec6_kgGreen1D_conv_eq_lszKernelK`!
  calc ∫ v : ℝ, lszKernelK z ω₁ ω₂ (s - v) * h v
      = ∫ v : ℝ, (∫ a : ℝ, kgGreen1D (z / 2) ω₁ (s - v - a) * kgGreen1D (-(z / 2)) ω₂ a) * h v := by
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        dsimp only
        rw [sec6_kgGreen1D_conv_eq_lszKernelK (s - v) h1m h1p h2m h2p]
    _ = ∫ v : ℝ, ∫ u : ℝ, kgGreen1D (-(z / 2)) ω₂ (s - u) * (kgGreen1D (z / 2) ω₁ (u - v) * h v) := by
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        dsimp only
        rw [← integral_mul_const]
        have hsub := integral_sub_left_eq_self
          (fun u : ℝ => kgGreen1D (z / 2) ω₁ (s - v - (s - u)) * kgGreen1D (-(z / 2)) ω₂ (s - u) * h v) volume s
        have hsimp : (fun a : ℝ => kgGreen1D (z / 2) ω₁ (s - v - a) * kgGreen1D (-(z / 2)) ω₂ a * h v) =
            fun a : ℝ => kgGreen1D (z / 2) ω₁ (s - v - (s - (s - a))) * kgGreen1D (-(z / 2)) ω₂ (s - (s - a)) * h v := by
          ext a; simp only [sub_sub_cancel]
        rw [hsimp, hsub]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        have harg : s - v - (s - u) = u - v := by ring
        rw [harg]; ring
    _ = ∫ u : ℝ, ∫ v : ℝ, kgGreen1D (-(z / 2)) ω₂ (s - u) * (kgGreen1D (z / 2) ω₁ (u - v) * h v) :=
        (integral_integral_swap hprod_int).symm
    _ = ∫ u : ℝ, kgGreen1D (-(z / 2)) ω₂ (s - u) * g u := by
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        rw [integral_const_mul, hg_inv u]
    _ = f s := hf_inv

/-- **2D Four-Symbol Relative-Time Klein–Gordon Inversion (`lem:lszdouble`):**
If `F(s, s')` solves the four-factor relative-time Klein–Gordon PDE
`(ω₁² - (∂_s - z/2)²)(ω₂² - (∂_s + z/2)²)(ω₁'² - (∂_{s'} - z/2)²)(ω₂'² - (∂_{s'} + z/2)²) F = J`
with bounded relative-time derivatives up to order 4 and jointly integrable `K_z * K'_z * J`,
then `F(s, s') = ∫_{ℝ²} lszKernelK z ω₁ ω₂ (s - u) * lszKernelK z ω₁' ω₂' (s' - v) * J(u, v) du dv`. -/
theorem sec6_lszDoubleK_inverts_kgFourOp {z ω₁ ω₂ ω₁' ω₂' : ℂ}
    (h1m : 0 < (ω₁ - z / 2).re) (h1p : 0 < (ω₁ + z / 2).re)
    (h2m : 0 < (ω₂ - z / 2).re) (h2p : 0 < (ω₂ + z / 2).re)
    (h1m' : 0 < (ω₁' - z / 2).re) (h1p' : 0 < (ω₁' + z / 2).re)
    (h2m' : 0 < (ω₂' - z / 2).re) (h2p' : 0 < (ω₂' + z / 2).re)
    (F J : ℝ × ℝ → ℂ)
    (hF_s' : ∀ u : ℝ, ContDiff ℝ 4 (fun v => F (u, v)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ,
        ‖F (u, v)‖ ≤ M ∧ ‖deriv (fun t => F (u, t)) v‖ ≤ M ∧
        ‖deriv (deriv (fun t => F (u, t))) v‖ ≤ M ∧
        ‖deriv (deriv (deriv (fun t => F (u, t)))) v‖ ≤ M ∧
        ‖deriv (deriv (deriv (deriv (fun t => F (u, t))))) v‖ ≤ M)
    (hG_s : ∀ v : ℝ,
      let G : ℝ → ℂ := fun u => kgPairOp z ω₁' ω₂' (fun t => F (u, t)) v
      ContDiff ℝ 4 G ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ,
        ‖G u‖ ≤ M ∧ ‖deriv G u‖ ≤ M ∧ ‖deriv (deriv G) u‖ ≤ M ∧
        ‖deriv (deriv (deriv G)) u‖ ≤ M ∧ ‖deriv (deriv (deriv (deriv G))) u‖ ≤ M) ∧
      ∀ u : ℝ, kgPairOp z ω₁ ω₂ G u = J (u, v))
    (s s' : ℝ)
    (hint_joint : Integrable (fun uv : ℝ × ℝ =>
      lszKernelK z ω₁ ω₂ (s - uv.1) * lszKernelK z ω₁' ω₂' (s' - uv.2) * J uv) (volume.prod volume)) :
    ∫ uv : ℝ × ℝ, lszKernelK z ω₁ ω₂ (s - uv.1) * lszKernelK z ω₁' ω₂' (s' - uv.2) * J uv = F (s, s') := by
  have h1 := integral_prod_symm
    (fun uv : ℝ × ℝ => lszKernelK z ω₁ ω₂ (s - uv.1) * lszKernelK z ω₁' ω₂' (s' - uv.2) * J uv)
    hint_joint
  rw [Measure.volume_eq_prod, h1]
  have hinner : ∀ v : ℝ,
      (∫ u : ℝ, lszKernelK z ω₁ ω₂ (s - u) * lszKernelK z ω₁' ω₂' (s' - v) * J (u, v)) =
      lszKernelK z ω₁' ω₂' (s' - v) * kgPairOp z ω₁' ω₂' (fun t => F (s, t)) v := fun v => by
    have hrew : (fun u : ℝ => lszKernelK z ω₁ ω₂ (s - u) * lszKernelK z ω₁' ω₂' (s' - v) * J (u, v)) =
        fun u : ℝ => lszKernelK z ω₁' ω₂' (s' - v) * (lszKernelK z ω₁ ω₂ (s - u) * J (u, v)) := by
      ext u; ring
    rw [hrew, integral_const_mul]
    congr 1
    obtain ⟨hGc4, hGbd, hGeq⟩ := hG_s v
    have hcongr : (fun u : ℝ => lszKernelK z ω₁ ω₂ (s - u) * J (u, v)) =
        fun u : ℝ => lszKernelK z ω₁ ω₂ (s - u) * kgPairOp z ω₁ ω₂ (fun u' => kgPairOp z ω₁' ω₂' (fun t => F (u', t)) v) u := by
      ext u; rw [hGeq u]
    rw [hcongr]
    exact sec6_lszKernelK_inverts_kgPairOp h1m h1p h2m h2p _ hGc4 hGbd s
  simp_rw [hinner]
  exact sec6_lszKernelK_inverts_kgPairOp h1m' h1p' h2m' h2p' (fun v => F (s, v)) (hF_s' s).1 (hF_s' s).2 s'

end

end IsingNontrivialScattering.Proofs
