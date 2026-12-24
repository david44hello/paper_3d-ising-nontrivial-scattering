-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open MeasureTheory Filter Topology Set Real
open scoped ContDiff FourierTransform

/-! ### Section 6.3: Half-Line Oscillatory Integral Asymptotics (`∫ e^{iτr} a(r) / (r ∓ i0) dr`)

Unconditional Mathlib proof of both half-line pole limits with explicit `L¹`-derivative constants
(uniform over families of tests whose displayed `(N + 2)`-th derivative `L¹` seminorm is uniformly
bounded; derivatives in `(E, P)` and the second-pole interchange remain separate).
Applies to smooth (`ContDiff ℝ ∞`) compactly supported test functions `a : ℝ → ℂ`. -/

/-- Link between `oscFourier a ξ` and Mathlib's `𝓕 a (ξ / (2π))`. -/
private lemma oscFourier_eq_fourier (a : ℝ → ℂ) (ξ : ℝ) :
    oscFourier a ξ = 𝓕 a (ξ / (2 * Real.pi)) := by
  unfold oscFourier
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- Integration by parts once for compactly supported `C^1` functions:
`i ξ * oscFourier a ξ = oscFourier (deriv a) ξ`. -/
lemma oscFourier_deriv_step {a : ℝ → ℂ} (ha_diff : ContDiff ℝ 1 a)
    (ha_supp : HasCompactSupport a) (ξ : ℝ) :
    (Complex.I * (ξ : ℂ)) * oscFourier a ξ = oscFourier (deriv a) ξ := by
  obtain ⟨R, hR⟩ := ha_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hR_pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  set M : ℝ := max R 1 + 1
  have hM_gt : R < M := by dsimp [M]; linarith [le_max_left R 1]
  have ha_zero_out : ∀ r : ℝ, M ≤ |r| → a r = 0 := by
    intro r hr
    by_contra hne
    have hmem : r ∈ tsupport a := subset_tsupport a hne
    have hball := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    linarith
  have hda_zero_out : ∀ r : ℝ, M ≤ |r| → deriv a r = 0 := by
    intro r hr
    have hev : a =ᶠ[𝓝 r] 0 := by
      have hopen : IsOpen { t : ℝ | R < |t| } := isOpen_lt continuous_const continuous_abs
      have hr_mem : r ∈ { t : ℝ | R < |t| } := by change R < |r|; linarith
      filter_upwards [hopen.mem_nhds hr_mem] with t ht
      by_contra hne
      have hball := hR (subset_tsupport a hne)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
      linarith [show R < |t| from ht]
    rw [hev.deriv_eq]; simp
  have hint_eq_a : oscFourier a ξ =
      ∫ r in (-M)..M, Complex.exp (-(Complex.I * (r : ℂ) * (ξ : ℂ))) * a r := by
    unfold oscFourier
    rw [intervalIntegral.integral_of_le (by dsimp [M]; linarith)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => ?_)
    have hge : M ≤ |r| := by
      by_contra hlt; push Not at hlt
      apply hr
      rw [abs_lt] at hlt
      exact ⟨hlt.1, hlt.2.le⟩
    rw [ha_zero_out r hge, mul_zero]
  have hint_eq_da : oscFourier (deriv a) ξ =
      ∫ r in (-M)..M, Complex.exp (-(Complex.I * (r : ℂ) * (ξ : ℂ))) * deriv a r := by
    unfold oscFourier
    rw [intervalIntegral.integral_of_le (by dsimp [M]; linarith)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => ?_)
    have hge : M ≤ |r| := by
      by_contra hlt; push Not at hlt
      apply hr
      rw [abs_lt] at hlt
      exact ⟨hlt.1, hlt.2.le⟩
    rw [hda_zero_out r hge, mul_zero]
  rw [hint_eq_a, hint_eq_da]
  let u : ℝ → ℂ := fun r => Complex.exp (-(Complex.I * (r : ℂ) * (ξ : ℂ)))
  let u' : ℝ → ℂ := fun r => -(Complex.I * (ξ : ℂ)) * Complex.exp (-(Complex.I * (r : ℂ) * (ξ : ℂ)))
  have hu : ∀ r ∈ uIcc (-M) M, HasDerivAt u (u' r) r := by
    intro r _
    have h1 : HasDerivAt (fun t : ℝ => -(Complex.I * (t : ℂ) * (ξ : ℂ))) (-(Complex.I * (ξ : ℂ))) r := by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
      have h2 := ((h0.const_mul Complex.I).mul_const (ξ : ℂ)).neg
      convert h2 using 1; ring
    have h3 := h1.cexp
    convert h3 using 1; dsimp [u']; ring
  have hv : ∀ r ∈ uIcc (-M) M, HasDerivAt a (deriv a r) r := fun r _ =>
    (ha_diff.differentiable one_ne_zero r).hasDerivAt
  have hu'_int : IntervalIntegrable u' volume (-M) M :=
    (by fun_prop : Continuous u').intervalIntegrable _ _
  have hv'_int : IntervalIntegrable (deriv a) volume (-M) M :=
    (ha_diff.continuous_deriv le_rfl).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have hM_abs : M ≤ |M| := le_abs_self M
  have hnegM_abs : M ≤ |-M| := by rw [abs_neg]; exact le_abs_self M
  rw [ha_zero_out M hM_abs, ha_zero_out (-M) hnegM_abs, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hneg_pull : -(∫ x in (-M)..M, u' x * a x) =
      (Complex.I * (ξ : ℂ)) * ∫ x in (-M)..M, u x * a x := by
    have hrew : (fun x : ℝ => u' x * a x) =
        fun x : ℝ => -(Complex.I * (ξ : ℂ)) * (u x * a x) := by
      ext x; dsimp [u, u']; ring
    rw [hrew, intervalIntegral.integral_const_mul]
    ring
  rw [hibp, hneg_pull]

/-- Iterated integration by parts (`N` times):
`(i ξ)^N * oscFourier a ξ = oscFourier (iteratedDeriv N a) ξ`. -/
private lemma oscFourier_iteratedDeriv {a : ℝ → ℂ} (ha_diff : ContDiff ℝ ∞ a)
    (ha_supp : HasCompactSupport a) (N : ℕ) (ξ : ℝ) :
    (Complex.I * (ξ : ℂ)) ^ N * oscFourier a ξ = oscFourier (iteratedDeriv N a) ξ := by
  have haux : ∀ n : ℕ, ContDiff ℝ ∞ (iteratedDeriv n a) ∧ HasCompactSupport (iteratedDeriv n a) := by
    intro n
    induction n with
    | zero => simpa [iteratedDeriv_zero] using ⟨ha_diff, ha_supp⟩
    | succ n ih =>
      rw [iteratedDeriv_succ]
      refine ⟨?_, ih.2.deriv⟩
      exact contDiff_infty_iff_deriv.mp ih.1 |>.2
  induction N with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, iteratedDeriv_succ]
    have hdiff_n : ContDiff ℝ 1 (iteratedDeriv n a) := (haux n).1.of_le (by simp)
    exact oscFourier_deriv_step hdiff_n (haux n).2 ξ

/-- Quantitative decay bound on `oscFourier a ξ` controlled solely by the `L¹` seminorm
`∫ r, ‖iteratedDeriv N a r‖`. -/
private lemma norm_oscFourier_le_seminorm {a : ℝ → ℂ} (ha_diff : ContDiff ℝ ∞ a)
    (ha_supp : HasCompactSupport a) (N : ℕ) (ξ : ℝ) :
    |ξ| ^ N * ‖oscFourier a ξ‖ ≤ ∫ r : ℝ, ‖iteratedDeriv N a r‖ := by
  have h1 := congrArg norm (oscFourier_iteratedDeriv ha_diff ha_supp N ξ)
  simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  rw [h1]
  unfold oscFourier
  calc ‖∫ r : ℝ, Complex.exp (-(Complex.I * (r : ℂ) * (ξ : ℂ))) * iteratedDeriv N a r‖
      ≤ ∫ r : ℝ, ‖Complex.exp (-(Complex.I * (r : ℂ) * (ξ : ℂ))) * iteratedDeriv N a r‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ r : ℝ, ‖iteratedDeriv N a r‖ := by
        refine integral_congr_ae (Eventually.of_forall fun r => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_exp]
        have hre : (-(Complex.I * (r : ℂ) * (ξ : ℂ))).re = 0 := by simp
        rw [hre, Real.exp_zero, one_mul]

/-- Integrability of `oscFourier a` for smooth compactly supported `a`. -/
private lemma integrable_oscFourier {a : ℝ → ℂ} (ha_diff : ContDiff ℝ ∞ a)
    (ha_supp : HasCompactSupport a) : Integrable (oscFourier a) := by
  let M0 : ℝ := ∫ r : ℝ, ‖a r‖
  let M2 : ℝ := ∫ r : ℝ, ‖iteratedDeriv 2 a r‖
  have hM0 : ∀ ξ : ℝ, ‖oscFourier a ξ‖ ≤ M0 := by
    intro ξ
    simpa [iteratedDeriv_zero] using norm_oscFourier_le_seminorm ha_diff ha_supp 0 ξ
  have hM2 : ∀ ξ : ℝ, ξ ^ 2 * ‖oscFourier a ξ‖ ≤ M2 := by
    intro ξ
    simpa [sq_abs] using norm_oscFourier_le_seminorm ha_diff ha_supp 2 ξ
  have hbound : ∀ ξ : ℝ, ‖oscFourier a ξ‖ ≤ (M0 + M2) / (1 + ξ ^ 2) := by
    intro ξ
    rw [le_div_iff₀ (by positivity)]
    have h1 := hM0 ξ
    have h2 := hM2 ξ
    linarith
  have hcont : Continuous (oscFourier a) := by
    have ha_int : Integrable a := ha_diff.continuous.integrable_of_hasCompactSupport ha_supp
    refine continuous_of_dominated (bound := fun r => ‖a r‖) ?_ ?_ ha_int.norm ?_
    · intro ξ
      exact ((by fun_prop : Continuous fun r : ℝ =>
        Complex.exp (-(Complex.I * (r : ℂ) * (ξ : ℂ)))).mul ha_diff.continuous).aestronglyMeasurable
    · intro ξ
      filter_upwards with r
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(Complex.I * (r : ℂ) * (ξ : ℂ))).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul]
    · filter_upwards with r
      fun_prop
  have hint_dom : Integrable (fun ξ : ℝ => (M0 + M2) / (1 + ξ ^ 2)) := by
    have h1 : Integrable (fun ξ : ℝ => (1 + ξ ^ 2)⁻¹) := integrable_inv_one_add_sq
    simpa [div_eq_mul_inv] using h1.const_mul (M0 + M2)
  exact hint_dom.mono' hcont.aestronglyMeasurable (Eventually.of_forall hbound)

/-- Exact Fourier inversion at `0`: `∫ ξ : ℝ, oscFourier a ξ = (2 * Real.pi : ℂ) * a 0`. -/
private lemma integral_oscFourier_eq {a : ℝ → ℂ} (ha_diff : ContDiff ℝ ∞ a)
    (ha_supp : HasCompactSupport a) :
    ∫ ξ : ℝ, oscFourier a ξ = (2 * Real.pi : ℂ) * a 0 := by
  have ha_int : Integrable a := ha_diff.continuous.integrable_of_hasCompactSupport ha_supp
  have hF_int : Integrable (𝓕 a) := by
    have hosc := integrable_oscFourier ha_diff ha_supp
    have hcomp := hosc.comp_mul_left' (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
    refine hcomp.congr (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [oscFourier_eq_fourier]
    rw [mul_div_cancel_left₀ u (by positivity)]
  have hinv := ha_diff.continuous.fourierInv_fourier_eq ha_int hF_int
  have h0 := congrFun hinv 0
  rw [Real.fourierInv_eq'] at h0
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, smul_eq_mul, one_mul] at h0
  -- Change variables `ξ = (2 * π) * u`
  have hchg : ∫ ξ : ℝ, oscFourier a ξ = (2 * Real.pi : ℝ) • ∫ u : ℝ, 𝓕 a u := by
    have h1 : ∫ ξ : ℝ, oscFourier a ξ = ∫ ξ : ℝ, 𝓕 a ((2 * Real.pi)⁻¹ * ξ) := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      rw [oscFourier_eq_fourier, div_eq_inv_mul]
    rw [h1, Measure.integral_comp_mul_left (fun u => 𝓕 a u) (2 * Real.pi)⁻¹]
    rw [abs_inv, abs_of_pos (by positivity), inv_inv]
  rw [hchg, h0, Complex.real_smul]
  push_cast; ring

/-- Auxiliary `Ioi 0` exponential integral: `∫ t in Ioi 0, exp(-(ε + i s) t) = 1 / (ε + i s)`. -/
private lemma integral_Ioi_cexp_pole (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(((ε : ℂ) + Complex.I * (s : ℂ)) * (t : ℂ))) =
      ((ε : ℂ) + Complex.I * (s : ℂ))⁻¹ := by
  let c : ℂ := (ε : ℂ) + Complex.I * (s : ℂ)
  have hc_re : 0 < c.re := by simp [c, hε]
  have hc_ne : c ≠ 0 := by intro h; rw [h] at hc_re; simp at hc_re
  let F : ℝ → ℂ := fun t => -Complex.exp (-(c * (t : ℂ))) / c
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (Complex.exp (-(c * (t : ℂ)))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -(c * (x : ℂ))) (-c) t := by
      have h0 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-c)
      convert h0 using 1
      · ext x; simp [Complex.ofRealCLM_apply]
      · simp [Complex.ofRealCLM_apply]
    have h2 := (h1.cexp.neg).div_const c
    convert h2 using 1
    field_simp [hc_ne]
  have hint_real : IntegrableOn (fun t : ℝ => Real.exp (-ε * t)) (Ioi (0 : ℝ)) := by
    let G : ℝ → ℝ := fun t => -Real.exp (-ε * t) / ε
    have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt G (Real.exp (-ε * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -ε * x) (-ε) t := by
        simpa using (hasDerivAt_id t).const_mul (-ε)
      have h2 := (h1.exp.neg).div_const ε
      convert h2 using 1; field_simp [ne_of_gt hε]
    have ht : Tendsto G atTop (nhds 0) := by
      have h1 := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (show -ε < 0 by linarith) tendsto_id)
      simpa [G] using (h1.neg).div_const ε
    exact integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => (Real.exp_pos _).le) ht
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-(c * (t : ℂ)))) (Ioi (0 : ℝ)) := by
    refine hint_real.mono' (by fun_prop) ?_
    filter_upwards with t
    rw [Complex.norm_exp]; simp [c, Complex.mul_re]
  have htend : Tendsto F atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun t : ℝ => Real.exp (-ε * t) / ‖c‖) atTop (nhds (0 / ‖c‖)) :=
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)).div_const ‖c‖
    rw [zero_div] at h1
    refine h1.congr (fun t => ?_)
    dsimp only [F]
    rw [norm_div, norm_neg, Complex.norm_exp]; simp [c, Complex.mul_re]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [F, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero] at hftc
  rw [hftc]; ring

/-- Exact half-line identity for `r - i ε`:
`∫ r, e^{i τ r} a(r) / (r - i ε) = i ∫ t in Ioi 0, e^{-ε t} oscFourier a (t - τ)`. -/
private lemma pole_minus_eq_halfline {a : ℝ → ℂ} (ha_diff : ContDiff ℝ ∞ a)
    (ha_supp : HasCompactSupport a) (τ ε : ℝ) (hε : 0 < ε) :
    (∫ r : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r / ((r : ℂ) - (ε : ℂ) * Complex.I)) =
      Complex.I * ∫ t in Ioi (0 : ℝ), Complex.exp (-((ε * t : ℝ) : ℂ)) * oscFourier a (t - τ) := by
  have ha_int : Integrable a := ha_diff.continuous.integrable_of_hasCompactSupport ha_supp
  -- Express `1 / (r - i ε) = i * ∫ t in Ioi 0, exp(-(ε + i r) t)`
  have hpt : ∀ r : ℝ,
      Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r / ((r : ℂ) - (ε : ℂ) * Complex.I) =
      Complex.I * ∫ t in Ioi (0 : ℝ),
        Complex.exp (-((ε * t : ℝ) : ℂ)) * Complex.exp (-(Complex.I * (r : ℂ) * ((t - τ : ℝ) : ℂ))) * a r := by
    intro r
    have hinv : ((r : ℂ) - (ε : ℂ) * Complex.I)⁻¹ = Complex.I * ((ε : ℂ) + Complex.I * (r : ℂ))⁻¹ := by
      have hfac : (r : ℂ) - (ε : ℂ) * Complex.I = (-Complex.I) * ((ε : ℂ) + Complex.I * (r : ℂ)) := by
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination (r : ℂ) * hI2
      rw [hfac, mul_inv]
      have hinvI : (-Complex.I)⁻¹ = Complex.I := by
        rw [inv_eq_iff_eq_inv]; simp [Complex.inv_I]
      rw [hinvI, mul_comm]
    rw [div_eq_mul_inv, hinv, ← integral_Ioi_cexp_pole ε hε r]
    have hpull : Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r *
        (Complex.I * ∫ t in Ioi (0 : ℝ), Complex.exp (-(((ε : ℂ) + Complex.I * (r : ℂ)) * (t : ℂ)))) =
        Complex.I * ∫ t in Ioi (0 : ℝ),
          Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r *
            Complex.exp (-(((ε : ℂ) + Complex.I * (r : ℂ)) * (t : ℂ))) := by
      rw [← mul_assoc, mul_comm (Complex.exp _ * a r) Complex.I, mul_assoc, ← integral_const_mul]
    rw [hpull]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    have hexp : Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) *
        Complex.exp (-(((ε : ℂ) + Complex.I * (r : ℂ)) * (t : ℂ))) =
        Complex.exp (-((ε * t : ℝ) : ℂ)) * Complex.exp (-(Complex.I * (r : ℂ) * ((t - τ : ℝ) : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    linear_combination a r * hexp
  have hint_prod : Integrable
      (fun p : ℝ × ℝ => Complex.exp (-((ε * p.2 : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * (p.1 : ℂ) * ((p.2 - τ : ℝ) : ℂ))) * a p.1)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hreal_t : Integrable (fun t : ℝ => Real.exp (-ε * t)) (volume.restrict (Ioi (0 : ℝ))) := by
      let G : ℝ → ℝ := fun t => -Real.exp (-ε * t) / ε
      have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt G (Real.exp (-ε * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => -ε * x) (-ε) t := by
          simpa using (hasDerivAt_id t).const_mul (-ε)
        have h2 := (h1.exp.neg).div_const ε
        convert h2 using 1; field_simp [ne_of_gt hε]
      have ht : Tendsto G atTop (nhds 0) := by
        have h1 := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (show -ε < 0 by linarith) tendsto_id)
        simpa [G] using (h1.neg).div_const ε
      exact integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => (Real.exp_pos _).le) ht
    have hdom : Integrable (fun p : ℝ × ℝ => ‖a p.1‖ * Real.exp (-ε * p.2))
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := ha_int.norm.mul_prod hreal_t
    refine hdom.mono' ?_ ?_
    · exact ((by fun_prop : Continuous fun p : ℝ × ℝ =>
        Complex.exp (-((ε * p.2 : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * (p.1 : ℂ) * ((p.2 - τ : ℝ) : ℂ)))).mul
        (ha_diff.continuous.comp continuous_fst)).aestronglyMeasurable
    · filter_upwards with p
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
      have h1 : (-((ε * p.2 : ℝ) : ℂ)).re = -ε * p.2 := by simp
      have h2 : (-(Complex.I * (p.1 : ℂ) * ((p.2 - τ : ℝ) : ℂ))).re = 0 := by simp
      rw [h1, h2, Real.exp_zero, mul_one, mul_comm]
  calc (∫ r : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r / ((r : ℂ) - (ε : ℂ) * Complex.I))
      = ∫ r : ℝ, Complex.I * ∫ t in Ioi (0 : ℝ),
          Complex.exp (-((ε * t : ℝ) : ℂ)) * Complex.exp (-(Complex.I * (r : ℂ) * ((t - τ : ℝ) : ℂ))) * a r := by
        refine integral_congr_ae (Eventually.of_forall hpt)
    _ = Complex.I * ∫ r : ℝ, ∫ t in Ioi (0 : ℝ),
          Complex.exp (-((ε * t : ℝ) : ℂ)) * Complex.exp (-(Complex.I * (r : ℂ) * ((t - τ : ℝ) : ℂ))) * a r :=
        integral_const_mul _ _
    _ = Complex.I * ∫ t in Ioi (0 : ℝ), ∫ r : ℝ,
          Complex.exp (-((ε * t : ℝ) : ℂ)) * Complex.exp (-(Complex.I * (r : ℂ) * ((t - τ : ℝ) : ℂ))) * a r := by
        rw [integral_integral_swap hint_prod]
    _ = Complex.I * ∫ t in Ioi (0 : ℝ), Complex.exp (-((ε * t : ℝ) : ℂ)) * oscFourier a (t - τ) := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
        unfold oscFourier
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun r => ?_)
        ring

/-- Exact half-line identity for `r + i ε`:
`∫ r, e^{i τ r} a(r) / (r + i ε) = -i ∫ t in Ioi 0, e^{-ε t} oscFourier a (-(τ + t))`. -/
private lemma pole_plus_eq_halfline {a : ℝ → ℂ} (ha_diff : ContDiff ℝ ∞ a)
    (ha_supp : HasCompactSupport a) (τ ε : ℝ) (hε : 0 < ε) :
    (∫ r : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r / ((r : ℂ) + (ε : ℂ) * Complex.I)) =
      -Complex.I * ∫ t in Ioi (0 : ℝ), Complex.exp (-((ε * t : ℝ) : ℂ)) * oscFourier a (-(τ + t)) := by
  have ha_int : Integrable a := ha_diff.continuous.integrable_of_hasCompactSupport ha_supp
  have hpt : ∀ r : ℝ,
      Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r / ((r : ℂ) + (ε : ℂ) * Complex.I) =
      -Complex.I * ∫ t in Ioi (0 : ℝ),
        Complex.exp (-((ε * t : ℝ) : ℂ)) * Complex.exp (-(Complex.I * (r : ℂ) * ((-(τ + t) : ℝ) : ℂ))) * a r := by
    intro r
    have hinv : ((r : ℂ) + (ε : ℂ) * Complex.I)⁻¹ = -Complex.I * ((ε : ℂ) + Complex.I * ((-r : ℝ) : ℂ))⁻¹ := by
      have hfac : (r : ℂ) + (ε : ℂ) * Complex.I = Complex.I * ((ε : ℂ) + Complex.I * ((-r : ℝ) : ℂ)) := by
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        push_cast; linear_combination (r : ℂ) * hI2
      rw [hfac, mul_inv, Complex.inv_I, mul_comm]
    rw [div_eq_mul_inv, hinv, ← integral_Ioi_cexp_pole ε hε (-r)]
    have hpull : Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r *
        (-Complex.I * ∫ t in Ioi (0 : ℝ), Complex.exp (-(((ε : ℂ) + Complex.I * ((-r : ℝ) : ℂ)) * (t : ℂ)))) =
        -Complex.I * ∫ t in Ioi (0 : ℝ),
          Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r *
            Complex.exp (-(((ε : ℂ) + Complex.I * ((-r : ℝ) : ℂ)) * (t : ℂ))) := by
      rw [← mul_assoc, mul_comm (Complex.exp _ * a r) (-Complex.I), mul_assoc, ← integral_const_mul]
    rw [hpull]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    have hexp : Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) *
        Complex.exp (-(((ε : ℂ) + Complex.I * ((-r : ℝ) : ℂ)) * (t : ℂ))) =
        Complex.exp (-((ε * t : ℝ) : ℂ)) * Complex.exp (-(Complex.I * (r : ℂ) * ((-(τ + t) : ℝ) : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    linear_combination a r * hexp
  have hint_prod : Integrable
      (fun p : ℝ × ℝ => Complex.exp (-((ε * p.2 : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * (p.1 : ℂ) * ((-(τ + p.2) : ℝ) : ℂ))) * a p.1)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hreal_t : Integrable (fun t : ℝ => Real.exp (-ε * t)) (volume.restrict (Ioi (0 : ℝ))) := by
      let G : ℝ → ℝ := fun t => -Real.exp (-ε * t) / ε
      have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt G (Real.exp (-ε * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => -ε * x) (-ε) t := by
          simpa using (hasDerivAt_id t).const_mul (-ε)
        have h2 := (h1.exp.neg).div_const ε
        convert h2 using 1; field_simp [ne_of_gt hε]
      have ht : Tendsto G atTop (nhds 0) := by
        have h1 := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (show -ε < 0 by linarith) tendsto_id)
        simpa [G] using (h1.neg).div_const ε
      exact integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => (Real.exp_pos _).le) ht
    have hdom : Integrable (fun p : ℝ × ℝ => ‖a p.1‖ * Real.exp (-ε * p.2))
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := ha_int.norm.mul_prod hreal_t
    refine hdom.mono' ?_ ?_
    · exact ((by fun_prop : Continuous fun p : ℝ × ℝ =>
        Complex.exp (-((ε * p.2 : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * (p.1 : ℂ) * ((-(τ + p.2) : ℝ) : ℂ)))).mul
        (ha_diff.continuous.comp continuous_fst)).aestronglyMeasurable
    · filter_upwards with p
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
      have h1 : (-((ε * p.2 : ℝ) : ℂ)).re = -ε * p.2 := by simp
      have h2 : (-(Complex.I * (p.1 : ℂ) * ((-(τ + p.2) : ℝ) : ℂ))).re = 0 := by simp
      rw [h1, h2, Real.exp_zero, mul_one, mul_comm]
  calc (∫ r : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r / ((r : ℂ) + (ε : ℂ) * Complex.I))
      = ∫ r : ℝ, -Complex.I * ∫ t in Ioi (0 : ℝ),
          Complex.exp (-((ε * t : ℝ) : ℂ)) * Complex.exp (-(Complex.I * (r : ℂ) * ((-(τ + t) : ℝ) : ℂ))) * a r := by
        refine integral_congr_ae (Eventually.of_forall hpt)
    _ = -Complex.I * ∫ r : ℝ, ∫ t in Ioi (0 : ℝ),
          Complex.exp (-((ε * t : ℝ) : ℂ)) * Complex.exp (-(Complex.I * (r : ℂ) * ((-(τ + t) : ℝ) : ℂ))) * a r :=
        integral_const_mul _ _
    _ = -Complex.I * ∫ t in Ioi (0 : ℝ), ∫ r : ℝ,
          Complex.exp (-((ε * t : ℝ) : ℂ)) * Complex.exp (-(Complex.I * (r : ℂ) * ((-(τ + t) : ℝ) : ℂ))) * a r := by
        rw [integral_integral_swap hint_prod]
    _ = -Complex.I * ∫ t in Ioi (0 : ℝ), Complex.exp (-((ε * t : ℝ) : ℂ)) * oscFourier a (-(τ + t)) := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
        unfold oscFourier
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun r => ?_)
        ring

/-- Elementary tail integral `∫ u in Ioi τ, 1 / u^(N + 2) = 1 / ((N + 1) * τ^(N + 1))` for `τ > 0`. -/
private lemma integral_Ioi_inv_pow (N : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ u in Ioi τ, (u ^ (N + 2))⁻¹ = ((N + 1 : ℝ) * τ ^ (N + 1))⁻¹ := by
  let F : ℝ → ℝ := fun u => -(((N + 1 : ℝ) * u ^ (N + 1))⁻¹)
  have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ u ∈ Ici τ, HasDerivAt F ((u ^ (N + 2))⁻¹) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hτ hu
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have hpow : HasDerivAt (fun x : ℝ => (N + 1 : ℝ) * x ^ (N + 1))
        ((N + 1 : ℝ) * ((N + 1 : ℝ) * u ^ N)) u := by
      simpa using (hasDerivAt_pow (N + 1) u).const_mul (N + 1 : ℝ)
    have hinv := (hpow.inv (by positivity)).neg
    convert hinv using 1
    field_simp [hN1, hu_ne]
    ring
  have htend : Tendsto F atTop (nhds 0) := by
    have hp : Tendsto (fun u : ℝ => u ^ (N + 1)) atTop atTop :=
      tendsto_pow_atTop (Nat.succ_ne_zero N)
    have h1 : Tendsto (fun u : ℝ => (N + 1 : ℝ) * u ^ (N + 1)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) hp
    simpa [F] using (tendsto_inv_atTop_zero.comp h1).neg
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun u hu => by have : 0 < u := lt_trans hτ hu; positivity) htend
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [F, zero_sub, neg_neg] at hftc
  exact hftc

/-- Section 6.3 (half-line oscillatory integral asymptotics with explicit `L¹`-seminorm constants):
For every smooth (`ContDiff ℝ ∞`) compactly supported `a : ℝ → ℂ`, both `ε ↓ 0`
regularization limits exist for every `τ : ℝ`:
- `L_minus(a, τ) = lim_{ε ↓ 0} ∫ e^{iτr} a(r) / (r - i ε) dr = i ∫_{-τ}^∞ oscFourier a ξ dξ`,
- `L_plus(a, τ)  = lim_{ε ↓ 0} ∫ e^{iτr} a(r) / (r + i ε) dr = -i ∫_{τ}^∞ oscFourier a (-ξ) dξ`,
and for EVERY `N : ℕ` and `τ > 0`, with the explicit `L¹`-derivative constant
`M(a, N) = ∫ r, ‖iteratedDeriv (N + 2) a r‖` (uniform over families whose `L¹` derivative
seminorm is uniformly bounded):
- `‖L_minus(a, τ) - 2πi a(0)‖ ≤ M(a, N) / ((N + 1) * τ^(N + 1))`,
- `‖L_plus(a, τ)‖ ≤ M(a, N) / ((N + 1) * τ^(N + 1))`. -/
theorem sec6_halfline_pole_asymptotics
    (a : ℝ → ℂ) (ha_diff : ContDiff ℝ ∞ a) (ha_supp : HasCompactSupport a) :
    let Lminus : ℝ → ℂ := fun τ => Complex.I * ∫ ξ in Ioi (-τ), oscFourier a ξ
    let Lplus : ℝ → ℂ := fun τ => -Complex.I * ∫ ξ in Ioi τ, oscFourier a (-ξ)
    (∀ τ : ℝ,
      Tendsto (fun ε : ℝ =>
        ∫ r : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r / ((r : ℂ) - (ε : ℂ) * Complex.I))
        (nhdsWithin 0 (Ioi 0)) (nhds (Lminus τ))) ∧
    (∀ τ : ℝ,
      Tendsto (fun ε : ℝ =>
        ∫ r : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r / ((r : ℂ) + (ε : ℂ) * Complex.I))
        (nhdsWithin 0 (Ioi 0)) (nhds (Lplus τ))) ∧
    (∀ (N : ℕ) (τ : ℝ), 0 < τ →
      ‖Lminus τ - (2 * Real.pi * Complex.I) * a 0‖ ≤
        (∫ r : ℝ, ‖iteratedDeriv (N + 2) a r‖) / ((N + 1 : ℝ) * τ ^ (N + 1)) ∧
      ‖Lplus τ‖ ≤
        (∫ r : ℝ, ‖iteratedDeriv (N + 2) a r‖) / ((N + 1 : ℝ) * τ ^ (N + 1))) := by
  intro Lminus Lplus
  have hosc_int : Integrable (oscFourier a) := integrable_oscFourier ha_diff ha_supp
  refine ⟨?_, ?_, ?_⟩
  · -- Limit as `ε ↓ 0` for `r - i ε`
    intro τ
    have hshift : ∫ t in Ioi (0 : ℝ), oscFourier a (t - τ) = ∫ ξ in Ioi (-τ), oscFourier a ξ := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      rw [← integral_sub_right_eq_self (fun ξ : ℝ => (Ioi (-τ)).indicator (oscFourier a) ξ) τ]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · have ht' : t - τ ∈ Ioi (-τ) := by simp only [mem_Ioi] at ht ⊢; linarith
        dsimp only; rw [indicator_of_mem ht, indicator_of_mem ht']
      · have ht' : t - τ ∉ Ioi (-τ) := by simp only [mem_Ioi] at ht ⊢; linarith
        dsimp only; rw [indicator_of_notMem ht, indicator_of_notMem ht']
    have hdct : Tendsto (fun ε : ℝ =>
        ∫ t in Ioi (0 : ℝ), Complex.exp (-((ε * t : ℝ) : ℂ)) * oscFourier a (t - τ))
        (nhdsWithin 0 (Ioi 0)) (nhds (∫ t in Ioi (0 : ℝ), oscFourier a (t - τ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun t => ‖oscFourier a (t - τ)‖) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun ε => ?_
        exact ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-((ε * t : ℝ) : ℂ))).aestronglyMeasurable).mul
          (hosc_int.comp_sub_right τ).aestronglyMeasurable.restrict
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul, Complex.norm_exp]
        have hre : (-((ε * t : ℝ) : ℂ)).re = -(ε * t) := by simp
        rw [hre]
        have hexp_le : Real.exp (-(ε * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hε.out, ht.out])
        exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
      · exact (hosc_int.comp_sub_right τ).norm.integrableOn
      · filter_upwards with t
        have h1 : Tendsto (fun ε : ℝ => Complex.exp (-((ε * t : ℝ) : ℂ)))
            (nhdsWithin 0 (Ioi 0)) (nhds (Complex.exp (-((0 * t : ℝ) : ℂ)))) :=
          ((by fun_prop : Continuous fun ε : ℝ => Complex.exp (-((ε * t : ℝ) : ℂ))).tendsto 0).mono_left
            nhdsWithin_le_nhds
        simpa using h1.mul_const (oscFourier a (t - τ))
    have hmul := (tendsto_const_nhds (x := Complex.I)).mul hdct
    rw [hshift] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (pole_minus_eq_halfline ha_diff ha_supp τ ε hε).symm
  · -- Limit as `ε ↓ 0` for `r + i ε`
    intro τ
    have hshift : ∫ t in Ioi (0 : ℝ), oscFourier a (-(τ + t)) = ∫ ξ in Ioi τ, oscFourier a (-ξ) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      rw [← integral_add_left_eq_self (fun ξ : ℝ => (Ioi τ).indicator (fun u => oscFourier a (-u)) ξ) τ]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · have ht' : τ + t ∈ Ioi τ := by simp only [mem_Ioi] at ht ⊢; linarith
        dsimp only; rw [indicator_of_mem ht, indicator_of_mem ht']
      · have ht' : τ + t ∉ Ioi τ := by simp only [mem_Ioi] at ht ⊢; linarith
        dsimp only; rw [indicator_of_notMem ht, indicator_of_notMem ht']
    have hosc_shift_int : Integrable (fun t : ℝ => oscFourier a (-(τ + t))) := by
      have h1 := (hosc_int.comp_neg).comp_add_left τ
      simpa [Function.comp_def] using h1
    have hdct : Tendsto (fun ε : ℝ =>
        ∫ t in Ioi (0 : ℝ), Complex.exp (-((ε * t : ℝ) : ℂ)) * oscFourier a (-(τ + t)))
        (nhdsWithin 0 (Ioi 0)) (nhds (∫ t in Ioi (0 : ℝ), oscFourier a (-(τ + t)))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun t => ‖oscFourier a (-(τ + t))‖) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun ε => ?_
        exact ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-((ε * t : ℝ) : ℂ))).aestronglyMeasurable).mul
          hosc_shift_int.aestronglyMeasurable.restrict
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul, Complex.norm_exp]
        have hre : (-((ε * t : ℝ) : ℂ)).re = -(ε * t) := by simp
        rw [hre]
        have hexp_le : Real.exp (-(ε * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hε.out, ht.out])
        exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
      · exact hosc_shift_int.norm.integrableOn
      · filter_upwards with t
        have h1 : Tendsto (fun ε : ℝ => Complex.exp (-((ε * t : ℝ) : ℂ)))
            (nhdsWithin 0 (Ioi 0)) (nhds (Complex.exp (-((0 * t : ℝ) : ℂ)))) :=
          ((by fun_prop : Continuous fun ε : ℝ => Complex.exp (-((ε * t : ℝ) : ℂ))).tendsto 0).mono_left
            nhdsWithin_le_nhds
        simpa using h1.mul_const (oscFourier a (-(τ + t)))
    have hmul := (tendsto_const_nhds (x := -Complex.I)).mul hdct
    rw [hshift] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (pole_plus_eq_halfline ha_diff ha_supp τ ε hε).symm
  · -- Quantitative `O_N(τ^{-(N+1)})` bounds for both `Lminus - 2πi a(0)` and `Lplus`
    intro N τ hτ
    let M : ℝ := ∫ r : ℝ, ‖iteratedDeriv (N + 2) a r‖
    have hM_nonneg : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
    have htail_bound : ‖∫ ξ in Ioi τ, oscFourier a (-ξ)‖ ≤ M / ((N + 1 : ℝ) * τ ^ (N + 1)) := by
      have hdom_int : IntegrableOn (fun ξ : ℝ => M * (ξ ^ (N + 2))⁻¹) (Ioi τ) := by
        have h1 : IntegrableOn (fun ξ : ℝ => (ξ ^ (N + 2))⁻¹) (Ioi τ) := by
          let F : ℝ → ℝ := fun u => -(((N + 1 : ℝ) * u ^ (N + 1))⁻¹)
          have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
          have hd : ∀ u ∈ Ici τ, HasDerivAt F ((u ^ (N + 2))⁻¹) u := by
            intro u hu
            have hu_ne : u ≠ 0 := ne_of_gt (lt_of_lt_of_le hτ hu)
            have hpow : HasDerivAt (fun x : ℝ => (N + 1 : ℝ) * x ^ (N + 1))
                ((N + 1 : ℝ) * ((N + 1 : ℝ) * u ^ N)) u := by
              simpa using (hasDerivAt_pow (N + 1) u).const_mul (N + 1 : ℝ)
            have hinv := (hpow.inv (by have : 0 < u := lt_of_lt_of_le hτ hu; positivity)).neg
            convert hinv using 1; field_simp [hN1, hu_ne]; ring
          have ht : Tendsto F atTop (nhds 0) := by
            have hp : Tendsto (fun u : ℝ => u ^ (N + 1)) atTop atTop :=
              tendsto_pow_atTop (Nat.succ_ne_zero N)
            simpa [F] using (tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (show 0 < (N + 1 : ℝ) by positivity) hp)).neg
          exact integrableOn_Ioi_deriv_of_nonneg' hd (fun u hu => by have : 0 < u := lt_trans hτ hu; positivity) ht
        exact h1.const_mul M
      calc ‖∫ ξ in Ioi τ, oscFourier a (-ξ)‖
          ≤ ∫ ξ in Ioi τ, ‖oscFourier a (-ξ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ ξ in Ioi τ, M * (ξ ^ (N + 2))⁻¹ := by
            refine setIntegral_mono_on (hosc_int.comp_neg).norm.integrableOn hdom_int measurableSet_Ioi
              (fun ξ hξ => ?_)
            have hξ_pos : 0 < ξ := lt_trans hτ hξ
            have hsem := norm_oscFourier_le_seminorm ha_diff ha_supp (N + 2) (-ξ)
            rw [abs_neg, abs_of_pos hξ_pos] at hsem
            rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hξ_pos (N + 2)), mul_comm]
            exact hsem
        _ = M * ∫ ξ in Ioi τ, (ξ ^ (N + 2))⁻¹ := integral_const_mul M _
        _ = M / ((N + 1 : ℝ) * τ ^ (N + 1)) := by
            rw [integral_Ioi_inv_pow N hτ, div_eq_mul_inv]
    constructor
    · -- `Lminus τ - 2πi a(0) = -i ∫_{Iic (-τ)} oscFourier a ξ = -i ∫_{Ioi τ} oscFourier a (-ξ)`
      have hsplit : ∫ ξ : ℝ, oscFourier a ξ =
          (∫ ξ in Iic (-τ), oscFourier a ξ) + (∫ ξ in Ioi (-τ), oscFourier a ξ) := by
        rw [← setIntegral_univ, ← Iic_union_Ioi (a := -τ),
          setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
            hosc_int.integrableOn hosc_int.integrableOn]
      have hfull := integral_oscFourier_eq ha_diff ha_supp
      have hdiff : Lminus τ - (2 * Real.pi * Complex.I) * a 0 =
          -Complex.I * ∫ ξ in Iic (-τ), oscFourier a ξ := by
        dsimp only [Lminus]
        have h1 : Complex.I * ∫ ξ : ℝ, oscFourier a ξ = (2 * Real.pi * Complex.I) * a 0 := by
          rw [hfull]; ring
        rw [← h1, hsplit]; ring
      have hrefl : ∫ ξ in Iic (-τ), oscFourier a ξ = ∫ ξ in Ioi τ, oscFourier a (-ξ) :=
        (integral_comp_neg_Ioi (f := oscFourier a) τ).symm
      rw [hdiff, hrefl, norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact htail_bound
    · dsimp only [Lplus]
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact htail_bound

/-! #### 2D Iterated Positive-Phase Half-Line Pole Asymptotics (Section 6.3, Proposition 6.3)

Applies `sec6_halfline_pole_asymptotics` successively in `r = u - E` and `r' = v - E` to any
smooth (`ContDiff ℝ ∞`) compactly supported joint test `b : ℝ × ℝ → ℂ`:
- Upper boundary `(r - i0, r' - i0)` converges to `(2πi)² b(0, 0)` at rate `O_N(τ^{-(N+1)})`;
- Lower boundary `(r + i0, r' + i0)` converges to `0` at rate `O_N(τ^{-(N+2)})`. -/

/-- First-slot iterated partial derivative `∂₁^k b (r, r')`. -/
noncomputable def partial1 (k : ℕ) (b : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  iteratedDeriv k (fun t : ℝ => b (t, p.2)) p.1

/-- Express `∂₁^k b` via `iteratedFDeriv` along `(1, 0)` to inherit `ContDiff ℝ ∞` and compact support. -/
lemma partial1_eq_iteratedFDeriv {b : ℝ × ℝ → ℂ} (hb : ContDiff ℝ ∞ b) (k : ℕ) :
    ∀ p : ℝ × ℝ, partial1 k b p = iteratedFDeriv ℝ k b p (fun _ => ((1 : ℝ), (0 : ℝ))) := by
  induction k with
  | zero =>
    intro p
    simp [partial1, iteratedDeriv_zero]
  | succ k ih =>
    intro p
    unfold partial1
    rw [iteratedDeriv_succ]
    have heq : (iteratedDeriv k fun t : ℝ => b (t, p.2)) =
        (fun t : ℝ => iteratedFDeriv ℝ k b (t, p.2) (fun _ => ((1 : ℝ), (0 : ℝ)))) := by
      ext t; exact ih (t, p.2)
    rw [heq]
    let e1 : ℝ × ℝ := (1, 0)
    let evalCLM : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℂ (fun _ => e1)
    have hdiff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ k b) p := by
      have hcd : ContDiff ℝ 1 (iteratedFDeriv ℝ k b) := by
        have hcd' : ContDiff ℝ ∞ (iteratedFDeriv ℝ k b) :=
          hb.iteratedFDeriv_right (n := ∞) (by simp)
        exact hcd'.of_le (by simp)
      exact hcd.differentiable one_ne_zero p
    have hpair : HasDerivAt (fun t : ℝ => (t, p.2)) e1 p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hcomp : HasDerivAt (fun t : ℝ => (iteratedFDeriv ℝ k b (t, p.2)) (fun _ => ((1 : ℝ), (0 : ℝ))))
        (evalCLM ((fderiv ℝ (iteratedFDeriv ℝ k b) p) e1)) p.1 := by
      have h1 := (evalCLM.hasFDerivAt.comp p hdiff_iter.hasFDerivAt).comp_hasDerivAt p.1 hpair
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply, evalCLM, e1] using h1
    rw [hcomp.deriv]
    simp only [evalCLM, ContinuousMultilinearMap.apply_apply]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

private lemma partial1_contDiff_and_support {b : ℝ × ℝ → ℂ} (hb_diff : ContDiff ℝ ∞ b)
    (_hb_supp : HasCompactSupport b) (k : ℕ) :
    ContDiff ℝ ∞ (partial1 k b) ∧ tsupport (partial1 k b) ⊆ tsupport b := by
  have hsub_iter : ∀ n : ℕ, tsupport (iteratedFDeriv ℝ n b) ⊆ tsupport b := by
    intro n
    induction n with
    | zero =>
      refine closure_minimal (fun p hp => ?_) isClosed_closure
      apply subset_closure
      intro h0
      apply hp
      ext v
      simp [h0]
    | succ n ihn =>
      refine Subset.trans ?_ ihn
      have hcl : tsupport (fderiv ℝ (iteratedFDeriv ℝ n b)) ⊆ tsupport (iteratedFDeriv ℝ n b) :=
        tsupport_fderiv_subset ℝ
      refine Subset.trans ?_ hcl
      refine closure_minimal (fun p hp => ?_) isClosed_closure
      apply subset_closure
      intro h0
      apply hp
      ext v
      rw [iteratedFDeriv_succ_apply_left, h0]
      simp
  have heq : partial1 k b = fun p : ℝ × ℝ => iteratedFDeriv ℝ k b p (fun _ => ((1 : ℝ), (0 : ℝ))) :=
    funext (partial1_eq_iteratedFDeriv hb_diff k)
  rw [heq]
  let evalCLM : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ →L[ℝ] ℂ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℂ (fun _ => ((1 : ℝ), (0 : ℝ)))
  have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => evalCLM (iteratedFDeriv ℝ k b p)) :=
    evalCLM.contDiff.comp (hb_diff.iteratedFDeriv_right (n := ∞) (by simp))
  refine ⟨hcd, ?_⟩
  refine Subset.trans ?_ (hsub_iter k)
  refine closure_minimal (fun p hp => ?_) isClosed_closure
  apply subset_closure
  intro h0
  apply hp
  simp [h0]

private lemma slice2_contDiff_and_support {b : ℝ × ℝ → ℂ} (hb_diff : ContDiff ℝ ∞ b)
    (hb_supp : HasCompactSupport b) (r : ℝ) :
    ContDiff ℝ ∞ (fun r' : ℝ => b (r, r')) ∧ HasCompactSupport (fun r' : ℝ => b (r, r')) := by
  refine ⟨hb_diff.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  obtain ⟨R, hR⟩ := hb_supp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro r' hr'
  have hmem := hR (subset_tsupport b hr')
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have h2 : |r'| ≤ R := le_trans (by simp [Real.norm_eq_abs]) hmem
  exact abs_le.mp h2

private lemma slice2_iteratedDeriv_bound {b : ℝ × ℝ → ℂ} (hb_diff : ContDiff ℝ ∞ b)
    (hb_supp : HasCompactSupport b) (m : ℕ) :
    ∃ R B : ℝ, 0 ≤ R ∧ 0 ≤ B ∧
      (∀ p : ℝ × ℝ, R < |p.1| ∨ R < |p.2| → b p = 0) ∧
      (∀ p : ℝ × ℝ, R < |p.1| ∨ R < |p.2| → iteratedDeriv m (fun t' : ℝ => b (p.1, t')) p.2 = 0) ∧
      (∀ p : ℝ × ℝ, ‖iteratedDeriv m (fun t' : ℝ => b (p.1, t')) p.2‖ ≤ B) := by
  obtain ⟨R₀, hR₀⟩ := hb_supp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R : ℝ := max R₀ 0 + 1
  have hR_nn : 0 ≤ R := by dsimp [R]; linarith [le_max_right R₀ 0]
  have hvan_b : ∀ p : ℝ × ℝ, R < |p.1| ∨ R < |p.2| → b p = 0 := by
    intro p hp
    by_contra hne
    have hmem := hR₀ (subset_tsupport b hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    rcases hp with h1 | h2
    · have := le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le p) hmem
      dsimp [R] at h1; linarith [le_max_left R₀ 0]
    · have := le_trans (by simpa [Real.norm_eq_abs] using norm_snd_le p) hmem
      dsimp [R] at h2; linarith [le_max_left R₀ 0]
  have heq : ∀ p : ℝ × ℝ,
      iteratedDeriv m (fun t' : ℝ => b (p.1, t')) p.2 =
        iteratedFDeriv ℝ m b p (fun _ => ((0 : ℝ), (1 : ℝ))) := by
    induction m with
    | zero => intro p; simp [iteratedDeriv_zero]
    | succ n ih =>
      intro p
      rw [iteratedDeriv_succ]
      have hf : (iteratedDeriv n fun t' : ℝ => b (p.1, t')) =
          (fun t' : ℝ => iteratedFDeriv ℝ n b (p.1, t') (fun _ => ((0 : ℝ), (1 : ℝ)))) := by
        ext t'; exact ih (p.1, t')
      rw [hf]
      let e2 : ℝ × ℝ := (0, 1)
      let evalCLM : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℂ →L[ℝ] ℂ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × ℝ) ℂ (fun _ => e2)
      have hdiff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ n b) p := by
        have hcd : ContDiff ℝ ∞ (iteratedFDeriv ℝ n b) :=
          hb_diff.iteratedFDeriv_right (n := ∞) (by simp)
        exact (hcd.of_le (by simp)).differentiable one_ne_zero p
      have hpair : HasDerivAt (fun t' : ℝ => (p.1, t')) e2 p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      have hcomp : HasDerivAt (fun t' : ℝ => (iteratedFDeriv ℝ n b (p.1, t')) (fun _ => ((0 : ℝ), (1 : ℝ))))
          (evalCLM ((fderiv ℝ (iteratedFDeriv ℝ n b) p) e2)) p.2 := by
        have h1 := (evalCLM.hasFDerivAt.comp p hdiff_iter.hasFDerivAt).comp_hasDerivAt p.2 hpair
        simpa [Function.comp_def, ContinuousLinearMap.comp_apply, evalCLM, e2] using h1
      rw [hcomp.deriv]
      simp only [evalCLM, ContinuousMultilinearMap.apply_apply]
      rw [iteratedFDeriv_succ_apply_left]
      rfl
  let g : ℝ × ℝ → ℂ := fun p => iteratedDeriv m (fun t' : ℝ => b (p.1, t')) p.2
  have hg_cont : Continuous g := by
    have heqg : g = fun p : ℝ × ℝ => iteratedFDeriv ℝ m b p (fun _ => ((0 : ℝ), (1 : ℝ))) := funext heq
    rw [heqg]
    let evalCLM : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ × ℝ) ℂ →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => ℝ × ℝ) ℂ (fun _ => ((0 : ℝ), (1 : ℝ)))
    have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => evalCLM (iteratedFDeriv ℝ m b p)) :=
      evalCLM.contDiff.comp (hb_diff.iteratedFDeriv_right (n := ∞) (by simp))
    exact hcd.continuous
  have hvan_g : ∀ p : ℝ × ℝ, R < |p.1| ∨ R < |p.2| → g p = 0 := by
    intro p hp
    have hopen : IsOpen { q : ℝ × ℝ | R < |q.1| ∨ R < |q.2| } :=
      (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).union
        (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))
    have hev : (fun t' : ℝ => b (p.1, t')) =ᶠ[𝓝 p.2] 0 := by
      have hcont_sl : Continuous (fun t' : ℝ => (p.1, t')) := continuous_const.prodMk continuous_id
      filter_upwards [hcont_sl.continuousAt.preimage_mem_nhds (hopen.mem_nhds hp)] with t' ht'
      exact hvan_b (p.1, t') ht'
    change iteratedDeriv m (fun t' : ℝ => b (p.1, t')) p.2 = 0
    rw [hev.iteratedDeriv_eq]; simp
  obtain ⟨B₀, hB₀⟩ := ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn
    hg_cont.continuousOn
  refine ⟨R, max B₀ 0, hR_nn, le_max_right _ _, hvan_b, hvan_g, fun p => ?_⟩
  by_cases hmem : p ∈ Icc (-R) R ×ˢ Icc (-R) R
  · exact le_trans (hB₀ p hmem) (le_max_left _ _)
  · have hout : R < |p.1| ∨ R < |p.2| := by
      by_contra hnot; push Not at hnot
      exact hmem ⟨abs_le.mp hnot.1, abs_le.mp hnot.2⟩
    rw [show iteratedDeriv m (fun t' : ℝ => b (p.1, t')) p.2 = 0 from hvan_g p hout, norm_zero]
    exact le_max_right _ _

/-- Differentiating `r ↦ oscFourier (fun r' => b (r, r')) ξ` under the integral sign. -/
private lemma hasDerivAt_oscFourier_slice {b : ℝ × ℝ → ℂ} (hb_diff : ContDiff ℝ ∞ b)
    (hb_supp : HasCompactSupport b) (ξ r₀ : ℝ) :
    HasDerivAt (fun r : ℝ => oscFourier (fun r' : ℝ => b (r, r')) ξ)
      (oscFourier (fun r' : ℝ => partial1 1 b (r₀, r')) ξ) r₀ := by
  have hp1 := partial1_contDiff_and_support hb_diff hb_supp 1
  have hp1_supp : HasCompactSupport (partial1 1 b) :=
    HasCompactSupport.of_support_subset_isCompact hb_supp.isCompact
      (Subset.trans subset_closure hp1.2)
  obtain ⟨R, B, hR_nn, hB_nn, hvan_p1, _, hbound_p1⟩ := slice2_iteratedDeriv_bound hp1.1 hp1_supp 0
  have hbound_p1' : ∀ p : ℝ × ℝ, ‖partial1 1 b p‖ ≤ B := fun p => by
    simpa [iteratedDeriv_zero] using hbound_p1 p
  let F : ℝ → ℝ → ℂ := fun r r' => Complex.exp (-(Complex.I * (r' : ℂ) * (ξ : ℂ))) * b (r, r')
  let F' : ℝ → ℝ → ℂ := fun r r' => Complex.exp (-(Complex.I * (r' : ℂ) * (ξ : ℂ))) * partial1 1 b (r, r')
  let bound : ℝ → ℝ := (Icc (-R) R).indicator (fun _ => B)
  have hbound_int : Integrable bound :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bound)
    (s := univ) univ_mem
    (Eventually.of_forall fun r =>
      ((by fun_prop : Continuous fun r' : ℝ =>
        Complex.exp (-(Complex.I * (r' : ℂ) * (ξ : ℂ)))).mul
        (hb_diff.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (by
      have h_sl := slice2_contDiff_and_support hb_diff hb_supp r₀
      refine (h_sl.1.continuous.integrable_of_hasCompactSupport h_sl.2).norm.mono' ?_ ?_
      · exact ((by fun_prop : Continuous fun r' : ℝ =>
          Complex.exp (-(Complex.I * (r' : ℂ) * (ξ : ℂ)))).mul h_sl.1.continuous).aestronglyMeasurable
      · filter_upwards with r'
        rw [norm_mul, Complex.norm_exp]
        have hre : (-(Complex.I * (r' : ℂ) * (ξ : ℂ))).re = 0 := by simp
        rw [hre, Real.exp_zero, one_mul])
    (((by fun_prop : Continuous fun r' : ℝ =>
        Complex.exp (-(Complex.I * (r' : ℂ) * (ξ : ℂ)))).mul
        (hp1.1.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun r' r _ => by
      dsimp only [F', bound]
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(Complex.I * (r' : ℂ) * (ξ : ℂ))).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul]
      by_cases hr' : r' ∈ Icc (-R) R
      · rw [indicator_of_mem hr']; exact hbound_p1' (r, r')
      · rw [indicator_of_notMem hr']
        have hout : R < |r'| := by
          by_contra hle; push Not at hle; exact hr' (abs_le.mp hle)
        rw [hvan_p1 (r, r') (Or.inr hout), norm_zero])
    hbound_int
    (Eventually.of_forall fun r' r _ => by
      have hd : HasDerivAt (fun t : ℝ => b (t, r')) (partial1 1 b (r, r')) r := by
        have hcd : ContDiff ℝ 1 (fun t : ℝ => b (t, r')) :=
          (hb_diff.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
        simpa [partial1, iteratedDeriv_one] using (hcd.differentiable one_ne_zero r).hasDerivAt
      exact hd.const_mul (Complex.exp (-(Complex.I * (r' : ℂ) * (ξ : ℂ)))))
  exact hres.2

/-- Differentiating `r ↦ poleMinus1D (fun r' => b (r, r')) τ` and `polePlus1D` under the `ξ`-integral. -/
private lemma hasDerivAt_pole1D_slice {b : ℝ × ℝ → ℂ} (hb_diff : ContDiff ℝ ∞ b)
    (hb_supp : HasCompactSupport b) (τ r₀ : ℝ) :
    HasDerivAt (fun r : ℝ => poleMinus1D (fun r' : ℝ => b (r, r')) τ)
      (poleMinus1D (fun r' : ℝ => partial1 1 b (r₀, r')) τ) r₀ ∧
    HasDerivAt (fun r : ℝ => polePlus1D (fun r' : ℝ => b (r, r')) τ)
      (polePlus1D (fun r' : ℝ => partial1 1 b (r₀, r')) τ) r₀ := by
  have hp1 := partial1_contDiff_and_support hb_diff hb_supp 1
  have hp1_supp : HasCompactSupport (partial1 1 b) :=
    HasCompactSupport.of_support_subset_isCompact hb_supp.isCompact
      (Subset.trans subset_closure hp1.2)
  obtain ⟨R0, B0, hR0_nn, hB0_nn, _, hvan0, hbound0⟩ := slice2_iteratedDeriv_bound hp1.1 hp1_supp 0
  obtain ⟨R2, B2, hR2_nn, hB2_nn, _, hvan2, hbound2⟩ := slice2_iteratedDeriv_bound hp1.1 hp1_supp 2
  let M : ℝ := 2 * R0 * B0 + 2 * R2 * B2
  have hosc_bound : ∀ r ξ : ℝ, ‖oscFourier (fun r' : ℝ => partial1 1 b (r, r')) ξ‖ ≤ M / (1 + ξ ^ 2) := by
    intro r ξ
    have hsl := slice2_contDiff_and_support hp1.1 hp1_supp r
    have h0 := norm_oscFourier_le_seminorm hsl.1 hsl.2 0 ξ
    have h2 := norm_oscFourier_le_seminorm hsl.1 hsl.2 2 ξ
    have hI0 : ∫ r' : ℝ, ‖iteratedDeriv 0 (fun t' : ℝ => partial1 1 b (r, t')) r'‖ ≤ 2 * R0 * B0 := by
      have heq : ∫ r' : ℝ, ‖iteratedDeriv 0 (fun t' : ℝ => partial1 1 b (r, t')) r'‖ =
          ∫ r' in Icc (-R0) R0, ‖iteratedDeriv 0 (fun t' : ℝ => partial1 1 b (r, t')) r'‖ := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun r' hr' => ?_)
        have hout : R0 < |r'| := by by_contra hle; push Not at hle; exact hr' (abs_le.mp hle)
        rw [hvan0 (r, r') (Or.inr hout), norm_zero]
      rw [heq]
      calc ∫ r' in Icc (-R0) R0, ‖iteratedDeriv 0 (fun t' : ℝ => partial1 1 b (r, t')) r'‖
          ≤ ∫ _ in Icc (-R0) R0, B0 :=
            setIntegral_mono_on
              ((hsl.1.continuous.integrable_of_hasCompactSupport hsl.2).norm.integrableOn)
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
              (fun r' _ => hbound0 (r, r'))
        _ = volume.real (Icc (-R0) R0) * B0 := by rw [setIntegral_const, smul_eq_mul]
        _ = 2 * R0 * B0 := by
            rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    have hI2 : ∫ r' : ℝ, ‖iteratedDeriv 2 (fun t' : ℝ => partial1 1 b (r, t')) r'‖ ≤ 2 * R2 * B2 := by
      have hcd2 : ContDiff ℝ ∞ (iteratedDeriv 2 (fun t' : ℝ => partial1 1 b (r, t'))) := by
        simpa [iteratedDeriv_succ, iteratedDeriv_zero] using
          (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hsl.1).2).2
      have hsupp2 : HasCompactSupport (iteratedDeriv 2 (fun t' : ℝ => partial1 1 b (r, t'))) := by
        simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hsl.2.deriv.deriv
      have heq : ∫ r' : ℝ, ‖iteratedDeriv 2 (fun t' : ℝ => partial1 1 b (r, t')) r'‖ =
          ∫ r' in Icc (-R2) R2, ‖iteratedDeriv 2 (fun t' : ℝ => partial1 1 b (r, t')) r'‖ := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun r' hr' => ?_)
        have hout : R2 < |r'| := by by_contra hle; push Not at hle; exact hr' (abs_le.mp hle)
        rw [hvan2 (r, r') (Or.inr hout), norm_zero]
      rw [heq]
      calc ∫ r' in Icc (-R2) R2, ‖iteratedDeriv 2 (fun t' : ℝ => partial1 1 b (r, t')) r'‖
          ≤ ∫ _ in Icc (-R2) R2, B2 :=
            setIntegral_mono_on
              ((hcd2.continuous.integrable_of_hasCompactSupport hsupp2).norm.integrableOn)
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
              (fun r' _ => hbound2 (r, r'))
        _ = volume.real (Icc (-R2) R2) * B2 := by rw [setIntegral_const, smul_eq_mul]
        _ = 2 * R2 * B2 := by
            rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    rw [le_div_iff₀ (by positivity)]
    have h0' : ‖oscFourier (fun r' : ℝ => partial1 1 b (r, r')) ξ‖ ≤ 2 * R0 * B0 := by
      simpa using le_trans h0 hI0
    have h2' : ξ ^ 2 * ‖oscFourier (fun r' : ℝ => partial1 1 b (r, r')) ξ‖ ≤ 2 * R2 * B2 := by
      simpa [sq_abs] using le_trans h2 hI2
    dsimp [M]; linarith
  have hdom_int : Integrable (fun ξ : ℝ => M / (1 + ξ ^ 2)) := by
    simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul M
  constructor
  · have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (-τ)))
      (F := fun r ξ => oscFourier (fun r' : ℝ => b (r, r')) ξ)
      (F' := fun r ξ => oscFourier (fun r' : ℝ => partial1 1 b (r, r')) ξ)
      (bound := fun ξ => M / (1 + ξ ^ 2))
      (s := univ) univ_mem
      (Eventually.of_forall fun r =>
        (integrable_oscFourier (slice2_contDiff_and_support hb_diff hb_supp r).1
          (slice2_contDiff_and_support hb_diff hb_supp r).2).aestronglyMeasurable.restrict)
      (integrable_oscFourier (slice2_contDiff_and_support hb_diff hb_supp r₀).1
        (slice2_contDiff_and_support hb_diff hb_supp r₀).2).integrableOn
      (integrable_oscFourier (slice2_contDiff_and_support hp1.1 hp1_supp r₀).1
        (slice2_contDiff_and_support hp1.1 hp1_supp r₀).2).aestronglyMeasurable.restrict
      (Eventually.of_forall fun ξ r _ => hosc_bound r ξ)
      hdom_int.integrableOn
      (Eventually.of_forall fun ξ r _ => hasDerivAt_oscFourier_slice hb_diff hb_supp ξ r)
    exact hres.2.const_mul Complex.I
  · have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi τ))
      (F := fun r ξ => oscFourier (fun r' : ℝ => b (r, r')) (-ξ))
      (F' := fun r ξ => oscFourier (fun r' : ℝ => partial1 1 b (r, r')) (-ξ))
      (bound := fun ξ => M / (1 + ξ ^ 2))
      (s := univ) univ_mem
      (Eventually.of_forall fun r =>
        ((integrable_oscFourier (slice2_contDiff_and_support hb_diff hb_supp r).1
          (slice2_contDiff_and_support hb_diff hb_supp r).2).comp_neg).aestronglyMeasurable.restrict)
      ((integrable_oscFourier (slice2_contDiff_and_support hb_diff hb_supp r₀).1
        (slice2_contDiff_and_support hb_diff hb_supp r₀).2).comp_neg).integrableOn
      ((integrable_oscFourier (slice2_contDiff_and_support hp1.1 hp1_supp r₀).1
        (slice2_contDiff_and_support hp1.1 hp1_supp r₀).2).comp_neg).aestronglyMeasurable.restrict
      (Eventually.of_forall fun ξ r _ => by simpa [neg_sq] using hosc_bound r (-ξ))
      hdom_int.integrableOn
      (Eventually.of_forall fun ξ r _ => hasDerivAt_oscFourier_slice hb_diff hb_supp (-ξ) r)
    exact hres.2.const_mul (-Complex.I)

lemma pole1D_slice_contDiff_iteratedDeriv {b : ℝ × ℝ → ℂ} (hb_diff : ContDiff ℝ ∞ b)
    (hb_supp : HasCompactSupport b) (τ : ℝ) :
    ContDiff ℝ ∞ (fun r : ℝ => poleMinus1D (fun r' : ℝ => b (r, r')) τ) ∧
    HasCompactSupport (fun r : ℝ => poleMinus1D (fun r' : ℝ => b (r, r')) τ) ∧
    (∀ k r, iteratedDeriv k (fun t : ℝ => poleMinus1D (fun r' : ℝ => b (t, r')) τ) r =
      poleMinus1D (fun r' : ℝ => partial1 k b (r, r')) τ) ∧
    ContDiff ℝ ∞ (fun r : ℝ => polePlus1D (fun r' : ℝ => b (r, r')) τ) ∧
    HasCompactSupport (fun r : ℝ => polePlus1D (fun r' : ℝ => b (r, r')) τ) ∧
    (∀ k r, iteratedDeriv k (fun t : ℝ => polePlus1D (fun r' : ℝ => b (t, r')) τ) r =
      polePlus1D (fun r' : ℝ => partial1 k b (r, r')) τ) := by
  have hp_cd_supp : ∀ k : ℕ, ContDiff ℝ ∞ (partial1 k b) ∧ HasCompactSupport (partial1 k b) := fun k =>
    ⟨(partial1_contDiff_and_support hb_diff hb_supp k).1,
     HasCompactSupport.of_support_subset_isCompact hb_supp.isCompact
       (Subset.trans subset_closure (partial1_contDiff_and_support hb_diff hb_supp k).2)⟩
  have hp_succ : ∀ k (r r' : ℝ), partial1 1 (partial1 k b) (r, r') = partial1 (k + 1) b (r, r') := by
    intro k r r'
    unfold partial1
    rw [iteratedDeriv_one, iteratedDeriv_succ]
  have hiter_m : ∀ k r,
      iteratedDeriv k (fun t : ℝ => poleMinus1D (fun r' : ℝ => b (t, r')) τ) r =
        poleMinus1D (fun r' : ℝ => partial1 k b (r, r')) τ := by
    intro k
    induction k with
    | zero => intro r; simp [partial1, iteratedDeriv_zero]
    | succ n ih =>
      intro r
      rw [iteratedDeriv_succ]
      have hf : iteratedDeriv n (fun t : ℝ => poleMinus1D (fun r' : ℝ => b (t, r')) τ) =
          fun t : ℝ => poleMinus1D (fun r' : ℝ => partial1 n b (t, r')) τ := funext ih
      rw [hf]
      have hd := (hasDerivAt_pole1D_slice (hp_cd_supp n).1 (hp_cd_supp n).2 τ r).1
      rw [hd.deriv]
      congr 1; ext r'; exact hp_succ n r r'
  have hiter_p : ∀ k r,
      iteratedDeriv k (fun t : ℝ => polePlus1D (fun r' : ℝ => b (t, r')) τ) r =
        polePlus1D (fun r' : ℝ => partial1 k b (r, r')) τ := by
    intro k
    induction k with
    | zero => intro r; simp [partial1, iteratedDeriv_zero]
    | succ n ih =>
      intro r
      rw [iteratedDeriv_succ]
      have hf : iteratedDeriv n (fun t : ℝ => polePlus1D (fun r' : ℝ => b (t, r')) τ) =
          fun t : ℝ => polePlus1D (fun r' : ℝ => partial1 n b (t, r')) τ := funext ih
      rw [hf]
      have hd := (hasDerivAt_pole1D_slice (hp_cd_supp n).1 (hp_cd_supp n).2 τ r).2
      rw [hd.deriv]
      congr 1; ext r'; exact hp_succ n r r'
  have hcd_m : ContDiff ℝ ∞ (fun r : ℝ => poleMinus1D (fun r' : ℝ => b (r, r')) τ) := by
    have hall : ∀ (n : ℕ) (f : ℝ × ℝ → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ContDiff ℝ (n : WithTop ℕ∞) (fun r : ℝ => poleMinus1D (fun r' : ℝ => f (r, r')) τ) := by
      intro n
      induction n with
      | zero =>
        intro f hf_diff hf_supp
        rw [Nat.cast_zero, contDiff_zero]
        exact Differentiable.continuous (fun r => (hasDerivAt_pole1D_slice hf_diff hf_supp τ r).1.differentiableAt)
      | succ n ih =>
        intro f hf_diff hf_supp
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        refine ⟨fun r => (hasDerivAt_pole1D_slice hf_diff hf_supp τ r).1.differentiableAt, ?_⟩
        have hder : deriv (fun r : ℝ => poleMinus1D (fun r' : ℝ => f (r, r')) τ) =
            fun r : ℝ => poleMinus1D (fun r' : ℝ => partial1 1 f (r, r')) τ :=
          funext fun r => (hasDerivAt_pole1D_slice hf_diff hf_supp τ r).1.deriv
        rw [hder]
        have hf1 := partial1_contDiff_and_support hf_diff hf_supp 1
        refine ⟨fun h => absurd h (by simp), ih (partial1 1 f) hf1.1
          (HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact (Subset.trans subset_closure hf1.2))⟩
    rw [contDiff_infty]
    exact fun n => hall n b hb_diff hb_supp
  obtain ⟨R, _, hR_nn, _, hvan_b, _, _⟩ := slice2_iteratedDeriv_bound hb_diff hb_supp 0
  have hsupp_m : HasCompactSupport (fun r : ℝ => poleMinus1D (fun r' : ℝ => b (r, r')) τ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
    intro r hr
    by_contra hnot
    have hout : R < |r| := by by_contra hle; push Not at hle; exact hnot (abs_le.mp hle)
    apply hr
    unfold poleMinus1D oscFourier
    have h0 : ∀ r' : ℝ, b (r, r') = 0 := fun r' => hvan_b (r, r') (Or.inl hout)
    simp [h0]
  have hsupp_p : HasCompactSupport (fun r : ℝ => polePlus1D (fun r' : ℝ => b (r, r')) τ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
    intro r hr
    by_contra hnot
    have hout : R < |r| := by by_contra hle; push Not at hle; exact hnot (abs_le.mp hle)
    apply hr
    unfold polePlus1D oscFourier
    have h0 : ∀ r' : ℝ, b (r, r') = 0 := fun r' => hvan_b (r, r') (Or.inl hout)
    simp [h0]
  have hcd_p : ContDiff ℝ ∞ (fun r : ℝ => polePlus1D (fun r' : ℝ => b (r, r')) τ) := by
    have hall : ∀ (n : ℕ) (f : ℝ × ℝ → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ContDiff ℝ (n : WithTop ℕ∞) (fun r : ℝ => polePlus1D (fun r' : ℝ => f (r, r')) τ) := by
      intro n
      induction n with
      | zero =>
        intro f hf_diff hf_supp
        rw [Nat.cast_zero, contDiff_zero]
        exact Differentiable.continuous (fun r => (hasDerivAt_pole1D_slice hf_diff hf_supp τ r).2.differentiableAt)
      | succ n ih =>
        intro f hf_diff hf_supp
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        refine ⟨fun r => (hasDerivAt_pole1D_slice hf_diff hf_supp τ r).2.differentiableAt, ?_⟩
        have hder : deriv (fun r : ℝ => polePlus1D (fun r' : ℝ => f (r, r')) τ) =
            fun r : ℝ => polePlus1D (fun r' : ℝ => partial1 1 f (r, r')) τ :=
          funext fun r => (hasDerivAt_pole1D_slice hf_diff hf_supp τ r).2.deriv
        rw [hder]
        have hf1 := partial1_contDiff_and_support hf_diff hf_supp 1
        refine ⟨fun h => absurd h (by simp), ih (partial1 1 f) hf1.1
          (HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact (Subset.trans subset_closure hf1.2))⟩
    rw [contDiff_infty]
    exact fun n => hall n b hb_diff hb_supp
  exact ⟨hcd_m, hsupp_m, hiter_m, hcd_p, hsupp_p, hiter_p⟩

/-- Section 6.3 (2D iterated half-line pole asymptotics on smooth compactly supported joint tests):
Applies `sec6_halfline_pole_asymptotics` successively in `r' = v - E` and `r = u - E`, giving
explicit `O_N(τ^{-(N+1)})` upper-boundary convergence to `(2πi)² b(0, 0)` and `O_N(τ^{-(N+2)})`
lower-boundary cancellation to `0`, together with `Tendsto` limits as `τ → +∞`. -/
theorem sec6_iterated_pole_asymptotics
    (b : ℝ × ℝ → ℂ) (hb_diff : ContDiff ℝ ∞ b) (hb_supp : HasCompactSupport b) :
    (∀ (N : ℕ) (τ : ℝ), 0 < τ →
      ‖poleMinus2D b τ - (2 * Real.pi * Complex.I) ^ 2 * b (0, 0)‖ ≤
        (2 * Real.pi * (∫ r' : ℝ, ‖iteratedDeriv (N + 2) (fun t' => b (0, t')) r'‖) +
         2 * Real.pi * (∫ r : ℝ, ‖iteratedDeriv (N + 2) (fun t => b (t, 0)) r‖) +
         (∫ r : ℝ, ∫ r' : ℝ,
           ‖iteratedDeriv 2 (fun t' => iteratedDeriv (N + 2) (fun t => b (t, t')) r) r'‖) / τ) /
        ((N + 1 : ℝ) * τ ^ (N + 1)) ∧
      ‖polePlus2D b τ‖ ≤
        (∫ r : ℝ, ∫ r' : ℝ,
          ‖iteratedDeriv 2 (fun t' => iteratedDeriv (N + 2) (fun t => b (t, t')) r) r'‖) /
        ((N + 1 : ℝ) * τ ^ (N + 2))) ∧
    Tendsto (fun τ : ℝ => poleMinus2D b τ) atTop (nhds ((2 * Real.pi * Complex.I) ^ 2 * b (0, 0))) ∧
    Tendsto (fun τ : ℝ => polePlus2D b τ) atTop (nhds 0) := by
  have hquant : ∀ (N : ℕ) (τ : ℝ), 0 < τ →
      ‖poleMinus2D b τ - (2 * Real.pi * Complex.I) ^ 2 * b (0, 0)‖ ≤
        (2 * Real.pi * (∫ r' : ℝ, ‖iteratedDeriv (N + 2) (fun t' => b (0, t')) r'‖) +
         2 * Real.pi * (∫ r : ℝ, ‖iteratedDeriv (N + 2) (fun t => b (t, 0)) r‖) +
         (∫ r : ℝ, ∫ r' : ℝ,
           ‖iteratedDeriv 2 (fun t' => iteratedDeriv (N + 2) (fun t => b (t, t')) r) r'‖) / τ) /
        ((N + 1 : ℝ) * τ ^ (N + 1)) ∧
      ‖polePlus2D b τ‖ ≤
        (∫ r : ℝ, ∫ r' : ℝ,
          ‖iteratedDeriv 2 (fun t' => iteratedDeriv (N + 2) (fun t => b (t, t')) r) r'‖) /
        ((N + 1 : ℝ) * τ ^ (N + 2)) := by
    intro N τ hτ
    obtain ⟨hcd_m, hsupp_m, hiter_m, hcd_p, hsupp_p, hiter_p⟩ :=
      pole1D_slice_contDiff_iteratedDeriv hb_diff hb_supp τ
    have houter_m := (sec6_halfline_pole_asymptotics _ hcd_m hsupp_m).2.2 N τ hτ |>.1
    have houter_p := (sec6_halfline_pole_asymptotics _ hcd_p hsupp_p).2.2 N τ hτ |>.2
    have h0_sl := slice2_contDiff_and_support hb_diff hb_supp 0
    have hinner0 := (sec6_halfline_pole_asymptotics _ h0_sl.1 h0_sl.2).2.2 N τ hτ |>.1
    have hpN := partial1_contDiff_and_support hb_diff hb_supp (N + 2)
    have hpN_supp : HasCompactSupport (partial1 (N + 2) b) :=
      HasCompactSupport.of_support_subset_isCompact hb_supp.isCompact
        (Subset.trans subset_closure hpN.2)
    -- Integrability of the `r`-integrands
    have hgm_int : Integrable (fun r : ℝ =>
        ‖iteratedDeriv (N + 2) (fun t : ℝ => poleMinus1D (fun r' : ℝ => b (t, r')) τ) r‖) := by
      have hcdN : ContDiff ℝ ∞ (iteratedDeriv (N + 2) (fun t : ℝ => poleMinus1D (fun r' : ℝ => b (t, r')) τ)) := by
        have h : ∀ k, ContDiff ℝ ∞ (iteratedDeriv k (fun t : ℝ => poleMinus1D (fun r' : ℝ => b (t, r')) τ)) := by
          intro k; induction k with
          | zero => simpa [iteratedDeriv_zero] using hcd_m
          | succ k ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
        exact h (N + 2)
      have hsuppN : HasCompactSupport (iteratedDeriv (N + 2) (fun t : ℝ => poleMinus1D (fun r' : ℝ => b (t, r')) τ)) := by
        have h : ∀ k, HasCompactSupport (iteratedDeriv k (fun t : ℝ => poleMinus1D (fun r' : ℝ => b (t, r')) τ)) := by
          intro k; induction k with
          | zero => simpa [iteratedDeriv_zero] using hsupp_m
          | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
        exact h (N + 2)
      exact (hcdN.continuous.integrable_of_hasCompactSupport hsuppN).norm
    have hgp_int : Integrable (fun r : ℝ =>
        ‖iteratedDeriv (N + 2) (fun t : ℝ => polePlus1D (fun r' : ℝ => b (t, r')) τ) r‖) := by
      have hcdN : ContDiff ℝ ∞ (iteratedDeriv (N + 2) (fun t : ℝ => polePlus1D (fun r' : ℝ => b (t, r')) τ)) := by
        have h : ∀ k, ContDiff ℝ ∞ (iteratedDeriv k (fun t : ℝ => polePlus1D (fun r' : ℝ => b (t, r')) τ)) := by
          intro k; induction k with
          | zero => simpa [iteratedDeriv_zero] using hcd_p
          | succ k ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
        exact h (N + 2)
      have hsuppN : HasCompactSupport (iteratedDeriv (N + 2) (fun t : ℝ => polePlus1D (fun r' : ℝ => b (t, r')) τ)) := by
        have h : ∀ k, HasCompactSupport (iteratedDeriv k (fun t : ℝ => polePlus1D (fun r' : ℝ => b (t, r')) τ)) := by
          intro k; induction k with
          | zero => simpa [iteratedDeriv_zero] using hsupp_p
          | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
        exact h (N + 2)
      exact (hcdN.continuous.integrable_of_hasCompactSupport hsuppN).norm
    have hslice0_int : Integrable (fun r : ℝ => ‖iteratedDeriv (N + 2) (fun t : ℝ => b (t, 0)) r‖) := by
      have hcont : Continuous (fun r : ℝ => partial1 (N + 2) b (r, 0)) :=
        hpN.1.continuous.comp (continuous_id.prodMk continuous_const)
      obtain ⟨R, _, _, _, hvan, _, _⟩ := slice2_iteratedDeriv_bound hpN.1 hpN_supp 0
      have hsupp : HasCompactSupport (fun r : ℝ => partial1 (N + 2) b (r, 0)) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
        intro r hr; by_contra hnot
        have hout : R < |r| := by by_contra hle; push Not at hle; exact hnot (abs_le.mp hle)
        exact hr (hvan (r, 0) (Or.inl hout))
      exact (hcont.integrable_of_hasCompactSupport hsupp).norm
    have hmixed_int : Integrable (fun r : ℝ => ∫ r' : ℝ,
        ‖iteratedDeriv 2 (fun t' : ℝ => iteratedDeriv (N + 2) (fun t : ℝ => b (t, t')) r) r'‖) := by
      obtain ⟨R, B, hR_nn, hB_nn, _, hvan2, hbound2⟩ := slice2_iteratedDeriv_bound hpN.1 hpN_supp 2
      have hprod_int : Integrable (fun p : ℝ × ℝ =>
          ‖iteratedDeriv 2 (fun t' : ℝ => partial1 (N + 2) b (p.1, t')) p.2‖) := by
        have hvol : volume (Icc (-R) R ×ˢ Icc (-R) R) < ⊤ := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
        have hdom : Integrable ((Icc (-R) R ×ˢ Icc (-R) R).indicator (fun _ : ℝ × ℝ => B)) :=
          (integrableOn_const (C := B) (hs := hvol.ne)).integrable_indicator
            (measurableSet_Icc.prod measurableSet_Icc)
        have hcont2 : Continuous (fun p : ℝ × ℝ =>
            iteratedDeriv 2 (fun t' : ℝ => partial1 (N + 2) b (p.1, t')) p.2) := by
          have heq2 : ∀ p : ℝ × ℝ,
              iteratedDeriv 2 (fun t' : ℝ => partial1 (N + 2) b (p.1, t')) p.2 =
                iteratedFDeriv ℝ 2 (partial1 (N + 2) b) p (fun _ => ((0 : ℝ), (1 : ℝ))) := by
            intro p
            rw [iteratedDeriv_succ, iteratedDeriv_one]
            let e2 : ℝ × ℝ := (0, 1)
            have hd1 : ∀ s' : ℝ, deriv (fun t' : ℝ => partial1 (N + 2) b (p.1, t')) s' =
                fderiv ℝ (partial1 (N + 2) b) (p.1, s') e2 := by
              intro s'
              have hpair : HasDerivAt (fun t' : ℝ => (p.1, t')) e2 s' :=
                (hasDerivAt_const s' p.1).prodMk (hasDerivAt_id s')
              have hd := ((hpN.1.differentiable (by simp) (p.1, s')).hasFDerivAt).comp_hasDerivAt s' hpair
              exact hd.deriv
            have hf1 : deriv (fun t' : ℝ => partial1 (N + 2) b (p.1, t')) =
                fun s' => fderiv ℝ (partial1 (N + 2) b) (p.1, s') e2 := funext hd1
            rw [hf1]
            let eval1 : ((ℝ × ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ e2
            have hcd1 : ContDiff ℝ 1 (fderiv ℝ (partial1 (N + 2) b)) := by
              have h := (contDiff_infty_iff_fderiv.mp hpN.1).2
              exact h.of_le (by simp)
            have hpair : HasDerivAt (fun t' : ℝ => (p.1, t')) e2 p.2 :=
              (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
            have hd2 : HasDerivAt (fun s' : ℝ => (fderiv ℝ (partial1 (N + 2) b) (p.1, s')) e2)
                ((eval1.comp (fderiv ℝ (fderiv ℝ (partial1 (N + 2) b)) p)) e2) p.2 := by
              have h1 := (eval1.hasFDerivAt.comp p (hcd1.differentiable one_ne_zero p).hasFDerivAt).comp_hasDerivAt p.2 hpair
              simpa [Function.comp_def, eval1] using h1
            rw [hd2.deriv]
            simp only [eval1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
            rw [iteratedFDeriv_two_apply]
          have hfun : (fun p : ℝ × ℝ => iteratedDeriv 2 (fun t' : ℝ => partial1 (N + 2) b (p.1, t')) p.2) =
              fun p : ℝ × ℝ => iteratedFDeriv ℝ 2 (partial1 (N + 2) b) p (fun _ => ((0 : ℝ), (1 : ℝ))) :=
            funext heq2
          rw [hfun]
          let eval2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) ℂ →L[ℝ] ℂ :=
            ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ) ℂ (fun _ => ((0 : ℝ), (1 : ℝ)))
          have hcd2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => eval2 (iteratedFDeriv ℝ 2 (partial1 (N + 2) b) p)) :=
            eval2.contDiff.comp (hpN.1.iteratedFDeriv_right (n := ∞) (by simp))
          exact hcd2.continuous
        refine hdom.mono' hcont2.norm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        by_cases hmem : p ∈ Icc (-R) R ×ˢ Icc (-R) R
        · rw [indicator_of_mem hmem]; exact hbound2 p
        · rw [indicator_of_notMem hmem]
          have hout : R < |p.1| ∨ R < |p.2| := by
            by_contra hnot; push Not at hnot
            exact hmem ⟨abs_le.mp hnot.1, abs_le.mp hnot.2⟩
          rw [hvan2 p hout, norm_zero]
      exact hprod_int.integral_prod_left
    constructor
    · -- Upper boundary `(r - i0, r' - i0)`
      have hpt_m : ∀ r : ℝ,
          ‖iteratedDeriv (N + 2) (fun t : ℝ => poleMinus1D (fun r' : ℝ => b (t, r')) τ) r‖ ≤
            2 * Real.pi * ‖iteratedDeriv (N + 2) (fun t : ℝ => b (t, 0)) r‖ +
            (∫ r' : ℝ, ‖iteratedDeriv 2 (fun t' : ℝ => iteratedDeriv (N + 2) (fun t : ℝ => b (t, t')) r) r'‖) / τ := by
        intro r
        rw [hiter_m (N + 2) r]
        have hsl := slice2_contDiff_and_support hpN.1 hpN_supp r
        have h1d := (sec6_halfline_pole_asymptotics _ hsl.1 hsl.2).2.2 0 τ hτ |>.1
        simp only [Nat.cast_zero, zero_add, one_mul, pow_one] at h1d
        change ‖poleMinus1D (fun r' : ℝ => partial1 (N + 2) b (r, r')) τ -
            2 * ↑Real.pi * Complex.I * partial1 (N + 2) b (r, 0)‖ ≤
          (∫ r' : ℝ, ‖iteratedDeriv 2 (fun t' : ℝ => iteratedDeriv (N + 2) (fun t : ℝ => b (t, t')) r) r'‖) / τ at h1d
        have htri := norm_le_norm_sub_add (poleMinus1D (fun r' : ℝ => partial1 (N + 2) b (r, r')) τ)
          ((2 * Real.pi * Complex.I) * partial1 (N + 2) b (r, 0))
        have hnorm2pi : ‖(2 * Real.pi * Complex.I) * partial1 (N + 2) b (r, 0)‖ =
            2 * Real.pi * ‖iteratedDeriv (N + 2) (fun t : ℝ => b (t, 0)) r‖ := by
          rw [norm_mul, norm_mul, Complex.norm_I, mul_one,
            show ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi by
              rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos Real.pi_pos]]
          rfl
        linarith [htri, h1d, hnorm2pi]
      have hint_m : ∫ r : ℝ, ‖iteratedDeriv (N + 2) (fun t : ℝ => poleMinus1D (fun r' : ℝ => b (t, r')) τ) r‖ ≤
          2 * Real.pi * (∫ r : ℝ, ‖iteratedDeriv (N + 2) (fun t : ℝ => b (t, 0)) r‖) +
          (∫ r : ℝ, ∫ r' : ℝ,
            ‖iteratedDeriv 2 (fun t' : ℝ => iteratedDeriv (N + 2) (fun t : ℝ => b (t, t')) r) r'‖) / τ := by
        calc _ ≤ ∫ r : ℝ, (2 * Real.pi * ‖iteratedDeriv (N + 2) (fun t : ℝ => b (t, 0)) r‖ +
              (∫ r' : ℝ, ‖iteratedDeriv 2 (fun t' : ℝ => iteratedDeriv (N + 2) (fun t : ℝ => b (t, t')) r) r'‖) / τ) :=
              integral_mono hgm_int ((hslice0_int.const_mul (2 * Real.pi)).add (hmixed_int.div_const τ)) hpt_m
          _ = (∫ r : ℝ, 2 * Real.pi * ‖iteratedDeriv (N + 2) (fun t : ℝ => b (t, 0)) r‖) +
              (∫ r : ℝ, (∫ r' : ℝ, ‖iteratedDeriv 2 (fun t' : ℝ => iteratedDeriv (N + 2) (fun t : ℝ => b (t, t')) r) r'‖) / τ) :=
              integral_add (hslice0_int.const_mul _) (hmixed_int.div_const _)
          _ = 2 * Real.pi * (∫ r : ℝ, ‖iteratedDeriv (N + 2) (fun t : ℝ => b (t, 0)) r‖) +
              (∫ r : ℝ, ∫ r' : ℝ,
                ‖iteratedDeriv 2 (fun t' : ℝ => iteratedDeriv (N + 2) (fun t : ℝ => b (t, t')) r) r'‖) / τ := by
              rw [integral_const_mul, integral_div]
      have hden_pos : 0 < (N + 1 : ℝ) * τ ^ (N + 1) := by positivity
      have hsplit : poleMinus2D b τ - (2 * Real.pi * Complex.I) ^ 2 * b (0, 0) =
          (poleMinus2D b τ - (2 * Real.pi * Complex.I) * poleMinus1D (fun r' : ℝ => b (0, r')) τ) +
          (2 * Real.pi * Complex.I) * (poleMinus1D (fun r' : ℝ => b (0, r')) τ - (2 * Real.pi * Complex.I) * b (0, 0)) := by
        ring
      have hnorm2pi_c : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
        rw [norm_mul, Complex.norm_I, mul_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      calc ‖poleMinus2D b τ - (2 * Real.pi * Complex.I) ^ 2 * b (0, 0)‖
          ≤ ‖poleMinus2D b τ - (2 * Real.pi * Complex.I) * poleMinus1D (fun r' : ℝ => b (0, r')) τ‖ +
            ‖(2 * Real.pi * Complex.I) * (poleMinus1D (fun r' : ℝ => b (0, r')) τ - (2 * Real.pi * Complex.I) * b (0, 0))‖ := by
              rw [hsplit]; exact norm_add_le _ _
        _ ≤ (∫ r : ℝ, ‖iteratedDeriv (N + 2) (fun t : ℝ => poleMinus1D (fun r' : ℝ => b (t, r')) τ) r‖) /
              ((N + 1 : ℝ) * τ ^ (N + 1)) +
            2 * Real.pi * ((∫ r' : ℝ, ‖iteratedDeriv (N + 2) (fun t' : ℝ => b (0, t')) r'‖) /
              ((N + 1 : ℝ) * τ ^ (N + 1))) := by
              rw [norm_mul, hnorm2pi_c]
              exact add_le_add houter_m (mul_le_mul_of_nonneg_left hinner0 (by positivity))
        _ ≤ (2 * Real.pi * (∫ r : ℝ, ‖iteratedDeriv (N + 2) (fun t : ℝ => b (t, 0)) r‖) +
              (∫ r : ℝ, ∫ r' : ℝ,
                ‖iteratedDeriv 2 (fun t' : ℝ => iteratedDeriv (N + 2) (fun t : ℝ => b (t, t')) r) r'‖) / τ) /
              ((N + 1 : ℝ) * τ ^ (N + 1)) +
            (2 * Real.pi * (∫ r' : ℝ, ‖iteratedDeriv (N + 2) (fun t' : ℝ => b (0, t')) r'‖)) /
              ((N + 1 : ℝ) * τ ^ (N + 1)) := by
              rw [mul_div_assoc]
              exact add_le_add (div_le_div_of_nonneg_right hint_m hden_pos.le) le_rfl
        _ = _ := by rw [← add_div]; congr 1; ring
    · -- Lower boundary `(r + i0, r' + i0)`
      have hpt_p : ∀ r : ℝ,
          ‖iteratedDeriv (N + 2) (fun t : ℝ => polePlus1D (fun r' : ℝ => b (t, r')) τ) r‖ ≤
            (∫ r' : ℝ, ‖iteratedDeriv 2 (fun t' : ℝ => iteratedDeriv (N + 2) (fun t : ℝ => b (t, t')) r) r'‖) / τ := by
        intro r
        rw [hiter_p (N + 2) r]
        have hsl := slice2_contDiff_and_support hpN.1 hpN_supp r
        have h1d := (sec6_halfline_pole_asymptotics _ hsl.1 hsl.2).2.2 0 τ hτ |>.2
        simp only [Nat.cast_zero, zero_add, one_mul, pow_one] at h1d
        exact h1d
      have hint_p : ∫ r : ℝ, ‖iteratedDeriv (N + 2) (fun t : ℝ => polePlus1D (fun r' : ℝ => b (t, r')) τ) r‖ ≤
          (∫ r : ℝ, ∫ r' : ℝ,
            ‖iteratedDeriv 2 (fun t' : ℝ => iteratedDeriv (N + 2) (fun t : ℝ => b (t, t')) r) r'‖) / τ := by
        calc _ ≤ ∫ r : ℝ, (∫ r' : ℝ,
              ‖iteratedDeriv 2 (fun t' : ℝ => iteratedDeriv (N + 2) (fun t : ℝ => b (t, t')) r) r'‖) / τ :=
              integral_mono hgp_int (hmixed_int.div_const τ) hpt_p
          _ = (∫ r : ℝ, ∫ r' : ℝ,
              ‖iteratedDeriv 2 (fun t' : ℝ => iteratedDeriv (N + 2) (fun t : ℝ => b (t, t')) r) r'‖) / τ :=
              integral_div τ _
      have hden_pos : 0 < (N + 1 : ℝ) * τ ^ (N + 1) := by positivity
      calc ‖polePlus2D b τ‖
          ≤ (∫ r : ℝ, ‖iteratedDeriv (N + 2) (fun t : ℝ => polePlus1D (fun r' : ℝ => b (t, r')) τ) r‖) /
              ((N + 1 : ℝ) * τ ^ (N + 1)) := houter_p
        _ ≤ ((∫ r : ℝ, ∫ r' : ℝ,
              ‖iteratedDeriv 2 (fun t' : ℝ => iteratedDeriv (N + 2) (fun t : ℝ => b (t, t')) r) r'‖) / τ) /
              ((N + 1 : ℝ) * τ ^ (N + 1)) := div_le_div_of_nonneg_right hint_p hden_pos.le
        _ = (∫ r : ℝ, ∫ r' : ℝ,
              ‖iteratedDeriv 2 (fun t' : ℝ => iteratedDeriv (N + 2) (fun t : ℝ => b (t, t')) r) r'‖) /
              ((N + 1 : ℝ) * τ ^ (N + 2)) := by
              rw [div_div]
              congr 1; rw [pow_succ]; ring
  refine ⟨hquant, ?_, ?_⟩
  · -- `Tendsto poleMinus2D b τ → (2πi)² b(0, 0)` using `N = 0`
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let C0 : ℝ := 2 * Real.pi * (∫ r' : ℝ, ‖iteratedDeriv 2 (fun t' => b (0, t')) r'‖) +
      2 * Real.pi * (∫ r : ℝ, ‖iteratedDeriv 2 (fun t => b (t, 0)) r‖) +
      (∫ r : ℝ, ∫ r' : ℝ, ‖iteratedDeriv 2 (fun t' => iteratedDeriv 2 (fun t => b (t, t')) r) r'‖)
    have htend : Tendsto (fun τ : ℝ => C0 / τ) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htend
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ1
    have hτ : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
    have hq := (hquant 0 τ hτ).1
    simp only [Nat.cast_zero, zero_add, one_mul, pow_one] at hq
    have hmix_nn : 0 ≤ ∫ r : ℝ, ∫ r' : ℝ,
        ‖iteratedDeriv 2 (fun t' => iteratedDeriv 2 (fun t => b (t, t')) r) r'‖ :=
      integral_nonneg fun _ => integral_nonneg fun _ => norm_nonneg _
    have hdiv_le : (∫ r : ℝ, ∫ r' : ℝ,
        ‖iteratedDeriv 2 (fun t' => iteratedDeriv 2 (fun t => b (t, t')) r) r'‖) / τ ≤
        (∫ r : ℝ, ∫ r' : ℝ,
          ‖iteratedDeriv 2 (fun t' => iteratedDeriv 2 (fun t => b (t, t')) r) r'‖) :=
      div_le_self hmix_nn hτ1
    refine le_trans hq (div_le_div_of_nonneg_right ?_ hτ.le)
    dsimp [C0]; linarith
  · -- `Tendsto polePlus2D b τ → 0` using `N = 0`
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C1 : ℝ := ∫ r : ℝ, ∫ r' : ℝ,
      ‖iteratedDeriv 2 (fun t' => iteratedDeriv 2 (fun t => b (t, t')) r) r'‖
    have htend : Tendsto (fun τ : ℝ => C1 / τ ^ 2) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htend
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hq := (hquant 0 τ hτ).2
    simpa [C1] using hq

end IsingNontrivialScattering.Proofs
