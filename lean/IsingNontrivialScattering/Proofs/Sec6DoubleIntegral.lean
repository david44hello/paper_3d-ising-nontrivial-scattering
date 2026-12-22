-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Proofs.Sec6KernelIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open MeasureTheory Filter Topology Metric Set

/-! ### Section 6.1: Concrete Double-Kernel Integral, TV-Dominated Cauchy Splitting, and Forward `P = 0` Evaluation

Proves three Lemma 6.1 analytic cores:
1. Concrete principal-branch complex dispersion `comegaPlus`, `comegaMinus` near rest `(P, k) = (0, 0)`;
2. Exact on-shell factor extraction (`sec6_lsz_double_onshell`) and forward subthreshold `P = 0`
   evaluation (`sec6_lsz_subthreshold_p0`, proving `ω₁ = ω₂ = z/2`, `δ = 0`, and `1 / (16 (z/2)⁴)`);
3. Unified `(k, k')`-family concrete double-kernel Cauchy splitting (`sec6_lsz_double_integral_cauchy`)
   under **integrated-norm / total-variation exponential decay** in `(u, v)` with ONE common radius
   and ONE shortened spectral interval `[2m, B₁]`. -/

private lemma measurable_cpow_const_aux (c : ℂ) : Measurable (fun w : ℂ => w ^ c) := by
  have heq : (fun w : ℂ => w ^ c) = fun w : ℂ => if w = 0 then (if c = 0 then 1 else 0) else Complex.exp (Complex.log w * c) := by
    ext w; exact Complex.cpow_def w c
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (Complex.continuous_exp.measurable.comp (Complex.measurable_log.mul measurable_const))

/-- Continuity of `comegaPlus` and `comegaMinus` at `(0, 0)` with value `m`. -/
theorem sec6_comega_near_rest {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ r_ω : ℝ, 0 < r_ω ∧
      ∀ (P : Vec2) (k : CVec2), norm2 P < r_ω → cnorm2 k < r_ω →
        ‖comegaPlus m P k - (m : ℂ)‖ < δ ∧ ‖comegaMinus m P k - (m : ℂ)‖ < δ ∧
        comegaPlus m P k ≠ 0 ∧ comegaMinus m P k ≠ 0 := by
  have hm2_slit : ((m ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Or.inl (by rw [Complex.ofReal_re]; exact sq_pos_of_pos hm)
  have hcpow_cont : ContinuousAt (fun w : ℂ => w ^ ((1 / 2 : ℝ) : ℂ)) ((m ^ 2 : ℝ) : ℂ) := by
    have hne : ((m ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos hm))
    have hev : (fun w : ℂ => w ^ ((1 / 2 : ℝ) : ℂ)) =ᶠ[𝓝 ((m ^ 2 : ℝ) : ℂ)]
        fun w : ℂ => Complex.exp (Complex.log w * ((1 / 2 : ℝ) : ℂ)) := by
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      rw [Complex.cpow_def_of_ne_zero hw]
    exact ((Complex.continuous_exp.continuousAt.comp
      ((Complex.hasDerivAt_log hm2_slit).continuousAt.mul continuousAt_const))).congr hev.symm
  have hval0 : ((m ^ 2 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (m : ℂ) := by
    rw [← Complex.ofReal_cpow (sq_nonneg m), ← Real.sqrt_eq_rpow, Real.sqrt_sq hm.le]
  let fp : Vec2 × CVec2 → ℂ := fun q =>
    let p : CVec2 := (((q.1.1 / 2 : ℝ) : ℂ) + q.2.1, ((q.1.2 / 2 : ℝ) : ℂ) + q.2.2)
    ((m ^ 2 : ℝ) : ℂ) + cdot2 p p
  let fm : Vec2 × CVec2 → ℂ := fun q =>
    let p : CVec2 := (((q.1.1 / 2 : ℝ) : ℂ) - q.2.1, ((q.1.2 / 2 : ℝ) : ℂ) - q.2.2)
    ((m ^ 2 : ℝ) : ℂ) + cdot2 p p
  have hfp_cont : Continuous fp := by unfold fp cdot2; fun_prop
  have hfm_cont : Continuous fm := by unfold fm cdot2; fun_prop
  have hfp0 : fp ((0, 0), (0, 0)) = ((m ^ 2 : ℝ) : ℂ) := by unfold fp cdot2; simp
  have hfm0 : fm ((0, 0), (0, 0)) = ((m ^ 2 : ℝ) : ℂ) := by unfold fm cdot2; simp
  have hp_at : ContinuousAt (fun q : Vec2 × CVec2 => comegaPlus m q.1 q.2) ((0, 0), (0, 0)) := by
    change ContinuousAt ((fun w : ℂ => w ^ ((1 / 2 : ℝ) : ℂ)) ∘ fp) ((0, 0), (0, 0))
    exact ContinuousAt.comp (by rw [hfp0]; exact hcpow_cont) hfp_cont.continuousAt
  have hm_at : ContinuousAt (fun q : Vec2 × CVec2 => comegaMinus m q.1 q.2) ((0, 0), (0, 0)) := by
    change ContinuousAt ((fun w : ℂ => w ^ ((1 / 2 : ℝ) : ℂ)) ∘ fm) ((0, 0), (0, 0))
    exact ContinuousAt.comp (by rw [hfm0]; exact hcpow_cont) hfm_cont.continuousAt
  let δ' : ℝ := min δ (m / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by positivity)
  have hp_ball : ∀ᶠ q in 𝓝 (((0 : ℝ), (0 : ℝ)), ((0 : ℂ), (0 : ℂ))),
      ‖comegaPlus m q.1 q.2 - (m : ℂ)‖ < δ' := by
    have h1 := (Metric.tendsto_nhds.mp hp_at.tendsto) δ' hδ'_pos
    refine h1.mono fun q hq => ?_
    have hv : comegaPlus m (0, 0) (0, 0) = (m : ℂ) := by
      change (fp ((0, 0), (0, 0))) ^ ((1 / 2 : ℝ) : ℂ) = (m : ℂ)
      rw [hfp0, hval0]
    rwa [hv, Complex.dist_eq] at hq
  have hm_ball : ∀ᶠ q in 𝓝 (((0 : ℝ), (0 : ℝ)), ((0 : ℂ), (0 : ℂ))),
      ‖comegaMinus m q.1 q.2 - (m : ℂ)‖ < δ' := by
    have h1 := (Metric.tendsto_nhds.mp hm_at.tendsto) δ' hδ'_pos
    refine h1.mono fun q hq => ?_
    have hv : comegaMinus m (0, 0) (0, 0) = (m : ℂ) := by
      change (fm ((0, 0), (0, 0))) ^ ((1 / 2 : ℝ) : ℂ) = (m : ℂ)
      rw [hfm0, hval0]
    rwa [hv, Complex.dist_eq] at hq
  obtain ⟨r_ω, hr_ω_pos, hball⟩ := Metric.eventually_nhds_iff.mp (hp_ball.and hm_ball)
  refine ⟨r_ω, hr_ω_pos, fun P k hP hk => ?_⟩
  have hdist : dist (P, k) (((0 : ℝ), (0 : ℝ)), ((0 : ℂ), (0 : ℂ))) < r_ω := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Prod.dist_eq, max_lt_iff]
      have h1 : |P.1| ≤ norm2 P := by
        unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg P.2])
      have h2 : |P.2| ≤ norm2 P := by
        unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg P.1])
      exact ⟨by simpa [Real.dist_eq] using lt_of_le_of_lt h1 hP,
             by simpa [Real.dist_eq] using lt_of_le_of_lt h2 hP⟩
    · rw [Prod.dist_eq, max_lt_iff]
      have h1 : ‖k.1‖ ≤ cnorm2 k := by
        unfold cnorm2; rw [← Real.sqrt_sq (norm_nonneg k.1), Complex.sq_norm]
        exact Real.sqrt_le_sqrt (by linarith [Complex.normSq_nonneg k.2])
      have h2 : ‖k.2‖ ≤ cnorm2 k := by
        unfold cnorm2; rw [← Real.sqrt_sq (norm_nonneg k.2), Complex.sq_norm]
        exact Real.sqrt_le_sqrt (by linarith [Complex.normSq_nonneg k.1])
      exact ⟨by simpa [Complex.dist_eq] using lt_of_le_of_lt h1 hk,
             by simpa [Complex.dist_eq] using lt_of_le_of_lt h2 hk⟩
  obtain ⟨h1, h2⟩ := hball hdist
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_m : δ' ≤ m / 2 := min_le_right _ _
  refine ⟨lt_of_lt_of_le h1 hδ'_le, lt_of_lt_of_le h2 hδ'_le, ?_, ?_⟩
  · intro h0; rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm] at h1; linarith
  · intro h0; rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm] at h2; linarith

/-- Exact on-shell evaluation of the concrete double-kernel integral (Eq. (6.3)). -/
theorem sec6_lsz_double_onshell (z ω₁ ω₂ ω₁' ω₂' : ℂ) (s s' : ℝ) (JDens : ℝ → ℝ → ℂ)
    (hz1 : z = ω₁ + ω₂) (hz2 : z = ω₁' + ω₂') :
    let δ := (ω₁ - ω₂) / 2
    let δ' := (ω₁' - ω₂') / 2
    (∫ uv : ℝ × ℝ, lszKernelL z ω₁ ω₂ (s - uv.1) * lszKernelL z ω₁' ω₂' (s' - uv.2) * JDens uv.1 uv.2) =
      (Complex.exp (-δ * (s : ℂ) - δ' * (s' : ℂ)) / (16 * ω₁ * ω₂ * ω₁' * ω₂')) *
        ∫ uv : ℝ × ℝ, Complex.exp (δ * (uv.1 : ℂ) + δ' * (uv.2 : ℂ)) * JDens uv.1 uv.2 := by
  intro δ δ'
  have honshell : ∀ (a b : ℂ) (r : ℝ),
      lszKernelL (a + b) a b r = Complex.exp (-((a - b) / 2) * (r : ℂ)) / (4 * a * b) := by
    intro a b r
    unfold lszKernelL; dsimp only
    rw [sub_self, zero_mul, add_zero, zero_mul, add_zero, zero_div, zero_mul, add_zero]
    have hexp : ((a + b) / 2 - a) * (r : ℂ) = -((a - b) / 2) * (r : ℂ) := by ring
    rw [hexp, one_div, inv_mul_eq_div]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun uv => ?_)
  dsimp only
  have hL1 : lszKernelL z ω₁ ω₂ (s - uv.1) = Complex.exp (-δ * ((s - uv.1 : ℝ) : ℂ)) / (4 * ω₁ * ω₂) := by
    rw [hz1]; exact honshell ω₁ ω₂ (s - uv.1)
  have hL2 : lszKernelL z ω₁' ω₂' (s' - uv.2) = Complex.exp (-δ' * ((s' - uv.2 : ℝ) : ℂ)) / (4 * ω₁' * ω₂') := by
    rw [hz2]; exact honshell ω₁' ω₂' (s' - uv.2)
  rw [hL1, hL2]
  have hexp :
      Complex.exp (-δ * ((s - uv.1 : ℝ) : ℂ)) * Complex.exp (-δ' * ((s' - uv.2 : ℝ) : ℂ)) =
      Complex.exp (-δ * (s : ℂ) - δ' * (s' : ℂ)) * Complex.exp (δ * (uv.1 : ℂ) + δ' * (uv.2 : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have h16 : (4 * ω₁ * ω₂) * (4 * ω₁' * ω₂') = 16 * ω₁ * ω₂ * ω₁' * ω₂' := by ring
  calc Complex.exp (-δ * ((s - uv.1 : ℝ) : ℂ)) / (4 * ω₁ * ω₂) *
        (Complex.exp (-δ' * ((s' - uv.2 : ℝ) : ℂ)) / (4 * ω₁' * ω₂')) * JDens uv.1 uv.2
      = (Complex.exp (-δ * ((s - uv.1 : ℝ) : ℂ)) * Complex.exp (-δ' * ((s' - uv.2 : ℝ) : ℂ))) /
          ((4 * ω₁ * ω₂) * (4 * ω₁' * ω₂')) * JDens uv.1 uv.2 := by rw [div_mul_div_comm]
    _ = (Complex.exp (-δ * (s : ℂ) - δ' * (s' : ℂ)) * Complex.exp (δ * (uv.1 : ℂ) + δ' * (uv.2 : ℂ))) /
          (16 * ω₁ * ω₂ * ω₁' * ω₂') * JDens uv.1 uv.2 := by rw [hexp, h16]
    _ = _ := by ring

/-- Exact subthreshold forward evaluation at `P = 0`, `k = k' = boostKSubthreshold m z e`. -/
theorem sec6_lsz_subthreshold_p0 (m z : ℝ) (e : Vec2) (s s' : ℝ) (JDens : ℝ → ℝ → ℂ)
    (hm : 0 < m) (hz0 : 0 < z) (hz2m : z < 2 * m) (he : onUnitCircle e) :
    let k := boostKSubthreshold m z e
    comegaPlus m (0, 0) k = ((z / 2 : ℝ) : ℂ) ∧
    comegaMinus m (0, 0) k = ((z / 2 : ℝ) : ℂ) ∧
    cnorm2 k = Real.sqrt (m ^ 2 - z ^ 2 / 4) ∧
    (∫ uv : ℝ × ℝ,
        lszKernelL (z : ℂ) (comegaPlus m (0, 0) k) (comegaMinus m (0, 0) k) (s - uv.1) *
        lszKernelL (z : ℂ) (comegaPlus m (0, 0) k) (comegaMinus m (0, 0) k) (s' - uv.2) *
        JDens uv.1 uv.2) =
      (1 / (16 * ((z / 2 : ℝ) : ℂ) ^ 4)) * ∫ uv : ℝ × ℝ, JDens uv.1 uv.2 := by
  intro k
  have hnonneg : 0 ≤ m ^ 2 - z ^ 2 / 4 := by nlinarith
  have hk_dot : cdot2 k k = -((m ^ 2 - z ^ 2 / 4 : ℝ) : ℂ) := by
    unfold k cdot2 boostKSubthreshold subthresholdKappa
    have h1 :
        Complex.I * ↑(Real.sqrt (m ^ 2 - z ^ 2 / 4)) * ↑e.1 *
          (Complex.I * ↑(Real.sqrt (m ^ 2 - z ^ 2 / 4)) * ↑e.1) +
        Complex.I * ↑(Real.sqrt (m ^ 2 - z ^ 2 / 4)) * ↑e.2 *
          (Complex.I * ↑(Real.sqrt (m ^ 2 - z ^ 2 / 4)) * ↑e.2) =
        Complex.I ^ 2 * (↑(Real.sqrt (m ^ 2 - z ^ 2 / 4)) : ℂ) ^ 2 *
          (((e.1 * e.1 + e.2 * e.2 : ℝ) : ℂ)) := by push_cast; ring
    rw [h1, Complex.I_sq]
    have he_eq : e.1 * e.1 + e.2 * e.2 = 1 := he
    rw [he_eq]
    have hsq : ((Real.sqrt (m ^ 2 - z ^ 2 / 4) : ℝ) : ℂ) ^ 2 = ((m ^ 2 - z ^ 2 / 4 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hnonneg]
    rw [hsq]; push_cast; ring
  have hsqrt_z2 : (((z / 2) ^ 2 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = ((z / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow (sq_nonneg (z / 2)), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
  have hwp : comegaPlus m (0, 0) k = ((z / 2 : ℝ) : ℂ) := by
    unfold comegaPlus
    simp only [zero_div, Complex.ofReal_zero, zero_add]
    rw [hk_dot]
    have harg : ((m ^ 2 : ℝ) : ℂ) + -((m ^ 2 - z ^ 2 / 4 : ℝ) : ℂ) = (((z / 2) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, hsqrt_z2]
  have hwm : comegaMinus m (0, 0) k = ((z / 2 : ℝ) : ℂ) := by
    unfold comegaMinus
    simp only [zero_div, Complex.ofReal_zero, zero_sub]
    have hneg_dot : cdot2 (-k.1, -k.2) (-k.1, -k.2) = cdot2 k k := by unfold cdot2; ring
    rw [hneg_dot, hk_dot]
    have harg : ((m ^ 2 : ℝ) : ℂ) + -((m ^ 2 - z ^ 2 / 4 : ℝ) : ℂ) = (((z / 2) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, hsqrt_z2]
  have hcnorm : cnorm2 k = Real.sqrt (m ^ 2 - z ^ 2 / 4) := by
    unfold k cnorm2 boostKSubthreshold subthresholdKappa
    simp only [Complex.normSq_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal]
    have he_eq : e.1 * e.1 + e.2 * e.2 = 1 := he
    have hsq : Real.sqrt (m ^ 2 - z ^ 2 / 4) * Real.sqrt (m ^ 2 - z ^ 2 / 4) = m ^ 2 - z ^ 2 / 4 :=
      Real.mul_self_sqrt hnonneg
    have hcomb :
        Real.sqrt (m ^ 2 - z ^ 2 / 4) * Real.sqrt (m ^ 2 - z ^ 2 / 4) * (e.1 * e.1) +
        Real.sqrt (m ^ 2 - z ^ 2 / 4) * Real.sqrt (m ^ 2 - z ^ 2 / 4) * (e.2 * e.2) =
        m ^ 2 - z ^ 2 / 4 := by
      rw [hsq]; nlinarith
    rw [hcomb]
  refine ⟨hwp, hwm, hcnorm, ?_⟩
  have hsum : (z : ℂ) = comegaPlus m (0, 0) k + comegaMinus m (0, 0) k := by
    rw [hwp, hwm]; push_cast; ring
  have hon := sec6_lsz_double_onshell (z : ℂ) (comegaPlus m (0, 0) k) (comegaMinus m (0, 0) k)
    (comegaPlus m (0, 0) k) (comegaMinus m (0, 0) k) s s' JDens hsum hsum
  dsimp only at hon
  rw [hwp, hwm] at hon ⊢
  have hzero : ((z / 2 : ℝ) : ℂ) - ((z / 2 : ℝ) : ℂ) = 0 := sub_self _
  rw [hzero] at hon
  simp only [zero_div, neg_zero, zero_mul, sub_zero, add_zero, Complex.exp_zero, one_mul] at hon
  have h16 : (16 : ℂ) * ((z / 2 : ℝ) : ℂ) * ((z / 2 : ℝ) : ℂ) * ((z / 2 : ℝ) : ℂ) * ((z / 2 : ℝ) : ℂ) =
      16 * ((z / 2 : ℝ) : ℂ) ^ 4 := by ring
  rw [h16] at hon
  exact hon

/-- Holomorphy of a Cauchy circle integral `z ↦ (2πi)⁻¹ ∮_{C(c, R₁)} F(w) / (w - z)` on `ball c R₁`
under `CircleIntegrable F c R₁` alone. -/
private lemma differentiableOn_circleIntegral_cauchy {c : ℂ} {R₁ : ℝ} (hR₁ : 0 < R₁)
    {F : ℂ → ℂ} (hF : CircleIntegrable F c R₁) :
    DifferentiableOn ℂ
      (fun z : ℂ => (2 * Real.pi * Complex.I)⁻¹ • ∮ w in C(c, R₁), F w / (w - z))
      (ball c R₁) := by
  intro z₀ hz₀
  have hgap : 0 < R₁ - ‖z₀ - c‖ := by
    have hlt : dist z₀ c < R₁ := mem_ball.mp hz₀
    rw [Complex.dist_eq] at hlt; linarith
  let r_loc : ℝ := (R₁ - ‖z₀ - c‖) / 2
  have hr_loc : 0 < r_loc := by dsimp [r_loc]; positivity
  have hsep : ∀ z ∈ ball z₀ r_loc, ∀ θ : ℝ, r_loc ≤ ‖circleMap c R₁ θ - z‖ := by
    intro z hz θ
    have h1 : ‖circleMap c R₁ θ - c‖ = R₁ := by
      have := mem_sphere.mp (circleMap_mem_sphere c hR₁.le θ)
      rwa [Complex.dist_eq] at this
    have h2 : ‖z - z₀‖ < r_loc := by rwa [mem_ball, Complex.dist_eq] at hz
    have htri : ‖circleMap c R₁ θ - c‖ ≤ ‖circleMap c R₁ θ - z‖ + ‖z - z₀‖ + ‖z₀ - c‖ := by
      calc ‖circleMap c R₁ θ - c‖
          = ‖(circleMap c R₁ θ - z) + ((z - z₀) + (z₀ - c))‖ := by congr 1; ring
        _ ≤ ‖circleMap c R₁ θ - z‖ + ‖(z - z₀) + (z₀ - c)‖ := norm_add_le _ _
        _ ≤ ‖circleMap c R₁ θ - z‖ + (‖z - z₀‖ + ‖z₀ - c‖) := by gcongr; exact norm_add_le _ _
        _ = _ := by ring
    dsimp [r_loc] at h2 ⊢; linarith
  have hderiv_cm : Continuous (deriv (circleMap c R₁)) := by
    have h : deriv (circleMap c R₁) = fun θ => circleMap 0 R₁ θ * Complex.I :=
      funext (deriv_circleMap _ _)
    rw [h]; exact (continuous_circleMap _ _).mul continuous_const
  have hF_base : IntervalIntegrable (fun θ : ℝ => deriv (circleMap c R₁) θ • F (circleMap c R₁ θ))
      volume 0 (2 * Real.pi) := by
    have hF' : IntervalIntegrable (fun θ : ℝ => F (circleMap c R₁ θ)) volume 0 (2 * Real.pi) := hF
    exact hF'.continuousOn_mul hderiv_cm.continuousOn
  have hF_meas : AEStronglyMeasurable (fun θ : ℝ => deriv (circleMap c R₁) θ • F (circleMap c R₁ θ))
      (volume.restrict (uIoc 0 (2 * Real.pi))) := by
    rw [Set.uIoc_of_le (by positivity)]
    exact hF_base.1.aestronglyMeasurable
  let K : ℂ → ℝ → ℂ := fun z θ =>
    deriv (circleMap c R₁) θ • (F (circleMap c R₁ θ) / (circleMap c R₁ θ - z))
  let K' : ℂ → ℝ → ℂ := fun z θ =>
    deriv (circleMap c R₁) θ • (F (circleMap c R₁ θ) / (circleMap c R₁ θ - z) ^ 2)
  have hK_eq : ∀ z θ, K z θ = (circleMap c R₁ θ - z)⁻¹ * (deriv (circleMap c R₁) θ • F (circleMap c R₁ θ)) := by
    intro z θ; dsimp [K]; simp [div_eq_mul_inv]; ring
  have hK'_eq : ∀ z θ, K' z θ = ((circleMap c R₁ θ - z) ^ 2)⁻¹ * (deriv (circleMap c R₁) θ • F (circleMap c R₁ θ)) := by
    intro z θ; dsimp [K']; simp [div_eq_mul_inv]; ring
  have hinv_cont : ∀ z ∈ ball z₀ r_loc, Continuous (fun θ : ℝ => (circleMap c R₁ θ - z)⁻¹) := by
    intro z hz
    refine Continuous.inv₀ ((continuous_circleMap c R₁).sub continuous_const) (fun θ h0 => ?_)
    have := hsep z hz θ; rw [h0, norm_zero] at this; linarith
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := K) (F' := K') (s := ball z₀ r_loc) (isOpen_ball.mem_nhds (mem_ball_self hr_loc))
    (by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_loc)] with z hz
      have : K z = fun θ => (circleMap c R₁ θ - z)⁻¹ * (deriv (circleMap c R₁) θ • F (circleMap c R₁ θ)) :=
        funext (hK_eq z)
      rw [this]
      exact (hinv_cont z hz).aestronglyMeasurable.mul hF_meas)
    (by
      have hbd : IntervalIntegrable (fun θ : ℝ => r_loc⁻¹ * ‖deriv (circleMap c R₁) θ • F (circleMap c R₁ θ)‖)
          volume 0 (2 * Real.pi) := hF_base.norm.const_mul r_loc⁻¹
      refine hbd.mono_fun' ?_ (Eventually.of_forall fun θ => ?_)
      · have : K z₀ = fun θ => (circleMap c R₁ θ - z₀)⁻¹ * (deriv (circleMap c R₁) θ • F (circleMap c R₁ θ)) :=
          funext (hK_eq z₀)
        rw [this]
        exact (hinv_cont z₀ (mem_ball_self hr_loc)).aestronglyMeasurable.mul hF_meas
      · dsimp only
        rw [hK_eq, norm_mul, norm_inv]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hr_loc (hsep z₀ (mem_ball_self hr_loc) θ)) (norm_nonneg _))
    (by
      have : K' z₀ = fun θ => ((circleMap c R₁ θ - z₀)⁻¹ * (circleMap c R₁ θ - z₀)⁻¹) *
          (deriv (circleMap c R₁) θ • F (circleMap c R₁ θ)) := by
        ext θ; rw [hK'_eq]; simp [sq]
      rw [this]
      exact ((hinv_cont z₀ (mem_ball_self hr_loc)).mul (hinv_cont z₀ (mem_ball_self hr_loc))).aestronglyMeasurable.mul hF_meas)
    (bound := fun θ => (r_loc ^ 2)⁻¹ * ‖deriv (circleMap c R₁) θ • F (circleMap c R₁ θ)‖)
    (Eventually.of_forall fun θ _ z hz => by
      rw [hK'_eq, norm_mul, norm_inv, norm_pow]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (sq_pos_of_pos hr_loc) (pow_le_pow_left₀ hr_loc.le (hsep z hz θ) 2)) (norm_nonneg _))
    (hF_base.norm.const_mul (r_loc ^ 2)⁻¹)
    (Eventually.of_forall fun θ _ z hz => by
      have hne : circleMap c R₁ θ - z ≠ 0 := by
        intro h0; have := hsep z hz θ; rw [h0, norm_zero] at this; linarith
      have hsub : HasDerivAt (fun w : ℂ => circleMap c R₁ θ - w) (-1) z := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id z).neg.const_add (circleMap c R₁ θ)
      have hinv := (hsub.inv hne).mul_const (deriv (circleMap c R₁) θ • F (circleMap c R₁ θ))
      have hval : -(-1 : ℂ) / (circleMap c R₁ θ - z) ^ 2 * (deriv (circleMap c R₁) θ • F (circleMap c R₁ θ)) = K' z θ := by
        rw [hK'_eq]; simp [neg_neg, one_div]
      rw [hval] at hinv
      exact hinv.congr_of_eventuallyEq (Eventually.of_forall fun w => hK_eq w θ))
  exact (hdom.2.const_smul (2 * Real.pi * Complex.I)⁻¹).differentiableAt.differentiableWithinAt

/-- Reusable Cauchy-Fubini holomorphy helper for TV-dominated `(uv, x)` double integrals:
if `f z (uv, x)` is holomorphic in `z` on `ball c R_big` (`0 < r' < R₁ < R_big`), measurable in
`(θ, uv, x)` on `C(c, R₁)`, and satisfies `∫ x, ‖f w (uv, x)‖ dμ ≤ A * exp(-α (|uv.1| + |uv.2|))`
for all `w ∈ sphere c R₁`, then `z ↦ ∫ uv, ∫ x, f z (uv, x) dμ` is `DifferentiableOn ℂ` on `ball c r'`. -/
private lemma differentiableOn_tv_doubleIntegral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {c : ℂ} {r' R₁ R_big A α : ℝ}
    (hr' : 0 < r') (hr'R₁ : r' < R₁) (hR₁big : R₁ < R_big) (_hA : 0 ≤ A) (hα : 0 < α)
    (f : ℂ → (ℝ × ℝ) → X → ℂ)
    (hf_holo : ∀ uv x, DifferentiableOn ℂ (fun z => f z uv x) (ball c R_big))
    (hf_meas : Measurable (fun t : ℝ × (ℝ × ℝ) × X => f (circleMap c R₁ t.1) t.2.1 t.2.2))
    (hf_intX : ∀ θ uv, Integrable (fun x => f (circleMap c R₁ θ) uv x) μ)
    (hf_tv : ∀ θ uv, ∫ x, ‖f (circleMap c R₁ θ) uv x‖ ∂μ ≤ A * Real.exp (-α * (|uv.1| + |uv.2|))) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ uv : ℝ × ℝ, ∫ x : X, f z uv x ∂μ) (ball c r') := by
  have hR₁ : 0 < R₁ := lt_trans hr' hr'R₁
  have hgap : 0 < R₁ - r' := by linarith
  have hint_exp : Integrable (fun uv : ℝ × ℝ => Real.exp (-α * (|uv.1| + |uv.2|))) := by
    have h1 : Integrable (fun u : ℝ => Real.exp (-α * |u|)) := by
      have hIoi : IntegrableOn (fun u : ℝ => Real.exp (-α * |u|)) (Ioi (0 : ℝ)) := by
        let F : ℝ → ℝ := fun a => -Real.exp (-α * a) / α
        have hd : ∀ a ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-α * a)) a := by
          intro a _
          have h0 : HasDerivAt (fun t : ℝ => -α * t) (-α) a := by simpa using (hasDerivAt_id a).const_mul (-α)
          convert (h0.exp.neg).div_const α using 1; field_simp [ne_of_gt hα]
        have ht : Tendsto F atTop (nhds 0) := by
          simpa [F] using ((Real.tendsto_exp_atBot.comp
            (Tendsto.const_mul_atTop_of_neg (show -α < 0 by linarith) tendsto_id)).neg).div_const α
        exact (integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => (Real.exp_pos _).le) ht).congr_fun
          (fun u hu => by dsimp only; rw [abs_of_pos hu]) measurableSet_Ioi
      have hIic : IntegrableOn (fun u : ℝ => Real.exp (-α * |u|)) (Iic (0 : ℝ)) := by
        have h1 := hIoi.comp_neg
        have hset : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
        rw [hset] at h1
        exact (integrableOn_Iic_iff_integrableOn_Iio).mpr
          (h1.congr_fun (fun u _ => by dsimp only; rw [abs_neg]) measurableSet_Iio)
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi
    exact (h1.mul_prod h1).congr (Eventually.of_forall fun uv => by dsimp only; rw [← Real.exp_add]; congr 1; ring)
  let I_uv : ℝ := ∫ uv : ℝ × ℝ, Real.exp (-α * (|uv.1| + |uv.2|))
  let H : ℂ → ℂ := fun z => ∫ uv : ℝ × ℝ, ∫ x : X, f z uv x ∂μ
  have hH_ci : CircleIntegrable H c R₁ := by
    unfold CircleIntegrable
    have hH_meas : Measurable (fun θ : ℝ => H (circleMap c R₁ θ)) := by
      have hf_reassoc : Measurable (fun t : (ℝ × (ℝ × ℝ)) × X => f (circleMap c R₁ t.1.1) t.1.2 t.2) :=
        hf_meas.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact hf_reassoc.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable
    refine (intervalIntegrable_const (c := A * I_uv)).mono_fun' hH_meas.aestronglyMeasurable
      (Eventually.of_forall fun θ => ?_)
    dsimp only [H]
    have hpt_uv : ∀ uv : ℝ × ℝ, ‖∫ x : X, f (circleMap c R₁ θ) uv x ∂μ‖ ≤
        A * Real.exp (-α * (|uv.1| + |uv.2|)) := fun uv =>
      le_trans (norm_integral_le_integral_norm _) (hf_tv θ uv)
    have hmeas_uv : AEStronglyMeasurable (fun uv : ℝ × ℝ => ∫ x : X, f (circleMap c R₁ θ) uv x ∂μ) volume := by
      have hm : Measurable (Function.uncurry (fun uv x => f (circleMap c R₁ θ) uv x)) :=
        hf_meas.comp (measurable_const.prodMk measurable_id)
      exact hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    have hint_uv : Integrable (fun uv : ℝ × ℝ => ∫ x : X, f (circleMap c R₁ θ) uv x ∂μ) volume :=
      (hint_exp.const_mul A).mono' hmeas_uv (Eventually.of_forall hpt_uv)
    calc ‖∫ uv : ℝ × ℝ, ∫ x : X, f (circleMap c R₁ θ) uv x ∂μ‖
        ≤ ∫ uv : ℝ × ℝ, ‖∫ x : X, f (circleMap c R₁ θ) uv x ∂μ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ uv : ℝ × ℝ, A * Real.exp (-α * (|uv.1| + |uv.2|)) :=
          integral_mono hint_uv.norm (hint_exp.const_mul A) hpt_uv
      _ = A * I_uv := integral_const_mul _ _
  have hH_eq : ∀ z ∈ ball c r', H z = (2 * Real.pi * Complex.I)⁻¹ • ∮ w in C(c, R₁), H w / (w - z) := by
    intro z hz
    have hz_R₁ : z ∈ ball c R₁ := ball_subset_ball hr'R₁.le hz
    have hsep : ∀ θ : ℝ, R₁ - r' ≤ ‖circleMap c R₁ θ - z‖ := by
      intro θ
      have h1 : ‖circleMap c R₁ θ - c‖ = R₁ := by
        have := mem_sphere.mp (circleMap_mem_sphere c hR₁.le θ); rwa [Complex.dist_eq] at this
      have h2 : ‖z - c‖ < r' := by rwa [mem_ball, Complex.dist_eq] at hz
      have htri : ‖circleMap c R₁ θ - c‖ ≤ ‖circleMap c R₁ θ - z‖ + ‖z - c‖ := by
        calc _ = ‖(circleMap c R₁ θ - z) + (z - c)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      linarith
    let K : ℝ → (ℝ × ℝ) × X → ℂ := fun θ q =>
      deriv (circleMap c R₁) θ • (f (circleMap c R₁ θ) q.1 q.2 / (circleMap c R₁ θ - z))
    have hK_meas : Measurable (Function.uncurry K) := by
      have hcm : Measurable (fun θ : ℝ => circleMap c R₁ θ) := (continuous_circleMap _ _).measurable
      have hdcm : Measurable (deriv (circleMap c R₁)) := by
        have h : deriv (circleMap c R₁) = fun θ => circleMap 0 R₁ θ * Complex.I := funext (deriv_circleMap _ _)
        rw [h]; exact ((continuous_circleMap _ _).mul continuous_const).measurable
      exact (hdcm.comp measurable_fst).smul (hf_meas.div ((hcm.comp measurable_fst).sub measurable_const))
    have hK_norm : ∀ θ uv x, ‖K θ (uv, x)‖ ≤ (R₁ / (R₁ - r')) * ‖f (circleMap c R₁ θ) uv x‖ := by
      intro θ uv x
      dsimp only [K]
      rw [norm_smul, deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
        abs_of_pos hR₁, norm_div]
      have h1 : ‖f (circleMap c R₁ θ) uv x‖ / ‖circleMap c R₁ θ - z‖ ≤
          ‖f (circleMap c R₁ θ) uv x‖ / (R₁ - r') :=
        div_le_div_of_nonneg_left (norm_nonneg _) hgap (hsep θ)
      have h2 := mul_le_mul_of_nonneg_left h1 hR₁.le
      linarith [show R₁ * (‖f (circleMap c R₁ θ) uv x‖ / (R₁ - r')) =
        (R₁ / (R₁ - r')) * ‖f (circleMap c R₁ θ) uv x‖ by ring]
    have hK_inner : ∀ θ : ℝ, Integrable (K θ) (volume.prod μ) := by
      intro θ
      have hKθ_meas : AEStronglyMeasurable (K θ) (volume.prod μ) :=
        (hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      rw [integrable_prod_iff hKθ_meas]
      constructor
      · refine Eventually.of_forall fun uv => ?_
        refine ((hf_intX θ uv).norm.const_mul (R₁ / (R₁ - r'))).mono'
          (hK_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          (Eventually.of_forall fun x => hK_norm θ uv x)
      · refine (hint_exp.const_mul ((R₁ / (R₁ - r')) * A)).mono'
          (hK_meas.comp (measurable_const.prodMk measurable_id)).norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
          (Eventually.of_forall fun uv => ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hintX' : Integrable (fun x : X => ‖K θ (uv, x)‖) μ :=
          ((hf_intX θ uv).norm.const_mul (R₁ / (R₁ - r'))).mono'
            (hK_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).norm.aestronglyMeasurable
            (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hK_norm θ uv x)
        calc ∫ x : X, ‖K θ (uv, x)‖ ∂μ
            ≤ ∫ x : X, (R₁ / (R₁ - r')) * ‖f (circleMap c R₁ θ) uv x‖ ∂μ :=
              integral_mono hintX' ((hf_intX θ uv).norm.const_mul _) (fun x => hK_norm θ uv x)
          _ = (R₁ / (R₁ - r')) * ∫ x : X, ‖f (circleMap c R₁ θ) uv x‖ ∂μ := integral_const_mul _ _
          _ ≤ (R₁ / (R₁ - r')) * (A * Real.exp (-α * (|uv.1| + |uv.2|))) :=
              mul_le_mul_of_nonneg_left (hf_tv θ uv) (by positivity)
          _ = (R₁ / (R₁ - r')) * A * Real.exp (-α * (|uv.1| + |uv.2|)) := by ring
    have hK_joint : Integrable (Function.uncurry K)
        ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume.prod μ)) := by
      rw [integrable_prod_iff hK_meas.aestronglyMeasurable]
      refine ⟨Eventually.of_forall hK_inner, ?_⟩
      refine (integrableOn_const (C := (R₁ / (R₁ - r')) * A * I_uv) (hs := measure_Ioc_lt_top.ne)).mono'
        hK_meas.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.restrict
        (Eventually.of_forall fun θ => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      change ∫ x : (ℝ × ℝ) × X, ‖K θ x‖ ∂(volume.prod μ) ≤ _
      rw [integral_prod _ (hK_inner θ).norm]
      calc ∫ uv : ℝ × ℝ, ∫ x : X, ‖K θ (uv, x)‖ ∂μ
          ≤ ∫ uv : ℝ × ℝ, (R₁ / (R₁ - r')) * A * Real.exp (-α * (|uv.1| + |uv.2|)) :=
            integral_mono (hK_inner θ).norm.integral_prod_left (hint_exp.const_mul _) (fun uv => by
              have hintX' : Integrable (fun x : X => ‖K θ (uv, x)‖) μ :=
                ((hf_intX θ uv).norm.const_mul (R₁ / (R₁ - r'))).mono'
                  (hK_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).norm.aestronglyMeasurable
                  (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hK_norm θ uv x)
              calc ∫ x : X, ‖K θ (uv, x)‖ ∂μ
                  ≤ ∫ x : X, (R₁ / (R₁ - r')) * ‖f (circleMap c R₁ θ) uv x‖ ∂μ :=
                    integral_mono hintX' ((hf_intX θ uv).norm.const_mul _) (fun x => hK_norm θ uv x)
                _ = (R₁ / (R₁ - r')) * ∫ x : X, ‖f (circleMap c R₁ θ) uv x‖ ∂μ := integral_const_mul _ _
                _ ≤ (R₁ / (R₁ - r')) * (A * Real.exp (-α * (|uv.1| + |uv.2|))) :=
                    mul_le_mul_of_nonneg_left (hf_tv θ uv) (by positivity)
                _ = (R₁ / (R₁ - r')) * A * Real.exp (-α * (|uv.1| + |uv.2|)) := by ring)
        _ = (R₁ / (R₁ - r')) * A * I_uv := integral_const_mul _ _
    have hpt_ci : ∀ uv x, f z uv x =
        (2 * Real.pi * Complex.I)⁻¹ • ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), K θ (uv, x) := by
      intro uv x
      have hcl : closedBall c R₁ ⊆ ball c R_big := closedBall_subset_ball hR₁big
      have hci := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        Set.countable_empty hz_R₁ ((hf_holo uv x).continuousOn.mono hcl)
        (fun w hw => (hf_holo uv x w (hcl (ball_subset_closedBall hw.1))).differentiableAt
          (isOpen_ball.mem_nhds (hcl (ball_subset_closedBall hw.1))))
      rw [← hci]; congr 1
      unfold circleIntegral; rw [intervalIntegral.integral_of_le (by positivity)]
      refine setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
      dsimp only [K]; simp only [smul_eq_mul, div_eq_mul_inv]; ring
    have hRHS_eq : (2 * Real.pi * Complex.I)⁻¹ • ∮ w in C(c, R₁), H w / (w - z) =
        (2 * Real.pi * Complex.I)⁻¹ • ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ∫ q : (ℝ × ℝ) × X, K θ q ∂(volume.prod μ) := by
      congr 1; unfold circleIntegral; rw [intervalIntegral.integral_of_le (by positivity)]
      refine setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
      rw [integral_prod _ (hK_inner θ)]
      dsimp only [H, K]; simp only [smul_eq_mul, div_eq_mul_inv]
      rw [← integral_mul_const, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun uv => ?_)
      dsimp only
      rw [← integral_mul_const, ← integral_const_mul]
    have hLHS_eq : H z = (2 * Real.pi * Complex.I)⁻¹ • ∫ q : (ℝ × ℝ) × X,
        (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), K θ q) ∂(volume.prod μ) := by
      have hint_q : Integrable (fun q : (ℝ × ℝ) × X =>
          ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), K θ q) (volume.prod μ) :=
        hK_joint.swap.integral_prod_left
      rw [integral_prod _ hint_q, ← integral_smul]
      dsimp only [H]
      refine integral_congr_ae (Eventually.of_forall fun uv => ?_)
      dsimp only
      rw [← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun x => by dsimp only; exact hpt_ci uv x)
    rw [hLHS_eq, hRHS_eq, integral_integral_swap hK_joint]
  exact ((differentiableOn_circleIntegral_cauchy hR₁ hH_ci).mono (ball_subset_ball hr'R₁.le)).congr
    (fun z hz => hH_eq z hz)

/-- Exponential absorption `(1 + |s - u|) * exp((c/4) * |s - u|) ≤ (1 + |s| + 4/c) * exp((c/4) * |s|) * exp((c/2) * |u|)`. -/
private lemma kernel_growth_absorb {c : ℝ} (hc : 0 < c) (s u : ℝ) :
    (1 + |s - u|) * Real.exp ((c / 4) * |s - u|) ≤
      (1 + |s| + 4 / c) * Real.exp ((c / 4) * |s|) * Real.exp ((c / 2) * |u|) := by
  have habs : |s - u| ≤ |s| + |u| := by
    have := abs_add_le s (-u); rwa [abs_neg, ← sub_eq_add_neg] at this
  have hu_lin : (c / 4) * |u| ≤ Real.exp ((c / 4) * |u|) := by
    linarith [Real.add_one_le_exp ((c / 4) * |u|)]
  have h1 : 1 + |s - u| ≤ (1 + |s| + 4 / c) * Real.exp ((c / 4) * |u|) := by
    have hu_le : |u| ≤ (4 / c) * Real.exp ((c / 4) * |u|) := by
      have hm := mul_le_mul_of_nonneg_left hu_lin (show 0 ≤ 4 / c by positivity)
      have hsimp : (4 / c) * ((c / 4) * |u|) = |u| := by field_simp [ne_of_gt hc]
      linarith
    have h1e : (1 : ℝ) ≤ Real.exp ((c / 4) * |u|) := Real.one_le_exp (by positivity)
    nlinarith [abs_nonneg s]
  have h2 : Real.exp ((c / 4) * |s - u|) ≤ Real.exp ((c / 4) * |s|) * Real.exp ((c / 4) * |u|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  calc (1 + |s - u|) * Real.exp ((c / 4) * |s - u|)
      ≤ ((1 + |s| + 4 / c) * Real.exp ((c / 4) * |u|)) *
          (Real.exp ((c / 4) * |s|) * Real.exp ((c / 4) * |u|)) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = (1 + |s| + 4 / c) * Real.exp ((c / 4) * |s|) *
          (Real.exp ((c / 4) * |u|) * Real.exp ((c / 4) * |u|)) := by ring
    _ = (1 + |s| + 4 / c) * Real.exp ((c / 4) * |s|) * Real.exp ((c / 2) * |u|) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma measurable_lszKernelL :
    Measurable (fun t : ℂ × ℂ × ℂ × ℝ => lszKernelL t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  have hmid : Measurable (fun t : ℂ × ℂ × ℂ × ℝ => lszMiddleIntegral t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    unfold lszMiddleIntegral
    have hle : MeasurableSet { t : ℂ × ℂ × ℂ × ℝ | (0 : ℝ) ≤ t.2.2.2 } :=
      measurableSet_le measurable_const (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hz1 : MeasurableSet { t : ℂ × ℂ × ℂ × ℝ | t.2.1 - t.2.2.1 - t.1 = 0 } :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    have hz2 : MeasurableSet { t : ℂ × ℂ × ℂ × ℝ | t.2.2.1 - t.2.1 - t.1 = 0 } :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    have hbr1 : Measurable (fun t : ℂ × ℂ × ℂ × ℝ =>
        if t.2.1 - t.2.2.1 - t.1 = 0 then
          (t.2.2.2 : ℂ) * Complex.exp ((t.1 / 2 - t.2.1) * (t.2.2.2 : ℂ))
        else
          Complex.exp ((t.1 / 2 - t.2.1) * (t.2.2.2 : ℂ)) *
            (Complex.exp ((t.2.1 - t.2.2.1 - t.1) * (t.2.2.2 : ℂ)) - 1) / (t.2.1 - t.2.2.1 - t.1)) :=
      Measurable.ite hz1 (by fun_prop) (by fun_prop)
    have hbr2 : Measurable (fun t : ℂ × ℂ × ℂ × ℝ =>
        if t.2.2.1 - t.2.1 - t.1 = 0 then
          -(t.2.2.2 : ℂ) * Complex.exp ((t.1 / 2 + t.2.1) * (t.2.2.2 : ℂ))
        else
          Complex.exp ((t.1 / 2 + t.2.1) * (t.2.2.2 : ℂ)) *
            (1 - Complex.exp ((t.2.2.1 - t.2.1 - t.1) * (t.2.2.2 : ℂ))) / (t.2.2.1 - t.2.1 - t.1)) :=
      Measurable.ite hz2 (by fun_prop) (by fun_prop)
    exact Measurable.ite hle hbr1 hbr2
  unfold lszKernelL
  have hmin : Measurable (fun t : ℂ × ℂ × ℂ × ℝ => min (0 : ℝ) t.2.2.2) :=
    measurable_const.min (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hmax : Measurable (fun t : ℂ × ℂ × ℂ × ℝ => max (0 : ℝ) t.2.2.2) :=
    measurable_const.max (measurable_snd.comp (measurable_snd.comp measurable_snd))
  refine (by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => 1 / (4 * t.2.1 * t.2.2.1)).mul ?_
  refine ((Measurable.cexp ?_).add ((by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ =>
    t.2.1 + t.2.2.1 - t.1).mul hmid)).add ?_
  · exact (by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => (t.1 / 2 - t.2.1) * (t.2.2.2 : ℂ)).add
      ((by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => t.2.1 + t.2.2.1 - t.1).mul
        (Complex.continuous_ofReal.measurable.comp hmin))
  · exact (by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ =>
      (t.2.1 + t.2.2.1 - t.1) / (t.2.1 + t.2.2.1 + t.1)).mul
      (Measurable.cexp ((by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ =>
        (t.1 / 2 + t.2.1) * (t.2.2.2 : ℂ)).sub
        ((by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => t.2.1 + t.2.2.1 + t.1).mul
          (Complex.continuous_ofReal.measurable.comp hmax))))

/-- Section 6.1 (concrete double-kernel integral + shortening + divided-difference Cauchy splitting
for a `(k, k')`-family under integrated-norm / TV exponential decay in `(u, v)`):
Produces ONE common momentum radius `r_k > 0`, ONE common disk radius `r' > 0`, and ONE common
shortened spectral interval `[2m, B₁]` for all `cnorm2 k < r_k`, `cnorm2 k' < r_k`, and bounded
measurable tests `φ` supported in `ball2 r_k`. -/
theorem sec6_lsz_double_integral_cauchy
    (m B r₀ C_J c_J s s' : ℝ)
    (hm : 0 < m) (hB_gt : 2 * m < B) (hr₀ : 0 < r₀) (hCJ : 0 < C_J) (hcJ : 0 < c_J)
    (μ_R : Measure Vec2) [IsFiniteMeasure μ_R]
    (μ_S : Measure (ℝ × Vec2)) [IsFiniteMeasure μ_S]
    (R_J : ℂ → Vec2 → ℝ → ℝ → CVec2 → CVec2 → ℂ)
    (ν_J : (ℝ × Vec2) → ℝ → ℝ → CVec2 → CVec2 → ℂ)
    (hR_holo : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ (P : Vec2) (u v : ℝ), DifferentiableOn ℂ (fun z => R_J z P u v k k') (ball (2 * m : ℂ) r₀))
    (hR_meas : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      Measurable (fun q : ℂ × Vec2 × ℝ × ℝ => R_J q.1 q.2.1 q.2.2.1 q.2.2.2 k k'))
    (hR_tv : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ z ∈ ball (2 * m : ℂ) r₀, ∀ u v : ℝ,
        ∫ P : Vec2, ‖R_J z P u v k k'‖ ∂μ_R ≤ C_J * Real.exp (-c_J * (|u| + |v|)))
    (hR_int : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ z ∈ ball (2 * m : ℂ) r₀, ∀ u v : ℝ, Integrable (fun P : Vec2 => R_J z P u v k k') μ_R)
    (hν_meas : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      Measurable (fun q : (ℝ × Vec2) × ℝ × ℝ => ν_J q.1 q.2.1 q.2.2 k k'))
    (hν_tv : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ u v : ℝ,
        ∫ q in Icc (2 * m) B ×ˢ (univ : Set Vec2), ‖ν_J q u v k k'‖ ∂μ_S ≤
          C_J * Real.exp (-c_J * (|u| + |v|)))
    (hν_int : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ u v : ℝ, IntegrableOn (fun q : ℝ × Vec2 => ν_J q u v k k')
        (Icc (2 * m) B ×ˢ (univ : Set Vec2)) μ_S) :
    ∃ (r_k r' B₁ : ℝ), 0 < r_k ∧ r_k ≤ r₀ ∧ 0 < r' ∧ 2 * m < B₁ ∧ B₁ ≤ B ∧
      ∀ (k k' : CVec2), cnorm2 k < r_k → cnorm2 k' < r_k →
      ∀ (φ : Vec2 → ℂ) (M_φ : ℝ), 0 ≤ M_φ → Measurable φ →
        (∀ P : Vec2, ‖φ P‖ ≤ M_φ) → (∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0) →
        ∃ (h : ℂ → ℂ) (ρ : ℝ × Vec2 → ℂ),
          DifferentiableOn ℂ h (ball (2 * m : ℂ) r') ∧
          IntegrableOn ρ (Icc (2 * m) B₁ ×ˢ (univ : Set Vec2)) μ_S ∧
          ∀ z ∈ slitDisk (2 * m) r',
            (∫ uv : ℝ × ℝ, ∫ P : Vec2,
                φ P * lszKernelL z (comegaPlus m P k) (comegaMinus m P k) (s - uv.1) *
                  lszKernelL z (comegaPlus m P k') (comegaMinus m P k') (s' - uv.2) *
                  R_J z P uv.1 uv.2 k k' ∂μ_R) +
            (∫ uv : ℝ × ℝ, ∫ q in Icc (2 * m) B ×ˢ (univ : Set Vec2),
                φ q.2 * lszKernelL z (comegaPlus m q.2 k) (comegaMinus m q.2 k) (s - uv.1) *
                  lszKernelL z (comegaPlus m q.2 k') (comegaMinus m q.2 k') (s' - uv.2) *
                  ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z) ∂μ_S) =
            h z + ∫ q in Icc (2 * m) B₁ ×ˢ (univ : Set Vec2), ρ q / ((q.1 : ℂ) - z) ∂μ_S := by
  obtain ⟨δ₀, C_L, hδ₀_pos, hCL_pos, hL_bound₀⟩ :=
    sec6_lsz_kernel_holo_and_bound.2 m (c_J / 4) hm (by positivity)
  let δ : ℝ := min δ₀ (m / 4)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
  have hδ_le_m4 : δ ≤ m / 4 := min_le_right _ _
  have hL_bound : ∀ (z ω₁ ω₂ : ℂ) (r : ℝ),
      ‖z - (2 * m : ℂ)‖ < δ → ‖ω₁ - (m : ℂ)‖ < δ → ‖ω₂ - (m : ℂ)‖ < δ →
      ‖lszKernelL z ω₁ ω₂ r‖ ≤ C_L * (1 + |r|) * Real.exp ((c_J / 4) * |r|) :=
    fun z ω₁ ω₂ r hz h1 h2 => hL_bound₀ z ω₁ ω₂ r
      (lt_of_lt_of_le hz (min_le_left _ _)) (lt_of_lt_of_le h1 (min_le_left _ _)) (lt_of_lt_of_le h2 (min_le_left _ _))
  obtain ⟨r_ω, hr_ω_pos, hcomega₀⟩ := sec6_comega_near_rest hm hδ_pos
  let r_k : ℝ := min r_ω r₀
  have hr_k_pos : 0 < r_k := lt_min hr_ω_pos hr₀
  have hr_k_r₀ : r_k ≤ r₀ := min_le_right _ _
  have hcomega : ∀ (P : Vec2) (k : CVec2), norm2 P < r_k → cnorm2 k < r_k →
      ‖comegaPlus m P k - (m : ℂ)‖ < δ ∧ ‖comegaMinus m P k - (m : ℂ)‖ < δ := fun P k hP hk =>
    let h := hcomega₀ P k (lt_of_lt_of_le hP (min_le_left _ _)) (lt_of_lt_of_le hk (min_le_left _ _))
    ⟨h.1, h.2.1⟩
  let r_disk : ℝ := min r₀ δ
  have hr_disk : 0 < r_disk := lt_min hr₀ hδ_pos
  let B₁ : ℝ := min B (2 * m + r_disk / 2)
  have hB₁_gt : 2 * m < B₁ := lt_min hB_gt (by linarith)
  have hB₁_le : B₁ ≤ B := min_le_left _ _
  have hB₁_lt : B₁ < 2 * m + r_disk := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let R₀ : ℝ := (B₁ - 2 * m + r_disk) / 2
  let R₁ : ℝ := (R₀ + r_disk) / 2
  let r' : ℝ := min (r_disk / 4) ((B₁ - 2 * m) / 2)
  have hr'_pos : 0 < r' := lt_min (by positivity) (by linarith)
  have hR₀_gt_B1 : B₁ - 2 * m < R₀ := by dsimp [R₀]; linarith
  have hR₀_lt_R₁ : R₀ < R₁ := by dsimp [R₁, R₀]; linarith
  have hR₁_lt_disk : R₁ < r_disk := by dsimp [R₁, R₀]; linarith
  have hR₁_pos : 0 < R₁ := by dsimp [R₁, R₀]; linarith
  have hr'_lt_R₀ : r' < R₀ := by have : r' ≤ r_disk / 4 := min_le_left _ _; dsimp [R₀]; linarith
  have hr'_lt_R₁ : r' < R₁ := lt_trans hr'_lt_R₀ hR₀_lt_R₁
  have hgap : 0 < R₁ - R₀ := by linarith
  let R_tail : ℝ := (B₁ - 2 * m) * 2 / 3
  have hR_tail_pos : 0 < R_tail := by dsimp [R_tail]; linarith
  have hr'_lt_Rtail : r' < R_tail := by have : r' ≤ (B₁ - 2 * m) / 2 := min_le_right _ _; dsimp [R_tail]; linarith
  have hRtail_lt_B1 : R_tail < B₁ - 2 * m := by dsimp [R_tail]; linarith
  have hRtail_lt_disk : R_tail < r_disk := lt_trans hRtail_lt_B1 (by linarith)
  have hgap_tail : 0 < (B₁ - 2 * m) - R_tail := by linarith
  refine ⟨r_k, r', B₁, hr_k_pos, hr_k_r₀, hr'_pos, hB₁_gt, hB₁_le,
    fun k k' hk hk' φ M_φ hMφ hφ_meas hφ_bd hφ_supp => ?_⟩
  have hk_r0 : cnorm2 k < r₀ := lt_of_lt_of_le hk hr_k_r₀
  have hk'_r0 : cnorm2 k' < r₀ := lt_of_lt_of_le hk' hr_k_r₀
  let G : Vec2 → ℝ → ℝ → ℂ → ℂ := fun P u v z =>
    lszKernelL z (comegaPlus m P k) (comegaMinus m P k) (s - u) *
    lszKernelL z (comegaPlus m P k') (comegaMinus m P k') (s' - v)
  let M_L : ℝ := (C_L * (1 + |s| + 4 / c_J) * Real.exp ((c_J / 4) * |s|)) *
    (C_L * (1 + |s'| + 4 / c_J) * Real.exp ((c_J / 4) * |s'|))
  have hML_pos : 0 < M_L := by dsimp [M_L]; positivity
  have hG_bound : ∀ P : Vec2, norm2 P < r_k → ∀ u v : ℝ, ∀ z ∈ ball (2 * m : ℂ) r_disk,
      ‖G P u v z‖ ≤ M_L * Real.exp ((c_J / 2) * (|u| + |v|)) := by
    intro P hP u v z hz
    have hz_δ : ‖z - (2 * m : ℂ)‖ < δ := lt_of_lt_of_le (by rwa [mem_ball, Complex.dist_eq] at hz) (min_le_right _ _)
    obtain ⟨h1p, h1m⟩ := hcomega P k hP hk
    obtain ⟨h2p, h2m⟩ := hcomega P k' hP hk'
    have h1 : ‖lszKernelL z (comegaPlus m P k) (comegaMinus m P k) (s - u)‖ ≤
        (C_L * (1 + |s| + 4 / c_J) * Real.exp ((c_J / 4) * |s|)) * Real.exp ((c_J / 2) * |u|) := by
      have hb1 := hL_bound z _ _ (s - u) hz_δ h1p h1m
      have ha1 := kernel_growth_absorb hcJ s u
      calc _ ≤ C_L * ((1 + |s - u|) * Real.exp ((c_J / 4) * |s - u|)) := by linarith
        _ ≤ C_L * ((1 + |s| + 4 / c_J) * Real.exp ((c_J / 4) * |s|) * Real.exp ((c_J / 2) * |u|)) :=
            mul_le_mul_of_nonneg_left ha1 hCL_pos.le
        _ = _ := by ring
    have h2 : ‖lszKernelL z (comegaPlus m P k') (comegaMinus m P k') (s' - v)‖ ≤
        (C_L * (1 + |s'| + 4 / c_J) * Real.exp ((c_J / 4) * |s'|)) * Real.exp ((c_J / 2) * |v|) := by
      have hb2 := hL_bound z _ _ (s' - v) hz_δ h2p h2m
      have ha2 := kernel_growth_absorb hcJ s' v
      calc _ ≤ C_L * ((1 + |s' - v|) * Real.exp ((c_J / 4) * |s' - v|)) := by linarith
        _ ≤ C_L * ((1 + |s'| + 4 / c_J) * Real.exp ((c_J / 4) * |s'|) * Real.exp ((c_J / 2) * |v|)) :=
            mul_le_mul_of_nonneg_left ha2 hCL_pos.le
        _ = _ := by ring
    dsimp only [G]; rw [norm_mul]
    calc _ ≤ ((C_L * (1 + |s| + 4 / c_J) * Real.exp ((c_J / 4) * |s|)) * Real.exp ((c_J / 2) * |u|)) *
          ((C_L * (1 + |s'| + 4 / c_J) * Real.exp ((c_J / 4) * |s'|)) * Real.exp ((c_J / 2) * |v|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = M_L * (Real.exp ((c_J / 2) * |u|) * Real.exp ((c_J / 2) * |v|)) := by dsimp [M_L]; ring
      _ = M_L * Real.exp ((c_J / 2) * (|u| + |v|)) := by rw [← Real.exp_add]; congr 2; ring
  have hG_holo : ∀ P : Vec2, norm2 P < r_k → ∀ u v : ℝ,
      DifferentiableOn ℂ (G P u v) (ball (2 * m : ℂ) r_disk) := by
    intro P hP u v
    obtain ⟨h1p, h1m⟩ := hcomega P k hP hk
    obtain ⟨h2p, h2m⟩ := hcomega P k' hP hk'
    have hsub : ∀ (ω₁ ω₂ : ℂ), ‖ω₁ - (m : ℂ)‖ < δ → ‖ω₂ - (m : ℂ)‖ < δ →
        ball (2 * m : ℂ) r_disk ⊆ { z : ℂ | z ≠ -(ω₁ + ω₂) } := by
      intro ω₁ ω₂ hω₁ hω₂ z hz hneg
      have hz_δ : ‖z - (2 * m : ℂ)‖ < δ := lt_of_lt_of_le (by rwa [mem_ball, Complex.dist_eq] at hz) (min_le_right _ _)
      have hre_z : |z.re - 2 * m| < δ := by
        simpa [Complex.sub_re] using lt_of_le_of_lt (Complex.abs_re_le_norm (z - (2 * m : ℂ))) hz_δ
      have hre_1 : |ω₁.re - m| < δ := by
        simpa [Complex.sub_re] using lt_of_le_of_lt (Complex.abs_re_le_norm (ω₁ - (m : ℂ))) hω₁
      have hre_2 : |ω₂.re - m| < δ := by
        simpa [Complex.sub_re] using lt_of_le_of_lt (Complex.abs_re_le_norm (ω₂ - (m : ℂ))) hω₂
      have hsum_re : (z + ω₁ + ω₂).re = 0 := by rw [hneg]; simp
      simp only [Complex.add_re] at hsum_re
      linarith [(abs_lt.mp hre_z).1, (abs_lt.mp hre_1).1, (abs_lt.mp hre_2).1, hδ_le_m4]
    exact ((sec6_lsz_kernel_holo_and_bound.1 _ _ (s - u)).mono (hsub _ _ h1p h1m)).mul
      ((sec6_lsz_kernel_holo_and_bound.1 _ _ (s' - v)).mono (hsub _ _ h2p h2m))
  have hφG_bound : ∀ P : Vec2, ∀ u v : ℝ, ∀ z ∈ ball (2 * m : ℂ) r_disk,
      ‖φ P * G P u v z‖ ≤ M_φ * M_L * Real.exp ((c_J / 2) * (|u| + |v|)) := by
    intro P u v z hz
    by_cases hP : norm2 P < r_k
    · rw [norm_mul]
      calc ‖φ P‖ * ‖G P u v z‖ ≤ M_φ * (M_L * Real.exp ((c_J / 2) * (|u| + |v|))) :=
            mul_le_mul (hφ_bd P) (hG_bound P hP u v z hz) (norm_nonneg _) hMφ
        _ = M_φ * M_L * Real.exp ((c_J / 2) * (|u| + |v|)) := by ring
    · rw [hφ_supp P hP, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg hMφ hML_pos.le) (Real.exp_pos _).le
  have hG_meas : Measurable (fun t : ℂ × Vec2 × ℝ × ℝ => G t.2.1 t.2.2.1 t.2.2.2 t.1) := by
    have hcp : ∀ l : CVec2, Measurable (fun P : Vec2 => comegaPlus m P l) := fun l => by
      unfold comegaPlus cdot2; exact (measurable_cpow_const_aux _).comp (by fun_prop)
    have hcm : ∀ l : CVec2, Measurable (fun P : Vec2 => comegaMinus m P l) := fun l => by
      unfold comegaMinus cdot2; exact (measurable_cpow_const_aux _).comp (by fun_prop)
    exact (measurable_lszKernelL.comp (measurable_fst.prodMk
      (((hcp k).comp (measurable_fst.comp measurable_snd)).prodMk
        (((hcm k).comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_const.sub (measurable_fst.comp (measurable_snd.comp measurable_snd))))))).mul
      (measurable_lszKernelL.comp (measurable_fst.prodMk
        (((hcp k').comp (measurable_fst.comp measurable_snd)).prodMk
          (((hcm k').comp (measurable_fst.comp measurable_snd)).prodMk
            (measurable_const.sub (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))
  have hint_exp_uv : Integrable (fun uv : ℝ × ℝ => Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|))) := by
    have h1 : Integrable (fun u : ℝ => Real.exp (-(c_J / 2) * |u|)) := by
      have hα : 0 < c_J / 2 := by positivity
      have hIoi : IntegrableOn (fun u : ℝ => Real.exp (-(c_J / 2) * |u|)) (Ioi (0 : ℝ)) := by
        let F : ℝ → ℝ := fun a => -Real.exp (-(c_J / 2) * a) / (c_J / 2)
        have hd : ∀ a ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-(c_J / 2) * a)) a := by
          intro a _
          have h0 : HasDerivAt (fun t : ℝ => -(c_J / 2) * t) (-(c_J / 2)) a := by
            simpa using (hasDerivAt_id a).const_mul (-(c_J / 2))
          convert (h0.exp.neg).div_const (c_J / 2) using 1; field_simp [ne_of_gt hα]
        have ht : Tendsto F atTop (nhds 0) := by
          simpa [F] using ((Real.tendsto_exp_atBot.comp
            (Tendsto.const_mul_atTop_of_neg (show -(c_J / 2) < 0 by linarith) tendsto_id)).neg).div_const (c_J / 2)
        exact (integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => (Real.exp_pos _).le) ht).congr_fun
          (fun u hu => by dsimp only; rw [abs_of_pos hu]) measurableSet_Ioi
      have hIic : IntegrableOn (fun u : ℝ => Real.exp (-(c_J / 2) * |u|)) (Iic (0 : ℝ)) := by
        have h1 := hIoi.comp_neg
        have hset : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
        rw [hset] at h1
        exact (integrableOn_Iic_iff_integrableOn_Iio).mpr
          (h1.congr_fun (fun u _ => by dsimp only; rw [abs_neg]) measurableSet_Iio)
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi
    exact (h1.mul_prod h1).congr (Eventually.of_forall fun uv => by dsimp only; rw [← Real.exp_add]; congr 1; ring)
  let I_uv : ℝ := ∫ uv : ℝ × ℝ, Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|))
  let S_B1 : Set (ℝ × Vec2) := Icc (2 * m) B₁ ×ˢ (univ : Set Vec2)
  let S_tail : Set (ℝ × Vec2) := Ioc B₁ B ×ˢ (univ : Set Vec2)
  let S_B : Set (ℝ × Vec2) := Icc (2 * m) B ×ˢ (univ : Set Vec2)
  have hSB1_meas : MeasurableSet S_B1 := measurableSet_Icc.prod MeasurableSet.univ
  have hStail_meas : MeasurableSet S_tail := measurableSet_Ioc.prod MeasurableSet.univ
  have hS_B1_sub_B : S_B1 ⊆ S_B := Set.prod_mono (Icc_subset_Icc_right hB₁_le) Subset.rfl
  have hS_tail_sub_B : S_tail ⊆ S_B :=
    Set.prod_mono (fun x hx => ⟨le_trans hB₁_gt.le hx.1.le, hx.2⟩) Subset.rfl
  have hν_tv_B1 : ∀ u v : ℝ, ∫ q in S_B1, ‖ν_J q u v k k'‖ ∂μ_S ≤ C_J * Real.exp (-c_J * (|u| + |v|)) :=
    fun u v => le_trans (setIntegral_mono_set (hν_int k k' hk_r0 hk'_r0 u v).norm
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ h => hS_B1_sub_B h))
      (hν_tv k k' hk_r0 hk'_r0 u v)
  have hν_tv_tail : ∀ u v : ℝ, ∫ q in S_tail, ‖ν_J q u v k k'‖ ∂μ_S ≤ C_J * Real.exp (-c_J * (|u| + |v|)) :=
    fun u v => le_trans (setIntegral_mono_set (hν_int k k' hk_r0 hk'_r0 u v).norm
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ h => hS_tail_sub_B h))
      (hν_tv k k' hk_r0 hk'_r0 u v)
  have hcm_R1_in : ∀ θ : ℝ, circleMap (2 * m : ℂ) R₁ θ ∈ ball (2 * m : ℂ) r_disk := fun θ => by
    rw [mem_ball]; have := mem_sphere.mp (circleMap_mem_sphere (2 * m : ℂ) hR₁_pos.le θ); linarith
  have hcm_Rtail_in : ∀ θ : ℝ, circleMap (2 * m : ℂ) R_tail θ ∈ ball (2 * m : ℂ) r_disk := fun θ => by
    rw [mem_ball]; have := mem_sphere.mp (circleMap_mem_sphere (2 * m : ℂ) hR_tail_pos.le θ); linarith
  have hdist_sph : ∀ (R_s R_in : ℝ), 0 < R_s → R_in < R_s →
      ∀ (θ : ℝ) (v : ℂ), ‖v - (2 * m : ℂ)‖ ≤ R_in → R_s - R_in ≤ ‖circleMap (2 * m : ℂ) R_s θ - v‖ := by
    intro R_s R_in hRs _ θ v hv
    have h1 : ‖circleMap (2 * m : ℂ) R_s θ - (2 * m : ℂ)‖ = R_s := by
      have := mem_sphere.mp (circleMap_mem_sphere (2 * m : ℂ) hRs.le θ); rwa [Complex.dist_eq] at this
    have htri : ‖circleMap (2 * m : ℂ) R_s θ - (2 * m : ℂ)‖ ≤
        ‖circleMap (2 * m : ℂ) R_s θ - v‖ + ‖v - (2 * m : ℂ)‖ := by
      calc _ = ‖(circleMap (2 * m : ℂ) R_s θ - v) + (v - (2 * m : ℂ))‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    linarith
  have hq1_R0 : ∀ q ∈ S_B1, ‖(q.1 : ℂ) - (2 * m : ℂ)‖ ≤ R₀ := by
    intro q hq
    have h1 : (q.1 : ℂ) - (2 * m : ℂ) = ((q.1 - 2 * m : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hq.1.1])]
    linarith [hq.1.2]
  have htail_sep : ∀ w ∈ closedBall (2 * m : ℂ) R_tail, ∀ q ∈ S_tail,
      (B₁ - 2 * m) - R_tail ≤ ‖(q.1 : ℂ) - w‖ := by
    intro w hw q hq
    have hw_le : ‖w - (2 * m : ℂ)‖ ≤ R_tail := by rwa [mem_closedBall, Complex.dist_eq] at hw
    have hw_re : w.re - 2 * m ≤ R_tail :=
      (abs_le.mp (le_trans (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - (2 * m : ℂ))) hw_le)).2
    have hre : (B₁ - 2 * m) - R_tail ≤ ((q.1 : ℂ) - w).re := by
      simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hq.1.1]
    exact le_trans hre (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  -- (A) Holomorphy of `H_R` via `differentiableOn_tv_doubleIntegral`
  let H_R : ℂ → ℂ := fun z =>
    ∫ uv : ℝ × ℝ, ∫ P : Vec2, φ P * G P uv.1 uv.2 z * R_J z P uv.1 uv.2 k k' ∂μ_R
  have hHR_diff : DifferentiableOn ℂ H_R (ball (2 * m : ℂ) r') := by
    refine differentiableOn_tv_doubleIntegral μ_R hr'_pos hr'_lt_R₁ hR₁_lt_disk
      (mul_nonneg (mul_nonneg hMφ hML_pos.le) hCJ.le) (α := c_J / 2) (by positivity)
      (fun z uv P => φ P * G P uv.1 uv.2 z * R_J z P uv.1 uv.2 k k')
      (fun uv P => by
        by_cases hP : norm2 P < r_k
        · exact ((differentiableOn_const (φ P)).mul (hG_holo P hP uv.1 uv.2)).mul
            ((hR_holo k k' hk_r0 hk'_r0 P uv.1 uv.2).mono (ball_subset_ball (min_le_left _ _)))
        · simp only [hφ_supp P hP, zero_mul]; exact differentiableOn_const 0)
      (by
        have hcm : Measurable (fun θ : ℝ => circleMap (2 * m : ℂ) R₁ θ) := (continuous_circleMap _ _).measurable
        exact ((hφ_meas.comp (measurable_snd.comp measurable_snd)).mul
          (hG_meas.comp ((hcm.comp measurable_fst).prodMk ((measurable_snd.comp measurable_snd).prodMk
            ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
              (measurable_snd.comp (measurable_fst.comp measurable_snd))))))).mul
          ((hR_meas k k' hk_r0 hk'_r0).comp ((hcm.comp measurable_fst).prodMk ((measurable_snd.comp measurable_snd).prodMk
            ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
              (measurable_snd.comp (measurable_fst.comp measurable_snd)))))))
      (fun θ uv => by
        have hb := hcm_R1_in θ
        have hbr0 : circleMap (2 * m : ℂ) R₁ θ ∈ ball (2 * m : ℂ) r₀ := ball_subset_ball (min_le_left _ _) hb
        refine ((hR_int k k' hk_r0 hk'_r0 _ hbr0 uv.1 uv.2).norm.const_mul
          (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)))).mono' ?_ (Eventually.of_forall fun P => ?_)
        · exact ((hφ_meas.mul (hG_meas.comp (measurable_const.prodMk (measurable_id.prodMk (measurable_const.prodMk measurable_const))))).mul
            ((hR_meas k k' hk_r0 hk'_r0).comp (measurable_const.prodMk (measurable_id.prodMk (measurable_const.prodMk measurable_const))))).aestronglyMeasurable
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hφG_bound P uv.1 uv.2 _ hb) (norm_nonneg _))
      (fun θ uv => by
        have hb := hcm_R1_in θ
        have hbr0 : circleMap (2 * m : ℂ) R₁ θ ∈ ball (2 * m : ℂ) r₀ := ball_subset_ball (min_le_left _ _) hb
        have hintP : Integrable (fun P : Vec2 =>
            ‖φ P * G P uv.1 uv.2 (circleMap (2 * m : ℂ) R₁ θ) * R_J (circleMap (2 * m : ℂ) R₁ θ) P uv.1 uv.2 k k'‖) μ_R := by
          refine ((hR_int k k' hk_r0 hk'_r0 _ hbr0 uv.1 uv.2).norm.const_mul
            (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)))).mono' ?_ (Eventually.of_forall fun P => ?_)
          · exact ((hφ_meas.mul (hG_meas.comp (measurable_const.prodMk (measurable_id.prodMk (measurable_const.prodMk measurable_const))))).mul
              ((hR_meas k k' hk_r0 hk'_r0).comp (measurable_const.prodMk (measurable_id.prodMk (measurable_const.prodMk measurable_const))))).norm.aestronglyMeasurable
          · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
            exact mul_le_mul_of_nonneg_right (hφG_bound P uv.1 uv.2 _ hb) (norm_nonneg _)
        calc _ ≤ ∫ P : Vec2, (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|))) *
                ‖R_J (circleMap (2 * m : ℂ) R₁ θ) P uv.1 uv.2 k k'‖ ∂μ_R :=
              integral_mono hintP ((hR_int k k' hk_r0 hk'_r0 _ hbr0 uv.1 uv.2).norm.const_mul _)
                (fun P => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hφG_bound P uv.1 uv.2 _ hb) (norm_nonneg _))
          _ = M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) *
                ∫ P : Vec2, ‖R_J (circleMap (2 * m : ℂ) R₁ θ) P uv.1 uv.2 k k'‖ ∂μ_R := integral_const_mul _ _
          _ ≤ M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * (C_J * Real.exp (-c_J * (|uv.1| + |uv.2|))) :=
              mul_le_mul_of_nonneg_left (hR_tv k k' hk_r0 hk'_r0 _ hbr0 uv.1 uv.2)
                (mul_nonneg (mul_nonneg hMφ hML_pos.le) (Real.exp_pos _).le)
          _ = M_φ * M_L * C_J * Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by
              have hex : Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * Real.exp (-c_J * (|uv.1| + |uv.2|)) =
                  Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by rw [← Real.exp_add]; congr 1; ring
              linear_combination (M_φ * M_L * C_J) * hex)
  -- (B) Holomorphy of `H_dslope` via `differentiableOn_circleIntegral_cauchy`
  let Φ_dslope : ℂ → ℂ := fun w =>
    ∫ uv : ℝ × ℝ, ∫ q in S_B1, φ q.2 * G q.2 uv.1 uv.2 w * ν_J q uv.1 uv.2 k k' / (w - (q.1 : ℂ)) ∂μ_S
  let H_dslope : ℂ → ℂ := fun z =>
    -((2 * Real.pi * Complex.I)⁻¹ • ∮ w in C((2 * m : ℂ), R₁), Φ_dslope w / (w - z))
  have hΦ_ci : CircleIntegrable Φ_dslope (2 * m : ℂ) R₁ := by
    unfold CircleIntegrable
    have hcm : Measurable (fun θ : ℝ => circleMap (2 * m : ℂ) R₁ θ) := (continuous_circleMap _ _).measurable
    have hΦ_meas : Measurable (fun θ : ℝ => Φ_dslope (circleMap (2 * m : ℂ) R₁ θ)) := by
      have hm : Measurable (fun t : (ℝ × (ℝ × ℝ)) × (ℝ × Vec2) =>
          φ t.2.2 * G t.2.2 t.1.2.1 t.1.2.2 (circleMap (2 * m : ℂ) R₁ t.1.1) *
            ν_J t.2 t.1.2.1 t.1.2.2 k k' / (circleMap (2 * m : ℂ) R₁ t.1.1 - (t.2.1 : ℂ))) :=
        (((hφ_meas.comp (measurable_snd.comp measurable_snd)).mul
          (hG_meas.comp ((hcm.comp (measurable_fst.comp measurable_fst)).prodMk
            ((measurable_snd.comp measurable_snd).prodMk
              ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
                (measurable_snd.comp (measurable_snd.comp measurable_fst))))))).mul
          ((hν_meas k k' hk_r0 hk'_r0).comp (measurable_snd.prodMk
            ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
              (measurable_snd.comp (measurable_snd.comp measurable_fst)))))).div
          ((hcm.comp (measurable_fst.comp measurable_fst)).sub
            (Complex.continuous_ofReal.measurable.comp (measurable_fst.comp measurable_snd)))
      exact hm.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable
    refine (intervalIntegrable_const (c := M_φ * M_L * C_J / (R₁ - R₀) * I_uv)).mono_fun'
      hΦ_meas.aestronglyMeasurable (Eventually.of_forall fun θ => ?_)
    dsimp only [Φ_dslope]
    have hb := hcm_R1_in θ
    have hpt_uv : ∀ uv : ℝ × ℝ,
        ‖∫ q in S_B1, φ q.2 * G q.2 uv.1 uv.2 (circleMap (2 * m : ℂ) R₁ θ) *
            ν_J q uv.1 uv.2 k k' / (circleMap (2 * m : ℂ) R₁ θ - (q.1 : ℂ)) ∂μ_S‖ ≤
        M_φ * M_L * C_J / (R₁ - R₀) * Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by
      intro uv
      have hν_B1 := (hν_int k k' hk_r0 hk'_r0 uv.1 uv.2).mono_set hS_B1_sub_B
      have hpt_q : ∀ q ∈ S_B1,
          ‖φ q.2 * G q.2 uv.1 uv.2 (circleMap (2 * m : ℂ) R₁ θ) * ν_J q uv.1 uv.2 k k' /
            (circleMap (2 * m : ℂ) R₁ θ - (q.1 : ℂ))‖ ≤
          (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / (R₁ - R₀)) * ‖ν_J q uv.1 uv.2 k k'‖ := by
        intro q hq
        rw [norm_div, norm_mul]
        have h1 := hφG_bound q.2 uv.1 uv.2 _ hb
        have h2 := hdist_sph R₁ R₀ hR₁_pos hR₀_lt_R₁ θ (q.1 : ℂ) (hq1_R0 q hq)
        have hnn : 0 ≤ M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * ‖ν_J q uv.1 uv.2 k k'‖ :=
          mul_nonneg (mul_nonneg (mul_nonneg hMφ hML_pos.le) (Real.exp_pos _).le) (norm_nonneg _)
        have h3 := div_le_div₀ hnn (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hgap h2
        linarith [show M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * ‖ν_J q uv.1 uv.2 k k'‖ / (R₁ - R₀) =
          (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / (R₁ - R₀)) * ‖ν_J q uv.1 uv.2 k k'‖ by ring]
      have hintq : IntegrableOn (fun q : ℝ × Vec2 =>
          φ q.2 * G q.2 uv.1 uv.2 (circleMap (2 * m : ℂ) R₁ θ) * ν_J q uv.1 uv.2 k k' /
            (circleMap (2 * m : ℂ) R₁ θ - (q.1 : ℂ))) S_B1 μ_S := by
        refine (hν_B1.norm.const_mul (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / (R₁ - R₀))).mono' ?_ ?_
        · exact ((((hφ_meas.comp measurable_snd).mul
            (hG_meas.comp (measurable_const.prodMk (measurable_snd.prodMk (measurable_const.prodMk measurable_const))))).mul
            ((hν_meas k k' hk_r0 hk'_r0).comp (measurable_id.prodMk (measurable_const.prodMk measurable_const)))).div
            (measurable_const.sub (Complex.continuous_ofReal.measurable.comp measurable_fst))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem hSB1_meas] with q hq; exact hpt_q q hq
      calc _ ≤ ∫ q in S_B1, ‖φ q.2 * G q.2 uv.1 uv.2 (circleMap (2 * m : ℂ) R₁ θ) * ν_J q uv.1 uv.2 k k' /
              (circleMap (2 * m : ℂ) R₁ θ - (q.1 : ℂ))‖ ∂μ_S := norm_integral_le_integral_norm _
        _ ≤ ∫ q in S_B1, (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / (R₁ - R₀)) *
              ‖ν_J q uv.1 uv.2 k k'‖ ∂μ_S := setIntegral_mono_on hintq.norm (hν_B1.norm.const_mul _) hSB1_meas hpt_q
        _ = (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / (R₁ - R₀)) *
              ∫ q in S_B1, ‖ν_J q uv.1 uv.2 k k'‖ ∂μ_S := integral_const_mul _ _
        _ ≤ (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / (R₁ - R₀)) *
              (C_J * Real.exp (-c_J * (|uv.1| + |uv.2|))) :=
            mul_le_mul_of_nonneg_left (hν_tv_B1 uv.1 uv.2)
              (div_nonneg (mul_nonneg (mul_nonneg hMφ hML_pos.le) (Real.exp_pos _).le) hgap.le)
        _ = M_φ * M_L * C_J / (R₁ - R₀) * Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by
            have hex : Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * Real.exp (-c_J * (|uv.1| + |uv.2|)) =
                Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by rw [← Real.exp_add]; congr 1; ring
            calc _ = (M_φ * M_L * C_J / (R₁ - R₀)) *
                    (Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * Real.exp (-c_J * (|uv.1| + |uv.2|))) := by ring
              _ = _ := by rw [hex]
    have hmeas_uv : AEStronglyMeasurable (fun uv : ℝ × ℝ =>
        ∫ q in S_B1, φ q.2 * G q.2 uv.1 uv.2 (circleMap (2 * m : ℂ) R₁ θ) * ν_J q uv.1 uv.2 k k' /
          (circleMap (2 * m : ℂ) R₁ θ - (q.1 : ℂ)) ∂μ_S) volume := by
      have hm : Measurable (fun t : (ℝ × ℝ) × (ℝ × Vec2) =>
          φ t.2.2 * G t.2.2 t.1.1 t.1.2 (circleMap (2 * m : ℂ) R₁ θ) * ν_J t.2 t.1.1 t.1.2 k k' /
            (circleMap (2 * m : ℂ) R₁ θ - (t.2.1 : ℂ))) :=
        (((hφ_meas.comp (measurable_snd.comp measurable_snd)).mul
          (hG_meas.comp (measurable_const.prodMk ((measurable_snd.comp measurable_snd).prodMk
            ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)))))).mul
          ((hν_meas k k' hk_r0 hk'_r0).comp (measurable_snd.prodMk
            ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))))).div
          (measurable_const.sub (Complex.continuous_ofReal.measurable.comp (measurable_fst.comp measurable_snd)))
      exact hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    have hint_uv := (hint_exp_uv.const_mul (M_φ * M_L * C_J / (R₁ - R₀))).mono' hmeas_uv (Eventually.of_forall hpt_uv)
    calc _ ≤ ∫ uv : ℝ × ℝ, ‖∫ q in S_B1, φ q.2 * G q.2 uv.1 uv.2 (circleMap (2 * m : ℂ) R₁ θ) *
            ν_J q uv.1 uv.2 k k' / (circleMap (2 * m : ℂ) R₁ θ - (q.1 : ℂ)) ∂μ_S‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ uv : ℝ × ℝ, M_φ * M_L * C_J / (R₁ - R₀) * Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) :=
          integral_mono hint_uv.norm (hint_exp_uv.const_mul _) hpt_uv
      _ = M_φ * M_L * C_J / (R₁ - R₀) * I_uv := integral_const_mul _ _
  have hHdslope_diff : DifferentiableOn ℂ H_dslope (ball (2 * m : ℂ) r') :=
    ((differentiableOn_circleIntegral_cauchy hR₁_pos hΦ_ci).neg).mono (ball_subset_ball hr'_lt_R₁.le)
  -- (C) Holomorphy of `H_tail` via `differentiableOn_tv_doubleIntegral` on `μ_S.restrict S_tail`
  let H_tail : ℂ → ℂ := fun z =>
    ∫ uv : ℝ × ℝ, ∫ q in S_tail, φ q.2 * G q.2 uv.1 uv.2 z * ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z) ∂μ_S
  have hHtail_diff : DifferentiableOn ℂ H_tail (ball (2 * m : ℂ) r') := by
    have hHtail_eq_ind : H_tail = fun z =>
        ∫ uv : ℝ × ℝ, ∫ q : ℝ × Vec2,
          (if q ∈ S_tail then φ q.2 * G q.2 uv.1 uv.2 z * ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z) else 0)
          ∂(μ_S.restrict S_tail) := by
      ext z; dsimp only [H_tail]
      refine integral_congr_ae (Eventually.of_forall fun uv => ?_)
      exact (setIntegral_congr_fun hStail_meas (fun q hq => by simp [hq])).symm
    rw [hHtail_eq_ind]
    refine differentiableOn_tv_doubleIntegral (μ_S.restrict S_tail) hr'_pos hr'_lt_Rtail
      (lt_min hRtail_lt_disk hRtail_lt_B1)
      (div_nonneg (mul_nonneg (mul_nonneg hMφ hML_pos.le) hCJ.le) hgap_tail.le) (α := c_J / 2) (by positivity)
      (fun z uv q => if q ∈ S_tail then φ q.2 * G q.2 uv.1 uv.2 z * ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z) else 0)
      (fun uv q => by
        by_cases hq : q ∈ S_tail
        · simp only [hq, ↓reduceIte]
          by_cases hP : norm2 q.2 < r_k
          · refine (((differentiableOn_const (φ q.2)).mul
              ((hG_holo q.2 hP uv.1 uv.2).mono (ball_subset_ball (min_le_left _ _)))).mul
              (differentiableOn_const _)).div ((differentiableOn_const _).sub differentiableOn_id) (fun w hw h0 => ?_)
            have hw_lt : ‖w - (2 * m : ℂ)‖ < B₁ - 2 * m :=
              lt_of_lt_of_le (by rwa [mem_ball, Complex.dist_eq] at hw) (min_le_right _ _)
            have hw_re : w.re - 2 * m < B₁ - 2 * m :=
              (abs_lt.mp (lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - (2 * m : ℂ))) hw_lt)).2
            have heq : (q.1 : ℂ) = w := sub_eq_zero.mp h0
            have hre := congrArg Complex.re heq
            simp only [Complex.ofReal_re] at hre
            linarith [hq.1.1]
          · simp only [hφ_supp q.2 hP, zero_mul, zero_div]; exact differentiableOn_const 0
        · simp only [hq, ↓reduceIte]; exact differentiableOn_const 0)
      (by
        have hcm : Measurable (fun θ : ℝ => circleMap (2 * m : ℂ) R_tail θ) := (continuous_circleMap _ _).measurable
        refine Measurable.ite (hStail_meas.preimage (measurable_snd.comp measurable_snd)) ?_ measurable_const
        exact (((hφ_meas.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).mul
          (hG_meas.comp ((hcm.comp measurable_fst).prodMk ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
            ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
              (measurable_snd.comp (measurable_fst.comp measurable_snd))))))).mul
          ((hν_meas k k' hk_r0 hk'_r0).comp ((measurable_snd.comp measurable_snd).prodMk
            ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
              (measurable_snd.comp (measurable_fst.comp measurable_snd)))))).div
          ((Complex.continuous_ofReal.measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).sub
            (hcm.comp measurable_fst)))
      (fun θ uv => by
        have hb := hcm_Rtail_in θ
        have hcl : circleMap (2 * m : ℂ) R_tail θ ∈ closedBall (2 * m : ℂ) R_tail :=
          sphere_subset_closedBall (circleMap_mem_sphere _ hR_tail_pos.le θ)
        have hν_t := (hν_int k k' hk_r0 hk'_r0 uv.1 uv.2).mono_set hS_tail_sub_B
        refine (hν_t.norm.const_mul (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / ((B₁ - 2 * m) - R_tail))).mono' ?_ ?_
        · exact (Measurable.ite hStail_meas ((((hφ_meas.comp measurable_snd).mul
            (hG_meas.comp (measurable_const.prodMk (measurable_snd.prodMk (measurable_const.prodMk measurable_const))))).mul
            ((hν_meas k k' hk_r0 hk'_r0).comp (measurable_id.prodMk (measurable_const.prodMk measurable_const)))).div
            ((Complex.continuous_ofReal.measurable.comp measurable_fst).sub measurable_const)) measurable_const).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem hStail_meas] with q hq
          simp only [hq, ↓reduceIte]; rw [norm_div, norm_mul]
          have h1 := hφG_bound q.2 uv.1 uv.2 _ hb
          have h2 := htail_sep _ hcl q hq
          have hnn : 0 ≤ M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * ‖ν_J q uv.1 uv.2 k k'‖ :=
            mul_nonneg (mul_nonneg (mul_nonneg hMφ hML_pos.le) (Real.exp_pos _).le) (norm_nonneg _)
          have h3 := div_le_div₀ hnn (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hgap_tail h2
          linarith [show M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * ‖ν_J q uv.1 uv.2 k k'‖ /
              ((B₁ - 2 * m) - R_tail) =
              (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / ((B₁ - 2 * m) - R_tail)) *
              ‖ν_J q uv.1 uv.2 k k'‖ by ring])
      (fun θ uv => by
        have hb := hcm_Rtail_in θ
        have hcl : circleMap (2 * m : ℂ) R_tail θ ∈ closedBall (2 * m : ℂ) R_tail :=
          sphere_subset_closedBall (circleMap_mem_sphere _ hR_tail_pos.le θ)
        have hν_t := (hν_int k k' hk_r0 hk'_r0 uv.1 uv.2).mono_set hS_tail_sub_B
        have hpt_q : ∀ q ∈ S_tail,
            ‖if q ∈ S_tail then φ q.2 * G q.2 uv.1 uv.2 (circleMap (2 * m : ℂ) R_tail θ) *
              ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - circleMap (2 * m : ℂ) R_tail θ) else 0‖ ≤
            (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / ((B₁ - 2 * m) - R_tail)) *
              ‖ν_J q uv.1 uv.2 k k'‖ := by
          intro q hq
          simp only [hq, ↓reduceIte]; rw [norm_div, norm_mul]
          have h1 := hφG_bound q.2 uv.1 uv.2 _ hb
          have h2 := htail_sep _ hcl q hq
          have hnn : 0 ≤ M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * ‖ν_J q uv.1 uv.2 k k'‖ :=
            mul_nonneg (mul_nonneg (mul_nonneg hMφ hML_pos.le) (Real.exp_pos _).le) (norm_nonneg _)
          have h3 := div_le_div₀ hnn (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hgap_tail h2
          linarith [show M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * ‖ν_J q uv.1 uv.2 k k'‖ /
              ((B₁ - 2 * m) - R_tail) =
              (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / ((B₁ - 2 * m) - R_tail)) *
              ‖ν_J q uv.1 uv.2 k k'‖ by ring]
        have hintq : IntegrableOn (fun q : ℝ × Vec2 =>
            ‖if q ∈ S_tail then φ q.2 * G q.2 uv.1 uv.2 (circleMap (2 * m : ℂ) R_tail θ) *
              ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - circleMap (2 * m : ℂ) R_tail θ) else 0‖) S_tail μ_S := by
          refine (hν_t.norm.const_mul (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / ((B₁ - 2 * m) - R_tail))).mono' ?_ ?_
          · exact (Measurable.ite hStail_meas ((((hφ_meas.comp measurable_snd).mul
              (hG_meas.comp (measurable_const.prodMk (measurable_snd.prodMk (measurable_const.prodMk measurable_const))))).mul
              ((hν_meas k k' hk_r0 hk'_r0).comp (measurable_id.prodMk (measurable_const.prodMk measurable_const)))).div
              ((Complex.continuous_ofReal.measurable.comp measurable_fst).sub measurable_const)) measurable_const).norm.aestronglyMeasurable
          · filter_upwards [ae_restrict_mem hStail_meas] with q hq
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_q q hq
        calc _ ≤ ∫ q in S_tail, (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / ((B₁ - 2 * m) - R_tail)) *
                ‖ν_J q uv.1 uv.2 k k'‖ ∂μ_S := setIntegral_mono_on hintq (hν_t.norm.const_mul _) hStail_meas hpt_q
          _ = (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / ((B₁ - 2 * m) - R_tail)) *
                ∫ q in S_tail, ‖ν_J q uv.1 uv.2 k k'‖ ∂μ_S := integral_const_mul _ _
          _ ≤ (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / ((B₁ - 2 * m) - R_tail)) *
                (C_J * Real.exp (-c_J * (|uv.1| + |uv.2|))) :=
              mul_le_mul_of_nonneg_left (hν_tv_tail uv.1 uv.2)
                (div_nonneg (mul_nonneg (mul_nonneg hMφ hML_pos.le) (Real.exp_pos _).le) hgap_tail.le)
          _ = M_φ * M_L * C_J / ((B₁ - 2 * m) - R_tail) * Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by
              have hex : Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * Real.exp (-c_J * (|uv.1| + |uv.2|)) =
                  Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by rw [← Real.exp_add]; congr 1; ring
              calc _ = (M_φ * M_L * C_J / ((B₁ - 2 * m) - R_tail)) *
                      (Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * Real.exp (-c_J * (|uv.1| + |uv.2|))) := by ring
                _ = _ := by rw [hex])
  -- (D) Spectral density `ρ` and its integrability on `S_B1`
  let ρ : ℝ × Vec2 → ℂ := fun q => φ q.2 * ∫ uv : ℝ × ℝ, G q.2 uv.1 uv.2 (q.1 : ℂ) * ν_J q uv.1 uv.2 k k'
  have hρ_joint : Integrable (fun t : (ℝ × ℝ) × (ℝ × Vec2) =>
      φ t.2.2 * G t.2.2 t.1.1 t.1.2 (t.2.1 : ℂ) * ν_J t.2 t.1.1 t.1.2 k k')
      (volume.prod (μ_S.restrict S_B1)) := by
    have hm : Measurable (fun t : (ℝ × ℝ) × (ℝ × Vec2) =>
        φ t.2.2 * G t.2.2 t.1.1 t.1.2 (t.2.1 : ℂ) * ν_J t.2 t.1.1 t.1.2 k k') :=
      ((hφ_meas.comp (measurable_snd.comp measurable_snd)).mul
        (hG_meas.comp ((Complex.continuous_ofReal.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_snd.comp measurable_snd).prodMk
            ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)))))).mul
        ((hν_meas k k' hk_r0 hk'_r0).comp (measurable_snd.prodMk
          ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))))
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun uv => ?_
      have hν_B1 := (hν_int k k' hk_r0 hk'_r0 uv.1 uv.2).mono_set hS_B1_sub_B
      refine (hν_B1.norm.const_mul (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)))).mono'
        (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hSB1_meas] with q hq
      have hq_ball : (q.1 : ℂ) ∈ ball (2 * m : ℂ) r_disk := by
        rw [mem_ball, Complex.dist_eq]; exact lt_of_le_of_lt (hq1_R0 q hq) (lt_trans hR₀_lt_R₁ hR₁_lt_disk)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hφG_bound q.2 uv.1 uv.2 _ hq_ball) (norm_nonneg _)
    · refine (hint_exp_uv.const_mul (M_φ * M_L * C_J)).mono'
        hm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable (Eventually.of_forall fun uv => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hν_B1 := (hν_int k k' hk_r0 hk'_r0 uv.1 uv.2).mono_set hS_B1_sub_B
      have hintq : IntegrableOn (fun q : ℝ × Vec2 =>
          ‖φ q.2 * G q.2 uv.1 uv.2 (q.1 : ℂ) * ν_J q uv.1 uv.2 k k'‖) S_B1 μ_S := by
        refine (hν_B1.norm.const_mul (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)))).mono'
          (hm.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hSB1_meas] with q hq
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
        have hq_ball : (q.1 : ℂ) ∈ ball (2 * m : ℂ) r_disk := by
          rw [mem_ball, Complex.dist_eq]; exact lt_of_le_of_lt (hq1_R0 q hq) (lt_trans hR₀_lt_R₁ hR₁_lt_disk)
        exact mul_le_mul_of_nonneg_right (hφG_bound q.2 uv.1 uv.2 _ hq_ball) (norm_nonneg _)
      calc _ ≤ ∫ q in S_B1, (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|))) * ‖ν_J q uv.1 uv.2 k k'‖ ∂μ_S :=
            setIntegral_mono_on hintq (hν_B1.norm.const_mul _) hSB1_meas (fun q hq => by
              rw [norm_mul]
              have hq_ball : (q.1 : ℂ) ∈ ball (2 * m : ℂ) r_disk := by
                rw [mem_ball, Complex.dist_eq]; exact lt_of_le_of_lt (hq1_R0 q hq) (lt_trans hR₀_lt_R₁ hR₁_lt_disk)
              exact mul_le_mul_of_nonneg_right (hφG_bound q.2 uv.1 uv.2 _ hq_ball) (norm_nonneg _))
        _ = M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * ∫ q in S_B1, ‖ν_J q uv.1 uv.2 k k'‖ ∂μ_S :=
            integral_const_mul _ _
        _ ≤ M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * (C_J * Real.exp (-c_J * (|uv.1| + |uv.2|))) :=
            mul_le_mul_of_nonneg_left (hν_tv_B1 uv.1 uv.2)
              (mul_nonneg (mul_nonneg hMφ hML_pos.le) (Real.exp_pos _).le)
        _ = M_φ * M_L * C_J * Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by
            have hex : Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * Real.exp (-c_J * (|uv.1| + |uv.2|)) =
                Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by rw [← Real.exp_add]; congr 1; ring
            linear_combination (M_φ * M_L * C_J) * hex
  have hρ_int : IntegrableOn ρ S_B1 μ_S := by
    have h1 := hρ_joint.integral_prod_right
    refine h1.congr (Eventually.of_forall fun q => ?_)
    dsimp only [ρ]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun uv => by dsimp only; ring)
  -- (E) Exact slit-disk splitting identity
  refine ⟨fun z => H_R z + H_dslope z + H_tail z, ρ,
    (hHR_diff.add hHdslope_diff).add hHtail_diff, hρ_int, fun z hz => ?_⟩
  have hz_ball : z ∈ ball (2 * m : ℂ) r' := by
    simpa [Complex.ofReal_mul] using hz.1
  have hz_disk : z ∈ ball (2 * m : ℂ) r_disk :=
    ball_subset_ball (lt_trans hr'_lt_R₁ hR₁_lt_disk).le hz_ball
  have hz_off : z.im ≠ 0 ∨ z.re < 2 * m := by
    by_cases him : z.im ≠ 0
    · exact Or.inl him
    · push Not at him; refine Or.inr ?_; by_contra hge; push Not at hge; exact hz.2 ⟨him, hge⟩
  have hsep_z_cut : ∃ cz > 0, ∀ q ∈ S_B, cz ≤ ‖(q.1 : ℂ) - z‖ := by
    rcases hz_off with him | hre
    · refine ⟨|z.im|, abs_pos.mpr him, fun q _ => ?_⟩
      simpa [Complex.sub_im] using Complex.abs_im_le_norm ((q.1 : ℂ) - z)
    · refine ⟨2 * m - z.re, by linarith, fun q hq => ?_⟩
      have h1 : 2 * m - z.re ≤ ((q.1 : ℂ) - z).re := by simp [Complex.sub_re]; linarith [hq.1.1]
      exact le_trans h1 (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  obtain ⟨cz, hcz_pos, hcz⟩ := hsep_z_cut
  have hSB_split : S_B = S_B1 ∪ S_tail := by
    dsimp only [S_B, S_B1, S_tail]; rw [← Set.union_prod, Icc_union_Ioc_eq_Icc hB₁_gt.le hB₁_le]
  have hSB_disj : Disjoint S_B1 S_tail := by
    rw [Set.disjoint_left]; intro q h1 h2; linarith [h1.1.2, h2.1.1]
  have hS_int_uv : ∀ (S_sub : Set (ℝ × Vec2)), S_sub ⊆ S_B → MeasurableSet S_sub →
      Integrable (fun t : (ℝ × ℝ) × (ℝ × Vec2) =>
        φ t.2.2 * G t.2.2 t.1.1 t.1.2 z * ν_J t.2 t.1.1 t.1.2 k k' / ((t.2.1 : ℂ) - z))
        (volume.prod (μ_S.restrict S_sub)) := by
    intro S_sub hsub hSm
    have hm : Measurable (fun t : (ℝ × ℝ) × (ℝ × Vec2) =>
        φ t.2.2 * G t.2.2 t.1.1 t.1.2 z * ν_J t.2 t.1.1 t.1.2 k k' / ((t.2.1 : ℂ) - z)) :=
      (((hφ_meas.comp (measurable_snd.comp measurable_snd)).mul
        (hG_meas.comp (measurable_const.prodMk ((measurable_snd.comp measurable_snd).prodMk
          ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)))))).mul
        ((hν_meas k k' hk_r0 hk'_r0).comp (measurable_snd.prodMk
          ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))))).div
        ((Complex.continuous_ofReal.measurable.comp (measurable_fst.comp measurable_snd)).sub measurable_const)
    have hpt_sub : ∀ (uv : ℝ × ℝ) (q : ℝ × Vec2), q ∈ S_sub →
        ‖φ q.2 * G q.2 uv.1 uv.2 z * ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z)‖ ≤
        (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / cz) * ‖ν_J q uv.1 uv.2 k k'‖ := by
      intro uv q hq
      rw [norm_div, norm_mul]
      have h1 := hφG_bound q.2 uv.1 uv.2 z hz_disk
      have hnn : 0 ≤ M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * ‖ν_J q uv.1 uv.2 k k'‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg hMφ hML_pos.le) (Real.exp_pos _).le) (norm_nonneg _)
      have h2 := div_le_div₀ hnn (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hcz_pos (hcz q (hsub hq))
      linarith [show M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * ‖ν_J q uv.1 uv.2 k k'‖ / cz =
        (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / cz) * ‖ν_J q uv.1 uv.2 k k'‖ by ring]
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun uv => ?_
      have hν_s := (hν_int k k' hk_r0 hk'_r0 uv.1 uv.2).mono_set hsub
      refine (hν_s.norm.const_mul (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / cz)).mono'
        (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hSm] with q hq; exact hpt_sub uv q hq
    · refine (hint_exp_uv.const_mul (M_φ * M_L * C_J / cz)).mono'
        hm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable (Eventually.of_forall fun uv => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hν_s := (hν_int k k' hk_r0 hk'_r0 uv.1 uv.2).mono_set hsub
      have htv_s : ∫ q in S_sub, ‖ν_J q uv.1 uv.2 k k'‖ ∂μ_S ≤ C_J * Real.exp (-c_J * (|uv.1| + |uv.2|)) :=
        le_trans (setIntegral_mono_set (hν_int k k' hk_r0 hk'_r0 uv.1 uv.2).norm
          (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ h => hsub h))
          (hν_tv k k' hk_r0 hk'_r0 uv.1 uv.2)
      have hintq : IntegrableOn (fun q : ℝ × Vec2 =>
          ‖φ q.2 * G q.2 uv.1 uv.2 z * ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z)‖) S_sub μ_S := by
        refine (hν_s.norm.const_mul (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / cz)).mono'
          (hm.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hSm] with q hq
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_sub uv q hq
      calc _ ≤ ∫ q in S_sub, (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / cz) * ‖ν_J q uv.1 uv.2 k k'‖ ∂μ_S :=
            setIntegral_mono_on hintq (hν_s.norm.const_mul _) hSm (hpt_sub uv)
        _ = (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / cz) * ∫ q in S_sub, ‖ν_J q uv.1 uv.2 k k'‖ ∂μ_S :=
            integral_const_mul _ _
        _ ≤ (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / cz) * (C_J * Real.exp (-c_J * (|uv.1| + |uv.2|))) :=
            mul_le_mul_of_nonneg_left htv_s
              (div_nonneg (mul_nonneg (mul_nonneg hMφ hML_pos.le) (Real.exp_pos _).le) hcz_pos.le)
        _ = M_φ * M_L * C_J / cz * Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by
            have hex : Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * Real.exp (-c_J * (|uv.1| + |uv.2|)) =
                Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by rw [← Real.exp_add]; congr 1; ring
            calc _ = (M_φ * M_L * C_J / cz) *
                    (Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * Real.exp (-c_J * (|uv.1| + |uv.2|))) := by ring
              _ = _ := by rw [hex]
  have hS_B1_int := hS_int_uv S_B1 hS_B1_sub_B hSB1_meas
  have hS_tail_int := hS_int_uv S_tail hS_tail_sub_B hStail_meas
  have hsplit_B :
      (∫ uv : ℝ × ℝ, ∫ q in S_B, φ q.2 * G q.2 uv.1 uv.2 z * ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z) ∂μ_S) =
      (∫ uv : ℝ × ℝ, ∫ q in S_B1, φ q.2 * G q.2 uv.1 uv.2 z * ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z) ∂μ_S) +
      H_tail z := by
    have hae : (fun uv : ℝ × ℝ => ∫ q in S_B, φ q.2 * G q.2 uv.1 uv.2 z * ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z) ∂μ_S) =ᵐ[volume]
        (fun uv : ℝ × ℝ =>
          (∫ q in S_B1, φ q.2 * G q.2 uv.1 uv.2 z * ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z) ∂μ_S) +
          (∫ q in S_tail, φ q.2 * G q.2 uv.1 uv.2 z * ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z) ∂μ_S)) := by
      filter_upwards [(integrable_prod_iff hS_B1_int.aestronglyMeasurable).mp hS_B1_int |>.1,
        (integrable_prod_iff hS_tail_int.aestronglyMeasurable).mp hS_tail_int |>.1] with uv hq1 hq2
      rw [hSB_split, setIntegral_union hSB_disj hStail_meas hq1 hq2]
    rw [integral_congr_ae hae, integral_add hS_B1_int.integral_prod_left hS_tail_int.integral_prod_left]
  -- Evaluate `H_dslope z` via Fubini on `(Ioc 0 (2π)) × ((ℝ × ℝ) × S_B1)`
  have hHdslope_eval :
      H_dslope z =
        (∫ uv : ℝ × ℝ, ∫ q in S_B1, φ q.2 * G q.2 uv.1 uv.2 z * ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z) ∂μ_S) -
        (∫ q in S_B1, ρ q / ((q.1 : ℂ) - z) ∂μ_S) := by
    have hz_R0 : ‖z - (2 * m : ℂ)‖ ≤ R₀ := by
      have hlt : dist z (2 * m : ℂ) < r' := mem_ball.mp hz_ball; rw [Complex.dist_eq] at hlt; linarith
    have hz_R1 : z ∈ ball (2 * m : ℂ) R₁ := ball_subset_ball hr'_lt_R₁.le hz_ball
    let K_d : ℝ → (ℝ × ℝ) × (ℝ × Vec2) → ℂ := fun θ t =>
      deriv (circleMap (2 * m : ℂ) R₁) θ •
        ((φ t.2.2 * G t.2.2 t.1.1 t.1.2 (circleMap (2 * m : ℂ) R₁ θ) * ν_J t.2 t.1.1 t.1.2 k k' /
          (circleMap (2 * m : ℂ) R₁ θ - (t.2.1 : ℂ))) / (circleMap (2 * m : ℂ) R₁ θ - z))
    have hKd_meas : Measurable (Function.uncurry K_d) := by
      have hcm : Measurable (fun θ : ℝ => circleMap (2 * m : ℂ) R₁ θ) := (continuous_circleMap _ _).measurable
      have hdcm : Measurable (deriv (circleMap (2 * m : ℂ) R₁)) := by
        have h : deriv (circleMap (2 * m : ℂ) R₁) = fun θ => circleMap 0 R₁ θ * Complex.I :=
          funext (deriv_circleMap _ _)
        rw [h]; exact ((continuous_circleMap _ _).mul continuous_const).measurable
      have hnum : Measurable (fun t : ℝ × (ℝ × ℝ) × (ℝ × Vec2) =>
          φ t.2.2.2 * G t.2.2.2 t.2.1.1 t.2.1.2 (circleMap (2 * m : ℂ) R₁ t.1) *
            ν_J t.2.2 t.2.1.1 t.2.1.2 k k' / (circleMap (2 * m : ℂ) R₁ t.1 - (t.2.2.1 : ℂ))) :=
        (((hφ_meas.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).mul
          (hG_meas.comp ((hcm.comp measurable_fst).prodMk
            ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
              ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
                (measurable_snd.comp (measurable_fst.comp measurable_snd))))))).mul
          ((hν_meas k k' hk_r0 hk'_r0).comp ((measurable_snd.comp measurable_snd).prodMk
            ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
              (measurable_snd.comp (measurable_fst.comp measurable_snd)))))).div
          ((hcm.comp measurable_fst).sub
            (Complex.continuous_ofReal.measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
      exact (hdcm.comp measurable_fst).smul (hnum.div ((hcm.comp measurable_fst).sub measurable_const))
    let C_d : ℝ := R₁ * M_φ * M_L / ((R₁ - R₀) ^ 2)
    have hCd_nn : 0 ≤ C_d := div_nonneg (mul_nonneg (mul_nonneg hR₁_pos.le hMφ) hML_pos.le) (sq_nonneg _)
    have hKd_pt : ∀ (θ : ℝ) (uv : ℝ × ℝ) (q : ℝ × Vec2), q ∈ S_B1 →
        ‖K_d θ (uv, q)‖ ≤ C_d * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * ‖ν_J q uv.1 uv.2 k k'‖ := by
      intro θ uv q hq
      dsimp only [K_d]
      rw [norm_smul, deriv_circleMap, norm_mul, Complex.norm_I, mul_one,
        norm_circleMap_zero, abs_of_pos hR₁_pos, norm_div, norm_div, norm_mul]
      have h1 := hφG_bound q.2 uv.1 uv.2 _ (hcm_R1_in θ)
      have h2 := hdist_sph R₁ R₀ hR₁_pos hR₀_lt_R₁ θ (q.1 : ℂ) (hq1_R0 q hq)
      have h3 := hdist_sph R₁ R₀ hR₁_pos hR₀_lt_R₁ θ z hz_R0
      have hnn1 : 0 ≤ M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * ‖ν_J q uv.1 uv.2 k k'‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg hMφ hML_pos.le) (Real.exp_pos _).le) (norm_nonneg _)
      have hnum := div_le_div₀ hnn1 (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hgap h2
      have hdiv := div_le_div₀ (div_nonneg hnn1 hgap.le) hnum hgap h3
      have hmul := mul_le_mul_of_nonneg_left hdiv hR₁_pos.le
      linarith [show R₁ * (M_φ * M_L * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * ‖ν_J q uv.1 uv.2 k k'‖ /
          (R₁ - R₀) / (R₁ - R₀)) = C_d * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * ‖ν_J q uv.1 uv.2 k k'‖ by
          dsimp [C_d]; field_simp [ne_of_gt hgap]]
    have hKd_uv_bound : ∀ θ uv,
        ∫ q in S_B1, ‖K_d θ (uv, q)‖ ∂μ_S ≤ C_d * C_J * Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by
      intro θ uv
      have hν_B1 := (hν_int k k' hk_r0 hk'_r0 uv.1 uv.2).mono_set hS_B1_sub_B
      have hintq : IntegrableOn (fun q : ℝ × Vec2 => ‖K_d θ (uv, q)‖) S_B1 μ_S := by
        refine (hν_B1.norm.const_mul (C_d * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)))).mono'
          (hKd_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).norm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hSB1_meas] with q hq
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hKd_pt θ uv q hq
      calc _ ≤ ∫ q in S_B1, (C_d * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|))) * ‖ν_J q uv.1 uv.2 k k'‖ ∂μ_S :=
            setIntegral_mono_on hintq (hν_B1.norm.const_mul _) hSB1_meas (fun q hq => hKd_pt θ uv q hq)
        _ = C_d * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * ∫ q in S_B1, ‖ν_J q uv.1 uv.2 k k'‖ ∂μ_S :=
            integral_const_mul _ _
        _ ≤ C_d * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * (C_J * Real.exp (-c_J * (|uv.1| + |uv.2|))) :=
            mul_le_mul_of_nonneg_left (hν_tv_B1 uv.1 uv.2) (mul_nonneg hCd_nn (Real.exp_pos _).le)
        _ = C_d * C_J * Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by
            have hex : Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * Real.exp (-c_J * (|uv.1| + |uv.2|)) =
                Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by rw [← Real.exp_add]; congr 1; ring
            linear_combination (C_d * C_J) * hex
    have hKd_inner : ∀ θ : ℝ, Integrable (K_d θ) (volume.prod (μ_S.restrict S_B1)) := by
      intro θ
      have hKdθ_meas : AEStronglyMeasurable (K_d θ) (volume.prod (μ_S.restrict S_B1)) :=
        (hKd_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      rw [integrable_prod_iff hKdθ_meas]
      constructor
      · refine Eventually.of_forall fun uv => ?_
        have hν_B1 := (hν_int k k' hk_r0 hk'_r0 uv.1 uv.2).mono_set hS_B1_sub_B
        refine (hν_B1.norm.const_mul (C_d * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)))).mono'
          (hKd_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hSB1_meas] with q hq; exact hKd_pt θ uv q hq
      · refine (hint_exp_uv.const_mul (C_d * C_J)).mono'
          (hKd_meas.comp (measurable_const.prodMk measurable_id)).norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
          (Eventually.of_forall fun uv => by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact hKd_uv_bound θ uv)
    have hKd_joint : Integrable (Function.uncurry K_d)
        ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume.prod (μ_S.restrict S_B1))) := by
      rw [integrable_prod_iff hKd_meas.aestronglyMeasurable]
      refine ⟨Eventually.of_forall hKd_inner, ?_⟩
      refine (integrableOn_const (C := C_d * C_J * I_uv) (hs := measure_Ioc_lt_top.ne)).mono'
        hKd_meas.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.restrict
        (Eventually.of_forall fun θ => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      change ∫ t : (ℝ × ℝ) × (ℝ × Vec2), ‖K_d θ t‖ ∂(volume.prod (μ_S.restrict S_B1)) ≤ _
      rw [integral_prod _ (hKd_inner θ).norm]
      calc _ ≤ ∫ uv : ℝ × ℝ, C_d * C_J * Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) :=
            integral_mono (hKd_inner θ).norm.integral_prod_left (hint_exp_uv.const_mul _) (hKd_uv_bound θ)
        _ = C_d * C_J * I_uv := integral_const_mul _ _
    have hpt_dd : ∀ (uv : ℝ × ℝ) (q : ℝ × Vec2), q ∈ S_B1 →
        -((2 * Real.pi * Complex.I)⁻¹ • ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), K_d θ (uv, q)) =
          φ q.2 * G q.2 uv.1 uv.2 z * ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z) -
          φ q.2 * G q.2 uv.1 uv.2 (q.1 : ℂ) * ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z) := by
      intro uv q hq
      have hqz_ne : (q.1 : ℂ) - z ≠ 0 := by
        intro h0; have := hcz q (hS_B1_sub_B hq); rw [h0, norm_zero] at this; linarith
      by_cases hP : norm2 q.2 < r_k
      · have hq_R1 : (q.1 : ℂ) ∈ ball (2 * m : ℂ) R₁ := by
          rw [mem_ball, Complex.dist_eq]; exact lt_of_le_of_lt (hq1_R0 q hq) hR₀_lt_R₁
        have hdiff := hG_holo q.2 hP uv.1 uv.2
        have hcl : closedBall (2 * m : ℂ) R₁ ⊆ ball (2 * m : ℂ) r_disk := closedBall_subset_ball hR₁_lt_disk
        have hGz := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          Set.countable_empty hz_R1 (hdiff.continuousOn.mono hcl)
          (fun w hw => (hdiff w (hcl (ball_subset_closedBall hw.1))).differentiableAt
            (isOpen_ball.mem_nhds (hcl (ball_subset_closedBall hw.1))))
        have hGq := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          Set.countable_empty hq_R1 (hdiff.continuousOn.mono hcl)
          (fun w hw => (hdiff w (hcl (ball_subset_closedBall hw.1))).differentiableAt
            (isOpen_ball.mem_nhds (hcl (ball_subset_closedBall hw.1))))
        have hsep_sph : ∀ w ∈ sphere (2 * m : ℂ) R₁, w - z ≠ 0 ∧ w - (q.1 : ℂ) ≠ 0 := by
          intro w hw
          have hw_d : ‖w - (2 * m : ℂ)‖ = R₁ := by have := mem_sphere.mp hw; rwa [Complex.dist_eq] at this
          constructor
          · intro h0
            have htri : ‖w - (2 * m : ℂ)‖ ≤ ‖w - z‖ + ‖z - (2 * m : ℂ)‖ := by
              calc _ = ‖(w - z) + (z - (2 * m : ℂ))‖ := by congr 1; ring
                _ ≤ _ := norm_add_le _ _
            rw [h0, norm_zero, zero_add] at htri; linarith
          · intro h0
            have htri : ‖w - (2 * m : ℂ)‖ ≤ ‖w - (q.1 : ℂ)‖ + ‖(q.1 : ℂ) - (2 * m : ℂ)‖ := by
              calc _ = ‖(w - (q.1 : ℂ)) + ((q.1 : ℂ) - (2 * m : ℂ))‖ := by congr 1; ring
                _ ≤ _ := norm_add_le _ _
            have := hq1_R0 q hq; rw [h0, norm_zero, zero_add] at htri; linarith
        have hci_z : CircleIntegrable (fun w => (w - z)⁻¹ • G q.2 uv.1 uv.2 w) (2 * m : ℂ) R₁ :=
          (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) (fun w hw => (hsep_sph w hw).1)).smul
            (hdiff.continuousOn.mono (Subset.trans sphere_subset_closedBall hcl)) |>.circleIntegrable hR₁_pos.le
        have hci_q : CircleIntegrable (fun w => (w - (q.1 : ℂ))⁻¹ • G q.2 uv.1 uv.2 w) (2 * m : ℂ) R₁ :=
          (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) (fun w hw => (hsep_sph w hw).2)).smul
            (hdiff.continuousOn.mono (Subset.trans sphere_subset_closedBall hcl)) |>.circleIntegrable hR₁_pos.le
        have hsub_ci : (G q.2 uv.1 uv.2 z - G q.2 uv.1 uv.2 (q.1 : ℂ)) / ((q.1 : ℂ) - z) =
            -((2 * Real.pi * Complex.I)⁻¹ • ∮ w in C((2 * m : ℂ), R₁),
              G q.2 uv.1 uv.2 w / ((w - (q.1 : ℂ)) * (w - z))) := by
          rw [← hGz, ← hGq, ← smul_sub, smul_div_assoc, ← circleIntegral.integral_sub hci_z hci_q]
          simp only [smul_eq_mul, div_eq_mul_inv]
          rw [mul_assoc, ← mul_neg]
          congr 1
          rw [mul_comm _ ((q.1 : ℂ) - z)⁻¹, ← smul_eq_mul, ← circleIntegral.integral_smul,
            show -(∮ w in C((2 * m : ℂ), R₁), G q.2 uv.1 uv.2 w * ((w - (q.1 : ℂ)) * (w - z))⁻¹) =
              (-1 : ℂ) • ∮ w in C((2 * m : ℂ), R₁), G q.2 uv.1 uv.2 w * ((w - (q.1 : ℂ)) * (w - z))⁻¹ by simp,
            ← circleIntegral.integral_smul]
          refine circleIntegral.integral_congr hR₁_pos.le (fun w hw => ?_)
          obtain ⟨hwz, hwq⟩ := hsep_sph w hw
          simp only [smul_eq_mul]
          field_simp [hqz_ne, hwz, hwq]
          ring
        have hLHS_K : -((2 * Real.pi * Complex.I)⁻¹ • ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), K_d θ (uv, q)) =
            (φ q.2 * ν_J q uv.1 uv.2 k k') *
              (-((2 * Real.pi * Complex.I)⁻¹ • ∮ w in C((2 * m : ℂ), R₁),
                G q.2 uv.1 uv.2 w / ((w - (q.1 : ℂ)) * (w - z)))) := by
          unfold circleIntegral; rw [intervalIntegral.integral_of_le (by positivity)]
          simp only [smul_eq_mul]
          rw [mul_neg, ← mul_assoc]
          congr 1
          rw [← integral_const_mul, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
          dsimp only [K_d]; simp only [smul_eq_mul, div_eq_mul_inv, mul_inv]; ring
        rw [hLHS_K, ← hsub_ci]; ring
      · simp [K_d, hφ_supp q.2 hP]
    have hHd_step1 : H_dslope z =
        -((2 * Real.pi * Complex.I)⁻¹ • ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ∫ t : (ℝ × ℝ) × (ℝ × Vec2), K_d θ t ∂(volume.prod (μ_S.restrict S_B1))) := by
      dsimp only [H_dslope]; congr 2
      unfold circleIntegral; rw [intervalIntegral.integral_of_le (by positivity)]
      refine setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
      rw [integral_prod _ (hKd_inner θ)]
      dsimp only [Φ_dslope, K_d]; simp only [smul_eq_mul, div_eq_mul_inv]
      rw [← integral_mul_const, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun uv => ?_)
      dsimp only; rw [← integral_mul_const, ← integral_const_mul]
    have hρ_div_joint : Integrable (fun t : (ℝ × ℝ) × (ℝ × Vec2) =>
        φ t.2.2 * G t.2.2 t.1.1 t.1.2 (t.2.1 : ℂ) * ν_J t.2 t.1.1 t.1.2 k k' / ((t.2.1 : ℂ) - z))
        (volume.prod (μ_S.restrict S_B1)) := by
      refine (hρ_joint.norm.const_mul cz⁻¹).mono' ?_ ?_
      · exact ((((hφ_meas.comp (measurable_snd.comp measurable_snd)).mul
          (hG_meas.comp ((Complex.continuous_ofReal.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
            ((measurable_snd.comp measurable_snd).prodMk
              ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)))))).mul
          ((hν_meas k k' hk_r0 hk'_r0).comp (measurable_snd.prodMk
            ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))))).div
          ((Complex.continuous_ofReal.measurable.comp (measurable_fst.comp measurable_snd)).sub measurable_const)).aestronglyMeasurable
      · rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hSB1_meas)] with t ht
        rw [norm_div, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hcz_pos (hcz t.2 (hS_B1_sub_B ht.2))) (norm_nonneg _)
    have hρ_swap :
        (∫ t : (ℝ × ℝ) × (ℝ × Vec2),
          φ t.2.2 * G t.2.2 t.1.1 t.1.2 (t.2.1 : ℂ) * ν_J t.2 t.1.1 t.1.2 k k' / ((t.2.1 : ℂ) - z)
          ∂(volume.prod (μ_S.restrict S_B1))) =
        ∫ q in S_B1, ρ q / ((q.1 : ℂ) - z) ∂μ_S := by
      rw [integral_prod _ hρ_div_joint, integral_integral_swap hρ_div_joint]
      refine setIntegral_congr_fun hSB1_meas (fun q _ => ?_)
      dsimp only [ρ]; simp only [div_eq_mul_inv]
      rw [mul_assoc, ← integral_mul_const, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun uv => by dsimp only; ring)
    have hKd_swap := integral_integral_swap hKd_joint
    rw [hHd_step1, hKd_swap]
    have hpull_neg : -((2 * Real.pi * Complex.I)⁻¹ • ∫ t : (ℝ × ℝ) × (ℝ × Vec2),
          (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), K_d θ t) ∂(volume.prod (μ_S.restrict S_B1))) =
        ∫ t : (ℝ × ℝ) × (ℝ × Vec2),
          -((2 * Real.pi * Complex.I)⁻¹ • ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), K_d θ t)
          ∂(volume.prod (μ_S.restrict S_B1)) := by
      rw [← integral_smul, ← integral_neg]
    rw [hpull_neg]
    have hcongr_Kd :
        (∫ t : (ℝ × ℝ) × (ℝ × Vec2),
          -((2 * Real.pi * Complex.I)⁻¹ • ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), K_d θ t)
          ∂(volume.prod (μ_S.restrict S_B1))) =
        ∫ t : (ℝ × ℝ) × (ℝ × Vec2),
          (φ t.2.2 * G t.2.2 t.1.1 t.1.2 z * ν_J t.2 t.1.1 t.1.2 k k' / ((t.2.1 : ℂ) - z) -
           φ t.2.2 * G t.2.2 t.1.1 t.1.2 (t.2.1 : ℂ) * ν_J t.2 t.1.1 t.1.2 k k' / ((t.2.1 : ℂ) - z))
          ∂(volume.prod (μ_S.restrict S_B1)) := by
      refine integral_congr_ae ?_
      rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hSB1_meas)] with t ht
      exact hpt_dd t.1 t.2 ht.2
    rw [hcongr_Kd, integral_sub hS_B1_int hρ_div_joint, integral_prod _ hS_B1_int, hρ_swap]
  dsimp only
  have hgoal_eq :
      (∫ uv : ℝ × ℝ, ∫ P : Vec2,
          φ P * lszKernelL z (comegaPlus m P k) (comegaMinus m P k) (s - uv.1) *
            lszKernelL z (comegaPlus m P k') (comegaMinus m P k') (s' - uv.2) *
            R_J z P uv.1 uv.2 k k' ∂μ_R) +
      (∫ uv : ℝ × ℝ, ∫ q in Icc (2 * m) B ×ˢ (univ : Set Vec2),
          φ q.2 * lszKernelL z (comegaPlus m q.2 k) (comegaMinus m q.2 k) (s - uv.1) *
            lszKernelL z (comegaPlus m q.2 k') (comegaMinus m q.2 k') (s' - uv.2) *
            ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z) ∂μ_S) =
      H_R z + ∫ uv : ℝ × ℝ, ∫ q in S_B, φ q.2 * G q.2 uv.1 uv.2 z * ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z) ∂μ_S := by
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun uv => integral_congr_ae (Eventually.of_forall fun P => ?_))
      dsimp only [G]; ring
    · refine integral_congr_ae (Eventually.of_forall fun uv => setIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ) (fun q _ => ?_))
      dsimp only [G]; ring
  rw [hgoal_eq, hsplit_B, hHdslope_eval]
  dsimp only [S_B1]
  ring

end IsingNontrivialScattering.Proofs
