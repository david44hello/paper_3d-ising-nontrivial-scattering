-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

/-! ### Section 2.3: Continuum Pushforward Measure Absolute Continuity and Open-Interval Positivity

We prove absolute continuity of the even and odd pushforward measures and their positivity on open
intervals unconditionally, using `gaussMeasure2`,
`gaussMeasure3`, `evenPushforwardMeasure`, and `oddPushforwardMeasure` from `Defs/Core.lean`:
- Explicitly prove `gaussMeasure2` and `gaussMeasure3` are **mutually absolutely continuous**
  with Lebesgue product measure `volume` (both `≪ volume` and `volume ≪`).
- Prove that the pushforward of `gaussMeasure2` under `twoParticleInvMass m` (resp. `gaussMeasure3`
  under `threeParticleInvMass m`) is:
  1. **Strictly positive** on every nonempty open subinterval `(a, b) ⊆ (2m, ∞)` (resp. `(3m, ∞)`), and
  2. **Absolutely continuous** with respect to `1`-dimensional Lebesgue measure `volume` on
     `Set.Ioi (2 * m)` (resp. `Set.Ioi (3 * m)`), proved via Fubini + polar coordinates centered at
     the unique equal-velocity momentum `p₁^*` where `d/dρ (M(p₁^* + ρ u)²) > 0` everywhere on `ρ > 0`. -/

private lemma gaussDensity2_pos (p : Vec2 × Vec2) : 0 < gaussDensity2 p :=
  Real.exp_pos _

private lemma gaussDensity3_pos (p : Vec2 × Vec2 × Vec2) : 0 < gaussDensity3 p :=
  Real.exp_pos _

private lemma gaussDensity2_measurable : Measurable (fun p : Vec2 × Vec2 => ENNReal.ofReal (gaussDensity2 p)) := by
  have hc : Continuous gaussDensity2 := by
    unfold gaussDensity2 normSq2 dot2
    exact Real.continuous_exp.comp
      (((continuous_fst.fst.mul continuous_fst.fst).add (continuous_fst.snd.mul continuous_fst.snd)).neg.sub
       ((continuous_snd.fst.mul continuous_snd.fst).add (continuous_snd.snd.mul continuous_snd.snd)))
  exact ENNReal.measurable_ofReal.comp hc.measurable

private lemma gaussDensity3_measurable :
    Measurable (fun p : Vec2 × Vec2 × Vec2 => ENNReal.ofReal (gaussDensity3 p)) := by
  have hc : Continuous gaussDensity3 := by
    unfold gaussDensity3 normSq2 dot2
    exact Real.continuous_exp.comp
      ((((continuous_fst.fst.mul continuous_fst.fst).add (continuous_fst.snd.mul continuous_fst.snd)).neg.sub
        ((continuous_snd.fst.fst.mul continuous_snd.fst.fst).add (continuous_snd.fst.snd.mul continuous_snd.fst.snd))).sub
        ((continuous_snd.snd.fst.mul continuous_snd.snd.fst).add (continuous_snd.snd.snd.mul continuous_snd.snd.snd)))
  exact ENNReal.measurable_ofReal.comp hc.measurable

/-- Explicit mutual absolute continuity of `gaussMeasure2` and `volume` on `Vec2 × Vec2`. -/
theorem gaussMeasure2_equiv_volume :
    gaussMeasure2 ≪ volume ∧ volume ≪ gaussMeasure2 := by
  refine ⟨withDensity_absolutelyContinuous _ _, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [gaussMeasure2, withDensity_apply _ hs] at h0
  have hae : ∀ᵐ p ∂(volume.restrict s), ENNReal.ofReal (gaussDensity2 p) = 0 :=
    (lintegral_eq_zero_iff gaussDensity2_measurable).mp h0
  rw [ae_restrict_iff' hs] at hae
  have hnull : volume {p | p ∈ s ∧ ENNReal.ofReal (gaussDensity2 p) ≠ 0} = 0 := by
    have h1 : {p | p ∈ s ∧ ENNReal.ofReal (gaussDensity2 p) ≠ 0} =
        {p | ¬ (p ∈ s → ENNReal.ofReal (gaussDensity2 p) = 0)} := by ext p; simp
    rw [h1]
    exact ae_iff.mp hae
  have hsub : s ⊆ {p | p ∈ s ∧ ENNReal.ofReal (gaussDensity2 p) ≠ 0} :=
    fun p hp => ⟨hp, (ENNReal.ofReal_pos.mpr (gaussDensity2_pos p)).ne'⟩
  exact measure_mono_null hsub hnull

/-- Explicit mutual absolute continuity of `gaussMeasure3` and `volume` on `Vec2 × Vec2 × Vec2`. -/
theorem gaussMeasure3_equiv_volume :
    gaussMeasure3 ≪ volume ∧ volume ≪ gaussMeasure3 := by
  refine ⟨withDensity_absolutelyContinuous _ _, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [gaussMeasure3, withDensity_apply _ hs] at h0
  have hae : ∀ᵐ p ∂(volume.restrict s), ENNReal.ofReal (gaussDensity3 p) = 0 :=
    (lintegral_eq_zero_iff gaussDensity3_measurable).mp h0
  rw [ae_restrict_iff' hs] at hae
  have hnull : volume {p | p ∈ s ∧ ENNReal.ofReal (gaussDensity3 p) ≠ 0} = 0 := by
    have h1 : {p | p ∈ s ∧ ENNReal.ofReal (gaussDensity3 p) ≠ 0} =
        {p | ¬ (p ∈ s → ENNReal.ofReal (gaussDensity3 p) = 0)} := by ext p; simp
    rw [h1]
    exact ae_iff.mp hae
  have hsub : s ⊆ {p | p ∈ s ∧ ENNReal.ofReal (gaussDensity3 p) ≠ 0} :=
    fun p hp => ⟨hp, (ENNReal.ofReal_pos.mpr (gaussDensity3_pos p)).ne'⟩
  exact measure_mono_null hsub hnull

/-! #### Core 1D Preimage Nullity Lemma via Strictly Positive Derivative -/

/-- If `f : ℝ → ℝ` is continuous and differentiable on `(0, ∞)` with measurable strictly
positive derivative `f' ρ > 0` for all `ρ > 0`, then for any Lebesgue-null measurable set `E`,
`{ρ > 0 | f ρ ∈ E}` has measure `0`. -/
private lemma volume_preimage_Ioi_eq_zero_of_deriv_pos
    (f f' : ℝ → ℝ) (hf_cont : Continuous f) (hf'_meas : Measurable f')
    (hf : ∀ ρ ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' ρ) ρ)
    (hpos : ∀ ρ ∈ Set.Ioi (0 : ℝ), 0 < f' ρ)
    (E : Set ℝ) (hE_meas : MeasurableSet E) (hE0 : volume E = 0) :
    volume (f ⁻¹' E ∩ Set.Ioi 0) = 0 := by
  have hf_strict : StrictMonoOn f (Set.Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hf_cont.continuousOn
      (fun ρ hρ => by rw [interior_Ioi] at hρ; rw [(hf ρ hρ).deriv]; exact hpos ρ hρ)
  have hf_inj : Set.InjOn f (Set.Ioi 0) := hf_strict.injOn
  set S : Set ℝ := f ⁻¹' E ∩ Set.Ioi 0
  have hS_meas : MeasurableSet S := (hf_cont.measurable hE_meas).inter measurableSet_Ioi
  have harea : ∫⁻ ρ in S, ENNReal.ofReal |f' ρ| = volume (f '' S) := by
    have h := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hS_meas
      (fun ρ hρ => (hf ρ hρ.2).hasDerivWithinAt) (hf_inj.mono Set.inter_subset_right) (fun _ => 1)
    simpa [setLIntegral_one] using h.symm
  have himg_zero : volume (f '' S) = 0 :=
    measure_mono_null (Set.image_subset_iff.mpr fun ρ hρ => hρ.1) hE0
  rw [himg_zero] at harea
  have hmeas_f' : Measurable (fun ρ => ENNReal.ofReal |f' ρ|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf'_meas)
  have hae0 : ∀ᵐ ρ ∂(volume.restrict S), ENNReal.ofReal |f' ρ| = 0 :=
    (lintegral_eq_zero_iff hmeas_f').mp harea
  rw [ae_restrict_iff' hS_meas] at hae0
  have hnull : volume {ρ | ρ ∈ S ∧ ENNReal.ofReal |f' ρ| ≠ 0} = 0 := by
    have h1 : {ρ | ρ ∈ S ∧ ENNReal.ofReal |f' ρ| ≠ 0} =
        {ρ | ¬ (ρ ∈ S → ENNReal.ofReal |f' ρ| = 0)} := by ext ρ; simp
    rw [h1]; exact ae_iff.mp hae0
  have hsub : S ⊆ {ρ | ρ ∈ S ∧ ENNReal.ofReal |f' ρ| ≠ 0} :=
    fun ρ hρ => ⟨hρ, (ENNReal.ofReal_pos.mpr (abs_pos.mpr (ne_of_gt (hpos ρ hρ.2)))).ne'⟩
  exact measure_mono_null hsub hnull

/-! #### Core Relativistic Ray Derivative `d/dρ (M(p* + ρ u)²) > 0` (Unified for `n = 2, 3`) -/

/-- Unified algebraic core: for any `m > 0`, `M_rest > 0`, reference momentum `p₀ : Vec2`,
unit direction `u = (cos θ, sin θ)`, and `ρ > 0`, let `E₀ = (M_rest / m) * ω(p₀)` and
`P₀ = (M_rest / m) • p₀` (so `E₀² - |P₀|² = M_rest²`). Then along the ray `p₁(ρ) = p₀ + ρ u`,
the squared invariant mass `g(ρ) = (ω(p₁(ρ)) + E₀)² - |p₁(ρ) + P₀|²` has strictly positive
derivative `g'(ρ) > 0` for ALL `ρ > 0`! -/
private lemma hasDerivAt_ray_invMassSq_pos
    (m M_rest : ℝ) (hm : 0 < m) (hMr : 0 < M_rest)
    (p₀ : Vec2) (θ ρ : ℝ) (hρ : 0 < ρ) :
    let u : Vec2 := (Real.cos θ, Real.sin θ)
    let E₀ : ℝ := (M_rest / m) * omega m p₀
    let P₀ : Vec2 := smul2 (M_rest / m) p₀
    let g : ℝ → ℝ := fun r =>
      (omega m (add2 p₀ (smul2 r u)) + E₀) ^ 2 - normSq2 (add2 (add2 p₀ (smul2 r u)) P₀)
    let d : ℝ := 2 * (M_rest / m) *
      (omega m p₀ * ((dot2 p₀ u + ρ) / omega m (add2 p₀ (smul2 ρ u))) - dot2 p₀ u)
    0 < d ∧ HasDerivAt g d ρ := by
  intro u E₀ P₀ g d
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hω₀_pos : 0 < omega m p₀ := Real.sqrt_pos.mpr (by unfold normSq2 dot2; nlinarith [sq_nonneg p₀.1, sq_nonneg p₀.2])
  have hω₁_sq : ∀ r : ℝ, m ^ 2 + normSq2 (add2 p₀ (smul2 r u)) =
      (m ^ 2 + normSq2 p₀) + 2 * dot2 p₀ u * r + r ^ 2 := by
    intro r
    unfold normSq2 dot2 add2 smul2
    linear_combination r ^ 2 * hu
  have hω₁_pos : ∀ r : ℝ, 0 < m ^ 2 + normSq2 (add2 p₀ (smul2 r u)) := fun r => by
    unfold normSq2 dot2; nlinarith [sq_nonneg (p₀.1 + r * u.1), sq_nonneg (p₀.2 + r * u.2)]
  -- Simplify `g(r) = m² + M_rest² + 2 (M_rest / m) (ω(p₀) ω(p₀ + r u) - (p₀ + r u) · p₀)`!
  have hg_eq : ∀ r : ℝ, g r =
      m ^ 2 + M_rest ^ 2 +
        2 * (M_rest / m) * (omega m p₀ * omega m (add2 p₀ (smul2 r u)) - dot2 (add2 p₀ (smul2 r u)) p₀) := by
    intro r
    unfold g E₀ P₀
    have hω₁_s : omega m (add2 p₀ (smul2 r u)) ^ 2 = m ^ 2 + normSq2 (add2 p₀ (smul2 r u)) :=
      Real.sq_sqrt (le_of_lt (hω₁_pos r))
    have hω₀_s : omega m p₀ ^ 2 = m ^ 2 + normSq2 p₀ :=
      Real.sq_sqrt (by unfold normSq2 dot2; nlinarith [sq_nonneg p₀.1, sq_nonneg p₀.2])
    have hexp : normSq2 (add2 (add2 p₀ (smul2 r u)) (smul2 (M_rest / m) p₀)) =
        normSq2 (add2 p₀ (smul2 r u)) + 2 * (M_rest / m) * dot2 (add2 p₀ (smul2 r u)) p₀ +
        (M_rest / m) ^ 2 * normSq2 p₀ := by
      unfold normSq2 dot2 add2 smul2; ring
    rw [hexp]
    have hMr2 : (M_rest / m) ^ 2 * m ^ 2 = M_rest ^ 2 := by field_simp [ne_of_gt hm]
    linear_combination hω₁_s + (M_rest / m) ^ 2 * hω₀_s + hMr2
  set a : ℝ := dot2 p₀ u
  set ω₁ : ℝ := omega m (add2 p₀ (smul2 ρ u))
  have hω₁_gt0 : 0 < ω₁ := Real.sqrt_pos.mpr (hω₁_pos ρ)
  -- Derivative of `r ↦ ω(p₀ + r u)` at `ρ` is `(a + ρ) / ω₁`
  have hd_ω : HasDerivAt (fun r => omega m (add2 p₀ (smul2 r u))) ((a + ρ) / ω₁) ρ := by
    have hpoly : HasDerivAt (fun r => (m ^ 2 + normSq2 p₀) + 2 * a * r + r ^ 2) (2 * a + 2 * ρ) ρ := by
      have h1 : HasDerivAt (fun r => 2 * a * r) (2 * a) ρ := by simpa using (hasDerivAt_id ρ).const_mul (2 * a)
      have h2 : HasDerivAt (fun r => r ^ 2) (2 * ρ) ρ := by simpa using hasDerivAt_pow 2 ρ
      exact (h1.const_add _).add h2
    have hω₁_pos' : 0 < (m ^ 2 + normSq2 p₀) + 2 * a * ρ + ρ ^ 2 := by
      rw [← hω₁_sq ρ]; exact hω₁_pos ρ
    have hsqrt := (Real.hasDerivAt_sqrt (ne_of_gt hω₁_pos')).comp ρ hpoly
    have hfn : (fun r => omega m (add2 p₀ (smul2 r u))) =
        (fun x => Real.sqrt x) ∘ (fun r => (m ^ 2 + normSq2 p₀) + 2 * a * r + r ^ 2) := by
      ext r; unfold omega; simp only [Function.comp_apply]; rw [hω₁_sq r]
    rw [hfn]
    have hω₁_eq : Real.sqrt ((m ^ 2 + normSq2 p₀) + 2 * a * ρ + ρ ^ 2) = ω₁ := by
      unfold ω₁ omega; rw [hω₁_sq ρ]
    have hval : 1 / (2 * Real.sqrt ((m ^ 2 + normSq2 p₀) + 2 * a * ρ + ρ ^ 2)) * (2 * a + 2 * ρ) =
        (a + ρ) / ω₁ := by
      rw [hω₁_eq]; field_simp [ne_of_gt hω₁_gt0]
    rw [hval] at hsqrt
    exact hsqrt
  have hd_dot : HasDerivAt (fun r => dot2 (add2 p₀ (smul2 r u)) p₀) a ρ := by
    have hfn : (fun r => dot2 (add2 p₀ (smul2 r u)) p₀) = fun r => normSq2 p₀ + a * r := by
      ext r; unfold a normSq2 dot2 add2 smul2; ring
    rw [hfn]
    simpa using ((hasDerivAt_id ρ).const_mul a).const_add (normSq2 p₀)
  have hd_g : HasDerivAt g (2 * (M_rest / m) * (omega m p₀ * ((a + ρ) / ω₁) - a)) ρ := by
    have hfn : g = fun r => m ^ 2 + M_rest ^ 2 +
        2 * (M_rest / m) * (omega m p₀ * omega m (add2 p₀ (smul2 r u)) - dot2 (add2 p₀ (smul2 r u)) p₀) :=
      funext hg_eq
    rw [hfn]
    exact (((hd_ω.const_mul (omega m p₀)).sub hd_dot).const_mul (2 * (M_rest / m))).const_add _
  refine ⟨?_, hd_g⟩
  -- Prove `omega m p₀ * (a + ρ) - ω₁ * a > 0`!
  have hnum_pos : 0 < omega m p₀ * (a + ρ) - ω₁ * a := by
    set c : ℝ := m ^ 2 + normSq2 p₀ - a ^ 2
    have hc_pos : 0 < c := by
      have hcs : a ^ 2 ≤ normSq2 p₀ := by
        have h1 : a ^ 2 = (p₀.1 * u.1 + p₀.2 * u.2) ^ 2 := rfl
        have h2 : normSq2 p₀ * (u.1 ^ 2 + u.2 ^ 2) - (p₀.1 * u.1 + p₀.2 * u.2) ^ 2 =
            (p₀.1 * u.2 - p₀.2 * u.1) ^ 2 := by unfold normSq2 dot2; ring
        rw [hu, mul_one] at h2
        nlinarith [sq_nonneg (p₀.1 * u.2 - p₀.2 * u.1)]
      nlinarith
    have hω₀_c : omega m p₀ ^ 2 = c + a ^ 2 := by
      have h1 : omega m p₀ ^ 2 = m ^ 2 + normSq2 p₀ :=
        Real.sq_sqrt (by unfold normSq2 dot2; nlinarith [sq_nonneg p₀.1, sq_nonneg p₀.2])
      dsimp only [c]; linarith
    have hω₁_c : ω₁ ^ 2 = c + (a + ρ) ^ 2 := by
      have h1 : ω₁ ^ 2 = m ^ 2 + normSq2 (add2 p₀ (smul2 ρ u)) := Real.sq_sqrt (le_of_lt (hω₁_pos ρ))
      rw [hω₁_sq ρ] at h1
      dsimp only [c]; linarith
    by_cases ha_pos : 0 < a
    · have hsq_lt : (ω₁ * a) ^ 2 < (omega m p₀ * (a + ρ)) ^ 2 := by
        have hdiff : (omega m p₀ * (a + ρ)) ^ 2 - (ω₁ * a) ^ 2 = c * ρ * (2 * a + ρ) := by
          linear_combination (a + ρ) ^ 2 * hω₀_c - a ^ 2 * hω₁_c
        have hpos_r : 0 < c * ρ * (2 * a + ρ) := by positivity
        linarith
      nlinarith [mul_pos hω₀_pos (by linarith : 0 < a + ρ), mul_pos hω₁_gt0 ha_pos]
    · push Not at ha_pos
      by_cases hap_nn : 0 ≤ a + ρ
      · by_cases ha0 : a = 0
        · rw [ha0]; simp only [zero_add, mul_zero, sub_zero]; exact mul_pos hω₀_pos hρ
        · have h1 : 0 ≤ omega m p₀ * (a + ρ) := mul_nonneg (le_of_lt hω₀_pos) hap_nn
          have h2 : 0 < -(ω₁ * a) := by
            have : a < 0 := lt_of_le_of_ne ha_pos ha0
            nlinarith
          linarith
      · push Not at hap_nn
        have hsq_lt : (omega m p₀ * (-(a + ρ))) ^ 2 < (ω₁ * (-a)) ^ 2 := by
          have hdiff : (ω₁ * (-a)) ^ 2 - (omega m p₀ * (-(a + ρ))) ^ 2 = c * ρ * (-(2 * a + ρ)) := by
            linear_combination a ^ 2 * hω₁_c - (a + ρ) ^ 2 * hω₀_c
          have hpos_r : 0 < c * ρ * (-(2 * a + ρ)) := by
            have h1 : 0 < -(2 * a + ρ) := by linarith
            exact mul_pos (mul_pos hc_pos hρ) h1
          linarith
        nlinarith [mul_pos hω₀_pos (by linarith : 0 < -(a + ρ)), mul_pos hω₁_gt0 (by linarith : 0 < -a)]
  have hfrac_pos : 0 < omega m p₀ * ((a + ρ) / ω₁) - a := by
    have heq : omega m p₀ * ((a + ρ) / ω₁) - a = (omega m p₀ * (a + ρ) - ω₁ * a) / ω₁ := by
      field_simp [ne_of_gt hω₁_gt0]
    rw [heq]
    exact div_pos hnum_pos hω₁_gt0
  exact mul_pos (by positivity) hfrac_pos

/-- Slice nullity in `Vec2`: for any `m, M_rest > 0` and `p₀ : Vec2`, if `E` is measurable
with `volume E = 0`, then `{p₁ : Vec2 | √((ω(p₁) + E₀)² - |p₁ + P₀|²) ∈ E}` has 2D Lebesgue measure `0`. -/
private lemma volume_slice_invMass_null
    (m M_rest : ℝ) (hm : 0 < m) (hMr : 0 < M_rest) (p₀ : Vec2)
    (E : Set ℝ) (hE_meas : MeasurableSet E) (hE0 : volume E = 0) :
    let E₀ : ℝ := (M_rest / m) * omega m p₀
    let P₀ : Vec2 := smul2 (M_rest / m) p₀
    volume { p₁ : Vec2 | Real.sqrt ((omega m p₁ + E₀) ^ 2 - normSq2 (add2 p₁ P₀)) ∈ E } = 0 := by
  intro E₀ P₀
  set S : Set Vec2 := { p₁ : Vec2 | Real.sqrt ((omega m p₁ + E₀) ^ 2 - normSq2 (add2 p₁ P₀)) ∈ E }
  -- Translate by `-p₀` (Lebesgue translation invariance) and pass to polar coordinates!
  have htrans : volume S = volume ((fun q : Vec2 => add2 p₀ q) ⁻¹' S) := by
    have heq : (fun q : Vec2 => add2 p₀ q) = (p₀ + ·) := by ext q <;> rfl
    rw [heq, measure_preimage_add]
  rw [htrans]
  set T : Set Vec2 := (fun q : Vec2 => add2 p₀ q) ⁻¹' S
  have hT_meas : MeasurableSet T := by
    have hcont : Continuous (fun q : Vec2 =>
        Real.sqrt ((omega m (add2 p₀ q) + E₀) ^ 2 - normSq2 (add2 (add2 p₀ q) P₀))) := by
      unfold omega normSq2 dot2 add2
      fun_prop
    exact hcont.measurable hE_meas
  have hpol_meas : Measurable (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) :=
    (measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)).prodMk
      (measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd))
  have hF_meas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * T.indicator (fun _ => (1 : ℝ≥0∞)) (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul ((measurable_const.indicator hT_meas).comp hpol_meas)
  have hlint : ∫⁻ q : Vec2, T.indicator (fun _ => (1 : ℝ≥0∞)) q = 0 := by
    rw [← lintegral_comp_polarCoord_symm]
    have heq_f : ∀ p : ℝ × ℝ,
        ENNReal.ofReal p.1 • T.indicator (fun _ => (1 : ℝ≥0∞)) (polarCoord.symm p) =
        ENNReal.ofReal p.1 * T.indicator (fun _ => (1 : ℝ≥0∞)) (p.1 * Real.cos p.2, p.1 * Real.sin p.2) :=
      fun _ => rfl
    simp_rw [heq_f]
    rw [show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from rfl,
      Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ hF_meas.aemeasurable]
    refine (lintegral_eq_zero_iff (hF_meas.lintegral_prod_left')).mpr (ae_of_all _ fun θ => ?_)
    let u : Vec2 := (Real.cos θ, Real.sin θ)
    let g : ℝ → ℝ := fun r =>
      (omega m (add2 p₀ (smul2 r u)) + E₀) ^ 2 - normSq2 (add2 (add2 p₀ (smul2 r u)) P₀)
    let f : ℝ → ℝ := fun r => Real.sqrt (g r)
    have hf_cont : Continuous f := by
      unfold f g omega normSq2 dot2 add2 smul2
      fun_prop
    have hg_pos : ∀ r : ℝ, 0 < g r := by
      intro r
      set p₁ := add2 p₀ (smul2 r u)
      have hω₁_sq : omega m p₁ ^ 2 = m ^ 2 + normSq2 p₁ :=
        Real.sq_sqrt (by unfold normSq2 dot2; nlinarith [sq_nonneg p₁.1, sq_nonneg p₁.2])
      have hω₀_sq : omega m p₀ ^ 2 = m ^ 2 + normSq2 p₀ :=
        Real.sq_sqrt (by unfold normSq2 dot2; nlinarith [sq_nonneg p₀.1, sq_nonneg p₀.2])
      have hcs : dot2 p₁ p₀ ^ 2 ≤ normSq2 p₁ * normSq2 p₀ := by
        unfold normSq2 dot2; nlinarith [sq_nonneg (p₁.1 * p₀.2 - p₁.2 * p₀.1)]
      have hω_gt : |dot2 p₁ p₀| < omega m p₁ * omega m p₀ := by
        have hsq : dot2 p₁ p₀ ^ 2 < (omega m p₁ * omega m p₀) ^ 2 := by
          rw [mul_pow, hω₁_sq, hω₀_sq]
          have h1 : 0 ≤ normSq2 p₁ := by unfold normSq2 dot2; nlinarith [sq_nonneg p₁.1, sq_nonneg p₁.2]
          have h2 : 0 ≤ normSq2 p₀ := by unfold normSq2 dot2; nlinarith [sq_nonneg p₀.1, sq_nonneg p₀.2]
          nlinarith [sq_pos_of_pos hm]
        have hnn : 0 ≤ omega m p₁ * omega m p₀ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        nlinarith [sq_abs (dot2 p₁ p₀)]
      have hMr2 : (M_rest / m) ^ 2 * m ^ 2 = M_rest ^ 2 := by field_simp [ne_of_gt hm]
      have hexp : g r = m ^ 2 + M_rest ^ 2 + 2 * (M_rest / m) * (omega m p₁ * omega m p₀ - dot2 p₁ p₀) := by
        unfold g E₀ P₀
        have hn : normSq2 (add2 p₁ (smul2 (M_rest / m) p₀)) =
            normSq2 p₁ + 2 * (M_rest / m) * dot2 p₁ p₀ + (M_rest / m) ^ 2 * normSq2 p₀ := by
          unfold normSq2 dot2 add2 smul2; ring
        rw [hn]
        linear_combination hω₁_sq + (M_rest / m) ^ 2 * hω₀_sq + hMr2
      rw [hexp]
      have hdiff : 0 < omega m p₁ * omega m p₀ - dot2 p₁ p₀ := by linarith [le_abs_self (dot2 p₁ p₀)]
      have hratio : 0 < M_rest / m := div_pos hMr hm
      nlinarith [sq_pos_of_pos hm, sq_pos_of_pos hMr]
    -- Explicit continuous derivative `f' ρ = (M_rest / m) * (ω₀ * ((a + ρ) / ω₁) - a) / √(g ρ)`
    let a : ℝ := dot2 p₀ u
    let f' : ℝ → ℝ := fun r =>
      (2 * (M_rest / m) * (omega m p₀ * ((a + r) / omega m (add2 p₀ (smul2 r u))) - a)) /
        (2 * Real.sqrt (g r))
    have hf'_meas : Measurable f' := by
      have hc : Continuous f' := by
        unfold f' g omega normSq2 dot2 add2 smul2
        refine Continuous.div ?_ ?_ (fun r => by
          have := Real.sqrt_pos.mpr (hg_pos r)
          exact mul_ne_zero two_ne_zero (ne_of_gt this))
        · refine continuous_const.mul (Continuous.sub (continuous_const.mul (Continuous.div
            (continuous_const.add continuous_id) ?_ (fun r => by
              have hpos : 0 < m ^ 2 + ((p₀.1 + r * u.1) * (p₀.1 + r * u.1) + (p₀.2 + r * u.2) * (p₀.2 + r * u.2)) := by
                nlinarith [sq_pos_of_pos hm, sq_nonneg (p₀.1 + r * u.1), sq_nonneg (p₀.2 + r * u.2)]
              exact ne_of_gt (Real.sqrt_pos.mpr hpos)))) continuous_const)
          fun_prop
        · fun_prop
      exact hc.measurable
    have hf_d_pos : ∀ ρ ∈ Set.Ioi (0 : ℝ), 0 < f' ρ ∧ HasDerivAt f (f' ρ) ρ := by
      intro ρ hρ
      have ⟨hd_pos, hdg⟩ := hasDerivAt_ray_invMassSq_pos m M_rest hm hMr p₀ θ ρ hρ
      have hsqrt_pos : 0 < Real.sqrt (g ρ) := Real.sqrt_pos.mpr (hg_pos ρ)
      have hs := (Real.hasDerivAt_sqrt (ne_of_gt (hg_pos ρ))).comp ρ hdg
      refine ⟨div_pos hd_pos (by positivity), ?_⟩
      have hmul : 1 / (2 * Real.sqrt (g ρ)) *
          (2 * (M_rest / m) * (omega m p₀ * ((a + ρ) / omega m (add2 p₀ (smul2 ρ u))) - a)) = f' ρ := by
        unfold f'; ring
      rw [hmul] at hs; exact hs
    have hnull_slice : volume (f ⁻¹' E ∩ Set.Ioi 0) = 0 :=
      volume_preimage_Ioi_eq_zero_of_deriv_pos f f' hf_cont hf'_meas
        (fun ρ hρ => (hf_d_pos ρ hρ).2) (fun ρ hρ => (hf_d_pos ρ hρ).1) E hE_meas hE0
    have hae_zero : ∀ᵐ ρ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ENNReal.ofReal ρ * T.indicator (fun _ => (1 : ℝ≥0∞)) (ρ * Real.cos θ, ρ * Real.sin θ) = 0 := by
      have h1 : ∀ᵐ ρ ∂(volume.restrict (Set.Ioi (0 : ℝ))), ρ ∉ f ⁻¹' E := by
        rw [ae_iff, Measure.restrict_apply']
        · have hsub : {ρ : ℝ | ¬ ρ ∉ f ⁻¹' E} ∩ Set.Ioi 0 = f ⁻¹' E ∩ Set.Ioi 0 := by ext ρ; simp
          rw [hsub]; exact hnull_slice
        · exact measurableSet_Ioi
      filter_upwards [h1] with ρ hρ
      have hnotT : (ρ * Real.cos θ, ρ * Real.sin θ) ∉ T := fun hmem => hρ hmem
      simp [Set.indicator_of_notMem hnotT]
    exact lintegral_eq_zero_iff' (hF_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable |>.mpr hae_zero
  have hvol : volume T = ∫⁻ q : Vec2, T.indicator (fun _ => (1 : ℝ≥0∞)) q := by
    rw [lintegral_indicator hT_meas, setLIntegral_one]
  rw [hvol, hlint]

/-! #### Main Theorems: Absolute Continuity and Open-Interval Positivity for `n = 2` and `n = 3` -/

/-- **Section 2.3 (Two-Particle Even Continuum Pushforward Measure):**
For `m > 0`, the pushforward of the strictly positive Gaussian reference measure `gaussMeasure2`
(explicitly mutually AC with `volume` on `Vec2 × Vec2`) under `twoParticleInvMass m` is:
1. **Absolutely continuous** with respect to `volume` on `ℝ` (`evenPushforwardMeasure m ≪ volume`), and
2. **Strictly positive** on every nonempty open subinterval `(a, b)` with `2 * m ≤ a < b`. -/
theorem sec2_even_pushforward_ac_and_pos (m : ℝ) (hm : 0 < m) :
    evenPushforwardMeasure m ≪ volume ∧
    (∀ a b : ℝ, 2 * m ≤ a → a < b → 0 < evenPushforwardMeasure m (Set.Ioo a b)) := by
  have hcont : Continuous (fun p : Vec2 × Vec2 => twoParticleInvMass m p.1 p.2) := by
    unfold twoParticleInvMass omega normSq2 dot2 add2
    fun_prop
  refine ⟨?_, ?_⟩
  · -- Absolute continuity via Fubini + `volume_slice_invMass_null` with `M_rest = m`, `p₀ = p₂`
    refine Measure.AbsolutelyContinuous.mk fun E hE_meas hE0 => ?_
    rw [evenPushforwardMeasure, Measure.map_apply hcont.measurable hE_meas]
    apply gaussMeasure2_equiv_volume.1
    set U : Set (Vec2 × Vec2) := (fun p : Vec2 × Vec2 => twoParticleInvMass m p.1 p.2) ⁻¹' E
    have hU_meas : MeasurableSet U := hcont.measurable hE_meas
    rw [← lintegral_indicator_one hU_meas, Measure.volume_eq_prod]
    change ∫⁻ p : Vec2 × Vec2, U.indicator (fun _ => (1 : ℝ≥0∞)) p ∂(volume.prod volume) = 0
    rw [lintegral_prod_symm _ (measurable_const.indicator hU_meas).aemeasurable]
    refine (lintegral_eq_zero_iff (measurable_const.indicator hU_meas |>.lintegral_prod_left')).mpr
      (ae_of_all _ fun p₂ => ?_)
    have hslice := volume_slice_invMass_null m m hm hm p₂ E hE_meas hE0
    have heq : { p₁ : Vec2 | Real.sqrt ((omega m p₁ + (m / m) * omega m p₂) ^ 2 -
        normSq2 (add2 p₁ (smul2 (m / m) p₂))) ∈ E } =
        (fun p₁ : Vec2 => (p₁, p₂)) ⁻¹' U := by
      ext p₁
      have hmm : m / m = 1 := div_self (ne_of_gt hm)
      have hsm : smul2 1 p₂ = p₂ := by unfold smul2; ext <;> simp
      simp [U, twoParticleInvMass, hmm, hsm]
    have hind : (fun p₁ : Vec2 => U.indicator (fun _ => (1 : ℝ≥0∞)) (p₁, p₂)) =
        ((fun p₁ : Vec2 => (p₁, p₂)) ⁻¹' U).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext p₁; by_cases h : (p₁, p₂) ∈ U <;> simp [h]
    have hmeas_pre : MeasurableSet ((fun p₁ : Vec2 => (p₁, p₂)) ⁻¹' U) :=
      (measurable_id.prodMk measurable_const) hU_meas
    dsimp only [Pi.zero_apply]
    calc ∫⁻ p₁ : Vec2, U.indicator (fun _ => (1 : ℝ≥0∞)) (p₁, p₂)
        = ∫⁻ p₁ : Vec2, ((fun p₁ : Vec2 => (p₁, p₂)) ⁻¹' U).indicator (fun _ => (1 : ℝ≥0∞)) p₁ :=
          lintegral_congr fun p₁ => congrFun hind p₁
      _ = volume ((fun p₁ : Vec2 => (p₁, p₂)) ⁻¹' U) := by
          rw [lintegral_indicator hmeas_pre, setLIntegral_one]
      _ = 0 := by rw [← heq]; exact hslice
  · -- Strict positivity on every nonempty open `(a, b)` with `2m ≤ a < b`
    intro a b ha hab
    rw [evenPushforwardMeasure, Measure.map_apply hcont.measurable measurableSet_Ioo]
    set mid : ℝ := (a + b) / 2
    have hmid_mem : mid ∈ Set.Ioo a b := ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
    have hmid_ge : 2 * m ≤ mid := by dsimp only [mid]; linarith
    -- Attain `mid` via opposite momenta `p₁ = (q, 0)`, `p₂ = (-q, 0)` with `q = √((mid/2)² - m²)`
    set q : ℝ := Real.sqrt ((mid / 2) ^ 2 - m ^ 2)
    have hq_sq : q ^ 2 = (mid / 2) ^ 2 - m ^ 2 := Real.sq_sqrt (by nlinarith)
    have hatt : twoParticleInvMass m (q, 0) (-q, 0) = mid := by
      unfold twoParticleInvMass omega normSq2 dot2 add2
      have h1 : m ^ 2 + (q * q + 0 * 0) = (mid / 2) ^ 2 := by nlinarith
      have h2 : m ^ 2 + (-q * -q + 0 * 0) = (mid / 2) ^ 2 := by nlinarith
      have h3 : (q + -q) * (q + -q) + (0 + 0) * (0 + 0) = 0 := by ring
      rw [h1, h2, h3, Real.sqrt_sq (by linarith), sub_zero]
      have h4 : (mid / 2 + mid / 2) ^ 2 = mid ^ 2 := by ring
      rw [h4, Real.sqrt_sq (by linarith)]
    have hopen : IsOpen ((fun p : Vec2 × Vec2 => twoParticleInvMass m p.1 p.2) ⁻¹' Set.Ioo a b) :=
      isOpen_Ioo.preimage hcont
    have hne : ((fun p : Vec2 × Vec2 => twoParticleInvMass m p.1 p.2) ⁻¹' Set.Ioo a b).Nonempty :=
      ⟨((q, 0), (-q, 0)), by simpa [hatt] using hmid_mem⟩
    have hvol_pos : 0 < volume ((fun p : Vec2 × Vec2 => twoParticleInvMass m p.1 p.2) ⁻¹' Set.Ioo a b) :=
      hopen.measure_pos volume hne
    by_contra hnotpos
    have hzero : gaussMeasure2 ((fun p : Vec2 × Vec2 => twoParticleInvMass m p.1 p.2) ⁻¹' Set.Ioo a b) = 0 :=
      le_antisymm (not_lt.mp hnotpos) bot_le
    have hv0 := gaussMeasure2_equiv_volume.2 hzero
    exact (ne_of_gt hvol_pos) hv0

/-- **Section 2.3 (Three-Particle Odd Continuum Pushforward Measure):**
For `m > 0`, the pushforward of the strictly positive Gaussian reference measure `gaussMeasure3`
(explicitly mutually AC with `volume` on `Vec2 × Vec2 × Vec2`) under `threeParticleInvMass m` is:
1. **Absolutely continuous** with respect to `volume` on `ℝ` (`oddPushforwardMeasure m ≪ volume`), and
2. **Strictly positive** on every nonempty open subinterval `(a, b)` with `3 * m ≤ a < b`. -/
theorem sec2_odd_pushforward_ac_and_pos (m : ℝ) (hm : 0 < m) :
    oddPushforwardMeasure m ≪ volume ∧
    (∀ a b : ℝ, 3 * m ≤ a → a < b → 0 < oddPushforwardMeasure m (Set.Ioo a b)) := by
  have hcont : Continuous (fun p : Vec2 × Vec2 × Vec2 => threeParticleInvMass m p.1 p.2.1 p.2.2) := by
    unfold threeParticleInvMass omega normSq2 dot2 add2
    fun_prop
  refine ⟨?_, ?_⟩
  · refine Measure.AbsolutelyContinuous.mk fun E hE_meas hE0 => ?_
    rw [oddPushforwardMeasure, Measure.map_apply hcont.measurable hE_meas]
    apply gaussMeasure3_equiv_volume.1
    set U : Set (Vec2 × Vec2 × Vec2) :=
      (fun p : Vec2 × Vec2 × Vec2 => threeParticleInvMass m p.1 p.2.1 p.2.2) ⁻¹' E
    have hU_meas : MeasurableSet U := hcont.measurable hE_meas
    rw [← lintegral_indicator_one hU_meas, Measure.volume_eq_prod]
    change ∫⁻ p : Vec2 × Vec2 × Vec2, U.indicator (fun _ => (1 : ℝ≥0∞)) p ∂(volume.prod volume) = 0
    rw [lintegral_prod_symm _ (measurable_const.indicator hU_meas).aemeasurable]
    refine (lintegral_eq_zero_iff (measurable_const.indicator hU_meas |>.lintegral_prod_left')).mpr
      (ae_of_all _ fun ⟨p₂, p₃⟩ => ?_)
    -- Let `M₂₃ = twoParticleInvMass m p₂ p₃ ≥ 2m > 0` and `p₀ = (m / M₂₃) • (p₂ + p₃)`!
    set E₂₃ : ℝ := omega m p₂ + omega m p₃
    set P₂₃ : Vec2 := add2 p₂ p₃
    have hM₂₃_sq : 4 * m ^ 2 ≤ E₂₃ ^ 2 - normSq2 P₂₃ := by
      have hω₂_sq : omega m p₂ ^ 2 = m ^ 2 + normSq2 p₂ :=
        Real.sq_sqrt (by unfold normSq2 dot2; nlinarith [sq_nonneg p₂.1, sq_nonneg p₂.2])
      have hω₃_sq : omega m p₃ ^ 2 = m ^ 2 + normSq2 p₃ :=
        Real.sq_sqrt (by unfold normSq2 dot2; nlinarith [sq_nonneg p₃.1, sq_nonneg p₃.2])
      have hcs : dot2 p₂ p₃ ^ 2 ≤ normSq2 p₂ * normSq2 p₃ := by
        unfold normSq2 dot2; nlinarith [sq_nonneg (p₂.1 * p₃.2 - p₂.2 * p₃.1)]
      have hprod : m ^ 2 + dot2 p₂ p₃ ≤ omega m p₂ * omega m p₃ := by
        have hnn : 0 ≤ omega m p₂ * omega m p₃ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hsq : (m ^ 2 + dot2 p₂ p₃) ^ 2 ≤ (omega m p₂ * omega m p₃) ^ 2 := by
          rw [mul_pow, hω₂_sq, hω₃_sq]
          have h1 : 0 ≤ normSq2 p₂ := by unfold normSq2 dot2; nlinarith [sq_nonneg p₂.1, sq_nonneg p₂.2]
          have h2 : 0 ≤ normSq2 p₃ := by unfold normSq2 dot2; nlinarith [sq_nonneg p₃.1, sq_nonneg p₃.2]
          have hdiff : (m ^ 2 + normSq2 p₂) * (m ^ 2 + normSq2 p₃) - (m ^ 2 + dot2 p₂ p₃) ^ 2 =
              m ^ 2 * (normSq2 p₂ - 2 * dot2 p₂ p₃ + normSq2 p₃) + (normSq2 p₂ * normSq2 p₃ - dot2 p₂ p₃ ^ 2) := by ring
          have hsub : 0 ≤ normSq2 p₂ - 2 * dot2 p₂ p₃ + normSq2 p₃ := by
            unfold normSq2 dot2; nlinarith [sq_nonneg (p₂.1 - p₃.1), sq_nonneg (p₂.2 - p₃.2)]
          nlinarith
        nlinarith [sq_nonneg (m ^ 2 + dot2 p₂ p₃)]
      have hP_sq : normSq2 P₂₃ = normSq2 p₂ + 2 * dot2 p₂ p₃ + normSq2 p₃ := by
        unfold P₂₃ normSq2 dot2 add2; ring
      dsimp only [E₂₃]; rw [hP_sq]
      nlinarith [hω₂_sq, hω₃_sq, hprod]
    set M₂₃ : ℝ := Real.sqrt (E₂₃ ^ 2 - normSq2 P₂₃)
    have hM₂₃_pos : 0 < M₂₃ := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hm])
    have hM₂₃_eq : M₂₃ ^ 2 = E₂₃ ^ 2 - normSq2 P₂₃ := Real.sq_sqrt (by nlinarith [sq_pos_of_pos hm])
    set p₀ : Vec2 := smul2 (m / M₂₃) P₂₃
    have hP₀_eq : smul2 (M₂₃ / m) p₀ = P₂₃ := by
      unfold p₀ smul2
      ext <;> dsimp <;> field_simp [ne_of_gt hm, ne_of_gt hM₂₃_pos]
    have hE₀_eq : (M₂₃ / m) * omega m p₀ = E₂₃ := by
      have hE₂₃_pos : 0 < E₂₃ := add_pos (Real.sqrt_pos.mpr (by unfold normSq2 dot2; nlinarith [sq_nonneg p₂.1, sq_nonneg p₂.2]))
        (Real.sqrt_pos.mpr (by unfold normSq2 dot2; nlinarith [sq_nonneg p₃.1, sq_nonneg p₃.2]))
      have hsq : ((M₂₃ / m) * omega m p₀) ^ 2 = E₂₃ ^ 2 := by
        have hω₀_sq : omega m p₀ ^ 2 = m ^ 2 + normSq2 p₀ :=
          Real.sq_sqrt (by unfold normSq2 dot2; nlinarith [sq_nonneg p₀.1, sq_nonneg p₀.2])
        have hp₀_sq : normSq2 p₀ = (m / M₂₃) ^ 2 * normSq2 P₂₃ := by
          unfold p₀ normSq2 dot2 smul2; ring
        rw [mul_pow, hω₀_sq, hp₀_sq]
        have hcalc : (M₂₃ / m) ^ 2 * (m ^ 2 + (m / M₂₃) ^ 2 * normSq2 P₂₃) = M₂₃ ^ 2 + normSq2 P₂₃ := by
          field_simp [ne_of_gt hm, ne_of_gt hM₂₃_pos]
        rw [hcalc, hM₂₃_eq]; ring
      have hnn : 0 ≤ (M₂₃ / m) * omega m p₀ := mul_nonneg (div_nonneg (le_of_lt hM₂₃_pos) (le_of_lt hm)) (Real.sqrt_nonneg _)
      nlinarith
    have hslice := volume_slice_invMass_null m M₂₃ hm hM₂₃_pos p₀ E hE_meas hE0
    have heq : { p₁ : Vec2 | Real.sqrt ((omega m p₁ + (M₂₃ / m) * omega m p₀) ^ 2 -
        normSq2 (add2 p₁ (smul2 (M₂₃ / m) p₀))) ∈ E } =
        (fun p₁ : Vec2 => (p₁, (p₂, p₃))) ⁻¹' U := by
      ext p₁
      rw [hE₀_eq, hP₀_eq]
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, U, threeParticleInvMass, E₂₃, P₂₃]
      have hadd1 : omega m p₁ + (omega m p₂ + omega m p₃) = omega m p₁ + omega m p₂ + omega m p₃ := by ring
      have hadd2 : add2 p₁ (add2 p₂ p₃) = add2 (add2 p₁ p₂) p₃ := by unfold add2; ext <;> dsimp <;> ring
      rw [hadd1, hadd2]
    have hind : (fun p₁ : Vec2 => U.indicator (fun _ => (1 : ℝ≥0∞)) (p₁, (p₂, p₃))) =
        ((fun p₁ : Vec2 => (p₁, (p₂, p₃))) ⁻¹' U).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext p₁; by_cases h : (p₁, (p₂, p₃)) ∈ U <;> simp [h]
    have hmeas_pre : MeasurableSet ((fun p₁ : Vec2 => (p₁, (p₂, p₃))) ⁻¹' U) :=
      (measurable_id.prodMk measurable_const) hU_meas
    dsimp only [Pi.zero_apply]
    calc ∫⁻ p₁ : Vec2, U.indicator (fun _ => (1 : ℝ≥0∞)) (p₁, (p₂, p₃))
        = ∫⁻ p₁ : Vec2, ((fun p₁ : Vec2 => (p₁, (p₂, p₃))) ⁻¹' U).indicator (fun _ => (1 : ℝ≥0∞)) p₁ :=
          lintegral_congr fun p₁ => congrFun hind p₁
      _ = volume ((fun p₁ : Vec2 => (p₁, (p₂, p₃))) ⁻¹' U) := by
          rw [lintegral_indicator hmeas_pre, setLIntegral_one]
      _ = 0 := by rw [← heq]; exact hslice
  · intro a b ha hab
    rw [oddPushforwardMeasure, Measure.map_apply hcont.measurable measurableSet_Ioo]
    set mid : ℝ := (a + b) / 2
    have hmid_mem : mid ∈ Set.Ioo a b := ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
    have hmid_ge : 3 * m ≤ mid := by dsimp only [mid]; linarith
    set q : ℝ := Real.sqrt (((mid - m) / 2) ^ 2 - m ^ 2)
    have hq_sq : q ^ 2 = ((mid - m) / 2) ^ 2 - m ^ 2 := Real.sq_sqrt (by nlinarith)
    have hatt : threeParticleInvMass m (q, 0) (-q, 0) (0, 0) = mid := by
      unfold threeParticleInvMass omega normSq2 dot2 add2
      have h1 : m ^ 2 + (q * q + 0 * 0) = ((mid - m) / 2) ^ 2 := by nlinarith
      have h2 : m ^ 2 + (-q * -q + 0 * 0) = ((mid - m) / 2) ^ 2 := by nlinarith
      have h3 : m ^ 2 + (0 * 0 + 0 * 0) = m ^ 2 := by ring
      have h4 : (q + -q + 0) * (q + -q + 0) + (0 + 0 + 0) * (0 + 0 + 0) = 0 := by ring
      rw [h1, h2, h3, h4, Real.sqrt_sq (by linarith), Real.sqrt_sq (le_of_lt hm), sub_zero]
      have h5 : ((mid - m) / 2 + (mid - m) / 2 + m) ^ 2 = mid ^ 2 := by ring
      rw [h5, Real.sqrt_sq (by linarith)]
    have hopen : IsOpen ((fun p : Vec2 × Vec2 × Vec2 => threeParticleInvMass m p.1 p.2.1 p.2.2) ⁻¹' Set.Ioo a b) :=
      isOpen_Ioo.preimage hcont
    have hne : ((fun p : Vec2 × Vec2 × Vec2 => threeParticleInvMass m p.1 p.2.1 p.2.2) ⁻¹' Set.Ioo a b).Nonempty :=
      ⟨((q, 0), (-q, 0), (0, 0)), by simpa [hatt] using hmid_mem⟩
    have hvol_pos : 0 < volume ((fun p : Vec2 × Vec2 × Vec2 => threeParticleInvMass m p.1 p.2.1 p.2.2) ⁻¹' Set.Ioo a b) := by
      obtain ⟨u, v, hu_open, hv_open, hu_mem, hv_mem, huv_sub⟩ :=
        isOpen_prod_iff.mp hopen (q, 0) ((-q, 0), (0, 0)) (by simpa [hatt] using hmid_mem)
      have hpos_u : 0 < volume u := hu_open.measure_pos volume ⟨(q, 0), hu_mem⟩
      have hpos_v : 0 < volume v := hv_open.measure_pos volume ⟨((-q, 0), (0, 0)), hv_mem⟩
      have hprod_pos : 0 < volume (u ×ˢ v) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_pos (ne_of_gt hpos_u) (ne_of_gt hpos_v)
      exact lt_of_lt_of_le hprod_pos (measure_mono huv_sub)
    by_contra hnotpos
    have hzero : gaussMeasure3 ((fun p : Vec2 × Vec2 × Vec2 => threeParticleInvMass m p.1 p.2.1 p.2.2) ⁻¹' Set.Ioo a b) = 0 :=
      le_antisymm (not_lt.mp hnotpos) bot_le
    have hv0 := gaussMeasure3_equiv_volume.2 hzero
    exact (ne_of_gt hvol_pos) hv0

end

end IsingNontrivialScattering.Proofs
