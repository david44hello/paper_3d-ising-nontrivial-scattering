-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Proofs.Sec3Margin
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology

/-! ### Section 4: Geometric-Mean Decay Margin, 3D Yukawa Pole Integral, and Cube-Convolution Deduction

We prove the core internal analytic deductions of Section 4:
1. **Geometric-mean two-current decay margin (`sec4_geom_mean_decay`) & actual pair-bound
   integrability (`sec4_D_dens_integrable_from_pair_bounds`):** From the continuum pair majorants
   Eq. (4.3) (`0 ≤ D ≤ G(x₁ - x₃) G(x₂ - x₄)` and `0 ≤ D ≤ G(x₁ - x₂) G(x₃ - x₄)` a.e., derived
   from Huang Hexagon 2612.02399v2 Eq. (2.5)) with weights `(1 - η, η)` (`0 < η < 1 - max_i |q_i| / m`),
   weighted AM-GM and measure-preserving shears prove genuine `Integrable` for `L_q D`.
2. **Exact 3D Yukawa pole integral (`sec4_yukawa_pole_radial`, `sec4_yukawa_pole_uniform_error`,
   `sec4_yukawa_L_integrable_and_pos`, `sec4_B_integrable_pos_tendsto`):** Using cylindrical
   coordinates and `O(3)` rotation invariance on `Vec3`, proves
   `∫ x : Vec3, exp(a · x) * yukawaKernel m x = 1 / (m² - |a|²)` for `|a| < m`, uniform `O(1)`
   pole error and strict positivity of `L(a)` from Zenodo 25438636 Thm. 1.1 at infinity plus local `L¹`,
   and integrability, positivity, and `r ↑ 1` continuity of `B(a) = ∫ e^{a·x} G(x)² dx` for
   `|a| < 2m` from the Section 4 local `L²` bound plus the Yukawa tail.
3. **Concrete cube-cutoff convolution deduction (`sec4_cubeLaplace_tendsto`, `sec4_cubeConv_bounds`,
   `sec4_cube_lhs_lower`, `sec4_cube_DN_upper`, `sec4_cube_RN_upper`,
   `sec4_cube_convolution_to_bound`):** From the continuum weighted four-current inequality Eq. (4.4)
   (`eq:weightedrows`, derived from Huang Hexagon 2612.02399v2 Prop. 2.2, Eq. (2.13)) on
   `C_N = [-N, N]³`, proves the outer/inner convolution bounds, transversal expansion, and volume
   cancellation feeding Lemma 4.1. -/

/-! #### Part 1: Geometric-Mean Two-Current Decay Margin (Eq. (4.3)) -/

private lemma normSq3_nonneg' (a : Vec3) : 0 ≤ normSq3 a := by
  unfold normSq3 dot3
  nlinarith [sq_nonneg a.1, sq_nonneg a.2.1, sq_nonneg a.2.2]

private lemma norm3_nonneg' (a : Vec3) : 0 ≤ norm3 a := Real.sqrt_nonneg _

private lemma norm3_sq' (a : Vec3) : norm3 a ^ 2 = normSq3 a :=
  Real.sq_sqrt (normSq3_nonneg' a)

private lemma abs_dot3_le' (a b : Vec3) : |dot3 a b| ≤ norm3 a * norm3 b := by
  have hsq : dot3 a b ^ 2 ≤ normSq3 a * normSq3 b := by
    unfold normSq3 dot3
    nlinarith [sq_nonneg (a.1 * b.2.1 - a.2.1 * b.1),
               sq_nonneg (a.1 * b.2.2 - a.2.2 * b.1),
               sq_nonneg (a.2.1 * b.2.2 - a.2.2 * b.2.1)]
  have hmul : 0 ≤ norm3 a * norm3 b := mul_nonneg (norm3_nonneg' a) (norm3_nonneg' b)
  rw [← abs_of_nonneg hmul]
  exact sq_le_sq.mp (by rw [mul_pow, norm3_sq', norm3_sq']; exact hsq)

private lemma dist3_symm' (a b : Vec3) : dist3 a b = dist3 b a := by
  unfold dist3 norm3
  congr 1
  unfold normSq3 dot3 sub3; ring

private lemma dist3_triangle' (a b c : Vec3) : dist3 a c ≤ dist3 a b + dist3 b c := by
  have hnn : 0 ≤ dist3 a b + dist3 b c := add_nonneg (norm3_nonneg' _) (norm3_nonneg' _)
  have hcs := abs_dot3_le' (sub3 a b) (sub3 b c)
  have hsq : normSq3 (sub3 a c) ≤ (dist3 a b + dist3 b c) ^ 2 := by
    have hexp : normSq3 (sub3 a c) =
        normSq3 (sub3 a b) + normSq3 (sub3 b c) + 2 * dot3 (sub3 a b) (sub3 b c) := by
      unfold normSq3 dot3 sub3; ring
    rw [hexp, add_sq, dist3, dist3, norm3_sq', norm3_sq']
    linarith [le_abs_self (dot3 (sub3 a b) (sub3 b c))]
  exact (Real.sqrt_le_iff).mpr ⟨hnn, hsq⟩

private lemma fourDiam_le_cycle (x : Fin 4 → Vec3) :
    fourDiam x ≤ dist3 (x 0) (x 2) + dist3 (x 1) (x 3) +
      dist3 (x 0) (x 1) + dist3 (x 2) (x 3) := by
  have d01 : 0 ≤ dist3 (x 0) (x 1) := norm3_nonneg' _
  have d02 : 0 ≤ dist3 (x 0) (x 2) := norm3_nonneg' _
  have d13 : 0 ≤ dist3 (x 1) (x 3) := norm3_nonneg' _
  have d23 : 0 ≤ dist3 (x 2) (x 3) := norm3_nonneg' _
  have h03 : dist3 (x 0) (x 3) ≤ dist3 (x 0) (x 1) + dist3 (x 1) (x 3) :=
    dist3_triangle' (x 0) (x 1) (x 3)
  have h12 : dist3 (x 1) (x 2) ≤ dist3 (x 1) (x 0) + dist3 (x 0) (x 2) :=
    dist3_triangle' (x 1) (x 0) (x 2)
  rw [dist3_symm' (x 1) (x 0)] at h12
  unfold fourDiam
  refine max_le (max_le (by linarith) (by linarith))
    (max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith)))

/-- **Section 4 (Geometric-Mean Two-Current Decay Margin, Eq. (4.3)):**
For opposite pairs `q₀ = -q₂`, `q₁ = -q₃` with `max(|q₀|, |q₁|) < m` and
`0 < η < 1 - max(|q₀|, |q₁|) / m`, the geometric-mean `(1 - η, η)` combination of the
`13|24` and `12|34` pair majorants leaves a strictly positive exponential margin
`δ = min((1 - η) m - max(|q₀|, |q₁|), η m) > 0` in the four-point diameter. -/
theorem sec4_geom_mean_decay
    (m η : ℝ) (q : Fin 4 → Vec3)
    (hm : 0 < m)
    (hq02 : q 0 = neg3 (q 2)) (hq13 : q 1 = neg3 (q 3))
    (hη_pos : 0 < η)
    (hη_lt : η < 1 - max (norm3 (q 0)) (norm3 (q 1)) / m) :
    let qMax := max (norm3 (q 0)) (norm3 (q 1))
    let δ := min ((1 - η) * m - qMax) (η * m)
    0 < δ ∧ ∀ x : Fin 4 → Vec3,
      (∑ i : Fin 4, dot3 (q i) (x i)) -
        ((1 - η) * m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) +
         η * m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3))) ≤
        -δ * fourDiam x := by
  intro qMax δ
  have h1 : qMax < (1 - η) * m := by
    have : η * m < (1 - qMax / m) * m := mul_lt_mul_of_pos_right hη_lt hm
    have hmul : (1 - qMax / m) * m = m - qMax := by field_simp [ne_of_gt hm]
    linarith
  have hδ_pos : 0 < δ := lt_min (by linarith) (mul_pos hη_pos hm)
  refine ⟨hδ_pos, fun x => ?_⟩
  have hpair : (∑ i : Fin 4, dot3 (q i) (x i)) =
      dot3 (q 0) (sub3 (x 0) (x 2)) + dot3 (q 1) (sub3 (x 1) (x 3)) := by
    rw [Fin.sum_univ_four]
    have hq2 : q 2 = neg3 (q 0) := by
      rw [hq02]; unfold neg3; ext <;> dsimp <;> ring
    have hq3 : q 3 = neg3 (q 1) := by
      rw [hq13]; unfold neg3; ext <;> dsimp <;> ring
    rw [hq2, hq3]; unfold dot3 sub3 neg3; ring
  have hW : dot3 (q 0) (sub3 (x 0) (x 2)) + dot3 (q 1) (sub3 (x 1) (x 3)) ≤
      qMax * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) := by
    have h0 : dot3 (q 0) (sub3 (x 0) (x 2)) ≤ qMax * dist3 (x 0) (x 2) :=
      calc dot3 (q 0) (sub3 (x 0) (x 2))
          ≤ |dot3 (q 0) (sub3 (x 0) (x 2))| := le_abs_self _
        _ ≤ norm3 (q 0) * dist3 (x 0) (x 2) := abs_dot3_le' _ _
        _ ≤ qMax * dist3 (x 0) (x 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm3_nonneg' _)
    have h1' : dot3 (q 1) (sub3 (x 1) (x 3)) ≤ qMax * dist3 (x 1) (x 3) :=
      calc dot3 (q 1) (sub3 (x 1) (x 3))
          ≤ |dot3 (q 1) (sub3 (x 1) (x 3))| := le_abs_self _
        _ ≤ norm3 (q 1) * dist3 (x 1) (x 3) := abs_dot3_le' _ _
        _ ≤ qMax * dist3 (x 1) (x 3) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm3_nonneg' _)
    linarith
  have hδ1 : δ ≤ (1 - η) * m - qMax := min_le_left _ _
  have hδ2 : δ ≤ η * m := min_le_right _ _
  have hnn1 : 0 ≤ dist3 (x 0) (x 2) + dist3 (x 1) (x 3) :=
    add_nonneg (norm3_nonneg' _) (norm3_nonneg' _)
  have hnn2 : 0 ≤ dist3 (x 0) (x 1) + dist3 (x 2) (x 3) :=
    add_nonneg (norm3_nonneg' _) (norm3_nonneg' _)
  have hcyc := fourDiam_le_cycle x
  rw [hpair]
  have hstep1 : δ * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) ≤
      ((1 - η) * m - qMax) * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) :=
    mul_le_mul_of_nonneg_right hδ1 hnn1
  have hstep2 : δ * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3)) ≤
      (η * m) * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3)) :=
    mul_le_mul_of_nonneg_right hδ2 hnn2
  have hstep3 : δ * fourDiam x ≤
      δ * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3) + dist3 (x 0) (x 1) + dist3 (x 2) (x 3)) :=
    mul_le_mul_of_nonneg_left hcyc (le_of_lt hδ_pos)
  linarith

/-! #### Part 2: Exact 3D Yukawa Pole Integral (Eq. (4.1)) via Cylindrical Coordinates

The 3D Yukawa kernel `yukawaKernel` is defined in `Defs/Core.lean`. -/

private lemma hasDerivAt_radial_yukawa (m t ρ : ℝ) (hm : 0 < m) (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ => -Real.exp (-m * Real.sqrt (t ^ 2 + x ^ 2)) / m)
      (ρ * (Real.exp (-m * Real.sqrt (t ^ 2 + ρ ^ 2)) / Real.sqrt (t ^ 2 + ρ ^ 2))) ρ := by
  have hpos : 0 < t ^ 2 + ρ ^ 2 := by positivity
  have hne : t ^ 2 + ρ ^ 2 ≠ 0 := ne_of_gt hpos
  have hsqrt_ne : Real.sqrt (t ^ 2 + ρ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have h1 : HasDerivAt (fun x : ℝ => t ^ 2 + x ^ 2) (2 * ρ) ρ := by
    have := (hasDerivAt_pow 2 ρ).const_add (t ^ 2)
    simpa using this
  have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (t ^ 2 + x ^ 2))
      (2 * ρ / (2 * Real.sqrt (t ^ 2 + ρ ^ 2))) ρ := by
    have hs := (Real.hasDerivAt_sqrt hne).comp ρ h1
    have hval : 1 / (2 * Real.sqrt (t ^ 2 + ρ ^ 2)) * (2 * ρ) =
        2 * ρ / (2 * Real.sqrt (t ^ 2 + ρ ^ 2)) := by ring
    rw [hval] at hs
    exact hs
  have h3 : HasDerivAt (fun x : ℝ => -m * Real.sqrt (t ^ 2 + x ^ 2))
      (-m * (2 * ρ / (2 * Real.sqrt (t ^ 2 + ρ ^ 2)))) ρ := h2.const_mul (-m)
  have h4 : HasDerivAt (fun x : ℝ => Real.exp (-m * Real.sqrt (t ^ 2 + x ^ 2)))
      (Real.exp (-m * Real.sqrt (t ^ 2 + ρ ^ 2)) *
        (-m * (2 * ρ / (2 * Real.sqrt (t ^ 2 + ρ ^ 2))))) ρ := h3.exp
  have h5 : HasDerivAt (fun x : ℝ => -Real.exp (-m * Real.sqrt (t ^ 2 + x ^ 2)) / m)
      (-(Real.exp (-m * Real.sqrt (t ^ 2 + ρ ^ 2)) *
        (-m * (2 * ρ / (2 * Real.sqrt (t ^ 2 + ρ ^ 2))))) / m) ρ := h4.neg.div_const m
  convert h5 using 1
  field_simp [ne_of_gt hm, hsqrt_ne]

private lemma tendsto_radial_yukawa_zero (m t : ℝ) :
    Tendsto (fun ρ : ℝ => -Real.exp (-m * Real.sqrt (t ^ 2 + ρ ^ 2)) / m)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.exp (-m * |t|) / m)) := by
  have hcont : ContinuousAt (fun ρ : ℝ => -Real.exp (-m * Real.sqrt (t ^ 2 + ρ ^ 2)) / m) 0 := by
    refine ContinuousAt.div_const (ContinuousAt.neg (Real.continuous_exp.continuousAt.comp ?_)) m
    exact continuousAt_const.mul (ContinuousAt.sqrt (continuousAt_const.add (continuousAt_id.pow 2)))
  have hval : -Real.exp (-m * Real.sqrt (t ^ 2 + (0 : ℝ) ^ 2)) / m = -Real.exp (-m * |t|) / m := by
    simp [Real.sqrt_sq_eq_abs]
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_radial_yukawa_top (m t : ℝ) (hm : 0 < m) :
    Tendsto (fun ρ : ℝ => -Real.exp (-m * Real.sqrt (t ^ 2 + ρ ^ 2)) / m) atTop (nhds 0) := by
  have hsqrt_top : Tendsto (fun ρ : ℝ => -m * Real.sqrt (t ^ 2 + ρ ^ 2)) atTop atBot := by
    have hge : ∀ᶠ ρ : ℝ in atTop, m * ρ ≤ m * Real.sqrt (t ^ 2 + ρ ^ 2) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hm)
      calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρ).symm
        _ ≤ Real.sqrt (t ^ 2 + ρ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
    have htop : Tendsto (fun ρ : ℝ => m * ρ) atTop atTop :=
      Tendsto.const_mul_atTop hm tendsto_id
    have htop2 : Tendsto (fun ρ : ℝ => m * Real.sqrt (t ^ 2 + ρ ^ 2)) atTop atTop :=
      tendsto_atTop_mono' atTop hge htop
    have hneg : Tendsto (fun ρ : ℝ => -(m * Real.sqrt (t ^ 2 + ρ ^ 2))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp htop2
    simpa [neg_mul] using hneg
  have hexp0 : Tendsto (fun ρ : ℝ => Real.exp (-m * Real.sqrt (t ^ 2 + ρ ^ 2))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hsqrt_top
  simpa using (hexp0.neg.div_const m)

/-- Exact 1D radial antiderivative and integrability on `(0, ∞)`. -/
private lemma integral_Ioi_radial_yukawa (m t : ℝ) (hm : 0 < m) (ht : t ≠ 0) :
    IntegrableOn (fun ρ : ℝ =>
      ρ * (Real.exp (-m * Real.sqrt (t ^ 2 + ρ ^ 2)) / Real.sqrt (t ^ 2 + ρ ^ 2)))
      (Set.Ioi 0) volume ∧
    (∫ ρ in Set.Ioi (0 : ℝ),
      ρ * (Real.exp (-m * Real.sqrt (t ^ 2 + ρ ^ 2)) / Real.sqrt (t ^ 2 + ρ ^ 2))) =
      Real.exp (-m * |t|) / m := by
  have hderiv : ∀ ρ ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -Real.exp (-m * Real.sqrt (t ^ 2 + x ^ 2)) / m)
        (ρ * (Real.exp (-m * Real.sqrt (t ^ 2 + ρ ^ 2)) / Real.sqrt (t ^ 2 + ρ ^ 2))) ρ :=
    fun ρ _ => hasDerivAt_radial_yukawa m t ρ hm ht
  have hnn : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      0 ≤ ρ * (Real.exp (-m * Real.sqrt (t ^ 2 + ρ ^ 2)) / Real.sqrt (t ^ 2 + ρ ^ 2)) :=
    fun ρ hρ => by have hρ' : 0 < ρ := hρ; positivity
  have hFinf := tendsto_radial_yukawa_top m t hm
  have hint := integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_radial_yukawa m t 0 hm ht).continuousAt.continuousWithinAt
    (fun ρ hρ => hderiv ρ (le_of_lt hρ)) hnn hFinf
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hFinf
  have h0 : -Real.exp (-m * Real.sqrt (t ^ 2 + (0 : ℝ) ^ 2)) / m = -Real.exp (-m * |t|) / m := by
    simp [Real.sqrt_sq_eq_abs]
  rw [h0] at hval
  exact ⟨hint, by simpa [neg_div] using hval⟩

/-- Exact 2D slice integral for fixed `t ≠ 0`:
`∫ y : Vec2, yukawaKernel m (t, y) = exp(-m |t|) / (2 m)`. -/
private lemma integral_slice_yukawa (m t : ℝ) (hm : 0 < m) (ht : t ≠ 0) :
    Integrable (fun y : Vec2 => yukawaKernel m (t, y)) volume ∧
    (∫ y : Vec2, yukawaKernel m (t, y)) = Real.exp (-m * |t|) / (2 * m) := by
  have hrad := integral_Ioi_radial_yukawa m t hm ht
  have hnorm_pol : ∀ p : ℝ × ℝ, p ∈ polarCoord.target →
      norm3 (t, polarCoord.symm p) = Real.sqrt (t ^ 2 + p.1 ^ 2) := by
    rintro ⟨ρ, θ⟩ _
    unfold norm3 normSq3 dot3
    simp only [polarCoord_symm_apply]
    congr 1
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    calc t * t + ρ * Real.cos θ * (ρ * Real.cos θ) + ρ * Real.sin θ * (ρ * Real.sin θ)
        = t ^ 2 + ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = t ^ 2 + ρ ^ 2 * 1 := by rw [hcs]
      _ = t ^ 2 + ρ ^ 2 := by ring
  let g : ℝ → ℝ := fun ρ =>
    ρ * (Real.exp (-m * Real.sqrt (t ^ 2 + ρ ^ 2)) / (4 * Real.pi * Real.sqrt (t ^ 2 + ρ ^ 2)))
  have hg_int : IntegrableOn g (Set.Ioi 0) volume := by
    have h1 := hrad.1.div_const (4 * Real.pi)
    have heq : g = fun ρ => ρ * (Real.exp (-m * Real.sqrt (t ^ 2 + ρ ^ 2)) / Real.sqrt (t ^ 2 + ρ ^ 2)) / (4 * Real.pi) := by
      ext ρ; simp only [g]; ring
    rw [heq]; exact h1
  have hconst_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (-Real.pi) Real.pi) volume :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ => g p.1 * (1 : ℝ)) polarCoord.target volume := by
    unfold IntegrableOn
    rw [show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from rfl,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hg_int.mul_prod hconst_int
  have hpol_eq : ∀ p ∈ polarCoord.target,
      p.1 • yukawaKernel m (t, polarCoord.symm p) = g p.1 * 1 := by
    intro p hp
    simp only [smul_eq_mul, yukawaKernel, hnorm_pol p hp, g, mul_one]
  have hpol_int : IntegrableOn (fun p : ℝ × ℝ => p.1 • yukawaKernel m (t, polarCoord.symm p))
      polarCoord.target volume :=
    hprod_int.congr_fun (fun p hp => (hpol_eq p hp).symm) polarCoord.open_target.measurableSet
  -- Transfer integrability back to `ℝ × ℝ` via `lintegral_comp_polarCoord_symm`
  have hint_slice : Integrable (fun y : Vec2 => yukawaKernel m (t, y)) volume := by
    have hmeas : AEStronglyMeasurable (fun y : Vec2 => yukawaKernel m (t, y)) volume := by
      have hcont : Continuous (fun y : Vec2 => yukawaKernel m (t, y)) := by
        unfold yukawaKernel norm3 normSq3 dot3
        refine Continuous.div ?_ ?_ ?_
        · exact Real.continuous_exp.comp (continuous_const.mul (Continuous.sqrt
            (((continuous_const.mul continuous_const).add (continuous_fst.mul continuous_fst)).add
              (continuous_snd.mul continuous_snd))))
        · exact continuous_const.mul (Continuous.sqrt
            (((continuous_const.mul continuous_const).add (continuous_fst.mul continuous_fst)).add
              (continuous_snd.mul continuous_snd)))
        · intro y
          have hpos : 0 < t * t + y.1 * y.1 + y.2 * y.2 := by nlinarith [sq_pos_of_ne_zero ht]
          exact mul_ne_zero (mul_ne_zero four_ne_zero (ne_of_gt Real.pi_pos))
            (ne_of_gt (Real.sqrt_pos.mpr hpos))
      exact hcont.aestronglyMeasurable
    have hnn_y : ∀ y : Vec2, 0 ≤ yukawaKernel m (t, y) := fun y => by
      unfold yukawaKernel; positivity [norm3_nonneg' (t, y), Real.pi_pos]
    have hlint : ∫⁻ y : Vec2, ENNReal.ofReal (yukawaKernel m (t, y)) ≠ ⊤ := by
      have hlp := lintegral_comp_polarCoord_symm (fun y : ℝ × ℝ => ENNReal.ofReal (yukawaKernel m (t, y)))
      rw [← hlp]
      have hfin := hpol_int.2
      have hle : (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • ENNReal.ofReal (yukawaKernel m (t, polarCoord.symm p))) =
          ∫⁻ p in polarCoord.target, ‖p.1 • yukawaKernel m (t, polarCoord.symm p)‖ₑ := by
        refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
        have hp1 : 0 ≤ p.1 := le_of_lt hp.1
        have hky : 0 ≤ yukawaKernel m (t, polarCoord.symm p) := hnn_y _
        rw [smul_eq_mul, smul_eq_mul, ← ENNReal.ofReal_mul hp1, Real.enorm_eq_ofReal (mul_nonneg hp1 hky)]
      rw [hle]
      exact ne_of_lt hfin
    refine ⟨hmeas, ?_⟩
    have hnorm : (∫⁻ y : Vec2, ‖yukawaKernel m (t, y)‖ₑ) =
        ∫⁻ y : Vec2, ENNReal.ofReal (yukawaKernel m (t, y)) :=
      lintegral_congr fun y => Real.enorm_eq_ofReal (hnn_y y)
    rw [HasFiniteIntegral, hnorm]
    exact lt_top_iff_ne_top.mpr hlint
  have hval : (∫ y : Vec2, yukawaKernel m (t, y)) = Real.exp (-m * |t|) / (2 * m) := by
    rw [← integral_comp_polarCoord_symm]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpol_eq]
    rw [show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from rfl,
      Measure.volume_eq_prod]
    have hmul := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      g (fun _ : ℝ => (1 : ℝ)) (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)
    rw [hmul]
    have h1 : (∫ θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
      simp
      have hpi : 0 ≤ Real.pi + Real.pi := by linarith [Real.pi_pos]
      rw [max_eq_left hpi]; ring
    have h2 : (∫ ρ in Set.Ioi (0 : ℝ), g ρ) = Real.exp (-m * |t|) / (4 * Real.pi * m) := by
      have hg_eq : (fun ρ => g ρ) = fun ρ =>
          (1 / (4 * Real.pi)) * (ρ * (Real.exp (-m * Real.sqrt (t ^ 2 + ρ ^ 2)) / Real.sqrt (t ^ 2 + ρ ^ 2))) := by
        ext ρ; simp only [g]; ring
      rw [hg_eq, integral_const_mul, hrad.2]
      ring
    rw [h1, h2]
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt hm]
    norm_num
  exact ⟨hint_slice, hval⟩

/-- Exact 1D exponential integral `∫_{t > 0} exp(-c * t) dt = 1 / c` for `c > 0`. -/
private lemma integral_Ioi_exp_neg (c : ℝ) (hc : 0 < c) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t)) = 1 / c := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -Real.exp (-c * x) / c) (Real.exp (-c * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -c * x) (-c) t := by simpa using (hasDerivAt_id t).const_mul (-c)
    have h2 : HasDerivAt (fun x : ℝ => -Real.exp (-c * x) / c) (-(Real.exp (-c * t) * (-c)) / c) t :=
      h1.exp.neg.div_const c
    convert h2 using 1; field_simp [ne_of_gt hc]
  have hinf : Tendsto (fun x : ℝ => -Real.exp (-c * x) / c) atTop (nhds 0) := by
    have ht1 : Tendsto (fun x : ℝ => -c * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp ht1).neg.div_const c
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun t _ => le_of_lt (Real.exp_pos _)) hinf
  simpa [neg_div] using hval

private lemma integral_Iic_exp_pos (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.exp (c * t)) (Set.Iic 0) volume ∧
    (∫ t in Set.Iic (0 : ℝ), Real.exp (c * t)) = 1 / c := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := Measure.measurePreserving_neg volume
  have hpos_int : IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Set.Ici 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).congr_set_ae Ioi_ae_eq_Ici.symm
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by ext t; simp
  have hint : IntegrableOn (fun t : ℝ => Real.exp (c * t)) (Set.Iic 0) volume := by
    have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ici 0)
      (f := fun t => Real.exp (-c * t))).mpr hpos_int
    rw [hpre] at h1
    refine h1.congr_fun (fun t _ => ?_) measurableSet_Iic
    simp only [Function.comp_apply, mul_neg, neg_mul, neg_neg]
  have hval : (∫ t in Set.Iic (0 : ℝ), Real.exp (c * t)) = 1 / c := by
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun t => Real.exp (-c * t)) (Set.Ici 0)
    rw [hpre] at h1
    have hcongr : (∫ t in Set.Iic (0 : ℝ), Real.exp (c * t)) =
        ∫ t in Set.Iic (0 : ℝ), Real.exp (-c * -t) :=
      setIntegral_congr_fun measurableSet_Iic fun t _ => by simp only [mul_neg, neg_mul, neg_neg]
    rw [hcongr, h1, setIntegral_congr_set Ioi_ae_eq_Ici.symm, integral_Ioi_exp_neg c hc]
  exact ⟨hint, hval⟩

/-- Exact 1D Laplace transform of `exp(-m |t|) / (2m)` for `|α| < m`:
`∫ t : ℝ, exp(α t) * (exp(-m |t|) / (2m)) = 1 / (m² - α²)`. -/
private lemma integral_laplace_exp_abs (m α : ℝ) (hm : 0 < m) (hα : |α| < m) :
    Integrable (fun t : ℝ => Real.exp (α * t) * (Real.exp (-m * |t|) / (2 * m))) volume ∧
    (∫ t : ℝ, Real.exp (α * t) * (Real.exp (-m * |t|) / (2 * m))) = 1 / (m ^ 2 - α ^ 2) := by
  have hma : 0 < m - α := by linarith [(abs_lt.mp hα).2]
  have hpa : 0 < m + α := by linarith [(abs_lt.mp hα).1]
  have hpos_int : IntegrableOn (fun t : ℝ => Real.exp (-(m - α) * t)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hpos_val : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m - α) * t)) = 1 / (m - α) :=
    integral_Ioi_exp_neg (m - α) hma
  have hneg_pair := integral_Iic_exp_pos (m + α) hpa
  let f : ℝ → ℝ := fun t => Real.exp (α * t) * (Real.exp (-m * |t|) / (2 * m))
  have hf_pos : IntegrableOn f (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(m - α) * t) / (2 * m)) (Set.Ioi 0) volume :=
      hpos_int.div_const (2 * m)
    refine IntegrableOn.congr_fun h1 (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 ≤ t := le_of_lt ht
    simp only [f, abs_of_nonneg ht0]
    rw [mul_div_assoc', ← Real.exp_add]
    congr 2; ring
  have hf_neg : IntegrableOn f (Set.Iic 0) volume := by
    have h2 : IntegrableOn (fun t : ℝ => Real.exp ((m + α) * t) / (2 * m)) (Set.Iic 0) volume :=
      hneg_pair.1.div_const (2 * m)
    refine IntegrableOn.congr_fun h2 (fun t ht => ?_) measurableSet_Iic
    have ht0 : t ≤ 0 := ht
    simp only [f, abs_of_nonpos ht0]
    rw [mul_div_assoc', ← Real.exp_add]
    congr 2; ring
  have hf_int : Integrable f volume := by
    have hu : (Set.Iic (0 : ℝ)) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
    rw [← integrableOn_univ, ← hu]
    exact hf_neg.union hf_pos
  have hf_val : (∫ t : ℝ, f t) = 1 / (m ^ 2 - α ^ 2) := by
    have hsplit : (∫ t : ℝ, f t) = (∫ t in Set.Iic (0 : ℝ), f t) + ∫ t in Set.Ioi (0 : ℝ), f t := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf_neg hf_pos,
        Set.Iic_union_Ioi, setIntegral_univ]
    have hi1 : (∫ t in Set.Ioi (0 : ℝ), f t) = (1 / (2 * m)) * (1 / (m - α)) := by
      have hcongr : (∫ t in Set.Ioi (0 : ℝ), f t) =
          ∫ t in Set.Ioi (0 : ℝ), (1 / (2 * m)) * Real.exp (-(m - α) * t) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 ≤ t := le_of_lt ht
        simp only [f, abs_of_nonneg ht0]
        rw [mul_div_assoc', ← Real.exp_add, show α * t + -m * t = -(m - α) * t by ring]
        ring
      rw [hcongr, integral_const_mul, hpos_val]
    have hi2 : (∫ t in Set.Iic (0 : ℝ), f t) = (1 / (2 * m)) * (1 / (m + α)) := by
      have hcongr : (∫ t in Set.Iic (0 : ℝ), f t) =
          ∫ t in Set.Iic (0 : ℝ), (1 / (2 * m)) * Real.exp ((m + α) * t) := by
        refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
        have ht0 : t ≤ 0 := ht
        simp only [f, abs_of_nonpos ht0]
        rw [mul_div_assoc', ← Real.exp_add, show α * t + -m * -t = (m + α) * t by ring]
        ring
      rw [hcongr, integral_const_mul, hneg_pair.2]
    rw [hsplit, hi1, hi2]
    have hm2 : m ^ 2 - α ^ 2 = (m - α) * (m + α) := by ring
    rw [hm2]
    field_simp [ne_of_gt hm, ne_of_gt hma, ne_of_gt hpa]
    ring
  exact ⟨hf_int, hf_val⟩

/-- **Axis-aligned 3D Yukawa Laplace transform (`a = (α, 0, 0)`, `|α| < m`):**
`∫ x : Vec3, exp(α x.1) * yukawaKernel m x = 1 / (m² - α²)`. -/
theorem sec4_yukawa_pole_axis (m α : ℝ) (hm : 0 < m) (hα : |α| < m) :
    Integrable (fun x : Vec3 => Real.exp (α * x.1) * yukawaKernel m x) volume ∧
    (∫ x : Vec3, Real.exp (α * x.1) * yukawaKernel m x) = 1 / (m ^ 2 - α ^ 2) := by
  have h1d := integral_laplace_exp_abs m α hm hα
  -- Show joint integrability on `ℝ × Vec2` via Tonelli (`lintegral_prod`)
  have hmeas : AEStronglyMeasurable (fun x : Vec3 => Real.exp (α * x.1) * yukawaKernel m x) volume := by
    have hmeas_n : Measurable (fun x : Vec3 => norm3 x) := by
      unfold norm3 normSq3 dot3
      exact (((measurable_fst.mul measurable_fst).add
        ((measurable_fst.comp measurable_snd).mul (measurable_fst.comp measurable_snd))).add
        ((measurable_snd.comp measurable_snd).mul (measurable_snd.comp measurable_snd))).sqrt
    have hmeas_y : Measurable (fun x : Vec3 => yukawaKernel m x) := by
      unfold yukawaKernel
      exact (measurable_const.mul hmeas_n).exp.div (measurable_const.mul hmeas_n)
    exact ((measurable_const.mul measurable_fst).exp.mul hmeas_y).aestronglyMeasurable
  have hnn : ∀ x : Vec3, 0 ≤ Real.exp (α * x.1) * yukawaKernel m x := fun x => by
    unfold yukawaKernel; positivity [norm3_nonneg' x, Real.pi_pos]
  have hslice_ae : ∀ᵐ t : ℝ ∂volume,
      Integrable (fun y : Vec2 => Real.exp (α * t) * yukawaKernel m (t, y)) volume ∧
      (∫ y : Vec2, Real.exp (α * t) * yukawaKernel m (t, y)) =
        Real.exp (α * t) * (Real.exp (-m * |t|) / (2 * m)) := by
    have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne0] with t hne
    have hs := integral_slice_yukawa m t hm hne
    exact ⟨hs.1.const_mul _, by rw [integral_const_mul, hs.2]⟩
  have hint3 : Integrable (fun x : Vec3 => Real.exp (α * x.1) * yukawaKernel m x) volume := by
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    have hton : (∫⁻ x : Vec3, ‖Real.exp (α * x.1) * yukawaKernel m x‖ₑ) =
        ∫⁻ t : ℝ, ∫⁻ y : Vec2, ‖Real.exp (α * t) * yukawaKernel m (t, y)‖ₑ := by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod _ hmeas.enorm
    rw [hton]
    have hinner : (fun t : ℝ => ∫⁻ y : Vec2, ‖Real.exp (α * t) * yukawaKernel m (t, y)‖ₑ) =ᵐ[volume]
        (fun t : ℝ => ‖Real.exp (α * t) * (Real.exp (-m * |t|) / (2 * m))‖ₑ) := by
      filter_upwards [hslice_ae] with t ⟨hint_t, hval_t⟩
      have hnn_t : ∀ y : Vec2, 0 ≤ Real.exp (α * t) * yukawaKernel m (t, y) := fun y => hnn (t, y)
      have h1 : (∫⁻ y : Vec2, ‖Real.exp (α * t) * yukawaKernel m (t, y)‖ₑ) =
          ENNReal.ofReal (∫ y : Vec2, Real.exp (α * t) * yukawaKernel m (t, y)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ hnn_t)]
        exact lintegral_congr fun y => Real.enorm_eq_ofReal (hnn_t y)
      rw [h1, hval_t, Real.enorm_eq_ofReal (by positivity)]
    rw [lintegral_congr_ae hinner]
    exact h1d.1.2
  have hval3 : (∫ x : Vec3, Real.exp (α * x.1) * yukawaKernel m x) = 1 / (m ^ 2 - α ^ 2) := by
    rw [Measure.volume_eq_prod, integral_prod _ hint3]
    rw [integral_congr_ae (hslice_ae.mono fun t ht => ht.2)]
    exact h1d.2
  exact ⟨hint3, hval3⟩

/-- **General 3D Yukawa Laplace Transform (Eq. (4.1)):**
For any `m > 0` and any `a : Vec3` with `norm3 a < m`, rotating `a` to `(norm3 a, 0, 0)`
by an explicit orthogonal linear map on `Vec3` preserves `volume` and yields
`∫ x : Vec3, exp(a · x) * yukawaKernel m x = 1 / (m² - normSq3 a)`.
Combined with local `L¹` integrability on `{|x| ≤ R}` and a tail bound for `|x| > R`,
`sec4_yukawa_pole_uniform_error` yields a uniform `O(1)` bound `C_L` on
`|∫ x, exp(a · x) * G x - Z / (m² - normSq3 a)|` (with both compact and tail contributions). -/
theorem sec4_yukawa_pole_radial
    (m : ℝ) (hm : 0 < m) (a : Vec3) (ha : norm3 a < m) :
    Integrable (fun x : Vec3 => Real.exp (dot3 a x) * yukawaKernel m x) volume ∧
    (∫ x : Vec3, Real.exp (dot3 a x) * yukawaKernel m x) = 1 / (m ^ 2 - normSq3 a) := by
  by_cases ha0 : norm3 a = 0
  · have ha_eq : a = (0, 0, 0) := by
      have hsq : normSq3 a = 0 := by rw [← norm3_sq', ha0]; norm_num
      unfold normSq3 dot3 at hsq
      have c1 : a.1 = 0 := by nlinarith [sq_nonneg a.2.1, sq_nonneg a.2.2]
      have c2 : a.2.1 = 0 := by nlinarith [sq_nonneg a.1, sq_nonneg a.2.2]
      have c3 : a.2.2 = 0 := by nlinarith [sq_nonneg a.1, sq_nonneg a.2.1]
      ext <;> simp [c1, c2, c3]
    subst ha_eq
    have h0 := sec4_yukawa_pole_axis m 0 hm (by simpa using hm)
    have hdot : ∀ x : Vec3, dot3 (0, 0, 0) x = 0 * x.1 := fun x => by unfold dot3; ring
    have hnsq : normSq3 (0, 0, 0) = 0 ^ 2 := by unfold normSq3 dot3; ring
    simpa [hdot, hnsq] using h0
  · -- Construct an explicit orthogonal `3 × 3` matrix `Q` whose first column is `e₁ = a / |a|`
    have hna_pos : 0 < norm3 a := lt_of_le_of_ne (norm3_nonneg' a) (Ne.symm ha0)
    let r : ℝ := norm3 a
    let e1 : Vec3 := smul3 r⁻¹ a
    have he1_sq : normSq3 e1 = 1 := by
      unfold e1 normSq3 dot3 smul3
      have hr2 : a.1 * a.1 + a.2.1 * a.2.1 + a.2.2 * a.2.2 = r ^ 2 := norm3_sq' a |>.symm
      calc r⁻¹ * a.1 * (r⁻¹ * a.1) + r⁻¹ * a.2.1 * (r⁻¹ * a.2.1) + r⁻¹ * a.2.2 * (r⁻¹ * a.2.2)
          = r⁻¹ ^ 2 * (a.1 * a.1 + a.2.1 * a.2.1 + a.2.2 * a.2.2) := by ring
        _ = r⁻¹ ^ 2 * r ^ 2 := by rw [hr2]
        _ = 1 := by field_simp [ne_of_gt hna_pos]; exact div_self (ne_of_gt hna_pos)
    -- Pick a second unit vector `e2` orthogonal to `e1` and set `e3 = e1 × e2`
    let raw2 : Vec3 := if e1.1 ^ 2 < 1 / 2 then (1, 0, 0) else (0, 1, 0)
    let proj2 : Vec3 := sub3 raw2 (smul3 (dot3 e1 raw2) e1)
    have hproj2_pos : 0 < normSq3 proj2 := by
      have hpy : normSq3 proj2 = normSq3 raw2 - dot3 e1 raw2 ^ 2 := by
        have h1 : normSq3 proj2 = normSq3 raw2 - 2 * dot3 e1 raw2 ^ 2 + dot3 e1 raw2 ^ 2 * normSq3 e1 := by
          unfold proj2 normSq3 dot3 sub3 smul3; ring
        rw [h1, he1_sq, mul_one]; ring
      rw [hpy]
      by_cases hc : e1.1 ^ 2 < 1 / 2
      · have hraw : raw2 = (1, 0, 0) := ite_eq_left_iff.mpr fun h => absurd hc h
        have hr2 : normSq3 raw2 = 1 := by rw [hraw]; unfold normSq3 dot3; ring
        have hd2 : dot3 e1 raw2 = e1.1 := by rw [hraw]; unfold dot3; ring
        rw [hr2, hd2]; linarith
      · push Not at hc
        have hraw : raw2 = (0, 1, 0) := ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hc)
        have hr2 : normSq3 raw2 = 1 := by rw [hraw]; unfold normSq3 dot3; ring
        have hd2 : dot3 e1 raw2 = e1.2.1 := by rw [hraw]; unfold dot3; ring
        have he1_sum : e1.1 ^ 2 + e1.2.1 ^ 2 + e1.2.2 ^ 2 = 1 := by
          unfold normSq3 dot3 at he1_sq; linarith
        rw [hr2, hd2]
        nlinarith [sq_nonneg e1.2.2]
    let s2 : ℝ := norm3 proj2
    have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr hproj2_pos
    let e2 : Vec3 := smul3 s2⁻¹ proj2
    have he2_sq : normSq3 e2 = 1 := by
      unfold e2 normSq3 dot3 smul3
      have hps : proj2.1 * proj2.1 + proj2.2.1 * proj2.2.1 + proj2.2.2 * proj2.2.2 = s2 ^ 2 :=
        (norm3_sq' proj2).symm
      calc s2⁻¹ * proj2.1 * (s2⁻¹ * proj2.1) + s2⁻¹ * proj2.2.1 * (s2⁻¹ * proj2.2.1) +
            s2⁻¹ * proj2.2.2 * (s2⁻¹ * proj2.2.2)
          = s2⁻¹ ^ 2 * (proj2.1 * proj2.1 + proj2.2.1 * proj2.2.1 + proj2.2.2 * proj2.2.2) := by ring
        _ = s2⁻¹ ^ 2 * s2 ^ 2 := by rw [hps]
        _ = 1 := by field_simp [ne_of_gt hs2_pos]
    have he12 : dot3 e1 e2 = 0 := by
      unfold e2 proj2 dot3 sub3 smul3
      have he1' : e1.1 * e1.1 + e1.2.1 * e1.2.1 + e1.2.2 * e1.2.2 = 1 := he1_sq
      calc e1.1 * (s2⁻¹ * (raw2.1 - (e1.1 * raw2.1 + e1.2.1 * raw2.2.1 + e1.2.2 * raw2.2.2) * e1.1)) +
            e1.2.1 * (s2⁻¹ * (raw2.2.1 - (e1.1 * raw2.1 + e1.2.1 * raw2.2.1 + e1.2.2 * raw2.2.2) * e1.2.1)) +
            e1.2.2 * (s2⁻¹ * (raw2.2.2 - (e1.1 * raw2.1 + e1.2.1 * raw2.2.1 + e1.2.2 * raw2.2.2) * e1.2.2))
          = s2⁻¹ * (e1.1 * raw2.1 + e1.2.1 * raw2.2.1 + e1.2.2 * raw2.2.2) *
              (1 - (e1.1 * e1.1 + e1.2.1 * e1.2.1 + e1.2.2 * e1.2.2)) := by ring
        _ = 0 := by rw [he1', sub_self, mul_zero]
    -- Cross product `e3 = e1 × e2` completes a right-handed orthonormal frame (`det = 1`)
    let e3 : Vec3 := (e1.2.1 * e2.2.2 - e1.2.2 * e2.2.1,
                      e1.2.2 * e2.1 - e1.1 * e2.2.2,
                      e1.1 * e2.2.1 - e1.2.1 * e2.1)
    have he3_sq : normSq3 e3 = 1 := by
      have hlag : normSq3 e3 = normSq3 e1 * normSq3 e2 - dot3 e1 e2 ^ 2 := by
        unfold e3 normSq3 dot3; ring
      rw [hlag, he1_sq, he2_sq, he12]; norm_num
    have he13 : dot3 e1 e3 = 0 := by unfold e3 dot3; ring
    have he23 : dot3 e2 e3 = 0 := by unfold e3 dot3; ring
    -- Orthogonal linear equivalence `Φ : Vec3 ≃ₗ[ℝ] Vec3` sending `(t, y₁, y₂) ↦ t e1 + y₁ e2 + y₂ e3`
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      !![e1.1,   e2.1,   e3.1;
         e1.2.1, e2.2.1, e3.2.1;
         e1.2.2, e2.2.2, e3.2.2]
    have hQ_det : Q.det = 1 := by
      have hdet_eq : Q.det = normSq3 e3 := by
        simp [Q, Matrix.det_fin_three, e3, normSq3, dot3]; ring
      rw [hdet_eq, he3_sq]
    let toFin3 : Vec3 ≃ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun x => ![x.1, x.2.1, x.2.2]
        invFun := fun v => (v 0, v 1, v 2)
        map_add' := fun x y => by ext i; fin_cases i <;> rfl
        map_smul' := fun c x => by ext i; fin_cases i <;> rfl
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun v => by ext i; fin_cases i <;> rfl }
    -- `toFin3.symm` preserves Lebesgue measure (`(Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ)`) directly by `Measure.prod_eq` + `Measure.pi_pi`
    have htoFin3_symm_mp : MeasurePreserving toFin3.symm volume volume := by
      refine ⟨toFin3.symm.toContinuousLinearEquiv.continuous.measurable, ?_⟩
      symm
      rw [Measure.volume_eq_prod]
      refine Measure.prod_eq fun s₀ s₁₂ hs₀ hs₁₂ => ?_
      have hmeas : Measurable toFin3.symm := toFin3.symm.toContinuousLinearEquiv.continuous.measurable
      have hm12 : Measurable (fun v : Fin 3 → ℝ => (v 1, v 2)) :=
        (measurable_pi_apply 1).prodMk (measurable_pi_apply 2)
      have hinner_fin : ∀ (s₀ : Set ℝ), MeasurableSet s₀ → volume s₀ ≠ ⊤ →
          (Measure.map (fun v : Fin 3 → ℝ => (v 1, v 2)) (volume.restrict (toFin3.symm ⁻¹' (s₀ ×ˢ Set.univ)))) =
          (volume s₀) • (volume : Measure Vec2) := by
        intro s₀ hs₀ hfin
        have hsf : SigmaFinite ((volume s₀) • (volume : Measure ℝ)) := by
          refine ⟨⟨⟨fun n : ℕ => Set.Icc (-(n : ℝ)) (n : ℝ), fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
          · rw [Measure.smul_apply, smul_eq_mul]
            exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hfin) (by simp [Real.volume_Icc])
          · ext x; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
            obtain ⟨n, hn⟩ := exists_nat_ge |x|
            exact ⟨n, (abs_le.mp hn).1, (abs_le.mp hn).2⟩
        have hsmul_prod : ((volume s₀) • (volume : Measure ℝ)).prod (volume : Measure ℝ) =
            (volume s₀) • (volume : Measure Vec2) := by
          ext t ht
          rw [Measure.volume_eq_prod, Measure.smul_apply, smul_eq_mul, Measure.prod_apply ht,
            Measure.prod_apply ht, lintegral_smul_measure, smul_eq_mul]
        rw [← hsmul_prod]
        symm
        refine Measure.prod_eq fun b c hb hc => ?_
        rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hm12 (hb.prod hc),
          Measure.restrict_apply (hm12 (hb.prod hc))]
        have hset : (fun v : Fin 3 → ℝ => (v 1, v 2)) ⁻¹' (b ×ˢ c) ∩ toFin3.symm ⁻¹' (s₀ ×ˢ Set.univ) =
            Set.univ.pi ![s₀, b, c] := by
          ext v
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
            Set.mem_univ_pi, toFin3, LinearEquiv.coe_symm_mk]
          constructor
          · rintro ⟨⟨h1, h2⟩, h0⟩ i; fin_cases i <;> assumption
          · intro h; exact ⟨⟨h 1, h 2⟩, h 0⟩
        rw [hset]
        change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) (Set.univ.pi ![s₀, b, c]) = _
        rw [Measure.pi_pi, Fin.prod_univ_three]
        simp [mul_assoc]
      have h1 : ∀ (a : Set ℝ), MeasurableSet a → volume a ≠ ⊤ →
          (Measure.map toFin3.symm volume) (a ×ˢ s₁₂) = volume a * volume s₁₂ := by
        intro a ha hfin
        have hstep : (Measure.map toFin3.symm volume) (a ×ˢ s₁₂) =
            (Measure.map (fun v : Fin 3 → ℝ => (v 1, v 2)) (volume.restrict (toFin3.symm ⁻¹' (a ×ˢ Set.univ)))) s₁₂ := by
          rw [Measure.map_apply hmeas (ha.prod hs₁₂), Measure.map_apply hm12 hs₁₂,
            Measure.restrict_apply (hm12 hs₁₂)]
          congr 1; ext v; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, Set.mem_univ,
            and_true, toFin3, LinearEquiv.coe_symm_mk]; tauto
        rw [hstep, hinner_fin a ha hfin, Measure.smul_apply, smul_eq_mul]
      -- Exhaust `s₀` by bounded sets `a n = s₀ ∩ Icc (-n) n`
      let a : ℕ → Set ℝ := fun n => s₀ ∩ Set.Icc (-(n : ℝ)) (n : ℝ)
      have ha_mono : Monotone a := fun i j hij x hx =>
        ⟨hx.1, ⟨by linarith [show (i : ℝ) ≤ j from Nat.cast_le.mpr hij, hx.2.1],
                by linarith [show (i : ℝ) ≤ j from Nat.cast_le.mpr hij, hx.2.2]⟩⟩
      have ha_union : (⋃ n : ℕ, a n) = s₀ := by
        ext x; simp only [Set.mem_iUnion, a, Set.mem_inter_iff, Set.mem_Icc]
        constructor
        · rintro ⟨_, hx, _⟩; exact hx
        · intro hx
          obtain ⟨n, hn⟩ := exists_nat_ge |x|
          exact ⟨n, hx, (abs_le.mp hn).1, (abs_le.mp hn).2⟩
      have ha_prod_union : (⋃ n : ℕ, a n ×ˢ s₁₂) = s₀ ×ˢ s₁₂ := by
        rw [← Set.iUnion_prod_const, ha_union]
      have ha_prod_mono : Monotone (fun n => a n ×ˢ s₁₂) := fun i j hij =>
        Set.prod_mono (ha_mono hij) Set.Subset.rfl
      rw [← ha_prod_union, ha_prod_mono.measure_iUnion]
      have hterm : ∀ n : ℕ, (Measure.map toFin3.symm volume) (a n ×ˢ s₁₂) = volume (a n) * volume s₁₂ := fun n =>
        h1 (a n) (hs₀.inter measurableSet_Icc)
          (ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by simp [Real.volume_Icc])))
      simp_rw [hterm, ← ENNReal.iSup_mul, ← ha_mono.measure_iUnion, ha_union]
    have htoFin3_mp : MeasurePreserving toFin3 volume volume :=
      htoFin3_symm_mp.symm (toFin3.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv)
    have hQ_lin_det : LinearMap.det (Matrix.toLin' Q) = 1 := by
      rw [LinearMap.det_toLin', hQ_det]
    let QEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
      LinearMap.equivOfDetNeZero (Matrix.toLin' Q) (by rw [hQ_lin_det]; norm_num)
    let rotEquiv : Vec3 ≃ₗ[ℝ] Vec3 := (toFin3.trans QEquiv).trans toFin3.symm
    let rot : Vec3 →ₗ[ℝ] Vec3 := rotEquiv.toLinearMap
    have hrot_pres : MeasurePreserving rot volume volume := by
      have hQ_mp : MeasurePreserving Q.toLin' volume volume := by
        refine ⟨Q.toLin'.continuous_of_finiteDimensional.measurable, ?_⟩
        rw [Measure.map_linearMap_addHaar_pi_eq_smul_addHaar (by rw [hQ_lin_det]; norm_num)]
        simp [hQ_lin_det]
      exact (htoFin3_symm_mp.comp hQ_mp).comp htoFin3_mp
    have hrot_apply : ∀ x : Vec3,
        rot x = (x.1 * e1.1 + x.2.1 * e2.1 + x.2.2 * e3.1,
                 x.1 * e1.2.1 + x.2.1 * e2.2.1 + x.2.2 * e3.2.1,
                 x.1 * e1.2.2 + x.2.1 * e2.2.2 + x.2.2 * e3.2.2) := by
      intro x
      ext <;> simp [rot, rotEquiv, QEquiv, toFin3, Q, Matrix.toLin'_apply] <;> ring
    have hrot_norm : ∀ x : Vec3, norm3 (rot x) = norm3 x := by
      intro x
      unfold norm3
      congr 1
      rw [hrot_apply]
      unfold normSq3 dot3 at he1_sq he2_sq he3_sq he12 he13 he23 ⊢
      linear_combination x.1 ^ 2 * he1_sq + x.2.1 ^ 2 * he2_sq + x.2.2 ^ 2 * he3_sq +
        2 * x.1 * x.2.1 * he12 + 2 * x.1 * x.2.2 * he13 + 2 * x.2.1 * x.2.2 * he23
    have hrot_dot : ∀ x : Vec3, dot3 a (rot x) = r * x.1 := by
      intro x
      have ha_eq : a = smul3 r e1 := by
        unfold e1 smul3
        ext <;> dsimp <;> rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hna_pos), one_mul]
      rw [ha_eq, hrot_apply]
      unfold smul3 dot3
      unfold normSq3 dot3 at he1_sq he12 he13
      linear_combination r * x.1 * he1_sq + r * x.2.1 * he12 + r * x.2.2 * he13
    have haxis := sec4_yukawa_pole_axis m r hm (by rw [abs_of_pos hna_pos]; exact ha)
    have hcomp_eq : (fun x : Vec3 => Real.exp (dot3 a (rot x)) * yukawaKernel m (rot x)) =
        fun x : Vec3 => Real.exp (r * x.1) * yukawaKernel m x := by
      ext x; simp only [yukawaKernel, hrot_dot x, hrot_norm x]
    have hrot_emb : MeasurableEmbedding (rot : Vec3 → Vec3) :=
      rotEquiv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hint_a : Integrable (fun x : Vec3 => Real.exp (dot3 a x) * yukawaKernel m x) volume := by
      have h1 : Integrable ((fun x : Vec3 => Real.exp (dot3 a x) * yukawaKernel m x) ∘ rot) volume := by
        simpa [Function.comp_def, hcomp_eq] using haxis.1
      exact (hrot_pres.integrable_comp_emb hrot_emb).mp h1
    have hval_a : (∫ x : Vec3, Real.exp (dot3 a x) * yukawaKernel m x) = 1 / (m ^ 2 - normSq3 a) := by
      have h2 := hrot_pres.integral_comp hrot_emb
        (fun x : Vec3 => Real.exp (dot3 a x) * yukawaKernel m x)
      rw [← h2]
      have h3 : (∫ x : Vec3, Real.exp (dot3 a (rot x)) * yukawaKernel m (rot x)) = 1 / (m ^ 2 - r ^ 2) := by
        simpa [hcomp_eq] using haxis.2
      rw [h3, norm3_sq']
    exact ⟨hint_a, hval_a⟩

/-- **Uniform `O(1)` Yukawa Pole Bound (Discharging `FourCurrentSystem.hL_pole` from Zenodo 25438636 Thm. 1.1):**
Matches Zenodo 25438636 Thm. 1.1 at exact printed scope: requires ONLY local `L¹` integrability of `G` on
a compact ball `{x | norm3 x ≤ R}` (permitting short-distance singularities `|x|^{-p}` with `1 < p < 3/2`)
and the Yukawa remainder bound `|G x - Z * yukawaKernel m x| ≤ C * exp(-(m + ε) |x|) / |x|`
for `R < norm3 x` (`m, ε > 0`, `R ≥ 0`, `C ≥ 0`). Then there exists a uniform constant `C_L ≥ 0`
such that for every `a : Vec3` with `norm3 a < m`,
`|(∫ x : Vec3, exp(a · x) * G x) - Z / (m² - normSq3 a)| ≤ C_L`. -/
theorem sec4_yukawa_pole_uniform_error
    (m Z ε C R : ℝ) (hm : 0 < m) (hε : 0 < ε) (hC : 0 ≤ C) (_hR : 0 ≤ R)
    (G : Vec3 → ℝ) (hG_meas : AEStronglyMeasurable G volume)
    (hG_loc : IntegrableOn G { x : Vec3 | norm3 x ≤ R } volume)
    (hG_asymp : ∀ x : Vec3, R < norm3 x →
      |G x - Z * yukawaKernel m x| ≤ C * Real.exp (-(m + ε) * norm3 x) / norm3 x) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ a : Vec3, norm3 a < m →
      |(∫ x : Vec3, Real.exp (dot3 a x) * G x) - Z / (m ^ 2 - normSq3 a)| ≤ C_L := by
  set B_R : Set Vec3 := { x : Vec3 | norm3 x ≤ R }
  have hnorm_meas : Measurable (fun x : Vec3 => norm3 x) := by
    unfold norm3 normSq3 dot3
    exact (((measurable_fst.mul measurable_fst).add
      ((measurable_fst.comp measurable_snd).mul (measurable_fst.comp measurable_snd))).add
      ((measurable_snd.comp measurable_snd).mul (measurable_snd.comp measurable_snd))).sqrt
  have hBR_meas : MeasurableSet B_R := measurableSet_le hnorm_meas measurable_const
  -- `yukawaKernel m` is globally integrable (hence locally integrable on `B_R`)
  have hyuk0 := sec4_yukawa_pole_axis m 0 hm (by simpa using hm)
  have hyuk_int : Integrable (yukawaKernel m) volume := by
    simpa [zero_mul, Real.exp_zero, one_mul] using hyuk0.1
  have hloc_diff : IntegrableOn (fun x : Vec3 => G x - Z * yukawaKernel m x) B_R volume :=
    hG_loc.sub (hyuk_int.const_mul Z).integrableOn
  -- Build the uniform `a`-independent integrable majorant `M(x) = 1_{B_R}(x) * e^{m R} |G x - Z Y_m x| + 1_{B_Rᶜ}(x) * (4π C) Y_ε x`
  have herr_yuk := sec4_yukawa_pole_axis ε 0 hε (by simpa using hε)
  have herr_int : Integrable (fun x : Vec3 => (4 * Real.pi * C) * yukawaKernel ε x) volume := by
    have h1 := herr_yuk.1.const_mul (4 * Real.pi * C)
    simpa [zero_mul, Real.exp_zero, one_mul] using h1
  let maj : Vec3 → ℝ := fun x =>
    B_R.indicator (fun y => Real.exp (m * R) * |G y - Z * yukawaKernel m y|) x +
    (4 * Real.pi * C) * yukawaKernel ε x
  have hmaj_loc : Integrable (B_R.indicator (fun y => Real.exp (m * R) * |G y - Z * yukawaKernel m y|)) volume :=
    (integrable_indicator_iff hBR_meas).mpr (hloc_diff.norm.const_mul (Real.exp (m * R)))
  have hmaj_int : Integrable maj volume := hmaj_loc.add herr_int
  have hmaj_nn : ∀ x : Vec3, 0 ≤ maj x := fun x => by
    have h1 : 0 ≤ B_R.indicator (fun y => Real.exp (m * R) * |G y - Z * yukawaKernel m y|) x :=
      Set.indicator_nonneg (fun _ _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (abs_nonneg _)) x
    have h2 : 0 ≤ (4 * Real.pi * C) * yukawaKernel ε x := by
      unfold yukawaKernel; positivity [norm3_nonneg' x, Real.pi_pos]
    exact add_nonneg h1 h2
  refine ⟨∫ x : Vec3, maj x, integral_nonneg hmaj_nn, ?_⟩
  intro a ha
  have hyuk := sec4_yukawa_pole_radial m hm a ha
  have hdiff_bound : ∀ x : Vec3,
      ‖Real.exp (dot3 a x) * (G x - Z * yukawaKernel m x)‖ ≤ maj x := by
    intro x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdot_le : dot3 a x ≤ m * norm3 x := by
      calc dot3 a x ≤ |dot3 a x| := le_abs_self _
        _ ≤ norm3 a * norm3 x := abs_dot3_le' a x
        _ ≤ m * norm3 x := mul_le_mul_of_nonneg_right (le_of_lt ha) (norm3_nonneg' x)
    have hexp_le : Real.exp (dot3 a x) ≤ Real.exp (m * norm3 x) := Real.exp_le_exp.mpr hdot_le
    by_cases hx : x ∈ B_R
    · have hx_le : norm3 x ≤ R := hx
      have hexp_R : Real.exp (dot3 a x) ≤ Real.exp (m * R) :=
        le_trans hexp_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx_le (le_of_lt hm)))
      have h2_nn : 0 ≤ (4 * Real.pi * C) * yukawaKernel ε x := by
        unfold yukawaKernel; positivity [norm3_nonneg' x, Real.pi_pos]
      dsimp only [maj]
      rw [Set.indicator_of_mem hx]
      have hmul := mul_le_mul_of_nonneg_right hexp_R (abs_nonneg (G x - Z * yukawaKernel m x))
      linarith
    · have hx_gt : R < norm3 x := not_le.mp hx
      have h1_nn : 0 ≤ B_R.indicator (fun y => Real.exp (m * R) * |G y - Z * yukawaKernel m y|) x :=
        Set.indicator_nonneg (fun _ _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (abs_nonneg _)) x
      have htail : Real.exp (dot3 a x) * |G x - Z * yukawaKernel m x| ≤
          (4 * Real.pi * C) * yukawaKernel ε x := by
        calc Real.exp (dot3 a x) * |G x - Z * yukawaKernel m x|
            ≤ Real.exp (m * norm3 x) * (C * Real.exp (-(m + ε) * norm3 x) / norm3 x) :=
              mul_le_mul hexp_le (hG_asymp x hx_gt) (abs_nonneg _) (le_of_lt (Real.exp_pos _))
          _ = (4 * Real.pi * C) * yukawaKernel ε x := by
              unfold yukawaKernel
              have hadd : Real.exp (m * norm3 x) * Real.exp (-(m + ε) * norm3 x) = Real.exp (-ε * norm3 x) := by
                rw [← Real.exp_add]; congr 1; ring
              have h1 : Real.exp (m * norm3 x) * (C * Real.exp (-(m + ε) * norm3 x) / norm3 x) =
                  C * (Real.exp (m * norm3 x) * Real.exp (-(m + ε) * norm3 x)) / norm3 x := by ring
              rw [h1, hadd]
              field_simp [ne_of_gt Real.pi_pos]
      dsimp only [maj]; linarith
  have hdiff_meas : AEStronglyMeasurable (fun x : Vec3 => Real.exp (dot3 a x) * (G x - Z * yukawaKernel m x)) volume := by
    have h1 : AEStronglyMeasurable (fun x : Vec3 => Real.exp (dot3 a x)) volume := by
      have hc : Continuous (fun x : Vec3 => Real.exp (dot3 a x)) := by
        unfold dot3
        exact Real.continuous_exp.comp (((continuous_const.mul continuous_fst).add
          (continuous_const.mul (continuous_fst.comp continuous_snd))).add
          (continuous_const.mul (continuous_snd.comp continuous_snd)))
      exact hc.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x : Vec3 => Z * yukawaKernel m x) volume :=
      (measurable_const.mul ((measurable_const.mul hnorm_meas).exp.div (measurable_const.mul hnorm_meas))).aestronglyMeasurable
    exact h1.mul (hG_meas.sub h2)
  have hdiff_int : Integrable (fun x : Vec3 => Real.exp (dot3 a x) * (G x - Z * yukawaKernel m x)) volume :=
    hmaj_int.mono' hdiff_meas (ae_of_all _ hdiff_bound)
  have hZ_int : Integrable (fun x : Vec3 => Z * (Real.exp (dot3 a x) * yukawaKernel m x)) volume :=
    hyuk.1.const_mul Z
  have hG_int : Integrable (fun x : Vec3 => Real.exp (dot3 a x) * G x) volume := by
    have hsum := hdiff_int.add hZ_int
    have heq : (fun x : Vec3 => Real.exp (dot3 a x) * G x) =
        (fun x : Vec3 => Real.exp (dot3 a x) * (G x - Z * yukawaKernel m x)) +
        (fun x : Vec3 => Z * (Real.exp (dot3 a x) * yukawaKernel m x)) := by
      ext x; simp only [Pi.add_apply]; ring
    rw [heq]; exact hsum
  have hsub_eq : (∫ x : Vec3, Real.exp (dot3 a x) * G x) - Z / (m ^ 2 - normSq3 a) =
      ∫ x : Vec3, Real.exp (dot3 a x) * (G x - Z * yukawaKernel m x) := by
    have hZ_val : (∫ x : Vec3, Z * (Real.exp (dot3 a x) * yukawaKernel m x)) = Z / (m ^ 2 - normSq3 a) := by
      rw [integral_const_mul, hyuk.2]; ring
    rw [← hZ_val, ← integral_sub hG_int hZ_int]
    refine integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [hsub_eq]
  calc |∫ x : Vec3, Real.exp (dot3 a x) * (G x - Z * yukawaKernel m x)|
      = ‖∫ x : Vec3, Real.exp (dot3 a x) * (G x - Z * yukawaKernel m x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x : Vec3, ‖Real.exp (dot3 a x) * (G x - Z * yukawaKernel m x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : Vec3, maj x := integral_mono_ae hdiff_int.norm hmaj_int (ae_of_all _ hdiff_bound)

/-! #### Part 3: Cube-Cutoff Transversal Expansion from Eq. (4.4) (derived from Huang Eq. (2.13)) -/

/-- Exact algebraic transversal identity for each pairing `π ∈ Pairing4`:
expanding `H_{ij}(u, v) * H_{kl}(u, v)` with `F_a(w) = exp(q_a · w) L_a` and `∑ q_a = 0`
gives `(∏_a L_a) * ∑_{S ⋔ π} exp((u - v) · ∑_{a ∈ S} q_a)`. -/
theorem sec4_transversal_product_identity
    (q : Fin 4 → Vec3) (L : Fin 4 → ℝ) (u v : Vec3)
    (hq02 : q 0 = neg3 (q 2)) (hq13 : q 1 = neg3 (q 3)) :
    let F : Fin 4 → Vec3 → ℝ := fun i w => Real.exp (dot3 (q i) w) * L i
    let H : Fin 4 → Fin 4 → ℝ := fun i j => F i u * F j v + F i v * F j u
    (H 0 1 * H 2 3 =
      (∏ i : Fin 4, L i) *
        (Real.exp (dot3 (add3 (q 0) (q 2)) (sub3 u v)) +
         Real.exp (dot3 (add3 (q 0) (q 3)) (sub3 u v)) +
         Real.exp (dot3 (add3 (q 1) (q 2)) (sub3 u v)) +
         Real.exp (dot3 (add3 (q 1) (q 3)) (sub3 u v)))) ∧
    (H 0 2 * H 1 3 =
      (∏ i : Fin 4, L i) *
        (Real.exp (dot3 (add3 (q 0) (q 1)) (sub3 u v)) +
         Real.exp (dot3 (add3 (q 0) (q 3)) (sub3 u v)) +
         Real.exp (dot3 (add3 (q 2) (q 1)) (sub3 u v)) +
         Real.exp (dot3 (add3 (q 2) (q 3)) (sub3 u v)))) ∧
    (H 0 3 * H 1 2 =
      (∏ i : Fin 4, L i) *
        (Real.exp (dot3 (add3 (q 0) (q 1)) (sub3 u v)) +
         Real.exp (dot3 (add3 (q 0) (q 2)) (sub3 u v)) +
         Real.exp (dot3 (add3 (q 3) (q 1)) (sub3 u v)) +
         Real.exp (dot3 (add3 (q 3) (q 2)) (sub3 u v)))) := by
  intro F H
  have hsum_zero : ∀ w : Vec3, dot3 (q 0) w + dot3 (q 1) w + dot3 (q 2) w + dot3 (q 3) w = 0 := by
    intro w
    have hq2 : q 2 = neg3 (q 0) := by rw [hq02]; unfold neg3; ext <;> dsimp <;> ring
    have hq3 : q 3 = neg3 (q 1) := by rw [hq13]; unfold neg3; ext <;> dsimp <;> ring
    rw [hq2, hq3]; unfold dot3 neg3; ring
  have hexp_term : ∀ a b c d : Fin 4,
      (∀ w, dot3 (q a) w + dot3 (q b) w + dot3 (q c) w + dot3 (q d) w = 0) →
      Real.exp (dot3 (q a) u) * Real.exp (dot3 (q b) v) *
        (Real.exp (dot3 (q c) u) * Real.exp (dot3 (q d) v)) =
        Real.exp (dot3 (add3 (q a) (q c)) (sub3 u v)) := by
    intro a b c d h0
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hv := h0 v
    unfold dot3 at hv
    unfold dot3 add3 sub3
    linarith
  have hperm1 : ∀ w, dot3 (q 0) w + dot3 (q 1) w + dot3 (q 2) w + dot3 (q 3) w = 0 := hsum_zero
  have hperm2 : ∀ w, dot3 (q 0) w + dot3 (q 1) w + dot3 (q 3) w + dot3 (q 2) w = 0 := fun w => by linarith [hsum_zero w]
  have hperm3 : ∀ w, dot3 (q 1) w + dot3 (q 0) w + dot3 (q 2) w + dot3 (q 3) w = 0 := fun w => by linarith [hsum_zero w]
  have hperm4 : ∀ w, dot3 (q 1) w + dot3 (q 0) w + dot3 (q 3) w + dot3 (q 2) w = 0 := fun w => by linarith [hsum_zero w]
  have hperm5 : ∀ w, dot3 (q 0) w + dot3 (q 2) w + dot3 (q 1) w + dot3 (q 3) w = 0 := fun w => by linarith [hsum_zero w]
  have hperm6 : ∀ w, dot3 (q 0) w + dot3 (q 2) w + dot3 (q 3) w + dot3 (q 1) w = 0 := fun w => by linarith [hsum_zero w]
  have hperm7 : ∀ w, dot3 (q 2) w + dot3 (q 0) w + dot3 (q 1) w + dot3 (q 3) w = 0 := fun w => by linarith [hsum_zero w]
  have hperm8 : ∀ w, dot3 (q 2) w + dot3 (q 0) w + dot3 (q 3) w + dot3 (q 1) w = 0 := fun w => by linarith [hsum_zero w]
  have hperm9 : ∀ w, dot3 (q 0) w + dot3 (q 3) w + dot3 (q 1) w + dot3 (q 2) w = 0 := fun w => by linarith [hsum_zero w]
  have hperm10 : ∀ w, dot3 (q 0) w + dot3 (q 3) w + dot3 (q 2) w + dot3 (q 1) w = 0 := fun w => by linarith [hsum_zero w]
  have hperm11 : ∀ w, dot3 (q 3) w + dot3 (q 0) w + dot3 (q 1) w + dot3 (q 2) w = 0 := fun w => by linarith [hsum_zero w]
  have hperm12 : ∀ w, dot3 (q 3) w + dot3 (q 0) w + dot3 (q 2) w + dot3 (q 1) w = 0 := fun w => by linarith [hsum_zero w]
  have hLprod : (∏ i : Fin 4, L i) = L 0 * L 1 * L 2 * L 3 := Fin.prod_univ_four L
  rw [hLprod]
  refine ⟨?_, ?_, ?_⟩
  · simp only [H, F]
    have t1 := hexp_term 0 1 2 3 hperm1
    have t2 := hexp_term 0 1 3 2 hperm2
    have t3 := hexp_term 1 0 2 3 hperm3
    have t4 := hexp_term 1 0 3 2 hperm4
    linear_combination (L 0 * L 1 * L 2 * L 3) * (t1 + t2 + t3 + t4)
  · simp only [H, F]
    have t1 := hexp_term 0 2 1 3 hperm5
    have t2 := hexp_term 0 2 3 1 hperm6
    have t3 := hexp_term 2 0 1 3 hperm7
    have t4 := hexp_term 2 0 3 1 hperm8
    linear_combination (L 0 * L 1 * L 2 * L 3) * (t1 + t2 + t3 + t4)
  · simp only [H, F]
    have t1 := hexp_term 0 3 1 2 hperm9
    have t2 := hexp_term 0 3 2 1 hperm10
    have t3 := hexp_term 3 0 1 2 hperm11
    have t4 := hexp_term 3 0 2 1 hperm12
    linear_combination (L 0 * L 1 * L 2 * L 3) * (t1 + t2 + t3 + t4)

/-- **Section 4 (Cube-Cutoff Volume Cancellation from Eq. (4.4), derived from Huang Eq. (2.13)):**
Given positive cube volumes `|C_N| = (2 N)³` and `|C_{N-r}| = (2 (N - r))³` (`r < N`),
if the continuum weighted four-current inequality Eq. (4.4) (`eq:weightedrows`, derived from
Huang Hexagon 2612.02399v2 Prop. 2.2, Eq. (2.13)) supplies:
- LHS lower bound `(|C_{N-r}| * ∏_i L_r(q_i))² ≤ LHS`,
- RHS first factor `D_N ≤ |C_N| * L_q D`, and
- RHS second factor `R_N ≤ |C_N| * BScript pairings B q * ∏_i L(q_i)` (from `sec4_transversal_product_identity`),
then cancelling `|C_N|²` yields the exact cube bound used in Lemma 4.1. -/
theorem sec4_cube_transversal_bound
    (r N : ℕ) (hrN : r < N)
    (P_cut P B_tot LqD LHS D_N R_N : ℝ)
    (hLqD : 0 ≤ LqD) (hRN_nn : 0 ≤ R_N)
    (hhuang : LHS ≤ D_N * R_N)
    (hlhs_lb : (((2 * ((N - r : ℕ) : ℝ)) ^ 3) * P_cut) ^ 2 ≤ LHS)
    (hDN_ub : D_N ≤ (2 * (N : ℝ)) ^ 3 * LqD)
    (hRN_ub : R_N ≤ (2 * (N : ℝ)) ^ 3 * (B_tot * P)) :
    ((((N - r : ℕ) : ℝ) / (N : ℝ)) ^ 3 * P_cut) ^ 2 ≤ LqD * (B_tot * P) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < (2 * (N : ℝ)) ^ 3 := by positivity
  have hV2_pos : (0 : ℝ) < ((2 * (N : ℝ)) ^ 3) ^ 2 := sq_pos_of_pos hV_pos
  have hcomb : (((2 * ((N - r : ℕ) : ℝ)) ^ 3) * P_cut) ^ 2 ≤
      ((2 * (N : ℝ)) ^ 3) ^ 2 * (LqD * (B_tot * P)) := by
    calc (((2 * ((N - r : ℕ) : ℝ)) ^ 3) * P_cut) ^ 2
        ≤ LHS := hlhs_lb
      _ ≤ D_N * R_N := hhuang
      _ ≤ ((2 * (N : ℝ)) ^ 3 * LqD) * ((2 * (N : ℝ)) ^ 3 * (B_tot * P)) :=
          mul_le_mul hDN_ub hRN_ub hRN_nn (by positivity)
      _ = ((2 * (N : ℝ)) ^ 3) ^ 2 * (LqD * (B_tot * P)) := by ring
  have hratio : ((((N - r : ℕ) : ℝ) / (N : ℝ)) ^ 3 * P_cut) ^ 2 =
      (((2 * ((N - r : ℕ) : ℝ)) ^ 3) * P_cut) ^ 2 / ((2 * (N : ℝ)) ^ 3) ^ 2 := by
    field_simp [ne_of_gt hN_pos]
  rw [hratio]
  exact (div_le_iff₀ hV2_pos).mpr (by linarith)

/-! #### Part 4: Measure-Preserving Helpers, `L`/`B` Integrability & Positivity, Actual Pair-Bound `L_q D` Integrability, and `L_q U_j` Dominated Convergence -/

private lemma integrable_exp_neg_abs_1d (c : ℝ) (hc : 0 < c) :
    Integrable (fun t : ℝ => Real.exp (-c * |t|)) volume := by
  have h := ((integral_laplace_exp_abs c 0 hc (by simpa using hc)).1).const_mul (2 * c)
  refine h.congr (ae_of_all _ fun t => ?_)
  dsimp only
  rw [zero_mul, Real.exp_zero, one_mul]
  field_simp [ne_of_gt hc]

private lemma integrable_exp_neg_l1_vec3 (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : Vec3 => Real.exp (-c * (|x.1| + |x.2.1| + |x.2.2|))) volume := by
  have h1 := integrable_exp_neg_abs_1d c hc
  have h2 : Integrable (fun p : ℝ × ℝ => Real.exp (-c * |p.1|) * Real.exp (-c * |p.2|)) volume := by
    rw [Measure.volume_eq_prod]
    exact h1.mul_prod h1
  have h3 : Integrable (fun x : Vec3 => Real.exp (-c * |x.1|) *
      (Real.exp (-c * |x.2.1|) * Real.exp (-c * |x.2.2|))) volume := by
    rw [Measure.volume_eq_prod]
    exact h1.mul_prod h2
  refine h3.congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma integrable_exp_neg_l1_vec9 (c : ℝ) (hc : 0 < c) :
    Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (-c * (|u.1.1| + |u.1.2.1| + |u.1.2.2| +
        |u.2.1.1| + |u.2.1.2.1| + |u.2.1.2.2| +
        |u.2.2.1| + |u.2.2.2.1| + |u.2.2.2.2|))) volume := by
  have h1 := integrable_exp_neg_l1_vec3 c hc
  have h2 : Integrable (fun p : Vec3 × Vec3 =>
      Real.exp (-c * (|p.1.1| + |p.1.2.1| + |p.1.2.2|)) *
      Real.exp (-c * (|p.2.1| + |p.2.2.1| + |p.2.2.2|))) volume := by
    rw [Measure.volume_eq_prod]
    exact h1.mul_prod h1
  have h3 : Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (-c * (|u.1.1| + |u.1.2.1| + |u.1.2.2|)) *
      (Real.exp (-c * (|u.2.1.1| + |u.2.1.2.1| + |u.2.1.2.2|)) *
       Real.exp (-c * (|u.2.2.1| + |u.2.2.2.1| + |u.2.2.2.2|)))) volume := by
    rw [Measure.volume_eq_prod]
    exact h1.mul_prod h2
  refine h3.congr (ae_of_all _ fun u => ?_)
  dsimp only
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma l1_le_three_norm3 (v : Vec3) : |v.1| + |v.2.1| + |v.2.2| ≤ 3 * norm3 v := by
  have h1 : |v.1| ≤ norm3 v := by
    unfold norm3 normSq3 dot3
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v.2.1, sq_nonneg v.2.2])
  have h2 : |v.2.1| ≤ norm3 v := by
    unfold norm3 normSq3 dot3
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v.1, sq_nonneg v.2.2])
  have h3 : |v.2.2| ≤ norm3 v := by
    unfold norm3 normSq3 dot3
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1])
  linarith

private lemma l1_vec9_le_nine_fourDiam (u : Vec3 × Vec3 × Vec3) :
    |u.1.1| + |u.1.2.1| + |u.1.2.2| +
      |u.2.1.1| + |u.2.1.2.1| + |u.2.1.2.2| +
      |u.2.2.1| + |u.2.2.2.1| + |u.2.2.2.2| ≤ 9 * fourDiam (fourVec0 u) := by
  have h0 : norm3 u.1 ≤ fourDiam (fourVec0 u) := by
    have hEq : norm3 u.1 = dist3 (fourVec0 u 0) (fourVec0 u 3) := by
      simp [fourVec0, dist3, sub3]
    rw [hEq]; unfold fourDiam
    exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  have h1 : norm3 u.2.1 ≤ fourDiam (fourVec0 u) := by
    have hEq : norm3 u.2.1 = dist3 (fourVec0 u 1) (fourVec0 u 3) := by
      simp [fourVec0, dist3, sub3]
    rw [hEq]; unfold fourDiam
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h2 : norm3 u.2.2 ≤ fourDiam (fourVec0 u) := by
    have hEq : norm3 u.2.2 = dist3 (fourVec0 u 2) (fourVec0 u 3) := by
      simp [fourVec0, dist3, sub3]
    rw [hEq]; unfold fourDiam
    exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  linarith [l1_le_three_norm3 u.1, l1_le_three_norm3 u.2.1, l1_le_three_norm3 u.2.2]

private lemma norm3_continuous' : Continuous (fun x : Vec3 => norm3 x) := by
  unfold norm3 normSq3 dot3
  exact Continuous.sqrt (((continuous_fst.mul continuous_fst).add
    ((continuous_fst.comp continuous_snd).mul (continuous_fst.comp continuous_snd))).add
    ((continuous_snd.comp continuous_snd).mul (continuous_snd.comp continuous_snd)))

private def measurableEquiv_add3_left (u : Vec3) : Vec3 ≃ᵐ Vec3 :=
  (MeasurableEquiv.addLeft u.1).prodCongr
    ((MeasurableEquiv.addLeft u.2.1).prodCongr (MeasurableEquiv.addLeft u.2.2))

private lemma measurePreserving_add3_left (u : Vec3) :
    MeasurePreserving (measurableEquiv_add3_left u) volume volume := by
  have h1 := MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) u.1
  have h2 := MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) u.2.1
  have h3 := MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) u.2.2
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact h1.prod (h2.prod h3)

private def measurableEquiv_add3_right (u : Vec3) : Vec3 ≃ᵐ Vec3 :=
  (MeasurableEquiv.addRight u.1).prodCongr
    ((MeasurableEquiv.addRight u.2.1).prodCongr (MeasurableEquiv.addRight u.2.2))

private lemma measurePreserving_add3_right (u : Vec3) :
    MeasurePreserving (measurableEquiv_add3_right u) volume volume := by
  have h1 := MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) u.1
  have h2 := MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) u.2.1
  have h3 := MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) u.2.2
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact h1.prod (h2.prod h3)

private def measurableEquiv_sub3_left (u : Vec3) : Vec3 ≃ᵐ Vec3 :=
  (MeasurableEquiv.subLeft u.1).prodCongr
    ((MeasurableEquiv.subLeft u.2.1).prodCongr (MeasurableEquiv.subLeft u.2.2))

private lemma measurePreserving_neg_real :
    MeasurePreserving (fun x : ℝ => -x) (volume : Measure ℝ) (volume : Measure ℝ) := by
  refine ⟨measurable_neg, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply measurable_neg hs]
  have heq : (fun x : ℝ => -x) ⁻¹' s = (fun x : ℝ => (-1 : ℝ) * x) ⁻¹' s := by
    ext x; simp
  rw [heq, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
  norm_num

private lemma measurePreserving_sub_left_real (a : ℝ) :
    MeasurePreserving (fun x : ℝ => a - x) (volume : Measure ℝ) (volume : Measure ℝ) := by
  have h := (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) a).comp
    measurePreserving_neg_real
  have heq : (fun x : ℝ => a + -x) = (fun x : ℝ => a - x) := by ext x; ring
  rwa [Function.comp_def, heq] at h

private lemma measurePreserving_sub3_left (u : Vec3) :
    MeasurePreserving (measurableEquiv_sub3_left u) volume volume := by
  have h1 := measurePreserving_sub_left_real u.1
  have h2 := measurePreserving_sub_left_real u.2.1
  have h3 := measurePreserving_sub_left_real u.2.2
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact h1.prod (h2.prod h3)

private def measurableEquiv_sub3_right (u : Vec3) : Vec3 ≃ᵐ Vec3 :=
  (MeasurableEquiv.subRight u.1).prodCongr
    ((MeasurableEquiv.subRight u.2.1).prodCongr (MeasurableEquiv.subRight u.2.2))

private lemma measurePreserving_sub3_right (u : Vec3) :
    MeasurePreserving (measurableEquiv_sub3_right u) volume volume := by
  have h1 := MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) u.1
  have h2 := MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) u.2.1
  have h3 := MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) u.2.2
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact h1.prod (h2.prod h3)

private def measurableEquiv_add9_right (x4 : Vec3) :
    (Vec3 × Vec3 × Vec3) ≃ᵐ (Vec3 × Vec3 × Vec3) :=
  (measurableEquiv_add3_right x4).prodCongr
    ((measurableEquiv_add3_right x4).prodCongr (measurableEquiv_add3_right x4))

private lemma measurePreserving_add9_right (x4 : Vec3) :
    MeasurePreserving (measurableEquiv_add9_right x4) volume volume := by
  have h := measurePreserving_add3_right x4
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact h.prod (h.prod h)

private def measurableEquiv_sub9_right (x4 : Vec3) :
    (Vec3 × Vec3 × Vec3) ≃ᵐ (Vec3 × Vec3 × Vec3) :=
  (measurableEquiv_sub3_right x4).prodCongr
    ((measurableEquiv_sub3_right x4).prodCongr (measurableEquiv_sub3_right x4))

private lemma measurePreserving_sub9_right (x4 : Vec3) :
    MeasurePreserving (measurableEquiv_sub9_right x4) volume volume := by
  have h := measurePreserving_sub3_right x4
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact h.prod (h.prod h)

private lemma measurePreserving_shear13 :
    MeasurePreserving
      (fun u : Vec3 × Vec3 × Vec3 => (sub3 u.1 u.2.2, u.2.1, u.2.2))
      volume volume := by
  have hmeas : Measurable (fun u : Vec3 × Vec3 × Vec3 => (sub3 u.1 u.2.2, u.2.1, u.2.2)) := by
    have hsub : Measurable (fun u : Vec3 × Vec3 × Vec3 => sub3 u.1 u.2.2) := by
      unfold sub3
      exact (measurable_fst.fst.sub measurable_snd.snd.fst).prodMk
        ((measurable_fst.snd.fst.sub measurable_snd.snd.snd.fst).prodMk
          (measurable_fst.snd.snd.sub measurable_snd.snd.snd.snd))
    exact hsub.prodMk (measurable_snd.fst.prodMk measurable_snd.snd)
  refine ⟨hmeas, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hmeas hs, Measure.volume_eq_prod,
    Measure.prod_apply_symm (hs.preimage hmeas), Measure.prod_apply_symm hs]
  refine lintegral_congr fun p => ?_
  have hslice_eq : (fun v : Vec3 => (v, p)) ⁻¹'
      ((fun u : Vec3 × Vec3 × Vec3 => (sub3 u.1 u.2.2, u.2.1, u.2.2)) ⁻¹' s) =
      (measurableEquiv_sub3_right p.2) ⁻¹' ((fun v : Vec3 => (v, p)) ⁻¹' s) := rfl
  rw [hslice_eq]
  have hsm : MeasurableSet ((fun v : Vec3 => (v, p)) ⁻¹' s) :=
    hs.preimage (measurable_id.prodMk measurable_const)
  exact (measurePreserving_sub3_right p.2).measure_preimage hsm.nullMeasurableSet

private lemma measurePreserving_shear12 :
    MeasurePreserving
      (fun u : Vec3 × Vec3 × Vec3 => (sub3 u.1 u.2.1, u.2.1, u.2.2))
      volume volume := by
  have hmeas : Measurable (fun u : Vec3 × Vec3 × Vec3 => (sub3 u.1 u.2.1, u.2.1, u.2.2)) := by
    have hsub : Measurable (fun u : Vec3 × Vec3 × Vec3 => sub3 u.1 u.2.1) := by
      unfold sub3
      exact (measurable_fst.fst.sub measurable_snd.fst.fst).prodMk
        ((measurable_fst.snd.fst.sub measurable_snd.fst.snd.fst).prodMk
          (measurable_fst.snd.snd.sub measurable_snd.fst.snd.snd))
    exact hsub.prodMk (measurable_snd.fst.prodMk measurable_snd.snd)
  refine ⟨hmeas, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hmeas hs, Measure.volume_eq_prod,
    Measure.prod_apply_symm (hs.preimage hmeas), Measure.prod_apply_symm hs]
  refine lintegral_congr fun p => ?_
  have hslice_eq : (fun v : Vec3 => (v, p)) ⁻¹'
      ((fun u : Vec3 × Vec3 × Vec3 => (sub3 u.1 u.2.1, u.2.1, u.2.2)) ⁻¹' s) =
      (measurableEquiv_sub3_right p.1) ⁻¹' ((fun v : Vec3 => (v, p)) ⁻¹' s) := rfl
  rw [hslice_eq]
  have hsm : MeasurableSet ((fun v : Vec3 => (v, p)) ⁻¹' s) :=
    hs.preimage (measurable_id.prodMk measurable_const)
  exact (measurePreserving_sub3_right p.1).measure_preimage hsm.nullMeasurableSet

private lemma integrable_weighted_G_of_yukawa
    (m Z R₀ ε C_G : ℝ) (hm : 0 < m) (hZ : 0 < Z) (_hR₀ : 0 ≤ R₀) (hε : 0 < ε) (hC : 0 ≤ C_G)
    (G : Vec3 → ℝ) (hG_meas : AEStronglyMeasurable G volume)
    (hG_nn : ∀ x : Vec3, 0 ≤ G x)
    (hG_loc : IntegrableOn G { x : Vec3 | norm3 x ≤ R₀ } volume)
    (hG_asymp : ∀ x : Vec3, R₀ < norm3 x →
      |G x - Z * yukawaKernel m x| ≤ C_G * Real.exp (-(m + ε) * norm3 x) / norm3 x)
    (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : Vec3 => Real.exp ((m - c) * norm3 x) * G x) volume := by
  let B_R : Set Vec3 := { x : Vec3 | norm3 x ≤ R₀ }
  have hBR_meas : MeasurableSet B_R := measurableSet_le norm3_continuous'.measurable measurable_const
  have hyuk_c : Integrable (yukawaKernel c) volume := by
    simpa [zero_mul, Real.exp_zero, one_mul] using (sec4_yukawa_pole_axis c 0 hc (by simpa using hc)).1
  have hyuk_ce : Integrable (yukawaKernel (c + ε)) volume := by
    have hce : 0 < c + ε := by linarith
    simpa [zero_mul, Real.exp_zero, one_mul] using (sec4_yukawa_pole_axis (c + ε) 0 hce (by simpa using hce)).1
  let maj : Vec3 → ℝ := fun x =>
    B_R.indicator (fun y => Real.exp (m * R₀) * G y) x +
    (Z * yukawaKernel c x + (4 * Real.pi * C_G) * yukawaKernel (c + ε) x)
  have hmaj_int : Integrable maj volume :=
    ((integrable_indicator_iff hBR_meas).mpr (hG_loc.const_mul (Real.exp (m * R₀)))).add
      ((hyuk_c.const_mul Z).add (hyuk_ce.const_mul (4 * Real.pi * C_G)))
  have hexp_meas : AEStronglyMeasurable (fun x : Vec3 => Real.exp ((m - c) * norm3 x)) volume :=
    (Real.continuous_exp.comp (continuous_const.mul norm3_continuous')).aestronglyMeasurable
  refine hmaj_int.mono' (hexp_meas.mul hG_meas) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hG_nn x)]
  by_cases hx : x ∈ B_R
  · have hx_le : norm3 x ≤ R₀ := hx
    have h1 : (m - c) * norm3 x ≤ m * R₀ := by nlinarith [norm3_nonneg' x]
    have h2_nn : 0 ≤ Z * yukawaKernel c x + (4 * Real.pi * C_G) * yukawaKernel (c + ε) x := by
      unfold yukawaKernel; positivity [norm3_nonneg' x, Real.pi_pos]
    dsimp only [maj]
    rw [Set.indicator_of_mem hx]
    have hmul := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (hG_nn x)
    linarith
  · have hx_gt : R₀ < norm3 x := not_le.mp hx
    have h1_nn : 0 ≤ B_R.indicator (fun y => Real.exp (m * R₀) * G y) x :=
      Set.indicator_nonneg (fun y _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (hG_nn y)) x
    have hG_ub : G x ≤ Z * yukawaKernel m x + C_G * Real.exp (-(m + ε) * norm3 x) / norm3 x := by
      linarith [(abs_le.mp (hG_asymp x hx_gt)).2]
    have htail : Real.exp ((m - c) * norm3 x) * G x ≤
        Z * yukawaKernel c x + (4 * Real.pi * C_G) * yukawaKernel (c + ε) x := by
      calc Real.exp ((m - c) * norm3 x) * G x
          ≤ Real.exp ((m - c) * norm3 x) *
              (Z * yukawaKernel m x + C_G * Real.exp (-(m + ε) * norm3 x) / norm3 x) :=
            mul_le_mul_of_nonneg_left hG_ub (le_of_lt (Real.exp_pos _))
        _ = Z * yukawaKernel c x + (4 * Real.pi * C_G) * yukawaKernel (c + ε) x := by
            unfold yukawaKernel
            have h1 : Real.exp ((m - c) * norm3 x) * Real.exp (-m * norm3 x) = Real.exp (-c * norm3 x) := by
              rw [← Real.exp_add]; congr 1; ring
            have h2 : Real.exp ((m - c) * norm3 x) * Real.exp (-(m + ε) * norm3 x) =
                Real.exp (-(c + ε) * norm3 x) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [mul_add]
            congr 1
            · rw [show Real.exp ((m - c) * norm3 x) * (Z * (Real.exp (-m * norm3 x) / (4 * Real.pi * norm3 x))) =
                Z * ((Real.exp ((m - c) * norm3 x) * Real.exp (-m * norm3 x)) / (4 * Real.pi * norm3 x)) by ring, h1]
            · rw [show Real.exp ((m - c) * norm3 x) * (C_G * Real.exp (-(m + ε) * norm3 x) / norm3 x) =
                C_G * (Real.exp ((m - c) * norm3 x) * Real.exp (-(m + ε) * norm3 x)) / norm3 x by ring, h2]
              field_simp [ne_of_gt Real.pi_pos]
    dsimp only [maj]; linarith

/-- **Section 4 (Integrability and Strict Positivity of `L(a)` from Zenodo 25438636 Thm. 1.1):**
Under the local `L¹` and asymptotic Yukawa conditions of `FourCurrentSystem.hG_yukawa`,
`x ↦ exp(a · x) * G x` is `Integrable` on `Vec3` and has strictly positive integral for every `|a| < m`. -/
theorem sec4_yukawa_L_integrable_and_pos
    (m Z R₀ ε C_G : ℝ) (hm : 0 < m) (hZ : 0 < Z) (hR₀ : 0 ≤ R₀) (hε : 0 < ε) (hC : 0 ≤ C_G)
    (G : Vec3 → ℝ) (hG_meas : AEStronglyMeasurable G volume)
    (hG_nn : ∀ x : Vec3, 0 ≤ G x)
    (hG_loc : IntegrableOn G { x : Vec3 | norm3 x ≤ R₀ } volume)
    (hG_asymp : ∀ x : Vec3, R₀ < norm3 x →
      |G x - Z * yukawaKernel m x| ≤ C_G * Real.exp (-(m + ε) * norm3 x) / norm3 x)
    (a : Vec3) (ha : norm3 a < m) :
    Integrable (fun x : Vec3 => Real.exp (dot3 a x) * G x) volume ∧
    0 < ∫ x : Vec3, Real.exp (dot3 a x) * G x := by
  have hgap : 0 < m - norm3 a := by linarith
  have hdom := integrable_weighted_G_of_yukawa m Z R₀ ε C_G hm hZ hR₀ hε hC G hG_meas hG_nn
    hG_loc hG_asymp (m - norm3 a) hgap
  have hexp_meas : AEStronglyMeasurable (fun x : Vec3 => Real.exp (dot3 a x)) volume := by
    have hc : Continuous (fun x : Vec3 => Real.exp (dot3 a x)) := by
      unfold dot3
      exact Real.continuous_exp.comp (((continuous_const.mul continuous_fst).add
        (continuous_const.mul (continuous_fst.comp continuous_snd))).add
        (continuous_const.mul (continuous_snd.comp continuous_snd)))
    exact hc.aestronglyMeasurable
  have hG_int : Integrable (fun x : Vec3 => Real.exp (dot3 a x) * G x) volume := by
    refine hdom.mono' (hexp_meas.mul hG_meas) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hG_nn x)]
    have h1 : m - (m - norm3 a) = norm3 a := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (le_trans (le_abs_self _) (abs_dot3_le' a x))) (hG_nn x)
  refine ⟨hG_int, ?_⟩
  obtain ⟨R₁, hR₁_gt, hR₁_exp⟩ : ∃ R₁ : ℝ, max R₀ 1 < R₁ ∧
      C_G * Real.exp (-ε * R₁) ≤ Z / (8 * Real.pi) := by
    let R₁ : ℝ := max (max R₀ 1 + 1) ((Real.log (8 * Real.pi * (C_G + 1) / Z) + 1) / ε)
    refine ⟨R₁, by linarith [le_max_left (max R₀ 1 + 1) ((Real.log (8 * Real.pi * (C_G + 1) / Z) + 1) / ε)], ?_⟩
    have hge : (Real.log (8 * Real.pi * (C_G + 1) / Z) + 1) / ε ≤ R₁ := le_max_right _ _
    have hεR : Real.log (8 * Real.pi * (C_G + 1) / Z) + 1 ≤ ε * R₁ := by
      have h1 := mul_le_mul_of_nonneg_left hge (le_of_lt hε)
      rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at h1
    have hpos_arg : 0 < 8 * Real.pi * (C_G + 1) / Z := by positivity [Real.pi_pos]
    have hexp_le : Real.exp (-ε * R₁) ≤ Z / (8 * Real.pi * (C_G + 1)) := by
      have h1 : Real.exp (-ε * R₁) ≤ Real.exp (-Real.log (8 * Real.pi * (C_G + 1) / Z)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log hpos_arg, inv_div] at h1
      exact h1
    calc C_G * Real.exp (-ε * R₁)
        ≤ C_G * (Z / (8 * Real.pi * (C_G + 1))) := mul_le_mul_of_nonneg_left hexp_le hC
      _ ≤ (C_G + 1) * (Z / (8 * Real.pi * (C_G + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity [Real.pi_pos])
      _ = Z / (8 * Real.pi) := by field_simp [ne_of_gt Real.pi_pos, show C_G + 1 ≠ 0 by linarith]
  let U : Set Vec3 := { x : Vec3 | R₁ < norm3 x ∧ norm3 x < R₁ + 1 }
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const norm3_continuous').inter (isOpen_lt norm3_continuous' continuous_const)
  have hR₁_pos : 0 < R₁ := lt_trans (lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)) hR₁_gt
  have hR₀_lt : R₀ < R₁ := lt_of_le_of_lt (le_max_left R₀ 1) hR₁_gt
  have hU_ne : U.Nonempty := by
    refine ⟨(R₁ + 1 / 2, 0, 0), ?_⟩
    have hnorm : norm3 (R₁ + 1 / 2, 0, 0) = R₁ + 1 / 2 := by
      unfold norm3 normSq3 dot3
      have harg : (R₁ + 1 / 2) * (R₁ + 1 / 2) + 0 * 0 + 0 * 0 = (R₁ + 1 / 2) ^ 2 := by ring
      rw [harg, Real.sqrt_sq (by linarith)]
    exact ⟨by rw [hnorm]; linarith, by rw [hnorm]; linarith⟩
  have hU_vol_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hU_vol_lt : volume U < ⊤ := by
    have hsub : U ⊆ Set.Icc (-(R₁ + 1)) (R₁ + 1) ×ˢ
        (Set.Icc (-(R₁ + 1)) (R₁ + 1) ×ˢ Set.Icc (-(R₁ + 1)) (R₁ + 1)) := by
      intro x hx
      have hle : norm3 x ≤ R₁ + 1 := le_of_lt hx.2
      have hx1 : |x.1| ≤ R₁ + 1 := by
        unfold norm3 normSq3 dot3 at hle
        rw [← Real.sqrt_sq_eq_abs]
        exact le_trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2])) hle
      have hx2 : |x.2.1| ≤ R₁ + 1 := by
        unfold norm3 normSq3 dot3 at hle
        rw [← Real.sqrt_sq_eq_abs]
        exact le_trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.2])) hle
      have hx3 : |x.2.2| ≤ R₁ + 1 := by
        unfold norm3 normSq3 dot3 at hle
        rw [← Real.sqrt_sq_eq_abs]
        exact le_trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1])) hle
      exact ⟨abs_le.mp hx1, abs_le.mp hx2, abs_le.mp hx3⟩
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp [Real.volume_Icc])
      (ENNReal.mul_lt_top (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc]))
  let c₀ : ℝ := Real.exp (-m * (R₁ + 1)) * ((Z / (8 * Real.pi)) * Real.exp (-m * (R₁ + 1)) / (R₁ + 1))
  have hc₀_pos : 0 < c₀ := by positivity [Real.pi_pos]
  have hU_lb : ∀ x ∈ U, c₀ ≤ Real.exp (dot3 a x) * G x := by
    intro x hx
    have hx_gt : R₀ < norm3 x := lt_trans hR₀_lt hx.1
    have hx_pos : 0 < norm3 x := lt_trans hR₁_pos hx.1
    have hasym := (abs_le.mp (hG_asymp x hx_gt)).1
    have hGx_lb : (Z / (8 * Real.pi)) * Real.exp (-m * (R₁ + 1)) / (R₁ + 1) ≤ G x := by
      have h1 : Z * yukawaKernel m x - C_G * Real.exp (-(m + ε) * norm3 x) / norm3 x ≤ G x := by linarith
      have hexp_split : Real.exp (-(m + ε) * norm3 x) =
          Real.exp (-ε * norm3 x) * Real.exp (-m * norm3 x) := by
        rw [← Real.exp_add]; congr 1; ring
      have hCG_le : C_G * Real.exp (-ε * norm3 x) ≤ Z / (8 * Real.pi) := by
        calc C_G * Real.exp (-ε * norm3 x)
            ≤ C_G * Real.exp (-ε * R₁) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.1])) hC
          _ ≤ Z / (8 * Real.pi) := hR₁_exp
      have h2 : (Z / (8 * Real.pi)) * Real.exp (-m * norm3 x) / norm3 x ≤
          Z * yukawaKernel m x - C_G * Real.exp (-(m + ε) * norm3 x) / norm3 x := by
        rw [hexp_split]
        unfold yukawaKernel
        have hrew : Z * (Real.exp (-m * norm3 x) / (4 * Real.pi * norm3 x)) -
            C_G * (Real.exp (-ε * norm3 x) * Real.exp (-m * norm3 x)) / norm3 x =
            (Z / (4 * Real.pi) - C_G * Real.exp (-ε * norm3 x)) *
              (Real.exp (-m * norm3 x) / norm3 x) := by
          field_simp [ne_of_gt Real.pi_pos, ne_of_gt hx_pos]
        rw [hrew, mul_div_assoc]
        have hcoeff : Z / (8 * Real.pi) ≤ Z / (4 * Real.pi) - C_G * Real.exp (-ε * norm3 x) := by
          have hhalf : Z / (4 * Real.pi) - Z / (8 * Real.pi) = Z / (8 * Real.pi) := by
            field_simp [ne_of_gt Real.pi_pos]; ring
          linarith
        exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
      have h3 : (Z / (8 * Real.pi)) * Real.exp (-m * (R₁ + 1)) / (R₁ + 1) ≤
          (Z / (8 * Real.pi)) * Real.exp (-m * norm3 x) / norm3 x := by
        have hnum : (Z / (8 * Real.pi)) * Real.exp (-m * (R₁ + 1)) ≤
            (Z / (8 * Real.pi)) * Real.exp (-m * norm3 x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.2])) (by positivity [Real.pi_pos])
        exact div_le_div₀ (by positivity [Real.pi_pos]) hnum hx_pos (le_of_lt hx.2)
      linarith
    have hexp_a : Real.exp (-m * (R₁ + 1)) ≤ Real.exp (dot3 a x) := by
      apply Real.exp_le_exp.mpr
      have hcs := (abs_le.mp (abs_dot3_le' a x)).1
      have h1 : norm3 a * norm3 x ≤ m * (R₁ + 1) :=
        mul_le_mul (le_of_lt ha) (le_of_lt hx.2) (norm3_nonneg' x) (le_of_lt hm)
      linarith
    exact mul_le_mul hexp_a hGx_lb (by positivity [Real.pi_pos]) (le_of_lt (Real.exp_pos _))
  have hint_pos : 0 < ∫ x in U, c₀ := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    have hvol_real : 0 < (volume U).toReal := ENNReal.toReal_pos (ne_of_gt hU_vol_pos) (ne_of_lt hU_vol_lt)
    exact mul_pos hvol_real hc₀_pos
  have hint_le1 : (∫ x in U, c₀) ≤ ∫ x in U, Real.exp (dot3 a x) * G x :=
    setIntegral_mono_on (integrableOn_const (ne_of_lt hU_vol_lt)) hG_int.integrableOn
      hU_open.measurableSet hU_lb
  have hint_le2 : (∫ x in U, Real.exp (dot3 a x) * G x) ≤ ∫ x : Vec3, Real.exp (dot3 a x) * G x :=
    setIntegral_le_integral hG_int (ae_of_all _ fun x => mul_nonneg (le_of_lt (Real.exp_pos _)) (hG_nn x))
  linarith

/-- **Section 4 (Integrability, Strict Positivity, and `r ↑ 1` Continuity of `B(a) = ∫ e^{a·x} G(x)² dx`):**
Directly from `hG_yukawa` + local `L²` integrability of `G` on `{|x| ≤ R₀}` (`0 < R₀`), discharges
integrability, positivity, and continuity of `B(a)` for every `|a| < 2m` from the same `G`. -/
theorem sec4_B_integrable_pos_tendsto
    (m Z R₀ ε C_G : ℝ) (hm : 0 < m) (hZ : 0 < Z) (hR₀ : 0 < R₀) (hε : 0 < ε) (hC : 0 ≤ C_G)
    (G : Vec3 → ℝ) (hG_meas : AEStronglyMeasurable G volume)
    (hG_nn : ∀ x : Vec3, 0 ≤ G x)
    (hG_sq_loc : IntegrableOn (fun x : Vec3 => (G x) ^ 2) { x : Vec3 | norm3 x ≤ R₀ } volume)
    (hG_asymp : ∀ x : Vec3, R₀ < norm3 x →
      |G x - Z * yukawaKernel m x| ≤ C_G * Real.exp (-(m + ε) * norm3 x) / norm3 x)
    (a : Vec3) (ha : norm3 a < 2 * m) :
    Integrable (fun x : Vec3 => Real.exp (dot3 a x) * (G x) ^ 2) volume ∧
    0 < ∫ x : Vec3, Real.exp (dot3 a x) * (G x) ^ 2 ∧
    Tendsto (fun r : ℝ => ∫ x : Vec3, Real.exp (dot3 (smul3 r a) x) * (G x) ^ 2)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (∫ x : Vec3, Real.exp (dot3 a x) * (G x) ^ 2)) := by
  let B_R : Set Vec3 := { x : Vec3 | norm3 x ≤ R₀ }
  have hBR_meas : MeasurableSet B_R := measurableSet_le norm3_continuous'.measurable measurable_const
  let c_gap : ℝ := 2 * m - norm3 a
  have hc_gap : 0 < c_gap := by dsimp only [c_gap]; linarith
  let C_tail : ℝ := ((Z / (4 * Real.pi) + C_G) / R₀) ^ 2
  have hC_tail_nn : 0 ≤ C_tail := sq_nonneg _
  -- Uniform integrable majorant `maj x = 1_{B_R} e^{2m R₀} G(x)² + C_tail * e^{-(c_gap/3) ‖x‖₁}`
  let maj : Vec3 → ℝ := fun x =>
    B_R.indicator (fun y => Real.exp (2 * m * R₀) * (G y) ^ 2) x +
    C_tail * Real.exp (-(c_gap / 3) * (|x.1| + |x.2.1| + |x.2.2|))
  have hmaj_int : Integrable maj volume :=
    ((integrable_indicator_iff hBR_meas).mpr (hG_sq_loc.const_mul (Real.exp (2 * m * R₀)))).add
      ((integrable_exp_neg_l1_vec3 (c_gap / 3) (by linarith)).const_mul C_tail)
  have hbound_r : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ x : Vec3,
      ‖Real.exp (dot3 (smul3 r a) x) * (G x) ^ 2‖ ≤ maj x := by
    intro r hr0 hr1 x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
    have hdot_le : dot3 (smul3 r a) x ≤ norm3 a * norm3 x := by
      have h1 : dot3 (smul3 r a) x = r * dot3 a x := by unfold dot3 smul3; ring
      rw [h1]
      calc r * dot3 a x ≤ r * (norm3 a * norm3 x) :=
            mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (abs_dot3_le' a x)) hr0
        _ ≤ 1 * (norm3 a * norm3 x) :=
            mul_le_mul_of_nonneg_right hr1 (mul_nonneg (norm3_nonneg' _) (norm3_nonneg' _))
        _ = norm3 a * norm3 x := one_mul _
    by_cases hx : x ∈ B_R
    · have hx_le : norm3 x ≤ R₀ := hx
      have hexp : Real.exp (dot3 (smul3 r a) x) ≤ Real.exp (2 * m * R₀) :=
        Real.exp_le_exp.mpr (le_trans hdot_le (by nlinarith [norm3_nonneg' x]))
      have h2_nn : 0 ≤ C_tail * Real.exp (-(c_gap / 3) * (|x.1| + |x.2.1| + |x.2.2|)) := by positivity
      dsimp only [maj]
      rw [Set.indicator_of_mem hx]
      have hmul := mul_le_mul_of_nonneg_right hexp (sq_nonneg (G x))
      linarith
    · have hx_gt : R₀ < norm3 x := not_le.mp hx
      have hx_pos : 0 < norm3 x := lt_trans hR₀ hx_gt
      have h1_nn : 0 ≤ B_R.indicator (fun y => Real.exp (2 * m * R₀) * (G y) ^ 2) x :=
        Set.indicator_nonneg (fun y _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _)) x
      have hG_ub : G x ≤ ((Z / (4 * Real.pi) + C_G) / R₀) * Real.exp (-m * norm3 x) := by
        have h1 : G x ≤ Z * yukawaKernel m x + C_G * Real.exp (-(m + ε) * norm3 x) / norm3 x := by
          linarith [(abs_le.mp (hG_asymp x hx_gt)).2]
        have heps_le : Real.exp (-(m + ε) * norm3 x) ≤ Real.exp (-m * norm3 x) :=
          Real.exp_le_exp.mpr (by nlinarith [norm3_nonneg' x])
        have hnum : Z * yukawaKernel m x + C_G * Real.exp (-(m + ε) * norm3 x) / norm3 x ≤
            (Z / (4 * Real.pi) + C_G) * (Real.exp (-m * norm3 x) / norm3 x) := by
          unfold yukawaKernel
          have hrew1 : Z * (Real.exp (-m * norm3 x) / (4 * Real.pi * norm3 x)) =
              (Z / (4 * Real.pi)) * (Real.exp (-m * norm3 x) / norm3 x) := by
            field_simp [ne_of_gt Real.pi_pos, ne_of_gt hx_pos]
          have hrew2 : C_G * Real.exp (-(m + ε) * norm3 x) / norm3 x ≤
              C_G * (Real.exp (-m * norm3 x) / norm3 x) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right heps_le (le_of_lt hx_pos)) hC
          linarith
        have hinv : Real.exp (-m * norm3 x) / norm3 x ≤ Real.exp (-m * norm3 x) / R₀ :=
          div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) hR₀ (le_of_lt hx_gt)
        have hcomb := le_trans h1 (le_trans hnum
          (mul_le_mul_of_nonneg_left hinv (by positivity [Real.pi_pos])))
        simpa [div_mul_eq_mul_div, mul_div_assoc] using hcomb
      have hG2_ub : (G x) ^ 2 ≤ C_tail * Real.exp (-2 * m * norm3 x) := by
        have hsq := pow_le_pow_left₀ (hG_nn x) hG_ub 2
        rw [mul_pow, ← Real.exp_nat_mul] at hsq
        have hexp_eq : (2 : ℕ) * (-m * norm3 x) = -2 * m * norm3 x := by push_cast; ring
        rw [hexp_eq] at hsq
        exact hsq
      have htail : Real.exp (dot3 (smul3 r a) x) * (G x) ^ 2 ≤
          C_tail * Real.exp (-(c_gap / 3) * (|x.1| + |x.2.1| + |x.2.2|)) := by
        calc Real.exp (dot3 (smul3 r a) x) * (G x) ^ 2
            ≤ Real.exp (norm3 a * norm3 x) * (C_tail * Real.exp (-2 * m * norm3 x)) :=
              mul_le_mul (Real.exp_le_exp.mpr hdot_le) hG2_ub (sq_nonneg _) (le_of_lt (Real.exp_pos _))
          _ = C_tail * Real.exp (-c_gap * norm3 x) := by
              rw [← mul_assoc, mul_comm (Real.exp _) C_tail, mul_assoc, ← Real.exp_add]
              congr 2; dsimp only [c_gap]; ring
          _ ≤ C_tail * Real.exp (-(c_gap / 3) * (|x.1| + |x.2.1| + |x.2.2|)) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith [l1_le_three_norm3 x])) hC_tail_nn
      dsimp only [maj]; linarith
  have hexp_meas : ∀ r : ℝ, AEStronglyMeasurable (fun x : Vec3 => Real.exp (dot3 (smul3 r a) x)) volume := by
    intro r
    have hc : Continuous (fun x : Vec3 => Real.exp (dot3 (smul3 r a) x)) := by
      unfold dot3 smul3
      exact Real.continuous_exp.comp (((continuous_const.mul continuous_fst).add
        (continuous_const.mul (continuous_fst.comp continuous_snd))).add
        (continuous_const.mul (continuous_snd.comp continuous_snd)))
    exact hc.aestronglyMeasurable
  have hB_int : Integrable (fun x : Vec3 => Real.exp (dot3 a x) * (G x) ^ 2) volume := by
    have h1 := hmaj_int.mono' ((hexp_meas 1).mul (hG_meas.pow 2)) (ae_of_all _ (hbound_r 1 zero_le_one le_rfl))
    refine h1.congr (ae_of_all _ fun x => ?_)
    dsimp only; simp [smul3]
  refine ⟨hB_int, ?_, ?_⟩
  · -- Strict positivity on the same large shell `{R₁ < norm3 x < R₁ + 1}`
    obtain ⟨R₁, hR₁_gt, hR₁_exp⟩ : ∃ R₁ : ℝ, max R₀ 1 < R₁ ∧
        C_G * Real.exp (-ε * R₁) ≤ Z / (8 * Real.pi) := by
      let R₁ : ℝ := max (max R₀ 1 + 1) ((Real.log (8 * Real.pi * (C_G + 1) / Z) + 1) / ε)
      refine ⟨R₁, by linarith [le_max_left (max R₀ 1 + 1) ((Real.log (8 * Real.pi * (C_G + 1) / Z) + 1) / ε)], ?_⟩
      have hge : (Real.log (8 * Real.pi * (C_G + 1) / Z) + 1) / ε ≤ R₁ := le_max_right _ _
      have hεR : Real.log (8 * Real.pi * (C_G + 1) / Z) + 1 ≤ ε * R₁ := by
        have h1 := mul_le_mul_of_nonneg_left hge (le_of_lt hε)
        rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at h1
      have hpos_arg : 0 < 8 * Real.pi * (C_G + 1) / Z := by positivity [Real.pi_pos]
      have hexp_le : Real.exp (-ε * R₁) ≤ Z / (8 * Real.pi * (C_G + 1)) := by
        have h1 : Real.exp (-ε * R₁) ≤ Real.exp (-Real.log (8 * Real.pi * (C_G + 1) / Z)) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg, Real.exp_log hpos_arg, inv_div] at h1
        exact h1
      calc C_G * Real.exp (-ε * R₁)
          ≤ C_G * (Z / (8 * Real.pi * (C_G + 1))) := mul_le_mul_of_nonneg_left hexp_le hC
        _ ≤ (C_G + 1) * (Z / (8 * Real.pi * (C_G + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity [Real.pi_pos])
        _ = Z / (8 * Real.pi) := by field_simp [ne_of_gt Real.pi_pos, show C_G + 1 ≠ 0 by linarith]
    let U : Set Vec3 := { x : Vec3 | R₁ < norm3 x ∧ norm3 x < R₁ + 1 }
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const norm3_continuous').inter (isOpen_lt norm3_continuous' continuous_const)
    have hR₁_pos : 0 < R₁ := lt_trans (lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)) hR₁_gt
    have hR₀_lt : R₀ < R₁ := lt_of_le_of_lt (le_max_left R₀ 1) hR₁_gt
    have hU_ne : U.Nonempty := by
      refine ⟨(R₁ + 1 / 2, 0, 0), ?_⟩
      have hnorm : norm3 (R₁ + 1 / 2, 0, 0) = R₁ + 1 / 2 := by
        unfold norm3 normSq3 dot3
        have harg : (R₁ + 1 / 2) * (R₁ + 1 / 2) + 0 * 0 + 0 * 0 = (R₁ + 1 / 2) ^ 2 := by ring
        rw [harg, Real.sqrt_sq (by linarith)]
      exact ⟨by rw [hnorm]; linarith, by rw [hnorm]; linarith⟩
    have hU_vol_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
    have hU_vol_lt : volume U < ⊤ := by
      have hsub : U ⊆ Set.Icc (-(R₁ + 1)) (R₁ + 1) ×ˢ
          (Set.Icc (-(R₁ + 1)) (R₁ + 1) ×ˢ Set.Icc (-(R₁ + 1)) (R₁ + 1)) := by
        intro x hx
        have hle : norm3 x ≤ R₁ + 1 := le_of_lt hx.2
        have hx1 : |x.1| ≤ R₁ + 1 := by
          unfold norm3 normSq3 dot3 at hle
          rw [← Real.sqrt_sq_eq_abs]
          exact le_trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2])) hle
        have hx2 : |x.2.1| ≤ R₁ + 1 := by
          unfold norm3 normSq3 dot3 at hle
          rw [← Real.sqrt_sq_eq_abs]
          exact le_trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.2])) hle
        have hx3 : |x.2.2| ≤ R₁ + 1 := by
          unfold norm3 normSq3 dot3 at hle
          rw [← Real.sqrt_sq_eq_abs]
          exact le_trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1])) hle
        exact ⟨abs_le.mp hx1, abs_le.mp hx2, abs_le.mp hx3⟩
      refine lt_of_le_of_lt (measure_mono hsub) ?_
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp [Real.volume_Icc])
        (ENNReal.mul_lt_top (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc]))
    let g₀ : ℝ := (Z / (8 * Real.pi)) * Real.exp (-m * (R₁ + 1)) / (R₁ + 1)
    let c₀ : ℝ := Real.exp (-2 * m * (R₁ + 1)) * g₀ ^ 2
    have hg₀_pos : 0 < g₀ := by positivity [Real.pi_pos]
    have hc₀_pos : 0 < c₀ := by positivity
    have hU_lb : ∀ x ∈ U, c₀ ≤ Real.exp (dot3 a x) * (G x) ^ 2 := by
      intro x hx
      have hx_gt : R₀ < norm3 x := lt_trans hR₀_lt hx.1
      have hx_pos : 0 < norm3 x := lt_trans hR₁_pos hx.1
      have hasym := (abs_le.mp (hG_asymp x hx_gt)).1
      have hGx_lb : g₀ ≤ G x := by
        have h1 : Z * yukawaKernel m x - C_G * Real.exp (-(m + ε) * norm3 x) / norm3 x ≤ G x := by linarith
        have hexp_split : Real.exp (-(m + ε) * norm3 x) =
            Real.exp (-ε * norm3 x) * Real.exp (-m * norm3 x) := by
          rw [← Real.exp_add]; congr 1; ring
        have hCG_le : C_G * Real.exp (-ε * norm3 x) ≤ Z / (8 * Real.pi) := by
          calc C_G * Real.exp (-ε * norm3 x)
              ≤ C_G * Real.exp (-ε * R₁) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.1])) hC
            _ ≤ Z / (8 * Real.pi) := hR₁_exp
        have h2 : (Z / (8 * Real.pi)) * Real.exp (-m * norm3 x) / norm3 x ≤
            Z * yukawaKernel m x - C_G * Real.exp (-(m + ε) * norm3 x) / norm3 x := by
          rw [hexp_split]; unfold yukawaKernel
          have hrew : Z * (Real.exp (-m * norm3 x) / (4 * Real.pi * norm3 x)) -
              C_G * (Real.exp (-ε * norm3 x) * Real.exp (-m * norm3 x)) / norm3 x =
              (Z / (4 * Real.pi) - C_G * Real.exp (-ε * norm3 x)) *
                (Real.exp (-m * norm3 x) / norm3 x) := by
            field_simp [ne_of_gt Real.pi_pos, ne_of_gt hx_pos]
          rw [hrew, mul_div_assoc]
          have hcoeff : Z / (8 * Real.pi) ≤ Z / (4 * Real.pi) - C_G * Real.exp (-ε * norm3 x) := by
            have hhalf : Z / (4 * Real.pi) - Z / (8 * Real.pi) = Z / (8 * Real.pi) := by
              field_simp [ne_of_gt Real.pi_pos]; ring
            linarith
          exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
        have h3 : g₀ ≤ (Z / (8 * Real.pi)) * Real.exp (-m * norm3 x) / norm3 x := by
          have hnum : (Z / (8 * Real.pi)) * Real.exp (-m * (R₁ + 1)) ≤
              (Z / (8 * Real.pi)) * Real.exp (-m * norm3 x) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.2])) (by positivity [Real.pi_pos])
          exact div_le_div₀ (by positivity [Real.pi_pos]) hnum hx_pos (le_of_lt hx.2)
        linarith
      have hG2_lb : g₀ ^ 2 ≤ (G x) ^ 2 := pow_le_pow_left₀ (le_of_lt hg₀_pos) hGx_lb 2
      have hexp_a : Real.exp (-2 * m * (R₁ + 1)) ≤ Real.exp (dot3 a x) := by
        apply Real.exp_le_exp.mpr
        have hcs := (abs_le.mp (abs_dot3_le' a x)).1
        have h1 : norm3 a * norm3 x ≤ 2 * m * (R₁ + 1) :=
          mul_le_mul (le_of_lt ha) (le_of_lt hx.2) (norm3_nonneg' x) (by linarith)
        linarith
      exact mul_le_mul hexp_a hG2_lb (sq_nonneg _) (le_of_lt (Real.exp_pos _))
    have hint_pos : 0 < ∫ x in U, c₀ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      exact mul_pos (ENNReal.toReal_pos (ne_of_gt hU_vol_pos) (ne_of_lt hU_vol_lt)) hc₀_pos
    have hint_le1 : (∫ x in U, c₀) ≤ ∫ x in U, Real.exp (dot3 a x) * (G x) ^ 2 :=
      setIntegral_mono_on (integrableOn_const (ne_of_lt hU_vol_lt)) hB_int.integrableOn
        hU_open.measurableSet hU_lb
    have hint_le2 : (∫ x in U, Real.exp (dot3 a x) * (G x) ^ 2) ≤
        ∫ x : Vec3, Real.exp (dot3 a x) * (G x) ^ 2 :=
      setIntegral_le_integral hB_int (ae_of_all _ fun x => mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _))
    linarith
  · -- Continuity `r ↑ 1` by Dominated Convergence
    refine tendsto_integral_filter_of_dominated_convergence maj ?_ ?_ hmaj_int ?_
    · exact Eventually.of_forall fun r => (hexp_meas r).mul (hG_meas.pow 2)
    · have hpos : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), 0 ≤ r :=
        nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num : (0 : ℝ) < 1))
      have hlt : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), r ≤ 1 :=
        eventually_of_mem self_mem_nhdsWithin fun r hr => le_of_lt hr
      filter_upwards [hpos, hlt] with r hr0 hr1
      exact ae_of_all _ (hbound_r r hr0 hr1)
    · refine ae_of_all _ fun x => ?_
      have hc : Continuous (fun r : ℝ => Real.exp (dot3 (smul3 r a) x) * (G x) ^ 2) := by
        unfold dot3 smul3; fun_prop
      simpa [smul3] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds

private lemma rpow_weighted_le_add {a b η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hη0 : 0 < η) (hη1 : η < 1) :
    a ^ (1 - η) * b ^ η ≤ a + b := by
  have h1m : 0 ≤ 1 - η := by linarith
  have hη_nn : 0 ≤ η := le_of_lt hη0
  rcases le_total a b with hab | hba
  · calc a ^ (1 - η) * b ^ η
        ≤ b ^ (1 - η) * b ^ η :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hab h1m) (Real.rpow_nonneg hb η)
      _ = b ^ ((1 - η) + η) := by
          rcases eq_or_lt_of_le hb with rfl | hb_pos
          · rw [Real.zero_rpow (by linarith), Real.zero_rpow (ne_of_gt hη0), mul_zero,
              Real.zero_rpow (by linarith)]
          · exact (Real.rpow_add hb_pos _ _).symm
      _ = b := by rw [sub_add_cancel, Real.rpow_one]
      _ ≤ a + b := by linarith
  · calc a ^ (1 - η) * b ^ η
        ≤ a ^ (1 - η) * a ^ η :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hba hη_nn) (Real.rpow_nonneg ha _)
      _ = a ^ ((1 - η) + η) := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · rw [Real.zero_rpow (by linarith), Real.zero_rpow (ne_of_gt hη0), mul_zero,
              Real.zero_rpow (by linarith)]
          · exact (Real.rpow_add ha_pos _ _).symm
      _ = a := by rw [sub_add_cancel, Real.rpow_one]
      _ ≤ a + b := by linarith

/-- **Section 4 (Genuine Mathlib Integrability of `L_q D` from ACTUAL Huang Eq. (2.5) Pair Bounds):**
Assumes ONLY the literal two-current pair inequalities `0 ≤ D_dens u ≤ G(u₁ - u₃) G(u₂)` and
`0 ≤ D_dens u ≤ G(u₁ - u₂) G(u₃)` (Paper Eq. (4.3), Huang Hexagon 2612.02399v2 Eq. (2.5)) together
with `hG_yukawa` (Zenodo 25438636 Thm. 1.1) — requiring NO pointwise exponential envelope on `fourDiam > R_D`
(avoiding the 3-point-cluster singularity). Proved via `sec4_geom_mean_decay`, weighted AM-GM
`a^{1-η} b^η ≤ a + b`, and measure-preserving shears `(u₁ - u₃, u₂, u₃)` and `(u₁ - u₂, u₂, u₃)`. -/
theorem sec4_D_dens_integrable_from_pair_bounds
    (m Z R₀ ε C_G : ℝ) (hm : 0 < m) (hZ : 0 < Z) (hR₀ : 0 ≤ R₀) (hε : 0 < ε) (hC : 0 ≤ C_G)
    (G : Vec3 → ℝ) (hG_meas : AEStronglyMeasurable G volume)
    (hG_nn : ∀ x : Vec3, 0 ≤ G x)
    (hG_loc : IntegrableOn G { x : Vec3 | norm3 x ≤ R₀ } volume)
    (hG_asymp : ∀ x : Vec3, R₀ < norm3 x →
      |G x - Z * yukawaKernel m x| ≤ C_G * Real.exp (-(m + ε) * norm3 x) / norm3 x)
    (D_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hD_meas : AEStronglyMeasurable D_dens volume)
    (hD_nn : ∀ u, 0 ≤ D_dens u)
    (hD_pair : ∀ᵐ u : Vec3 × Vec3 × Vec3 ∂volume,
      D_dens u ≤ G (sub3 u.1 u.2.2) * G u.2.1 ∧
      D_dens u ≤ G (sub3 u.1 u.2.1) * G u.2.2)
    (q : Fin 4 → Vec3) (hq02 : q 0 = neg3 (q 2)) (hq13 : q 1 = neg3 (q 3))
    (hq_lt : ∀ i : Fin 4, norm3 (q i) < m) :
    Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * D_dens u) volume := by
  let qMax := max (norm3 (q 0)) (norm3 (q 1))
  have hqMax_lt : qMax < m := max_lt (hq_lt 0) (hq_lt 1)
  have hqMax_nn : 0 ≤ qMax := le_trans (norm3_nonneg' _) (le_max_left _ _)
  let η : ℝ := (1 - qMax / m) / 2
  have hdiv : qMax / m < 1 := (div_lt_one hm).mpr hqMax_lt
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη1 : η < 1 - qMax / m := by dsimp only [η]; linarith
  have hη_lt1 : η < 1 := by linarith [div_nonneg hqMax_nn (le_of_lt hm)]
  let δ := min ((1 - η) * m - qMax) (η * m)
  obtain ⟨hδ_pos, hdecay⟩ := sec4_geom_mean_decay m η q hm hq02 hq13 hη0 hη1
  let c : ℝ := δ / 3
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  -- Weighted 3D integrable factors `fG x = exp((m - c) |x|) G(x)` and `fE x = exp(-c |x|)`
  let fG : Vec3 → ℝ := fun x => Real.exp ((m - c) * norm3 x) * G x
  let fE : Vec3 → ℝ := fun x => Real.exp (-c * norm3 x)
  have hfG_int : Integrable fG volume :=
    integrable_weighted_G_of_yukawa m Z R₀ ε C_G hm hZ hR₀ hε hC G hG_meas hG_nn
      hG_loc hG_asymp c hc_pos
  have hfE_int : Integrable fE volume := by
    have h1 := integrable_exp_neg_l1_vec3 (c / 3) (by linarith)
    have hmeas : AEStronglyMeasurable fE volume :=
      (Real.continuous_exp.comp (continuous_const.mul norm3_continuous')).aestronglyMeasurable
    refine h1.mono' hmeas (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [l1_le_three_norm3 x])
  -- Pull back triple products under measure-preserving shears `shear13` and `shear12`
  have hGE_int : Integrable (fun p : Vec3 × Vec3 => fG p.1 * fE p.2) volume := by
    rw [Measure.volume_eq_prod]; exact hfG_int.mul_prod hfE_int
  have hEG_int : Integrable (fun p : Vec3 × Vec3 => fE p.1 * fG p.2) volume := by
    rw [Measure.volume_eq_prod]; exact hfE_int.mul_prod hfG_int
  have hprod1_base : Integrable (fun v : Vec3 × Vec3 × Vec3 => fG v.1 * (fG v.2.1 * fE v.2.2)) volume := by
    rw [Measure.volume_eq_prod]; exact hfG_int.mul_prod hGE_int
  have hprod2_base : Integrable (fun v : Vec3 × Vec3 × Vec3 => fG v.1 * (fE v.2.1 * fG v.2.2)) volume := by
    rw [Measure.volume_eq_prod]; exact hfG_int.mul_prod hEG_int
  have hterm1_int : Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      fG (sub3 u.1 u.2.2) * (fG u.2.1 * fE u.2.2)) volume :=
    measurePreserving_shear13.integrable_comp_of_integrable hprod1_base
  have hterm2_int : Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      fG (sub3 u.1 u.2.1) * (fE u.2.1 * fG u.2.2)) volume :=
    measurePreserving_shear12.integrable_comp_of_integrable hprod2_base
  have hmaj_int : Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      fG (sub3 u.1 u.2.2) * (fG u.2.1 * fE u.2.2) +
      fG (sub3 u.1 u.2.1) * (fE u.2.1 * fG u.2.2)) volume :=
    hterm1_int.add hterm2_int
  have hexp_cont : Continuous (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2)) := by
    have hd : ∀ (a : Vec3) (f : Vec3 × Vec3 × Vec3 → Vec3), Continuous f →
        Continuous (fun u => dot3 a (f u)) := fun a f hf => by
      unfold dot3
      exact ((continuous_const.mul hf.fst).add (continuous_const.mul hf.snd.fst)).add
        (continuous_const.mul hf.snd.snd)
    exact Real.continuous_exp.comp (((hd _ _ continuous_fst).add
      (hd _ _ (continuous_fst.comp continuous_snd))).add (hd _ _ (continuous_snd.comp continuous_snd)))
  refine hmaj_int.mono' (hexp_cont.aestronglyMeasurable.mul hD_meas) ?_
  filter_upwards [hD_pair] with u ⟨hD13, hD12⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hD_nn u)]
  set x := fourVec0 u
  let g : Vec3 → ℝ := fun v => Real.exp (m * norm3 v) * G v
  have hg_nn : ∀ v, 0 ≤ g v := fun v => mul_nonneg (le_of_lt (Real.exp_pos _)) (hG_nn v)
  have hG_eq : ∀ v, G v = g v * Real.exp (-m * norm3 v) := fun v => by
    dsimp only [g]
    rw [mul_comm (Real.exp _) (G v), mul_assoc, ← Real.exp_add]
    simp
  have hd02 : dist3 (x 0) (x 2) = norm3 (sub3 u.1 u.2.2) := rfl
  have hd13 : dist3 (x 1) (x 3) = norm3 u.2.1 := by simp [x, fourVec0, dist3, sub3]
  have hd01 : dist3 (x 0) (x 1) = norm3 (sub3 u.1 u.2.1) := rfl
  have hd23 : dist3 (x 2) (x 3) = norm3 u.2.2 := by simp [x, fourVec0, dist3, sub3]
  -- Rewrite the two pair bounds using `g`
  have hA : D_dens u ≤ (g (sub3 u.1 u.2.2) * g u.2.1) *
      Real.exp (-m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3))) := by
    calc D_dens u ≤ G (sub3 u.1 u.2.2) * G u.2.1 := hD13
      _ = (g (sub3 u.1 u.2.2) * Real.exp (-m * norm3 (sub3 u.1 u.2.2))) *
          (g u.2.1 * Real.exp (-m * norm3 u.2.1)) := by rw [← hG_eq, ← hG_eq]
      _ = (g (sub3 u.1 u.2.2) * g u.2.1) *
          Real.exp (-m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3))) := by
          rw [hd02, hd13, show (g (sub3 u.1 u.2.2) * Real.exp (-m * norm3 (sub3 u.1 u.2.2))) *
              (g u.2.1 * Real.exp (-m * norm3 u.2.1)) =
              (g (sub3 u.1 u.2.2) * g u.2.1) *
                (Real.exp (-m * norm3 (sub3 u.1 u.2.2)) * Real.exp (-m * norm3 u.2.1)) by ring,
            ← Real.exp_add]; congr 2; ring
  have hB : D_dens u ≤ (g (sub3 u.1 u.2.1) * g u.2.2) *
      Real.exp (-m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3))) := by
    calc D_dens u ≤ G (sub3 u.1 u.2.1) * G u.2.2 := hD12
      _ = (g (sub3 u.1 u.2.1) * Real.exp (-m * norm3 (sub3 u.1 u.2.1))) *
          (g u.2.2 * Real.exp (-m * norm3 u.2.2)) := by rw [← hG_eq, ← hG_eq]
      _ = (g (sub3 u.1 u.2.1) * g u.2.2) *
          Real.exp (-m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3))) := by
          rw [hd01, hd23, show (g (sub3 u.1 u.2.1) * Real.exp (-m * norm3 (sub3 u.1 u.2.1))) *
              (g u.2.2 * Real.exp (-m * norm3 u.2.2)) =
              (g (sub3 u.1 u.2.1) * g u.2.2) *
                (Real.exp (-m * norm3 (sub3 u.1 u.2.1)) * Real.exp (-m * norm3 u.2.2)) by ring,
            ← Real.exp_add]; congr 2; ring
  -- Geometric mean `(1 - η, η)` + `rpow_weighted_le_add` + `sec4_geom_mean_decay`
  have hD_gm : D_dens u ≤ (g (sub3 u.1 u.2.2) * g u.2.1 + g (sub3 u.1 u.2.1) * g u.2.2) *
      Real.exp (-((1 - η) * m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) +
        η * m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3)))) := by
    have hD_split : D_dens u = (D_dens u) ^ (1 - η) * (D_dens u) ^ η := by
      rcases eq_or_lt_of_le (hD_nn u) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (ne_of_gt hη0), mul_zero]
      · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
    have h1 := Real.rpow_le_rpow (hD_nn u) hA (by linarith : 0 ≤ 1 - η)
    have h2 := Real.rpow_le_rpow (hD_nn u) hB (le_of_lt hη0)
    rw [Real.mul_rpow (mul_nonneg (hg_nn _) (hg_nn _)) (le_of_lt (Real.exp_pos _)),
      ← Real.exp_mul] at h1
    rw [Real.mul_rpow (mul_nonneg (hg_nn _) (hg_nn _)) (le_of_lt (Real.exp_pos _)),
      ← Real.exp_mul] at h2
    have hmul := mul_le_mul h1 h2 (Real.rpow_nonneg (hD_nn u) η)
      (mul_nonneg (Real.rpow_nonneg (mul_nonneg (hg_nn _) (hg_nn _)) _) (le_of_lt (Real.exp_pos _)))
    rw [← hD_split] at hmul
    have hrearr :
        ((g (sub3 u.1 u.2.2) * g u.2.1) ^ (1 - η) *
            Real.exp (-m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) * (1 - η))) *
          ((g (sub3 u.1 u.2.1) * g u.2.2) ^ η *
            Real.exp (-m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3)) * η)) =
        ((g (sub3 u.1 u.2.2) * g u.2.1) ^ (1 - η) * (g (sub3 u.1 u.2.1) * g u.2.2) ^ η) *
          Real.exp (-((1 - η) * m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) +
            η * m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3)))) := by
      rw [show ((g (sub3 u.1 u.2.2) * g u.2.1) ^ (1 - η) *
              Real.exp (-m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) * (1 - η))) *
            ((g (sub3 u.1 u.2.1) * g u.2.2) ^ η *
              Real.exp (-m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3)) * η)) =
            ((g (sub3 u.1 u.2.2) * g u.2.1) ^ (1 - η) * (g (sub3 u.1 u.2.1) * g u.2.2) ^ η) *
              (Real.exp (-m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) * (1 - η)) *
               Real.exp (-m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3)) * η)) by ring,
          ← Real.exp_add]; congr 2; ring
    rw [hrearr] at hmul
    exact le_trans hmul (mul_le_mul_of_nonneg_right
      (rpow_weighted_le_add (mul_nonneg (hg_nn _) (hg_nn _)) (mul_nonneg (hg_nn _) (hg_nn _)) hη0 hη_lt1)
      (le_of_lt (Real.exp_pos _)))
  have hsum_q : ∑ i : Fin 4, dot3 (q i) (x i) =
      dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2 := by
    rw [Fin.sum_univ_four]; simp [x, fourVec0, dot3]
  have hdec := hdecay x
  rw [hsum_q] at hdec
  have hstep1 : Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * D_dens u ≤
      Real.exp (-δ * fourDiam x) * (g (sub3 u.1 u.2.2) * g u.2.1 + g (sub3 u.1 u.2.1) * g u.2.2) := by
    calc Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * D_dens u
        ≤ Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) *
            ((g (sub3 u.1 u.2.2) * g u.2.1 + g (sub3 u.1 u.2.1) * g u.2.2) *
              Real.exp (-((1 - η) * m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) +
                η * m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3))))) :=
          mul_le_mul_of_nonneg_left hD_gm (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) -
            (1 - η) * m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) -
            η * m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3))) *
          (g (sub3 u.1 u.2.2) * g u.2.1 + g (sub3 u.1 u.2.1) * g u.2.2) := by
          rw [← mul_assoc, mul_comm (Real.exp _) (_ + _), mul_assoc, ← Real.exp_add, mul_comm]
          congr 2; ring
      _ ≤ Real.exp (-δ * fourDiam x) * (g (sub3 u.1 u.2.2) * g u.2.1 + g (sub3 u.1 u.2.1) * g u.2.2) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
            (add_nonneg (mul_nonneg (hg_nn _) (hg_nn _)) (mul_nonneg (hg_nn _) (hg_nn _)))
  -- Bound `fourDiam x` below by `(norm3 (u₁ - u₃) + norm3 u₂ + norm3 u₃) / 3` and `(norm3 (u₁ - u₂) + norm3 u₂ + norm3 u₃) / 3`
  have hd_ge_02 : norm3 (sub3 u.1 u.2.2) ≤ fourDiam x := by
    rw [← hd02]; unfold fourDiam; exact le_max_of_le_left (le_max_right _ _)
  have hd_ge_01 : norm3 (sub3 u.1 u.2.1) ≤ fourDiam x := by
    rw [← hd01]; unfold fourDiam; exact le_max_of_le_left (le_max_left _ _)
  have hd_ge_13 : norm3 u.2.1 ≤ fourDiam x := by
    rw [← hd13]; unfold fourDiam; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hd_ge_23 : norm3 u.2.2 ≤ fourDiam x := by
    rw [← hd23]; unfold fourDiam; exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have ht1 : Real.exp (-δ * fourDiam x) * (g (sub3 u.1 u.2.2) * g u.2.1) ≤
      fG (sub3 u.1 u.2.2) * (fG u.2.1 * fE u.2.2) := by
    have hexp_le : Real.exp (-δ * fourDiam x) ≤
        Real.exp (-c * norm3 (sub3 u.1 u.2.2)) * (Real.exp (-c * norm3 u.2.1) * Real.exp (-c * norm3 u.2.2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h3c : δ = 3 * c := by dsimp only [c]; ring
      have hsum : norm3 (sub3 u.1 u.2.2) + norm3 u.2.1 + norm3 u.2.2 ≤ 3 * fourDiam x := by
        linarith [hd_ge_02, hd_ge_13, hd_ge_23]
      have hmul := mul_le_mul_of_nonneg_left hsum hc_pos.le
      rw [h3c]; linarith
    calc Real.exp (-δ * fourDiam x) * (g (sub3 u.1 u.2.2) * g u.2.1)
        ≤ (Real.exp (-c * norm3 (sub3 u.1 u.2.2)) * (Real.exp (-c * norm3 u.2.1) * Real.exp (-c * norm3 u.2.2))) *
            (g (sub3 u.1 u.2.2) * g u.2.1) :=
          mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (hg_nn _) (hg_nn _))
      _ = fG (sub3 u.1 u.2.2) * (fG u.2.1 * fE u.2.2) := by
          dsimp only [fG, fE, g]
          have ha1 : Real.exp (-c * norm3 (sub3 u.1 u.2.2)) * Real.exp (m * norm3 (sub3 u.1 u.2.2)) =
              Real.exp ((m - c) * norm3 (sub3 u.1 u.2.2)) := by rw [← Real.exp_add]; congr 1; ring
          have ha2 : Real.exp (-c * norm3 u.2.1) * Real.exp (m * norm3 u.2.1) =
              Real.exp ((m - c) * norm3 u.2.1) := by rw [← Real.exp_add]; congr 1; ring
          rw [← ha1, ← ha2]; ring
  have ht2 : Real.exp (-δ * fourDiam x) * (g (sub3 u.1 u.2.1) * g u.2.2) ≤
      fG (sub3 u.1 u.2.1) * (fE u.2.1 * fG u.2.2) := by
    have hexp_le : Real.exp (-δ * fourDiam x) ≤
        Real.exp (-c * norm3 (sub3 u.1 u.2.1)) * (Real.exp (-c * norm3 u.2.1) * Real.exp (-c * norm3 u.2.2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h3c : δ = 3 * c := by dsimp only [c]; ring
      have hsum : norm3 (sub3 u.1 u.2.1) + norm3 u.2.1 + norm3 u.2.2 ≤ 3 * fourDiam x := by
        linarith [hd_ge_01, hd_ge_13, hd_ge_23]
      have hmul := mul_le_mul_of_nonneg_left hsum hc_pos.le
      rw [h3c]; linarith
    calc Real.exp (-δ * fourDiam x) * (g (sub3 u.1 u.2.1) * g u.2.2)
        ≤ (Real.exp (-c * norm3 (sub3 u.1 u.2.1)) * (Real.exp (-c * norm3 u.2.1) * Real.exp (-c * norm3 u.2.2))) *
            (g (sub3 u.1 u.2.1) * g u.2.2) :=
          mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (hg_nn _) (hg_nn _))
      _ = fG (sub3 u.1 u.2.1) * (fE u.2.1 * fG u.2.2) := by
          dsimp only [fG, fE, g]
          have ha1 : Real.exp (-c * norm3 (sub3 u.1 u.2.1)) * Real.exp (m * norm3 (sub3 u.1 u.2.1)) =
              Real.exp ((m - c) * norm3 (sub3 u.1 u.2.1)) := by rw [← Real.exp_add]; congr 1; ring
          have ha2 : Real.exp (-c * norm3 u.2.2) * Real.exp (m * norm3 u.2.2) =
              Real.exp ((m - c) * norm3 u.2.2) := by rw [← Real.exp_add]; congr 1; ring
          rw [← ha1, ← ha2]; ring
  rw [mul_add] at hstep1
  linarith

/-- **Section 4 (Genuine Mathlib Integrability of `L_q D` from Polynomially Relaxed Pair Bounds):**
Strictly generalizes `sec4_D_dens_integrable_from_pair_bounds` to
`D_dens u ≤ C_D * (1 + |u₁ - u₃| + |u₂|)² * G(u₁ - u₃) G(u₂)` and the crossed pair bound
(literal Eq. (4.3) / Huang Eq. (2.5) satisfies this with `C_D = 1`). Absorbs the polynomial
factor into half the exponential margin `c / 2` using `1 + a + b ≤ (1 + a)(1 + b)`. -/
theorem sec4_D_dens_integrable_from_poly_pair_bounds
    (m Z R₀ ε C_G C_D : ℝ) (hm : 0 < m) (hZ : 0 < Z) (hR₀ : 0 ≤ R₀) (hε : 0 < ε) (hC : 0 ≤ C_G)
    (hCD : 0 ≤ C_D)
    (G : Vec3 → ℝ) (hG_meas : AEStronglyMeasurable G volume)
    (hG_nn : ∀ x : Vec3, 0 ≤ G x)
    (hG_loc : IntegrableOn G { x : Vec3 | norm3 x ≤ R₀ } volume)
    (hG_asymp : ∀ x : Vec3, R₀ < norm3 x →
      |G x - Z * yukawaKernel m x| ≤ C_G * Real.exp (-(m + ε) * norm3 x) / norm3 x)
    (D_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hD_meas : AEStronglyMeasurable D_dens volume)
    (hD_nn : ∀ u, 0 ≤ D_dens u)
    (hD_pair : ∀ᵐ u : Vec3 × Vec3 × Vec3 ∂volume,
      D_dens u ≤ C_D * (1 + norm3 (sub3 u.1 u.2.2) + norm3 u.2.1) ^ 2 *
        (G (sub3 u.1 u.2.2) * G u.2.1) ∧
      D_dens u ≤ C_D * (1 + norm3 (sub3 u.1 u.2.1) + norm3 u.2.2) ^ 2 *
        (G (sub3 u.1 u.2.1) * G u.2.2))
    (q : Fin 4 → Vec3) (hq02 : q 0 = neg3 (q 2)) (hq13 : q 1 = neg3 (q 3))
    (hq_lt : ∀ i : Fin 4, norm3 (q i) < m) :
    Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * D_dens u) volume := by
  let qMax := max (norm3 (q 0)) (norm3 (q 1))
  have hqMax_lt : qMax < m := max_lt (hq_lt 0) (hq_lt 1)
  have hqMax_nn : 0 ≤ qMax := le_trans (norm3_nonneg' _) (le_max_left _ _)
  let η : ℝ := (1 - qMax / m) / 2
  have hdiv : qMax / m < 1 := (div_lt_one hm).mpr hqMax_lt
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη1 : η < 1 - qMax / m := by dsimp only [η]; linarith
  have hη_lt1 : η < 1 := by linarith [div_nonneg hqMax_nn (le_of_lt hm)]
  let δ := min ((1 - η) * m - qMax) (η * m)
  obtain ⟨hδ_pos, hdecay⟩ := sec4_geom_mean_decay m η q hm hq02 hq13 hη0 hη1
  let c : ℝ := δ / 3
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  let fG : Vec3 → ℝ := fun x => (1 + norm3 x) ^ 2 * Real.exp ((m - c) * norm3 x) * G x
  let fE : Vec3 → ℝ := fun x => Real.exp (-c * norm3 x)
  have hpoly_exp : ∀ r : ℝ, 0 ≤ r →
      (1 + r) ^ 2 * Real.exp (-(c / 2) * r) ≤ (1 + 4 / c) ^ 2 := by
    intro r hr
    have h1 : 1 + (c / 4) * r ≤ Real.exp ((c / 4) * r) := by linarith [Real.add_one_le_exp ((c / 4) * r)]
    have h2 : 1 + r ≤ (1 + 4 / c) * (1 + (c / 4) * r) := by
      have hc4 : (4 / c) * ((c / 4) * r) = r := by field_simp [ne_of_gt hc_pos]
      have hpos1 : 0 < 4 / c := by positivity
      have hpos2 : 0 ≤ (c / 4) * r := by positivity
      have hexp : (1 + 4 / c) * (1 + (c / 4) * r) = 1 + 4 / c + (c / 4) * r + (4 / c) * ((c / 4) * r) := by ring
      linarith
    have hsq : (1 + r) ^ 2 ≤ (1 + 4 / c) ^ 2 * Real.exp ((c / 2) * r) := by
      calc (1 + r) ^ 2 ≤ ((1 + 4 / c) * (1 + (c / 4) * r)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) h2 2
        _ = (1 + 4 / c) ^ 2 * (1 + (c / 4) * r) ^ 2 := by ring
        _ ≤ (1 + 4 / c) ^ 2 * (Real.exp ((c / 4) * r)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) (sq_nonneg _)
        _ = (1 + 4 / c) ^ 2 * Real.exp ((c / 2) * r) := by
            rw [sq (Real.exp ((c / 4) * r)), ← Real.exp_add]; congr 2; ring
    calc (1 + r) ^ 2 * Real.exp (-(c / 2) * r)
        ≤ ((1 + 4 / c) ^ 2 * Real.exp ((c / 2) * r)) * Real.exp (-(c / 2) * r) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = (1 + 4 / c) ^ 2 * (Real.exp ((c / 2) * r) * Real.exp (-(c / 2) * r)) := by ring
      _ = (1 + 4 / c) ^ 2 := by rw [← Real.exp_add]; simp
  have hfG_base : Integrable (fun x : Vec3 => Real.exp ((m - c / 2) * norm3 x) * G x) volume :=
    integrable_weighted_G_of_yukawa m Z R₀ ε C_G hm hZ hR₀ hε hC G hG_meas hG_nn
      hG_loc hG_asymp (c / 2) (by linarith)
  have hfG_int : Integrable fG volume := by
    have hmeas : AEStronglyMeasurable fG volume :=
      (((continuous_const.add norm3_continuous').pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul norm3_continuous'))).aestronglyMeasurable.mul hG_meas
    refine (hfG_base.const_mul ((1 + 4 / c) ^ 2)).mono' hmeas (ae_of_all _ fun x => ?_)
    have hnx : 0 ≤ norm3 x := norm3_nonneg' x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hG_nn x))]
    have hexp_split : Real.exp ((m - c) * norm3 x) =
        Real.exp (-(c / 2) * norm3 x) * Real.exp ((m - c / 2) * norm3 x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc fG x = ((1 + norm3 x) ^ 2 * Real.exp (-(c / 2) * norm3 x)) *
            (Real.exp ((m - c / 2) * norm3 x) * G x) := by
          dsimp only [fG]; rw [hexp_split]; ring
      _ ≤ (1 + 4 / c) ^ 2 * (Real.exp ((m - c / 2) * norm3 x) * G x) :=
          mul_le_mul_of_nonneg_right (hpoly_exp (norm3 x) hnx)
            (mul_nonneg (Real.exp_pos _).le (hG_nn x))
  have hfE_int : Integrable fE volume := by
    have h1 := integrable_exp_neg_l1_vec3 (c / 3) (by linarith)
    have hmeas : AEStronglyMeasurable fE volume :=
      (Real.continuous_exp.comp (continuous_const.mul norm3_continuous')).aestronglyMeasurable
    refine h1.mono' hmeas (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [l1_le_three_norm3 x])
  have hGE_int : Integrable (fun p : Vec3 × Vec3 => fG p.1 * fE p.2) volume := by
    rw [Measure.volume_eq_prod]; exact hfG_int.mul_prod hfE_int
  have hEG_int : Integrable (fun p : Vec3 × Vec3 => fE p.1 * fG p.2) volume := by
    rw [Measure.volume_eq_prod]; exact hfE_int.mul_prod hfG_int
  have hprod1_base : Integrable (fun v : Vec3 × Vec3 × Vec3 => fG v.1 * (fG v.2.1 * fE v.2.2)) volume := by
    rw [Measure.volume_eq_prod]; exact hfG_int.mul_prod hGE_int
  have hprod2_base : Integrable (fun v : Vec3 × Vec3 × Vec3 => fG v.1 * (fE v.2.1 * fG v.2.2)) volume := by
    rw [Measure.volume_eq_prod]; exact hfG_int.mul_prod hEG_int
  have hterm1_int : Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      fG (sub3 u.1 u.2.2) * (fG u.2.1 * fE u.2.2)) volume :=
    measurePreserving_shear13.integrable_comp_of_integrable hprod1_base
  have hterm2_int : Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      fG (sub3 u.1 u.2.1) * (fE u.2.1 * fG u.2.2)) volume :=
    measurePreserving_shear12.integrable_comp_of_integrable hprod2_base
  have hmaj_int : Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      C_D * (fG (sub3 u.1 u.2.2) * (fG u.2.1 * fE u.2.2) +
        fG (sub3 u.1 u.2.1) * (fE u.2.1 * fG u.2.2))) volume :=
    (hterm1_int.add hterm2_int).const_mul C_D
  have hexp_cont : Continuous (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2)) := by
    have hd : ∀ (a : Vec3) (f : Vec3 × Vec3 × Vec3 → Vec3), Continuous f →
        Continuous (fun u => dot3 a (f u)) := fun a f hf => by
      unfold dot3
      exact ((continuous_const.mul hf.fst).add (continuous_const.mul hf.snd.fst)).add
        (continuous_const.mul hf.snd.snd)
    exact Real.continuous_exp.comp (((hd _ _ continuous_fst).add
      (hd _ _ (continuous_fst.comp continuous_snd))).add (hd _ _ (continuous_snd.comp continuous_snd)))
  refine hmaj_int.mono' (hexp_cont.aestronglyMeasurable.mul hD_meas) ?_
  filter_upwards [hD_pair] with u ⟨hD13, hD12⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hD_nn u)]
  set x := fourVec0 u
  let g : Vec3 → ℝ := fun v => (1 + norm3 v) ^ 2 * Real.exp (m * norm3 v) * G v
  have hg_nn : ∀ v, 0 ≤ g v := fun v =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (Real.exp_pos _))) (hG_nn v)
  have hpoly_prod : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (1 + a + b) ^ 2 ≤ (1 + a) ^ 2 * (1 + b) ^ 2 := by
    intro a b ha hb
    have h1 : 1 + a + b ≤ (1 + a) * (1 + b) := by nlinarith
    calc (1 + a + b) ^ 2 ≤ ((1 + a) * (1 + b)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      _ = (1 + a) ^ 2 * (1 + b) ^ 2 := by ring
  have hd02 : dist3 (x 0) (x 2) = norm3 (sub3 u.1 u.2.2) := rfl
  have hd13 : dist3 (x 1) (x 3) = norm3 u.2.1 := by simp [x, fourVec0, dist3, sub3]
  have hd01 : dist3 (x 0) (x 1) = norm3 (sub3 u.1 u.2.1) := rfl
  have hd23 : dist3 (x 2) (x 3) = norm3 u.2.2 := by simp [x, fourVec0, dist3, sub3]
  have hA : D_dens u ≤ (C_D * (g (sub3 u.1 u.2.2) * g u.2.1)) *
      Real.exp (-m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3))) := by
    have hpp := hpoly_prod (norm3 (sub3 u.1 u.2.2)) (norm3 u.2.1) (norm3_nonneg' _) (norm3_nonneg' _)
    have hGe : ∀ v, (1 + norm3 v) ^ 2 * G v = g v * Real.exp (-m * norm3 v) := fun v => by
      dsimp only [g]
      have : Real.exp (m * norm3 v) * Real.exp (-m * norm3 v) = 1 := by rw [← Real.exp_add]; simp
      calc (1 + norm3 v) ^ 2 * G v = (1 + norm3 v) ^ 2 * G v * 1 := (mul_one _).symm
        _ = (1 + norm3 v) ^ 2 * G v * (Real.exp (m * norm3 v) * Real.exp (-m * norm3 v)) := by rw [this]
        _ = (1 + norm3 v) ^ 2 * Real.exp (m * norm3 v) * G v * Real.exp (-m * norm3 v) := by ring
    calc D_dens u ≤ C_D * (1 + norm3 (sub3 u.1 u.2.2) + norm3 u.2.1) ^ 2 *
            (G (sub3 u.1 u.2.2) * G u.2.1) := hD13
      _ ≤ C_D * ((1 + norm3 (sub3 u.1 u.2.2)) ^ 2 * (1 + norm3 u.2.1) ^ 2) *
            (G (sub3 u.1 u.2.2) * G u.2.1) := by
          gcongr
          exact mul_nonneg (hG_nn _) (hG_nn _)
      _ = C_D * (((1 + norm3 (sub3 u.1 u.2.2)) ^ 2 * G (sub3 u.1 u.2.2)) *
            ((1 + norm3 u.2.1) ^ 2 * G u.2.1)) := by ring
      _ = C_D * ((g (sub3 u.1 u.2.2) * Real.exp (-m * norm3 (sub3 u.1 u.2.2))) *
            (g u.2.1 * Real.exp (-m * norm3 u.2.1))) := by rw [hGe, hGe]
      _ = (C_D * (g (sub3 u.1 u.2.2) * g u.2.1)) *
            Real.exp (-m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3))) := by
          rw [hd02, hd13, show C_D * ((g (sub3 u.1 u.2.2) * Real.exp (-m * norm3 (sub3 u.1 u.2.2))) *
              (g u.2.1 * Real.exp (-m * norm3 u.2.1))) =
              (C_D * (g (sub3 u.1 u.2.2) * g u.2.1)) *
                (Real.exp (-m * norm3 (sub3 u.1 u.2.2)) * Real.exp (-m * norm3 u.2.1)) by ring,
            ← Real.exp_add]; congr 2; ring
  have hB : D_dens u ≤ (C_D * (g (sub3 u.1 u.2.1) * g u.2.2)) *
      Real.exp (-m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3))) := by
    have hpp := hpoly_prod (norm3 (sub3 u.1 u.2.1)) (norm3 u.2.2) (norm3_nonneg' _) (norm3_nonneg' _)
    have hGe : ∀ v, (1 + norm3 v) ^ 2 * G v = g v * Real.exp (-m * norm3 v) := fun v => by
      dsimp only [g]
      have : Real.exp (m * norm3 v) * Real.exp (-m * norm3 v) = 1 := by rw [← Real.exp_add]; simp
      calc (1 + norm3 v) ^ 2 * G v = (1 + norm3 v) ^ 2 * G v * 1 := (mul_one _).symm
        _ = (1 + norm3 v) ^ 2 * G v * (Real.exp (m * norm3 v) * Real.exp (-m * norm3 v)) := by rw [this]
        _ = (1 + norm3 v) ^ 2 * Real.exp (m * norm3 v) * G v * Real.exp (-m * norm3 v) := by ring
    calc D_dens u ≤ C_D * (1 + norm3 (sub3 u.1 u.2.1) + norm3 u.2.2) ^ 2 *
            (G (sub3 u.1 u.2.1) * G u.2.2) := hD12
      _ ≤ C_D * ((1 + norm3 (sub3 u.1 u.2.1)) ^ 2 * (1 + norm3 u.2.2) ^ 2) *
            (G (sub3 u.1 u.2.1) * G u.2.2) := by
          gcongr
          exact mul_nonneg (hG_nn _) (hG_nn _)
      _ = C_D * (((1 + norm3 (sub3 u.1 u.2.1)) ^ 2 * G (sub3 u.1 u.2.1)) *
            ((1 + norm3 u.2.2) ^ 2 * G u.2.2)) := by ring
      _ = C_D * ((g (sub3 u.1 u.2.1) * Real.exp (-m * norm3 (sub3 u.1 u.2.1))) *
            (g u.2.2 * Real.exp (-m * norm3 u.2.2))) := by rw [hGe, hGe]
      _ = (C_D * (g (sub3 u.1 u.2.1) * g u.2.2)) *
            Real.exp (-m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3))) := by
          rw [hd01, hd23, show C_D * ((g (sub3 u.1 u.2.1) * Real.exp (-m * norm3 (sub3 u.1 u.2.1))) *
              (g u.2.2 * Real.exp (-m * norm3 u.2.2))) =
              (C_D * (g (sub3 u.1 u.2.1) * g u.2.2)) *
                (Real.exp (-m * norm3 (sub3 u.1 u.2.1)) * Real.exp (-m * norm3 u.2.2)) by ring,
            ← Real.exp_add]; congr 2; ring
  have hD_gm : D_dens u ≤ C_D * (g (sub3 u.1 u.2.2) * g u.2.1 + g (sub3 u.1 u.2.1) * g u.2.2) *
      Real.exp (-((1 - η) * m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) +
        η * m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3)))) := by
    have hD_split : D_dens u = (D_dens u) ^ (1 - η) * (D_dens u) ^ η := by
      rcases eq_or_lt_of_le (hD_nn u) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (ne_of_gt hη0), mul_zero]
      · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
    have h1 := Real.rpow_le_rpow (hD_nn u) hA (by linarith : 0 ≤ 1 - η)
    have h2 := Real.rpow_le_rpow (hD_nn u) hB (le_of_lt hη0)
    rw [Real.mul_rpow (mul_nonneg hCD (mul_nonneg (hg_nn _) (hg_nn _))) (le_of_lt (Real.exp_pos _)),
      ← Real.exp_mul] at h1
    rw [Real.mul_rpow (mul_nonneg hCD (mul_nonneg (hg_nn _) (hg_nn _))) (le_of_lt (Real.exp_pos _)),
      ← Real.exp_mul] at h2
    have hmul := mul_le_mul h1 h2 (Real.rpow_nonneg (hD_nn u) η)
      (mul_nonneg (Real.rpow_nonneg (mul_nonneg hCD (mul_nonneg (hg_nn _) (hg_nn _))) _)
        (le_of_lt (Real.exp_pos _)))
    rw [← hD_split] at hmul
    have hrearr :
        ((C_D * (g (sub3 u.1 u.2.2) * g u.2.1)) ^ (1 - η) *
            Real.exp (-m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) * (1 - η))) *
          ((C_D * (g (sub3 u.1 u.2.1) * g u.2.2)) ^ η *
            Real.exp (-m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3)) * η)) =
        ((C_D * (g (sub3 u.1 u.2.2) * g u.2.1)) ^ (1 - η) *
          (C_D * (g (sub3 u.1 u.2.1) * g u.2.2)) ^ η) *
          Real.exp (-((1 - η) * m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) +
            η * m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3)))) := by
      rw [show ((C_D * (g (sub3 u.1 u.2.2) * g u.2.1)) ^ (1 - η) *
              Real.exp (-m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) * (1 - η))) *
            ((C_D * (g (sub3 u.1 u.2.1) * g u.2.2)) ^ η *
              Real.exp (-m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3)) * η)) =
            ((C_D * (g (sub3 u.1 u.2.2) * g u.2.1)) ^ (1 - η) *
              (C_D * (g (sub3 u.1 u.2.1) * g u.2.2)) ^ η) *
              (Real.exp (-m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) * (1 - η)) *
               Real.exp (-m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3)) * η)) by ring,
          ← Real.exp_add]; congr 2; ring
    rw [hrearr] at hmul
    have hadd := rpow_weighted_le_add
      (mul_nonneg hCD (mul_nonneg (hg_nn (sub3 u.1 u.2.2)) (hg_nn u.2.1)))
      (mul_nonneg hCD (mul_nonneg (hg_nn (sub3 u.1 u.2.1)) (hg_nn u.2.2))) hη0 hη_lt1
    have hfac : C_D * (g (sub3 u.1 u.2.2) * g u.2.1) + C_D * (g (sub3 u.1 u.2.1) * g u.2.2) =
        C_D * (g (sub3 u.1 u.2.2) * g u.2.1 + g (sub3 u.1 u.2.1) * g u.2.2) := by ring
    rw [hfac] at hadd
    exact le_trans hmul (mul_le_mul_of_nonneg_right hadd (le_of_lt (Real.exp_pos _)))
  have hsum_q : ∑ i : Fin 4, dot3 (q i) (x i) =
      dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2 := by
    rw [Fin.sum_univ_four]; simp [x, fourVec0, dot3]
  have hdec := hdecay x
  rw [hsum_q] at hdec
  have hstep1 : Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * D_dens u ≤
      C_D * (Real.exp (-δ * fourDiam x) * (g (sub3 u.1 u.2.2) * g u.2.1 + g (sub3 u.1 u.2.1) * g u.2.2)) := by
    calc Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * D_dens u
        ≤ Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) *
            (C_D * (g (sub3 u.1 u.2.2) * g u.2.1 + g (sub3 u.1 u.2.1) * g u.2.2) *
              Real.exp (-((1 - η) * m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) +
                η * m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3))))) :=
          mul_le_mul_of_nonneg_left hD_gm (le_of_lt (Real.exp_pos _))
      _ = C_D * (Real.exp ((dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) -
            (1 - η) * m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) -
            η * m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3))) *
          (g (sub3 u.1 u.2.2) * g u.2.1 + g (sub3 u.1 u.2.1) * g u.2.2)) := by
          have hexp_comb : Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) *
              Real.exp (-((1 - η) * m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) +
                η * m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3)))) =
              Real.exp ((dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) -
                (1 - η) * m * (dist3 (x 0) (x 2) + dist3 (x 1) (x 3)) -
                η * m * (dist3 (x 0) (x 1) + dist3 (x 2) (x 3))) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [← hexp_comb]; ring
      _ ≤ C_D * (Real.exp (-δ * fourDiam x) * (g (sub3 u.1 u.2.2) * g u.2.1 + g (sub3 u.1 u.2.1) * g u.2.2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
              (add_nonneg (mul_nonneg (hg_nn _) (hg_nn _)) (mul_nonneg (hg_nn _) (hg_nn _)))) hCD
  have hd_ge_02 : norm3 (sub3 u.1 u.2.2) ≤ fourDiam x := by
    rw [← hd02]; unfold fourDiam; exact le_max_of_le_left (le_max_right _ _)
  have hd_ge_01 : norm3 (sub3 u.1 u.2.1) ≤ fourDiam x := by
    rw [← hd01]; unfold fourDiam; exact le_max_of_le_left (le_max_left _ _)
  have hd_ge_13 : norm3 u.2.1 ≤ fourDiam x := by
    rw [← hd13]; unfold fourDiam; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hd_ge_23 : norm3 u.2.2 ≤ fourDiam x := by
    rw [← hd23]; unfold fourDiam; exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have ht1 : Real.exp (-δ * fourDiam x) * (g (sub3 u.1 u.2.2) * g u.2.1) ≤
      fG (sub3 u.1 u.2.2) * (fG u.2.1 * fE u.2.2) := by
    have hexp_le : Real.exp (-δ * fourDiam x) ≤
        Real.exp (-c * norm3 (sub3 u.1 u.2.2)) * (Real.exp (-c * norm3 u.2.1) * Real.exp (-c * norm3 u.2.2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h3c : δ = 3 * c := by dsimp only [c]; ring
      have hsum : norm3 (sub3 u.1 u.2.2) + norm3 u.2.1 + norm3 u.2.2 ≤ 3 * fourDiam x := by
        linarith [hd_ge_02, hd_ge_13, hd_ge_23]
      have hmul := mul_le_mul_of_nonneg_left hsum hc_pos.le
      rw [h3c]; linarith
    calc Real.exp (-δ * fourDiam x) * (g (sub3 u.1 u.2.2) * g u.2.1)
        ≤ (Real.exp (-c * norm3 (sub3 u.1 u.2.2)) * (Real.exp (-c * norm3 u.2.1) * Real.exp (-c * norm3 u.2.2))) *
            (g (sub3 u.1 u.2.2) * g u.2.1) :=
          mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (hg_nn _) (hg_nn _))
      _ = fG (sub3 u.1 u.2.2) * (fG u.2.1 * fE u.2.2) := by
          dsimp only [fG, fE, g]
          have ha1 : Real.exp (-c * norm3 (sub3 u.1 u.2.2)) * Real.exp (m * norm3 (sub3 u.1 u.2.2)) =
              Real.exp ((m - c) * norm3 (sub3 u.1 u.2.2)) := by rw [← Real.exp_add]; congr 1; ring
          have ha2 : Real.exp (-c * norm3 u.2.1) * Real.exp (m * norm3 u.2.1) =
              Real.exp ((m - c) * norm3 u.2.1) := by rw [← Real.exp_add]; congr 1; ring
          rw [← ha1, ← ha2]; ring
  have ht2 : Real.exp (-δ * fourDiam x) * (g (sub3 u.1 u.2.1) * g u.2.2) ≤
      fG (sub3 u.1 u.2.1) * (fE u.2.1 * fG u.2.2) := by
    have hexp_le : Real.exp (-δ * fourDiam x) ≤
        Real.exp (-c * norm3 (sub3 u.1 u.2.1)) * (Real.exp (-c * norm3 u.2.1) * Real.exp (-c * norm3 u.2.2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h3c : δ = 3 * c := by dsimp only [c]; ring
      have hsum : norm3 (sub3 u.1 u.2.1) + norm3 u.2.1 + norm3 u.2.2 ≤ 3 * fourDiam x := by
        linarith [hd_ge_01, hd_ge_13, hd_ge_23]
      have hmul := mul_le_mul_of_nonneg_left hsum hc_pos.le
      rw [h3c]; linarith
    calc Real.exp (-δ * fourDiam x) * (g (sub3 u.1 u.2.1) * g u.2.2)
        ≤ (Real.exp (-c * norm3 (sub3 u.1 u.2.1)) * (Real.exp (-c * norm3 u.2.1) * Real.exp (-c * norm3 u.2.2))) *
            (g (sub3 u.1 u.2.1) * g u.2.2) :=
          mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (hg_nn _) (hg_nn _))
      _ = fG (sub3 u.1 u.2.1) * (fE u.2.1 * fG u.2.2) := by
          dsimp only [fG, fE, g]
          have ha1 : Real.exp (-c * norm3 (sub3 u.1 u.2.1)) * Real.exp (m * norm3 (sub3 u.1 u.2.1)) =
              Real.exp ((m - c) * norm3 (sub3 u.1 u.2.1)) := by rw [← Real.exp_add]; congr 1; ring
          have ha2 : Real.exp (-c * norm3 u.2.2) * Real.exp (m * norm3 u.2.2) =
              Real.exp ((m - c) * norm3 u.2.2) := by rw [← Real.exp_add]; congr 1; ring
          rw [← ha1, ← ha2]; ring
  rw [mul_add] at hstep1
  calc Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * D_dens u
      ≤ C_D * (Real.exp (-δ * fourDiam x) * (g (sub3 u.1 u.2.2) * g u.2.1) +
          Real.exp (-δ * fourDiam x) * (g (sub3 u.1 u.2.1) * g u.2.2)) := hstep1
    _ ≤ C_D * (fG (sub3 u.1 u.2.2) * (fG u.2.1 * fE u.2.2) +
          fG (sub3 u.1 u.2.1) * (fE u.2.1 * fG u.2.2)) :=
        mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hCD

/-- Shared dominating bound near `r = 1` (including `r = 1` itself) for `L_{rq} U_j` from Lemma 3.1's
rotated gap bound (`hUj_decay`) and `sec3_strict_diameter_margin`. -/
private lemma sec4_Uj_dens_dominated_near_one
    (m M_src C_U : ℝ) (hm : 0 < m) (hM : 2 * m < M_src) (hCU : 0 < C_U)
    (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hUj_meas : AEStronglyMeasurable Uj_dens volume)
    (hUj_decay : ∀ (u : Vec3 × Vec3 × Vec3) (e : Vec3), normSq3 e = 1 →
      let x := fourVec0 u
      let g := projGaps e x
      |Uj_dens u| ≤ C_U * (1 + fourDiam x) ^ 2 *
        Real.exp (-M_src * (g.1 + g.2.2) - 2 * m * g.2.1))
    (z : ℝ) (e : Vec2) (hz0 : 0 < z) (hz2m : z < 2 * m) (he : onUnitCircle e) :
    let q := subthresholdMomenta m z e
    ∃ (δ : ℝ) (bound : Vec3 × Vec3 × Vec3 → ℝ),
      0 < δ ∧
      Integrable bound volume ∧
      (∀ r : ℝ, AEStronglyMeasurable (fun u : Vec3 × Vec3 × Vec3 =>
        Real.exp (dot3 (smul3 r (q 0)) u.1 + dot3 (smul3 r (q 1)) u.2.1 +
          dot3 (smul3 r (q 2)) u.2.2) * Uj_dens u) volume) ∧
      (∀ r : ℝ, |r - 1| * m < δ → ∀ u : Vec3 × Vec3 × Vec3,
        ‖Real.exp (dot3 (smul3 r (q 0)) u.1 + dot3 (smul3 r (q 1)) u.2.1 +
          dot3 (smul3 r (q 2)) u.2.2) * Uj_dens u‖ ≤ bound u) := by
  intro q
  obtain ⟨_, δ, η', hδ_pos, hη'_pos, hmargin⟩ :=
    sec3_strict_diameter_margin m M_src z e hm hM hz0 hz2m he
  have hpoly_le : ∀ d : ℝ, 0 ≤ d →
      (1 + d) ^ 2 * Real.exp (-η' * d) ≤ (1 + 4 / η') ^ 2 * Real.exp (-(η' / 2) * d) := by
    intro d hd
    have hexp_ge : 1 + (η' / 4) * d ≤ Real.exp ((η' / 4) * d) := by
      linarith [Real.add_one_le_exp ((η' / 4) * d)]
    have h1d : 1 + d ≤ (1 + 4 / η') * (1 + (η' / 4) * d) := by
      have h1 : (1 + 4 / η') * (1 + (η' / 4) * d) = 1 + 4 / η' + (η' / 4 + 1) * d := by
        field_simp [ne_of_gt hη'_pos]
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) hη'_pos]
    have hsq : (1 + d) ^ 2 ≤ (1 + 4 / η') ^ 2 * Real.exp ((η' / 2) * d) := by
      have h2 : (1 + d) ^ 2 ≤ ((1 + 4 / η') * Real.exp ((η' / 4) * d)) ^ 2 := by
        have hstep := le_trans h1d (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
        exact pow_le_pow_left₀ (by linarith) hstep 2
      have h3 : ((1 + 4 / η') * Real.exp ((η' / 4) * d)) ^ 2 =
          (1 + 4 / η') ^ 2 * Real.exp ((η' / 2) * d) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      linarith
    calc (1 + d) ^ 2 * Real.exp (-η' * d)
        ≤ ((1 + 4 / η') ^ 2 * Real.exp ((η' / 2) * d)) * Real.exp (-η' * d) :=
          mul_le_mul_of_nonneg_right hsq (le_of_lt (Real.exp_pos _))
      _ = (1 + 4 / η') ^ 2 * Real.exp (-(η' / 2) * d) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  let C_maj : ℝ := C_U * (1 + 4 / η') ^ 2
  let bound : Vec3 × Vec3 × Vec3 → ℝ := fun u =>
    C_maj * Real.exp (-(η' / 18) * (|u.1.1| + |u.1.2.1| + |u.1.2.2| +
      |u.2.1.1| + |u.2.1.2.1| + |u.2.1.2.2| +
      |u.2.2.1| + |u.2.2.2.1| + |u.2.2.2.2|))
  have hbound_int : Integrable bound volume :=
    (integrable_exp_neg_l1_vec9 (η' / 18) (by linarith)).const_mul C_maj
  have hq_norm : ∀ i : Fin 4, norm3 (q i) = m := by
    intro i
    have hrad : 0 ≤ m ^ 2 - z ^ 2 / 4 := by nlinarith
    have hksq : subthresholdKappa m z ^ 2 = m ^ 2 - z ^ 2 / 4 := Real.sq_sqrt hrad
    have he1 : e.1 * e.1 + e.2 * e.2 = 1 := he
    unfold norm3
    have hsq : normSq3 (q i) = m ^ 2 := by
      fin_cases i <;> (simp only [q, subthresholdMomenta, normSq3, dot3]; nlinarith [he1, hksq])
    rw [hsq, Real.sqrt_sq (le_of_lt hm)]
  have hq_sum0 : ∀ r : ℝ,
      add3 (add3 (smul3 r (q 0)) (smul3 r (q 1)))
        (add3 (smul3 r (q 2)) (smul3 r (q 3))) = (0, 0, 0) := by
    intro r
    simp only [q, subthresholdMomenta, smul3, add3]
    ext <;> ring
  refine ⟨δ, bound, hδ_pos, hbound_int, ?_, ?_⟩
  · intro r
    have hexp_cont : Continuous (fun u : Vec3 × Vec3 × Vec3 =>
        Real.exp (dot3 (smul3 r (q 0)) u.1 + dot3 (smul3 r (q 1)) u.2.1 +
          dot3 (smul3 r (q 2)) u.2.2)) := by
      have hd : ∀ (a : Vec3) (f : Vec3 × Vec3 × Vec3 → Vec3), Continuous f →
          Continuous (fun u => dot3 a (f u)) := fun a f hf => by
        unfold dot3
        exact ((continuous_const.mul hf.fst).add (continuous_const.mul hf.snd.fst)).add
          (continuous_const.mul hf.snd.snd)
      exact Real.continuous_exp.comp (((hd _ _ continuous_fst).add
        (hd _ _ (continuous_fst.comp continuous_snd))).add (hd _ _ (continuous_snd.comp continuous_snd)))
    exact hexp_cont.aestronglyMeasurable.mul hUj_meas
  · intro r hr u
    have hclose : ∀ i : Fin 4, dist3 (smul3 r (q i)) (q i) < δ := by
      intro i
      have hsub : sub3 (smul3 r (q i)) (q i) = smul3 (r - 1) (q i) := by
        unfold sub3 smul3; ext <;> ring
      have hdist : dist3 (smul3 r (q i)) (q i) = |r - 1| * norm3 (q i) := by
        unfold dist3 norm3
        rw [hsub]
        have hsq : normSq3 (smul3 (r - 1) (q i)) = (r - 1) ^ 2 * normSq3 (q i) := by
          unfold normSq3 dot3 smul3; ring
        rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      rw [hdist, hq_norm i]
      exact hr
    set x := fourVec0 u
    obtain ⟨v, hv_unit, hv_ineq⟩ := hmargin (fun i => smul3 r (q i)) (hq_sum0 r) hclose x
    have hdec := hUj_decay u v hv_unit
    dsimp only at hdec
    have hsum_eq : ∑ i : Fin 4, dot3 (smul3 r (q i)) (x i) =
        dot3 (smul3 r (q 0)) u.1 + dot3 (smul3 r (q 1)) u.2.1 + dot3 (smul3 r (q 2)) u.2.2 := by
      rw [Fin.sum_univ_four]
      simp [x, fourVec0, dot3]
    rw [hsum_eq] at hv_ineq
    have hd_nn : 0 ≤ fourDiam x := by
      unfold fourDiam
      exact le_trans (norm3_nonneg' _) (le_max_of_le_left (le_max_left _ _))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (dot3 (smul3 r (q 0)) u.1 + dot3 (smul3 r (q 1)) u.2.1 +
            dot3 (smul3 r (q 2)) u.2.2) * |Uj_dens u|
        ≤ Real.exp (dot3 (smul3 r (q 0)) u.1 + dot3 (smul3 r (q 1)) u.2.1 +
            dot3 (smul3 r (q 2)) u.2.2) *
          (C_U * (1 + fourDiam x) ^ 2 *
            Real.exp (-M_src * ((projGaps v x).1 + (projGaps v x).2.2) -
              2 * m * (projGaps v x).2.1)) :=
          mul_le_mul_of_nonneg_left hdec (le_of_lt (Real.exp_pos _))
      _ = C_U * (1 + fourDiam x) ^ 2 *
          Real.exp ((dot3 (smul3 r (q 0)) u.1 + dot3 (smul3 r (q 1)) u.2.1 +
            dot3 (smul3 r (q 2)) u.2.2) -
            M_src * ((projGaps v x).1 + (projGaps v x).2.2) -
            2 * m * (projGaps v x).2.1) := by
          rw [← mul_assoc, mul_comm (Real.exp _) (C_U * _), mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ ≤ C_U * ((1 + fourDiam x) ^ 2 * Real.exp (-η' * fourDiam x)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _))
            (le_of_lt hCU)
      _ ≤ C_U * ((1 + 4 / η') ^ 2 * Real.exp (-(η' / 2) * fourDiam x)) :=
          mul_le_mul_of_nonneg_left (hpoly_le (fourDiam x) hd_nn) (le_of_lt hCU)
      _ ≤ bound u := by
          dsimp only [bound, C_maj]
          rw [← mul_assoc]
          have hl1 := l1_vec9_le_nine_fourDiam u
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
            (mul_nonneg (le_of_lt hCU) (sq_nonneg _))

/-- **Section 4 (Absolute Integrability of `L_q U_j` at `r = 1`):**
Directly from Lemma 3.1's rotated gap bound (`hUj_decay`) and `sec3_strict_diameter_margin`
(with no extra interface premise), the exponentially weighted density `e^{q·u} U_j(u)` is
absolutely integrable on `ℝ⁹` at the on-shell subthreshold point `q = subthresholdMomenta m z e`.
This supplies the `hInt` input to `sec3_JSliceSubthreshold_integrable`, `sec3_prod_intJ_eq_LqUj`,
`sec3_prod_intJ_complex_eq_LqUj`, and `sec3_iterated_intJ_eq_LqUj`. -/
theorem sec4_Uj_dens_integrable
    (m M_src C_U : ℝ) (hm : 0 < m) (hM : 2 * m < M_src) (hCU : 0 < C_U)
    (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hUj_meas : AEStronglyMeasurable Uj_dens volume)
    (hUj_decay : ∀ (u : Vec3 × Vec3 × Vec3) (e : Vec3), normSq3 e = 1 →
      let x := fourVec0 u
      let g := projGaps e x
      |Uj_dens u| ≤ C_U * (1 + fourDiam x) ^ 2 *
        Real.exp (-M_src * (g.1 + g.2.2) - 2 * m * g.2.1))
    (z : ℝ) (e : Vec2) (hz0 : 0 < z) (hz2m : z < 2 * m) (he : onUnitCircle e) :
    let q := subthresholdMomenta m z e
    Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Uj_dens u) volume := by
  intro q
  obtain ⟨δ, bound, hδ_pos, hbound_int, hmeas, hdom⟩ :=
    sec4_Uj_dens_dominated_near_one m M_src C_U hm hM hCU Uj_dens hUj_meas hUj_decay z e hz0 hz2m he
  have h1 : |1 - 1| * m < δ := by simpa using hδ_pos
  have hsmul1 : ∀ v : Vec3, smul3 1 v = v := fun v => by unfold smul3; ext <;> simp
  have hmeas1 : AEStronglyMeasurable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Uj_dens u) volume := by
    simpa [hsmul1] using hmeas 1
  have hdom1 : ∀ᵐ u : Vec3 × Vec3 × Vec3 ∂volume,
      ‖Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Uj_dens u‖ ≤ bound u :=
    ae_of_all _ fun u => by simpa [hsmul1] using hdom 1 h1 u
  exact hbound_int.mono' hmeas1 hdom1

/-- **Section 4 (Dominated Convergence `L_{rq} U_j → L_q U_j` as `r ↑ 1`):**
Proves this limit from Lemma 3.1's rotated gap bound (`hUj_decay`)
and `sec3_strict_diameter_margin`. -/
theorem sec4_Uj_dens_tendsto
    (m M_src C_U : ℝ) (hm : 0 < m) (hM : 2 * m < M_src) (hCU : 0 < C_U)
    (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hUj_meas : AEStronglyMeasurable Uj_dens volume)
    (hUj_decay : ∀ (u : Vec3 × Vec3 × Vec3) (e : Vec3), normSq3 e = 1 →
      let x := fourVec0 u
      let g := projGaps e x
      |Uj_dens u| ≤ C_U * (1 + fourDiam x) ^ 2 *
        Real.exp (-M_src * (g.1 + g.2.2) - 2 * m * g.2.1))
    (z : ℝ) (e : Vec2) (hz0 : 0 < z) (hz2m : z < 2 * m) (he : onUnitCircle e) :
    let q := subthresholdMomenta m z e
    Tendsto
      (fun r : ℝ => ∫ u : Vec3 × Vec3 × Vec3,
        Real.exp (dot3 (smul3 r (q 0)) u.1 + dot3 (smul3 r (q 1)) u.2.1 +
          dot3 (smul3 r (q 2)) u.2.2) * Uj_dens u)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (∫ u : Vec3 × Vec3 × Vec3,
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Uj_dens u)) := by
  intro q
  obtain ⟨δ, bound, hδ_pos, hbound_int, hmeas, hdom⟩ :=
    sec4_Uj_dens_dominated_near_one m M_src C_U hm hM hCU Uj_dens hUj_meas hUj_decay z e hz0 hz2m he
  refine tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hmeas) ?_ hbound_int ?_
  · have hnear : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), |r - 1| * m < δ := by
      have hcont : Continuous (fun r : ℝ => |r - 1| * m) := by fun_prop
      have h0 : |1 - 1| * m < δ := by simpa using hδ_pos
      exact ((hcont.tendsto 1).mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds h0)
    filter_upwards [hnear] with r hr
    exact ae_of_all _ (hdom r hr)
  · refine ae_of_all _ fun u => ?_
    have hcont : Continuous (fun r : ℝ =>
        Real.exp (dot3 (smul3 r (q 0)) u.1 + dot3 (smul3 r (q 1)) u.2.1 +
          dot3 (smul3 r (q 2)) u.2.2) * Uj_dens u) := by
      unfold dot3 smul3; fun_prop
    have h1 := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa [smul3] using h1

/-! #### Part 5: Concrete Cube-Cutoff Convolution Deduction (Eq. (4.4), derived from Huang Eq. (2.13))

Formalizes every cube-convolution integral step of Section 4 directly from the same
two-point function `G`, four-point density `D_dens`, and weights `q` on `C_N = [-N, N]³`,
keeping the passage from the lattice to continuum weighted Eq. (4.4) (`LHS ≤ D_N * R_N`) explicit.
(`cube3`, `cubeLaplace`, `cubeConv`, `cubeH`, `cubePairingH`, `cubeDN`, `cubeRN` live in `Defs/Core.lean`.) -/

lemma measurableSet_cube3 (R : ℝ) : MeasurableSet (cube3 R) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

lemma volume_cube3 (R : ℝ) (hR : 0 ≤ R) : volume (cube3 R) = ENNReal.ofReal ((2 * R) ^ 3) := by
  unfold cube3
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
    Real.volume_Icc]
  have hlen : R - -R = 2 * R := by ring
  rw [hlen, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

lemma volume_cube3_real (R : ℝ) (hR : 0 ≤ R) : volume.real (cube3 R) = (2 * R) ^ 3 := by
  rw [Measure.real_def, volume_cube3 R hR, ENNReal.toReal_ofReal (by positivity)]

lemma volume_cube3_lt_top (R : ℝ) (hR : 0 ≤ R) : volume (cube3 R) < ⊤ := by
  rw [volume_cube3 R hR]; exact ENNReal.ofReal_lt_top

/-- Cube-cutoff Laplace integral converges to `L(a)` as `r → ∞` by Dominated Convergence. -/
theorem sec4_cubeLaplace_tendsto
    (G : Vec3 → ℝ) (a : Vec3)
    (hG_int : Integrable (fun x : Vec3 => Real.exp (dot3 a x) * G x) volume) :
    Tendsto (fun r : ℕ => cubeLaplace G r a) atTop
      (nhds (∫ x : Vec3, Real.exp (dot3 a x) * G x)) := by
  have heq : (fun r : ℕ => cubeLaplace G r a) =
      fun r : ℕ => ∫ x : Vec3, (cube3 (r : ℝ)).indicator (fun y => Real.exp (dot3 a y) * G y) x := by
    ext r
    exact (integral_indicator (measurableSet_cube3 (r : ℝ))).symm
  rw [heq]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖Real.exp (dot3 a x) * G x‖) ?_ hG_int.norm ?_ ?_
  · intro r
    exact hG_int.aestronglyMeasurable.indicator (measurableSet_cube3 (r : ℝ))
  · intro r
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ cube3 (r : ℝ)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
  · refine ae_of_all _ fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨r₀, hr₀⟩ := exists_nat_gt (max |x.1| (max |x.2.1| |x.2.2|))
    filter_upwards [eventually_ge_atTop r₀] with r hr
    have hrr : (r₀ : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    have hx1 : |x.1| ≤ (r : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hr₀ hrr))
    have hx2 : |x.2.1| ≤ (r : ℝ) := le_of_lt (lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_of_lt_of_le hr₀ hrr))
    have hx3 : |x.2.2| ≤ (r : ℝ) := le_of_lt (lt_of_le_of_lt
      (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_of_lt_of_le hr₀ hrr))
    have hmem : x ∈ cube3 (r : ℝ) := ⟨abs_le.mp hx1, abs_le.mp hx2, abs_le.mp hx3⟩
    exact (Set.indicator_of_mem hmem (fun y => Real.exp (dot3 a y) * G y)).symm

/-- Nonnegativity, outer upper bound (`F_i(u) ≤ e^{q_i · u} L(q_i)`), and inner lower bound
(`e^{q_i · u} L_r(q_i) ≤ F_i(u)` for `u ∈ C_{N-r}`) of the cube-cutoff convolution `cubeConv`. -/
theorem sec4_cubeConv_bounds
    (G : Vec3 → ℝ) (hG_nn : ∀ x, 0 ≤ G x) (hG_even : ∀ x, G (neg3 x) = G x)
    (a : Vec3) (hG_int : Integrable (fun y : Vec3 => Real.exp (dot3 a y) * G y) volume)
    (N : ℝ) :
    (∀ u : Vec3, 0 ≤ cubeConv G N a u) ∧
    (∀ u : Vec3, cubeConv G N a u ≤ Real.exp (dot3 a u) * ∫ y : Vec3, Real.exp (dot3 a y) * G y) ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ N → ∀ u ∈ cube3 (N - r),
      Real.exp (dot3 a u) * cubeLaplace G r a ≤ cubeConv G N a u) := by
  have hshift_eq : ∀ u : Vec3,
      cubeConv G N a u = Real.exp (dot3 a u) *
        ∫ y in { y : Vec3 | add3 u y ∈ cube3 N }, Real.exp (dot3 a y) * G y := by
    intro u
    unfold cubeConv
    rw [← integral_indicator (measurableSet_cube3 N)]
    have htrans := (measurePreserving_add3_left u).integral_comp
      (measurableEquiv_add3_left u).measurableEmbedding
      (fun x : Vec3 => (cube3 N).indicator (fun z => G (sub3 u z) * Real.exp (dot3 a z)) x)
    rw [← htrans]
    have hcongr : (fun y : Vec3 =>
        (cube3 N).indicator (fun z => G (sub3 u z) * Real.exp (dot3 a z)) (measurableEquiv_add3_left u y)) =
        fun y : Vec3 => Real.exp (dot3 a u) *
          ({ y : Vec3 | add3 u y ∈ cube3 N }).indicator (fun z => Real.exp (dot3 a z) * G z) y := by
      ext y
      have heq_y : measurableEquiv_add3_left u y = add3 u y := rfl
      rw [heq_y]
      by_cases hy : add3 u y ∈ cube3 N
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ { y | add3 u y ∈ cube3 N } from hy)]
        have hsub : sub3 u (add3 u y) = neg3 y := by unfold sub3 add3 neg3; ext <;> ring
        have hdot : dot3 a (add3 u y) = dot3 a u + dot3 a y := by unfold dot3 add3; ring
        rw [hsub, hG_even y, hdot, Real.exp_add]; ring
      · rw [Set.indicator_of_notMem hy,
            Set.indicator_of_notMem (show y ∉ { y | add3 u y ∈ cube3 N } from hy), mul_zero]
    have hmeas_set : MeasurableSet { y : Vec3 | add3 u y ∈ cube3 N } :=
      (measurableSet_cube3 N).preimage (measurableEquiv_add3_left u).measurable
    rw [hcongr, integral_const_mul, integral_indicator hmeas_set]
  refine ⟨?_, ?_, ?_⟩
  · intro u
    unfold cubeConv
    exact setIntegral_nonneg (measurableSet_cube3 N) fun x _ =>
      mul_nonneg (hG_nn _) (le_of_lt (Real.exp_pos _))
  · intro u
    rw [hshift_eq u]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
    exact setIntegral_le_integral hG_int (ae_of_all _ fun y =>
      mul_nonneg (le_of_lt (Real.exp_pos _)) (hG_nn y))
  · intro r _ _ u hu
    rw [hshift_eq u]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
    have hsub : cube3 r ⊆ { y : Vec3 | add3 u y ∈ cube3 N } := by
      intro y hy
      rcases hu with ⟨hu1, hu2, hu3⟩
      rcases hy with ⟨hy1, hy2, hy3⟩
      exact ⟨⟨by dsimp [add3]; linarith [hu1.1, hy1.1], by dsimp [add3]; linarith [hu1.2, hy1.2]⟩,
             ⟨by dsimp [add3]; linarith [hu2.1, hy2.1], by dsimp [add3]; linarith [hu2.2, hy2.2]⟩,
             ⟨by dsimp [add3]; linarith [hu3.1, hy3.1], by dsimp [add3]; linarith [hu3.2, hy3.2]⟩⟩
    exact setIntegral_mono_set hG_int.integrableOn
      (ae_of_all _ fun y => mul_nonneg (le_of_lt (Real.exp_pos _)) (hG_nn y))
      (Eventually.of_forall hsub)

private lemma quasiMeasurePreserving_sub3 :
    QuasiMeasurePreserving (fun p : Vec3 × Vec3 => sub3 p.1 p.2)
      (volume.prod volume) volume := by
  have hmeas : Measurable (fun p : Vec3 × Vec3 => sub3 p.1 p.2) := by
    unfold sub3
    exact (measurable_fst.fst.sub measurable_snd.fst).prodMk
      ((measurable_fst.snd.fst.sub measurable_snd.snd.fst).prodMk
        (measurable_fst.snd.snd.sub measurable_snd.snd.snd))
  refine ⟨hmeas, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hs.preimage hmeas)]
  have hslice : ∀ u : Vec3, volume (Prod.mk u ⁻¹' ((fun p : Vec3 × Vec3 => sub3 p.1 p.2) ⁻¹' s)) = 0 := by
    intro u
    have hpre : Prod.mk u ⁻¹' ((fun p : Vec3 × Vec3 => sub3 p.1 p.2) ⁻¹' s) =
        (measurableEquiv_sub3_left u) ⁻¹' s := rfl
    rw [hpre, (measurePreserving_sub3_left u).measure_preimage hs.nullMeasurableSet, h0]
  simp [hslice]

private lemma aestronglyMeasurable_cubeConv
    (G : Vec3 → ℝ) (hG_meas : AEStronglyMeasurable G volume) (a : Vec3) (N : ℝ) :
    AEStronglyMeasurable (fun u : Vec3 => cubeConv G N a u) volume := by
  have hG_prod : AEStronglyMeasurable (fun p : Vec3 × Vec3 => G (sub3 p.1 p.2))
      (volume.prod (volume.restrict (cube3 N))) :=
    (hG_meas.comp_quasiMeasurePreserving quasiMeasurePreserving_sub3).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hexp_prod : AEStronglyMeasurable (fun p : Vec3 × Vec3 => Real.exp (dot3 a p.2))
      (volume.prod (volume.restrict (cube3 N))) := by
    have hc : Continuous (fun p : Vec3 × Vec3 => Real.exp (dot3 a p.2)) := by
      unfold dot3
      exact Real.continuous_exp.comp (((continuous_const.mul continuous_snd.fst).add
        (continuous_const.mul continuous_snd.snd.fst)).add
        (continuous_const.mul continuous_snd.snd.snd))
    exact hc.aestronglyMeasurable
  exact (hG_prod.mul hexp_prod).integral_prod_right'

private lemma prod4_le_prod4 {f g : Fin 4 → ℝ}
    (hf : ∀ i : Fin 4, 0 ≤ f i) (hfg : ∀ i : Fin 4, f i ≤ g i) :
    (∏ i : Fin 4, f i) ≤ ∏ i : Fin 4, g i := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  have hg : ∀ i : Fin 4, 0 ≤ g i := fun i => le_trans (hf i) (hfg i)
  exact mul_le_mul
    (mul_le_mul (mul_le_mul (hfg 0) (hfg 1) (hf 1) (hg 0)) (hfg 2) (hf 2) (mul_nonneg (hg 0) (hg 1)))
    (hfg 3) (hf 3) (mul_nonneg (mul_nonneg (hg 0) (hg 1)) (hg 2))

/-- **Section 4 (LHS Cube Lower Bound):**
For `q 0 = -q 2`, `q 1 = -q 3`, `r < N`, the unsquared integral of `∏_i F_i` over `C_N`
is bounded below by `|C_{N - r}| * ∏_i L_r(q_i)`. -/
theorem sec4_cube_lhs_lower
    (G : Vec3 → ℝ) (hG_meas : AEStronglyMeasurable G volume)
    (hG_nn : ∀ x, 0 ≤ G x) (hG_even : ∀ x, G (neg3 x) = G x)
    (q : Fin 4 → Vec3) (hq02 : q 0 = neg3 (q 2)) (hq13 : q 1 = neg3 (q 3))
    (hG_int : ∀ i : Fin 4, Integrable (fun y : Vec3 => Real.exp (dot3 (q i) y) * G y) volume)
    (r N : ℕ) (hrN : r < N) :
    (((2 * ((N - r : ℕ) : ℝ)) ^ 3) * ∏ i : Fin 4, cubeLaplace G r (q i)) ^ 2 ≤
      (∫ u in cube3 N, ∏ i : Fin 4, cubeConv G N (q i) u) ^ 2 := by
  have hsum_zero : ∀ u : Vec3,
      dot3 (q 0) u + dot3 (q 1) u + dot3 (q 2) u + dot3 (q 3) u = 0 := by
    intro u
    rw [hq02, hq13]; unfold dot3 neg3; ring
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hNr_nn : (0 : ℝ) ≤ ((N - r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hNr_eq : (N : ℝ) - (r : ℝ) = ((N - r : ℕ) : ℝ) := (Nat.cast_sub (le_of_lt hrN)).symm
  have hprod_meas : AEStronglyMeasurable (fun u : Vec3 => ∏ i : Fin 4, cubeConv G N (q i) u)
      (volume.restrict (cube3 N)) := by
    have h0 : AEStronglyMeasurable (fun u : Vec3 => cubeConv G N (q 0) u) (volume.restrict (cube3 N)) :=
      (aestronglyMeasurable_cubeConv G hG_meas (q 0) N).mono_measure Measure.restrict_le_self
    have h1 : AEStronglyMeasurable (fun u : Vec3 => cubeConv G N (q 1) u) (volume.restrict (cube3 N)) :=
      (aestronglyMeasurable_cubeConv G hG_meas (q 1) N).mono_measure Measure.restrict_le_self
    have h2 : AEStronglyMeasurable (fun u : Vec3 => cubeConv G N (q 2) u) (volume.restrict (cube3 N)) :=
      (aestronglyMeasurable_cubeConv G hG_meas (q 2) N).mono_measure Measure.restrict_le_self
    have h3 : AEStronglyMeasurable (fun u : Vec3 => cubeConv G N (q 3) u) (volume.restrict (cube3 N)) :=
      (aestronglyMeasurable_cubeConv G hG_meas (q 3) N).mono_measure Measure.restrict_le_self
    have heq : (fun u : Vec3 => ∏ i : Fin 4, cubeConv G N (q i) u) =
        fun u => cubeConv G N (q 0) u * cubeConv G N (q 1) u *
          cubeConv G N (q 2) u * cubeConv G N (q 3) u := by
      ext u; exact Fin.prod_univ_four _
    rw [heq]; exact ((h0.mul h1).mul h2).mul h3
  let Lq : Fin 4 → ℝ := fun i => ∫ y : Vec3, Real.exp (dot3 (q i) y) * G y
  have hprod_ub : ∀ u : Vec3,
      ‖∏ i : Fin 4, cubeConv G N (q i) u‖ ≤ ∏ i : Fin 4, Lq i := by
    intro u
    have hnn : 0 ≤ ∏ i : Fin 4, cubeConv G N (q i) u :=
      Finset.prod_nonneg fun i _ => (sec4_cubeConv_bounds G hG_nn hG_even (q i) (hG_int i) N).1 u
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc ∏ i : Fin 4, cubeConv G N (q i) u
        ≤ ∏ i : Fin 4, (Real.exp (dot3 (q i) u) * Lq i) :=
          prod4_le_prod4
            (fun i => (sec4_cubeConv_bounds G hG_nn hG_even (q i) (hG_int i) N).1 u)
            (fun i => (sec4_cubeConv_bounds G hG_nn hG_even (q i) (hG_int i) N).2.1 u)
      _ = (∏ i : Fin 4, Real.exp (dot3 (q i) u)) * ∏ i : Fin 4, Lq i := Finset.prod_mul_distrib
      _ = ∏ i : Fin 4, Lq i := by
          have hexp1 : ∏ i : Fin 4, Real.exp (dot3 (q i) u) = 1 := by
            rw [Fin.prod_univ_four, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
              hsum_zero u, Real.exp_zero]
          rw [hexp1, one_mul]
  have hprod_int : IntegrableOn (fun u : Vec3 => ∏ i : Fin 4, cubeConv G N (q i) u) (cube3 N) volume :=
    (integrableOn_const (ne_of_lt (volume_cube3_lt_top N hN_nn))).mono'
      hprod_meas (ae_of_all _ hprod_ub)
  have hsub : cube3 ((N - r : ℕ) : ℝ) ⊆ cube3 N := by
    intro u hu
    rcases hu with ⟨h1, h2, h3⟩
    have hle : ((N - r : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N r)
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩,
           ⟨by linarith [h2.1], by linarith [h2.2]⟩,
           ⟨by linarith [h3.1], by linarith [h3.2]⟩⟩
  have hLr_nn : ∀ i : Fin 4, 0 ≤ cubeLaplace G r (q i) := fun i =>
    setIntegral_nonneg (measurableSet_cube3 r) fun x _ =>
      mul_nonneg (le_of_lt (Real.exp_pos _)) (hG_nn x)
  have hinner_lb : ∀ u ∈ cube3 ((N - r : ℕ) : ℝ),
      (∏ i : Fin 4, cubeLaplace G r (q i)) ≤ ∏ i : Fin 4, cubeConv G N (q i) u := by
    intro u hu
    have hu' : u ∈ cube3 ((N : ℝ) - (r : ℝ)) := by rwa [hNr_eq]
    have h1 : (∏ i : Fin 4, cubeLaplace G r (q i)) =
        ∏ i : Fin 4, (Real.exp (dot3 (q i) u) * cubeLaplace G r (q i)) := by
      rw [Finset.prod_mul_distrib]
      have hexp1 : ∏ i : Fin 4, Real.exp (dot3 (q i) u) = 1 := by
        rw [Fin.prod_univ_four, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
          hsum_zero u, Real.exp_zero]
      rw [hexp1, one_mul]
    rw [h1]
    exact prod4_le_prod4
      (fun i => mul_nonneg (le_of_lt (Real.exp_pos _)) (hLr_nn i))
      (fun i => (sec4_cubeConv_bounds G hG_nn hG_even (q i) (hG_int i) N).2.2 r hr_nn
        (Nat.cast_le.mpr (le_of_lt hrN)) u hu')
  have hunsquared : ((2 * ((N - r : ℕ) : ℝ)) ^ 3) * ∏ i : Fin 4, cubeLaplace G r (q i) ≤
      ∫ u in cube3 N, ∏ i : Fin 4, cubeConv G N (q i) u := by
    calc ((2 * ((N - r : ℕ) : ℝ)) ^ 3) * ∏ i : Fin 4, cubeLaplace G r (q i)
        = ∫ _ in cube3 ((N - r : ℕ) : ℝ), ∏ i : Fin 4, cubeLaplace G r (q i) := by
          rw [setIntegral_const, smul_eq_mul, volume_cube3_real _ hNr_nn]
      _ ≤ ∫ u in cube3 ((N - r : ℕ) : ℝ), ∏ i : Fin 4, cubeConv G N (q i) u :=
          setIntegral_mono_on (integrableOn_const (ne_of_lt (volume_cube3_lt_top _ hNr_nn)))
            (hprod_int.mono_set hsub) (measurableSet_cube3 _) hinner_lb
      _ ≤ ∫ u in cube3 N, ∏ i : Fin 4, cubeConv G N (q i) u :=
          setIntegral_mono_set hprod_int
            (ae_of_all _ fun u => Finset.prod_nonneg fun i _ =>
              (sec4_cubeConv_bounds G hG_nn hG_even (q i) (hG_int i) N).1 u)
            (Eventually.of_forall hsub)
  have hlhs_nn : 0 ≤ ((2 * ((N - r : ℕ) : ℝ)) ^ 3) * ∏ i : Fin 4, cubeLaplace G r (q i) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hLr_nn i)
  exact pow_le_pow_left₀ hlhs_nn hunsquared 2

private lemma quasiMeasurePreserving_diff3 :
    QuasiMeasurePreserving
      (fun p : Vec3 × (Vec3 × Vec3 × Vec3) =>
        (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1))
      (volume.prod volume) volume := by
  have hmeas : Measurable (fun p : Vec3 × (Vec3 × Vec3 × Vec3) =>
      (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1)) := by
    have hs : ∀ (f : Vec3 × (Vec3 × Vec3 × Vec3) → Vec3), Measurable f →
        Measurable (fun p => sub3 (f p) p.1) := fun f hf => by
      unfold sub3
      exact (hf.fst.sub measurable_fst.fst).prodMk
        ((hf.snd.fst.sub measurable_fst.snd.fst).prodMk (hf.snd.snd.sub measurable_fst.snd.snd))
    exact (hs _ measurable_snd.fst).prodMk
      ((hs _ measurable_snd.snd.fst).prodMk (hs _ measurable_snd.snd.snd))
  refine ⟨hmeas, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hs.preimage hmeas)]
  have hslice : ∀ x4 : Vec3,
      volume (Prod.mk x4 ⁻¹' ((fun p : Vec3 × (Vec3 × Vec3 × Vec3) =>
        (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1)) ⁻¹' s)) = 0 := by
    intro x4
    have hpre : Prod.mk x4 ⁻¹' ((fun p : Vec3 × (Vec3 × Vec3 × Vec3) =>
        (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1)) ⁻¹' s) =
        (measurableEquiv_sub9_right x4) ⁻¹' s := rfl
    rw [hpre, (measurePreserving_sub9_right x4).measure_preimage hs.nullMeasurableSet, h0]
  simp [hslice]

/-- **Section 4 (First RHS Factor Upper Bound):**
Fixing `x₄ ∈ C_N` and extending `(x₁ - x₄, x₂ - x₄, x₃ - x₄)` to all of `(ℝ³)³` gives
`cubeDN D_dens q N ≤ |C_N| * L_q D`. -/
theorem sec4_cube_DN_upper
    (D_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hD_meas : AEStronglyMeasurable D_dens volume)
    (hD_nn : ∀ u, 0 ≤ D_dens u)
    (q : Fin 4 → Vec3) (hq02 : q 0 = neg3 (q 2)) (hq13 : q 1 = neg3 (q 3))
    (hD_int : Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * D_dens u) volume)
    (N : ℕ) :
    cubeDN D_dens q N ≤ (2 * (N : ℝ)) ^ 3 *
      (∫ u : Vec3 × Vec3 × Vec3,
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * D_dens u) := by
  have hsum_zero : ∀ w : Vec3,
      dot3 (q 0) w + dot3 (q 1) w + dot3 (q 2) w + dot3 (q 3) w = 0 := by
    intro w; rw [hq02, hq13]; unfold dot3 neg3; ring
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  let C3 : Set (Vec3 × Vec3 × Vec3) := cube3 N ×ˢ (cube3 N ×ˢ cube3 N)
  have hC3_meas : MeasurableSet C3 :=
    (measurableSet_cube3 N).prod ((measurableSet_cube3 N).prod (measurableSet_cube3 N))
  let LqD_val : ℝ := ∫ u : Vec3 × Vec3 × Vec3,
    Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * D_dens u
  let inner : Vec3 → ℝ := fun x4 =>
    ∫ u in C3,
      D_dens (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4) *
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2 + dot3 (q 3) x4)
  have hinner_nn : ∀ x4 : Vec3, 0 ≤ inner x4 := fun x4 =>
    setIntegral_nonneg hC3_meas fun u _ => mul_nonneg (hD_nn _) (le_of_lt (Real.exp_pos _))
  have hinner_le : ∀ x4 : Vec3, inner x4 ≤ LqD_val := by
    intro x4
    dsimp only [inner, LqD_val]
    rw [← integral_indicator hC3_meas]
    have htrans := (measurePreserving_add9_right x4).integral_comp
      (measurableEquiv_add9_right x4).measurableEmbedding
      (fun u : Vec3 × Vec3 × Vec3 => C3.indicator (fun w =>
        D_dens (sub3 w.1 x4, sub3 w.2.1 x4, sub3 w.2.2 x4) *
          Real.exp (dot3 (q 0) w.1 + dot3 (q 1) w.2.1 + dot3 (q 2) w.2.2 + dot3 (q 3) x4)) u)
    rw [← htrans]
    let S_shift : Set (Vec3 × Vec3 × Vec3) :=
      { v : Vec3 × Vec3 × Vec3 | (add3 v.1 x4, add3 v.2.1 x4, add3 v.2.2 x4) ∈ C3 }
    have hcongr : (fun v : Vec3 × Vec3 × Vec3 => C3.indicator (fun w =>
        D_dens (sub3 w.1 x4, sub3 w.2.1 x4, sub3 w.2.2 x4) *
          Real.exp (dot3 (q 0) w.1 + dot3 (q 1) w.2.1 + dot3 (q 2) w.2.2 + dot3 (q 3) x4))
        (measurableEquiv_add9_right x4 v)) =
        fun v : Vec3 × Vec3 × Vec3 => S_shift.indicator
          (fun w => Real.exp (dot3 (q 0) w.1 + dot3 (q 1) w.2.1 + dot3 (q 2) w.2.2) * D_dens w) v := by
      ext v
      have heq_v : measurableEquiv_add9_right x4 v = (add3 v.1 x4, add3 v.2.1 x4, add3 v.2.2 x4) := rfl
      rw [heq_v]
      by_cases hv : (add3 v.1 x4, add3 v.2.1 x4, add3 v.2.2 x4) ∈ C3
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (show v ∈ S_shift from hv)]
        have hsub : (sub3 (add3 v.1 x4) x4, sub3 (add3 v.2.1 x4) x4, sub3 (add3 v.2.2 x4) x4) = v := by
          rcases v with ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩⟩
          simp [sub3, add3]
        have hdot : dot3 (q 0) (add3 v.1 x4) + dot3 (q 1) (add3 v.2.1 x4) +
            dot3 (q 2) (add3 v.2.2 x4) + dot3 (q 3) x4 =
            dot3 (q 0) v.1 + dot3 (q 1) v.2.1 + dot3 (q 2) v.2.2 := by
          have h0 : dot3 (q 0) (add3 v.1 x4) = dot3 (q 0) v.1 + dot3 (q 0) x4 := by unfold dot3 add3; ring
          have h1 : dot3 (q 1) (add3 v.2.1 x4) = dot3 (q 1) v.2.1 + dot3 (q 1) x4 := by unfold dot3 add3; ring
          have h2 : dot3 (q 2) (add3 v.2.2 x4) = dot3 (q 2) v.2.2 + dot3 (q 2) x4 := by unfold dot3 add3; ring
          linarith [hsum_zero x4]
        change D_dens (sub3 (add3 v.1 x4) x4, sub3 (add3 v.2.1 x4) x4, sub3 (add3 v.2.2 x4) x4) *
          Real.exp (dot3 (q 0) (add3 v.1 x4) + dot3 (q 1) (add3 v.2.1 x4) +
            dot3 (q 2) (add3 v.2.2 x4) + dot3 (q 3) x4) = _
        rw [hsub, hdot, mul_comm]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (show v ∉ S_shift from hv)]
    have hmeas_set : MeasurableSet S_shift :=
      hC3_meas.preimage (measurableEquiv_add9_right x4).measurable
    rw [hcongr, integral_indicator hmeas_set]
    exact setIntegral_le_integral hD_int (ae_of_all _ fun w =>
      mul_nonneg (le_of_lt (Real.exp_pos _)) (hD_nn w))
  have hinner_meas : AEStronglyMeasurable inner volume := by
    have hD_prod : AEStronglyMeasurable
        (fun p : Vec3 × (Vec3 × Vec3 × Vec3) => D_dens (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1))
        (volume.prod (volume.restrict C3)) :=
      (hD_meas.comp_quasiMeasurePreserving quasiMeasurePreserving_diff3).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have hexp_prod : AEStronglyMeasurable
        (fun p : Vec3 × (Vec3 × Vec3 × Vec3) =>
          Real.exp (dot3 (q 0) p.2.1 + dot3 (q 1) p.2.2.1 + dot3 (q 2) p.2.2.2 + dot3 (q 3) p.1))
        (volume.prod (volume.restrict C3)) := by
      have hd : ∀ (a : Vec3) (f : Vec3 × (Vec3 × Vec3 × Vec3) → Vec3), Continuous f →
          Continuous (fun p => dot3 a (f p)) := fun a f hf => by
        unfold dot3
        exact ((continuous_const.mul hf.fst).add (continuous_const.mul hf.snd.fst)).add
          (continuous_const.mul hf.snd.snd)
      have hc : Continuous (fun p : Vec3 × (Vec3 × Vec3 × Vec3) =>
          Real.exp (dot3 (q 0) p.2.1 + dot3 (q 1) p.2.2.1 + dot3 (q 2) p.2.2.2 + dot3 (q 3) p.1)) :=
        Real.continuous_exp.comp ((((hd _ _ (continuous_fst.comp continuous_snd)).add
          (hd _ _ (continuous_fst.comp (continuous_snd.comp continuous_snd)))).add
          (hd _ _ (continuous_snd.comp (continuous_snd.comp continuous_snd)))).add
          (hd _ _ continuous_fst))
      exact hc.aestronglyMeasurable
    exact (hD_prod.mul hexp_prod).integral_prod_right'
  have hinner_int : IntegrableOn inner (cube3 N) volume :=
    (integrableOn_const (ne_of_lt (volume_cube3_lt_top N hN_nn))).mono'
      (hinner_meas.mono_measure Measure.restrict_le_self)
      (ae_of_all _ fun x4 => by rw [Real.norm_eq_abs, abs_of_nonneg (hinner_nn x4)]; exact hinner_le x4)
  calc cubeDN D_dens q N
      = ∫ x4 in cube3 N, inner x4 := rfl
    _ ≤ ∫ _ in cube3 N, LqD_val :=
        setIntegral_mono_on hinner_int
          (integrableOn_const (ne_of_lt (volume_cube3_lt_top N hN_nn)))
          (measurableSet_cube3 N) (fun x4 _ => hinner_le x4)
    _ = (2 * (N : ℝ)) ^ 3 * LqD_val := by
        rw [setIntegral_const, smul_eq_mul, volume_cube3_real N hN_nn]

/-- **Section 4 (Second RHS Factor Transversal Upper Bound):**
Using the outer bound `F_i(w) ≤ e^{q_i · w} L(q_i)`, `sec4_transversal_product_identity`,
and `B(a) = ∫ e^{a · y} G(y)² dy`, bounds `cubeRN pairings G q N` by
`|C_N| * BScript pairings B q * ∏_i L(q_i)`. -/
theorem sec4_cube_RN_upper
    (pairings : Finset Pairing4)
    (G : Vec3 → ℝ) (hG_meas : AEStronglyMeasurable G volume)
    (hG_nn : ∀ x, 0 ≤ G x) (hG_even : ∀ x, G (neg3 x) = G x)
    (q : Fin 4 → Vec3) (hq02 : q 0 = neg3 (q 2)) (hq13 : q 1 = neg3 (q 3))
    (hG_int : ∀ i : Fin 4, Integrable (fun y : Vec3 => Real.exp (dot3 (q i) y) * G y) volume)
    (hG2_int : ∀ i j : Fin 4, i ≠ j →
      Integrable (fun y : Vec3 => Real.exp (dot3 (add3 (q i) (q j)) y) * (G y) ^ 2) volume)
    (B : Vec3 → ℝ)
    (hB_ge : ∀ i j : Fin 4, i ≠ j →
      (∫ y : Vec3, Real.exp (dot3 (add3 (q i) (q j)) y) * (G y) ^ 2) ≤ B (add3 (q i) (q j)))
    (N : ℕ) :
    0 ≤ cubeRN pairings G q N ∧
    cubeRN pairings G q N ≤ (2 * (N : ℝ)) ^ 3 *
      (BScript pairings B q * ∏ i : Fin 4, ∫ x : Vec3, Real.exp (dot3 (q i) x) * G x) := by
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  let Lq : Fin 4 → ℝ := fun i => ∫ x : Vec3, Real.exp (dot3 (q i) x) * G x
  let P_L : ℝ := ∏ i : Fin 4, Lq i
  have hLq_nn : ∀ i : Fin 4, 0 ≤ Lq i := fun i =>
    integral_nonneg fun x => mul_nonneg (le_of_lt (Real.exp_pos _)) (hG_nn x)
  have hPL_nn : 0 ≤ P_L := Finset.prod_nonneg fun i _ => hLq_nn i
  have hF_nn : ∀ i u, 0 ≤ cubeConv G N (q i) u := fun i u =>
    (sec4_cubeConv_bounds G hG_nn hG_even (q i) (hG_int i) N).1 u
  have hF_ub : ∀ i u, cubeConv G N (q i) u ≤ Real.exp (dot3 (q i) u) * Lq i := fun i u =>
    (sec4_cubeConv_bounds G hG_nn hG_even (q i) (hG_int i) N).2.1 u
  have hH_nn : ∀ i j u v, 0 ≤ cubeH G q N i j u v := fun i j u v =>
    add_nonneg (mul_nonneg (hF_nn i u) (hF_nn j v)) (mul_nonneg (hF_nn i v) (hF_nn j u))
  have hH_ub : ∀ i j u v, cubeH G q N i j u v ≤
      (Real.exp (dot3 (q i) u) * Lq i) * (Real.exp (dot3 (q j) v) * Lq j) +
      (Real.exp (dot3 (q i) v) * Lq i) * (Real.exp (dot3 (q j) u) * Lq j) := fun i j u v =>
    add_le_add
      (mul_le_mul (hF_ub i u) (hF_ub j v) (hF_nn j v) (mul_nonneg (le_of_lt (Real.exp_pos _)) (hLq_nn i)))
      (mul_le_mul (hF_ub i v) (hF_ub j u) (hF_nn j u) (mul_nonneg (le_of_lt (Real.exp_pos _)) (hLq_nn i)))
  have hP_nn : ∀ π u v, 0 ≤ cubePairingH G q N u v π := by
    intro π u v
    cases π <;> exact mul_nonneg (hH_nn _ _ u v) (hH_nn _ _ u v)
  have hshift_B : ∀ (a b : Fin 4), a ≠ b → ∀ u : Vec3,
      IntegrableOn (fun v : Vec3 => (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q a) (q b)) (sub3 u v)))
        (cube3 N) volume ∧
      (∫ v in cube3 N, (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q a) (q b)) (sub3 u v))) ≤
        B (add3 (q a) (q b)) := by
    intro a b hab u
    have hint_y : Integrable (fun y : Vec3 => (G y) ^ 2 * Real.exp (dot3 (add3 (q a) (q b)) y)) volume :=
      (hG2_int a b hab).congr (ae_of_all _ fun y => mul_comm _ _)
    have hint_v : Integrable (fun v : Vec3 =>
        (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q a) (q b)) (sub3 u v))) volume :=
      (measurePreserving_sub3_left u).integrable_comp_of_integrable hint_y
    refine ⟨hint_v.integrableOn, ?_⟩
    have hle1 : (∫ v in cube3 N, (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q a) (q b)) (sub3 u v))) ≤
        ∫ v : Vec3, (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q a) (q b)) (sub3 u v)) :=
      setIntegral_le_integral hint_v (ae_of_all _ fun v => mul_nonneg (sq_nonneg _) (le_of_lt (Real.exp_pos _)))
    have heq_int : (∫ v : Vec3, (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q a) (q b)) (sub3 u v))) =
        ∫ y : Vec3, Real.exp (dot3 (add3 (q a) (q b)) y) * (G y) ^ 2 := by
      have h1 := (measurePreserving_sub3_left u).integral_comp
        (measurableEquiv_sub3_left u).measurableEmbedding
        (fun y : Vec3 => (G y) ^ 2 * Real.exp (dot3 (add3 (q a) (q b)) y))
      change (∫ v : Vec3, (G (measurableEquiv_sub3_left u v)) ^ 2 *
        Real.exp (dot3 (add3 (q a) (q b)) (measurableEquiv_sub3_left u v))) = _
      rw [h1]
      exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
    exact le_trans hle1 (heq_int ▸ hB_ge a b hab)
  have hmeas_F_fst : ∀ i : Fin 4,
      AEStronglyMeasurable (fun p : Vec3 × Vec3 => cubeConv G N (q i) p.1)
        (volume.prod (volume.restrict (cube3 N))) := fun i =>
    (aestronglyMeasurable_cubeConv G hG_meas (q i) N).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have hmeas_F_snd : ∀ i : Fin 4,
      AEStronglyMeasurable (fun p : Vec3 × Vec3 => cubeConv G N (q i) p.2)
        (volume.prod (volume.restrict (cube3 N))) := fun i =>
    ((aestronglyMeasurable_cubeConv G hG_meas (q i) N).mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hmeas_H : ∀ i j : Fin 4,
      AEStronglyMeasurable (fun p : Vec3 × Vec3 => cubeH G q N i j p.1 p.2)
        (volume.prod (volume.restrict (cube3 N))) := fun i j =>
    ((hmeas_F_fst i).mul (hmeas_F_snd j)).add ((hmeas_F_snd i).mul (hmeas_F_fst j))
  have hmeas_G2 : AEStronglyMeasurable (fun p : Vec3 × Vec3 => (G (sub3 p.1 p.2)) ^ 2)
      (volume.prod (volume.restrict (cube3 N))) :=
    ((hG_meas.comp_quasiMeasurePreserving quasiMeasurePreserving_sub3).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)).pow 2
  have hpair_bound : ∀ π : Pairing4,
      0 ≤ (∫ u in cube3 N, ∫ v in cube3 N, (G (sub3 u v)) ^ 2 * cubePairingH G q N u v π) ∧
      (∫ u in cube3 N, ∫ v in cube3 N, (G (sub3 u v)) ^ 2 * cubePairingH G q N u v π) ≤
        (2 * (N : ℝ)) ^ 3 * (pairingBubbleSum B q π * P_L) := by
    intro π
    let g_π : Vec3 → ℝ := fun u =>
      ∫ v in cube3 N, (G (sub3 u v)) ^ 2 * cubePairingH G q N u v π
    have hg_nn : ∀ u, 0 ≤ g_π u := fun u =>
      setIntegral_nonneg (measurableSet_cube3 N) fun v _ => mul_nonneg (sq_nonneg _) (hP_nn π u v)
    have hmeas_P : AEStronglyMeasurable (fun p : Vec3 × Vec3 => cubePairingH G q N p.1 p.2 π)
        (volume.prod (volume.restrict (cube3 N))) := by
      cases π <;> exact (hmeas_H _ _).mul (hmeas_H _ _)
    have hg_meas : AEStronglyMeasurable g_π volume :=
      (hmeas_G2.mul hmeas_P).integral_prod_right'
    have hg_le : ∀ u : Vec3, g_π u ≤ pairingBubbleSum B q π * P_L := by
      intro u
      have hG2_u : AEStronglyMeasurable (fun v : Vec3 => (G (sub3 u v)) ^ 2)
          (volume.restrict (cube3 N)) :=
        ((hG_meas.comp_measurePreserving (measurePreserving_sub3_left u)).pow 2).mono_measure
          Measure.restrict_le_self
      have hP_u : AEStronglyMeasurable (fun v : Vec3 => cubePairingH G q N u v π)
          (volume.restrict (cube3 N)) := by
        have hHu : ∀ i j : Fin 4, AEStronglyMeasurable (fun v : Vec3 => cubeH G q N i j u v)
            (volume.restrict (cube3 N)) := fun i j =>
          (aestronglyMeasurable_const.mul
            ((aestronglyMeasurable_cubeConv G hG_meas (q j) N).mono_measure Measure.restrict_le_self)).add
          (((aestronglyMeasurable_cubeConv G hG_meas (q i) N).mono_measure Measure.restrict_le_self).mul
            aestronglyMeasurable_const)
        cases π <;> exact (hHu _ _).mul (hHu _ _)
      have htrans_id := fun v => sec4_transversal_product_identity q Lq u v hq02 hq13
      cases π
      · let dom : Vec3 → ℝ := fun v => P_L *
          ((G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 0) (q 2)) (sub3 u v)) +
           (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 0) (q 3)) (sub3 u v)) +
           (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 1) (q 2)) (sub3 u v)) +
           (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 1) (q 3)) (sub3 u v)))
        have h02 := hshift_B 0 2 (by decide) u
        have h03 := hshift_B 0 3 (by decide) u
        have h12 := hshift_B 1 2 (by decide) u
        have h13 := hshift_B 1 3 (by decide) u
        have hdom_int : IntegrableOn dom (cube3 N) volume :=
          (((h02.1.add h03.1).add h12.1).add h13.1).const_mul P_L
        have hpt : ∀ v : Vec3, (G (sub3 u v)) ^ 2 * cubePairingH G q N u v .p12_34 ≤ dom v := by
          intro v
          have hid := (htrans_id v).1
          dsimp only at hid
          have hmul_H : cubePairingH G q N u v .p12_34 ≤
              P_L * (Real.exp (dot3 (add3 (q 0) (q 2)) (sub3 u v)) +
                Real.exp (dot3 (add3 (q 0) (q 3)) (sub3 u v)) +
                Real.exp (dot3 (add3 (q 1) (q 2)) (sub3 u v)) +
                Real.exp (dot3 (add3 (q 1) (q 3)) (sub3 u v))) := by
            rw [← hid]
            exact mul_le_mul (hH_ub 0 1 u v) (hH_ub 2 3 u v) (hH_nn 2 3 u v)
              (add_nonneg (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (hLq_nn 0))
                (mul_nonneg (le_of_lt (Real.exp_pos _)) (hLq_nn 1)))
                (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (hLq_nn 0))
                  (mul_nonneg (le_of_lt (Real.exp_pos _)) (hLq_nn 1))))
          calc (G (sub3 u v)) ^ 2 * cubePairingH G q N u v .p12_34
              ≤ (G (sub3 u v)) ^ 2 * (P_L * _) := mul_le_mul_of_nonneg_left hmul_H (sq_nonneg _)
            _ = dom v := by dsimp only [dom]; ring
        have hfv_int : IntegrableOn (fun v => (G (sub3 u v)) ^ 2 * cubePairingH G q N u v .p12_34)
            (cube3 N) volume :=
          hdom_int.mono' (hG2_u.mul hP_u) (ae_of_all _ fun v => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hP_nn .p12_34 u v))]
            exact hpt v)
        calc g_π u ≤ ∫ v in cube3 N, dom v :=
              setIntegral_mono_on hfv_int hdom_int (measurableSet_cube3 N) (fun v _ => hpt v)
          _ = P_L * ((∫ v in cube3 N, (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 0) (q 2)) (sub3 u v))) +
                (∫ v in cube3 N, (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 0) (q 3)) (sub3 u v))) +
                (∫ v in cube3 N, (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 1) (q 2)) (sub3 u v))) +
                (∫ v in cube3 N, (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 1) (q 3)) (sub3 u v)))) := by
              dsimp only [dom]; rw [integral_const_mul]; congr 1
              have ha1 := integral_add h02.1 h03.1
              have ha2 := integral_add (h02.1.add h03.1) h12.1
              have ha3 := integral_add ((h02.1.add h03.1).add h12.1) h13.1
              dsimp only [Pi.add_apply] at ha2 ha3
              exact ha3.trans (by rw [ha2, ha1])
          _ ≤ P_L * pairingBubbleSum B q .p12_34 := by
              refine mul_le_mul_of_nonneg_left ?_ hPL_nn
              unfold pairingBubbleSum; linarith [h02.2, h03.2, h12.2, h13.2]
          _ = pairingBubbleSum B q .p12_34 * P_L := mul_comm _ _
      · let dom : Vec3 → ℝ := fun v => P_L *
          ((G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 0) (q 1)) (sub3 u v)) +
           (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 0) (q 3)) (sub3 u v)) +
           (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 2) (q 1)) (sub3 u v)) +
           (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 2) (q 3)) (sub3 u v)))
        have h01 := hshift_B 0 1 (by decide) u
        have h03 := hshift_B 0 3 (by decide) u
        have h21 := hshift_B 2 1 (by decide) u
        have h23 := hshift_B 2 3 (by decide) u
        have hdom_int : IntegrableOn dom (cube3 N) volume :=
          (((h01.1.add h03.1).add h21.1).add h23.1).const_mul P_L
        have hpt : ∀ v : Vec3, (G (sub3 u v)) ^ 2 * cubePairingH G q N u v .p13_24 ≤ dom v := by
          intro v
          have hid := (htrans_id v).2.1
          dsimp only at hid
          have hmul_H : cubePairingH G q N u v .p13_24 ≤
              P_L * (Real.exp (dot3 (add3 (q 0) (q 1)) (sub3 u v)) +
                Real.exp (dot3 (add3 (q 0) (q 3)) (sub3 u v)) +
                Real.exp (dot3 (add3 (q 2) (q 1)) (sub3 u v)) +
                Real.exp (dot3 (add3 (q 2) (q 3)) (sub3 u v))) := by
            rw [← hid]
            exact mul_le_mul (hH_ub 0 2 u v) (hH_ub 1 3 u v) (hH_nn 1 3 u v)
              (add_nonneg (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (hLq_nn 0))
                (mul_nonneg (le_of_lt (Real.exp_pos _)) (hLq_nn 2)))
                (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (hLq_nn 0))
                  (mul_nonneg (le_of_lt (Real.exp_pos _)) (hLq_nn 2))))
          calc (G (sub3 u v)) ^ 2 * cubePairingH G q N u v .p13_24
              ≤ (G (sub3 u v)) ^ 2 * (P_L * _) := mul_le_mul_of_nonneg_left hmul_H (sq_nonneg _)
            _ = dom v := by dsimp only [dom]; ring
        have hfv_int : IntegrableOn (fun v => (G (sub3 u v)) ^ 2 * cubePairingH G q N u v .p13_24)
            (cube3 N) volume :=
          hdom_int.mono' (hG2_u.mul hP_u) (ae_of_all _ fun v => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hP_nn .p13_24 u v))]
            exact hpt v)
        calc g_π u ≤ ∫ v in cube3 N, dom v :=
              setIntegral_mono_on hfv_int hdom_int (measurableSet_cube3 N) (fun v _ => hpt v)
          _ = P_L * ((∫ v in cube3 N, (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 0) (q 1)) (sub3 u v))) +
                (∫ v in cube3 N, (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 0) (q 3)) (sub3 u v))) +
                (∫ v in cube3 N, (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 2) (q 1)) (sub3 u v))) +
                (∫ v in cube3 N, (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 2) (q 3)) (sub3 u v)))) := by
              dsimp only [dom]; rw [integral_const_mul]; congr 1
              have ha1 := integral_add h01.1 h03.1
              have ha2 := integral_add (h01.1.add h03.1) h21.1
              have ha3 := integral_add ((h01.1.add h03.1).add h21.1) h23.1
              dsimp only [Pi.add_apply] at ha2 ha3
              exact ha3.trans (by rw [ha2, ha1])
          _ ≤ P_L * pairingBubbleSum B q .p13_24 := by
              refine mul_le_mul_of_nonneg_left ?_ hPL_nn
              unfold pairingBubbleSum; linarith [h01.2, h03.2, h21.2, h23.2]
          _ = pairingBubbleSum B q .p13_24 * P_L := mul_comm _ _
      · let dom : Vec3 → ℝ := fun v => P_L *
          ((G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 0) (q 1)) (sub3 u v)) +
           (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 0) (q 2)) (sub3 u v)) +
           (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 3) (q 1)) (sub3 u v)) +
           (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 3) (q 2)) (sub3 u v)))
        have h01 := hshift_B 0 1 (by decide) u
        have h02 := hshift_B 0 2 (by decide) u
        have h31 := hshift_B 3 1 (by decide) u
        have h32 := hshift_B 3 2 (by decide) u
        have hdom_int : IntegrableOn dom (cube3 N) volume :=
          (((h01.1.add h02.1).add h31.1).add h32.1).const_mul P_L
        have hpt : ∀ v : Vec3, (G (sub3 u v)) ^ 2 * cubePairingH G q N u v .p14_23 ≤ dom v := by
          intro v
          have hid := (htrans_id v).2.2
          dsimp only at hid
          have hmul_H : cubePairingH G q N u v .p14_23 ≤
              P_L * (Real.exp (dot3 (add3 (q 0) (q 1)) (sub3 u v)) +
                Real.exp (dot3 (add3 (q 0) (q 2)) (sub3 u v)) +
                Real.exp (dot3 (add3 (q 3) (q 1)) (sub3 u v)) +
                Real.exp (dot3 (add3 (q 3) (q 2)) (sub3 u v))) := by
            rw [← hid]
            exact mul_le_mul (hH_ub 0 3 u v) (hH_ub 1 2 u v) (hH_nn 1 2 u v)
              (add_nonneg (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (hLq_nn 0))
                (mul_nonneg (le_of_lt (Real.exp_pos _)) (hLq_nn 3)))
                (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (hLq_nn 0))
                  (mul_nonneg (le_of_lt (Real.exp_pos _)) (hLq_nn 3))))
          calc (G (sub3 u v)) ^ 2 * cubePairingH G q N u v .p14_23
              ≤ (G (sub3 u v)) ^ 2 * (P_L * _) := mul_le_mul_of_nonneg_left hmul_H (sq_nonneg _)
            _ = dom v := by dsimp only [dom]; ring
        have hfv_int : IntegrableOn (fun v => (G (sub3 u v)) ^ 2 * cubePairingH G q N u v .p14_23)
            (cube3 N) volume :=
          hdom_int.mono' (hG2_u.mul hP_u) (ae_of_all _ fun v => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hP_nn .p14_23 u v))]
            exact hpt v)
        calc g_π u ≤ ∫ v in cube3 N, dom v :=
              setIntegral_mono_on hfv_int hdom_int (measurableSet_cube3 N) (fun v _ => hpt v)
          _ = P_L * ((∫ v in cube3 N, (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 0) (q 1)) (sub3 u v))) +
                (∫ v in cube3 N, (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 0) (q 2)) (sub3 u v))) +
                (∫ v in cube3 N, (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 3) (q 1)) (sub3 u v))) +
                (∫ v in cube3 N, (G (sub3 u v)) ^ 2 * Real.exp (dot3 (add3 (q 3) (q 2)) (sub3 u v)))) := by
              dsimp only [dom]; rw [integral_const_mul]; congr 1
              have ha1 := integral_add h01.1 h02.1
              have ha2 := integral_add (h01.1.add h02.1) h31.1
              have ha3 := integral_add ((h01.1.add h02.1).add h31.1) h32.1
              dsimp only [Pi.add_apply] at ha2 ha3
              exact ha3.trans (by rw [ha2, ha1])
          _ ≤ P_L * pairingBubbleSum B q .p14_23 := by
              refine mul_le_mul_of_nonneg_left ?_ hPL_nn
              unfold pairingBubbleSum; linarith [h01.2, h02.2, h31.2, h32.2]
          _ = pairingBubbleSum B q .p14_23 * P_L := mul_comm _ _
    have hg_int : IntegrableOn g_π (cube3 N) volume :=
      (integrableOn_const (C := pairingBubbleSum B q π * P_L) (ne_of_lt (volume_cube3_lt_top N hN_nn))).mono'
        (hg_meas.mono_measure Measure.restrict_le_self)
        (ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn u)]; exact hg_le u)
    refine ⟨setIntegral_nonneg (measurableSet_cube3 N) fun u _ => hg_nn u, ?_⟩
    calc ∫ u in cube3 N, g_π u
        ≤ ∫ _ in cube3 N, (pairingBubbleSum B q π * P_L) :=
          setIntegral_mono_on hg_int
            (integrableOn_const (ne_of_lt (volume_cube3_lt_top N hN_nn)))
            (measurableSet_cube3 N) (fun u _ => hg_le u)
      _ = (2 * (N : ℝ)) ^ 3 * (pairingBubbleSum B q π * P_L) := by
          rw [setIntegral_const, smul_eq_mul, volume_cube3_real N hN_nn]
  refine ⟨Finset.sum_nonneg fun π _ => (hpair_bound π).1, ?_⟩
  calc cubeRN pairings G q N
      ≤ ∑ π ∈ pairings, (2 * (N : ℝ)) ^ 3 * (pairingBubbleSum B q π * P_L) :=
        Finset.sum_le_sum fun π _ => (hpair_bound π).2
    _ = (2 * (N : ℝ)) ^ 3 * ((∑ π ∈ pairings, pairingBubbleSum B q π) * P_L) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (2 * (N : ℝ)) ^ 3 * (BScript pairings B q * P_L) := rfl

/-- **Section 4 (Full Concrete Cube-Convolution Deduction for Lemma 4.1):**
Given ONLY the continuum weighted Eq. (4.4) inequality (derived from Huang Eq. (2.13))
`(∫_{C_N} ∏_i F_i(u) du)² ≤ cubeDN D_dens q N * cubeRN pairings G q N` with the same `G`, `D_dens`,
and `q`, deduces the volume-cancelled cube bound feeding Lemma 4.1 (`lem_fourrows`). -/
theorem sec4_cube_convolution_to_bound
    (pairings : Finset Pairing4)
    (G : Vec3 → ℝ) (hG_meas : AEStronglyMeasurable G volume)
    (hG_nn : ∀ x, 0 ≤ G x) (hG_even : ∀ x, G (neg3 x) = G x)
    (D_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hD_meas : AEStronglyMeasurable D_dens volume) (hD_nn : ∀ u, 0 ≤ D_dens u)
    (q : Fin 4 → Vec3) (hq02 : q 0 = neg3 (q 2)) (hq13 : q 1 = neg3 (q 3))
    (hG_int : ∀ i : Fin 4, Integrable (fun y : Vec3 => Real.exp (dot3 (q i) y) * G y) volume)
    (hD_int : Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * D_dens u) volume)
    (hG2_int : ∀ i j : Fin 4, i ≠ j →
      Integrable (fun y : Vec3 => Real.exp (dot3 (add3 (q i) (q j)) y) * (G y) ^ 2) volume)
    (B : Vec3 → ℝ)
    (hB_ge : ∀ i j : Fin 4, i ≠ j →
      (∫ y : Vec3, Real.exp (dot3 (add3 (q i) (q j)) y) * (G y) ^ 2) ≤ B (add3 (q i) (q j)))
    (r N : ℕ) (hrN : r < N)
    (heq44 : (∫ u in cube3 N, ∏ i : Fin 4, cubeConv G N (q i) u) ^ 2 ≤
      cubeDN D_dens q N * cubeRN pairings G q N) :
    ((((N - r : ℕ) : ℝ) / (N : ℝ)) ^ 3 * ∏ i : Fin 4, cubeLaplace G r (q i)) ^ 2 ≤
      (∫ u : Vec3 × Vec3 × Vec3,
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * D_dens u) *
      (BScript pairings B q * ∏ i : Fin 4, ∫ x : Vec3, Real.exp (dot3 (q i) x) * G x) := by
  have hLqD_nn : 0 ≤ ∫ u : Vec3 × Vec3 × Vec3,
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * D_dens u :=
    integral_nonneg fun u => mul_nonneg (le_of_lt (Real.exp_pos _)) (hD_nn u)
  have hlhs := sec4_cube_lhs_lower G hG_meas hG_nn hG_even q hq02 hq13 hG_int r N hrN
  have hDN := sec4_cube_DN_upper D_dens hD_meas hD_nn q hq02 hq13 hD_int N
  have hRN := sec4_cube_RN_upper pairings G hG_meas hG_nn hG_even q hq02 hq13 hG_int hG2_int B hB_ge N
  exact sec4_cube_transversal_bound r N hrN _ _ _ _ _ _ _ hLqD_nn hRN.1 heq44 hlhs hDN hRN.2

end

end IsingNontrivialScattering.Proofs
