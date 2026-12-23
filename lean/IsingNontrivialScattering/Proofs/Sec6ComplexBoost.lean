-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.3–6.4: Complex On-Shell Boost `complexBoostK` and Upper-Branch Continuation `complexBoostKUp` -/

/-- Upper-branch complex boosted relative momentum regular across the interior of any physical
patch (`Re((z^2 - |P|^2)/4 - m^2) > 0`), agreeing with `complexBoostK` in the upper half-plane. -/
def complexBoostKUp (m : ℝ) (z : ℂ) (P : Vec2) (w : ℂ) : CVec2 :=
  let ww := complexBoostW z P
  let rad := ((z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4 - ((m ^ 2 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)
  let e1 : ℂ := Complex.cos w
  let e2 : ℂ := Complex.sin w
  let coeff := (((P.1 : ℝ) : ℂ) * e1 + ((P.2 : ℝ) : ℂ) * e2) / (ww * (z + ww))
  (rad * (e1 + coeff * (P.1 : ℂ)), rad * (e2 + coeff * (P.2 : ℂ)))

/-! #### Elementary facts on the principal square root and on planar vectors -/

private lemma normSq2_nonneg_aux (P : Vec2) : 0 ≤ normSq2 P := by
  unfold normSq2 dot2
  nlinarith [mul_self_nonneg P.1, mul_self_nonneg P.2]

private lemma sq_fst_le_normSq2 (P : Vec2) : P.1 ^ 2 ≤ normSq2 P := by
  unfold normSq2 dot2
  nlinarith [mul_self_nonneg P.2]

private lemma sq_snd_le_normSq2 (P : Vec2) : P.2 ^ 2 ≤ normSq2 P := by
  unfold normSq2 dot2
  nlinarith [mul_self_nonneg P.1]

private lemma cpow_half_ofReal (x : ℝ) (hx : 0 ≤ x) :
    (x : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]

private lemma norm_cpow_half (u : ℂ) : ‖u ^ ((1 / 2 : ℝ) : ℂ)‖ = Real.sqrt ‖u‖ := by
  rw [Complex.norm_cpow_real, Real.sqrt_eq_rpow]

private lemma cpow_half_re_nonneg (u : ℂ) : 0 ≤ (u ^ ((1 / 2 : ℝ) : ℂ)).re := by
  rw [Complex.cpow_ofReal_re]
  refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · linarith [Complex.neg_pi_lt_arg u]
  · linarith [Complex.arg_le_pi u]

/-- In the upper half-plane, `I * (-u)^{1/2} = u^{1/2}` for the principal branch. -/
private lemma I_mul_neg_cpow_half (u : ℂ) (hu : 0 < u.im) :
    Complex.I * (-u) ^ ((1 / 2 : ℝ) : ℂ) = u ^ ((1 / 2 : ℝ) : ℂ) := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hlog : Complex.log (-u) = Complex.log u - Real.pi * Complex.I := by
    rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hu]
    push_cast
    ring
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.2 hu0), Complex.cpow_def_of_ne_zero hu0, hlog]
  have hsplit : (Complex.log u - Real.pi * Complex.I) * ((1 / 2 : ℝ) : ℂ) =
      Complex.log u * ((1 / 2 : ℝ) : ℂ) + -(Real.pi / 2 * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  linear_combination (-Complex.exp (Complex.log u * ((1 / 2 : ℝ) : ℂ))) * Complex.I_mul_I

private lemma norm_exp_mul_I_le (w : ℂ) (δ : ℝ) (hw : |w.im| < δ) :
    ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp δ ∧ ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp δ := by
  have habs := abs_lt.1 hw
  constructor <;> rw [Complex.norm_exp] <;> refine Real.exp_le_exp.2 ?_ <;>
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im] <;>
    linarith [habs.1, habs.2]

private lemma norm_cos_strip_le (w : ℂ) (δ : ℝ) (hw : |w.im| < δ) :
    ‖Complex.cos w‖ ≤ Real.exp δ := by
  obtain ⟨h1, h2⟩ := norm_exp_mul_I_le w δ hw
  rw [Complex.cos, norm_div, Complex.norm_two]
  linarith [norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))]

private lemma norm_sin_strip_le (w : ℂ) (δ : ℝ) (hw : |w.im| < δ) :
    ‖Complex.sin w‖ ≤ Real.exp δ := by
  obtain ⟨h1, h2⟩ := norm_exp_mul_I_le w δ hw
  rw [Complex.sin, norm_div, Complex.norm_two, norm_mul, Complex.norm_I, mul_one]
  linarith [norm_sub_le (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))]

private lemma cnorm2_le_add (k : CVec2) : cnorm2 k ≤ ‖k.1‖ + ‖k.2‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg k.1, norm_nonneg k.2]

/-! #### Uniform kinematic bounds near `(z, P) = (2m, 0)` -/

/-- The shifted invariant `(z² - |P|²)/4 - m²` is `O(ε)` near threshold. -/
private lemma shifted_invariant_norm_le (m ε : ℝ) (hm : 0 < m) (hε : 0 < ε) (hεm : ε ≤ m / 12)
    (z : ℂ) (hz : z ∈ Metric.ball ((2 * m : ℝ) : ℂ) ε) (P : Vec2)
    (hP : normSq2 P < ε * (4 * m + ε)) :
    ‖(z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4 - ((m ^ 2 : ℝ) : ℂ)‖ ≤ 3 * m * ε := by
  have hz' : ‖z - ((2 * m : ℝ) : ℂ)‖ < ε := by rwa [Metric.mem_ball, dist_eq_norm] at hz
  have h2m : ‖((4 * m : ℝ) : ℂ)‖ = 4 * m := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hplus : ‖z + ((2 * m : ℝ) : ℂ)‖ ≤ ε + 4 * m := by
    have hrw : z + ((2 * m : ℝ) : ℂ) = (z - ((2 * m : ℝ) : ℂ)) + ((4 * m : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hrw]
    linarith [norm_add_le (z - ((2 * m : ℝ) : ℂ)) ((4 * m : ℝ) : ℂ)]
  have hprod : ‖(z - ((2 * m : ℝ) : ℂ)) * (z + ((2 * m : ℝ) : ℂ))‖ ≤ ε * (ε + 4 * m) := by
    rw [norm_mul]
    exact mul_le_mul hz'.le hplus (norm_nonneg _) hε.le
  have hQ : ‖((normSq2 P : ℝ) : ℂ)‖ ≤ ε * (4 * m + ε) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (normSq2_nonneg_aux P)]
    exact hP.le
  have hrw : (z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4 - ((m ^ 2 : ℝ) : ℂ) =
      ((z - ((2 * m : ℝ) : ℂ)) * (z + ((2 * m : ℝ) : ℂ)) - ((normSq2 P : ℝ) : ℂ)) / 4 := by
    push_cast
    ring
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [hrw, norm_div, h4, div_le_iff₀ (by norm_num)]
  have htri := norm_sub_le ((z - ((2 * m : ℝ) : ℂ)) * (z + ((2 * m : ℝ) : ℂ)))
    ((normSq2 P : ℝ) : ℂ)
  nlinarith [mul_le_mul_of_nonneg_left hεm hε.le, mul_pos hm hε]

private lemma ball_re_ge (m ε : ℝ) (hm : 0 < m) (hεm : ε ≤ m / 12)
    (z : ℂ) (hz : z ∈ Metric.ball ((2 * m : ℝ) : ℂ) ε) : m ≤ z.re := by
  have hz' : ‖z - ((2 * m : ℝ) : ℂ)‖ < ε := by rwa [Metric.mem_ball, dist_eq_norm] at hz
  have hre := (Complex.abs_re_le_norm (z - ((2 * m : ℝ) : ℂ))).trans_lt hz'
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  linarith [(abs_lt.1 hre).1]

/-- The invariant `z² - |P|²` stays in the right half-plane near threshold. -/
private lemma invariant_re_ge (m ε : ℝ) (hm : 0 < m) (hε : 0 < ε) (hεm : ε ≤ m / 12)
    (z : ℂ) (hz : z ∈ Metric.ball ((2 * m : ℝ) : ℂ) ε) (P : Vec2)
    (hP : normSq2 P < ε * (4 * m + ε)) :
    m ^ 2 ≤ (z ^ 2 - ((normSq2 P : ℝ) : ℂ)).re := by
  have hre := (Complex.abs_re_le_norm _).trans (shifted_invariant_norm_le m ε hm hε hεm z hz P hP)
  have hrw : ((z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4 - ((m ^ 2 : ℝ) : ℂ)).re =
      (z ^ 2 - ((normSq2 P : ℝ) : ℂ)).re / 4 - m ^ 2 := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re]
  rw [hrw] at hre
  nlinarith [(abs_le.1 hre).1, mul_le_mul_of_nonneg_left hεm hm.le]

private lemma complexBoostW_norm_ge (m ε : ℝ) (hm : 0 < m) (hε : 0 < ε) (hεm : ε ≤ m / 12)
    (z : ℂ) (hz : z ∈ Metric.ball ((2 * m : ℝ) : ℂ) ε) (P : Vec2)
    (hP : normSq2 P < ε * (4 * m + ε)) :
    m ≤ ‖complexBoostW z P‖ ∧ m ≤ ‖z + complexBoostW z P‖ := by
  constructor
  · rw [complexBoostW, norm_cpow_half]
    exact Real.le_sqrt_of_sq_le
      ((invariant_re_ge m ε hm hε hεm z hz P hP).trans (Complex.re_le_norm _))
  · refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re]
    exact le_add_of_le_of_nonneg (ball_re_ge m ε hm hεm z hz) (cpow_half_re_nonneg _)

/-- Norm bound of one boosted component `rad * (e + coeff * p)`. -/
private lemma boost_component_norm_le (m C R : ℝ) (hm : 0 < m) (hC : 0 ≤ C)
    (rad d₁ d₂ e e₁ e₂ : ℂ) (p p₁ p₂ : ℝ)
    (hrad : ‖rad‖ ≤ R) (hd₁ : m ≤ ‖d₁‖) (hd₂ : m ≤ ‖d₂‖)
    (he : ‖e‖ ≤ C) (he₁ : ‖e₁‖ ≤ C) (he₂ : ‖e₂‖ ≤ C)
    (hp : |p| ≤ m) (hp₁ : |p₁| ≤ m) (hp₂ : |p₂| ≤ m) :
    ‖rad * (e + ((p₁ : ℂ) * e₁ + (p₂ : ℂ) * e₂) / (d₁ * d₂) * (p : ℂ))‖ ≤ R * (3 * C) := by
  have hnum : ‖(p₁ : ℂ) * e₁ + (p₂ : ℂ) * e₂‖ ≤ 2 * (m * C) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    linarith [mul_le_mul hp₁ he₁ (norm_nonneg _) hm.le,
      mul_le_mul hp₂ he₂ (norm_nonneg _) hm.le]
  have hden : m * m ≤ ‖d₁ * d₂‖ := by
    rw [norm_mul]
    exact mul_le_mul hd₁ hd₂ hm.le (norm_nonneg _)
  have hcoeff : ‖((p₁ : ℂ) * e₁ + (p₂ : ℂ) * e₂) / (d₁ * d₂) * (p : ℂ)‖ ≤ 2 * C := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
    calc ‖(p₁ : ℂ) * e₁ + (p₂ : ℂ) * e₂‖ / ‖d₁ * d₂‖ * |p|
        ≤ 2 * (m * C) / (m * m) * m := by gcongr
      _ = 2 * C := by field_simp
  rw [norm_mul]
  have hsum := (norm_add_le e (((p₁ : ℂ) * e₁ + (p₂ : ℂ) * e₂) / (d₁ * d₂) * (p : ℂ))).trans
    (add_le_add he hcoeff)
  exact mul_le_mul hrad (hsum.trans_eq (by ring)) (norm_nonneg _) ((norm_nonneg _).trans hrad)

/-- Both boosted momenta are bounded by `r₁` once `ε` is small. -/
private lemma complexBoost_cnorm2_le (m r₁ δ ε : ℝ) (hm : 0 < m) (hr₁ : 0 < r₁)
    (hε : 0 < ε) (hεm : ε ≤ m / 12)
    (hεr : 3 * m * ε ≤ (r₁ / (6 * Real.exp δ)) ^ 2)
    (z : ℂ) (hz : z ∈ Metric.ball ((2 * m : ℝ) : ℂ) ε) (P : Vec2)
    (hP : normSq2 P < ε * (4 * m + ε)) (w : ℂ) (hw : w ∈ complexStrip δ) :
    cnorm2 (complexBoostK m z P w) ≤ r₁ ∧ cnorm2 (complexBoostKUp m z P w) ≤ r₁ := by
  obtain ⟨hd₁, hd₂⟩ := complexBoostW_norm_ge m ε hm hε hεm z hz P hP
  have hexp : 0 < Real.exp δ := Real.exp_pos δ
  have hu := (shifted_invariant_norm_le m ε hm hε hεm z hz P hP).trans hεr
  have hsqrt : Real.sqrt ‖(z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4 - ((m ^ 2 : ℝ) : ℂ)‖ ≤
      r₁ / (6 * Real.exp δ) := Real.sqrt_le_iff.2 ⟨by positivity, hu⟩
  have hradUp : ‖((z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4 - ((m ^ 2 : ℝ) : ℂ)) ^
      ((1 / 2 : ℝ) : ℂ)‖ ≤ r₁ / (6 * Real.exp δ) := by rwa [norm_cpow_half]
  have hrad : ‖Complex.I * (((m ^ 2 : ℝ) : ℂ) - (z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4) ^
      ((1 / 2 : ℝ) : ℂ)‖ ≤ r₁ / (6 * Real.exp δ) := by
    rwa [norm_mul, Complex.norm_I, one_mul, norm_cpow_half, norm_sub_rev]
  have hQm : normSq2 P ≤ m ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hεm hε.le, mul_le_mul_of_nonneg_left hεm hm.le]
  have hp₁ : |P.1| ≤ m := abs_le_of_sq_le_sq ((sq_fst_le_normSq2 P).trans hQm) hm.le
  have hp₂ : |P.2| ≤ m := abs_le_of_sq_le_sq ((sq_snd_le_normSq2 P).trans hQm) hm.le
  have hcos := norm_cos_strip_le w δ hw
  have hsin := norm_sin_strip_le w δ hw
  have hhalf : r₁ / (6 * Real.exp δ) * (3 * Real.exp δ) = r₁ / 2 := by
    field_simp
    norm_num
  constructor
  · have h1 := boost_component_norm_le m _ _ hm hexp.le _ _ _ _ _ _ _ _ _
      hrad hd₁ hd₂ hcos hcos hsin hp₁ hp₁ hp₂
    have h2 := boost_component_norm_le m _ _ hm hexp.le _ _ _ _ _ _ _ _ _
      hrad hd₁ hd₂ hsin hcos hsin hp₂ hp₁ hp₂
    rw [hhalf] at h1 h2
    exact (cnorm2_le_add _).trans ((add_le_add h1 h2).trans_eq (by ring))
  · have h1 := boost_component_norm_le m _ _ hm hexp.le _ _ _ _ _ _ _ _ _
      hradUp hd₁ hd₂ hcos hcos hsin hp₁ hp₁ hp₂
    have h2 := boost_component_norm_le m _ _ hm hexp.le _ _ _ _ _ _ _ _ _
      hradUp hd₁ hd₂ hsin hcos hsin hp₂ hp₁ hp₂
    rw [hhalf] at h1 h2
    exact (cnorm2_le_add _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-! #### Holomorphy and measurability of the boosted components -/

private lemma boost_component_differentiableAt (rad : ℂ → ℂ) (z : ℂ) (P : Vec2) (e a b : ℂ)
    (hs : z ^ 2 - ((normSq2 P : ℝ) : ℂ) ∈ Complex.slitPlane)
    (hd₁ : complexBoostW z P ≠ 0) (hd₂ : z + complexBoostW z P ≠ 0)
    (hrad : DifferentiableAt ℂ rad z) :
    DifferentiableAt ℂ (fun ζ : ℂ =>
      rad ζ * (e + a / (complexBoostW ζ P * (ζ + complexBoostW ζ P)) * b)) z := by
  have hW : DifferentiableAt ℂ (fun ζ : ℂ => complexBoostW ζ P) z :=
    ((differentiableAt_id.pow 2).sub_const _).cpow_const hs
  exact hrad.mul ((((differentiableAt_const a).div (hW.mul (differentiableAt_id.add hW))
    (mul_ne_zero hd₁ hd₂)).mul_const b).const_add e)

private lemma complexBoostK_differentiableAt (m : ℝ) (z : ℂ) (P : Vec2) (w : ℂ)
    (hs : z ^ 2 - ((normSq2 P : ℝ) : ℂ) ∈ Complex.slitPlane)
    (hd₁ : complexBoostW z P ≠ 0) (hd₂ : z + complexBoostW z P ≠ 0)
    (hu : ((m ^ 2 : ℝ) : ℂ) - (z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4 ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun ζ => (complexBoostK m ζ P w).1) z ∧
      DifferentiableAt ℂ (fun ζ => (complexBoostK m ζ P w).2) z := by
  have hbase : DifferentiableAt ℂ (fun ζ : ℂ =>
      ((m ^ 2 : ℝ) : ℂ) - (ζ ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4) z :=
    (((differentiableAt_id.pow 2).sub_const _).div_const 4).const_sub _
  have hrad : DifferentiableAt ℂ (fun ζ : ℂ => Complex.I *
      (((m ^ 2 : ℝ) : ℂ) - (ζ ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4) ^ ((1 / 2 : ℝ) : ℂ)) z :=
    (hbase.cpow_const hu).const_mul _
  exact ⟨boost_component_differentiableAt _ z P _ _ _ hs hd₁ hd₂ hrad,
    boost_component_differentiableAt _ z P _ _ _ hs hd₁ hd₂ hrad⟩

private lemma complexBoostKUp_differentiableAt (m : ℝ) (z : ℂ) (P : Vec2) (w : ℂ)
    (hs : z ^ 2 - ((normSq2 P : ℝ) : ℂ) ∈ Complex.slitPlane)
    (hd₁ : complexBoostW z P ≠ 0) (hd₂ : z + complexBoostW z P ≠ 0)
    (hu : (z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4 - ((m ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun ζ => (complexBoostKUp m ζ P w).1) z ∧
      DifferentiableAt ℂ (fun ζ => (complexBoostKUp m ζ P w).2) z := by
  have hbase : DifferentiableAt ℂ (fun ζ : ℂ =>
      (ζ ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4 - ((m ^ 2 : ℝ) : ℂ)) z :=
    (((differentiableAt_id.pow 2).sub_const _).div_const 4).sub_const _
  have hrad : DifferentiableAt ℂ (fun ζ : ℂ =>
      ((ζ ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4 - ((m ^ 2 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)) z :=
    hbase.cpow_const hu
  exact ⟨boost_component_differentiableAt _ z P _ _ _ hs hd₁ hd₂ hrad,
    boost_component_differentiableAt _ z P _ _ _ hs hd₁ hd₂ hrad⟩

private lemma complexBoostKUp_differentiable_angle (m : ℝ) (z : ℂ) (P : Vec2) :
    Differentiable ℂ (fun w => (complexBoostKUp m z P w).1) ∧
      Differentiable ℂ (fun w => (complexBoostKUp m z P w).2) := by
  have hcos : Differentiable ℂ Complex.cos := Complex.differentiable_cos
  have hsin : Differentiable ℂ Complex.sin := Complex.differentiable_sin
  have hcoeff : Differentiable ℂ (fun w : ℂ =>
      (((P.1 : ℝ) : ℂ) * Complex.cos w + ((P.2 : ℝ) : ℂ) * Complex.sin w) /
        (complexBoostW z P * (z + complexBoostW z P))) :=
    ((hcos.const_mul _).add (hsin.const_mul _)).div_const _
  exact ⟨(hcos.add (hcoeff.mul_const _)).const_mul _, (hsin.add (hcoeff.mul_const _)).const_mul _⟩

private lemma invariant_measurable :
    Measurable (fun p : ℂ × Vec2 => p.1 ^ 2 - ((normSq2 p.2 : ℝ) : ℂ)) := by
  unfold normSq2 dot2
  fun_prop

private lemma boost_measurable (rad : ℂ × Vec2 → ℂ) (hrad : Measurable rad) (e₁ e₂ : ℂ) :
    Measurable (fun p : ℂ × Vec2 =>
      ((rad p * (e₁ + (((p.2.1 : ℝ) : ℂ) * e₁ + ((p.2.2 : ℝ) : ℂ) * e₂) /
          (complexBoostW p.1 p.2 * (p.1 + complexBoostW p.1 p.2)) * (p.2.1 : ℂ)),
        rad p * (e₂ + (((p.2.1 : ℝ) : ℂ) * e₁ + ((p.2.2 : ℝ) : ℂ) * e₂) /
          (complexBoostW p.1 p.2 * (p.1 + complexBoostW p.1 p.2)) * (p.2.2 : ℂ))) : CVec2)) := by
  have hW : Measurable (fun p : ℂ × Vec2 => complexBoostW p.1 p.2) :=
    invariant_measurable.pow_const _
  fun_prop

/-- On the slit disk the radicand `m² - (z² - |P|²)/4` avoids the negative real axis. -/
private lemma slitDisk_radicand_mem_slitPlane (m ε : ℝ) (hm : 0 < m) (hεm : ε ≤ m / 12)
    (z : ℂ) (hz : z ∈ slitDisk (2 * m) ε) (P : Vec2) :
    ((m ^ 2 : ℝ) : ℂ) - (z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4 ∈ Complex.slitPlane := by
  have hre : m ≤ z.re := ball_re_ge m ε hm hεm z hz.1
  have hure : (((m ^ 2 : ℝ) : ℂ) - (z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4).re =
      m ^ 2 - (z.re ^ 2 - z.im ^ 2 - normSq2 P) / 4 := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re, sq, Complex.mul_re]
  have huim : (((m ^ 2 : ℝ) : ℂ) - (z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4).im =
      -(z.re * z.im / 2) := by
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.div_ofNat_im, sq, Complex.mul_im]
    ring
  rw [Complex.mem_slitPlane_iff, hure, huim]
  by_cases him : z.im = 0
  · left
    have hlt : z.re < 2 * m := not_le.1 fun hge => hz.2 ⟨him, hge⟩
    rw [him]
    nlinarith [normSq2_nonneg_aux P]
  · right
    have hz0 : z.re ≠ 0 := (hm.trans_le hre).ne'
    exact neg_ne_zero.2 (div_ne_zero (mul_ne_zero hz0 him) two_ne_zero)

/-- Near a compact set of physical energies `x ≥ a`, the shifted invariant has positive real
part, uniformly for `|P|² < q`. -/
private lemma upper_radicand_re_pos (m a q r : ℝ) (ha : 0 < a)
    (hr : 2 * a * r ≤ a ^ 2 - 4 * m ^ 2 - q) (hq : 0 ≤ q)
    (x : ℝ) (hx : a ≤ x) (z : ℂ) (hz : z ∈ Metric.ball (x : ℂ) r) (P : Vec2)
    (hP : normSq2 P < q) :
    0 < ((z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4 - ((m ^ 2 : ℝ) : ℂ)).re := by
  have hz' : ‖z - (x : ℂ)‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hz
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hz'
  have hre := (Complex.abs_re_le_norm (z - (x : ℂ))).trans_lt hz'
  have him := (Complex.abs_im_le_norm (z - (x : ℂ))).trans_lt hz'
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at him
  have hure : ((z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4 - ((m ^ 2 : ℝ) : ℂ)).re =
      (z.re ^ 2 - z.im ^ 2 - normSq2 P) / 4 - m ^ 2 := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re, sq, Complex.mul_re]
  have h2r : 2 * r ≤ a := by
    refine le_of_mul_le_mul_left ?_ ha
    nlinarith [sq_nonneg m]
  have him2 : z.im ^ 2 ≤ r ^ 2 := sq_le_sq' (abs_lt.1 him).1.le (abs_lt.1 him).2.le
  have hre2 : (x - r) ^ 2 ≤ z.re ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [(abs_lt.1 hre).1]) 2
  have hmono : a * (a - 2 * r) ≤ x * (x - 2 * r) :=
    mul_le_mul hx (by linarith) (by linarith) (by linarith)
  rw [hure]
  nlinarith

private lemma complexBoostK_eq_up_of_im_pos (m : ℝ) (z : ℂ) (P : Vec2) (w : ℂ)
    (hre : 0 < z.re) (him : 0 < z.im) :
    complexBoostK m z P w = complexBoostKUp m z P w := by
  have huim : ((z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4 - ((m ^ 2 : ℝ) : ℂ)).im =
      z.re * z.im / 2 := by
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.div_ofNat_im, sq, Complex.mul_im]
    ring
  have hrad := I_mul_neg_cpow_half ((z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4 - ((m ^ 2 : ℝ) : ℂ))
    (by rw [huim]; positivity)
  rw [neg_sub] at hrad
  simp only [complexBoostK, complexBoostKUp, hrad]

private lemma normSq2_lt_of_mem_ball2 (P : Vec2) (r : ℝ) (hr : 0 < r) (hP : P ∈ ball2 r) :
    normSq2 P < r ^ 2 :=
  (Real.sqrt_lt' hr).1 hP

/-- On the subthreshold real axis `0 < x < 2m` with `|P| < x` and real angle `θ`,
`complexBoostK m (x : ℂ) P (θ : ℂ)` agrees identically with `boostKSub m x P (thetaToUnit θ).1`. -/
theorem sec6_complexBoostK_subthreshold_eq
    (m x : ℝ) (P : Vec2) (θ : ℝ)
    (hm : 0 < m) (hx0 : 0 < x) (hx2m : x < 2 * m) (hP : norm2 P < x) :
    complexBoostK m (x : ℂ) P (θ : ℂ) = boostKSub m x P (thetaToUnit θ).1 := by
  have hs : 0 < x ^ 2 - normSq2 P := by
    have hlt := (Real.sqrt_lt' hx0).1 hP
    linarith
  have hu : 0 ≤ m ^ 2 - (x ^ 2 - normSq2 P) / 4 := by
    nlinarith [normSq2_nonneg_aux P]
  have hW : complexBoostW (x : ℂ) P = ((Real.sqrt (x ^ 2 - normSq2 P) : ℝ) : ℂ) := by
    rw [← cpow_half_ofReal _ hs.le, complexBoostW]
    push_cast
    rfl
  have hrad : (((m ^ 2 : ℝ) : ℂ) - ((x : ℂ) ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4) ^
      ((1 / 2 : ℝ) : ℂ) = ((Real.sqrt (m ^ 2 - (x ^ 2 - normSq2 P) / 4) : ℝ) : ℂ) := by
    rw [← cpow_half_ofReal _ hu]
    push_cast
    rfl
  have _ := hm
  simp only [complexBoostK, boostKSub, thetaToUnit, dot2, hW, hrad, Real.sq_sqrt hs.le]
  push_cast
  rfl

/-- Analyticity, measurability, polydisk containment, and upper-branch agreement of `complexBoostK`
and `complexBoostKUp`:
for any `m > 0`, `r₁ > 0`, and angular strip half-width `δ > 0`, there exists `eps_max ∈ (0, m / 2]`
such that:
1. For every `w : ℂ`, `p ↦ complexBoostK m p.1 p.2 w` and `p ↦ complexBoostKUp m p.1 p.2 w` are
   jointly measurable on `ℂ × Vec2`;
2. On `slitDisk (2m) eps_max`, for every `P ∈ ball2 (Real.sqrt (eps_max * (4 * m + eps_max)))` and
   every `w ∈ complexStrip δ`, `complexBoostK m z P w` is holomorphic in `z` and satisfies
   `cnorm2 (complexBoostK m z P w) ≤ r₁`;
3. For every physical patch `(I₀, rP₀)` with `IsPhysicalPatch m eps_max I₀ rP₀`, every compact
   `K_E ⊆ I₀`, and every `rP₁ ∈ Set.Ioo 0 rP₀`, there exists `r_z > 0` such that on the open
   complex neighborhood `U_z := ⋃ x ∈ K_E, Metric.ball (x : ℂ) r_z`:
   (a) `U_z ⊆ Metric.ball ((2 * m : ℝ) : ℂ) eps_max`;
   (b) `complexBoostKUp m z P w` is holomorphic in `z ∈ U_z` and in `w ∈ complexStrip δ`, with
       `cnorm2 (complexBoostKUp m z P w) ≤ r₁` throughout `U_z × ball2 rP₁ × complexStrip δ`;
   (c) whenever `z ∈ U_z`, `0 < z.im`, `P ∈ ball2 rP₁`, and `w ∈ complexStrip δ`,
       `complexBoostK m z P w = complexBoostKUp m z P w`. -/
theorem sec6_complexBoost_slit_and_upper_branch
    (m r₁ δ : ℝ) (hm : 0 < m) (hr₁ : 0 < r₁) (hδ : 0 < δ) :
    ∃ eps_max : ℝ, 0 < eps_max ∧ eps_max ≤ m / 2 ∧
      (∀ w : ℂ, Measurable (fun p : ℂ × Vec2 => complexBoostK m p.1 p.2 w)) ∧
      (∀ w : ℂ, Measurable (fun p : ℂ × Vec2 => complexBoostKUp m p.1 p.2 w)) ∧
      (∀ P ∈ ball2 (Real.sqrt (eps_max * (4 * m + eps_max))), ∀ w ∈ complexStrip δ,
        DifferentiableOn ℂ (fun z => (complexBoostK m z P w).1) (slitDisk (2 * m) eps_max) ∧
        DifferentiableOn ℂ (fun z => (complexBoostK m z P w).2) (slitDisk (2 * m) eps_max) ∧
        ∀ z ∈ slitDisk (2 * m) eps_max, cnorm2 (complexBoostK m z P w) ≤ r₁) ∧
      (∀ (I₀ : Set ℝ) (rP₀ : ℝ), IsPhysicalPatch m eps_max I₀ rP₀ →
        ∀ (K_E : Set ℝ), IsCompact K_E → K_E ⊆ I₀ →
        ∀ rP₁ : ℝ, 0 < rP₁ → rP₁ < rP₀ →
          ∃ r_z : ℝ, 0 < r_z ∧
            let U_z : Set ℂ := ⋃ x ∈ K_E, Metric.ball (x : ℂ) r_z
            U_z ⊆ Metric.ball ((2 * m : ℝ) : ℂ) eps_max ∧
            (∀ P ∈ ball2 rP₁, ∀ w ∈ complexStrip δ,
              DifferentiableOn ℂ (fun z => (complexBoostKUp m z P w).1) U_z ∧
              DifferentiableOn ℂ (fun z => (complexBoostKUp m z P w).2) U_z) ∧
            (∀ z ∈ U_z, ∀ P ∈ ball2 rP₁,
              DifferentiableOn ℂ (fun w => (complexBoostKUp m z P w).1) (complexStrip δ) ∧
              DifferentiableOn ℂ (fun w => (complexBoostKUp m z P w).2) (complexStrip δ)) ∧
            (∀ z ∈ U_z, ∀ P ∈ ball2 rP₁, ∀ w ∈ complexStrip δ,
              cnorm2 (complexBoostKUp m z P w) ≤ r₁) ∧
            (∀ z ∈ U_z, ∀ P ∈ ball2 rP₁, ∀ w ∈ complexStrip δ,
              0 < z.im → complexBoostK m z P w = complexBoostKUp m z P w)) := by
  have hexp : 0 < Real.exp δ := Real.exp_pos δ
  have _ := hδ
  obtain ⟨ε, hε, hεm, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ m / 12 ∧
      3 * m * ε ≤ (r₁ / (6 * Real.exp δ)) ^ 2 := by
    refine ⟨min (m / 12) ((r₁ / (6 * Real.exp δ)) ^ 2 / (3 * m)), by positivity,
      min_le_left _ _, ?_⟩
    have hle := min_le_right (m / 12) ((r₁ / (6 * Real.exp δ)) ^ 2 / (3 * m))
    rw [le_div_iff₀ (by positivity)] at hle
    linarith
  have hρ : 0 < ε * (4 * m + ε) := by positivity
  have hslit : ∀ z ∈ Metric.ball ((2 * m : ℝ) : ℂ) ε, ∀ P : Vec2,
      normSq2 P < ε * (4 * m + ε) → z ^ 2 - ((normSq2 P : ℝ) : ℂ) ∈ Complex.slitPlane ∧
        complexBoostW z P ≠ 0 ∧ z + complexBoostW z P ≠ 0 := by
    intro z hz P hP
    obtain ⟨hd₁, hd₂⟩ := complexBoostW_norm_ge m ε hm hε hεm z hz P hP
    exact ⟨Complex.mem_slitPlane_iff.2 (Or.inl
      ((pow_pos hm 2).trans_le (invariant_re_ge m ε hm hε hεm z hz P hP))),
      norm_pos_iff.1 (hm.trans_le hd₁), norm_pos_iff.1 (hm.trans_le hd₂)⟩
  refine ⟨ε, hε, by linarith, ?_, ?_, ?_, ?_⟩
  · intro w
    exact boost_measurable _
      ((((invariant_measurable.div_const 4).const_sub _).pow_const _).const_mul _) _ _
  · intro w
    exact boost_measurable _
      (((invariant_measurable.div_const 4).sub_const _).pow_const _) _ _
  · intro P hP w hw
    have hQ : normSq2 P < ε * (4 * m + ε) := by
      have hlt := normSq2_lt_of_mem_ball2 P _ (Real.sqrt_pos.2 hρ) hP
      rwa [Real.sq_sqrt hρ.le] at hlt
    have hdiff : ∀ z ∈ slitDisk (2 * m) ε,
        DifferentiableAt ℂ (fun ζ => (complexBoostK m ζ P w).1) z ∧
          DifferentiableAt ℂ (fun ζ => (complexBoostK m ζ P w).2) z := by
      intro z hz
      obtain ⟨hs, hd₁, hd₂⟩ := hslit z hz.1 P hQ
      exact complexBoostK_differentiableAt m z P w hs hd₁ hd₂
        (slitDisk_radicand_mem_slitPlane m ε hm hεm z hz P)
    exact ⟨fun z hz => (hdiff z hz).1.differentiableWithinAt,
      fun z hz => (hdiff z hz).2.differentiableWithinAt,
      fun z hz => (complexBoost_cnorm2_le m r₁ δ ε hm hr₁ hε hεm hεr z hz.1 P hQ w hw).1⟩
  · rintro I₀ rP₀ ⟨-, -, hI₀, hrP₀, hphys⟩ K_E hK hKI rP₁ hrP₁ hrP₁₀
    rcases K_E.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp [differentiableOn_empty]⟩
    obtain ⟨a, haK, ha⟩ := hK.exists_isLeast hne
    obtain ⟨b, hbK, hb⟩ := hK.exists_isGreatest hne
    have ha2 : 2 * m < a := (hI₀ (hKI haK)).1
    have hb2 : b < 2 * m + ε := (hI₀ (hKI hbK)).2
    have hab : a ≤ b := ha hbK
    have ha0 : 0 < a := by linarith
    have hgap : 0 < a ^ 2 - 4 * m ^ 2 - rP₁ ^ 2 := by
      have hval : normSq2 ((rP₁, 0) : Vec2) = rP₁ ^ 2 := by
        simp only [normSq2, dot2]
        ring
      have hmem : ((rP₁, 0) : Vec2) ∈ ball2 rP₀ := by
        change Real.sqrt (normSq2 ((rP₁, 0) : Vec2)) < rP₀
        rwa [hval, Real.sqrt_sq hrP₁.le]
      have hlt := hphys a (hKI haK) _ hmem
      rw [hval] at hlt
      linarith
    obtain ⟨r, hr, hrb, hra⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 2 * m + ε - b ∧
        2 * a * r ≤ a ^ 2 - 4 * m ^ 2 - rP₁ ^ 2 := by
      refine ⟨min (2 * m + ε - b) ((a ^ 2 - 4 * m ^ 2 - rP₁ ^ 2) / (2 * a)),
        lt_min (by linarith) (by positivity), min_le_left _ _, ?_⟩
      have hle := min_le_right (2 * m + ε - b) ((a ^ 2 - 4 * m ^ 2 - rP₁ ^ 2) / (2 * a))
      rw [le_div_iff₀ (by positivity)] at hle
      linarith
    have hQ : ∀ P ∈ ball2 rP₁, normSq2 P < rP₁ ^ 2 := fun P hP =>
      normSq2_lt_of_mem_ball2 P rP₁ hrP₁ hP
    have hQε : ∀ P ∈ ball2 rP₁, normSq2 P < ε * (4 * m + ε) := by
      intro P hP
      nlinarith [hQ P hP]
    have hU : ∀ z ∈ ⋃ x ∈ K_E, Metric.ball (x : ℂ) r,
        z ∈ Metric.ball ((2 * m : ℝ) : ℂ) ε ∧ ∀ P ∈ ball2 rP₁,
          0 < ((z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4 - ((m ^ 2 : ℝ) : ℂ)).re := by
      intro z hz
      simp only [Set.mem_iUnion, exists_prop] at hz
      obtain ⟨x, hxK, hzx⟩ := hz
      refine ⟨?_, fun P hP => upper_radicand_re_pos m a (rP₁ ^ 2) r ha0 hra (sq_nonneg _) x
        (ha hxK) z hzx P (hQ P hP)⟩
      have hdist : dist (x : ℂ) ((2 * m : ℝ) : ℂ) = x - 2 * m := by
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg]
        linarith [ha hxK]
      rw [Metric.mem_ball] at hzx ⊢
      linarith [dist_triangle z (x : ℂ) ((2 * m : ℝ) : ℂ), hb hxK]
    have hdiff : ∀ z ∈ ⋃ x ∈ K_E, Metric.ball (x : ℂ) r, ∀ P ∈ ball2 rP₁, ∀ w : ℂ,
        DifferentiableAt ℂ (fun ζ => (complexBoostKUp m ζ P w).1) z ∧
          DifferentiableAt ℂ (fun ζ => (complexBoostKUp m ζ P w).2) z := by
      intro z hz P hP w
      obtain ⟨hs, hd₁, hd₂⟩ := hslit z (hU z hz).1 P (hQε P hP)
      exact complexBoostKUp_differentiableAt m z P w hs hd₁ hd₂
        (Complex.mem_slitPlane_iff.2 (Or.inl ((hU z hz).2 P hP)))
    refine ⟨r, hr, fun z hz => (hU z hz).1, ?_, ?_, ?_, ?_⟩
    · exact fun P hP w _ => ⟨fun z hz => (hdiff z hz P hP w).1.differentiableWithinAt,
        fun z hz => (hdiff z hz P hP w).2.differentiableWithinAt⟩
    · exact fun z _ P _ => ⟨(complexBoostKUp_differentiable_angle m z P).1.differentiableOn,
        (complexBoostKUp_differentiable_angle m z P).2.differentiableOn⟩
    · exact fun z hz P hP w hw => (complexBoost_cnorm2_le m r₁ δ ε hm hr₁ hε hεm hεr z
        (hU z hz).1 P (hQε P hP) w hw).2
    · exact fun z hz P _ w _ him => complexBoostK_eq_up_of_im_pos m z P w
        (hm.trans_le (ball_re_ge m ε hm hεm z (hU z hz).1)) him

end
end IsingNontrivialScattering
