-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec6OnShellConvergence
import IsingNontrivialScattering.Proofs.Sec3PairCoordsChange
import IsingNontrivialScattering.Proofs.Sec4FourCurrent
import IsingNontrivialScattering.Proofs.Sec5PairSpectralJoin
import IsingNontrivialScattering.Proofs.Sec6ClearedInversion
import IsingNontrivialScattering.Proofs.Sec6ComplexBoost
import IsingNontrivialScattering.Proofs.Sec6DoubleIntegral
import IsingNontrivialScattering.Proofs.Sec6KernelIntegral
import IsingNontrivialScattering.Proofs.Sec6LSZFromFixedDisk
import IsingNontrivialScattering.Proofs.Sec6PsiTransformA
import IsingNontrivialScattering.Proofs.Sec6PsiTransformB
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open MeasureTheory Filter Topology

/-! ### Section 6.1: Absolute convergence of the integrals in Lemma 6.1

In Lean the integral of a function that is not integrable is `0`. This file proves that the integrals in the definitions of
`fixedDiskCT`, `JVal`, `FVal`, `ADensity`, `ATest`, `FTest` and `lszDoubleATestBoosted` converge absolutely on the domains where
Lemma 6.1 and Proposition 6.3 use them. The integral of Eq. (6.3) is in `Sec6OnShellConvergence`.

1. `Uj_dens` has an exponential envelope in all nine variables (`sec6_Uj_pointwise_decay`). It gives the integrals over `X`
   and over `(T, y, y')`, and the bound `|JVal| ≤ K exp (-c (|u| + |v|))` with `K` independent of `P`.
2. `Upsi_dens` is a smeared version of the integrable density `D_dens`. Tonelli's theorem and one shear of the variables give
   the integral over `X` at every point.
3. The kernel `L_z` grows at most like `exp (ε |r|)` near threshold, and it is bounded for real `0 < z < 2m` and real momenta.
   Together with 1 this gives the integral over `(u, v)`, and the integral over `P` of the tested identity.
4. In `ATest` and `FTest` the total variations of `R_J` and `ν_J` decrease exponentially in `|u| + |v|`, and the kernels grow
   more slowly. This gives integrability for the product measures.
5. In the boosted integrals `k` and `k'` depend on `P`. Cauchy's formula in the four components of `(k, k')` bounds the
   densities at small `(k, k')` by an integral over a fixed torus, so the total variation bound stays true. -/

/-! #### Part 1: Elementary estimates -/

private lemma s6a_norm2_nonneg (y : Vec2) : 0 ≤ norm2 y := Real.sqrt_nonneg _

private lemma s6a_integrable_exp_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : ℝ => Real.exp (-α * |x|)) := by
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-α * |x|)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).congr_fun
      (fun x hx => by dsimp only; rw [abs_of_pos hx]) measurableSet_Ioi
  have hIio : IntegrableOn (fun x : ℝ => Real.exp (-α * |x|)) (Set.Iio (0 : ℝ)) := by
    have hneg := hIoi.comp_neg
    rw [show -Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) by ext x; simp] at hneg
    exact hneg.congr_fun (fun x _ => by simp [abs_neg]) measurableSet_Iio
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact (hIio.congr_set_ae Iio_ae_eq_Iic.symm).union hIoi

private lemma s6a_abs_le_norm2 (y : Vec2) : |y.1| ≤ norm2 y ∧ |y.2| ≤ norm2 y := by
  unfold norm2 normSq2 dot2
  constructor <;> rw [← Real.sqrt_sq_eq_abs] <;> exact Real.sqrt_le_sqrt (by nlinarith)

private lemma s6a_integrable_exp_norm2 {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : Vec2 => Real.exp (-α * norm2 y)) := by
  have h1 := s6a_integrable_exp_abs (half_pos hα)
  refine (h1.mul_prod h1).mono'
    (Continuous.aestronglyMeasurable (by unfold norm2 normSq2 dot2; fun_prop)) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [(s6a_abs_le_norm2 y).1, (s6a_abs_le_norm2 y).2]

private lemma s6a_abs_re_phase_le (k : CVec2) (y : Vec2) :
    |(Complex.I * cdot2 k (ofRealVec2 y)).re| ≤ imNorm2 k * norm2 y := by
  have hre : (Complex.I * cdot2 k (ofRealVec2 y)).re = -(k.1.im * y.1 + k.2.im * y.2) := by
    unfold cdot2 ofRealVec2; simp [Complex.mul_re, Complex.add_re]
  have hcs : (-(k.1.im * y.1 + k.2.im * y.2)) ^ 2 ≤ normSq2 (k.1.im, k.2.im) * normSq2 y := by
    unfold normSq2 dot2; nlinarith [sq_nonneg (k.1.im * y.2 - k.2.im * y.1)]
  rw [hre]
  unfold imNorm2 norm2
  rw [← Real.sqrt_mul (by unfold normSq2 dot2; nlinarith), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

private lemma s6a_imNorm2_le_cnorm2 (k : CVec2) : imNorm2 k ≤ cnorm2 k := by
  unfold imNorm2 norm2 normSq2 dot2 cnorm2
  refine Real.sqrt_le_sqrt ?_
  simp only [Complex.normSq_apply]
  nlinarith [mul_self_nonneg k.1.re, mul_self_nonneg k.2.re]

private lemma s6a_imNorm2_ofReal (k : Vec2) : imNorm2 (ofRealVec2 k) = 0 := by
  simp [imNorm2, ofRealVec2, norm2, normSq2, dot2]

private lemma s6a_cnorm2_ofReal (k : Vec2) : cnorm2 (ofRealVec2 k) = norm2 k := by
  simp [cnorm2, ofRealVec2, norm2, normSq2, dot2, Complex.normSq_ofReal]

private lemma s6a_measurableSet_ball2 (r : ℝ) : MeasurableSet (ball2 r) :=
  (isOpen_lt (by unfold norm2 normSq2 dot2; fun_prop) continuous_const).measurableSet

private lemma s6a_volume_ball2_lt_top (r : ℝ) : volume (ball2 r) < ⊤ := by
  refine (measure_mono (fun P (hP : norm2 P < r) => ?_)).trans_lt
    ((isCompact_Icc (a := -r) (b := r)).prod (isCompact_Icc (a := -r) (b := r))).measure_lt_top
  exact ⟨abs_le.mp ((s6a_abs_le_norm2 P).1.trans hP.le), abs_le.mp ((s6a_abs_le_norm2 P).2.trans hP.le)⟩

/-! #### Part 2: The integral over `X`, and the integral over `(T, y, y')` in `JVal` -/

/-- The integral over `X` in `fixedDiskCT Uj_dens T P s y s' y'` converges absolutely, for all arguments. -/
theorem sec6_X_integral_converges_Uj (S : FixedDiskSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (TF : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) (T : ℝ) (P : Vec2) (s : ℝ) (y : Vec2) (s' : ℝ) (y' : Vec2) :
    Integrable (fun X : Vec2 => Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) *
      (S.fourCurrent.Uj_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y'))) : ℂ)) volume := by
  obtain ⟨c, -, hdecay⟩ := sec6_Uj_pointwise_decay S E TF SL PS
  obtain ⟨K, κ, -, hκ, hU⟩ := hdecay 1 one_pos
  have hm : Measurable (fun X : Vec2 => pairCoordsDiffFun ((T, s, s'), (X, y, y'))) := by
    unfold pairCoordsDiffFun pairCoords sub3; dsimp only; fun_prop
  refine ((s6a_integrable_exp_norm2 hκ).const_mul (K * Real.exp (-(2 * S.m - 1) * max T 0 -
    c * max (-T) 0 - c * (|s| + |s'| + norm2 y + norm2 y')))).mono'
    (Measurable.aestronglyMeasurable (Measurable.mul (by unfold dot2; fun_prop)
      (Complex.measurable_ofReal.comp ((fourCurrent_Uj_measurable S.fourCurrent).comp hm))))
    (Eventually.of_forall fun X => ?_)
  have hre : (-Complex.I * ((dot2 P X : ℝ) : ℂ)).re = 0 := by simp
  rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (hU T s s' X y y').trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The phase times `Uj_dens` has one exponential envelope in all nine variables. The rate `c` in
`u, v, y, y'` is fixed, and the constants depend on `z` only through an upper bound `a < 2m` of `z.re`. -/
private lemma s6a_envelope (S : FixedDiskSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (TF : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, a < 2 * S.m → ∃ K μ κ : ℝ, 0 < K ∧ 0 < μ ∧ 0 < κ ∧
      ∀ (z : ℂ) (k k' : CVec2), -c ≤ z.re → z.re ≤ a → imNorm2 k ≤ c → imNorm2 k' ≤ c →
        ∀ (t u v : ℝ) (X y y' : Vec2),
          ‖Complex.exp (z * (t : ℂ) + Complex.I * cdot2 k (ofRealVec2 y) -
              Complex.I * cdot2 k' (ofRealVec2 y'))‖ *
            |S.fourCurrent.Uj_dens (pairCoordsDiffFun ((t, u, v), (X, y, y')))| ≤
          K * (Real.exp (-c * |u|) * Real.exp (-c * |v|)) *
            (Real.exp (-μ * |t|) * (Real.exp (-c * norm2 y) * Real.exp (-c * norm2 y'))) *
              Real.exp (-κ * norm2 X) := by
  obtain ⟨c₀, hc₀, hdecay⟩ := sec6_Uj_pointwise_decay S E TF SL PS
  refine ⟨c₀ / 2, half_pos hc₀, fun a ha => ?_⟩
  set η : ℝ := (2 * S.m - a) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨K, κ, hK, hκ, hU⟩ := hdecay η hη0
  refine ⟨K, min η (c₀ / 2), κ, hK, lt_min hη0 (half_pos hc₀), hκ,
    fun z k k' hz0 hza hk hk' t u v X y y' => ?_⟩
  have hre : (z * (t : ℂ) + Complex.I * cdot2 k (ofRealVec2 y) -
      Complex.I * cdot2 k' (ofRealVec2 y')).re = z.re * t + (Complex.I * cdot2 k (ofRealVec2 y)).re -
        (Complex.I * cdot2 k' (ofRealVec2 y')).re := by
    rw [Complex.sub_re, Complex.add_re, Complex.re_mul_ofReal]
  have hy := s6a_norm2_nonneg y
  have hy' := s6a_norm2_nonneg y'
  have e3 : (Complex.I * cdot2 k (ofRealVec2 y)).re ≤ c₀ / 2 * norm2 y :=
    (le_abs_self _).trans ((s6a_abs_re_phase_le k y).trans (mul_le_mul_of_nonneg_right hk hy))
  have e4 : -(Complex.I * cdot2 k' (ofRealVec2 y')).re ≤ c₀ / 2 * norm2 y' :=
    (neg_le_abs _).trans ((s6a_abs_re_phase_le k' y').trans (mul_le_mul_of_nonneg_right hk' hy'))
  have e5 : z.re * t - (2 * S.m - η) * max t 0 - c₀ * max (-t) 0 ≤ -(min η (c₀ / 2)) * |t| := by
    rcases le_or_gt 0 t with ht | ht
    · rw [max_eq_left ht, max_eq_right (by linarith : -t ≤ 0), abs_of_nonneg ht]
      have h1 := mul_le_mul_of_nonneg_right (min_le_left η (c₀ / 2)) ht
      have h2 : z.re * t ≤ (2 * S.m - 2 * η) * t :=
        mul_le_mul_of_nonneg_right (by rw [hη]; linarith) ht
      linarith
    · rw [max_eq_right ht.le, max_eq_left (by linarith), abs_of_neg ht]
      have h1 := mul_le_mul_of_nonneg_right (min_le_right η (c₀ / 2)) (show 0 ≤ -t by linarith)
      have h2 := mul_le_mul_of_nonneg_right hz0 (show 0 ≤ -t by linarith)
      linarith
  have hu := mul_nonneg hc₀.le (abs_nonneg u)
  have hv := mul_nonneg hc₀.le (abs_nonneg v)
  rw [Complex.norm_exp, hre]
  calc _ ≤ Real.exp (z.re * t + (Complex.I * cdot2 k (ofRealVec2 y)).re -
          (Complex.I * cdot2 k' (ofRealVec2 y')).re) *
        (K * Real.exp (-(2 * S.m - η) * max t 0 - c₀ * max (-t) 0 -
          c₀ * (|u| + |v| + norm2 y + norm2 y') - κ * norm2 X)) :=
        mul_le_mul_of_nonneg_left (hU t u v X y y') (Real.exp_pos _).le
    _ = K * Real.exp ((z.re * t + (Complex.I * cdot2 k (ofRealVec2 y)).re -
          (Complex.I * cdot2 k' (ofRealVec2 y')).re) + (-(2 * S.m - η) * max t 0 - c₀ * max (-t) 0 -
          c₀ * (|u| + |v| + norm2 y + norm2 y') - κ * norm2 X)) := by rw [Real.exp_add]; ring
    _ ≤ K * Real.exp ((-(c₀ / 2) * |u| + -(c₀ / 2) * |v|) + (-(min η (c₀ / 2)) * |t| +
          (-(c₀ / 2) * norm2 y + -(c₀ / 2) * norm2 y')) + -κ * norm2 X) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK.le
    _ = _ := by simp only [Real.exp_add]; ring

/-- The integrand of `JVal` has an exponential envelope, uniform in `P`. -/
private lemma s6a_JVal_envelope (S : FixedDiskSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (TF : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, a < 2 * S.m → ∃ K μ : ℝ, 0 < K ∧ 0 < μ ∧
      ∀ (z : ℂ) (k k' : CVec2), -c ≤ z.re → z.re ≤ a → imNorm2 k ≤ c → imNorm2 k' ≤ c →
        ∀ (P : Vec2) (u v : ℝ) (p : ℝ × Vec2 × Vec2),
          ‖Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
              Complex.I * cdot2 k' (ofRealVec2 p.2.2)) * S.c_T p.1 P u p.2.1 v p.2.2‖ ≤
          K * (Real.exp (-c * |u|) * Real.exp (-c * |v|)) *
            (Real.exp (-μ * |p.1|) * (Real.exp (-c * norm2 p.2.1) * Real.exp (-c * norm2 p.2.2))) := by
  obtain ⟨c, hc, henv⟩ := s6a_envelope S E TF SL PS
  refine ⟨c, hc, fun a ha => ?_⟩
  obtain ⟨K, μ, κ, hK, hμ, hκ, hU⟩ := henv a ha
  have hI := s6a_integrable_exp_norm2 hκ
  have hI0 : 0 ≤ ∫ X : Vec2, Real.exp (-κ * norm2 X) := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨K * ((∫ X : Vec2, Real.exp (-κ * norm2 X)) + 1), μ, by positivity, hμ,
    fun z k k' hz0 hza hk hk' P u v p => ?_⟩
  obtain ⟨t, y, y'⟩ := p
  dsimp only
  unfold FixedDiskSystem.c_T fixedDiskCT
  rw [← integral_const_mul]
  refine (norm_integral_le_of_norm_le (hI.const_mul (K * (Real.exp (-c * |u|) * Real.exp (-c * |v|)) *
    (Real.exp (-μ * |t|) * (Real.exp (-c * norm2 y) * Real.exp (-c * norm2 y')))))
    (Eventually.of_forall fun X => ?_)).trans ?_
  · have hre : (-Complex.I * ((dot2 P X : ℝ) : ℂ)).re = 0 := by simp
    rw [norm_mul, norm_mul, Complex.norm_exp (-Complex.I * _), hre, Real.exp_zero, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact hU z k k' hz0 hza hk hk' t u v X y y'
  · rw [integral_const_mul]
    have h0 : 0 ≤ K * (Real.exp (-c * |u|) * Real.exp (-c * |v|)) *
      (Real.exp (-μ * |t|) * (Real.exp (-c * norm2 y) * Real.exp (-c * norm2 y'))) := by positivity
    nlinarith

private lemma s6a_measurable_JVal_integrand (S : FixedDiskSystem) (z : ℂ) (k k' : CVec2) :
    Measurable (fun q : (Vec2 × (ℝ × ℝ)) × (ℝ × Vec2 × Vec2) =>
      Complex.exp (z * (q.2.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 q.2.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 q.2.2.2)) * S.c_T q.2.1 q.1.1 q.1.2.1 q.2.2.1 q.1.2.2 q.2.2.2) := by
  refine Measurable.mul (by unfold cdot2 ofRealVec2; fun_prop) ?_
  exact (fixedDiskCT_measurable S.fourCurrent).comp
    (show Measurable (fun q : (Vec2 × (ℝ × ℝ)) × (ℝ × Vec2 × Vec2) =>
      (q.2.1, q.1.1, q.1.2.1, q.2.2.1, q.1.2.2, q.2.2.2)) by fun_prop)

private lemma s6a_measurable_JVal (S : FixedDiskSystem) (z : ℂ) (k k' : CVec2) :
    Measurable (fun q : Vec2 × (ℝ × ℝ) => S.JVal z q.1 q.2.1 k q.2.2 k') :=
  (s6a_measurable_JVal_integrand S z k k').stronglyMeasurable.integral_prod_right'.measurable

private lemma s6a_integrable_envelope {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) :
    Integrable (fun p : ℝ × Vec2 × Vec2 =>
      Real.exp (-μ * |p.1|) * (Real.exp (-c * norm2 p.2.1) * Real.exp (-c * norm2 p.2.2))) volume :=
  (s6a_integrable_exp_abs hμ).mul_prod
    ((s6a_integrable_exp_norm2 hc).mul_prod (s6a_integrable_exp_norm2 hc))

/-- The integral over `(T, y, y')` in `JVal z P u k v k'` converges absolutely for all real `P, u, v`, in the
strip `-r < z.re < 2m` and for `k, k'` with imaginary parts shorter than `r`. -/
theorem sec6_JVal_integral_converges (S : FixedDiskSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (TF : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) :
    ∃ r : ℝ, 0 < r ∧ ∀ (z : ℂ) (P : Vec2) (u v : ℝ) (k k' : CVec2),
      -r < z.re → z.re < 2 * S.m → imNorm2 k < r → imNorm2 k' < r →
      Integrable (fun p : ℝ × Vec2 × Vec2 =>
        Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
          Complex.I * cdot2 k' (ofRealVec2 p.2.2)) * S.c_T p.1 P u p.2.1 v p.2.2) volume := by
  obtain ⟨c, hc, henv⟩ := s6a_JVal_envelope S E TF SL PS
  refine ⟨c, hc, fun z P u v k k' hz0 hz hk hk' => ?_⟩
  obtain ⟨K, μ, -, hμ, hb⟩ := henv z.re hz
  exact ((s6a_integrable_envelope hc hμ).const_mul _).mono'
    ((s6a_measurable_JVal_integrand S z k k').comp
      (measurable_const.prodMk measurable_id : Measurable fun p => ((P, (u, v)), p))).aestronglyMeasurable
    (Eventually.of_forall fun p => hb z k k' hz0.le le_rfl hk.le hk'.le P u v p)

/-- Exponential decay of `JVal` in `u, v`, uniform in `P`. -/
theorem sec6_JVal_decay (S : FixedDiskSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (TF : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, a < 2 * S.m → ∃ K : ℝ, 0 < K ∧
      ∀ (z : ℂ) (k k' : CVec2), -c ≤ z.re → z.re ≤ a → imNorm2 k ≤ c → imNorm2 k' ≤ c →
        ∀ (P : Vec2) (u v : ℝ),
          ‖S.JVal z P u k v k'‖ ≤ K * (Real.exp (-c * |u|) * Real.exp (-c * |v|)) := by
  obtain ⟨c, hc, henv⟩ := s6a_JVal_envelope S E TF SL PS
  refine ⟨c, hc, fun a ha => ?_⟩
  obtain ⟨K, μ, hK, hμ, hb⟩ := henv a ha
  have hI := s6a_integrable_envelope hc hμ
  set I₀ : ℝ := ∫ p : ℝ × Vec2 × Vec2,
    Real.exp (-μ * |p.1|) * (Real.exp (-c * norm2 p.2.1) * Real.exp (-c * norm2 p.2.2)) with hI₀
  have hI0 : 0 ≤ I₀ := integral_nonneg fun _ => by positivity
  refine ⟨K * (I₀ + 1), by positivity, fun z k k' hz0 hza hk hk' P u v => ?_⟩
  refine (norm_integral_le_of_norm_le (hI.const_mul _)
    (Eventually.of_forall fun p => hb z k k' hz0 hza hk hk' P u v p)).trans ?_
  rw [integral_const_mul, ← hI₀]
  have h0 : 0 ≤ K * (Real.exp (-c * |u|) * Real.exp (-c * |v|)) := by positivity
  nlinarith

/-! #### Part 3: The smeared four-point function and its integral over `X` -/

/-- The reordering `(ω, (y₁, y₂, y₃, y₄)) ↦ ((ω, y₄), (y₁, y₂, y₃))` preserves the product measure. -/
private lemma s6a_reorder_mp {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν] :
    MeasurePreserving (fun q : Ω × (Vec3 × Vec3 × Vec3 × Vec3) =>
      ((q.1, q.2.2.2.2), (q.2.1, q.2.2.1, q.2.2.2.1)))
      (ν.prod volume) ((ν.prod volume).prod volume) := by
  have h1 : MeasurePreserving (fun y : Vec3 × Vec3 × Vec3 => ((y.1, y.2.1), y.2.2)) volume volume :=
    (measurePreserving_prodAssoc (volume : Measure Vec3) (volume : Measure Vec3) (volume : Measure Vec3)).symm
  have h2 : MeasurePreserving (fun y : Vec3 × ((Vec3 × Vec3) × Vec3) => ((y.1, y.2.1), y.2.2)) volume volume :=
    (measurePreserving_prodAssoc (volume : Measure Vec3) (volume : Measure (Vec3 × Vec3))
      (volume : Measure Vec3)).symm
  have h3 : MeasurePreserving (fun y : Vec3 × Vec3 × Vec3 × Vec3 => (y.2.2.2, (y.1, y.2.1, y.2.2.1)))
      volume volume :=
    (Measure.measurePreserving_swap (μ := (volume : Measure (Vec3 × Vec3 × Vec3)))
      (ν := (volume : Measure Vec3))).comp (h2.comp ((MeasurePreserving.id volume).prod h1))
  exact (measurePreserving_prodAssoc ν (volume : Measure Vec3)
    (volume : Measure (Vec3 × Vec3 × Vec3))).symm.comp ((MeasurePreserving.id ν).prod h3)

/-- Tonelli bound for the smeared density along a measurable family `g` of configurations. It is enough that the
first smearing kernel is integrable along the family, uniformly in the shift `a`. -/
private lemma s6a_smeared_family {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    (A : Vec3 → ℝ) (hA : Continuous A) (hAs : HasCompactSupport A) (D : Vec3 × Vec3 × Vec3 → ℝ)
    (hDm : Measurable D) (hD : Integrable D volume) (g : Ω → Vec3 × Vec3 × Vec3) (hg : Measurable g) (C : ℝ)
    (hC : ∀ a : Vec3, Integrable (fun ω => A ((g ω).1 + a)) ν ∧ ∫ ω, ‖A ((g ω).1 + a)‖ ∂ν ≤ C) :
    Integrable (fun q : Ω × (Vec3 × Vec3 × Vec3 × Vec3) =>
      A q.2.1 * A q.2.2.1 * A q.2.2.2.1 * A q.2.2.2.2 *
        (-2 * D (sub3 (sub3 (g q.1).1 q.2.1) (neg3 q.2.2.2.2),
          sub3 (sub3 (g q.1).2.1 q.2.2.1) (neg3 q.2.2.2.2),
          sub3 (sub3 (g q.1).2.2 q.2.2.2.1) (neg3 q.2.2.2.2)))) (ν.prod volume) := by
  have hHaar2 : (volume : Measure Vec2).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hHaar3 : (volume : Measure Vec3).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hrefl1 : ∀ a : ℝ, MeasurePreserving (fun x : ℝ => a - x) volume volume := fun a =>
    Measure.measurePreserving_sub_left volume a
  have hrefl3 : ∀ a : Vec3, MeasurePreserving (fun x : Vec3 => a - x) volume volume := fun a =>
    (hrefl1 a.1).prod ((hrefl1 a.2.1).prod (hrefl1 a.2.2))
  have hrefl9 : ∀ a : Vec3 × Vec3 × Vec3,
      MeasurePreserving (fun x : Vec3 × Vec3 × Vec3 => a - x) volume volume := fun a =>
    (hrefl3 a.1).prod ((hrefl3 a.2.1).prod (hrefl3 a.2.2))
  obtain ⟨B, hB⟩ := hA.bounded_above_of_compact_support hAs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hAm : Measurable A := hA.measurable
  have hAi : Integrable A volume := hA.integrable_of_hasCompactSupport hAs
  -- The shift of the three relative coordinates.
  let G : Ω × Vec3 → Vec3 × Vec3 × Vec3 := fun b => ((g b.1).1 + b.2, (g b.1).2.1 + b.2, (g b.1).2.2 + b.2)
  have hG : Measurable G := by
    have h1 : Measurable (fun b : Ω × Vec3 => g b.1) := hg.comp measurable_fst
    exact (h1.fst.add measurable_snd).prodMk
      ((h1.snd.fst.add measurable_snd).prodMk (h1.snd.snd.add measurable_snd))
  let H : (Ω × Vec3) × (Vec3 × Vec3 × Vec3) → ℝ := fun p =>
    A ((G p.1).1 - p.2.1) * A ((G p.1).2.1 - p.2.2.1) * A ((G p.1).2.2 - p.2.2.2) * A p.1.2 * (-2 * D p.2)
  have hHm : Measurable H := by
    have h1 : Measurable (fun p : (Ω × Vec3) × (Vec3 × Vec3 × Vec3) => G p.1) := hG.comp measurable_fst
    exact ((((hAm.comp (h1.fst.sub measurable_snd.fst)).mul (hAm.comp (h1.snd.fst.sub measurable_snd.snd.fst))).mul
      (hAm.comp (h1.snd.snd.sub measurable_snd.snd.snd))).mul (hAm.comp measurable_fst.snd)).mul
      (measurable_const.mul (hDm.comp measurable_snd))
  -- The majorant, first with the family variable as the inner one.
  let M : (Vec3 × (Vec3 × Vec3 × Vec3)) × Ω → ℝ := fun p =>
    (2 * B ^ 2 * (‖A p.1.1‖ * ‖D p.1.2‖)) * ‖A ((g p.2).1 + (p.1.1 - p.1.2.1))‖
  have hMm : Measurable M := by
    have h1 : Measurable (fun p : (Vec3 × (Vec3 × Vec3 × Vec3)) × Ω => (g p.2).1) :=
      (hg.comp measurable_snd).fst
    exact (measurable_const.mul ((hAm.comp measurable_fst.fst).norm.mul (hDm.comp measurable_fst.snd).norm)).mul
      (hAm.comp (h1.add (measurable_fst.fst.sub measurable_fst.snd.fst))).norm
  have hM : Integrable M ((volume.prod volume).prod ν) := by
    rw [integrable_prod_iff hMm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x =>
      ((hC (x.1 - x.2.1)).1.norm).const_mul (2 * B ^ 2 * (‖A x.1‖ * ‖D x.2‖)), ?_⟩
    refine (((hAi.norm.mul_prod hD.norm).const_mul (2 * B ^ 2)).mul_const C).mono'
      hMm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h0 : 0 ≤ 2 * B ^ 2 * (‖A x.1‖ * ‖D x.2‖) := by positivity
    calc ∫ ω, ‖M (x, ω)‖ ∂ν = ∫ ω, (2 * B ^ 2 * (‖A x.1‖ * ‖D x.2‖)) * ‖A ((g ω).1 + (x.1 - x.2.1))‖ ∂ν :=
          integral_congr_ae (Eventually.of_forall fun ω => by
            dsimp only [M]; exact Real.norm_of_nonneg (by positivity))
      _ ≤ _ := by
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hC (x.1 - x.2.1)).2 h0
  have hswap : MeasurePreserving (fun p : (Ω × Vec3) × (Vec3 × Vec3 × Vec3) => ((p.1.2, p.2), p.1.1))
      ((ν.prod volume).prod volume) ((volume.prod volume).prod ν) :=
    Measure.measurePreserving_swap.comp
      (measurePreserving_prodAssoc ν (volume : Measure Vec3) (volume : Measure (Vec3 × Vec3 × Vec3)))
  have hH : Integrable H ((ν.prod volume).prod volume) := by
    refine (hswap.integrable_comp_of_integrable hM).mono' hHm.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    dsimp only [H, M, G, Function.comp_apply]
    rw [show (g p.1.1).1 + p.1.2 - p.2.1 = (g p.1.1).1 + (p.1.2 - p.2.1) by abel]
    simp only [norm_mul, norm_neg, Real.norm_ofNat]
    calc _ ≤ ‖A ((g p.1.1).1 + (p.1.2 - p.2.1))‖ * B * B * ‖A p.1.2‖ * (2 * ‖D p.2‖) := by
          gcongr <;> exact hB _
      _ = _ := by ring
  -- The shear `(b, W) ↦ (b, G b - W)` preserves the measure.
  have hshear : MeasurePreserving (fun p : (Ω × Vec3) × (Vec3 × Vec3 × Vec3) => (p.1, G p.1 - p.2))
      ((ν.prod volume).prod volume) ((ν.prod volume).prod volume) :=
    (MeasurePreserving.id (ν.prod volume)).skew_product (g := fun b W => G b - W)
      ((hG.comp measurable_fst).sub measurable_snd)
      (Eventually.of_forall fun b => (hrefl9 (G b)).map_eq)
  refine ((hshear.comp (s6a_reorder_mp ν)).integrable_comp_of_integrable hH).congr
    (Eventually.of_forall fun q => ?_)
  have e : ∀ a b d : Vec3, sub3 (sub3 a b) (neg3 d) = a + d - b := by
    intro a b d
    ext <;> simp only [sub3, neg3, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
  have e' : ∀ a b : Vec3, a - (a - b) = b := fun a b => by abel
  dsimp only [H, G, Function.comp_apply, Prod.fst_sub, Prod.snd_sub]
  rw [e, e, e, e', e', e']
  rfl

/-- The density `D_dens` is integrable. -/
private lemma s6a_D_integrable (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S) :
    Integrable S.D_dens volume := by
  have h := (lem_fourrows S E (fun _ => (0, 0, 0)) (by simp [neg3]) (by simp [neg3])
    (fun _ => by simpa [norm3, normSq3, dot3] using S.hm_pos)).2.2
  simpa [dot3] using h

/-- The integral over `(y₁, y₂, y₃, y₄)` in `smearedUrsell4 A D_dens u` converges absolutely at every point `u`, for
every continuous compactly supported `A`. This covers `Uj_dens` and `Upsi_dens`. -/
theorem sec6_smeared_integral_converges (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (A : Vec3 → ℝ) (hA : Continuous A) (hAs : HasCompactSupport A) (u : Vec3 × Vec3 × Vec3) :
    Integrable (fun y : Vec3 × Vec3 × Vec3 × Vec3 => A y.1 * A y.2.1 * A y.2.2.1 * A y.2.2.2 *
      (-2 * S.D_dens (sub3 (sub3 u.1 y.1) (neg3 y.2.2.2), sub3 (sub3 u.2.1 y.2.1) (neg3 y.2.2.2),
        sub3 (sub3 u.2.2 y.2.2.1) (neg3 y.2.2.2)))) volume := by
  have hs3 : MeasurableSingletonClass Vec3 := inferInstance
  have hs6 : MeasurableSingletonClass (Vec3 × Vec3) := inferInstance
  have hs9 : MeasurableSingletonClass (Vec3 × Vec3 × Vec3) := inferInstance
  obtain ⟨B, hB⟩ := hA.bounded_above_of_compact_support hAs
  have h := s6a_smeared_family (Measure.dirac u) A hA hAs S.D_dens
    (Measure.measurable_rnDeriv S.μ_D volume).ennreal_toReal (s6a_D_integrable S E) id measurable_id B
    (fun a => ⟨Integrable.of_bound (hA.measurable.comp (measurable_fst.add_const a)).aestronglyMeasurable B
      (Eventually.of_forall fun _ => hB _), by rw [integral_dirac]; exact hB _⟩)
  have h1 := h.prod_right_ae
  rw [ae_dirac_eq] at h1
  exact h1

/-- For every continuous compactly supported `A` the smeared function is integrable in the variable `X`. -/
private lemma s6a_smeared_X_integrable (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (A : Vec3 → ℝ) (hA : Continuous A) (hAs : HasCompactSupport A) (T s s' : ℝ) (y y' : Vec2) :
    Integrable (fun X : Vec2 => smearedUrsell4 A S.D_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y')))) volume := by
  have hHaar2 : (volume : Measure Vec2).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨B, hB⟩ := hA.bounded_above_of_compact_support hAs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨R, hR⟩ := hAs.isCompact.isBounded.subset_closedBall (0 : Vec3)
  let Q : Set Vec2 := Metric.closedBall 0 R
  have hQ : IsCompact Q := isCompact_closedBall 0 R
  have hdom : Integrable (Q.indicator fun _ => B) (volume : Measure Vec2) :=
    (integrable_indicator_iff hQ.measurableSet).mpr (integrableOn_const hQ.measure_lt_top.ne)
  -- The kernel on a horizontal plane has one integrable majorant for all heights.
  have hplane : ∀ (τ : ℝ) (X : Vec2), ‖A (τ, X)‖ ≤ Q.indicator (fun _ => B) X := by
    intro τ X
    by_cases hX : X ∈ Q
    · rw [Set.indicator_of_mem hX]; exact hB _
    · have h0 : A (τ, X) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => hX ?_
        have h1 := hR h
        rw [Metric.mem_closedBall, dist_zero_right] at h1
        exact mem_closedBall_zero_iff.mpr ((norm_snd_le ((τ, X) : ℝ × Vec2)).trans h1)
      rw [Set.indicator_of_notMem hX, h0, norm_zero]
  have hplane_int : ∀ τ : ℝ, Integrable (fun X : Vec2 => A (τ, X)) volume := fun τ =>
    hdom.mono' (hA.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall (hplane τ))
  have hg : Measurable (fun X : Vec2 => pairCoordsDiffFun ((T, s, s'), (X, y, y'))) := by
    unfold pairCoordsDiffFun pairCoords sub3; dsimp only; fun_prop
  refine (s6a_smeared_family volume A hA hAs S.D_dens
    (Measure.measurable_rnDeriv S.μ_D volume).ennreal_toReal (s6a_D_integrable S E)
    (fun X => pairCoordsDiffFun ((T, s, s'), (X, y, y'))) hg (∫ X : Vec2, Q.indicator (fun _ => B) X)
    (fun a => ?_)).integral_prod_left
  obtain ⟨τ, β, hτβ⟩ : ∃ (τ : ℝ) (β : Vec2), ∀ X : Vec2,
      (pairCoordsDiffFun ((T, s, s'), (X, y, y'))).1 + a = (τ, β - X) := by
    refine ⟨-T / 2 - s / 2 - (T / 2 - s' / 2) + a.1, (y.1 / 2 + y'.1 / 2 + a.2.1, y.2 / 2 + y'.2 / 2 + a.2.2),
      fun X => ?_⟩
    ext <;> simp only [pairCoordsDiffFun, pairCoords, sub3, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] <;> ring
  simp only [hτβ]
  refine ⟨(hplane_int τ).comp_sub_left β, ?_⟩
  rw [integral_sub_left_eq_self (fun X : Vec2 => ‖A (τ, X)‖) volume β]
  exact integral_mono (hplane_int τ).norm hdom (hplane τ)

/-- The integral over `X` in `fixedDiskCT Upsi_dens T P s y s' y'` converges absolutely, for all arguments. -/
theorem sec6_X_integral_converges_Upsi (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : ℝ) (P : Vec2) (s : ℝ) (y : Vec2) (s' : ℝ) (y' : Vec2) :
    Integrable (fun X : Vec2 => Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) *
      (S.Upsi_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y'))) : ℂ)) volume := by
  obtain ⟨hψ, hψs⟩ := psiKernel_smooth_compact S
  refine (s6a_smeared_X_integrable S E S.psiKernel hψ.continuous hψs T s s' y y').ofReal.bdd_mul (c := 1)
    (Continuous.aestronglyMeasurable (by unfold dot2; fun_prop)) (Eventually.of_forall fun X => ?_)
  rw [Complex.norm_exp, show (-Complex.I * ((dot2 P X : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero]

/-- The moments in `ursell4` of the field smeared with `ψ` converge absolutely, at every configuration `x`. The field is in `L⁴`
for smooth compactly supported tests, and the total measure is finite. -/
theorem sec6_psi_moments_converge (S : FourCurrentSystem) (T : FourCurrentTestedField S) (x : Fin 4 → Vec3) :
    let a : Fin 4 → S.source.Ω → ℝ := fun i w => T.φ (fun y => S.psiKernel (sub3 (x i) y)) w
    Integrable (fun w => a 0 w * a 1 w * a 2 w * a 3 w) S.source.P ∧
      ∀ i j : Fin 4, Integrable (fun w => a i w * a j w) S.source.P := by
  intro a
  obtain ⟨hψ, hψs⟩ := psiKernel_smooth_compact S
  have h4 : ∀ i, MemLp (a i) 4 S.source.P := fun i =>
    T.hφ_mem _ (hψ.comp (contDiff_const.sub contDiff_id)) (hψs.comp_homeomorph (Homeomorph.subLeft (x i)))
  have hT : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  have h2 : ∀ i j, MemLp (fun w => a i w * a j w) 2 S.source.P := fun i j => (h4 i).mul (h4 j)
  refine ⟨((h2 0 1).integrable_mul (h2 2 3)).congr (Eventually.of_forall fun w => ?_),
    fun i j => (h2 i j).integrable one_le_two⟩
  simp only [Pi.mul_apply]; ring

/-! #### Part 4: The reduction kernels -/

private lemma s6a_measurable_cpow (c : ℂ) : Measurable (fun w : ℂ => w ^ c) := by
  have heq : (fun w : ℂ => w ^ c) =
      fun w : ℂ => if w = 0 then (if c = 0 then 1 else 0) else Complex.exp (Complex.log w * c) := by
    ext w; exact Complex.cpow_def w c
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (Complex.continuous_exp.measurable.comp (Complex.measurable_log.mul measurable_const))

private lemma s6a_measurable_comegaPlus (m : ℝ) (k : CVec2) : Measurable (fun P : Vec2 => comegaPlus m P k) := by
  unfold comegaPlus cdot2; exact (s6a_measurable_cpow _).comp (by fun_prop)

private lemma s6a_measurable_comegaMinus (m : ℝ) (k : CVec2) : Measurable (fun P : Vec2 => comegaMinus m P k) := by
  unfold comegaMinus cdot2; exact (s6a_measurable_cpow _).comp (by fun_prop)

private lemma s6a_measurable_kernelL :
    Measurable (fun t : ℂ × ℂ × ℂ × ℝ => lszKernelL t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  have hle : MeasurableSet { t : ℂ × ℂ × ℂ × ℝ | (0 : ℝ) ≤ t.2.2.2 } :=
    measurableSet_le measurable_const (by fun_prop)
  have hz1 : MeasurableSet { t : ℂ × ℂ × ℂ × ℝ | t.2.1 - t.2.2.1 - t.1 = 0 } :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hz2 : MeasurableSet { t : ℂ × ℂ × ℂ × ℝ | t.2.2.1 - t.2.1 - t.1 = 0 } :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hmid : Measurable (fun t : ℂ × ℂ × ℂ × ℝ => lszMiddleIntegral t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    unfold lszMiddleIntegral
    exact Measurable.ite hle (Measurable.ite hz1 (by fun_prop) (by fun_prop))
      (Measurable.ite hz2 (by fun_prop) (by fun_prop))
  unfold lszKernelL
  exact (by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => 1 / (4 * t.2.1 * t.2.2.1)).mul
    (((by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ =>
        Complex.exp ((t.1 / 2 - t.2.1) * (t.2.2.2 : ℂ) +
          (t.2.1 + t.2.2.1 - t.1) * ((min (0 : ℝ) t.2.2.2 : ℝ) : ℂ))).add
      ((by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => t.2.1 + t.2.2.1 - t.1).mul hmid)).add
      (by fun_prop))

/-- Joint measurability of `(P, k, u) ↦ L_z(s - u)` along measurable maps. -/
private lemma s6a_measurable_L_var {Ω : Type*} [MeasurableSpace Ω] (m s : ℝ) (z : ℂ)
    {f : Ω → Vec2} {κ : Ω → CVec2} {g : Ω → ℝ} (hf : Measurable f) (hκ : Measurable κ) (hg : Measurable g) :
    Measurable (fun ω => lszKernelL z (comegaPlus m (f ω) (κ ω)) (comegaMinus m (f ω) (κ ω)) (s - g ω)) := by
  have hp : Measurable (fun q : Vec2 × CVec2 => comegaPlus m q.1 q.2) := by
    unfold comegaPlus cdot2; exact (s6a_measurable_cpow _).comp (by fun_prop)
  have hn : Measurable (fun q : Vec2 × CVec2 => comegaMinus m q.1 q.2) := by
    unfold comegaMinus cdot2; exact (s6a_measurable_cpow _).comp (by fun_prop)
  exact s6a_measurable_kernelL.comp (measurable_const.prodMk ((hp.comp (hf.prodMk hκ)).prodMk
    ((hn.comp (hf.prodMk hκ)).prodMk (measurable_const.sub hg))))

private lemma s6a_measurable_L {Ω : Type*} [MeasurableSpace Ω] (m s : ℝ) (z : ℂ) (k : CVec2)
    {f : Ω → Vec2} {g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => lszKernelL z (comegaPlus m (f ω) k) (comegaMinus m (f ω) k) (s - g ω)) :=
  s6a_measurable_L_var m s z hf measurable_const hg

/-- Near threshold and near rest the kernel `L_z(s - u)` grows at most like `exp (ε |u|)`. -/
private lemma s6a_kernelL_near {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ (z : ℂ) (P : Vec2) (k : CVec2) (u : ℝ),
      ‖z - (2 * m : ℂ)‖ < δ → norm2 P < δ → cnorm2 k < δ →
        ‖lszKernelL z (comegaPlus m P k) (comegaMinus m P k) (s - u)‖ ≤ M * Real.exp (ε * |u|) := by
  obtain ⟨δ, C, hδ, hC, hL⟩ := sec6_lsz_kernel_holo_and_bound.2 m (ε / 2) hm (half_pos hε)
  obtain ⟨rω, hrω, hω⟩ := sec6_comega_near_rest hm hδ
  refine ⟨min δ rω, lt_min hδ hrω, fun s => ?_⟩
  have hmax : 1 ≤ max 1 (2 / ε) := le_max_left _ _
  refine ⟨C * max 1 (2 / ε) * Real.exp (ε * |s|), by positivity, fun z P k u hz hP hk => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := hω P k (hP.trans_le (min_le_right _ _)) (hk.trans_le (min_le_right _ _))
  have hsu : |s - u| ≤ |s| + |u| := by
    have := abs_add_le s (-u); rwa [abs_neg, ← sub_eq_add_neg] at this
  have hlin : 1 + |s - u| ≤ max 1 (2 / ε) * Real.exp (ε / 2 * |s - u|) := by
    have h3 : |s - u| = 2 / ε * (ε / 2 * |s - u|) := by field_simp
    have h4 : 2 / ε * (ε / 2 * |s - u|) ≤ max 1 (2 / ε) * (ε / 2 * |s - u|) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h5 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ε / 2 * |s - u|)) (zero_le_one.trans hmax)
    linarith
  calc _ ≤ C * (1 + |s - u|) * Real.exp (ε / 2 * |s - u|) := hL z _ _ (s - u) (hz.trans_le (min_le_left _ _)) h1 h2
    _ ≤ C * (max 1 (2 / ε) * Real.exp (ε / 2 * |s - u|)) * Real.exp (ε / 2 * |s - u|) := by gcongr
    _ = C * max 1 (2 / ε) * Real.exp (ε * |s - u|) := by
        rw [show ε * |s - u| = ε / 2 * |s - u| + ε / 2 * |s - u| by ring, Real.exp_add]; ring
    _ ≤ C * max 1 (2 / ε) * Real.exp (ε * |s| + ε * |u|) := by
        gcongr; nlinarith
    _ = _ := by rw [Real.exp_add]; ring

/-- For real `0 < z < 2m` and real momenta the kernel `L_z` is bounded, uniformly in `P, k` and `r`. -/
private lemma s6a_kernelL_real {m z : ℝ} (hm : 0 < m) (hz0 : 0 < z) (hz : z < 2 * m) (P k : Vec2) (r : ℝ) :
    ‖lszKernelL (z : ℂ) (comegaPlus m P (ofRealVec2 k)) (comegaMinus m P (ofRealVec2 k)) r‖ ≤
      1 / (m * (m - z / 2)) := by
  have hω_ge : ∀ v : Vec2, m ≤ omega m v := fun v =>
    (Real.sqrt_sq hm.le).symm.le.trans (Real.sqrt_le_sqrt
      (by unfold normSq2 dot2; nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]))
  rw [comegaPlus_ofReal m hm, comegaMinus_ofReal m hm]
  have ha := hω_ge (add2 (smul2 (1 / 2) P) k)
  have hb := hω_ge (sub2 (smul2 (1 / 2) P) k)
  generalize omega m (add2 (smul2 (1 / 2) P) k) = a at ha ⊢
  generalize omega m (sub2 (smul2 (1 / 2) P) k) = b at hb ⊢
  have ha0 : 0 < a := hm.trans_le ha
  have hb0 : 0 < b := hm.trans_le hb
  set δ : ℝ := m - z / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have h1m : 0 < ((a : ℂ) - (z : ℂ) / 2).re := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re]; linarith
  have h1p : 0 < ((a : ℂ) + (z : ℂ) / 2).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re]; linarith
  have h2m : 0 < ((b : ℂ) - (z : ℂ) / 2).re := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re]; linarith
  have h2p : 0 < ((b : ℂ) + (z : ℂ) / 2).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re]; linarith
  have hg1 : ∀ t : ℝ, ‖kgGreen1D ((z : ℂ) / 2) a t‖ ≤ (2 * a)⁻¹ := fun t => by
    rw [norm_kgGreen1D, Complex.norm_real, Real.norm_of_nonneg ha0.le, div_eq_mul_inv]
    refine mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr ?_)
    simp only [Complex.div_ofNat_re, Complex.ofReal_re]
    nlinarith [le_abs_self t, abs_nonneg t]
  have hg2 : ∀ t : ℝ, ‖kgGreen1D (-((z : ℂ) / 2)) b t‖ ≤ (2 * b)⁻¹ * Real.exp (-δ * |t|) := fun t => by
    rw [norm_kgGreen1D, Complex.norm_real, Real.norm_of_nonneg hb0.le, div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re]
    nlinarith [neg_abs_le t, abs_nonneg t]
  have hK : ‖lszKernelK (z : ℂ) a b r‖ ≤ (2 * a)⁻¹ * (2 * b)⁻¹ * (2 / δ) := by
    rw [← sec6_kgGreen1D_conv_eq_lszKernelK r h1m h1p h2m h2p]
    refine (norm_integral_le_of_norm_le (((integrable_exp_neg_abs_1d hδ0).const_mul
      ((2 * a)⁻¹ * (2 * b)⁻¹))) (Eventually.of_forall fun t => ?_)).trans_eq ?_
    · rw [norm_mul, mul_assoc]
      exact mul_le_mul (hg1 _) (hg2 t) (norm_nonneg _) (by positivity)
    · rw [integral_const_mul, integral_exp_neg_abs_1d hδ0]
  have hne : (z : ℂ) ≠ (a : ℂ) + (b : ℂ) := by
    rw [← Complex.ofReal_add]; exact fun h => absurd (Complex.ofReal_injective h) (by linarith)
  rw [← sec6_lszKernelK_mul_eq_L (z : ℂ) a b r hne, norm_mul]
  have hΩ : ‖(a : ℂ) + (b : ℂ) - (z : ℂ)‖ ≤ a + b := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  calc _ ≤ (a + b) * ((2 * a)⁻¹ * (2 * b)⁻¹ * (2 / δ)) := mul_le_mul hΩ hK (norm_nonneg _) (by positivity)
    _ = (1 / a + 1 / b) / 2 * (1 / δ) := by field_simp; ring
    _ ≤ (1 / m + 1 / m) / 2 * (1 / δ) := by gcongr
    _ = 1 / (m * δ) := by field_simp; ring

/-! #### Part 5: The integral over `(u, v)` in `ADensity` and the tested identity -/

/-- If the two kernels grow at most like `exp ((c / 2) |u|)` and `exp ((c / 2) |v|)` on the support of an integrable
function `φ`, the integrand `φ P * (L * L * JVal)` is integrable in `(P, (u, v))`. -/
private lemma s6a_joint_JVal (S : FixedDiskSystem) {c K M s s' : ℝ} {z : ℂ} {k k' : CVec2} (hc : 0 < c)
    (hM : 0 ≤ M)
    (hJ : ∀ (P : Vec2) (u v : ℝ), ‖S.JVal z P u k v k'‖ ≤ K * (Real.exp (-c * |u|) * Real.exp (-c * |v|)))
    (φ : Vec2 → ℂ) (hφ : Integrable φ) (hφm : Measurable φ)
    (hL : ∀ (P : Vec2) (u : ℝ), φ P ≠ 0 →
      ‖lszKernelL z (comegaPlus S.m P k) (comegaMinus S.m P k) (s - u)‖ ≤ M * Real.exp (c / 2 * |u|))
    (hL' : ∀ (P : Vec2) (v : ℝ), φ P ≠ 0 →
      ‖lszKernelL z (comegaPlus S.m P k') (comegaMinus S.m P k') (s' - v)‖ ≤ M * Real.exp (c / 2 * |v|)) :
    Integrable (fun q : Vec2 × (ℝ × ℝ) => φ q.1 *
      (lszKernelL z (comegaPlus S.m q.1 k) (comegaMinus S.m q.1 k) (s - q.2.1) *
        lszKernelL z (comegaPlus S.m q.1 k') (comegaMinus S.m q.1 k') (s' - q.2.2) *
        S.JVal z q.1 q.2.1 k q.2.2 k')) (volume.prod volume) := by
  have hexp := s6a_integrable_exp_abs (half_pos hc)
  refine ((hφ.norm.mul_prod (hexp.mul_prod hexp)).const_mul (M * M * K)).mono' ?_
    (Eventually.of_forall fun q => ?_)
  · exact ((hφm.comp measurable_fst).mul (((s6a_measurable_L S.m s z k measurable_fst measurable_snd.fst).mul
      (s6a_measurable_L S.m s' z k' measurable_fst measurable_snd.snd)).mul
        (s6a_measurable_JVal S z k k'))).aestronglyMeasurable
  · obtain ⟨P, u, v⟩ := q
    dsimp only
    by_cases h0 : φ P = 0
    · simp [h0]
    rw [norm_mul, norm_mul, norm_mul]
    have hsplit : ∀ t : ℝ, Real.exp (c / 2 * |t|) * Real.exp (-c * |t|) = Real.exp (-(c / 2) * |t|) := by
      intro t; rw [← Real.exp_add]; congr 1; ring
    calc _ ≤ ‖φ P‖ * ((M * Real.exp (c / 2 * |u|)) * (M * Real.exp (c / 2 * |v|)) *
          (K * (Real.exp (-c * |u|) * Real.exp (-c * |v|)))) := by
          gcongr
          · exact hL P u h0
          · exact hL' P v h0
          · exact hJ P u v
      _ = M * M * K * (‖φ P‖ * ((Real.exp (c / 2 * |u|) * Real.exp (-c * |u|)) *
          (Real.exp (c / 2 * |v|) * Real.exp (-c * |v|)))) := by ring
      _ = _ := by rw [hsplit, hsplit]

/-- The same integrability in `(u, v)` at one fixed `P`. -/
private lemma s6a_ADensity_integrand (S : FixedDiskSystem) {c K M s s' : ℝ} {z : ℂ} {k k' : CVec2} (hc : 0 < c)
    (hM : 0 ≤ M) (P : Vec2)
    (hJ : ∀ (u v : ℝ), ‖S.JVal z P u k v k'‖ ≤ K * (Real.exp (-c * |u|) * Real.exp (-c * |v|)))
    (hL : ∀ u : ℝ, ‖lszKernelL z (comegaPlus S.m P k) (comegaMinus S.m P k) (s - u)‖ ≤ M * Real.exp (c / 2 * |u|))
    (hL' : ∀ v : ℝ,
      ‖lszKernelL z (comegaPlus S.m P k') (comegaMinus S.m P k') (s' - v)‖ ≤ M * Real.exp (c / 2 * |v|)) :
    Integrable (fun uv : ℝ × ℝ =>
      lszKernelL z (comegaPlus S.m P k) (comegaMinus S.m P k) (s - uv.1) *
        lszKernelL z (comegaPlus S.m P k') (comegaMinus S.m P k') (s' - uv.2) *
        S.JVal z P uv.1 k uv.2 k') volume := by
  have hexp := s6a_integrable_exp_abs (half_pos hc)
  refine ((hexp.mul_prod hexp).const_mul (M * M * K)).mono' ?_ (Eventually.of_forall fun uv => ?_)
  · exact (((s6a_measurable_L S.m s z k measurable_const measurable_fst).mul
      (s6a_measurable_L S.m s' z k' measurable_const measurable_snd)).mul
        ((s6a_measurable_JVal S z k k').comp (measurable_const.prodMk measurable_id :
          Measurable fun uv : ℝ × ℝ => (P, uv)))).aestronglyMeasurable
  · obtain ⟨u, v⟩ := uv
    dsimp only
    rw [norm_mul, norm_mul]
    have hsplit : ∀ t : ℝ, Real.exp (c / 2 * |t|) * Real.exp (-c * |t|) = Real.exp (-(c / 2) * |t|) := by
      intro t; rw [← Real.exp_add]; congr 1; ring
    calc _ ≤ (M * Real.exp (c / 2 * |u|)) * (M * Real.exp (c / 2 * |v|)) *
          (K * (Real.exp (-c * |u|) * Real.exp (-c * |v|))) := by
          gcongr
          · exact hL u
          · exact hL' v
          · exact hJ u v
      _ = M * M * K * ((Real.exp (c / 2 * |u|) * Real.exp (-c * |u|)) *
          (Real.exp (c / 2 * |v|) * Real.exp (-c * |v|))) := by ring
      _ = _ := by rw [hsplit, hsplit]

/-- Near threshold: the integral over `(u, v)` in `ADensity z P k k'` converges absolutely, for small `P, k, k'` and every
`z` near `2m` with `z.re < 2m`. For a bounded measurable `φ` that vanishes outside the small ball, the integrand of the
tested identity is integrable in all variables `(P, (u, v))`, and `P ↦ φ P * ADensity z P k k'` is integrable. -/
theorem sec6_ADensity_integral_converges_near (S : LSZDoubleSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (TF : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S.fixedDisk SL) :
    ∃ r : ℝ, 0 < r ∧ ∀ (z : ℂ) (k k' : CVec2), ‖z - (2 * S.m : ℂ)‖ < r → z.re < 2 * S.m →
      cnorm2 k < r → cnorm2 k' < r →
      (∀ P : Vec2, norm2 P < r → Integrable (fun uv : ℝ × ℝ =>
        lszKernelL z (comegaPlus S.m P k) (comegaMinus S.m P k) (S.s - uv.1) *
          lszKernelL z (comegaPlus S.m P k') (comegaMinus S.m P k') (S.s' - uv.2) *
          S.JDens z P uv.1 uv.2 k k') volume) ∧
      ∀ φ : Vec2 → ℂ, Measurable φ → (∃ Mφ : ℝ, ∀ P, ‖φ P‖ ≤ Mφ) → (∀ P, ¬ norm2 P < r → φ P = 0) →
        Integrable (fun q : Vec2 × (ℝ × ℝ) => φ q.1 *
          (lszKernelL z (comegaPlus S.m q.1 k) (comegaMinus S.m q.1 k) (S.s - q.2.1) *
            lszKernelL z (comegaPlus S.m q.1 k') (comegaMinus S.m q.1 k') (S.s' - q.2.2) *
            S.JDens z q.1 q.2.1 q.2.2 k k')) (volume.prod volume) ∧
        Integrable (fun P : Vec2 => φ P * S.ADensity z P k k') volume := by
  have hm : 0 < S.m := S.hm_pos
  obtain ⟨c, hc, hdecay⟩ := sec6_JVal_decay S.fixedDisk E TF SL PS
  obtain ⟨δ, hδ, hker⟩ := s6a_kernelL_near hm (half_pos hc)
  obtain ⟨M₁, hM₁, hL₁⟩ := hker S.s
  obtain ⟨M₂, hM₂, hL₂⟩ := hker S.s'
  refine ⟨min δ (min c S.m), lt_min hδ (lt_min hc hm), fun z k k' hz hzre hk hk' => ?_⟩
  have hrδ : min δ (min c S.m) ≤ δ := min_le_left _ _
  have hrc : min δ (min c S.m) ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hrm : min δ (min c S.m) ≤ S.m := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K, -, hJ⟩ := hdecay z.re hzre
  have hz0 : -c ≤ z.re := by
    have h1 := (Complex.abs_re_le_norm (z - (2 * S.m : ℂ))).trans (hz.le.trans hrm)
    have h2 : (z - (2 * S.m : ℂ)).re = z.re - 2 * S.m := by simp
    rw [h2] at h1
    linarith [(abs_le.mp h1).1]
  have hJ' : ∀ (P : Vec2) (u v : ℝ), ‖S.fixedDisk.JVal z P u k v k'‖ ≤
      K * (Real.exp (-c * |u|) * Real.exp (-c * |v|)) := fun P u v =>
    hJ z k k' hz0 le_rfl ((s6a_imNorm2_le_cnorm2 k).trans (hk.le.trans hrc))
      ((s6a_imNorm2_le_cnorm2 k').trans (hk'.le.trans hrc)) P u v
  have hLk : ∀ (P : Vec2) (u : ℝ), norm2 P < min δ (min c S.m) →
      ‖lszKernelL z (comegaPlus S.m P k) (comegaMinus S.m P k) (S.s - u)‖ ≤
        max M₁ M₂ * Real.exp (c / 2 * |u|) := fun P u hP =>
    (hL₁ z P k u (hz.trans_le hrδ) (hP.trans_le hrδ) (hk.trans_le hrδ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hLk' : ∀ (P : Vec2) (v : ℝ), norm2 P < min δ (min c S.m) →
      ‖lszKernelL z (comegaPlus S.m P k') (comegaMinus S.m P k') (S.s' - v)‖ ≤
        max M₁ M₂ * Real.exp (c / 2 * |v|) := fun P v hP =>
    (hL₂ z P k' v (hz.trans_le hrδ) (hP.trans_le hrδ) (hk'.trans_le hrδ)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hM0 : 0 ≤ max M₁ M₂ := hM₁.le.trans (le_max_left _ _)
  refine ⟨fun P hP => s6a_ADensity_integrand S.fixedDisk hc hM0 P (hJ' P) (fun u => hLk P u hP)
    (fun v => hLk' P v hP), fun φ hφm ⟨Mφ, hφb⟩ hφs => ?_⟩
  have hφi : Integrable φ volume := by
    refine (((integrable_indicator_iff (s6a_measurableSet_ball2 (min δ (min c S.m)))).mpr
      (integrableOn_const (C := Mφ) (s6a_volume_ball2_lt_top _).ne))).mono' hφm.aestronglyMeasurable
      (Eventually.of_forall fun P => ?_)
    by_cases hP : P ∈ ball2 (min δ (min c S.m))
    · rw [Set.indicator_of_mem hP]; exact hφb P
    · rw [Set.indicator_of_notMem hP, hφs P hP, norm_zero]
  have hsupp : ∀ P, φ P ≠ 0 → norm2 P < min δ (min c S.m) := fun P h => by
    by_contra hP; exact h (hφs P hP)
  have hjoint := s6a_joint_JVal S.fixedDisk (s := S.s) (s' := S.s') hc hM0 hJ' φ hφi hφm
    (fun P u h => hLk P u (hsupp P h)) (fun P v h => hLk' P v (hsupp P h))
  refine ⟨hjoint, hjoint.integral_prod_left.congr (Eventually.of_forall fun P => ?_)⟩
  dsimp only
  rw [integral_const_mul]
  rfl

/-- Eq. (6.2): for all real `0 < z < 2m` and all real momenta `P, k, k'` the integral over `(u, v)` in `ADensity z P k k'`
converges absolutely. For every integrable measurable `φ` the function `P ↦ φ P * ADensity z P k k'` is integrable. -/
theorem sec6_ADensity_integral_converges_real (S : LSZDoubleSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (TF : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S.fixedDisk SL) (z : ℝ) (hz0 : 0 < z) (hz : z < 2 * S.m) (k k' : Vec2) :
    (∀ P : Vec2, Integrable (fun uv : ℝ × ℝ =>
      lszKernelL (z : ℂ) (comegaPlus S.m P (ofRealVec2 k)) (comegaMinus S.m P (ofRealVec2 k)) (S.s - uv.1) *
        lszKernelL (z : ℂ) (comegaPlus S.m P (ofRealVec2 k')) (comegaMinus S.m P (ofRealVec2 k')) (S.s' - uv.2) *
        S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k) (ofRealVec2 k')) volume) ∧
    ∀ φ : Vec2 → ℂ, Measurable φ → Integrable φ volume →
      Integrable (fun P : Vec2 => φ P * S.ADensity (z : ℂ) P (ofRealVec2 k) (ofRealVec2 k')) volume := by
  obtain ⟨c, hc, hdecay⟩ := sec6_JVal_decay S.fixedDisk E TF SL PS
  obtain ⟨K, -, hJ⟩ := hdecay z hz
  have hJ' : ∀ (P : Vec2) (u v : ℝ), ‖S.fixedDisk.JVal (z : ℂ) P u (ofRealVec2 k) v (ofRealVec2 k')‖ ≤
      K * (Real.exp (-c * |u|) * Real.exp (-c * |v|)) := fun P u v =>
    hJ (z : ℂ) _ _ (by rw [Complex.ofReal_re]; linarith) (Complex.ofReal_re z).le
      ((s6a_imNorm2_ofReal k).le.trans hc.le) ((s6a_imNorm2_ofReal k').le.trans hc.le) P u v
  have hM0 : 0 ≤ 1 / (S.m * (S.m - z / 2)) := by
    have hm := S.hm_pos
    have : 0 < S.m - z / 2 := by linarith
    positivity
  have hLk : ∀ (q P : Vec2) (σ u : ℝ),
      ‖lszKernelL (z : ℂ) (comegaPlus S.m P (ofRealVec2 q)) (comegaMinus S.m P (ofRealVec2 q)) (σ - u)‖ ≤
        1 / (S.m * (S.m - z / 2)) * Real.exp (c / 2 * |u|) := fun q P σ u =>
    (s6a_kernelL_real S.hm_pos hz0 hz P q (σ - u)).trans
      (le_mul_of_one_le_right hM0 (Real.one_le_exp (by positivity)))
  refine ⟨fun P => s6a_ADensity_integrand S.fixedDisk hc hM0 P (hJ' P) (hLk k P S.s) (hLk k' P S.s'),
    fun φ hφm hφi => ?_⟩
  have hjoint := s6a_joint_JVal S.fixedDisk (s := S.s) (s' := S.s') hc hM0 hJ' φ hφi hφm
    (fun P u _ => hLk k P S.s u) (fun P v _ => hLk k' P S.s' v)
  refine hjoint.integral_prod_left.congr (Eventually.of_forall fun P => ?_)
  dsimp only
  rw [integral_const_mul]
  rfl

/-! #### Part 6: The iterated integrals in `ATest` and `FTest` -/

private lemma s6a_integrable_exp_uv {α : ℝ} (hα : 0 < α) :
    Integrable (fun uv : ℝ × ℝ => Real.exp (-α * (|uv.1| + |uv.2|))) volume :=
  ((s6a_integrable_exp_abs hα).mul_prod (s6a_integrable_exp_abs hα)).congr
    (Eventually.of_forall fun uv => by dsimp only; rw [← Real.exp_add]; congr 1; ring)

/-- Integrability for a product measure from a decaying bound on the total variation in the second variable. -/
private lemma s6a_joint_of_tv {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν] {c C M : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M) (F G : (ℝ × ℝ) × Ω → ℂ) (hF : Measurable F) (hG : Measurable G)
    (hGi : ∀ uv, Integrable (fun ω => G (uv, ω)) ν)
    (hGb : ∀ uv : ℝ × ℝ, ∫ ω, ‖G (uv, ω)‖ ∂ν ≤ C * Real.exp (-c * (|uv.1| + |uv.2|)))
    (hFb : ∀ uv : ℝ × ℝ, ∀ᵐ ω ∂ν, ‖F (uv, ω)‖ ≤ M * Real.exp (c / 2 * (|uv.1| + |uv.2|))) :
    Integrable (fun t => F t * G t) (volume.prod ν) := by
  have hFG : Measurable (fun t => F t * G t) := hF.mul hG
  have hle : ∀ uv : ℝ × ℝ, ∀ᵐ ω ∂ν, ‖F (uv, ω) * G (uv, ω)‖ ≤
      M * Real.exp (c / 2 * (|uv.1| + |uv.2|)) * ‖G (uv, ω)‖ := fun uv => by
    filter_upwards [hFb uv] with ω hω
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  have hslice : ∀ uv : ℝ × ℝ, Integrable (fun ω => F (uv, ω) * G (uv, ω)) ν := fun uv =>
    ((hGi uv).norm.const_mul _).mono' (hFG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (hle uv)
  rw [integrable_prod_iff hFG.aestronglyMeasurable]
  refine ⟨Eventually.of_forall hslice, ?_⟩
  refine ((s6a_integrable_exp_uv (half_pos hc)).const_mul (M * C)).mono'
    hFG.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall fun uv => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hexp : Real.exp (c / 2 * (|uv.1| + |uv.2|)) * Real.exp (-c * (|uv.1| + |uv.2|)) =
      Real.exp (-(c / 2) * (|uv.1| + |uv.2|)) := by rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ ∫ ω, M * Real.exp (c / 2 * (|uv.1| + |uv.2|)) * ‖G (uv, ω)‖ ∂ν :=
        integral_mono_ae (hslice uv).norm ((hGi uv).norm.const_mul _) (hle uv)
    _ = M * Real.exp (c / 2 * (|uv.1| + |uv.2|)) * ∫ ω, ‖G (uv, ω)‖ ∂ν := integral_const_mul _ _
    _ ≤ M * Real.exp (c / 2 * (|uv.1| + |uv.2|)) * (C * Real.exp (-c * (|uv.1| + |uv.2|))) :=
        mul_le_mul_of_nonneg_left (hGb uv) (by positivity)
    _ = _ := by rw [← hexp]; ring

/-- A point off the cut has a positive distance to the cut. -/
private lemma s6a_cut_distance {a r : ℝ} {z : ℂ} (hz : z ∈ slitDisk a r) :
    ∃ d : ℝ, 0 < d ∧ ∀ q : ℝ, a ≤ q → d ≤ ‖(q : ℂ) - z‖ := by
  by_cases him : z.im = 0
  · have hre : z.re < a := by by_contra h; exact hz.2 ⟨him, not_lt.mp h⟩
    refine ⟨a - z.re, by linarith, fun q hq => ?_⟩
    have h1 : ((q : ℂ) - z).re = q - z.re := by simp
    exact (show a - z.re ≤ ((q : ℂ) - z).re by rw [h1]; linarith).trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  · refine ⟨|z.im|, abs_pos.mpr him, fun q _ => ?_⟩
    simpa using Complex.abs_im_le_norm ((q : ℂ) - z)

private lemma s6a_slitDisk_norm {m r : ℝ} {z : ℂ} (hz : z ∈ slitDisk (2 * m) r) : ‖z - (2 * m : ℂ)‖ < r := by
  have h := hz.1
  rw [Metric.mem_ball, Complex.dist_eq] at h
  simpa using h

private lemma s6a_norm_le_cnorm2 (k : CVec2) : ‖k.1‖ ≤ cnorm2 k ∧ ‖k.2‖ ≤ cnorm2 k := by
  have h1 := Complex.normSq_nonneg k.1
  have h2 := Complex.normSq_nonneg k.2
  unfold cnorm2
  constructor <;> refine Real.le_sqrt_of_sq_le ?_ <;> rw [← Complex.normSq_eq_norm_sq] <;> linarith

private lemma s6a_cnorm2_lt {r : ℝ} (hr : 0 < r) {a b : ℂ} (ha : ‖a‖ ≤ r / 4) (hb : ‖b‖ ≤ r / 4) :
    cnorm2 (a, b) < r := by
  unfold cnorm2
  rw [Real.sqrt_lt' hr, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg a, norm_nonneg b]

/-- Cauchy's formula on the circle of radius `R` bounds `‖g w‖` for `‖w‖ ≤ R / 2` by the integral of `‖g‖` over the angle. -/
private lemma s6a_circle_bound {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall 0 R))
    {w : ℂ} (hw : ‖w‖ ≤ R / 2) :
    ‖g w‖ₑ ≤ ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ‖g (circleMap 0 R θ)‖ₑ := by
  have hcl : DiffContOnCl ℂ g (Metric.ball 0 R) :=
    DifferentiableOn.diffContOnCl (by rwa [closure_ball (0 : ℂ) hR.ne'])
  have hc := hcl.circleIntegral_sub_inv_smul (w := w)
    (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  unfold circleIntegral at hc
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le] at hc
  have h1 : ‖(2 * (Real.pi : ℂ) * Complex.I) • g w‖ₑ ≤
      ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), 2 * ‖g (circleMap 0 R θ)‖ₑ := by
    rw [← hc]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun θ => ?_)
    rw [enorm_smul, enorm_smul, ← mul_assoc]
    gcongr
    have hlow : R / 2 ≤ ‖circleMap 0 R θ - w‖ := by
      have h2 := norm_sub_norm_le (circleMap 0 R θ) w
      rw [norm_circleMap_zero, abs_of_pos hR] at h2
      linarith
    have h3 : ‖deriv (circleMap 0 R) θ‖ * ‖(circleMap 0 R θ - w)⁻¹‖ ≤ 2 := by
      rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hR, norm_inv]
      calc R * ‖circleMap 0 R θ - w‖⁻¹ ≤ R * (R / 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hlow) hR.le
        _ = 2 := by field_simp
    rw [← enorm_mul, ← ofReal_norm, norm_mul]
    exact (ENNReal.ofReal_le_ofReal h3).trans_eq (by simp)
  rw [lintegral_const_mul' _ _ (by simp), enorm_smul] at h1
  have h2 : (2 : ENNReal) ≤ ‖2 * (Real.pi : ℂ) * Complex.I‖ₑ := by
    rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc (2 : ENNReal) = ENNReal.ofReal 2 := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [Real.two_le_pi])
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp ((mul_le_mul_left h2 _).trans h1)

/-- Four applications of the circle bound: a separately holomorphic function at small `(k, k')` is bounded by its
integral over a fixed torus. -/
private lemma s6a_torus_bound {r : ℝ} (hr : 0 < r) {f : CVec2 → CVec2 → ℂ} (hf : SeparateHolo4 r f) {k k' : CVec2}
    (hk : cnorm2 k ≤ r / 8) (hk' : cnorm2 k' ≤ r / 8) :
    ‖f k k'‖ₑ ≤ ∫⁻ a in Set.Ioc 0 (2 * Real.pi), ∫⁻ b in Set.Ioc 0 (2 * Real.pi),
      ∫⁻ a' in Set.Ioc 0 (2 * Real.pi), ∫⁻ b' in Set.Ioc 0 (2 * Real.pi),
        ‖f (circleMap 0 (r / 4) a, circleMap 0 (r / 4) b)
          (circleMap 0 (r / 4) a', circleMap 0 (r / 4) b')‖ₑ := by
  have hR : 0 < r / 4 := by positivity
  have hsm : ∀ {q : ℂ}, ‖q‖ ≤ r / 8 → ‖q‖ ≤ r / 4 / 2 := fun h => h.trans_eq (by ring)
  have hle : ∀ {q : ℂ}, ‖q‖ ≤ r / 8 → ‖q‖ ≤ r / 4 := fun h => h.trans (by linarith)
  have hc : ∀ θ : ℝ, ‖circleMap 0 (r / 4) θ‖ ≤ r / 4 := fun θ => by
    rw [norm_circleMap_zero, abs_of_pos hR]
  obtain ⟨k1, k2⟩ := k
  obtain ⟨l1, l2⟩ := k'
  have h1 := (s6a_norm_le_cnorm2 (k1, k2)).1.trans hk
  have h2 := (s6a_norm_le_cnorm2 (k1, k2)).2.trans hk
  have h3 := (s6a_norm_le_cnorm2 (l1, l2)).1.trans hk'
  have h4 := (s6a_norm_le_cnorm2 (l1, l2)).2.trans hk'
  dsimp only at h1 h2 h3 h4
  have hball : ∀ {q : ℂ}, q ∈ Metric.closedBall (0 : ℂ) (r / 4) → ‖q‖ ≤ r / 4 := fun h =>
    mem_closedBall_zero_iff.mp h
  refine (s6a_circle_bound hR ((hf.1 k2 l1 l2).mono fun q hq =>
    ⟨s6a_cnorm2_lt hr (hball hq) (hle h2), s6a_cnorm2_lt hr (hle h3) (hle h4)⟩) (hsm h1)).trans
    (lintegral_mono fun a => ?_)
  refine (s6a_circle_bound hR ((hf.2.1 (circleMap 0 (r / 4) a) l1 l2).mono fun q hq =>
    ⟨s6a_cnorm2_lt hr (hc a) (hball hq), s6a_cnorm2_lt hr (hle h3) (hle h4)⟩) (hsm h2)).trans
    (lintegral_mono fun b => ?_)
  refine (s6a_circle_bound hR ((hf.2.2.1 (circleMap 0 (r / 4) a) (circleMap 0 (r / 4) b) l2).mono fun q hq =>
    ⟨s6a_cnorm2_lt hr (hc a) (hc b), s6a_cnorm2_lt hr (hball hq) (hle h4)⟩) (hsm h3)).trans
    (lintegral_mono fun a' => ?_)
  exact s6a_circle_bound hR ((hf.2.2.2 (circleMap 0 (r / 4) a) (circleMap 0 (r / 4) b)
    (circleMap 0 (r / 4) a')).mono fun q hq =>
    ⟨s6a_cnorm2_lt hr (hc a) (hc b), s6a_cnorm2_lt hr (hc a') (hball hq)⟩) (hsm h4)

/-- A bound on the total variation for every fixed `(k, k')` gives a bound for measurable small `k, k'` that depend on the
integration variable. -/
private lemma s6a_tv_variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν] {r C : ℝ} (hr : 0 < r)
    (hC : 0 ≤ C) {G : Ω → CVec2 → CVec2 → ℂ} (hGm : Measurable fun q : Ω × CVec2 × CVec2 => G q.1 q.2.1 q.2.2)
    (hGh : ∀ ω, SeparateHolo4 r (G ω))
    (hGt : ∀ k k' : CVec2, cnorm2 k < r → cnorm2 k' < r →
      Integrable (fun ω => G ω k k') ν ∧ ∫ ω, ‖G ω k k'‖ ∂ν ≤ C)
    {κ κ' : Ω → CVec2} (hκm : Measurable κ) (hκm' : Measurable κ') (hκ : ∀ ω, cnorm2 (κ ω) ≤ r / 8)
    (hκ' : ∀ ω, cnorm2 (κ' ω) ≤ r / 8) :
    Integrable (fun ω => G ω (κ ω) (κ' ω)) ν ∧ ∫ ω, ‖G ω (κ ω) (κ' ω)‖ ∂ν ≤ (2 * Real.pi) ^ 4 * C := by
  have hc : ∀ θ : ℝ, ‖circleMap 0 (r / 4) θ‖ ≤ r / 4 := fun θ => by
    rw [norm_circleMap_zero, abs_of_pos (by positivity : 0 < r / 4)]
  have hcm : Measurable (circleMap 0 (r / 4)) := (continuous_circleMap 0 (r / 4)).measurable
  have hm : Measurable (fun ω => G ω (κ ω) (κ' ω)) := hGm.comp (measurable_id.prodMk (hκm.prodMk hκm'))
  -- The density on the torus, with all five variables.
  let H : Ω → ℝ → ℝ → ℝ → ℝ → ENNReal := fun ω a b a' b' =>
    ‖G ω (circleMap 0 (r / 4) a, circleMap 0 (r / 4) b) (circleMap 0 (r / 4) a', circleMap 0 (r / 4) b')‖ₑ
  have hHm : Measurable (fun q : ((((Ω × ℝ) × ℝ) × ℝ) × ℝ) => H q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) :=
    (hGm.comp (measurable_fst.fst.fst.fst.prodMk
      (((hcm.comp measurable_fst.fst.fst.snd).prodMk (hcm.comp measurable_fst.fst.snd)).prodMk
        ((hcm.comp measurable_fst.snd).prodMk (hcm.comp measurable_snd))))).enorm
  let τ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hτ : τ Set.univ = ENNReal.ofReal (2 * Real.pi) := by
    simp [τ, Real.volume_Ioc]
  have h4 : Measurable (fun q : (((Ω × ℝ) × ℝ) × ℝ) => ∫⁻ b', H q.1.1.1 q.1.1.2 q.1.2 q.2 b' ∂τ) :=
    hHm.lintegral_prod_right'
  have h3 : Measurable (fun q : ((Ω × ℝ) × ℝ) => ∫⁻ a', ∫⁻ b', H q.1.1 q.1.2 q.2 a' b' ∂τ ∂τ) :=
    h4.lintegral_prod_right'
  have h2 : Measurable (fun q : (Ω × ℝ) => ∫⁻ b, ∫⁻ a', ∫⁻ b', H q.1 q.2 b a' b' ∂τ ∂τ ∂τ) :=
    h3.lintegral_prod_right'
  have hslice : ∀ a b a' b' : ℝ, ∫⁻ ω, H ω a b a' b' ∂ν ≤ ENNReal.ofReal C := by
    intro a b a' b'
    obtain ⟨hi, hb⟩ := hGt (circleMap 0 (r / 4) a, circleMap 0 (r / 4) b)
      (circleMap 0 (r / 4) a', circleMap 0 (r / 4) b') (s6a_cnorm2_lt hr (hc a) (hc b)) (s6a_cnorm2_lt hr (hc a') (hc b'))
    dsimp only [H]
    rw [← ofReal_integral_norm_eq_lintegral_enorm hi]
    exact ENNReal.ofReal_le_ofReal hb
  have hconst : ∀ {g : ℝ → ENNReal} {c : ENNReal}, (∀ t, g t ≤ c) → ∫⁻ t, g t ∂τ ≤ ENNReal.ofReal (2 * Real.pi) * c := by
    intro g c hg
    refine (lintegral_mono hg).trans_eq ?_
    rw [lintegral_const, hτ, mul_comm]
  have hfin : ∫⁻ ω, ‖G ω (κ ω) (κ' ω)‖ₑ ∂ν ≤ ENNReal.ofReal ((2 * Real.pi) ^ 4 * C) := by
    have e : ENNReal.ofReal ((2 * Real.pi) ^ 4 * C) = ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (2 * Real.pi) *
        (ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal C))) := by
      have hp : 0 ≤ 2 * Real.pi := by positivity
      simp only [← ENNReal.ofReal_mul hp]; congr 1; ring
    rw [e]
    calc _ ≤ ∫⁻ ω, ∫⁻ a, ∫⁻ b, ∫⁻ a', ∫⁻ b', H ω a b a' b' ∂τ ∂τ ∂τ ∂τ ∂ν :=
          lintegral_mono fun ω => s6a_torus_bound hr (hGh ω) (hκ ω) (hκ' ω)
      _ = ∫⁻ a, ∫⁻ ω, ∫⁻ b, ∫⁻ a', ∫⁻ b', H ω a b a' b' ∂τ ∂τ ∂τ ∂ν ∂τ :=
          lintegral_lintegral_swap h2.aemeasurable
      _ ≤ _ := hconst fun a => by
          rw [lintegral_lintegral_swap (f := fun ω b => ∫⁻ a', ∫⁻ b', H ω a b a' b' ∂τ ∂τ)
            (h3.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd :
              Measurable fun q : Ω × ℝ => ((q.1, a), q.2))).aemeasurable]
          refine hconst fun b => ?_
          rw [lintegral_lintegral_swap (f := fun ω a' => ∫⁻ b', H ω a b a' b' ∂τ)
            (h4.comp (((measurable_fst.prodMk measurable_const).prodMk measurable_const).prodMk measurable_snd :
              Measurable fun q : Ω × ℝ => (((q.1, a), b), q.2))).aemeasurable]
          refine hconst fun a' => ?_
          rw [lintegral_lintegral_swap (f := fun ω b' => H ω a b a' b')
            (hHm.comp ((((measurable_fst.prodMk measurable_const).prodMk measurable_const).prodMk
              measurable_const).prodMk measurable_snd :
              Measurable fun q : Ω × ℝ => ((((q.1, a), b), a'), q.2))).aemeasurable]
          exact hconst fun b' => hslice a b a' b'
  have hint : Integrable (fun ω => G ω (κ ω) (κ' ω)) ν :=
    ⟨hm.aestronglyMeasurable, hfin.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [integral_norm_eq_lintegral_enorm hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfin

/-- The test function times the two kernels, for small momenta that may depend on `P`. -/
private lemma s6a_kernels_variable (S : LSZDoubleSystem) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ (z : ℂ) (κ κ' : Vec2 → CVec2) (χ : Vec2 → ℂ) (Mχ : ℝ), ‖z - (2 * S.m : ℂ)‖ < δ →
      (∀ P, cnorm2 (κ P) < δ) → (∀ P, cnorm2 (κ' P) < δ) → (∀ P, ‖χ P‖ ≤ Mχ) → (∀ P, ¬ norm2 P < δ → χ P = 0) →
      ∀ (P : Vec2) (u v : ℝ),
        ‖χ P * lszKernelL z (comegaPlus S.m P (κ P)) (comegaMinus S.m P (κ P)) (S.s - u) *
          lszKernelL z (comegaPlus S.m P (κ' P)) (comegaMinus S.m P (κ' P)) (S.s' - v)‖ ≤
          Mχ * M * Real.exp (S.c_J / 2 * (|u| + |v|)) := by
  obtain ⟨δ, hδ, hker⟩ := s6a_kernelL_near S.hm_pos (half_pos S.hcJ)
  obtain ⟨M₁, hM₁, hL₁⟩ := hker S.s
  obtain ⟨M₂, hM₂, hL₂⟩ := hker S.s'
  refine ⟨δ, M₁ * M₂, hδ, by positivity, fun z κ κ' χ Mχ hz hκ hκ' hχb hχs P u v => ?_⟩
  have hMχ : 0 ≤ Mχ := (norm_nonneg _).trans (hχb P)
  by_cases hP : norm2 P < δ
  · have h1 := hL₁ z P (κ P) u hz hP (hκ P)
    have h2 := hL₂ z P (κ' P) v hz hP (hκ' P)
    rw [norm_mul, norm_mul]
    calc _ ≤ Mχ * (M₁ * Real.exp (S.c_J / 2 * |u|)) * (M₂ * Real.exp (S.c_J / 2 * |v|)) := by
          gcongr; exact hχb P
      _ = _ := by rw [mul_add, Real.exp_add]; ring
  · rw [hχs P hP, zero_mul, zero_mul, norm_zero]; positivity

private lemma s6a_measurable_kernels_variable (S : LSZDoubleSystem) (z : ℂ) {κ κ' : Vec2 → CVec2} {χ : Vec2 → ℂ}
    (hκ : Measurable κ) (hκ' : Measurable κ') (hχ : Measurable χ) {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Vec2}
    (hf : Measurable f) :
    Measurable (fun t : (ℝ × ℝ) × Ω => χ (f t.2) *
      lszKernelL z (comegaPlus S.m (f t.2) (κ (f t.2))) (comegaMinus S.m (f t.2) (κ (f t.2))) (S.s - t.1.1) *
      lszKernelL z (comegaPlus S.m (f t.2) (κ' (f t.2))) (comegaMinus S.m (f t.2) (κ' (f t.2))) (S.s' - t.1.2)) := by
  have hf' : Measurable (fun t : (ℝ × ℝ) × Ω => f t.2) := hf.comp measurable_snd
  exact ((hχ.comp hf').mul (s6a_measurable_L_var S.m S.s z hf' (hκ.comp hf') measurable_fst.fst)).mul
    (s6a_measurable_L_var S.m S.s' z hf' (hκ'.comp hf') measurable_fst.snd)

/-- Joint integrability with the regular density `R_J`, for small momenta that may depend on `P`. -/
private lemma s6a_R_variable (S : LSZDoubleSystem) {z : ℂ} {κ κ' : Vec2 → CVec2} {χ : Vec2 → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hz : z ∈ Metric.ball (2 * S.m : ℂ) S.r₀) (hκ : Measurable κ) (hκ' : Measurable κ') (hχ : Measurable χ)
    (hκb : ∀ P, cnorm2 (κ P) ≤ S.r₀ / 8) (hκb' : ∀ P, cnorm2 (κ' P) ≤ S.r₀ / 8)
    (hF : ∀ (P : Vec2) (u v : ℝ), ‖χ P * lszKernelL z (comegaPlus S.m P (κ P)) (comegaMinus S.m P (κ P)) (S.s - u) *
      lszKernelL z (comegaPlus S.m P (κ' P)) (comegaMinus S.m P (κ' P)) (S.s' - v)‖ ≤
        M * Real.exp (S.c_J / 2 * (|u| + |v|))) :
    Integrable (fun t : (ℝ × ℝ) × Vec2 => χ t.2 *
      lszKernelL z (comegaPlus S.m t.2 (κ t.2)) (comegaMinus S.m t.2 (κ t.2)) (S.s - t.1.1) *
      lszKernelL z (comegaPlus S.m t.2 (κ' t.2)) (comegaMinus S.m t.2 (κ' t.2)) (S.s' - t.1.2) *
      S.R_J z t.2 t.1.1 t.1.2 (κ t.2) (κ' t.2)) (volume.prod S.μ_R) := by
  have hR := fun uv : ℝ × ℝ => s6a_tv_variable (ν := S.μ_R) S.hr₀
    (mul_nonneg S.hCJ.le (Real.exp_pos (-S.c_J * (|uv.1| + |uv.2|))).le)
    (G := fun P k k' => S.R_J z P uv.1 uv.2 k k')
    (S.hR_meas.comp (show Measurable (fun q : Vec2 × CVec2 × CVec2 =>
      (z, q.1, uv.1, uv.2, q.2.1, q.2.2)) by fun_prop))
    (fun P => S.hR_holo_k z hz P uv.1 uv.2)
    (fun k k' hk hk' => (S.hR_props k k' hk hk').2.2 z hz uv.1 uv.2) hκ hκ' hκb hκb'
  exact s6a_joint_of_tv S.hcJ (C := (2 * Real.pi) ^ 4 * S.C_J) hM _
    (fun t : (ℝ × ℝ) × Vec2 => S.R_J z t.2 t.1.1 t.1.2 (κ t.2) (κ' t.2))
    (s6a_measurable_kernels_variable S z hκ hκ' hχ measurable_id)
    (S.hR_meas.comp (measurable_const.prodMk (measurable_snd.prodMk (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk ((hκ.comp measurable_snd).prodMk (hκ'.comp measurable_snd)))))))
    (fun uv => (hR uv).1) (fun uv => (hR uv).2.trans_eq (by ring))
    (fun uv => Eventually.of_forall fun P => hF P uv.1 uv.2)

/-- Joint integrability with the spectral density `ν_J`, for small momenta that may depend on the spatial momentum. -/
private lemma s6a_ν_variable (S : LSZDoubleSystem) {z : ℂ} {κ κ' : Vec2 → CVec2} {χ : Vec2 → ℂ} {M r : ℝ} (hM : 0 ≤ M)
    (hz : z ∈ slitDisk (2 * S.m) r) (hκ : Measurable κ) (hκ' : Measurable κ') (hχ : Measurable χ)
    (hκb : ∀ P, cnorm2 (κ P) ≤ S.r₀ / 8) (hκb' : ∀ P, cnorm2 (κ' P) ≤ S.r₀ / 8)
    (hF : ∀ (P : Vec2) (u v : ℝ), ‖χ P * lszKernelL z (comegaPlus S.m P (κ P)) (comegaMinus S.m P (κ P)) (S.s - u) *
      lszKernelL z (comegaPlus S.m P (κ' P)) (comegaMinus S.m P (κ' P)) (S.s' - v)‖ ≤
        M * Real.exp (S.c_J / 2 * (|u| + |v|))) :
    Integrable (fun t : (ℝ × ℝ) × (ℝ × Vec2) => χ t.2.2 *
      lszKernelL z (comegaPlus S.m t.2.2 (κ t.2.2)) (comegaMinus S.m t.2.2 (κ t.2.2)) (S.s - t.1.1) *
      lszKernelL z (comegaPlus S.m t.2.2 (κ' t.2.2)) (comegaMinus S.m t.2.2 (κ' t.2.2)) (S.s' - t.1.2) *
      S.ν_J t.2 t.1.1 t.1.2 (κ t.2.2) (κ' t.2.2) / ((t.2.1 : ℂ) - z))
      (volume.prod (S.μ_S.restrict (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)))) := by
  obtain ⟨d, hd, hcut⟩ := s6a_cut_distance hz
  have hν := fun uv : ℝ × ℝ => s6a_tv_variable
    (ν := S.μ_S.restrict (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2))) S.hr₀
    (mul_nonneg S.hCJ.le (Real.exp_pos (-S.c_J * (|uv.1| + |uv.2|))).le)
    (G := fun q k k' => S.ν_J q uv.1 uv.2 k k')
    (S.hν_meas.comp (show Measurable (fun q : (ℝ × Vec2) × CVec2 × CVec2 =>
      (q.1, uv.1, uv.2, q.2.1, q.2.2)) by fun_prop))
    (fun q => S.hν_holo_k q uv.1 uv.2)
    (fun k k' hk hk' => (S.hν_props k k' hk hk').2 uv.1 uv.2)
    (hκ.comp measurable_snd) (hκ'.comp measurable_snd) (fun q => hκb q.2) (fun q => hκb' q.2)
  refine (s6a_joint_of_tv S.hcJ (M := M / d) (C := (2 * Real.pi) ^ 4 * S.C_J) (by positivity) _
    (fun t : (ℝ × ℝ) × (ℝ × Vec2) => S.ν_J t.2 t.1.1 t.1.2 (κ t.2.2) (κ' t.2.2))
    ((s6a_measurable_kernels_variable S z hκ hκ' hχ measurable_snd).div
      (by fun_prop : Measurable fun t : (ℝ × ℝ) × (ℝ × Vec2) => (t.2.1 : ℂ) - z))
    (S.hν_meas.comp (measurable_snd.prodMk (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
      ((hκ.comp measurable_snd.snd).prodMk (hκ'.comp measurable_snd.snd))))))
    (fun uv => (hν uv).1) (fun uv => (hν uv).2.trans_eq (by ring)) (fun uv => ?_)).congr
    (Eventually.of_forall fun t => ?_)
  · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq
    simp only [Pi.div_apply]
    rw [norm_div, show M / d * Real.exp (S.c_J / 2 * (|uv.1| + |uv.2|)) =
      M * Real.exp (S.c_J / 2 * (|uv.1| + |uv.2|)) / d by ring]
    exact div_le_div₀ (by positivity) (hF q.2 uv.1 uv.2) hd (hcut q.1 hq.1.1)
  · simp only [Pi.div_apply]; ring

/-- Both iterated integrals of `ATest z φ k k'` converge absolutely, on `(u, v, P)` for the product of Lebesgue measure
with `μ_R` and on `(u, v, q)` for the product with the restriction of `μ_S`. -/
theorem sec6_ATest_integrals_converge (S : LSZDoubleSystem) :
    ∃ r : ℝ, 0 < r ∧ r ≤ S.r₀ ∧ ∀ (z : ℂ) (k k' : CVec2), z ∈ slitDisk (2 * S.m) r → cnorm2 k < r → cnorm2 k' < r →
      ∀ φ : Vec2 → ℂ, Measurable φ → (∃ Mφ : ℝ, ∀ P, ‖φ P‖ ≤ Mφ) → (∀ P, ¬ norm2 P < r → φ P = 0) →
        Integrable (fun t : (ℝ × ℝ) × Vec2 => φ t.2 *
          lszKernelL z (comegaPlus S.m t.2 k) (comegaMinus S.m t.2 k) (S.s - t.1.1) *
          lszKernelL z (comegaPlus S.m t.2 k') (comegaMinus S.m t.2 k') (S.s' - t.1.2) *
          S.R_J z t.2 t.1.1 t.1.2 k k') (volume.prod S.μ_R) ∧
        Integrable (fun t : (ℝ × ℝ) × (ℝ × Vec2) => φ t.2.2 *
          lszKernelL z (comegaPlus S.m t.2.2 k) (comegaMinus S.m t.2.2 k) (S.s - t.1.1) *
          lszKernelL z (comegaPlus S.m t.2.2 k') (comegaMinus S.m t.2.2 k') (S.s' - t.1.2) *
          S.ν_J t.2 t.1.1 t.1.2 k k' / ((t.2.1 : ℂ) - z))
          (volume.prod (S.μ_S.restrict (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)))) := by
  have hr₀ := S.hr₀
  obtain ⟨δ, M, hδ, hM, hb⟩ := s6a_kernels_variable S
  refine ⟨min δ (S.r₀ / 8), lt_min hδ (by positivity), (min_le_right _ _).trans (by linarith),
    fun z k k' hz hk hk' φ hφm ⟨Mφ, hφb⟩ hφs => ?_⟩
  have hrδ : min δ (S.r₀ / 8) ≤ δ := min_le_left _ _
  have hr8 : min δ (S.r₀ / 8) ≤ S.r₀ / 8 := min_le_right _ _
  have hMφ : 0 ≤ Mφ := (norm_nonneg _).trans (hφb (0, 0))
  have hzn := s6a_slitDisk_norm hz
  have hF := hb z (fun _ => k) (fun _ => k') φ Mφ (hzn.trans_le hrδ) (fun _ => hk.trans_le hrδ)
    (fun _ => hk'.trans_le hrδ) hφb (fun P hP => hφs P fun h => hP (h.trans_le hrδ))
  have hball : z ∈ Metric.ball (2 * S.m : ℂ) S.r₀ := by
    rw [Metric.mem_ball, Complex.dist_eq]; linarith
  exact ⟨s6a_R_variable (κ := fun _ => k) (κ' := fun _ => k') (χ := φ) S (mul_nonneg hMφ hM.le) hball
      measurable_const measurable_const hφm (fun _ => hk.le.trans hr8) (fun _ => hk'.le.trans hr8) hF,
    s6a_ν_variable (κ := fun _ => k) (κ' := fun _ => k') (χ := φ) S (mul_nonneg hMφ hM.le) hz
      measurable_const measurable_const hφm (fun _ => hk.le.trans hr8) (fun _ => hk'.le.trans hr8) hF⟩

/-- Both iterated integrals of `FTest z φ k k'` converge absolutely when the support of `φ` keeps a positive distance to the
zeros of `Ω - z` and `Ω' - z`. -/
private lemma s6a_FTest_of_separation (S : LSZDoubleSystem) :
    ∃ r : ℝ, 0 < r ∧ r ≤ S.r₀ ∧ r ≤ S.m / 2 ∧ ∀ (z : ℂ) (k k' : CVec2), z ∈ slitDisk (2 * S.m) r →
      cnorm2 k < r → cnorm2 k' < r →
      ∀ φ : Vec2 → ℂ, Measurable φ → (∃ Mφ : ℝ, ∀ P, ‖φ P‖ ≤ Mφ) → (∀ P, ¬ norm2 P < r → φ P = 0) →
        (∃ ρ : ℝ, 0 < ρ ∧ ∀ P, φ P ≠ 0 → ρ ≤ ‖comegaPlus S.m P k + comegaMinus S.m P k - z‖ ∧
          ρ ≤ ‖comegaPlus S.m P k' + comegaMinus S.m P k' - z‖) →
        Integrable (fun t : (ℝ × ℝ) × Vec2 => φ t.2 *
          lszKernelK z (comegaPlus S.m t.2 k) (comegaMinus S.m t.2 k) (S.s - t.1.1) *
          lszKernelK z (comegaPlus S.m t.2 k') (comegaMinus S.m t.2 k') (S.s' - t.1.2) *
          S.R_J z t.2 t.1.1 t.1.2 k k') (volume.prod S.μ_R) ∧
        Integrable (fun t : (ℝ × ℝ) × (ℝ × Vec2) => φ t.2.2 *
          lszKernelK z (comegaPlus S.m t.2.2 k) (comegaMinus S.m t.2.2 k) (S.s - t.1.1) *
          lszKernelK z (comegaPlus S.m t.2.2 k') (comegaMinus S.m t.2.2 k') (S.s' - t.1.2) *
          S.ν_J t.2 t.1.1 t.1.2 k k' / ((t.2.1 : ℂ) - z))
          (volume.prod (S.μ_S.restrict (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)))) := by
  obtain ⟨r, hr, hr0, hA⟩ := sec6_ATest_integrals_converge S
  have hm := S.hm_pos
  refine ⟨min r (S.m / 2), lt_min hr (by positivity), (min_le_left _ _).trans hr0, min_le_right _ _,
    fun z k k' hz hk hk' φ hφm ⟨Mφ, hφb⟩ hφs ⟨ρ, hρ, hsep⟩ => ?_⟩
  have hrr : min r (S.m / 2) ≤ r := min_le_left _ _
  have hMφ : 0 ≤ Mφ := (norm_nonneg _).trans (hφb (0, 0))
  let ψ : Vec2 → ℂ := fun P => φ P / ((comegaPlus S.m P k + comegaMinus S.m P k - z) *
    (comegaPlus S.m P k' + comegaMinus S.m P k' - z))
  have hψm : Measurable ψ := hφm.div
    ((((s6a_measurable_comegaPlus S.m k).add (s6a_measurable_comegaMinus S.m k)).sub measurable_const).mul
      (((s6a_measurable_comegaPlus S.m k').add (s6a_measurable_comegaMinus S.m k')).sub measurable_const))
  have hψb : ∀ P, ‖ψ P‖ ≤ Mφ / (ρ * ρ) := by
    intro P
    by_cases h0 : φ P = 0
    · simp only [ψ, h0, zero_div, norm_zero]; positivity
    · obtain ⟨h1, h2⟩ := hsep P h0
      simp only [ψ, norm_div, norm_mul]
      exact div_le_div₀ hMφ (hφb P) (by positivity) (mul_le_mul h1 h2 hρ.le (norm_nonneg _))
  have hpt : ∀ (P : Vec2) (u v : ℝ),
      ψ P * lszKernelL z (comegaPlus S.m P k) (comegaMinus S.m P k) (S.s - u) *
        lszKernelL z (comegaPlus S.m P k') (comegaMinus S.m P k') (S.s' - v) =
      φ P * lszKernelK z (comegaPlus S.m P k) (comegaMinus S.m P k) (S.s - u) *
        lszKernelK z (comegaPlus S.m P k') (comegaMinus S.m P k') (S.s' - v) := by
    intro P u v
    by_cases h0 : φ P = 0
    · simp [ψ, h0]
    · obtain ⟨h1, h2⟩ := hsep P h0
      have hne : ∀ w : ℂ, ρ ≤ ‖w - z‖ → z ≠ w := fun w hw h => by
        rw [h, sub_self, norm_zero] at hw; linarith
      rw [sec6_lszKernelK_eq_div_L _ _ _ _ (hne _ h1), sec6_lszKernelK_eq_div_L _ _ _ _ (hne _ h2)]
      simp only [ψ, div_eq_mul_inv, mul_inv]; ring
  obtain ⟨h1, h2⟩ := hA z k k' ⟨Metric.ball_subset_ball hrr hz.1, hz.2⟩ (hk.trans_le hrr) (hk'.trans_le hrr) ψ hψm
    ⟨_, hψb⟩ (fun P hP => by simp only [ψ, hφs P fun h => hP (h.trans_le hrr), zero_div])
  refine ⟨h1.congr (Eventually.of_forall fun t => ?_), h2.congr (Eventually.of_forall fun t => ?_)⟩
  · dsimp only; rw [hpt]
  · dsimp only; rw [hpt]

/-- Both iterated integrals of `FTest z φ k k'` converge absolutely in the two cases that Lemma 6.1 uses: for real
`k, k'` at every point of the slit disk, and for complex `k, k'` when `z` avoids `Ω` and `Ω'` for all `|P| < r₀`. -/
theorem sec6_FTest_integrals_converge (S : LSZDoubleSystem) :
    ∃ r : ℝ, 0 < r ∧ r ≤ S.r₀ ∧ ∀ (z : ℂ) (k k' : CVec2), z ∈ slitDisk (2 * S.m) r → cnorm2 k < r → cnorm2 k' < r →
      ((∃ p p' : Vec2, k = ofRealVec2 p ∧ k' = ofRealVec2 p') ∨
        ∀ P, norm2 P < S.r₀ → z ≠ comegaPlus S.m P k + comegaMinus S.m P k ∧
          z ≠ comegaPlus S.m P k' + comegaMinus S.m P k') →
      ∀ φ : Vec2 → ℂ, Measurable φ → (∃ Mφ : ℝ, ∀ P, ‖φ P‖ ≤ Mφ) → (∀ P, ¬ norm2 P < r → φ P = 0) →
        Integrable (fun t : (ℝ × ℝ) × Vec2 => φ t.2 *
          lszKernelK z (comegaPlus S.m t.2 k) (comegaMinus S.m t.2 k) (S.s - t.1.1) *
          lszKernelK z (comegaPlus S.m t.2 k') (comegaMinus S.m t.2 k') (S.s' - t.1.2) *
          S.R_J z t.2 t.1.1 t.1.2 k k') (volume.prod S.μ_R) ∧
        Integrable (fun t : (ℝ × ℝ) × (ℝ × Vec2) => φ t.2.2 *
          lszKernelK z (comegaPlus S.m t.2.2 k) (comegaMinus S.m t.2.2 k) (S.s - t.1.1) *
          lszKernelK z (comegaPlus S.m t.2.2 k') (comegaMinus S.m t.2.2 k') (S.s' - t.1.2) *
          S.ν_J t.2 t.1.1 t.1.2 k k' / ((t.2.1 : ℂ) - z))
          (volume.prod (S.μ_S.restrict (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)))) := by
  obtain ⟨r, hr, hr0, hrm, hF⟩ := s6a_FTest_of_separation S
  have hm := S.hm_pos
  refine ⟨r / 2, half_pos hr, by linarith, fun z k k' hz hk hk' hcase φ hφm hφb hφs => ?_⟩
  have hrr : r / 2 ≤ r := by linarith
  refine hF z k k' ⟨Metric.ball_subset_ball hrr hz.1, hz.2⟩ (hk.trans_le hrr) (hk'.trans_le hrr) φ hφm hφb
    (fun P hP => hφs P fun h => hP (h.trans_le hrr)) ?_
  rcases hcase with ⟨p, p', rfl, rfl⟩ | havoid
  · have hoff : z.im ≠ 0 ∨ z.re < 2 * S.m := by
      by_cases him : z.im = 0
      · exact Or.inr (by by_contra h; exact hz.2 ⟨him, not_lt.mp h⟩)
      · exact Or.inl him
    obtain ⟨ρ₁, h1, h1'⟩ := sec6_real_momenta_slitDisk_pole_separation S.m hm z hoff p
    obtain ⟨ρ₂, h2, h2'⟩ := sec6_real_momenta_slitDisk_pole_separation S.m hm z hoff p'
    exact ⟨min ρ₁ ρ₂, lt_min h1 h2, fun P _ =>
      ⟨(min_le_left _ _).trans (h1' P), (min_le_right _ _).trans (h2' P)⟩⟩
  · obtain ⟨ρ, hρ, hsep⟩ := sec6_closedBall_pole_separation S.m (r / 2) hm (by linarith) k k'
      (hk.le.trans (by linarith)) (hk'.le.trans (by linarith)) z
      (fun P hP => havoid P (lt_of_le_of_lt hP (by linarith)))
    refine ⟨ρ, hρ, fun P h0 => hsep P ?_⟩
    by_contra hP
    exact h0 (hφs P fun h => hP h.le)

/-! #### Part 7: The integrals in `FVal` and the Cauchy integral over the shortened cut -/

/-- The integral over `(T, y, y')` in `FVal z P s k s' k'` converges absolutely for all real `0 < z < 2m`, all real
`P, k, k'` and all `s, s'`. -/
theorem sec6_FVal_integral_converges (S : FixedDiskSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (z : ℝ) (hz0 : 0 < z) (hz : z < 2 * S.m) (P k k' : Vec2) (s s' : ℝ) :
    Integrable (fun p : ℝ × Vec2 × Vec2 =>
      Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 (ofRealVec2 k) (ofRealVec2 p.2.1) -
        Complex.I * cdot2 (ofRealVec2 k') (ofRealVec2 p.2.2)) *
      fixedDiskCT S.fourCurrent.Upsi_dens p.1 P s p.2.1 s' p.2.2) volume := by
  obtain ⟨hψ, hψs⟩ := psiKernel_smooth_compact S.fourCurrent
  have h := (sec6_smeared_integrable_and_conv z S.fourCurrent.psiKernel hψ hψs S.fourCurrent.D_dens
    (Measure.measurable_rnDeriv S.fourCurrent.μ_D volume).ennreal_toReal (fun _ => ENNReal.toReal_nonneg)
    (sec6_D_exp_z_integrable S.fourCurrent E z hz0 (by rwa [S.hfc_m])) P k k' s s').1
  have h1 := (measurePreserving_lszInnerSwapEquiv.integrable_comp_emb
    lszInnerSwapEquiv.measurableEmbedding).mpr h
  -- The integrand in the variables `((T, y, y'), X)`.
  let U : (ℝ × Vec2 × Vec2) × Vec2 → ℝ := fun w =>
    S.fourCurrent.Upsi_dens (pairCoordsDiffFun ((w.1.1, s, s'), (w.2, w.1.2.1, w.1.2.2)))
  have hU : AEStronglyMeasurable U volume := by
    -- `U` is the smeared density along a measurable family, so it is measurable.
    have hKm := hψ.continuous.measurable
    have hDm : Measurable S.fourCurrent.D_dens :=
      (Measure.measurable_rnDeriv S.fourCurrent.μ_D volume).ennreal_toReal
    have hp : Measurable (fun a : ((ℝ × Vec2 × Vec2) × Vec2) × (Vec3 × Vec3 × Vec3 × Vec3) =>
        pairCoordsDiffFun ((a.1.1.1, s, s'), (a.1.2, a.1.1.2.1, a.1.1.2.2))) := by
      unfold pairCoordsDiffFun pairCoords sub3; dsimp only; fun_prop
    have hsub : Measurable (fun a : Vec3 × Vec3 => sub3 a.1 a.2) := by unfold sub3; fun_prop
    have hneg : Measurable neg3 := by unfold neg3; fun_prop
    have hy4 : Measurable (fun a : ((ℝ × Vec2 × Vec2) × Vec2) × (Vec3 × Vec3 × Vec3 × Vec3) => neg3 a.2.2.2.2) :=
      hneg.comp measurable_snd.snd.snd.snd
    have harg := (hsub.comp ((hsub.comp (hp.fst.prodMk measurable_snd.fst)).prodMk hy4)).prodMk
      ((hsub.comp ((hsub.comp (hp.snd.fst.prodMk measurable_snd.snd.fst)).prodMk hy4)).prodMk
        (hsub.comp ((hsub.comp (hp.snd.snd.prodMk measurable_snd.snd.snd.fst)).prodMk hy4)))
    exact ((((((hKm.comp measurable_snd.fst).mul (hKm.comp measurable_snd.snd.fst)).mul
      (hKm.comp measurable_snd.snd.snd.fst)).mul (hKm.comp measurable_snd.snd.snd.snd)).mul
      (measurable_const.mul (hDm.comp harg))).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  have hfull : Integrable (fun w : (ℝ × Vec2 × Vec2) × Vec2 =>
      Complex.exp ((z : ℂ) * (w.1.1 : ℂ) + Complex.I * cdot2 (ofRealVec2 k) (ofRealVec2 w.1.2.1) -
        Complex.I * cdot2 (ofRealVec2 k') (ofRealVec2 w.1.2.2)) *
      (Complex.exp (-Complex.I * ((dot2 P w.2 : ℝ) : ℂ)) * (U w : ℂ))) volume := by
    refine h1.mono' ((Continuous.aestronglyMeasurable (by unfold cdot2 ofRealVec2; fun_prop)).mul
      ((Continuous.aestronglyMeasurable (by unfold dot2; fun_prop)).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hU))) (Eventually.of_forall fun w => ?_)
    have hre1 : ((z : ℂ) * (w.1.1 : ℂ) + Complex.I * cdot2 (ofRealVec2 k) (ofRealVec2 w.1.2.1) -
        Complex.I * cdot2 (ofRealVec2 k') (ofRealVec2 w.1.2.2)).re = z * w.1.1 := by
      simp [cdot2, ofRealVec2, Complex.mul_re, Complex.sub_re, Complex.add_re]
    have hre2 : (-Complex.I * ((dot2 P w.2 : ℝ) : ℂ)).re = 0 := by simp
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, hre1, hre2, Real.exp_zero, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact le_rfl
  refine hfull.integral_prod_left.congr (Eventually.of_forall fun p => ?_)
  dsimp only [U]
  rw [integral_const_mul]
  rfl

/-- For real `0 < z < 2m`, real `k, k'` and every integrable measurable `φ` the function `P ↦ φ P * FVal z P s k s' k'` is
integrable. -/
theorem sec6_tested_FVal_integral_converges (S : LSZDoubleSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (TF : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S.fixedDisk SL) (z : ℝ) (hz0 : 0 < z) (hz : z < 2 * S.m) (k k' : Vec2)
    (φ : Vec2 → ℂ) (hφm : Measurable φ) (hφ : Integrable φ volume) :
    Integrable (fun P : Vec2 => φ P *
      S.fixedDisk.FVal (z : ℂ) P S.s (ofRealVec2 k) S.s' (ofRealVec2 k')) volume := by
  have hm := S.hm_pos
  let N : Vec2 → ℂ := fun P =>
    ((comegaPlus S.m P (ofRealVec2 k) + comegaMinus S.m P (ofRealVec2 k) - (z : ℂ)) *
      (comegaPlus S.m P (ofRealVec2 k') + comegaMinus S.m P (ofRealVec2 k') - (z : ℂ)))⁻¹
  have hNm : Measurable N :=
    ((((s6a_measurable_comegaPlus S.m _).add (s6a_measurable_comegaMinus S.m _)).sub measurable_const).mul
      (((s6a_measurable_comegaPlus S.m _).add (s6a_measurable_comegaMinus S.m _)).sub measurable_const)).inv
  have hlow : ∀ P q : Vec2, 2 * S.m - z ≤
      ‖comegaPlus S.m P (ofRealVec2 q) + comegaMinus S.m P (ofRealVec2 q) - (z : ℂ)‖ := by
    intro P q
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith [(sec6_comega_real_momenta_ge S.m hm P q).2]
  have hgap : 0 < 2 * S.m - z := by linarith
  have hNb : ∀ P, ‖N P‖ ≤ ((2 * S.m - z) * (2 * S.m - z))⁻¹ := fun P => by
    simp only [N, norm_inv, norm_mul]
    exact inv_anti₀ (by positivity) (mul_le_mul (hlow P k) (hlow P k') hgap.le (norm_nonneg _))
  have hψ : Integrable (fun P => φ P * N P) volume :=
    hφ.mul_bdd (c := ((2 * S.m - z) * (2 * S.m - z))⁻¹) hNm.aestronglyMeasurable (Eventually.of_forall hNb)
  refine ((sec6_ADensity_integral_converges_real S E TF SL PS z hz0 hz k k').2 (fun P => φ P * N P)
    (hφm.mul hNm) hψ).congr (Eventually.of_forall fun P => ?_)
  have h62 : S.fixedDisk.FVal (z : ℂ) P S.s (ofRealVec2 k) S.s' (ofRealVec2 k') = _ :=
    (sec6_psi_subthreshold_eq S E z hz0 hz P k k').2
  dsimp only [N]
  rw [h62, div_eq_mul_inv]
  ring

/-- The Cauchy integral over a shortened cut `[2m, B₁]` converges absolutely at every point off the cut, for every density
`ρ` that is integrable there and every bounded measurable `φ`. -/
theorem sec6_cauchy_integral_converges (S : LSZDoubleSystem) {r B₁ Mφ : ℝ} {z : ℂ} (hz : z ∈ slitDisk (2 * S.m) r)
    (ρ : ℝ × Vec2 → ℂ) (hρ : IntegrableOn ρ (Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2)) S.μ_S)
    (φ : Vec2 → ℂ) (hφm : Measurable φ) (hφb : ∀ P, ‖φ P‖ ≤ Mφ) :
    IntegrableOn (fun q : ℝ × Vec2 => φ q.2 * ρ q / ((q.1 : ℂ) - z))
      (Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2)) S.μ_S := by
  obtain ⟨d, hd, hcut⟩ := s6a_cut_distance hz
  have hMφ : 0 ≤ Mφ := (norm_nonneg _).trans (hφb (0, 0))
  have hb : ∀ᵐ q : ℝ × Vec2 ∂(S.μ_S.restrict (Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2))),
      ‖φ q.2 / ((q.1 : ℂ) - z)‖ ≤ Mφ / d := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq
    rw [norm_div]; exact div_le_div₀ hMφ (hφb _) hd (hcut q.1 hq.1.1)
  exact (hρ.bdd_mul ((hφm.comp measurable_snd).div
    (by fun_prop : Measurable fun q : ℝ × Vec2 => (q.1 : ℂ) - z)).aestronglyMeasurable hb).congr
    (Eventually.of_forall fun q => by simp only [Pi.div_apply, Function.comp_apply]; ring)

/-! #### Part 8: The boosted integrals, where `k` and `k'` depend on `P` -/

/-- The boosted momenta, set to zero outside a ball, as measurable functions of `P`. -/
private lemma s6a_cut_boost (m r : ℝ) (z : ℂ)
    (hm : ∀ w : ℂ, Measurable (fun p : ℂ × Vec2 => complexBoostK m p.1 p.2 w)) :
    ∃ κ : ℂ → Vec2 → CVec2, (∀ w, Measurable (κ w)) ∧
      (∀ w P, norm2 P < r → κ w P = complexBoostK m z P w) ∧ (∀ w P, ¬ norm2 P < r → κ w P = (0, 0)) := by
  have hpair : Measurable (fun P : Vec2 => ((z, P) : ℂ × Vec2)) := measurable_const.prodMk measurable_id
  have hboost : ∀ w : ℂ, Measurable (fun P : Vec2 => complexBoostK m z P w) := by
    intro w
    have h := (hm w).comp hpair
    exact h
  refine ⟨fun w => (ball2 r).indicator fun P => complexBoostK m z P w, fun w => ?_, fun w P hP => ?_, fun w P hP => ?_⟩
  · exact Measurable.indicator (hboost w) (s6a_measurableSet_ball2 r)
  · exact Set.indicator_of_mem (show P ∈ ball2 r from hP) _
  · exact Set.indicator_of_notMem (show P ∉ ball2 r from hP) _

/-- Both iterated integrals of `lszDoubleATestBoosted χ z w₁ w₂` converge absolutely, for every `z` in a slit disk, all
angles `w₁, w₂` with imaginary parts below `1` and every bounded measurable `χ` that vanishes outside a small ball. -/
theorem sec6_ATestBoosted_integrals_converge (S : LSZDoubleSystem) :
    ∃ r : ℝ, 0 < r ∧ ∀ (z w₁ w₂ : ℂ), z ∈ slitDisk (2 * S.m) r → w₁ ∈ complexStrip 1 → w₂ ∈ complexStrip 1 →
      ∀ χ : Vec2 → ℝ, Measurable χ → (∃ Mχ : ℝ, ∀ P, |χ P| ≤ Mχ) → (∀ P, ¬ norm2 P < r → χ P = 0) →
        Integrable (fun t : (ℝ × ℝ) × Vec2 => (χ t.2 : ℂ) *
          lszKernelL z (comegaPlus S.m t.2 (complexBoostK S.m z t.2 w₁))
            (comegaMinus S.m t.2 (complexBoostK S.m z t.2 w₁)) (S.s - t.1.1) *
          lszKernelL z (comegaPlus S.m t.2 (complexBoostK S.m z t.2 w₂))
            (comegaMinus S.m t.2 (complexBoostK S.m z t.2 w₂)) (S.s' - t.1.2) *
          S.R_J z t.2 t.1.1 t.1.2 (complexBoostK S.m z t.2 w₁) (complexBoostK S.m z t.2 w₂))
          (volume.prod S.μ_R) ∧
        Integrable (fun t : (ℝ × ℝ) × (ℝ × Vec2) => (χ t.2.2 : ℂ) *
          lszKernelL z (comegaPlus S.m t.2.2 (complexBoostK S.m z t.2.2 w₁))
            (comegaMinus S.m t.2.2 (complexBoostK S.m z t.2.2 w₁)) (S.s - t.1.1) *
          lszKernelL z (comegaPlus S.m t.2.2 (complexBoostK S.m z t.2.2 w₂))
            (comegaMinus S.m t.2.2 (complexBoostK S.m z t.2.2 w₂)) (S.s' - t.1.2) *
          S.ν_J t.2 t.1.1 t.1.2 (complexBoostK S.m z t.2.2 w₁) (complexBoostK S.m z t.2.2 w₂) /
            ((t.2.1 : ℂ) - z))
          (volume.prod (S.μ_S.restrict (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)))) := by
  have hm := S.hm_pos
  have hr₀ := S.hr₀
  obtain ⟨δ, M, hδ, hM, hb⟩ := s6a_kernels_variable S
  obtain ⟨e, he, -, hbm, -, hbs, -⟩ := sec6_complexBoost_slit_and_upper_branch S.m (min (δ / 2) (S.r₀ / 8)) 1 hm
    (lt_min (half_pos hδ) (by positivity)) one_pos
  have hrP : 0 < Real.sqrt (e * (4 * S.m + e)) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨r, hr, hre, hrs, hrδ, hrr₀⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ e ∧ r ≤ Real.sqrt (e * (4 * S.m + e)) ∧ r ≤ δ ∧ r ≤ S.r₀ :=
    ⟨min (min e (Real.sqrt (e * (4 * S.m + e)))) (min δ S.r₀), lt_min (lt_min he hrP) (lt_min hδ hr₀),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨r, hr, ?_⟩
  intro z w₁ w₂ hz hw₁ hw₂ χ hχm hχe hχs
  obtain ⟨Mχ, hχb⟩ := hχe
  have hMχ : 0 ≤ Mχ := (abs_nonneg _).trans (hχb (0, 0))
  have hzn := s6a_slitDisk_norm hz
  have hball : z ∈ Metric.ball (2 * S.m : ℂ) S.r₀ := by
    rw [Metric.mem_ball, Complex.dist_eq]; exact hzn.trans_le hrr₀
  -- The boosted momenta, cut off outside the small ball.
  obtain ⟨κ, hκm, hκin, hκout⟩ := s6a_cut_boost S.m r z hbm
  have hκb : ∀ w ∈ complexStrip 1, ∀ P, cnorm2 (κ w P) ≤ min (δ / 2) (S.r₀ / 8) := by
    intro w hw P
    by_cases hP : norm2 P < r
    · rw [hκin w P hP]
      exact (hbs P (hP.trans_le hrs) w hw).2.2 z ⟨Metric.ball_subset_ball hre hz.1, hz.2⟩
    · rw [hκout w P hP]
      simp only [cnorm2, map_zero, add_zero, Real.sqrt_zero]; positivity
  have hκ8 : ∀ w ∈ complexStrip 1, ∀ P, cnorm2 (κ w P) ≤ S.r₀ / 8 := fun w hw P =>
    (hκb w hw P).trans (min_le_right _ _)
  have hκδ : ∀ w ∈ complexStrip 1, ∀ P, cnorm2 (κ w P) < δ := fun w hw P =>
    ((hκb w hw P).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hχm' : Measurable (fun P => (χ P : ℂ)) := Complex.measurable_ofReal.comp hχm
  have hF := hb z (κ w₁) (κ w₂) (fun P => (χ P : ℂ)) Mχ (hzn.trans_le hrδ) (hκδ w₁ hw₁) (hκδ w₂ hw₂)
    (fun P => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hχb P)
    (fun P hP => by rw [hχs P fun h => hP (h.trans_le hrδ), Complex.ofReal_zero])
  constructor
  · refine (s6a_R_variable (κ := κ w₁) (κ' := κ w₂) (χ := fun P => (χ P : ℂ)) S (mul_nonneg hMχ hM.le) hball
      (hκm w₁) (hκm w₂) hχm' (hκ8 w₁ hw₁) (hκ8 w₂ hw₂) hF).congr (Eventually.of_forall fun t => ?_)
    dsimp only
    by_cases hP : norm2 t.2 < r
    · rw [hκin w₁ t.2 hP, hκin w₂ t.2 hP]
    · simp only [hχs t.2 hP, Complex.ofReal_zero, zero_mul]
  · refine (s6a_ν_variable (κ := κ w₁) (κ' := κ w₂) (χ := fun P => (χ P : ℂ)) S (mul_nonneg hMχ hM.le) hz
      (hκm w₁) (hκm w₂) hχm' (hκ8 w₁ hw₁) (hκ8 w₂ hw₂) hF).congr (Eventually.of_forall fun t => ?_)
    dsimp only
    by_cases hP : norm2 t.2.2 < r
    · rw [hκin w₁ t.2.2 hP, hκin w₂ t.2.2 hP]
    · simp only [hχs t.2.2 hP, Complex.ofReal_zero, zero_mul, zero_div]

/-- The energies `x + i ε` and cutoffs of `upperBoundaryZeroAt`: on every physical patch near threshold both iterated
integrals of the boosted function converge absolutely for all small `ε > 0`, for every `x` in the patch and all real angles. -/
theorem sec6_ATestBoosted_integrals_converge_boundary (S : LSZDoubleSystem) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (I₀ : Set ℝ) (rP₀ : ℝ), IsPhysicalPatch S.m ε₀ I₀ rP₀ →
      ∀ χ : Vec2 → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
        ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ x ∈ I₀, ∀ θ₁ θ₂ : ℝ,
          let z : ℂ := (x : ℂ) + (ε : ℂ) * Complex.I
          Integrable (fun t : (ℝ × ℝ) × Vec2 => (χ t.2 : ℂ) *
            lszKernelL z (comegaPlus S.m t.2 (complexBoostK S.m z t.2 θ₁))
              (comegaMinus S.m t.2 (complexBoostK S.m z t.2 θ₁)) (S.s - t.1.1) *
            lszKernelL z (comegaPlus S.m t.2 (complexBoostK S.m z t.2 θ₂))
              (comegaMinus S.m t.2 (complexBoostK S.m z t.2 θ₂)) (S.s' - t.1.2) *
            S.R_J z t.2 t.1.1 t.1.2 (complexBoostK S.m z t.2 θ₁) (complexBoostK S.m z t.2 θ₂))
            (volume.prod S.μ_R) ∧
          Integrable (fun t : (ℝ × ℝ) × (ℝ × Vec2) => (χ t.2.2 : ℂ) *
            lszKernelL z (comegaPlus S.m t.2.2 (complexBoostK S.m z t.2.2 θ₁))
              (comegaMinus S.m t.2.2 (complexBoostK S.m z t.2.2 θ₁)) (S.s - t.1.1) *
            lszKernelL z (comegaPlus S.m t.2.2 (complexBoostK S.m z t.2.2 θ₂))
              (comegaMinus S.m t.2.2 (complexBoostK S.m z t.2.2 θ₂)) (S.s' - t.1.2) *
            S.ν_J t.2 t.1.1 t.1.2 (complexBoostK S.m z t.2.2 θ₁) (complexBoostK S.m z t.2.2 θ₂) /
              ((t.2.1 : ℂ) - z))
            (volume.prod (S.μ_S.restrict (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)))) := by
  have hm := S.hm_pos
  obtain ⟨r, hr, h⟩ := sec6_ATestBoosted_integrals_converge S
  refine ⟨min (r / 2) (min S.m (r ^ 2 / (5 * S.m))), lt_min (half_pos hr) (lt_min hm (by positivity)),
    fun I₀ rP₀ hpatch χ hχ hχc hχs => ?_⟩
  obtain ⟨-, ⟨E, hE⟩, hI, -, hP⟩ := hpatch
  have h1 : min (r / 2) (min S.m (r ^ 2 / (5 * S.m))) ≤ r / 2 := min_le_left _ _
  have h2 : min (r / 2) (min S.m (r ^ 2 / (5 * S.m))) ≤ S.m := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : min (r / 2) (min S.m (r ^ 2 / (5 * S.m))) ≤ r ^ 2 / (5 * S.m) :=
    (min_le_right _ _).trans (min_le_right _ _)
  -- The total momenta of a patch are smaller than `r`.
  have hsmall : ∀ P ∈ ball2 rP₀, norm2 P < r := by
    intro P hPb
    have h4 := hP E hE P hPb
    have h5 := (hI hE).1
    have h6 := (hI hE).2
    have h7 : E - 2 * S.m < r ^ 2 / (5 * S.m) := by linarith
    have h8 : (E - 2 * S.m) * (5 * S.m) < r ^ 2 := (lt_div_iff₀ (by positivity)).mp h7
    have h9 : (E - 2 * S.m) * (E + 2 * S.m) ≤ (E - 2 * S.m) * (5 * S.m) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine (Real.sqrt_lt' hr).mpr ?_
    linarith [show (E - 2 * S.m) * (E + 2 * S.m) = E ^ 2 - 4 * S.m ^ 2 by ring]
  obtain ⟨Mχ, hMχ⟩ := hχ.bounded_above_of_compact_support hχc
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hr))] with ε hε hεr x hx θ₁ θ₂
  have hε0 : 0 < ε := hε
  have hεr' : ε < r / 2 := hεr
  have hz : (x : ℂ) + (ε : ℂ) * Complex.I ∈ slitDisk (2 * S.m) r := by
    refine ⟨?_, fun hcut => ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq]
      have e : (x : ℂ) + (ε : ℂ) * Complex.I - ((2 * S.m : ℝ) : ℂ) = ((x - 2 * S.m : ℝ) : ℂ) + (ε : ℂ) * Complex.I := by
        push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hε0.le,
        Real.norm_of_nonneg (by linarith [(hI hx).1])]
      linarith [(hI hx).2]
    · have him : ((x : ℂ) + (ε : ℂ) * Complex.I).im = ε := by simp
      exact hε0.ne' (him ▸ hcut.1)
  have hθ : ∀ θ : ℝ, (θ : ℂ) ∈ complexStrip 1 := fun θ => by simp [complexStrip]
  exact h _ θ₁ θ₂ hz (hθ θ₁) (hθ θ₂) χ hχ.measurable ⟨Mχ, fun P => by simpa using hMχ P⟩
    (fun P hPr => image_eq_zero_of_notMem_tsupport fun ht => hPr (hsmall P (hχs ht)))

/-! #### Part 9: One common radius -/

/-- Absolute convergence of the integrals in the statement of Lemma 6.1, with one common radius `r`. The system `S` is any
system over `F`, so the theorem applies to the system of Lemma 6.1, and `r` can be made smaller without loss.
1. The integrals over `X` in the Fourier transforms of `Uj_dens` and `Upsi_dens`, for all arguments.
2. The integral over `(T, y, y')` in `JVal`, for `-r < z.re < 2m`, all real `P, u, v` and `|Im k|, |Im k'| < r`.
3. The integral over `(T, y, y')` in `FVal`, for real `0 < z < 2m` and all real momenta.
4. The integral over `(u, v)` in `ADensity`, near threshold for small complex momenta.
5. The same integral for real `0 < z < 2m` and all real momenta, as in Eq. (6.2).
6. The moments in `ursell4` of the field smeared with `ψ`, at every configuration.
7. The integral over `P` of `φ P * ADensity z P k k'`, near threshold.
8. The integral over `P` of `φ P * FVal z P s k s' k'`, for real `0 < z < 2m` and all real `k, k'`.
9. Both iterated integrals in `ATest`, on the slit disk, for the product measures.
10. Both iterated integrals in `FTest`, on the slit disk, for real `k, k'` or when `z` avoids `Ω` and `Ω'`.
11. The Cauchy integrals over a shortened cut `[2m, B₁]`, on the slit disk, for every integrable density `ρ`. -/
theorem sec6_lemma_6_1_integrals_converge (F : FixedDiskSystem) (E : FourCurrentLatticeLimit F.fourCurrent)
    (T : FourCurrentTestedField F.fourCurrent) (SL : SourceSlabLimit F.fourCurrent.source)
    (PS : PairSpectralLimit F SL) (S : LSZDoubleSystem) (hS : S.fixedDisk = F) :
    ∃ r : ℝ, 0 < r ∧ r ≤ S.r₀ ∧
      (∀ (t : ℝ) (P : Vec2) (u : ℝ) (y : Vec2) (v : ℝ) (y' : Vec2),
        Integrable (fun X : Vec2 => Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) *
          (S.fourCurrent.Uj_dens (pairCoordsDiffFun ((t, u, v), (X, y, y'))) : ℂ)) volume ∧
        Integrable (fun X : Vec2 => Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) *
          (S.fourCurrent.Upsi_dens (pairCoordsDiffFun ((t, u, v), (X, y, y'))) : ℂ)) volume) ∧
      (∀ (z : ℂ) (P : Vec2) (u v : ℝ) (k k' : CVec2), -r < z.re → z.re < 2 * S.m → imNorm2 k < r → imNorm2 k' < r →
        Integrable (fun p : ℝ × Vec2 × Vec2 =>
          Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
            Complex.I * cdot2 k' (ofRealVec2 p.2.2)) * S.fixedDisk.c_T p.1 P u p.2.1 v p.2.2) volume) ∧
      (∀ (z : ℝ) (P k k' : Vec2), 0 < z → z < 2 * S.m →
        Integrable (fun p : ℝ × Vec2 × Vec2 =>
          Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 (ofRealVec2 k) (ofRealVec2 p.2.1) -
            Complex.I * cdot2 (ofRealVec2 k') (ofRealVec2 p.2.2)) *
          fixedDiskCT S.fourCurrent.Upsi_dens p.1 P S.s p.2.1 S.s' p.2.2) volume) ∧
      (∀ (z : ℂ) (P : Vec2) (k k' : CVec2), ‖z - (2 * S.m : ℂ)‖ < r → z.re < 2 * S.m → norm2 P < r →
        cnorm2 k < r → cnorm2 k' < r →
        Integrable (fun uv : ℝ × ℝ =>
          lszKernelL z (comegaPlus S.m P k) (comegaMinus S.m P k) (S.s - uv.1) *
            lszKernelL z (comegaPlus S.m P k') (comegaMinus S.m P k') (S.s' - uv.2) *
            S.JDens z P uv.1 uv.2 k k') volume) ∧
      (∀ (z : ℝ) (P k k' : Vec2), 0 < z → z < 2 * S.m →
        Integrable (fun uv : ℝ × ℝ =>
          lszKernelL (z : ℂ) (comegaPlus S.m P (ofRealVec2 k)) (comegaMinus S.m P (ofRealVec2 k)) (S.s - uv.1) *
            lszKernelL (z : ℂ) (comegaPlus S.m P (ofRealVec2 k')) (comegaMinus S.m P (ofRealVec2 k')) (S.s' - uv.2) *
            S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k) (ofRealVec2 k')) volume) ∧
      (∀ x : Fin 4 → Vec3,
        let a : Fin 4 → F.fourCurrent.source.Ω → ℝ := fun i w =>
          T.φ (fun y => F.fourCurrent.psiKernel (sub3 (x i) y)) w
        Integrable (fun w => a 0 w * a 1 w * a 2 w * a 3 w) F.fourCurrent.source.P ∧
          ∀ i j : Fin 4, Integrable (fun w => a i w * a j w) F.fourCurrent.source.P) ∧
      (∀ φ : Vec2 → ℂ, Measurable φ → (∃ Mφ : ℝ, ∀ P, ‖φ P‖ ≤ Mφ) → (∀ P, ¬ norm2 P < r → φ P = 0) →
        (∀ (z : ℂ) (k k' : CVec2), ‖z - (2 * S.m : ℂ)‖ < r → z.re < 2 * S.m → cnorm2 k < r → cnorm2 k' < r →
          Integrable (fun P : Vec2 => φ P * S.ADensity z P k k') volume) ∧
        (∀ (z : ℝ) (k k' : Vec2), 0 < z → z < 2 * S.m →
          Integrable (fun P : Vec2 => φ P *
            S.fixedDisk.FVal (z : ℂ) P S.s (ofRealVec2 k) S.s' (ofRealVec2 k')) volume) ∧
        (∀ (z : ℂ) (k k' : CVec2), z ∈ slitDisk (2 * S.m) r → cnorm2 k < r → cnorm2 k' < r →
          Integrable (fun t : (ℝ × ℝ) × Vec2 => φ t.2 *
            lszKernelL z (comegaPlus S.m t.2 k) (comegaMinus S.m t.2 k) (S.s - t.1.1) *
            lszKernelL z (comegaPlus S.m t.2 k') (comegaMinus S.m t.2 k') (S.s' - t.1.2) *
            S.R_J z t.2 t.1.1 t.1.2 k k') (volume.prod S.μ_R) ∧
          Integrable (fun t : (ℝ × ℝ) × (ℝ × Vec2) => φ t.2.2 *
            lszKernelL z (comegaPlus S.m t.2.2 k) (comegaMinus S.m t.2.2 k) (S.s - t.1.1) *
            lszKernelL z (comegaPlus S.m t.2.2 k') (comegaMinus S.m t.2.2 k') (S.s' - t.1.2) *
            S.ν_J t.2 t.1.1 t.1.2 k k' / ((t.2.1 : ℂ) - z))
            (volume.prod (S.μ_S.restrict (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2))))) ∧
        (∀ (z : ℂ) (k k' : CVec2), z ∈ slitDisk (2 * S.m) r → cnorm2 k < r → cnorm2 k' < r →
          ((∃ p p' : Vec2, k = ofRealVec2 p ∧ k' = ofRealVec2 p') ∨
            ∀ P, norm2 P < S.r₀ → z ≠ comegaPlus S.m P k + comegaMinus S.m P k ∧
              z ≠ comegaPlus S.m P k' + comegaMinus S.m P k') →
          Integrable (fun t : (ℝ × ℝ) × Vec2 => φ t.2 *
            lszKernelK z (comegaPlus S.m t.2 k) (comegaMinus S.m t.2 k) (S.s - t.1.1) *
            lszKernelK z (comegaPlus S.m t.2 k') (comegaMinus S.m t.2 k') (S.s' - t.1.2) *
            S.R_J z t.2 t.1.1 t.1.2 k k') (volume.prod S.μ_R) ∧
          Integrable (fun t : (ℝ × ℝ) × (ℝ × Vec2) => φ t.2.2 *
            lszKernelK z (comegaPlus S.m t.2.2 k) (comegaMinus S.m t.2.2 k) (S.s - t.1.1) *
            lszKernelK z (comegaPlus S.m t.2.2 k') (comegaMinus S.m t.2.2 k') (S.s' - t.1.2) *
            S.ν_J t.2 t.1.1 t.1.2 k k' / ((t.2.1 : ℂ) - z))
            (volume.prod (S.μ_S.restrict (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2))))) ∧
        (∀ (z : ℂ) (B₁ : ℝ) (ρ : ℝ × Vec2 → ℂ), z ∈ slitDisk (2 * S.m) r →
          IntegrableOn ρ (Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2)) S.μ_S →
          IntegrableOn (fun q : ℝ × Vec2 => φ q.2 * ρ q / ((q.1 : ℂ) - z))
            (Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2)) S.μ_S)) := by
  subst hS
  obtain ⟨r₁, hr₁, hJ⟩ := sec6_JVal_integral_converges S.fixedDisk E T SL PS
  obtain ⟨r₂, hr₂, hA⟩ := sec6_ADensity_integral_converges_near S E T SL PS
  obtain ⟨r₃, hr₃, hr₃0, hAT⟩ := sec6_ATest_integrals_converge S
  obtain ⟨r₄, hr₄, -, hFT⟩ := sec6_FTest_integrals_converge S
  obtain ⟨r, hr, h1, h2, h3, h4⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ ∧ r ≤ r₄ :=
    ⟨min (min r₁ r₂) (min r₃ r₄), lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hslit : ∀ {a : ℝ}, r ≤ a → ∀ {z : ℂ}, z ∈ slitDisk (2 * S.m) r → z ∈ slitDisk (2 * S.m) a := fun h _ hz =>
    ⟨Metric.ball_subset_ball h hz.1, hz.2⟩
  refine ⟨r, hr, h3.trans hr₃0, ?_, ?_, ?_, ?_, ?_, sec6_psi_moments_converge S.fourCurrent T, ?_⟩
  · exact fun t P u y v y' => ⟨sec6_X_integral_converges_Uj S.fixedDisk E T SL PS t P u y v y',
      sec6_X_integral_converges_Upsi S.fourCurrent E t P u y v y'⟩
  · exact fun z P u v k k' hz0 hz hk hk' =>
      hJ z P u v k k' (by linarith) hz (hk.trans_le h1) (hk'.trans_le h1)
  · exact fun z P k k' hz0 hz => sec6_FVal_integral_converges S.fixedDisk E z hz0 hz P k k' S.s S.s'
  · exact fun z P k k' hz hzre hP hk hk' =>
      (hA z k k' (hz.trans_le h2) hzre (hk.trans_le h2) (hk'.trans_le h2)).1 P (hP.trans_le h2)
  · exact fun z P k k' hz0 hz => (sec6_ADensity_integral_converges_real S E T SL PS z hz0 hz k k').1 P
  · intro φ hφm hφb hφs
    have hs : ∀ {a : ℝ}, r ≤ a → ∀ P, ¬ norm2 P < a → φ P = 0 := fun h P hP => hφs P fun hlt => hP (hlt.trans_le h)
    obtain ⟨Mφ, hMφ⟩ := hφb
    have hφi : Integrable φ volume := by
      refine ((integrable_indicator_iff (s6a_measurableSet_ball2 r)).mpr
        (integrableOn_const (C := Mφ) (s6a_volume_ball2_lt_top r).ne)).mono' hφm.aestronglyMeasurable
        (Eventually.of_forall fun P => ?_)
      by_cases hP : P ∈ ball2 r
      · rw [Set.indicator_of_mem hP]; exact hMφ P
      · rw [Set.indicator_of_notMem hP, hφs P hP, norm_zero]
    refine ⟨fun z k k' hz hzre hk hk' => ?_, fun z k k' hz0 hz => ?_, fun z k k' hz hk hk' => ?_,
      fun z k k' hz hk hk' hcase => ?_, fun z B₁ ρ hz hρ => ?_⟩
    · exact ((hA z k k' (hz.trans_le h2) hzre (hk.trans_le h2) (hk'.trans_le h2)).2 φ hφm ⟨Mφ, hMφ⟩ (hs h2)).2
    · exact sec6_tested_FVal_integral_converges S E T SL PS z hz0 hz k k' φ hφm hφi
    · exact hAT z k k' (hslit h3 hz) (hk.trans_le h3) (hk'.trans_le h3) φ hφm ⟨Mφ, hMφ⟩ (hs h3)
    · exact hFT z k k' (hslit h4 hz) (hk.trans_le h4) (hk'.trans_le h4) hcase φ hφm ⟨Mφ, hMφ⟩ (hs h4)
    · exact sec6_cauchy_integral_converges S hz ρ hρ φ hφm hMφ

end IsingNontrivialScattering.Proofs
