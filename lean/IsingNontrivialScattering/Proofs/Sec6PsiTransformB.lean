-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec3PairCoordsChange
public import IsingNontrivialScattering.Proofs.Sec4FourCurrent
public import IsingNontrivialScattering.Proofs.Sec6ClearedInversion
public import IsingNontrivialScattering.Proofs.Sec6LSZFromFixedDisk
public import IsingNontrivialScattering.Proofs.Sec6PsiTransformA
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.1 (Lemma 6.1, part B): Subthreshold `ψ` Transform Identity (Clause (b)) -/

/-! #### 1. Shared measurability, shift, and exponential-integrability helpers -/

lemma measurable_pairCoordsDiffFun_psi : Measurable pairCoordsDiffFun := by
  have heq : pairCoordsDiffFun = pairCoordsDiffEquiv :=
    funext fun p => (pairCoordsDiffEquiv_apply p).symm
  rw [heq]; exact pairCoordsDiffEquiv.measurable

lemma integrable_exp_neg_abs_1d {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ => Real.exp (-a * |u|)) volume := by
  have hIoi : IntegrableOn (fun u : ℝ => Real.exp (-a * |u|)) (Set.Ioi 0) volume :=
    (exp_neg_integrableOn_Ioi 0 ha).congr_fun (fun u hu => by dsimp only; rw [abs_of_pos hu]) measurableSet_Ioi
  have hIic : IntegrableOn (fun u : ℝ => Real.exp (-a * |u|)) (Set.Iic 0) volume := by
    have h := hIoi.comp_neg
    rw [show -Set.Ioi (0 : ℝ) = Set.Iio 0 by ext x; simp] at h
    exact (integrableOn_Iic_iff_integrableOn_Iio' (by simp)).mpr
      (h.congr_fun (fun u _ => by dsimp only; rw [abs_neg]) measurableSet_Iio)
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

lemma integral_exp_neg_abs_1d {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, Real.exp (-a * |u|)) = 2 / a := by
  have hIoi : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u)) = a⁻¹ := by
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -Real.exp (-a * x) / a) (Real.exp (-a * t)) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => -a * x) (-a) t := by
        simpa using (hasDerivAt_id t).const_mul (-a)
      convert (h1.exp.neg).div_const a using 1
      field_simp [ha.ne']
    have htend : Tendsto (fun x : ℝ => -Real.exp (-a * x) / a) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => -a * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa using ((Real.tendsto_exp_atBot.comp h1).neg.div_const a)
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (exp_neg_integrableOn_Ioi 0 ha) htend
    simp only [mul_zero, Real.exp_zero, zero_sub, neg_div, neg_neg] at hval
    rw [hval, one_div]
  have hIoi_abs : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * |u|)) = a⁻¹ := by
    rw [← hIoi]; refine setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [abs_of_pos hu]
  have hIic_abs : (∫ u in Set.Iic (0 : ℝ), Real.exp (-a * |u|)) = a⁻¹ := by
    rw [← hIoi_abs]
    have h := integral_comp_neg_Ioi (f := fun u : ℝ => Real.exp (-a * |u|)) (0 : ℝ)
    simpa [abs_neg] using h.symm
  have hint := integrable_exp_neg_abs_1d ha
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn,
    hIic_abs, hIoi_abs]
  ring

lemma comegaPlus_ofReal (m : ℝ) (_hm : 0 < m) (P k : Vec2) :
    comegaPlus m P (ofRealVec2 k) = (omega m (add2 (smul2 (1 / 2) P) k) : ℂ) := by
  unfold comegaPlus omega ofRealVec2 cdot2 add2 smul2 normSq2 dot2
  have hnonneg : 0 ≤ m ^ 2 + ((1 / 2 * P.1 + k.1) * (1 / 2 * P.1 + k.1) +
      (1 / 2 * P.2 + k.2) * (1 / 2 * P.2 + k.2)) := by
    have h1 : 0 ≤ (1 / 2 * P.1 + k.1) * (1 / 2 * P.1 + k.1) := mul_self_nonneg _
    have h2 : 0 ≤ (1 / 2 * P.2 + k.2) * (1 / 2 * P.2 + k.2) := mul_self_nonneg _
    nlinarith [sq_nonneg m]
  have harg : ((m ^ 2 : ℝ) : ℂ) +
      ((((P.1 / 2 : ℝ) : ℂ) + (k.1 : ℂ)) * (((P.1 / 2 : ℝ) : ℂ) + (k.1 : ℂ)) +
       (((P.2 / 2 : ℝ) : ℂ) + (k.2 : ℂ)) * (((P.2 / 2 : ℝ) : ℂ) + (k.2 : ℂ))) =
      ((m ^ 2 + ((1 / 2 * P.1 + k.1) * (1 / 2 * P.1 + k.1) +
        (1 / 2 * P.2 + k.2) * (1 / 2 * P.2 + k.2)) : ℝ) : ℂ) := by push_cast; ring
  dsimp only
  rw [harg, ← Complex.ofReal_cpow hnonneg, Real.sqrt_eq_rpow]

lemma comegaMinus_ofReal (m : ℝ) (_hm : 0 < m) (P k : Vec2) :
    comegaMinus m P (ofRealVec2 k) = (omega m (sub2 (smul2 (1 / 2) P) k) : ℂ) := by
  unfold comegaMinus omega ofRealVec2 cdot2 sub2 smul2 normSq2 dot2
  have hnonneg : 0 ≤ m ^ 2 + ((1 / 2 * P.1 - k.1) * (1 / 2 * P.1 - k.1) +
      (1 / 2 * P.2 - k.2) * (1 / 2 * P.2 - k.2)) := by
    have h1 : 0 ≤ (1 / 2 * P.1 - k.1) * (1 / 2 * P.1 - k.1) := mul_self_nonneg _
    have h2 : 0 ≤ (1 / 2 * P.2 - k.2) * (1 / 2 * P.2 - k.2) := mul_self_nonneg _
    nlinarith [sq_nonneg m]
  have harg : ((m ^ 2 : ℝ) : ℂ) +
      ((((P.1 / 2 : ℝ) : ℂ) - (k.1 : ℂ)) * (((P.1 / 2 : ℝ) : ℂ) - (k.1 : ℂ)) +
       (((P.2 / 2 : ℝ) : ℂ) - (k.2 : ℂ)) * (((P.2 / 2 : ℝ) : ℂ) - (k.2 : ℂ))) =
      ((m ^ 2 + ((1 / 2 * P.1 - k.1) * (1 / 2 * P.1 - k.1) +
        (1 / 2 * P.2 - k.2) * (1 / 2 * P.2 - k.2)) : ℝ) : ℂ) := by push_cast; ring
  dsimp only
  rw [harg, ← Complex.ofReal_cpow hnonneg, Real.sqrt_eq_rpow]

/-! #### 2. Step 1: `e^{z T} D` is integrable on 9D pair coordinates (`0 < z < 2m`) -/

theorem sec6_D_exp_z_integrable (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (z : ℝ) (hz0 : 0 < z) (hz2m : z < 2 * S.m) :
    Integrable (fun p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) =>
      Real.exp (z * p.1.1) * S.D_dens (pairCoordsDiffFun p)) volume := by
  let q : Fin 4 → Vec3 := ![(-z / 2, 0, 0), (-z / 2, 0, 0), (z / 2, 0, 0), (z / 2, 0, 0)]
  have h02 : q 0 = neg3 (q 2) := by
    change (-z / 2, (0 : ℝ), (0 : ℝ)) = (-(z / 2), -0, -0); ext <;> ring
  have h13 : q 1 = neg3 (q 3) := by
    change (-z / 2, (0 : ℝ), (0 : ℝ)) = (-(z / 2), -0, -0); ext <;> ring
  have hnorm : ∀ i : Fin 4, norm3 (q i) < S.m := fun i => by
    have hsq : normSq3 (q i) = (z / 2) ^ 2 := by
      fin_cases i
      · change (-z / 2) * (-z / 2) + 0 * 0 + 0 * 0 = (z / 2) ^ 2; ring
      · change (-z / 2) * (-z / 2) + 0 * 0 + 0 * 0 = (z / 2) ^ 2; ring
      · change (z / 2) * (z / 2) + 0 * 0 + 0 * 0 = (z / 2) ^ 2; ring
      · change (z / 2) * (z / 2) + 0 * 0 + 0 * 0 = (z / 2) ^ 2; ring
    unfold norm3; rw [hsq, Real.sqrt_sq (by linarith)]; linarith
  have hD_u : Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * S.D_dens u) volume :=
    (lem_fourrows S E q h02 h13 hnorm).2.2
  have hcomp := (sec3_pairCoordsDiff_measurePreserving.integrable_comp_emb
    pairCoordsDiffEquiv.measurableEmbedding).mpr hD_u
  refine hcomp.congr (Eventually.of_forall fun p => ?_)
  have hexp : dot3 (q 0) (pairCoordsDiffFun p).1 + dot3 (q 1) (pairCoordsDiffFun p).2.1 +
      dot3 (q 2) (pairCoordsDiffFun p).2.2 = z * p.1.1 := by
    rcases p with ⟨⟨T, s, s'⟩, ⟨⟨X1, X2⟩, ⟨y1, y2⟩, ⟨yp1, yp2⟩⟩⟩
    simp only [q, pairCoordsDiffFun, pairCoords, sub3, dot3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  change Real.exp (dot3 (q 0) (pairCoordsDiffEquiv p).1 + dot3 (q 1) (pairCoordsDiffEquiv p).2.1 +
      dot3 (q 2) (pairCoordsDiffEquiv p).2.2) * S.D_dens (pairCoordsDiffEquiv p) = _
  rw [pairCoordsDiffEquiv_apply, hexp]

/-! #### 3. Step 2: `M_D`, coordinate shift, and smeared transform factorization -/

/-- The common underlying `D`-transform `M_D(u, v) ∈ L¹(ℝ²)` shared by both `FVal` and `JVal`. -/
def M_D (z : ℝ) (P k k' : Vec2) (D_dens : Vec3 × Vec3 × Vec3 → ℝ) (uv : ℝ × ℝ) : ℂ :=
  ∫ q : ℝ × (Vec2 × Vec2 × Vec2),
    Complex.exp ((z : ℂ) * (q.1 : ℂ) - Complex.I * ((dot2 P q.2.1 : ℝ) : ℂ) +
      Complex.I * ((dot2 k q.2.2.1 : ℝ) : ℂ) - Complex.I * ((dot2 k' q.2.2.2 : ℝ) : ℂ)) *
    (-(2 : ℂ) * (D_dens (pairCoordsDiffFun ((q.1, uv.1, uv.2), q.2)) : ℂ))

lemma measurable_M_D (z : ℝ) (P k k' : Vec2) (D_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hD_meas : Measurable D_dens) : Measurable (M_D z P k k' D_dens) := by
  have hp : Measurable (fun a : (ℝ × ℝ) × (ℝ × (Vec2 × Vec2 × Vec2)) =>
      pairCoordsDiffFun ((a.2.1, a.1.1, a.1.2), a.2.2)) :=
    measurable_pairCoordsDiffFun_psi.comp
      ((measurable_snd.fst.prodMk (measurable_fst.fst.prodMk measurable_fst.snd)).prodMk measurable_snd.snd)
  have he : Measurable (fun a : (ℝ × ℝ) × (ℝ × (Vec2 × Vec2 × Vec2)) =>
      Complex.exp ((z : ℂ) * (a.2.1 : ℂ) - Complex.I * ((dot2 P a.2.2.1 : ℝ) : ℂ) +
        Complex.I * ((dot2 k a.2.2.2.1 : ℝ) : ℂ) - Complex.I * ((dot2 k' a.2.2.2.2 : ℝ) : ℂ))) := by
    have hc : Continuous (fun a : (ℝ × ℝ) × (ℝ × (Vec2 × Vec2 × Vec2)) =>
        Complex.exp ((z : ℂ) * (a.2.1 : ℂ) - Complex.I * ((dot2 P a.2.2.1 : ℝ) : ℂ) +
          Complex.I * ((dot2 k a.2.2.2.1 : ℝ) : ℂ) - Complex.I * ((dot2 k' a.2.2.2.2 : ℝ) : ℂ))) := by
      unfold dot2; fun_prop
    exact hc.measurable
  exact (he.mul (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hD_meas.comp hp)))).stronglyMeasurable.integral_prod_right'.measurable

private def pairShiftInnerEquiv (w : Vec3 × Vec3 × Vec3 × Vec3) :
    (ℝ × (Vec2 × Vec2 × Vec2)) ≃ᵐ (ℝ × (Vec2 × Vec2 × Vec2)) :=
  let dT : ℝ := (w.2.2.1.1 + w.2.2.2.1) / 2 - (w.1.1 + w.2.1.1) / 2
  let dX : Vec2 := ((w.2.2.1.2.1 + w.2.2.2.2.1) / 2 - (w.1.2.1 + w.2.1.2.1) / 2,
                    (w.2.2.1.2.2 + w.2.2.2.2.2) / 2 - (w.1.2.2 + w.2.1.2.2) / 2)
  let dy : Vec2 := (w.1.2.1 - w.2.1.2.1, w.1.2.2 - w.2.1.2.2)
  let dy' : Vec2 := (w.2.2.1.2.1 - w.2.2.2.2.1, w.2.2.1.2.2 - w.2.2.2.2.2)
  { toFun := fun q => (q.1 + dT, (add2 q.2.1 dX, add2 q.2.2.1 dy, add2 q.2.2.2 dy'))
    invFun := fun q => (q.1 - dT, (sub2 q.2.1 dX, sub2 q.2.2.1 dy, sub2 q.2.2.2 dy'))
    left_inv := fun ⟨T, ⟨X1, X2⟩, ⟨y1, y2⟩, ⟨yp1, yp2⟩⟩ => by unfold add2 sub2; ext <;> dsimp only <;> ring
    right_inv := fun ⟨T, ⟨X1, X2⟩, ⟨y1, y2⟩, ⟨yp1, yp2⟩⟩ => by unfold add2 sub2; ext <;> dsimp only <;> ring
    measurable_toFun := by
      have hc : Continuous (fun q : ℝ × (Vec2 × Vec2 × Vec2) =>
          (q.1 + dT, (add2 q.2.1 dX, add2 q.2.2.1 dy, add2 q.2.2.2 dy'))) := by unfold add2; fun_prop
      exact hc.measurable
    measurable_invFun := by
      have hc : Continuous (fun q : ℝ × (Vec2 × Vec2 × Vec2) =>
          (q.1 - dT, (sub2 q.2.1 dX, sub2 q.2.2.1 dy, sub2 q.2.2.2 dy'))) := by unfold sub2; fun_prop
      exact hc.measurable }

private lemma measurePreserving_pairShiftInnerEquiv (w : Vec3 × Vec3 × Vec3 × Vec3) :
    MeasurePreserving (pairShiftInnerEquiv w) volume volume := by
  have h2 : ∀ d : Vec2, MeasurePreserving (fun v : Vec2 => add2 v d) volume volume := fun d => by
    have hp := (measurePreserving_add_right (volume : Measure ℝ) d.1).prod
      (measurePreserving_add_right (volume : Measure ℝ) d.2)
    have heq : (fun v : Vec2 => add2 v d) = Prod.map (· + d.1) (· + d.2) := by ext ⟨_, _⟩ <;> rfl
    rw [heq]; simpa only [Measure.volume_eq_prod] using hp
  let dT : ℝ := (w.2.2.1.1 + w.2.2.2.1) / 2 - (w.1.1 + w.2.1.1) / 2
  let dX : Vec2 := ((w.2.2.1.2.1 + w.2.2.2.2.1) / 2 - (w.1.2.1 + w.2.1.2.1) / 2,
                    (w.2.2.1.2.2 + w.2.2.2.2.2) / 2 - (w.1.2.2 + w.2.1.2.2) / 2)
  let dy : Vec2 := (w.1.2.1 - w.2.1.2.1, w.1.2.2 - w.2.1.2.2)
  let dy' : Vec2 := (w.2.2.1.2.1 - w.2.2.2.2.1, w.2.2.1.2.2 - w.2.2.2.2.2)
  have hp := (measurePreserving_add_right (volume : Measure ℝ) dT).prod
    ((h2 dX).prod ((h2 dy).prod (h2 dy')))
  have heq : (pairShiftInnerEquiv w : ℝ × (Vec2 × Vec2 × Vec2) → ℝ × (Vec2 × Vec2 × Vec2)) =
      Prod.map (· + dT) (Prod.map (fun v => add2 v dX) (Prod.map (fun v => add2 v dy) (fun v => add2 v dy'))) := by
    ext ⟨_, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ <;> rfl
  rw [heq]; simpa only [Measure.volume_eq_prod] using hp

private lemma pairCoordsDiffFun_shift (s s' : ℝ) (w : Vec3 × Vec3 × Vec3 × Vec3)
    (q : ℝ × (Vec2 × Vec2 × Vec2)) :
    let u := pairCoordsDiffFun (((pairShiftInnerEquiv w q).1, s, s'), (pairShiftInnerEquiv w q).2)
    (sub3 (sub3 u.1 w.1) (neg3 w.2.2.2),
     sub3 (sub3 u.2.1 w.2.1) (neg3 w.2.2.2),
     sub3 (sub3 u.2.2 w.2.2.1) (neg3 w.2.2.2)) =
    pairCoordsDiffFun ((q.1, s - (w.2.1.1 - w.1.1), s' - (w.2.2.1.1 - w.2.2.2.1)), q.2) := by
  rcases w with ⟨⟨t0, x01, x02⟩, ⟨t1, x11, x12⟩, ⟨t2, x21, x22⟩, ⟨t3, x31, x32⟩⟩
  rcases q with ⟨T, ⟨X1, X2⟩, ⟨y1, y2⟩, ⟨yp1, yp2⟩⟩
  simp only [pairShiftInnerEquiv, pairCoordsDiffFun, pairCoords, add2, sub3, neg3,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  ext <;> ring

private lemma transform_exp_shift (z : ℝ) (P k k' : Vec2) (w : Vec3 × Vec3 × Vec3 × Vec3)
    (q : ℝ × (Vec2 × Vec2 × Vec2)) :
    let q' := pairShiftInnerEquiv w q
    let p₁ : Vec2 := add2 (smul2 (1 / 2) P) k
    let p₂ : Vec2 := sub2 (smul2 (1 / 2) P) k
    let p₁' : Vec2 := add2 (smul2 (1 / 2) P) k'
    let p₂' : Vec2 := sub2 (smul2 (1 / 2) P) k'
    Complex.exp ((z : ℂ) * (q'.1 : ℂ) - Complex.I * ((dot2 P q'.2.1 : ℝ) : ℂ) +
        Complex.I * ((dot2 k q'.2.2.1 : ℝ) : ℂ) - Complex.I * ((dot2 k' q'.2.2.2 : ℝ) : ℂ)) =
      Complex.exp ((z : ℂ) * (q.1 : ℂ) - Complex.I * ((dot2 P q.2.1 : ℝ) : ℂ) +
        Complex.I * ((dot2 k q.2.2.1 : ℝ) : ℂ) - Complex.I * ((dot2 k' q.2.2.2 : ℝ) : ℂ)) *
      Complex.exp (-((z / 2 : ℝ) : ℂ) * ((w.1.1 + w.2.1.1 : ℝ) : ℂ)) *
      Complex.exp (((z / 2 : ℝ) : ℂ) * ((w.2.2.1.1 + w.2.2.2.1 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((dot2 p₁ (w.1.2.1, w.1.2.2) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((dot2 p₂ (w.2.1.2.1, w.2.1.2.2) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((dot2 (neg2 p₁') (w.2.2.1.2.1, w.2.2.1.2.2) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((dot2 (neg2 p₂') (w.2.2.2.2.1, w.2.2.2.2.2) : ℝ) : ℂ)) := by
  rcases w with ⟨⟨t0, x01, x02⟩, ⟨t1, x11, x12⟩, ⟨t2, x21, x22⟩, ⟨t3, x31, x32⟩⟩
  rcases q with ⟨T, ⟨X1, X2⟩, ⟨y1, y2⟩, ⟨yp1, yp2⟩⟩
  rcases P with ⟨P1, P2⟩; rcases k with ⟨k1, k2⟩; rcases k' with ⟨kp1, kp2⟩
  dsimp only [pairShiftInnerEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; simp only [add2, sub2, smul2, neg2, dot2]; push_cast; ring

lemma integrable_M_D (z : ℝ) (P k k' : Vec2) (D_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hD_meas : Measurable D_dens) (hD_nn : ∀ u, 0 ≤ D_dens u)
    (hD_int : Integrable (fun p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) =>
      Real.exp (z * p.1.1) * D_dens (pairCoordsDiffFun p)) volume) :
    Integrable (M_D z P k k' D_dens) volume ∧
    ∫ uv : ℝ × ℝ, ‖M_D z P k k' D_dens uv‖ ≤
      2 * ∫ p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2),
        Real.exp (z * p.1.1) * D_dens (pairCoordsDiffFun p) := by
  let G : (ℝ × ℝ) × (ℝ × (Vec2 × Vec2 × Vec2)) → ℂ := fun a =>
    Complex.exp ((z : ℂ) * (a.2.1 : ℂ) - Complex.I * ((dot2 P a.2.2.1 : ℝ) : ℂ) +
      Complex.I * ((dot2 k a.2.2.2.1 : ℝ) : ℂ) - Complex.I * ((dot2 k' a.2.2.2.2 : ℝ) : ℂ)) *
    (-(2 : ℂ) * (D_dens (pairCoordsDiffFun ((a.2.1, a.1.1, a.1.2), a.2.2)) : ℂ))
  have hD_reord : Integrable (fun a : (ℝ × ℝ) × (ℝ × (Vec2 × Vec2 × Vec2)) =>
      2 * (Real.exp (z * a.2.1) * D_dens (pairCoordsDiffFun ((a.2.1, a.1.1, a.1.2), a.2.2)))) volume :=
    ((measurePreserving_pairReorderEquiv.integrable_comp_emb
      pairReorderEquiv.measurableEmbedding).mpr hD_int).const_mul 2
  have hG_int : Integrable G volume := by
    have hp : Measurable (fun a : (ℝ × ℝ) × (ℝ × (Vec2 × Vec2 × Vec2)) =>
        pairCoordsDiffFun ((a.2.1, a.1.1, a.1.2), a.2.2)) :=
      measurable_pairCoordsDiffFun_psi.comp
        ((measurable_snd.fst.prodMk (measurable_fst.fst.prodMk measurable_fst.snd)).prodMk measurable_snd.snd)
    have hexp_m : Measurable (fun a : (ℝ × ℝ) × (ℝ × (Vec2 × Vec2 × Vec2)) =>
        Complex.exp ((z : ℂ) * (a.2.1 : ℂ) - Complex.I * ((dot2 P a.2.2.1 : ℝ) : ℂ) +
          Complex.I * ((dot2 k a.2.2.2.1 : ℝ) : ℂ) - Complex.I * ((dot2 k' a.2.2.2.2 : ℝ) : ℂ))) :=
      (by unfold dot2; fun_prop : Continuous _).measurable
    have hGm : Measurable G :=
      hexp_m.mul (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hD_meas.comp hp)))
    refine hD_reord.mono' hGm.aestronglyMeasurable (Eventually.of_forall fun a => ?_)
    dsimp only [G]
    rw [norm_mul, Complex.norm_exp, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hD_nn _)]
    have hre : ((z : ℂ) * (a.2.1 : ℂ) - Complex.I * ((dot2 P a.2.2.1 : ℝ) : ℂ) +
        Complex.I * ((dot2 k a.2.2.2.1 : ℝ) : ℂ) - Complex.I * ((dot2 k' a.2.2.2.2 : ℝ) : ℂ)).re =
        z * a.2.1 := by simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
    rw [hre]; ring_nf; exact le_rfl
  have hM_int : Integrable (M_D z P k k' D_dens) volume := hG_int.integral_prod_left
  refine ⟨hM_int, ?_⟩
  have hnorm_le : ∫ uv : ℝ × ℝ, ‖M_D z P k k' D_dens uv‖ ≤
      ∫ uv : ℝ × ℝ, ∫ q : ℝ × (Vec2 × Vec2 × Vec2),
        2 * (Real.exp (z * q.1) * D_dens (pairCoordsDiffFun ((q.1, uv.1, uv.2), q.2))) := by
    refine integral_mono_ae hM_int.norm hD_reord.integral_prod_left (Eventually.of_forall fun uv => ?_)
    calc ‖M_D z P k k' D_dens uv‖
        ≤ ∫ q : ℝ × (Vec2 × Vec2 × Vec2), ‖G (uv, q)‖ := norm_integral_le_integral_norm _
      _ = ∫ q : ℝ × (Vec2 × Vec2 × Vec2),
            2 * (Real.exp (z * q.1) * D_dens (pairCoordsDiffFun ((q.1, uv.1, uv.2), q.2))) := by
          refine integral_congr_ae (Eventually.of_forall fun q => ?_)
          dsimp only [G]
          rw [norm_mul, Complex.norm_exp, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (hD_nn _)]
          have hre : ((z : ℂ) * (q.1 : ℂ) - Complex.I * ((dot2 P q.2.1 : ℝ) : ℂ) +
              Complex.I * ((dot2 k q.2.2.1 : ℝ) : ℂ) - Complex.I * ((dot2 k' q.2.2.2 : ℝ) : ℂ)).re =
              z * q.1 := by simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
          rw [hre]; ring
  refine hnorm_le.trans_eq ?_
  rw [← integral_prod _ hD_reord, integral_const_mul]
  congr 1
  exact measurePreserving_pairReorderEquiv.integral_comp pairReorderEquiv.measurableEmbedding
    (fun p => Real.exp (z * p.1.1) * D_dens (pairCoordsDiffFun p))

lemma spatialFT_and_pairAlpha_bounds (z : ℝ) (A : Vec3 → ℝ) (hA_sm : ContDiff ℝ ∞ A)
    (hA_supp : HasCompactSupport A) :
    ∃ (C_sp C_α1 C_αinf : ℝ), 0 ≤ C_sp ∧ 0 ≤ C_α1 ∧ 0 ≤ C_αinf ∧
      (∀ (p : Vec2) (t : ℝ), ‖spatialFT A p t‖ ≤ C_sp) ∧
      (∀ (p₁ p₂ : Vec2),
        (∀ r : ℝ, ‖pairAlpha z (spatialFT A p₁) (spatialFT A p₂) r‖ ≤ C_αinf) ∧
        (∫ r : ℝ, ‖pairAlpha z (spatialFT A p₁) (spatialFT A p₂) r‖) ≤ C_α1 ∧
        (∀ r : ℝ, ‖pairAlpha' z (spatialFT A p₁) (spatialFT A p₂) r‖ ≤ C_αinf) ∧
        (∫ r : ℝ, ‖pairAlpha' z (spatialFT A p₁) (spatialFT A p₂) r‖) ≤ C_α1) := by
  obtain ⟨R, hR⟩ := hA_supp.isCompact.isBounded.subset_closedBall (0 : Vec3)
  let M : ℝ := max R 1
  have hM : 0 < M := by positivity
  have hA_zero : ∀ x : Vec3, x ∉ cube3 M → A x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hts => hx (by
      have hd : dist x (0 : Vec3) ≤ R := by simpa [Metric.mem_closedBall] using hR hts
      rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff] at hd
      have hRM : R ≤ M := le_max_left R 1
      have h1 : |x.1| ≤ R := by simpa [Real.dist_eq] using hd.1
      have h2 : |x.2.1| ≤ R := by simpa [Real.dist_eq] using hd.2.1
      have h3 : |x.2.2| ≤ R := by simpa [Real.dist_eq] using hd.2.2
      exact ⟨abs_le.mp (h1.trans hRM), abs_le.mp (h2.trans hRM), abs_le.mp (h3.trans hRM)⟩)
  obtain ⟨BA, hBA⟩ := hA_sm.continuous.bounded_above_of_compact_support hA_supp
  let B : ℝ := max BA 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hA_bd : ∀ x : Vec3, |A x| ≤ B := fun x =>
    (by simpa [Real.norm_eq_abs] using hBA x : |A x| ≤ BA).trans (le_max_left _ _)
  let S2 : Set Vec2 := Set.Icc (-M) M ×ˢ Set.Icc (-M) M
  have hS2_comp : IsCompact S2 := isCompact_Icc.prod isCompact_Icc
  have hS2_m : MeasurableSet S2 := measurableSet_Icc.prod measurableSet_Icc
  have hvol_S2 : (volume S2).toReal = (2 * M) ^ 2 := by
    simp only [S2, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ M - -M)]
    ring
  let C_sp : ℝ := B * (2 * M) ^ 2
  have hCsp_nn : 0 ≤ C_sp := by positivity
  have hsp_zero : ∀ (p : Vec2) (t : ℝ), t ∉ Set.Icc (-M) M → spatialFT A p t = 0 := fun p t ht => by
    unfold spatialFT
    have h0 : ∀ ξ : Vec2, A (t, ξ.1, ξ.2) = 0 := fun ξ => hA_zero (t, ξ.1, ξ.2) fun hmem => ht hmem.1
    simp [h0]
  have hsp_bd : ∀ (p : Vec2) (t : ℝ), ‖spatialFT A p t‖ ≤ C_sp := fun p t => by
    unfold spatialFT
    calc ‖∫ ξ : Vec2, Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) * (A (t, ξ.1, ξ.2) : ℂ)‖
        ≤ ∫ ξ : Vec2, ‖Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) * (A (t, ξ.1, ξ.2) : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : Vec2, S2.indicator (fun _ => B) ξ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((integrable_indicator_iff hS2_m).mpr (integrableOn_const hS2_comp.measure_lt_top.ne))
            (Eventually.of_forall fun ξ => ?_)
          dsimp only
          rw [norm_mul, show Complex.I * ((dot2 p ξ : ℝ) : ℂ) = ((dot2 p ξ : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          by_cases hξ : ξ ∈ S2
          · rw [Set.indicator_of_mem hξ]; exact hA_bd _
          · rw [Set.indicator_of_notMem hξ, hA_zero (t, ξ.1, ξ.2) (fun hmem => hξ ⟨hmem.2.1, hmem.2.2⟩), abs_zero]
      _ = C_sp := by
          rw [integral_indicator hS2_m, setIntegral_const, Measure.real_def, hvol_S2, smul_eq_mul]; dsimp [C_sp]; ring
  let E_M : ℝ := Real.exp (|z| * M)
  let C_αinf : ℝ := C_sp ^ 2 * E_M * (2 * M)
  let C_α1 : ℝ := C_αinf * (4 * M)
  have hCinf_nn : 0 ≤ C_αinf := by positivity
  have hC1_nn : 0 ≤ C_α1 := by positivity
  -- Helper proving uniform sup + L1 bound for `pairAlpha z g₁ g₂` for ANY `g₁, g₂` supported in `[-M, M]` with `‖gᵢ‖ ≤ C_sp`!
  have hgen : ∀ (g₁ g₂ : ℝ → ℂ),
      (∀ t, t ∉ Set.Icc (-M) M → g₁ t = 0) → (∀ t, t ∉ Set.Icc (-M) M → g₂ t = 0) →
      (∀ t, ‖g₁ t‖ ≤ C_sp) → (∀ t, ‖g₂ t‖ ≤ C_sp) →
      (∀ r : ℝ, ‖pairAlpha z g₁ g₂ r‖ ≤ C_αinf) ∧ (∫ r : ℝ, ‖pairAlpha z g₁ g₂ r‖) ≤ C_α1 := by
    intro g₁ g₂ hg1z hg2z hg1b hg2b
    have hzero : ∀ r : ℝ, r ∉ Set.Icc (-(2 * M)) (2 * M) → pairAlpha z g₁ g₂ r = 0 := fun r hr => by
      unfold pairAlpha
      have h0 : ∀ a : ℝ, g₁ (a - r) * g₂ a * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((2 * a - r : ℝ) : ℂ)) = 0 := fun a => by
        by_cases ha : a ∈ Set.Icc (-M) M
        · have har : a - r ∉ Set.Icc (-M) M := fun hmem => hr ⟨by linarith [ha.1, ha.2, hmem.1, hmem.2],
              by linarith [ha.1, ha.2, hmem.1, hmem.2]⟩
          rw [hg1z (a - r) har, zero_mul, zero_mul]
        · rw [hg2z a ha, mul_zero, zero_mul]
      simp_rw [h0]; simp
    have hsup : ∀ r : ℝ, ‖pairAlpha z g₁ g₂ r‖ ≤ C_αinf := fun r => by
      by_cases hr : r ∈ Set.Icc (-(2 * M)) (2 * M)
      · unfold pairAlpha
        calc ‖∫ a : ℝ, g₁ (a - r) * g₂ a * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((2 * a - r : ℝ) : ℂ))‖
            ≤ ∫ a : ℝ, ‖g₁ (a - r) * g₂ a * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((2 * a - r : ℝ) : ℂ))‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ a : ℝ, (Set.Icc (-M) M).indicator (fun _ => C_sp ^ 2 * E_M) a := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne))
                (Eventually.of_forall fun a => ?_)
              dsimp only
              by_cases ha : a ∈ Set.Icc (-M) M
              · by_cases har : a - r ∈ Set.Icc (-M) M
                · rw [Set.indicator_of_mem ha, norm_mul, norm_mul, Complex.norm_exp]
                  have hre : (-((z / 2 : ℝ) : ℂ) * ((2 * a - r : ℝ) : ℂ)).re = -(z / 2) * (2 * a - r) := by
                    simp [Complex.mul_re]
                  rw [hre]
                  have hexp_le : -(z / 2) * (2 * a - r) ≤ |z| * M := by
                    have h1 : |2 * a - r| ≤ 2 * M := abs_le.mpr ⟨by linarith [ha.1, har.1], by linarith [ha.2, har.2]⟩
                    calc -(z / 2) * (2 * a - r) ≤ |-(z / 2) * (2 * a - r)| := le_abs_self _
                      _ = |z| / 2 * |2 * a - r| := by rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                      _ ≤ |z| / 2 * (2 * M) := by gcongr
                      _ = |z| * M := by ring
                  calc ‖g₁ (a - r)‖ * ‖g₂ a‖ * Real.exp (-(z / 2) * (2 * a - r))
                      ≤ C_sp * C_sp * Real.exp (|z| * M) := by gcongr; exact hg1b _; exact hg2b _
                    _ = C_sp ^ 2 * E_M := by dsimp [E_M]; ring
                · rw [Set.indicator_of_mem ha, hg1z _ har, zero_mul, zero_mul, norm_zero]; positivity
              · rw [Set.indicator_of_notMem ha, hg2z a ha, mul_zero, zero_mul, norm_zero]
          _ = C_αinf := by
              rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def, Real.volume_Icc,
                ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; dsimp [C_αinf]; ring
      · rw [hzero r hr, norm_zero]; exact hCinf_nn
    refine ⟨hsup, ?_⟩
    calc ∫ r : ℝ, ‖pairAlpha z g₁ g₂ r‖
        ≤ ∫ r : ℝ, (Set.Icc (-(2 * M)) (2 * M)).indicator (fun _ => C_αinf) r := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne))
            (Eventually.of_forall fun r => ?_)
          dsimp only
          by_cases hr : r ∈ Set.Icc (-(2 * M)) (2 * M)
          · rw [Set.indicator_of_mem hr]; exact hsup r
          · rw [Set.indicator_of_notMem hr, hzero r hr, norm_zero]
      _ = C_α1 := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; dsimp [C_α1]; ring
  refine ⟨C_sp, C_α1, C_αinf, hCsp_nn, hC1_nn, hCinf_nn, hsp_bd, fun p₁ p₂ => ?_⟩
  obtain ⟨h1, h2⟩ := hgen (spatialFT A p₁) (spatialFT A p₂) (hsp_zero p₁) (hsp_zero p₂) (hsp_bd p₁) (hsp_bd p₂)
  obtain ⟨h3, h4⟩ := hgen (fun t => spatialFT A p₁ (-t)) (fun t => spatialFT A p₂ (-t))
    (fun t ht => hsp_zero p₁ (-t) fun hm => ht ⟨by linarith [hm.2], by linarith [hm.1]⟩)
    (fun t ht => hsp_zero p₂ (-t) fun hm => ht ⟨by linarith [hm.2], by linarith [hm.1]⟩)
    (fun t => hsp_bd p₁ (-t)) (fun t => hsp_bd p₂ (-t))
  have hpeq : pairAlpha' z (spatialFT A p₁) (spatialFT A p₂) =
      pairAlpha z (fun t => spatialFT A p₁ (-t)) (fun t => spatialFT A p₂ (-t)) :=
    funext (pairAlpha'_eq_pairAlpha z _ _)
  rw [hpeq]; exact ⟨h1, h2, h3, h4⟩

/-- **Core Fubini convolution identity for any smooth compactly supported kernel `A : Vec3 → ℝ`:**
proves BOTH absolute integrability of `e^{z T} |smearedUrsell4 A D_dens|` at every `(s, s')`
AND the exact transform identity `transform_A = (α_A ⊗ α'_A) ∗ M_D`. -/
theorem sec6_smeared_integrable_and_conv (z : ℝ) (A : Vec3 → ℝ)
    (hA_sm : ContDiff ℝ ∞ A) (hA_supp : HasCompactSupport A)
    (D_dens : Vec3 × Vec3 × Vec3 → ℝ) (hD_meas : Measurable D_dens) (hD_nn : ∀ u, 0 ≤ D_dens u)
    (hD_int : Integrable (fun p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) =>
      Real.exp (z * p.1.1) * D_dens (pairCoordsDiffFun p)) volume)
    (P k k' : Vec2) (s s' : ℝ) :
    let p₁ : Vec2 := add2 (smul2 (1 / 2) P) k
    let p₂ : Vec2 := sub2 (smul2 (1 / 2) P) k
    let p₁' : Vec2 := add2 (smul2 (1 / 2) P) k'
    let p₂' : Vec2 := sub2 (smul2 (1 / 2) P) k'
    Integrable (fun p : ℝ × (Vec2 × Vec2 × Vec2) =>
      Real.exp (z * p.1) * |smearedUrsell4 A D_dens (pairCoordsDiffFun ((p.1, s, s'), p.2))|) volume ∧
    (∫ p : ℝ × Vec2 × Vec2,
      Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 (ofRealVec2 k) (ofRealVec2 p.2.1) -
        Complex.I * cdot2 (ofRealVec2 k') (ofRealVec2 p.2.2)) *
      fixedDiskCT (smearedUrsell4 A D_dens) p.1 P s p.2.1 s' p.2.2) =
    ∫ uv : ℝ × ℝ,
      pairAlpha z (spatialFT A p₁) (spatialFT A p₂) (s - uv.1) *
      pairAlpha' z (spatialFT A (neg2 p₁')) (spatialFT A (neg2 p₂')) (s' - uv.2) *
      M_D z P k k' D_dens uv := by
  intro p₁ p₂ p₁' p₂'
  have hM_meas : Measurable (M_D z P k k' D_dens) := measurable_M_D z P k k' D_dens hD_meas
  obtain ⟨hM_int, _⟩ := integrable_M_D z P k k' D_dens hD_meas hD_nn hD_int
  have hA_supp_R : ∃ R : ℝ, 0 < R ∧ ∀ x : Vec3, x ∉ cube3 R → A x = 0 := by
    obtain ⟨R0, hR0⟩ := hA_supp.isCompact.isBounded.subset_closedBall (0 : Vec3)
    refine ⟨max R0 1, by positivity, fun x hx => image_eq_zero_of_notMem_tsupport fun hts => hx (by
      have hd : dist x (0 : Vec3) ≤ R0 := by simpa [Metric.mem_closedBall] using hR0 hts
      rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff] at hd
      have hRM : R0 ≤ max R0 1 := le_max_left R0 1
      have h1 : |x.1| ≤ R0 := by simpa [Real.dist_eq] using hd.1
      have h2 : |x.2.1| ≤ R0 := by simpa [Real.dist_eq] using hd.2.1
      have h3 : |x.2.2| ≤ R0 := by simpa [Real.dist_eq] using hd.2.2
      exact ⟨abs_le.mp (h1.trans hRM), abs_le.mp (h2.trans hRM), abs_le.mp (h3.trans hRM)⟩)⟩
  obtain ⟨R, hR_pos, hA_zero⟩ := hA_supp_R
  obtain ⟨BA, hBA⟩ := hA_sm.continuous.bounded_above_of_compact_support hA_supp
  let B : ℝ := max BA 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hA_bd : ∀ x : Vec3, |A x| ≤ B := fun x =>
    (by simpa [Real.norm_eq_abs] using hBA x : |A x| ≤ BA).trans (le_max_left _ _)
  let hu_map : (ℝ × (Vec2 × Vec2 × Vec2)) × (Vec3 × Vec3 × Vec3 × Vec3) → Vec3 × Vec3 × Vec3 := fun a =>
    let u := pairCoordsDiffFun ((a.1.1, s, s'), a.1.2)
    (sub3 (sub3 u.1 a.2.1) (neg3 a.2.2.2.2),
     sub3 (sub3 u.2.1 a.2.2.1) (neg3 a.2.2.2.2),
     sub3 (sub3 u.2.2 a.2.2.2.1) (neg3 a.2.2.2.2))
  have hhu_m : Measurable hu_map := by
    have hsub3_m : Measurable (fun p : Vec3 × Vec3 => sub3 p.1 p.2) := by
      unfold sub3
      exact (measurable_fst.fst.sub measurable_snd.fst).prodMk
        ((measurable_fst.snd.fst.sub measurable_snd.snd.fst).prodMk
          (measurable_fst.snd.snd.sub measurable_snd.snd.snd))
    have hneg3_m : Measurable neg3 := by
      unfold neg3
      exact measurable_fst.neg.prodMk (measurable_snd.fst.neg.prodMk measurable_snd.snd.neg)
    have hu0_m : Measurable (fun a : (ℝ × (Vec2 × Vec2 × Vec2)) × (Vec3 × Vec3 × Vec3 × Vec3) =>
        pairCoordsDiffFun ((a.1.1, s, s'), a.1.2)) :=
      measurable_pairCoordsDiffFun_psi.comp
        ((measurable_fst.fst.prodMk (measurable_const.prodMk measurable_const)).prodMk measurable_fst.snd)
    have h1 := hsub3_m.comp ((hsub3_m.comp (hu0_m.fst.prodMk measurable_snd.fst)).prodMk
      (hneg3_m.comp measurable_snd.snd.snd.snd))
    have h2 := hsub3_m.comp ((hsub3_m.comp (hu0_m.snd.fst.prodMk measurable_snd.snd.fst)).prodMk
      (hneg3_m.comp measurable_snd.snd.snd.snd))
    have h3 := hsub3_m.comp ((hsub3_m.comp (hu0_m.snd.snd.prodMk measurable_snd.snd.snd.fst)).prodMk
      (hneg3_m.comp measurable_snd.snd.snd.snd))
    exact h1.prodMk (h2.prodMk h3)
  let F19_abs : (ℝ × (Vec2 × Vec2 × Vec2)) × (Vec3 × Vec3 × Vec3 × Vec3) → ℝ := fun a =>
    Real.exp (z * a.1.1) * (|A a.2.1| * |A a.2.2.1| * |A a.2.2.2.1| * |A a.2.2.2.2| * (2 * D_dens (hu_map a)))
  have hF19_meas : Measurable F19_abs := by
    have hAm : Measurable (fun x : Vec3 => |A x|) := (continuous_abs.comp hA_sm.continuous).measurable
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst.fst)).mul
      (((((hAm.comp measurable_snd.fst).mul (hAm.comp measurable_snd.snd.fst)).mul
        (hAm.comp measurable_snd.snd.snd.fst)).mul (hAm.comp measurable_snd.snd.snd.snd)).mul
        (measurable_const.mul (hD_meas.comp hhu_m)))
  -- Tonelli upper bound on `F19_abs`
  have htonelli_lt : ∫⁻ p, ‖F19_abs p‖ₑ < ⊤ := by
    have hnn : ∀ p, 0 ≤ F19_abs p := fun p => by
      dsimp only [F19_abs]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (mul_nonneg zero_le_two (hD_nn _)))
    have heq_ofReal : ∀ p, ‖F19_abs p‖ₑ = ENNReal.ofReal (F19_abs p) := fun p => by
      rw [← ofReal_norm, Real.norm_of_nonneg (hnn p)]
    simp_rw [heq_ofReal]
    rw [Measure.volume_eq_prod,
      lintegral_prod_symm (fun p => ENNReal.ofReal (F19_abs p)) (ENNReal.measurable_ofReal.comp hF19_meas).aemeasurable]
    have hshift_w : ∀ w : Vec3 × Vec3 × Vec3 × Vec3,
        (∫⁻ q : ℝ × (Vec2 × Vec2 × Vec2), ENNReal.ofReal (F19_abs (q, w))) =
        ENNReal.ofReal (2 * |A w.1| * |A w.2.1| * |A w.2.2.1| * |A w.2.2.2| *
          Real.exp (z * ((w.2.2.1.1 + w.2.2.2.1) / 2 - (w.1.1 + w.2.1.1) / 2))) *
        ∫⁻ q : ℝ × (Vec2 × Vec2 × Vec2),
          ENNReal.ofReal (Real.exp (z * q.1) *
            D_dens (pairCoordsDiffFun ((q.1, s - (w.2.1.1 - w.1.1), s' - (w.2.2.1.1 - w.2.2.2.1)), q.2))) := fun w => by
      rw [← (measurePreserving_pairShiftInnerEquiv w).lintegral_comp_emb (pairShiftInnerEquiv w).measurableEmbedding,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun q => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [F19_abs, hu_map]
      rw [pairCoordsDiffFun_shift s s' w q]
      have hT : (pairShiftInnerEquiv w q).1 = q.1 + ((w.2.2.1.1 + w.2.2.2.1) / 2 - (w.1.1 + w.2.1.1) / 2) := rfl
      rw [hT, mul_add, Real.exp_add]; ring
    simp_rw [hshift_w]
    let K_w : ℝ := 2 * B ^ 4 * Real.exp (2 * |z| * R)
    let g_uv : ℝ × ℝ → ENNReal := fun uv =>
      ∫⁻ q : ℝ × (Vec2 × Vec2 × Vec2),
        ENNReal.ofReal (Real.exp (z * q.1) * D_dens (pairCoordsDiffFun ((q.1, uv.1, uv.2), q.2)))
    have hg_uv_meas : Measurable g_uv := by
      have hp : Measurable (fun a : (ℝ × ℝ) × (ℝ × (Vec2 × Vec2 × Vec2)) =>
          pairCoordsDiffFun ((a.2.1, a.1.1, a.1.2), a.2.2)) :=
        measurable_pairCoordsDiffFun_psi.comp
          ((measurable_snd.fst.prodMk (measurable_fst.fst.prodMk measurable_fst.snd)).prodMk measurable_snd.snd)
      have hm_in : Measurable (fun a : (ℝ × ℝ) × (ℝ × (Vec2 × Vec2 × Vec2)) =>
          ENNReal.ofReal (Real.exp (z * a.2.1) * D_dens (pairCoordsDiffFun ((a.2.1, a.1.1, a.1.2), a.2.2)))) :=
        ENNReal.measurable_ofReal.comp
          ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd.fst)).mul (hD_meas.comp hp))
      exact hm_in.lintegral_prod_right'
    have hg_uv_int : ∫⁻ uv : ℝ × ℝ, g_uv uv < ⊤ := by
      dsimp only [g_uv]
      have hp : Measurable (fun a : (ℝ × ℝ) × (ℝ × (Vec2 × Vec2 × Vec2)) =>
          pairCoordsDiffFun ((a.2.1, a.1.1, a.1.2), a.2.2)) :=
        measurable_pairCoordsDiffFun_psi.comp
          ((measurable_snd.fst.prodMk (measurable_fst.fst.prodMk measurable_fst.snd)).prodMk measurable_snd.snd)
      have hm_in : Measurable (fun a : (ℝ × ℝ) × (ℝ × (Vec2 × Vec2 × Vec2)) =>
          ENNReal.ofReal (Real.exp (z * a.2.1) * D_dens (pairCoordsDiffFun ((a.2.1, a.1.1, a.1.2), a.2.2)))) :=
        ENNReal.measurable_ofReal.comp
          ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd.fst)).mul (hD_meas.comp hp))
      rw [← lintegral_prod (fun a : (ℝ × ℝ) × (ℝ × (Vec2 × Vec2 × Vec2)) =>
          ENNReal.ofReal (Real.exp (z * a.2.1) * D_dens (pairCoordsDiffFun ((a.2.1, a.1.1, a.1.2), a.2.2))))
          hm_in.aemeasurable, ← Measure.volume_eq_prod]
      have hre := (measurePreserving_pairReorderEquiv.integrable_comp_emb pairReorderEquiv.measurableEmbedding).mpr hD_int
      refine lt_of_le_of_lt (lintegral_mono fun a => ?_) hre.2
      dsimp only [Function.comp_apply, pairReorderEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hD_nn _))]
    let S2R : Set Vec2 := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
    have hS2R_m : MeasurableSet S2R := measurableSet_Icc.prod measurableSet_Icc
    let indI : ℝ → ENNReal := (Set.Icc (-R) R).indicator (fun _ => 1)
    let indS2 : Vec2 → ENNReal := S2R.indicator (fun _ => 1)
    have hindI_m : Measurable indI := measurable_const.indicator measurableSet_Icc
    have hindS2_m : Measurable indS2 := measurable_const.indicator hS2R_m
    have hpt_le : ∀ w : Vec3 × Vec3 × Vec3 × Vec3,
        ENNReal.ofReal (2 * |A w.1| * |A w.2.1| * |A w.2.2.1| * |A w.2.2.2| *
          Real.exp (z * ((w.2.2.1.1 + w.2.2.2.1) / 2 - (w.1.1 + w.2.1.1) / 2))) *
          g_uv (s - (w.2.1.1 - w.1.1), s' - (w.2.2.1.1 - w.2.2.2.1)) ≤
        ENNReal.ofReal K_w *
          (indS2 (w.1.2.1, w.1.2.2) * (indI w.2.1.1 * indS2 (w.2.1.2.1, w.2.1.2.2)) *
           indS2 (w.2.2.1.2.1, w.2.2.1.2.2) * (indI w.2.2.2.1 * indS2 (w.2.2.2.2.1, w.2.2.2.2.2)) *
           g_uv (s - (w.2.1.1 - w.1.1), s' - (w.2.2.1.1 - w.2.2.2.1))) := fun w => by
      by_cases hmem : w.1 ∈ cube3 R ∧ w.2.1 ∈ cube3 R ∧ w.2.2.1 ∈ cube3 R ∧ w.2.2.2 ∈ cube3 R
      · obtain ⟨h0, h1, h2, h3⟩ := hmem
        rw [show indS2 (w.1.2.1, w.1.2.2) = 1 from Set.indicator_of_mem (show (w.1.2.1, w.1.2.2) ∈ S2R from ⟨h0.2.1, h0.2.2⟩) _,
          show indI w.2.1.1 = 1 from Set.indicator_of_mem h1.1 _,
          show indS2 (w.2.1.2.1, w.2.1.2.2) = 1 from Set.indicator_of_mem (show (w.2.1.2.1, w.2.1.2.2) ∈ S2R from ⟨h1.2.1, h1.2.2⟩) _,
          show indS2 (w.2.2.1.2.1, w.2.2.1.2.2) = 1 from Set.indicator_of_mem (show (w.2.2.1.2.1, w.2.2.1.2.2) ∈ S2R from ⟨h2.2.1, h2.2.2⟩) _,
          show indI w.2.2.2.1 = 1 from Set.indicator_of_mem h3.1 _,
          show indS2 (w.2.2.2.2.1, w.2.2.2.2.2) = 1 from Set.indicator_of_mem (show (w.2.2.2.2.1, w.2.2.2.2.2) ∈ S2R from ⟨h3.2.1, h3.2.2⟩) _,
          mul_one, mul_one, mul_one, mul_one, one_mul]
        gcongr
        have hexp_le : z * ((w.2.2.1.1 + w.2.2.2.1) / 2 - (w.1.1 + w.2.1.1) / 2) ≤ 2 * |z| * R := by
          have ha : |(w.2.2.1.1 + w.2.2.2.1) / 2 - (w.1.1 + w.2.1.1) / 2| ≤ 2 * R := abs_le.mpr
            ⟨by linarith [h0.1.1, h0.1.2, h1.1.1, h1.1.2, h2.1.1, h2.1.2, h3.1.1, h3.1.2],
             by linarith [h0.1.1, h0.1.2, h1.1.1, h1.1.2, h2.1.1, h2.1.2, h3.1.1, h3.1.2]⟩
          calc z * ((w.2.2.1.1 + w.2.2.2.1) / 2 - (w.1.1 + w.2.1.1) / 2)
              ≤ |z * ((w.2.2.1.1 + w.2.2.2.1) / 2 - (w.1.1 + w.2.1.1) / 2)| := le_abs_self _
            _ = |z| * |(w.2.2.1.1 + w.2.2.2.1) / 2 - (w.1.1 + w.2.1.1) / 2| := abs_mul _ _
            _ ≤ |z| * (2 * R) := by gcongr
            _ = 2 * |z| * R := by ring
        calc 2 * |A w.1| * |A w.2.1| * |A w.2.2.1| * |A w.2.2.2| *
              Real.exp (z * ((w.2.2.1.1 + w.2.2.2.1) / 2 - (w.1.1 + w.2.1.1) / 2))
            ≤ 2 * B * B * B * B * Real.exp (2 * |z| * R) := by
              gcongr; exact hA_bd _; exact hA_bd _; exact hA_bd _; exact hA_bd _
          _ = K_w := by dsimp [K_w]; ring
      · have hprod0 : |A w.1| * |A w.2.1| * |A w.2.2.1| * |A w.2.2.2| = 0 := by
          by_cases h0 : w.1 ∈ cube3 R
          · by_cases h1 : w.2.1 ∈ cube3 R
            · by_cases h2 : w.2.2.1 ∈ cube3 R
              · have h3 : w.2.2.2 ∉ cube3 R := fun h3 => hmem ⟨h0, h1, h2, h3⟩
                rw [hA_zero _ h3, abs_zero, mul_zero]
              · rw [hA_zero _ h2, abs_zero, mul_zero, zero_mul]
            · rw [hA_zero _ h1, abs_zero, mul_zero, zero_mul, zero_mul]
          · rw [hA_zero _ h0, abs_zero, zero_mul, zero_mul, zero_mul]
        have hzero : 2 * |A w.1| * |A w.2.1| * |A w.2.2.1| * |A w.2.2.2| *
            Real.exp (z * ((w.2.2.1.1 + w.2.2.2.1) / 2 - (w.1.1 + w.2.1.1) / 2)) = 0 := by
          calc 2 * |A w.1| * |A w.2.1| * |A w.2.2.1| * |A w.2.2.2| *
                Real.exp (z * ((w.2.2.1.1 + w.2.2.2.1) / 2 - (w.1.1 + w.2.1.1) / 2))
              = 2 * (|A w.1| * |A w.2.1| * |A w.2.2.1| * |A w.2.2.2|) *
                Real.exp (z * ((w.2.2.1.1 + w.2.2.2.1) / 2 - (w.1.1 + w.2.1.1) / 2)) := by ring
            _ = 0 := by rw [hprod0]; ring
        rw [hzero, ENNReal.ofReal_zero, zero_mul]; exact bot_le
    refine lt_of_le_of_lt (lintegral_mono hpt_le) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hvolS2_eq : (∫⁻ ξ : Vec2, indS2 ξ) = volume S2R := by
      dsimp only [indS2]; rw [lintegral_indicator hS2R_m, lintegral_one, Measure.restrict_apply_univ]
    have hvolI_eq : (∫⁻ t : ℝ, indI t) = volume (Set.Icc (-R) R) := by
      dsimp only [indI]; rw [lintegral_indicator measurableSet_Icc, lintegral_one, Measure.restrict_apply_univ]
    have hm_all : Measurable (fun w : Vec3 × Vec3 × Vec3 × Vec3 =>
        indS2 (w.1.2.1, w.1.2.2) * (indI w.2.1.1 * indS2 (w.2.1.2.1, w.2.1.2.2)) *
        indS2 (w.2.2.1.2.1, w.2.2.1.2.2) * (indI w.2.2.2.1 * indS2 (w.2.2.2.2.1, w.2.2.2.2.2)) *
        g_uv (s - (w.2.1.1 - w.1.1), s' - (w.2.2.1.1 - w.2.2.2.1))) :=
      ((((hindS2_m.comp measurable_fst.snd).mul
        ((hindI_m.comp measurable_snd.fst.fst).mul (hindS2_m.comp measurable_snd.fst.snd))).mul
        (hindS2_m.comp measurable_snd.snd.fst.snd)).mul
        ((hindI_m.comp measurable_snd.snd.snd.fst).mul (hindS2_m.comp measurable_snd.snd.snd.snd))).mul
        (hg_uv_meas.comp ((measurable_const.sub (measurable_snd.fst.fst.sub measurable_fst.fst)).prodMk
          (measurable_const.sub (measurable_snd.snd.fst.fst.sub measurable_snd.snd.snd.fst))))
    have hiter : ∫⁻ w : Vec3 × Vec3 × Vec3 × Vec3,
        indS2 (w.1.2.1, w.1.2.2) * (indI w.2.1.1 * indS2 (w.2.1.2.1, w.2.1.2.2)) *
        indS2 (w.2.2.1.2.1, w.2.2.1.2.2) * (indI w.2.2.2.1 * indS2 (w.2.2.2.2.1, w.2.2.2.2.2)) *
        g_uv (s - (w.2.1.1 - w.1.1), s' - (w.2.2.1.1 - w.2.2.2.1)) =
        (volume S2R) ^ 4 * (volume (Set.Icc (-R) R)) ^ 2 * ∫⁻ uv : ℝ × ℝ, g_uv uv := by
      rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm_all.aemeasurable]
      have hstep0 : ∀ w123 : Vec3 × Vec3 × Vec3,
          (∫⁻ w0 : Vec3, indS2 (w0.2.1, w0.2.2) * (indI w123.1.1 * indS2 (w123.1.2.1, w123.1.2.2)) *
            indS2 (w123.2.1.2.1, w123.2.1.2.2) * (indI w123.2.2.1 * indS2 (w123.2.2.2.1, w123.2.2.2.2)) *
            g_uv (s - (w123.1.1 - w0.1), s' - (w123.2.1.1 - w123.2.2.1))) =
          volume S2R * (indI w123.1.1 * indS2 (w123.1.2.1, w123.1.2.2) *
            indS2 (w123.2.1.2.1, w123.2.1.2.2) * (indI w123.2.2.1 * indS2 (w123.2.2.2.1, w123.2.2.2.2))) *
          ∫⁻ u : ℝ, g_uv (u, s' - (w123.2.1.1 - w123.2.2.1)) := fun w123 => by
        rw [Measure.volume_eq_prod, lintegral_prod (fun w0 : Vec3 =>
            indS2 (w0.2.1, w0.2.2) * (indI w123.1.1 * indS2 (w123.1.2.1, w123.1.2.2)) *
            indS2 (w123.2.1.2.1, w123.2.1.2.2) * (indI w123.2.2.1 * indS2 (w123.2.2.2.1, w123.2.2.2.2)) *
            g_uv (s - (w123.1.1 - w0.1), s' - (w123.2.1.1 - w123.2.2.1)))
          (hm_all.comp (measurable_id.prodMk measurable_const)).aemeasurable]
        have hrew : ∀ t0 : ℝ,
            (∫⁻ ξ0 : Vec2, indS2 ξ0 * (indI w123.1.1 * indS2 (w123.1.2.1, w123.1.2.2)) *
              indS2 (w123.2.1.2.1, w123.2.1.2.2) * (indI w123.2.2.1 * indS2 (w123.2.2.2.1, w123.2.2.2.2)) *
              g_uv (s - (w123.1.1 - t0), s' - (w123.2.1.1 - w123.2.2.1))) =
            (volume S2R * (indI w123.1.1 * indS2 (w123.1.2.1, w123.1.2.2) *
              indS2 (w123.2.1.2.1, w123.2.1.2.2) * (indI w123.2.2.1 * indS2 (w123.2.2.2.1, w123.2.2.2.2)))) *
              g_uv (s - (w123.1.1 - t0), s' - (w123.2.1.1 - w123.2.2.1)) := fun t0 => by
          have hpull : (fun ξ0 : Vec2 => indS2 ξ0 * (indI w123.1.1 * indS2 (w123.1.2.1, w123.1.2.2)) *
              indS2 (w123.2.1.2.1, w123.2.1.2.2) * (indI w123.2.2.1 * indS2 (w123.2.2.2.1, w123.2.2.2.2)) *
              g_uv (s - (w123.1.1 - t0), s' - (w123.2.1.1 - w123.2.2.1))) =
            fun ξ0 => indS2 ξ0 * ((indI w123.1.1 * indS2 (w123.1.2.1, w123.1.2.2) *
              indS2 (w123.2.1.2.1, w123.2.1.2.2) * (indI w123.2.2.1 * indS2 (w123.2.2.2.1, w123.2.2.2.2))) *
              g_uv (s - (w123.1.1 - t0), s' - (w123.2.1.1 - w123.2.2.1))) := by ext ξ0; ring
          rw [hpull, lintegral_mul_const _ hindS2_m, hvolS2_eq]; ring
        simp_rw [hrew]
        rw [lintegral_const_mul _ (f := fun x : ℝ => g_uv (s - (w123.1.1 - x), s' - (w123.2.1.1 - w123.2.2.1)))
          (hg_uv_meas.comp ((measurable_const.sub (measurable_const.sub measurable_id)).prodMk measurable_const))]
        congr 1
        have hsh : (fun t0 : ℝ => g_uv (s - (w123.1.1 - t0), s' - (w123.2.1.1 - w123.2.2.1))) =
            fun t0 : ℝ => g_uv (t0 + (s - w123.1.1), s' - (w123.2.1.1 - w123.2.2.1)) := by ext t0; congr 2; ring
        rw [hsh]; exact lintegral_add_right_eq_self (fun u => g_uv (u, s' - (w123.2.1.1 - w123.2.2.1))) (s - w123.1.1)
      simp_rw [hstep0]
      let F_u : ℝ → ENNReal := fun v => ∫⁻ u : ℝ, g_uv (u, v)
      have hFu_m : Measurable F_u := hg_uv_meas.lintegral_prod_left'
      have hFu_int : (∫⁻ v : ℝ, F_u v) = ∫⁻ uv : ℝ × ℝ, g_uv uv := by
        dsimp only [F_u]; rw [Measure.volume_eq_prod, lintegral_prod_symm _ hg_uv_meas.aemeasurable]
      have hrew1 : (fun w123 : Vec3 × Vec3 × Vec3 =>
          volume S2R * (indI w123.1.1 * indS2 (w123.1.2.1, w123.1.2.2) *
            indS2 (w123.2.1.2.1, w123.2.1.2.2) * (indI w123.2.2.1 * indS2 (w123.2.2.2.1, w123.2.2.2.2))) *
          F_u (s' - (w123.2.1.1 - w123.2.2.1))) =
        fun w123 => (indI w123.1.1 * indS2 (w123.1.2.1, w123.1.2.2)) *
          (volume S2R * indS2 (w123.2.1.2.1, w123.2.1.2.2) *
            (indI w123.2.2.1 * indS2 (w123.2.2.2.1, w123.2.2.2.2)) *
            F_u (s' - (w123.2.1.1 - w123.2.2.1))) := by ext w123; ring
      change (∫⁻ w123 : Vec3 × Vec3 × Vec3,
          volume S2R * (indI w123.1.1 * indS2 (w123.1.2.1, w123.1.2.2) *
            indS2 (w123.2.1.2.1, w123.2.1.2.2) * (indI w123.2.2.1 * indS2 (w123.2.2.2.1, w123.2.2.2.2))) *
          F_u (s' - (w123.2.1.1 - w123.2.2.1))) = _
      have hm_w23 : Measurable (fun w23 : Vec3 × Vec3 =>
          volume S2R * indS2 (w23.1.2.1, w23.1.2.2) *
            (indI w23.2.1 * indS2 (w23.2.2.1, w23.2.2.2)) *
            F_u (s' - (w23.1.1 - w23.2.1))) :=
        ((measurable_const.mul (hindS2_m.comp measurable_fst.snd)).mul
          ((hindI_m.comp measurable_snd.fst).mul (hindS2_m.comp measurable_snd.snd))).mul
          (hFu_m.comp (measurable_const.sub (measurable_fst.fst.sub measurable_snd.fst)))
      rw [hrew1, Measure.volume_eq_prod, lintegral_prod_mul
        (f := fun w1 : Vec3 => indI w1.1 * indS2 (w1.2.1, w1.2.2))
        (g := fun w23 : Vec3 × Vec3 => volume S2R * indS2 (w23.1.2.1, w23.1.2.2) *
          (indI w23.2.1 * indS2 (w23.2.2.1, w23.2.2.2)) * F_u (s' - (w23.1.1 - w23.2.1)))
        ((hindI_m.comp measurable_fst).mul (hindS2_m.comp measurable_snd)).aemeasurable
        hm_w23.aemeasurable]
      have hw1_val : (∫⁻ w1 : Vec3, indI w1.1 * indS2 (w1.2.1, w1.2.2)) = volume (Set.Icc (-R) R) * volume S2R := by
        rw [Measure.volume_eq_prod, lintegral_prod_mul (f := indI) (g := indS2) hindI_m.aemeasurable hindS2_m.aemeasurable, hvolI_eq, hvolS2_eq]
      have hsymm_w23 := lintegral_prod_symm (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))
        (fun w23 : Vec3 × Vec3 =>
          volume S2R * indS2 (w23.1.2.1, w23.1.2.2) *
            (indI w23.2.1 * indS2 (w23.2.2.1, w23.2.2.2)) *
            F_u (s' - (w23.1.1 - w23.2.1))) hm_w23.aemeasurable
      rw [← Measure.volume_eq_prod] at hsymm_w23
      rw [hw1_val, hsymm_w23]
      have hstep2 : ∀ w3 : Vec3,
          (∫⁻ w2 : Vec3, volume S2R * indS2 (w2.2.1, w2.2.2) *
            (indI w3.1 * indS2 (w3.2.1, w3.2.2)) * F_u (s' - (w2.1 - w3.1))) =
          (volume S2R * volume S2R * (∫⁻ uv : ℝ × ℝ, g_uv uv)) * (indI w3.1 * indS2 (w3.2.1, w3.2.2)) := fun w3 => by
        rw [Measure.volume_eq_prod, lintegral_prod (fun w2 : Vec3 =>
            volume S2R * indS2 (w2.2.1, w2.2.2) * (indI w3.1 * indS2 (w3.2.1, w3.2.2)) * F_u (s' - (w2.1 - w3.1)))
          (((measurable_const.mul (hindS2_m.comp measurable_snd)).mul measurable_const).mul
            (hFu_m.comp (measurable_const.sub (measurable_fst.sub measurable_const)))).aemeasurable]
        have hrew2 : ∀ t2 : ℝ,
            (∫⁻ ξ2 : Vec2, volume S2R * indS2 ξ2 * (indI w3.1 * indS2 (w3.2.1, w3.2.2)) * F_u (s' - (t2 - w3.1))) =
            (volume S2R * volume S2R * (indI w3.1 * indS2 (w3.2.1, w3.2.2))) * F_u (s' - (t2 - w3.1)) := fun t2 => by
          have hpull : (fun ξ2 : Vec2 => volume S2R * indS2 ξ2 * (indI w3.1 * indS2 (w3.2.1, w3.2.2)) * F_u (s' - (t2 - w3.1))) =
            fun ξ2 => indS2 ξ2 * (volume S2R * (indI w3.1 * indS2 (w3.2.1, w3.2.2)) * F_u (s' - (t2 - w3.1))) := by ext ξ2; ring
          rw [hpull, lintegral_mul_const _ hindS2_m, hvolS2_eq]; ring
        simp_rw [hrew2]
        rw [lintegral_const_mul _ (f := fun t2 : ℝ => F_u (s' - (t2 - w3.1)))
          (hFu_m.comp (measurable_const.sub (measurable_id.sub measurable_const)))]
        have hsh2 : (fun t2 : ℝ => F_u (s' - (t2 - w3.1))) = fun t2 : ℝ => F_u ((s' + w3.1) - t2) := by ext t2; congr 1; ring
        rw [hsh2, lintegral_sub_left_eq_self F_u (s' + w3.1), hFu_int]; ring
      simp_rw [hstep2]
      rw [lintegral_const_mul _ (f := fun w3 : Vec3 => indI w3.1 * indS2 (w3.2.1, w3.2.2))
        ((hindI_m.comp measurable_fst).mul (hindS2_m.comp measurable_snd)), hw1_val]
      ring
    rw [hiter]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
        (ENNReal.pow_lt_top isCompact_Icc.measure_lt_top)) hg_uv_int)
  have hF19_int : Integrable F19_abs volume := ⟨hF19_meas.aestronglyMeasurable, htonelli_lt⟩
  have hsmear_meas : Measurable (fun q : ℝ × (Vec2 × Vec2 × Vec2) =>
      smearedUrsell4 A D_dens (pairCoordsDiffFun ((q.1, s, s'), q.2))) := by
    have hAm := hA_sm.continuous.measurable
    have hm : Measurable (fun a : (ℝ × (Vec2 × Vec2 × Vec2)) × (Vec3 × Vec3 × Vec3 × Vec3) =>
        A a.2.1 * A a.2.2.1 * A a.2.2.2.1 * A a.2.2.2.2 * (-2 * D_dens (hu_map a))) :=
      ((((hAm.comp measurable_snd.fst).mul (hAm.comp measurable_snd.snd.fst)).mul
        (hAm.comp measurable_snd.snd.snd.fst)).mul (hAm.comp measurable_snd.snd.snd.snd)).mul
        (measurable_const.mul (hD_meas.comp hhu_m))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hpart1 : Integrable (fun q : ℝ × (Vec2 × Vec2 × Vec2) =>
      Real.exp (z * q.1) * |smearedUrsell4 A D_dens (pairCoordsDiffFun ((q.1, s, s'), q.2))|) volume := by
    refine hF19_int.integral_prod_left.mono'
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
        (continuous_abs.measurable.comp hsmear_meas)).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    unfold smearedUrsell4
    calc Real.exp (z * q.1) * |∫ w : Vec3 × Vec3 × Vec3 × Vec3,
          A w.1 * A w.2.1 * A w.2.2.1 * A w.2.2.2 * (-2 * D_dens (hu_map (q, w)))|
        ≤ Real.exp (z * q.1) * ∫ w : Vec3 × Vec3 × Vec3 × Vec3,
          |A w.1 * A w.2.1 * A w.2.2.1 * A w.2.2.2 * (-2 * D_dens (hu_map (q, w)))| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.exp_pos _).le
      _ = ∫ w : Vec3 × Vec3 × Vec3 × Vec3, F19_abs (q, w) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          dsimp only [F19_abs]
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (hD_nn _)]
  refine ⟨hpart1, ?_⟩
  -- Complex 19D integrand
  let F19_c : (ℝ × (Vec2 × Vec2 × Vec2)) × (Vec3 × Vec3 × Vec3 × Vec3) → ℂ := fun a =>
    Complex.exp ((z : ℂ) * (a.1.1 : ℂ) - Complex.I * ((dot2 P a.1.2.1 : ℝ) : ℂ) +
      Complex.I * ((dot2 k a.1.2.2.1 : ℝ) : ℂ) - Complex.I * ((dot2 k' a.1.2.2.2 : ℝ) : ℂ)) *
    ((A a.2.1 : ℂ) * (A a.2.2.1 : ℂ) * (A a.2.2.2.1 : ℂ) * (A a.2.2.2.2 : ℂ) * (-(2 : ℂ) * (D_dens (hu_map a) : ℂ)))
  have hF19_c_int : Integrable F19_c volume := by
    have hAm := Complex.continuous_ofReal.measurable.comp hA_sm.continuous.measurable
    have hexp_q : Measurable (fun q : ℝ × (Vec2 × Vec2 × Vec2) =>
        Complex.exp ((z : ℂ) * (q.1 : ℂ) - Complex.I * ((dot2 P q.2.1 : ℝ) : ℂ) +
          Complex.I * ((dot2 k q.2.2.1 : ℝ) : ℂ) - Complex.I * ((dot2 k' q.2.2.2 : ℝ) : ℂ))) :=
      (by unfold dot2; fun_prop : Continuous _).measurable
    have hexp_m := hexp_q.comp (measurable_fst : Measurable (Prod.fst :
      (ℝ × (Vec2 × Vec2 × Vec2)) × (Vec3 × Vec3 × Vec3 × Vec3) → ℝ × (Vec2 × Vec2 × Vec2)))
    have hcm : Measurable F19_c :=
      hexp_m.mul (((((hAm.comp measurable_snd.fst).mul (hAm.comp measurable_snd.snd.fst)).mul
        (hAm.comp measurable_snd.snd.snd.fst)).mul (hAm.comp measurable_snd.snd.snd.snd)).mul
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hD_meas.comp hhu_m))))
    refine hF19_int.mono' hcm.aestronglyMeasurable (Eventually.of_forall fun a => ?_)
    dsimp only [F19_c, F19_abs]
    rw [norm_mul, Complex.norm_exp, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_neg, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hD_nn _)]
    have hre : ((z : ℂ) * (a.1.1 : ℂ) - Complex.I * ((dot2 P a.1.2.1 : ℝ) : ℂ) +
        Complex.I * ((dot2 k a.1.2.2.1 : ℝ) : ℂ) - Complex.I * ((dot2 k' a.1.2.2.2 : ℝ) : ℂ)).re = z * a.1.1 := by
      simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
    rw [hre]
  -- Step 2a: Rewrite LHS as `∫ q, ∫ w, F19_c (q, w)`
  have hLHS_eq : (∫ p : ℝ × Vec2 × Vec2,
      Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 (ofRealVec2 k) (ofRealVec2 p.2.1) -
        Complex.I * cdot2 (ofRealVec2 k') (ofRealVec2 p.2.2)) *
      fixedDiskCT (smearedUrsell4 A D_dens) p.1 P s p.2.1 s' p.2.2) =
      ∫ q : ℝ × (Vec2 × Vec2 × Vec2), ∫ w : Vec3 × Vec3 × Vec3 × Vec3, F19_c (q, w) := by
    let Gq : ℝ × (Vec2 × Vec2 × Vec2) → ℂ := fun q =>
      Complex.exp ((z : ℂ) * (q.1 : ℂ) - Complex.I * ((dot2 P q.2.1 : ℝ) : ℂ) +
        Complex.I * ((dot2 k q.2.2.1 : ℝ) : ℂ) - Complex.I * ((dot2 k' q.2.2.2 : ℝ) : ℂ)) *
      (smearedUrsell4 A D_dens (pairCoordsDiffFun ((q.1, s, s'), q.2)) : ℂ)
    have hGq_int : Integrable Gq volume := by
      have hexp_m : Measurable (fun q : ℝ × (Vec2 × Vec2 × Vec2) =>
          Complex.exp ((z : ℂ) * (q.1 : ℂ) - Complex.I * ((dot2 P q.2.1 : ℝ) : ℂ) +
            Complex.I * ((dot2 k q.2.2.1 : ℝ) : ℂ) - Complex.I * ((dot2 k' q.2.2.2 : ℝ) : ℂ))) :=
        (by unfold dot2; fun_prop : Continuous _).measurable
      refine hpart1.mono' (hexp_m.mul (Complex.continuous_ofReal.measurable.comp hsmear_meas)).aestronglyMeasurable
        (Eventually.of_forall fun q => ?_)
      dsimp only [Gq]
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have hre : ((z : ℂ) * (q.1 : ℂ) - Complex.I * ((dot2 P q.2.1 : ℝ) : ℂ) +
          Complex.I * ((dot2 k q.2.2.1 : ℝ) : ℂ) - Complex.I * ((dot2 k' q.2.2.2 : ℝ) : ℂ)).re = z * q.1 := by
        simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
      rw [hre]
    have hswap_int : Integrable (Gq ∘ lszInnerSwapEquiv) volume :=
      (measurePreserving_lszInnerSwapEquiv.integrable_comp_emb lszInnerSwapEquiv.measurableEmbedding).mpr hGq_int
    have h1 : (∫ p : ℝ × Vec2 × Vec2,
        Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 (ofRealVec2 k) (ofRealVec2 p.2.1) -
          Complex.I * cdot2 (ofRealVec2 k') (ofRealVec2 p.2.2)) *
        fixedDiskCT (smearedUrsell4 A D_dens) p.1 P s p.2.1 s' p.2.2) = ∫ q, Gq q := by
      rw [← measurePreserving_lszInnerSwapEquiv.integral_comp lszInnerSwapEquiv.measurableEmbedding Gq]
      have hprod_sw := integral_prod (fun x => Gq (lszInnerSwapEquiv x)) hswap_int
      rw [← Measure.volume_eq_prod] at hprod_sw
      rw [hprod_sw]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only [fixedDiskCT]; rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun X => ?_)
      dsimp only [Function.comp_apply, Gq, lszInnerSwapEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; unfold cdot2 ofRealVec2 dot2; push_cast; ring
    rw [h1]
    refine integral_congr_ae (hF19_int.prod_right_ae.mono fun q hq_int => ?_)
    dsimp only [Gq, F19_c, smearedUrsell4]
    have hreal_int : Integrable (fun w : Vec3 × Vec3 × Vec3 × Vec3 =>
        A w.1 * A w.2.1 * A w.2.2.1 * A w.2.2.2 * (-2 * D_dens (hu_map (q, w)))) volume := by
      have hAm := hA_sm.continuous.measurable
      have hm : Measurable (fun w : Vec3 × Vec3 × Vec3 × Vec3 =>
          A w.1 * A w.2.1 * A w.2.2.1 * A w.2.2.2 * (-2 * D_dens (hu_map (q, w)))) :=
        ((((hAm.comp measurable_fst).mul (hAm.comp measurable_snd.fst)).mul
          (hAm.comp measurable_snd.snd.fst)).mul (hAm.comp measurable_snd.snd.snd)).mul
          (measurable_const.mul (hD_meas.comp (hhu_m.comp (measurable_const.prodMk measurable_id))))
      refine (hq_int.const_mul (Real.exp (-(z * q.1)))).mono' hm.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
      dsimp only [F19_abs]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (hD_nn _)]
      have hcancel : Real.exp (-(z * q.1)) *
          (Real.exp (z * q.1) * (|A w.1| * |A w.2.1| * |A w.2.2.1| * |A w.2.2.2| * (2 * D_dens (hu_map (q, w))))) =
          |A w.1| * |A w.2.1| * |A w.2.2.1| * |A w.2.2.2| * (2 * D_dens (hu_map (q, w))) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [hcancel]
    have hclm := Complex.ofRealCLM.integral_comp_comm hreal_int
    dsimp only [Complex.ofRealCLM_apply] at hclm
    rw [← hclm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only [Complex.ofRealCLM_apply]; push_cast; ring
  rw [hLHS_eq, integral_integral_swap hF19_c_int]
  -- Step 2b: Factor out `M_D` via `pairShiftInnerEquiv w`!
  let f0 : Vec3 → ℂ := fun w => (A w : ℂ) * Complex.exp (Complex.I * ((dot2 p₁ (w.2.1, w.2.2) : ℝ) : ℂ)) *
    Complex.exp (-((z / 2 : ℝ) : ℂ) * (w.1 : ℂ))
  let f1 : Vec3 → ℂ := fun w => (A w : ℂ) * Complex.exp (Complex.I * ((dot2 p₂ (w.2.1, w.2.2) : ℝ) : ℂ)) *
    Complex.exp (-((z / 2 : ℝ) : ℂ) * (w.1 : ℂ))
  let f2 : Vec3 → ℂ := fun w => (A w : ℂ) * Complex.exp (Complex.I * ((dot2 (neg2 p₁') (w.2.1, w.2.2) : ℝ) : ℂ)) *
    Complex.exp (((z / 2 : ℝ) : ℂ) * (w.1 : ℂ))
  let f3 : Vec3 → ℂ := fun w => (A w : ℂ) * Complex.exp (Complex.I * ((dot2 (neg2 p₂') (w.2.1, w.2.2) : ℝ) : ℂ)) *
    Complex.exp (((z / 2 : ℝ) : ℂ) * (w.1 : ℂ))
  have hinner_w : ∀ w : Vec3 × Vec3 × Vec3 × Vec3,
      (∫ q : ℝ × (Vec2 × Vec2 × Vec2), F19_c (q, w)) =
      (f0 w.1 * f1 w.2.1 * f2 w.2.2.1 * f3 w.2.2.2) *
        M_D z P k k' D_dens (s - (w.2.1.1 - w.1.1), s' - (w.2.2.1.1 - w.2.2.2.1)) := fun w => by
    rw [← (measurePreserving_pairShiftInnerEquiv w).integral_comp (pairShiftInnerEquiv w).measurableEmbedding]
    unfold M_D; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only [F19_c, hu_map, f0, f1, f2, f3]
    rw [pairCoordsDiffFun_shift s s' w q, transform_exp_shift z P k k' w q]
    have h1 : Complex.exp (-((z / 2 : ℝ) : ℂ) * ((w.1.1 + w.2.1.1 : ℝ) : ℂ)) =
        Complex.exp (-((z / 2 : ℝ) : ℂ) * (w.1.1 : ℂ)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * (w.2.1.1 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (((z / 2 : ℝ) : ℂ) * ((w.2.2.1.1 + w.2.2.2.1 : ℝ) : ℂ)) =
        Complex.exp (((z / 2 : ℝ) : ℂ) * (w.2.2.1.1 : ℂ)) * Complex.exp (((z / 2 : ℝ) : ℂ) * (w.2.2.2.1 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, h2]; ring
  simp_rw [hinner_w]
  have hW_int : Integrable (fun w : Vec3 × Vec3 × Vec3 × Vec3 =>
      (f0 w.1 * f1 w.2.1 * f2 w.2.2.1 * f3 w.2.2.2) *
        M_D z P k k' D_dens (s - (w.2.1.1 - w.1.1), s' - (w.2.2.1.1 - w.2.2.2.1))) volume :=
    hF19_c_int.integral_prod_right.congr (Eventually.of_forall hinner_w)
  -- Step 2c: Collapse `w = (w0, w1, w2, w3)` via `((u, v), (a, a'))`!
  have hsp_int : ∀ (p : Vec2) (cz : ℂ) (t : ℝ),
      (∫ ξ : Vec2, (A (t, ξ.1, ξ.2) : ℂ) * Complex.exp (Complex.I * ((dot2 p ξ : ℝ) : ℂ)) *
        Complex.exp (cz * (t : ℂ))) = spatialFT A p t * Complex.exp (cz * (t : ℂ)) := fun p cz t => by
    unfold spatialFT; rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ξ => by ring)
  -- Define `G_uvat ((u, v), (a, a'))` and prove both `∫ w, ... = ∫ G_uvat` and `∫ G_uvat = RHS`!
  let G_uvat : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun ⟨⟨u, v⟩, ⟨a, a'⟩⟩ =>
    (spatialFT A p₁ (a - (s - u)) * spatialFT A p₂ a * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((2 * a - (s - u) : ℝ) : ℂ))) *
    (spatialFT A (neg2 p₁') (a' + (s' - v)) * spatialFT A (neg2 p₂') a' *
      Complex.exp (((z / 2 : ℝ) : ℂ) * ((2 * a' + (s' - v) : ℝ) : ℂ))) *
    M_D z P k k' D_dens (u, v)
  obtain ⟨C_sp, _, _, hCsp_nn, _, _, hsp_bd, _⟩ := spatialFT_and_pairAlpha_bounds z A hA_sm hA_supp
  have hsp_zero_R : ∀ (p : Vec2) (x : ℝ), x ∉ Set.Icc (-R) R → spatialFT A p x = 0 := fun p x hx => by
    unfold spatialFT; simp [fun ξ : Vec2 => hA_zero (x, ξ.1, ξ.2) fun hm => hx hm.1]
  have hG_uvat_int : Integrable G_uvat volume := by
    have hsp_c : ∀ p : Vec2, Continuous (spatialFT A p) := fun p => (spatialFT_smooth_compact A hA_sm hA_supp p).1.continuous
    have hpref_c : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        (spatialFT A p₁ (p.2.1 - (s - p.1.1)) * spatialFT A p₂ p.2.1 *
          Complex.exp (-((z / 2 : ℝ) : ℂ) * ((2 * p.2.1 - (s - p.1.1) : ℝ) : ℂ))) *
        (spatialFT A (neg2 p₁') (p.2.2 + (s' - p.1.2)) * spatialFT A (neg2 p₂') p.2.2 *
          Complex.exp (((z / 2 : ℝ) : ℂ) * ((2 * p.2.2 + (s' - p.1.2) : ℝ) : ℂ)))) := by
      have hc1 := hsp_c p₁; have hc2 := hsp_c p₂; have hc3 := hsp_c (neg2 p₁'); have hc4 := hsp_c (neg2 p₂')
      fun_prop
    have hdom_a : Integrable (fun aa : ℝ × ℝ =>
        (Set.Icc (-R) R ×ˢ Set.Icc (-R) R).indicator (fun _ => C_sp ^ 4 * Real.exp (2 * |z| * R)) aa) volume :=
      (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
        (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
    refine (hM_int.norm.mul_prod hdom_a).mono'
      (hpref_c.aestronglyMeasurable.mul (hM_meas.comp measurable_fst).aestronglyMeasurable)
      (Eventually.of_forall fun ⟨⟨u, v⟩, ⟨a, a'⟩⟩ => ?_)
    dsimp only [G_uvat]
    by_cases hmem : a - (s - u) ∈ Set.Icc (-R) R ∧ a ∈ Set.Icc (-R) R ∧
        a' + (s' - v) ∈ Set.Icc (-R) R ∧ a' ∈ Set.Icc (-R) R
    · obtain ⟨h0, h1, h2, h3⟩ := hmem
      rw [Set.indicator_of_mem (show (a, a') ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R from ⟨h1, h3⟩),
        norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hre1 : (-((z / 2 : ℝ) : ℂ) * ((2 * a - (s - u) : ℝ) : ℂ)).re = -(z / 2) * (2 * a - (s - u)) := by simp [Complex.mul_re]
      have hre2 : (((z / 2 : ℝ) : ℂ) * ((2 * a' + (s' - v) : ℝ) : ℂ)).re = (z / 2) * (2 * a' + (s' - v)) := by simp [Complex.mul_re]
      rw [hre1, hre2]
      have hexp_le : -(z / 2) * (2 * a - (s - u)) + (z / 2) * (2 * a' + (s' - v)) ≤ 2 * |z| * R := by
        have hb : |-(2 * a - (s - u)) + (2 * a' + (s' - v))| ≤ 4 * R := abs_le.mpr
          ⟨by linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2],
           by linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]⟩
        calc -(z / 2) * (2 * a - (s - u)) + (z / 2) * (2 * a' + (s' - v))
            = (z / 2) * (-(2 * a - (s - u)) + (2 * a' + (s' - v))) := by ring
          _ ≤ |(z / 2) * (-(2 * a - (s - u)) + (2 * a' + (s' - v)))| := le_abs_self _
          _ = |z| / 2 * |-(2 * a - (s - u)) + (2 * a' + (s' - v))| := by rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ |z| / 2 * (4 * R) := by gcongr
          _ = 2 * |z| * R := by ring
      calc ‖spatialFT A p₁ (a - (s - u))‖ * ‖spatialFT A p₂ a‖ * Real.exp (-(z / 2) * (2 * a - (s - u))) *
            (‖spatialFT A (neg2 p₁') (a' + (s' - v))‖ * ‖spatialFT A (neg2 p₂') a'‖ * Real.exp ((z / 2) * (2 * a' + (s' - v)))) *
            ‖M_D z P k k' D_dens (u, v)‖
          = ‖M_D z P k k' D_dens (u, v)‖ *
            ((‖spatialFT A p₁ (a - (s - u))‖ * ‖spatialFT A p₂ a‖ *
              ‖spatialFT A (neg2 p₁') (a' + (s' - v))‖ * ‖spatialFT A (neg2 p₂') a'‖) *
              Real.exp (-(z / 2) * (2 * a - (s - u)) + (z / 2) * (2 * a' + (s' - v)))) := by rw [Real.exp_add]; ring
        _ ≤ ‖M_D z P k k' D_dens (u, v)‖ * (C_sp ^ 4 * Real.exp (2 * |z| * R)) := by
            gcongr; calc _ ≤ C_sp * C_sp * C_sp * C_sp := by gcongr; exact hsp_bd _ _; exact hsp_bd _ _; exact hsp_bd _ _; exact hsp_bd _ _
              _ = C_sp ^ 4 := by ring
    · have hz0 : (spatialFT A p₁ (a - (s - u)) * spatialFT A p₂ a * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((2 * a - (s - u) : ℝ) : ℂ))) *
          (spatialFT A (neg2 p₁') (a' + (s' - v)) * spatialFT A (neg2 p₂') a' *
            Complex.exp (((z / 2 : ℝ) : ℂ) * ((2 * a' + (s' - v) : ℝ) : ℂ))) = 0 := by
        by_cases h0 : a - (s - u) ∈ Set.Icc (-R) R
        · by_cases h1 : a ∈ Set.Icc (-R) R
          · by_cases h2 : a' + (s' - v) ∈ Set.Icc (-R) R
            · rw [hsp_zero_R _ _ (fun h3 => hmem ⟨h0, h1, h2, h3⟩)]; ring
            · rw [hsp_zero_R _ _ h2]; ring
          · rw [hsp_zero_R _ _ h1]; ring
        · rw [hsp_zero_R _ _ h0]; ring
      rw [hz0, zero_mul, norm_zero]
      exact mul_nonneg (norm_nonneg _) (Set.indicator_nonneg (fun _ _ => by positivity) _)
  -- Connect `∫ w, ...` to `∫ G_uvat` directly via a single 12D-to-4D spatial integration!
  have hW_eq_G : (∫ w : Vec3 × Vec3 × Vec3 × Vec3,
      (f0 w.1 * f1 w.2.1 * f2 w.2.2.1 * f3 w.2.2.2) *
        M_D z P k k' D_dens (s - (w.2.1.1 - w.1.1), s' - (w.2.2.1.1 - w.2.2.2.1))) =
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), G_uvat p := by
    -- Integrate out `(ξ0, ξ1, ξ2, ξ3)` step by step using `hW_int.prod_right_ae`, then shift `(t0, t2) ↦ (u, v)`!
    rw [Measure.volume_eq_prod, integral_prod_symm _ hW_int]
    -- Outer integral over `w123`, inner over `w0 = (t0, ξ0)`!
    have hstep0 : ∀ᵐ w123 : Vec3 × Vec3 × Vec3 ∂volume,
        (∫ w0 : Vec3, (f0 w0 * f1 w123.1 * f2 w123.2.1 * f3 w123.2.2) *
          M_D z P k k' D_dens (s - (w123.1.1 - w0.1), s' - (w123.2.1.1 - w123.2.2.1))) =
        ∫ u : ℝ, (spatialFT A p₁ (w123.1.1 - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((w123.1.1 - (s - u) : ℝ) : ℂ))) *
          (f1 w123.1 * f2 w123.2.1 * f3 w123.2.2) *
          M_D z P k k' D_dens (u, s' - (w123.2.1.1 - w123.2.2.1)) := by
      refine hW_int.prod_left_ae.mono fun w123 hw0 => ?_
      rw [Measure.volume_eq_prod, integral_prod _ hw0]
      have hξ0 : ∀ t0 : ℝ, (∫ ξ0 : Vec2, (f0 (t0, ξ0.1, ξ0.2) * f1 w123.1 * f2 w123.2.1 * f3 w123.2.2) *
          M_D z P k k' D_dens (s - (w123.1.1 - t0), s' - (w123.2.1.1 - w123.2.2.1))) =
          (spatialFT A p₁ t0 * Complex.exp (-((z / 2 : ℝ) : ℂ) * (t0 : ℂ))) *
            (f1 w123.1 * f2 w123.2.1 * f3 w123.2.2) *
            M_D z P k k' D_dens (s - (w123.1.1 - t0), s' - (w123.2.1.1 - w123.2.2.1)) := fun t0 => by
        have hrew : (fun ξ0 : Vec2 => (f0 (t0, ξ0.1, ξ0.2) * f1 w123.1 * f2 w123.2.1 * f3 w123.2.2) *
            M_D z P k k' D_dens (s - (w123.1.1 - t0), s' - (w123.2.1.1 - w123.2.2.1))) =
          fun ξ0 => f0 (t0, ξ0.1, ξ0.2) * ((f1 w123.1 * f2 w123.2.1 * f3 w123.2.2) *
            M_D z P k k' D_dens (s - (w123.1.1 - t0), s' - (w123.2.1.1 - w123.2.2.1))) := by ext ξ0; ring
        rw [hrew, integral_mul_const, hsp_int p₁ (-((z / 2 : ℝ) : ℂ)) t0]; ring
      simp_rw [hξ0]
      rw [← integral_add_right_eq_self _ (w123.1.1 - s)]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      have e1 : u + (w123.1.1 - s) = w123.1.1 - (s - u) := by ring
      have e2 : s - (w123.1.1 - (w123.1.1 - (s - u))) = u := by ring
      rw [e1, e2]
    rw [integral_congr_ae hstep0]
    -- Now `∫ w123, ∫ u, ...`: integrate out `ξ1`, then `w2 = (t2, ξ2) ↦ v`, then `ξ3`!
    -- Even better: define `H_w123_u` on `(Vec3 × Vec3 × Vec3) × ℝ` and check it is integrable via `hW_int`!
    have hstep1_int : Integrable (fun w123 : Vec3 × Vec3 × Vec3 =>
        ∫ u : ℝ, (spatialFT A p₁ (w123.1.1 - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((w123.1.1 - (s - u) : ℝ) : ℂ))) *
          (f1 w123.1 * f2 w123.2.1 * f3 w123.2.2) *
          M_D z P k k' D_dens (u, s' - (w123.2.1.1 - w123.2.2.1))) volume :=
      hW_int.integral_prod_right.congr hstep0
    rw [Measure.volume_eq_prod, integral_prod _ hstep1_int]
    -- Outer integral is over `w1 = (a, ξ1)`: pull `f1 (a, ξ1)` out of `∫ w23` and `∫ u`!
    have hstep1_w1 : ∀ w1 : Vec3,
        (∫ w23 : Vec3 × Vec3, ∫ u : ℝ,
          (spatialFT A p₁ (w1.1 - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((w1.1 - (s - u) : ℝ) : ℂ))) *
            (f1 w1 * f2 w23.1 * f3 w23.2) * M_D z P k k' D_dens (u, s' - (w23.1.1 - w23.2.1))) =
        f1 w1 * ∫ w23 : Vec3 × Vec3, ∫ u : ℝ,
          (spatialFT A p₁ (w1.1 - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((w1.1 - (s - u) : ℝ) : ℂ))) *
            (f2 w23.1 * f3 w23.2) * M_D z P k k' D_dens (u, s' - (w23.1.1 - w23.2.1)) := fun w1 => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w23 => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => by ring)
    simp_rw [hstep1_w1]
    have hstep1_w1_int : Integrable (fun w1 : Vec3 => f1 w1 * ∫ w23 : Vec3 × Vec3, ∫ u : ℝ,
        (spatialFT A p₁ (w1.1 - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((w1.1 - (s - u) : ℝ) : ℂ))) *
          (f2 w23.1 * f3 w23.2) * M_D z P k k' D_dens (u, s' - (w23.1.1 - w23.2.1))) volume :=
      hstep1_int.integral_prod_left.congr (Eventually.of_forall hstep1_w1)
    rw [Measure.volume_eq_prod, integral_prod _ hstep1_w1_int]
    have hξ1 : ∀ a : ℝ, (∫ ξ1 : Vec2, f1 (a, ξ1.1, ξ1.2) * ∫ w23 : Vec3 × Vec3, ∫ u : ℝ,
        (spatialFT A p₁ (a - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - u) : ℝ) : ℂ))) *
          (f2 w23.1 * f3 w23.2) * M_D z P k k' D_dens (u, s' - (w23.1.1 - w23.2.1))) =
        (spatialFT A p₂ a * Complex.exp (-((z / 2 : ℝ) : ℂ) * (a : ℂ))) *
          ∫ w23 : Vec3 × Vec3, ∫ u : ℝ,
            (spatialFT A p₁ (a - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - u) : ℝ) : ℂ))) *
              (f2 w23.1 * f3 w23.2) * M_D z P k k' D_dens (u, s' - (w23.1.1 - w23.2.1)) := fun a => by
      rw [integral_mul_const, hsp_int p₂ (-((z / 2 : ℝ) : ℂ)) a]
    simp_rw [hξ1]
    -- Now for a.e. `a : ℝ`, evaluate `∫ w23, ∫ u, ... = ∫ a', ∫ u, ∫ v, ...`!
    have ha_ae : ∀ᵐ a : ℝ ∂volume, ∀ᵐ a' : ℝ ∂volume, Integrable (fun uv : ℝ × ℝ => G_uvat (uv, (a, a'))) volume :=
      Measure.ae_ae_of_ae_prod hG_uvat_int.prod_left_ae
    -- Helper: for EVERY `a : ℝ` with `a ∈ [-R, R]`? Even simpler: for EVERY `a : ℝ`, `(w23, u) ↦ ...` is integrable on `(Vec3 × Vec3) × ℝ`!
    have hw23u_int : ∀ a : ℝ, Integrable (fun p : (Vec3 × Vec3) × ℝ =>
        (spatialFT A p₁ (a - (s - p.2)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - p.2) : ℝ) : ℂ))) *
          (f2 p.1.1 * f3 p.1.2) * M_D z P k k' D_dens (p.2, s' - (p.1.1.1 - p.1.2.1))) volume := fun a => by
      have hf_c : ∀ (q : Vec2), Continuous (fun w : Vec3 =>
          (A w : ℂ) * Complex.exp (Complex.I * ((dot2 q (w.2.1, w.2.2) : ℝ) : ℂ)) *
            Complex.exp (((z / 2 : ℝ) : ℂ) * (w.1 : ℂ))) := fun q => by
        have hAm := Complex.continuous_ofReal.comp hA_sm.continuous; unfold dot2; fun_prop
      have hsp_c := (spatialFT_smooth_compact A hA_sm hA_supp p₁).1.continuous
      have hpref_c : Continuous (fun p : (Vec3 × Vec3) × ℝ =>
          (spatialFT A p₁ (a - (s - p.2)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - p.2) : ℝ) : ℂ))) *
            (f2 p.1.1 * f3 p.1.2)) := by
        have h2 : Continuous f2 := hf_c (neg2 p₁')
        have h3 : Continuous f3 := hf_c (neg2 p₂')
        fun_prop
      have hm : Measurable (fun p : (Vec3 × Vec3) × ℝ =>
          (spatialFT A p₁ (a - (s - p.2)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - p.2) : ℝ) : ℂ))) *
            (f2 p.1.1 * f3 p.1.2) * M_D z P k k' D_dens (p.2, s' - (p.1.1.1 - p.1.2.1))) :=
        hpref_c.measurable.mul (hM_meas.comp (measurable_snd.prodMk
          (measurable_const.sub (measurable_fst.fst.fst.sub measurable_fst.snd.fst))))
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      let S2R : Set Vec2 := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
      have hS2R_m : MeasurableSet S2R := measurableSet_Icc.prod measurableSet_Icc
      let indI : ℝ → ENNReal := (Set.Icc (-R) R).indicator (fun _ => 1)
      let indS2 : Vec2 → ENNReal := S2R.indicator (fun _ => 1)
      have hindI_m : Measurable indI := measurable_const.indicator measurableSet_Icc
      have hindS2_m : Measurable indS2 := measurable_const.indicator hS2R_m
      let K_a : ℝ := C_sp * B ^ 2 * Real.exp ((3 / 2 : ℝ) * |z| * R)
      have hpt : ∀ p : (Vec3 × Vec3) × ℝ,
          ‖(spatialFT A p₁ (a - (s - p.2)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - p.2) : ℝ) : ℂ))) *
            (f2 p.1.1 * f3 p.1.2) * M_D z P k k' D_dens (p.2, s' - (p.1.1.1 - p.1.2.1))‖ₑ ≤
          ENNReal.ofReal K_a * (indS2 (p.1.1.2.1, p.1.1.2.2) * (indI p.1.2.1 * indS2 (p.1.2.2.1, p.1.2.2.2)) *
            ‖M_D z P k k' D_dens (p.2, s' - (p.1.1.1 - p.1.2.1))‖ₑ) := fun ⟨⟨w2, w3⟩, u⟩ => by
        by_cases hm3 : a - (s - u) ∈ Set.Icc (-R) R ∧ w2 ∈ cube3 R ∧ w3 ∈ cube3 R
        · obtain ⟨h0, h2, h3⟩ := hm3
          rw [show indS2 (w2.2.1, w2.2.2) = 1 from Set.indicator_of_mem (show (w2.2.1, w2.2.2) ∈ S2R from ⟨h2.2.1, h2.2.2⟩) _,
            show indI w3.1 = 1 from Set.indicator_of_mem h3.1 _,
            show indS2 (w3.2.1, w3.2.2) = 1 from Set.indicator_of_mem (show (w3.2.1, w3.2.2) ∈ S2R from ⟨h3.2.1, h3.2.2⟩) _,
            mul_one, one_mul, one_mul, enorm_mul]
          gcongr
          rw [← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
          have hfn : ∀ (q : Vec2) (w : Vec3), w ∈ cube3 R →
              ‖(A w : ℂ) * Complex.exp (Complex.I * ((dot2 q (w.2.1, w.2.2) : ℝ) : ℂ)) *
                Complex.exp (((z / 2 : ℝ) : ℂ) * (w.1 : ℂ))‖ ≤ B * Real.exp (|z| / 2 * R) := fun q w hw => by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              show Complex.I * ((dot2 q (w.2.1, w.2.2) : ℝ) : ℂ) = ((dot2 q (w.2.1, w.2.2) : ℝ) : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp]
            have hre : (((z / 2 : ℝ) : ℂ) * (w.1 : ℂ)).re = (z / 2) * w.1 := by simp [Complex.mul_re]
            rw [hre]
            have hle : (z / 2) * w.1 ≤ |z| / 2 * R := by
              have hw1 : |w.1| ≤ R := abs_le.mpr hw.1
              calc (z / 2) * w.1 ≤ |(z / 2) * w.1| := le_abs_self _
                _ = |z| / 2 * |w.1| := by rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                _ ≤ |z| / 2 * R := by gcongr
            exact mul_le_mul (hA_bd w) (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le hB_nn
          have h0b : ‖spatialFT A p₁ (a - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - u) : ℝ) : ℂ))‖ ≤
              C_sp * Real.exp (|z| / 2 * R) := by
            rw [norm_mul, Complex.norm_exp]
            have hre : (-((z / 2 : ℝ) : ℂ) * ((a - (s - u) : ℝ) : ℂ)).re = -(z / 2) * (a - (s - u)) := by simp [Complex.mul_re]
            rw [hre]
            have hle : -(z / 2) * (a - (s - u)) ≤ |z| / 2 * R := by
              have hw1 : |a - (s - u)| ≤ R := abs_le.mpr h0
              calc -(z / 2) * (a - (s - u)) ≤ |-(z / 2) * (a - (s - u))| := le_abs_self _
                _ = |z| / 2 * |a - (s - u)| := by rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                _ ≤ |z| / 2 * R := by gcongr
            exact mul_le_mul (hsp_bd _ _) (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le hCsp_nn
          dsimp only
          rw [norm_mul, norm_mul (f2 w2) (f3 w3)]
          calc ‖spatialFT A p₁ (a - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - u) : ℝ) : ℂ))‖ *
                (‖f2 w2‖ * ‖f3 w3‖)
              ≤ (C_sp * Real.exp (|z| / 2 * R)) * ((B * Real.exp (|z| / 2 * R)) * (B * Real.exp (|z| / 2 * R))) :=
                mul_le_mul h0b (mul_le_mul (hfn (neg2 p₁') w2 h2) (hfn (neg2 p₂') w3 h3) (norm_nonneg _) (by positivity))
                  (by positivity) (by positivity)
            _ = K_a := by
                dsimp [K_a]
                have hexp3 : Real.exp (|z| / 2 * R) * (Real.exp (|z| / 2 * R) * Real.exp (|z| / 2 * R)) =
                    Real.exp ((3 / 2 : ℝ) * |z| * R) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                rw [show (C_sp * Real.exp (|z| / 2 * R)) * ((B * Real.exp (|z| / 2 * R)) * (B * Real.exp (|z| / 2 * R))) =
                  C_sp * B ^ 2 * (Real.exp (|z| / 2 * R) * (Real.exp (|z| / 2 * R) * Real.exp (|z| / 2 * R))) by ring, hexp3]
        · have hz0 : (spatialFT A p₁ (a - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - u) : ℝ) : ℂ))) *
              (f2 w2 * f3 w3) = 0 := by
            by_cases h0 : a - (s - u) ∈ Set.Icc (-R) R
            · by_cases h2 : w2 ∈ cube3 R
              · simp [f3, hA_zero _ (fun h3 => hm3 ⟨h0, h2, h3⟩)]
              · simp [f2, hA_zero _ h2]
            · simp [hsp_zero_R p₁ _ h0]
          rw [hz0, zero_mul, enorm_zero]; exact bot_le
      refine lt_of_le_of_lt (lintegral_mono hpt) ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volume_eq_prod,
        lintegral_prod (fun p : (Vec3 × Vec3) × ℝ =>
          indS2 (p.1.1.2.1, p.1.1.2.2) * (indI p.1.2.1 * indS2 (p.1.2.2.1, p.1.2.2.2)) *
            ‖M_D z P k k' D_dens (p.2, s' - (p.1.1.1 - p.1.2.1))‖ₑ)
        (((hindS2_m.comp measurable_fst.fst.snd).mul
          ((hindI_m.comp measurable_fst.snd.fst).mul (hindS2_m.comp measurable_fst.snd.snd))).mul
          (hM_meas.enorm.comp (measurable_snd.prodMk
            (measurable_const.sub (measurable_fst.fst.fst.sub measurable_fst.snd.fst))))).aemeasurable]
      let Fu : ℝ → ENNReal := fun v => ∫⁻ u : ℝ, ‖M_D z P k k' D_dens (u, v)‖ₑ
      have hFu_m : Measurable Fu := hM_meas.enorm.lintegral_prod_left'
      have hpull_u : ∀ w23 : Vec3 × Vec3,
          (∫⁻ u : ℝ, indS2 (w23.1.2.1, w23.1.2.2) * (indI w23.2.1 * indS2 (w23.2.2.1, w23.2.2.2)) *
            ‖M_D z P k k' D_dens (u, s' - (w23.1.1 - w23.2.1))‖ₑ) =
          indS2 (w23.1.2.1, w23.1.2.2) * (indI w23.2.1 * indS2 (w23.2.2.1, w23.2.2.2)) * Fu (s' - (w23.1.1 - w23.2.1)) := fun w23 =>
        lintegral_const_mul _ (hM_meas.enorm.comp (measurable_id.prodMk measurable_const))
      simp_rw [hpull_u]
      have hvolS2_eq : (∫⁻ ξ : Vec2, indS2 ξ) = volume S2R := by
        dsimp only [indS2]; rw [lintegral_indicator hS2R_m, lintegral_one, Measure.restrict_apply_univ]
      have hvolI_eq : (∫⁻ t : ℝ, indI t) = volume (Set.Icc (-R) R) := by
        dsimp only [indI]; rw [lintegral_indicator measurableSet_Icc, lintegral_one, Measure.restrict_apply_univ]
      rw [Measure.volume_eq_prod, lintegral_prod_symm (fun w23 : Vec3 × Vec3 =>
          indS2 (w23.1.2.1, w23.1.2.2) * (indI w23.2.1 * indS2 (w23.2.2.1, w23.2.2.2)) * Fu (s' - (w23.1.1 - w23.2.1)))
        (((hindS2_m.comp measurable_fst.snd).mul
          ((hindI_m.comp measurable_snd.fst).mul (hindS2_m.comp measurable_snd.snd))).mul
          (hFu_m.comp (measurable_const.sub (measurable_fst.fst.sub measurable_snd.fst)))).aemeasurable]
      have hs2 : ∀ w3 : Vec3,
          (∫⁻ w2 : Vec3, indS2 (w2.2.1, w2.2.2) * (indI w3.1 * indS2 (w3.2.1, w3.2.2)) * Fu (s' - (w2.1 - w3.1))) =
          (volume S2R * ∫⁻ uv : ℝ × ℝ, ‖M_D z P k k' D_dens uv‖ₑ) * (indI w3.1 * indS2 (w3.2.1, w3.2.2)) := fun w3 => by
        rw [Measure.volume_eq_prod, lintegral_prod (fun w2 : Vec3 =>
            indS2 (w2.2.1, w2.2.2) * (indI w3.1 * indS2 (w3.2.1, w3.2.2)) * Fu (s' - (w2.1 - w3.1)))
          (((hindS2_m.comp measurable_snd).mul measurable_const).mul
            (hFu_m.comp (measurable_const.sub (measurable_fst.sub measurable_const)))).aemeasurable]
        have hp : ∀ t2 : ℝ, (∫⁻ ξ2 : Vec2, indS2 ξ2 * (indI w3.1 * indS2 (w3.2.1, w3.2.2)) * Fu (s' - (t2 - w3.1))) =
            (volume S2R * (indI w3.1 * indS2 (w3.2.1, w3.2.2))) * Fu (s' - (t2 - w3.1)) := fun t2 => by
          have hr : (fun ξ2 : Vec2 => indS2 ξ2 * (indI w3.1 * indS2 (w3.2.1, w3.2.2)) * Fu (s' - (t2 - w3.1))) =
            fun ξ2 => indS2 ξ2 * ((indI w3.1 * indS2 (w3.2.1, w3.2.2)) * Fu (s' - (t2 - w3.1))) := by ext ξ2; ring
          rw [hr, lintegral_mul_const _ hindS2_m, hvolS2_eq]; ring
        simp_rw [hp]
        rw [lintegral_const_mul _ (f := fun x : ℝ => Fu (s' - (x - w3.1)))
          (hFu_m.comp (measurable_const.sub (measurable_id.sub measurable_const)))]
        have hsh : (fun t2 : ℝ => Fu (s' - (t2 - w3.1))) = fun t2 => Fu ((s' + w3.1) - t2) := by ext t2; congr 1; ring
        rw [hsh, lintegral_sub_left_eq_self Fu (s' + w3.1)]
        have hFu_tot : (∫⁻ v : ℝ, Fu v) = ∫⁻ uv : ℝ × ℝ, ‖M_D z P k k' D_dens uv‖ₑ := by
          dsimp only [Fu]; rw [Measure.volume_eq_prod, lintegral_prod_symm _ hM_meas.enorm.aemeasurable]
        rw [hFu_tot]; ring
      simp_rw [hs2]
      have hprod_ind := lintegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec2))
        (f := indI) (g := indS2) hindI_m.aemeasurable hindS2_m.aemeasurable
      rw [← Measure.volume_eq_prod] at hprod_ind
      rw [lintegral_const_mul _ (f := fun y : Vec3 => indI y.1 * indS2 (y.2.1, y.2.2))
        ((hindI_m.comp measurable_fst).mul (hindS2_m.comp measurable_snd)), hprod_ind, hvolI_eq, hvolS2_eq]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top (isCompact_Icc.prod isCompact_Icc).measure_lt_top hM_int.2)
          (ENNReal.mul_lt_top isCompact_Icc.measure_lt_top (isCompact_Icc.prod isCompact_Icc).measure_lt_top))
    -- Now evaluate the `a`-slice cleanly: swap `w23` to `(w3, w2)`, shift `t2 ↦ v`, integrate `ξ2, ξ3`!
    have ha_val : ∀ a : ℝ,
        (spatialFT A p₂ a * Complex.exp (-((z / 2 : ℝ) : ℂ) * (a : ℂ))) *
          (∫ w23 : Vec3 × Vec3, ∫ u : ℝ,
            (spatialFT A p₁ (a - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - u) : ℝ) : ℂ))) *
              (f2 w23.1 * f3 w23.2) * M_D z P k k' D_dens (u, s' - (w23.1.1 - w23.2.1))) =
        ∫ a' : ℝ, ∫ uv : ℝ × ℝ, G_uvat (uv, (a, a')) := fun a => by
      have hw23_int := (hw23u_int a).integral_prod_left
      rw [Measure.volume_eq_prod, integral_prod_symm _ hw23_int]
      have hw3_pull : ∀ w3 : Vec3,
          (∫ w2 : Vec3, ∫ u : ℝ,
            (spatialFT A p₁ (a - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - u) : ℝ) : ℂ))) *
              (f2 w2 * f3 w3) * M_D z P k k' D_dens (u, s' - (w2.1 - w3.1))) =
          f3 w3 * ∫ w2 : Vec3, ∫ u : ℝ,
            (spatialFT A p₁ (a - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - u) : ℝ) : ℂ))) *
              f2 w2 * M_D z P k k' D_dens (u, s' - (w2.1 - w3.1)) := fun w3 => by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun w2 => ?_)
        dsimp only
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun u => by ring)
      simp_rw [hw3_pull]
      have hw3_int := hw23_int.integral_prod_right.congr (Eventually.of_forall hw3_pull)
      have hprod_w3 := integral_prod _ hw3_int
      rw [← Measure.volume_eq_prod] at hprod_w3
      rw [hprod_w3, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun a' => ?_)
      dsimp only
      rw [integral_mul_const, hsp_int (neg2 p₂') (((z / 2 : ℝ) : ℂ)) a']
      -- Now evaluate `∫ w2, ∫ u, ...` by integrating out `ξ2` and shifting `t2 ↦ v = s' - (t2 - a')`!
      have hw2u_int : Integrable (fun p : Vec3 × ℝ =>
          (spatialFT A p₁ (a - (s - p.2)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - p.2) : ℝ) : ℂ))) *
            f2 p.1 * M_D z P k k' D_dens (p.2, s' - (p.1.1 - a'))) volume := by
        have hf2_c : Continuous f2 := by
          have hAm := Complex.continuous_ofReal.comp hA_sm.continuous; unfold f2 dot2; fun_prop
        have hsp_c := (spatialFT_smooth_compact A hA_sm hA_supp p₁).1.continuous
        have hm : Measurable (fun p : Vec3 × ℝ =>
            (spatialFT A p₁ (a - (s - p.2)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - p.2) : ℝ) : ℂ))) *
              f2 p.1 * M_D z P k k' D_dens (p.2, s' - (p.1.1 - a'))) :=
          ((by fun_prop : Continuous (fun p : Vec3 × ℝ =>
              spatialFT A p₁ (a - (s - p.2)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - p.2) : ℝ) : ℂ)))).measurable.mul
            (hf2_c.measurable.comp measurable_fst)).mul
            (hM_meas.comp (measurable_snd.prodMk (measurable_const.sub (measurable_fst.fst.sub measurable_const))))
        refine ⟨hm.aestronglyMeasurable, ?_⟩
        let S2R : Set Vec2 := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
        have hS2R_m : MeasurableSet S2R := measurableSet_Icc.prod measurableSet_Icc
        let indS2 : Vec2 → ENNReal := S2R.indicator (fun _ => 1)
        have hindS2_m : Measurable indS2 := measurable_const.indicator hS2R_m
        have hpt : ∀ p : Vec3 × ℝ,
            ‖(spatialFT A p₁ (a - (s - p.2)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - p.2) : ℝ) : ℂ))) *
              f2 p.1 * M_D z P k k' D_dens (p.2, s' - (p.1.1 - a'))‖ₑ ≤
            ENNReal.ofReal (C_sp * B * Real.exp (|z| * R)) *
              (indS2 (p.1.2.1, p.1.2.2) * ‖M_D z P k k' D_dens (p.2, s' - (p.1.1 - a'))‖ₑ) := fun ⟨w2, u⟩ => by
          by_cases hm2 : a - (s - u) ∈ Set.Icc (-R) R ∧ w2 ∈ cube3 R
          · obtain ⟨h0, h2⟩ := hm2
            rw [show indS2 (w2.2.1, w2.2.2) = 1 from Set.indicator_of_mem (show (w2.2.1, w2.2.2) ∈ S2R from ⟨h2.2.1, h2.2.2⟩) _, one_mul, enorm_mul]
            gcongr; rw [← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
            dsimp only
            rw [norm_mul, norm_mul, Complex.norm_exp]
            have hre1 : (-((z / 2 : ℝ) : ℂ) * ((a - (s - u) : ℝ) : ℂ)).re = -(z / 2) * (a - (s - u)) := by simp [Complex.mul_re]
            rw [hre1]
            have h1 : -(z / 2) * (a - (s - u)) ≤ |z| / 2 * R := by
              have hw1 : |a - (s - u)| ≤ R := abs_le.mpr h0
              calc -(z / 2) * (a - (s - u)) ≤ |-(z / 2) * (a - (s - u))| := le_abs_self _
                _ = |z| / 2 * |a - (s - u)| := by rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                _ ≤ |z| / 2 * R := by gcongr
            have h2b : ‖f2 w2‖ ≤ B * Real.exp (|z| / 2 * R) := by
              dsimp only [f2]
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                show Complex.I * ((dot2 (neg2 p₁') (w2.2.1, w2.2.2) : ℝ) : ℂ) =
                  ((dot2 (neg2 p₁') (w2.2.1, w2.2.2) : ℝ) : ℂ) * Complex.I by ring,
                Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp]
              have hre2 : (((z / 2 : ℝ) : ℂ) * (w2.1 : ℂ)).re = (z / 2) * w2.1 := by simp [Complex.mul_re]
              rw [hre2]
              have hle : (z / 2) * w2.1 ≤ |z| / 2 * R := by
                have hw1 : |w2.1| ≤ R := abs_le.mpr h2.1
                calc (z / 2) * w2.1 ≤ |(z / 2) * w2.1| := le_abs_self _
                  _ = |z| / 2 * |w2.1| := by rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                  _ ≤ |z| / 2 * R := by gcongr
              exact mul_le_mul (hA_bd w2) (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le hB_nn
            calc ‖spatialFT A p₁ (a - (s - u))‖ * Real.exp (-(z / 2) * (a - (s - u))) * ‖f2 w2‖
                ≤ (C_sp * Real.exp (|z| / 2 * R)) * (B * Real.exp (|z| / 2 * R)) :=
                  mul_le_mul (mul_le_mul (hsp_bd _ _) (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le hCsp_nn)
                    h2b (norm_nonneg _) (by positivity)
              _ = C_sp * B * Real.exp (|z| * R) := by
                  have hexp2 : Real.exp (|z| / 2 * R) * Real.exp (|z| / 2 * R) = Real.exp (|z| * R) := by
                    rw [← Real.exp_add]; congr 1; ring
                  rw [show (C_sp * Real.exp (|z| / 2 * R)) * (B * Real.exp (|z| / 2 * R)) =
                    C_sp * B * (Real.exp (|z| / 2 * R) * Real.exp (|z| / 2 * R)) by ring, hexp2]
          · have hz0 : (spatialFT A p₁ (a - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - u) : ℝ) : ℂ))) * f2 w2 = 0 := by
              by_cases h0 : a - (s - u) ∈ Set.Icc (-R) R
              · simp [f2, hA_zero _ (fun h2 => hm2 ⟨h0, h2⟩)]
              · simp [hsp_zero_R p₁ _ h0]
            rw [hz0, zero_mul, enorm_zero]; exact bot_le
        refine lt_of_le_of_lt (lintegral_mono hpt) ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volume_eq_prod,
          lintegral_prod (fun p : Vec3 × ℝ => indS2 (p.1.2.1, p.1.2.2) * ‖M_D z P k k' D_dens (p.2, s' - (p.1.1 - a'))‖ₑ)
          ((hindS2_m.comp measurable_fst.snd).mul
            (hM_meas.enorm.comp (measurable_snd.prodMk (measurable_const.sub (measurable_fst.fst.sub measurable_const))))).aemeasurable]
        let Fu : ℝ → ENNReal := fun v => ∫⁻ u : ℝ, ‖M_D z P k k' D_dens (u, v)‖ₑ
        have hFu_m : Measurable Fu := hM_meas.enorm.lintegral_prod_left'
        have hp : ∀ w2 : Vec3, (∫⁻ u : ℝ, indS2 (w2.2.1, w2.2.2) * ‖M_D z P k k' D_dens (u, s' - (w2.1 - a'))‖ₑ) =
            indS2 (w2.2.1, w2.2.2) * Fu (s' - (w2.1 - a')) := fun w2 =>
          lintegral_const_mul _ (hM_meas.enorm.comp (measurable_id.prodMk measurable_const))
        simp_rw [hp]
        have hr_w2 : (fun w2 : Vec3 => indS2 (w2.2.1, w2.2.2) * Fu (s' - (w2.1 - a'))) =
            fun w2 => Fu (s' - (w2.1 - a')) * indS2 (w2.2.1, w2.2.2) := by ext w2; ring
        rw [hr_w2, Measure.volume_eq_prod, lintegral_prod_mul (f := fun t2 : ℝ => Fu (s' - (t2 - a'))) (g := indS2)
          (hFu_m.comp (measurable_const.sub (measurable_id.sub measurable_const))).aemeasurable hindS2_m.aemeasurable]
        have hsh : (fun t2 : ℝ => Fu (s' - (t2 - a'))) = fun t2 => Fu ((s' + a') - t2) := by ext t2; congr 1; ring
        rw [hsh, lintegral_sub_left_eq_self Fu (s' + a')]
        have hFu_tot : (∫⁻ v : ℝ, Fu v) = ∫⁻ uv : ℝ × ℝ, ‖M_D z P k k' D_dens uv‖ₑ := by
          dsimp only [Fu]; rw [Measure.volume_eq_prod, lintegral_prod_symm _ hM_meas.enorm.aemeasurable]
        have hvolS2_eq : (∫⁻ ξ : Vec2, indS2 ξ) = volume S2R := by
          dsimp only [indS2]; rw [lintegral_indicator hS2R_m, lintegral_one, Measure.restrict_apply_univ]
        rw [hFu_tot, hvolS2_eq]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top hM_int.2 (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
      have hprod_w2 := integral_prod _ hw2u_int.integral_prod_left
      rw [← Measure.volume_eq_prod] at hprod_w2
      rw [hprod_w2]
      have hξ2 : ∀ t2 : ℝ, (∫ ξ2 : Vec2, ∫ u : ℝ,
          (spatialFT A p₁ (a - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - u) : ℝ) : ℂ))) *
            f2 (t2, ξ2.1, ξ2.2) * M_D z P k k' D_dens (u, s' - (t2 - a'))) =
          (spatialFT A (neg2 p₁') t2 * Complex.exp (((z / 2 : ℝ) : ℂ) * (t2 : ℂ))) *
            ∫ u : ℝ, (spatialFT A p₁ (a - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - u) : ℝ) : ℂ))) *
              M_D z P k k' D_dens (u, s' - (t2 - a')) := fun t2 => by
        have hsw : ∀ ξ2 : Vec2, (∫ u : ℝ,
            (spatialFT A p₁ (a - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - u) : ℝ) : ℂ))) *
              f2 (t2, ξ2.1, ξ2.2) * M_D z P k k' D_dens (u, s' - (t2 - a'))) =
            f2 (t2, ξ2.1, ξ2.2) * ∫ u : ℝ,
              (spatialFT A p₁ (a - (s - u)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - u) : ℝ) : ℂ))) *
                M_D z P k k' D_dens (u, s' - (t2 - a')) := fun ξ2 => by
          rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun u => by ring)
        simp_rw [hsw]; rw [integral_mul_const, hsp_int (neg2 p₁') (((z / 2 : ℝ) : ℂ)) t2]
      simp_rw [hξ2]
      rw [← integral_sub_left_eq_self _ volume (s' + a'), ← integral_const_mul, ← integral_const_mul]
      -- Now `∫ v, ∫ u, G_uvat ((u, v), (a, a')) = ∫ uv, G_uvat (uv, (a, a'))`!
      have hG_aa_int : Integrable (fun uv : ℝ × ℝ => G_uvat (uv, (a, a'))) volume := by
        -- Bounded by `C_sp^4 * exp(2|z|R) * ‖M_D uv‖`!
        have hsp_c : ∀ p : Vec2, Continuous (spatialFT A p) := fun p => (spatialFT_smooth_compact A hA_sm hA_supp p).1.continuous
        have hc : Continuous (fun uv : ℝ × ℝ =>
            (spatialFT A p₁ (a - (s - uv.1)) * spatialFT A p₂ a * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((2 * a - (s - uv.1) : ℝ) : ℂ))) *
            (spatialFT A (neg2 p₁') (a' + (s' - uv.2)) * spatialFT A (neg2 p₂') a' *
              Complex.exp (((z / 2 : ℝ) : ℂ) * ((2 * a' + (s' - uv.2) : ℝ) : ℂ)))) := by
          have hc1 := hsp_c p₁; have hc2 := hsp_c (neg2 p₁'); fun_prop
        refine (hM_int.norm.const_mul (C_sp ^ 4 * Real.exp (2 * |z| * R))).mono'
          (hc.aestronglyMeasurable.mul hM_meas.aestronglyMeasurable) (Eventually.of_forall fun ⟨u, v⟩ => ?_)
        dsimp only [G_uvat]
        by_cases hmem : a - (s - u) ∈ Set.Icc (-R) R ∧ a ∈ Set.Icc (-R) R ∧
            a' + (s' - v) ∈ Set.Icc (-R) R ∧ a' ∈ Set.Icc (-R) R
        · obtain ⟨h0, h1, h2, h3⟩ := hmem
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
          have hre1 : (-((z / 2 : ℝ) : ℂ) * ((2 * a - (s - u) : ℝ) : ℂ)).re = -(z / 2) * (2 * a - (s - u)) := by simp [Complex.mul_re]
          have hre2 : (((z / 2 : ℝ) : ℂ) * ((2 * a' + (s' - v) : ℝ) : ℂ)).re = (z / 2) * (2 * a' + (s' - v)) := by simp [Complex.mul_re]
          rw [hre1, hre2]
          have hexp_le : -(z / 2) * (2 * a - (s - u)) + (z / 2) * (2 * a' + (s' - v)) ≤ 2 * |z| * R := by
            have hb : |-(2 * a - (s - u)) + (2 * a' + (s' - v))| ≤ 4 * R := abs_le.mpr
              ⟨by linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2],
               by linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]⟩
            calc -(z / 2) * (2 * a - (s - u)) + (z / 2) * (2 * a' + (s' - v))
                = (z / 2) * (-(2 * a - (s - u)) + (2 * a' + (s' - v))) := by ring
              _ ≤ |(z / 2) * (-(2 * a - (s - u)) + (2 * a' + (s' - v)))| := le_abs_self _
              _ = |z| / 2 * |-(2 * a - (s - u)) + (2 * a' + (s' - v))| := by rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              _ ≤ |z| / 2 * (4 * R) := by gcongr
              _ = 2 * |z| * R := by ring
          calc _ = ((‖spatialFT A p₁ (a - (s - u))‖ * ‖spatialFT A p₂ a‖ *
                  ‖spatialFT A (neg2 p₁') (a' + (s' - v))‖ * ‖spatialFT A (neg2 p₂') a'‖) *
                  Real.exp (-(z / 2) * (2 * a - (s - u)) + (z / 2) * (2 * a' + (s' - v)))) * ‖M_D z P k k' D_dens (u, v)‖ := by
                  rw [Real.exp_add]; ring
            _ ≤ (C_sp ^ 4 * Real.exp (2 * |z| * R)) * ‖M_D z P k k' D_dens (u, v)‖ := by
                gcongr; calc _ ≤ C_sp * C_sp * C_sp * C_sp := by gcongr; exact hsp_bd _ _; exact hsp_bd _ _; exact hsp_bd _ _; exact hsp_bd _ _
                  _ = C_sp ^ 4 := by ring
        · have hz0 : (spatialFT A p₁ (a - (s - u)) * spatialFT A p₂ a * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((2 * a - (s - u) : ℝ) : ℂ))) *
              (spatialFT A (neg2 p₁') (a' + (s' - v)) * spatialFT A (neg2 p₂') a' *
                Complex.exp (((z / 2 : ℝ) : ℂ) * ((2 * a' + (s' - v) : ℝ) : ℂ))) = 0 := by
            by_cases h0 : a - (s - u) ∈ Set.Icc (-R) R
            · by_cases h1 : a ∈ Set.Icc (-R) R
              · by_cases h2 : a' + (s' - v) ∈ Set.Icc (-R) R
                · rw [hsp_zero_R _ _ (fun h3 => hmem ⟨h0, h1, h2, h3⟩)]; ring
                · rw [hsp_zero_R _ _ h2]; ring
              · rw [hsp_zero_R _ _ h1]; ring
            · rw [hsp_zero_R _ _ h0]; ring
          rw [hz0, zero_mul, norm_zero]; positivity
      have hprod_aa := integral_prod_symm _ hG_aa_int
      rw [← Measure.volume_eq_prod] at hprod_aa
      rw [hprod_aa]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only [G_uvat]
      have ev1 : s' + a' - v = a' + (s' - v) := by ring
      have ev2 : s' - (a' + (s' - v) - a') = v := by ring
      have he1 : Complex.exp (-((z / 2 : ℝ) : ℂ) * (a : ℂ)) * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((a - (s - u) : ℝ) : ℂ)) =
          Complex.exp (-((z / 2 : ℝ) : ℂ) * ((2 * a - (s - u) : ℝ) : ℂ)) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp (((z / 2 : ℝ) : ℂ) * (a' : ℂ)) * Complex.exp (((z / 2 : ℝ) : ℂ) * ((a' + (s' - v) : ℝ) : ℂ)) =
          Complex.exp (((z / 2 : ℝ) : ℂ) * ((2 * a' + (s' - v) : ℝ) : ℂ)) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [ev1, ev2, ← he1, ← he2]; ring
    simp_rw [ha_val]
    have h1_g := integral_prod_symm _ hG_uvat_int
    rw [← Measure.volume_eq_prod] at h1_g
    have h2_g := integral_prod _ hG_uvat_int.integral_prod_right
    rw [← Measure.volume_eq_prod] at h2_g
    rw [← h2_g, ← h1_g]
  rw [hW_eq_G, Measure.volume_eq_prod, integral_prod _ hG_uvat_int]
  refine integral_congr_ae (Eventually.of_forall fun ⟨u, v⟩ => ?_)
  unfold pairAlpha pairAlpha'
  dsimp only [G_uvat]
  rw [Measure.volume_eq_prod, integral_mul_const]
  congr 1
  exact integral_prod_mul
    (fun a => spatialFT A p₁ (a - (s - u)) * spatialFT A p₂ a * Complex.exp (-((z / 2 : ℝ) : ℂ) * ((2 * a - (s - u) : ℝ) : ℂ)))
    (fun a' => spatialFT A (neg2 p₁') (a' + (s' - v)) * spatialFT A (neg2 p₂') a' *
      Complex.exp (((z / 2 : ℝ) : ℂ) * ((2 * a' + (s' - v) : ℝ) : ℂ)))

/-- Uniform-in-`(P, k, k')` `L¹(ℝ²)` bound on the smeared transform `(u, v) ↦ transform_A(z, P, u, k, v, k')`. -/
theorem sec6_smeared_L1_uniform_bound (z : ℝ) (A : Vec3 → ℝ)
    (hA_sm : ContDiff ℝ ∞ A) (hA_supp : HasCompactSupport A)
    (D_dens : Vec3 × Vec3 × Vec3 → ℝ) (hD_meas : Measurable D_dens) (hD_nn : ∀ u, 0 ≤ D_dens u)
    (hD_int : Integrable (fun p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) =>
      Real.exp (z * p.1.1) * D_dens (pairCoordsDiffFun p)) volume) :
    ∃ C_L1 : ℝ, 0 ≤ C_L1 ∧ ∀ P k k' : Vec2,
      let Jfn : ℝ × ℝ → ℂ := fun uv =>
        ∫ p : ℝ × Vec2 × Vec2,
          Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 (ofRealVec2 k) (ofRealVec2 p.2.1) -
            Complex.I * cdot2 (ofRealVec2 k') (ofRealVec2 p.2.2)) *
          fixedDiskCT (smearedUrsell4 A D_dens) p.1 P uv.1 p.2.1 uv.2 p.2.2
      Integrable Jfn volume ∧ ∫ uv : ℝ × ℝ, ‖Jfn uv‖ ≤ C_L1 := by
  obtain ⟨_, C_α1, _, _, hC1_nn, _, _, hα_bds⟩ := spatialFT_and_pairAlpha_bounds z A hA_sm hA_supp
  let I_D : ℝ := 2 * ∫ p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2),
    Real.exp (z * p.1.1) * D_dens (pairCoordsDiffFun p)
  have hID_nn : 0 ≤ I_D := mul_nonneg (by norm_num) (integral_nonneg fun p => mul_nonneg (Real.exp_pos _).le (hD_nn _))
  refine ⟨C_α1 * C_α1 * I_D, by positivity, fun P k k' => ?_⟩
  dsimp only
  let p₁ : Vec2 := add2 (smul2 (1 / 2) P) k
  let p₂ : Vec2 := sub2 (smul2 (1 / 2) P) k
  let p₁' : Vec2 := add2 (smul2 (1 / 2) P) k'
  let p₂' : Vec2 := sub2 (smul2 (1 / 2) P) k'
  let α : ℝ → ℂ := pairAlpha z (spatialFT A p₁) (spatialFT A p₂)
  let α' : ℝ → ℂ := pairAlpha' z (spatialFT A (neg2 p₁')) (spatialFT A (neg2 p₂'))
  obtain ⟨hα_sm, hα_supp⟩ := pairAlpha_smooth_compact z _ _
    (spatialFT_smooth_compact A hA_sm hA_supp p₁).1 (spatialFT_smooth_compact A hA_sm hA_supp p₁).2
    (spatialFT_smooth_compact A hA_sm hA_supp p₂).1 (spatialFT_smooth_compact A hA_sm hA_supp p₂).2
  obtain ⟨hα'_sm, hα'_supp⟩ := pairAlpha'_smooth_compact z _ _
    (spatialFT_smooth_compact A hA_sm hA_supp (neg2 p₁')).1 (spatialFT_smooth_compact A hA_sm hA_supp (neg2 p₁')).2
    (spatialFT_smooth_compact A hA_sm hA_supp (neg2 p₂')).1 (spatialFT_smooth_compact A hA_sm hA_supp (neg2 p₂')).2
  have hα_int : Integrable α volume := hα_sm.continuous.integrable_of_hasCompactSupport hα_supp
  have hα'_int : Integrable α' volume := hα'_sm.continuous.integrable_of_hasCompactSupport hα'_supp
  obtain ⟨hM_int, hM_bd⟩ := integrable_M_D z P k k' D_dens hD_meas hD_nn hD_int
  have hJ_eq : ∀ uv : ℝ × ℝ,
      (∫ p : ℝ × Vec2 × Vec2,
        Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 (ofRealVec2 k) (ofRealVec2 p.2.1) -
          Complex.I * cdot2 (ofRealVec2 k') (ofRealVec2 p.2.2)) *
        fixedDiskCT (smearedUrsell4 A D_dens) p.1 P uv.1 p.2.1 uv.2 p.2.2) =
      ∫ xy : ℝ × ℝ, α (uv.1 - xy.1) * α' (uv.2 - xy.2) * M_D z P k k' D_dens xy := fun uv =>
    (sec6_smeared_integrable_and_conv z A hA_sm hA_supp D_dens hD_meas hD_nn hD_int P k k' uv.1 uv.2).2
  let sh : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) :=
    { toFun := fun a => ((a.1.1 - a.2.1, a.1.2 - a.2.2), a.2)
      invFun := fun a => ((a.1.1 + a.2.1, a.1.2 + a.2.2), a.2)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by ext <;> dsimp only <;> ring
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by ext <;> dsimp only <;> ring
      measurable_toFun := (by fun_prop : Continuous fun a : (ℝ × ℝ) × (ℝ × ℝ) => ((a.1.1 - a.2.1, a.1.2 - a.2.2), a.2)).measurable
      measurable_invFun := (by fun_prop : Continuous fun a : (ℝ × ℝ) × (ℝ × ℝ) => ((a.1.1 + a.2.1, a.1.2 + a.2.2), a.2)).measurable }
  have hmp_sh : MeasurePreserving sh volume volume := by
    refine ⟨sh.measurable, ?_⟩
    ext E hE
    rw [Measure.map_apply sh.measurable hE, Measure.volume_eq_prod,
      Measure.prod_apply_symm (sh.measurable hE), Measure.prod_apply_symm hE]
    refine lintegral_congr fun xy => ?_
    have hmp2 : MeasurePreserving (fun uv : ℝ × ℝ => (uv.1 - xy.1, uv.2 - xy.2)) volume volume := by
      have hp := (measurePreserving_sub_right (volume : Measure ℝ) xy.1).prod
        (measurePreserving_sub_right (volume : Measure ℝ) xy.2)
      have heq : (fun uv : ℝ × ℝ => (uv.1 - xy.1, uv.2 - xy.2)) = Prod.map (· - xy.1) (· - xy.2) := by ext ⟨_, _⟩ <;> rfl
      rw [heq]; simpa only [Measure.volume_eq_prod] using hp
    exact hmp2.measure_preimage (hE.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
  have hconv_prod : Integrable (fun a : (ℝ × ℝ) × (ℝ × ℝ) =>
      α (a.1.1 - a.2.1) * α' (a.1.2 - a.2.2) * M_D z P k k' D_dens a.2) volume :=
    (hmp_sh.integrable_comp_emb sh.measurableEmbedding).mpr ((hα_int.mul_prod hα'_int).mul_prod hM_int)
  have hconv_int := hconv_prod.integral_prod_left
  refine ⟨hconv_int.congr (Eventually.of_forall fun uv => (hJ_eq uv).symm), ?_⟩
  simp_rw [hJ_eq]
  calc ∫ uv : ℝ × ℝ, ‖∫ xy : ℝ × ℝ, α (uv.1 - xy.1) * α' (uv.2 - xy.2) * M_D z P k k' D_dens xy‖
      ≤ ∫ uv : ℝ × ℝ, ∫ xy : ℝ × ℝ, ‖α (uv.1 - xy.1) * α' (uv.2 - xy.2) * M_D z P k k' D_dens xy‖ :=
        integral_mono_ae hconv_int.norm hconv_prod.norm.integral_prod_left
          (Eventually.of_forall fun uv => norm_integral_le_integral_norm _)
    _ = ∫ a : (ℝ × ℝ) × (ℝ × ℝ), ‖α (a.1.1 - a.2.1) * α' (a.1.2 - a.2.2) * M_D z P k k' D_dens a.2‖ :=
        (integral_prod _ hconv_prod.norm).symm
    _ = ∫ a : (ℝ × ℝ) × (ℝ × ℝ), ‖α a.1.1 * α' a.1.2 * M_D z P k k' D_dens a.2‖ :=
        hmp_sh.integral_comp sh.measurableEmbedding (fun a => ‖α a.1.1 * α' a.1.2 * M_D z P k k' D_dens a.2‖)
    _ = (∫ r : ℝ, ‖α r‖) * (∫ r' : ℝ, ‖α' r'‖) * ∫ xy : ℝ × ℝ, ‖M_D z P k k' D_dens xy‖ := by
        simp_rw [norm_mul]
        rw [Measure.volume_eq_prod,
          integral_prod_mul (fun uv : ℝ × ℝ => ‖α uv.1‖ * ‖α' uv.2‖) (fun xy : ℝ × ℝ => ‖M_D z P k k' D_dens xy‖),
          Measure.volume_eq_prod,
          integral_prod_mul (fun r : ℝ => ‖α r‖) (fun r' : ℝ => ‖α' r'‖)]
    _ ≤ C_α1 * C_α1 * I_D := by
        have h1 := (hα_bds p₁ p₂).2.1
        have h2 := (hα_bds (neg2 p₁') (neg2 p₂')).2.2.2
        gcongr

/-! #### 4. Steps 4–5: `lszKernelK` integrability/bound and Clause (b) (`sec6_psi_subthreshold_eq`) -/

private lemma c4_bounds_of_smooth_compact (f : ℝ → ℂ) (hfs : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ,
      ‖f u‖ ≤ M ∧ ‖deriv f u‖ ≤ M ∧ ‖deriv (deriv f) u‖ ≤ M ∧
      ‖deriv (deriv (deriv f)) u‖ ≤ M ∧ ‖deriv (deriv (deriv (deriv f))) u‖ ≤ M := by
  have hds : ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ContDiff ℝ ∞ (deriv g) ∧ HasCompactSupport (deriv g) := fun g hgs hgc =>
    ⟨((contDiff_succ_iff_deriv (n := ∞)).mp hgs).2.2,
      HasCompactSupport.of_support_subset_isCompact hgc.isCompact fun x hx => by
        by_contra hmem
        have h0 : g =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hmem] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        exact hx (by rw [h0.deriv_eq]; simp)⟩
  obtain ⟨h1s, h1c⟩ := hds f hfs hfc
  obtain ⟨h2s, h2c⟩ := hds _ h1s h1c
  obtain ⟨h3s, h3c⟩ := hds _ h2s h2c
  obtain ⟨h4s, h4c⟩ := hds _ h3s h3c
  obtain ⟨M0, hM0⟩ := hfs.continuous.bounded_above_of_compact_support hfc
  obtain ⟨M1, hM1⟩ := h1s.continuous.bounded_above_of_compact_support h1c
  obtain ⟨M2, hM2⟩ := h2s.continuous.bounded_above_of_compact_support h2c
  obtain ⟨M3, hM3⟩ := h3s.continuous.bounded_above_of_compact_support h3c
  obtain ⟨M4, hM4⟩ := h4s.continuous.bounded_above_of_compact_support h4c
  let M := max (max (max M0 M1) (max M2 M3)) (max M4 0)
  refine ⟨M, le_trans (le_max_right _ _) (le_max_right _ _), fun u => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (hM0 u).trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  · exact (hM1 u).trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
  · exact (hM2 u).trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
  · exact (hM3 u).trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
  · exact (hM4 u).trans (le_trans (le_max_left _ _) (le_max_right _ _))

private lemma lszKernelK_integrable_and_bound {z w1 w2 : ℂ}
    (h1m : 0 < (w1 - z / 2).re) (h1p : 0 < (w1 + z / 2).re)
    (h2m : 0 < (w2 - z / 2).re) (h2p : 0 < (w2 + z / 2).re) :
    Integrable (fun r : ℝ => lszKernelK z w1 w2 r) volume ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, ‖lszKernelK z w1 w2 r‖ ≤ C := by
  have h1 := integrable_kgGreen1D h1m h1p
  have h2 := integrable_kgGreen1D (by simpa [sub_neg_eq_add] using h2p : 0 < (w2 - (-(z / 2))).re)
    (by simpa [← sub_eq_add_neg] using h2m : 0 < (w2 + (-(z / 2))).re)
  have hconv_eq : (fun r : ℝ => lszKernelK z w1 w2 r) =
      fun r => ∫ t : ℝ, kgGreen1D (z / 2) w1 (r - t) * kgGreen1D (-(z / 2)) w2 t :=
    funext fun r => (sec6_kgGreen1D_conv_eq_lszKernelK r h1m h1p h2m h2p).symm
  have hint : Integrable (fun r : ℝ => lszKernelK z w1 w2 r) volume := by
    rw [hconv_eq]
    let sh : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
      { toFun := fun p => (p.1 - p.2, p.2)
        invFun := fun p => (p.1 + p.2, p.2)
        left_inv := fun ⟨_, _⟩ => Prod.ext (by ring) rfl
        right_inv := fun ⟨_, _⟩ => Prod.ext (by ring) rfl
        measurable_toFun := (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - p.2, p.2)).measurable
        measurable_invFun := (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + p.2, p.2)).measurable }
    have hmp : MeasurePreserving sh volume volume := by
      refine ⟨sh.measurable, ?_⟩
      ext E hE
      rw [Measure.map_apply sh.measurable hE, Measure.volume_eq_prod,
        Measure.prod_apply_symm (sh.measurable hE), Measure.prod_apply_symm hE]
      refine lintegral_congr fun t => ?_
      exact (measurePreserving_sub_right volume t).measure_preimage
        (hE.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
    exact ((hmp.integrable_comp_emb sh.measurableEmbedding).mpr (h1.mul_prod h2)).integral_prod_left
  have hsup : ∀ t : ℝ, ‖kgGreen1D (z / 2) w1 t‖ ≤ (2 * ‖w1‖)⁻¹ := fun t => by
    rw [norm_kgGreen1D, div_eq_mul_inv]
    have hle : (z / 2).re * t - w1.re * |t| ≤ 0 := by
      have h1' : (z / 2).re * t ≤ |(z / 2).re| * |t| := by
        calc _ ≤ |(z / 2).re * t| := le_abs_self _
          _ = |(z / 2).re| * |t| := abs_mul _ _
      rw [Complex.sub_re] at h1m
      rw [Complex.add_re] at h1p
      have h2' : |(z / 2).re| ≤ w1.re := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg t]
    calc Real.exp ((z / 2).re * t - w1.re * |t|) * (2 * ‖w1‖)⁻¹
        ≤ 1 * (2 * ‖w1‖)⁻¹ := by gcongr; exact Real.exp_le_one_iff.mpr hle
      _ = (2 * ‖w1‖)⁻¹ := one_mul _
  refine ⟨hint, (2 * ‖w1‖)⁻¹ * ∫ t : ℝ, ‖kgGreen1D (-(z / 2)) w2 t‖,
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _), fun r => ?_⟩
  rw [← sec6_kgGreen1D_conv_eq_lszKernelK r h1m h1p h2m h2p]
  calc ‖∫ t : ℝ, kgGreen1D (z / 2) w1 (r - t) * kgGreen1D (-(z / 2)) w2 t‖
      ≤ ∫ t : ℝ, ‖kgGreen1D (z / 2) w1 (r - t) * kgGreen1D (-(z / 2)) w2 t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (2 * ‖w1‖)⁻¹ * ‖kgGreen1D (-(z / 2)) w2 t‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (h2.norm.const_mul _)
          (Eventually.of_forall fun t => by dsimp only; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hsup _) (norm_nonneg _))
    _ = _ := integral_const_mul _ _

/-- **Lemma 6.1, clause (b):** Equation (6.1) below threshold, at EVERY point `(z, P, k, k')` with
real `0 < z < 2 * S.m` and real `P, k, k' : Vec2`. Proves BOTH absolute integrability of
`e^{z T} |Upsi_dens|` AND `FVal = ADensity / ((Ω - z) * (Ω' - z))`. -/
theorem sec6_psi_subthreshold_eq (S : LSZDoubleSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (z : ℝ) (hz0 : 0 < z) (hz2m : z < 2 * S.m) (P k k' : Vec2) :
    let Ω : ℂ := comegaPlus S.m P (ofRealVec2 k) + comegaMinus S.m P (ofRealVec2 k)
    let Ω' : ℂ := comegaPlus S.m P (ofRealVec2 k') + comegaMinus S.m P (ofRealVec2 k')
    Integrable (fun p : ℝ × (Vec2 × Vec2 × Vec2) =>
      Real.exp (z * p.1) * |Upsi_dens S.fourCurrent (pairCoordsDiffFun ((p.1, S.s, S.s'), p.2))|) volume ∧
    FVal S.fixedDisk (z : ℂ) P S.s (ofRealVec2 k) S.s' (ofRealVec2 k') =
      S.ADensity (z : ℂ) P (ofRealVec2 k) (ofRealVec2 k') / ((Ω - (z : ℂ)) * (Ω' - (z : ℂ))) := by
  intro Ω Ω'
  have hm_eq : S.fourCurrent.m = S.m := S.hm_eq
  have hz2m_fc : z < 2 * S.fourCurrent.m := by rwa [hm_eq]
  have hD_int := sec6_D_exp_z_integrable S.fourCurrent E z hz0 hz2m_fc
  have hD_meas : Measurable S.fourCurrent.D_dens :=
    (Measure.measurable_rnDeriv S.fourCurrent.μ_D volume).ennreal_toReal
  have hD_nn : ∀ u, 0 ≤ S.fourCurrent.D_dens u := fun _ => ENNReal.toReal_nonneg
  obtain ⟨hψ_sm, hψ_supp⟩ := psiKernel_smooth_compact S.fourCurrent
  obtain ⟨hj_sm, hj_supp, _⟩ := sec4_laplace_ampKernel S.fourCurrent.m S.fourCurrent.oddMasses
    S.fourCurrent.b S.fourCurrent.hb_sm S.fourCurrent.hb_supp
  obtain ⟨hψ_int, hFVal_conv⟩ := sec6_smeared_integrable_and_conv z (psiKernel S.fourCurrent)
    hψ_sm hψ_supp S.fourCurrent.D_dens hD_meas hD_nn hD_int P k k' S.s S.s'
  refine ⟨hψ_int, ?_⟩
  let p₁ : Vec2 := add2 (smul2 (1 / 2) P) k
  let p₂ : Vec2 := sub2 (smul2 (1 / 2) P) k
  let p₁' : Vec2 := add2 (smul2 (1 / 2) P) k'
  let p₂' : Vec2 := sub2 (smul2 (1 / 2) P) k'
  let w1 : ℂ := comegaPlus S.m P (ofRealVec2 k)
  let w2 : ℂ := comegaMinus S.m P (ofRealVec2 k)
  let w1' : ℂ := comegaPlus S.m P (ofRealVec2 k')
  let w2' : ℂ := comegaMinus S.m P (ofRealVec2 k')
  have hω_pos : ∀ (v : Vec2), S.m ≤ omega S.m v := fun v => by
    unfold omega normSq2 dot2
    refine le_trans (le_of_eq (Real.sqrt_sq S.hm_pos.le).symm)
      (Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]))
  have hw1_eq := comegaPlus_ofReal S.m S.hm_pos P k
  have hw2_eq := comegaMinus_ofReal S.m S.hm_pos P k
  have hw1'_eq := comegaPlus_ofReal S.m S.hm_pos P k'
  have hw2'_eq := comegaMinus_ofReal S.m S.hm_pos P k'
  have h1m : 0 < (w1 - (z : ℂ) / 2).re := by
    dsimp [w1]; rw [hw1_eq]; simp only [Complex.ofReal_re, Complex.div_ofNat_re]; linarith [hω_pos p₁]
  have h1p : 0 < (w1 + (z : ℂ) / 2).re := by
    dsimp [w1]; rw [hw1_eq]; simp only [Complex.ofReal_re, Complex.div_ofNat_re]; linarith [hω_pos p₁]
  have h2m : 0 < (w2 - (z : ℂ) / 2).re := by
    dsimp [w2]; rw [hw2_eq]; simp only [Complex.ofReal_re, Complex.div_ofNat_re]; linarith [hω_pos p₂]
  have h2p : 0 < (w2 + (z : ℂ) / 2).re := by
    dsimp [w2]; rw [hw2_eq]; simp only [Complex.ofReal_re, Complex.div_ofNat_re]; linarith [hω_pos p₂]
  have h1'm : 0 < (w1' - (z : ℂ) / 2).re := by
    dsimp [w1']; rw [hw1'_eq]; simp only [Complex.ofReal_re, Complex.div_ofNat_re]; linarith [hω_pos p₁']
  have h1'p : 0 < (w1' + (z : ℂ) / 2).re := by
    dsimp [w1']; rw [hw1'_eq]; simp only [Complex.ofReal_re, Complex.div_ofNat_re]; linarith [hω_pos p₁']
  have h2'm : 0 < (w2' - (z : ℂ) / 2).re := by
    dsimp [w2']; rw [hw2'_eq]; simp only [Complex.ofReal_re, Complex.div_ofNat_re]; linarith [hω_pos p₂']
  have h2'p : 0 < (w2' + (z : ℂ) / 2).re := by
    dsimp [w2']; rw [hw2'_eq]; simp only [Complex.ofReal_re, Complex.div_ofNat_re]; linarith [hω_pos p₂']
  let α_ψ := pairAlpha z (spatialFT (psiKernel S.fourCurrent) p₁) (spatialFT (psiKernel S.fourCurrent) p₂)
  let α'_ψ := pairAlpha' z (spatialFT (psiKernel S.fourCurrent) (neg2 p₁')) (spatialFT (psiKernel S.fourCurrent) (neg2 p₂'))
  let α_j := pairAlpha z (spatialFT (ampKernel S.fourCurrent.m S.fourCurrent.oddMasses.toList S.fourCurrent.b) p₁)
    (spatialFT (ampKernel S.fourCurrent.m S.fourCurrent.oddMasses.toList S.fourCurrent.b) p₂)
  let α'_j := pairAlpha' z (spatialFT (ampKernel S.fourCurrent.m S.fourCurrent.oddMasses.toList S.fourCurrent.b) (neg2 p₁'))
    (spatialFT (ampKernel S.fourCurrent.m S.fourCurrent.oddMasses.toList S.fourCurrent.b) (neg2 p₂'))
  have hω_sq : ∀ (v : Vec2), ((omega S.m v : ℝ) : ℂ) ^ 2 = ((S.fourCurrent.m ^ 2 + normSq2 v : ℝ) : ℂ) := fun v => by
    unfold omega; rw [← Complex.ofReal_pow, Real.sq_sqrt (by unfold normSq2 dot2; nlinarith [sq_nonneg S.m]), hm_eq]
  have hneg2_sq : ∀ (v : Vec2), normSq2 (neg2 v) = normSq2 v := fun v => by unfold normSq2 dot2 neg2; ring
  have hkg_α : ∀ r : ℝ, kgPairOp (z : ℂ) w1 w2 α_ψ r = α_j r := fun r => by
    dsimp only [α_ψ, α_j]
    rw [kgPairOp_pairAlpha z w1 w2 _ _
      (spatialFT_smooth_compact _ hψ_sm hψ_supp p₁).1 (spatialFT_smooth_compact _ hψ_sm hψ_supp p₁).2
      (spatialFT_smooth_compact _ hψ_sm hψ_supp p₂).1 (spatialFT_smooth_compact _ hψ_sm hψ_supp p₂).2 r]
    have h1 : (fun t => w1 ^ 2 * spatialFT (psiKernel S.fourCurrent) p₁ t -
        deriv (deriv (spatialFT (psiKernel S.fourCurrent) p₁)) t) =
        spatialFT (ampKernel S.fourCurrent.m S.fourCurrent.oddMasses.toList S.fourCurrent.b) p₁ := by
      ext t; dsimp only [w1]; rw [hw1_eq, hω_sq p₁]
      exact spatialFT_kg_eq S.fourCurrent.m (psiKernel S.fourCurrent) hψ_sm hψ_supp p₁ t
    have h2 : (fun t => w2 ^ 2 * spatialFT (psiKernel S.fourCurrent) p₂ t -
        deriv (deriv (spatialFT (psiKernel S.fourCurrent) p₂)) t) =
        spatialFT (ampKernel S.fourCurrent.m S.fourCurrent.oddMasses.toList S.fourCurrent.b) p₂ := by
      ext t; dsimp only [w2]; rw [hw2_eq, hω_sq p₂]
      exact spatialFT_kg_eq S.fourCurrent.m (psiKernel S.fourCurrent) hψ_sm hψ_supp p₂ t
    rw [h1, h2]
  have hkg_α' : ∀ r : ℝ, kgPairOp (z : ℂ) w1' w2' α'_ψ r = α'_j r := fun r => by
    dsimp only [α'_ψ, α'_j]
    rw [kgPairOp_pairAlpha' z w1' w2' _ _
      (spatialFT_smooth_compact _ hψ_sm hψ_supp (neg2 p₁')).1 (spatialFT_smooth_compact _ hψ_sm hψ_supp (neg2 p₁')).2
      (spatialFT_smooth_compact _ hψ_sm hψ_supp (neg2 p₂')).1 (spatialFT_smooth_compact _ hψ_sm hψ_supp (neg2 p₂')).2 r]
    have h1 : (fun t => w1' ^ 2 * spatialFT (psiKernel S.fourCurrent) (neg2 p₁') t -
        deriv (deriv (spatialFT (psiKernel S.fourCurrent) (neg2 p₁'))) t) =
        spatialFT (ampKernel S.fourCurrent.m S.fourCurrent.oddMasses.toList S.fourCurrent.b) (neg2 p₁') := by
      ext t; dsimp only [w1']; rw [hw1'_eq, hω_sq p₁', ← hneg2_sq p₁']
      exact spatialFT_kg_eq S.fourCurrent.m (psiKernel S.fourCurrent) hψ_sm hψ_supp (neg2 p₁') t
    have h2 : (fun t => w2' ^ 2 * spatialFT (psiKernel S.fourCurrent) (neg2 p₂') t -
        deriv (deriv (spatialFT (psiKernel S.fourCurrent) (neg2 p₂'))) t) =
        spatialFT (ampKernel S.fourCurrent.m S.fourCurrent.oddMasses.toList S.fourCurrent.b) (neg2 p₂') := by
      ext t; dsimp only [w2']; rw [hw2'_eq, hω_sq p₂', ← hneg2_sq p₂']
      exact spatialFT_kg_eq S.fourCurrent.m (psiKernel S.fourCurrent) hψ_sm hψ_supp (neg2 p₂') t
    rw [h1, h2]
  obtain ⟨hαψ_sm, hαψ_supp⟩ := pairAlpha_smooth_compact z _ _
    (spatialFT_smooth_compact _ hψ_sm hψ_supp p₁).1 (spatialFT_smooth_compact _ hψ_sm hψ_supp p₁).2
    (spatialFT_smooth_compact _ hψ_sm hψ_supp p₂).1 (spatialFT_smooth_compact _ hψ_sm hψ_supp p₂).2
  obtain ⟨hα'ψ_sm, hα'ψ_supp⟩ := pairAlpha'_smooth_compact z _ _
    (spatialFT_smooth_compact _ hψ_sm hψ_supp (neg2 p₁')).1 (spatialFT_smooth_compact _ hψ_sm hψ_supp (neg2 p₁')).2
    (spatialFT_smooth_compact _ hψ_sm hψ_supp (neg2 p₂')).1 (spatialFT_smooth_compact _ hψ_sm hψ_supp (neg2 p₂')).2
  have hα_inv : ∀ r : ℝ, α_ψ r = ∫ a : ℝ, lszKernelK (z : ℂ) w1 w2 (r - a) * α_j a := fun r => by
    have h := sec6_lszKernelK_inverts_kgPairOp h1m h1p h2m h2p α_ψ (hαψ_sm.of_le (by simp))
      (c4_bounds_of_smooth_compact α_ψ hαψ_sm hαψ_supp) r
    simpa only [hkg_α] using h.symm
  have hα'_inv : ∀ r' : ℝ, α'_ψ r' = ∫ b : ℝ, lszKernelK (z : ℂ) w1' w2' (r' - b) * α'_j b := fun r' => by
    have h := sec6_lszKernelK_inverts_kgPairOp h1'm h1'p h2'm h2'p α'_ψ (hα'ψ_sm.of_le (by simp))
      (c4_bounds_of_smooth_compact α'_ψ hα'ψ_sm hα'ψ_supp) r'
    simpa only [hkg_α'] using h.symm
  obtain ⟨hK_int, C1, hC1, hK1_bd⟩ := lszKernelK_integrable_and_bound h1m h1p h2m h2p
  obtain ⟨hK'_int, C2, hC2, hK2_bd⟩ := lszKernelK_integrable_and_bound h1'm h1'p h2'm h2'p
  obtain ⟨hαj_sm, hαj_supp⟩ := pairAlpha_smooth_compact z _ _
    (spatialFT_smooth_compact _ hj_sm hj_supp p₁).1 (spatialFT_smooth_compact _ hj_sm hj_supp p₁).2
    (spatialFT_smooth_compact _ hj_sm hj_supp p₂).1 (spatialFT_smooth_compact _ hj_sm hj_supp p₂).2
  obtain ⟨hα'j_sm, hα'j_supp⟩ := pairAlpha'_smooth_compact z _ _
    (spatialFT_smooth_compact _ hj_sm hj_supp (neg2 p₁')).1 (spatialFT_smooth_compact _ hj_sm hj_supp (neg2 p₁')).2
    (spatialFT_smooth_compact _ hj_sm hj_supp (neg2 p₂')).1 (spatialFT_smooth_compact _ hj_sm hj_supp (neg2 p₂')).2
  have hαj_int : Integrable α_j volume := hαj_sm.continuous.integrable_of_hasCompactSupport hαj_supp
  have hα'j_int : Integrable α'_j volume := hα'j_sm.continuous.integrable_of_hasCompactSupport hα'j_supp
  obtain ⟨hM_int, _⟩ := integrable_M_D z P k k' S.fourCurrent.D_dens hD_meas hD_nn hD_int
  let H : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun ⟨uv, xy⟩ =>
    (lszKernelK (z : ℂ) w1 w2 (S.s - uv.1) * lszKernelK (z : ℂ) w1' w2' (S.s' - uv.2)) *
    (α_j (uv.1 - xy.1) * α'_j (uv.2 - xy.2)) * M_D z P k k' S.fourCurrent.D_dens xy
  have hH_int : Integrable H volume := by
    let sh : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) :=
      { toFun := fun a => ((a.1.1 - a.2.1, a.1.2 - a.2.2), a.2)
        invFun := fun a => ((a.1.1 + a.2.1, a.1.2 + a.2.2), a.2)
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by ext <;> dsimp only <;> ring
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by ext <;> dsimp only <;> ring
        measurable_toFun := (by fun_prop : Continuous fun a : (ℝ × ℝ) × (ℝ × ℝ) => ((a.1.1 - a.2.1, a.1.2 - a.2.2), a.2)).measurable
        measurable_invFun := (by fun_prop : Continuous fun a : (ℝ × ℝ) × (ℝ × ℝ) => ((a.1.1 + a.2.1, a.1.2 + a.2.2), a.2)).measurable }
    have hmp_sh : MeasurePreserving sh volume volume := by
      refine ⟨sh.measurable, ?_⟩
      ext E hE
      rw [Measure.map_apply sh.measurable hE, Measure.volume_eq_prod,
        Measure.prod_apply_symm (sh.measurable hE), Measure.prod_apply_symm hE]
      refine lintegral_congr fun xy => ?_
      have hmp2 : MeasurePreserving (fun uv : ℝ × ℝ => (uv.1 - xy.1, uv.2 - xy.2)) volume volume := by
        have hp := (measurePreserving_sub_right (volume : Measure ℝ) xy.1).prod
          (measurePreserving_sub_right (volume : Measure ℝ) xy.2)
        have heq : (fun uv : ℝ × ℝ => (uv.1 - xy.1, uv.2 - xy.2)) = Prod.map (· - xy.1) (· - xy.2) := by ext ⟨_, _⟩ <;> rfl
        rw [heq]; simpa only [Measure.volume_eq_prod] using hp
      exact hmp2.measure_preimage (hE.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
    have hbase : Integrable (fun a : (ℝ × ℝ) × (ℝ × ℝ) =>
        α_j (a.1.1 - a.2.1) * α'_j (a.1.2 - a.2.2) * M_D z P k k' S.fourCurrent.D_dens a.2) volume :=
      (hmp_sh.integrable_comp_emb sh.measurableEmbedding).mpr ((hαj_int.mul_prod hα'j_int).mul_prod hM_int)
    have hK_ae : AEStronglyMeasurable (fun a : (ℝ × ℝ) × (ℝ × ℝ) =>
        lszKernelK (z : ℂ) w1 w2 (S.s - a.1.1) * lszKernelK (z : ℂ) w1' w2' (S.s' - a.1.2)) volume :=
      ((hK_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume S.s).quasiMeasurePreserving).comp_fst.comp_fst).mul
      ((hK'_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume S.s').quasiMeasurePreserving).comp_snd.comp_fst)
    refine (hbase.norm.const_mul (C1 * C2)).mono'
      ((hK_ae.mul hbase.aestronglyMeasurable).congr (Eventually.of_forall fun a => by
        dsimp only [H, Pi.mul_apply]; ring))
      (Eventually.of_forall fun a => ?_)
    dsimp only [H]; rw [mul_assoc, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hK1_bd _) (hK2_bd _) (norm_nonneg _) hC1) le_rfl (norm_nonneg _) (by positivity)
  have hLHS_H : FVal S.fixedDisk (z : ℂ) P S.s (ofRealVec2 k) S.s' (ofRealVec2 k') =
      ∫ xy : ℝ × ℝ, ∫ uv : ℝ × ℝ, H (uv, xy) := by
    change (∫ p : ℝ × Vec2 × Vec2,
      Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 (ofRealVec2 k) (ofRealVec2 p.2.1) -
        Complex.I * cdot2 (ofRealVec2 k') (ofRealVec2 p.2.2)) *
      fixedDiskCT (smearedUrsell4 (psiKernel S.fourCurrent) S.fourCurrent.D_dens) p.1 P S.s p.2.1 S.s' p.2.2) = _
    rw [hFVal_conv]
    refine integral_congr_ae (Eventually.of_forall fun xy => ?_)
    dsimp only
    change α_ψ (S.s - xy.1) * α'_ψ (S.s' - xy.2) * M_D z P k k' S.fourCurrent.D_dens xy = _
    rw [hα_inv (S.s - xy.1), hα'_inv (S.s' - xy.2)]
    have hshift_u : (∫ a : ℝ, lszKernelK (z : ℂ) w1 w2 (S.s - xy.1 - a) * α_j a) =
        ∫ u : ℝ, lszKernelK (z : ℂ) w1 w2 (S.s - u) * α_j (u - xy.1) := by
      rw [← integral_sub_right_eq_self (fun a => lszKernelK (z : ℂ) w1 w2 (S.s - xy.1 - a) * α_j a) xy.1]
      refine integral_congr_ae (Eventually.of_forall fun u => by
        dsimp only; rw [show S.s - xy.1 - (u - xy.1) = S.s - u by ring])
    have hshift_v : (∫ b : ℝ, lszKernelK (z : ℂ) w1' w2' (S.s' - xy.2 - b) * α'_j b) =
        ∫ v : ℝ, lszKernelK (z : ℂ) w1' w2' (S.s' - v) * α'_j (v - xy.2) := by
      rw [← integral_sub_right_eq_self (fun b => lszKernelK (z : ℂ) w1' w2' (S.s' - xy.2 - b) * α'_j b) xy.2]
      refine integral_congr_ae (Eventually.of_forall fun v => by
        dsimp only; rw [show S.s' - xy.2 - (v - xy.2) = S.s' - v by ring])
    rw [hshift_u, hshift_v, ← integral_prod_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun uv => by dsimp only [H]; ring)
  have hRHS_H : (∫ uv : ℝ × ℝ, ∫ xy : ℝ × ℝ, H (uv, xy)) =
      ∫ uv : ℝ × ℝ, lszKernelK (z : ℂ) w1 w2 (S.s - uv.1) * lszKernelK (z : ℂ) w1' w2' (S.s' - uv.2) *
        S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k) (ofRealVec2 k') := by
    refine integral_congr_ae (Eventually.of_forall fun uv => ?_)
    have hJ := (sec6_smeared_integrable_and_conv z
      (ampKernel S.fourCurrent.m S.fourCurrent.oddMasses.toList S.fourCurrent.b)
      hj_sm hj_supp S.fourCurrent.D_dens hD_meas hD_nn hD_int P k k' uv.1 uv.2).2
    dsimp only [H]
    have hpull : (∫ xy : ℝ × ℝ,
        (lszKernelK (z : ℂ) w1 w2 (S.s - uv.1) * lszKernelK (z : ℂ) w1' w2' (S.s' - uv.2)) *
        (α_j (uv.1 - xy.1) * α'_j (uv.2 - xy.2)) * M_D z P k k' S.fourCurrent.D_dens xy) =
        (lszKernelK (z : ℂ) w1 w2 (S.s - uv.1) * lszKernelK (z : ℂ) w1' w2' (S.s' - uv.2)) *
        ∫ xy : ℝ × ℝ, α_j (uv.1 - xy.1) * α'_j (uv.2 - xy.2) * M_D z P k k' S.fourCurrent.D_dens xy := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun xy => by ring)
    have hJD_eq : S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k) (ofRealVec2 k') =
        ∫ p : ℝ × Vec2 × Vec2,
          Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 (ofRealVec2 k) (ofRealVec2 p.2.1) -
            Complex.I * cdot2 (ofRealVec2 k') (ofRealVec2 p.2.2)) *
          fixedDiskCT (smearedUrsell4 (ampKernel S.fourCurrent.m S.fourCurrent.oddMasses.toList S.fourCurrent.b)
            S.fourCurrent.D_dens) p.1 P uv.1 p.2.1 uv.2 p.2.2 := rfl
    have hJ' : (∫ xy : ℝ × ℝ, α_j (uv.1 - xy.1) * α'_j (uv.2 - xy.2) * M_D z P k k' S.fourCurrent.D_dens xy) =
        S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k) (ofRealVec2 k') := by
      rw [hJD_eq, hJ]
    rw [hpull, hJ']
  rw [hLHS_H, ← integral_integral_swap hH_int, hRHS_H]
  have hne1 : (z : ℂ) ≠ w1 + w2 := by
    intro heq; have hre := congrArg Complex.re heq
    dsimp only [w1, w2] at hre; rw [hw1_eq, hw2_eq] at hre
    simp only [Complex.add_re, Complex.ofReal_re] at hre; linarith [hω_pos p₁, hω_pos p₂]
  have hne2 : (z : ℂ) ≠ w1' + w2' := by
    intro heq; have hre := congrArg Complex.re heq
    dsimp only [w1', w2'] at hre; rw [hw1'_eq, hw2'_eq] at hre
    simp only [Complex.add_re, Complex.ofReal_re] at hre; linarith [hω_pos p₁', hω_pos p₂']
  unfold LSZDoubleSystem.ADensity lszDoubleADensity
  rw [div_eq_mul_inv, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun uv => ?_)
  dsimp only
  rw [sec6_lszKernelK_eq_div_L (z : ℂ) w1 w2 (S.s - uv.1) hne1,
    sec6_lszKernelK_eq_div_L (z : ℂ) w1' w2' (S.s' - uv.2) hne2]
  dsimp only [Ω, Ω', w1, w2, w1', w2']
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

end
end IsingNontrivialScattering.Proofs
