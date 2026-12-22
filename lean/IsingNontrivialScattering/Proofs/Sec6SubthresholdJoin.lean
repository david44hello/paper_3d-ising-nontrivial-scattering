-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec3Margin
import IsingNontrivialScattering.Proofs.Sec3PairCoordsChange
import IsingNontrivialScattering.Proofs.Sec3SourceDecay
import IsingNontrivialScattering.Proofs.Sec4FourCurrent
import IsingNontrivialScattering.Proofs.Sec4Group678Bridge
import IsingNontrivialScattering.Proofs.Sec5FixedDisk
import IsingNontrivialScattering.Proofs.Sec6JointAnalytic
import IsingNontrivialScattering.Proofs.Sec6LSZFromFixedDisk
import IsingNontrivialScattering.Proofs.Sec6SubthresholdBoostAgreement
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.4: Subthreshold Boosted Density Agreement from `LSZDoubleSystem`

Derives the subthreshold momentum-space representation of `lszDoubleATestBoosted` against the
concrete Euclidean density `lszDoubleADensity ... JSliceEuclidean` (together with continuity on
`ball2 rP_sub` and exact `P = 0` evaluation `(1 / (16 (z/2)^4)) * intJ`) directly from
`LSZDoubleSystem`, `FourCurrentLatticeLimit`, `FourCurrentTestedField`, and `SourceSlabLimit`,
via weighted-integrability gating `JClean`, an explicit Tonelli null-set lemma, and
`sec6_subthreshold_boost_agreement`. -/

private lemma measurableSet_ball2_join (r : ℝ) : MeasurableSet (ball2 r) := by
  unfold ball2 norm2 normSq2 dot2
  exact measurableSet_lt (by fun_prop) measurable_const

/-- Tonelli null-set transfer: if a measurable bad set `E ⊆ ball2 rP × (ℝ × ℝ)` has
`volume`-null `P`-sections for every `(u, v) : ℝ × ℝ`, then for `volume`-a.e. `P ∈ ball2 rP`,
the `(u, v)`-section of `E` has `volume`-measure zero. -/
theorem sec6_tonelli_null_sections
    (rP : ℝ) (E : Set (Vec2 × (ℝ × ℝ))) (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ ball2 rP ×ˢ (Set.univ : Set (ℝ × ℝ)))
    (hsec_P : ∀ uv : ℝ × ℝ, volume { P : Vec2 | (P, uv) ∈ E } = 0) :
    ∀ᵐ P : Vec2 ∂(volume.restrict (ball2 rP)), volume { uv : ℝ × ℝ | (P, uv) ∈ E } = 0 := by
  have hnull : (volume : Measure (Vec2 × (ℝ × ℝ))) E = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hE_meas, lintegral_eq_zero_iff
      (measurable_measure_prodMk_right hE_meas)]
    exact ae_of_all _ hsec_P
  have hsec : ∀ᵐ P : Vec2, volume { uv : ℝ × ℝ | (P, uv) ∈ E } = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hE_meas, lintegral_eq_zero_iff
      (measurable_measure_prodMk_left hE_meas)] at hnull
    exact hnull
  have _ := hE_sub
  exact ae_restrict_of_ae hsec

/-! #### Exponentially weighted gating of the Euclidean transform -/

private lemma norm2_nonneg_join (y : Vec2) : 0 ≤ norm2 y := Real.sqrt_nonneg _

private lemma abs_le_norm2_join (y : Vec2) : |y.1| ≤ norm2 y ∧ |y.2| ≤ norm2 y := by
  unfold norm2 normSq2 dot2
  exact ⟨Real.abs_le_sqrt (by nlinarith [mul_self_nonneg y.2]),
    Real.abs_le_sqrt (by nlinarith [mul_self_nonneg y.1])⟩

private lemma norm2_le_l1_join (y : Vec2) : norm2 y ≤ |y.1| + |y.2| := by
  unfold norm2 normSq2 dot2
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (abs_nonneg y.1) (abs_nonneg y.2), sq_abs y.1, sq_abs y.2]

private lemma imNorm2_le_cnorm2_join (k : CVec2) : imNorm2 k ≤ cnorm2 k := by
  unfold imNorm2 cnorm2 norm2 normSq2 dot2
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_apply, Complex.normSq_apply]
  nlinarith [mul_self_nonneg k.1.re, mul_self_nonneg k.2.re]

/-- Exponential weight on `p = (T, y, y')` dominating the phase of `JVal` and its first
`(k, k')`-derivatives on the imaginary polydisk of radius `r`. -/
private noncomputable def subWeight (z r : ℝ) (p : ℝ × Vec2 × Vec2) : ℝ :=
  (1 + 2 * norm2 p.2.1 + 2 * norm2 p.2.2) *
    Real.exp (z * p.1 + r * (norm2 p.2.1 + norm2 p.2.2))

private lemma subWeight_nonneg (z r : ℝ) (p : ℝ × Vec2 × Vec2) : 0 ≤ subWeight z r p := by
  have h1 := norm2_nonneg_join p.2.1
  have h2 := norm2_nonneg_join p.2.2
  unfold subWeight; positivity

private lemma subWeight_continuous (z r : ℝ) : Continuous (subWeight z r) := by
  unfold subWeight norm2 normSq2 dot2; fun_prop

private noncomputable def cornerSign (b : Bool) : ℝ := if b then 1 else -1

private lemma cornerSign_sq (b : Bool) : cornerSign b * cornerSign b = 1 := by
  cases b <;> simp [cornerSign]

private lemma exists_cornerSign_abs (a : ℝ) : ∃ b : Bool, cornerSign b * a = |a| := by
  rcases le_total 0 a with h | h
  · exact ⟨true, by simp [cornerSign, abs_of_nonneg h]⟩
  · exact ⟨false, by simp [cornerSign, abs_of_nonpos h]⟩

/-- Purely imaginary corner momentum of size `ρ`. -/
private noncomputable def cornerK (ρ : ℝ) (b : Bool × Bool) : CVec2 :=
  (((cornerSign b.1 * ρ : ℝ) : ℂ) * Complex.I, ((cornerSign b.2 * ρ : ℝ) : ℂ) * Complex.I)

private lemma imNorm2_cornerK_lt {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 3 * ρ = r) (hr0 : 0 < r)
    (b : Bool × Bool) : imNorm2 (cornerK ρ b) < r := by
  unfold imNorm2 norm2 normSq2 dot2 cornerK
  rw [Real.sqrt_lt' hr0]
  have h1 := cornerSign_sq b.1
  have h2 := cornerSign_sq b.2
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero]
  have hs1 : cornerSign b.1 * ρ * (cornerSign b.1 * ρ) = ρ * ρ := by linear_combination ρ * ρ * h1
  have hs2 : cornerSign b.2 * ρ * (cornerSign b.2 * ρ) = ρ * ρ := by linear_combination ρ * ρ * h2
  rw [hs1, hs2]
  nlinarith

/-- For each `(y, y')` some corner momenta make the phase norm equal to the full `ℓ¹` exponential. -/
private lemma exists_corner_norm_eq (z ρ : ℝ) (p : ℝ × Vec2 × Vec2) :
    ∃ b : (Bool × Bool) × (Bool × Bool),
      ‖Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 (cornerK ρ b.1) (ofRealVec2 p.2.1) -
        Complex.I * cdot2 (cornerK ρ b.2) (ofRealVec2 p.2.2))‖ =
        Real.exp (z * p.1 + ρ * (|p.2.1.1| + |p.2.1.2| + (|p.2.2.1| + |p.2.2.2|))) := by
  obtain ⟨b1, h1⟩ := exists_cornerSign_abs (-p.2.1.1)
  obtain ⟨b2, h2⟩ := exists_cornerSign_abs (-p.2.1.2)
  obtain ⟨b3, h3⟩ := exists_cornerSign_abs p.2.2.1
  obtain ⟨b4, h4⟩ := exists_cornerSign_abs p.2.2.2
  rw [abs_neg] at h1 h2
  refine ⟨((b1, b2), (b3, b4)), ?_⟩
  rw [Complex.norm_exp, ← h1, ← h2, ← h3, ← h4]
  congr 1
  unfold cdot2 cornerK ofRealVec2
  simp only [Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, one_mul, mul_one, sub_zero, add_zero, zero_sub, zero_add]
  ring

private lemma subWeight_le_exp {z r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (p : ℝ × Vec2 × Vec2) :
    subWeight z r p ≤ max 1 (2 / (ρ - r)) *
      Real.exp (z * p.1 + ρ * (|p.2.1.1| + |p.2.1.2| + (|p.2.2.1| + |p.2.2.2|))) := by
  have hgap : 0 < ρ - r := sub_pos.mpr hrρ
  set x : ℝ := norm2 p.2.1 + norm2 p.2.2
  have hx : 0 ≤ x := add_nonneg (norm2_nonneg_join _) (norm2_nonneg_join _)
  have hxl : x ≤ |p.2.1.1| + |p.2.1.2| + (|p.2.2.1| + |p.2.2.2|) :=
    add_le_add (norm2_le_l1_join _) (norm2_le_l1_join _)
  have hlin : 1 + 2 * x ≤ max 1 (2 / (ρ - r)) * Real.exp ((ρ - r) * x) := by
    have h1 : 2 * x ≤ max 1 (2 / (ρ - r)) * ((ρ - r) * x) := by
      calc 2 * x = 2 / (ρ - r) * ((ρ - r) * x) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    calc 1 + 2 * x ≤ max 1 (2 / (ρ - r)) * ((ρ - r) * x + 1) := by
          linarith [le_max_left 1 (2 / (ρ - r))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  calc subWeight z r p = (1 + 2 * x) * Real.exp (z * p.1 + r * x) := by
        unfold subWeight; dsimp only [x]; ring_nf
    _ ≤ (max 1 (2 / (ρ - r)) * Real.exp ((ρ - r) * x)) * Real.exp (z * p.1 + r * x) :=
        mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
    _ = max 1 (2 / (ρ - r)) * Real.exp (z * p.1 + ρ * x) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left hxl (hr.trans hrρ.le)])) (by positivity)

private lemma cT_measurable_join (S : LSZDoubleSystem) :
    Measurable (fun x : (Vec2 × (ℝ × ℝ)) × (ℝ × Vec2 × Vec2) =>
      S.fixedDisk.c_T x.2.1 x.1.1 x.1.2.1 x.2.2.1 x.1.2.2 x.2.2.2) :=
  (fixedDiskCT_measurable S.fourCurrent).comp
    (show Measurable (fun x : (Vec2 × (ℝ × ℝ)) × (ℝ × Vec2 × Vec2) =>
      (x.2.1, x.1.1, x.1.2.1, x.2.2.1, x.1.2.2, x.2.2.2)) by fun_prop)

private lemma norm_sub_threshold_lt (S : LSZDoubleSystem) {z r : ℝ} (hz2m : z < 2 * S.m)
    (hz : 2 * S.m - z < r) : ‖(z : ℂ) - (2 * S.m : ℂ)‖ < r := by
  have hsub : (z : ℂ) - (2 * S.m : ℂ) = ((z - 2 * S.m : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
  linarith

/-- Weighted joint integrability of `c_T` on `ball2 rP × (ℝ × Vec2 × Vec2)` at every `(u, v)`,
from the absolute integrability clause of `S.hradius` at the sixteen imaginary corner momenta. -/
private lemma subWeight_cT_integrable (S : LSZDoubleSystem) {z r₁ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₁_le : r₁ ≤ S.r₀ / 4) (hz2m : z < 2 * S.m) (hz : 2 * S.m - z < S.r₀) (u v : ℝ) :
    Integrable (fun x : Vec2 × (ℝ × Vec2 × Vec2) =>
      subWeight z r₁ x.2 * ‖S.fixedDisk.c_T x.2.1 x.1 u x.2.2.1 v x.2.2.2‖)
      ((volume.restrict (ball2 S.fixedDisk.rP)).prod volume) := by
  have hr₀ := S.hr₀
  have hρ0 : (0 : ℝ) ≤ S.r₀ / 3 := by positivity
  have hz_re : (z : ℂ).re < 2 * S.fixedDisk.m := by simpa using hz2m
  have hk := imNorm2_cornerK_lt hρ0 (mul_div_cancel₀ S.r₀ (three_ne_zero)) hr₀
  have hint := fun b : (Bool × Bool) × (Bool × Bool) =>
    (S.hradius.2.2.2.2.2.2 (z : ℂ) u v (cornerK (S.r₀ / 3) b.1) (cornerK (S.r₀ / 3) b.2)
      (norm_sub_threshold_lt S hz2m hz) hz_re (hk b.1) (hk b.2)).1.norm
  have hsum := (integrable_finsetSum Finset.univ fun b _ => hint b).const_mul
    (max 1 (2 / (S.r₀ / 3 - r₁)))
  refine hsum.mono' ?_ (ae_of_all _ fun x => ?_)
  · have hc : Measurable (fun x : Vec2 × (ℝ × Vec2 × Vec2) =>
        S.fixedDisk.c_T x.2.1 x.1 u x.2.2.1 v x.2.2.2) :=
      (cT_measurable_join S).comp
        (show Measurable (fun x : Vec2 × (ℝ × Vec2 × Vec2) => ((x.1, (u, v)), x.2)) by fun_prop)
    exact (((subWeight_continuous z r₁).measurable.comp measurable_snd).mul hc.norm).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (subWeight_nonneg _ _ _) (norm_nonneg _))]
    obtain ⟨b, hb⟩ := exists_corner_norm_eq z (S.r₀ / 3) x.2
    have h1 := subWeight_le_exp (z := z) hr₁ (show r₁ < S.r₀ / 3 by linarith) x.2
    rw [← hb] at h1
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
    rw [mul_assoc, ← norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.single_le_sum (f := fun b : (Bool × Bool) × (Bool × Bool) =>
      ‖Complex.exp ((z : ℂ) * (x.2.1 : ℂ) + Complex.I * cdot2 (cornerK (S.r₀ / 3) b.1) (ofRealVec2 x.2.2.1) -
        Complex.I * cdot2 (cornerK (S.r₀ / 3) b.2) (ofRealVec2 x.2.2.2)) *
        S.fixedDisk.c_T x.2.1 x.1 u x.2.2.1 v x.2.2.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)

/-- Weighted `L¹` mass of `c_T` at fixed `(P, u, v)`. -/
private noncomputable def subMass (S : LSZDoubleSystem) (z r : ℝ) (q : Vec2 × (ℝ × ℝ)) : ENNReal :=
  ∫⁻ p : ℝ × Vec2 × Vec2,
    ENNReal.ofReal (subWeight z r p * ‖S.fixedDisk.c_T p.1 q.1 q.2.1 p.2.1 q.2.2 p.2.2‖)

private lemma subMass_measurable (S : LSZDoubleSystem) (z r : ℝ) : Measurable (subMass S z r) := by
  have h : Measurable (fun x : (Vec2 × (ℝ × ℝ)) × (ℝ × Vec2 × Vec2) =>
      ENNReal.ofReal (subWeight z r x.2 *
        ‖S.fixedDisk.c_T x.2.1 x.1.1 x.1.2.1 x.2.2.1 x.1.2.2 x.2.2.2‖)) :=
    (((subWeight_continuous z r).measurable.comp measurable_snd).mul
      (cT_measurable_join S).norm).ennreal_ofReal
  exact h.lintegral_prod_right'

open scoped Classical in
/-- The Euclidean transform `S.JDens`, set to `0` where the weighted `L¹` mass is infinite. -/
private noncomputable def JClean (S : LSZDoubleSystem) (r : ℝ) (z : ℂ) (P : Vec2) (u v : ℝ)
    (k k' : CVec2) : ℂ :=
  if subMass S z.re r (P, (u, v)) ≠ ⊤ then S.JDens z P u v k k' else 0

private lemma subMass_ae_ne_top (S : LSZDoubleSystem) {z r₁ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₁_le : r₁ ≤ S.r₀ / 4) (hz2m : z < 2 * S.m) (hz : 2 * S.m - z < S.r₀) (uv : ℝ × ℝ) :
    ∀ᵐ P : Vec2 ∂(volume.restrict (ball2 S.fixedDisk.rP)), subMass S z r₁ (P, uv) ≠ ⊤ := by
  filter_upwards [(subWeight_cT_integrable S hr₁ hr₁_le hz2m hz uv.1 uv.2).prod_right_ae] with P hP
  have h := hP.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p =>
    mul_nonneg (subWeight_nonneg _ _ _) (norm_nonneg _))] at h
  exact h.ne

private lemma JClean_eq_ae (S : LSZDoubleSystem) {z r₁ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₁_le : r₁ ≤ S.r₀ / 4) (hz2m : z < 2 * S.m) (hz : 2 * S.m - z < S.r₀) (u v : ℝ) :
    ∀ᵐ P : Vec2 ∂(volume.restrict (ball2 S.fixedDisk.rP)), ∀ k k' : CVec2,
      JClean S r₁ (z : ℂ) P u v k k' = S.JDens (z : ℂ) P u v k k' := by
  filter_upwards [subMass_ae_ne_top S hr₁ hr₁_le hz2m hz (u, v)] with P hP k k'
  unfold JClean
  rw [Complex.ofReal_re, ite_eq_left hP]

/-- For a.e. `P`, the gated and ungated transforms have the same LSZ density at all `(k, k')`. -/
private lemma ADensity_JClean_ae (S : LSZDoubleSystem) {z r₁ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₁_le : r₁ ≤ S.r₀ / 4) (hz2m : z < 2 * S.m) (hz : 2 * S.m - z < S.r₀) :
    ∀ᵐ P : Vec2, P ∈ ball2 S.fixedDisk.rP → ∀ k k' : CVec2,
      lszDoubleADensity S.m S.s S.s' (JClean S r₁) (z : ℂ) P k k' =
        lszDoubleADensity S.m S.s S.s' S.JDens (z : ℂ) P k k' := by
  have hball := measurableSet_ball2_join S.fixedDisk.rP
  let E : Set (Vec2 × (ℝ × ℝ)) :=
    (ball2 S.fixedDisk.rP ×ˢ (Set.univ : Set (ℝ × ℝ))) ∩ (subMass S z r₁) ⁻¹' {⊤}
  have hE : MeasurableSet E :=
    (hball.prod MeasurableSet.univ).inter (subMass_measurable S z r₁ (measurableSet_singleton ⊤))
  have hsec : ∀ uv : ℝ × ℝ, volume { P : Vec2 | (P, uv) ∈ E } = 0 := fun uv => by
    have h := (ae_restrict_iff' hball).1 (subMass_ae_ne_top S hr₁ hr₁_le hz2m hz uv)
    refine measure_mono_null (fun P hP => ?_) (ae_iff.1 h)
    exact fun hc => hc hP.1.1 hP.2
  have hton := sec6_tonelli_null_sections S.fixedDisk.rP E hE Set.inter_subset_left hsec
  filter_upwards [(ae_restrict_iff' hball).1 hton] with P hP hPb k k'
  have huv : ∀ᵐ uv : ℝ × ℝ, (P, uv) ∉ E := by
    rw [ae_iff]; simpa only [not_not] using hP hPb
  unfold lszDoubleADensity
  refine integral_congr_ae (huv.mono fun uv h => ?_)
  have hne : subMass S z r₁ (P, uv) ≠ ⊤ := fun hc => h ⟨⟨hPb, Set.mem_univ _⟩, hc⟩
  dsimp only
  congr 1
  unfold JClean
  rw [Complex.ofReal_re, ite_eq_left hne]

private lemma JDens_measurable_join (S : LSZDoubleSystem) (z : ℂ) :
    Measurable (fun q : Vec2 × ℝ × ℝ × CVec2 × CVec2 =>
      S.JDens z q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  unfold LSZDoubleSystem.JDens FixedDiskSystem.JVal
  have hph : Measurable (fun x : (Vec2 × ℝ × ℝ × CVec2 × CVec2) × (ℝ × Vec2 × Vec2) =>
      Complex.exp (z * (x.2.1 : ℂ) + Complex.I * cdot2 x.1.2.2.2.1 (ofRealVec2 x.2.2.1) -
        Complex.I * cdot2 x.1.2.2.2.2 (ofRealVec2 x.2.2.2))) := by
    unfold cdot2 ofRealVec2; fun_prop
  have hc : Measurable (fun x : (Vec2 × ℝ × ℝ × CVec2 × CVec2) × (ℝ × Vec2 × Vec2) =>
      S.fixedDisk.c_T x.2.1 x.1.1 x.1.2.1 x.2.2.1 x.1.2.2.1 x.2.2.2) :=
    (cT_measurable_join S).comp
      (show Measurable (fun x : (Vec2 × ℝ × ℝ × CVec2 × CVec2) × (ℝ × Vec2 × Vec2) =>
        ((x.1.1, (x.1.2.1, x.1.2.2.1)), x.2)) by fun_prop)
  exact (hph.mul hc).stronglyMeasurable.integral_prod_right'.measurable

private lemma JClean_measurable (S : LSZDoubleSystem) (r : ℝ) (z : ℂ) :
    Measurable (fun q : Vec2 × ℝ × ℝ × CVec2 × CVec2 =>
      JClean S r z q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  have hmass : Measurable (fun q : Vec2 × ℝ × ℝ × CVec2 × CVec2 =>
      subMass S z.re r (q.1, (q.2.1, q.2.2.1))) :=
    (subMass_measurable S z.re r).comp (by fun_prop)
  unfold JClean
  exact Measurable.ite (hmass (measurableSet_singleton ⊤).compl) (JDens_measurable_join S z)
    measurable_const

/-! #### Holomorphy of the gated transform in the relative momenta -/

private noncomputable def momentumPhaseCLM (p : Vec2 × Vec2) : (CVec2 × CVec2) →L[ℂ] ℂ :=
  ((Complex.I * (p.1.1 : ℂ)) • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))) +
  ((Complex.I * (p.1.2 : ℂ)) • ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))) -
  ((Complex.I * (p.2.1 : ℂ)) • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2))) -
  ((Complex.I * (p.2.2 : ℂ)) • ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2)))

private lemma momentumPhaseCLM_apply (p : Vec2 × Vec2) (w : CVec2 × CVec2) :
    momentumPhaseCLM p w =
      Complex.I * cdot2 w.1 (ofRealVec2 p.1) - Complex.I * cdot2 w.2 (ofRealVec2 p.2) := by
  change (Complex.I * (p.1.1 : ℂ)) * w.1.1 + (Complex.I * (p.1.2 : ℂ)) * w.1.2 -
      (Complex.I * (p.2.1 : ℂ)) * w.2.1 - (Complex.I * (p.2.2 : ℂ)) * w.2.2 = _
  unfold cdot2 ofRealVec2; ring

private lemma norm_momentumPhaseCLM_le (p : Vec2 × Vec2) :
    ‖momentumPhaseCLM p‖ ≤ 2 * norm2 p.1 + 2 * norm2 p.2 := by
  have h1 := abs_le_norm2_join p.1
  have h2 := abs_le_norm2_join p.2
  have hnn1 := norm2_nonneg_join p.1
  have hnn2 := norm2_nonneg_join p.2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have hw11 : ‖w.1.1‖ ≤ ‖w‖ := (norm_fst_le w.1).trans (norm_fst_le w)
  have hw12 : ‖w.1.2‖ ≤ ‖w‖ := (norm_snd_le w.1).trans (norm_fst_le w)
  have hw21 : ‖w.2.1‖ ≤ ‖w‖ := (norm_fst_le w.2).trans (norm_snd_le w)
  have hw22 : ‖w.2.2‖ ≤ ‖w‖ := (norm_snd_le w.2).trans (norm_snd_le w)
  have hterm : ∀ (a : ℝ) (c : ℂ) (n : ℝ), |a| ≤ n → ‖c‖ ≤ ‖w‖ →
      ‖Complex.I * (a : ℂ) * c‖ ≤ n * ‖w‖ := fun a c n ha hc => by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ha hc (norm_nonneg _) ((abs_nonneg a).trans ha)
  have t1 := hterm p.1.1 w.1.1 _ h1.1 hw11
  have t2 := hterm p.1.2 w.1.2 _ h1.2 hw12
  have t3 := hterm p.2.1 w.2.1 _ h2.1 hw21
  have t4 := hterm p.2.2 w.2.2 _ h2.2 hw22
  change ‖Complex.I * (p.1.1 : ℂ) * w.1.1 + Complex.I * (p.1.2 : ℂ) * w.1.2 -
      Complex.I * (p.2.1 : ℂ) * w.2.1 - Complex.I * (p.2.2 : ℂ) * w.2.2‖ ≤ _
  have h := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)
  linarith

private lemma neg_im_dot_le (k : CVec2) (y : Vec2) :
    |k.1.im * y.1 + k.2.im * y.2| ≤ imNorm2 k * norm2 y := by
  unfold imNorm2 norm2 normSq2 dot2
  rw [← Real.sqrt_mul (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (k.1.im * y.2 - k.2.im * y.1)])

private lemma phase_mul_le_subWeight {z r : ℝ} {w : CVec2 × CVec2} (hk : imNorm2 w.1 < r)
    (hk' : imNorm2 w.2 < r) (p : ℝ × Vec2 × Vec2) (c : ℂ) :
    ‖Complex.exp (momentumPhaseCLM p.2 w) * (Complex.exp ((z : ℂ) * (p.1 : ℂ)) * c)‖ ≤
        subWeight z r p * ‖c‖ ∧
      ‖momentumPhaseCLM p.2‖ *
        ‖Complex.exp (momentumPhaseCLM p.2 w) * (Complex.exp ((z : ℂ) * (p.1 : ℂ)) * c)‖ ≤
        subWeight z r p * ‖c‖ := by
  have hn1 := norm2_nonneg_join p.2.1
  have hn2 := norm2_nonneg_join p.2.2
  have hexp : ‖Complex.exp (momentumPhaseCLM p.2 w) * (Complex.exp ((z : ℂ) * (p.1 : ℂ)) * c)‖ ≤
      Real.exp (z * p.1 + r * (norm2 p.2.1 + norm2 p.2.2)) * ‖c‖ := by
    rw [← mul_assoc, ← Complex.exp_add, norm_mul, Complex.norm_exp, momentumPhaseCLM_apply]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hre : (Complex.I * cdot2 w.1 (ofRealVec2 p.2.1) - Complex.I * cdot2 w.2 (ofRealVec2 p.2.2) +
        (z : ℂ) * (p.1 : ℂ)).re = -(w.1.1.im * p.2.1.1 + w.1.2.im * p.2.1.2) +
          (w.2.1.im * p.2.2.1 + w.2.2.im * p.2.2.2) + z * p.1 := by
      unfold cdot2 ofRealVec2
      simp only [Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, one_mul, sub_zero, zero_sub]
      ring
    rw [hre]
    have h1 := (abs_le.mp ((neg_im_dot_le w.1 p.2.1).trans (mul_le_mul_of_nonneg_right hk.le hn1))).1
    have h2 := (abs_le.mp ((neg_im_dot_le w.2 p.2.2).trans (mul_le_mul_of_nonneg_right hk'.le hn2))).2
    linarith
  have hE := (Real.exp_pos (z * p.1 + r * (norm2 p.2.1 + norm2 p.2.2))).le
  unfold subWeight
  constructor
  · refine hexp.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_mul_of_one_le_left hE (by linarith)
  · rw [mul_assoc]
    exact mul_le_mul ((norm_momentumPhaseCLM_le p.2).trans (by linarith)) hexp (norm_nonneg _)
      (by positivity)

private lemma differentiableOn_integral_cexp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {U : Set W} (hU : IsOpen U)
    (L : α → W →L[ℂ] ℂ) (f : α → ℂ) (M : α → ℝ)
    (hL_meas : ∀ w : W, AEStronglyMeasurable (fun p => L p w) μ)
    (hL_op : AEStronglyMeasurable L μ) (hf : AEStronglyMeasurable f μ) (hM : Integrable M μ)
    (hbound : ∀ w ∈ U, ∀ p : α, ‖Complex.exp (L p w) * f p‖ ≤ M p)
    (hbound' : ∀ w ∈ U, ∀ p : α, ‖L p‖ * ‖Complex.exp (L p w) * f p‖ ≤ M p) :
    DifferentiableOn ℂ (fun w : W => ∫ p, Complex.exp (L p w) * f p ∂μ) U := by
  intro w₀ hw₀
  let G : W → α → ℂ := fun w p => Complex.exp (L p w) * f p
  let G' : W → α → W →L[ℂ] ℂ := fun w p => (Complex.exp (L p w) * f p) • L p
  have hG : ∀ w : W, AEStronglyMeasurable (G w) μ := fun w =>
    (Complex.continuous_exp.comp_aestronglyMeasurable (hL_meas w)).mul hf
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := G) (F' := G') (hU.mem_nhds hw₀)
    (Eventually.of_forall hG) (hM.mono' (hG w₀) (Eventually.of_forall (hbound w₀ hw₀)))
    ((hG w₀).smul hL_op) (bound := M)
    (Eventually.of_forall fun p w hw => by
      dsimp only [G']
      rw [norm_smul, mul_comm]
      exact hbound' w hw p)
    hM
    (Eventually.of_forall fun p w _ => by
      have h3 : HasFDerivAt (fun w => G w p) (f p • Complex.exp (L p w) • L p) w :=
        ((Complex.hasDerivAt_exp (L p w)).comp_hasFDerivAt w (L p).hasFDerivAt).mul_const (f p)
      refine h3.congr_fderiv ?_
      dsimp only [G']
      rw [smul_smul, mul_comm (f p)])).differentiableAt.differentiableWithinAt

private lemma separateHolo4_of_joint (f : CVec2 × CVec2 → ℂ) (r : ℝ)
    (hf : DifferentiableOn ℂ f { w : CVec2 × CVec2 | imNorm2 w.1 < r ∧ imNorm2 w.2 < r }) :
    SeparateHolo4 r (fun k k' => f (k, k')) := by
  have hmem : ∀ k k' : CVec2, cnorm2 k < r ∧ cnorm2 k' < r →
      (k, k') ∈ { w : CVec2 × CVec2 | imNorm2 w.1 < r ∧ imNorm2 w.2 < r } := fun k k' h =>
    ⟨(imNorm2_le_cnorm2_join k).trans_lt h.1, (imNorm2_le_cnorm2_join k').trans_lt h.2⟩
  refine ⟨fun k2 k1' k2' => ?_, fun k1 k1' k2' => ?_, fun k1 k2 k2' => ?_, fun k1 k2 k1' => ?_⟩
  · exact hf.comp (g := f) (f := fun ζ : ℂ => ((ζ, k2), (k1', k2'))) (by fun_prop) fun ζ hζ => hmem _ _ hζ
  · exact hf.comp (g := f) (f := fun ζ : ℂ => ((k1, ζ), (k1', k2'))) (by fun_prop) fun ζ hζ => hmem _ _ hζ
  · exact hf.comp (g := f) (f := fun ζ : ℂ => ((k1, k2), (ζ, k2'))) (by fun_prop) fun ζ hζ => hmem _ _ hζ
  · exact hf.comp (g := f) (f := fun ζ : ℂ => ((k1, k2), (k1', ζ))) (by fun_prop) fun ζ hζ => hmem _ _ hζ

private lemma JClean_holo (S : LSZDoubleSystem) (r z : ℝ) (P : Vec2) (u v : ℝ) :
    SeparateHolo4 r (fun k k' => JClean S r (z : ℂ) P u v k k') := by
  refine separateHolo4_of_joint (fun w => JClean S r (z : ℂ) P u v w.1 w.2) r ?_
  by_cases hgood : subMass S z r (P, (u, v)) ≠ ⊤
  · have hcont : Continuous imNorm2 := by unfold imNorm2 norm2 normSq2 dot2; fun_prop
    have hU : IsOpen { w : CVec2 × CVec2 | imNorm2 w.1 < r ∧ imNorm2 w.2 < r } :=
      (isOpen_lt (hcont.comp continuous_fst) continuous_const).inter
        (isOpen_lt (hcont.comp continuous_snd) continuous_const)
    have hL : Continuous (fun p : ℝ × Vec2 × Vec2 => momentumPhaseCLM p.2) := by
      unfold momentumPhaseCLM; fun_prop
    have hc : Measurable (fun p : ℝ × Vec2 × Vec2 => S.fixedDisk.c_T p.1 P u p.2.1 v p.2.2) :=
      (cT_measurable_join S).comp
        (show Measurable (fun p : ℝ × Vec2 × Vec2 => ((P, (u, v)), p)) by fun_prop)
    have hM : Integrable (fun p : ℝ × Vec2 × Vec2 =>
        subWeight z r p * ‖S.fixedDisk.c_T p.1 P u p.2.1 v p.2.2‖) volume :=
      ⟨((subWeight_continuous z r).measurable.mul hc.norm).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p =>
          mul_nonneg (subWeight_nonneg _ _ _) (norm_nonneg _))]
        exact lt_top_iff_ne_top.mpr hgood⟩
    have hdiff := differentiableOn_integral_cexp hU (fun p : ℝ × Vec2 × Vec2 => momentumPhaseCLM p.2)
      (fun p => Complex.exp ((z : ℂ) * (p.1 : ℂ)) * S.fixedDisk.c_T p.1 P u p.2.1 v p.2.2) _
      (fun w => ((ContinuousLinearMap.apply ℂ ℂ w).continuous.comp hL).aestronglyMeasurable)
      hL.aestronglyMeasurable
      ((by fun_prop : Measurable fun p : ℝ × Vec2 × Vec2 =>
        Complex.exp ((z : ℂ) * (p.1 : ℂ))).mul hc).aestronglyMeasurable hM
      (fun w hw p => (phase_mul_le_subWeight hw.1 hw.2 p _).1)
      (fun w hw p => (phase_mul_le_subWeight hw.1 hw.2 p _).2)
    refine hdiff.congr fun w _ => ?_
    unfold JClean LSZDoubleSystem.JDens FixedDiskSystem.JVal
    rw [Complex.ofReal_re, ite_eq_left hgood]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [momentumPhaseCLM_apply, ← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  · refine (differentiableOn_const (0 : ℂ)).congr fun w _ => ?_
    unfold JClean
    rw [Complex.ofReal_re, ite_eq_right hgood]

/-! #### Identification with the iterated Euclidean transform near `P = 0` -/

private lemma integrable_exp_neg_abs_join {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Real.exp (-c * |t|)) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic hc 0).congr_fun (fun t ht => ?_) measurableSet_Iic
    dsimp only; rw [abs_of_nonpos ht]; congr 1; ring
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only; rw [abs_of_pos ht]

private lemma integrable_exp_neg_l1_join {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (-c * (|u.1.1| + |u.1.2.1| + |u.1.2.2|)) *
        (Real.exp (-c * (|u.2.1.1| + |u.2.1.2.1| + |u.2.1.2.2|)) *
          Real.exp (-c * (|u.2.2.1| + |u.2.2.2.1| + |u.2.2.2.2|)))) volume := by
  have h1 := integrable_exp_neg_abs_join hc
  have h3 : Integrable (fun v : Vec3 => Real.exp (-c * (|v.1| + |v.2.1| + |v.2.2|))) volume := by
    refine (h1.mul_prod (h1.mul_prod h1)).congr (ae_of_all _ fun v => ?_)
    dsimp only
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  exact h3.mul_prod (h3.mul_prod h3)

private lemma abs_sum_le_norm3_join (v : Vec3) : |v.1| + |v.2.1| + |v.2.2| ≤ 3 * norm3 v := by
  have h : ∀ a : ℝ, a ^ 2 ≤ normSq3 v → |a| ≤ norm3 v := fun a ha => Real.abs_le_sqrt ha
  have h1 := h v.1 (by unfold normSq3 dot3; nlinarith [sq_nonneg v.2.1, sq_nonneg v.2.2])
  have h2 := h v.2.1 (by unfold normSq3 dot3; nlinarith [sq_nonneg v.1, sq_nonneg v.2.2])
  have h3 := h v.2.2 (by unfold normSq3 dot3; nlinarith [sq_nonneg v.1, sq_nonneg v.2.1])
  linarith

private lemma l1_le_nine_fourDiam_join (u : Vec3 × Vec3 × Vec3) :
    (|u.1.1| + |u.1.2.1| + |u.1.2.2|) + (|u.2.1.1| + |u.2.1.2.1| + |u.2.1.2.2|) +
      (|u.2.2.1| + |u.2.2.2.1| + |u.2.2.2.2|) ≤ 9 * fourDiam (fourVec0 u) := by
  have hd0 : ∀ v : Vec3, dist3 v (0, 0, 0) = norm3 v := fun v => by
    unfold dist3 sub3; simp only [sub_zero]
  have d1 : norm3 u.1 ≤ fourDiam (fourVec0 u) := by
    rw [← hd0]; unfold fourDiam fourVec0
    exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have d2 : norm3 u.2.1 ≤ fourDiam (fourVec0 u) := by
    rw [← hd0]; unfold fourDiam fourVec0
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have d3 : norm3 u.2.2 ≤ fourDiam (fourVec0 u) := by
    rw [← hd0]; unfold fourDiam fourVec0
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  linarith [abs_sum_le_norm3_join u.1, abs_sum_le_norm3_join u.2.1, abs_sum_le_norm3_join u.2.2]

private lemma one_add_sq_mul_exp_le_join {η d : ℝ} (hη : 0 < η) (hd : 0 ≤ d) :
    (1 + d) ^ 2 * Real.exp (-η * d) ≤ (1 + 4 / η) ^ 2 * Real.exp (-(η / 2) * d) := by
  have h2 : 1 + d ≤ (1 + 4 / η) * Real.exp ((η / 4) * d) := by
    have h1 := Real.add_one_le_exp ((η / 4) * d)
    have h3 : (4 / η) * ((η / 4) * d) = d := by field_simp
    have h4 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + 4 / η by positivity)
    have h5 : (0 : ℝ) ≤ (η / 4) * d := by positivity
    have h6 : (0 : ℝ) ≤ 4 / η := by positivity
    nlinarith
  calc (1 + d) ^ 2 * Real.exp (-η * d)
      ≤ ((1 + 4 / η) * Real.exp ((η / 4) * d)) ^ 2 * Real.exp (-η * d) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h2 2) (Real.exp_pos _).le
    _ = _ := by
        rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; push_cast; ring

private lemma continuousAt_subthresholdMomentaP (m z : ℝ) (e : Vec2) (hz0 : 0 < z) (i : Fin 4) :
    ContinuousAt (fun P : Vec2 => subthresholdMomentaP m z P e i) (0, 0) := by
  have hw : ContinuousAt (fun P : Vec2 => Real.sqrt (z ^ 2 - normSq2 P)) (0, 0) := by
    unfold normSq2 dot2; fun_prop
  have hw0 : Real.sqrt (z ^ 2 - normSq2 (0, 0)) = z := by
    unfold normSq2 dot2; simp [Real.sqrt_sq hz0.le]
  have hκ : ContinuousAt
      (fun P : Vec2 => Real.sqrt (m ^ 2 - (Real.sqrt (z ^ 2 - normSq2 P)) ^ 2 / 4)) (0, 0) := by
    unfold normSq2 dot2; fun_prop
  have hc : ContinuousAt (fun P : Vec2 =>
      dot2 P e / (Real.sqrt (z ^ 2 - normSq2 P) * (z + Real.sqrt (z ^ 2 - normSq2 P)))) (0, 0) := by
    refine ContinuousAt.div (by unfold dot2; fun_prop) (hw.mul (continuousAt_const.add hw)) ?_
    rw [hw0]; positivity
  have hv1 := hκ.mul (continuousAt_const (y := e.1).add (hc.mul continuousAt_fst))
  have hv2 := hκ.mul (continuousAt_const (y := e.2).add (hc.mul continuousAt_snd))
  fin_cases i
  · exact continuousAt_const.prodMk (hv1.neg.prodMk hv2.neg)
  · exact continuousAt_const.prodMk (hv1.prodMk hv2)
  · exact continuousAt_const.prodMk (hv1.prodMk hv2)
  · exact continuousAt_const.prodMk (hv1.neg.prodMk hv2.neg)

private lemma subthresholdMomentaP_zero (m z : ℝ) (e : Vec2) (hz0 : 0 < z) :
    subthresholdMomentaP m z (0, 0) e = subthresholdMomenta m z e := by
  funext i
  fin_cases i <;>
    simp [subthresholdMomentaP, subthresholdMomenta, subthresholdKappa, normSq2, dot2,
      Real.sqrt_sq hz0.le]

private lemma norm_le_norm2_join (P : Vec2) : ‖P‖ ≤ norm2 P := by
  rw [Prod.norm_def]
  exact max_le (abs_le_norm2_join P).1 (abs_le_norm2_join P).2

/-- Absolute integrability of the exponentially weighted density at the boosted subthreshold
four-momenta `subthresholdMomentaP m z P e`, uniformly for `P` in a small ball. -/
private lemma boosted_weighted_density_integrable
    (m M_src C_U : ℝ) (hm : 0 < m) (hM : 2 * m < M_src) (hCU : 0 < C_U)
    (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ) (hUj_meas : AEStronglyMeasurable Uj_dens volume)
    (hUj_decay : ∀ (u : Vec3 × Vec3 × Vec3) (v : Vec3), normSq3 v = 1 →
      let x := fourVec0 u
      let g := projGaps v x
      |Uj_dens u| ≤ C_U * (1 + fourDiam x) ^ 2 *
        Real.exp (-M_src * (g.1 + g.2.2) - 2 * m * g.2.1))
    (z : ℝ) (e : Vec2) (hz0 : 0 < z) (hz2m : z < 2 * m) (he : onUnitCircle e) :
    ∃ r : ℝ, 0 < r ∧ ∀ P ∈ ball2 r,
      Integrable (fun u : Vec3 × Vec3 × Vec3 =>
        Real.exp (dot3 (subthresholdMomentaP m z P e 0) u.1 +
          dot3 (subthresholdMomentaP m z P e 1) u.2.1 +
          dot3 (subthresholdMomentaP m z P e 2) u.2.2) * Uj_dens u) volume := by
  obtain ⟨δ, η, hδ, hη, hmargin⟩ := (sec3_strict_diameter_margin m M_src z e hm hM hz0 hz2m he).2
  have hnorm3 : Continuous (fun v : Vec3 => norm3 v) := by unfold norm3 normSq3 dot3; fun_prop
  have hdist : ∀ i : Fin 4, ∀ᶠ P : Vec2 in 𝓝 (0, 0),
      dist3 (subthresholdMomentaP m z P e i) (subthresholdMomenta m z e i) < δ := fun i => by
    have hsub : Continuous (fun v : Vec3 => dist3 v (subthresholdMomenta m z e i)) := by
      unfold dist3; exact hnorm3.comp (by unfold sub3; fun_prop)
    refine (hsub.continuousAt.comp (continuousAt_subthresholdMomentaP m z e hz0 i)).eventually
      (Iio_mem_nhds ?_)
    dsimp only [Function.comp_apply]
    rw [subthresholdMomentaP_zero m z e hz0]
    unfold dist3 norm3 normSq3 dot3 sub3
    simpa using hδ
  obtain ⟨r, hr, hclose⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr hdist)
  refine ⟨r, hr, fun P hP => ?_⟩
  have hPclose := hclose (y := P) (by
    rw [dist_eq_norm, show ((0, 0) : Vec2) = 0 from rfl, sub_zero]
    exact (norm_le_norm2_join P).trans_lt hP)
  have hsum0 : add3 (add3 (subthresholdMomentaP m z P e 0) (subthresholdMomentaP m z P e 1))
      (add3 (subthresholdMomentaP m z P e 2) (subthresholdMomentaP m z P e 3)) = (0, 0, 0) := by
    simp only [subthresholdMomentaP, add3]
    ext <;> ring
  have hmeas : AEStronglyMeasurable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (subthresholdMomentaP m z P e 0) u.1 +
        dot3 (subthresholdMomentaP m z P e 1) u.2.1 +
        dot3 (subthresholdMomentaP m z P e 2) u.2.2) * Uj_dens u) volume :=
    (by unfold dot3; fun_prop : Continuous (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (subthresholdMomentaP m z P e 0) u.1 +
        dot3 (subthresholdMomentaP m z P e 1) u.2.1 +
        dot3 (subthresholdMomentaP m z P e 2) u.2.2))).aestronglyMeasurable.mul hUj_meas
  refine ((integrable_exp_neg_l1_join (show 0 < η / 18 by positivity)).const_mul
    (C_U * (1 + 4 / η) ^ 2)).mono' hmeas (ae_of_all _ fun u => ?_)
  obtain ⟨v, hv, hineq⟩ := hmargin _ hsum0 hPclose (fourVec0 u)
  have hdec := hUj_decay u v hv
  dsimp only at hdec hineq
  have hsum_eq : ∑ i : Fin 4, dot3 (subthresholdMomentaP m z P e i) (fourVec0 u i) =
      dot3 (subthresholdMomentaP m z P e 0) u.1 + dot3 (subthresholdMomentaP m z P e 1) u.2.1 +
        dot3 (subthresholdMomentaP m z P e 2) u.2.2 := by
    rw [Fin.sum_univ_four]; simp [fourVec0, dot3]
  rw [hsum_eq] at hineq
  have hd : 0 ≤ fourDiam (fourVec0 u) := by
    unfold fourDiam
    exact (Real.sqrt_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hl1 := l1_le_nine_fourDiam_join u
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  set A : ℝ := dot3 (subthresholdMomentaP m z P e 0) u.1 +
    dot3 (subthresholdMomentaP m z P e 1) u.2.1 + dot3 (subthresholdMomentaP m z P e 2) u.2.2
  set d : ℝ := fourDiam (fourVec0 u)
  calc Real.exp A * |Uj_dens u|
      ≤ Real.exp A * (C_U * (1 + d) ^ 2 *
          Real.exp (-M_src * ((projGaps v (fourVec0 u)).1 + (projGaps v (fourVec0 u)).2.2) -
            2 * m * (projGaps v (fourVec0 u)).2.1)) :=
        mul_le_mul_of_nonneg_left hdec (Real.exp_pos _).le
    _ = C_U * ((1 + d) ^ 2 * Real.exp (A +
          (-M_src * ((projGaps v (fourVec0 u)).1 + (projGaps v (fourVec0 u)).2.2) -
            2 * m * (projGaps v (fourVec0 u)).2.1))) := by
        rw [Real.exp_add A]; ring
    _ ≤ C_U * ((1 + d) ^ 2 * Real.exp (-η * d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)) hCU.le
    _ ≤ C_U * ((1 + 4 / η) ^ 2 * Real.exp (-(η / 2) * d)) :=
        mul_le_mul_of_nonneg_left (one_add_sq_mul_exp_le_join hη hd) hCU.le
    _ ≤ _ := by
        rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

/-- Joint integrability of the boosted Euclidean integrand in all nine pair coordinates. -/
private lemma boosted_pair_integrand_integrable {m z : ℝ} {P e : Vec2}
    {Uj_dens : Vec3 × Vec3 × Vec3 → ℝ} (hUj_meas : AEStronglyMeasurable Uj_dens volume)
    (hint : Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (subthresholdMomentaP m z P e 0) u.1 +
        dot3 (subthresholdMomentaP m z P e 1) u.2.1 +
        dot3 (subthresholdMomentaP m z P e 2) u.2.2) * Uj_dens u) volume) :
    Integrable (fun p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) =>
      Complex.exp ((z : ℂ) * (p.1.1 : ℂ) - Complex.I * ((dot2 P p.2.1 : ℝ) : ℂ) +
        Complex.I * cdot2 (boostKSub m z P e) (ofRealVec2 p.2.2.1) -
        Complex.I * cdot2 (boostKSub m z P e) (ofRealVec2 p.2.2.2)) *
        (Uj_dens (pairCoordsDiffFun p) : ℂ)) volume := by
  have hpull := (sec3_pairCoordsDiff_measurePreserving.integrable_comp_of_integrable hint).norm
  refine hpull.mono' ?_ (ae_of_all _ fun p => ?_)
  · have hU := Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hUj_meas.comp_measurePreserving sec3_pairCoordsDiff_measurePreserving)
    have hph : Continuous (fun p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) =>
        Complex.exp ((z : ℂ) * (p.1.1 : ℂ) - Complex.I * ((dot2 P p.2.1 : ℝ) : ℂ) +
          Complex.I * cdot2 (boostKSub m z P e) (ofRealVec2 p.2.2.1) -
          Complex.I * cdot2 (boostKSub m z P e) (ofRealVec2 p.2.2.2))) := by
      unfold dot2 cdot2 ofRealVec2; fun_prop
    refine (hph.aestronglyMeasurable.mul hU).congr (ae_of_all _ fun p => ?_)
    dsimp only [Function.comp_apply, Pi.mul_apply]
    rw [pairCoordsDiffEquiv_apply]
  · refine le_of_eq ?_
    dsimp only [Function.comp_apply]
    rw [pairCoordsDiffEquiv_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    congr 2
    unfold pairCoordsDiffFun pairCoords sub3 subthresholdMomentaP dot3 cdot2 boostKSub ofRealVec2
    simp only [Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_sub]
    ring

/-- Under nine-dimensional absolute integrability, the momentum-first transform of
`fixedDiskCT Uj_dens` agrees with the iterated transform `JSliceEuclidean` for a.e. `(u, v)`. -/
private lemma JVal_eq_JSliceEuclidean_ae {z : ℝ} {P : Vec2} {k k' : CVec2}
    {Uj_dens : Vec3 × Vec3 × Vec3 → ℝ}
    (hint : Integrable (fun p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) =>
      Complex.exp ((z : ℂ) * (p.1.1 : ℂ) - Complex.I * ((dot2 P p.2.1 : ℝ) : ℂ) +
        Complex.I * cdot2 k (ofRealVec2 p.2.2.1) - Complex.I * cdot2 k' (ofRealVec2 p.2.2.2)) *
        (Uj_dens (pairCoordsDiffFun p) : ℂ)) volume) :
    ∀ᵐ uv : ℝ × ℝ,
      (∫ p : ℝ × Vec2 × Vec2,
        Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
          Complex.I * cdot2 k' (ofRealVec2 p.2.2)) *
        fixedDiskCT Uj_dens p.1 P uv.1 p.2.1 uv.2 p.2.2) =
      JSliceEuclidean z P k k' Uj_dens uv.1 uv.2 := by
  set F : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) → ℂ := fun p =>
    Complex.exp ((z : ℂ) * (p.1.1 : ℂ) - Complex.I * ((dot2 P p.2.1 : ℝ) : ℂ) +
      Complex.I * cdot2 k (ofRealVec2 p.2.2.1) - Complex.I * cdot2 k' (ofRealVec2 p.2.2.2)) *
      (Uj_dens (pairCoordsDiffFun p) : ℂ)
  have hF : Integrable (fun a : (ℝ × ℝ) × (ℝ × Vec2 × Vec2 × Vec2) => F (pairReorderEquiv a)) volume :=
    measurePreserving_pairReorderEquiv.integrable_comp_of_integrable hint
  filter_upwards [hF.prod_right_ae] with uv huv
  have hslice : (∫ b : ℝ × Vec2 × Vec2 × Vec2, F (pairReorderEquiv (uv, b))) =
      JSliceEuclidean z P k k' Uj_dens uv.1 uv.2 := by
    unfold JSliceEuclidean
    rw [Measure.volume_eq_prod, integral_prod _ huv]
    refine integral_congr_ae (huv.prod_right_ae.mono fun T hT => ?_)
    dsimp only
    rw [Measure.volume_eq_prod, integral_prod _ hT]
    refine integral_congr_ae (hT.prod_right_ae.mono fun X hX => ?_)
    dsimp only
    rw [Measure.volume_eq_prod, integral_prod _ hX]
    rfl
  have hswap : Integrable (fun b : (ℝ × Vec2 × Vec2) × Vec2 =>
      F (pairReorderEquiv (uv, lszInnerSwapEquiv b))) volume :=
    measurePreserving_lszInnerSwapEquiv.integrable_comp_of_integrable huv
  rw [← hslice, ← measurePreserving_lszInnerSwapEquiv.integral_comp
    lszInnerSwapEquiv.measurableEmbedding (fun b => F (pairReorderEquiv (uv, b)))]
  rw [Measure.volume_eq_prod (ℝ × Vec2 × Vec2) Vec2, integral_prod _ hswap]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only [fixedDiskCT]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add]
  change _ = Complex.exp ((z : ℂ) * (p.1 : ℂ) - Complex.I * ((dot2 P X : ℝ) : ℂ) +
    Complex.I * cdot2 k (ofRealVec2 p.2.1) - Complex.I * cdot2 k' (ofRealVec2 p.2.2)) *
    (Uj_dens (pairCoordsDiffFun ((p.1, uv.1, uv.2), (X, p.2.1, p.2.2))) : ℂ)
  congr 2; ring

/-- Four-point gap decay of `Uj_dens` from the scaling-limit inputs. -/
private lemma Uj_dens_gap_decay (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : FourCurrentTestedField S) (SL : SourceSlabLimit S.source) :
    ∃ C_U : ℝ, 0 < C_U ∧ ∀ (u : Vec3 × Vec3 × Vec3) (v : Vec3), normSq3 v = 1 →
      let x := fourVec0 u
      let g := projGaps v x
      |S.Uj_dens u| ≤ C_U * (1 + fourDiam x) ^ 2 *
        Real.exp (-S.source.M * (g.1 + g.2.2) - 2 * S.m * g.2.1) := by
  obtain ⟨C_U, hCU, hsrc, _⟩ := lem_productgap S.source SL 0
  refine ⟨C_U, hCU, fun u v hv => ?_⟩
  have hμD_ac := (sec4_close_group6_and_7_unified S.pairings S.G S.hG_meas S.hG_nonneg S.hG_even
    S.hG_loc S.μ_D E.M E.hM_pos E.hM_top E.g E.hg_nn E.hg_sym1 E.hg_sym2 E.hg_sym3
    E.hg_step1 E.hg_step2 E.hg_step3 E.hCp E.hp0 E.hp E.hcent_maj E.hG2_weak
    E.D_diff E.hDn_nn E.hhuang25_1 E.hhuang25_2 E.hhuang213 E.hD4_weak).2.1
  have h8 := (sec4_close_group8_from_muD_def S.source.P S.m S.oddMasses S.b S.hb_sm S.hb_supp
    S.μ_D hμD_ac T.φ T.hD_def_mu u).2
  have ha0 : (fun i w => T.φ (fun z => ampKernel S.m S.oddMasses.toList S.b
      (sub3 (fourVec0 u i) z)) w) = S.source.a 0 (fourVec0 u) := by
    funext i w; exact (T.hsource_a0 (fourVec0 u) i w).symm
  dsimp only at h8
  rw [ha0] at h8
  have h2 := hsrc (fourVec0 u) v hv
  rw [S.hsource_m] at h2
  exact h8.le.trans h2

/-- Subthreshold boosted density representation, continuity near `P = 0`, and forward `P = 0`
evaluation derived directly from `LSZDoubleSystem` and the Section 3–4 scaling-limit inputs. -/
theorem sec6_subthreshold_density_of_lszDouble
    (S : LSZDoubleSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (T : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source) :
    ∃ r_z : ℝ, 0 < r_z ∧
      ∀ (z : ℝ), 0 < z → z < 2 * S.m → 2 * S.m - z < r_z →
      ∀ (θ : ℝ), let e := (thetaToUnit θ).1
        ∃ rP_sub : ℝ, 0 < rP_sub ∧
          ContinuousOn (fun P : Vec2 => lszDoubleADensity S.m S.s S.s'
            (fun _ P u v k k' => JSliceEuclidean z P k k' S.fourCurrent.Uj_dens u v)
            (z : ℂ) P (boostKSub S.m z P e) (boostKSub S.m z P e)) (ball2 rP_sub) ∧
          (∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP_sub →
            lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J χ (z : ℂ) (θ : ℂ) (θ : ℂ) =
              ∫ P : Vec2, (χ P : ℂ) * lszDoubleADensity S.m S.s S.s'
                (fun _ P u v k k' => JSliceEuclidean z P k k' S.fourCurrent.Uj_dens u v)
                (z : ℂ) P (boostKSub S.m z P e) (boostKSub S.m z P e)) ∧
          lszDoubleADensity S.m S.s S.s'
            (fun _ P u v k k' => JSliceEuclidean z P k k' S.fourCurrent.Uj_dens u v)
            (z : ℂ) (0, 0) (boostKSub S.m z (0, 0) e) (boostKSub S.m z (0, 0) e) =
            (1 / (16 * ((z / 2 : ℝ) : ℂ) ^ 4)) * (S.fourCurrent.intJ z e : ℂ) := by
  obtain ⟨r_a, hra, hra_le, hsame⟩ := S.hJ_sub_same
  let r₁ : ℝ := min (S.r₀ / 4) r_a
  have hr₁ : 0 < r₁ := lt_min (by linarith [S.hr₀]) hra
  have hr₁_4 : r₁ ≤ S.r₀ / 4 := min_le_left _ _
  have hr₁_a : r₁ ≤ r_a := min_le_right _ _
  have hr₁_r₀ : r₁ ≤ S.r₀ := by linarith [S.hr₀]
  have hr₁_rP : r₁ ≤ S.fixedDisk.rP := hr₁_r₀.trans S.hr₀_le
  have hball := measurableSet_ball2_join S.fixedDisk.rP
  obtain ⟨r_z, rP₁, hrz, hrz_le, hrP₁, hrP₁_le, hagree⟩ :=
    sec6_subthreshold_boost_agreement S.m S.B S.r₀ r₁ S.fixedDisk.rP S.C_J S.c_J S.s S.s'
      S.hm_pos S.hB_gt S.hr₀ hr₁ hr₁_r₀ S.fixedDisk.hrP_pos hr₁_rP S.hCJ S.hcJ S.hs_gt S.hs'_gt
      S.μ_R S.μ_S S.R_J S.ν_J (JClean S r₁)
      S.hR_meas (fun k k' hk hk' P u v => by simpa using (S.hR_props k k' hk hk').1 P u v)
      (fun z hz P u v => S.hR_holo_k z (by simpa using hz) P u v)
      (fun k k' hk hk' z hz u v => (S.hR_props k k' hk hk').2.2 z (by simpa using hz) u v)
      S.hν_meas S.hν_holo_k (fun k k' hk hk' u v => (S.hν_props k k' hk hk').2 u v)
      (fun z _ _ _ => JClean_measurable S r₁ (z : ℂ))
      (fun z _ _ _ P u v => JClean_holo S r₁ z P u v)
      (fun z _ hz2m hz => by
        have hgap : 0 < 2 * S.m - z := sub_pos.mpr hz2m
        have hz₀ : 2 * S.m - z < S.r₀ := hz.trans_le hr₁_r₀
        have hCJ := S.hCJ
        refine ⟨(1 + (2 * S.m - z)⁻¹) * S.C_J, by positivity, fun k k' hk hk' u v => ?_⟩
        obtain ⟨hJi, hJb⟩ := S.hJ_L1_bound z hz2m hz₀ k k' (hk.trans_le hr₁_r₀)
          (hk'.trans_le hr₁_r₀) u v
        have hae := JClean_eq_ae S hr₁.le hr₁_4 hz2m hz₀ u v
        exact ⟨hJi.congr (hae.mono fun P hP => (hP k k').symm),
          (integral_congr_ae (hae.mono fun P hP => by rw [hP k k'])).trans_le hJb⟩)
      (fun z hz0 hz2m hz k k' hk hk' φ M hM hφ_meas hφ_bd hφ_supp => by
        have hz₀ : 2 * S.m - z < S.r₀ := hz.trans_le hr₁_r₀
        refine (hsame z k k' hz0 hz2m (hz.trans_le hr₁_a) (hk.trans_le hr₁_a) (hk'.trans_le hr₁_a)
          φ hφ_meas ⟨M, hφ_bd⟩ fun P hP => hφ_supp P fun h => hP (h.trans_le hr₁_a)).trans ?_
        refine integral_congr_ae ((ADensity_JClean_ae S hr₁.le hr₁_4 hz2m hz₀).mono fun P hP => ?_)
        dsimp only
        by_cases hPb : norm2 P < r₁
        · rw [hP (hPb.trans_le hr₁_rP) k k']; rfl
        · rw [hφ_supp P hPb, zero_mul, zero_mul])
  obtain ⟨C_U, hCU, hdec⟩ := Uj_dens_gap_decay S.fourCurrent E T SL
  have hM : 2 * S.m < S.fourCurrent.source.M := by
    rw [← S.hm_eq, ← S.fourCurrent.hsource_m]; exact S.fourCurrent.source.hM_lower
  have hUj_meas := fourCurrent_Uj_meas S.fourCurrent
  rw [S.hm_eq] at hdec
  refine ⟨r_z, hrz, fun z hz0 hz2m hzr θ => ?_⟩
  intro e
  have he : onUnitCircle e := (thetaToUnit θ).2
  have hz₀ : 2 * S.m - z < S.r₀ := hzr.trans_le (hrz_le.trans hr₁_r₀)
  obtain ⟨r_c, hrc, -, hcont, hval⟩ := sec6_subthreshold_euclidean_density_continuous S.m
    S.fourCurrent.source.M C_U S.s S.s' S.hm_pos hM hCU S.fourCurrent.Uj_dens hUj_meas hdec
    z e hz0 hz2m he
  obtain ⟨r_i, hri, hint⟩ := boosted_weighted_density_integrable S.m
    S.fourCurrent.source.M C_U S.hm_pos hM hCU S.fourCurrent.Uj_dens hUj_meas hdec
    z e hz0 hz2m he
  have hslice : ∀ P ∈ ball2 r_i,
      lszDoubleADensity S.m S.s S.s' S.JDens (z : ℂ) P (boostKSub S.m z P e) (boostKSub S.m z P e) =
      lszDoubleADensity S.m S.s S.s'
        (fun _ P u v k k' => JSliceEuclidean z P k k' S.fourCurrent.Uj_dens u v)
        (z : ℂ) P (boostKSub S.m z P e) (boostKSub S.m z P e) := fun P hP => by
    unfold lszDoubleADensity
    refine integral_congr_ae ((JVal_eq_JSliceEuclidean_ae
      (boosted_pair_integrand_integrable hUj_meas (hint P hP))).mono fun uv huv => ?_)
    dsimp only
    rw [← huv]; rfl
  have hintJ : intJConcrete S.m z e S.fourCurrent.Uj_dens = S.fourCurrent.intJ z e := by
    have hUint := fourCurrent_Uj_integrable S.fourCurrent E T SL z e hz0 (by rw [S.hm_eq]; exact hz2m) he
    rw [← S.hm_eq]
    exact (sec3_intJ_eq_LqUj S.fourCurrent.m z e S.fourCurrent.Uj_dens).trans
      (sec3_iterated_intJ_eq_LqUj S.fourCurrent.m z e S.fourCurrent.Uj_dens hUint).symm
  let rQ : ℝ := min rP₁ (min r_c r_i)
  have hrQ₁ : rQ ≤ rP₁ := min_le_left _ _
  have hrQc : rQ ≤ r_c := (min_le_right _ _).trans (min_le_left _ _)
  have hrQi : rQ ≤ r_i := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨rQ, lt_min hrP₁ (lt_min hrc hri), hcont.mono fun P hP => lt_of_lt_of_le hP hrQc,
    fun χ hχ hχc hχs => ?_, by rw [hval, hintJ]⟩
  rw [hagree z hz0 hz2m hzr θ χ hχ hχc (hχs.trans fun P hP => lt_of_lt_of_le hP hrQ₁)]
  refine integral_congr_ae ((ADensity_JClean_ae S hr₁.le hr₁_4 hz2m hz₀).mono fun P hP => ?_)
  dsimp only
  by_cases hPb : norm2 P < rQ
  · rw [hP (hPb.trans_le (hrQ₁.trans (hrP₁_le.trans hr₁_rP))) _ _,
      ← hslice P (lt_of_lt_of_le hPb hrQi)]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hPb (hχs h), Complex.ofReal_zero, zero_mul, zero_mul]

end IsingNontrivialScattering.Proofs
