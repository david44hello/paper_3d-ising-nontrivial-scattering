-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Support

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Sections 6.3–6.4: Packet Separation, Weight Removal, and Angular Strip Holomorphy -/

/-- Smooth cutoff on a finite-dimensional real normed space: a compactly supported function `φ`
with `tsupport φ` inside an open set `U` has a smooth compactly supported cutoff `g` with
`tsupport g ⊆ U` that is `1` on `tsupport φ`. -/
private lemma sec6_smooth_cutoff_general {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Set E) (hU : IsOpen U) (φ : E → ℝ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ U) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      (∀ x ∈ tsupport φ, g x = 1) ∧ (∀ x, φ x * g x = φ x) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨L, hL, hφL, hLU⟩ := exists_compact_between hφ_supp.isCompact hU hφ_sub
  obtain ⟨g, hg_smooth, -, hg_supp, hg_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) (isOpen_interior (s := L))
      (isClosed_tsupport φ) hφL
  have hgL : tsupport g ⊆ L :=
    closure_minimal (hg_supp.trans_subset interior_subset) hL.isClosed
  have hone : ∀ x ∈ tsupport φ, g x = 1 := fun x hx => (hg_one x).1 hx
  refine ⟨g, hg_smooth, hL.of_isClosed_subset (isClosed_tsupport g) hgL, hgL.trans hLU,
    hone, fun x => ?_⟩
  by_cases hx : φ x = 0
  · rw [hx, zero_mul]
  · rw [hone x (subset_tsupport φ hx), mul_one]

/-- Smooth cutoff helper for shared `(E, P)` variables: given any compact subset `K` of an open
set `U` in `ℝ` (or `Vec2`), there exists a smooth compactly supported function `g` with
`tsupport g ⊆ U` equal to `1` on `K`. -/
theorem sec6_smooth_cutoff_on_compact_real
    (U : Set ℝ) (hU : IsOpen U) (φ : ℝ → ℝ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ U) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      (∀ x ∈ tsupport φ, g x = 1) ∧ (∀ x, φ x * g x = φ x) :=
  sec6_smooth_cutoff_general U hU φ hφ_supp hφ_sub

theorem sec6_smooth_cutoff_on_compact_vec2
    (U : Set Vec2) (hU : IsOpen U) (χ : Vec2 → ℝ)
    (hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U) :
    ∃ g : Vec2 → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      (∀ P ∈ tsupport χ, g P = 1) ∧ (∀ P, χ P * g P = χ P) :=
  sec6_smooth_cutoff_general U hU χ hχ_supp hχ_sub

/-- Section 6.3 core (packet separation & weight removal): if a continuous complex-valued angular
density `F : ℝ → ℝ → ℂ` (representing the weighted tested upper boundary at angles `(θ₁, θ₂)`)
integrates to `0` against every product `ψ₁ θ₁ * ψ₂ θ₂` of smooth compactly supported functions
supported in open intervals `I₁, I₂`, and `W : ℝ → ℝ → ℝ` is continuous and strictly positive on
`I₁ × I₂`, then `F θ₁ θ₂ = 0` for EVERY `(θ₁, θ₂) ∈ I₁ × I₂`, and dividing by `W` removes the
smooth positive weight without losing vanishing. -/
theorem sec6_packet_angular_separation_and_weight_removal
    (I₁ I₂ : Set ℝ) (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (F : ℝ → ℝ → ℂ) (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (I₁ ×ˢ I₂))
    (W : ℝ → ℝ → ℝ) (hW_cont : ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) (I₁ ×ˢ I₂))
    (hW_pos : ∀ θ₁ ∈ I₁, ∀ θ₂ ∈ I₂, 0 < W θ₁ θ₂)
    (hpair_zero : ∀ (ψ₁ ψ₂ : ℝ → ℝ),
      ContDiff ℝ ∞ ψ₁ → HasCompactSupport ψ₁ → tsupport ψ₁ ⊆ I₁ →
      ContDiff ℝ ∞ ψ₂ → HasCompactSupport ψ₂ → tsupport ψ₂ ⊆ I₂ →
      ∫ θ₁ : ℝ, ∫ θ₂ : ℝ, ((ψ₁ θ₁ * ψ₂ θ₂ * W θ₁ θ₂ : ℝ) : ℂ) * F θ₁ θ₂ = 0) :
    ∀ θ₁ ∈ I₁, ∀ θ₂ ∈ I₂, F θ₁ θ₂ = 0 := by
  intro θ₁ hθ₁ θ₂ hθ₂
  by_contra hF_ne
  have hI : IsOpen (I₁ ×ˢ I₂) := hI₁.prod hI₂
  have hθ : (θ₁, θ₂) ∈ I₁ ×ˢ I₂ := ⟨hθ₁, hθ₂⟩
  set c : ℂ := (starRingEnd ℂ) (F θ₁ θ₂) with hc
  have hre_cont : ContinuousOn (fun p : ℝ × ℝ => (c * F p.1 p.2).re) (I₁ ×ˢ I₂) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hF_cont)
  have hre_pos : 0 < (c * F θ₁ θ₂).re := by
    rw [hc, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_pos.2 hF_ne
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (θ₁, θ₂), p ∈ I₁ ×ˢ I₂ ∧ 0 < (c * F p.1 p.2).re :=
    Filter.Eventually.and (hI.mem_nhds hθ)
      ((hre_cont.continuousAt (hI.mem_nhds hθ)).eventually (lt_mem_nhds hre_pos))
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨ψ₁, hψ₁_sub, hψ₁_supp, hψ₁_smooth, hψ₁_range, hψ₁_one⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hu
  obtain ⟨ψ₂, hψ₂_sub, hψ₂_supp, hψ₂_smooth, hψ₂_range, hψ₂_one⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hv
  have hψ₁_nn : ∀ x, 0 ≤ ψ₁ x := fun x => (hψ₁_range ⟨x, rfl⟩).1
  have hψ₂_nn : ∀ x, 0 ≤ ψ₂ x := fun x => (hψ₂_range ⟨x, rfl⟩).1
  have hψ₁_I : tsupport ψ₁ ⊆ I₁ := fun x hx =>
    (huv (Set.mk_mem_prod (hψ₁_sub hx) (mem_of_mem_nhds hv))).1.1
  have hψ₂_I : tsupport ψ₂ ⊆ I₂ := fun x hx =>
    (huv (Set.mk_mem_prod (mem_of_mem_nhds hu) (hψ₂_sub hx))).1.2
  let H : ℝ × ℝ → ℂ := fun p => ((ψ₁ p.1 * ψ₂ p.2 * W p.1 p.2 : ℝ) : ℂ) * F p.1 p.2
  have hH_tsupp : tsupport H ⊆ tsupport ψ₁ ×ˢ tsupport ψ₂ := by
    refine closure_minimal (fun p hp => ?_) ((isClosed_tsupport ψ₁).prod (isClosed_tsupport ψ₂))
    refine ⟨subset_tsupport ψ₁ fun h => hp ?_, subset_tsupport ψ₂ fun h => hp ?_⟩ <;>
      simp [H, h]
  have hH_supp : HasCompactSupport H :=
    (hψ₁_supp.isCompact.prod hψ₂_supp.isCompact).of_isClosed_subset (isClosed_tsupport H) hH_tsupp
  have hH_on : ContinuousOn H (I₁ ×ˢ I₂) := by
    refine (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.mul ?_ hW_cont)).mul hF_cont
    exact ((hψ₁_smooth.continuous.comp continuous_fst).mul
      (hψ₂_smooth.continuous.comp continuous_snd)).continuousOn
  have hH_cont : Continuous H := continuous_of_tsupport fun p hp =>
    hH_on.continuousAt (hI.mem_nhds (Set.prod_mono hψ₁_I hψ₂_I (hH_tsupp hp)))
  have hH_int : Integrable H := hH_cont.integrable_of_hasCompactSupport hH_supp
  have hH_zero : ∫ p, H p = 0 := by
    rw [Measure.volume_eq_prod, integral_prod H hH_int]
    exact hpair_zero ψ₁ ψ₂ hψ₁_smooth hψ₁_supp hψ₁_I hψ₂_smooth hψ₂_supp hψ₂_I
  have hh_eq : ∀ p, (c * H p).re = ψ₁ p.1 * ψ₂ p.2 * W p.1 p.2 * (c * F p.1 p.2).re := by
    intro p
    rw [show c * H p = ((ψ₁ p.1 * ψ₂ p.2 * W p.1 p.2 : ℝ) : ℂ) * (c * F p.1 p.2) by
      simp only [H]; ring, Complex.re_ofReal_mul]
  have hh_cont : Continuous fun p => (c * H p).re :=
    Complex.continuous_re.comp (continuous_const.mul hH_cont)
  have hh_supp : HasCompactSupport fun p => (c * H p).re :=
    hH_supp.comp_left (g := fun z : ℂ => (c * z).re) (by simp)
  have hh_nonneg : 0 ≤ fun p => (c * H p).re := by
    intro p
    change 0 ≤ (c * H p).re
    rw [hh_eq p]
    by_cases h₁ : ψ₁ p.1 = 0
    · simp [h₁]
    by_cases h₂ : ψ₂ p.2 = 0
    · simp [h₂]
    have hp := huv (Set.mk_mem_prod (hψ₁_sub (subset_tsupport ψ₁ h₁))
      (hψ₂_sub (subset_tsupport ψ₂ h₂)))
    exact mul_nonneg (mul_nonneg (mul_nonneg (hψ₁_nn _) (hψ₂_nn _))
      (hW_pos _ hp.1.1 _ hp.1.2).le) hp.2.le
  have hh_ne : (c * H (θ₁, θ₂)).re ≠ 0 := by
    rw [hh_eq]
    simp only [hψ₁_one, hψ₂_one, one_mul]
    exact (mul_pos (hW_pos θ₁ hθ₁ θ₂ hθ₂) hre_pos).ne'
  have hpos : 0 < ∫ p, (c * H p).re :=
    hh_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero hh_supp hh_nonneg hh_ne
  have hzero : ∫ p, (c * H p).re = 0 := by
    have h := Complex.reCLM.integral_comp_comm (hH_int.const_mul c)
    simp only [Complex.reCLM_apply] at h
    rw [h, integral_const_mul, hH_zero, mul_zero, Complex.zero_re]
  exact hpos.ne' hzero

/-- Complexified rest-frame boost map replacing `(cos θ, sin θ)` by `(Complex.cos w, Complex.sin w)`. -/
def boostKComplex (m u : ℝ) (P : Vec2) (w : ℂ) : CVec2 :=
  let ww := boostW u P
  let rad := Real.sqrt (ww ^ 2 / 4 - m ^ 2)
  let c : ℂ := ((P.1 : ℂ) * Complex.cos w + (P.2 : ℂ) * Complex.sin w) / ((ww * (u + ww) : ℝ) : ℂ)
  (((rad : ℂ) * (Complex.cos w + c * (P.1 : ℂ))), ((rad : ℂ) * (Complex.sin w + c * (P.2 : ℂ))))

private lemma sec6_isOpen_complexStrip (δ : ℝ) : IsOpen (complexStrip δ) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

/-- On real angles the complexified boost is the real boost. -/
private lemma sec6_cnorm2_boostKComplex_ofReal (m u : ℝ) (P : Vec2) (θ : ℝ) :
    cnorm2 (boostKComplex m u P (θ : ℂ)) = norm2 (boostK m u P (Real.cos θ, Real.sin θ)) := by
  have h : boostKComplex m u P (θ : ℂ) =
      ofRealVec2 (boostK m u P (Real.cos θ, Real.sin θ)) := by
    simp only [boostKComplex, boostK, ofRealVec2, dot2]
    push_cast
    rfl
  rw [h]
  simp only [cnorm2, ofRealVec2, Complex.normSq_ofReal, norm2, normSq2, dot2]

/-- The complexified boost is `2π`-periodic. -/
private lemma sec6_boostKComplex_sub_int_mul (m u : ℝ) (P : Vec2) (w : ℂ) (n : ℤ) :
    boostKComplex m u P (w - n * (2 * Real.pi)) = boostKComplex m u P w := by
  simp only [boostKComplex, Complex.cos_sub_int_mul_two_pi, Complex.sin_sub_int_mul_two_pi]

/-- The boost denominator does not vanish on the physical region. -/
private lemma sec6_boost_denom_ne_zero {m u : ℝ} {P : Vec2} (hu : 0 < u)
    (h : 4 * m ^ 2 < u ^ 2 - normSq2 P) :
    ((boostW u P * (u + boostW u P) : ℝ) : ℂ) ≠ 0 := by
  have hw : 0 < boostW u P := Real.sqrt_pos.2 (lt_of_le_of_lt (by positivity) h)
  exact Complex.ofReal_ne_zero.2 (by positivity)

/-- Joint continuity of the complexified boost on the physical region. -/
private lemma sec6_continuousOn_cnorm2_boostKComplex (m : ℝ) (K_E : Set ℝ) (K_P : Set Vec2)
    (hphys : ∀ u ∈ K_E, ∀ P ∈ K_P, 0 < u ∧ 4 * m ^ 2 < u ^ 2 - normSq2 P) (S : Set ℂ) :
    ContinuousOn (fun p : ℝ × Vec2 × ℂ => cnorm2 (boostKComplex m p.1 p.2.1 p.2.2))
      (K_E ×ˢ K_P ×ˢ S) := by
  have hW : Continuous fun p : ℝ × Vec2 × ℂ => boostW p.1 p.2.1 := by
    unfold boostW normSq2 dot2
    fun_prop
  have hc : ContinuousOn (fun p : ℝ × Vec2 × ℂ =>
      ((p.2.1.1 : ℂ) * Complex.cos p.2.2 + (p.2.1.2 : ℂ) * Complex.sin p.2.2) /
        ((boostW p.1 p.2.1 * (p.1 + boostW p.1 p.2.1) : ℝ) : ℂ)) (K_E ×ˢ K_P ×ˢ S) := by
    refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun p hp => ?_
    obtain ⟨hu, h⟩ := hphys p.1 hp.1 p.2.1 hp.2.1
    exact sec6_boost_denom_ne_zero hu h
  have hrad : Continuous fun p : ℝ × Vec2 × ℂ =>
      ((Real.sqrt (boostW p.1 p.2.1 ^ 2 / 4 - m ^ 2) : ℝ) : ℂ) := by fun_prop
  have h₁ : ContinuousOn (fun p : ℝ × Vec2 × ℂ => (boostKComplex m p.1 p.2.1 p.2.2).1)
      (K_E ×ˢ K_P ×ˢ S) :=
    hrad.continuousOn.mul ((Continuous.continuousOn (by fun_prop)).add
      (hc.mul (Continuous.continuousOn (by fun_prop))))
  have h₂ : ContinuousOn (fun p : ℝ × Vec2 × ℂ => (boostKComplex m p.1 p.2.1 p.2.2).2)
      (K_E ×ˢ K_P ×ˢ S) :=
    hrad.continuousOn.mul ((Continuous.continuousOn (by fun_prop)).add
      (hc.mul (Continuous.continuousOn (by fun_prop))))
  exact ((Complex.continuous_normSq.comp_continuousOn h₁).add
    (Complex.continuous_normSq.comp_continuousOn h₂)).sqrt

/-- A continuous function that is `< r₀` on a compact set is `< r₁` there for some `r₁ < r₀`. -/
private lemma sec6_exists_uniform_lt {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hlt : ∀ x ∈ K, f x < r₀) : ∃ r₁, 0 < r₁ ∧ r₁ < r₀ ∧ ∀ x ∈ K, f x < r₁ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨r₀ / 2, by linarith, by linarith, fun x hx => hx.elim⟩
  · obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne hf
    have h₀ : max (f x₀) 0 < r₀ := max_lt (hlt x₀ hx₀) hr₀
    have h₁ : 0 ≤ max (f x₀) 0 := le_max_right _ _
    refine ⟨(max (f x₀) 0 + r₀) / 2, by linarith, by linarith, fun x hx => ?_⟩
    have h₂ : f x ≤ f x₀ := hmax hx
    have h₃ : f x₀ ≤ max (f x₀) 0 := le_max_left _ _
    linarith

/-- If `f < r` on the zero set of a nonnegative continuous `g` inside a compact set, then `f < r`
on a sublevel set `g < δ` inside that compact set. -/
private lemma sec6_exists_collar {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
    (hK : IsCompact K) {f g : X → ℝ} (hf : ContinuousOn f K) (hg : Continuous g)
    (hg_nonneg : ∀ x, 0 ≤ g x) {r : ℝ} (hlt : ∀ x ∈ K, g x = 0 → f x < r) :
    ∃ δ, 0 < δ ∧ ∀ x ∈ K, g x < δ → f x < r := by
  have hbad : IsCompact (K ∩ f ⁻¹' Set.Ici r) :=
    hK.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici)
      Set.inter_subset_left
  rcases (K ∩ f ⁻¹' Set.Ici r).eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun x hx _ => ?_⟩
    by_contra hcon
    have hmem : x ∈ K ∩ f ⁻¹' Set.Ici r := ⟨hx, not_lt.1 hcon⟩
    rw [hempty] at hmem
    exact hmem
  · obtain ⟨x₀, hx₀, hmin⟩ := hbad.exists_isMinOn hne hg.continuousOn
    refine ⟨g x₀, (hg_nonneg x₀).lt_of_ne fun h => ?_, fun x hx hxδ => ?_⟩
    · exact (hlt x₀ hx₀.1 h.symm).not_ge hx₀.2
    · by_contra hcon
      exact (hmin (⟨hx, not_lt.1 hcon⟩ : x ∈ K ∩ f ⁻¹' Set.Ici r)).not_gt hxδ

/-- Section 6.4 part A (complex-strip polydisk inclusion): on any compact physical patch
`K_E × K_P` where `u² - |P|² > 4m²` and real boosted momenta satisfy `norm2 (boostK m u P n) < r₀`,
there exist `δ > 0` and `r₁ < r₀` such that `boostKComplex m u P w` is holomorphic in `w` on
`complexStrip δ` and stays inside `cnorm2 ≤ r₁ < r₀` uniformly on `K_E × K_P × complexStrip δ`. -/
theorem sec6_boostKComplex_strip_polydisk
    (m r₀ : ℝ) (hm : 0 < m) (hr₀ : 0 < r₀)
    (K_E : Set ℝ) (K_P : Set Vec2) (hKE : IsCompact K_E) (hKP : IsCompact K_P)
    (hphys : ∀ u ∈ K_E, ∀ P ∈ K_P, 0 < u ∧ 4 * m ^ 2 < u ^ 2 - normSq2 P)
    (hreal_lt : ∀ u ∈ K_E, ∀ P ∈ K_P, ∀ θ : ℝ, norm2 (boostK m u P (Real.cos θ, Real.sin θ)) < r₀) :
    ∃ δ r₁ : ℝ, 0 < δ ∧ 0 < r₁ ∧ r₁ < r₀ ∧
      (∀ u ∈ K_E, ∀ P ∈ K_P,
        DifferentiableOn ℂ (fun w => (boostKComplex m u P w).1) (complexStrip δ) ∧
        DifferentiableOn ℂ (fun w => (boostKComplex m u P w).2) (complexStrip δ)) ∧
      (∀ u ∈ K_E, ∀ P ∈ K_P, ∀ w ∈ complexStrip δ,
        cnorm2 (boostKComplex m u P w) ≤ r₁) := by
  have _ := hm
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hT₀ : IsCompact (K_E ×ˢ K_P ×ˢ Set.Icc 0 (2 * Real.pi)) := hKE.prod (hKP.prod isCompact_Icc)
  have hcont₀ : ContinuousOn (fun p : ℝ × Vec2 × ℝ =>
      cnorm2 (boostKComplex m p.1 p.2.1 (p.2.2 : ℂ))) (K_E ×ˢ K_P ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (sec6_continuousOn_cnorm2_boostKComplex m K_E K_P hphys Set.univ).comp
      (f := fun p : ℝ × Vec2 × ℝ => (p.1, p.2.1, (p.2.2 : ℂ)))
      (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨hp.1, hp.2.1, Set.mem_univ _⟩
  obtain ⟨r₁, hr₁, hr₁_lt, hreal⟩ := sec6_exists_uniform_lt hT₀ hcont₀ hr₀ fun p hp => by
    rw [sec6_cnorm2_boostKComplex_ofReal]
    exact hreal_lt p.1 hp.1 p.2.1 hp.2.1 p.2.2
  have hT : IsCompact (K_E ×ˢ K_P ×ˢ (Set.Icc 0 (2 * Real.pi) ×ℂ Set.Icc (-1) 1)) :=
    hKE.prod (hKP.prod (isCompact_Icc.reProdIm isCompact_Icc))
  obtain ⟨δ, hδ, hcollar⟩ := sec6_exists_collar hT
    (sec6_continuousOn_cnorm2_boostKComplex m K_E K_P hphys _)
    (g := fun p : ℝ × Vec2 × ℂ => |p.2.2.im|) (by fun_prop) (fun p => abs_nonneg _) (r := r₁)
    fun p hp him => by
      have hw : p.2.2 = ((p.2.2.re : ℝ) : ℂ) :=
        Complex.ext rfl (by rw [Complex.ofReal_im]; exact abs_eq_zero.1 him)
      have h := hreal (p.1, p.2.1, p.2.2.re) ⟨hp.1, hp.2.1, (Complex.mem_reProdIm.1 hp.2.2).1⟩
      rw [hw]
      exact h
  refine ⟨min δ 1, r₁, lt_min hδ one_pos, hr₁, hr₁_lt, fun u _ P _ => ⟨?_, ?_⟩,
    fun u hu P hP w hw => ?_⟩
  · unfold boostKComplex
    exact Differentiable.differentiableOn (by fun_prop)
  · unfold boostKComplex
    exact Differentiable.differentiableOn (by fun_prop)
  · have hw' : |w.im| < min δ 1 := hw
    set n : ℤ := ⌊w.re / (2 * Real.pi)⌋ with hn
    set v : ℂ := w - n * (2 * Real.pi) with hv
    have hv_re : v.re = w.re - n * (2 * Real.pi) := by simp [hv]
    have hv_im : v.im = w.im := by simp [hv]
    have hn₁ : (n : ℝ) * (2 * Real.pi) ≤ w.re := (le_div_iff₀ hpi).1 (Int.floor_le _)
    have hn₂ : w.re < ((n : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one _)
    have hv_im_lt : |v.im| < min δ 1 := by rwa [hv_im]
    have hv_mem : v ∈ Set.Icc 0 (2 * Real.pi) ×ℂ Set.Icc (-1) 1 := by
      refine Complex.mem_reProdIm.2 ⟨⟨by linarith, by linarith⟩, ?_⟩
      exact abs_le.1 (hv_im_lt.trans_le (min_le_right _ _)).le
    have h := hcollar (u, P, v) ⟨hu, hP, hv_mem⟩ (hv_im_lt.trans_le (min_le_left _ _))
    rw [← sec6_boostKComplex_sub_int_mul m u P w n]
    exact h.le

private lemma sec6_norm_fst_le_cnorm2 (k : CVec2) : ‖k.1‖ ≤ cnorm2 k := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma sec6_norm_snd_le_cnorm2 (k : CVec2) : ‖k.2‖ ≤ cnorm2 k := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The four-index geometric majorant of a polydisk power series. -/
private def sec6_polyMajorant (C q : ℝ) (α : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  C * (q ^ α.1 * (q ^ α.2.1 * (q ^ α.2.2.1 * q ^ α.2.2.2)))

private lemma sec6_summable_polyMajorant (C : ℝ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    Summable (sec6_polyMajorant C q) := by
  have h₁ : Summable fun n : ℕ => q ^ n := summable_geometric_of_lt_one hq₀ hq₁
  have hn₁ : 0 ≤ fun n : ℕ => q ^ n := fun n => pow_nonneg hq₀ n
  have h₂ : Summable fun α : ℕ × ℕ => q ^ α.1 * q ^ α.2 := h₁.mul_of_nonneg h₁ hn₁ hn₁
  have hn₂ : 0 ≤ fun α : ℕ × ℕ => q ^ α.1 * q ^ α.2 := fun α => mul_nonneg (hn₁ _) (hn₁ _)
  have h₃ : Summable fun α : ℕ × ℕ × ℕ => q ^ α.1 * (q ^ α.2.1 * q ^ α.2.2) :=
    h₁.mul_of_nonneg h₂ hn₁ hn₂
  have hn₃ : 0 ≤ fun α : ℕ × ℕ × ℕ => q ^ α.1 * (q ^ α.2.1 * q ^ α.2.2) :=
    fun α => mul_nonneg (hn₁ _) (hn₂ _)
  exact (h₁.mul_of_nonneg h₃ hn₁ hn₃).mul_left C

/-- Each polydisk monomial with Cauchy-bounded coefficient is dominated by the majorant. -/
private lemma sec6_norm_term_le {r₀ r₁ C : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 ≤ r₁) (hC : 0 ≤ C)
    {a : ℂ} {α : ℕ × ℕ × ℕ × ℕ}
    (ha : ‖a‖ ≤ C * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ)))
    {x₁ x₂ x₃ x₄ : ℂ} (h₁ : ‖x₁‖ ≤ r₁) (h₂ : ‖x₂‖ ≤ r₁) (h₃ : ‖x₃‖ ≤ r₁) (h₄ : ‖x₄‖ ≤ r₁) :
    ‖a * x₁ ^ α.1 * x₂ ^ α.2.1 * x₃ ^ α.2.2.1 * x₄ ^ α.2.2.2‖ ≤
      sec6_polyMajorant C (r₁ / r₀) α := by
  rw [Real.rpow_neg hr₀.le, Real.rpow_natCast] at ha
  calc ‖a * x₁ ^ α.1 * x₂ ^ α.2.1 * x₃ ^ α.2.2.1 * x₄ ^ α.2.2.2‖
      = ‖a‖ * ‖x₁‖ ^ α.1 * ‖x₂‖ ^ α.2.1 * ‖x₃‖ ^ α.2.2.1 * ‖x₄‖ ^ α.2.2.2 := by
        simp only [norm_mul, norm_pow]
    _ ≤ (C * (r₀ ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2))⁻¹) *
          r₁ ^ α.1 * r₁ ^ α.2.1 * r₁ ^ α.2.2.1 * r₁ ^ α.2.2.2 := by
        gcongr
    _ = sec6_polyMajorant C (r₁ / r₀) α := by
        simp only [sec6_polyMajorant, div_pow, pow_add]
        field_simp

/-- Section 6.4 part B (angular strip holomorphy of the tested upper boundary):
if a polydisk power series `B w₁ w₂ = ∑' α, c α * (k₁ w₁)^α₁ * (k₂ w₂)^α₂` has coefficients
bounded by `C * r₀^{-|α|}` while `k₁, k₂ : ℂ → CVec2` are holomorphic on `complexStrip δ` with
`cnorm2 (k_j w) ≤ r₁ < r₀`, then `B` is separately holomorphic in `w₁` and `w₂` on `complexStrip δ`. -/
theorem sec6_polydisk_series_angular_holo
    (δ r₀ r₁ C : ℝ) (hδ : 0 < δ) (hr₁ : 0 < r₁) (hr₁_lt : r₁ < r₀) (hC : 0 ≤ C)
    (k₁ k₂ : ℂ → CVec2)
    (hk₁_holo : DifferentiableOn ℂ (fun w => (k₁ w).1) (complexStrip δ) ∧
                DifferentiableOn ℂ (fun w => (k₁ w).2) (complexStrip δ))
    (hk₂_holo : DifferentiableOn ℂ (fun w => (k₂ w).1) (complexStrip δ) ∧
                DifferentiableOn ℂ (fun w => (k₂ w).2) (complexStrip δ))
    (hk₁_bd : ∀ w ∈ complexStrip δ, cnorm2 (k₁ w) ≤ r₁)
    (hk₂_bd : ∀ w ∈ complexStrip δ, cnorm2 (k₂ w) ≤ r₁)
    (coeff : (ℕ × ℕ × ℕ × ℕ) → ℂ)
    (hcoeff_bd : ∀ α : ℕ × ℕ × ℕ × ℕ, ‖coeff α‖ ≤ C * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) :
    let B : ℂ → ℂ → ℂ := fun w₁ w₂ =>
      ∑' α : ℕ × ℕ × ℕ × ℕ,
        coeff α * (k₁ w₁).1 ^ α.1 * (k₁ w₁).2 ^ α.2.1 * (k₂ w₂).1 ^ α.2.2.1 * (k₂ w₂).2 ^ α.2.2.2
    (∀ w₁ ∈ complexStrip δ, DifferentiableOn ℂ (B w₁) (complexStrip δ)) ∧
    (∀ w₂ ∈ complexStrip δ, DifferentiableOn ℂ (fun w₁ => B w₁ w₂) (complexStrip δ)) := by
  intro B
  have _ := hδ
  have hr₀ : 0 < r₀ := hr₁.trans hr₁_lt
  have hsum : Summable (sec6_polyMajorant C (r₁ / r₀)) :=
    sec6_summable_polyMajorant C (div_pos hr₁ hr₀).le ((div_lt_one hr₀).2 hr₁_lt)
  have hbd : ∀ (α : ℕ × ℕ × ℕ × ℕ), ∀ w₁ ∈ complexStrip δ, ∀ w₂ ∈ complexStrip δ,
      ‖coeff α * (k₁ w₁).1 ^ α.1 * (k₁ w₁).2 ^ α.2.1 * (k₂ w₂).1 ^ α.2.2.1 *
        (k₂ w₂).2 ^ α.2.2.2‖ ≤ sec6_polyMajorant C (r₁ / r₀) α := fun α w₁ hw₁ w₂ hw₂ =>
    sec6_norm_term_le hr₀ hr₁.le hC (hcoeff_bd α)
      ((sec6_norm_fst_le_cnorm2 _).trans (hk₁_bd w₁ hw₁))
      ((sec6_norm_snd_le_cnorm2 _).trans (hk₁_bd w₁ hw₁))
      ((sec6_norm_fst_le_cnorm2 _).trans (hk₂_bd w₂ hw₂))
      ((sec6_norm_snd_le_cnorm2 _).trans (hk₂_bd w₂ hw₂))
  refine ⟨fun w₁ hw₁ => ?_, fun w₂ hw₂ => ?_⟩
  · exact Complex.differentiableOn_tsum_of_summable_norm hsum
      (fun α => ((hk₂_holo.1.pow α.2.2.1).const_mul _).mul (hk₂_holo.2.pow α.2.2.2))
      (sec6_isOpen_complexStrip δ) fun α w₂ hw₂ => hbd α w₁ hw₁ w₂ hw₂
  · exact Complex.differentiableOn_tsum_of_summable_norm hsum
      (fun α => ((((hk₁_holo.1.pow α.1).const_mul _).mul (hk₁_holo.2.pow α.2.1)).mul_const
        _).mul_const _)
      (sec6_isOpen_complexStrip δ) fun α w₁ hw₁ => hbd α w₁ hw₁ w₂ hw₂

end
end IsingNontrivialScattering
