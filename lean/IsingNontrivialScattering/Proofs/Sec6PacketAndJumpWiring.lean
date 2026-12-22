-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.3: Packet Separation with Genuine `(E, P, θ₁, θ₂)`-Dependent Weights -/

/-- The momentum ball `ball2 r` is open. -/
private theorem isOpen_ball2 (r : ℝ) : IsOpen (ball2 r) := by
  have hnorm : Continuous norm2 := by unfold norm2 normSq2 dot2; fun_prop
  exact isOpen_lt hnorm continuous_const

/-- Fubini for a continuous compactly supported function on a product. -/
private theorem integral_iterated_eq_prod {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [OpensMeasurableSpace (X × Y)] (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    [IsFiniteMeasureOnCompacts (μ.prod ν)]
    (F : X × Y → ℂ) (hF : Continuous F) (hFs : HasCompactSupport F) :
    ∫ x, ∫ y, F (x, y) ∂ν ∂μ = ∫ q, F q ∂(μ.prod ν) :=
  (integral_prod F (hF.integrable_of_hasCompactSupport hFs)).symm

/-- Sections of a compactly supported function are compactly supported. -/
private theorem hasCompactSupport_section {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {F : X × Y → ℂ} (hFs : HasCompactSupport F) (x : X) :
    HasCompactSupport (fun y => F (x, y)) := by
  refine HasCompactSupport.intro (hFs.isCompact.image continuous_snd) fun y hy => ?_
  by_contra hne
  exact hy ⟨(x, y), subset_tsupport F hne, rfl⟩

/-- The four-fold iterated integral over `(E, P, θ₁, θ₂)` of a continuous compactly supported
function is its integral over the product space. -/
private theorem integral_fourfold_eq (F : ℝ × Vec2 × ℝ × ℝ → ℂ)
    (hF : Continuous F) (hFs : HasCompactSupport F) :
    ∫ E : ℝ, ∫ P : Vec2, ∫ θ₁ : ℝ, ∫ θ₂ : ℝ, F (E, P, θ₁, θ₂) = ∫ q, F q := by
  have hangle : ∀ (E : ℝ) (P : Vec2),
      ∫ θ₁ : ℝ, ∫ θ₂ : ℝ, F (E, P, θ₁, θ₂) = ∫ a : ℝ × ℝ, F (E, P, a) := fun E P =>
    integral_iterated_eq_prod volume volume (fun a : ℝ × ℝ => F (E, P, a)) (by fun_prop)
      (hasCompactSupport_section (hasCompactSupport_section hFs E) P)
  have hmom : ∀ E : ℝ,
      ∫ P : Vec2, ∫ a : ℝ × ℝ, F (E, P, a) = ∫ p : Vec2 × ℝ × ℝ, F (E, p) := fun E =>
    integral_iterated_eq_prod volume volume (fun p : Vec2 × ℝ × ℝ => F (E, p)) (by fun_prop)
      (hasCompactSupport_section hFs E)
  simp_rw [hangle, hmom]
  exact integral_iterated_eq_prod volume volume F hF hFs

/-- A continuous function that does not vanish at a point of an open set keeps a positive real
part, after multiplication by the conjugate of its value there, on a small closed ball. -/
private theorem exists_closedBall_re_pos {X : Type*} [PseudoMetricSpace X] {D : Set X}
    (hD : IsOpen D) {G : X → ℂ} (hG : ContinuousOn G D) {q₀ : X} (hq₀ : q₀ ∈ D)
    (hne : G q₀ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ q ∈ Metric.closedBall q₀ r,
      q ∈ D ∧ 0 < (starRingEnd ℂ (G q₀) * G q).re := by
  have hGat : ContinuousAt (fun q => (starRingEnd ℂ (G q₀) * G q).re) q₀ :=
    Complex.continuous_re.continuousAt.comp
      (continuousAt_const.mul (hG.continuousAt (hD.mem_nhds hq₀)))
  have hpos : 0 < (starRingEnd ℂ (G q₀) * G q₀).re := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hne
  have hev : ∀ᶠ q in 𝓝 q₀, q ∈ D ∧ 0 < (starRingEnd ℂ (G q₀) * G q).re :=
    (hD.eventually_mem hq₀).and (hGat.eventually (lt_mem_nhds hpos))
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hev
  exact ⟨r, hr, fun q hq => hsub hq⟩

/-- Testing against a nonnegative continuous bump that lives where `Re (conj G₀ * G) > 0`
gives a nonzero integral. -/
private theorem integral_bump_mul_ne_zero {G : ℝ × Vec2 × ℝ × ℝ → ℂ} {b : ℝ × Vec2 × ℝ × ℝ → ℝ}
    {q₀ : ℝ × Vec2 × ℝ × ℝ} (hbG : Continuous fun q => (b q : ℂ) * G q)
    (hbGs : HasCompactSupport fun q => (b q : ℂ) * G q)
    (hb_nonneg : ∀ q, 0 ≤ b q) (hb₀ : 0 < b q₀)
    (hpos₀ : 0 < (starRingEnd ℂ (G q₀) * G q₀).re)
    (hpos : ∀ q, b q ≠ 0 → 0 < (starRingEnd ℂ (G q₀) * G q).re) :
    ∫ q, (b q : ℂ) * G q ≠ 0 := by
  intro hzero
  have hre : ∀ q, (starRingEnd ℂ (G q₀) * ((b q : ℂ) * G q)).re
      = b q * (starRingEnd ℂ (G q₀) * G q).re := fun q => by
    rw [mul_left_comm, Complex.re_ofReal_mul]
  have hcont : Continuous fun q => (starRingEnd ℂ (G q₀) * ((b q : ℂ) * G q)).re :=
    Complex.continuous_re.comp (continuous_const.mul hbG)
  have hsupp : HasCompactSupport fun q => (starRingEnd ℂ (G q₀) * ((b q : ℂ) * G q)).re :=
    hbGs.comp_left (g := fun w : ℂ => (starRingEnd ℂ (G q₀) * w).re) (by simp)
  have hnonneg : 0 ≤ fun q => (starRingEnd ℂ (G q₀) * ((b q : ℂ) * G q)).re := fun q => by
    change 0 ≤ (starRingEnd ℂ (G q₀) * ((b q : ℂ) * G q)).re
    rw [hre]
    by_cases hbq : b q = 0
    · simp [hbq]
    · exact mul_nonneg (hb_nonneg q) (hpos q hbq).le
  have hne : (starRingEnd ℂ (G q₀) * ((b q₀ : ℂ) * G q₀)).re ≠ 0 := by
    rw [hre]; exact (mul_pos hb₀ hpos₀).ne'
  have hopen₂ : (volume : Measure (ℝ × ℝ)).IsOpenPosMeasure :=
    Measure.prod.instIsOpenPosMeasure (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have hopen₄ : (volume : Measure (Vec2 × ℝ × ℝ)).IsOpenPosMeasure :=
    Measure.prod.instIsOpenPosMeasure (μ := (volume : Measure Vec2))
      (ν := (volume : Measure (ℝ × ℝ)))
  have hopen₅ : (volume : Measure (ℝ × Vec2 × ℝ × ℝ)).IsOpenPosMeasure :=
    Measure.prod.instIsOpenPosMeasure (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Vec2 × ℝ × ℝ)))
  have hlt : 0 < ∫ q, (starRingEnd ℂ (G q₀) * ((b q : ℂ) * G q)).re :=
    hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hsupp hnonneg hne
  have hint : Integrable fun q => starRingEnd ℂ (G q₀) * ((b q : ℂ) * G q) :=
    (hbG.integrable_of_hasCompactSupport hbGs).const_mul _
  have heq : ∫ q, (starRingEnd ℂ (G q₀) * ((b q : ℂ) * G q)).re
      = (∫ q, starRingEnd ℂ (G q₀) * ((b q : ℂ) * G q)).re := integral_re hint
  rw [heq, integral_const_mul, hzero, mul_zero, Complex.zero_re] at hlt
  exact lt_irrefl _ hlt

/-- Pointwise vanishing: if every factorized smooth packet test of `W * A_bd` vanishes, with `W`
continuous and strictly positive, then `A_bd` vanishes on the whole open product patch. -/
private theorem amplitude_eq_zero_of_packet_tests
    (I₀ I₁ I₂ : Set ℝ) (rP₀ : ℝ)
    (hI₀ : IsOpen I₀) (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (A_bd : ℝ → Vec2 → ℝ → ℝ → ℂ)
    (hA_cont : ContinuousOn (fun q : ℝ × Vec2 × ℝ × ℝ => A_bd q.1 q.2.1 q.2.2.1 q.2.2.2)
      (I₀ ×ˢ (ball2 rP₀ ×ˢ (I₁ ×ˢ I₂))))
    (W : ℝ → Vec2 → ℝ → ℝ → ℝ)
    (hW_cont : ContinuousOn (fun q : ℝ × Vec2 × ℝ × ℝ => W q.1 q.2.1 q.2.2.1 q.2.2.2)
      (I₀ ×ˢ (ball2 rP₀ ×ˢ (I₁ ×ˢ I₂))))
    (hW_pos : ∀ E ∈ I₀, ∀ P ∈ ball2 rP₀, ∀ θ₁ ∈ I₁, ∀ θ₂ ∈ I₂, 0 < W E P θ₁ θ₂)
    (hpair_zero : ∀ (f_E g_E : ℝ → ℝ) (f_P g_P : Vec2 → ℝ) (ψ₁ ψ₂ : ℝ → ℝ),
      ContDiff ℝ ∞ f_E → HasCompactSupport f_E → tsupport f_E ⊆ I₀ →
      ContDiff ℝ ∞ g_E → HasCompactSupport g_E → tsupport g_E ⊆ I₀ →
      ContDiff ℝ ∞ f_P → HasCompactSupport f_P → tsupport f_P ⊆ ball2 rP₀ →
      ContDiff ℝ ∞ g_P → HasCompactSupport g_P → tsupport g_P ⊆ ball2 rP₀ →
      ContDiff ℝ ∞ ψ₁ → HasCompactSupport ψ₁ → tsupport ψ₁ ⊆ I₁ →
      ContDiff ℝ ∞ ψ₂ → HasCompactSupport ψ₂ → tsupport ψ₂ ⊆ I₂ →
      ∫ E : ℝ, ∫ P : Vec2, ∫ θ₁ : ℝ, ∫ θ₂ : ℝ,
        ((W E P θ₁ θ₂ * f_E E * g_E E * f_P P * g_P P * ψ₁ θ₁ * ψ₂ θ₂ : ℝ) : ℂ) * A_bd E P θ₁ θ₂ = 0)
    {E₀ : ℝ} (hE₀ : E₀ ∈ I₀) {P₀ : Vec2} (hP₀ : P₀ ∈ ball2 rP₀)
    {t₁ : ℝ} (ht₁ : t₁ ∈ I₁) {t₂ : ℝ} (ht₂ : t₂ ∈ I₂) :
    A_bd E₀ P₀ t₁ t₂ = 0 := by
  by_contra hA
  set D : Set (ℝ × Vec2 × ℝ × ℝ) := I₀ ×ˢ (ball2 rP₀ ×ˢ (I₁ ×ˢ I₂)) with hD_def
  have hD : IsOpen D := hI₀.prod ((isOpen_ball2 rP₀).prod (hI₁.prod hI₂))
  let G : ℝ × Vec2 × ℝ × ℝ → ℂ := fun q =>
    (W q.1 q.2.1 q.2.2.1 q.2.2.2 : ℂ) * A_bd q.1 q.2.1 q.2.2.1 q.2.2.2
  have hG : ContinuousOn G D := (Complex.continuous_ofReal.comp_continuousOn hW_cont).mul hA_cont
  let q₀ : ℝ × Vec2 × ℝ × ℝ := (E₀, P₀, t₁, t₂)
  have hq₀ : q₀ ∈ D := ⟨hE₀, hP₀, ht₁, ht₂⟩
  have hG₀ : G q₀ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (hW_pos E₀ hE₀ P₀ hP₀ t₁ ht₁ t₂ ht₂).ne') hA
  obtain ⟨r, hr, hball⟩ := exists_closedBall_re_pos hD hG hq₀ hG₀
  have hmem : ∀ {E : ℝ} {P : Vec2} {a₁ a₂ : ℝ}, E ∈ Metric.closedBall E₀ r →
      P ∈ Metric.closedBall P₀ r → a₁ ∈ Metric.closedBall t₁ r → a₂ ∈ Metric.closedBall t₂ r →
      ((E, P, a₁, a₂) : ℝ × Vec2 × ℝ × ℝ) ∈ Metric.closedBall q₀ r := by
    intro E P a₁ a₂ h₁ h₂ h₃ h₄
    rw [Metric.mem_closedBall] at h₁ h₂ h₃ h₄ ⊢
    exact max_le h₁ (max_le h₂ (max_le h₃ h₄))
  have hcenter : ∀ {X : Type} [PseudoMetricSpace X] (x : X), x ∈ Metric.closedBall x r :=
    fun x => Metric.mem_closedBall_self hr.le
  let bE : ContDiffBump E₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let bP : ContDiffBump P₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let b₁ : ContDiffBump t₁ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let b₂ : ContDiffBump t₂ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hsE : tsupport bE ⊆ I₀ := bE.tsupport_eq.trans_subset fun E hE =>
    (hball _ (hmem hE (hcenter P₀) (hcenter t₁) (hcenter t₂))).1.1
  have hsP : tsupport bP ⊆ ball2 rP₀ := bP.tsupport_eq.trans_subset fun P hP =>
    (hball _ (hmem (hcenter E₀) hP (hcenter t₁) (hcenter t₂))).1.2.1
  have hs₁ : tsupport b₁ ⊆ I₁ := b₁.tsupport_eq.trans_subset fun a ha =>
    (hball _ (hmem (hcenter E₀) (hcenter P₀) ha (hcenter t₂))).1.2.2.1
  have hs₂ : tsupport b₂ ⊆ I₂ := b₂.tsupport_eq.trans_subset fun a ha =>
    (hball _ (hmem (hcenter E₀) (hcenter P₀) (hcenter t₁) ha)).1.2.2.2
  have hzero := hpair_zero bE bE bP bP b₁ b₂
    bE.contDiff bE.hasCompactSupport hsE bE.contDiff bE.hasCompactSupport hsE
    bP.contDiff bP.hasCompactSupport hsP bP.contDiff bP.hasCompactSupport hsP
    b₁.contDiff b₁.hasCompactSupport hs₁ b₂.contDiff b₂.hasCompactSupport hs₂
  let b : ℝ × Vec2 × ℝ × ℝ → ℝ := fun q =>
    bE q.1 * bE q.1 * bP q.2.1 * bP q.2.1 * b₁ q.2.2.1 * b₂ q.2.2.2
  have hb_cont : Continuous b := by
    have hcE := bE.continuous
    have hcP := bP.continuous
    have hc₁ := b₁.continuous
    have hc₂ := b₂.continuous
    fun_prop
  have hb_nonneg : ∀ q, 0 ≤ b q := fun q =>
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg bE.nonneg bE.nonneg)
      bP.nonneg) bP.nonneg) b₁.nonneg) b₂.nonneg
  have hb_supp : ∀ q, b q ≠ 0 → q ∈ Metric.closedBall q₀ r := by
    rintro ⟨E, P, a₁, a₂⟩ hbq
    have hfac := hbq
    simp only [b, mul_ne_zero_iff] at hfac
    obtain ⟨⟨⟨⟨⟨hE, -⟩, hP⟩, -⟩, h₁⟩, h₂⟩ := hfac
    exact hmem (bE.tsupport_eq.subset (subset_tsupport _ hE))
      (bP.tsupport_eq.subset (subset_tsupport _ hP))
      (b₁.tsupport_eq.subset (subset_tsupport _ h₁))
      (b₂.tsupport_eq.subset (subset_tsupport _ h₂))
  have hbG_tsupp : tsupport (fun q => (b q : ℂ) * G q) ⊆ Metric.closedBall q₀ r :=
    closure_minimal (fun q hq => hb_supp q (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hq)))
      Metric.isClosed_closedBall
  have hbG_supp : HasCompactSupport fun q => (b q : ℂ) * G q :=
    (isCompact_closedBall q₀ r).of_isClosed_subset (isClosed_tsupport _) hbG_tsupp
  have hbG_cont : Continuous fun q => (b q : ℂ) * G q :=
    ContinuousOn.continuous_of_tsupport_subset
      ((Complex.continuous_ofReal.comp hb_cont).continuousOn.mul hG) hD
      (hbG_tsupp.trans fun q hq => (hball q hq).1)
  have hb₀ : 0 < b q₀ := by
    have hE := bE.pos_of_mem_ball (Metric.mem_ball_self hr)
    have hP := bP.pos_of_mem_ball (Metric.mem_ball_self hr)
    have h₁ := b₁.pos_of_mem_ball (Metric.mem_ball_self hr)
    have h₂ := b₂.pos_of_mem_ball (Metric.mem_ball_self hr)
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hE hE) hP) hP) h₁) h₂
  refine integral_bump_mul_ne_zero hbG_cont hbG_supp hb_nonneg hb₀
    (hball q₀ (hcenter q₀)).2 (fun q hq => (hball q (hb_supp q hq)).2) ?_
  rw [← integral_fourfold_eq _ hbG_cont hbG_supp, ← hzero]
  refine integral_congr_ae (.of_forall fun E => integral_congr_ae (.of_forall fun P =>
    integral_congr_ae (.of_forall fun a₁ => integral_congr_ae (.of_forall fun a₂ => ?_))))
  simp only [b, G]
  push_cast
  ring

/-- Packet separation and removal of a weight that depends on all four variables `(E, P, θ₁, θ₂)`,
such as the physical weight `η(E)² e^{-2cE} J(E, P, n₁) J(E, P, n₂)`.

Suppose `A_bd : ℝ → Vec2 → ℝ → ℝ → ℂ` and `W : ℝ → Vec2 → ℝ → ℝ → ℝ` are continuous on
`I₀ × ball2 rP₀ × I₁ × I₂`, and `W` is strictly positive there (no smoothness of `W` is needed).
Suppose that for all smooth compactly supported factorized packet profiles
`f_E, g_E : ℝ → ℝ` (`tsupport ⊆ I₀`), `f_P, g_P : Vec2 → ℝ` (`tsupport ⊆ ball2 rP₀`),
`ψ₁ : ℝ → ℝ` (`tsupport ⊆ I₁`), `ψ₂ : ℝ → ℝ` (`tsupport ⊆ I₂`), the shared-`(E, P)` weighted
pairing vanishes:
  `∫ E, ∫ P, ∫ θ₁, ∫ θ₂, ((W E P θ₁ θ₂ * f_E E * g_E E * f_P P * g_P P * ψ₁ θ₁ * ψ₂ θ₂ : ℝ) : ℂ) * A_bd E P θ₁ θ₂ = 0`.
Then for every `θ₁ ∈ I₁`, `θ₂ ∈ I₂`, every `χ ∈ C^∞_c(ball2 rP₀)`, and every `φ ∈ C^∞_c(I₀)`,
  `∫ E, ∫ P, ((φ E * χ P : ℝ) : ℂ) * A_bd E P θ₁ θ₂ = 0`.
The proof shows that `A_bd` vanishes pointwise on the patch. -/
theorem sec6_packet_separation_with_EP_dependent_weight
    (I₀ I₁ I₂ : Set ℝ) (rP₀ : ℝ)
    (hI₀ : IsOpen I₀) (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hrP₀ : 0 < rP₀)
    (A_bd : ℝ → Vec2 → ℝ → ℝ → ℂ)
    (hA_cont : ContinuousOn (fun q : ℝ × Vec2 × ℝ × ℝ => A_bd q.1 q.2.1 q.2.2.1 q.2.2.2)
      (I₀ ×ˢ (ball2 rP₀ ×ˢ (I₁ ×ˢ I₂))))
    (W : ℝ → Vec2 → ℝ → ℝ → ℝ)
    (hW_cont : ContinuousOn (fun q : ℝ × Vec2 × ℝ × ℝ => W q.1 q.2.1 q.2.2.1 q.2.2.2)
      (I₀ ×ˢ (ball2 rP₀ ×ˢ (I₁ ×ˢ I₂))))
    (hW_pos : ∀ E ∈ I₀, ∀ P ∈ ball2 rP₀, ∀ θ₁ ∈ I₁, ∀ θ₂ ∈ I₂, 0 < W E P θ₁ θ₂)
    (hpair_zero : ∀ (f_E g_E : ℝ → ℝ) (f_P g_P : Vec2 → ℝ) (ψ₁ ψ₂ : ℝ → ℝ),
      ContDiff ℝ ∞ f_E → HasCompactSupport f_E → tsupport f_E ⊆ I₀ →
      ContDiff ℝ ∞ g_E → HasCompactSupport g_E → tsupport g_E ⊆ I₀ →
      ContDiff ℝ ∞ f_P → HasCompactSupport f_P → tsupport f_P ⊆ ball2 rP₀ →
      ContDiff ℝ ∞ g_P → HasCompactSupport g_P → tsupport g_P ⊆ ball2 rP₀ →
      ContDiff ℝ ∞ ψ₁ → HasCompactSupport ψ₁ → tsupport ψ₁ ⊆ I₁ →
      ContDiff ℝ ∞ ψ₂ → HasCompactSupport ψ₂ → tsupport ψ₂ ⊆ I₂ →
      ∫ E : ℝ, ∫ P : Vec2, ∫ θ₁ : ℝ, ∫ θ₂ : ℝ,
        ((W E P θ₁ θ₂ * f_E E * g_E E * f_P P * g_P P * ψ₁ θ₁ * ψ₂ θ₂ : ℝ) : ℂ) * A_bd E P θ₁ θ₂ = 0) :
    ∀ θ₁ ∈ I₁, ∀ θ₂ ∈ I₂,
      ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I₀ →
        ∫ E : ℝ, ∫ P : Vec2, ((φ E * χ P : ℝ) : ℂ) * A_bd E P θ₁ θ₂ = 0 := by
  have _ := hrP₀
  intro θ₁ hθ₁ θ₂ hθ₂ χ _ _ hχs φ _ _ hφs
  have hintegrand : ∀ (E : ℝ) (P : Vec2), ((φ E * χ P : ℝ) : ℂ) * A_bd E P θ₁ θ₂ = 0 := by
    intro E P
    by_cases hE : E ∈ I₀
    · by_cases hP : P ∈ ball2 rP₀
      · rw [amplitude_eq_zero_of_packet_tests I₀ I₁ I₂ rP₀ hI₀ hI₁ hI₂ A_bd hA_cont W hW_cont
          hW_pos hpair_zero hE hP hθ₁ hθ₂, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hP (hχs h)]
        simp
    · rw [image_eq_zero_of_notMem_tsupport fun h => hE (hφs h)]
      simp
  simp only [hintegrand, integral_zero]

/-- For an open arc `U ⊆ UnitCircle`, the angle set `thetaToUnit ⁻¹' U` is open in `ℝ`. Hence the
angle sets of open arcs `U, V ⊆ UnitCircle` are admissible choices of `I₁, I₂` in
`sec6_packet_separation_with_EP_dependent_weight`. -/
theorem sec6_unitCircle_preimage_open
    (U : Set UnitCircle) (hU : IsOpen U) :
    IsOpen (thetaToUnit ⁻¹' U) :=
  hU.preimage ((Real.continuous_cos.prodMk Real.continuous_sin).subtype_mk _)

end
end IsingNontrivialScattering
