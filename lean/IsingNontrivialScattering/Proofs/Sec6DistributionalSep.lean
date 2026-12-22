-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.3: Distributional Packet Separation with Factored Smooth `(E, P, θ)` Weights -/

/-- The open momentum disk `ball2 r` is open. -/
private lemma isOpen_ball2_sep (r : ℝ) : IsOpen (ball2 r) := by
  have hcont : Continuous norm2 := by
    unfold norm2 normSq2 dot2
    fun_prop
  exact isOpen_lt hcont continuous_const

/-- Smooth compactly supported cutoff equal to one on a given compact subset of an open set. -/
private lemma exists_smooth_cutoff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧ ∀ x ∈ K, g x = 1 := by
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨g, hg_sm, -, hg_supp, hg_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hK.isClosed hKL
  have hts : tsupport g ⊆ L :=
    closure_minimal (hg_supp.subset.trans interior_subset) hL.isClosed
  exact ⟨g, hg_sm, hL.of_isClosed_subset (isClosed_tsupport g) hts, hts.trans hLU,
    fun x hx => (hg_one x).1 hx⟩

/-- Dividing a smooth function supported in an open set by a smooth nonvanishing weight on that
set gives a globally smooth function. -/
private lemma contDiff_div_of_tsupport {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (hU : IsOpen U) {num W : X → ℝ} (hnum : ContDiff ℝ ∞ num)
    (hsupp : tsupport num ⊆ U) (hW : ContDiffOn ℝ ∞ W U) (hW_ne : ∀ q ∈ U, W q ≠ 0) :
    ContDiff ℝ ∞ (fun q => num q / W q) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q ∈ tsupport num
  · exact hnum.contDiffAt.div (hW.contDiffAt (hU.mem_nhds (hsupp hq))) (hW_ne q (hsupp hq))
  · have hzero : (fun q => num q / W q) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hq] with x hx
      simp [hx]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

/-- The closed support of a product packet lies in the product of the closed supports. -/
private lemma tsupport_packet_subset (aa : ℝ → ℝ) (bb : Vec2 → ℝ) (cc : ℝ → ℝ) :
    tsupport (fun q : ℝ × Vec2 × ℝ => aa q.1 * bb q.2.1 * cc q.2.2) ⊆
      tsupport aa ×ˢ (tsupport bb ×ˢ tsupport cc) := by
  refine closure_minimal (fun q hq => ?_)
    ((isClosed_tsupport aa).prod ((isClosed_tsupport bb).prod (isClosed_tsupport cc)))
  have hne : aa q.1 * bb q.2.1 * cc q.2.2 ≠ 0 := hq
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul hne)),
    subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hne)),
    subset_tsupport _ (right_ne_zero_of_mul hne)⟩

/-- Weight removal for one packet: a product packet divided by a smooth strictly positive weight
is an admissible smooth compactly supported packet. -/
private lemma weighted_packet_admissible {I₀ J : Set ℝ} {rP₀ : ℝ} (hI₀ : IsOpen I₀)
    (hJ : IsOpen J) {W : ℝ → Vec2 → ℝ → ℝ}
    (hW_sm : ContDiffOn ℝ ∞ (fun q : ℝ × Vec2 × ℝ => W q.1 q.2.1 q.2.2)
      (I₀ ×ˢ (ball2 rP₀ ×ˢ J)))
    (hW_pos : ∀ E ∈ I₀, ∀ P ∈ ball2 rP₀, ∀ θ ∈ J, 0 < W E P θ)
    {aa : ℝ → ℝ} {bb : Vec2 → ℝ} {cc : ℝ → ℝ}
    (haa : ContDiff ℝ ∞ aa) (haa_c : HasCompactSupport aa) (haa_s : tsupport aa ⊆ I₀)
    (hbb : ContDiff ℝ ∞ bb) (hbb_c : HasCompactSupport bb) (hbb_s : tsupport bb ⊆ ball2 rP₀)
    (hcc : ContDiff ℝ ∞ cc) (hcc_c : HasCompactSupport cc) (hcc_s : tsupport cc ⊆ J) :
    ContDiff ℝ ∞ (fun q : ℝ × Vec2 × ℝ => aa q.1 * bb q.2.1 * cc q.2.2 / W q.1 q.2.1 q.2.2) ∧
    HasCompactSupport
      (fun q : ℝ × Vec2 × ℝ => aa q.1 * bb q.2.1 * cc q.2.2 / W q.1 q.2.1 q.2.2) ∧
    tsupport (fun q : ℝ × Vec2 × ℝ => aa q.1 * bb q.2.1 * cc q.2.2 / W q.1 q.2.1 q.2.2) ⊆
      I₀ ×ˢ (ball2 rP₀ ×ˢ J) := by
  have hnum : ContDiff ℝ ∞ (fun q : ℝ × Vec2 × ℝ => aa q.1 * bb q.2.1 * cc q.2.2) :=
    ((haa.comp contDiff_fst).mul (hbb.comp (contDiff_fst.comp contDiff_snd))).mul
      (hcc.comp (contDiff_snd.comp contDiff_snd))
  have hnum_s := tsupport_packet_subset aa bb cc
  have hbox : tsupport aa ×ˢ (tsupport bb ×ˢ tsupport cc) ⊆ I₀ ×ˢ (ball2 rP₀ ×ˢ J) :=
    Set.prod_mono haa_s (Set.prod_mono hbb_s hcc_s)
  have hdiv_s :
      tsupport (fun q : ℝ × Vec2 × ℝ => aa q.1 * bb q.2.1 * cc q.2.2 / W q.1 q.2.1 q.2.2) ⊆
        tsupport aa ×ˢ (tsupport bb ×ˢ tsupport cc) := by
    refine (closure_mono fun q hq => ?_).trans hnum_s
    intro hzero
    exact hq (by simp only [hzero, zero_div])
  refine ⟨contDiff_div_of_tsupport (hI₀.prod ((isOpen_ball2_sep rP₀).prod hJ)) hnum
    (hnum_s.trans hbox) hW_sm (fun q hq => (hW_pos _ hq.1 _ hq.2.1 _ hq.2.2).ne'), ?_,
    hdiv_s.trans hbox⟩
  exact (haa_c.isCompact.prod (hbb_c.isCompact.prod hcc_c.isCompact)).of_isClosed_subset
    (isClosed_tsupport _) hdiv_s

/-- Two-variable fundamental lemma for product bumps: a function continuous on `I₁ × I₂` whose
integral against every smooth compactly supported product bump vanishes is zero on `I₁ × I₂`. -/
private lemma eq_zero_of_product_bump_integrals {I₁ I₂ : Set ℝ} (hI₁ : IsOpen I₁)
    (hI₂ : IsOpen I₂) {M : ℝ → ℝ → ℂ}
    (hM : ContinuousOn (fun p : ℝ × ℝ => M p.1 p.2) (I₁ ×ˢ I₂))
    (hzero : ∀ ψ₁ ψ₂ : ℝ → ℝ,
      ContDiff ℝ ∞ ψ₁ → HasCompactSupport ψ₁ → tsupport ψ₁ ⊆ I₁ →
      ContDiff ℝ ∞ ψ₂ → HasCompactSupport ψ₂ → tsupport ψ₂ ⊆ I₂ →
      ∫ θ₁ : ℝ, ∫ θ₂ : ℝ, ((ψ₁ θ₁ * ψ₂ θ₂ : ℝ) : ℂ) * M θ₁ θ₂ = 0)
    {θ₁₀ θ₂₀ : ℝ} (hθ₁ : θ₁₀ ∈ I₁) (hθ₂ : θ₂₀ ∈ I₂) : M θ₁₀ θ₂₀ = 0 := by
  by_contra hne
  set cc : ℂ := star (M θ₁₀ θ₂₀) with hcc
  have hopen : IsOpen (I₁ ×ˢ I₂) := hI₁.prod hI₂
  have hbase : 0 < (cc * M θ₁₀ θ₂₀).re := by
    have hsq : (cc * M θ₁₀ θ₂₀).re = Complex.normSq (M θ₁₀ θ₂₀) := by
      simp [hcc, Complex.normSq_apply]
    rw [hsq]
    exact Complex.normSq_pos.2 hne
  have hre : ContinuousOn (fun p : ℝ × ℝ => (cc * M p.1 p.2).re) (I₁ ×ˢ I₂) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hM)
  have hnhds : {p : ℝ × ℝ | p ∈ I₁ ×ˢ I₂ ∧ 0 < (cc * M p.1 p.2).re} ∈ 𝓝 (θ₁₀, θ₂₀) := by
    have hmem : I₁ ×ˢ I₂ ∈ 𝓝 (θ₁₀, θ₂₀) := hopen.mem_nhds ⟨hθ₁, hθ₂⟩
    exact Filter.inter_mem hmem ((hre.continuousAt hmem).eventually (lt_mem_nhds hbase))
  obtain ⟨S₁, hS₁, S₂, hS₂, hSS⟩ := mem_nhds_prod_iff.1 hnhds
  obtain ⟨ψ₁, hψ₁_s, hψ₁_c, hψ₁_sm, hψ₁_r, hψ₁_one⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) hS₁
  obtain ⟨ψ₂, hψ₂_s, hψ₂_c, hψ₂_sm, hψ₂_r, hψ₂_one⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) hS₂
  have hψ₁_I : tsupport ψ₁ ⊆ I₁ := fun x hx =>
    (hSS (Set.mk_mem_prod (hψ₁_s hx) (mem_of_mem_nhds hS₂))).1.1
  have hψ₂_I : tsupport ψ₂ ⊆ I₂ := fun x hx =>
    (hSS (Set.mk_mem_prod (mem_of_mem_nhds hS₁) (hψ₂_s hx))).1.2
  -- The bump-weighted function is globally continuous with compact support.
  set GG : ℝ × ℝ → ℂ := fun p => ((ψ₁ p.1 * ψ₂ p.2 : ℝ) : ℂ) * M p.1 p.2 with hGG
  have hGG_s : tsupport GG ⊆ tsupport ψ₁ ×ˢ tsupport ψ₂ := by
    refine closure_minimal (fun p hp => ?_)
      ((isClosed_tsupport ψ₁).prod (isClosed_tsupport ψ₂))
    have hprod : ψ₁ p.1 * ψ₂ p.2 ≠ 0 := by
      intro hz
      exact hp (by simp only [hGG, hz, Complex.ofReal_zero, zero_mul])
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hprod),
      subset_tsupport _ (right_ne_zero_of_mul hprod)⟩
  have hGG_c : HasCompactSupport GG :=
    (hψ₁_c.isCompact.prod hψ₂_c.isCompact).of_isClosed_subset (isClosed_tsupport _) hGG_s
  have hGG_cont : Continuous GG := by
    refine continuous_of_tsupport fun p hp => ?_
    have hpI : p ∈ I₁ ×ˢ I₂ := ⟨hψ₁_I (hGG_s hp).1, hψ₂_I (hGG_s hp).2⟩
    have hbump : Continuous fun p : ℝ × ℝ => ((ψ₁ p.1 * ψ₂ p.2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((hψ₁_sm.continuous.comp continuous_fst).mul (hψ₂_sm.continuous.comp continuous_snd))
    exact hbump.continuousAt.mul (hM.continuousAt (hopen.mem_nhds hpI))
  have hGG_int : Integrable GG (volume : Measure (ℝ × ℝ)) :=
    hGG_cont.integrable_of_hasCompactSupport hGG_c
  have hGG_zero : ∫ p : ℝ × ℝ, GG p = 0 := by
    rw [Measure.volume_eq_prod, integral_prod _ hGG_int]
    exact hzero ψ₁ ψ₂ hψ₁_sm hψ₁_c hψ₁_I hψ₂_sm hψ₂_c hψ₂_I
  -- Its rotated real part is nonnegative and positive at the base point.
  have hval : ∀ p : ℝ × ℝ,
      (cc * GG p).re = (ψ₁ p.1 * ψ₂ p.2) * (cc * M p.1 p.2).re := by
    intro p
    simp only [hGG]
    rw [mul_left_comm, Complex.re_ofReal_mul]
  have hpos : 0 < ∫ p : ℝ × ℝ, (cc * GG p).re := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (θ₁₀, θ₂₀))
      (Complex.continuous_re.comp (continuous_const.mul hGG_cont)) ?_ ?_ ?_
    · exact hGG_c.comp_left (g := fun z : ℂ => (cc * z).re) (by simp)
    · intro p
      change 0 ≤ (cc * GG p).re
      rw [hval]
      have hψ₁_nn : 0 ≤ ψ₁ p.1 := (hψ₁_r (Set.mem_range_self _)).1
      have hψ₂_nn : 0 ≤ ψ₂ p.2 := (hψ₂_r (Set.mem_range_self _)).1
      by_cases hp₁ : ψ₁ p.1 = 0
      · simp [hp₁]
      by_cases hp₂ : ψ₂ p.2 = 0
      · simp [hp₂]
      have hmem := hSS (Set.mk_mem_prod (hψ₁_s (subset_tsupport _ hp₁))
        (hψ₂_s (subset_tsupport _ hp₂)))
      exact mul_nonneg (mul_nonneg hψ₁_nn hψ₂_nn) hmem.2.le
    · rw [hval]
      simpa [hψ₁_one, hψ₂_one] using hbase.ne'
  have hre_int : ∫ p : ℝ × ℝ, (cc * GG p).re = (∫ p : ℝ × ℝ, cc * GG p).re :=
    integral_re (𝕜 := ℂ) (hGG_int.const_mul cc)
  rw [hre_int, integral_const_mul, hGG_zero, mul_zero, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

/-- Section 6.3 distributional packet separation & factored weight removal (handles arbitrary
`(E, P)`-distributions including energy atoms `δ(E - E₀)`, requiring NO pointwise `(E, P)` density!):
let `L : (ℝ → Vec2 → ℝ) → ℝ → ℝ → ℂ` be a functional on smooth compactly supported `(E, P)`-tests
whose evaluation on any fixed product test `(E, P) ↦ φ E * χ P` depends continuously on
`(θ₁, θ₂) ∈ I₁ × I₂`, and satisfies linearity in real scalar multiplication by angle factors:
  `L (fun E P => (ψ₁ θ₁ * ψ₂ θ₂) * h E P) θ₁ θ₂ = ((ψ₁ θ₁ * ψ₂ θ₂ : ℝ) : ℂ) * L h θ₁ θ₂`.
Let `W₁ : ℝ → Vec2 → ℝ → ℝ` and `W₂ : ℝ → Vec2 → ℝ → ℝ` be smooth (`ContDiff ℝ ∞`) and strictly
positive on `I₀ × ball2 rP₀ × I₁` (resp. `I₂`), representing the factored weights
`η(E) e^{-cE} J(E, P, θ₁)` and `η(E) e^{-cE} J(E, P, θ₂)`.
If for ALL smooth compactly supported packets `f : ℝ × Vec2 × ℝ → ℝ` (`tsupport ⊆ I₀ × ball2 rP₀ × I₁`)
and `g : ℝ × Vec2 × ℝ → ℝ` (`tsupport ⊆ I₀ × ball2 rP₀ × I₂`),
  `∫ θ₁, ∫ θ₂, L (fun E P => W₁ E P θ₁ * W₂ E P θ₂ * f (E, P, θ₁) * g (E, P, θ₂)) θ₁ θ₂ = 0`,
then for EVERY `θ₁ ∈ I₁`, `θ₂ ∈ I₂`, EVERY `χ ∈ C^∞_c(ball2 rP₀)`, and EVERY `φ ∈ C^∞_c(I₀)`,
  `L (fun E P => φ E * χ P) θ₁ θ₂ = 0`! -/
theorem sec6_distributional_packet_separation
    (I₀ I₁ I₂ : Set ℝ) (rP₀ : ℝ)
    (hI₀ : IsOpen I₀) (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hrP₀ : 0 < rP₀)
    (L : (ℝ → Vec2 → ℝ) → ℝ → ℝ → ℂ)
    (hL_cont : ∀ (φ : ℝ → ℝ) (χ : Vec2 → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I₀ →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
      ContinuousOn (fun p : ℝ × ℝ => L (fun E P => φ E * χ P) p.1 p.2) (I₁ ×ˢ I₂))
    (hL_smul : ∀ (h : ℝ → Vec2 → ℝ) (c : ℝ) (θ₁ θ₂ : ℝ),
      L (fun E P => c * h E P) θ₁ θ₂ = (c : ℂ) * L h θ₁ θ₂)
    (W₁ W₂ : ℝ → Vec2 → ℝ → ℝ)
    (hW₁_sm : ContDiffOn ℝ ∞ (fun q : ℝ × Vec2 × ℝ => W₁ q.1 q.2.1 q.2.2) (I₀ ×ˢ (ball2 rP₀ ×ˢ I₁)))
    (hW₂_sm : ContDiffOn ℝ ∞ (fun q : ℝ × Vec2 × ℝ => W₂ q.1 q.2.1 q.2.2) (I₀ ×ˢ (ball2 rP₀ ×ˢ I₂)))
    (hW₁_pos : ∀ E ∈ I₀, ∀ P ∈ ball2 rP₀, ∀ θ₁ ∈ I₁, 0 < W₁ E P θ₁)
    (hW₂_pos : ∀ E ∈ I₀, ∀ P ∈ ball2 rP₀, ∀ θ₂ ∈ I₂, 0 < W₂ E P θ₂)
    (hpair_zero : ∀ (f g : ℝ × Vec2 × ℝ → ℝ),
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ I₀ ×ˢ (ball2 rP₀ ×ˢ I₁) →
      ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ I₀ ×ˢ (ball2 rP₀ ×ˢ I₂) →
      ∫ θ₁ : ℝ, ∫ θ₂ : ℝ,
        L (fun E P => W₁ E P θ₁ * W₂ E P θ₂ * f (E, P, θ₁) * g (E, P, θ₂)) θ₁ θ₂ = 0) :
    ∀ θ₁ ∈ I₁, ∀ θ₂ ∈ I₂,
      ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I₀ →
        L (fun E P => φ E * χ P) θ₁ θ₂ = 0 := by
  -- For a nonpositive radius the disk is empty, so positivity of `rP₀` is not needed below.
  have _hrP₀ := hrP₀
  intro θ₁₀ hθ₁ θ₂₀ hθ₂ χ hχ_sm hχ_c hχ_s φ hφ_sm hφ_c hφ_s
  obtain ⟨gE, hgE_sm, hgE_c, hgE_s, hgE_one⟩ := exists_smooth_cutoff hφ_c.isCompact hI₀ hφ_s
  obtain ⟨gP, hgP_sm, hgP_c, hgP_s, hgP_one⟩ :=
    exists_smooth_cutoff hχ_c.isCompact (isOpen_ball2_sep rP₀) hχ_s
  have hφ_g : ∀ E, φ E * gE E = φ E := by
    intro E
    by_cases hE : φ E = 0
    · simp [hE]
    · rw [hgE_one E (subset_tsupport _ hE), mul_one]
  have hχ_g : ∀ P, χ P * gP P = χ P := by
    intro P
    by_cases hP : χ P = 0
    · simp [hP]
    · rw [hgP_one P (subset_tsupport _ hP), mul_one]
  refine eq_zero_of_product_bump_integrals (M := fun θ₁ θ₂ => L (fun E P => φ E * χ P) θ₁ θ₂)
    hI₁ hI₂ (hL_cont φ χ hφ_sm hφ_c hφ_s hχ_sm hχ_c hχ_s) ?_ hθ₁ hθ₂
  intro ψ₁ ψ₂ hψ₁_sm hψ₁_c hψ₁_s hψ₂_sm hψ₂_c hψ₂_s
  obtain ⟨hf_sm, hf_c, hf_s⟩ := weighted_packet_admissible hI₀ hI₁ hW₁_sm hW₁_pos
    hφ_sm hφ_c hφ_s hχ_sm hχ_c hχ_s hψ₁_sm hψ₁_c hψ₁_s
  obtain ⟨hg_sm, hg_c, hg_s⟩ := weighted_packet_admissible hI₀ hI₂ hW₂_sm hW₂_pos
    hgE_sm hgE_c hgE_s hgP_sm hgP_c hgP_s hψ₂_sm hψ₂_c hψ₂_s
  rw [← hpair_zero _ _ hf_sm hf_c hf_s hg_sm hg_c hg_s]
  refine integral_congr_ae (Eventually.of_forall fun θ₁ => ?_)
  refine integral_congr_ae (Eventually.of_forall fun θ₂ => ?_)
  dsimp only
  rw [← hL_smul (fun E P => φ E * χ P) (ψ₁ θ₁ * ψ₂ θ₂) θ₁ θ₂]
  congr 1
  funext E P
  -- Pointwise removal of both weights.
  by_cases hE : E ∈ I₀
  swap
  · simp [show φ E = 0 from image_eq_zero_of_notMem_tsupport fun hmem => hE (hφ_s hmem)]
  by_cases hP : P ∈ ball2 rP₀
  swap
  · simp [show χ P = 0 from image_eq_zero_of_notMem_tsupport fun hmem => hP (hχ_s hmem)]
  by_cases hT₁ : θ₁ ∈ I₁
  swap
  · simp [show ψ₁ θ₁ = 0 from image_eq_zero_of_notMem_tsupport fun hmem => hT₁ (hψ₁_s hmem)]
  by_cases hT₂ : θ₂ ∈ I₂
  swap
  · simp [show ψ₂ θ₂ = 0 from image_eq_zero_of_notMem_tsupport fun hmem => hT₂ (hψ₂_s hmem)]
  have hW₁_ne : W₁ E P θ₁ ≠ 0 := (hW₁_pos E hE P hP θ₁ hT₁).ne'
  have hW₂_ne : W₂ E P θ₂ ≠ 0 := (hW₂_pos E hE P hP θ₂ hT₂).ne'
  calc ψ₁ θ₁ * ψ₂ θ₂ * (φ E * χ P)
      = ψ₁ θ₁ * ψ₂ θ₂ * ((φ E * gE E) * (χ P * gP P)) := by rw [hφ_g, hχ_g]
    _ = _ := by field_simp

end
end IsingNontrivialScattering
