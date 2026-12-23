-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 2.3: Non-Vacuous Wave-Packet Spectral Support Inclusions -/

/-- The two-particle invariant mass is continuous in the pair of momenta. -/
private theorem continuous_twoParticleInvMass (m : ℝ) :
    Continuous fun p : Vec2 × Vec2 => twoParticleInvMass m p.1 p.2 := by
  unfold twoParticleInvMass omega normSq2 dot2 add2
  fun_prop

/-- The three-particle invariant mass is continuous in the triple of momenta. -/
private theorem continuous_threeParticleInvMass (m : ℝ) :
    Continuous fun p : Vec2 × Vec2 × Vec2 => threeParticleInvMass m p.1 p.2.1 p.2.2 := by
  unfold threeParticleInvMass omega normSq2 dot2 add2
  fun_prop

/-- For a continuous mass function `M`, every mass window around `M x₀` carries strictly positive
`L²` weight of some continuous compactly supported packet: take a tent function centred at `x₀`
whose support lies in the open preimage of the window. -/
private theorem exists_packet_pos_window {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasureOnCompacts ν]
    [ν.IsOpenPosMeasure] {M : X → ℝ} (hM : Continuous M) (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : X → ℝ, Continuous f ∧ HasCompactSupport f ∧
      0 < ∫ p in { p : X | M p ∈ Set.Ioo (M x₀ - ε) (M x₀ + ε) }, (f p) ^ 2 ∂ν := by
  have hU : IsOpen { p : X | M p ∈ Set.Ioo (M x₀ - ε) (M x₀ + ε) } := isOpen_Ioo.preimage hM
  have hx₀ : x₀ ∈ { p : X | M p ∈ Set.Ioo (M x₀ - ε) (M x₀ + ε) } :=
    ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let f : X → ℝ := fun p => max 0 (1 - dist p x₀ / r)
  have hf_cont : Continuous f := by fun_prop
  have hf_zero : ∀ p, p ∉ Metric.ball x₀ r → f p = 0 := by
    intro p hp
    have hdist : r ≤ dist p x₀ := not_lt.mp hp
    have hratio : 1 ≤ dist p x₀ / r := (one_le_div hr).mpr hdist
    exact max_eq_left (by linarith)
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_closedBall x₀ r)
      fun p hp => hf_zero p fun hmem => hp (Metric.ball_subset_closedBall hmem)
  have hf_center : f x₀ = 1 := by simp [f]
  refine ⟨f, hf_cont, hf_supp, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    fun p hp => by rw [hf_zero p fun hmem => hp (hball hmem)]; norm_num]
  have hsq_supp : HasCompactSupport fun p => (f p) ^ 2 :=
    hf_supp.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  exact (hf_cont.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x₀) hsq_supp
    (fun p => sq_nonneg (f p)) (by simp [hf_center])

/-- Non-vacuous wave-packet spectral support inclusions:
here `evenWeight f I` (resp. `oddWeight f I`) explicitly depends on the packet `f` (representing
`‖E_even(I) (W_in f)‖²`, which equals `∫_{M p ∈ I} (f p)² dp` by energy-momentum intertwining of
the scattering isometries `W_±` and spin-flip parity `J (W_± f) = (-1)^n W_± f`), and
`evenSpec` (resp. `oddSpec`) is the set of masses `μ` for which every open neighborhood
`(μ - ε, μ + ε)` carries strictly positive spectral weight for some continuous compactly
supported packet `f`.
Non-vacuity is immediate (setting `evenWeight f I := ∫_{M p ∈ I} (f p)^2` satisfies the hypothesis
with equality). -/
theorem sec2_nonvacuous_wave_packet_spectral_support
    (m : ℝ) (hm : 0 < m)
    (evenWeight : (Vec2 × Vec2 → ℝ) → Set ℝ → ℝ)
    (oddWeight : (Vec2 × Vec2 × Vec2 → ℝ) → Set ℝ → ℝ)
    (heven_intertwine : ∀ (I : Set ℝ) (f : Vec2 × Vec2 → ℝ),
      Continuous f → HasCompactSupport f →
      ∫ p in { p : Vec2 × Vec2 | twoParticleInvMass m p.1 p.2 ∈ I }, (f p) ^ 2 ≤ evenWeight f I)
    (hodd_intertwine : ∀ (I : Set ℝ) (f : Vec2 × Vec2 × Vec2 → ℝ),
      Continuous f → HasCompactSupport f →
      ∫ p in { p : Vec2 × Vec2 × Vec2 | threeParticleInvMass m p.1 p.2.1 p.2.2 ∈ I }, (f p) ^ 2 ≤ oddWeight f I) :
    let evenSpec : Set ℝ :=
      { μ : ℝ | ∀ ε > 0, ∃ f : Vec2 × Vec2 → ℝ, Continuous f ∧ HasCompactSupport f ∧
        0 < evenWeight f (Set.Ioo (μ - ε) (μ + ε)) }
    let oddSpec : Set ℝ :=
      { μ : ℝ | ∀ ε > 0, ∃ f : Vec2 × Vec2 × Vec2 → ℝ, Continuous f ∧ HasCompactSupport f ∧
        0 < oddWeight f (Set.Ioo (μ - ε) (μ + ε)) }
    (∀ p₁ p₂ : Vec2, twoParticleInvMass m p₁ p₂ ∈ evenSpec) ∧
    (∀ p₁ p₂ p₃ : Vec2, threeParticleInvMass m p₁ p₂ p₃ ∈ oddSpec) := by
  -- Positivity of the mass is part of the physical setting; the support inclusions hold without it.
  have _ := hm
  intro evenSpec oddSpec
  refine ⟨fun p₁ p₂ ε hε => ?_, fun p₁ p₂ p₃ ε hε => ?_⟩
  · obtain ⟨f, hf_cont, hf_supp, hf_pos⟩ :=
      exists_packet_pos_window volume (continuous_twoParticleInvMass m) (p₁, p₂) hε
    exact ⟨f, hf_cont, hf_supp, hf_pos.trans_le (heven_intertwine _ f hf_cont hf_supp)⟩
  · have hpair : (volume : Measure (Vec2 × Vec2)).IsOpenPosMeasure :=
      Measure.prod.instIsOpenPosMeasure
    have htriple : (volume : Measure (Vec2 × Vec2 × Vec2)).IsOpenPosMeasure :=
      Measure.prod.instIsOpenPosMeasure
    obtain ⟨f, hf_cont, hf_supp, hf_pos⟩ :=
      exists_packet_pos_window volume (continuous_threeParticleInvMass m) (p₁, p₂, p₃) hε
    exact ⟨f, hf_cont, hf_supp, hf_pos.trans_le (hodd_intertwine _ f hf_cont hf_supp)⟩

/-- Smooth compactly supported nonnegative 1D bump centered at `c` with radius `r > 0`, equal to
`1` at `c` and vanishing outside `(c - r, c + r)`. -/
private noncomputable def bump1D (c r : ℝ) (hr : 0 < r) : ContDiffBump c :=
  { rIn := r / 2, rOut := r, rIn_pos := half_pos hr, rIn_lt_rOut := half_lt_self hr }

private lemma bump1D_contDiff (c r : ℝ) (hr : 0 < r) : ContDiff ℝ ∞ (bump1D c r hr) :=
  (bump1D c r hr).contDiff

private lemma bump1D_nonneg (c r : ℝ) (hr : 0 < r) (x : ℝ) : 0 ≤ bump1D c r hr x :=
  (bump1D c r hr).nonneg

private lemma bump1D_center (c r : ℝ) (hr : 0 < r) : bump1D c r hr c = 1 :=
  (bump1D c r hr).one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)

private lemma bump1D_zero_of_ge (c r : ℝ) (hr : 0 < r) {x : ℝ} (hx : r ≤ |x - c|) :
    bump1D c r hr x = 0 :=
  (bump1D c r hr).zero_of_le_dist (by rwa [Real.dist_eq])

private noncomputable def bumpVec2 (q : Vec2) (r : ℝ) (hr : 0 < r) (p : Vec2) : ℝ :=
  bump1D q.1 r hr p.1 * bump1D q.2 r hr p.2

private lemma bumpVec2_contDiff (q : Vec2) (r : ℝ) (hr : 0 < r) : ContDiff ℝ ∞ (bumpVec2 q r hr) :=
  ((bump1D_contDiff q.1 r hr).comp contDiff_fst).mul ((bump1D_contDiff q.2 r hr).comp contDiff_snd)

private lemma bumpVec2_zero_of_not_ball (q : Vec2) (r : ℝ) (hr : 0 < r) {p : Vec2}
    (hp : p ∉ Metric.ball q r) : bumpVec2 q r hr p = 0 := by
  rw [Metric.mem_ball, Prod.dist_eq, not_lt, le_max_iff] at hp
  rcases hp with h | h
  · simp [bumpVec2, bump1D_zero_of_ge _ _ _ (by simpa [Real.dist_eq] using h)]
  · simp [bumpVec2, bump1D_zero_of_ge _ _ _ (by simpa [Real.dist_eq] using h)]

private lemma bumpVec2_tsupport_subset (q : Vec2) (r : ℝ) (hr : 0 < r) :
    tsupport (bumpVec2 q r hr) ⊆ Metric.closedBall q r :=
  closure_minimal
    (fun _ hp => Metric.ball_subset_closedBall (by by_contra h; exact hp (bumpVec2_zero_of_not_ball q r hr h)))
    Metric.isClosed_closedBall

private lemma bumpVec2_hasCompactSupport (q : Vec2) (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (bumpVec2 q r hr) :=
  HasCompactSupport.intro (isCompact_closedBall q r) fun _ hp =>
    bumpVec2_zero_of_not_ball q r hr fun hmem => hp (Metric.ball_subset_closedBall hmem)

private lemma bumpVec2_center (q : Vec2) (r : ℝ) (hr : 0 < r) : bumpVec2 q r hr q = 1 := by
  simp [bumpVec2, bump1D_center]

private lemma disjoint_closedBall_of_lt {q₁ q₂ : Vec2} {r : ℝ}
    (hr : 2 * r < dist q₁ q₂) : Disjoint (Metric.closedBall q₁ r) (Metric.closedBall q₂ r) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 : dist q₁ x ≤ r := by rwa [dist_comm]
  have h2 : dist x q₂ ≤ r := hx₂
  linarith [dist_triangle q₁ x q₂]

/-- Disjoint-support smooth (`C^∞_c`) product wave-packet spectral support inclusions on open
intervals (`Section 2.3`):
given Haag–Ruelle intertwining `evenWeight h₁ h₂ (Ioo a b) = ∫_{M₂ ∈ (a,b)} (h₁ p₁ h₂ p₂)²` for
smooth compactly supported product packets with pairwise disjoint supports (and similarly
`oddWeight h₁ h₂ h₃ (Ioo a b)` for three pairwise disjoint packets), together with mapping positive
spectral weight on every open neighborhood `(μ - ε, μ + ε)` into `evenSpec` (resp. `oddSpec`),
proves `twoParticleInvMass m p₁ p₂ ∈ evenSpec` and `threeParticleInvMass m p₁ p₂ p₃ ∈ oddSpec`
for all momenta (including coincident momenta, by perturbing within the open mass window). -/
theorem sec2_disjoint_product_wave_packet_spectral_support
    (m : ℝ) (hm : 0 < m)
    (evenSpec oddSpec : Set ℝ)
    (evenWeight : (Vec2 → ℝ) → (Vec2 → ℝ) → Set ℝ → ℝ)
    (oddWeight : (Vec2 → ℝ) → (Vec2 → ℝ) → (Vec2 → ℝ) → Set ℝ → ℝ)
    (heven_intertwine : ∀ (a b : ℝ) (h₁ h₂ : Vec2 → ℝ),
      ContDiff ℝ ∞ h₁ → ContDiff ℝ ∞ h₂ → HasCompactSupport h₁ → HasCompactSupport h₂ →
      Disjoint (tsupport h₁) (tsupport h₂) →
      evenWeight h₁ h₂ (Set.Ioo a b) =
        ∫ p in { p : Vec2 × Vec2 | twoParticleInvMass m p.1 p.2 ∈ Set.Ioo a b }, (h₁ p.1 * h₂ p.2) ^ 2)
    (hodd_intertwine : ∀ (a b : ℝ) (h₁ h₂ h₃ : Vec2 → ℝ),
      ContDiff ℝ ∞ h₁ → ContDiff ℝ ∞ h₂ → ContDiff ℝ ∞ h₃ →
      HasCompactSupport h₁ → HasCompactSupport h₂ → HasCompactSupport h₃ →
      Disjoint (tsupport h₁) (tsupport h₂) → Disjoint (tsupport h₁) (tsupport h₃) →
      Disjoint (tsupport h₂) (tsupport h₃) →
      oddWeight h₁ h₂ h₃ (Set.Ioo a b) =
        ∫ p in { p : Vec2 × Vec2 × Vec2 | threeParticleInvMass m p.1 p.2.1 p.2.2 ∈ Set.Ioo a b },
          (h₁ p.1 * h₂ p.2.1 * h₃ p.2.2) ^ 2)
    (heven_supp : ∀ μ : ℝ, (∀ ε > 0, ∃ h₁ h₂ : Vec2 → ℝ,
      ContDiff ℝ ∞ h₁ ∧ ContDiff ℝ ∞ h₂ ∧ HasCompactSupport h₁ ∧ HasCompactSupport h₂ ∧
      Disjoint (tsupport h₁) (tsupport h₂) ∧
      0 < evenWeight h₁ h₂ (Set.Ioo (μ - ε) (μ + ε))) → μ ∈ evenSpec)
    (hodd_supp : ∀ μ : ℝ, (∀ ε > 0, ∃ h₁ h₂ h₃ : Vec2 → ℝ,
      ContDiff ℝ ∞ h₁ ∧ ContDiff ℝ ∞ h₂ ∧ ContDiff ℝ ∞ h₃ ∧
      HasCompactSupport h₁ ∧ HasCompactSupport h₂ ∧ HasCompactSupport h₃ ∧
      Disjoint (tsupport h₁) (tsupport h₂) ∧ Disjoint (tsupport h₁) (tsupport h₃) ∧
      Disjoint (tsupport h₂) (tsupport h₃) ∧
      0 < oddWeight h₁ h₂ h₃ (Set.Ioo (μ - ε) (μ + ε))) → μ ∈ oddSpec) :
    (∀ p₁ p₂ : Vec2, twoParticleInvMass m p₁ p₂ ∈ evenSpec) ∧
    (∀ p₁ p₂ p₃ : Vec2, threeParticleInvMass m p₁ p₂ p₃ ∈ oddSpec) := by
  have _ := hm
  refine ⟨fun p₁ p₂ => heven_supp _ fun ε hε => ?_, fun p₁ p₂ p₃ => hodd_supp _ fun ε hε => ?_⟩
  · set U : Set (Vec2 × Vec2) :=
      { p | twoParticleInvMass m p.1 p.2 ∈ Set.Ioo (twoParticleInvMass m p₁ p₂ - ε) (twoParticleInvMass m p₁ p₂ + ε) }
    have hU : IsOpen U := isOpen_Ioo.preimage (continuous_twoParticleInvMass m)
    obtain ⟨δ, hδ, hballδ⟩ := Metric.isOpen_iff.mp hU (p₁, p₂) ⟨by linarith, by linarith⟩
    let q₁ : Vec2 := p₁
    let q₂ : Vec2 := if p₁ = p₂ then (p₂.1 + δ / 2, p₂.2) else p₂
    have hq_ne : q₁ ≠ q₂ := by
      dsimp only [q₁, q₂]
      split_ifs with h
      · intro heq
        have hfst : p₁.1 = p₂.1 + δ / 2 := congrArg Prod.fst heq
        rw [h] at hfst; linarith
      · exact h
    have hq_mem : (q₁, q₂) ∈ U := by
      apply hballδ
      rw [Metric.mem_ball, Prod.dist_eq]
      dsimp only [q₁, q₂]
      split_ifs with h
      · rw [dist_self, max_eq_right dist_nonneg, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
          Real.dist_eq]
        have : p₂.1 + δ / 2 - p₂.1 = δ / 2 := by ring
        rw [this, abs_of_pos (half_pos hδ)]; linarith
      · simp [hδ]
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hU (q₁, q₂) hq_mem
    have hdist_pos : 0 < dist q₁ q₂ := dist_pos.mpr hq_ne
    let r : ℝ := min r₀ (dist q₁ q₂ / 3)
    have hr : 0 < r := lt_min hr₀ (by positivity)
    have hr_le : r ≤ r₀ := min_le_left _ _
    have hdisj : Disjoint (tsupport (bumpVec2 q₁ r hr)) (tsupport (bumpVec2 q₂ r hr)) :=
      (disjoint_closedBall_of_lt (by have := min_le_right r₀ (dist q₁ q₂ / 3); linarith)).mono
        (bumpVec2_tsupport_subset q₁ r hr) (bumpVec2_tsupport_subset q₂ r hr)
    refine ⟨bumpVec2 q₁ r hr, bumpVec2 q₂ r hr,
      bumpVec2_contDiff q₁ r hr, bumpVec2_contDiff q₂ r hr,
      bumpVec2_hasCompactSupport q₁ r hr, bumpVec2_hasCompactSupport q₂ r hr, hdisj, ?_⟩
    rw [heven_intertwine _ _ _ _ (bumpVec2_contDiff _ _ _) (bumpVec2_contDiff _ _ _)
      (bumpVec2_hasCompactSupport _ _ _) (bumpVec2_hasCompactSupport _ _ _) hdisj]
    let f : Vec2 × Vec2 → ℝ := fun p => bumpVec2 q₁ r hr p.1 * bumpVec2 q₂ r hr p.2
    have hf_cont : Continuous f :=
      ((bumpVec2_contDiff q₁ r hr).continuous.comp continuous_fst).mul
        ((bumpVec2_contDiff q₂ r hr).continuous.comp continuous_snd)
    have hf_zero : ∀ p : Vec2 × Vec2, p ∉ Metric.ball (q₁, q₂) r → f p = 0 := by
      intro p hp
      rw [Metric.mem_ball, Prod.dist_eq, not_lt, le_max_iff] at hp
      rcases hp with h | h
      · simp [f, bumpVec2_zero_of_not_ball q₁ r hr (by rw [Metric.mem_ball, not_lt]; exact h)]
      · simp [f, bumpVec2_zero_of_not_ball q₂ r hr (by rw [Metric.mem_ball, not_lt]; exact h)]
    have hf_supp : HasCompactSupport f :=
      HasCompactSupport.intro (isCompact_closedBall (q₁, q₂) r) fun p hp =>
        hf_zero p fun hmem => hp (Metric.ball_subset_closedBall hmem)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      change (f p) ^ 2 = 0
      rw [hf_zero p fun hmem => hp (hball (Metric.ball_subset_ball hr_le hmem))]; norm_num]
    have hsq_supp : HasCompactSupport fun p => (f p) ^ 2 :=
      hf_supp.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    exact (hf_cont.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (q₁, q₂))
      hsq_supp (fun p => sq_nonneg (f p)) (by change (f (q₁, q₂)) ^ 2 ≠ 0; simp [f, bumpVec2_center])
  · set U : Set (Vec2 × Vec2 × Vec2) :=
      { p | threeParticleInvMass m p.1 p.2.1 p.2.2 ∈
          Set.Ioo (threeParticleInvMass m p₁ p₂ p₃ - ε) (threeParticleInvMass m p₁ p₂ p₃ + ε) }
    have hU : IsOpen U := isOpen_Ioo.preimage (continuous_threeParticleInvMass m)
    obtain ⟨δ, hδ, hballδ⟩ := Metric.isOpen_iff.mp hU (p₁, p₂, p₃) ⟨by linarith, by linarith⟩
    let q₁ : Vec2 := p₁
    let q₂ : Vec2 := if p₂ = q₁ then (p₂.1 + δ / 4, p₂.2) else p₂
    let a₃ : Vec2 := p₃
    let b₃ : Vec2 := (p₃.1 + δ / 4, p₃.2)
    let c₃ : Vec2 := (p₃.1 + δ / 2, p₃.2)
    let q₃ : Vec2 := if a₃ ≠ q₁ ∧ a₃ ≠ q₂ then a₃ else if b₃ ≠ q₁ ∧ b₃ ≠ q₂ then b₃ else c₃
    have hq12 : q₁ ≠ q₂ := by
      dsimp only [q₁, q₂]; split_ifs with h
      · intro heq; have hfst := congrArg Prod.fst heq; rw [h] at hfst; linarith
      · exact fun heq => h heq.symm
    have hab : a₃ ≠ b₃ := fun heq => by have := congrArg Prod.fst heq; dsimp only [a₃, b₃] at this; linarith
    have hac : a₃ ≠ c₃ := fun heq => by have := congrArg Prod.fst heq; dsimp only [a₃, c₃] at this; linarith
    have hbc : b₃ ≠ c₃ := fun heq => by have := congrArg Prod.fst heq; dsimp only [b₃, c₃] at this; linarith
    have hq3_ne : q₃ ≠ q₁ ∧ q₃ ≠ q₂ := by
      dsimp only [q₃]
      split_ifs with h1 h2
      · exact h1
      · exact h2
      · push Not at h1 h2
        constructor <;> intro heq
        · rcases em (a₃ = q₁) with ha1 | ha1
          · exact hac (ha1.trans heq.symm)
          · have ha2 : a₃ = q₂ := h1 ha1
            rcases em (b₃ = q₁) with hb1 | hb1
            · exact hbc (hb1.trans heq.symm)
            · exact hab (ha2.trans (h2 hb1).symm)
        · rcases em (a₃ = q₁) with ha1 | ha1
          · rcases em (b₃ = q₁) with hb1 | hb1
            · exact hab (ha1.trans hb1.symm)
            · exact hbc ((h2 hb1).trans heq.symm)
          · exact hac ((h1 ha1).trans heq.symm)
    have hq13 : q₁ ≠ q₃ := hq3_ne.1.symm
    have hq23 : q₂ ≠ q₃ := hq3_ne.2.symm
    have hdist_shift : ∀ (p : Vec2) (t : ℝ), 0 ≤ t → t < δ → dist (p.1 + t, p.2) p < δ := by
      intro p t ht htd
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      have : p.1 + t - p.1 = t := by ring
      rw [this, abs_of_nonneg ht]; exact htd
    have hq_mem : (q₁, q₂, q₃) ∈ U := by
      apply hballδ
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [q₁] using hδ, ?_⟩
      change dist (q₂, q₃) (p₂, p₃) < δ
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · dsimp only [q₂]; split_ifs
        · exact hdist_shift p₂ (δ / 4) (by positivity) (by linarith)
        · simpa using hδ
      · dsimp only [q₃]; split_ifs
        · simpa [a₃] using hδ
        · exact hdist_shift p₃ (δ / 4) (by positivity) (by linarith)
        · exact hdist_shift p₃ (δ / 2) (by positivity) (by linarith)
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hU (q₁, q₂, q₃) hq_mem
    have hd12 : 0 < dist q₁ q₂ := dist_pos.mpr hq12
    have hd13 : 0 < dist q₁ q₃ := dist_pos.mpr hq13
    have hd23 : 0 < dist q₂ q₃ := dist_pos.mpr hq23
    let dmin : ℝ := min (dist q₁ q₂) (min (dist q₁ q₃) (dist q₂ q₃))
    have hdmin : 0 < dmin := lt_min hd12 (lt_min hd13 hd23)
    let r : ℝ := min r₀ (dmin / 3)
    have hr : 0 < r := lt_min hr₀ (by positivity)
    have hr_le : r ≤ r₀ := min_le_left _ _
    have hr_dmin : 2 * r < dmin := by have := min_le_right r₀ (dmin / 3); linarith
    have hdisj12 : Disjoint (tsupport (bumpVec2 q₁ r hr)) (tsupport (bumpVec2 q₂ r hr)) :=
      (disjoint_closedBall_of_lt (lt_of_lt_of_le hr_dmin (min_le_left _ _))).mono
        (bumpVec2_tsupport_subset q₁ r hr) (bumpVec2_tsupport_subset q₂ r hr)
    have hdisj13 : Disjoint (tsupport (bumpVec2 q₁ r hr)) (tsupport (bumpVec2 q₃ r hr)) :=
      (disjoint_closedBall_of_lt (lt_of_lt_of_le hr_dmin ((min_le_right _ _).trans (min_le_left _ _)))).mono
        (bumpVec2_tsupport_subset q₁ r hr) (bumpVec2_tsupport_subset q₃ r hr)
    have hdisj23 : Disjoint (tsupport (bumpVec2 q₂ r hr)) (tsupport (bumpVec2 q₃ r hr)) :=
      (disjoint_closedBall_of_lt (lt_of_lt_of_le hr_dmin ((min_le_right _ _).trans (min_le_right _ _)))).mono
        (bumpVec2_tsupport_subset q₂ r hr) (bumpVec2_tsupport_subset q₃ r hr)
    refine ⟨bumpVec2 q₁ r hr, bumpVec2 q₂ r hr, bumpVec2 q₃ r hr,
      bumpVec2_contDiff q₁ r hr, bumpVec2_contDiff q₂ r hr, bumpVec2_contDiff q₃ r hr,
      bumpVec2_hasCompactSupport q₁ r hr, bumpVec2_hasCompactSupport q₂ r hr, bumpVec2_hasCompactSupport q₃ r hr,
      hdisj12, hdisj13, hdisj23, ?_⟩
    rw [hodd_intertwine _ _ _ _ _ (bumpVec2_contDiff _ _ _) (bumpVec2_contDiff _ _ _) (bumpVec2_contDiff _ _ _)
      (bumpVec2_hasCompactSupport _ _ _) (bumpVec2_hasCompactSupport _ _ _) (bumpVec2_hasCompactSupport _ _ _)
      hdisj12 hdisj13 hdisj23]
    let g : Vec2 × Vec2 × Vec2 → ℝ := fun p => bumpVec2 q₁ r hr p.1 * bumpVec2 q₂ r hr p.2.1 * bumpVec2 q₃ r hr p.2.2
    have hg_cont : Continuous g :=
      (((bumpVec2_contDiff q₁ r hr).continuous.comp continuous_fst).mul
        ((bumpVec2_contDiff q₂ r hr).continuous.comp (continuous_fst.comp continuous_snd))).mul
        ((bumpVec2_contDiff q₃ r hr).continuous.comp (continuous_snd.comp continuous_snd))
    have hg_zero : ∀ p : Vec2 × Vec2 × Vec2, p ∉ Metric.ball (q₁, q₂, q₃) r → g p = 0 := by
      intro p hp
      rw [Metric.mem_ball, Prod.dist_eq, not_lt, le_max_iff] at hp
      rcases hp with h | h
      · simp [g, bumpVec2_zero_of_not_ball q₁ r hr (by rw [Metric.mem_ball, not_lt]; exact h)]
      · have h' : r ≤ max (dist p.2.1 q₂) (dist p.2.2 q₃) := by simpa [Prod.dist_eq] using h
        rw [le_max_iff] at h'
        rcases h' with h2 | h3
        · simp [g, bumpVec2_zero_of_not_ball q₂ r hr (by rw [Metric.mem_ball, not_lt]; exact h2)]
        · simp [g, bumpVec2_zero_of_not_ball q₃ r hr (by rw [Metric.mem_ball, not_lt]; exact h3)]
    have hg_supp : HasCompactSupport g :=
      HasCompactSupport.intro (isCompact_closedBall (q₁, q₂, q₃) r) fun p hp =>
        hg_zero p fun hmem => hp (Metric.ball_subset_closedBall hmem)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      change (g p) ^ 2 = 0
      rw [hg_zero p fun hmem => hp (hball (Metric.ball_subset_ball hr_le hmem))]; norm_num]
    have hpair : (volume : Measure (Vec2 × Vec2)).IsOpenPosMeasure := Measure.prod.instIsOpenPosMeasure
    have htriple : (volume : Measure (Vec2 × Vec2 × Vec2)).IsOpenPosMeasure := Measure.prod.instIsOpenPosMeasure
    have hsq_supp : HasCompactSupport fun p => (g p) ^ 2 :=
      hg_supp.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    exact (hg_cont.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (q₁, q₂, q₃))
      hsq_supp (fun p => sq_nonneg (g p)) (by change (g (q₁, q₂, q₃)) ^ 2 ≠ 0; simp [g, bumpVec2_center])

/-- Continuity of spin-flip parity under strong limits of asymptotic wave states:
if `J : H →L[ℝ] H` satisfies `J (u τ) = (-1)^n • u τ` and `u τ → w`, then `J w = (-1)^n • w`. -/
private lemma wave_map_spin_parity_lim
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : H →L[ℝ] H) (n : ℕ) (u : ℝ → H) (w : H)
    (hparity : ∀ τ : ℝ, J (u τ) = ((-1 : ℝ) ^ n) • u τ)
    (htendsto : Tendsto u atTop (nhds w)) :
    J w = ((-1 : ℝ) ^ n) • w := by
  have hleft : Tendsto (fun τ => J (u τ)) atTop (nhds (J w)) :=
    (J.continuous.tendsto w).comp htendsto
  have hright : Tendsto (fun τ => J (u τ)) atTop (nhds (((-1 : ℝ) ^ n) • w)) := by
    simp_rw [hparity]
    exact htendsto.const_smul _
  exact tendsto_nhds_unique hleft hright

/-- Full Section 2.3 spin-parity and disjoint-support product wave-packet spectral inclusions:
derives `J (W₂ h₁ h₂) = W₂ h₁ h₂` and `J (W₃ h₁ h₂ h₃) = -W₃ h₁ h₂ h₃` from products of two/three
odd interpolating fields on the flip-invariant vacuum `Ω_vac` via strong-limit parity preservation,
then derives `twoParticleInvMass m p₁ p₂ ∈ S.evenSpec` and `threeParticleInvMass m p₁ p₂ p₃ ∈ S.oddSpec`. -/
theorem sec2_oddSpectrum_wave_packet_inclusions (S : OddSpectrumSystem) :
    (∀ p₁ p₂ : Vec2, twoParticleInvMass S.m p₁ p₂ ∈ S.evenSpec) ∧
    (∀ p₁ p₂ p₃ : Vec2, threeParticleInvMass S.m p₁ p₂ p₃ ∈ S.oddSpec) := by
  let J_clm : S.H →L[ℝ] S.H := ⟨⟨⟨S.J, S.hJ_add⟩, S.hJ_smul⟩, S.hJ_cont⟩
  have hW₂_even : ∀ h₁ h₂ : Vec2 → ℝ, ContDiff ℝ ∞ h₁ → ContDiff ℝ ∞ h₂ →
      HasCompactSupport h₁ → HasCompactSupport h₂ → Disjoint (tsupport h₁) (tsupport h₂) →
      S.J (S.W₂ h₁ h₂) = S.W₂ h₁ h₂ ∧ inner ℝ (S.W₂ h₁ h₂) S.Ω_vac = 0 := by
    intro h₁ h₂ hh₁_sm hh₂_sm hh₁_supp hh₂_supp hdisj
    obtain ⟨⟨u, hu_prod, hu_lim⟩, hvac, -⟩ :=
      S.hW₂_haag h₁ h₂ hh₁_sm hh₂_sm hh₁_supp hh₂_supp hdisj
    have hpar : ∀ τ : ℝ, J_clm (u τ) = ((-1 : ℝ) ^ 2) • u τ := fun τ => by
      obtain ⟨A₁, A₂, hA₁, hA₂, hu⟩ := hu_prod τ
      change S.J (u τ) = _
      rw [hu, (hA₁ _).2, (hA₂ _).2, S.hJ_vac, (hA₁ _).1, neg_neg]
      norm_num
    have hJeq := wave_map_spin_parity_lim J_clm 2 u (S.W₂ h₁ h₂) hpar hu_lim
    refine ⟨?_, hvac⟩
    simpa [J_clm] using hJeq
  have hW₃_odd : ∀ h₁ h₂ h₃ : Vec2 → ℝ, ContDiff ℝ ∞ h₁ → ContDiff ℝ ∞ h₂ → ContDiff ℝ ∞ h₃ →
      HasCompactSupport h₁ → HasCompactSupport h₂ → HasCompactSupport h₃ →
      Disjoint (tsupport h₁) (tsupport h₂) → Disjoint (tsupport h₁) (tsupport h₃) →
      Disjoint (tsupport h₂) (tsupport h₃) →
      S.J (S.W₃ h₁ h₂ h₃) = -(S.W₃ h₁ h₂ h₃) := by
    intro h₁ h₂ h₃ hh₁_sm hh₂_sm hh₃_sm hh₁_supp hh₂_supp hh₃_supp hd12 hd13 hd23
    obtain ⟨⟨u, hu_prod, hu_lim⟩, -⟩ :=
      S.hW₃_haag h₁ h₂ h₃ hh₁_sm hh₂_sm hh₃_sm hh₁_supp hh₂_supp hh₃_supp hd12 hd13 hd23
    have hpar : ∀ τ : ℝ, J_clm (u τ) = ((-1 : ℝ) ^ 3) • u τ := fun τ => by
      obtain ⟨A₁, A₂, A₃, hA₁, hA₂, hA₃, hu⟩ := hu_prod τ
      change S.J (u τ) = _
      rw [hu, (hA₁ _).2, (hA₂ _).2, (hA₃ _).2, S.hJ_vac, (hA₂ _).1, (hA₁ _).1, neg_neg,
        (hA₁ _).1]
      norm_num
    have hJeq := wave_map_spin_parity_lim J_clm 3 u (S.W₃ h₁ h₂ h₃) hpar hu_lim
    have hpow : ((-1 : ℝ) ^ 3) = -1 := by norm_num
    change S.J (S.W₃ h₁ h₂ h₃) = ((-1 : ℝ) ^ 3) • S.W₃ h₁ h₂ h₃ at hJeq
    rwa [hpow, neg_one_smul] at hJeq
  refine sec2_disjoint_product_wave_packet_spectral_support S.m S.hm_pos S.evenSpec S.oddSpec
    (fun h₁ h₂ I => S.massWeight (S.W₂ h₁ h₂) I) (fun h₁ h₂ h₃ I => S.massWeight (S.W₃ h₁ h₂ h₃) I)
    (fun a b h₁ h₂ hh₁ hh₂ hs₁ hs₂ hd => (S.hW₂_haag h₁ h₂ hh₁ hh₂ hs₁ hs₂ hd).2.2 a b)
    (fun a b h₁ h₂ h₃ hh₁ hh₂ hh₃ hs₁ hs₂ hs₃ hd12 hd13 hd23 =>
      (S.hW₃_haag h₁ h₂ h₃ hh₁ hh₂ hh₃ hs₁ hs₂ hs₃ hd12 hd13 hd23).2 a b)
    (fun μ hμ ε hε => ?_) (fun μ hμ ε hε => ?_)
  · obtain ⟨h₁, h₂, hh₁, hh₂, hs₁, hs₂, hd, hpos⟩ := hμ ε hε
    obtain ⟨hJe, hvo⟩ := hW₂_even h₁ h₂ hh₁ hh₂ hs₁ hs₂ hd
    exact ⟨S.W₂ h₁ h₂, hJe, hvo, hpos⟩
  · obtain ⟨h₁, h₂, h₃, hh₁, hh₂, hh₃, hs₁, hs₂, hs₃, hd12, hd13, hd23, hpos⟩ := hμ ε hε
    exact ⟨S.W₃ h₁ h₂ h₃, hW₃_odd h₁ h₂ h₃ hh₁ hh₂ hh₃ hs₁ hs₂ hs₃ hd12 hd13 hd23, hpos⟩

end
end IsingNontrivialScattering
