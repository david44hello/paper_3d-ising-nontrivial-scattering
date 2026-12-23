-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec6FiniteTimeJump
import IsingNontrivialScattering.Proofs.Sec6ClearedInversion
import IsingNontrivialScattering.Proofs.Sec6ComplexBoost
import IsingNontrivialScattering.Proofs.Sec6LSZFromFixedDisk
import IsingNontrivialScattering.Proofs.Sec6Oscillatory
import IsingNontrivialScattering.Proofs.Sec6PolydiskCoeffsFromLSZ
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.3: Double-Pole Representation of `testedJump` and Distributional Packet Separation

1. `sec6_testedJump_pole_representation`: proves that for `S : LSZDoubleSystem`, on every physical
   patch `(I₀, rP₀)` inside the analyticity window `(eps_eff, rP_eff)`, the tested jump
   `testedJump S c η f g τ ε` of `S.FTest` converges as `ε → 0⁺` to
   `((2π)⁶ (2πi))⁻¹ (poleMinus2D U τ - polePlus2D D τ)` for smooth compactly supported `U, D : ℝ × ℝ → ℂ`
   whose diagonal value `U (0, 0)` equals the circle angular integral of `upperBoundary S` against
   the boosted packets with weight `W E P θ = η E * exp(-c E) * boostJac S.m E P θ`.
2. `sec6_circle_to_line_periodic_sum`: connects the circle integral `∫ θ ∈ (-π, π]` against
   boosted `(P, k)` profiles to the line integral `∫ θ ∈ ℝ` against smooth compactly supported
   `(E, P, θ)` tests by summing over `2πℤ` shifts.
3. `sec6_packet_separation_of_lszDouble`: proves that vanishing of the upper boundary pairing on
   open rest-frame arcs `U, V ⊆ UnitCircle` forces the upper boundary limit of
   `lszDoubleATestBoosted` to vanish at every `(n₁, n₂) ∈ U × V`. -/

/-- Exact positive boost Jacobian determinant `(u, θ) ↦ boostK m u P (cos θ, sin θ)` from
`sec6_boost_inverse_and_jacobian`. -/
noncomputable def boostJac (m u : ℝ) (P : Vec2) (θ : ℝ) : ℝ :=
  let n : Vec2 := (Real.cos θ, Real.sin θ)
  let w : ℝ := boostW u P
  ((u ^ 2 - (dot2 P n) ^ 2) * w ^ 2 + 4 * m ^ 2 * (dot2 P n) ^ 2) / (4 * w ^ 3)

/-- Upper boundary of the tested amplitude on a joint test in `(E, P)`, at fixed angles. -/
noncomputable def upperBoundary (S : LSZDoubleSystem) (h : ℝ → Vec2 → ℝ) (θ₁ θ₂ : ℝ) : ℂ :=
  limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (fun ε : ℝ => ∫ x : ℝ,
    lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J (h x)
      ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ))

/-- The tested jump of `S.FTest` at time `τ` and height `ε` (left side of Eq. (6.5)). -/
noncomputable def testedJump (S : LSZDoubleSystem) (c : ℝ) (η : ℝ → ℝ)
    (f g : Vec2 × Vec2 → ℝ) (τ ε : ℝ) : ℂ :=
  let Om : Vec2 → Vec2 → ℝ := fun P k =>
    omega S.m (add2 (smul2 (1 / 2) P) k) + omega S.m (sub2 (smul2 (1 / 2) P) k)
  let F : ℂ → ℂ := fun z => ∫ q : Vec2 × Vec2,
    S.FTest z (fun P => ((f (P, q.1) * g (P, q.2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((τ * (Om P q.1 + Om P q.2) : ℝ) : ℂ)))
      (ofRealVec2 q.1) (ofRealVec2 q.2)
  ((2 * Real.pi : ℂ) ^ 6 * (2 * Real.pi * Complex.I))⁻¹ *
    ∫ E : ℝ, ((η E ^ 2 * Real.exp (-2 * c * E) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * ((2 * τ * E : ℝ) : ℂ))) *
      (F ((E : ℂ) + (ε : ℂ) * Complex.I) - F ((E : ℂ) - (ε : ℂ) * Complex.I))

end IsingNontrivialScattering.Proofs

end

/-! ### Module-private analysis for the pole representation and the packet separation -/

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

section

/-! #### Logarithmic kernels for simple poles -/

/-- The logarithmic primitive `r ↦ log (r + i s)` of `1 / (r + i s)`. -/
private noncomputable def logKer (s r : ℝ) : ℂ := Complex.log ((r : ℂ) + (s : ℂ) * Complex.I)

/-- Boundary value of `logKer s` as `s → 0` from the side with sign `σ`. -/
private noncomputable def logKer0 (σ r : ℝ) : ℂ :=
  ((Real.log |r| : ℝ) : ℂ) + (if r < 0 then ((σ * Real.pi : ℝ) : ℂ) else 0) * Complex.I

/-- Locally integrable majorant of the logarithmic kernels. -/
private noncomputable def logMaj (r : ℝ) : ℝ := |Real.log r| + |r| + Real.pi

private lemma logMaj_nonneg (r : ℝ) : 0 ≤ logMaj r := by
  unfold logMaj; positivity

private lemma continuous_shift_I (s : ℝ) : Continuous fun r : ℝ => (r : ℂ) + (s : ℂ) * Complex.I := by
  fun_prop

private lemma measurable_logKer_uncurry : Measurable fun p : ℝ × ℝ => logKer p.1 p.2 := by
  unfold logKer
  fun_prop

private lemma measurable_logKer0 (σ : ℝ) : Measurable (logKer0 σ) := by
  unfold logKer0
  refine Measurable.add (by fun_prop) (Measurable.mul_const ?_ _)
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

private lemma norm_logKer_le {s r : ℝ} (hs : |s| ≤ 1) (hr : r ≠ 0) : ‖logKer s r‖ ≤ logMaj r := by
  set z : ℂ := (r : ℂ) + (s : ℂ) * Complex.I with hz
  have hre : z.re = r := by simp [hz]
  have him : z.im = s := by simp [hz]
  have hlo : |r| ≤ ‖z‖ := hre ▸ Complex.abs_re_le_norm z
  have hhi : ‖z‖ ≤ |r| + 1 := by
    have := Complex.norm_le_abs_re_add_abs_im z
    rw [hre, him] at this
    linarith
  have hr0 : 0 < |r| := abs_pos.mpr hr
  have h1 : Real.log |r| ≤ Real.log ‖z‖ := Real.log_le_log hr0 hlo
  have h2 : Real.log ‖z‖ ≤ |r| := by
    have h3 : Real.log ‖z‖ ≤ ‖z‖ - 1 := Real.log_le_sub_one_of_pos (hr0.trans_le hlo)
    linarith
  have hre_log : |Real.log ‖z‖| ≤ |Real.log r| + |r| := by
    rw [Real.log_abs] at h1
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log r)]
    · linarith [abs_nonneg (Real.log r)]
  have harg : |Complex.arg z| ≤ Real.pi := Complex.abs_arg_le_pi z
  have hnorm := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
  rw [Complex.log_re, Complex.log_im] at hnorm
  unfold logKer logMaj
  linarith

private lemma norm_logKer0_le {σ r : ℝ} (hσ : |σ| ≤ 1) : ‖logKer0 σ r‖ ≤ logMaj r := by
  unfold logKer0 logMaj
  have h1 : ‖((Real.log |r| : ℝ) : ℂ)‖ = |Real.log r| := by
    rw [Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
  have h2 : ‖(if r < 0 then ((σ * Real.pi : ℝ) : ℂ) else 0) * Complex.I‖ ≤ Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]
      exact mul_le_of_le_one_left Real.pi_pos.le hσ
    · simpa using Real.pi_pos.le
  refine (norm_add_le _ _).trans ?_
  rw [h1]
  linarith [abs_nonneg r]

/-- One-sided filters `ε → 0⁺` (`σ = 1`) and `ε → 0⁻` (`σ = -1`). -/
private def IsSide (σ : ℝ) (l : Filter ℝ) : Prop :=
  (σ = 1 ∧ l = nhdsWithin 0 (Set.Ioi 0)) ∨ (σ = -1 ∧ l = nhdsWithin 0 (Set.Iio 0))

private lemma IsSide.abs_le {σ : ℝ} {l : Filter ℝ} (h : IsSide σ l) : |σ| ≤ 1 := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp

private lemma IsSide.neBot {σ : ℝ} {l : Filter ℝ} (h : IsSide σ l) : l.NeBot := by
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> infer_instance

private lemma IsSide.le_nhds {σ : ℝ} {l : Filter ℝ} (h : IsSide σ l) : l ≤ nhds 0 := by
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact nhdsWithin_le_nhds

private lemma IsSide.countable {σ : ℝ} {l : Filter ℝ} (h : IsSide σ l) : l.IsCountablyGenerated := by
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> infer_instance

private lemma IsSide.eventually_small {σ : ℝ} {l : Filter ℝ} (h : IsSide σ l) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in l, ε ≠ 0 ∧ |ε| ≤ δ := by
  have h1 : ∀ᶠ ε in l, |ε| ≤ δ := by
    refine h.le_nhds ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ] with ε hε
    simpa [Real.dist_eq] using hε
  have h2 : ∀ᶠ ε in l, ε ≠ 0 := by
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · filter_upwards [self_mem_nhdsWithin] with ε hε using ne_of_gt hε
    · filter_upwards [self_mem_nhdsWithin] with ε hε using ne_of_lt hε
  exact h2.and h1

private lemma tendsto_logKer {σ : ℝ} {l : Filter ℝ} (h : IsSide σ l) {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun s => logKer s r) l (nhds (logKer0 σ r)) := by
  have hpath : Tendsto (fun s : ℝ => (r : ℂ) + (s : ℂ) * Complex.I) (nhds 0) (nhds (r : ℂ)) := by
    have : Continuous fun s : ℝ => (r : ℂ) + (s : ℂ) * Complex.I := by fun_prop
    simpa using this.tendsto 0
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · have hre : (r : ℂ).re < 0 := by simpa using hneg
    have him : (r : ℂ).im = 0 := by simp
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hin : Tendsto (fun s : ℝ => (r : ℂ) + (s : ℂ) * Complex.I) (nhdsWithin 0 (Set.Ioi 0))
          (nhdsWithin (r : ℂ) {z : ℂ | 0 ≤ z.im}) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hpath.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        have : (0 : ℝ) < s := hs
        simpa using this.le
      have := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp hin
      refine this.congr' (Eventually.of_forall fun s => rfl) |>.trans_eq ?_
      unfold logKer0
      simp [hneg]
    · have hin : Tendsto (fun s : ℝ => (r : ℂ) + (s : ℂ) * Complex.I) (nhdsWithin 0 (Set.Iio 0))
          (nhdsWithin (r : ℂ) {z : ℂ | z.im < 0}) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hpath.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        have : s < (0 : ℝ) := hs
        simpa using this
      have := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him).comp hin
      refine this.congr' (Eventually.of_forall fun s => rfl) |>.trans_eq ?_
      unfold logKer0
      simp [hneg, sub_eq_add_neg]
  · have hslit : (r : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left; simpa using hpos
    have h1 := ((continuousAt_clog hslit).tendsto.comp hpath).mono_left h.le_nhds
    refine h1.congr' (Eventually.of_forall fun s => rfl) |>.trans_eq ?_
    unfold logKer0
    rw [ite_eq_right (not_lt.mpr hpos.le), zero_mul, add_zero, abs_of_pos hpos, Complex.ofReal_log hpos.le]

private lemma integrableOn_logMaj (R : ℝ) : IntegrableOn logMaj (Set.Icc (-R) R) := by
  have h1 : IntegrableOn (fun r : ℝ => |Real.log r|) (Set.Icc (-R) R) := by
    rcases le_or_gt (-R) R with h | h
    · have := (intervalIntegral.intervalIntegrable_log' (a := -R) (b := R)).abs
      rwa [intervalIntegrable_iff_integrableOn_Icc_of_le h] at this
    · rw [Set.Icc_eq_empty (not_le.mpr h)]; exact integrableOn_empty
  have h2 : IntegrableOn (fun r : ℝ => |r| + Real.pi) (Set.Icc (-R) R) :=
    (by fun_prop : Continuous fun r : ℝ => |r| + Real.pi).continuousOn.integrableOn_compact
      isCompact_Icc
  refine (h1.add h2).congr (Eventually.of_forall fun r => ?_)
  simp only [Pi.add_apply, logMaj]
  ring

/-- `L¹` rate of convergence of the logarithmic kernels on a bounded window. -/
private noncomputable def logRate (σ R s : ℝ) : ℝ := ∫ r in Set.Icc (-R) R, ‖logKer s r - logKer0 σ r‖

private lemma ae_ne_zero (S : Set ℝ) : ∀ᵐ r ∂(volume.restrict S), r ≠ (0 : ℝ) := by
  have : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ (0 : ℝ) := by
    rw [ae_iff]; simp
  exact ae_restrict_of_ae this

private lemma tendsto_logRate {σ : ℝ} {l : Filter ℝ} (h : IsSide σ l) (R : ℝ) :
    Tendsto (logRate σ R) l (nhds 0) := by
  have := h.countable
  have hlim : Tendsto (fun s => ∫ r in Set.Icc (-R) R, ‖logKer s r - logKer0 σ r‖) l
      (nhds (∫ r in Set.Icc (-R) R, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => 2 * logMaj r) ?_ ?_
      ((integrableOn_logMaj R).const_mul 2) ?_
    · refine Eventually.of_forall fun s => Measurable.aestronglyMeasurable ?_
      exact ((measurable_logKer_uncurry.comp measurable_prodMk_left).sub (measurable_logKer0 σ)).norm
    · filter_upwards [h.eventually_small one_pos] with s hs
      filter_upwards [ae_ne_zero (Set.Icc (-R) R)] with r hr
      rw [norm_norm]
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_logKer_le hs.2 hr, norm_logKer0_le (r := r) h.abs_le]
    · filter_upwards [ae_ne_zero (Set.Icc (-R) R)] with r hr
      have := (tendsto_logKer h hr).sub_const (logKer0 σ r)
      rw [sub_self] at this
      simpa using this.norm
  rw [integral_zero] at hlim
  exact hlim

/-! #### One-dimensional pole integrals -/

private lemma shift_ne_zero {s : ℝ} (hs : s ≠ 0) (r : ℝ) : (r : ℂ) + (s : ℂ) * Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hs this

private lemma hasDerivAt_logKer {s : ℝ} (hs : s ≠ 0) (r : ℝ) :
    HasDerivAt (logKer s) ((r : ℂ) + (s : ℂ) * Complex.I)⁻¹ r := by
  have hslit : (r : ℂ) + (s : ℂ) * Complex.I ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right; simpa using hs
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (s : ℂ) * Complex.I) 1 r := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).add_const ((s : ℂ) * Complex.I)
  have h2 := h1.clog_real hslit
  rw [one_div] at h2
  exact h2

/-- Integration by parts against a simple pole: for `s ≠ 0` and `g` a compactly supported `C¹`
function, `∫ g(r) / (r + i s) = -∫ g'(r) log(r + i s)`. -/
private lemma integral_div_shift_eq {g g' : ℝ → ℂ} {R s : ℝ} (hs : s ≠ 0)
    (hg : ∀ r, HasDerivAt g (g' r) r) (hg' : Continuous g')
    (hsupp : ∀ r, r ∉ Set.Icc (-R) R → g r = 0 ∧ g' r = 0) :
    ∫ r : ℝ, g r / ((r : ℂ) + (s : ℂ) * Complex.I) =
      -∫ r in Set.Icc (-R) R, g' r * logKer s r := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun r => (hg r).continuousAt
  have hcs : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
    intro r hr; by_contra hn; exact hr (hsupp r hn).1
  have hcs' : HasCompactSupport g' := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
    intro r hr; by_contra hn; exact hr (hsupp r hn).2
  have hlc : Continuous (logKer s) :=
    continuous_iff_continuousAt.mpr fun r => (hasDerivAt_logKer hs r).continuousAt
  have hinv : Continuous fun r : ℝ => ((r : ℂ) + (s : ℂ) * Complex.I)⁻¹ :=
    (continuous_shift_I s).inv₀ fun r => shift_ne_zero hs r
  have h1 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := g) (v := logKer s) (u' := g')
    (v' := fun r => ((r : ℂ) + (s : ℂ) * Complex.I)⁻¹) (fun r _ => hg r)
    (fun r _ => hasDerivAt_logKer hs r)
    ((hgc.mul hinv).integrable_of_hasCompactSupport hcs.mul_right)
    ((hg'.mul hlc).integrable_of_hasCompactSupport hcs'.mul_right)
    ((hgc.mul hlc).integrable_of_hasCompactSupport hcs.mul_right)
  simp only [div_eq_mul_inv]
  rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro r hr
  rw [(hsupp r hr).2, zero_mul]

/-- Uniform constant in the pole estimates on the window `[-R, R]`. -/
private noncomputable def poleConst (R : ℝ) : ℝ := ∫ r in Set.Icc (-R) R, logMaj r

private lemma poleConst_nonneg (R : ℝ) : 0 ≤ poleConst R := integral_nonneg fun r => logMaj_nonneg r

/-- Uniform bound for a simple pole integral by the sup norm of the derivative. -/
private lemma norm_integral_div_shift_le {g g' : ℝ → ℂ} {R s G : ℝ} (hs : s ≠ 0) (hs1 : |s| ≤ 1)
    (hg : ∀ r, HasDerivAt g (g' r) r) (hg' : Continuous g')
    (hsupp : ∀ r, r ∉ Set.Icc (-R) R → g r = 0 ∧ g' r = 0) (hG : ∀ r, ‖g' r‖ ≤ G) :
    ‖∫ r : ℝ, g r / ((r : ℂ) + (s : ℂ) * Complex.I)‖ ≤ G * poleConst R := by
  rw [integral_div_shift_eq hs hg hg' hsupp, norm_neg, poleConst, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrableOn_logMaj R).const_mul G) ?_
  filter_upwards [ae_ne_zero (Set.Icc (-R) R)] with r hr
  rw [norm_mul]
  exact mul_le_mul (hG r) (norm_logKer_le hs1 hr) (norm_nonneg _) ((norm_nonneg _).trans (hG r))

/-- Boundary value of a simple pole integral, with a rate uniform in the derivative bound. -/
private lemma norm_integral_div_shift_sub_le {σ : ℝ} {l : Filter ℝ} (hl : IsSide σ l)
    {g g' : ℝ → ℂ} {R s G : ℝ} (hs : s ≠ 0) (hs1 : |s| ≤ 1)
    (hg : ∀ r, HasDerivAt g (g' r) r) (hg' : Continuous g')
    (hsupp : ∀ r, r ∉ Set.Icc (-R) R → g r = 0 ∧ g' r = 0) (hG : ∀ r, ‖g' r‖ ≤ G) :
    ‖(∫ r : ℝ, g r / ((r : ℂ) + (s : ℂ) * Complex.I)) -
      -∫ r in Set.Icc (-R) R, g' r * logKer0 σ r‖ ≤ G * logRate σ R s := by
  have hint : ∀ k : ℝ → ℂ, Measurable k → (∀ r, r ≠ 0 → ‖k r‖ ≤ logMaj r) →
      IntegrableOn k (Set.Icc (-R) R) := by
    intro k hk hkb
    refine (integrableOn_logMaj R).mono' hk.aestronglyMeasurable ?_
    filter_upwards [ae_ne_zero (Set.Icc (-R) R)] with r hr using hkb r hr
  have hi1 := hint (logKer s) (measurable_logKer_uncurry.comp measurable_prodMk_left)
    fun r hr => norm_logKer_le hs1 hr
  have hi2 := hint (logKer0 σ) (measurable_logKer0 σ) fun r _ => norm_logKer0_le hl.abs_le
  have hm : ∀ k : ℝ → ℂ, IntegrableOn k (Set.Icc (-R) R) →
      IntegrableOn (fun r => g' r * k r) (Set.Icc (-R) R) := fun k hk =>
    hk.bdd_mul hg'.aestronglyMeasurable (Eventually.of_forall hG)
  rw [integral_div_shift_eq hs hg hg' hsupp, ← neg_sub', norm_neg,
    ← integral_sub (hm _ hi1) (hm _ hi2), logRate, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hi1.sub hi2).norm.const_mul G) ?_
  refine Eventually.of_forall fun r => ?_
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hG r) (norm_nonneg _)

end

section

/-! #### Smooth energy profiles with parameters and their pair integrals -/

variable {Y : Type*} [MeasurableSpace Y]

/-- Profiles `A u y`, smooth in the energy `u` with every `u`-derivative bounded uniformly in the
parameter `y`, and jointly measurable. -/
private structure SmoothProfile (A : ℝ → Y → ℂ) : Prop where
  meas : Measurable (Function.uncurry A)
  smooth : ∀ y, ContDiff ℝ ∞ (fun u => A u y)
  bd : ∀ k : ℕ, ∃ C : ℝ, ∀ u y, ‖iteratedDeriv k (fun t => A t y) u‖ ≤ C

/-- Energy derivative of a profile. -/
private noncomputable def profileDeriv (A : ℝ → Y → ℂ) : ℝ → Y → ℂ := fun u y => deriv (fun t => A t y) u

/-- The energy derivative of a jointly measurable profile is jointly measurable. -/
private lemma measurable_of_hasDerivAt_profile {A A' : ℝ → Y → ℂ} (hm : Measurable (Function.uncurry A))
    (hd : ∀ y u, HasDerivAt (fun t => A t y) (A' u y) u) :
    Measurable (Function.uncurry A') := by
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (p : ℝ × Y) =>
      ((1 / ((n : ℝ) + 1))⁻¹ : ℝ) • (A (p.1 + 1 / ((n : ℝ) + 1)) p.2 - A p.1 p.2)) (fun n => ?_) ?_
  · have h1 : Measurable fun p : ℝ × Y => A (p.1 + 1 / ((n : ℝ) + 1)) p.2 :=
      hm.comp ((measurable_fst.add_const _).prodMk measurable_snd)
    have h2 : Measurable fun p : ℝ × Y => A p.1 p.2 := hm
    exact (h1.sub h2).const_smul ((1 / ((n : ℝ) + 1))⁻¹ : ℝ)
  · rw [tendsto_pi_nhds]
    rintro ⟨u, y⟩
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp (hd y u)
    refine h1.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩)
    refine Eventually.of_forall fun n => ?_
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact this.ne'

namespace SmoothProfile

variable {A B : ℝ → Y → ℂ}

private lemma hasDerivAt (hA : SmoothProfile A) (y : Y) (u : ℝ) :
    HasDerivAt (fun t => A t y) (profileDeriv A u y) u :=
  (((hA.smooth y).differentiable (by simp)) u).hasDerivAt

private lemma bound (hA : SmoothProfile A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u y, ‖A u y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hA.bd 0
  refine ⟨max C 0, le_max_right _ _, fun u y => ?_⟩
  have := hC u y
  rw [iteratedDeriv_zero] at this
  exact this.trans (le_max_left _ _)

private lemma deriv (hA : SmoothProfile A) : SmoothProfile (profileDeriv A) where
  meas := measurable_of_hasDerivAt_profile hA.meas hA.hasDerivAt
  smooth := fun y => (contDiff_infty_iff_deriv.mp (hA.smooth y)).2
  bd := fun k => by
    obtain ⟨C, hC⟩ := hA.bd (k + 1)
    refine ⟨C, fun u y => ?_⟩
    have := hC u y
    rwa [iteratedDeriv_succ'] at this

private lemma continuous (hA : SmoothProfile A) (y : Y) : Continuous fun u => A u y :=
  (hA.smooth y).continuous

private lemma measurable_shift (hA : SmoothProfile A) (r : ℝ) :
    Measurable fun x : ℝ × Y => A (x.1 + r) x.2 :=
  hA.meas.comp ((measurable_fst.add_const r).prodMk measurable_snd)

end SmoothProfile

private lemma profileDeriv_eq_zero {A : ℝ → Y → ℂ} {M : ℝ} (hA : SmoothProfile A)
    (hs : ∀ u y, u ∉ Set.Icc (-M) M → A u y = 0) :
    ∀ u y, u ∉ Set.Icc (-M) M → profileDeriv A u y = 0 := by
  intro u y hu
  have hev : (fun t => A t y) =ᶠ[nhds u] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hu] with t ht using hs t y ht
  have := (hA.hasDerivAt y u).unique ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq hev)
  exact this

variable {μ : Measure Y}

/-- Pair integral `(r, r') ↦ ∫ A(E + r, y) B(E + r', y) X(E, y) dE dμ(y)`. -/
private noncomputable def pairInt (μ : Measure Y) (A B : ℝ → Y → ℂ) (X : ℝ × Y → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∫ x : ℝ × Y, A (x.1 + p.1) x.2 * B (x.1 + p.2) x.2 * X x ∂((volume : Measure ℝ).prod μ)

private lemma integrable_pairInt {A B : ℝ → Y → ℂ} {X : ℝ × Y → ℂ} (hA : SmoothProfile A)
    (hB : SmoothProfile B) (hX : Integrable X ((volume : Measure ℝ).prod μ)) (p : ℝ × ℝ) :
    Integrable (fun x : ℝ × Y => A (x.1 + p.1) x.2 * B (x.1 + p.2) x.2 * X x)
      ((volume : Measure ℝ).prod μ) := by
  obtain ⟨CA, hCA, hAb⟩ := hA.bound
  obtain ⟨CB, hCB, hBb⟩ := hB.bound
  refine hX.bdd_mul (c := CA * CB)
    ((hA.measurable_shift p.1).mul (hB.measurable_shift p.2)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  rw [norm_mul]
  exact mul_le_mul (hAb _ _) (hBb _ _) (norm_nonneg _) hCA

private lemma hasFDerivAt_pairInt {A B : ℝ → Y → ℂ} {X : ℝ × Y → ℂ} (hA : SmoothProfile A)
    (hB : SmoothProfile B) (hX : Integrable X ((volume : Measure ℝ).prod μ)) (p : ℝ × ℝ) :
    HasFDerivAt (pairInt μ A B X)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (pairInt μ (profileDeriv A) B X p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (pairInt μ A (profileDeriv B) X p)) p := by
  obtain ⟨CA, hCA, hAb⟩ := hA.bound
  obtain ⟨CB, hCB, hBb⟩ := hB.bound
  obtain ⟨CA', hCA', hAb'⟩ := hA.deriv.bound
  obtain ⟨CB', hCB', hBb'⟩ := hB.deriv.bound
  let F' : ℝ × ℝ → ℝ × Y → (ℝ × ℝ →L[ℝ] ℂ) := fun q x =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (profileDeriv A (x.1 + q.1) x.2 * B (x.1 + q.2) x.2 * X x) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (A (x.1 + q.1) x.2 * profileDeriv B (x.1 + q.2) x.2 * X x)
  have hL : ∀ (L : ℝ × ℝ →L[ℝ] ℝ) (f : ℝ × Y → ℂ), Integrable f ((volume : Measure ℝ).prod μ) →
      Integrable (fun x => L.smulRight (f x)) ((volume : Measure ℝ).prod μ) ∧
      ∫ x, L.smulRight (f x) ∂((volume : Measure ℝ).prod μ) =
        L.smulRight (∫ x, f x ∂((volume : Measure ℝ).prod μ)) := by
    intro L f hf
    have h1 := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ L).integrable_comp hf
    have h2 := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ L).integral_comp_comm hf
    exact ⟨h1, h2⟩
  have h1 := hL (ContinuousLinearMap.fst ℝ ℝ ℝ) _ (integrable_pairInt hA.deriv hB hX p)
  have h2 := hL (ContinuousLinearMap.snd ℝ ℝ ℝ) _ (integrable_pairInt hA hB.deriv hX p)
  have hval : ∫ x, F' p x ∂((volume : Measure ℝ).prod μ) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (pairInt μ (profileDeriv A) B X p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (pairInt μ A (profileDeriv B) X p) := by
    rw [integral_add h1.1 h2.1, h1.2, h2.2]
    rfl
  rw [← hval]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
    (bound := fun x => (CA' * CB + CA * CB') * ‖X x‖) univ_mem
    (Eventually.of_forall fun q => (integrable_pairInt hA hB hX q).aestronglyMeasurable)
    (integrable_pairInt hA hB hX p) (h1.1.add h2.1).aestronglyMeasurable ?_
    (hX.norm.const_mul _) ?_
  · refine Eventually.of_forall fun x q _ => ?_
    refine (norm_add_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply, add_mul]
    refine add_le_add ?_ ?_
    · refine (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)).trans ?_
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hAb' _ _) (hBb _ _) (norm_nonneg _) hCA') (norm_nonneg _)
    · refine (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans ?_
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hAb _ _) (hBb' _ _) (norm_nonneg _) hCA) (norm_nonneg _)
  · refine Eventually.of_forall fun x q _ => ?_
    have hf : HasFDerivAt (fun q : ℝ × ℝ => A (x.1 + q.1) x.2)
        ((ContinuousLinearMap.toSpanSingleton ℝ (profileDeriv A (x.1 + q.1) x.2)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) q := by
      have hin : HasFDerivAt (fun q : ℝ × ℝ => x.1 + q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
        (hasFDerivAt_fst).const_add x.1
      exact (hA.hasDerivAt x.2 (x.1 + q.1)).hasFDerivAt.comp q hin
    have hg : HasFDerivAt (fun q : ℝ × ℝ => B (x.1 + q.2) x.2)
        ((ContinuousLinearMap.toSpanSingleton ℝ (profileDeriv B (x.1 + q.2) x.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
      have hin : HasFDerivAt (fun q : ℝ × ℝ => x.1 + q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
        (hasFDerivAt_snd).const_add x.1
      exact (hB.hasDerivAt x.2 (x.1 + q.2)).hasFDerivAt.comp q hin
    refine ((hf.mul hg).mul_const (X x)).congr_fderiv ?_
    ext <;> simp [F'] <;> ring

/-- Pair integrals are smooth. -/
private lemma contDiff_pairInt {X : ℝ × Y → ℂ} (hX : Integrable X ((volume : Measure ℝ).prod μ)) :
    ∀ {A B : ℝ → Y → ℂ}, SmoothProfile A → SmoothProfile B →
      ContDiff ℝ ∞ (pairInt μ A B X) := by
  have hall : ∀ (n : ℕ) (A B : ℝ → Y → ℂ), SmoothProfile A → SmoothProfile B →
      ContDiff ℝ (n : WithTop ℕ∞) (pairInt μ A B X) := by
    intro n
    induction n with
    | zero =>
      intro A B hA hB
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun p => (hasFDerivAt_pairInt hA hB hX p).continuousAt
    | succ n ih =>
      intro A B hA hB
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
      refine ⟨_, ?_, fun p => hasFDerivAt_pairInt hA hB hX p⟩
      exact (contDiff_const.smulRight (ih _ _ hA.deriv hB)).add
        (contDiff_const.smulRight (ih _ _ hA hB.deriv))
  intro A B hA hB
  rw [contDiff_infty]
  exact fun n => hall n A B hA hB

/-- Support of a pair integral when the three factors live in a common energy window. -/
private lemma pairInt_eq_zero {A B : ℝ → Y → ℂ} {X : ℝ × Y → ℂ} {M : ℝ}
    (hA : ∀ u y, u ∉ Set.Icc (-M) M → A u y = 0) (hB : ∀ u y, u ∉ Set.Icc (-M) M → B u y = 0)
    (hX : ∀ x : ℝ × Y, x.1 ∉ Set.Icc (-M) M → X x = 0) (p : ℝ × ℝ)
    (hp : p.1 ∉ Set.Icc (-(2 * M)) (2 * M) ∨ p.2 ∉ Set.Icc (-(2 * M)) (2 * M)) :
    pairInt μ A B X p = 0 := by
  unfold pairInt
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  have hkey : ∀ r : ℝ, r ∉ Set.Icc (-(2 * M)) (2 * M) → x.1 ∈ Set.Icc (-M) M →
      x.1 + r ∉ Set.Icc (-M) M := fun r hr hx hmem =>
    hr ⟨by linarith [hx.2, hmem.1], by linarith [hx.1, hmem.2]⟩
  by_cases hx : x.1 ∈ Set.Icc (-M) M
  · rcases hp with h | h
    · simp [hA _ x.2 (hkey _ h hx)]
    · simp [hB _ x.2 (hkey _ h hx)]
  · simp [hX x hx]

private lemma norm_shift_inv_le {s : ℝ} (hs : s ≠ 0) (r : ℝ) :
    ‖((r : ℂ) + (s : ℂ) * Complex.I)⁻¹‖ ≤ |s|⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ (abs_pos.mpr hs) ?_
  have := Complex.abs_im_le_norm ((r : ℂ) + (s : ℂ) * Complex.I)
  simpa using this

/-- Regularized Cauchy transform of a profile at relative energy `r`. -/
private noncomputable def poleTransform (s : ℝ) (A : ℝ → Y → ℂ) (x : ℝ × Y) : ℂ :=
  ∫ r : ℝ, A (x.1 + r) x.2 / ((r : ℂ) + (s : ℂ) * Complex.I)

private lemma norm_poleTransform_le {A : ℝ → Y → ℂ} {M C s : ℝ} (hA : SmoothProfile A)
    (hs : ∀ u y, u ∉ Set.Icc (-M) M → A u y = 0) (hC : ∀ u y, ‖profileDeriv A u y‖ ≤ C)
    (hs0 : s ≠ 0) (hs1 : |s| ≤ 1) (x : ℝ × Y) (hx : x.1 ∈ Set.Icc (-M) M) :
    ‖poleTransform s A x‖ ≤ C * poleConst (2 * M) := by
  have hout : ∀ r : ℝ, r ∉ Set.Icc (-(2 * M)) (2 * M) → x.1 + r ∉ Set.Icc (-M) M :=
    fun r hr hmem => hr ⟨by linarith [hx.2, hmem.1], by linarith [hx.1, hmem.2]⟩
  refine norm_integral_div_shift_le (g' := fun r => profileDeriv A (x.1 + r) x.2) hs0 hs1
    (fun r => ?_) ((hA.deriv.continuous x.2).comp (continuous_const.add continuous_id))
    (fun r hr => ⟨hs _ _ (hout r hr), profileDeriv_eq_zero hA hs _ _ (hout r hr)⟩)
    (fun r => hC _ _)
  exact (hA.hasDerivAt x.2 (x.1 + r)).comp_const_add x.1 r

/-- Fubini for pair integrals against two regularized simple poles. -/
private lemma integral_pairInt_div [SFinite μ] {A B : ℝ → Y → ℂ} {X : ℝ × Y → ℂ} {M s : ℝ} (hA : SmoothProfile A)
    (hB : SmoothProfile B) (hX : Integrable X ((volume : Measure ℝ).prod μ))
    (hAs : ∀ u y, u ∉ Set.Icc (-M) M → A u y = 0) (hBs : ∀ u y, u ∉ Set.Icc (-M) M → B u y = 0)
    (hXs : ∀ x : ℝ × Y, x.1 ∉ Set.Icc (-M) M → X x = 0) (hs0 : s ≠ 0) :
    ∫ p : ℝ × ℝ, pairInt μ A B X p /
        (((p.1 : ℂ) + (s : ℂ) * Complex.I) * ((p.2 : ℂ) + (s : ℂ) * Complex.I)) =
      ∫ x : ℝ × Y, X x * (poleTransform s A x * poleTransform s B x)
        ∂((volume : Measure ℝ).prod μ) := by
  obtain ⟨CA, hCA, hAb⟩ := hA.bound
  obtain ⟨CB, hCB, hBb⟩ := hB.bound
  let W : Set (ℝ × ℝ) := Set.Icc (-(2 * M)) (2 * M) ×ˢ Set.Icc (-(2 * M)) (2 * M)
  have hWm : MeasurableSet W := measurableSet_Icc.prod measurableSet_Icc
  have hWf : volume W ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  let G : (ℝ × ℝ) → (ℝ × Y) → ℂ := fun p x =>
    X x * ((A (x.1 + p.1) x.2 / ((p.1 : ℂ) + (s : ℂ) * Complex.I)) *
      (B (x.1 + p.2) x.2 / ((p.2 : ℂ) + (s : ℂ) * Complex.I)))
  have hGint : Integrable (Function.uncurry G)
      ((volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).prod μ)) := by
    have hdom : Integrable (fun q : (ℝ × ℝ) × (ℝ × Y) =>
        (W.indicator (fun _ => CA * |s|⁻¹ * (CB * |s|⁻¹)) q.1 : ℝ) * ‖X q.2‖)
        ((volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).prod μ)) :=
      ((integrableOn_const (hs := hWf)).integrable_indicator hWm).mul_prod hX.norm
    refine hdom.mono' ?_ ?_
    · refine (hX.aestronglyMeasurable.comp_snd).mul (Measurable.aestronglyMeasurable ?_)
      refine Measurable.mul (Measurable.div ?_ (by fun_prop)) (Measurable.div ?_ (by fun_prop))
      · exact hA.meas.comp (by fun_prop :
          Measurable fun q : (ℝ × ℝ) × (ℝ × Y) => (q.2.1 + q.1.1, q.2.2))
      · exact hB.meas.comp (by fun_prop :
          Measurable fun q : (ℝ × ℝ) × (ℝ × Y) => (q.2.1 + q.1.2, q.2.2))
    · refine Eventually.of_forall fun q => ?_
      obtain ⟨p, x⟩ := q
      change ‖G p x‖ ≤ _
      by_cases hp : p ∈ W
      · simp only [Set.indicator_of_mem hp, G]
        rw [norm_mul, norm_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [div_eq_mul_inv, div_eq_mul_inv, norm_mul, norm_mul]
        gcongr
        · exact hAb _ _
        · exact norm_shift_inv_le hs0 _
        · exact hBb _ _
        · exact norm_shift_inv_le hs0 _
      · have hz : G p x = 0 := by
          simp only [G]
          by_cases hx : x.1 ∈ Set.Icc (-M) M
          · have hkey : ∀ r : ℝ, r ∉ Set.Icc (-(2 * M)) (2 * M) → x.1 + r ∉ Set.Icc (-M) M :=
              fun r hr hmem => hr ⟨by linarith [hx.2, hmem.1], by linarith [hx.1, hmem.2]⟩
            have : p.1 ∉ Set.Icc (-(2 * M)) (2 * M) ∨ p.2 ∉ Set.Icc (-(2 * M)) (2 * M) := by
              by_contra hcon
              push Not at hcon
              exact hp ⟨hcon.1, hcon.2⟩
            rcases this with h | h
            · simp [hAs _ x.2 (hkey _ h)]
            · simp [hBs _ x.2 (hkey _ h)]
          · simp [hXs x hx]
        rw [hz, norm_zero]
        simp [Set.indicator_of_notMem hp]
  have hswap := integral_integral_swap hGint
  have hleft : ∀ p : ℝ × ℝ, ∫ x, G p x ∂((volume : Measure ℝ).prod μ) = pairInt μ A B X p /
      (((p.1 : ℂ) + (s : ℂ) * Complex.I) * ((p.2 : ℂ) + (s : ℂ) * Complex.I)) := by
    intro p
    rw [pairInt, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [G, div_eq_mul_inv, mul_inv]
    ring
  have hright : ∀ x : ℝ × Y, ∫ p : ℝ × ℝ, G p x =
      X x * (poleTransform s A x * poleTransform s B x) := by
    intro x
    simp only [G]
    rw [integral_const_mul, Measure.volume_eq_prod]
    congr 1
    exact integral_prod_mul (fun r : ℝ => A (x.1 + r) x.2 / ((r : ℂ) + (s : ℂ) * Complex.I))
      (fun r : ℝ => B (x.1 + r) x.2 / ((r : ℂ) + (s : ℂ) * Complex.I))
  simp only [hleft, hright] at hswap
  exact hswap

end

section

/-! #### Regularized double poles of a fixed smooth joint test -/

/-- One-dimensional pole functional on the side `σ`. -/
private noncomputable def pole1 (σ : ℝ) (a : ℝ → ℂ) (τ : ℝ) : ℂ :=
  if σ = 1 then poleMinus1D a τ else polePlus1D a τ

/-- Two-dimensional pole functional on the side `σ`. -/
private noncomputable def pole2 (σ : ℝ) (b : ℝ × ℝ → ℂ) (τ : ℝ) : ℂ :=
  if σ = 1 then poleMinus2D b τ else polePlus2D b τ

private lemma IsSide.neg {σ : ℝ} {l : Filter ℝ} (h : IsSide σ l) :
    IsSide (-σ) (l.map fun ε => -ε) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Or.inr ⟨rfl, ?_⟩
    change Filter.map (Neg.neg) _ = _
    simp
  · refine Or.inl ⟨by norm_num, ?_⟩
    change Filter.map (Neg.neg) _ = _
    simp

private lemma pole2_eq {σ : ℝ} {l : Filter ℝ} (h : IsSide σ l) (b : ℝ × ℝ → ℂ) (τ : ℝ) :
    pole2 σ b τ = pole1 σ (fun r => pole1 σ (fun r' => b (r, r')) τ) τ := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · simp [pole2, pole1, poleMinus2D]
  · have : ¬ ((-1 : ℝ) = 1) := by norm_num
    simp [pole2, pole1, polePlus2D, this]

private lemma tendsto_pole1 {σ : ℝ} {l : Filter ℝ} (h : IsSide σ l) {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    (hsupp : HasCompactSupport a) (τ : ℝ) :
    Tendsto (fun ε : ℝ => ∫ r : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r /
      ((r : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I)) l (nhds (pole1 σ a τ)) := by
  obtain ⟨h1, h2, -⟩ := sec6_halfline_pole_asymptotics a ha hsupp
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h3 := h1 τ
    simp only [pole1, ite_true]
    refine h3.congr fun ε => ?_
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only
    push_cast
    rw [neg_mul, ← sub_eq_add_neg]
  · have hne : ¬ ((-1 : ℝ) = 1) := by norm_num
    simp only [pole1, hne, ite_false]
    have hneg : Tendsto (fun ε : ℝ => -ε) (nhdsWithin 0 (Set.Iio 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      have := (IsSide.neg (σ := -1) (l := nhdsWithin 0 (Set.Iio 0)) (Or.inr ⟨rfl, rfl⟩))
      rcases this with ⟨-, h⟩ | ⟨h, -⟩
      · exact h.le
      · norm_num at h
    exact (h2 τ).comp hneg

private lemma norm_pole1_sub_le {σ : ℝ} {l : Filter ℝ} (h : IsSide σ l) {a a' : ℝ → ℂ} {R G ε : ℝ}
    (ha : ContDiff ℝ ∞ a) (τ : ℝ)
    (hd : ∀ r, HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r) (a' r) r)
    (hc : Continuous a') (hsupp : ∀ r, r ∉ Set.Icc (-R) R → a r = 0) (hG : ∀ r, ‖a' r‖ ≤ G)
    (hε : ε ≠ 0) (hε1 : |ε| ≤ 1) :
    ‖(∫ r : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r /
      ((r : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I)) - pole1 σ a τ‖ ≤ G * logRate (-σ) R (-ε) := by
  have hcs : HasCompactSupport a := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
    intro r hr; by_contra hn; exact hr (hsupp r hn)
  have hsupp' : ∀ r, r ∉ Set.Icc (-R) R →
      Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r = 0 ∧ a' r = 0 := by
    intro r hr
    refine ⟨by rw [hsupp r hr, mul_zero], ?_⟩
    have hev : (fun r : ℝ => Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) * a r) =ᶠ[nhds r]
        fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hr] with t ht
      rw [hsupp t ht, mul_zero]
    exact (hd r).unique ((hasDerivAt_const r (0 : ℂ)).congr_of_eventuallyEq hev)
  have := h.neBot
  -- Identify the logarithmic boundary value with the pole functional by uniqueness of limits.
  have hlim : pole1 σ a τ = -∫ r in Set.Icc (-R) R, a' r * logKer0 (-σ) r := by
    refine tendsto_nhds_unique (tendsto_pole1 h ha hcs τ) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hrate : Tendsto (fun ε => G * logRate (-σ) R (-ε)) l (nhds 0) := by
      have h1 := (tendsto_logRate h.neg R)
      have h2 : Tendsto (fun ε => logRate (-σ) R (-ε)) l (nhds 0) := h1.comp tendsto_map
      simpa using h2.const_mul G
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hrate
    filter_upwards [h.eventually_small one_pos] with ε hε
    exact norm_integral_div_shift_sub_le h.neg (neg_ne_zero.mpr hε.1) (by rw [abs_neg]; exact hε.2)
      hd hc hsupp' hG
  rw [hlim]
  exact norm_integral_div_shift_sub_le h.neg (neg_ne_zero.mpr hε) (by rw [abs_neg]; exact hε1)
    hd hc hsupp' hG

/-- Uniform `C¹` data in the second slot for a smooth compactly supported joint test times a phase. -/
private lemma phase_slice_data {c : ℝ × ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c) (τ : ℝ) :
    ∃ (G : ℝ) (c' : ℝ × ℝ → ℂ), 0 ≤ G ∧ Continuous c' ∧ (∀ p, ‖c' p‖ ≤ G) ∧
      ∀ r r' : ℝ, HasDerivAt
        (fun t : ℝ => Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ)) * c (r, t)) (c' (r, r')) r' := by
  let c' : ℝ × ℝ → ℂ := fun p => Complex.exp (Complex.I * (τ : ℂ) * (p.2 : ℂ)) *
    (Complex.I * (τ : ℂ) * c p + fderiv ℝ c p (0, 1))
  have hfd : Continuous fun p => fderiv ℝ c p (0, 1) :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcont : Continuous c' := by
    have := hc.continuous
    fun_prop
  have hsupp : HasCompactSupport c' := by
    refine HasCompactSupport.mul_left ?_
    exact (hs.mul_left).add (hs.fderiv_apply ℝ _)
  obtain ⟨G, hG⟩ := hsupp.exists_bound_of_continuous hcont
  refine ⟨G, c', (norm_nonneg _).trans (hG (0, 0)), hcont, hG, fun r r' => ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ)))
      (Complex.exp (Complex.I * (τ : ℂ) * (r' : ℂ)) * (Complex.I * (τ : ℂ))) r' := by
    have h0 : HasDerivAt (fun t : ℝ => Complex.I * (τ : ℂ) * (t : ℂ)) (Complex.I * (τ : ℂ)) r' := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r')).const_mul (Complex.I * (τ : ℂ))
    exact h0.cexp
  have h2 : HasDerivAt (fun t : ℝ => c (r, t)) (fderiv ℝ c (r, r') (0, 1)) r' := by
    have hin : HasDerivAt (fun t : ℝ => (r, t)) ((0 : ℝ), (1 : ℝ)) r' :=
      (hasDerivAt_const r' r).prodMk (hasDerivAt_id r')
    exact ((hc.differentiable (by simp)) (r, r')).hasFDerivAt.comp_hasDerivAt r' hin
  refine (h1.mul h2).congr_deriv ?_
  simp only [c']
  ring

/-- Regularized double pole integrals of a fixed smooth test converge to the iterated pole
functional. -/
private lemma tendsto_pole2 {σ : ℝ} {l : Filter ℝ} (h : IsSide σ l) {b : ℝ × ℝ → ℂ} (hb : ContDiff ℝ ∞ b)
    {R : ℝ} (hsupp : ∀ p : ℝ × ℝ, p.1 ∉ Set.Icc (-R) R ∨ p.2 ∉ Set.Icc (-R) R → b p = 0) (τ : ℝ) :
    Tendsto (fun ε : ℝ => ∫ p : ℝ × ℝ,
      Complex.exp (Complex.I * (τ : ℂ) * (p.1 : ℂ)) * Complex.exp (Complex.I * (τ : ℂ) * (p.2 : ℂ)) *
        b p / (((p.1 : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I) * ((p.2 : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I)))
      l (nhds (pole2 σ b τ)) := by
  have hbs : HasCompactSupport b := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))) ?_
    intro p hp; by_contra hn
    refine hp (hsupp p ?_)
    by_contra hcon; push Not at hcon; exact hn ⟨hcon.1, hcon.2⟩
  let b₁ : ℝ × ℝ → ℂ := fun p => fderiv ℝ b p (1, 0)
  have hb₁ : ContDiff ℝ ∞ b₁ := (hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hb₁s : HasCompactSupport b₁ := hbs.fderiv_apply ℝ _
  have hbd : ∀ r r' : ℝ, HasDerivAt (fun t : ℝ => b (t, r')) (b₁ (r, r')) r := fun r r' => by
    have hin : HasDerivAt (fun t : ℝ => (t, r')) ((1 : ℝ), (0 : ℝ)) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r r')
    exact ((hb.differentiable (by simp)) (r, r')).hasFDerivAt.comp_hasDerivAt r hin
  have hsupp₁ : ∀ p : ℝ × ℝ, p.1 ∉ Set.Icc (-R) R ∨ p.2 ∉ Set.Icc (-R) R → b₁ p = 0 := by
    intro p hp
    have hopen : IsOpen {q : ℝ × ℝ | q.1 ∉ Set.Icc (-R) R ∨ q.2 ∉ Set.Icc (-R) R} :=
      (isClosed_Icc.isOpen_compl.preimage continuous_fst).union
        (isClosed_Icc.isOpen_compl.preimage continuous_snd)
    have hev : b =ᶠ[nhds p] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hp] with q hq using hsupp q hq
    simp only [b₁]
    rw [hev.fderiv_eq]
    simp
  obtain ⟨G₀, d₀, hG₀, hd₀c, hd₀b, hd₀⟩ := phase_slice_data hb hbs τ
  obtain ⟨G₁, d₁, hG₁, hd₁c, hd₁b, hd₁⟩ := phase_slice_data hb₁ hb₁s τ
  obtain ⟨Cb, hCb⟩ := hbs.exists_bound_of_continuous hb.continuous
  obtain ⟨Cb₁, hCb₁⟩ := hb₁s.exists_bound_of_continuous hb₁.continuous
  have hslice : ∀ r : ℝ, ContDiff ℝ ∞ fun r' : ℝ => b (r, r') := fun r =>
    hb.comp (contDiff_const.prodMk contDiff_id)
  have hslice₁ : ∀ r : ℝ, ContDiff ℝ ∞ fun r' : ℝ => b₁ (r, r') := fun r =>
    hb₁.comp (contDiff_const.prodMk contDiff_id)
  let ph : ℝ → ℂ := fun r => Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ))
  have hphc : Continuous ph := by simp only [ph]; fun_prop
  have hphn : ∀ r, ‖ph r‖ = 1 := fun r => by
    simp only [ph]
    rw [Complex.norm_exp]
    simp
  have hphd : ∀ r, HasDerivAt ph (ph r * (Complex.I * (τ : ℂ))) r := fun r => by
    have h0 : HasDerivAt (fun t : ℝ => Complex.I * (τ : ℂ) * (t : ℂ)) (Complex.I * (τ : ℂ)) r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (Complex.I * (τ : ℂ))
    exact h0.cexp
  -- Inner transforms and their boundary values.
  let g : ℝ → ℝ → ℂ := fun ε r => ∫ r' : ℝ, ph r' * b (r, r') / ((r' : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I)
  let g' : ℝ → ℝ → ℂ := fun ε r => ∫ r' : ℝ, ph r' * b₁ (r, r') / ((r' : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I)
  let g₀ : ℝ → ℂ := fun r => pole1 σ (fun r' => b (r, r')) τ
  let g₀' : ℝ → ℂ := fun r => pole1 σ (fun r' => b₁ (r, r')) τ
  have hg₀ : ContDiff ℝ ∞ g₀ ∧ HasCompactSupport g₀ ∧ ∀ r, HasDerivAt g₀ (g₀' r) r := by
    have hp1 : ∀ r r', partial1 1 b (r, r') = b₁ (r, r') := fun r r' => by
      unfold partial1
      rw [iteratedDeriv_one]
      exact (hbd r r').deriv
    obtain ⟨hm1, hm2, hm3, hpl1, hpl2, hpl3⟩ := pole1D_slice_contDiff_iteratedDeriv hb hbs τ
    by_cases hσ : σ = 1
    · have he : g₀ = fun r => poleMinus1D (fun r' => b (r, r')) τ := by
        funext r; simp [g₀, pole1, hσ]
      have he' : g₀' = fun r => poleMinus1D (fun r' => b₁ (r, r')) τ := by
        funext r; simp [g₀', pole1, hσ]
      rw [he, he']
      refine ⟨hm1, hm2, fun r => ?_⟩
      have := hm3 1 r
      rw [iteratedDeriv_one] at this
      simp only [hp1] at this
      exact ((hm1.differentiable (by simp)) r).hasDerivAt.congr_deriv this
    · have he : g₀ = fun r => polePlus1D (fun r' => b (r, r')) τ := by
        funext r; simp [g₀, pole1, hσ]
      have he' : g₀' = fun r => polePlus1D (fun r' => b₁ (r, r')) τ := by
        funext r; simp [g₀', pole1, hσ]
      rw [he, he']
      refine ⟨hpl1, hpl2, fun r => ?_⟩
      have := hpl3 1 r
      rw [iteratedDeriv_one] at this
      simp only [hp1] at this
      exact ((hpl1.differentiable (by simp)) r).hasDerivAt.congr_deriv this
  have hdom : ∀ s : ℝ, s ≠ 0 → ∀ (c : ℝ × ℝ → ℂ) (C : ℝ), Continuous c → (∀ p, ‖c p‖ ≤ C) →
      (∀ p : ℝ × ℝ, p.1 ∉ Set.Icc (-R) R ∨ p.2 ∉ Set.Icc (-R) R → c p = 0) → ∀ r r' : ℝ,
        ‖ph r' * c (r, r') / ((r' : ℂ) + (s : ℂ) * Complex.I)‖ ≤
          (Set.Icc (-R) R).indicator (fun _ => C * |s|⁻¹) r' := by
    intro s hs c C hcc hcC hcs r r'
    by_cases hr' : r' ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hr', div_eq_mul_inv, norm_mul, norm_mul, hphn, one_mul]
      have hle : ‖((r' : ℂ) + (s : ℂ) * Complex.I)⁻¹‖ ≤ |s|⁻¹ := by
        rw [norm_inv]
        refine inv_anti₀ (abs_pos.mpr hs) ?_
        simpa using Complex.abs_im_le_norm ((r' : ℂ) + (s : ℂ) * Complex.I)
      exact mul_le_mul (hcC _) hle (norm_nonneg _) ((norm_nonneg _).trans (hcC (r, r')))
    · rw [Set.indicator_of_notMem hr', hcs (r, r') (Or.inr hr')]
      simp
  have hdom_int : ∀ C : ℝ, Integrable ((Set.Icc (-R) R).indicator (fun _ : ℝ => C)) := fun C =>
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hinvc : ∀ s : ℝ, s ≠ 0 → Continuous fun r : ℝ => ((r : ℂ) + (s : ℂ) * Complex.I)⁻¹ :=
    fun s hs => (continuous_shift_I s).inv₀ fun r => shift_ne_zero hs r
  have hFc : ∀ s : ℝ, s ≠ 0 → ∀ c : ℝ × ℝ → ℂ, Continuous c → ∀ r : ℝ,
      Continuous fun r' : ℝ => ph r' * c (r, r') / ((r' : ℂ) + (s : ℂ) * Complex.I) := by
    intro s hs c hc r
    simp only [div_eq_mul_inv]
    exact (hphc.mul (hc.comp (continuous_const.prodMk continuous_id))).mul (hinvc s hs)
  have hgd : ∀ ε : ℝ, ε ≠ 0 → ∀ r, HasDerivAt (g ε) (g' ε r) r := by
    intro ε hε r
    have hs : -ε ≠ 0 := neg_ne_zero.mpr hε
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
      (F := fun t r' => ph r' * b (t, r') / ((r' : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I))
      (F' := fun t r' => ph r' * b₁ (t, r') / ((r' : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I))
      (bound := (Set.Icc (-R) R).indicator (fun _ => Cb₁ * |-ε|⁻¹)) univ_mem
      (Eventually.of_forall fun t => (hFc _ hs b hb.continuous t).aestronglyMeasurable)
      ((hdom_int _).mono' (hFc _ hs b hb.continuous r).aestronglyMeasurable
        (Eventually.of_forall fun r' => hdom _ hs b Cb hb.continuous hCb hsupp r r'))
      (hFc _ hs b₁ hb₁.continuous r).aestronglyMeasurable
      (Eventually.of_forall fun r' t _ => hdom _ hs b₁ Cb₁ hb₁.continuous hCb₁ hsupp₁ t r')
      (hdom_int _) ?_).2
    refine Eventually.of_forall fun r' t _ => ?_
    exact ((hbd t r').const_mul (ph r')).div_const _
  have hgc' : ∀ ε : ℝ, ε ≠ 0 → Continuous (g' ε) := by
    intro ε hε
    have hs : -ε ≠ 0 := neg_ne_zero.mpr hε
    refine continuous_of_dominated (bound := (Set.Icc (-R) R).indicator (fun _ => Cb₁ * |-ε|⁻¹))
      (fun r => (hFc _ hs b₁ hb₁.continuous r).aestronglyMeasurable)
      (fun r => Eventually.of_forall fun r' => hdom _ hs b₁ Cb₁ hb₁.continuous hCb₁ hsupp₁ r r')
      (hdom_int _) ?_
    refine Eventually.of_forall fun r' => ?_
    have := hb₁.continuous
    simp only [div_eq_mul_inv]
    fun_prop
  have hzero : ∀ (c : ℝ × ℝ → ℂ), (∀ p : ℝ × ℝ, p.1 ∉ Set.Icc (-R) R ∨ p.2 ∉ Set.Icc (-R) R →
      c p = 0) → ∀ r, r ∉ Set.Icc (-R) R → (fun r' : ℝ => c (r, r')) = fun _ => 0 :=
    fun c hc r hr => funext fun r' => hc (r, r') (Or.inl hr)
  have hpole0 : pole1 σ (fun _ => 0) τ = 0 := by
    unfold pole1 poleMinus1D polePlus1D oscFourier
    split_ifs <;> simp
  -- Main limit with the inner boundary value frozen, plus a vanishing error.
  have hmain := tendsto_pole1 h hg₀.1 hg₀.2.1 τ
  have herr : Tendsto (fun ε : ℝ => ∫ r : ℝ, ph r * (g ε r - g₀ r) /
      ((r : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I)) l (nhds 0) := by
    have hrate : Tendsto (fun ε => ((|τ| * G₀ + G₁) * logRate (-σ) R (-ε)) * poleConst R) l
        (nhds 0) := by
      have h2 : Tendsto (fun ε => logRate (-σ) R (-ε)) l (nhds 0) :=
        (tendsto_logRate h.neg R).comp tendsto_map
      simpa using (h2.const_mul (|τ| * G₀ + G₁)).mul_const (poleConst R)
    refine squeeze_zero_norm' ?_ hrate
    filter_upwards [h.eventually_small one_pos] with ε hε
    have hs : -ε ≠ 0 := neg_ne_zero.mpr hε.1
    refine norm_integral_div_shift_le
      (g' := fun r => ph r * (Complex.I * (τ : ℂ)) * (g ε r - g₀ r) + ph r * (g' ε r - g₀' r))
      hs (by rw [abs_neg]; exact hε.2) (fun r => (hphd r).mul ((hgd ε hε.1 r).sub (hg₀.2.2 r)))
      ?_ ?_ ?_
    · have hg0c : Continuous g₀ := hg₀.1.continuous
      have hgc : Continuous (g ε) :=
        continuous_iff_continuousAt.mpr fun r => (hgd ε hε.1 r).continuousAt
      have hg0c' : Continuous g₀' := by
        have he : g₀' = _root_.deriv g₀ := funext fun r => (hg₀.2.2 r).deriv.symm
        rw [he]
        exact hg₀.1.continuous_deriv (by simp)
      exact ((hphc.mul continuous_const).mul (hgc.sub hg0c)).add
        (hphc.mul ((hgc' ε hε.1).sub hg0c'))
    · intro r hr
      have e1 : g ε r = 0 := by simp [g, hsupp (r, _) (Or.inl hr)]
      have e2 : g' ε r = 0 := by simp [g', hsupp₁ (r, _) (Or.inl hr)]
      have e3 : g₀ r = 0 := by simp only [g₀]; rw [hzero b hsupp r hr, hpole0]
      have e4 : g₀' r = 0 := by simp only [g₀']; rw [hzero b₁ hsupp₁ r hr, hpole0]
      simp [e1, e2, e3, e4]
    · intro r
      have e1 : ‖g ε r - g₀ r‖ ≤ G₀ * logRate (-σ) R (-ε) :=
        norm_pole1_sub_le h (hslice r) τ (a' := fun r' => d₀ (r, r')) (fun r' => hd₀ r r')
          (hd₀c.comp (continuous_const.prodMk continuous_id))
          (fun r' hr' => hsupp (r, r') (Or.inr hr')) (fun r' => hd₀b _) hε.1 hε.2
      have e2 : ‖g' ε r - g₀' r‖ ≤ G₁ * logRate (-σ) R (-ε) :=
        norm_pole1_sub_le h (hslice₁ r) τ (a' := fun r' => d₁ (r, r')) (fun r' => hd₁ r r')
          (hd₁c.comp (continuous_const.prodMk continuous_id))
          (fun r' hr' => hsupp₁ (r, r') (Or.inr hr')) (fun r' => hd₁b _) hε.1 hε.2
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hphn, one_mul, one_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have e3 := mul_le_mul_of_nonneg_left e1 (abs_nonneg τ)
      linarith
  rw [pole2_eq h]
  have hsum := hmain.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [h.eventually_small one_pos] with ε hε
  have hs : -ε ≠ 0 := neg_ne_zero.mpr hε.1
  have hcs1 : ∀ k : ℝ → ℂ, Continuous k → (∀ r, r ∉ Set.Icc (-R) R → k r = 0) →
      Integrable fun r : ℝ => ph r * k r / ((r : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I) := by
    intro k hk hks
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · simp only [div_eq_mul_inv]
      exact (hphc.mul hk).mul (hinvc _ hs)
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
      intro r hr; by_contra hn; exact hr (by simp [hks r hn])
  have hgc : Continuous (g ε) :=
    continuous_iff_continuousAt.mpr fun r => (hgd ε hε.1 r).continuousAt
  have hi0 := hcs1 g₀ hg₀.1.continuous fun r hr => by
    simp only [g₀]; rw [hzero b hsupp r hr, hpole0]
  have hi1 := hcs1 (fun r => g ε r - g₀ r) (hgc.sub hg₀.1.continuous) fun r hr => by
    have e1 : g ε r = 0 := by simp [g, hsupp (r, _) (Or.inl hr)]
    have e3 : g₀ r = 0 := by simp only [g₀]; rw [hzero b hsupp r hr, hpole0]
    rw [e1, e3, sub_zero]
  change (∫ r : ℝ, ph r * g₀ r / ((r : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I)) + _ = _
  rw [← integral_add hi0 hi1, Measure.volume_eq_prod, integral_prod]
  · refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only
    have hpull : ∫ r' : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (r : ℂ)) *
        Complex.exp (Complex.I * (τ : ℂ) * (r' : ℂ)) * b (r, r') /
          (((r : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I) * ((r' : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I)) =
        ph r * g ε r / ((r : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I) := by
      simp only [g, ph]
      rw [← integral_const_mul, ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun r' => ?_)
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hpull]
    ring
  · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · simp only [div_eq_mul_inv, mul_inv]
      have h1 := (hinvc _ hs).comp (continuous_fst (X := ℝ) (Y := ℝ))
      have h2 := (hinvc _ hs).comp (continuous_snd (X := ℝ) (Y := ℝ))
      exact (((hphc.comp continuous_fst).mul (hphc.comp continuous_snd)).mul hb.continuous).mul
        (h1.mul h2)
    · simp only [div_eq_mul_inv]
      exact (hbs.mul_left).mul_right

end

section

/-! #### Holomorphic-plus-Cauchy densities and their boundary values -/

/-- A density `H(z, y) + ν(y) / (λ(y) - z)` with `H` holomorphic in `z` near `c` and uniformly
integrable in `y`, and `ν` integrable. -/
private structure SpecData (Y : Type*) [MeasurableSpace Y] where
  μ : Measure Y
  sfin : SFinite μ
  c : ℝ
  rs : ℝ
  CH : ℝ
  Λ : ℝ
  H : ℂ → Y → ℂ
  ν : Y → ℂ
  lam : Y → ℝ
  hH_meas : Measurable (Function.uncurry H)
  hH_hol : ∀ y, DifferentiableOn ℂ (fun z => H z y) (Metric.ball (c : ℂ) rs)
  hH_int : ∀ z ∈ Metric.ball (c : ℂ) rs, Integrable (H z) μ
  hH_bd : ∀ z ∈ Metric.ball (c : ℂ) rs, ∫ y, ‖H z y‖ ∂μ ≤ CH
  hν_meas : Measurable ν
  hν_int : Integrable ν μ
  hlam_meas : Measurable lam
  hlam_bd : ∀ y, |lam y| ≤ Λ

/-- Energy window `[a, b]` at distance at least `2 δ` from the boundary of the analyticity disk. -/
private structure EnergyWindow {Y : Type*} [MeasurableSpace Y] (D : SpecData Y) (a b δ M : ℝ) : Prop where
  hδ : 0 < δ
  hδ1 : δ ≤ 1
  hball : ∀ E ∈ Set.Icc a b, Metric.closedBall (E : ℂ) (2 * δ) ⊆ Metric.ball (D.c : ℂ) D.rs
  hM : Set.Icc a b ⊆ Set.Icc (-M) M

namespace SpecData

variable {Y : Type*} [MeasurableSpace Y] (D : SpecData Y)

/-- The full density. -/
private noncomputable def dens (z : ℂ) (y : Y) : ℂ := D.H z y + D.ν y / ((D.lam y : ℂ) - z)

/-- Complex energy `E + i ε`. -/
private noncomputable def cE (ε E : ℝ) : ℂ := (E : ℂ) + (ε : ℂ) * Complex.I

/-- Full density restricted to the energy window. -/
private noncomputable def kD (a b ε : ℝ) (x : ℝ × Y) : ℂ :=
  (Set.Icc a b).indicator (fun E => D.dens (cE ε E) x.2) x.1

/-- Holomorphic kernel restricted to the energy window. -/
private noncomputable def kX (a b ε : ℝ) (x : ℝ × Y) : ℂ :=
  (Set.Icc a b).indicator (fun E => D.H (cE ε E) x.2) x.1

/-- Logarithmic kernel restricted to the energy window. -/
private noncomputable def kZ (a b ε : ℝ) (x : ℝ × Y) : ℂ :=
  (Set.Icc a b).indicator (fun E => D.ν x.2 * logKer ε (E - D.lam x.2)) x.1

/-- Boundary logarithmic kernel restricted to the energy window. -/
private noncomputable def kZ0 (a b σ : ℝ) (x : ℝ × Y) : ℂ :=
  (Set.Icc a b).indicator (fun E => D.ν x.2 * logKer0 σ (E - D.lam x.2)) x.1

private lemma cE_im (ε E : ℝ) : (cE ε E).im = ε := by simp [cE]

private lemma cE_zero (E : ℝ) : cE 0 E = (E : ℂ) := by simp [cE]

private lemma continuous_cE (ε : ℝ) : Continuous (cE ε) := by unfold cE; fun_prop

private lemma cE_mem {a b δ M : ℝ} (hW : EnergyWindow D a b δ M) {ε E : ℝ} (hE : E ∈ Set.Icc a b)
    (hε : |ε| ≤ δ) : cE ε E ∈ Metric.ball (D.c : ℂ) D.rs := by
  refine hW.hball E hE ?_
  rw [Metric.mem_closedBall, Complex.dist_eq]
  have : cE ε E - (E : ℂ) = (ε : ℂ) * Complex.I := by unfold cE; ring
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  linarith [hW.hδ]

private lemma measurable_window {f : ℝ × Y → ℂ} (a b : ℝ) (hf : Measurable f) :
    Measurable fun x : ℝ × Y => (Set.Icc a b).indicator (fun E => f (E, x.2)) x.1 := by
  have : (fun x : ℝ × Y => (Set.Icc a b).indicator (fun E => f (E, x.2)) x.1) =
      (Prod.fst ⁻¹' Set.Icc a b).indicator f := by
    funext x
    by_cases hx : x.1 ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ Prod.fst ⁻¹' Set.Icc a b from hx)]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (show x ∉ Prod.fst ⁻¹' Set.Icc a b from hx)]
  rw [this]
  exact hf.indicator (measurable_fst measurableSet_Icc)

private lemma measurable_kX (a b ε : ℝ) : Measurable (D.kX a b ε) := by
  refine measurable_window (f := fun x : ℝ × Y => D.H (cE ε x.1) x.2) a b ?_
  exact D.hH_meas.comp (((continuous_cE ε).measurable.comp measurable_fst).prodMk measurable_snd)

/-- Integrability on `ℝ × Y` of a kernel supported in a compact energy window with uniformly
bounded `L¹(Y)` norms, and the resulting norm bound. -/
private lemma integrable_of_slice_bound {f : ℝ × Y → ℂ} {a b C : ℝ} (hab : a ≤ b) (hf : Measurable f)
    (hsupp : ∀ E y, E ∉ Set.Icc a b → f (E, y) = 0)
    (hint : ∀ E ∈ Set.Icc a b, Integrable (fun y => f (E, y)) D.μ)
    (hbd : ∀ E ∈ Set.Icc a b, ∫ y, ‖f (E, y)‖ ∂D.μ ≤ C) :
    Integrable f ((volume : Measure ℝ).prod D.μ) ∧
      ∫ x, ‖f x‖ ∂((volume : Measure ℝ).prod D.μ) ≤ (b - a) * C := by
  have := D.sfin
  have hpt : ∀ E, ∫ y, ‖f (E, y)‖ ∂D.μ ≤ (Set.Icc a b).indicator (fun _ => C) E := by
    intro E
    by_cases hE : E ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hE]; exact hbd E hE
    · rw [Set.indicator_of_notMem hE]
      simp [hsupp E _ hE]
  have hCi : Integrable ((Set.Icc a b).indicator fun _ : ℝ => C) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hi : Integrable f ((volume : Measure ℝ).prod D.μ) := by
    rw [integrable_prod_iff hf.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun E => ?_
      by_cases hE : E ∈ Set.Icc a b
      · exact hint E hE
      · simp [hsupp E _ hE]
    · refine hCi.mono' (hf.norm.stronglyMeasurable.integral_prod_right).aestronglyMeasurable ?_
      refine Eventually.of_forall fun E => ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hpt E
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi.norm]
  refine (integral_mono hi.norm.integral_prod_left hCi hpt).trans_eq ?_
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le hab]

private lemma integrable_kX {a b δ M : ℝ} (hab : a ≤ b) (hW : EnergyWindow D a b δ M) {ε : ℝ}
    (hε : |ε| ≤ δ) : Integrable (D.kX a b ε) ((volume : Measure ℝ).prod D.μ) := by
  refine (D.integrable_of_slice_bound hab (D.measurable_kX a b ε)
    (fun E y hE => Set.indicator_of_notMem hE _) (fun E hE => ?_) (C := D.CH) (fun E hE => ?_)).1
  · simp only [kX, Set.indicator_of_mem hE]
    exact D.hH_int _ (D.cE_mem hW hE hε)
  · simp only [kX, Set.indicator_of_mem hE]
    exact D.hH_bd _ (D.cE_mem hW hE hε)

/-- Cauchy estimate for the difference of two nearby slices of the holomorphic kernel, in `L¹`. -/
private lemma integral_norm_H_sub_le {z₀ z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.closedBall z₀ (2 * δ) ⊆ Metric.ball (D.c : ℂ) D.rs) (hz : ‖z - z₀‖ ≤ δ) :
    ∫ y, ‖D.H z y - D.H z₀ y‖ ∂D.μ ≤ ‖z - z₀‖ / δ * D.CH := by
  have := D.sfin
  have h2δ : 0 < 2 * δ := by linarith
  have hzb : z ∈ Metric.ball z₀ (2 * δ) := by
    rw [Metric.mem_ball, Complex.dist_eq]; linarith
  have hz₀b : z₀ ∈ Metric.ball z₀ (2 * δ) := Metric.mem_ball_self h2δ
  have hcirc : ∀ θ, circleMap z₀ (2 * δ) θ ∈ Metric.ball (D.c : ℂ) D.rs := fun θ =>
    hball (Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ h2δ.le θ))
  let I : Set ℝ := Set.Ioc 0 (2 * Real.pi)
  have hI : (volume.restrict I).real Set.univ = 2 * Real.pi := by
    simp [I, Real.volume_real_Ioc_of_le Real.two_pi_pos.le]
  have hcm : Continuous (circleMap z₀ (2 * δ)) := continuous_circleMap _ _
  -- The circle average of `‖H‖` is integrable with integral at most `2π CH`.
  have hGm : Measurable fun q : ℝ × Y => D.H (circleMap z₀ (2 * δ) q.1) q.2 :=
    D.hH_meas.comp ((hcm.measurable.comp measurable_fst).prodMk measurable_snd)
  have hG : Integrable (fun q : ℝ × Y => D.H (circleMap z₀ (2 * δ) q.1) q.2)
      ((volume.restrict I).prod D.μ) := by
    rw [integrable_prod_iff hGm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun θ => D.hH_int _ (hcirc θ), ?_⟩
    refine (integrable_const D.CH).mono'
      (hGm.norm.stronglyMeasurable.integral_prod_right).aestronglyMeasurable ?_
    refine Eventually.of_forall fun θ => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact D.hH_bd _ (hcirc θ)
  have hGle : ∫ y, (∫ θ in I, ‖D.H (circleMap z₀ (2 * δ) θ) y‖) ∂D.μ ≤ 2 * Real.pi * D.CH := by
    rw [← integral_integral_swap (f := fun θ y => ‖D.H (circleMap z₀ (2 * δ) θ) y‖) hG.norm]
    refine (integral_mono hG.norm.integral_prod_left (integrable_const D.CH)
      fun θ => D.hH_bd _ (hcirc θ)).trans_eq ?_
    rw [integral_const, hI, smul_eq_mul]
  -- Pointwise Cauchy estimate.
  have hpt : ∀ y, ‖D.H z y - D.H z₀ y‖ ≤
      (‖z - z₀‖ / δ / (2 * Real.pi)) * ∫ θ in I, ‖D.H (circleMap z₀ (2 * δ) θ) y‖ := by
    intro y
    have hd : DifferentiableOn ℂ (fun w => D.H w y) (Metric.closedBall z₀ (2 * δ)) :=
      (D.hH_hol y).mono hball
    have h1 := hd.circleIntegral_sub_inv_smul hzb
    have h2 := hd.circleIntegral_sub_inv_smul hz₀b
    have hcontH : Continuous fun θ => D.H (circleMap z₀ (2 * δ) θ) y :=
      hd.continuousOn.comp_continuous hcm fun θ =>
        Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ h2δ.le θ)
    have hne : ∀ w ∈ Metric.ball z₀ (2 * δ), ∀ θ, circleMap z₀ (2 * δ) θ - w ≠ 0 := by
      intro w hw θ h0
      have := circleMap_mem_sphere z₀ h2δ.le θ
      rw [sub_eq_zero.mp h0, Metric.mem_sphere] at this
      rw [Metric.mem_ball] at hw
      linarith
    have hci : ∀ w ∈ Metric.ball z₀ (2 * δ),
        CircleIntegrable (fun ζ => (ζ - w)⁻¹ • D.H ζ y) z₀ (2 * δ) := by
      intro w hw
      refine Continuous.intervalIntegrable ?_ _ _
      exact ((hcm.sub continuous_const).inv₀ (hne w hw)).smul hcontH
    have h3 : (2 * Real.pi * Complex.I : ℂ) • (D.H z y - D.H z₀ y) =
        ∮ ζ in C(z₀, 2 * δ), ((ζ - z)⁻¹ • D.H ζ y - (ζ - z₀)⁻¹ • D.H ζ y) := by
      rw [circleIntegral.integral_sub (hci z hzb) (hci z₀ hz₀b), h1, h2, smul_sub]
    have h4 : ‖∮ ζ in C(z₀, 2 * δ), ((ζ - z)⁻¹ • D.H ζ y - (ζ - z₀)⁻¹ • D.H ζ y)‖ ≤
        ∫ θ in I, ‖z - z₀‖ / δ * ‖D.H (circleMap z₀ (2 * δ) θ) y‖ := by
      rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
      refine norm_integral_le_of_norm_le
        ((hcontH.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _) ?_
      refine Eventually.of_forall fun θ => ?_
      have hζ : ‖circleMap z₀ (2 * δ) θ - z₀‖ = 2 * δ := by
        simp [abs_of_pos hδ]
      have hζz : δ ≤ ‖circleMap z₀ (2 * δ) θ - z‖ := by
        have := norm_sub_norm_le (circleMap z₀ (2 * δ) θ - z₀) (z - z₀)
        rw [sub_sub_sub_cancel_right, hζ] at this
        linarith
      have hdiff : (circleMap z₀ (2 * δ) θ - z)⁻¹ - (circleMap z₀ (2 * δ) θ - z₀)⁻¹ =
          (z - z₀) * ((circleMap z₀ (2 * δ) θ - z)⁻¹ * (circleMap z₀ (2 * δ) θ - z₀)⁻¹) := by
        have e1 := hne z hzb θ
        have e2 := hne z₀ hz₀b θ
        field_simp
        ring
      rw [← sub_smul, hdiff, deriv_circleMap, smul_eq_mul, smul_eq_mul]
      simp only [norm_mul, norm_inv, hζ, Complex.norm_I, mul_one, norm_circleMap_zero]
      rw [abs_of_pos h2δ]
      have hinv : ‖circleMap z₀ (2 * δ) θ - z‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hζz
      calc 2 * δ * (‖z - z₀‖ * (‖circleMap z₀ (2 * δ) θ - z‖⁻¹ * (2 * δ)⁻¹) *
            ‖D.H (circleMap z₀ (2 * δ) θ) y‖)
          = ‖z - z₀‖ * ‖circleMap z₀ (2 * δ) θ - z‖⁻¹ * ‖D.H (circleMap z₀ (2 * δ) θ) y‖ := by
            field_simp
        _ ≤ ‖z - z₀‖ * δ⁻¹ * ‖D.H (circleMap z₀ (2 * δ) θ) y‖ := by gcongr
        _ = ‖z - z₀‖ / δ * ‖D.H (circleMap z₀ (2 * δ) θ) y‖ := by rw [div_eq_mul_inv]
    rw [← h3, norm_smul, integral_const_mul] at h4
    have h5 : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    rw [h5] at h4
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.two_pi_pos, mul_comm]
    exact h4
  have hint : Integrable (fun y => ∫ θ in I, ‖D.H (circleMap z₀ (2 * δ) θ) y‖) D.μ :=
    hG.norm.integral_prod_right
  calc ∫ y, ‖D.H z y - D.H z₀ y‖ ∂D.μ
      ≤ ∫ y, (‖z - z₀‖ / δ / (2 * Real.pi)) *
          (∫ θ in I, ‖D.H (circleMap z₀ (2 * δ) θ) y‖) ∂D.μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hint.const_mul _) (Eventually.of_forall hpt)
    _ = (‖z - z₀‖ / δ / (2 * Real.pi)) *
          ∫ y, (∫ θ in I, ‖D.H (circleMap z₀ (2 * δ) θ) y‖) ∂D.μ := integral_const_mul _ _
    _ ≤ (‖z - z₀‖ / δ / (2 * Real.pi)) * (2 * Real.pi * D.CH) :=
        mul_le_mul_of_nonneg_left hGle (by positivity)
    _ = ‖z - z₀‖ / δ * D.CH := by
        have := Real.pi_pos.ne'
        field_simp

/-- `L¹` convergence of the holomorphic kernels as `ε → 0`. -/
private lemma integral_norm_kX_sub_le {a b δ M : ℝ} (hab : a ≤ b) (hW : EnergyWindow D a b δ M) {ε : ℝ}
    (hε : |ε| ≤ δ) :
    ∫ x, ‖D.kX a b ε x - D.kX a b 0 x‖ ∂((volume : Measure ℝ).prod D.μ) ≤
      (b - a) * (|ε| / δ * D.CH) := by
  have h0 : |(0 : ℝ)| ≤ δ := by simpa using hW.hδ.le
  refine (D.integrable_of_slice_bound hab ((D.measurable_kX a b ε).sub (D.measurable_kX a b 0))
    (fun E y hE => ?_) (fun E hE => ?_) (C := |ε| / δ * D.CH) (fun E hE => ?_)).2
  · simp [kX, Set.indicator_of_notMem hE]
  · simp only [Pi.sub_apply, kX, Set.indicator_of_mem hE]
    exact (D.hH_int _ (D.cE_mem hW hE hε)).sub (D.hH_int _ (D.cE_mem hW hE h0))
  · simp only [Pi.sub_apply, kX, Set.indicator_of_mem hE, cE_zero]
    have hn : ‖cE ε E - (E : ℂ)‖ = |ε| := by
      have : cE ε E - (E : ℂ) = (ε : ℂ) * Complex.I := by unfold cE; ring
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have := D.integral_norm_H_sub_le hW.hδ (hW.hball E hE) (z := cE ε E) (by rw [hn]; exact hε)
    rwa [hn] at this

/-- Integrability and `L¹` bounds for kernels of the form `1_{[a,b]}(E) ν(y) k(E - λ(y))`. -/
private lemma integrable_shift_kernel {a b M : ℝ} (hM : Set.Icc a b ⊆ Set.Icc (-M) M) {k : ℝ → ℂ}
    (hk : Measurable k) (hki : IntegrableOn k (Set.Icc (-(M + D.Λ)) (M + D.Λ))) :
    Integrable (fun x : ℝ × Y => (Set.Icc a b).indicator (fun E => D.ν x.2 * k (E - D.lam x.2)) x.1)
        ((volume : Measure ℝ).prod D.μ) ∧
      ∫ x : ℝ × Y, ‖(Set.Icc a b).indicator (fun E => D.ν x.2 * k (E - D.lam x.2)) x.1‖
          ∂((volume : Measure ℝ).prod D.μ) ≤
        (∫ y, ‖D.ν y‖ ∂D.μ) * ∫ r in Set.Icc (-(M + D.Λ)) (M + D.Λ), ‖k r‖ := by
  have := D.sfin
  set R := M + D.Λ
  let f : ℝ × Y → ℂ := fun x => (Set.Icc a b).indicator (fun E => D.ν x.2 * k (E - D.lam x.2)) x.1
  have hfm : Measurable f :=
    measurable_window (f := fun x : ℝ × Y => D.ν x.2 * k (x.1 - D.lam x.2)) a b
      ((D.hν_meas.comp measurable_snd).mul
        (hk.comp (measurable_fst.sub (D.hlam_meas.comp measurable_snd))))
  -- The energy slice is dominated by a translate of the window kernel.
  have hdom : ∀ y, Integrable (fun E : ℝ => ‖D.ν y‖ *
      (Set.Icc (-R) R).indicator (fun r => ‖k r‖) (E - D.lam y)) := fun y =>
    (((integrable_indicator_iff measurableSet_Icc).mpr hki.norm).comp_sub_right
      (D.lam y)).const_mul _
  have hle : ∀ y E, ‖f (E, y)‖ ≤ ‖D.ν y‖ *
      (Set.Icc (-R) R).indicator (fun r => ‖k r‖) (E - D.lam y) := by
    intro y E
    by_cases hE : E ∈ Set.Icc a b
    · have hmem : E - D.lam y ∈ Set.Icc (-R) R := by
        have h1 := hM hE
        have h2 := abs_le.mp (D.hlam_bd y)
        exact ⟨by simp only [R]; linarith [h1.1, h2.2], by simp only [R]; linarith [h1.2, h2.1]⟩
      simp only [f, Set.indicator_of_mem hE, Set.indicator_of_mem hmem, norm_mul, le_refl]
    · simp only [f, Set.indicator_of_notMem hE, norm_zero]
      exact mul_nonneg (norm_nonneg _) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
  have hval : ∀ y, ∫ E : ℝ, ‖D.ν y‖ *
      (Set.Icc (-R) R).indicator (fun r => ‖k r‖) (E - D.lam y) =
        ‖D.ν y‖ * ∫ r in Set.Icc (-R) R, ‖k r‖ := by
    intro y
    rw [integral_const_mul, integral_sub_right_eq_self
      (fun E => (Set.Icc (-R) R).indicator (fun r => ‖k r‖) E) (D.lam y),
      integral_indicator measurableSet_Icc]
  have hslice : ∀ y, Integrable fun E : ℝ => f (E, y) := fun y =>
    (hdom y).mono' (hfm.comp measurable_prodMk_right).aestronglyMeasurable
      (Eventually.of_forall (hle y))
  have hbd : ∀ y, ∫ E : ℝ, ‖f (E, y)‖ ≤ ‖D.ν y‖ * ∫ r in Set.Icc (-R) R, ‖k r‖ := fun y => by
    rw [← hval y]
    exact integral_mono (hslice y).norm (hdom y) (hle y)
  have hi : Integrable f ((volume : Measure ℝ).prod D.μ) := by
    rw [integrable_prod_iff' hfm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hslice, ?_⟩
    refine (D.hν_int.norm.mul_const (∫ r in Set.Icc (-R) R, ‖k r‖)).mono'
      (hfm.norm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable ?_
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hbd y
  refine ⟨hi, ?_⟩
  change ∫ x, ‖f x‖ ∂_ ≤ _
  rw [integral_prod_symm _ hi.norm, ← integral_mul_const]
  exact integral_mono hi.norm.integral_prod_right (D.hν_int.norm.mul_const _) hbd

private lemma integrableOn_logKer {R ε : ℝ} (hε : |ε| ≤ 1) : IntegrableOn (logKer ε) (Set.Icc (-R) R) := by
  refine (integrableOn_logMaj R).mono'
    (measurable_logKer_uncurry.comp measurable_prodMk_left).aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero (Set.Icc (-R) R)] with r hr using norm_logKer_le hε hr

private lemma integrableOn_logKer0 {R σ : ℝ} (hσ : |σ| ≤ 1) :
    IntegrableOn (logKer0 σ) (Set.Icc (-R) R) :=
  (integrableOn_logMaj R).mono' (measurable_logKer0 σ).aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_logKer0_le hσ)

private lemma integrable_kZ {a b M : ℝ} (hM : Set.Icc a b ⊆ Set.Icc (-M) M) {ε : ℝ} (hε : |ε| ≤ 1) :
    Integrable (D.kZ a b ε) ((volume : Measure ℝ).prod D.μ) :=
  (D.integrable_shift_kernel hM (measurable_logKer_uncurry.comp measurable_prodMk_left)
    (integrableOn_logKer hε)).1

private lemma integrable_kZ0 {a b M : ℝ} (hM : Set.Icc a b ⊆ Set.Icc (-M) M) {σ : ℝ} (hσ : |σ| ≤ 1) :
    Integrable (D.kZ0 a b σ) ((volume : Measure ℝ).prod D.μ) :=
  (D.integrable_shift_kernel hM (measurable_logKer0 σ) (integrableOn_logKer0 hσ)).1

/-- `L¹` convergence of the logarithmic kernels as `ε → 0^σ`. -/
private lemma integral_norm_kZ_sub_le {a b M : ℝ} (hM : Set.Icc a b ⊆ Set.Icc (-M) M) {ε σ : ℝ}
    (hε : |ε| ≤ 1) (hσ : |σ| ≤ 1) :
    ∫ x, ‖D.kZ a b ε x - D.kZ0 a b σ x‖ ∂((volume : Measure ℝ).prod D.μ) ≤
      (∫ y, ‖D.ν y‖ ∂D.μ) * logRate σ (M + D.Λ) ε := by
  have h1 := (D.integrable_shift_kernel hM (k := fun r => logKer ε r - logKer0 σ r)
    ((measurable_logKer_uncurry.comp measurable_prodMk_left).sub (measurable_logKer0 σ))
    ((integrableOn_logKer hε).sub (integrableOn_logKer0 hσ))).2
  refine le_trans (le_of_eq ?_) h1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x.1 ∈ Set.Icc a b
  · simp only [kZ, kZ0, Set.indicator_of_mem hx, mul_sub]
  · simp only [kZ, kZ0, Set.indicator_of_notMem hx, sub_zero]

end SpecData

end

section

/-- Leibniz bound for iterated derivatives of a product at a point. -/
private lemma norm_iteratedDeriv_mul_le_sum {f g : ℝ → ℂ} {n : ℕ} {x : ℝ} {F G : ℕ → ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hF : ∀ i, ‖iteratedDeriv i f x‖ ≤ F i) (hG : ∀ i, ‖iteratedDeriv i g x‖ ≤ G i) :
    ‖iteratedDeriv n (fun t => f t * g t) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * F i * G (n - i) := by
  have h1 := iteratedDeriv_fun_mul (n := n) (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top))
  rw [h1]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have hFi : 0 ≤ F i := (norm_nonneg _).trans (hF i)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hF i) (by positivity)) (hG _) (norm_nonneg _)
    (by positivity)

namespace SmoothProfile

variable {Y : Type*} [MeasurableSpace Y] {A B : ℝ → Y → ℂ}

private lemma mul (hA : SmoothProfile A) (hB : SmoothProfile B) :
    SmoothProfile (fun u y => A u y * B u y) where
  meas := hA.meas.mul hB.meas
  smooth := fun y => (hA.smooth y).mul (hB.smooth y)
  bd := fun k => by
    choose F hF using hA.bd
    choose G hG using hB.bd
    exact ⟨_, fun u y => norm_iteratedDeriv_mul_le_sum (hA.smooth y).contDiffAt
      (hB.smooth y).contDiffAt (fun i => hF i u y) (fun i => hG i u y)⟩

private lemma phase (τ : ℝ) : SmoothProfile (fun (u : ℝ) (_ : Y) =>
    Complex.exp (Complex.I * (τ : ℂ) * (u : ℂ))) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ)))
      (Complex.exp (Complex.I * (τ : ℂ) * (u : ℂ)) * (Complex.I * (τ : ℂ))) u := fun u => by
    have h0 : HasDerivAt (fun t : ℝ => Complex.I * (τ : ℂ) * (t : ℂ)) (Complex.I * (τ : ℂ)) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * (τ : ℂ))
    exact h0.cexp
  have hit : ∀ k : ℕ, iteratedDeriv k (fun t : ℝ => Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ))) =
      fun t : ℝ => Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ)) * (Complex.I * (τ : ℂ)) ^ k := by
    intro k
    induction k with
    | zero => funext t; simp [iteratedDeriv_zero]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      rw [((hd t).mul_const _).deriv, pow_succ]
      ring
  refine ⟨by unfold Function.uncurry; fun_prop, fun _ => ?_, fun k => ⟨|τ| ^ k, fun u _ => ?_⟩⟩
  · have h1 : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
    exact (contDiff_const.mul h1).cexp
  · rw [hit k, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp]
    simp

end SmoothProfile

/-- Energy tests `g` on the window `[a, b]` with energy derivative `g₁`. -/
private structure EnergyTest {Y : Type*} [MeasurableSpace Y] (a b : ℝ) (g g₁ : ℝ → Y → ℂ) : Prop where
  meas : Measurable (Function.uncurry g)
  meas₁ : Measurable (Function.uncurry g₁)
  hd : ∀ y E, HasDerivAt (fun t => g t y) (g₁ E y) E
  hc : ∀ y, Continuous fun E => g₁ E y
  supp : ∀ E y, E ∉ Set.Icc a b → g E y = 0
  bd : ∃ C, 0 ≤ C ∧ ∀ E y, ‖g E y‖ ≤ C ∧ ‖g₁ E y‖ ≤ C

private lemma EnergyTest.supp₁ {Y : Type*} [MeasurableSpace Y] {a b : ℝ} {g g₁ : ℝ → Y → ℂ}
    (h : EnergyTest a b g g₁) : ∀ E y, E ∉ Set.Icc a b → g₁ E y = 0 := by
  intro E y hE
  have hev : (fun t => g t y) =ᶠ[nhds E] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hE] with t ht using h.supp t y ht
  exact (h.hd y E).unique ((hasDerivAt_const E (0 : ℂ)).congr_of_eventuallyEq hev)

private lemma EnergyTest.integrable {Y : Type*} [MeasurableSpace Y] {a b : ℝ} {g g₁ : ℝ → Y → ℂ}
    (h : EnergyTest a b g g₁) {ρ : Measure (ℝ × Y)} {X : ℝ × Y → ℂ} (hX : Integrable X ρ) :
    Integrable (fun x : ℝ × Y => g x.1 x.2 * X x) ρ ∧
      Integrable (fun x : ℝ × Y => g₁ x.1 x.2 * X x) ρ := by
  obtain ⟨C, -, hC⟩ := h.bd
  exact ⟨hX.bdd_mul (c := C) (h.meas : Measurable fun x : ℝ × Y => g x.1 x.2).aestronglyMeasurable
      (Eventually.of_forall fun x => (hC x.1 x.2).1),
    hX.bdd_mul (c := C) (h.meas₁ : Measurable fun x : ℝ × Y => g₁ x.1 x.2).aestronglyMeasurable
      (Eventually.of_forall fun x => (hC x.1 x.2).2)⟩

namespace SpecData

variable {Y : Type*} [MeasurableSpace Y] (D : SpecData Y)

/-- Regular pole kernel `r ↦ -1 / (r + i ε)`. -/
private noncomputable def kinv (ε r : ℝ) : ℂ := -((r : ℂ) + (ε : ℂ) * Complex.I)⁻¹

private lemma continuous_kinv {ε : ℝ} (hε : ε ≠ 0) : Continuous (kinv ε) :=
  ((continuous_shift_I ε).inv₀ fun r => shift_ne_zero hε r).neg

/-- Cauchy kernel restricted to the energy window. -/
private noncomputable def kP (a b ε : ℝ) (x : ℝ × Y) : ℂ :=
  (Set.Icc a b).indicator (fun E => D.ν x.2 * kinv ε (E - D.lam x.2)) x.1

private lemma kD_eq (a b ε : ℝ) (x : ℝ × Y) : D.kD a b ε x = D.kX a b ε x + D.kP a b ε x := by
  by_cases hx : x.1 ∈ Set.Icc a b
  · simp only [kD, kX, kP, Set.indicator_of_mem hx, dens, kinv, div_eq_mul_inv]
    have : (((x.1 - D.lam x.2 : ℝ) : ℂ) + (ε : ℂ) * Complex.I) = -((D.lam x.2 : ℂ) - cE ε x.1) := by
      unfold cE; push_cast; ring
    rw [this, inv_neg, neg_neg]
  · simp only [kD, kX, kP, Set.indicator_of_notMem hx, add_zero]

private lemma integrable_kP {a b M : ℝ} (hM : Set.Icc a b ⊆ Set.Icc (-M) M) {ε : ℝ} (hε : ε ≠ 0) :
    Integrable (D.kP a b ε) ((volume : Measure ℝ).prod D.μ) :=
  (D.integrable_shift_kernel hM (continuous_kinv hε).measurable
    (continuous_kinv hε).continuousOn.integrableOn_Icc).1

private lemma integrable_kD {a b δ M : ℝ} (hab : a ≤ b) (hW : EnergyWindow D a b δ M) {ε : ℝ}
    (hε0 : ε ≠ 0) (hε : |ε| ≤ δ) : Integrable (D.kD a b ε) ((volume : Measure ℝ).prod D.μ) :=
  ((D.integrable_kX hab hW hε).add (D.integrable_kP hW.hM hε0)).congr
    (Eventually.of_forall fun x => (D.kD_eq a b ε x).symm)

/-- Integration by parts in the energy: the Cauchy part of the density acts on the energy
derivative of a test through the logarithmic kernel. -/
private lemma integral_test_kD {a b δ M : ℝ} (hab : a ≤ b) (hW : EnergyWindow D a b δ M) {ε : ℝ}
    (hε0 : ε ≠ 0) (hε : |ε| ≤ δ) {g g₁ : ℝ → Y → ℂ} (hg : EnergyTest a b g g₁) :
    ∫ x : ℝ × Y, g x.1 x.2 * D.kD a b ε x ∂((volume : Measure ℝ).prod D.μ) =
      (∫ x : ℝ × Y, g x.1 x.2 * D.kX a b ε x ∂((volume : Measure ℝ).prod D.μ)) +
        ∫ x : ℝ × Y, g₁ x.1 x.2 * D.kZ a b ε x ∂((volume : Measure ℝ).prod D.μ) := by
  have := D.sfin
  have hε1 : |ε| ≤ 1 := hε.trans hW.hδ1
  have hiX := (hg.integrable (D.integrable_kX hab hW hε)).1
  have hiP := (hg.integrable (D.integrable_kP hW.hM hε0)).1
  have hiZ := (hg.integrable (D.integrable_kZ hW.hM hε1)).2
  have hsplit : ∫ x : ℝ × Y, g x.1 x.2 * D.kD a b ε x ∂((volume : Measure ℝ).prod D.μ) =
      (∫ x : ℝ × Y, g x.1 x.2 * D.kX a b ε x ∂((volume : Measure ℝ).prod D.μ)) +
        ∫ x : ℝ × Y, g x.1 x.2 * D.kP a b ε x ∂((volume : Measure ℝ).prod D.μ) := by
    rw [← integral_add hiX hiP]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [D.kD_eq, mul_add]
  rw [hsplit, integral_prod_symm _ hiP, integral_prod_symm _ hiZ]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hP : ∀ E : ℝ, g E y * D.kP a b ε (E, y) =
      D.ν y * -(g E y / (((E - D.lam y : ℝ) : ℂ) + (ε : ℂ) * Complex.I)) := by
    intro E
    by_cases hE : E ∈ Set.Icc a b
    · simp only [kP, Set.indicator_of_mem hE, kinv, div_eq_mul_inv]
      ring
    · simp [hg.supp E y hE]
  have hZ : ∀ E : ℝ, g₁ E y * D.kZ a b ε (E, y) = D.ν y * (g₁ E y * logKer ε (E - D.lam y)) := by
    intro E
    by_cases hE : E ∈ Set.Icc a b
    · simp only [kZ, Set.indicator_of_mem hE]
      ring
    · simp [hg.supp₁ E y hE]
  simp only [hP, hZ]
  rw [integral_const_mul, integral_const_mul, integral_neg]
  congr 1
  -- Translate the energy by the spectral value and integrate by parts.
  have ht1 : ∫ E : ℝ, g E y / (((E - D.lam y : ℝ) : ℂ) + (ε : ℂ) * Complex.I) =
      ∫ r : ℝ, g (D.lam y + r) y / ((r : ℂ) + (ε : ℂ) * Complex.I) := by
    rw [← integral_add_left_eq_self
      (fun E => g E y / (((E - D.lam y : ℝ) : ℂ) + (ε : ℂ) * Complex.I)) (D.lam y)]
    simp only [add_sub_cancel_left]
  have ht2 : ∫ E : ℝ, g₁ E y * logKer ε (E - D.lam y) =
      ∫ r : ℝ, g₁ (D.lam y + r) y * logKer ε r := by
    rw [← integral_add_left_eq_self (fun E => g₁ E y * logKer ε (E - D.lam y)) (D.lam y)]
    simp only [add_sub_cancel_left]
  have hout : ∀ r : ℝ, r ∉ Set.Icc (-(M + D.Λ)) (M + D.Λ) → D.lam y + r ∉ Set.Icc a b := by
    intro r hr hmem
    have h1 := hW.hM hmem
    have h2 := abs_le.mp (D.hlam_bd y)
    exact hr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  rw [ht1, ht2, integral_div_shift_eq (R := M + D.Λ) (g' := fun r => g₁ (D.lam y + r) y) hε0
    (fun r => (hg.hd y (D.lam y + r)).comp_const_add (D.lam y) r)
    ((hg.hc y).comp (continuous_const.add continuous_id))
    (fun r hr => ⟨hg.supp _ _ (hout r hr), hg.supp₁ _ _ (hout r hr)⟩), neg_neg,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro r hr
  rw [hg.supp₁ _ _ (hout r hr), zero_mul]

/-- Total `L¹` distance between the regularized and boundary kernels. -/
private noncomputable def kerRate (a b δ M σ ε : ℝ) : ℝ :=
  (b - a) * (|ε| / δ * D.CH) + (∫ y, ‖D.ν y‖ ∂D.μ) * logRate σ (M + D.Λ) ε

private lemma tendsto_kerRate {σ : ℝ} {l : Filter ℝ} (h : IsSide σ l) (a b δ M : ℝ) :
    Tendsto (D.kerRate a b δ M σ) l (nhds 0) := by
  have h1 : Tendsto (fun ε : ℝ => (b - a) * (|ε| / δ * D.CH)) l (nhds 0) := by
    have hc : Continuous fun ε : ℝ => (b - a) * (|ε| / δ * D.CH) := by fun_prop
    have := (hc.tendsto 0).mono_left h.le_nhds
    simpa using this
  have h2 := (tendsto_logRate h (M + D.Λ)).const_mul (∫ y, ‖D.ν y‖ ∂D.μ)
  have h3 := h1.add h2
  rw [mul_zero, add_zero] at h3
  exact h3

/-- Boundary pairing of the density with an energy test. -/
private noncomputable def bdry (a b σ : ℝ) (g g₁ : ℝ → Y → ℂ) : ℂ :=
  (∫ x : ℝ × Y, g x.1 x.2 * D.kX a b 0 x ∂((volume : Measure ℝ).prod D.μ)) +
    ∫ x : ℝ × Y, g₁ x.1 x.2 * D.kZ0 a b σ x ∂((volume : Measure ℝ).prod D.μ)

private lemma norm_integral_mul_sub_le {ρ : Measure (ℝ × Y)} {g g' X X' : ℝ × Y → ℂ} {C e : ℝ}
    (hg : ∀ x, ‖g x‖ ≤ C) (hgg : ∀ x, ‖g' x - g x‖ ≤ e) (hX : Integrable X ρ) (hX' : Integrable X' ρ)
    (hi : Integrable (fun x => g x * X x) ρ) (hi' : Integrable (fun x => g' x * X' x) ρ) :
    ‖(∫ x, g' x * X' x ∂ρ) - ∫ x, g x * X x ∂ρ‖ ≤
      e * (∫ x, ‖X x‖ ∂ρ) + (e + C) * ∫ x, ‖X' x - X x‖ ∂ρ := by
  have hd : Integrable (fun x => ‖X' x - X x‖) ρ := (hX'.sub hX).norm
  rw [← integral_sub hi' hi, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hX.norm.const_mul _) (hd.const_mul _)]
  refine norm_integral_le_of_norm_le
    ((hX.norm.const_mul _).add (hd.const_mul _)) (Eventually.of_forall fun x => ?_)
  have h1 : g' x * X' x - g x * X x = (g' x - g x) * X x + g' x * (X' x - X x) := by ring
  have h2 : ‖g' x‖ ≤ e + C := by
    have : g' x = (g' x - g x) + g x := by ring
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (hgg x) (hg x))
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (hgg x) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

/-- Total `L¹` mass of the boundary kernels. -/
private noncomputable def kerMass (a b σ : ℝ) : ℝ :=
  (∫ x, ‖D.kX a b 0 x‖ ∂((volume : Measure ℝ).prod D.μ)) +
    ∫ x, ‖D.kZ0 a b σ x‖ ∂((volume : Measure ℝ).prod D.μ)

/-- Rate of convergence of the density pairing to its boundary value, for energy tests that are
uniformly `e`-close to a limiting test. -/
private lemma norm_test_kD_sub_le {σ : ℝ} {l : Filter ℝ} (h : IsSide σ l) {a b δ M : ℝ} (hab : a ≤ b)
    (hW : EnergyWindow D a b δ M) {g g₁ gε gε₁ : ℝ → Y → ℂ} {C e ε : ℝ}
    (hg : EnergyTest a b g g₁) (hgε : EnergyTest a b gε gε₁) (hC0 : 0 ≤ C) (he0 : 0 ≤ e)
    (hC : ∀ E y, ‖g E y‖ ≤ C ∧ ‖g₁ E y‖ ≤ C)
    (hdiff : ∀ E y, ‖gε E y - g E y‖ ≤ e ∧ ‖gε₁ E y - g₁ E y‖ ≤ e) (hε0 : ε ≠ 0) (hε : |ε| ≤ δ) :
    ‖(∫ x : ℝ × Y, gε x.1 x.2 * D.kD a b ε x ∂((volume : Measure ℝ).prod D.μ)) -
      D.bdry a b σ g g₁‖ ≤ e * D.kerMass a b σ + (e + C) * D.kerRate a b δ M σ ε := by
  have h0 : |(0 : ℝ)| ≤ δ := by simpa using hW.hδ.le
  have hX0 := D.integrable_kX hab hW h0
  have hZ0 := D.integrable_kZ0 hW.hM h.abs_le
  have hε1 : |ε| ≤ 1 := hε.trans hW.hδ1
  have hXε := D.integrable_kX hab hW hε
  have hZε := D.integrable_kZ hW.hM hε1
  rw [D.integral_test_kD hab hW hε0 hε hgε, bdry, add_sub_add_comm]
  have e1 := norm_integral_mul_sub_le (g := fun x : ℝ × Y => g x.1 x.2)
    (g' := fun x : ℝ × Y => gε x.1 x.2) (C := C) (e := e) (fun x => (hC x.1 x.2).1)
    (fun x => (hdiff x.1 x.2).1) hX0 hXε (hg.integrable hX0).1 (hgε.integrable hXε).1
  have e2 := norm_integral_mul_sub_le (g := fun x : ℝ × Y => g₁ x.1 x.2)
    (g' := fun x : ℝ × Y => gε₁ x.1 x.2) (C := C) (e := e) (fun x => (hC x.1 x.2).2)
    (fun x => (hdiff x.1 x.2).2) hZ0 hZε (hg.integrable hZ0).2 (hgε.integrable hZε).2
  have e3 := D.integral_norm_kX_sub_le hab hW hε
  have e4 := D.integral_norm_kZ_sub_le hW.hM hε1 h.abs_le
  refine (norm_add_le _ _).trans ((add_le_add e1 e2).trans ?_)
  have e5 := mul_le_mul_of_nonneg_left (add_le_add e3 e4) (add_nonneg he0 hC0)
  unfold kerRate kerMass
  linarith

end SpecData

end

section

/-! #### Pair tests, their boundary pairing, and the double-pole limit -/

section PairTests

variable {Y : Type*} [MeasurableSpace Y]

/-- Energy test built from an energy weight and two shifted profiles. -/
private noncomputable def pairTest (w : ℝ → ℂ) (A B : ℝ → Y → ℂ) (p : ℝ × ℝ) : ℝ → Y → ℂ := fun E y =>
  w E * (A (E + p.1) y * B (E + p.2) y)

/-- Energy derivative of `pairTest`. -/
private noncomputable def pairTest₁ (w : ℝ → ℂ) (A B : ℝ → Y → ℂ) (p : ℝ × ℝ) : ℝ → Y → ℂ := fun E y =>
  deriv w E * (A (E + p.1) y * B (E + p.2) y) +
    w E * (profileDeriv A (E + p.1) y * B (E + p.2) y + A (E + p.1) y * profileDeriv B (E + p.2) y)

/-- Smooth energy weight supported in `[a, b]`. -/
private structure EnergyWeight (a b : ℝ) (w : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ w
  supp : ∀ E, E ∉ Set.Icc a b → w E = 0

private lemma EnergyWeight.deriv_supp {a b : ℝ} {w : ℝ → ℂ} (hw : EnergyWeight a b w) :
    ∀ E, E ∉ Set.Icc a b → deriv w E = 0 := by
  intro E hE
  have hev : w =ᶠ[nhds E] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hE] with t ht using hw.supp t ht
  rw [hev.deriv_eq, deriv_const]

private lemma EnergyWeight.bound {a b : ℝ} {w : ℝ → ℂ} (hw : EnergyWeight a b w) :
    ∃ W, 0 ≤ W ∧ (∀ E, ‖w E‖ ≤ W) ∧ ∀ E, ‖deriv w E‖ ≤ W := by
  have hcs : ∀ f : ℝ → ℂ, (∀ E, E ∉ Set.Icc a b → f E = 0) → HasCompactSupport f := by
    intro f hf
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) ?_
    intro r hr; by_contra hn; exact hr (hf r hn)
  obtain ⟨C₀, h₀⟩ := (hcs w hw.supp).exists_bound_of_continuous hw.smooth.continuous
  obtain ⟨C₁, h₁⟩ := (hcs _ hw.deriv_supp).exists_bound_of_continuous
    (hw.smooth.continuous_deriv (by simp))
  exact ⟨max C₀ C₁, (norm_nonneg _).trans ((h₀ 0).trans (le_max_left _ _)),
    fun E => (h₀ E).trans (le_max_left _ _), fun E => (h₁ E).trans (le_max_right _ _)⟩

/-- The compensating phase keeps an energy weight admissible. -/
private lemma EnergyWeight.phase {a b : ℝ} {w : ℝ → ℂ} (hw : EnergyWeight a b w) (τ : ℝ) :
    EnergyWeight a b (fun E => w E * Complex.exp (-(Complex.I * ((2 * τ * E : ℝ) : ℂ)))) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => ((2 * τ * t : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact ⟨hw.smooth.mul ((contDiff_const.mul h1).neg).cexp,
    fun E hE => by rw [hw.supp E hE, zero_mul]⟩

private lemma energyTest_pair {a b : ℝ} {w : ℝ → ℂ} {A B : ℝ → Y → ℂ} (hw : EnergyWeight a b w)
    (hA : SmoothProfile A) (hB : SmoothProfile B) (p : ℝ × ℝ) :
    EnergyTest a b (pairTest w A B p) (pairTest₁ w A B p) := by
  have hwm : Measurable fun x : ℝ × Y => w x.1 := hw.smooth.continuous.measurable.comp measurable_fst
  have hwm' : Measurable fun x : ℝ × Y => deriv w x.1 :=
    (hw.smooth.continuous_deriv (by simp)).measurable.comp measurable_fst
  obtain ⟨W, hW, hWb, hWb'⟩ := hw.bound
  obtain ⟨CA, hCA, hAb⟩ := hA.bound
  obtain ⟨CB, hCB, hBb⟩ := hB.bound
  obtain ⟨CA', hCA', hAb'⟩ := hA.deriv.bound
  obtain ⟨CB', hCB', hBb'⟩ := hB.deriv.bound
  have hsh : ∀ {F : ℝ → Y → ℂ}, SmoothProfile F → ∀ (r : ℝ) (y : Y),
      Continuous fun E => F (E + r) y := fun hF r y =>
    (hF.continuous y).comp (continuous_id.add continuous_const)
  refine ⟨hwm.mul ((hA.measurable_shift p.1).mul (hB.measurable_shift p.2)),
    (hwm'.mul ((hA.measurable_shift p.1).mul (hB.measurable_shift p.2))).add
      (hwm.mul (((hA.deriv.measurable_shift p.1).mul (hB.measurable_shift p.2)).add
        ((hA.measurable_shift p.1).mul (hB.deriv.measurable_shift p.2)))),
    fun y E => ?_, fun y => ?_, fun E y hE => ?_, ?_⟩
  · have h1 := (hA.hasDerivAt y (E + p.1)).comp_add_const E p.1
    have h2 := (hB.hasDerivAt y (E + p.2)).comp_add_const E p.2
    have h3 : HasDerivAt w (deriv w E) E :=
      ((hw.smooth.differentiable (by simp)) E).hasDerivAt
    exact h3.mul (h1.mul h2)
  · exact ((hw.smooth.continuous_deriv (by simp)).mul ((hsh hA _ y).mul (hsh hB _ y))).add
      (hw.smooth.continuous.mul (((hsh hA.deriv _ y).mul (hsh hB _ y)).add
        ((hsh hA _ y).mul (hsh hB.deriv _ y))))
  · simp [pairTest, hw.supp E hE]
  · refine ⟨W * (CA * CB) + W * (CA' * CB + CA * CB'), by positivity, fun E y => ⟨?_, ?_⟩⟩
    · unfold pairTest
      rw [norm_mul, norm_mul]
      have h1 : ‖w E‖ * (‖A (E + p.1) y‖ * ‖B (E + p.2) y‖) ≤ W * (CA * CB) := by
        gcongr
        · exact hWb E
        · exact hAb _ _
        · exact hBb _ _
      have h2 : 0 ≤ W * (CA' * CB + CA * CB') := by positivity
      linarith
    · unfold pairTest₁
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul]
        gcongr
        · exact hWb' E
        · exact hAb _ _
        · exact hBb _ _
      · rw [norm_mul]
        refine mul_le_mul (hWb E) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hW
        · rw [norm_mul]
          exact mul_le_mul (hAb' _ _) (hBb _ _) (norm_nonneg _) hCA'
        · rw [norm_mul]
          exact mul_le_mul (hAb _ _) (hBb' _ _) (norm_nonneg _) hCA

/-- Pair integral form of a test pairing with a value kernel `X` and a derivative kernel `Z`. -/
private noncomputable def tripleInt (μ : Measure Y) (w : ℝ → ℂ) (A B : ℝ → Y → ℂ) (X Z : ℝ × Y → ℂ)
    (p : ℝ × ℝ) : ℂ :=
  pairInt μ A B (fun x => w x.1 * X x + deriv w x.1 * Z x) p +
    (pairInt μ (profileDeriv A) B (fun x => w x.1 * Z x) p +
      pairInt μ A (profileDeriv B) (fun x => w x.1 * Z x) p)

variable {μ : Measure Y}

private lemma EnergyWeight.integrable_mul {a b : ℝ} {w : ℝ → ℂ} (hw : EnergyWeight a b w)
    {X : ℝ × Y → ℂ} (hX : Integrable X ((volume : Measure ℝ).prod μ)) :
    Integrable (fun x : ℝ × Y => w x.1 * X x) ((volume : Measure ℝ).prod μ) ∧
      Integrable (fun x : ℝ × Y => deriv w x.1 * X x) ((volume : Measure ℝ).prod μ) := by
  obtain ⟨W, hW, hWb, hWb'⟩ := hw.bound
  exact ⟨hX.bdd_mul (c := W)
      (hw.smooth.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun x => hWb x.1),
    hX.bdd_mul (c := W)
      ((hw.smooth.continuous_deriv (by simp)).measurable.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun x => hWb' x.1)⟩

private lemma tripleInt_eq {a b : ℝ} {w : ℝ → ℂ} {A B : ℝ → Y → ℂ} (hw : EnergyWeight a b w)
    (hA : SmoothProfile A) (hB : SmoothProfile B) {X Z : ℝ × Y → ℂ}
    (hX : Integrable X ((volume : Measure ℝ).prod μ))
    (hZ : Integrable Z ((volume : Measure ℝ).prod μ)) (p : ℝ × ℝ) :
    (∫ x : ℝ × Y, pairTest w A B p x.1 x.2 * X x ∂((volume : Measure ℝ).prod μ)) +
      ∫ x : ℝ × Y, pairTest₁ w A B p x.1 x.2 * Z x ∂((volume : Measure ℝ).prod μ) =
      tripleInt μ w A B X Z p := by
  have hT := energyTest_pair hw hA hB p
  have hwZ := (hw.integrable_mul hZ).1
  have hwXZ : Integrable (fun x : ℝ × Y => w x.1 * X x + deriv w x.1 * Z x)
      ((volume : Measure ℝ).prod μ) := (hw.integrable_mul hX).1.add (hw.integrable_mul hZ).2
  have i1 := integrable_pairInt hA.deriv hB hwZ p
  have i2 := integrable_pairInt hA hB.deriv hwZ p
  have i3 := integrable_pairInt hA hB hwXZ p
  have i12 : Integrable (fun x : ℝ × Y =>
      profileDeriv A (x.1 + p.1) x.2 * B (x.1 + p.2) x.2 * (w x.1 * Z x) +
        A (x.1 + p.1) x.2 * profileDeriv B (x.1 + p.2) x.2 * (w x.1 * Z x))
      ((volume : Measure ℝ).prod μ) := i1.add i2
  unfold tripleInt pairInt
  rw [← integral_add (hT.integrable hX).1 (hT.integrable hZ).2, ← integral_add i1 i2,
    ← integral_add i3 i12]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [pairTest, pairTest₁]
  ring

private lemma contDiff_tripleInt {a b : ℝ} {w : ℝ → ℂ} {A B : ℝ → Y → ℂ} (hw : EnergyWeight a b w)
    (hA : SmoothProfile A) (hB : SmoothProfile B) {X Z : ℝ × Y → ℂ}
    (hX : Integrable X ((volume : Measure ℝ).prod μ))
    (hZ : Integrable Z ((volume : Measure ℝ).prod μ)) : ContDiff ℝ ∞ (tripleInt μ w A B X Z) := by
  have hwX := (hw.integrable_mul hX).1
  have hwZ := hw.integrable_mul hZ
  exact (contDiff_pairInt (hwX.add hwZ.2) hA hB).add
    ((contDiff_pairInt hwZ.1 hA.deriv hB).add (contDiff_pairInt hwZ.1 hA hB.deriv))

private lemma tripleInt_eq_zero {a b M : ℝ} {w : ℝ → ℂ} {A B : ℝ → Y → ℂ} (hw : EnergyWeight a b w)
    (hM : Set.Icc a b ⊆ Set.Icc (-M) M) (hA : SmoothProfile A) (hB : SmoothProfile B)
    (hAs : ∀ u y, u ∉ Set.Icc (-M) M → A u y = 0) (hBs : ∀ u y, u ∉ Set.Icc (-M) M → B u y = 0)
    (X Z : ℝ × Y → ℂ) (p : ℝ × ℝ)
    (hp : p.1 ∉ Set.Icc (-(2 * M)) (2 * M) ∨ p.2 ∉ Set.Icc (-(2 * M)) (2 * M)) :
    tripleInt μ w A B X Z p = 0 := by
  have h1 : ∀ E : ℝ, E ∉ Set.Icc (-M) M → w E = 0 := fun E hE => hw.supp E fun h => hE (hM h)
  have h2 : ∀ E : ℝ, E ∉ Set.Icc (-M) M → deriv w E = 0 := fun E hE =>
    hw.deriv_supp E fun h => hE (hM h)
  unfold tripleInt
  rw [pairInt_eq_zero hAs hBs (fun x hx => by simp [h1 _ hx, h2 _ hx]) p hp,
    pairInt_eq_zero (profileDeriv_eq_zero hA hAs) hBs (fun x hx => by simp [h1 _ hx]) p hp,
    pairInt_eq_zero hAs (profileDeriv_eq_zero hB hBs) (fun x hx => by simp [h1 _ hx]) p hp]
  simp

private lemma measurable_poleTransform {A : ℝ → Y → ℂ} (hA : SmoothProfile A) (s : ℝ) :
    Measurable (poleTransform s A) := by
  have hm : Measurable fun q : (ℝ × Y) × ℝ =>
      A (q.1.1 + q.2) q.1.2 / ((q.2 : ℂ) + (s : ℂ) * Complex.I) := by
    refine Measurable.div ?_ (by fun_prop)
    exact hA.meas.comp (by fun_prop : Measurable fun q : (ℝ × Y) × ℝ => (q.1.1 + q.2, q.1.2))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

/-- Pairing of a kernel with two regularized Cauchy transforms. -/
private noncomputable def polePair (μ : Measure Y) (s : ℝ) (A B : ℝ → Y → ℂ) (X : ℝ × Y → ℂ) : ℂ :=
  ∫ x : ℝ × Y, X x * (poleTransform s A x * poleTransform s B x) ∂((volume : Measure ℝ).prod μ)

/-- Uniform bound data for a profile in the pole estimates. -/
private lemma exists_poleTransform_bound {A : ℝ → Y → ℂ} {M : ℝ} (hA : SmoothProfile A)
    (hAs : ∀ u y, u ∉ Set.Icc (-M) M → A u y = 0) :
    ∃ P, 0 ≤ P ∧ ∀ s : ℝ, s ≠ 0 → |s| ≤ 1 → ∀ x : ℝ × Y, x.1 ∈ Set.Icc (-M) M →
      ‖poleTransform s A x‖ ≤ P := by
  obtain ⟨C, hC0, hC⟩ := hA.deriv.bound
  exact ⟨C * poleConst (2 * M), mul_nonneg hC0 (poleConst_nonneg _), fun s hs hs1 x hx =>
    norm_poleTransform_le hA hAs hC hs hs1 x hx⟩

private lemma norm_polePair_sub_le {A B : ℝ → Y → ℂ} {M s P P' : ℝ} (hA : SmoothProfile A)
    (hB : SmoothProfile B) (hP0 : 0 ≤ P)
    (hP : ∀ x : ℝ × Y, x.1 ∈ Set.Icc (-M) M → ‖poleTransform s A x‖ ≤ P)
    (hP' : ∀ x : ℝ × Y, x.1 ∈ Set.Icc (-M) M → ‖poleTransform s B x‖ ≤ P')
    {X X' : ℝ × Y → ℂ} (hX : Integrable X ((volume : Measure ℝ).prod μ))
    (hX' : Integrable X' ((volume : Measure ℝ).prod μ))
    (hXs : ∀ x : ℝ × Y, x.1 ∉ Set.Icc (-M) M → X x = 0)
    (hXs' : ∀ x : ℝ × Y, x.1 ∉ Set.Icc (-M) M → X' x = 0) :
    ‖polePair μ s A B X - polePair μ s A B X'‖ ≤
      P * P' * ∫ x, ‖X x - X' x‖ ∂((volume : Measure ℝ).prod μ) := by
  have hm : Measurable fun x : ℝ × Y => poleTransform s A x * poleTransform s B x :=
    (measurable_poleTransform hA s).mul (measurable_poleTransform hB s)
  have hbd : ∀ (F : ℝ × Y → ℂ), (∀ x : ℝ × Y, x.1 ∉ Set.Icc (-M) M → F x = 0) → ∀ x,
      ‖F x * (poleTransform s A x * poleTransform s B x)‖ ≤ P * P' * ‖F x‖ := by
    intro F hF x
    by_cases hx : x.1 ∈ Set.Icc (-M) M
    · rw [norm_mul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hP x hx) (hP' x hx) (norm_nonneg _) hP0) (norm_nonneg _)
    · simp [hF x hx]
  have hint : ∀ (F : ℝ × Y → ℂ), Integrable F ((volume : Measure ℝ).prod μ) →
      (∀ x : ℝ × Y, x.1 ∉ Set.Icc (-M) M → F x = 0) →
      Integrable (fun x => F x * (poleTransform s A x * poleTransform s B x))
        ((volume : Measure ℝ).prod μ) := fun F hF hFs =>
    (hF.norm.const_mul (P * P')).mono' (hF.aestronglyMeasurable.mul hm.aestronglyMeasurable)
      (Eventually.of_forall (hbd F hFs))
  have hdiff : Integrable (fun x => ‖X x - X' x‖) ((volume : Measure ℝ).prod μ) := (hX.sub hX').norm
  unfold polePair
  rw [← integral_sub (hint X hX hXs) (hint X' hX' hXs'), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hdiff.const_mul _) (Eventually.of_forall fun x => ?_)
  rw [← sub_mul]
  exact hbd (fun x => X x - X' x) (fun x hx => by simp [hXs x hx, hXs' x hx]) x

/-- Integral of a pair-integral test against the two regularized poles, in kernel form. -/
private lemma integral_tripleInt_div [SFinite μ] {a b M s : ℝ} {w : ℝ → ℂ} {A B : ℝ → Y → ℂ}
    (hw : EnergyWeight a b w) (hM : Set.Icc a b ⊆ Set.Icc (-M) M)
    (hA : SmoothProfile A) (hB : SmoothProfile B)
    (hAs : ∀ u y, u ∉ Set.Icc (-M) M → A u y = 0) (hBs : ∀ u y, u ∉ Set.Icc (-M) M → B u y = 0)
    {X Z : ℝ × Y → ℂ} (hX : Integrable X ((volume : Measure ℝ).prod μ))
    (hZ : Integrable Z ((volume : Measure ℝ).prod μ)) (hs0 : s ≠ 0) :
    ∫ p : ℝ × ℝ, tripleInt μ w A B X Z p /
        (((p.1 : ℂ) + (s : ℂ) * Complex.I) * ((p.2 : ℂ) + (s : ℂ) * Complex.I)) =
      polePair μ s A B (fun x => w x.1 * X x + deriv w x.1 * Z x) +
        (polePair μ s (profileDeriv A) B (fun x => w x.1 * Z x) +
          polePair μ s A (profileDeriv B) (fun x => w x.1 * Z x)) := by
  have hwZ := hw.integrable_mul hZ
  have hwXZ : Integrable (fun x : ℝ × Y => w x.1 * X x + deriv w x.1 * Z x)
      ((volume : Measure ℝ).prod μ) := (hw.integrable_mul hX).1.add (hw.integrable_mul hZ).2
  have h1 : ∀ E : ℝ, E ∉ Set.Icc (-M) M → w E = 0 := fun E hE => hw.supp E fun h => hE (hM h)
  have h2 : ∀ E : ℝ, E ∉ Set.Icc (-M) M → deriv w E = 0 := fun E hE =>
    hw.deriv_supp E fun h => hE (hM h)
  have hAs' := profileDeriv_eq_zero hA hAs
  have hBs' := profileDeriv_eq_zero hB hBs
  have hs1 : ∀ x : ℝ × Y, x.1 ∉ Set.Icc (-M) M → w x.1 * X x + deriv w x.1 * Z x = 0 :=
    fun x hx => by simp [h1 _ hx, h2 _ hx]
  have hs2 : ∀ x : ℝ × Y, x.1 ∉ Set.Icc (-M) M → w x.1 * Z x = 0 :=
    fun x hx => by simp [h1 _ hx]
  -- Each pair integral is continuous with compact support, hence integrable against the poles.
  have hint : ∀ {F G : ℝ → Y → ℂ} {K : ℝ × Y → ℂ}, SmoothProfile F → SmoothProfile G →
      (∀ u y, u ∉ Set.Icc (-M) M → F u y = 0) → (∀ u y, u ∉ Set.Icc (-M) M → G u y = 0) →
      Integrable K ((volume : Measure ℝ).prod μ) →
      (∀ x : ℝ × Y, x.1 ∉ Set.Icc (-M) M → K x = 0) →
      Integrable (fun p : ℝ × ℝ => pairInt μ F G K p /
        (((p.1 : ℂ) + (s : ℂ) * Complex.I) * ((p.2 : ℂ) + (s : ℂ) * Complex.I))) := by
    intro F G K hF hG hFs hGs hK hKs
    have hne : ∀ p : ℝ × ℝ,
        ((p.1 : ℂ) + (s : ℂ) * Complex.I) * ((p.2 : ℂ) + (s : ℂ) * Complex.I) ≠ 0 := fun p =>
      mul_ne_zero (shift_ne_zero hs0 _) (shift_ne_zero hs0 _)
    refine Continuous.integrable_of_hasCompactSupport
      ((contDiff_pairInt hK hF hG).continuous.div (by fun_prop) hne) ?_
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -(2 * M)) (b := 2 * M)).prod (isCompact_Icc (a := -(2 * M)) (b := 2 * M)))
      ?_
    intro p hp
    by_contra hn
    refine hp ?_
    have : p.1 ∉ Set.Icc (-(2 * M)) (2 * M) ∨ p.2 ∉ Set.Icc (-(2 * M)) (2 * M) := by
      by_contra hcon; push Not at hcon; exact hn ⟨hcon.1, hcon.2⟩
    simp [pairInt_eq_zero hFs hGs hKs p this]
  have i1 := hint hA hB hAs hBs hwXZ hs1
  have i2 := hint hA.deriv hB hAs' hBs hwZ.1 hs2
  have i3 := hint hA hB.deriv hAs hBs' hwZ.1 hs2
  have e1 := integral_pairInt_div hA hB hwXZ hAs hBs hs1 hs0
  have e2 := integral_pairInt_div hA.deriv hB hwZ.1 hAs' hBs hs2 hs0
  have e3 := integral_pairInt_div hA hB.deriv hwZ.1 hAs hBs' hs2 hs0
  have hsum := integral_add i1 (i2.add i3)
  have hsum' := integral_add i2 i3
  unfold polePair
  rw [← e1, ← e2, ← e3, ← hsum']
  refine Eq.trans ?_ hsum
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [tripleInt, add_div, Pi.add_apply]

end PairTests

namespace SpecData

variable {Y : Type*} [MeasurableSpace Y] (D : SpecData Y)

/-- Boundary pairing of the density with shifted pair tests, as a function of the shifts. -/
private noncomputable def pairBdry (a b σ : ℝ) (w : ℝ → ℂ) (A B : ℝ → Y → ℂ) (p : ℝ × ℝ) : ℂ :=
  D.bdry a b σ (pairTest w A B p) (pairTest₁ w A B p)

private lemma pairBdry_eq {a b δ M σ : ℝ} (hab : a ≤ b) (hW : EnergyWindow D a b δ M) (hσ : |σ| ≤ 1)
    {w : ℝ → ℂ} {A B : ℝ → Y → ℂ} (hw : EnergyWeight a b w) (hA : SmoothProfile A)
    (hB : SmoothProfile B) :
    D.pairBdry a b σ w A B = tripleInt D.μ w A B (D.kX a b 0) (D.kZ0 a b σ) := by
  funext p
  have h0 : |(0 : ℝ)| ≤ δ := by simpa using hW.hδ.le
  exact tripleInt_eq hw hA hB (D.integrable_kX hab hW h0) (D.integrable_kZ0 hW.hM hσ) p

private lemma contDiff_pairBdry {a b δ M σ : ℝ} (hab : a ≤ b) (hW : EnergyWindow D a b δ M)
    (hσ : |σ| ≤ 1) {w : ℝ → ℂ} {A B : ℝ → Y → ℂ} (hw : EnergyWeight a b w)
    (hA : SmoothProfile A) (hB : SmoothProfile B) : ContDiff ℝ ∞ (D.pairBdry a b σ w A B) := by
  have h0 : |(0 : ℝ)| ≤ δ := by simpa using hW.hδ.le
  rw [D.pairBdry_eq hab hW hσ hw hA hB]
  exact contDiff_tripleInt hw hA hB (D.integrable_kX hab hW h0) (D.integrable_kZ0 hW.hM hσ)

private lemma pairBdry_eq_zero {a b δ M σ : ℝ} (hab : a ≤ b) (hW : EnergyWindow D a b δ M)
    (hσ : |σ| ≤ 1) {w : ℝ → ℂ} {A B : ℝ → Y → ℂ} (hw : EnergyWeight a b w)
    (hA : SmoothProfile A) (hB : SmoothProfile B)
    (hAs : ∀ u y, u ∉ Set.Icc (-M) M → A u y = 0) (hBs : ∀ u y, u ∉ Set.Icc (-M) M → B u y = 0)
    (p : ℝ × ℝ) (hp : p.1 ∉ Set.Icc (-(2 * M)) (2 * M) ∨ p.2 ∉ Set.Icc (-(2 * M)) (2 * M)) :
    D.pairBdry a b σ w A B p = 0 := by
  rw [D.pairBdry_eq hab hW hσ hw hA hB]
  exact tripleInt_eq_zero hw hW.hM hA hB hAs hBs _ _ p hp

/-- The regularized double-pole pairing of the full density differs from the pole integral of its
boundary pair test by a vanishing amount. -/
private lemma tendsto_polePair_sub {σ : ℝ} {l : Filter ℝ} (h : IsSide σ l) {a b δ M : ℝ} (hab : a ≤ b)
    (hW : EnergyWindow D a b δ M) {w : ℝ → ℂ} {A B : ℝ → Y → ℂ} (hw : EnergyWeight a b w)
    (hA : SmoothProfile A) (hB : SmoothProfile B)
    (hAs : ∀ u y, u ∉ Set.Icc (-M) M → A u y = 0) (hBs : ∀ u y, u ∉ Set.Icc (-M) M → B u y = 0) :
    Tendsto (fun ε => polePair D.μ (-ε) A B (fun x => w x.1 * D.kD a b ε x) -
      ∫ p : ℝ × ℝ, D.pairBdry a b σ w A B p /
        (((p.1 : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I) * ((p.2 : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I)))
      l (nhds 0) := by
  have := D.sfin
  obtain ⟨W, hW0, hWb, hWb'⟩ := hw.bound
  have hAs' := profileDeriv_eq_zero hA hAs
  have hBs' := profileDeriv_eq_zero hB hBs
  obtain ⟨PA, hPA0, hPA⟩ := exists_poleTransform_bound hA hAs
  obtain ⟨PB, hPB0, hPB⟩ := exists_poleTransform_bound hB hBs
  obtain ⟨PA', hPA'0, hPA'⟩ := exists_poleTransform_bound hA.deriv hAs'
  obtain ⟨PB', hPB'0, hPB'⟩ := exists_poleTransform_bound hB.deriv hBs'
  have h0 : |(0 : ℝ)| ≤ δ := by simpa using hW.hδ.le
  have hX0 := D.integrable_kX hab hW h0
  have hZ0 := D.integrable_kZ0 hW.hM h.abs_le
  have hw1 : ∀ E : ℝ, E ∉ Set.Icc (-M) M → w E = 0 := fun E hE => hw.supp E fun h => hE (hW.hM h)
  have hw2 : ∀ E : ℝ, E ∉ Set.Icc (-M) M → deriv w E = 0 := fun E hE =>
    hw.deriv_supp E fun h => hE (hW.hM h)
  have hrate : Tendsto (fun ε => (PA * PB + (PA' * PB + PA * PB')) * W * D.kerRate a b δ M σ ε) l
      (nhds 0) := by
    simpa using (D.tendsto_kerRate h a b δ M).const_mul ((PA * PB + (PA' * PB + PA * PB')) * W)
  refine squeeze_zero_norm' ?_ hrate
  filter_upwards [h.eventually_small hW.hδ] with ε hε
  have hε1 : |ε| ≤ 1 := hε.2.trans hW.hδ1
  have hs : -ε ≠ 0 := neg_ne_zero.mpr hε.1
  have hs1 : |-ε| ≤ 1 := by rw [abs_neg]; exact hε1
  have hXε := D.integrable_kX hab hW hε.2
  have hZε := D.integrable_kZ hW.hM hε1
  have hDε := D.integrable_kD hab hW hε.1 hε.2
  have e3 := D.integral_norm_kX_sub_le hab hW hε.2
  have e4 := D.integral_norm_kZ_sub_le hW.hM hε1 h.abs_le
  -- Rewrite the regularized pairing through the integrated-by-parts kernels.
  have hleft : polePair D.μ (-ε) A B (fun x => w x.1 * D.kD a b ε x) =
      ∫ p : ℝ × ℝ, tripleInt D.μ w A B (D.kX a b ε) (D.kZ a b ε) p /
        (((p.1 : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I) * ((p.2 : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I)) := by
    unfold polePair
    rw [← integral_pairInt_div hA hB (hw.integrable_mul hDε).1 hAs hBs
      (fun x hx => by simp [hw1 _ hx]) hs]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [← tripleInt_eq hw hA hB hXε hZε p,
      ← D.integral_test_kD hab hW hε.1 hε.2 (energyTest_pair hw hA hB p)]
    congr 1
    unfold pairInt pairTest
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    ring
  rw [hleft, D.pairBdry_eq hab hW h.abs_le hw hA hB,
    integral_tripleInt_div hw hW.hM hA hB hAs hBs hXε hZε hs,
    integral_tripleInt_div hw hW.hM hA hB hAs hBs hX0 hZ0 hs]
  have hwXε := hw.integrable_mul hXε
  have hwZε := hw.integrable_mul hZε
  have hwX0 := hw.integrable_mul hX0
  have hwZ0 := hw.integrable_mul hZ0
  have hdX : Integrable (fun x => ‖D.kX a b ε x - D.kX a b 0 x‖) ((volume : Measure ℝ).prod D.μ) :=
    (hXε.sub hX0).norm
  have hdZ : Integrable (fun x => ‖D.kZ a b ε x - D.kZ0 a b σ x‖) ((volume : Measure ℝ).prod D.μ) :=
    (hZε.sub hZ0).norm
  set NX := ∫ x, ‖D.kX a b ε x - D.kX a b 0 x‖ ∂((volume : Measure ℝ).prod D.μ) with hNX
  set NZ := ∫ x, ‖D.kZ a b ε x - D.kZ0 a b σ x‖ ∂((volume : Measure ℝ).prod D.μ) with hNZ
  have hNX0 : 0 ≤ NX := integral_nonneg fun _ => norm_nonneg _
  have hNZ0 : 0 ≤ NZ := integral_nonneg fun _ => norm_nonneg _
  have hsε : Integrable (fun x : ℝ × Y => w x.1 * D.kX a b ε x + deriv w x.1 * D.kZ a b ε x)
      ((volume : Measure ℝ).prod D.μ) := hwXε.1.add hwZε.2
  have hs0' : Integrable (fun x : ℝ × Y => w x.1 * D.kX a b 0 x + deriv w x.1 * D.kZ0 a b σ x)
      ((volume : Measure ℝ).prod D.μ) := hwX0.1.add hwZ0.2
  have d1 := norm_polePair_sub_le (μ := D.μ) hA hB hPA0 (hPA (-ε) hs hs1) (hPB (-ε) hs hs1)
    hsε hs0' (fun x hx => by simp [hw1 _ hx, hw2 _ hx]) (fun x hx => by simp [hw1 _ hx, hw2 _ hx])
  have d2 := norm_polePair_sub_le (μ := D.μ) hA.deriv hB hPA'0 (hPA' (-ε) hs hs1)
    (hPB (-ε) hs hs1) hwZε.1 hwZ0.1 (fun x hx => by simp [hw1 _ hx]) (fun x hx => by simp [hw1 _ hx])
  have d3 := norm_polePair_sub_le (μ := D.μ) hA hB.deriv hPA0 (hPA (-ε) hs hs1)
    (hPB' (-ε) hs hs1) hwZε.1 hwZ0.1 (fun x hx => by simp [hw1 _ hx]) (fun x hx => by simp [hw1 _ hx])
  have b1 : ∫ x : ℝ × Y, ‖(w x.1 * D.kX a b ε x + deriv w x.1 * D.kZ a b ε x) -
      (w x.1 * D.kX a b 0 x + deriv w x.1 * D.kZ0 a b σ x)‖ ∂((volume : Measure ℝ).prod D.μ) ≤
      W * (NX + NZ) := by
    rw [hNX, hNZ, ← integral_add hdX hdZ, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((hdX.add hdZ).const_mul W) (Eventually.of_forall fun x => ?_)
    have hr : (w x.1 * D.kX a b ε x + deriv w x.1 * D.kZ a b ε x) -
        (w x.1 * D.kX a b 0 x + deriv w x.1 * D.kZ0 a b σ x) =
        w x.1 * (D.kX a b ε x - D.kX a b 0 x) + deriv w x.1 * (D.kZ a b ε x - D.kZ0 a b σ x) := by
      ring
    dsimp only
    rw [hr]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (hWb _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hWb' _) (norm_nonneg _))
  have b2 : ∫ x : ℝ × Y, ‖w x.1 * D.kZ a b ε x - w x.1 * D.kZ0 a b σ x‖
      ∂((volume : Measure ℝ).prod D.μ) ≤ W * NZ := by
    rw [hNZ, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hdZ.const_mul W) (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hWb _) (norm_nonneg _)
  have hN : NX + NZ ≤ D.kerRate a b δ M σ ε := add_le_add e3 e4
  have hZN : W * NZ ≤ W * (NX + NZ) := mul_le_mul_of_nonneg_left (by linarith) hW0
  rw [add_sub_add_comm, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  have f1 := d1.trans (mul_le_mul_of_nonneg_left b1 (mul_nonneg hPA0 hPB0))
  have f2 := d2.trans (mul_le_mul_of_nonneg_left (b2.trans hZN) (mul_nonneg hPA'0 hPB0))
  have f3 := d3.trans (mul_le_mul_of_nonneg_left (b2.trans hZN) (mul_nonneg hPA0 hPB'0))
  have hK0 : 0 ≤ (PA * PB + (PA' * PB + PA * PB')) * W := by positivity
  have f4 := mul_le_mul_of_nonneg_left hN hK0
  linarith

/-- Multiplying the two profiles and the weight by compensating phases multiplies the pair test by
the phase of the relative energies. -/
private lemma pairBdry_phase (a b σ τ : ℝ) {w : ℝ → ℂ} {A B : ℝ → Y → ℂ} (hw : EnergyWeight a b w)
    (hA : SmoothProfile A) (hB : SmoothProfile B) (p : ℝ × ℝ) :
    D.pairBdry a b σ (fun E => w E * Complex.exp (-(Complex.I * ((2 * τ * E : ℝ) : ℂ))))
        (fun u y => Complex.exp (Complex.I * (τ : ℂ) * (u : ℂ)) * A u y)
        (fun u y => Complex.exp (Complex.I * (τ : ℂ) * (u : ℂ)) * B u y) p =
      Complex.exp (Complex.I * (τ : ℂ) * (p.1 : ℂ)) * Complex.exp (Complex.I * (τ : ℂ) * (p.2 : ℂ)) *
        D.pairBdry a b σ w A B p := by
  set ph := Complex.exp (Complex.I * (τ : ℂ) * (p.1 : ℂ)) *
    Complex.exp (Complex.I * (τ : ℂ) * (p.2 : ℂ)) with hph
  have hwτ := hw.phase τ
  have hAτ := (SmoothProfile.phase (Y := Y) τ).mul hA
  have hBτ := (SmoothProfile.phase (Y := Y) τ).mul hB
  have e1 : pairTest (fun E => w E * Complex.exp (-(Complex.I * ((2 * τ * E : ℝ) : ℂ))))
      (fun u y => Complex.exp (Complex.I * (τ : ℂ) * (u : ℂ)) * A u y)
      (fun u y => Complex.exp (Complex.I * (τ : ℂ) * (u : ℂ)) * B u y) p =
      fun E y => ph * pairTest w A B p E y := by
    funext E y
    simp only [pairTest]
    have hcomb : Complex.exp (-(Complex.I * ((2 * τ * E : ℝ) : ℂ))) *
        (Complex.exp (Complex.I * (τ : ℂ) * ((E + p.1 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (τ : ℂ) * ((E + p.2 : ℝ) : ℂ))) = ph := by
      rw [hph, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hcomb]
    ring
  have hT := energyTest_pair hw hA hB p
  have hTτ := energyTest_pair hwτ hAτ hBτ p
  have e2 : pairTest₁ (fun E => w E * Complex.exp (-(Complex.I * ((2 * τ * E : ℝ) : ℂ))))
      (fun u y => Complex.exp (Complex.I * (τ : ℂ) * (u : ℂ)) * A u y)
      (fun u y => Complex.exp (Complex.I * (τ : ℂ) * (u : ℂ)) * B u y) p =
      fun E y => ph * pairTest₁ w A B p E y := by
    funext E y
    have h1 := hTτ.hd y E
    rw [e1] at h1
    exact h1.unique ((hT.hd y E).const_mul ph)
  unfold pairBdry bdry
  rw [e1, e2, mul_add, ← integral_const_mul, ← integral_const_mul]
  congr 1 <;> exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)

/-- Double-pole limit of the regularized density pairing with oscillating profiles. -/
private theorem tendsto_polePair_phase {σ : ℝ} {l : Filter ℝ} (h : IsSide σ l) {a b δ M : ℝ} (hab : a ≤ b)
    (hW : EnergyWindow D a b δ M) {w : ℝ → ℂ} {A B : ℝ → Y → ℂ} (hw : EnergyWeight a b w)
    (hA : SmoothProfile A) (hB : SmoothProfile B)
    (hAs : ∀ u y, u ∉ Set.Icc (-M) M → A u y = 0) (hBs : ∀ u y, u ∉ Set.Icc (-M) M → B u y = 0)
    (τ : ℝ) :
    Tendsto (fun ε => polePair D.μ (-ε)
      (fun u y => Complex.exp (Complex.I * (τ : ℂ) * (u : ℂ)) * A u y)
      (fun u y => Complex.exp (Complex.I * (τ : ℂ) * (u : ℂ)) * B u y)
      (fun x => w x.1 * Complex.exp (-(Complex.I * ((2 * τ * x.1 : ℝ) : ℂ))) * D.kD a b ε x))
      l (nhds (pole2 σ (D.pairBdry a b σ w A B) τ)) := by
  have hwτ := hw.phase τ
  have hAτ := (SmoothProfile.phase (Y := Y) τ).mul hA
  have hBτ := (SmoothProfile.phase (Y := Y) τ).mul hB
  have h1 := D.tendsto_polePair_sub h hab hW hwτ hAτ hBτ
    (fun u y hu => by rw [hAs u y hu, mul_zero]) (fun u y hu => by rw [hBs u y hu, mul_zero])
  have h2 := tendsto_pole2 h (D.contDiff_pairBdry hab hW h.abs_le hw hA hB)
    (D.pairBdry_eq_zero hab hW h.abs_le hw hA hB hAs hBs) τ
  have h3 := h1.add h2
  rw [zero_add] at h3
  refine h3.congr fun ε => ?_
  simp only [D.pairBdry_phase a b σ τ hw hA hB]
  ring

end SpecData

end

section

/-! #### Boost kinematics: inverse map, smoothness, and change of variables -/

/-- Pair energy `ω(P/2 + k) + ω(P/2 - k)`. -/
private noncomputable def pairEnergy (m : ℝ) (P k : Vec2) : ℝ :=
  omega m (add2 (smul2 (1 / 2) P) k) + omega m (sub2 (smul2 (1 / 2) P) k)

/-- Unit vector at angle `θ`. -/
private noncomputable def angVec (θ : ℝ) : Vec2 := (Real.cos θ, Real.sin θ)

/-- Boost Jacobian as a function of the rest-frame direction. -/
private noncomputable def boostJacN (m u : ℝ) (P n : Vec2) : ℝ :=
  ((u ^ 2 - (dot2 P n) ^ 2) * boostW u P ^ 2 + 4 * m ^ 2 * (dot2 P n) ^ 2) / (4 * boostW u P ^ 3)

private lemma boostJac_eq (m u : ℝ) (P : Vec2) (θ : ℝ) : boostJac m u P θ = boostJacN m u P (angVec θ) := rfl

private lemma normSq2_eq (P : Vec2) : normSq2 P = P.1 ^ 2 + P.2 ^ 2 := by
  unfold normSq2 dot2; ring

private lemma normSq2_nonneg' (P : Vec2) : 0 ≤ normSq2 P := by
  rw [normSq2_eq]; positivity

private lemma norm2_sq (P : Vec2) : norm2 P ^ 2 = normSq2 P := Real.sq_sqrt (normSq2_nonneg' P)

private lemma angVec_unit (θ : ℝ) : onUnitCircle (angVec θ) := (thetaToUnit θ).2

private lemma contDiff_normSq2 : ContDiff ℝ ∞ normSq2 := by
  have : normSq2 = fun P : Vec2 => P.1 ^ 2 + P.2 ^ 2 := funext normSq2_eq
  rw [this]
  exact (contDiff_fst.pow 2).add (contDiff_snd.pow 2)

private lemma continuous_norm2 : Continuous norm2 := Real.continuous_sqrt.comp contDiff_normSq2.continuous

private lemma isOpen_ball2' (r : ℝ) : IsOpen (ball2 r) := isOpen_lt continuous_norm2 continuous_const

private lemma omega_sq (m : ℝ) (p : Vec2) : omega m p ^ 2 = m ^ 2 + normSq2 p :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (normSq2_nonneg' p))

private lemma omega_nonneg (m : ℝ) (p : Vec2) : 0 ≤ omega m p := Real.sqrt_nonneg _

private lemma contDiff_omega {m : ℝ} (hm : 0 < m) : ContDiff ℝ ∞ (omega m) := by
  unfold omega
  refine (contDiff_const.add contDiff_normSq2).sqrt fun p => ?_
  have := normSq2_nonneg' p
  positivity

private lemma contDiff_pairEnergy {m : ℝ} (hm : 0 < m) :
    ContDiff ℝ ∞ (fun q : Vec2 × Vec2 => pairEnergy m q.1 q.2) := by
  unfold pairEnergy
  refine ((contDiff_omega hm).comp ?_).add ((contDiff_omega hm).comp ?_)
  · unfold add2 smul2
    exact ((contDiff_const.mul (contDiff_fst.comp contDiff_fst)).add
      (contDiff_fst.comp contDiff_snd)).prodMk
        ((contDiff_const.mul (contDiff_snd.comp contDiff_fst)).add (contDiff_snd.comp contDiff_snd))
  · unfold sub2 smul2
    exact ((contDiff_const.mul (contDiff_fst.comp contDiff_fst)).sub
      (contDiff_fst.comp contDiff_snd)).prodMk
        ((contDiff_const.mul (contDiff_snd.comp contDiff_fst)).sub (contDiff_snd.comp contDiff_snd))

/-- For real momenta the complex pair energy is the real one. -/
private lemma comega_add_eq (m : ℝ) (P k : Vec2) :
    comegaPlus m P (ofRealVec2 k) + comegaMinus m P (ofRealVec2 k) = (pairEnergy m P k : ℂ) := by
  have hreal : ∀ p : Vec2, (((m ^ 2 : ℝ) : ℂ) + cdot2 (ofRealVec2 p) (ofRealVec2 p)) ^
      ((1 / 2 : ℝ) : ℂ) = ((omega m p : ℝ) : ℂ) := by
    intro p
    have hnn : 0 ≤ m ^ 2 + normSq2 p := add_nonneg (sq_nonneg _) (normSq2_nonneg' p)
    have hcast : ((m ^ 2 : ℝ) : ℂ) + cdot2 (ofRealVec2 p) (ofRealVec2 p) =
        ((m ^ 2 + normSq2 p : ℝ) : ℂ) := by
      unfold cdot2 ofRealVec2 normSq2 dot2; push_cast; ring
    rw [hcast, ← Complex.ofReal_cpow hnn, ← Real.sqrt_eq_rpow]
    rfl
  have h1 : comegaPlus m P (ofRealVec2 k) = ((omega m (add2 (smul2 (1 / 2) P) k) : ℝ) : ℂ) := by
    rw [← hreal]
    unfold comegaPlus ofRealVec2 add2 smul2
    dsimp only
    congr 3 <;> · push_cast; ring_nf
  have h2 : comegaMinus m P (ofRealVec2 k) = ((omega m (sub2 (smul2 (1 / 2) P) k) : ℝ) : ℂ) := by
    rw [← hreal]
    unfold comegaMinus ofRealVec2 sub2 smul2
    dsimp only
    congr 3 <;> · push_cast; ring_nf
  rw [h1, h2, pairEnergy]
  push_cast
  ring

/-- The boost map is surjective onto momenta of a given physical pair energy: `boostK` inverts
`invBoostDir`, and `invBoostDir` is a unit vector. -/
private lemma boostK_invBoostDir {m : ℝ} {P k : Vec2}
    (hphys : 4 * m ^ 2 < pairEnergy m P k ^ 2 - normSq2 P) (hu : 0 < pairEnergy m P k) :
    onUnitCircle (invBoostDir m P k) ∧ boostK m (pairEnergy m P k) P (invBoostDir m P k) = k ∧
      0 < norm2 (invBoostRel m P k) := by
  set u := pairEnergy m P k with hu_def
  have hpatch : 0 < u ^ 2 - normSq2 P := lt_of_le_of_lt (by positivity) hphys
  set w := boostW u P with hw_def
  have hw : 0 < w := Real.sqrt_pos.mpr hpatch
  have hw_sq : w ^ 2 = u ^ 2 - normSq2 P := Real.sq_sqrt hpatch.le
  have huw : 0 < u + w := by linarith
  have hP : P.1 ^ 2 + P.2 ^ 2 = u ^ 2 - w ^ 2 := by rw [hw_sq, normSq2_eq]; ring
  set d := dot2 P k with hd_def
  have hd : P.1 * k.1 + P.2 * k.2 = d := rfl
  -- Energy identity `|k|² - (P·k)² / u² = w² / 4 - m²`.
  have hplus := omega_sq m (add2 (smul2 (1 / 2) P) k)
  have hminus := omega_sq m (sub2 (smul2 (1 / 2) P) k)
  set op := omega m (add2 (smul2 (1 / 2) P) k) with hop
  set om := omega m (sub2 (smul2 (1 / 2) P) k) with hom
  have hsum : op + om = u := rfl
  have e1 : op ^ 2 = m ^ 2 + ((P.1 ^ 2 + P.2 ^ 2) / 4 + d + (k.1 ^ 2 + k.2 ^ 2)) := by
    rw [hplus, normSq2_eq, ← hd]; simp only [add2, smul2]; ring
  have e2 : om ^ 2 = m ^ 2 + ((P.1 ^ 2 + P.2 ^ 2) / 4 - d + (k.1 ^ 2 + k.2 ^ 2)) := by
    rw [hminus, normSq2_eq, ← hd]; simp only [sub2, smul2]; ring
  have e3 : (op - om) * u = 2 * d := by
    rw [← hsum]; linear_combination e1 - e2
  have e4 : (k.1 ^ 2 + k.2 ^ 2) * u ^ 2 - d ^ 2 = (w ^ 2 / 4 - m ^ 2) * u ^ 2 := by
    have h1 : u ^ 2 + (op - om) ^ 2 = 2 * (op ^ 2 + om ^ 2) := by rw [← hsum]; ring
    have h2 : (op - om) ^ 2 * u ^ 2 = 4 * d ^ 2 := by
      have : ((op - om) * u) ^ 2 = (2 * d) ^ 2 := by rw [e3]
      linear_combination this
    rw [e1, e2] at h1
    linear_combination (-(u ^ 2) / 4) * h1 + h2 / 4 - (u ^ 2 / 4) * hP
  set q := invBoostRel m P k with hq_def
  have hq : q = (k.1 - d / (u * (u + w)) * P.1, k.2 - d / (u * (u + w)) * P.2) := rfl
  have hqn : normSq2 q = w ^ 2 / 4 - m ^ 2 := by
    rw [normSq2_eq, hq]
    dsimp only
    have h1 : (k.1 - d / (u * (u + w)) * P.1) ^ 2 + (k.2 - d / (u * (u + w)) * P.2) ^ 2 =
        (k.1 ^ 2 + k.2 ^ 2) - 2 * (d / (u * (u + w))) * (P.1 * k.1 + P.2 * k.2) +
          (d / (u * (u + w))) ^ 2 * (P.1 ^ 2 + P.2 ^ 2) := by ring
    rw [h1, hd, hP]
    have hu0 := hu.ne'
    have huw0 := huw.ne'
    have h2 : (k.1 ^ 2 + k.2 ^ 2) - 2 * (d / (u * (u + w))) * d +
        (d / (u * (u + w))) ^ 2 * (u ^ 2 - w ^ 2) =
        ((k.1 ^ 2 + k.2 ^ 2) * u ^ 2 - d ^ 2) / u ^ 2 := by
      field_simp
      ring
    rw [h2, e4]
    field_simp
  have hrad_arg : 0 < w ^ 2 / 4 - m ^ 2 := by rw [hw_sq]; linarith
  have hnorm : norm2 q = Real.sqrt (w ^ 2 / 4 - m ^ 2) := by unfold norm2; rw [hqn]
  have hqpos : 0 < norm2 q := by rw [hnorm]; exact Real.sqrt_pos.mpr hrad_arg
  have hdir : invBoostDir m P k = smul2 (norm2 q)⁻¹ q := rfl
  refine ⟨?_, ?_, hqpos⟩
  · rw [hdir]
    have h1 : normSq2 (smul2 (norm2 q)⁻¹ q) = (norm2 q)⁻¹ ^ 2 * normSq2 q := by
      simp only [normSq2_eq, smul2]; ring
    unfold onUnitCircle
    rw [h1, ← norm2_sq, ← mul_pow, inv_mul_cancel₀ hqpos.ne', one_pow]
  · rw [hdir]
    have hPq : dot2 P q = d * (w / u) := by
      have h1 : dot2 P q = d - d / (u * (u + w)) * (P.1 ^ 2 + P.2 ^ 2) := by
        rw [hq, ← hd]; simp only [dot2]; ring
      rw [h1, hP]
      have hu0 := hu.ne'
      have huw0 := huw.ne'
      field_simp
      ring
    unfold boostK
    dsimp only
    rw [← hw_def, ← hnorm]
    have hdot : dot2 P (smul2 (norm2 q)⁻¹ q) = (norm2 q)⁻¹ * (d * (w / u)) := by
      rw [← hPq]; simp only [dot2, smul2]; ring
    rw [hdot]
    have hu0 := hu.ne'
    have huw0 := huw.ne'
    have hw0 := hw.ne'
    have hq0 := hqpos.ne'
    have hq1 : q.1 = k.1 - d / (u * (u + w)) * P.1 := by rw [hq]
    have hq2 : q.2 = k.2 - d / (u * (u + w)) * P.2 := by rw [hq]
    ext
    · simp only [smul2]
      rw [hq1]
      field_simp
      ring
    · simp only [smul2]
      rw [hq2]
      field_simp
      ring

/-- Every unit vector is `angVec θ` for some `θ ∈ (-π, π]`. -/
private lemma exists_angVec {n : Vec2} (hn : onUnitCircle n) :
    ∃ θ ∈ Set.Ioc (-Real.pi) Real.pi, angVec θ = n := by
  set z : ℂ := ⟨n.1, n.2⟩ with hz
  have hnorm : ‖z‖ = 1 := by
    have h1 : n.1 * n.1 + n.2 * n.2 = 1 := hn
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [hz]
    rw [show n.1 ^ 2 + n.2 ^ 2 = 1 by linarith, Real.sqrt_one]
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; exact zero_ne_one hnorm
  refine ⟨Complex.arg z, Complex.arg_mem_Ioc z, ?_⟩
  unfold angVec
  rw [Complex.cos_arg hz0, Complex.sin_arg, hnorm, div_one, div_one]

/-! Smoothness of the boost map on the physical region. -/

/-- Physical region in `(u, P, n)` space. -/
private def physRegion (m : ℝ) : Set (ℝ × Vec2 × Vec2) := {q | 0 < q.1 ∧ 4 * m ^ 2 < q.1 ^ 2 - normSq2 q.2.1}

private lemma contDiffAt_boostW {m : ℝ} {q : ℝ × Vec2 × Vec2} (hq : q ∈ physRegion m) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Vec2 × Vec2 => boostW q.1 q.2.1) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × Vec2 × Vec2 => q.1 ^ 2 - normSq2 q.2.1) q :=
    ((contDiff_fst.pow 2).sub
      (contDiff_normSq2.comp (contDiff_fst.comp contDiff_snd))).contDiffAt
  refine h1.sqrt (ne_of_gt ?_)
  have := hq.2
  nlinarith [sq_nonneg m]

private lemma boostW_pos' {m : ℝ} {q : ℝ × Vec2 × Vec2} (hq : q ∈ physRegion m) : 0 < boostW q.1 q.2.1 :=
  Real.sqrt_pos.mpr (lt_of_le_of_lt (by positivity) hq.2)

private lemma contDiffAt_dot2 (q : ℝ × Vec2 × Vec2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Vec2 × Vec2 => dot2 q.2.1 q.2.2) q := by
  unfold dot2
  exact (((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).mul
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).add
      ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).mul
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))).contDiffAt

private lemma contDiffAt_boostK {m : ℝ} {q : ℝ × Vec2 × Vec2} (hq : q ∈ physRegion m) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Vec2 × Vec2 => boostK m q.1 q.2.1 q.2.2) q := by
  have hw := contDiffAt_boostW hq
  have hwpos := boostW_pos' hq
  have hrad : ContDiffAt ℝ ∞
      (fun q : ℝ × Vec2 × Vec2 => Real.sqrt (boostW q.1 q.2.1 ^ 2 / 4 - m ^ 2)) q := by
    refine (((hw.pow 2).div_const 4).sub contDiffAt_const).sqrt (ne_of_gt ?_)
    have h1 : boostW q.1 q.2.1 ^ 2 = q.1 ^ 2 - normSq2 q.2.1 :=
      Real.sq_sqrt (le_of_lt (lt_of_le_of_lt (by positivity) hq.2))
    have := hq.2
    rw [h1]; linarith
  have hu : ContDiffAt ℝ ∞ (fun q : ℝ × Vec2 × Vec2 => q.1) q := contDiff_fst.contDiffAt
  have hcoeff : ContDiffAt ℝ ∞ (fun q : ℝ × Vec2 × Vec2 =>
      dot2 q.2.1 q.2.2 / (boostW q.1 q.2.1 * (q.1 + boostW q.1 q.2.1))) q :=
    (contDiffAt_dot2 q).div (hw.mul (hu.add hw))
      (mul_pos hwpos (add_pos hq.1 hwpos)).ne'
  have p1 : ContDiffAt ℝ ∞ (fun q : ℝ × Vec2 × Vec2 => q.2.1.1) q :=
    (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  have p2 : ContDiffAt ℝ ∞ (fun q : ℝ × Vec2 × Vec2 => q.2.1.2) q :=
    (contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  have n1 : ContDiffAt ℝ ∞ (fun q : ℝ × Vec2 × Vec2 => q.2.2.1) q :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have n2 : ContDiffAt ℝ ∞ (fun q : ℝ × Vec2 × Vec2 => q.2.2.2) q :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  exact (hrad.mul (n1.add (hcoeff.mul p1))).prodMk (hrad.mul (n2.add (hcoeff.mul p2)))

private lemma contDiffAt_boostJacN {m : ℝ} {q : ℝ × Vec2 × Vec2} (hq : q ∈ physRegion m) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Vec2 × Vec2 => boostJacN m q.1 q.2.1 q.2.2) q := by
  have hw := contDiffAt_boostW hq
  have hwpos := boostW_pos' hq
  have hu : ContDiffAt ℝ ∞ (fun q : ℝ × Vec2 × Vec2 => q.1) q := contDiff_fst.contDiffAt
  have hd := contDiffAt_dot2 q
  exact ((((hu.pow 2).sub (hd.pow 2)).mul (hw.pow 2)).add
    ((contDiffAt_const (c := 4 * m ^ 2)).mul (hd.pow 2))).div
      ((contDiffAt_const (c := (4 : ℝ))).mul (hw.pow 3)) (by positivity)

private lemma contDiff_angVec : ContDiff ℝ ∞ angVec := Real.contDiff_cos.prodMk Real.contDiff_sin

/-- Determinant of a continuous linear endomorphism of the plane by its values on the basis. -/
private lemma det_clm_prod (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 := by
  change LinearMap.det (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
  ring

/-- Change of variables from the relative momentum to `(pair energy, rest-frame angle)`. -/
private lemma integral_boost_change {m : ℝ} (hm : 0 < m) {I₀ : Set ℝ} (hI : IsOpen I₀) {P : Vec2}
    (hpos : ∀ E ∈ I₀, 0 < E) (hphys : ∀ E ∈ I₀, 4 * m ^ 2 < E ^ 2 - normSq2 P) (G : Vec2 → ℂ)
    (hG : ∀ k, G k ≠ 0 → pairEnergy m P k ∈ I₀) :
    ∫ k : Vec2, G k = ∫ p in I₀ ×ˢ Set.Ioc (-Real.pi) Real.pi,
      ((boostJac m p.1 P p.2 : ℝ) : ℂ) * G (boostK m p.1 P (angVec p.2)) := by
  let F : ℝ × ℝ → Vec2 := fun p => boostK m p.1 P (angVec p.2)
  let S : Set (ℝ × ℝ) := I₀ ×ˢ Set.Ioc (-Real.pi) Real.pi
  have hS : MeasurableSet S := hI.measurableSet.prod measurableSet_Ioc
  have hreg : ∀ p ∈ S, (p.1, P, angVec p.2) ∈ physRegion m := fun p hp =>
    ⟨hpos _ hp.1, hphys _ hp.1⟩
  have hFsm : ∀ p ∈ S, ContDiffAt ℝ ∞ F p := by
    intro p hp
    have hin : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.1, P, angVec p.2)) p :=
      (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_angVec.comp contDiff_snd))).contDiffAt
    exact (contDiffAt_boostK (hreg p hp)).comp p hin
  have hFd : ∀ p ∈ S, HasFDerivAt F (fderiv ℝ F p) p := fun p hp =>
    ((hFsm p hp).differentiableAt (by simp)).hasFDerivAt
  have hdet : ∀ p ∈ S, |(fderiv ℝ F p).det| = boostJac m p.1 P p.2 := by
    intro p hp
    obtain ⟨-, -, h3⟩ := sec6_boost_inverse_and_jacobian m p.1 P p.2 hm (hpos _ hp.1) (hphys _ hp.1)
    dsimp only at h3
    have hu : HasDerivAt (fun r => F (r, p.2)) (fderiv ℝ F p (1, 0)) p.1 := by
      have hin : HasDerivAt (fun r : ℝ => (r, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
      exact (hFd p hp).comp_hasDerivAt p.1 hin
    have hθ : HasDerivAt (fun t => F (p.1, t)) (fderiv ℝ F p (0, 1)) p.2 := by
      have hin : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      exact (hFd p hp).comp_hasDerivAt p.2 hin
    have d1 : deriv (fun r => (F (r, p.2)).1) p.1 = (fderiv ℝ F p (1, 0)).1 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1 hu).deriv
    have d2 : deriv (fun r => (F (r, p.2)).2) p.1 = (fderiv ℝ F p (1, 0)).2 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1 hu).deriv
    have d3 : deriv (fun t => (F (p.1, t)).1) p.2 = (fderiv ℝ F p (0, 1)).1 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 hθ).deriv
    have d4 : deriv (fun t => (F (p.1, t)).2) p.2 = (fderiv ℝ F p (0, 1)).2 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 hθ).deriv
    have h4 := h3.1
    have h5 := h3.2
    change deriv (fun r => (F (r, p.2)).1) p.1 * deriv (fun t => (F (p.1, t)).2) p.2 -
      deriv (fun r => (F (r, p.2)).2) p.1 * deriv (fun t => (F (p.1, t)).1) p.2 = _ at h4
    change 0 < deriv (fun r => (F (r, p.2)).1) p.1 * deriv (fun t => (F (p.1, t)).2) p.2 -
      deriv (fun r => (F (r, p.2)).2) p.1 * deriv (fun t => (F (p.1, t)).1) p.2 at h5
    rw [d1, d2, d3, d4] at h4 h5
    rw [det_clm_prod, abs_of_pos h5, h4]
    rfl
  have hinj : Set.InjOn F S := by
    intro p hp p' hp' heq
    obtain ⟨h1, h2, -⟩ := sec6_boost_inverse_and_jacobian m p.1 P p.2 hm (hpos _ hp.1) (hphys _ hp.1)
    obtain ⟨h1', h2', -⟩ :=
      sec6_boost_inverse_and_jacobian m p'.1 P p'.2 hm (hpos _ hp'.1) (hphys _ hp'.1)
    have heq' : boostK m p.1 P (Real.cos p.2, Real.sin p.2) =
        boostK m p'.1 P (Real.cos p'.2, Real.sin p'.2) := heq
    rw [heq'] at h1 h2
    have e1 : p.1 = p'.1 := h1.symm.trans h1'
    have e2 : ((Real.cos p.2, Real.sin p.2) : Vec2) = (Real.cos p'.2, Real.sin p'.2) :=
      h2.symm.trans h2'
    have hc : Real.cos p.2 = Real.cos p'.2 := congrArg Prod.fst e2
    have hs : Real.sin p.2 = Real.sin p'.2 := congrArg Prod.snd e2
    have hone : Real.cos (p.2 - p'.2) = 1 := by
      rw [Real.cos_sub, hc, hs, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq _
    have hlo : -(2 * Real.pi) < p.2 - p'.2 := by linarith [hp.2.1, hp'.2.2]
    have hhi : p.2 - p'.2 < 2 * Real.pi := by linarith [hp.2.2, hp'.2.1]
    have e3 := (Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).mp hone
    exact Prod.ext e1 (sub_eq_zero.mp e3)
  have hcov : ∀ k, k ∉ F '' S → G k = 0 := by
    intro k hk
    by_contra hne
    have hE := hG k hne
    obtain ⟨hunit, hinv, -⟩ := boostK_invBoostDir (hphys _ hE) (hpos _ hE)
    obtain ⟨θ, hθ, hang⟩ := exists_angVec hunit
    refine hk ⟨(pairEnergy m P k, θ), ⟨hE, hθ⟩, ?_⟩
    change boostK m (pairEnergy m P k) P (angVec θ) = k
    rw [hang, hinv]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcov,
    integral_image_eq_integral_abs_det_fderiv_smul volume hS
      (fun p hp => (hFd p hp).hasFDerivWithinAt) hinj G]
  refine setIntegral_congr_fun hS fun p hp => ?_
  rw [hdet p hp, Complex.real_smul]

/-- On the real physical region the upper-branch complex boost is the real boost. -/
private lemma complexBoostKUp_real {m u : ℝ} {P : Vec2} (hphys : 4 * m ^ 2 < u ^ 2 - normSq2 P) (θ : ℝ) :
    complexBoostKUp m (u : ℂ) P (θ : ℂ) = ofRealVec2 (boostK m u P (angVec θ)) := by
  have hpatch : 0 < u ^ 2 - normSq2 P := lt_of_le_of_lt (by positivity) hphys
  have hhalf : ∀ x : ℝ, 0 ≤ x → (x : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = ((Real.sqrt x : ℝ) : ℂ) :=
    fun x hx => by rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  have hW : complexBoostW (u : ℂ) P = ((boostW u P : ℝ) : ℂ) := by
    unfold complexBoostW boostW
    rw [← hhalf _ hpatch.le]
    push_cast
    rfl
  have hw_sq : boostW u P ^ 2 = u ^ 2 - normSq2 P := Real.sq_sqrt hpatch.le
  have hrad : (((u : ℂ) ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4 - ((m ^ 2 : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) =
      ((Real.sqrt (boostW u P ^ 2 / 4 - m ^ 2) : ℝ) : ℂ) := by
    rw [← hhalf _ (by rw [hw_sq]; linarith), hw_sq]
    push_cast
    rfl
  unfold complexBoostKUp boostK ofRealVec2 angVec
  dsimp only
  rw [hW, hrad]
  ext <;> (simp only [dot2]; push_cast; ring)

end

section

/-! #### The spectral data of a double-LSZ system in polydisk Taylor form -/

/-- Multi-indices of the polydisk Taylor expansion in `(k, k')`. -/
private abbrev TaylorIdx := ℕ × ℕ × ℕ × ℕ

/-- Total degree of a multi-index. -/
private def idxDeg (α : TaylorIdx) : ℕ := α.1 + α.2.1 + α.2.2.1 + α.2.2.2

/-- Taylor coefficients of the tested amplitude of `S` in the relative momenta, with radii, common
holomorphy disk, `L¹` bounds, and the two expansion identities. -/
private structure TaylorData (S : LSZDoubleSystem) where
  rc : ℝ
  rs : ℝ
  rPm : ℝ
  B₁ : ℝ
  CA : ℝ
  Rα : TaylorIdx → ℂ → Vec2 → ℂ
  RSα : TaylorIdx → ℂ → (ℝ × Vec2) → ℂ
  να : TaylorIdx → (ℝ × Vec2) → ℂ
  hrc : 0 < rc
  hrs : 0 < rs
  hrPm : 0 < rPm
  hB₁ : 2 * S.m < B₁
  hB₁B : B₁ ≤ S.B
  hCA : 0 ≤ CA
  hR_meas : ∀ α, Measurable (fun p : ℂ × Vec2 => Rα α p.1 p.2)
  hR_hol : ∀ α, ∀ P ∈ ball2 rPm,
    DifferentiableOn ℂ (fun z => Rα α z P) (Metric.ball ((2 * S.m : ℝ) : ℂ) rs)
  hR_bd : ∀ α, ∀ z ∈ Metric.ball ((2 * S.m : ℝ) : ℂ) rs, IntegrableOn (Rα α z) (ball2 rPm) S.μ_R ∧
    ∫ P in ball2 rPm, ‖Rα α z P‖ ∂S.μ_R ≤ CA * rc ^ (-((idxDeg α : ℕ) : ℝ))
  hRS_meas : ∀ α, Measurable (fun p : ℂ × (ℝ × Vec2) => RSα α p.1 p.2)
  hRS_hol : ∀ α, ∀ q ∈ Set.Icc (2 * S.m) S.B ×ˢ ball2 rPm,
    DifferentiableOn ℂ (fun z => RSα α z q) (Metric.ball ((2 * S.m : ℝ) : ℂ) rs)
  hRS_bd : ∀ α, ∀ z ∈ Metric.ball ((2 * S.m : ℝ) : ℂ) rs,
    IntegrableOn (RSα α z) (Set.Icc (2 * S.m) S.B ×ˢ ball2 rPm) S.μ_S ∧
    ∫ q in Set.Icc (2 * S.m) S.B ×ˢ ball2 rPm, ‖RSα α z q‖ ∂S.μ_S ≤
      CA * rc ^ (-((idxDeg α : ℕ) : ℝ))
  hν_meas : ∀ α, Measurable (να α)
  hν_bd : ∀ α, IntegrableOn (να α) (Set.Icc (2 * S.m) B₁ ×ˢ ball2 rPm) S.μ_S ∧
    ∫ q in Set.Icc (2 * S.m) B₁ ×ˢ ball2 rPm, ‖να α q‖ ∂S.μ_S ≤ CA * rc ^ (-((idxDeg α : ℕ) : ℝ))
  hATest : ∀ z ∈ slitDisk (2 * S.m) rs, ∀ k k' : CVec2, cnorm2 k < rc → cnorm2 k' < rc →
    ∀ (φ : Vec2 → ℂ) (Mφ : ℝ), 0 ≤ Mφ → Measurable φ → (∀ P : Vec2, ‖φ P‖ ≤ Mφ) →
      (∀ P : Vec2, ¬ norm2 P < rPm → φ P = 0) →
      lszDoubleATest S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J z φ k k' =
        ∑' α : TaylorIdx, k.1 ^ α.1 * k.2 ^ α.2.1 * k'.1 ^ α.2.2.1 * k'.2 ^ α.2.2.2 *
          ((∫ P : Vec2, φ P * Rα α z P ∂S.μ_R) +
           (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), φ q.2 * RSα α z q ∂S.μ_S) +
           (∫ q in Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2),
             φ q.2 * να α q / ((q.1 : ℂ) - z) ∂S.μ_S))
  hABoost : ∀ z ∈ slitDisk (2 * S.m) rs, ∀ (rPu r₁ : ℝ), 0 < rPu → rPu ≤ rPm → 0 ≤ r₁ → r₁ < rc →
    ∀ (w₁ w₂ : ℂ), (∀ P : Vec2, norm2 P < rPu → cnorm2 (complexBoostK S.m z P w₁) ≤ r₁ ∧
      cnorm2 (complexBoostK S.m z P w₂) ≤ r₁) →
    ∀ (χ : Vec2 → ℝ) (Mχ : ℝ), 0 ≤ Mχ → Measurable χ → (∀ P : Vec2, ‖(χ P : ℂ)‖ ≤ Mχ) →
      (∀ P : Vec2, ¬ norm2 P < rPu → χ P = 0) →
      lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J χ z w₁ w₂ =
        ∑' α : TaylorIdx,
          let M : Vec2 → ℂ := fun P =>
            (complexBoostK S.m z P w₁).1 ^ α.1 * (complexBoostK S.m z P w₁).2 ^ α.2.1 *
            (complexBoostK S.m z P w₂).1 ^ α.2.2.1 * (complexBoostK S.m z P w₂).2 ^ α.2.2.2
          ((∫ P : Vec2, (χ P : ℂ) * M P * Rα α z P ∂S.μ_R) +
           (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
             (χ q.2 : ℂ) * M q.2 * RSα α z q ∂S.μ_S) +
           (∫ q in Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2),
             (χ q.2 : ℂ) * M q.2 * να α q / ((q.1 : ℂ) - z) ∂S.μ_S))

private lemma exists_taylorData (S : LSZDoubleSystem) : Nonempty (TaylorData S) := by
  obtain ⟨r_c, r_s, rP_max, B₁, C_A, R_α, R_Sα, ν_α,
      hr_c, _, hr_s, _, hrP_max, _, hB₁_gt, hB₁_le, hCA,
      hR_meas, hR_holo, hR_bd, hRS_meas, hRS_holo, hRS_bd, hν_meas, hν_bd, hA, hboost⟩ :=
    sec6_polydisk_taylor_from_lsz_double S.m S.B S.r₀ S.C_J S.c_J S.s S.s'
      S.hm_pos S.hB_gt S.hr₀ S.hCJ S.hcJ S.hs_gt S.hs'_gt S.μ_R S.μ_S S.R_J S.ν_J
      S.hR_meas (fun k k' hk hk' P u v => by simpa using (S.hR_props k k' hk hk').1 P u v)
      (fun z hz P u v => S.hR_holo_k z (by simpa using hz) P u v)
      (fun k k' hk hk' z hz u v => (S.hR_props k k' hk hk').2.2 z (by simpa using hz) u v)
      S.hν_meas S.hν_holo_k (fun k k' hk hk' u v => (S.hν_props k k' hk hk').2 u v)
  exact ⟨⟨r_c, r_s, rP_max, B₁, C_A, R_α, R_Sα, ν_α, hr_c, hr_s, hrP_max, hB₁_gt, hB₁_le, hCA,
    hR_meas, hR_holo, hR_bd, hRS_meas, hRS_holo, hRS_bd, hν_meas, hν_bd, hA, hboost⟩⟩

/-- Reference measure on `ℝ × ℝ²`: the regular measure at spectral value `0` plus the spectral
measure on `[2m, B]`. -/
private noncomputable def refMeasure (S : LSZDoubleSystem) : Measure (ℝ × Vec2) :=
  S.μ_R.map (fun P => ((0 : ℝ), P)) +
    S.μ_S.restrict (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2))

private instance (S : LSZDoubleSystem) : IsFiniteMeasure (refMeasure S) := by
  have : IsFiniteMeasure (S.μ_R.map (fun P => ((0 : ℝ), P))) :=
    Measure.isFiniteMeasure_map _ _
  unfold refMeasure
  infer_instance

private lemma measurableEmbedding_zero_prod : MeasurableEmbedding (fun P : Vec2 => ((0 : ℝ), P)) :=
  measurableEmbedding_prodMk_left 0

private lemma integrable_refMeasure_iff {S : LSZDoubleSystem} {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × Vec2 → E} : Integrable F (refMeasure S) ↔
      Integrable (fun P : Vec2 => F (0, P)) S.μ_R ∧
        IntegrableOn F (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)) S.μ_S := by
  unfold refMeasure
  rw [integrable_add_measure, measurableEmbedding_zero_prod.integrable_map_iff]
  rfl

private lemma integral_refMeasure {S : LSZDoubleSystem} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × Vec2 → E} (hF : Integrable F (refMeasure S)) :
    ∫ q, F q ∂(refMeasure S) = (∫ P : Vec2, F (0, P) ∂S.μ_R) +
      ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), F q ∂S.μ_S := by
  unfold refMeasure at hF ⊢
  rw [integrable_add_measure] at hF
  rw [integral_add_measure hF.1 hF.2, measurableEmbedding_zero_prod.integral_map]

/-- Parameter space of the Taylor-expanded densities. -/
private abbrev SpecParam := TaylorIdx × (ℝ × Vec2)

private lemma summable_half_pow_idxDeg : Summable fun α : TaylorIdx => (1 / 2 : ℝ) ^ idxDeg α := by
  have hgeo : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n := summable_geometric_two
  have hprod : Summable fun α : TaylorIdx =>
      (1 / 2 : ℝ) ^ α.1 * ((1 / 2 : ℝ) ^ α.2.1 * ((1 / 2 : ℝ) ^ α.2.2.1 * (1 / 2 : ℝ) ^ α.2.2.2)) := by
    refine hgeo.mul_of_nonneg (hgeo.mul_of_nonneg (hgeo.mul_of_nonneg hgeo ?_ ?_) ?_ ?_) ?_ ?_ <;>
      intro n <;> simp only [Pi.zero_apply] <;> positivity
  exact hprod.congr fun α => by simp only [idxDeg, pow_add]; ring

private lemma measurable_specParam {Z : Type*} [MeasurableSpace Z] {f : Z × SpecParam → ℂ}
    (hf : ∀ α, Measurable fun p : Z × (ℝ × Vec2) => f (p.1, (α, p.2))) : Measurable f := by
  have h1 : Measurable fun p : TaylorIdx × (Z × (ℝ × Vec2)) => f (p.2.1, (p.1, p.2.2)) :=
    measurable_from_prod_countable_right hf
  have h2 : Measurable fun p : Z × SpecParam => (p.2.1, (p.1, p.2.2)) := by fun_prop
  exact h1.comp h2

/-- Integration over the parameter space as a Taylor series of reference integrals. -/
private lemma integral_specParam {S : LSZDoubleSystem} {F : SpecParam → ℂ}
    (hF : Integrable F ((Measure.count : Measure TaylorIdx).prod (refMeasure S))) :
    ∫ y, F y ∂((Measure.count : Measure TaylorIdx).prod (refMeasure S)) =
      ∑' α : TaylorIdx, ∫ q, F (α, q) ∂(refMeasure S) := by
  rw [integral_prod _ hF, integral_countable hF.integral_prod_left]
  refine tsum_congr fun α => ?_
  simp [Measure.real]

/-- Integrability over the parameter space from geometric `L¹` bounds on each Taylor slice. -/
private lemma integrable_specParam {S : LSZDoubleSystem} {F : SpecParam → ℂ} {C : ℝ} (hFm : Measurable F)
    (hFi : ∀ α, Integrable (fun q => F (α, q)) (refMeasure S))
    (hFb : ∀ α, ∫ q, ‖F (α, q)‖ ∂(refMeasure S) ≤ C * (1 / 2 : ℝ) ^ idxDeg α) :
    Integrable F ((Measure.count : Measure TaylorIdx).prod (refMeasure S)) ∧
      ∫ y, ‖F y‖ ∂((Measure.count : Measure TaylorIdx).prod (refMeasure S)) ≤
        C * ∑' α : TaylorIdx, (1 / 2 : ℝ) ^ idxDeg α := by
  have hsum : Summable fun α : TaylorIdx => ∫ q, ‖F (α, q)‖ ∂(refMeasure S) :=
    Summable.of_nonneg_of_le (fun α => integral_nonneg fun _ => norm_nonneg _) hFb
      (summable_half_pow_idxDeg.mul_left C)
  have hi : Integrable F ((Measure.count : Measure TaylorIdx).prod (refMeasure S)) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    exact ⟨Eventually.of_forall hFi, integrable_count_iff.mpr hsum.norm⟩
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi.norm, integral_countable hi.norm.integral_prod_left, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun α => ?_) ?_ (summable_half_pow_idxDeg.mul_left C)
  · simpa [Measure.real] using hFb α
  · refine hsum.congr fun α => ?_
    simp [Measure.real]

namespace TaylorData

variable {S : LSZDoubleSystem} (T : TaylorData S)

/-- Working radius for the relative momenta. -/
private noncomputable def r₁ : ℝ := T.rc / 2

private lemma hr₁ : 0 < T.r₁ := half_pos T.hrc

private lemma hr₁_lt : T.r₁ < T.rc := half_lt_self T.hrc

private lemma r₁_pow_mul (α : TaylorIdx) :
    T.r₁ ^ idxDeg α * (T.CA * T.rc ^ (-((idxDeg α : ℕ) : ℝ))) = T.CA * (1 / 2 : ℝ) ^ idxDeg α := by
  have hrc := T.hrc
  rw [Real.rpow_neg hrc.le, Real.rpow_natCast, r₁, div_pow, one_div, inv_pow]
  field_simp

open Classical in
/-- Holomorphic part of the density. -/
private noncomputable def specH (z : ℂ) (y : SpecParam) : ℂ :=
  if y.2.2 ∈ ball2 T.rPm then
    if y.2.1 = 0 then ((T.r₁ ^ idxDeg y.1 : ℝ) : ℂ) * T.Rα y.1 z y.2.2
    else if y.2.1 ∈ Set.Icc (2 * S.m) S.B then ((T.r₁ ^ idxDeg y.1 : ℝ) : ℂ) * T.RSα y.1 z y.2
    else 0
  else 0

open Classical in
/-- Spectral part of the density. -/
private noncomputable def specν (y : SpecParam) : ℂ :=
  if y.2 ∈ Set.Icc (2 * S.m) T.B₁ ×ˢ ball2 T.rPm then ((T.r₁ ^ idxDeg y.1 : ℝ) : ℂ) * T.να y.1 y.2
  else 0

/-- Spectral value clamped to `[2m, B₁]`. -/
private noncomputable def specLam (y : SpecParam) : ℝ := max (2 * S.m) (min y.2.1 T.B₁)

private lemma measurableSet_ball2 (r : ℝ) : MeasurableSet (ball2 r) := (isOpen_ball2' r).measurableSet

private lemma measurable_specH : Measurable (Function.uncurry T.specH) := by
  refine measurable_specParam fun α => ?_
  have hR : Measurable fun p : ℂ × (ℝ × Vec2) => T.Rα α p.1 p.2.2 :=
    (T.hR_meas α).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hb : MeasurableSet {p : ℂ × (ℝ × Vec2) | p.2.2 ∈ ball2 T.rPm} :=
    (measurable_snd.comp measurable_snd) (measurableSet_ball2 _)
  have h0 : MeasurableSet {p : ℂ × (ℝ × Vec2) | p.2.1 = 0} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton (0 : ℝ))
  have hI : MeasurableSet {p : ℂ × (ℝ × Vec2) | p.2.1 ∈ Set.Icc (2 * S.m) S.B} :=
    (measurable_fst.comp measurable_snd) measurableSet_Icc
  have hR' := hR.const_mul ((T.r₁ ^ idxDeg α : ℝ) : ℂ)
  have hRS' := (T.hRS_meas α).const_mul ((T.r₁ ^ idxDeg α : ℝ) : ℂ)
  exact Measurable.ite hb (Measurable.ite h0 hR'
    (Measurable.ite hI hRS' measurable_const)) measurable_const

private lemma measurable_specν : Measurable T.specν := by
  have h1 : Measurable fun p : Unit × SpecParam => T.specν p.2 := by
    refine measurable_specParam fun α => ?_
    have hb : MeasurableSet {p : Unit × (ℝ × Vec2) | p.2 ∈ Set.Icc (2 * S.m) T.B₁ ×ˢ ball2 T.rPm} :=
      measurable_snd (measurableSet_Icc.prod (measurableSet_ball2 _))
    have hν' : Measurable fun p : Unit × (ℝ × Vec2) =>
        ((T.r₁ ^ idxDeg α : ℝ) : ℂ) * T.να α p.2 :=
      ((T.hν_meas α).comp measurable_snd).const_mul _
    exact Measurable.ite hb hν' measurable_const
  exact h1.comp (measurable_const.prodMk measurable_id : Measurable fun y : SpecParam => ((), y))

/-- Value of a slice integral of the holomorphic part against a slice test. -/
private lemma specH_zero (α : TaylorIdx) (z : ℂ) (P : Vec2) :
    T.specH z (α, (0, P)) = (ball2 T.rPm).indicator
      (fun P => ((T.r₁ ^ idxDeg α : ℝ) : ℂ) * T.Rα α z P) P := by
  by_cases hP : P ∈ ball2 T.rPm
  · simp [specH, hP]
  · simp [specH, hP]

private lemma specH_spec (α : TaylorIdx) (z : ℂ) {q : ℝ × Vec2}
    (hq : q ∈ Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)) :
    T.specH z (α, q) = (Set.Icc (2 * S.m) S.B ×ˢ ball2 T.rPm).indicator
      (fun q => ((T.r₁ ^ idxDeg α : ℝ) : ℂ) * T.RSα α z q) q := by
  have hne : q.1 ≠ 0 := by
    have h1 := hq.1.1
    have h2 := S.hm_pos
    intro h; rw [h] at h1; linarith
  by_cases hP : q.2 ∈ ball2 T.rPm
  · rw [Set.indicator_of_mem (show q ∈ Set.Icc (2 * S.m) S.B ×ˢ ball2 T.rPm from ⟨hq.1, hP⟩)]
    simp only [specH, hP, hne, hq.1, ite_true, ite_false]
  · rw [Set.indicator_of_notMem (fun h => hP h.2)]
    simp only [specH, hP, ite_false]

private lemma specν_zero (α : TaylorIdx) (P : Vec2) : T.specν (α, (0, P)) = 0 := by
  have hne : ¬ ((0 : ℝ), P) ∈ Set.Icc (2 * S.m) T.B₁ ×ˢ ball2 T.rPm := by
    intro h
    have h1 := h.1.1
    have h2 := S.hm_pos
    dsimp only at h1
    linarith
  simp only [specν, hne, ite_false]

private lemma specν_spec (α : TaylorIdx) (q : ℝ × Vec2) :
    T.specν (α, q) = (Set.Icc (2 * S.m) T.B₁ ×ˢ ball2 T.rPm).indicator
      (fun q => ((T.r₁ ^ idxDeg α : ℝ) : ℂ) * T.να α q) q := by
  by_cases hq : q ∈ Set.Icc (2 * S.m) T.B₁ ×ˢ ball2 T.rPm
  · rw [Set.indicator_of_mem hq]; simp only [specν, hq, ite_true]
  · rw [Set.indicator_of_notMem hq]; simp only [specν, hq, ite_false]

private lemma box_subset : Set.Icc (2 * S.m) T.B₁ ×ˢ ball2 T.rPm ⊆
    Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2) :=
  Set.prod_mono (Set.Icc_subset_Icc_right T.hB₁B) (Set.subset_univ _)

private lemma specH_slice (α : TaylorIdx) {z : ℂ} (hz : z ∈ Metric.ball ((2 * S.m : ℝ) : ℂ) T.rs) :
    Integrable (fun q => T.specH z (α, q)) (refMeasure S) ∧
      ∫ q, ‖T.specH z (α, q)‖ ∂(refMeasure S) ≤ (2 * T.CA) * (1 / 2 : ℝ) ^ idxDeg α := by
  have hr := (pow_pos T.hr₁ (idxDeg α)).le
  have hbm := measurableSet_ball2 T.rPm
  have hSm : MeasurableSet (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have hSb : MeasurableSet (Set.Icc (2 * S.m) S.B ×ˢ ball2 T.rPm) := measurableSet_Icc.prod hbm
  obtain ⟨hR1, hR2⟩ := T.hR_bd α z hz
  obtain ⟨hS1, hS2⟩ := T.hRS_bd α z hz
  have i1 : Integrable (fun P : Vec2 => T.specH z (α, (0, P))) S.μ_R := by
    simp only [T.specH_zero]
    exact (integrable_indicator_iff hbm).mpr (hR1.const_mul _)
  have i2 : IntegrableOn (fun q => T.specH z (α, q))
      (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)) S.μ_S := by
    refine IntegrableOn.congr_fun ?_ (fun q hq => (T.specH_spec α z hq).symm) hSm
    exact ((integrable_indicator_iff hSb).mpr (hS1.const_mul _)).integrableOn
  have hi : Integrable (fun q => T.specH z (α, q)) (refMeasure S) :=
    integrable_refMeasure_iff.mpr ⟨i1, i2⟩
  refine ⟨hi, ?_⟩
  rw [integral_refMeasure hi.norm]
  have n1 : ∫ P : Vec2, ‖T.specH z (α, (0, P))‖ ∂S.μ_R ≤ T.CA * (1 / 2 : ℝ) ^ idxDeg α := by
    simp only [T.specH_zero, norm_indicator_eq_indicator_norm]
    rw [integral_indicator hbm]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    rw [integral_const_mul, ← T.r₁_pow_mul]
    exact mul_le_mul_of_nonneg_left hR2 hr
  have n2 : ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), ‖T.specH z (α, q)‖ ∂S.μ_S ≤
      T.CA * (1 / 2 : ℝ) ^ idxDeg α := by
    rw [setIntegral_congr_fun hSm (g := fun q => (Set.Icc (2 * S.m) S.B ×ˢ ball2 T.rPm).indicator
      (fun q => T.r₁ ^ idxDeg α * ‖T.RSα α z q‖) q) (fun q hq => ?_)]
    · rw [setIntegral_indicator hSb, Set.inter_eq_self_of_subset_right
        (Set.prod_mono_right (Set.subset_univ _)), integral_const_mul, ← T.r₁_pow_mul]
      exact mul_le_mul_of_nonneg_left hS2 hr
    · dsimp only
      rw [T.specH_spec α z hq, norm_indicator_eq_indicator_norm]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  linarith

private lemma specν_slice (α : TaylorIdx) :
    Integrable (fun q => T.specν (α, q)) (refMeasure S) ∧
      ∫ q, ‖T.specν (α, q)‖ ∂(refMeasure S) ≤ T.CA * (1 / 2 : ℝ) ^ idxDeg α := by
  have hr := (pow_pos T.hr₁ (idxDeg α)).le
  have hSb : MeasurableSet (Set.Icc (2 * S.m) T.B₁ ×ˢ ball2 T.rPm) :=
    measurableSet_Icc.prod (measurableSet_ball2 _)
  obtain ⟨h1, h2⟩ := T.hν_bd α
  have i2 : IntegrableOn (fun q => T.specν (α, q))
      (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)) S.μ_S := by
    simp only [T.specν_spec]
    exact ((integrable_indicator_iff hSb).mpr (h1.const_mul _)).integrableOn
  have hi : Integrable (fun q => T.specν (α, q)) (refMeasure S) :=
    integrable_refMeasure_iff.mpr ⟨by simp only [T.specν_zero]; exact integrable_zero _ _ _, i2⟩
  refine ⟨hi, ?_⟩
  rw [integral_refMeasure hi.norm]
  simp only [T.specν_zero, norm_zero, integral_zero, zero_add, T.specν_spec,
    norm_indicator_eq_indicator_norm]
  rw [setIntegral_indicator hSb, Set.inter_eq_self_of_subset_right T.box_subset]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  rw [integral_const_mul, ← T.r₁_pow_mul]
  exact mul_le_mul_of_nonneg_left h2 hr

/-- The Taylor-expanded densities of `S` as holomorphic-plus-Cauchy spectral data. -/
private noncomputable def spec : SpecData SpecParam where
  μ := (Measure.count : Measure TaylorIdx).prod (refMeasure S)
  sfin := inferInstance
  c := 2 * S.m
  rs := T.rs
  CH := (2 * T.CA) * ∑' α : TaylorIdx, (1 / 2 : ℝ) ^ idxDeg α
  Λ := T.B₁
  H := T.specH
  ν := T.specν
  lam := T.specLam
  hH_meas := T.measurable_specH
  hH_hol := by
    rintro ⟨α, q⟩
    by_cases hP : q.2 ∈ ball2 T.rPm
    · by_cases h0 : q.1 = 0
      · refine DifferentiableOn.congr ((T.hR_hol α q.2 hP).const_mul
          (((T.r₁ ^ idxDeg α : ℝ) : ℂ))) fun z _ => ?_
        simp only [specH, hP, h0, ite_true]
      · by_cases hI : q.1 ∈ Set.Icc (2 * S.m) S.B
        · refine DifferentiableOn.congr ((T.hRS_hol α q ⟨hI, hP⟩).const_mul
            (((T.r₁ ^ idxDeg α : ℝ) : ℂ))) fun z _ => ?_
          simp only [specH, hP, h0, hI, ite_true, ite_false]
        · refine DifferentiableOn.congr (differentiableOn_const (0 : ℂ)) fun z _ => ?_
          simp only [specH, hP, h0, hI, ite_true, ite_false]
    · refine DifferentiableOn.congr (differentiableOn_const (0 : ℂ)) fun z _ => ?_
      simp only [specH, hP, ite_false]
  hH_int := fun z hz => (integrable_specParam (T.measurable_specH.comp measurable_prodMk_left)
    (fun α => (T.specH_slice α hz).1) fun α => (T.specH_slice α hz).2).1
  hH_bd := fun z hz => (integrable_specParam (T.measurable_specH.comp measurable_prodMk_left)
    (fun α => (T.specH_slice α hz).1) fun α => (T.specH_slice α hz).2).2
  hν_meas := T.measurable_specν
  hν_int := (integrable_specParam T.measurable_specν (fun α => (T.specν_slice α).1)
    fun α => (T.specν_slice α).2).1
  hlam_meas := measurable_const.max ((measurable_fst.comp measurable_snd).min measurable_const)
  hlam_bd := fun y => by
    have h1 := S.hm_pos
    have h2 := T.hB₁
    have h3 : 2 * S.m ≤ T.specLam y := le_max_left _ _
    have h4 : T.specLam y ≤ T.B₁ := max_le h2.le (min_le_right _ _)
    rw [abs_of_nonneg (by linarith)]
    exact h4

/-- Positive distance from a point of the slit disk to the cut. -/
private lemma exists_slit_gap {c r : ℝ} {z : ℂ} (hz : z ∈ slitDisk c r) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ t : ℝ, c ≤ t → gap ≤ ‖(t : ℂ) - z‖ := by
  by_cases him : z.im = 0
  · have hre : z.re < c := by
      by_contra h; exact hz.2 ⟨him, not_lt.mp h⟩
    refine ⟨c - z.re, sub_pos.mpr hre, fun t ht => ?_⟩
    have := (le_abs_self _).trans (Complex.abs_re_le_norm ((t : ℂ) - z))
    rw [Complex.sub_re, Complex.ofReal_re] at this; linarith
  · refine ⟨|z.im|, abs_pos.mpr him, fun t _ => ?_⟩
    have := Complex.abs_im_le_norm ((t : ℂ) - z)
    rwa [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at this

private lemma spec_dens_integrable {z : ℂ} (hz : z ∈ slitDisk (2 * S.m) T.rs) :
    Integrable (T.spec.dens z) T.spec.μ := by
  -- Off the cut the Cauchy kernel is bounded on the clamped spectral range.
  obtain ⟨gap, hgap, hgap'⟩ := exists_slit_gap hz
  refine (T.spec.hH_int z hz.1).add ?_
  have hm : Measurable fun y : SpecParam => ((T.spec.lam y : ℂ) - z)⁻¹ :=
    ((Complex.continuous_ofReal.measurable.comp T.spec.hlam_meas).sub_const z).inv
  have h1 := T.spec.hν_int.bdd_mul (c := gap⁻¹) hm.aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [norm_inv]
      exact inv_anti₀ hgap (hgap' _ (le_max_left _ _)))
  exact h1.congr (Eventually.of_forall fun y => by dsimp only; rw [div_eq_inv_mul])

/-- Pairing of the full density with a bounded family of momentum tests, as the Taylor series of
the three coefficient integrals. -/
private lemma integral_spec_dens {z : ℂ} (hz : z ∈ slitDisk (2 * S.m) T.rs) {ψ : TaylorIdx → Vec2 → ℂ}
    {C : ℝ} (hψm : ∀ α, Measurable (ψ α)) (hψb : ∀ α P, ‖ψ α P‖ ≤ C)
    (hψs : ∀ α P, P ∉ ball2 T.rPm → ψ α P = 0) :
    Integrable (fun y : SpecParam => ψ y.1 y.2.2 * T.spec.dens z y) T.spec.μ ∧
    ∫ y : SpecParam, ψ y.1 y.2.2 * T.spec.dens z y ∂T.spec.μ =
      ∑' α : TaylorIdx, ((T.r₁ ^ idxDeg α : ℝ) : ℂ) *
        ((∫ P : Vec2, ψ α P * T.Rα α z P ∂S.μ_R) +
         (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), ψ α q.2 * T.RSα α z q ∂S.μ_S) +
         (∫ q in Set.Icc (2 * S.m) T.B₁ ×ˢ (Set.univ : Set Vec2),
           ψ α q.2 * T.να α q / ((q.1 : ℂ) - z) ∂S.μ_S)) := by
  have hψ' : Measurable fun y : SpecParam => ψ y.1 y.2.2 := by
    have h1 : Measurable fun p : Unit × SpecParam => ψ p.2.1 p.2.2.2 :=
      measurable_specParam fun α =>
        (hψm α).comp (measurable_snd.comp (measurable_snd (α := Unit) (β := ℝ × Vec2)))
    exact h1.comp (measurable_const.prodMk measurable_id : Measurable fun y : SpecParam => ((), y))
  have hint : Integrable (fun y : SpecParam => ψ y.1 y.2.2 * T.spec.dens z y) T.spec.μ :=
    (T.spec_dens_integrable hz).bdd_mul (c := C) hψ'.aestronglyMeasurable
      (Eventually.of_forall fun y => hψb _ _)
  refine ⟨hint, ?_⟩
  change ∫ y : SpecParam, ψ y.1 y.2.2 * T.spec.dens z y
    ∂((Measure.count : Measure TaylorIdx).prod (refMeasure S)) = _
  rw [integral_specParam hint]
  refine tsum_congr fun α => ?_
  have hbm := measurableSet_ball2 T.rPm
  have hSm : MeasurableSet (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have hS1 : MeasurableSet (Set.Icc (2 * S.m) T.B₁ ×ˢ (Set.univ : Set Vec2)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  set cr : ℂ := ((T.r₁ ^ idxDeg α : ℝ) : ℂ) with hcr
  have hψα : Measurable fun q : ℝ × Vec2 => ψ α q.2 := (hψm α).comp measurable_snd
  -- Slice integrability of the two parts.
  have hiH : Integrable (fun q : ℝ × Vec2 => ψ α q.2 * T.specH z (α, q)) (refMeasure S) :=
    (T.specH_slice α hz.1).1.bdd_mul (c := C) hψα.aestronglyMeasurable
      (Eventually.of_forall fun q => hψb _ _)
  have hslice : Integrable (fun q : ℝ × Vec2 => ψ α q.2 * T.spec.dens z (α, q)) (refMeasure S) := by
    have hm : Measurable fun q : ℝ × Vec2 => ((T.specLam (α, q) : ℂ) - z)⁻¹ :=
      ((Complex.continuous_ofReal.measurable.comp
        (T.spec.hlam_meas.comp measurable_prodMk_left)).sub_const z).inv
    obtain ⟨gap, hgap, hgap'⟩ := exists_slit_gap hz
    have h1 := (T.specν_slice α).1.bdd_mul (c := gap⁻¹) hm.aestronglyMeasurable
      (Eventually.of_forall fun q => by
        rw [norm_inv]
        exact inv_anti₀ hgap (hgap' _ (le_max_left _ _)))
    have h2 : Integrable (fun q : ℝ × Vec2 => T.spec.dens z (α, q)) (refMeasure S) := by
      refine ((T.specH_slice α hz.1).1.add h1).congr (Eventually.of_forall fun q => ?_)
      simp only [Pi.add_apply, SpecData.dens, div_eq_inv_mul]
      rfl
    exact h2.bdd_mul (c := C) hψα.aestronglyMeasurable (Eventually.of_forall fun q => hψb _ _)
  dsimp only
  rw [integral_refMeasure hslice]
  -- Regular part.
  have e1 : ∫ P : Vec2, ψ α P * T.spec.dens z (α, (0, P)) ∂S.μ_R =
      cr * ∫ P : Vec2, ψ α P * T.Rα α z P ∂S.μ_R := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    change ψ α P * (T.specH z (α, (0, P)) + T.specν (α, (0, P)) / _) = _
    rw [T.specν_zero, zero_div, add_zero, T.specH_zero]
    by_cases hP : P ∈ ball2 T.rPm
    · rw [Set.indicator_of_mem hP]; ring
    · simp [hψs α P hP]
  -- Spectral part, split into the holomorphic remainder and the Cauchy density.
  have hiHS := (integrable_refMeasure_iff.mp hiH).2
  have hiS := (integrable_refMeasure_iff.mp hslice).2
  have hdiff : IntegrableOn (fun q : ℝ × Vec2 =>
      ψ α q.2 * (T.specν (α, q) / ((T.specLam (α, q) : ℂ) - z)))
      (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)) S.μ_S := by
    refine (hiS.sub hiHS).congr (Eventually.of_forall fun q => ?_)
    change ψ α q.2 * (T.specH z (α, q) + T.specν (α, q) / ((T.specLam (α, q) : ℂ) - z)) -
      ψ α q.2 * T.specH z (α, q) = _
    ring
  have e2 : ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
      ψ α q.2 * T.spec.dens z (α, q) ∂S.μ_S =
      (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
        ψ α q.2 * T.specH z (α, q) ∂S.μ_S) +
      ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
        ψ α q.2 * (T.specν (α, q) / ((T.specLam (α, q) : ℂ) - z)) ∂S.μ_S := by
    rw [← integral_add hiHS hdiff]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change ψ α q.2 * (T.specH z (α, q) + T.specν (α, q) / ((T.specLam (α, q) : ℂ) - z)) = _
    ring
  have e3 : ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
      ψ α q.2 * T.specH z (α, q) ∂S.μ_S =
      cr * ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
        ψ α q.2 * T.RSα α z q ∂S.μ_S := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hSm fun q hq => ?_
    rw [T.specH_spec α z hq]
    by_cases hP : q.2 ∈ ball2 T.rPm
    · rw [Set.indicator_of_mem (show q ∈ Set.Icc (2 * S.m) S.B ×ˢ ball2 T.rPm from ⟨hq.1, hP⟩)]
      ring
    · simp [hψs α q.2 hP]
  have e4 : ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
      ψ α q.2 * (T.specν (α, q) / ((T.specLam (α, q) : ℂ) - z)) ∂S.μ_S =
      cr * ∫ q in Set.Icc (2 * S.m) T.B₁ ×ˢ (Set.univ : Set Vec2),
        ψ α q.2 * T.να α q / ((q.1 : ℂ) - z) ∂S.μ_S := by
    rw [← integral_const_mul]
    have hsub : Set.Icc (2 * S.m) T.B₁ ×ˢ (Set.univ : Set Vec2) ⊆
        Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2) :=
      Set.prod_mono_left (Set.Icc_subset_Icc_right T.hB₁B)
    rw [← Set.inter_eq_self_of_subset_right hsub, ← setIntegral_indicator hS1]
    refine setIntegral_congr_fun hSm fun q hq => ?_
    by_cases hB : q.1 ∈ Set.Icc (2 * S.m) T.B₁
    · rw [Set.indicator_of_mem (show q ∈ Set.Icc (2 * S.m) T.B₁ ×ˢ Set.univ from ⟨hB, trivial⟩)]
      have hlam : T.specLam (α, q) = q.1 := by
        unfold specLam
        dsimp only
        rw [min_eq_left hB.2, max_eq_right hB.1]
      by_cases hP : q.2 ∈ ball2 T.rPm
      · rw [T.specν_spec, hlam,
          Set.indicator_of_mem (show q ∈ Set.Icc (2 * S.m) T.B₁ ×ˢ ball2 T.rPm from ⟨hB, hP⟩)]
        ring
      · simp [hψs α q.2 hP]
    · rw [Set.indicator_of_notMem (fun h => hB h.1), T.specν_spec,
        Set.indicator_of_notMem (fun h => hB h.1)]
      simp
  rw [e1, e2, e3, e4]
  ring

end TaylorData

end

section

/-! #### Boosted packet profiles with uniform derivative bounds in the Taylor degree -/

/-- Smooth compactly supported cutoff equal to one on a compact subset of an open set. -/
private lemma exists_cutoff_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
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

/-- A smooth factor supported where a second factor is smooth gives a globally smooth product. -/
private lemma contDiff_mul_of_tsupport {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ F : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hF : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ F x) :
    ContDiff ℝ ∞ (fun x => φ x * F x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport φ
  · exact hφ.contDiffAt.mul (hF x hx)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with t ht
    simp [ht]

/-- Iterated derivatives in the first variable of a jointly smooth function are continuous. -/
private lemma continuous_iteratedDeriv_param {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ∀ (k : ℕ) (Φ : ℝ × X → ℂ), ContDiff ℝ ∞ Φ →
      Continuous fun p : ℝ × X => iteratedDeriv k (fun t => Φ (t, p.2)) p.1 := by
  intro k
  induction k with
  | zero => intro Φ hΦ; simpa [iteratedDeriv_zero] using hΦ.continuous
  | succ k ih =>
    intro Φ hΦ
    have hd : ∀ (t : ℝ) (x : X), deriv (fun s => Φ (s, x)) t = fderiv ℝ Φ (t, x) (1, 0) := by
      intro t x
      have hin : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : X)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact (((hΦ.differentiable (by simp)) (t, x)).hasFDerivAt.comp_hasDerivAt t hin).deriv
    have hΦ' : ContDiff ℝ ∞ fun p : ℝ × X => fderiv ℝ Φ p (1, 0) :=
      (hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    refine (ih _ hΦ').congr fun p => ?_
    rw [iteratedDeriv_succ']
    congr 1
    funext t
    exact (hd t p.2).symm

/-- Restriction of a bounded holomorphic function to the real axis: smoothness and Cauchy bounds
for all derivatives. -/
private lemma holo_restrict_real {M : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hM : DifferentiableOn ℂ M U)
    (hb : ∀ z ∈ U, ‖M z‖ ≤ 1) {u δ : ℝ} (hδ : 0 < δ) (hball : Metric.closedBall (u : ℂ) δ ⊆ U) :
    ContDiffAt ℝ ∞ (fun t : ℝ => M (t : ℂ)) u ∧
      ∀ k : ℕ, ‖iteratedDeriv k (fun t : ℝ => M (t : ℂ)) u‖ ≤ (k.factorial : ℝ) / δ ^ k := by
  have huU : (u : ℂ) ∈ U := hball (Metric.mem_closedBall_self hδ.le)
  have han : ∀ z ∈ U, AnalyticAt ℂ M z := fun z hz => hM.analyticAt (hU.mem_nhds hz)
  have hV : IsOpen {t : ℝ | (t : ℂ) ∈ U} := hU.preimage Complex.continuous_ofReal
  have hiter : ∀ k : ℕ, ∀ t : ℝ, (t : ℂ) ∈ U →
      iteratedDeriv k (fun t : ℝ => M (t : ℂ)) t = iteratedDeriv k M (t : ℂ) := by
    intro k
    induction k with
    | zero => intro t _; simp [iteratedDeriv_zero]
    | succ k ih =>
      intro t ht
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hev : iteratedDeriv k (fun t : ℝ => M (t : ℂ)) =ᶠ[nhds t]
          fun s : ℝ => iteratedDeriv k M (s : ℂ) := by
        filter_upwards [hV.mem_nhds ht] with s hs using ih s hs
      rw [hev.deriv_eq]
      have hda : DifferentiableAt ℂ (iteratedDeriv k M) (t : ℂ) := by
        rw [iteratedDeriv_eq_iterate]
        exact ((han _ ht).iterated_deriv k).differentiableAt
      exact hda.hasDerivAt.comp_ofReal.deriv
  constructor
  · have h1 : ContDiffAt ℝ ∞ M (u : ℂ) := (han _ huU).contDiffAt.restrict_scalars ℝ
    exact h1.comp u Complex.ofRealCLM.contDiff.contDiffAt
  · intro k
    rw [hiter k u huU]
    have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (C := 1) k hδ
      (hM.diffContOnCl_ball hball) (fun z hz => hb z (hball (Metric.sphere_subset_closedBall hz)))
    simpa using this

/-- Composition of a profile with a measurable parameter map. -/
private lemma SmoothProfile.comp {Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y']
    {A : ℝ → Y → ℂ} (hA : SmoothProfile A) {φ : Y' → Y} (hφ : Measurable φ) :
    SmoothProfile (fun u y => A u (φ y)) where
  meas := hA.meas.comp (measurable_fst.prodMk (hφ.comp measurable_snd))
  smooth := fun y => hA.smooth (φ y)
  bd := fun k => by
    obtain ⟨C, hC⟩ := hA.bd k
    exact ⟨C, fun u y => hC u (φ y)⟩

/-- Complex neighborhood of a real compact energy set. -/
private def patchNhd (K : Set ℝ) (δ : ℝ) : Set ℂ := ⋃ x ∈ K, Metric.ball (x : ℂ) (3 * δ)

private lemma isOpen_patchNhd (K : Set ℝ) (δ : ℝ) : IsOpen (patchNhd K δ) :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

private lemma closedBall_subset_patchNhd {K : Set ℝ} {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ K) :
    Metric.closedBall (x : ℂ) (2 * δ) ⊆ patchNhd K δ := fun _ hz =>
  Set.mem_biUnion hx (Metric.closedBall_subset_ball (by linarith) hz)

/-- Boost data on a physical patch around a compact energy set `K ⊆ I₀` and momenta `ball2 rP₁`. -/
private structure BoostPatch (m r₁ : ℝ) (I₀ : Set ℝ) (rP₀ : ℝ) (K : Set ℝ) (rP₁ δ : ℝ) : Prop where
  hm : 0 < m
  hr₁ : 0 < r₁
  hδ : 0 < δ
  hI : IsOpen I₀
  hKc : IsCompact K
  hKI : K ⊆ I₀
  hrP : rP₁ ≤ rP₀
  hpos : ∀ E ∈ I₀, 0 < E
  hphys : ∀ E ∈ I₀, ∀ P ∈ ball2 rP₀, 4 * m ^ 2 < E ^ 2 - normSq2 P
  hmeas : ∀ θ : ℝ, Measurable (fun p : ℂ × Vec2 => complexBoostKUp m p.1 p.2 (θ : ℂ))
  hhol : ∀ P ∈ ball2 rP₁, ∀ θ : ℝ,
    DifferentiableOn ℂ (fun z => (complexBoostKUp m z P (θ : ℂ)).1) (patchNhd K δ) ∧
    DifferentiableOn ℂ (fun z => (complexBoostKUp m z P (θ : ℂ)).2) (patchNhd K δ)
  hbd : ∀ z ∈ patchNhd K δ, ∀ P ∈ ball2 rP₁, ∀ θ : ℝ, cnorm2 (complexBoostKUp m z P (θ : ℂ)) ≤ r₁
  hagree : ∀ z ∈ patchNhd K δ, 0 < z.im → ∀ P ∈ ball2 rP₁, ∀ θ : ℝ,
    complexBoostK m z P (θ : ℂ) = complexBoostKUp m z P (θ : ℂ)

/-- Normalized monomial in a relative momentum. -/
private noncomputable def normMono (r : ℝ) (i j : ℕ) (k : CVec2) : ℂ := (k.1 / (r : ℂ)) ^ i * (k.2 / (r : ℂ)) ^ j

private lemma norm_normMono_le {r : ℝ} (hr : 0 < r) (i j : ℕ) {k : CVec2} (hk : cnorm2 k ≤ r) :
    ‖normMono r i j k‖ ≤ 1 := by
  have h1 : ‖k.1‖ ≤ r := by
    refine le_trans (Real.le_sqrt_of_sq_le ?_) hk
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h2 : ‖k.2‖ ≤ r := by
    refine le_trans (Real.le_sqrt_of_sq_le ?_) hk
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hdiv : ∀ w : ℂ, ‖w‖ ≤ r → ‖w / (r : ℂ)‖ ≤ 1 := fun w hw => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_one hr]; exact hw
  unfold normMono
  rw [norm_mul, norm_pow, norm_pow]
  exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) (hdiv _ h1))
    (pow_le_one₀ (norm_nonneg _) (hdiv _ h2)) (by positivity) zero_le_one).trans_eq (one_mul 1)

private lemma measurable_normMono (r : ℝ) (i j : ℕ) : Measurable (normMono r i j) := by
  unfold normMono; fun_prop

namespace BoostPatch

variable {m r₁ : ℝ} {I₀ : Set ℝ} {rP₀ : ℝ} {K : Set ℝ} {rP₁ δ : ℝ}

private lemma ball_sub (h : BoostPatch m r₁ I₀ rP₀ K rP₁ δ) {P : Vec2} (hP : P ∈ ball2 rP₁) :
    P ∈ ball2 rP₀ := lt_of_lt_of_le hP h.hrP

private lemma mono_holo (h : BoostPatch m r₁ I₀ rP₀ K rP₁ δ) {P : Vec2} (hP : P ∈ ball2 rP₁) (θ : ℝ)
    (i j : ℕ) :
    DifferentiableOn ℂ (fun z => normMono r₁ i j (complexBoostKUp m z P (θ : ℂ))) (patchNhd K δ) ∧
      ∀ z ∈ patchNhd K δ, ‖normMono r₁ i j (complexBoostKUp m z P (θ : ℂ))‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := h.hhol P hP θ
  exact ⟨((h1.div_const _).pow i).mul ((h2.div_const _).pow j),
    fun z hz => norm_normMono_le h.hr₁ i j (h.hbd z hz P hP θ)⟩

private lemma real_eq (h : BoostPatch m r₁ I₀ rP₀ K rP₁ δ) {P : Vec2} (hP : P ∈ ball2 rP₁) (θ : ℝ) {u : ℝ}
    (hu : u ∈ I₀) :
    complexBoostKUp m (u : ℂ) P (θ : ℂ) = ofRealVec2 (boostK m u P (angVec θ)) :=
  complexBoostKUp_real (h.hphys u hu P (h.ball_sub hP)) θ

private lemma real_mono_bounds (h : BoostPatch m r₁ I₀ rP₀ K rP₁ δ) {P : Vec2} (hP : P ∈ ball2 rP₁)
    (θ : ℝ) (i j : ℕ) {u : ℝ} (hu : u ∈ K) :
    ContDiffAt ℝ ∞ (fun t : ℝ => normMono r₁ i j (ofRealVec2 (boostK m t P (angVec θ)))) u ∧
      ∀ k : ℕ, ‖iteratedDeriv k
        (fun t : ℝ => normMono r₁ i j (ofRealVec2 (boostK m t P (angVec θ)))) u‖ ≤
          (k.factorial : ℝ) / (2 * δ) ^ k := by
  obtain ⟨h1, h2⟩ := h.mono_holo hP θ i j
  obtain ⟨h3, h4⟩ := holo_restrict_real (isOpen_patchNhd K δ) h1 h2
    (by linarith [h.hδ] : 0 < 2 * δ) (closedBall_subset_patchNhd h.hδ hu)
  have hev : (fun t : ℝ => normMono r₁ i j (ofRealVec2 (boostK m t P (angVec θ)))) =ᶠ[nhds u]
      fun t : ℝ => normMono r₁ i j (complexBoostKUp m (t : ℂ) P (θ : ℂ)) := by
    filter_upwards [h.hI.mem_nhds (h.hKI hu)] with t ht
    rw [h.real_eq hP θ ht]
  exact ⟨h3.congr_of_eventuallyEq hev, fun k => by rw [hev.iteratedDeriv_eq k]; exact h4 k⟩

end BoostPatch

/-- Parameters of a one-particle packet profile: Taylor degrees, total momentum, and angle. -/
private abbrev PacketParam := (ℕ × ℕ) × (Vec2 × ℝ)

/-- Packet profile: a smooth amplitude in `(u, P, n)` times a normalized momentum monomial. -/
private noncomputable def packetProfile (m r₁ : ℝ) (Φ : ℝ × (Vec2 × Vec2) → ℝ) : ℝ → PacketParam → ℂ :=
  fun u y => ((Φ (u, (y.2.1, angVec y.2.2)) : ℝ) : ℂ) *
    normMono r₁ y.1.1 y.1.2 (ofRealVec2 (boostK m u y.2.1 (angVec y.2.2)))

private lemma measurable_boostK_angVec (m : ℝ) :
    Measurable fun p : ℝ × (Vec2 × ℝ) => boostK m p.1 p.2.1 (angVec p.2.2) := by
  have hW : Measurable fun p : ℝ × (Vec2 × ℝ) => boostW p.1 p.2.1 := by
    unfold boostW normSq2 dot2; fun_prop
  have hang : Measurable fun p : ℝ × (Vec2 × ℝ) => angVec p.2.2 :=
    contDiff_angVec.continuous.measurable.comp (measurable_snd.comp measurable_snd)
  have hd : Measurable fun p : ℝ × (Vec2 × ℝ) => dot2 p.2.1 (angVec p.2.2) := by
    unfold dot2; fun_prop
  have hrad : Measurable fun p : ℝ × (Vec2 × ℝ) =>
      Real.sqrt (boostW p.1 p.2.1 ^ 2 / 4 - m ^ 2) :=
    (((hW.pow_const 2).div_const 4).sub_const _).sqrt
  have hco := hd.div (hW.mul (measurable_fst.add hW))
  have hP : Measurable fun p : ℝ × (Vec2 × ℝ) => p.2.1 := measurable_fst.comp measurable_snd
  exact (hrad.mul (hang.fst.add (hco.mul hP.fst))).prodMk
    (hrad.mul (hang.snd.add (hco.mul hP.snd)))

private lemma packetProfile_smooth {m r₁ : ℝ} {I₀ : Set ℝ} {rP₀ : ℝ} {K : Set ℝ} {rP₁ δ : ℝ}
    (h : BoostPatch m r₁ I₀ rP₀ K rP₁ δ) {Φ : ℝ × (Vec2 × Vec2) → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {KP : Set Vec2} (hKP : IsCompact KP) (hKPs : KP ⊆ ball2 rP₁)
    (hs : ∀ u P n, Φ (u, (P, n)) ≠ 0 → u ∈ K ∧ P ∈ KP) :
    SmoothProfile (packetProfile m r₁ Φ) := by
  have hΦc : ContDiff ℝ ∞ fun q : ℝ × (Vec2 × Vec2) => ((Φ q : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hΦ
  -- The amplitude vanishes near every energy outside `K` and for every momentum outside `KP`.
  have hzero : ∀ (y : PacketParam) (u : ℝ), ¬ (u ∈ K ∧ y.2.1 ∈ KP) →
      (fun t => packetProfile m r₁ Φ t y) =ᶠ[nhds u] fun _ => 0 := by
    intro y u hu
    by_cases hP : y.2.1 ∈ KP
    · have huK : u ∈ Kᶜ := fun hmem => hu ⟨hmem, hP⟩
      filter_upwards [h.hKc.isClosed.isOpen_compl.mem_nhds huK] with t ht
      have : Φ (t, (y.2.1, angVec y.2.2)) = 0 := by
        by_contra hne; exact ht (hs _ _ _ hne).1
      simp [packetProfile, this]
    · refine Eventually.of_forall fun t => ?_
      have : Φ (t, (y.2.1, angVec y.2.2)) = 0 := by
        by_contra hne; exact hP (hs _ _ _ hne).2
      simp [packetProfile, this]
  have hamp : ∀ y : PacketParam, ContDiff ℝ ∞
      fun t : ℝ => ((Φ (t, (y.2.1, angVec y.2.2)) : ℝ) : ℂ) := fun y =>
    hΦc.comp (contDiff_id.prodMk contDiff_const)
  -- Uniform bounds for the amplitude derivatives by compactness.
  have hbdΦ : ∀ k : ℕ, ∃ C : ℝ, ∀ u ∈ K, ∀ P ∈ KP, ∀ θ : ℝ,
      ‖iteratedDeriv k (fun t : ℝ => ((Φ (t, (P, angVec θ)) : ℝ) : ℂ)) u‖ ≤ C := by
    intro k
    have hcont := continuous_iteratedDeriv_param k _ hΦc
    have hcomp : IsCompact (K ×ˢ (KP ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))) :=
      h.hKc.prod (hKP.prod (isCompact_Icc.prod isCompact_Icc))
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨C, fun u hu P hP θ => hC (u, (P, angVec θ)) ⟨hu, hP, ?_⟩⟩
    exact ⟨⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩, ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩⟩
  refine ⟨?_, fun y => ?_, fun k => ?_⟩
  · -- Joint measurability, one Taylor degree at a time.
    have h1 : Measurable fun p : (ℕ × ℕ) × (ℝ × (Vec2 × ℝ)) =>
        packetProfile m r₁ Φ p.2.1 (p.1, p.2.2) := by
      refine measurable_from_prod_countable_right fun ij => ?_
      refine Measurable.mul ?_ ?_
      · refine hΦc.continuous.measurable.comp ?_
        exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          (contDiff_angVec.continuous.measurable.comp (measurable_snd.comp measurable_snd)))
      · have hb := measurable_boostK_angVec m
        have hb' : Measurable fun p : ℝ × (Vec2 × ℝ) =>
            ofRealVec2 (boostK m p.1 p.2.1 (angVec p.2.2)) := by
          unfold ofRealVec2
          exact (Complex.continuous_ofReal.measurable.comp hb.fst).prodMk
            (Complex.continuous_ofReal.measurable.comp hb.snd)
        exact (measurable_normMono r₁ ij.1 ij.2).comp hb'
    have h2 : Measurable fun p : ℝ × PacketParam => (p.2.1, (p.1, p.2.2)) := by fun_prop
    exact h1.comp h2
  · rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ K ∧ y.2.1 ∈ KP
    · exact (hamp y).contDiffAt.mul
        (h.real_mono_bounds (hKPs hu.2) y.2.2 y.1.1 y.1.2 hu.1).1
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (hzero y u hu)
  · choose F hF using hbdΦ
    refine ⟨max 0 (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * F i *
      (((k - i).factorial : ℝ) / (2 * δ) ^ (k - i))), fun u y => ?_⟩
    by_cases hu : u ∈ K ∧ y.2.1 ∈ KP
    · obtain ⟨h3, h4⟩ := h.real_mono_bounds (hKPs hu.2) y.2.2 y.1.1 y.1.2 hu.1
      refine le_trans ?_ (le_max_right _ _)
      exact norm_iteratedDeriv_mul_le_sum (G := fun i => (i.factorial : ℝ) / (2 * δ) ^ i)
        (hamp y).contDiffAt h3 (fun i => hF i u hu.1 _ hu.2 _) h4
    · rw [(hzero y u hu).iteratedDeriv_eq k]
      simp

end

section

/-! #### Upper boundary values of the tested amplitude at fixed angles -/

/-- Holomorphic momentum monomial at fixed total momentum and angles. -/
private noncomputable def angMono (m r₁ : ℝ) (α : TaylorIdx) (P : Vec2) (θ₁ θ₂ : ℝ) (z : ℂ) : ℂ :=
  normMono r₁ α.1 α.2.1 (complexBoostKUp m z P (θ₁ : ℂ)) *
    normMono r₁ α.2.2.1 α.2.2.2 (complexBoostKUp m z P (θ₂ : ℂ))

/-- Energy test at fixed angles and height `ε`. -/
private noncomputable def angTest (m r₁ : ℝ) (h : ℝ → Vec2 → ℂ) (θ₁ θ₂ ε : ℝ) : ℝ → SpecParam → ℂ :=
  fun E y => h E y.2.2 * angMono m r₁ y.1 y.2.2 θ₁ θ₂ (SpecData.cE ε E)

/-- Energy derivative of `angTest`. -/
private noncomputable def angTest₁ (m r₁ : ℝ) (h : ℝ → Vec2 → ℂ) (θ₁ θ₂ ε : ℝ) : ℝ → SpecParam → ℂ :=
  fun E y => profileDeriv h E y.2.2 * angMono m r₁ y.1 y.2.2 θ₁ θ₂ (SpecData.cE ε E) +
    h E y.2.2 * deriv (angMono m r₁ y.1 y.2.2 θ₁ θ₂) (SpecData.cE ε E)

namespace BoostPatch

variable {m r₁ : ℝ} {I₀ : Set ℝ} {rP₀ : ℝ} {K : Set ℝ} {rP₁ δ : ℝ}

private lemma angMono_holo (h : BoostPatch m r₁ I₀ rP₀ K rP₁ δ) (α : TaylorIdx) {P : Vec2}
    (hP : P ∈ ball2 rP₁) (θ₁ θ₂ : ℝ) :
    DifferentiableOn ℂ (angMono m r₁ α P θ₁ θ₂) (patchNhd K δ) ∧
      ∀ z ∈ patchNhd K δ, ‖angMono m r₁ α P θ₁ θ₂ z‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := h.mono_holo hP θ₁ α.1 α.2.1
  obtain ⟨h3, h4⟩ := h.mono_holo hP θ₂ α.2.2.1 α.2.2.2
  refine ⟨h1.mul h3, fun z hz => ?_⟩
  unfold angMono
  rw [norm_mul]
  exact (mul_le_mul (h2 z hz) (h4 z hz) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma measurable_angMono (h : BoostPatch m r₁ I₀ rP₀ K rP₁ δ) (α : TaylorIdx) (θ₁ θ₂ : ℝ) :
    Measurable fun p : ℂ × Vec2 => angMono m r₁ α p.2 θ₁ θ₂ p.1 := by
  have h1 : Measurable fun p : ℂ × Vec2 =>
      normMono r₁ α.1 α.2.1 (complexBoostKUp m p.1 p.2 (θ₁ : ℂ)) :=
    (measurable_normMono r₁ α.1 α.2.1).comp (h.hmeas θ₁)
  have h2 : Measurable fun p : ℂ × Vec2 =>
      normMono r₁ α.2.2.1 α.2.2.2 (complexBoostKUp m p.1 p.2 (θ₂ : ℂ)) :=
    (measurable_normMono r₁ α.2.2.1 α.2.2.2).comp (h.hmeas θ₂)
  exact h1.mul h2

private lemma measurable_angMono_comp (h : BoostPatch m r₁ I₀ rP₀ K rP₁ δ) (α : TaylorIdx) (θ₁ θ₂ : ℝ)
    {Z : Type*} [MeasurableSpace Z] {f : Z → ℂ} {g : Z → Vec2} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => angMono m r₁ α (g x) θ₁ θ₂ (f x) := by
  have h1 := (h.measurable_angMono α θ₁ θ₂).comp (hf.prodMk hg)
  simp only [Function.comp_def] at h1
  exact h1

private lemma closedBall_sub (h : BoostPatch m r₁ I₀ rP₀ K rP₁ δ) {E : ℝ} (hE : E ∈ K) {z : ℂ}
    (hz : z ∈ Metric.closedBall (E : ℂ) δ) : Metric.closedBall z δ ⊆ patchNhd K δ := by
  refine subset_trans ?_ (closedBall_subset_patchNhd h.hδ hE)
  refine Metric.closedBall_subset_closedBall' ?_
  rw [Metric.mem_closedBall] at hz
  linarith

private lemma cE_mem_closedBall {E ε : ℝ} (hε : |ε| ≤ δ) :
    SpecData.cE ε E ∈ Metric.closedBall (E : ℂ) δ := by
  rw [Metric.mem_closedBall, Complex.dist_eq]
  have : SpecData.cE ε E - (E : ℂ) = (ε : ℂ) * Complex.I := by unfold SpecData.cE; ring
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact hε

/-- Cauchy bounds for the holomorphic monomials near the energy set. -/
private lemma angMono_bounds (h : BoostPatch m r₁ I₀ rP₀ K rP₁ δ) (α : TaylorIdx) {P : Vec2}
    (hP : P ∈ ball2 rP₁) (θ₁ θ₂ : ℝ) {E : ℝ} (hE : E ∈ K) {z : ℂ}
    (hz : z ∈ Metric.closedBall (E : ℂ) δ) :
    AnalyticAt ℂ (angMono m r₁ α P θ₁ θ₂) z ∧ ‖angMono m r₁ α P θ₁ θ₂ z‖ ≤ 1 ∧
      ‖deriv (angMono m r₁ α P θ₁ θ₂) z‖ ≤ 1 / δ ∧
      ‖deriv (deriv (angMono m r₁ α P θ₁ θ₂)) z‖ ≤ 2 / δ ^ 2 := by
  obtain ⟨h1, h2⟩ := h.angMono_holo α hP θ₁ θ₂
  have hsub := h.closedBall_sub hE hz
  have hzU : z ∈ patchNhd K δ := hsub (Metric.mem_closedBall_self h.hδ.le)
  have hC : ∀ w ∈ Metric.sphere z δ, ‖angMono m r₁ α P θ₁ θ₂ w‖ ≤ 1 := fun w hw =>
    h2 w (hsub (Metric.sphere_subset_closedBall hw))
  have hd := h1.diffContOnCl_ball hsub
  have b1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 h.hδ hd hC
  have b2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 h.hδ hd hC
  refine ⟨h1.analyticAt ((isOpen_patchNhd K δ).mem_nhds hzU), h2 z hzU, ?_, ?_⟩
  · rw [iteratedDeriv_one] at b1
    simpa using b1
  · have e2 : iteratedDeriv 2 (angMono m r₁ α P θ₁ θ₂) =
        deriv (deriv (angMono m r₁ α P θ₁ θ₂)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [e2] at b2
    simpa using b2

/-- Lipschitz bounds in the height for the holomorphic monomials and their derivatives. -/
private lemma angMono_sub_le (h : BoostPatch m r₁ I₀ rP₀ K rP₁ δ) (α : TaylorIdx) {P : Vec2}
    (hP : P ∈ ball2 rP₁) (θ₁ θ₂ : ℝ) {E ε : ℝ} (hE : E ∈ K) (hε : |ε| ≤ δ) :
    ‖angMono m r₁ α P θ₁ θ₂ (SpecData.cE ε E) - angMono m r₁ α P θ₁ θ₂ (SpecData.cE 0 E)‖ ≤
        1 / δ * |ε| ∧
      ‖deriv (angMono m r₁ α P θ₁ θ₂) (SpecData.cE ε E) -
        deriv (angMono m r₁ α P θ₁ θ₂) (SpecData.cE 0 E)‖ ≤ 2 / δ ^ 2 * |ε| := by
  have h0 : |(0 : ℝ)| ≤ δ := by simpa using h.hδ.le
  have hn : ‖SpecData.cE ε E - SpecData.cE 0 E‖ = |ε| := by
    have : SpecData.cE ε E - SpecData.cE 0 E = (ε : ℂ) * Complex.I := by
      unfold SpecData.cE; push_cast; ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hb := fun z hz => h.angMono_bounds α hP θ₁ θ₂ hE (z := z) hz
  constructor
  · have := (convex_closedBall (E : ℂ) δ).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (fun z hz => (hb z hz).1.differentiableAt) (fun z hz => (hb z hz).2.2.1)
      (cE_mem_closedBall h0) (cE_mem_closedBall hε)
    rwa [hn] at this
  · have := (convex_closedBall (E : ℂ) δ).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (fun z hz => (hb z hz).1.deriv.differentiableAt) (fun z hz => (hb z hz).2.2.2)
      (cE_mem_closedBall h0) (cE_mem_closedBall hε)
    rwa [hn] at this

variable {h : ℝ → Vec2 → ℂ} {KP : Set Vec2}

/-- Vanishing of a profile and its energy derivative off its support box. -/
private lemma profile_off (hp : BoostPatch m r₁ I₀ rP₀ K rP₁ δ) (hh : SmoothProfile h)
    (hs : ∀ E P, h E P ≠ 0 → E ∈ K ∧ P ∈ KP) {E : ℝ} {P : Vec2} (hEP : ¬ (E ∈ K ∧ P ∈ KP)) :
    (fun t => h t P) =ᶠ[nhds E] (fun _ => 0) ∧ profileDeriv h E P = 0 := by
  have hev : (fun t => h t P) =ᶠ[nhds E] fun _ => 0 := by
    by_cases hP : P ∈ KP
    · have hE : E ∈ Kᶜ := fun hmem => hEP ⟨hmem, hP⟩
      filter_upwards [hp.hKc.isClosed.isOpen_compl.mem_nhds hE] with t ht
      by_contra hne; exact ht (hs t P hne).1
    · exact Eventually.of_forall fun t => by by_contra hne; exact hP (hs t P hne).2
  exact ⟨hev, (hh.hasDerivAt P E).unique ((hasDerivAt_const E (0 : ℂ)).congr_of_eventuallyEq hev)⟩

/-- The fixed-angle test is an energy test at every small height. -/
private lemma energyTest_ang (hp : BoostPatch m r₁ I₀ rP₀ K rP₁ δ) (hh : SmoothProfile h)
    (hKP : KP ⊆ ball2 rP₁) (hs : ∀ E P, h E P ≠ 0 → E ∈ K ∧ P ∈ KP) {a b : ℝ}
    (hKab : K ⊆ Set.Icc a b) (θ₁ θ₂ : ℝ) {ε : ℝ} (hε : |ε| ≤ δ) :
    EnergyTest a b (angTest m r₁ h θ₁ θ₂ ε) (angTest₁ m r₁ h θ₁ θ₂ ε) := by
  have hoff := fun (E : ℝ) (P : Vec2) (hEP : ¬ (E ∈ K ∧ P ∈ KP)) => hp.profile_off hh hs hEP
  have hinner : ∀ E : ℝ, HasDerivAt (fun t : ℝ => SpecData.cE ε t) 1 E := fun E => by
    unfold SpecData.cE
    simpa using (Complex.ofRealCLM.hasDerivAt (x := E)).add_const ((ε : ℂ) * Complex.I)
  have hd : ∀ (y : SpecParam) (E : ℝ),
      HasDerivAt (fun t => angTest m r₁ h θ₁ θ₂ ε t y) (angTest₁ m r₁ h θ₁ θ₂ ε E y) E := by
    intro y E
    by_cases hEP : E ∈ K ∧ y.2.2 ∈ KP
    · have hb := (hp.angMono_bounds y.1 (hKP hEP.2) θ₁ θ₂ hEP.1 (cE_mem_closedBall hε)).1
      have h1 : HasDerivAt (fun t : ℝ => angMono m r₁ y.1 y.2.2 θ₁ θ₂ (SpecData.cE ε t))
          (deriv (angMono m r₁ y.1 y.2.2 θ₁ θ₂) (SpecData.cE ε E)) E := by
        have h0 := hb.differentiableAt.hasDerivAt.comp E (hinner E)
        rw [mul_one] at h0
        exact h0
      exact (hh.hasDerivAt y.2.2 E).mul h1
    · obtain ⟨h1, h2⟩ := hoff E y.2.2 hEP
      have h3 : angTest₁ m r₁ h θ₁ θ₂ ε E y = 0 := by
        simp only [angTest₁, h2, h1.self_of_nhds, zero_mul, add_zero]
      rw [h3]
      refine (hasDerivAt_const E (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [h1] with t ht
      simp only [angTest, ht, zero_mul]
  have hmeas : Measurable (Function.uncurry (angTest m r₁ h θ₁ θ₂ ε)) := by
    refine measurable_specParam (f := Function.uncurry (angTest m r₁ h θ₁ θ₂ ε)) fun α => ?_

    have hm1 : Measurable fun p : ℝ × (ℝ × Vec2) => h p.1 p.2.2 :=
      hh.meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have hm2 : Measurable fun p : ℝ × (ℝ × Vec2) =>
        angMono m r₁ α p.2.2 θ₁ θ₂ (SpecData.cE ε p.1) :=
      hp.measurable_angMono_comp α θ₁ θ₂
        ((SpecData.continuous_cE ε).measurable.comp measurable_fst)
        (measurable_snd.comp measurable_snd)
    exact hm1.mul hm2
  obtain ⟨C, hC0, hC⟩ := hh.bound
  obtain ⟨C', hC'0, hC'⟩ := hh.deriv.bound
  refine ⟨hmeas, measurable_of_hasDerivAt_profile hmeas hd, hd, fun y => ?_, fun E y hE => ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro E
    by_cases hEP : E ∈ K ∧ y.2.2 ∈ KP
    · have hb := (hp.angMono_bounds y.1 (hKP hEP.2) θ₁ θ₂ hEP.1 (cE_mem_closedBall hε)).1
      have hcE : ContinuousAt (SpecData.cE ε) E := (SpecData.continuous_cE ε).continuousAt
      exact ((hh.deriv.continuous y.2.2).continuousAt.mul
        (ContinuousAt.comp (f := SpecData.cE ε) hb.continuousAt hcE)).add
          ((hh.continuous y.2.2).continuousAt.mul
            (ContinuousAt.comp (f := SpecData.cE ε) hb.deriv.continuousAt hcE))
    · refine (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq ?_
      have hopen : ∀ᶠ t in nhds E, ¬ (t ∈ K ∧ y.2.2 ∈ KP) := by
        by_cases hP : y.2.2 ∈ KP
        · have hE : E ∈ Kᶜ := fun hmem => hEP ⟨hmem, hP⟩
          filter_upwards [hp.hKc.isClosed.isOpen_compl.mem_nhds hE] with t ht using fun hc => ht hc.1
        · exact Eventually.of_forall fun t hc => hP hc.2
      filter_upwards [hopen] with t ht
      obtain ⟨h1, h2⟩ := hoff t y.2.2 ht
      simp only [angTest₁, h2, h1.self_of_nhds, zero_mul, add_zero]
  · have : h E y.2.2 = 0 := by
      by_contra hne; exact hE (hKab (hs _ _ hne).1)
    simp only [angTest, this, zero_mul]
  · have hδ := hp.hδ
    refine ⟨C + (C' + C * (1 / δ)), by positivity, fun E y => ?_⟩
    by_cases hEP : E ∈ K ∧ y.2.2 ∈ KP
    · obtain ⟨-, b0, b1, -⟩ :=
        hp.angMono_bounds y.1 (hKP hEP.2) θ₁ θ₂ hEP.1 (cE_mem_closedBall hε)
      have f1 : ‖h E y.2.2‖ * ‖angMono m r₁ y.1 y.2.2 θ₁ θ₂ (SpecData.cE ε E)‖ ≤ C * 1 :=
        mul_le_mul (hC _ _) b0 (norm_nonneg _) hC0
      have f2 : ‖profileDeriv h E y.2.2‖ * ‖angMono m r₁ y.1 y.2.2 θ₁ θ₂ (SpecData.cE ε E)‖ ≤
          C' * 1 := mul_le_mul (hC' _ _) b0 (norm_nonneg _) hC'0
      have f3 : ‖h E y.2.2‖ * ‖deriv (angMono m r₁ y.1 y.2.2 θ₁ θ₂) (SpecData.cE ε E)‖ ≤
          C * (1 / δ) := mul_le_mul (hC _ _) b1 (norm_nonneg _) hC0
      have p1 : 0 ≤ C * (1 / δ) := by positivity
      constructor
      · unfold angTest; rw [norm_mul]; linarith
      · unfold angTest₁
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]; linarith
    · obtain ⟨h1, h2⟩ := hoff E y.2.2 hEP
      have : 0 ≤ C + (C' + C * (1 / δ)) := by positivity
      simp only [angTest, angTest₁, h2, h1.self_of_nhds, zero_mul, add_zero, norm_zero]
      exact ⟨this, this⟩

/-- Bounds and height-Lipschitz constants for the fixed-angle tests, uniform in the angles. -/
private lemma angTest_bounds (hp : BoostPatch m r₁ I₀ rP₀ K rP₁ δ) (hh : SmoothProfile h)
    (hKP : KP ⊆ ball2 rP₁) (hs : ∀ E P, h E P ≠ 0 → E ∈ K ∧ P ∈ KP) :
    ∃ C, 0 ≤ C ∧ ∀ (θ₁ θ₂ ε : ℝ), |ε| ≤ δ → ∀ E y,
      (‖angTest m r₁ h θ₁ θ₂ ε E y‖ ≤ C ∧ ‖angTest₁ m r₁ h θ₁ θ₂ ε E y‖ ≤ C) ∧
      ‖angTest m r₁ h θ₁ θ₂ ε E y - angTest m r₁ h θ₁ θ₂ 0 E y‖ ≤ C * |ε| ∧
      ‖angTest₁ m r₁ h θ₁ θ₂ ε E y - angTest₁ m r₁ h θ₁ θ₂ 0 E y‖ ≤ C * |ε| := by
  obtain ⟨C, hC0, hC⟩ := hh.bound
  obtain ⟨C', hC'0, hC'⟩ := hh.deriv.bound
  have hδ := hp.hδ
  have p1 : 0 ≤ C * (1 / δ) := by positivity
  have p2 : 0 ≤ C' * (1 / δ) := by positivity
  have p3 : 0 ≤ C * (2 / δ ^ 2) := by positivity
  refine ⟨C + (C' + C * (1 / δ)) + (C' * (1 / δ) + C * (2 / δ ^ 2)), by positivity,
    fun θ₁ θ₂ ε hε E y => ?_⟩
  by_cases hEP : E ∈ K ∧ y.2.2 ∈ KP
  · obtain ⟨-, b0, b1, -⟩ :=
      hp.angMono_bounds y.1 (hKP hEP.2) θ₁ θ₂ hEP.1 (cE_mem_closedBall hε)
    obtain ⟨d0, d1⟩ := hp.angMono_sub_le y.1 (hKP hEP.2) θ₁ θ₂ hEP.1 hε
    have f1 : ‖h E y.2.2‖ * ‖angMono m r₁ y.1 y.2.2 θ₁ θ₂ (SpecData.cE ε E)‖ ≤ C * 1 :=
      mul_le_mul (hC _ _) b0 (norm_nonneg _) hC0
    have f2 : ‖profileDeriv h E y.2.2‖ * ‖angMono m r₁ y.1 y.2.2 θ₁ θ₂ (SpecData.cE ε E)‖ ≤
        C' * 1 := mul_le_mul (hC' _ _) b0 (norm_nonneg _) hC'0
    have f3 : ‖h E y.2.2‖ * ‖deriv (angMono m r₁ y.1 y.2.2 θ₁ θ₂) (SpecData.cE ε E)‖ ≤
        C * (1 / δ) := mul_le_mul (hC _ _) b1 (norm_nonneg _) hC0
    have hε0 := abs_nonneg ε
    have g1 := mul_le_mul (hC E y.2.2) d0 (norm_nonneg _) hC0
    have g2 := mul_le_mul (hC' E y.2.2) d0 (norm_nonneg _) hC'0
    have g3 := mul_le_mul (hC E y.2.2) d1 (norm_nonneg _) hC0
    have q1 : 0 ≤ C * |ε| := by positivity
    have q2 : 0 ≤ C' * |ε| := by positivity
    have q3 : 0 ≤ C * (1 / δ) * |ε| := by positivity
    have q4 : 0 ≤ C' * (1 / δ) * |ε| := by positivity
    have q5 : 0 ≤ C * (2 / δ ^ 2) * |ε| := by positivity
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · unfold angTest; rw [norm_mul]; linarith
    · unfold angTest₁
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]; linarith
    · unfold angTest
      rw [← mul_sub, norm_mul]
      linarith
    · unfold angTest₁
      rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      linarith
  · obtain ⟨h1, h2⟩ := hp.profile_off hh hs hEP
    have hnn : 0 ≤ C + (C' + C * (1 / δ)) + (C' * (1 / δ) + C * (2 / δ ^ 2)) := by positivity
    simp only [angTest, angTest₁, h2, h1.self_of_nhds, zero_mul, add_zero, norm_zero, sub_zero]
    exact ⟨⟨hnn, hnn⟩, mul_nonneg hnn (abs_nonneg _), mul_nonneg hnn (abs_nonneg _)⟩

end BoostPatch

namespace TaylorData

variable {S : LSZDoubleSystem} (T : TaylorData S)

/-- Tested boosted amplitude at height `ε` as a density pairing. -/
private lemma boosted_eq_integral {I₀ : Set ℝ} {rP₀ : ℝ} {K : Set ℝ} {rP₁ δ : ℝ}
    (hp : BoostPatch S.m T.r₁ I₀ rP₀ K rP₁ δ) (hrP₁ : 0 < rP₁) (hrP₁T : rP₁ ≤ T.rPm)
    {hR : ℝ → Vec2 → ℝ} (hh : SmoothProfile (fun E P => ((hR E P : ℝ) : ℂ))) {KP : Set Vec2}
    (hKP : KP ⊆ ball2 rP₁) (hs : ∀ E P, hR E P ≠ 0 → E ∈ K ∧ P ∈ KP) (θ₁ θ₂ : ℝ) {E ε : ℝ}
    (hE : E ∈ K) (hε0 : 0 < ε) (hε : ε ≤ δ) (hz : SpecData.cE ε E ∈ slitDisk (2 * S.m) T.rs) :
    lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J (hR E) (SpecData.cE ε E)
        (θ₁ : ℂ) (θ₂ : ℂ) =
      ∫ y : SpecParam, angTest S.m T.r₁ (fun E P => ((hR E P : ℝ) : ℂ)) θ₁ θ₂ ε E y *
        T.spec.dens (SpecData.cE ε E) y ∂T.spec.μ := by
  set z := SpecData.cE ε E with hzdef
  have him : 0 < z.im := by rw [hzdef, SpecData.cE_im]; exact hε0
  have hzU : z ∈ patchNhd K δ := by
    refine hp.closedBall_sub hE (BoostPatch.cE_mem_closedBall (ε := ε) ?_)
      (Metric.mem_closedBall_self hp.hδ.le)
    rw [abs_of_pos hε0]; exact hε
  have hagree : ∀ P ∈ ball2 rP₁, ∀ θ : ℝ,
      complexBoostK S.m z P (θ : ℂ) = complexBoostKUp S.m z P (θ : ℂ) := fun P hP θ =>
    hp.hagree z hzU him P hP θ
  obtain ⟨C, hC0, hC⟩ := hh.bound
  have hzero : ∀ P, P ∉ ball2 rP₁ → hR E P = 0 := fun P hP => by
    by_contra hne; exact hP (hKP (hs E P hne).2)
  have hhm : Measurable (hR E) := by
    have h1 : Measurable fun P => ((hR E P : ℝ) : ℂ) := hh.meas.comp measurable_prodMk_left
    exact Complex.measurable_re.comp h1
  rw [T.hABoost z hz rP₁ T.r₁ hrP₁ hrP₁T T.hr₁.le T.hr₁_lt (θ₁ : ℂ) (θ₂ : ℂ)
    (fun P hP => by
      rw [hagree P hP θ₁, hagree P hP θ₂]
      exact ⟨hp.hbd z hzU P hP θ₁, hp.hbd z hzU P hP θ₂⟩)
    (hR E) C hC0 hhm (fun P => hC E P) (fun P hP => hzero P hP)]
  -- The momentum tests in the density pairing.
  let ψ : TaylorIdx → Vec2 → ℂ := fun α P =>
    ((hR E P : ℝ) : ℂ) * angMono S.m T.r₁ α P θ₁ θ₂ z
  have hψm : ∀ α, Measurable (ψ α) := by
    intro α

    have hm1 : Measurable fun P : Vec2 => ((hR E P : ℝ) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp hhm
    have hm2 : Measurable fun P : Vec2 => angMono S.m T.r₁ α P θ₁ θ₂ z :=
      hp.measurable_angMono_comp α θ₁ θ₂ measurable_const measurable_id
    exact hm1.mul hm2
  have hψb : ∀ α P, ‖ψ α P‖ ≤ C := by
    intro α P
    by_cases hP : P ∈ ball2 rP₁
    · simp only [ψ, norm_mul]
      exact (mul_le_mul (hC E P) ((hp.angMono_holo α hP θ₁ θ₂).2 z hzU) (norm_nonneg _) hC0).trans_eq
        (mul_one C)
    · simp [ψ, hzero P hP, hC0]
  have hψs : ∀ α P, P ∉ ball2 T.rPm → ψ α P = 0 := by
    intro α P hP
    have : P ∉ ball2 rP₁ := fun hmem => hP (lt_of_lt_of_le hmem hrP₁T)
    simp [ψ, hzero P this]
  have hmain := (T.integral_spec_dens hz hψm hψb hψs).2
  refine Eq.trans (tsum_congr fun α => ?_) hmain.symm
  have hr0 : ((T.r₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr T.hr₁.ne'
  -- Pointwise identity of the monomial weights.
  have hpt : ∀ P, ((hR E P : ℝ) : ℂ) *
      ((complexBoostK S.m z P (θ₁ : ℂ)).1 ^ α.1 * (complexBoostK S.m z P (θ₁ : ℂ)).2 ^ α.2.1 *
        (complexBoostK S.m z P (θ₂ : ℂ)).1 ^ α.2.2.1 * (complexBoostK S.m z P (θ₂ : ℂ)).2 ^ α.2.2.2) =
      ((T.r₁ ^ idxDeg α : ℝ) : ℂ) * ψ α P := by
    intro P
    by_cases hP : P ∈ ball2 rP₁
    · rw [hagree P hP θ₁, hagree P hP θ₂]
      simp only [ψ, angMono, normMono, idxDeg]
      push_cast
      simp only [div_pow, pow_add]
      field_simp
    · simp [ψ, hzero P hP]
  dsimp only
  simp only [hpt]
  rw [mul_add, mul_add, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1
  · congr 1 <;> exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
  · exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)

/-- Integral over the energy of the tested boosted amplitude at height `ε`. -/
private lemma integral_boosted_eq {I₀ : Set ℝ} {rP₀ : ℝ} {K : Set ℝ} {rP₁ δ a b M : ℝ}
    (hp : BoostPatch S.m T.r₁ I₀ rP₀ K rP₁ δ) (hrP₁ : 0 < rP₁) (hrP₁T : rP₁ ≤ T.rPm)
    (hab : a ≤ b) (hW : EnergyWindow T.spec a b δ M) (hKab : K ⊆ Set.Icc a b)
    {hR : ℝ → Vec2 → ℝ} (hh : SmoothProfile (fun E P => ((hR E P : ℝ) : ℂ))) {KP : Set Vec2}
    (hKP : KP ⊆ ball2 rP₁) (hs : ∀ E P, hR E P ≠ 0 → E ∈ K ∧ P ∈ KP) (θ₁ θ₂ : ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ δ) :
    ∫ x : ℝ, lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J (hR x)
        ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ) =
      ∫ x : ℝ × SpecParam, angTest S.m T.r₁ (fun E P => ((hR E P : ℝ) : ℂ)) θ₁ θ₂ ε x.1 x.2 *
        T.spec.kD a b ε x ∂((volume : Measure ℝ).prod T.spec.μ) := by
  have := T.spec.sfin
  have hεa : |ε| ≤ δ := by rw [abs_of_pos hε0]; exact hε
  have hs' : ∀ E P, (((hR E P : ℝ) : ℂ)) ≠ 0 → E ∈ K ∧ P ∈ KP := fun E P hne =>
    hs E P (fun h0 => hne (by rw [h0, Complex.ofReal_zero]))
  have hT := hp.energyTest_ang hh hKP hs' hKab θ₁ θ₂ hεa
  rw [integral_prod _ (hT.integrable (T.spec.integrable_kD hab hW hε0.ne' hεa)).1]
  refine integral_congr_ae (Eventually.of_forall fun E => ?_)
  dsimp only
  by_cases hE : E ∈ K
  · have hz : SpecData.cE ε E ∈ slitDisk (2 * S.m) T.rs := by
      refine ⟨T.spec.cE_mem hW (hKab hE) hεa, fun hbad => ?_⟩
      have := hbad.1
      rw [SpecData.cE_im] at this
      exact hε0.ne' this
    refine (T.boosted_eq_integral hp hrP₁ hrP₁T hh hKP hs θ₁ θ₂ hE hε0 hε hz).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [SpecData.kD, Set.indicator_of_mem (hKab hE)]
  · have h0 : hR E = fun _ => 0 := by
      funext P; by_contra hne; exact hE (hs E P hne).1
    rw [h0]
    simp [lszDoubleATestBoosted, angTest, h0]

/-- Boundary value of the energy-integrated tested amplitude, with a rate uniform in the angles. -/
private lemma exists_boundary_rate {I₀ : Set ℝ} {rP₀ : ℝ} {K : Set ℝ} {rP₁ δ a b M : ℝ}
    (hp : BoostPatch S.m T.r₁ I₀ rP₀ K rP₁ δ) (hrP₁ : 0 < rP₁) (hrP₁T : rP₁ ≤ T.rPm)
    (hab : a ≤ b) (hW : EnergyWindow T.spec a b δ M) (hKab : K ⊆ Set.Icc a b)
    {hR : ℝ → Vec2 → ℝ} (hh : SmoothProfile (fun E P => ((hR E P : ℝ) : ℂ))) {KP : Set Vec2}
    (hKP : KP ⊆ ball2 rP₁) (hs : ∀ E P, hR E P ≠ 0 → E ∈ K ∧ P ∈ KP) :
    ∃ rate : ℝ → ℝ, Tendsto rate (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ (θ₁ θ₂ ε : ℝ), 0 < ε → ε ≤ δ →
        ‖(∫ x : ℝ, lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J (hR x)
            ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ)) -
          T.spec.bdry a b 1 (angTest S.m T.r₁ (fun E P => ((hR E P : ℝ) : ℂ)) θ₁ θ₂ 0)
            (angTest₁ S.m T.r₁ (fun E P => ((hR E P : ℝ) : ℂ)) θ₁ θ₂ 0)‖ ≤ rate ε := by
  have hside : IsSide 1 (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := Or.inl ⟨rfl, rfl⟩
  have hs' : ∀ E P, (((hR E P : ℝ) : ℂ)) ≠ 0 → E ∈ K ∧ P ∈ KP := fun E P hne =>
    hs E P (fun h0 => hne (by rw [h0, Complex.ofReal_zero]))
  have h0 : |(0 : ℝ)| ≤ δ := by simpa using hp.hδ.le
  obtain ⟨C, hC0, hC⟩ := hp.angTest_bounds hh hKP hs'
  refine ⟨fun ε => C * |ε| * T.spec.kerMass a b 1 + (C * |ε| + C) * T.spec.kerRate a b δ M 1 ε,
    ?_, fun θ₁ θ₂ ε hε0 hε => ?_⟩
  · have h1 : Tendsto (fun ε : ℝ => C * |ε|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous fun ε : ℝ => C * |ε| := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (h1.mul_const (T.spec.kerMass a b 1)).add
      ((h1.add_const C).mul (T.spec.tendsto_kerRate hside a b δ M))
  · have hεa : |ε| ≤ δ := by rw [abs_of_pos hε0]; exact hε
    rw [T.integral_boosted_eq hp hrP₁ hrP₁T hab hW hKab hh hKP hs θ₁ θ₂ hε0 hε]
    exact T.spec.norm_test_kD_sub_le hside hab hW (hp.energyTest_ang hh hKP hs' hKab θ₁ θ₂ h0)
      (hp.energyTest_ang hh hKP hs' hKab θ₁ θ₂ hεa) hC0 (mul_nonneg hC0 (abs_nonneg _))
      (fun E y => (hC θ₁ θ₂ 0 h0 E y).1) (fun E y => (hC θ₁ θ₂ ε hεa E y).2) hε0.ne' hεa

private lemma tendsto_of_rate {F : ℝ → ℂ} {L : ℂ} {rate : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hr : Tendsto rate (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hF : ∀ ε, 0 < ε → ε ≤ δ → ‖F ε - L‖ ≤ rate ε) :
    Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hr
  filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε using hF ε hε.1 hε.2

end TaylorData

end

section

/-! #### Uniform analyticity window and boost data around compact supports -/

/-- A compact subset of an open momentum disk lies in a strictly smaller disk. -/
private lemma exists_smaller_ball2 {r : ℝ} (hr : 0 < r) {KP : Set Vec2} (hK : IsCompact KP)
    (hsub : KP ⊆ ball2 r) : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < r ∧ KP ⊆ ball2 r₁ := by
  rcases KP.eq_empty_or_nonempty with rfl | hne
  · exact ⟨r / 2, half_pos hr, half_lt_self hr, Set.empty_subset _⟩
  · obtain ⟨P₀, hP₀, hmax⟩ := hK.exists_isMaxOn hne continuous_norm2.continuousOn
    have hlt : norm2 P₀ < r := hsub hP₀
    have hnn : 0 ≤ norm2 P₀ := Real.sqrt_nonneg _
    refine ⟨(norm2 P₀ + r) / 2, by linarith, by linarith, fun P hP => ?_⟩
    have hle : norm2 P ≤ norm2 P₀ := hmax hP
    change norm2 P < _
    linarith

/-- Uniform analyticity window for `S`: around any compact energy and momentum supports in a
physical patch there are boost data and an energy window for the Taylor-expanded densities. -/
private lemma exists_window (S : LSZDoubleSystem) (T : TaylorData S) :
    ∃ eps_eff : ℝ, 0 < eps_eff ∧ ∀ (I₀ : Set ℝ) (rP₀ : ℝ), rP₀ ≤ T.rPm →
      IsPhysicalPatch S.m eps_eff I₀ rP₀ →
      ∀ (K : Set ℝ) (KP : Set Vec2), IsCompact K → K ⊆ I₀ → IsCompact KP → KP ⊆ ball2 rP₀ →
        ∃ (K' : Set ℝ) (rP₁ δ a b M : ℝ), K ⊆ K' ∧ 0 < rP₁ ∧ rP₁ ≤ T.rPm ∧ KP ⊆ ball2 rP₁ ∧
          BoostPatch S.m T.r₁ I₀ rP₀ K' rP₁ δ ∧ a ≤ b ∧ K' ⊆ Set.Icc a b ∧
          EnergyWindow T.spec a b δ M := by
  obtain ⟨eps_max, heps_max, -, -, hk_up_meas, -, hk_patch⟩ :=
    sec6_complexBoost_slit_and_upper_branch S.m T.r₁ 1 S.hm_pos T.hr₁ zero_lt_one
  refine ⟨min T.rs eps_max, lt_min T.hrs heps_max, fun I₀ rP₀ hrP₀ hpatch K KP hK hKI hKP hKPs => ?_⟩
  obtain ⟨hI, ⟨E₀, hE₀⟩, hIoo, hrP₀pos, hphys⟩ := hpatch
  have hm := S.hm_pos
  have hpos : ∀ E ∈ I₀, 0 < E := fun E hE => by linarith [(hIoo hE).1]
  obtain ⟨rP₁, hrP₁, hrP₁lt, hKP₁⟩ := exists_smaller_ball2 hrP₀pos hKP hKPs
  have hK' : IsCompact (insert E₀ K) := hK.insert E₀
  have hK'I : insert E₀ K ⊆ I₀ := Set.insert_subset hE₀ hKI
  have hne : (insert E₀ K).Nonempty := Set.insert_nonempty _ _
  have hpatch_max : IsPhysicalPatch S.m eps_max I₀ rP₀ :=
    ⟨hI, ⟨E₀, hE₀⟩, hIoo.trans (Set.Ioo_subset_Ioo_right (by linarith [min_le_right T.rs eps_max])),
      hrP₀pos, hphys⟩
  obtain ⟨r_z, hr_z, -, hz_holo, -, hz_bd, hz_agree⟩ :=
    hk_patch I₀ rP₀ hpatch_max (insert E₀ K) hK' hK'I rP₁ hrP₁ hrP₁lt
  obtain ⟨a, haK, ha⟩ := hK'.exists_isLeast hne
  obtain ⟨b, hbK, hb⟩ := hK'.exists_isGreatest hne
  have ha2 := (hIoo (hK'I haK)).1
  have hb2 := (hIoo (hK'I hbK)).2
  have hrs_le : min T.rs eps_max ≤ T.rs := min_le_left _ _
  have hab : a ≤ b := ha hbK
  have hgap : 0 < 2 * S.m + T.rs - b := by linarith
  let δ : ℝ := min 1 (min (r_z / 3) ((2 * S.m + T.rs - b) / 4))
  have hδ : 0 < δ := lt_min one_pos (lt_min (by linarith) (by linarith))
  have hδz : 3 * δ ≤ r_z := by
    have : δ ≤ r_z / 3 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδg : δ ≤ (2 * S.m + T.rs - b) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hsubU : patchNhd (insert E₀ K) δ ⊆ ⋃ x ∈ insert E₀ K, Metric.ball (x : ℂ) r_z :=
    Set.iUnion₂_mono fun x _ => Metric.ball_subset_ball hδz
  have hstrip : ∀ θ : ℝ, (θ : ℂ) ∈ complexStrip 1 := fun θ => by
    change |(θ : ℂ).im| < 1; simp
  refine ⟨insert E₀ K, rP₁, δ, a, b, b, Set.subset_insert _ _, hrP₁, hrP₁lt.le.trans hrP₀, hKP₁, ?_,
    hab, fun x hx => ⟨ha hx, hb hx⟩, ?_⟩
  · exact
      { hm := hm
        hr₁ := T.hr₁
        hδ := hδ
        hI := hI
        hKc := hK'
        hKI := hK'I
        hrP := hrP₁lt.le
        hpos := hpos
        hphys := hphys
        hmeas := fun θ => hk_up_meas (θ : ℂ)
        hhol := fun P hP θ => ⟨(hz_holo P hP (θ : ℂ) (hstrip θ)).1.mono hsubU,
          (hz_holo P hP (θ : ℂ) (hstrip θ)).2.mono hsubU⟩
        hbd := fun z hz P hP θ => hz_bd z (hsubU hz) P hP (θ : ℂ) (hstrip θ)
        hagree := fun z hz him P hP θ => hz_agree z (hsubU hz) P hP (θ : ℂ) (hstrip θ) him }
  · refine ⟨hδ, min_le_left _ _, fun E hE => ?_, fun E hE => ⟨by linarith [hE.1], hE.2⟩⟩
    change Metric.closedBall (E : ℂ) (2 * δ) ⊆ Metric.ball ((2 * S.m : ℝ) : ℂ) T.rs
    refine Metric.closedBall_subset_ball' ?_
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg
      (by linarith [hE.1])]
    linarith [hE.2]

end

section

/-! #### Product packets in rest-frame coordinates and angular separation -/

private lemma boostJacN_pos {m u : ℝ} {P n : Vec2} (hm : 0 < m) (hu : 0 < u)
    (hphys : 4 * m ^ 2 < u ^ 2 - normSq2 P) (hn : onUnitCircle n) : 0 < boostJacN m u P n := by
  obtain ⟨θ, -, rfl⟩ := exists_angVec hn
  obtain ⟨-, -, h3⟩ := sec6_boost_inverse_and_jacobian m u P θ hm hu hphys
  have h4 := h3.2
  dsimp only at h4
  rw [h3.1] at h4
  exact h4

private lemma pairEnergy_boostK {m u : ℝ} {P : Vec2} (hm : 0 < m) (hu : 0 < u)
    (hphys : 4 * m ^ 2 < u ^ 2 - normSq2 P) (θ : ℝ) :
    pairEnergy m P (boostK m u P (angVec θ)) = u ∧
      invBoostDir m P (boostK m u P (angVec θ)) = angVec θ := by
  obtain ⟨h1, h2, -⟩ := sec6_boost_inverse_and_jacobian m u P θ hm hu hphys
  exact ⟨h1, h2⟩

/-- Smoothness of the rest-frame direction at physical momenta. -/
private lemma contDiffAt_invBoostDir {m : ℝ} (hm : 0 < m) {q : Vec2 × Vec2}
    (hu : 0 < pairEnergy m q.1 q.2)
    (hphys : 4 * m ^ 2 < pairEnergy m q.1 q.2 ^ 2 - normSq2 q.1) :
    ContDiffAt ℝ ∞ (fun q : Vec2 × Vec2 => invBoostDir m q.1 q.2) q := by
  have hE : ContDiffAt ℝ ∞ (fun q : Vec2 × Vec2 => pairEnergy m q.1 q.2) q :=
    (contDiff_pairEnergy hm).contDiffAt
  have hreg : (pairEnergy m q.1 q.2, q.1, q.2) ∈ physRegion m := ⟨hu, hphys⟩
  have hin : ContDiffAt ℝ ∞ (fun q : Vec2 × Vec2 => (pairEnergy m q.1 q.2, q.1, q.2)) q :=
    hE.prodMk (contDiff_fst.contDiffAt.prodMk contDiff_snd.contDiffAt)
  have hW : ContDiffAt ℝ ∞ (fun q : Vec2 × Vec2 => boostW (pairEnergy m q.1 q.2) q.1) q :=
    ContDiffAt.comp (g := fun r : ℝ × Vec2 × Vec2 => boostW r.1 r.2.1)
      (f := fun q : Vec2 × Vec2 => (pairEnergy m q.1 q.2, q.1, q.2)) q (contDiffAt_boostW hreg) hin
  have hd : ContDiffAt ℝ ∞ (fun q : Vec2 × Vec2 => dot2 q.1 q.2) q :=
    ContDiffAt.comp (g := fun r : ℝ × Vec2 × Vec2 => dot2 r.2.1 r.2.2)
      (f := fun q : Vec2 × Vec2 => (pairEnergy m q.1 q.2, q.1, q.2)) q (contDiffAt_dot2 _) hin
  have hWpos : 0 < boostW (pairEnergy m q.1 q.2) q.1 := boostW_pos' hreg
  have hco : ContDiffAt ℝ ∞ (fun q : Vec2 × Vec2 => dot2 q.1 q.2 /
      (pairEnergy m q.1 q.2 * (pairEnergy m q.1 q.2 + boostW (pairEnergy m q.1 q.2) q.1))) q :=
    hd.div (hE.mul (hE.add hW)) (mul_pos hu (add_pos hu hWpos)).ne'
  have p1 : ContDiffAt ℝ ∞ (fun q : Vec2 × Vec2 => q.1.1) q :=
    (contDiff_fst.comp contDiff_fst).contDiffAt
  have p2 : ContDiffAt ℝ ∞ (fun q : Vec2 × Vec2 => q.1.2) q :=
    (contDiff_snd.comp contDiff_fst).contDiffAt
  have k1 : ContDiffAt ℝ ∞ (fun q : Vec2 × Vec2 => q.2.1) q :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have k2 : ContDiffAt ℝ ∞ (fun q : Vec2 × Vec2 => q.2.2) q :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hrel : ContDiffAt ℝ ∞ (fun q : Vec2 × Vec2 => invBoostRel m q.1 q.2) q :=
    (k1.sub (hco.mul p1)).prodMk (k2.sub (hco.mul p2))
  have hnpos : 0 < norm2 (invBoostRel m q.1 q.2) := (boostK_invBoostDir hphys hu).2.2
  have hnsq : 0 < normSq2 (invBoostRel m q.1 q.2) := Real.sqrt_pos.mp hnpos
  have hnorm : ContDiffAt ℝ ∞ (fun q : Vec2 × Vec2 => norm2 (invBoostRel m q.1 q.2)) q :=
    (contDiff_normSq2.contDiffAt.comp q hrel).sqrt hnsq.ne'
  have hinv := hnorm.inv hnpos.ne'
  exact (hinv.mul hrel.fst).prodMk (hinv.mul hrel.snd)

/-- Product packet `φ(E) χ(P) ψ(n) e^{cE} / J` expressed in momentum coordinates. -/
private noncomputable def restPacket (m c : ℝ) (φ : ℝ → ℝ) (χ ψ : Vec2 → ℝ) (q : Vec2 × Vec2) : ℝ :=
  (φ (pairEnergy m q.1 q.2) * χ q.1) *
    (ψ (invBoostDir m q.1 q.2) * Real.exp (c * pairEnergy m q.1 q.2) /
      boostJacN m (pairEnergy m q.1 q.2) q.1 (invBoostDir m q.1 q.2))

private lemma restPacket_admissible {m c : ℝ} (hm : 0 < m) {I₀ : Set ℝ} {rP₀ : ℝ}
    (hpos : ∀ E ∈ I₀, 0 < E) (hphys : ∀ E ∈ I₀, ∀ P ∈ ball2 rP₀, 4 * m ^ 2 < E ^ 2 - normSq2 P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ I₀)
    {χ ψ : Vec2 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball2 rP₀) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (restPacket m c φ χ ψ) ∧ HasCompactSupport (restPacket m c φ χ ψ) ∧
      ∀ P k, (P, k) ∈ tsupport (restPacket m c φ χ ψ) → P ∈ ball2 rP₀ ∧ pairEnergy m P k ∈ I₀ ∧
        invBoostDir m P k ∈ tsupport ψ := by
  have hEc : Continuous fun q : Vec2 × Vec2 => pairEnergy m q.1 q.2 :=
    (contDiff_pairEnergy hm).continuous
  let A : Set (Vec2 × Vec2) := {q | pairEnergy m q.1 q.2 ∈ tsupport φ ∧ q.1 ∈ tsupport χ}
  have hA : IsClosed A := ((isClosed_tsupport φ).preimage hEc).inter
    ((isClosed_tsupport χ).preimage continuous_fst)
  have hreg : ∀ q ∈ A, 0 < pairEnergy m q.1 q.2 ∧
      4 * m ^ 2 < pairEnergy m q.1 q.2 ^ 2 - normSq2 q.1 := fun q hq =>
    ⟨hpos _ (hφs hq.1), hphys _ (hφs hq.1) _ (hχs hq.2)⟩
  have hfirst : ContDiff ℝ ∞ fun q : Vec2 × Vec2 => φ (pairEnergy m q.1 q.2) * χ q.1 :=
    (hφ.comp (contDiff_pairEnergy hm)).mul (hχ.comp contDiff_fst)
  have hsuppA : ∀ q, φ (pairEnergy m q.1 q.2) * χ q.1 ≠ 0 → q ∈ A := fun q hq =>
    ⟨subset_tsupport _ (left_ne_zero_of_mul hq), subset_tsupport _ (right_ne_zero_of_mul hq)⟩
  have htsA : tsupport (fun q : Vec2 × Vec2 => φ (pairEnergy m q.1 q.2) * χ q.1) ⊆ A :=
    closure_minimal hsuppA hA
  have hdirA : ∀ q ∈ A, ContDiffAt ℝ ∞ (fun q : Vec2 × Vec2 => invBoostDir m q.1 q.2) q :=
    fun q hq => contDiffAt_invBoostDir hm (hreg q hq).1 (hreg q hq).2
  have hsmooth : ContDiff ℝ ∞ (restPacket m c φ χ ψ) := by
    refine contDiff_mul_of_tsupport hfirst fun q hq => ?_
    have hqA := htsA hq
    obtain ⟨hu, hp⟩ := hreg q hqA
    have hE : ContDiffAt ℝ ∞ (fun q : Vec2 × Vec2 => pairEnergy m q.1 q.2) q :=
      (contDiff_pairEnergy hm).contDiffAt
    have hdir := hdirA q hqA
    have hJ : ContDiffAt ℝ ∞ (fun q : Vec2 × Vec2 =>
        boostJacN m (pairEnergy m q.1 q.2) q.1 (invBoostDir m q.1 q.2)) q := by
      have hr : (pairEnergy m q.1 q.2, q.1, invBoostDir m q.1 q.2) ∈ physRegion m := ⟨hu, hp⟩
      exact (contDiffAt_boostJacN hr).comp q (hE.prodMk (contDiff_fst.contDiffAt.prodMk hdir))
    exact ((hψ.contDiffAt.comp q hdir).mul
      (Real.contDiff_exp.contDiffAt.comp q (contDiffAt_const.mul hE))).div hJ
        (boostJacN_pos hm hu hp (boostK_invBoostDir hp hu).1).ne'
  have hsupp : ∀ q, restPacket m c φ χ ψ q ≠ 0 → q ∈ A ∧ invBoostDir m q.1 q.2 ∈ tsupport ψ := by
    intro q hq
    have h1 := left_ne_zero_of_mul hq
    have h2 := right_ne_zero_of_mul hq
    refine ⟨hsuppA q h1, subset_tsupport _ fun h0 => h2 ?_⟩
    rw [h0, zero_mul, zero_div]
  -- The support box is bounded because the pair energy controls the relative momentum.
  have hAc : IsCompact A := by
    obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : ℝ)
    have hsub : A ⊆ tsupport χ ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) := by
      intro q hq
      have hER : |pairEnergy m q.1 q.2| ≤ R := by
        have := hR hq.1
        rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      have hu := (hreg q hq).1
      rw [abs_of_pos hu] at hER
      have e1 := omega_sq m (add2 (smul2 (1 / 2) q.1) q.2)
      have e2 := omega_sq m (sub2 (smul2 (1 / 2) q.1) q.2)
      have n1 := omega_nonneg m (add2 (smul2 (1 / 2) q.1) q.2)
      have n2 := omega_nonneg m (sub2 (smul2 (1 / 2) q.1) q.2)
      rw [normSq2_eq] at e1 e2
      simp only [add2, sub2, smul2] at e1 e2
      have hsq : q.2.1 ^ 2 + q.2.2 ^ 2 ≤ pairEnergy m q.1 q.2 ^ 2 := by
        have h3 : pairEnergy m q.1 q.2 ^ 2 =
            omega m (add2 (smul2 (1 / 2) q.1) q.2) ^ 2 + omega m (sub2 (smul2 (1 / 2) q.1) q.2) ^ 2 +
              2 * (omega m (add2 (smul2 (1 / 2) q.1) q.2) *
                omega m (sub2 (smul2 (1 / 2) q.1) q.2)) := by
          unfold pairEnergy; ring
        have h4 := mul_nonneg n1 n2
        rw [h3]
        simp only [add2, sub2, smul2] at h4 ⊢
        rw [e1, e2]
        nlinarith [sq_nonneg m, sq_nonneg q.1.1, sq_nonneg q.1.2, sq_nonneg q.2.1, sq_nonneg q.2.2]
      have h1 : |q.2.1| ≤ pairEnergy m q.1 q.2 :=
        abs_le_of_sq_le_sq (by linarith [sq_nonneg q.2.2]) hu.le
      have h2 : |q.2.2| ≤ pairEnergy m q.1 q.2 :=
        abs_le_of_sq_le_sq (by linarith [sq_nonneg q.2.1]) hu.le
      exact ⟨hq.2, abs_le.mp (h1.trans hER), abs_le.mp (h2.trans hER)⟩
    exact (hχc.isCompact.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hA hsub
  refine ⟨hsmooth, HasCompactSupport.of_support_subset_isCompact hAc fun q hq => (hsupp q hq).1,
    fun P k hPk => ?_⟩
  have hclosed : IsClosed (A ∩ (fun q : Vec2 × Vec2 => invBoostDir m q.1 q.2) ⁻¹' tsupport ψ) :=
    ContinuousOn.preimage_isClosed_of_isClosed
      (fun q hq => (hdirA q hq).continuousAt.continuousWithinAt) hA (isClosed_tsupport ψ)
  have hmem := closure_minimal (fun q hq => hsupp q hq) hclosed hPk
  exact ⟨hχs hmem.1.2, hφs hmem.1.1, hmem.2⟩

/-- Weighted product of two rest-frame packets on the boosted shell. -/
private lemma restPacket_weight {m c : ℝ} (hm : 0 < m) {I₀ : Set ℝ} {rP₀ : ℝ}
    (hpos : ∀ E ∈ I₀, 0 < E) (hphys : ∀ E ∈ I₀, ∀ P ∈ ball2 rP₀, 4 * m ^ 2 < E ^ 2 - normSq2 P)
    {φ η : ℝ → ℝ} (hηI : ∀ E, E ∉ I₀ → η E = 0) (hφη : ∀ E, φ E * η E = φ E)
    {χ κ ψ₁ ψ₂ : Vec2 → ℝ} (hχs : ∀ P, P ∉ ball2 rP₀ → χ P = 0) (hχκ : ∀ P, χ P * κ P = χ P)
    (E : ℝ) (P : Vec2) (θ₁ θ₂ : ℝ) :
    (η E * Real.exp (-c * E) * boostJac m E P θ₁) * (η E * Real.exp (-c * E) * boostJac m E P θ₂) *
        restPacket m c φ χ ψ₁ (P, boostK m E P (Real.cos θ₁, Real.sin θ₁)) *
        restPacket m c η κ ψ₂ (P, boostK m E P (Real.cos θ₂, Real.sin θ₂)) =
      (ψ₁ (angVec θ₁) * ψ₂ (angVec θ₂)) * (φ E * χ P) := by
  by_cases hE : E ∈ I₀
  swap
  · have h0 := hηI E hE
    have h1 : φ E = 0 := by rw [← hφη E, h0, mul_zero]
    rw [h0, h1]; ring
  by_cases hP : P ∈ ball2 rP₀
  swap
  · have h0 := hχs P hP
    simp [restPacket, h0]
  have hu := hpos E hE
  have hp := hphys E hE P hP
  obtain ⟨a1, a2⟩ := pairEnergy_boostK hm hu hp θ₁
  obtain ⟨b1, b2⟩ := pairEnergy_boostK hm hu hp θ₂
  have j1 := (boostJacN_pos hm hu hp (angVec_unit θ₁)).ne'
  have j2 := (boostJacN_pos hm hu hp (angVec_unit θ₂)).ne'
  have hf1 : restPacket m c φ χ ψ₁ (P, boostK m E P (Real.cos θ₁, Real.sin θ₁)) =
      (φ E * χ P) * (ψ₁ (angVec θ₁) * Real.exp (c * E) / boostJacN m E P (angVec θ₁)) := by
    change (φ (pairEnergy m P (boostK m E P (angVec θ₁))) * χ P) *
      (ψ₁ (invBoostDir m P (boostK m E P (angVec θ₁))) *
        Real.exp (c * pairEnergy m P (boostK m E P (angVec θ₁))) /
        boostJacN m (pairEnergy m P (boostK m E P (angVec θ₁))) P
          (invBoostDir m P (boostK m E P (angVec θ₁)))) = _
    rw [a1, a2]
  have hf2 : restPacket m c η κ ψ₂ (P, boostK m E P (Real.cos θ₂, Real.sin θ₂)) =
      (η E * κ P) * (ψ₂ (angVec θ₂) * Real.exp (c * E) / boostJacN m E P (angVec θ₂)) := by
    change (η (pairEnergy m P (boostK m E P (angVec θ₂))) * κ P) *
      (ψ₂ (invBoostDir m P (boostK m E P (angVec θ₂))) *
        Real.exp (c * pairEnergy m P (boostK m E P (angVec θ₂))) /
        boostJacN m (pairEnergy m P (boostK m E P (angVec θ₂))) P
          (invBoostDir m P (boostK m E P (angVec θ₂)))) = _
    rw [b1, b2]
  have hexp : Real.exp (-c * E) * Real.exp (c * E) = 1 := by
    rw [← Real.exp_add, show -c * E + c * E = 0 by ring, Real.exp_zero]
  rw [hf1, hf2, boostJac_eq, boostJac_eq]
  have e1 : (η E * Real.exp (-c * E) * boostJacN m E P (angVec θ₁)) *
      (η E * Real.exp (-c * E) * boostJacN m E P (angVec θ₂)) *
      ((φ E * χ P) * (ψ₁ (angVec θ₁) * Real.exp (c * E) / boostJacN m E P (angVec θ₁))) *
      ((η E * κ P) * (ψ₂ (angVec θ₂) * Real.exp (c * E) / boostJacN m E P (angVec θ₂))) =
      (Real.exp (-c * E) * Real.exp (c * E)) ^ 2 * (ψ₁ (angVec θ₁) * ψ₂ (angVec θ₂)) *
        ((φ E * η E * η E * η E) * (χ P * κ P)) := by
    field_simp
  rw [e1, hexp, hφη, hφη, hφη, hχκ]
  ring

/-- Angular fundamental lemma on the circle: a continuous function of two angles, depending only on
the directions, whose weighted integrals against all bumps near two directions vanish, is zero. -/
private lemma angular_separation {M : ℝ → ℝ → ℂ} (hM : Continuous fun p : ℝ × ℝ => M p.1 p.2)
    (hdir : ∀ θ₁ θ₂ θ₁' θ₂', angVec θ₁ = angVec θ₁' → angVec θ₂ = angVec θ₂' →
      M θ₁ θ₂ = M θ₁' θ₂')
    {U V : Set UnitCircle} (hU : IsOpen U) (hV : IsOpen V)
    (hzero : ∀ ψ₁ ψ₂ : Vec2 → ℝ, ContDiff ℝ ∞ ψ₁ → ContDiff ℝ ∞ ψ₂ →
      (∀ n : UnitCircle, n.1 ∈ tsupport ψ₁ → n ∈ U) → (∀ n : UnitCircle, n.1 ∈ tsupport ψ₂ → n ∈ V) →
      ∫ θ₁ in Set.Ioc (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioc (-Real.pi) Real.pi,
        ((ψ₁ (angVec θ₁) * ψ₂ (angVec θ₂) : ℝ) : ℂ) * M θ₁ θ₂ = 0)
    {θ₁ θ₂ : ℝ} (hθ₁ : thetaToUnit θ₁ ∈ U) (hθ₂ : thetaToUnit θ₂ ∈ V) : M θ₁ θ₂ = 0 := by
  -- Reduce to representatives in the fundamental interval.
  obtain ⟨t₁, ht₁, e₁⟩ := exists_angVec (angVec_unit θ₁)
  obtain ⟨t₂, ht₂, e₂⟩ := exists_angVec (angVec_unit θ₂)
  rw [hdir θ₁ θ₂ t₁ t₂ e₁.symm e₂.symm]
  have hu₁ : thetaToUnit t₁ = thetaToUnit θ₁ := Subtype.ext e₁
  have hu₂ : thetaToUnit t₂ = thetaToUnit θ₂ := Subtype.ext e₂
  rw [← hu₁] at hθ₁
  rw [← hu₂] at hθ₂
  by_contra hne
  set cc : ℂ := star (M t₁ t₂) with hcc
  have hbase : 0 < (cc * M t₁ t₂).re := by
    have hsq : (cc * M t₁ t₂).re = Complex.normSq (M t₁ t₂) := by
      simp [hcc, Complex.normSq_apply]
    rw [hsq]
    exact Complex.normSq_pos.2 hne
  -- Continuous local angle of a direction near `angVec t`.
  let ang : ℝ → Vec2 → ℝ := fun t n =>
    t + Complex.arg (((n.1 : ℂ) + (n.2 : ℂ) * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I))
  have hexpn : ∀ s : ℝ, ((angVec s).1 : ℂ) + ((angVec s).2 : ℂ) * Complex.I =
      Complex.exp ((s : ℂ) * Complex.I) := fun s => by
    simp only [angVec]
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hang0 : ∀ t, ang t (angVec t) = t := fun t => by
    simp only [ang]
    rw [hexpn, ← Complex.exp_add, show (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero, Complex.arg_one, add_zero]
  have hangc : ∀ t, ContinuousAt (ang t) (angVec t) := fun t => by
    have h1 : ContinuousAt (fun n : Vec2 =>
        ((n.1 : ℂ) + (n.2 : ℂ) * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I)) (angVec t) := by
      fun_prop
    have h2 : (((angVec t).1 : ℂ) + ((angVec t).2 : ℂ) * Complex.I) *
        Complex.exp (-(t : ℂ) * Complex.I) = 1 := by
      rw [hexpn, ← Complex.exp_add, show (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 by ring,
        Complex.exp_zero]
    refine continuousAt_const.add (ContinuousAt.comp (g := Complex.arg) ?_ h1)
    rw [h2]
    exact Complex.continuousAt_arg Complex.one_mem_slitPlane
  have hangv : ∀ t s, angVec (ang t (angVec s)) = angVec s := fun t s => by
    have hnorm : ‖Complex.exp ((s : ℂ) * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I)‖ = 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_neg,
        Complex.norm_exp_ofReal_mul_I]
    have hz : Complex.exp ((ang t (angVec s) : ℂ) * Complex.I) = Complex.exp ((s : ℂ) * Complex.I) := by
      simp only [ang]
      rw [hexpn, Complex.ofReal_add, add_mul, Complex.exp_add]
      have h3 := Complex.norm_mul_exp_arg_mul_I
        (Complex.exp ((s : ℂ) * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I))
      rw [hnorm, Complex.ofReal_one, one_mul] at h3
      rw [h3, mul_left_comm, ← Complex.exp_add,
        show (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, mul_one]
    rw [← hexpn, ← hexpn] at hz
    have h4 := congrArg Complex.re hz
    have h5 := congrArg Complex.im hz
    simp at h4 h5
    exact Prod.ext h4 h5
  -- Neighborhoods of the two directions on which the rotated real part stays positive.
  have hN : ContinuousAt (fun q : Vec2 × Vec2 => (cc * M (ang t₁ q.1) (ang t₂ q.2)).re)
      (angVec t₁, angVec t₂) := by
    have h1 : ContinuousAt (fun q : Vec2 × Vec2 => (ang t₁ q.1, ang t₂ q.2))
        (angVec t₁, angVec t₂) :=
      (ContinuousAt.comp (g := ang t₁) (f := Prod.fst) (x := (angVec t₁, angVec t₂)) (hangc t₁)
        continuousAt_fst).prodMk
          (ContinuousAt.comp (g := ang t₂) (f := Prod.snd) (x := (angVec t₁, angVec t₂)) (hangc t₂)
            continuousAt_snd)
    have h2 : Continuous fun p : ℝ × ℝ => (cc * M p.1 p.2).re :=
      Complex.continuous_re.comp (continuous_const.mul hM)
    exact h2.continuousAt.comp h1
  have hev : ∀ᶠ q in nhds (angVec t₁, angVec t₂),
      0 < (cc * M (ang t₁ q.1) (ang t₂ q.2)).re := by
    refine hN.eventually (lt_mem_nhds ?_)
    dsimp only
    rw [hang0, hang0]
    exact hbase
  obtain ⟨S₁, hS₁, S₂, hS₂, hSS⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨U', hU', hUU'⟩ := isOpen_induced_iff.1 hU
  obtain ⟨V', hV', hVV'⟩ := isOpen_induced_iff.1 hV
  have hU't : angVec t₁ ∈ U' := by
    have : thetaToUnit t₁ ∈ Subtype.val ⁻¹' U' := by rw [hUU']; exact hθ₁
    exact this
  have hV't : angVec t₂ ∈ V' := by
    have : thetaToUnit t₂ ∈ Subtype.val ⁻¹' V' := by rw [hVV']; exact hθ₂
    exact this
  obtain ⟨ψ₁, hψ₁s, -, hψ₁, hψ₁r, hψ₁o⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (Filter.inter_mem hS₁ (hU'.mem_nhds hU't))
  obtain ⟨ψ₂, hψ₂s, -, hψ₂, hψ₂r, hψ₂o⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (Filter.inter_mem hS₂ (hV'.mem_nhds hV't))
  have hz := hzero ψ₁ ψ₂ hψ₁ hψ₂
    (fun n hn => by rw [← hUU']; exact (hψ₁s hn).2) (fun n hn => by rw [← hVV']; exact (hψ₂s hn).2)
  -- The rotated integrand is nonnegative and positive at the base point.
  let Φ : ℝ → ℝ → ℝ := fun s₁ s₂ => ψ₁ (angVec s₁) * ψ₂ (angVec s₂) * (cc * M s₁ s₂).re
  have hΦc : Continuous (Function.uncurry Φ) := by
    have h1 := hψ₁.continuous.comp (contDiff_angVec.continuous.comp (continuous_fst (X := ℝ) (Y := ℝ)))
    have h2 := hψ₂.continuous.comp (contDiff_angVec.continuous.comp (continuous_snd (X := ℝ) (Y := ℝ)))
    exact (h1.mul h2).mul (Complex.continuous_re.comp (continuous_const.mul hM))
  have hΦnn : ∀ s₁ s₂, 0 ≤ Φ s₁ s₂ := by
    intro s₁ s₂
    have n1 : 0 ≤ ψ₁ (angVec s₁) := (hψ₁r (Set.mem_range_self _)).1
    have n2 : 0 ≤ ψ₂ (angVec s₂) := (hψ₂r (Set.mem_range_self _)).1
    by_cases h1 : ψ₁ (angVec s₁) = 0
    · simp [Φ, h1]
    by_cases h2 : ψ₂ (angVec s₂) = 0
    · simp [Φ, h2]
    have hmem := hSS (Set.mk_mem_prod (hψ₁s (subset_tsupport _ h1)).1 (hψ₂s (subset_tsupport _ h2)).1)
    have hpos : 0 < (cc * M (ang t₁ (angVec s₁)) (ang t₂ (angVec s₂))).re := hmem
    rw [hdir _ _ s₁ s₂ (hangv t₁ s₁) (hangv t₂ s₂)] at hpos
    exact mul_nonneg (mul_nonneg n1 n2) hpos.le
  have hpi : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hinc : Continuous fun s₁ => ∫ s₂ in (-Real.pi)..Real.pi, Φ s₁ s₂ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hΦc _ _
  have hin1 : 0 < ∫ s₂ in (-Real.pi)..Real.pi, Φ t₁ s₂ := by
    refine intervalIntegral.integral_pos hpi
      (hΦc.comp (continuous_const.prodMk continuous_id)).continuousOn (fun s _ => hΦnn t₁ s)
      ⟨t₂, ⟨ht₂.1.le, ht₂.2⟩, ?_⟩
    change 0 < ψ₁ (angVec t₁) * ψ₂ (angVec t₂) * (cc * M t₁ t₂).re
    rw [hψ₁o, hψ₂o, one_mul, one_mul]
    exact hbase
  have hout : 0 < ∫ s₁ in (-Real.pi)..Real.pi, ∫ s₂ in (-Real.pi)..Real.pi, Φ s₁ s₂ :=
    intervalIntegral.integral_pos hpi hinc.continuousOn
      (fun s _ => intervalIntegral.integral_nonneg hpi.le fun s₂ _ => hΦnn s s₂)
      ⟨t₁, ⟨ht₁.1.le, ht₁.2⟩, hin1⟩
  -- Compare with the vanishing complex integral.
  let G : ℝ → ℝ → ℂ := fun s₁ s₂ => ((ψ₁ (angVec s₁) * ψ₂ (angVec s₂) : ℝ) : ℂ) * M s₁ s₂
  have hGc : Continuous (Function.uncurry G) := by
    have h1 := hψ₁.continuous.comp (contDiff_angVec.continuous.comp (continuous_fst (X := ℝ) (Y := ℝ)))
    have h2 := hψ₂.continuous.comp (contDiff_angVec.continuous.comp (continuous_snd (X := ℝ) (Y := ℝ)))
    exact (Complex.continuous_ofReal.comp (h1.mul h2)).mul hM
  have hΦG : ∀ s₁ s₂, Φ s₁ s₂ = (cc * G s₁ s₂).re := fun s₁ s₂ => by
    simp only [Φ, G]
    rw [mul_left_comm, Complex.re_ofReal_mul]
  have hinner : ∀ s₁, ∫ s₂ in (-Real.pi)..Real.pi, Φ s₁ s₂ =
      (cc * ∫ s₂ in Set.Ioc (-Real.pi) Real.pi, G s₁ s₂).re := by
    intro s₁
    have hGi : IntegrableOn (fun s₂ => G s₁ s₂) (Set.Ioc (-Real.pi) Real.pi) :=
      ((hGc.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    rw [intervalIntegral.integral_of_le hpi.le, ← integral_const_mul]
    simp only [hΦG]
    exact integral_re (𝕜 := ℂ) (hGi.const_mul cc)
  have hinnc : Continuous fun s₁ => ∫ s₂ in Set.Ioc (-Real.pi) Real.pi, G s₁ s₂ := by
    have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      hGc (-Real.pi) Real.pi
    simpa only [intervalIntegral.integral_of_le hpi.le] using this
  have houter : ∫ s₁ in (-Real.pi)..Real.pi, ∫ s₂ in (-Real.pi)..Real.pi, Φ s₁ s₂ =
      (cc * ∫ s₁ in Set.Ioc (-Real.pi) Real.pi, ∫ s₂ in Set.Ioc (-Real.pi) Real.pi, G s₁ s₂).re := by
    have hGi : IntegrableOn (fun s₁ => ∫ s₂ in Set.Ioc (-Real.pi) Real.pi, G s₁ s₂)
        (Set.Ioc (-Real.pi) Real.pi) := hinnc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [intervalIntegral.integral_of_le hpi.le, ← integral_const_mul]
    simp only [hinner]
    exact integral_re (𝕜 := ℂ) (hGi.const_mul cc)
  rw [houter] at hout
  simp only [G] at hout
  rw [hz, mul_zero, Complex.zero_re] at hout
  exact lt_irrefl _ hout

end

section

/-! #### Linearity and angular dependence of the tested boosted amplitude -/

/-- The energy-integrated tested amplitude at height `ε`. -/
private noncomputable def boostedIntegral (S : LSZDoubleSystem) (h : ℝ → Vec2 → ℝ) (θ₁ θ₂ ε : ℝ) : ℂ :=
  ∫ x : ℝ, lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J (h x)
    ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ)

private lemma upperBoundary_eq {S : LSZDoubleSystem} {h : ℝ → Vec2 → ℝ} {θ₁ θ₂ : ℝ} {L : ℂ}
    (hL : Tendsto (boostedIntegral S h θ₁ θ₂) (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    upperBoundary S h θ₁ θ₂ = L := hL.limUnder_eq

private lemma boosted_smul (S : LSZDoubleSystem) (c : ℝ) (χ : Vec2 → ℝ) (z w₁ w₂ : ℂ) :
    lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J (fun P => c * χ P) z w₁ w₂ =
      (c : ℂ) * lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J χ z w₁ w₂ := by
  unfold lszDoubleATestBoosted
  rw [mul_add]
  congr 1
  · rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun uv => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    dsimp only
    push_cast
    ring
  · rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun uv => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    dsimp only
    push_cast
    ring

private lemma boostedIntegral_smul (S : LSZDoubleSystem) (c : ℝ) (h : ℝ → Vec2 → ℝ) (θ₁ θ₂ ε : ℝ) :
    boostedIntegral S (fun E P => c * h E P) θ₁ θ₂ ε = (c : ℂ) * boostedIntegral S h θ₁ θ₂ ε := by
  unfold boostedIntegral
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => boosted_smul S c (h x) _ _ _)

private lemma complexBoostK_congr_angle {m : ℝ} (z : ℂ) (P : Vec2) {θ θ' : ℝ} (h : angVec θ = angVec θ') :
    complexBoostK m z P (θ : ℂ) = complexBoostK m z P (θ' : ℂ) := by
  have hc : Complex.cos (θ : ℂ) = Complex.cos (θ' : ℂ) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_cos]
    exact congrArg _ (congrArg Prod.fst h)
  have hs : Complex.sin (θ : ℂ) = Complex.sin (θ' : ℂ) := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_sin]
    exact congrArg _ (congrArg Prod.snd h)
  unfold complexBoostK
  rw [hc, hs]

private lemma boostedIntegral_congr_angle (S : LSZDoubleSystem) (h : ℝ → Vec2 → ℝ) {θ₁ θ₂ θ₁' θ₂' : ℝ}
    (h₁ : angVec θ₁ = angVec θ₁') (h₂ : angVec θ₂ = angVec θ₂') (ε : ℝ) :
    boostedIntegral S h θ₁ θ₂ ε = boostedIntegral S h θ₁' θ₂' ε := by
  unfold boostedIntegral lszDoubleATestBoosted
  simp only [complexBoostK_congr_angle _ _ h₁, complexBoostK_congr_angle _ _ h₂]

private lemma continuous_angMono (m r₁ : ℝ) (α : TaylorIdx) (P : Vec2) (z : ℂ) :
    Continuous fun p : ℝ × ℝ => angMono m r₁ α P p.1 p.2 z := by
  have hK : Continuous fun θ : ℝ => complexBoostKUp m z P (θ : ℂ) := by
    unfold complexBoostKUp
    simp only [div_eq_mul_inv]
    fun_prop
  have hM : ∀ i j : ℕ, Continuous fun θ : ℝ => normMono r₁ i j (complexBoostKUp m z P (θ : ℂ)) := by
    intro i j
    unfold normMono
    simp only [div_eq_mul_inv]
    fun_prop
  exact ((hM _ _).comp continuous_fst).mul ((hM _ _).comp continuous_snd)

/-- For a smooth product test the boundary value exists at all angles, is jointly continuous, and
depends only on the two directions. -/
private lemma exists_angular_boundary {S : LSZDoubleSystem} (T : TaylorData S) {I₀ : Set ℝ} {rP₀ : ℝ}
    {K : Set ℝ} {rP₁ δ a b M : ℝ}
    (hp : BoostPatch S.m T.r₁ I₀ rP₀ K rP₁ δ) (hrP₁ : 0 < rP₁) (hrP₁T : rP₁ ≤ T.rPm)
    (hab : a ≤ b) (hW : EnergyWindow T.spec a b δ M) (hKab : K ⊆ Set.Icc a b)
    {hR : ℝ → Vec2 → ℝ} (hh : SmoothProfile (fun E P => ((hR E P : ℝ) : ℂ))) {KP : Set Vec2}
    (hKP : KP ⊆ ball2 rP₁) (hs : ∀ E P, hR E P ≠ 0 → E ∈ K ∧ P ∈ KP) :
    ∃ L : ℝ → ℝ → ℂ, (Continuous fun p : ℝ × ℝ => L p.1 p.2) ∧
      (∀ θ₁ θ₂, Tendsto (boostedIntegral S hR θ₁ θ₂) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L θ₁ θ₂))) ∧
      ∀ θ₁ θ₂ θ₁' θ₂', angVec θ₁ = angVec θ₁' → angVec θ₂ = angVec θ₂' → L θ₁ θ₂ = L θ₁' θ₂' := by
  obtain ⟨rate, hrate, hle⟩ := T.exists_boundary_rate hp hrP₁ hrP₁T hab hW hKab hh hKP hs
  let L : ℝ → ℝ → ℂ := fun θ₁ θ₂ =>
    T.spec.bdry a b 1 (angTest S.m T.r₁ (fun E P => ((hR E P : ℝ) : ℂ)) θ₁ θ₂ 0)
      (angTest₁ S.m T.r₁ (fun E P => ((hR E P : ℝ) : ℂ)) θ₁ θ₂ 0)
  have hlim : ∀ θ₁ θ₂, Tendsto (boostedIntegral S hR θ₁ θ₂) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (L θ₁ θ₂)) := fun θ₁ θ₂ =>
    TaylorData.tendsto_of_rate hp.hδ hrate (hle θ₁ θ₂)
  refine ⟨L, ?_, hlim, fun θ₁ θ₂ θ₁' θ₂' h₁ h₂ => ?_⟩
  · -- Uniform limit of continuous functions of the angles.
    have hunif : TendstoUniformly (fun (ε : ℝ) (p : ℝ × ℝ) => boostedIntegral S hR p.1 p.2 ε)
        (fun p => L p.1 p.2) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [Metric.tendstoUniformly_iff]
      intro e he
      filter_upwards [hrate.eventually (gt_mem_nhds he), Ioc_mem_nhdsGT hp.hδ] with ε hε1 hε2 p
      rw [dist_comm, Complex.dist_eq]
      exact (hle p.1 p.2 ε hε2.1 hε2.2).trans_lt hε1
    refine hunif.continuous (Eventually.frequently ?_)
    have hs' : ∀ E P, (((hR E P : ℝ) : ℂ)) ≠ 0 → E ∈ K ∧ P ∈ KP := fun E P hne =>
      hs E P (fun h0 => hne (by rw [h0, Complex.ofReal_zero]))
    obtain ⟨C, hC0, hC⟩ := hp.angTest_bounds hh hKP hs'
    filter_upwards [Ioc_mem_nhdsGT hp.hδ] with ε hε
    have hεa : |ε| ≤ δ := by rw [abs_of_pos hε.1]; exact hε.2
    have hD := T.spec.integrable_kD hab hW hε.1.ne' hεa
    have heq : (fun p : ℝ × ℝ => boostedIntegral S hR p.1 p.2 ε) = fun p : ℝ × ℝ =>
        ∫ x : ℝ × SpecParam, angTest S.m T.r₁ (fun E P => ((hR E P : ℝ) : ℂ)) p.1 p.2 ε x.1 x.2 *
          T.spec.kD a b ε x ∂((volume : Measure ℝ).prod T.spec.μ) := funext fun p =>
      T.integral_boosted_eq hp hrP₁ hrP₁T hab hW hKab hh hKP hs p.1 p.2 hε.1 hε.2
    rw [heq]
    refine continuous_of_dominated (bound := fun x => C * ‖T.spec.kD a b ε x‖) (fun p => ?_)
      (fun p => ?_) (hD.norm.const_mul C) ?_
    · exact ((hp.energyTest_ang hh hKP hs' hKab p.1 p.2 hεa).integrable hD).1.aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC p.1 p.2 ε hεa x.1 x.2).1.1 (norm_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      exact (continuous_const.mul (continuous_angMono _ _ _ _ _)).mul continuous_const
  · refine tendsto_nhds_unique (hlim θ₁ θ₂) ((hlim θ₁' θ₂').congr fun ε => ?_)
    exact (boostedIntegral_congr_angle S hR h₁ h₂ ε).symm

/-- A smooth function of energy and momentum with compact support box is a smooth profile. -/
private lemma smoothProfile_of_box {Ψ : ℝ × Vec2 → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {K : Set ℝ} {KP : Set Vec2}
    (hK : IsCompact K) (hKP : IsCompact KP) (hs : ∀ E P, Ψ (E, P) ≠ 0 → E ∈ K ∧ P ∈ KP) :
    SmoothProfile (fun (E : ℝ) (P : Vec2) => ((Ψ (E, P) : ℝ) : ℂ)) := by
  have hj : ContDiff ℝ ∞ fun q : ℝ × Vec2 => ((Ψ q : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hΨ
  refine ⟨hj.continuous.measurable, fun P => hj.comp (contDiff_id.prodMk contDiff_const),
    fun k => ?_⟩
  have hc := continuous_iteratedDeriv_param k _ hj
  obtain ⟨C, hC⟩ := (hK.prod hKP).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, fun u P => ?_⟩
  by_cases huP : u ∈ K ∧ P ∈ KP
  · exact (hC (u, P) huP).trans (le_max_left _ _)
  · have hev : (fun t : ℝ => ((Ψ (t, P) : ℝ) : ℂ)) =ᶠ[nhds u] fun _ => 0 := by
      have hz : ∀ t, ¬ (t ∈ K ∧ P ∈ KP) → ((Ψ (t, P) : ℝ) : ℂ) = 0 := fun t ht => by
        by_contra hne
        exact ht (hs t P fun h0 => hne (by rw [h0, Complex.ofReal_zero]))
      by_cases hP : P ∈ KP
      · have hu : u ∈ Kᶜ := fun h => huP ⟨h, hP⟩
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hu] with t ht
        exact hz t fun h => ht h.1
      · exact Eventually.of_forall fun t => hz t fun h => hP h.2
    rw [hev.iteratedDeriv_eq k]
    simp

end

section

/-! #### Adding the rest-frame angles to the parameter space -/

namespace SpecData

variable {Y : Type*} [MeasurableSpace Y] (D : SpecData Y) {Z : Type*} [MeasurableSpace Z]
  (ϑ : Measure Z) [IsFiniteMeasure ϑ]

/-- Spectral data with an additional finite parameter space on which the density is constant. -/
private noncomputable def lift : SpecData (Y × Z) where
  μ := D.μ.prod ϑ
  sfin := by have := D.sfin; infer_instance
  c := D.c
  rs := D.rs
  CH := ϑ.real Set.univ * D.CH
  Λ := D.Λ
  H := fun z p => D.H z p.1
  ν := fun p => D.ν p.1
  lam := fun p => D.lam p.1
  hH_meas := D.hH_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  hH_hol := fun p => D.hH_hol p.1
  hH_int := fun z hz => (D.hH_int z hz).comp_fst ϑ
  hH_bd := fun z hz => by
    have := D.sfin
    rw [integral_fun_fst (fun y => ‖D.H z y‖), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (D.hH_bd z hz) measureReal_nonneg
  hν_meas := D.hν_meas.comp measurable_fst
  hν_int := D.hν_int.comp_fst ϑ
  hlam_meas := D.hlam_meas.comp measurable_fst
  hlam_bd := fun p => D.hlam_bd p.1

private lemma lift_window {a b δ M : ℝ} (hW : EnergyWindow D a b δ M) :
    EnergyWindow (D.lift ϑ) a b δ M := ⟨hW.hδ, hW.hδ1, hW.hball, hW.hM⟩

/-- Fubini for the added parameters. -/
private lemma integral_lift {F : ℝ × (Y × Z) → ℂ}
    (hF : Integrable F ((volume : Measure ℝ).prod (D.lift ϑ).μ)) :
    Integrable (fun z => ∫ x : ℝ × Y, F (x.1, (x.2, z)) ∂((volume : Measure ℝ).prod D.μ)) ϑ ∧
      ∫ x, F x ∂((volume : Measure ℝ).prod (D.lift ϑ).μ) =
        ∫ z, ∫ x : ℝ × Y, F (x.1, (x.2, z)) ∂((volume : Measure ℝ).prod D.μ) ∂ϑ := by
  have := D.sfin
  have hmp := measurePreserving_prodAssoc (volume : Measure ℝ) D.μ ϑ
  have hF' : Integrable (fun p : (ℝ × Y) × Z => F (p.1.1, (p.1.2, p.2)))
      (((volume : Measure ℝ).prod D.μ).prod ϑ) :=
    (hmp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hF
  refine ⟨hF'.integral_prod_right, ?_⟩
  have h1 := hmp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding F
  exact h1.symm.trans (integral_prod_symm _ hF')

private lemma lift_bdry {a b δ M σ : ℝ} (hab : a ≤ b) (hW : EnergyWindow D a b δ M) (hσ : |σ| ≤ 1)
    {g g₁ : ℝ → Y × Z → ℂ} (hg : EnergyTest a b g g₁) :
    (D.lift ϑ).bdry a b σ g g₁ =
      ∫ z, D.bdry a b σ (fun E y => g E (y, z)) (fun E y => g₁ E (y, z)) ∂ϑ := by
  have h0 : |(0 : ℝ)| ≤ δ := by simpa using hW.hδ.le
  have hW' := D.lift_window ϑ hW
  obtain ⟨i1, e1⟩ := D.integral_lift ϑ
    (hg.integrable ((D.lift ϑ).integrable_kX hab hW' h0)).1
  obtain ⟨i2, e2⟩ := D.integral_lift ϑ
    (hg.integrable ((D.lift ϑ).integrable_kZ0 hW'.hM hσ)).2
  unfold bdry
  rw [e1, e2, ← integral_add i1 i2]
  rfl

end SpecData

/-- Poles of a transformed profile in the absolute energy. -/
private lemma poleTransform_eq {Y : Type*} [MeasurableSpace Y] (A : ℝ → Y → ℂ) (ε E : ℝ) (y : Y) :
    poleTransform (-ε) A (E, y) = ∫ u : ℝ, A u y / ((u : ℂ) - SpecData.cE ε E) := by
  unfold poleTransform
  rw [← integral_add_left_eq_self (fun u : ℝ => A u y / ((u : ℂ) - SpecData.cE ε E)) E]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp only
  congr 1
  unfold SpecData.cE
  push_cast
  ring

/-! #### Packet amplitudes in rest-frame coordinates -/

/-- Packet amplitude in `(u, P, n)` coordinates, localized by energy and momentum cutoffs. -/
private noncomputable def packetAmp (m : ℝ) (κE : ℝ → ℝ) (κP : Vec2 → ℝ) (f : Vec2 × Vec2 → ℝ) :
    ℝ × (Vec2 × Vec2) → ℝ := fun q =>
  (κE q.1 * κP q.2.1) *
    (f (q.2.1, boostK m q.1 q.2.1 q.2.2) * boostJacN m q.1 q.2.1 q.2.2)

/-- A smooth packet `f(P, k)` supported in a physical patch, with cutoffs equal to one on its
energy and momentum supports. -/
private structure PacketCut (m : ℝ) (I₀ : Set ℝ) (rP₀ : ℝ) (κE : ℝ → ℝ) (κP : Vec2 → ℝ)
    (f : Vec2 × Vec2 → ℝ) : Prop where
  hm : 0 < m
  hI : IsOpen I₀
  hpos : ∀ E ∈ I₀, 0 < E
  hphys : ∀ E ∈ I₀, ∀ P ∈ ball2 rP₀, 4 * m ^ 2 < E ^ 2 - normSq2 P
  hκE : ContDiff ℝ ∞ κE
  hκEs : tsupport κE ⊆ I₀
  hκP : ContDiff ℝ ∞ κP
  hκPs : tsupport κP ⊆ ball2 rP₀
  hf : ContDiff ℝ ∞ f
  hfc : HasCompactSupport f
  hfs : ∀ P k, f (P, k) ≠ 0 → P ∈ ball2 rP₀ ∧ pairEnergy m P k ∈ I₀
  hone : ∀ P k, f (P, k) ≠ 0 → κE (pairEnergy m P k) = 1 ∧ κP P = 1

namespace PacketCut

variable {m : ℝ} {I₀ : Set ℝ} {rP₀ : ℝ} {κE : ℝ → ℝ} {κP : Vec2 → ℝ} {f : Vec2 × Vec2 → ℝ}

private lemma contDiff_amp (h : PacketCut m I₀ rP₀ κE κP f) : ContDiff ℝ ∞ (packetAmp m κE κP f) := by
  have hfirst : ContDiff ℝ ∞ fun q : ℝ × (Vec2 × Vec2) => κE q.1 * κP q.2.1 :=
    (h.hκE.comp contDiff_fst).mul (h.hκP.comp (contDiff_fst.comp contDiff_snd))
  refine contDiff_mul_of_tsupport hfirst fun q hq => ?_
  have hsub : tsupport (fun q : ℝ × (Vec2 × Vec2) => κE q.1 * κP q.2.1) ⊆
      {q | q.1 ∈ tsupport κE ∧ q.2.1 ∈ tsupport κP} := by
    refine closure_minimal (fun q hq => ?_) ?_
    · exact ⟨subset_tsupport _ (left_ne_zero_of_mul hq), subset_tsupport _ (right_ne_zero_of_mul hq)⟩
    · exact ((isClosed_tsupport κE).preimage continuous_fst).inter
        ((isClosed_tsupport κP).preimage (continuous_fst.comp continuous_snd))
  obtain ⟨hE, hP⟩ := hsub hq
  have hreg : q ∈ physRegion m :=
    ⟨h.hpos _ (h.hκEs hE), h.hphys _ (h.hκEs hE) _ (h.hκPs hP)⟩
  have hP' : ContDiffAt ℝ ∞ (fun q : ℝ × (Vec2 × Vec2) => q.2.1) q :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  exact (h.hf.contDiffAt.comp q (hP'.prodMk (contDiffAt_boostK hreg))).mul (contDiffAt_boostJacN hreg)

private lemma amp_supp (u : ℝ) (P n : Vec2) (hne : packetAmp m κE κP f (u, (P, n)) ≠ 0) :
    u ∈ tsupport κE ∧ P ∈ tsupport κP :=
  ⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul hne)),
    subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hne))⟩

private lemma amp_eq (h : PacketCut m I₀ rP₀ κE κP f) {E : ℝ} (hE : E ∈ I₀) {P : Vec2}
    (hP : P ∈ ball2 rP₀) (θ : ℝ) : packetAmp m κE κP f (E, (P, angVec θ)) =
      f (P, boostK m E P (angVec θ)) * boostJac m E P θ := by
  unfold packetAmp
  dsimp only
  rw [boostJac_eq]
  by_cases hf0 : f (P, boostK m E P (angVec θ)) = 0
  · rw [hf0]; ring
  · obtain ⟨h1, h2⟩ := h.hone P _ hf0
    rw [(pairEnergy_boostK h.hm (h.hpos E hE) (h.hphys E hE P hP) θ).1] at h1
    rw [h1, h2]; ring

private lemma f_eq_zero (h : PacketCut m I₀ rP₀ κE κP f) {P : Vec2} (hP : P ∉ tsupport κP) (k : Vec2) :
    f (P, k) = 0 := by
  by_contra hne
  have h1 := (h.hone P k hne).2
  exact hP (subset_tsupport κP (by rw [Function.mem_support, h1]; exact one_ne_zero))

private lemma norm_le (h : PacketCut m I₀ rP₀ κE κP f) {r₁ : ℝ} {K : Set ℝ} {rP₁ δ : ℝ}
    (hp : BoostPatch m r₁ I₀ rP₀ K rP₁ δ) (hKE : tsupport κE ⊆ K) (hKP : tsupport κP ⊆ ball2 rP₁)
    {P k : Vec2} (hne : f (P, k) ≠ 0) : cnorm2 (ofRealVec2 k) ≤ r₁ := by
  obtain ⟨h1, h2⟩ := h.hone P k hne
  obtain ⟨hP, hE⟩ := h.hfs P k hne
  have hEK : pairEnergy m P k ∈ K :=
    hKE (subset_tsupport κE (by rw [Function.mem_support, h1]; exact one_ne_zero))
  have hP₁ : P ∈ ball2 rP₁ :=
    hKP (subset_tsupport κP (by rw [Function.mem_support, h2]; exact one_ne_zero))
  obtain ⟨hunit, hinv, -⟩ := boostK_invBoostDir (h.hphys _ hE P hP) (h.hpos _ hE)
  obtain ⟨θ, -, hθ⟩ := exists_angVec hunit
  have h3 := hp.real_eq hP₁ θ hE
  rw [hθ, hinv] at h3
  rw [← h3]
  exact hp.hbd _ (closedBall_subset_patchNhd hp.hδ hEK
    (Metric.mem_closedBall_self (by linarith [hp.hδ]))) P hP₁ θ

end PacketCut

/-- One-particle factor of the cleared tested jump: packet, momentum monomial, phase, and pole. -/
private noncomputable def poleFactor (m r₁ τ : ℝ) (f : Vec2 × Vec2 → ℝ) (z : ℂ) (i j : ℕ) (P k : Vec2) : ℂ :=
  ((f (P, k) : ℝ) : ℂ) * normMono r₁ i j (ofRealVec2 k) *
    Complex.exp (Complex.I * (τ : ℂ) * ((pairEnergy m P k : ℝ) : ℂ)) /
      (((pairEnergy m P k : ℝ) : ℂ) - z)

/-- Angular measure on the circle. -/
private noncomputable def angMeas : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)

private instance : IsFiniteMeasure angMeas := by
  unfold angMeas
  exact ⟨by simp [Real.volume_Ioc]⟩

private lemma sub_ne_zero_of_im {z : ℂ} (hz : z.im ≠ 0) (u : ℝ) : (u : ℂ) - z ≠ 0 := by
  intro h0
  have := congrArg Complex.im h0
  simp at this
  exact hz this

private lemma norm_inv_sub_le {z : ℂ} (hz : z.im ≠ 0) (u : ℝ) : ‖((u : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ (abs_pos.mpr hz) ?_
  have := Complex.abs_im_le_norm ((u : ℂ) - z)
  simpa using this

/-- The angular integral of a transformed packet profile is a momentum integral of the pole
factor. -/
private lemma integral_angle_poleTransform {m r₁ : ℝ} {I₀ : Set ℝ} {rP₀ : ℝ} {κE : ℝ → ℝ} {κP : Vec2 → ℝ}
    {f : Vec2 × Vec2 → ℝ} (h : PacketCut m I₀ rP₀ κE κP f) {K : Set ℝ} {rP₁ δ M : ℝ}
    (hp : BoostPatch m r₁ I₀ rP₀ K rP₁ δ) (hKE : tsupport κE ⊆ K) (hKPc : HasCompactSupport κP)
    (hKP : tsupport κP ⊆ ball2 rP₁) (hKM : K ⊆ Set.Icc (-M) M) (τ : ℝ) {z : ℂ} (hz : z.im ≠ 0)
    (i j : ℕ) (P : Vec2) :
    ∫ θ, (∫ u : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (u : ℂ)) *
        packetProfile m r₁ (packetAmp m κE κP f) u ((i, j), (P, θ)) / ((u : ℂ) - z)) ∂angMeas =
      ∫ k : Vec2, poleFactor m r₁ τ f z i j P k := by
  by_cases hP : P ∈ tsupport κP
  swap
  · have h1 : ∀ u θ, packetProfile m r₁ (packetAmp m κE κP f) u ((i, j), (P, θ)) = 0 := by
      intro u θ
      have : packetAmp m κE κP f (u, (P, angVec θ)) = 0 := by
        by_contra hne; exact hP (PacketCut.amp_supp _ _ _ hne).2
      simp [packetProfile, this]
    have h2 : ∀ k, poleFactor m r₁ τ f z i j P k = 0 := fun k => by
      simp [poleFactor, h.f_eq_zero hP k]
    simp [h1, h2]
  have hP₀ : P ∈ ball2 rP₀ := h.hκPs hP
  have hA : SmoothProfile (packetProfile m r₁ (packetAmp m κE κP f)) :=
    packetProfile_smooth hp h.contDiff_amp hKPc.isCompact hKP fun u P n hne =>
      ⟨hKE (PacketCut.amp_supp u P n hne).1, (PacketCut.amp_supp u P n hne).2⟩
  -- The joint integrand in energy and angle.
  let G₀ : ℝ × ℝ → ℂ := fun p => Complex.exp (Complex.I * (τ : ℂ) * (p.1 : ℂ)) *
    packetProfile m r₁ (packetAmp m κE κP f) p.1 ((i, j), (P, p.2)) / ((p.1 : ℂ) - z)
  have hG₀s : ∀ p : ℝ × ℝ, p.1 ∉ K → G₀ p = 0 := by
    intro p hpK
    have : packetAmp m κE κP f (p.1, (P, angVec p.2)) = 0 := by
      by_contra hne; exact hpK (hKE (PacketCut.amp_supp _ _ _ hne).1)
    simp [G₀, packetProfile, this]
  obtain ⟨C, hC0, hC⟩ := hA.bound
  have hG₀m : Measurable G₀ := by
    have h1 : Measurable fun p : ℝ × ℝ =>
        packetProfile m r₁ (packetAmp m κE κP f) p.1 ((i, j), (P, p.2)) :=
      hA.meas.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, ((i, j), (P, p.2))))
    exact ((by fun_prop : Measurable fun p : ℝ × ℝ =>
      Complex.exp (Complex.I * (τ : ℂ) * (p.1 : ℂ))).mul h1).div (by fun_prop)
  have hG₀i : Integrable G₀ ((volume : Measure ℝ).prod angMeas) := by
    have hdom : Integrable (fun p : ℝ × ℝ =>
        ((Set.Icc (-M) M).indicator (fun _ => C * |z.im|⁻¹) p.1 : ℝ) * (1 : ℝ))
        ((volume : Measure ℝ).prod angMeas) :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc).mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hG₀m.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    by_cases hpK : p.1 ∈ K
    · rw [Set.indicator_of_mem (hKM hpK), mul_one]
      simp only [G₀]
      rw [div_eq_mul_inv, norm_mul, norm_mul, Complex.norm_exp]
      have hre : (Complex.I * (τ : ℂ) * (p.1 : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul]
      exact mul_le_mul (hC _ _) (norm_inv_sub_le hz _) (norm_nonneg _) hC0
    · rw [hG₀s p hpK, norm_zero, mul_one]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  have hswap : ∫ θ, (∫ u : ℝ, G₀ (u, θ)) ∂angMeas = ∫ p, G₀ p ∂((volume : Measure ℝ).prod angMeas) :=
    (integral_prod_symm _ hG₀i).symm
  change ∫ θ, (∫ u : ℝ, G₀ (u, θ)) ∂angMeas = _
  rw [hswap, integral_boost_change h.hm h.hI h.hpos (fun E hE => h.hphys E hE P hP₀)
    (poleFactor m r₁ τ f z i j P) (fun k hk => (h.hfs P k fun h0 => hk (by
      simp [poleFactor, h0])).2)]
  -- Restrict to the physical energies and compare pointwise.
  have hmeas : (volume : Measure ℝ).prod angMeas =
      (volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ Set.Ioc (-Real.pi) Real.pi) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rfl
  rw [hmeas]
  have hI₀m : MeasurableSet (I₀ ×ˢ Set.Ioc (-Real.pi) Real.pi) :=
    h.hI.measurableSet.prod measurableSet_Ioc
  have hUm : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Ioc (-Real.pi) Real.pi) :=
    MeasurableSet.univ.prod measurableSet_Ioc
  rw [← integral_indicator hUm, ← integral_indicator hI₀m]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases hθ : p.2 ∈ Set.Ioc (-Real.pi) Real.pi
  · rw [Set.indicator_of_mem (show p ∈ Set.univ ×ˢ Set.Ioc (-Real.pi) Real.pi from ⟨trivial, hθ⟩)]
    by_cases hE : p.1 ∈ I₀
    · rw [Set.indicator_of_mem (show p ∈ I₀ ×ˢ Set.Ioc (-Real.pi) Real.pi from ⟨hE, hθ⟩)]
      have he := (pairEnergy_boostK h.hm (h.hpos _ hE) (h.hphys _ hE P hP₀) p.2).1
      simp only [G₀, packetProfile, poleFactor]
      rw [h.amp_eq hE hP₀ p.2, he]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (fun hmem => hE hmem.1),
        hG₀s p (fun hK => hE (hp.hKI hK))]
  · rw [Set.indicator_of_notMem (fun hmem => hθ hmem.2),
      Set.indicator_of_notMem (fun hmem => hθ hmem.2)]

end

section

/-! #### The tested jump as a regularized double-pole pairing -/

private lemma continuous_ofRealVec2 : Continuous ofRealVec2 := by
  unfold ofRealVec2; fun_prop

private lemma continuous_normMono (r : ℝ) (i j : ℕ) : Continuous (normMono r i j) := by
  unfold normMono
  simp only [div_eq_mul_inv]
  fun_prop

private lemma continuous_poleFactor {m : ℝ} (hm : 0 < m) (r₁ τ : ℝ) {f : Vec2 × Vec2 → ℝ} (hf : Continuous f)
    {z : ℂ} (hz : z.im ≠ 0) (i j : ℕ) :
    Continuous fun q : Vec2 × Vec2 => poleFactor m r₁ τ f z i j q.1 q.2 := by
  have hE : Continuous fun q : Vec2 × Vec2 => ((pairEnergy m q.1 q.2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (contDiff_pairEnergy hm).continuous
  have hM : Continuous fun q : Vec2 × Vec2 => normMono r₁ i j (ofRealVec2 q.2) :=
    (continuous_normMono r₁ i j).comp (continuous_ofRealVec2.comp continuous_snd)
  unfold poleFactor
  exact ((((Complex.continuous_ofReal.comp hf).mul hM).mul
    (Complex.continuous_exp.comp (continuous_const.mul hE)))).div (hE.sub continuous_const)
      fun q => sub_ne_zero_of_im hz _

/-- Uniform bound on the pole factor for a packet whose momenta stay in the working radius. -/
private lemma norm_poleFactor_le {m r₁ τ : ℝ} (hr₁ : 0 < r₁) {f : Vec2 × Vec2 → ℝ} {C : ℝ}
    (hC : ∀ q, ‖f q‖ ≤ C) (hk : ∀ P k, f (P, k) ≠ 0 → cnorm2 (ofRealVec2 k) ≤ r₁) {z : ℂ}
    (hz : z.im ≠ 0) (i j : ℕ) (P k : Vec2) : ‖poleFactor m r₁ τ f z i j P k‖ ≤ C * |z.im|⁻¹ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (P, k))
  by_cases h0 : f (P, k) = 0
  · simp only [poleFactor, h0, Complex.ofReal_zero, zero_mul, zero_div, norm_zero]
    positivity
  · unfold poleFactor
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real]
    have hre : (Complex.I * (τ : ℂ) * ((pairEnergy m P k : ℝ) : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
    refine mul_le_mul ?_ (norm_inv_sub_le hz _) (norm_nonneg _) hC0
    exact (mul_le_mul (hC _) (norm_normMono_le hr₁ i j (hk P k h0)) (norm_nonneg _) hC0).trans_eq
      (mul_one C)

section TestedJump

variable {S : LSZDoubleSystem} (T : TaylorData S) {I₀ : Set ℝ} {rP₀ : ℝ} {κE : ℝ → ℝ}
  {κP : Vec2 → ℝ} {f g : Vec2 × Vec2 → ℝ} {K : Set ℝ} {rP₁ δ : ℝ}

/-- Tested un-cleared amplitude for two packets with oscillating phases. -/
private noncomputable def packetFTest (S : LSZDoubleSystem) (f g : Vec2 × Vec2 → ℝ) (τ : ℝ) (z : ℂ) : ℂ :=
  ∫ q : Vec2 × Vec2, S.FTest z (fun P => ((f (P, q.1) * g (P, q.2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((τ * (pairEnergy S.m P q.1 + pairEnergy S.m P q.2) : ℝ) : ℂ)))
    (ofRealVec2 q.1) (ofRealVec2 q.2)

/-- Clearing the two poles and expanding in the relative momenta. -/
private lemma FTest_eq_integral (hf : PacketCut S.m I₀ rP₀ κE κP f) (hg : PacketCut S.m I₀ rP₀ κE κP g)
    (hp : BoostPatch S.m T.r₁ I₀ rP₀ K rP₁ δ) (hKE : tsupport κE ⊆ K)
    (hKP : tsupport κP ⊆ ball2 rP₁) (hrP₁T : rP₁ ≤ T.rPm) (τ : ℝ) {z : ℂ}
    (hz : z ∈ slitDisk (2 * S.m) T.rs) (him : z.im ≠ 0) (k k' : Vec2) :
    S.FTest z (fun P => ((f (P, k) * g (P, k') : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((τ * (pairEnergy S.m P k + pairEnergy S.m P k') : ℝ) : ℂ)))
        (ofRealVec2 k) (ofRealVec2 k') =
      ∫ y : SpecParam, (poleFactor S.m T.r₁ τ f z y.1.1 y.1.2.1 y.2.2 k *
        poleFactor S.m T.r₁ τ g z y.1.2.2.1 y.1.2.2.2 y.2.2 k') * T.spec.dens z y ∂T.spec.μ := by
  have hm := S.hm_pos
  have havoid : ∀ (P k : Vec2),
      z ≠ comegaPlus S.m P (ofRealVec2 k) + comegaMinus S.m P (ofRealVec2 k) := by
    intro P k h0
    rw [comega_add_eq] at h0
    exact him (by rw [h0, Complex.ofReal_im])
  unfold LSZDoubleSystem.FTest
  rw [sec6_lszDoubleFTest_eq_ATest_algebraic S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J z _ _ _
    fun P _ => ⟨havoid P k, havoid P k'⟩]
  simp only [comega_add_eq]
  set ψ : Vec2 → ℂ := fun P => ((f (P, k) * g (P, k') : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((τ * (pairEnergy S.m P k + pairEnergy S.m P k') : ℝ) : ℂ)) /
      ((((pairEnergy S.m P k : ℝ) : ℂ) - z) * (((pairEnergy S.m P k' : ℝ) : ℂ) - z)) with hψ
  -- The cleared packet as a product of pole factors.
  have hprod : ∀ (α : TaylorIdx) (P : Vec2),
      poleFactor S.m T.r₁ τ f z α.1 α.2.1 P k * poleFactor S.m T.r₁ τ g z α.2.2.1 α.2.2.2 P k' =
        ψ P * (normMono T.r₁ α.1 α.2.1 (ofRealVec2 k) *
          normMono T.r₁ α.2.2.1 α.2.2.2 (ofRealVec2 k')) := by
    intro α P
    have hexp : Complex.exp (Complex.I * ((τ * (pairEnergy S.m P k + pairEnergy S.m P k') : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (τ : ℂ) * ((pairEnergy S.m P k : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (τ : ℂ) * ((pairEnergy S.m P k' : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [hψ, poleFactor]
    rw [hexp]
    push_cast
    simp only [div_eq_mul_inv, mul_inv]
    ring
  by_cases hex : ∃ P, f (P, k) ≠ 0 ∧ g (P, k') ≠ 0
  swap
  · have hzero : ∀ P, ((f (P, k) * g (P, k') : ℝ) : ℂ) = 0 := by
      intro P
      by_contra hne
      refine hex ⟨P, fun h0 => hne (by simp [h0]), fun h0 => hne (by simp [h0])⟩
    have hψ0 : ψ = fun _ => 0 := by
      funext P; simp only [hψ, hzero P, zero_mul, zero_div]
    simp only [hprod]
    rw [hψ0]
    simp [lszDoubleATest]
  obtain ⟨P₀, hf₀, hg₀⟩ := hex
  have hk : cnorm2 (ofRealVec2 k) ≤ T.r₁ := hf.norm_le hp hKE hKP hf₀
  have hk' : cnorm2 (ofRealVec2 k') ≤ T.r₁ := hg.norm_le hp hKE hKP hg₀
  -- Boundedness, measurability, and support of the cleared packet.
  have hψc : Continuous ψ := by
    have h1 : Continuous fun P : Vec2 => ((pairEnergy S.m P k : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((contDiff_pairEnergy hm).continuous.comp (continuous_id.prodMk continuous_const))
    have h2 : Continuous fun P : Vec2 => ((pairEnergy S.m P k' : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((contDiff_pairEnergy hm).continuous.comp (continuous_id.prodMk continuous_const))
    have h3 : Continuous fun P : Vec2 => f (P, k) :=
      hf.hf.continuous.comp (continuous_id.prodMk continuous_const)
    have h4 : Continuous fun P : Vec2 => g (P, k') :=
      hg.hf.continuous.comp (continuous_id.prodMk continuous_const)
    have h5 : Continuous fun P : Vec2 =>
        ((τ * (pairEnergy S.m P k + pairEnergy S.m P k') : ℝ) : ℂ) := by
      push_cast
      exact continuous_const.mul (h1.add h2)
    exact ((Complex.continuous_ofReal.comp (h3.mul h4)).mul
      (Complex.continuous_exp.comp (continuous_const.mul h5))).div
        ((h1.sub continuous_const).mul (h2.sub continuous_const))
        fun P => mul_ne_zero (sub_ne_zero_of_im him _) (sub_ne_zero_of_im him _)
  have hψs : ∀ P, P ∉ ball2 T.rPm → ψ P = 0 := by
    intro P hP
    have : P ∉ tsupport κP := fun h0 => hP (lt_of_lt_of_le (hKP h0) hrP₁T)
    simp only [hψ, hf.f_eq_zero this k, zero_mul, Complex.ofReal_zero, zero_div]
  have hψcs : HasCompactSupport ψ := by
    have hc : HasCompactSupport fun P : Vec2 => f (P, k) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hf.hfc.isCompact.image continuous_fst) fun P hP => ?_
      exact ⟨(P, k), subset_tsupport f hP, rfl⟩
    refine hc.mono fun P hP h0 => hP ?_
    simp only [hψ, h0, zero_mul, Complex.ofReal_zero, zero_div]
  obtain ⟨C, hC⟩ := hψcs.exists_bound_of_continuous hψc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hmain := (T.integral_spec_dens hz (C := C)
    (ψ := fun α P => ψ P * (normMono T.r₁ α.1 α.2.1 (ofRealVec2 k) *
      normMono T.r₁ α.2.2.1 α.2.2.2 (ofRealVec2 k')))
    (fun α => hψc.measurable.mul_const _)
    (fun α P => by
      rw [norm_mul, norm_mul]
      have h1 := norm_normMono_le T.hr₁ α.1 α.2.1 hk
      have h2 := norm_normMono_le T.hr₁ α.2.2.1 α.2.2.2 hk'
      have h3 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      rw [one_mul] at h3
      exact (mul_le_mul (hC P) h3 (by positivity) hC0).trans_eq (mul_one C))
    (fun α P hP => by rw [hψs P hP, zero_mul])).2
  rw [T.hATest z hz (ofRealVec2 k) (ofRealVec2 k') (hk.trans_lt T.hr₁_lt) (hk'.trans_lt T.hr₁_lt)
    ψ C hC0 hψc.measurable hC hψs]
  simp only [hprod]
  refine Eq.trans (tsum_congr fun α => ?_) hmain.symm
  have hr0 : ((T.r₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr T.hr₁.ne'
  set c₀ : ℂ := normMono T.r₁ α.1 α.2.1 (ofRealVec2 k) *
    normMono T.r₁ α.2.2.1 α.2.2.2 (ofRealVec2 k') with hc₀
  have hmono : (ofRealVec2 k).1 ^ α.1 * (ofRealVec2 k).2 ^ α.2.1 * (ofRealVec2 k').1 ^ α.2.2.1 *
      (ofRealVec2 k').2 ^ α.2.2.2 = ((T.r₁ ^ idxDeg α : ℝ) : ℂ) * c₀ := by
    simp only [hc₀, normMono, idxDeg]
    push_cast
    simp only [div_pow, pow_add]
    field_simp
  rw [hmono, mul_assoc]
  congr 1
  rw [mul_add, mul_add, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1
  · congr 1 <;> exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
  · exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)

/-- The tested un-cleared amplitude as a density integral of products of momentum integrals. -/
private lemma packetFTest_eq (hf : PacketCut S.m I₀ rP₀ κE κP f) (hg : PacketCut S.m I₀ rP₀ κE κP g)
    (hp : BoostPatch S.m T.r₁ I₀ rP₀ K rP₁ δ) (hKE : tsupport κE ⊆ K)
    (hKP : tsupport κP ⊆ ball2 rP₁) (hrP₁T : rP₁ ≤ T.rPm) (τ : ℝ) {z : ℂ}
    (hz : z ∈ slitDisk (2 * S.m) T.rs) (him : z.im ≠ 0) :
    packetFTest S f g τ z =
      ∫ y : SpecParam, ((∫ k : Vec2, poleFactor S.m T.r₁ τ f z y.1.1 y.1.2.1 y.2.2 k) *
        ∫ k : Vec2, poleFactor S.m T.r₁ τ g z y.1.2.2.1 y.1.2.2.2 y.2.2 k) *
          T.spec.dens z y ∂T.spec.μ := by
  have hm := S.hm_pos
  have := T.spec.sfin
  have hD := T.spec_dens_integrable hz
  obtain ⟨Cf, hCf⟩ := hf.hfc.exists_bound_of_continuous hf.hf.continuous
  obtain ⟨Cg, hCg⟩ := hg.hfc.exists_bound_of_continuous hg.hf.continuous
  have hbf := fun i j P k => norm_poleFactor_le (τ := τ) T.hr₁ hCf
    (fun P k hne => hf.norm_le hp hKE hKP hne) him i j P k (m := S.m)
  have hbg := fun i j P k => norm_poleFactor_le (τ := τ) T.hr₁ hCg
    (fun P k hne => hg.norm_le hp hKE hKP hne) him i j P k (m := S.m)
  have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf 0)
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0)
  let Q : Set (Vec2 × Vec2) := (Prod.snd '' tsupport f) ×ˢ (Prod.snd '' tsupport g)
  have hQc : IsCompact Q :=
    (hf.hfc.isCompact.image continuous_snd).prod (hg.hfc.isCompact.image continuous_snd)
  let G : (Vec2 × Vec2) → SpecParam → ℂ := fun q y =>
    (poleFactor S.m T.r₁ τ f z y.1.1 y.1.2.1 y.2.2 q.1 *
      poleFactor S.m T.r₁ τ g z y.1.2.2.1 y.1.2.2.2 y.2.2 q.2) * T.spec.dens z y
  have hGm : Measurable fun p : (Vec2 × Vec2) × SpecParam =>
      poleFactor S.m T.r₁ τ f z p.2.1.1 p.2.1.2.1 p.2.2.2 p.1.1 *
        poleFactor S.m T.r₁ τ g z p.2.1.2.2.1 p.2.1.2.2.2 p.2.2.2 p.1.2 := by
    refine measurable_specParam fun α => ?_
    have h1 : Measurable fun p : (Vec2 × Vec2) × (ℝ × Vec2) => (p.2.2, p.1.1) := by fun_prop
    have h2 : Measurable fun p : (Vec2 × Vec2) × (ℝ × Vec2) => (p.2.2, p.1.2) := by fun_prop
    exact ((continuous_poleFactor hm T.r₁ τ hf.hf.continuous him α.1 α.2.1).measurable.comp h1).mul
      ((continuous_poleFactor hm T.r₁ τ hg.hf.continuous him α.2.2.1 α.2.2.2).measurable.comp h2)
  have hGi : Integrable (Function.uncurry G) ((volume : Measure (Vec2 × Vec2)).prod T.spec.μ) := by
    have hdom : Integrable (fun p : (Vec2 × Vec2) × SpecParam =>
        (Q.indicator (fun _ => (Cf * |z.im|⁻¹) * (Cg * |z.im|⁻¹)) p.1 : ℝ) * ‖T.spec.dens z p.2‖)
        ((volume : Measure (Vec2 × Vec2)).prod T.spec.μ) :=
      ((integrableOn_const (hs := hQc.measure_lt_top.ne)).integrable_indicator
        hQc.measurableSet).mul_prod hD.norm
    refine hdom.mono' (hGm.aestronglyMeasurable.mul hD.aestronglyMeasurable.comp_snd)
      (Eventually.of_forall fun p => ?_)
    change ‖(_ * _) * T.spec.dens z p.2‖ ≤ _
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hq : p.1 ∈ Q
    · rw [Set.indicator_of_mem hq, norm_mul]
      exact mul_le_mul (hbf _ _ _ _) (hbg _ _ _ _) (norm_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hq]
      have h0 : f (p.2.2.2, p.1.1) = 0 ∨ g (p.2.2.2, p.1.2) = 0 := by
        by_contra hcon
        push Not at hcon
        exact hq ⟨⟨_, subset_tsupport f hcon.1, rfl⟩, ⟨_, subset_tsupport g hcon.2, rfl⟩⟩
      rcases h0 with h0 | h0 <;> simp [poleFactor, h0]
  have hswap := integral_integral_swap hGi
  have hleft : packetFTest S f g τ z = ∫ q : Vec2 × Vec2, ∫ y, G q y ∂T.spec.μ :=
    integral_congr_ae (Eventually.of_forall fun q =>
      FTest_eq_integral T hf hg hp hKE hKP hrP₁T τ hz him q.1 q.2)
  rw [hleft, hswap]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [G]
  rw [integral_mul_const, Measure.volume_eq_prod]
  congr 1
  exact integral_prod_mul (fun k : Vec2 => poleFactor S.m T.r₁ τ f z y.1.1 y.1.2.1 y.2.2 k)
    (fun k : Vec2 => poleFactor S.m T.r₁ τ g z y.1.2.2.1 y.1.2.2.2 y.2.2 k)

/-- First packet profile on the parameter space with two angles. -/
private noncomputable def profileA (m r₁ : ℝ) (Φ : ℝ × (Vec2 × Vec2) → ℝ) : ℝ → SpecParam × (ℝ × ℝ) → ℂ :=
  fun u y => packetProfile m r₁ Φ u ((y.1.1.1, y.1.1.2.1), (y.1.2.2, y.2.1))

/-- Second packet profile on the parameter space with two angles. -/
private noncomputable def profileB (m r₁ : ℝ) (Φ : ℝ × (Vec2 × Vec2) → ℝ) : ℝ → SpecParam × (ℝ × ℝ) → ℂ :=
  fun u y => packetProfile m r₁ Φ u ((y.1.1.2.2.1, y.1.1.2.2.2), (y.1.2.2, y.2.2))

/-- Multiplication of a profile by the oscillating phase. -/
private noncomputable def phased {Y : Type*} (τ : ℝ) (A : ℝ → Y → ℂ) : ℝ → Y → ℂ :=
  fun u y => Complex.exp (Complex.I * (τ : ℂ) * (u : ℂ)) * A u y

/-- Spectral data of `S` with the two rest-frame angles adjoined. -/
private noncomputable def angSpec : SpecData (SpecParam × (ℝ × ℝ)) := T.spec.lift (angMeas.prod angMeas)

/-- Phased profiles are smooth profiles with the same support window. -/
private lemma phased_admissible {Y : Type*} [MeasurableSpace Y] {A : ℝ → Y → ℂ} {M : ℝ}
    (hA : SmoothProfile A ∧ ∀ u y, u ∉ Set.Icc (-M) M → A u y = 0) (τ : ℝ) :
    SmoothProfile (phased τ A) ∧ ∀ u y, u ∉ Set.Icc (-M) M → phased τ A u y = 0 :=
  ⟨(SmoothProfile.phase τ).mul hA.1, fun u y hu => by simp only [phased, hA.2 u y hu, mul_zero]⟩

omit T in
/-- A packet profile is a smooth profile supported in the energy window. -/
private lemma packetProfile_admissible {r₁ : ℝ} (hf : PacketCut S.m I₀ rP₀ κE κP f)
    (hp : BoostPatch S.m r₁ I₀ rP₀ K rP₁ δ) (hKE : tsupport κE ⊆ K)
    (hKPc : HasCompactSupport κP) (hKP : tsupport κP ⊆ ball2 rP₁) {M : ℝ}
    (hKM : K ⊆ Set.Icc (-M) M) :
    SmoothProfile (packetProfile S.m r₁ (packetAmp S.m κE κP f)) ∧
      ∀ u y, u ∉ Set.Icc (-M) M → packetProfile S.m r₁ (packetAmp S.m κE κP f) u y = 0 := by
  refine ⟨packetProfile_smooth hp hf.contDiff_amp hKPc.isCompact hKP fun u P n hne =>
    ⟨hKE (PacketCut.amp_supp u P n hne).1, (PacketCut.amp_supp u P n hne).2⟩, fun u y hu => ?_⟩
  have : packetAmp S.m κE κP f (u, (y.2.1, angVec y.2.2)) = 0 := by
    by_contra hne; exact hu (hKM (hKE (PacketCut.amp_supp _ _ _ hne).1))
  simp [packetProfile, this]

private lemma profileA_admissible {m r₁ M : ℝ} {Φ : ℝ × (Vec2 × Vec2) → ℝ}
    (h : SmoothProfile (packetProfile m r₁ Φ) ∧
      ∀ u y, u ∉ Set.Icc (-M) M → packetProfile m r₁ Φ u y = 0) :
    SmoothProfile (profileA m r₁ Φ) ∧ ∀ u y, u ∉ Set.Icc (-M) M → profileA m r₁ Φ u y = 0 :=
  ⟨h.1.comp (φ := fun y : SpecParam × (ℝ × ℝ) => ((y.1.1.1, y.1.1.2.1), (y.1.2.2, y.2.1)))
    (by fun_prop), fun u _ hu => h.2 u _ hu⟩

private lemma profileB_admissible {m r₁ M : ℝ} {Φ : ℝ × (Vec2 × Vec2) → ℝ}
    (h : SmoothProfile (packetProfile m r₁ Φ) ∧
      ∀ u y, u ∉ Set.Icc (-M) M → packetProfile m r₁ Φ u y = 0) :
    SmoothProfile (profileB m r₁ Φ) ∧ ∀ u y, u ∉ Set.Icc (-M) M → profileB m r₁ Φ u y = 0 :=
  ⟨h.1.comp (φ := fun y : SpecParam × (ℝ × ℝ) => ((y.1.1.2.2.1, y.1.1.2.2.2), (y.1.2.2, y.2.2)))
    (by fun_prop), fun u _ hu => h.2 u _ hu⟩

/-- At a fixed energy, the pairing of the density with the two transformed packet profiles is the
tested un-cleared amplitude. -/
private lemma integral_slice_eq (hf : PacketCut S.m I₀ rP₀ κE κP f) (hg : PacketCut S.m I₀ rP₀ κE κP g)
    (hp : BoostPatch S.m T.r₁ I₀ rP₀ K rP₁ δ) (hKE : tsupport κE ⊆ K)
    (hKPc : HasCompactSupport κP) (hKP : tsupport κP ⊆ ball2 rP₁) (hrP₁T : rP₁ ≤ T.rPm) {M : ℝ}
    (hKM : K ⊆ Set.Icc (-M) M) (τ : ℝ) {E ε : ℝ} (hEM : E ∈ Set.Icc (-M) M) (hε0 : ε ≠ 0)
    (hε1 : |ε| ≤ 1) (hz : SpecData.cE ε E ∈ slitDisk (2 * S.m) T.rs) :
    ∫ p, (angSpec T).dens (SpecData.cE ε E) p *
        (poleTransform (-ε) (phased τ (profileA S.m T.r₁ (packetAmp S.m κE κP f))) (E, p) *
          poleTransform (-ε) (phased τ (profileB S.m T.r₁ (packetAmp S.m κE κP g))) (E, p))
          ∂(angSpec T).μ = packetFTest S f g τ (SpecData.cE ε E) := by
  have := T.spec.sfin
  have him : (SpecData.cE ε E).im ≠ 0 := by rw [SpecData.cE_im]; exact hε0
  set z := SpecData.cE ε E with hzdef
  obtain ⟨hA, hAs⟩ := phased_admissible
    (profileA_admissible (packetProfile_admissible hf hp hKE hKPc hKP hKM)) τ
  obtain ⟨hB, hBs⟩ := phased_admissible
    (profileB_admissible (packetProfile_admissible hg hp hKE hKPc hKP hKM)) τ
  obtain ⟨PA, hPA0, hPA⟩ := exists_poleTransform_bound hA hAs
  obtain ⟨PB, hPB0, hPB⟩ := exists_poleTransform_bound hB hBs
  have hs : -ε ≠ 0 := neg_ne_zero.mpr hε0
  have hs1 : |-ε| ≤ 1 := by rw [abs_neg]; exact hε1
  let aa : SpecParam → ℝ → ℂ := fun y θ => ∫ u : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (u : ℂ)) *
    packetProfile S.m T.r₁ (packetAmp S.m κE κP f) u ((y.1.1, y.1.2.1), (y.2.2, θ)) / ((u : ℂ) - z)
  let bb : SpecParam → ℝ → ℂ := fun y θ => ∫ u : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (u : ℂ)) *
    packetProfile S.m T.r₁ (packetAmp S.m κE κP g) u ((y.1.2.2.1, y.1.2.2.2), (y.2.2, θ)) /
      ((u : ℂ) - z)
  have ha : ∀ p : SpecParam × (ℝ × ℝ),
      poleTransform (-ε) (phased τ (profileA S.m T.r₁ (packetAmp S.m κE κP f))) (E, p) =
        aa p.1 p.2.1 := fun p => poleTransform_eq _ ε E p
  have hb : ∀ p : SpecParam × (ℝ × ℝ),
      poleTransform (-ε) (phased τ (profileB S.m T.r₁ (packetAmp S.m κE κP g))) (E, p) =
        bb p.1 p.2.2 := fun p => poleTransform_eq _ ε E p
  have hmA : Measurable fun p : SpecParam × (ℝ × ℝ) =>
      poleTransform (-ε) (phased τ (profileA S.m T.r₁ (packetAmp S.m κE κP f))) (E, p) :=
    (measurable_poleTransform hA (-ε)).comp measurable_prodMk_left
  have hmB : Measurable fun p : SpecParam × (ℝ × ℝ) =>
      poleTransform (-ε) (phased τ (profileB S.m T.r₁ (packetAmp S.m κE κP g))) (E, p) :=
    (measurable_poleTransform hB (-ε)).comp measurable_prodMk_left
  have hDi : Integrable (fun p : SpecParam × (ℝ × ℝ) => T.spec.dens z p.1)
      (T.spec.μ.prod (angMeas.prod angMeas)) := (T.spec_dens_integrable hz).comp_fst _
  have hint : Integrable (fun p : SpecParam × (ℝ × ℝ) =>
      T.spec.dens z p.1 * (aa p.1 p.2.1 * bb p.1 p.2.2)) (T.spec.μ.prod (angMeas.prod angMeas)) := by
    have h1 := hDi.bdd_mul (c := PA * PB) (hmA.mul hmB).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        refine (norm_mul _ _).trans_le ?_
        exact mul_le_mul (hPA (-ε) hs hs1 (E, p) hEM) (hPB (-ε) hs hs1 (E, p) hEM)
          (norm_nonneg _) hPA0)
    refine h1.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.mul_apply]
    rw [ha p, hb p]
    ring
  simp only [ha, hb]
  change ∫ p : SpecParam × (ℝ × ℝ), T.spec.dens z p.1 * (aa p.1 p.2.1 * bb p.1 p.2.2)
    ∂(T.spec.μ.prod (angMeas.prod angMeas)) = _
  rw [integral_prod _ hint, packetFTest_eq T hf hg hp hKE hKP hrP₁T τ hz him]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [integral_const_mul, integral_prod_mul (fun θ => aa y θ) (fun θ => bb y θ),
    integral_angle_poleTransform hf hp hKE hKPc hKP hKM τ him y.1.1 y.1.2.1 y.2.2,
    integral_angle_poleTransform hg hp hKE hKPc hKP hKM τ him y.1.2.2.1 y.1.2.2.2 y.2.2]
  ring

/-- Integrability of a kernel against two transformed profiles. -/
private lemma integrable_polePair {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {A B : ℝ → Y → ℂ}
    {M s : ℝ} (hA : SmoothProfile A) (hB : SmoothProfile B)
    (hAs : ∀ u y, u ∉ Set.Icc (-M) M → A u y = 0) (hBs : ∀ u y, u ∉ Set.Icc (-M) M → B u y = 0)
    (hs : s ≠ 0) (hs1 : |s| ≤ 1) {X : ℝ × Y → ℂ}
    (hX : Integrable X ((volume : Measure ℝ).prod μ))
    (hXs : ∀ x : ℝ × Y, x.1 ∉ Set.Icc (-M) M → X x = 0) :
    Integrable (fun x => X x * (poleTransform s A x * poleTransform s B x))
      ((volume : Measure ℝ).prod μ) := by
  obtain ⟨PA, hPA0, hPA⟩ := exists_poleTransform_bound hA hAs
  obtain ⟨PB, hPB0, hPB⟩ := exists_poleTransform_bound hB hBs
  refine (hX.norm.const_mul (PA * PB)).mono' (hX.aestronglyMeasurable.mul
    ((measurable_poleTransform hA s).mul (measurable_poleTransform hB s)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x.1 ∈ Set.Icc (-M) M
  · rw [norm_mul, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hPA s hs hs1 x hx) (hPB s hs hs1 x hx) (norm_nonneg _) hPA0) (norm_nonneg _)
  · simp [hXs x hx]

/-- The regularized double-pole pairing is the energy integral of the tested amplitude. -/
private lemma polePair_eq_energy_integral (hf : PacketCut S.m I₀ rP₀ κE κP f)
    (hg : PacketCut S.m I₀ rP₀ κE κP g)
    (hp : BoostPatch S.m T.r₁ I₀ rP₀ K rP₁ δ) (hKE : tsupport κE ⊆ K)
    (hKPc : HasCompactSupport κP) (hKP : tsupport κP ⊆ ball2 rP₁) (hrP₁T : rP₁ ≤ T.rPm) {a b M : ℝ}
    (hab : a ≤ b) (hW : EnergyWindow T.spec a b δ M) (hKab : K ⊆ Set.Icc a b) {w : ℝ → ℂ}
    (hw : EnergyWeight a b w) (τ : ℝ) {ε : ℝ} (hε0 : ε ≠ 0) (hε : |ε| ≤ δ) :
    Integrable (fun E : ℝ => w E * packetFTest S f g τ (SpecData.cE ε E)) ∧
    polePair (angSpec T).μ (-ε) (phased τ (profileA S.m T.r₁ (packetAmp S.m κE κP f)))
        (phased τ (profileB S.m T.r₁ (packetAmp S.m κE κP g)))
        (fun x => w x.1 * (angSpec T).kD a b ε x) =
      ∫ E : ℝ, w E * packetFTest S f g τ (SpecData.cE ε E) := by
  have hKM : K ⊆ Set.Icc (-M) M := hKab.trans hW.hM
  have hε1 : |ε| ≤ 1 := hε.trans hW.hδ1
  obtain ⟨hA, hAs⟩ := phased_admissible
    (profileA_admissible (packetProfile_admissible hf hp hKE hKPc hKP hKM)) τ
  obtain ⟨hB, hBs⟩ := phased_admissible
    (profileB_admissible (packetProfile_admissible hg hp hKE hKPc hKP hKM)) τ
  have hW' : EnergyWindow (angSpec T) a b δ M := T.spec.lift_window _ hW
  have hsf := (angSpec T).sfin
  have hX := (hw.integrable_mul ((angSpec T).integrable_kD hab hW' hε0 hε)).1
  have hXs : ∀ x : ℝ × (SpecParam × (ℝ × ℝ)), x.1 ∉ Set.Icc (-M) M →
      w x.1 * (angSpec T).kD a b ε x = 0 := fun x hx => by
    rw [hw.supp x.1 fun h0 => hx (hW.hM h0), zero_mul]
  have hint := integrable_polePair hA hB hAs hBs (neg_ne_zero.mpr hε0)
    (by rw [abs_neg]; exact hε1) hX hXs
  have hslice : ∀ E : ℝ, ∫ p, (w E * (angSpec T).kD a b ε (E, p)) *
      (poleTransform (-ε) (phased τ (profileA S.m T.r₁ (packetAmp S.m κE κP f))) (E, p) *
        poleTransform (-ε) (phased τ (profileB S.m T.r₁ (packetAmp S.m κE κP g))) (E, p))
        ∂(angSpec T).μ = w E * packetFTest S f g τ (SpecData.cE ε E) := by
    intro E
    by_cases hE : E ∈ Set.Icc a b
    · have hz : SpecData.cE ε E ∈ slitDisk (2 * S.m) T.rs := by
        refine ⟨T.spec.cE_mem hW hE hε, fun hbad => ?_⟩
        have := hbad.1
        rw [SpecData.cE_im] at this
        exact hε0 this
      rw [← integral_slice_eq T hf hg hp hKE hKPc hKP hrP₁T hKM τ (hW.hM hE) hε0 hε1 hz,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [SpecData.kD, Set.indicator_of_mem hE]
      ring
    · simp [hw.supp E hE]
  have h1 := hint.integral_prod_left
  simp only [hslice] at h1
  refine ⟨h1, ?_⟩
  unfold polePair
  rw [integral_prod _ hint]
  exact integral_congr_ae (Eventually.of_forall hslice)

end TestedJump

end

section

section PoleRepresentation

variable {S : LSZDoubleSystem} (T : TaylorData S) {I₀ : Set ℝ} {rP₀ : ℝ} {κE : ℝ → ℝ}
  {κP : Vec2 → ℝ} {f g : Vec2 × Vec2 → ℝ} {K : Set ℝ} {rP₁ δ : ℝ}

/-- Joint energy-momentum test of the upper boundary at fixed angles. -/
private noncomputable def jointTest (m c : ℝ) (η : ℝ → ℝ) (f g : Vec2 × Vec2 → ℝ) (θ₁ θ₂ : ℝ) :
    ℝ → Vec2 → ℝ := fun E P =>
  (η E * Real.exp (-c * E) * boostJac m E P θ₁) * (η E * Real.exp (-c * E) * boostJac m E P θ₂) *
    f (P, boostK m E P (Real.cos θ₁, Real.sin θ₁)) * g (P, boostK m E P (Real.cos θ₂, Real.sin θ₂))

/-- Real energy weight `η(E)² e^{-2cE}`. -/
private noncomputable def jumpWeight (c : ℝ) (η : ℝ → ℝ) (E : ℝ) : ℝ := η E ^ 2 * Real.exp (-2 * c * E)

private lemma jointTest_eq (hf : PacketCut S.m I₀ rP₀ κE κP f) (hg : PacketCut S.m I₀ rP₀ κE κP g)
    (c : ℝ) {η : ℝ → ℝ} (hη : ∀ E, E ∉ I₀ → η E = 0) (θ₁ θ₂ E : ℝ) (P : Vec2) :
    jointTest S.m c η f g θ₁ θ₂ E P = jumpWeight c η E *
      (packetAmp S.m κE κP f (E, (P, angVec θ₁)) * packetAmp S.m κE κP g (E, (P, angVec θ₂))) := by
  unfold jointTest jumpWeight
  by_cases hE : E ∈ I₀
  swap
  · rw [hη E hE]; ring
  by_cases hP : P ∈ tsupport κP
  swap
  · have h1 : packetAmp S.m κE κP f (E, (P, angVec θ₁)) = 0 := by
      by_contra hne; exact hP (PacketCut.amp_supp _ _ _ hne).2
    rw [hf.f_eq_zero hP, h1]; ring
  · have hP₀ := hf.hκPs hP
    rw [hf.amp_eq hE hP₀, hg.amp_eq hE hP₀]
    have hexp : Real.exp (-2 * c * E) = Real.exp (-c * E) * Real.exp (-c * E) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    unfold angVec
    ring

/-- The diagonal value of the pair test on the angular parameter space is the fixed-angle test. -/
private lemma pairTest_zero_eq (hf : PacketCut S.m I₀ rP₀ κE κP f) (hg : PacketCut S.m I₀ rP₀ κE κP g)
    (hp : BoostPatch S.m T.r₁ I₀ rP₀ K rP₁ δ) (hKP : tsupport κP ⊆ ball2 rP₁) (c : ℝ) {η : ℝ → ℝ}
    (hηs : tsupport η ⊆ I₀) (E : ℝ) (y : SpecParam) (θ : ℝ × ℝ) :
    pairTest (fun E => ((jumpWeight c η E : ℝ) : ℂ))
        (profileA S.m T.r₁ (packetAmp S.m κE κP f)) (profileB S.m T.r₁ (packetAmp S.m κE κP g))
        (0, 0) E (y, θ) =
      angTest S.m T.r₁ (fun E P => ((jointTest S.m c η f g θ.1 θ.2 E P : ℝ) : ℂ)) θ.1 θ.2 0 E y := by
  have hη0 : ∀ E, E ∉ I₀ → η E = 0 := fun E hE =>
    image_eq_zero_of_notMem_tsupport fun h => hE (hηs h)
  unfold pairTest angTest
  dsimp only
  rw [jointTest_eq hf hg c hη0]
  simp only [profileA, profileB, packetProfile, add_zero, SpecData.cE_zero, angMono]
  by_cases hE : E ∈ I₀
  swap
  · have : jumpWeight c η E = 0 := by unfold jumpWeight; rw [hη0 E hE]; ring
    rw [this]
    simp
  by_cases hP : y.2.2 ∈ tsupport κP
  swap
  · have h1 : packetAmp S.m κE κP f (E, (y.2.2, angVec θ.1)) = 0 := by
      by_contra hne; exact hP (PacketCut.amp_supp _ _ _ hne).2
    rw [h1]
    simp
  · rw [hp.real_eq (hKP hP) θ.1 hE, hp.real_eq (hKP hP) θ.2 hE]
    push_cast
    ring

end PoleRepresentation

end

end IsingNontrivialScattering.Proofs

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-- Section 6.3 pole-series representation of the actual jump `testedJump S c η f g τ ε` of
`S.FTest` as `ε → 0⁺`, tying `U (0, 0)` directly to `upperBoundary S` over `(-π, π]²`. -/
theorem sec6_testedJump_pole_representation (S : LSZDoubleSystem) :
    ∃ (eps_eff rP_eff : ℝ), 0 < eps_eff ∧ 0 < rP_eff ∧
      ∀ (I₀ : Set ℝ) (rP₀ : ℝ), rP₀ ≤ rP_eff → IsPhysicalPatch S.m eps_eff I₀ rP₀ →
      ∀ (c : ℝ) (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I₀ →
      ∀ (f g : Vec2 × Vec2 → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ContDiff ℝ ∞ g → HasCompactSupport g →
        (∀ P k, (P, k) ∈ tsupport f → P ∈ ball2 rP₀ ∧
          omega S.m (add2 (smul2 (1 / 2) P) k) + omega S.m (sub2 (smul2 (1 / 2) P) k) ∈ I₀) →
        (∀ P k, (P, k) ∈ tsupport g → P ∈ ball2 rP₀ ∧
          omega S.m (add2 (smul2 (1 / 2) P) k) + omega S.m (sub2 (smul2 (1 / 2) P) k) ∈ I₀) →
        ∃ (U D : ℝ × ℝ → ℂ), ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
          ContDiff ℝ ∞ D ∧ HasCompactSupport D ∧
          U (0, 0) =
            (∫ θ₁ in Set.Ioc (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioc (-Real.pi) Real.pi,
              let W : ℝ → Vec2 → ℝ → ℝ := fun E P θ => η E * Real.exp (-c * E) * boostJac S.m E P θ
              upperBoundary S (fun E P => W E P θ₁ * W E P θ₂ *
                f (P, boostK S.m E P (Real.cos θ₁, Real.sin θ₁)) *
                g (P, boostK S.m E P (Real.cos θ₂, Real.sin θ₂))) θ₁ θ₂) ∧
          ∀ τ : ℝ, Tendsto (fun ε : ℝ => testedJump S c η f g τ ε)
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (((2 * Real.pi : ℂ) ^ 6 * (2 * Real.pi * Complex.I))⁻¹ *
              (poleMinus2D U τ - polePlus2D D τ))) := by
  obtain ⟨T⟩ := exists_taylorData S
  obtain ⟨eps_eff, heps, hwin⟩ := exists_window S T
  refine ⟨eps_eff, T.rPm, heps, T.hrPm, ?_⟩
  intro I₀ rP₀ hrP₀ hpatch c η hη hηc hηs f g hf hfc hg hgc hfs hgs
  have hm := S.hm_pos
  have hpos : ∀ E ∈ I₀, 0 < E := fun E hE => by linarith [(hpatch.2.2.1 hE).1]
  have hphys := hpatch.2.2.2.2
  have hEc : Continuous fun q : Vec2 × Vec2 => pairEnergy S.m q.1 q.2 :=
    (contDiff_pairEnergy hm).continuous
  -- Cutoffs equal to one on the energy and momentum supports of both packets.
  obtain ⟨κE, hκE, hκEc, hκEs, hκE1⟩ := exists_cutoff_one
    ((hfc.isCompact.image hEc).union (hgc.isCompact.image hEc)) hpatch.1 (by
      rintro E (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact (hfs q.1 q.2 hq).2
      · exact (hgs q.1 q.2 hq).2)
  obtain ⟨κP, hκP, hκPc, hκPs, hκP1⟩ := exists_cutoff_one
    ((hfc.isCompact.image continuous_fst).union (hgc.isCompact.image continuous_fst))
    (isOpen_ball2' rP₀) (by
      rintro P (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact (hfs q.1 q.2 hq).1
      · exact (hgs q.1 q.2 hq).1)
  have hcf : PacketCut S.m I₀ rP₀ κE κP f :=
    { hm := hm, hI := hpatch.1, hpos := hpos, hphys := hphys, hκE := hκE, hκEs := hκEs
      hκP := hκP, hκPs := hκPs, hf := hf, hfc := hfc
      hfs := fun P k hne => hfs P k (subset_tsupport f hne)
      hone := fun P k hne => ⟨hκE1 _ (Or.inl ⟨(P, k), subset_tsupport f hne, rfl⟩),
        hκP1 _ (Or.inl ⟨(P, k), subset_tsupport f hne, rfl⟩)⟩ }
  have hcg : PacketCut S.m I₀ rP₀ κE κP g :=
    { hm := hm, hI := hpatch.1, hpos := hpos, hphys := hphys, hκE := hκE, hκEs := hκEs
      hκP := hκP, hκPs := hκPs, hf := hg, hfc := hgc
      hfs := fun P k hne => hgs P k (subset_tsupport g hne)
      hone := fun P k hne => ⟨hκE1 _ (Or.inr ⟨(P, k), subset_tsupport g hne, rfl⟩),
        hκP1 _ (Or.inr ⟨(P, k), subset_tsupport g hne, rfl⟩)⟩ }
  obtain ⟨K, rP₁, δ, a, b, M, hK₀, hrP₁, hrP₁T, hKP, hp, hab, hKab, hW⟩ :=
    hwin I₀ rP₀ hrP₀ hpatch (tsupport κE ∪ tsupport η) (tsupport κP)
      (hκEc.isCompact.union hηc.isCompact) (Set.union_subset hκEs hηs) hκPc.isCompact hκPs
  have hKE : tsupport κE ⊆ K := Set.subset_union_left.trans hK₀
  have hKη : tsupport η ⊆ K := Set.subset_union_right.trans hK₀
  have hKM : K ⊆ Set.Icc (-M) M := hKab.trans hW.hM
  -- Profiles, energy weight, and spectral data with the two angles.
  set Φf := packetAmp S.m κE κP f with hΦf
  set Φg := packetAmp S.m κE κP g with hΦg
  obtain ⟨hA, hAs⟩ : SmoothProfile (profileA S.m T.r₁ Φf) ∧
      ∀ u y, u ∉ Set.Icc (-M) M → profileA S.m T.r₁ Φf u y = 0 :=
    profileA_admissible (packetProfile_admissible hcf hp hKE hκPc hKP hKM)
  obtain ⟨hB, hBs⟩ : SmoothProfile (profileB S.m T.r₁ Φg) ∧
      ∀ u y, u ∉ Set.Icc (-M) M → profileB S.m T.r₁ Φg u y = 0 :=
    profileB_admissible (packetProfile_admissible hcg hp hKE hκPc hKP hKM)
  let w : ℝ → ℂ := fun E => ((jumpWeight c η E : ℝ) : ℂ)
  have hJsm : ContDiff ℝ ∞ (jumpWeight c η) :=
    (hη.pow 2).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hw : EnergyWeight a b w := by
    refine ⟨Complex.ofRealCLM.contDiff.comp hJsm, fun E hE => ?_⟩
    have : η E = 0 := image_eq_zero_of_notMem_tsupport fun h => hE (hKab (hKη h))
    simp [w, jumpWeight, this]
  have hW' : EnergyWindow (angSpec T) a b δ M := T.spec.lift_window _ hW
  have hσ1 : |(1 : ℝ)| ≤ 1 := by simp
  have hσ2 : |(-1 : ℝ)| ≤ 1 := by simp
  have hcs : ∀ σ : ℝ, |σ| ≤ 1 → HasCompactSupport
      ((angSpec T).pairBdry a b σ w (profileA S.m T.r₁ Φf) (profileB S.m T.r₁ Φg)) := by
    intro σ hσ
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -(2 * M)) (b := 2 * M)).prod (isCompact_Icc (a := -(2 * M)) (b := 2 * M)))
      fun p hp' => ?_
    by_contra hn
    refine hp' ((angSpec T).pairBdry_eq_zero hab hW' hσ hw hA hB hAs hBs p ?_)
    by_contra hcon
    push Not at hcon
    exact hn ⟨hcon.1, hcon.2⟩
  refine ⟨(angSpec T).pairBdry a b 1 w (profileA S.m T.r₁ Φf) (profileB S.m T.r₁ Φg),
    (angSpec T).pairBdry a b (-1) w (profileA S.m T.r₁ Φf) (profileB S.m T.r₁ Φg),
    (angSpec T).contDiff_pairBdry hab hW' hσ1 hw hA hB, hcs 1 hσ1,
    (angSpec T).contDiff_pairBdry hab hW' hσ2 hw hA hB, hcs (-1) hσ2, ?_, fun τ => ?_⟩
  · -- Diagonal value: Fubini in the angles and the boundary formula at fixed angles.
    have hT := energyTest_pair hw hA hB (0, 0)
    have hη0 : ∀ E, E ∉ I₀ → η E = 0 := fun E hE =>
      image_eq_zero_of_notMem_tsupport fun h => hE (hηs h)
    have hjs : ∀ θ₁ θ₂ E P, jointTest S.m c η f g θ₁ θ₂ E P ≠ 0 → E ∈ K ∧ P ∈ tsupport κP := by
      intro θ₁ θ₂ E P hne
      rw [jointTest_eq hcf hcg c hη0] at hne
      have h1 := left_ne_zero_of_mul hne
      have h2 := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
      refine ⟨hKη (subset_tsupport η fun h0 => h1 ?_), (PacketCut.amp_supp _ _ _ h2).2⟩
      simp [jumpWeight, h0]
    have hjsm : ∀ θ₁ θ₂, SmoothProfile
        (fun (E : ℝ) (P : Vec2) => ((jointTest S.m c η f g θ₁ θ₂ E P : ℝ) : ℂ)) := by
      intro θ₁ θ₂
      refine smoothProfile_of_box (Ψ := fun q => jointTest S.m c η f g θ₁ θ₂ q.1 q.2) ?_ hp.hKc
        hκPc.isCompact (hjs θ₁ θ₂)
      simp only [jointTest_eq hcf hcg c hη0]
      have hin : ∀ n : Vec2, ContDiff ℝ ∞ fun q : ℝ × Vec2 => (q.1, (q.2, n)) := fun n =>
        contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
      exact (hJsm.comp contDiff_fst).mul
        ((hcf.contDiff_amp.comp (hin _)).mul (hcg.contDiff_amp.comp (hin _)))
    -- Boundary value at fixed angles.
    have hbd : ∀ θ : ℝ × ℝ, T.spec.bdry a b 1
        (fun E y => pairTest w (profileA S.m T.r₁ Φf) (profileB S.m T.r₁ Φg) (0, 0) E (y, θ))
        (fun E y => pairTest₁ w (profileA S.m T.r₁ Φf) (profileB S.m T.r₁ Φg) (0, 0) E (y, θ)) =
        upperBoundary S (jointTest S.m c η f g θ.1 θ.2) θ.1 θ.2 := by
      intro θ
      have hs' : ∀ E P, (((jointTest S.m c η f g θ.1 θ.2 E P : ℝ) : ℂ)) ≠ 0 →
          E ∈ K ∧ P ∈ tsupport κP := fun E P hne =>
        hjs θ.1 θ.2 E P (fun h0 => hne (by rw [h0, Complex.ofReal_zero]))
      have h0 : |(0 : ℝ)| ≤ δ := by simpa using hp.hδ.le
      have hang := hp.energyTest_ang (hjsm θ.1 θ.2) hKP hs' hKab θ.1 θ.2 h0
      have e1 : ∀ E y, pairTest w (profileA S.m T.r₁ Φf) (profileB S.m T.r₁ Φg) (0, 0) E (y, θ) =
          angTest S.m T.r₁ (fun E P => ((jointTest S.m c η f g θ.1 θ.2 E P : ℝ) : ℂ))
            θ.1 θ.2 0 E y := fun E y => pairTest_zero_eq T hcf hcg hp hKP c hηs E y θ
      have e2 : ∀ E y, pairTest₁ w (profileA S.m T.r₁ Φf) (profileB S.m T.r₁ Φg) (0, 0) E (y, θ) =
          angTest₁ S.m T.r₁ (fun E P => ((jointTest S.m c η f g θ.1 θ.2 E P : ℝ) : ℂ))
            θ.1 θ.2 0 E y := by
        intro E y
        have h1 := hT.hd (y, θ) E
        simp only [e1] at h1
        exact h1.unique (hang.hd y E)
      obtain ⟨rate, hrate, hle⟩ := T.exists_boundary_rate hp hrP₁ hrP₁T hab hW hKab
        (hjsm θ.1 θ.2) hKP (hjs θ.1 θ.2)
      simp only [e1, e2]
      exact (upperBoundary_eq (TaylorData.tendsto_of_rate hp.hδ hrate (hle θ.1 θ.2))).symm
    have hlift := T.spec.lift_bdry (angMeas.prod angMeas) hab hW hσ1 hT
    simp only [hbd] at hlift
    have hint : Integrable (fun θ : ℝ × ℝ =>
        upperBoundary S (jointTest S.m c η f g θ.1 θ.2) θ.1 θ.2) (angMeas.prod angMeas) := by
      have h0 : |(0 : ℝ)| ≤ δ := by simpa using hp.hδ.le
      obtain ⟨i1, -⟩ := T.spec.integral_lift (angMeas.prod angMeas)
        (hT.integrable ((angSpec T).integrable_kX hab hW' h0)).1
      obtain ⟨i2, -⟩ := T.spec.integral_lift (angMeas.prod angMeas)
        (hT.integrable ((angSpec T).integrable_kZ0 hW'.hM hσ1)).2
      exact (i1.add i2).congr (Eventually.of_forall fun θ => hbd θ)
    rw [integral_prod _ hint] at hlift
    exact hlift
  · -- The regularized jump converges to the difference of the two pole functionals.
    have hside₁ : IsSide 1 (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := Or.inl ⟨rfl, rfl⟩
    have hside₂ : IsSide (-1) (nhdsWithin (0 : ℝ) (Set.Iio 0)) := Or.inr ⟨rfl, rfl⟩
    let wτ : ℝ → ℂ := fun E => w E * Complex.exp (-(Complex.I * ((2 * τ * E : ℝ) : ℂ)))
    have hwτ : EnergyWeight a b wτ := hw.phase τ
    let J : ℝ → ℂ := fun ε => ∫ E : ℝ, wτ E * packetFTest S f g τ (SpecData.cE ε E)
    have hJ : ∀ ε : ℝ, ε ≠ 0 → |ε| ≤ δ →
        Integrable (fun E : ℝ => wτ E * packetFTest S f g τ (SpecData.cE ε E)) ∧
        polePair (angSpec T).μ (-ε) (phased τ (profileA S.m T.r₁ Φf))
          (phased τ (profileB S.m T.r₁ Φg)) (fun x => wτ x.1 * (angSpec T).kD a b ε x) = J ε :=
      fun ε hε0 hε =>
        polePair_eq_energy_integral T hcf hcg hp hKE hκPc hKP hrP₁T hab hW hKab hwτ τ hε0 hε
    have hlim₁ : Tendsto J (nhdsWithin 0 (Set.Ioi 0)) (nhds (poleMinus2D
        ((angSpec T).pairBdry a b 1 w (profileA S.m T.r₁ Φf) (profileB S.m T.r₁ Φg)) τ)) := by
      have h1 := (angSpec T).tendsto_polePair_phase hside₁ hab hW' hw hA hB hAs hBs τ
      simp only [pole2, ite_true] at h1
      refine h1.congr' ?_
      filter_upwards [hside₁.eventually_small hp.hδ] with ε hε
      exact (hJ ε hε.1 hε.2).2
    have hlim₂ : Tendsto J (nhdsWithin 0 (Set.Iio 0)) (nhds (polePlus2D
        ((angSpec T).pairBdry a b (-1) w (profileA S.m T.r₁ Φf) (profileB S.m T.r₁ Φg)) τ)) := by
      have h1 := (angSpec T).tendsto_polePair_phase hside₂ hab hW' hw hA hB hAs hBs τ
      have hne : ¬ ((-1 : ℝ) = 1) := by norm_num
      simp only [pole2, hne, ite_false] at h1
      refine h1.congr' ?_
      filter_upwards [hside₂.eventually_small hp.hδ] with ε hε
      exact (hJ ε hε.1 hε.2).2
    have hneg : Tendsto (fun ε : ℝ => -ε) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Iio 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous fun ε : ℝ => -ε := continuous_neg
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have : (0 : ℝ) < ε := hε
        change -ε < 0
        linarith
    refine ((hlim₁.sub (hlim₂.comp hneg)).const_mul _).congr' ?_
    filter_upwards [hside₁.eventually_small hp.hδ] with ε hε
    have hε' : -ε ≠ 0 ∧ |-ε| ≤ δ := ⟨neg_ne_zero.mpr hε.1, by rw [abs_neg]; exact hε.2⟩
    have hsub := integral_sub (hJ ε hε.1 hε.2).1 (hJ (-ε) hε'.1 hε'.2).1
    unfold testedJump
    dsimp only
    congr 1
    refine hsub.symm.trans (integral_congr_ae (Eventually.of_forall fun E => ?_))
    have hzE : (E : ℂ) - (ε : ℂ) * Complex.I = SpecData.cE (-ε) E := by
      unfold SpecData.cE; push_cast; ring
    dsimp only
    rw [hzE, ← mul_sub]
    rfl

/-- Periodic `2πℤ`-shift bridge connecting an integral over `(-π, π]` of a `2π`-periodic
`θ`-function to an integral over `ℝ` against a compactly supported test on `ℝ`. -/
theorem sec6_circle_to_line_periodic_sum
    (F : ℝ → ℂ) (hF_per : ∀ θ : ℝ, F (θ + 2 * Real.pi) = F θ)
    (hF_int : IntegrableOn F (Set.Ioc (-Real.pi) Real.pi) volume)
    (h : ℝ → ℝ) (hh_cont : Continuous h) (hh_supp : HasCompactSupport h) :
    ∫ θ : ℝ, (h θ : ℂ) * F θ =
      ∫ θ in Set.Ioc (-Real.pi) Real.pi,
        ((∑' n : ℤ, h (θ + (n : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * F θ := by
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hpi := Real.pi_pos
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hper : Function.Periodic F (2 * Real.pi) := hF_per
  -- The support of `h` lies in a bounded window, met by finitely many translates of the circle.
  obtain ⟨R, hR⟩ := hh_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hzero : ∀ θ : ℝ, R < |θ| → h θ = 0 := by
    intro θ hθ
    by_contra hne
    have := hR (subset_tsupport h hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (R + 1)
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  have hout : ∀ n : ℤ, n ∉ s → ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi,
      h (θ + (n : ℝ) * (2 * Real.pi)) = 0 := by
    intro n hn θ hθ
    refine hzero _ ?_
    have hn' : (N : ℤ) < |n| := by
      by_contra hle
      push Not at hle
      exact hn (Finset.mem_Icc.mpr (abs_le.mp hle))
    have hn1 : (N : ℝ) + 1 ≤ |(n : ℝ)| := by
      have : (N : ℤ) + 1 ≤ |n| := hn'
      exact_mod_cast this
    have h1 : |(n : ℝ) * (2 * Real.pi)| = |(n : ℝ)| * (2 * Real.pi) := by
      rw [abs_mul, abs_of_pos hT]
    have h2 : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
    have h3 : |(n : ℝ) * (2 * Real.pi)| ≤ |θ + (n : ℝ) * (2 * Real.pi)| + |θ| := by
      have h4 := abs_sub (θ + (n : ℝ) * (2 * Real.pi)) θ
      rwa [add_sub_cancel_left] at h4
    have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [Real.pi_gt_three]
  -- Integrability of the product on the line.
  have hFloc : ∀ a b : ℝ, IntervalIntegrable F volume a b := by
    intro a b
    refine hper.intervalIntegrable hT.ne' (t := -Real.pi) ?_ a b
    rw [hend, intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hF_int
  obtain ⟨C, hC⟩ := hh_supp.exists_bound_of_continuous hh_cont
  have hint : Integrable fun θ : ℝ => (h θ : ℂ) * F θ := by
    have hwin : IntegrableOn F (Set.Ioc (-(|R| + 1)) (|R| + 1)) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [abs_nonneg R])]
      exact hFloc _ _
    have h1 : IntegrableOn (fun θ : ℝ => (h θ : ℂ) * F θ) (Set.Ioc (-(|R| + 1)) (|R| + 1)) :=
      hwin.bdd_mul (c := C) (Complex.continuous_ofReal.comp hh_cont).aestronglyMeasurable
        (Eventually.of_forall fun θ => by rw [Complex.norm_real]; exact hC θ)
    refine h1.integrable_of_forall_notMem_eq_zero fun θ hθ => ?_
    rw [hzero θ ?_, Complex.ofReal_zero, zero_mul]
    by_contra hle
    push Not at hle
    have h2 := abs_le.mp (hle.trans (le_abs_self R))
    exact hθ ⟨by linarith [h2.1], by linarith [h2.2]⟩
  -- Split the line into translates of the circle and shift each piece back.
  have hshift : ∀ n : ℤ,
      ∫ θ in Set.Ioc (-Real.pi + n • (2 * Real.pi)) (-Real.pi + (n + 1) • (2 * Real.pi)),
        (h θ : ℂ) * F θ =
      ∫ θ in Set.Ioc (-Real.pi) Real.pi, (h (θ + (n : ℝ) * (2 * Real.pi)) : ℂ) * F θ := by
    intro n
    have hn1 : -Real.pi + n • (2 * Real.pi) = -Real.pi + (n : ℝ) * (2 * Real.pi) := by
      rw [zsmul_eq_mul]
    have hn2 : -Real.pi + (n + 1) • (2 * Real.pi) = Real.pi + (n : ℝ) * (2 * Real.pi) := by
      rw [zsmul_eq_mul]; push_cast; ring
    rw [hn1, hn2, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_comp_add_right (fun θ => (h θ : ℂ) * F θ)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hF' : F (θ + (n : ℝ) * (2 * Real.pi)) = F θ := hper.int_mul n θ
    rw [hF']
  have hmain : ∫ θ : ℝ, (h θ : ℂ) * F θ =
      ∑' n : ℤ, ∫ θ in Set.Ioc (-Real.pi) Real.pi,
        (h (θ + (n : ℝ) * (2 * Real.pi)) : ℂ) * F θ := by
    rw [← setIntegral_univ, ← iUnion_Ioc_add_zsmul hT (-Real.pi),
      integral_iUnion (fun _ => measurableSet_Ioc)
        (Set.pairwise_disjoint_Ioc_add_zsmul (-Real.pi) (2 * Real.pi)) hint.integrableOn]
    exact tsum_congr hshift
  rw [hmain, tsum_eq_sum (s := s) (fun n hn => ?_)]
  · rw [← integral_finsetSum]
    · refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
      rw [tsum_eq_sum (s := s) (fun n hn => hout n hn θ hθ), Complex.ofReal_sum, Finset.sum_mul]
    · intro n _
      refine Integrable.bdd_mul (c := C) hF_int ?_ ?_
      · exact (Complex.continuous_ofReal.comp
          (hh_cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable
      · exact Eventually.of_forall fun θ => by rw [Complex.norm_real]; exact hC _
  · refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ => ?_
    rw [hout n hn θ hθ]
    simp

/-- Concrete upper boundary pairing of `L` against smooth compactly supported boost-coordinate
tests `f, g : ℝ × Vec2 × ℝ → ℝ` with positive smooth weights `W₁, W₂`. -/
noncomputable def upperBoundaryAngleIntegral
    (L : (ℝ → Vec2 → ℝ) → ℝ → ℝ → ℂ)
    (W₁ W₂ : ℝ → Vec2 → ℝ → ℝ)
    (f g : ℝ × Vec2 × ℝ → ℝ) : ℂ :=
  ∫ θ₁ : ℝ, ∫ θ₂ : ℝ,
    L (fun E P => W₁ E P θ₁ * W₂ E P θ₂ * f (E, P, θ₁) * g (E, P, θ₂)) θ₁ θ₂

/-- Section 6.3 distributional packet separation directly on `UnitCircle` open arcs `U, V`,
for `L := upperBoundary S` (using the boundary value of smooth
joint tests with a rate uniform in the angles, product packets in rest-frame coordinates, and an
angular fundamental lemma on the circle). -/
theorem sec6_packet_separation_of_lszDouble (S : LSZDoubleSystem) :
    ∃ (eps_eff rP_eff : ℝ), 0 < eps_eff ∧ 0 < rP_eff ∧
      ∀ (I₀ : Set ℝ) (rP₀ c : ℝ) (U V : Set UnitCircle),
        rP₀ ≤ rP_eff → IsPhysicalPatch S.m eps_eff I₀ rP₀ →
        IsOpen U → IsOpen V →
        (∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I₀ →
         ∀ (f g : Vec2 × Vec2 → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
          ContDiff ℝ ∞ g → HasCompactSupport g →
          (∀ P k, (P, k) ∈ tsupport f → P ∈ ball2 rP₀ ∧
            omega S.m (add2 (smul2 (1 / 2) P) k) + omega S.m (sub2 (smul2 (1 / 2) P) k) ∈ I₀ ∧
            ∃ n ∈ U, invBoostDir S.m P k = n.1) →
          (∀ P k, (P, k) ∈ tsupport g → P ∈ ball2 rP₀ ∧
            omega S.m (add2 (smul2 (1 / 2) P) k) + omega S.m (sub2 (smul2 (1 / 2) P) k) ∈ I₀ ∧
            ∃ n ∈ V, invBoostDir S.m P k = n.1) →
          (∫ θ₁ in Set.Ioc (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioc (-Real.pi) Real.pi,
            let W : ℝ → Vec2 → ℝ → ℝ := fun E P θ => η E * Real.exp (-c * E) * boostJac S.m E P θ
            upperBoundary S (fun E P => W E P θ₁ * W E P θ₂ *
              f (P, boostK S.m E P (Real.cos θ₁, Real.sin θ₁)) *
              g (P, boostK S.m E P (Real.cos θ₂, Real.sin θ₂))) θ₁ θ₂) = 0) →
        ∀ n₁ ∈ U, ∀ n₂ ∈ V,
          ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
          ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I₀ →
          ∀ θ₁ θ₂ : ℝ, thetaToUnit θ₁ = n₁ → thetaToUnit θ₂ = n₂ →
            Tendsto (fun ε : ℝ => ∫ x : ℝ, (φ x : ℂ) *
              lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J χ
                ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨T⟩ := exists_taylorData S
  obtain ⟨eps_eff, heps, hwin⟩ := exists_window S T
  refine ⟨eps_eff, T.rPm, heps, T.hrPm, ?_⟩
  intro I₀ rP₀ c U V hrP₀ hpatch hU hV hvan n₁ hn₁ n₂ hn₂ χ hχ hχc hχs φ hφ hφc hφs θ₁ θ₂ hθ₁ hθ₂
  have hm := S.hm_pos
  have hpos : ∀ E ∈ I₀, 0 < E := fun E hE => by linarith [(hpatch.2.2.1 hE).1]
  have hphys := hpatch.2.2.2.2
  obtain ⟨K, rP₁, δ, a, b, M, hφK, hrP₁, hrP₁T, hKP, hp, hab, hKab, hW⟩ :=
    hwin I₀ rP₀ hrP₀ hpatch (tsupport φ) (tsupport χ) hφc.isCompact hφs hχc.isCompact hχs
  -- Boundary value of the product test as a continuous function of the angles.
  have hsupp : ∀ E P, φ E * χ P ≠ 0 → E ∈ K ∧ P ∈ tsupport χ := fun E P hne =>
    ⟨hφK (subset_tsupport _ (left_ne_zero_of_mul hne)),
      subset_tsupport _ (right_ne_zero_of_mul hne)⟩
  obtain ⟨L, hLc, hLlim, hLdir⟩ := exists_angular_boundary T hp hrP₁ hrP₁T hab hW hKab
    (smoothProfile_of_box (Ψ := fun q => φ q.1 * χ q.2)
      ((hφ.comp contDiff_fst).mul (hχ.comp contDiff_snd)) hp.hKc hχc.isCompact hsupp) hKP hsupp
  -- Cutoffs equal to one on the supports of the two factors.
  obtain ⟨η, hη, hηc, hηs, hη1⟩ := exists_cutoff_one hφc.isCompact hpatch.1 hφs
  obtain ⟨κ, hκ, hκc, hκs, hκ1⟩ := exists_cutoff_one hχc.isCompact (isOpen_ball2' rP₀) hχs
  have hφη : ∀ E, φ E * η E = φ E := fun E => by
    by_cases hE : φ E = 0
    · simp [hE]
    · rw [hη1 E (subset_tsupport _ hE), mul_one]
  have hχκ : ∀ P, χ P * κ P = χ P := fun P => by
    by_cases hP : χ P = 0
    · simp [hP]
    · rw [hκ1 P (subset_tsupport _ hP), mul_one]
  have hLzero : L θ₁ θ₂ = 0 := by
    refine angular_separation hLc hLdir hU hV (fun ψ₁ ψ₂ hψ₁ hψ₂ hψ₁U hψ₂V => ?_)
      (hθ₁ ▸ hn₁) (hθ₂ ▸ hn₂)
    obtain ⟨f1, f2, f3⟩ := restPacket_admissible (c := c) hm hpos hphys hφ hφc hφs hχ hχc hχs hψ₁
    obtain ⟨g1, g2, g3⟩ := restPacket_admissible (c := c) hm hpos hphys hη hηc hηs hκ hκc hκs hψ₂
    have hunit : ∀ P k, P ∈ ball2 rP₀ → pairEnergy S.m P k ∈ I₀ →
        onUnitCircle (invBoostDir S.m P k) := fun P k hP hE =>
      (boostK_invBoostDir (hphys _ hE P hP) (hpos _ hE)).1
    have hz := hvan η hη hηc hηs _ _ f1 f2 g1 g2
      (fun P k hPk => by
        obtain ⟨h1, h2, h3⟩ := f3 P k hPk
        exact ⟨h1, h2, ⟨_, hunit P k h1 h2⟩, hψ₁U _ h3, rfl⟩)
      (fun P k hPk => by
        obtain ⟨h1, h2, h3⟩ := g3 P k hPk
        exact ⟨h1, h2, ⟨_, hunit P k h1 h2⟩, hψ₂V _ h3, rfl⟩)
    rw [← hz]
    refine integral_congr_ae (Eventually.of_forall fun s₁ => ?_)
    refine integral_congr_ae (Eventually.of_forall fun s₂ => ?_)
    dsimp only
    have hw : (fun (E : ℝ) (P : Vec2) => (η E * Real.exp (-c * E) * boostJac S.m E P s₁) *
        (η E * Real.exp (-c * E) * boostJac S.m E P s₂) *
        restPacket S.m c φ χ ψ₁ (P, boostK S.m E P (Real.cos s₁, Real.sin s₁)) *
        restPacket S.m c η κ ψ₂ (P, boostK S.m E P (Real.cos s₂, Real.sin s₂))) =
        fun E P => (ψ₁ (angVec s₁) * ψ₂ (angVec s₂)) * (φ E * χ P) := by
      funext E P
      exact restPacket_weight hm hpos hphys
        (fun E hE => image_eq_zero_of_notMem_tsupport fun h => hE (hηs h)) hφη
        (fun P hP => image_eq_zero_of_notMem_tsupport fun h => hP (hχs h)) hχκ E P s₁ s₂
    rw [hw]
    refine (upperBoundary_eq ?_).symm
    refine ((hLlim s₁ s₂).const_mul ((ψ₁ (angVec s₁) * ψ₂ (angVec s₂) : ℝ) : ℂ)).congr fun ε => ?_
    exact (boostedIntegral_smul S _ _ s₁ s₂ ε).symm
  have hfin := hLlim θ₁ θ₂
  rw [hLzero] at hfin
  refine hfin.congr fun ε => ?_
  exact integral_congr_ae (Eventually.of_forall fun x => boosted_smul S (φ x) χ _ _ _)

end IsingNontrivialScattering.Proofs
