-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 3: Filtered Source Spectral Vanishing (`H ≥ M`) & Clipped Slab Propagation -/

/-- Algebraic spectral annihilation of every odd mass `lam ∈ {m} ∪ D`:
`(m ^ 2 - lam ^ 2) * filterPoly m D (-lam ^ 2) = 0` for `lam = m` and for every `lam ∈ D`,
and `filterPoly m D (-m ^ 2) = 1`. -/
theorem sec3_filtered_source_spectral_vanishing
    (m : ℝ) (D : Finset ℝ) (hD : ∀ l ∈ D, m < l) (hm : 0 < m) :
    filterPoly m D (-(m ^ 2)) = 1 ∧
    ∀ lam ∈ insert m D, (m ^ 2 - lam ^ 2) * filterPoly m D (-(lam ^ 2)) = 0 := by
  refine ⟨?_, fun lam hlam => ?_⟩
  · unfold filterPoly
    refine Finset.prod_eq_one fun l hl => ?_
    have hne : l ^ 2 - m ^ 2 ≠ 0 := by nlinarith [hD l hl]
    rw [neg_add_eq_sub, div_self hne]
  · rcases Finset.mem_insert.mp hlam with rfl | hmem
    · rw [sub_self, zero_mul]
    · unfold filterPoly
      rw [Finset.prod_eq_zero hmem (by rw [neg_add_cancel, zero_div]), mul_zero]

/-- The three coordinate partials are the Fréchet derivative along the coordinate directions. -/
private lemma partial3_eq_fderiv (g : Vec3 → ℝ) (hg : Differentiable ℝ g) :
    partial3_1 g = (fun x => fderiv ℝ g x (1, 0, 0)) ∧
    partial3_2 g = (fun x => fderiv ℝ g x (0, 1, 0)) ∧
    partial3_3 g = (fun x => fderiv ℝ g x (0, 0, 1)) := by
  refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩
  · have hline : HasDerivAt (fun s : ℝ => (s, x.2.1, x.2.2)) (1, 0, 0) x.1 :=
      (hasDerivAt_id x.1).prodMk ((hasDerivAt_const x.1 x.2.1).prodMk (hasDerivAt_const x.1 x.2.2))
    exact ((hg x).hasFDerivAt.comp_hasDerivAt x.1 hline).deriv
  · have hline : HasDerivAt (fun s : ℝ => (x.1, s, x.2.2)) (0, 1, 0) x.2.1 :=
      (hasDerivAt_const x.2.1 x.1).prodMk
        ((hasDerivAt_id x.2.1).prodMk (hasDerivAt_const x.2.1 x.2.2))
    exact ((hg x).hasFDerivAt.comp_hasDerivAt x.2.1 hline).deriv
  · have hline : HasDerivAt (fun s : ℝ => (x.1, x.2.1, s)) (0, 0, 1) x.2.2 :=
      (hasDerivAt_const x.2.2 x.1).prodMk
        ((hasDerivAt_const x.2.2 x.2.1).prodMk (hasDerivAt_id x.2.2))
    exact ((hg x).hasFDerivAt.comp_hasDerivAt x.2.2 hline).deriv

/-- Directional derivatives of smooth compactly supported functions are smooth and compactly
supported. -/
private lemma fderiv_dir_smooth_compact (g : Vec3 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgs : HasCompactSupport g) (v : Vec3) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ g x v) ∧ HasCompactSupport (fun x => fderiv ℝ g x v) :=
  ⟨(hg.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const,
    hgs.fderiv_apply ℝ v⟩

/-- An exponential of a real-linear complex phase times a continuous compactly supported function
is integrable. -/
private lemma integrable_cexp_mul (L : Vec3 →L[ℝ] ℂ) (g : Vec3 → ℝ) (hg : Continuous g)
    (hgs : HasCompactSupport g) :
    Integrable (fun x : Vec3 => Complex.exp (L x) * (g x : ℂ)) :=
  ((Complex.continuous_exp.comp L.continuous).mul
    (Complex.continuous_ofReal.comp hg)).integrable_of_hasCompactSupport
      (hgs.comp_left Complex.ofReal_zero).mul_left

/-- One integration by parts along `v` against `exp (L x)`. -/
private lemma integral_cexp_mul_fderiv (L : Vec3 →L[ℝ] ℂ) (g : Vec3 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgs : HasCompactSupport g) (v : Vec3) :
    (∫ x : Vec3, Complex.exp (L x) * ((fderiv ℝ g x v : ℝ) : ℂ)) =
      -L v * ∫ x : Vec3, Complex.exp (L x) * (g x : ℂ) := by
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hexp : ∀ x, HasFDerivAt (fun y : Vec3 => Complex.exp (L y)) (Complex.exp (L x) • L) x :=
    fun x => L.hasFDerivAt.cexp
  have hcast : ∀ x, HasFDerivAt (fun y : Vec3 => (g y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ g x)) x :=
    fun x => Complex.ofRealCLM.hasFDerivAt.comp x (hgd x).hasFDerivAt
  have hdexp : ∀ x, fderiv ℝ (fun y : Vec3 => Complex.exp (L y)) x v * (g x : ℂ) =
      L v * (Complex.exp (L x) * (g x : ℂ)) := fun x => by
    rw [(hexp x).fderiv]
    change Complex.exp (L x) * L v * (g x : ℂ) = _
    ring
  have hdcast : ∀ x, fderiv ℝ (fun y : Vec3 => (g y : ℂ)) x v = ((fderiv ℝ g x v : ℝ) : ℂ) :=
    fun x => by rw [(hcast x).fderiv]; rfl
  have hint := integrable_cexp_mul L g hg.continuous hgs
  have hdir := fderiv_dir_smooth_compact g hg hgs v
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure Vec3).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Vec3))
    (f := fun y : Vec3 => Complex.exp (L y)) (g := fun y : Vec3 => (g y : ℂ)) (v := v)
    (by simpa only [hdexp] using hint.const_mul (L v))
    (by simpa only [hdcast] using integrable_cexp_mul L _ hdir.1.continuous hdir.2)
    hint (fun x _ => (hexp x).differentiableAt) (fun x _ => (hcast x).differentiableAt)
  simp only [hdexp, hdcast] at hibp
  rw [hibp, integral_const_mul, neg_mul]

/-- Two integrations by parts along `v` against `exp (L x)`. -/
private lemma integral_cexp_mul_fderiv_twice (L : Vec3 →L[ℝ] ℂ) (g : Vec3 → ℝ)
    (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) (v : Vec3) :
    (∫ x : Vec3, Complex.exp (L x) * ((fderiv ℝ (fun y => fderiv ℝ g y v) x v : ℝ) : ℂ)) =
      L v ^ 2 * ∫ x : Vec3, Complex.exp (L x) * (g x : ℂ) := by
  have hdir := fderiv_dir_smooth_compact g hg hgs v
  rw [integral_cexp_mul_fderiv L _ hdir.1 hdir.2 v, integral_cexp_mul_fderiv L g hg hgs v]
  ring

/-- `∫ exp (L x) (-Δ g + m² g) = (m² - ∑ᵢ L(eᵢ)²) ∫ exp (L x) g`. -/
private lemma integral_cexp_mul_klein_gordon (m : ℝ) (L : Vec3 →L[ℝ] ℂ) (g : Vec3 → ℝ)
    (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) :
    (∫ x : Vec3, Complex.exp (L x) * ((-lap3 g x + m ^ 2 * g x : ℝ) : ℂ)) =
      ((m : ℂ) ^ 2 - (L (1, 0, 0) ^ 2 + L (0, 1, 0) ^ 2 + L (0, 0, 1) ^ 2)) *
        ∫ x : Vec3, Complex.exp (L x) * (g x : ℂ) := by
  set second : Vec3 → Vec3 → ℝ := fun v x => fderiv ℝ (fun y => fderiv ℝ g y v) x v with hsecond
  have hlap : ∀ x, lap3 g x = second (1, 0, 0) x + second (0, 1, 0) x + second (0, 0, 1) x := by
    intro x
    have hdiff : ∀ v, Differentiable ℝ (fun y => fderiv ℝ g y v) :=
      fun v => (fderiv_dir_smooth_compact g hg hgs v).1.differentiable (by simp)
    obtain ⟨h1, h2, h3⟩ := partial3_eq_fderiv g (hg.differentiable (by simp))
    unfold lap3
    rw [h1, h2, h3, (partial3_eq_fderiv _ (hdiff _)).1, (partial3_eq_fderiv _ (hdiff _)).2.1,
      (partial3_eq_fderiv _ (hdiff _)).2.2]
  have hint2 : ∀ v, Integrable (fun x : Vec3 => Complex.exp (L x) * (second v x : ℂ)) := fun v => by
    have hdir := fderiv_dir_smooth_compact g hg hgs v
    have hdir2 := fderiv_dir_smooth_compact _ hdir.1 hdir.2 v
    exact integrable_cexp_mul L _ hdir2.1.continuous hdir2.2
  have hint := (integrable_cexp_mul L g hg.continuous hgs).const_mul ((m : ℂ) ^ 2)
  have hint12 : Integrable (fun x : Vec3 => Complex.exp (L x) * (second (1, 0, 0) x : ℂ) +
      Complex.exp (L x) * (second (0, 1, 0) x : ℂ)) := (hint2 _).add (hint2 _)
  have hint123 : Integrable (fun x : Vec3 => Complex.exp (L x) * (second (1, 0, 0) x : ℂ) +
      Complex.exp (L x) * (second (0, 1, 0) x : ℂ) +
      Complex.exp (L x) * (second (0, 0, 1) x : ℂ)) := hint12.add (hint2 _)
  have hsplit : ∀ x, Complex.exp (L x) * ((-lap3 g x + m ^ 2 * g x : ℝ) : ℂ) =
      (m : ℂ) ^ 2 * (Complex.exp (L x) * (g x : ℂ)) -
        (Complex.exp (L x) * (second (1, 0, 0) x : ℂ) +
          Complex.exp (L x) * (second (0, 1, 0) x : ℂ) +
          Complex.exp (L x) * (second (0, 0, 1) x : ℂ)) := fun x => by
    rw [hlap x]; push_cast; ring
  simp only [hsplit]
  rw [integral_sub hint hint123, integral_add hint12 (hint2 _), integral_add (hint2 _) (hint2 _),
    integral_const_mul]
  simp only [hsecond, integral_cexp_mul_fderiv_twice L g hg hgs]
  ring

/-- Half-space integration by parts for the Euclidean Klein–Gordon operator `-Δ + m²`:
for any smooth compactly supported `ψ : Vec3 → ℝ` supported strictly in `{x | x.1 > 0}` and
any `ω > 0`, `p : Vec2`, `lam : ℝ` with `ω ^ 2 - normSq2 p = lam ^ 2`,
  `∫ x : Vec3, exp(-ω * x.1 + i p·x_⊥) * ((-lap3 ψ x + m² * ψ x) : ℂ) = (m² - lam²) * ∫ x, exp(-ω * x.1 + i p·x_⊥) * (ψ x : ℂ)`. -/
theorem sec3_klein_gordon_ibp_halfspace
    (m w_E lam : ℝ) (p : Vec2) (hdisp : w_E ^ 2 - normSq2 p = lam ^ 2)
    (ψ : Vec3 → ℝ) (hψ_sm : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_pos : ∀ x ∈ tsupport ψ, 0 < x.1) :
    (∫ x : Vec3, Complex.exp (-((w_E * x.1 : ℝ) : ℂ) + Complex.I * ((p.1 * x.2.1 + p.2 * x.2.2 : ℝ) : ℂ)) *
      ((-lap3 ψ x + m ^ 2 * ψ x : ℝ) : ℂ)) =
    ((m ^ 2 - lam ^ 2 : ℝ) : ℂ) *
      (∫ x : Vec3, Complex.exp (-((w_E * x.1 : ℝ) : ℂ) + Complex.I * ((p.1 * x.2.1 + p.2 * x.2.2 : ℝ) : ℂ)) *
        (ψ x : ℂ)) := by
  -- The identity holds on all of space, so the half-space support condition is not needed.
  have _ := hψ_pos
  let phase : Vec3 →L[ℝ] ℂ :=
    (-(w_E : ℂ)) • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
      (Complex.I * (p.1 : ℂ)) • Complex.ofRealCLM.comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
      (Complex.I * (p.2 : ℂ)) • Complex.ofRealCLM.comp
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have happ : ∀ x : Vec3, phase x =
      -(w_E : ℂ) * (x.1 : ℂ) + Complex.I * (p.1 : ℂ) * (x.2.1 : ℂ) +
        Complex.I * (p.2 : ℂ) * (x.2.2 : ℂ) := fun x => rfl
  have hphase : ∀ x : Vec3, -((w_E * x.1 : ℝ) : ℂ) +
      Complex.I * ((p.1 * x.2.1 + p.2 * x.2.2 : ℝ) : ℂ) = phase x := fun x => by
    rw [happ x]; push_cast; ring
  have hsymbol : (m : ℂ) ^ 2 -
      (phase (1, 0, 0) ^ 2 + phase (0, 1, 0) ^ 2 + phase (0, 0, 1) ^ 2) =
        ((m ^ 2 - lam ^ 2 : ℝ) : ℂ) := by
    rw [← hdisp, happ, happ, happ]
    unfold normSq2 dot2
    push_cast
    linear_combination (-(p.1 : ℂ) ^ 2 - (p.2 : ℂ) ^ 2) * Complex.I_sq
  simp only [hphase]
  rw [integral_cexp_mul_klein_gordon m phase ψ hψ_sm hψ_supp, hsymbol]

/-- Simultaneous clipped-slab propagation bound (Section 3 core):
if an outer clipped slab operator `S_1` has operator norm `≤ exp(-M * d₁)` on the odd subspace
`H ≥ M`, an outer slab `S_3` has norm `≤ exp(-M * d₃)` on `H ≥ M`, a middle even slab `S_2` has
norm `≤ exp(-2γ * d₂)` on the nonvacuum even subspace, and each clipped interior multiplication
operator has operator norm at most `1 + D`, then:
(a) with no middle cut (`d₂ = 0`), a single/double outer cut gives `B₀ * (1 + D)^{c} * exp(-M * (d₁ + d₃))`;
(b) with a middle cut (`d₂ > 0`), subtracting the disconnected product gives `B₀ * (1 + D)^{c} * exp(-M * (d₁ + d₃) - 2γ * d₂)`. -/
theorem sec3_clipped_slab_operator_norm_bound
    (M γ D d₁ d₂ d₃ N₀ N₃ : ℝ)
    (hD : 0 ≤ D) (hN₀ : 0 ≤ N₀) (hN₃ : 0 ≤ N₃)
    (val : ℝ) (c : ℕ)
    (hop : |val| ≤ N₀ * Real.exp (-M * d₁) * (1 + D) ^ c * Real.exp (-2 * γ * d₂) * Real.exp (-M * d₃) * N₃) :
    |val| ≤ (N₀ * N₃) * (1 + D) ^ c * Real.exp (-M * (d₁ + d₃) - 2 * γ * d₂) := by
  -- The rearrangement is an identity, so the sign conditions are not needed.
  have _ := And.intro hD (And.intro hN₀ hN₃)
  have hexp : Real.exp (-M * (d₁ + d₃) - 2 * γ * d₂) =
      Real.exp (-M * d₁) * Real.exp (-2 * γ * d₂) * Real.exp (-M * d₃) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  refine hop.trans_eq ?_
  rw [hexp]
  ring

end
end IsingNontrivialScattering
