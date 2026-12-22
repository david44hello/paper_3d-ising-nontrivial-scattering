-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.2: Section 6.2 Nonstationary-Phase Rapid Decay & Spacelike Separation Geometry -/

/-- Triangle inequality for the Euclidean norm `norm2` on `Vec2`. -/
private theorem norm2_add2_le (x y : Vec2) : norm2 (add2 x y) ≤ norm2 x + norm2 y := by
  have hx : 0 ≤ normSq2 x := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hy : 0 ≤ normSq2 y := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hcs : dot2 x y ≤ norm2 x * norm2 y := by
    unfold norm2
    rw [← Real.sqrt_mul hx]
    apply Real.le_sqrt_of_sq_le
    simp only [normSq2, dot2]
    nlinarith [sq_nonneg (x.1 * y.2 - x.2 * y.1)]
  have hsum : 0 ≤ norm2 x + norm2 y := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hxs : norm2 x ^ 2 = normSq2 x := Real.sq_sqrt hx
  have hys : norm2 y ^ 2 = normSq2 y := Real.sq_sqrt hy
  have hexp : normSq2 (add2 x y) = normSq2 x + 2 * dot2 x y + normSq2 y := by
    simp only [normSq2, dot2, add2]
    ring
  refine (Real.sqrt_le_left hsum).2 ?_
  rw [hexp]
  nlinarith

/-- Homogeneity of `norm2` applied to a difference of velocities. -/
private theorem norm2_sub2_smul2 (τ : ℝ) (v w : Vec2) :
    norm2 (sub2 (smul2 τ v) (smul2 τ w)) = |τ| * norm2 (sub2 v w) := by
  have hsq : normSq2 (sub2 (smul2 τ v) (smul2 τ w)) = τ ^ 2 * normSq2 (sub2 v w) := by
    simp only [normSq2, dot2, sub2, smul2]
    ring
  unfold norm2
  rw [hsq, Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq_eq_abs]

/-- Symmetry of the distance induced by `norm2`. -/
private theorem norm2_sub2_comm (x y : Vec2) : norm2 (sub2 x y) = norm2 (sub2 y x) := by
  unfold norm2
  congr 1
  simp only [normSq2, dot2, sub2]
  ring

/-- Spacelike separation geometry for two particles localized in disjoint velocity cones
(`Section 6.2`): if two velocities `v₁, v₂ : Vec2` satisfy `norm2 (sub2 v₁ v₂) ≥ δ_v > 0`,
and two space-time points `(t₁, x₁), (t₂, x₂)` satisfy
  `|t₁| ≤ c_t * |τ|`, `|t₂| ≤ c_t * |τ|`,
  `norm2 (sub2 x₁ (smul2 τ v₁)) ≤ c_x * |τ|`, `norm2 (sub2 x₂ (smul2 τ v₂)) ≤ c_x * |τ|`
with `2 * (c_t + c_x) < δ_v` and `τ ≠ 0`, then `(t₁, x₁)` and `(t₂, x₂)` are strictly spacelike
separated: `|t₁ - t₂| < norm2 (sub2 x₁ x₂)`! -/
theorem sec6_velocity_cones_spacelike_separated
    (v₁ v₂ x₁ x₂ : Vec2) (t₁ t₂ τ δ_v c_t c_x : ℝ)
    (hτ : τ ≠ 0) (hδ : 0 < δ_v) (hsep : δ_v ≤ norm2 (sub2 v₁ v₂))
    (hsmall : 2 * (c_t + c_x) < δ_v)
    (ht₁ : |t₁| ≤ c_t * |τ|) (ht₂ : |t₂| ≤ c_t * |τ|)
    (hx₁ : norm2 (sub2 x₁ (smul2 τ v₁)) ≤ c_x * |τ|)
    (hx₂ : norm2 (sub2 x₂ (smul2 τ v₂)) ≤ c_x * |τ|) :
    |t₁ - t₂| < norm2 (sub2 x₁ x₂) := by
  -- `hδ` is implied by the other hypotheses; it is kept as part of the stated geometry.
  have _ := hδ
  have hτ' : 0 < |τ| := abs_pos.2 hτ
  have hdecomp : sub2 (smul2 τ v₁) (smul2 τ v₂) =
      add2 (sub2 (smul2 τ v₁) x₁) (add2 (sub2 x₁ x₂) (sub2 x₂ (smul2 τ v₂))) := by
    ext <;> simp only [sub2, add2, smul2] <;> ring
  have htri : |τ| * norm2 (sub2 v₁ v₂) ≤ c_x * |τ| + (norm2 (sub2 x₁ x₂) + c_x * |τ|) := by
    rw [← norm2_sub2_smul2, hdecomp]
    refine (norm2_add2_le _ _).trans (add_le_add ?_ ((norm2_add2_le _ _).trans ?_))
    · rwa [norm2_sub2_comm]
    · gcongr
  have hscale : |τ| * δ_v ≤ |τ| * norm2 (sub2 v₁ v₂) := by gcongr
  have hstrict : |τ| * (2 * (c_t + c_x)) < |τ| * δ_v := by gcongr
  have ht : |t₁ - t₂| ≤ |t₁| + |t₂| := abs_sub t₁ t₂
  linarith

/-- One integration by parts against the phase `exp(i τ φ)`: a smooth amplitude `g` supported in
`[-R, R]` is traded for the smooth amplitude `(g / φ')'`, supported in the same interval, at the
cost of one factor `-i τ`. The new amplitude does not depend on `τ`. -/
private theorem nonstationary_step
    (R δ : ℝ) (hδ : 0 < δ) (φ : ℝ → ℝ) (hφ_sm : ContDiff ℝ ∞ φ)
    (hφ_nonstat : ∀ p ∈ Set.Icc (-R) R, δ ≤ |deriv φ p|)
    (g : ℝ → ℂ) (hg_sm : ContDiff ℝ ∞ g) (hg_supp : ∀ p, |p| > R → g p = 0) :
    ∃ g₁ : ℝ → ℂ, ContDiff ℝ ∞ g₁ ∧ (∀ p, |p| > R → g₁ p = 0) ∧ ∀ τ : ℝ,
      Complex.I * (τ : ℂ) * ∫ p : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (φ p : ℂ)) * g p =
        -∫ p : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (φ p : ℂ)) * g₁ p := by
  have hdφ : ContDiff ℝ ∞ (fun p => ((deriv φ p : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty_iff_deriv.1 hφ_sm).2
  have hφ_ne : ∀ p, |p| ≤ R → ((deriv φ p : ℝ) : ℂ) ≠ 0 := fun p hp =>
    Complex.ofReal_ne_zero.2 (abs_pos.1 (hδ.trans_le (hφ_nonstat p (abs_le.1 hp))))
  have hfar : ∀ p : ℝ, |p| > R → ∀ᶠ q in 𝓝 p, |q| > R := fun p hp =>
    (isOpen_lt continuous_const continuous_abs).mem_nhds hp
  let quot : ℝ → ℂ := fun p => g p * ((deriv φ p : ℝ) : ℂ)⁻¹
  have hquot_supp : ∀ p, |p| > R → quot p = 0 := fun p hp => by
    simp only [quot, hg_supp p hp, zero_mul]
  have hquot_loc : ∀ p, |p| > R → quot =ᶠ[𝓝 p] fun _ => 0 := fun p hp =>
    (hfar p hp).mono hquot_supp
  have hquot_sm : ContDiff ℝ ∞ quot := contDiff_iff_contDiffAt.2 fun p => by
    rcases le_or_gt |p| R with hp | hp
    · exact hg_sm.contDiffAt.mul (hdφ.contDiffAt.inv (hφ_ne p hp))
    · exact contDiffAt_const.congr_of_eventuallyEq (hquot_loc p hp)
  have hquot' := contDiff_infty_iff_deriv.1 hquot_sm
  have hderiv_supp : ∀ p, |p| > R → deriv quot p = 0 := fun p hp => by
    rw [(hquot_loc p hp).deriv_eq, deriv_const]
  have hcancel : ∀ p, ((deriv φ p : ℝ) : ℂ) * quot p = g p := fun p => by
    rcases le_or_gt |p| R with hp | hp
    · have hne := hφ_ne p hp
      simp only [quot]
      field_simp
    · rw [hquot_supp p hp, hg_supp p hp, mul_zero]
  refine ⟨deriv quot, hquot'.2, hderiv_supp, fun τ => ?_⟩
  have hphase : Continuous fun p : ℝ => Complex.exp (Complex.I * (τ : ℂ) * (φ p : ℂ)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hφ_sm.continuous))
  have hint : ∀ f : ℝ → ℂ, Continuous f → (∀ p, |p| > R → f p = 0) →
      Integrable fun p : ℝ => Complex.exp (Complex.I * (τ : ℂ) * (φ p : ℂ)) * f p :=
    fun f hf hsupp => (hphase.mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun p hp => by
        rw [Pi.mul_apply, hsupp p (lt_of_not_ge fun hle => hp (abs_le.1 hle)), mul_zero])
  have hder : ∀ p : ℝ, HasDerivAt
      (fun q : ℝ => Complex.exp (Complex.I * (τ : ℂ) * (φ q : ℂ)) * quot q)
      (Complex.I * (τ : ℂ) * (Complex.exp (Complex.I * (τ : ℂ) * (φ p : ℂ)) * g p) +
        Complex.exp (Complex.I * (τ : ℂ) * (φ p : ℂ)) * deriv quot p) p := fun p => by
    have hφp : HasDerivAt (fun q : ℝ => (φ q : ℂ)) ((deriv φ p : ℝ) : ℂ) p :=
      ((contDiff_infty_iff_deriv.1 hφ_sm).1 p).hasDerivAt.ofReal_comp
    have hprod := (hφp.const_mul (Complex.I * (τ : ℂ))).cexp.mul (hquot'.1 p).hasDerivAt
    refine hprod.congr_deriv ?_
    rw [← hcancel p]
    ring
  have hg_int := hint g hg_sm.continuous hg_supp
  have hd_int := hint (deriv quot) hquot'.2.continuous hderiv_supp
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hder
    ((hg_int.const_mul _).add hd_int) (hint quot hquot_sm.continuous hquot_supp)
  rw [integral_add (hg_int.const_mul _) hd_int, integral_const_mul] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

/-- The oscillatory factor has modulus one, so an oscillatory integral is bounded by the `L¹` norm
of its amplitude. -/
private theorem norm_oscillatory_le (φ : ℝ → ℝ) (g : ℝ → ℂ) (τ : ℝ) :
    ‖∫ p : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (φ p : ℂ)) * g p‖ ≤ ∫ p : ℝ, ‖g p‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun p => ?_))
  have harg : Complex.I * (τ : ℂ) * (φ p : ℂ) = ((τ * φ p : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  simp only [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- 1D nonstationary-phase `O_N((1 + |τ|)^{-N})` decay by `N`-fold integration by parts
(`Section 6.2`): if `g : ℝ → ℂ` is smooth with compact support inside `[-R, R]`, `φ : ℝ → ℝ`
is smooth on `ℝ` with `|deriv φ p| ≥ δ > 0` on `[-R, R]` and bounded higher derivatives, then
in the stationary-phase integral `I(τ) = ∫ p, exp(i * τ * φ p) * g p`:
for `N = 2`, there exists `C ≥ 0` (explicitly depending on `R, δ`, and the `C²` norms of `g` and `φ`)
such that for EVERY `τ : ℝ`,
  `‖∫ p : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (φ p : ℂ)) * g p‖ ≤ C / (1 + |τ|) ^ 2`! -/
theorem sec6_nonstationary_phase_inv_sq
    (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ)
    (φ : ℝ → ℝ) (hφ_sm : ContDiff ℝ ∞ φ)
    (hφ_nonstat : ∀ p ∈ Set.Icc (-R) R, δ ≤ |deriv φ p|)
    (g : ℝ → ℂ) (hg_sm : ContDiff ℝ ∞ g) (hg_supp : ∀ p, |p| > R → g p = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
      ‖∫ p : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (φ p : ℂ)) * g p‖ ≤ C / (1 + |τ|) ^ 2 := by
  -- The argument does not need `hR`: for `R < 0` the amplitude vanishes identically.
  have _ := hR
  obtain ⟨g₁, hg₁_sm, hg₁_supp, hstep₁⟩ :=
    nonstationary_step R δ hδ φ hφ_sm hφ_nonstat g hg_sm hg_supp
  obtain ⟨g₂, -, -, hstep₂⟩ :=
    nonstationary_step R δ hδ φ hφ_sm hφ_nonstat g₁ hg₁_sm hg₁_supp
  have hM₀ : 0 ≤ ∫ p : ℝ, ‖g p‖ := integral_nonneg fun p => norm_nonneg _
  have hM₂ : 0 ≤ ∫ p : ℝ, ‖g₂ p‖ := integral_nonneg fun p => norm_nonneg _
  refine ⟨2 * ((∫ p : ℝ, ‖g p‖) + ∫ p : ℝ, ‖g₂ p‖), by positivity, fun τ => ?_⟩
  have hbound₀ := norm_oscillatory_le φ g τ
  have hbound₂ := norm_oscillatory_le φ g₂ τ
  have htwice : (Complex.I * (τ : ℂ)) ^ 2 *
      ∫ p : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (φ p : ℂ)) * g p =
        ∫ p : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (φ p : ℂ)) * g₂ p := by
    rw [pow_two, mul_assoc, hstep₁ τ, mul_neg, hstep₂ τ, neg_neg]
  have hnorm : |τ| ^ 2 * ‖∫ p : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (φ p : ℂ)) * g p‖ =
      ‖∫ p : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (φ p : ℂ)) * g₂ p‖ := by
    rw [← htwice, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  rw [le_div_iff₀ (by positivity)]
  have hweight : (1 + |τ|) ^ 2 ≤ 2 * (1 + |τ| ^ 2) := by nlinarith [sq_nonneg (1 - |τ|)]
  refine (mul_le_mul_of_nonneg_left hweight (norm_nonneg _)).trans ?_
  linarith

end
end IsingNontrivialScattering
