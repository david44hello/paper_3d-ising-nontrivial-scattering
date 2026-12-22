-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec6Oscillatory
import IsingNontrivialScattering.Proofs.Sec6Scattering
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.3: Boost Coordinate Inverse, Positive Jacobian & Finite-Time Pole Jump Series -/

/-! #### Boost kinematics on the physical patch -/

private lemma boostW_sq {u : ℝ} {P : Vec2} (hpatch : 0 < u ^ 2 - normSq2 P) :
    boostW u P ^ 2 = u ^ 2 - normSq2 P :=
  Real.sq_sqrt hpatch.le

private lemma boostW_pos {u : ℝ} {P : Vec2} (hpatch : 0 < u ^ 2 - normSq2 P) : 0 < boostW u P :=
  Real.sqrt_pos.mpr hpatch

/-- `∂_u w = u / w` for `w = √(u² - |P|²)`. -/
private lemma hasDerivAt_boostW {u : ℝ} {P : Vec2} (hpatch : 0 < u ^ 2 - normSq2 P) :
    HasDerivAt (fun r : ℝ => boostW r P) (u / boostW u P) u := by
  have hw := boostW_pos hpatch
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 - normSq2 P) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).sub_const (normSq2 P)
  have h2 := h1.sqrt hpatch.ne'
  have heq : 2 * u / (2 * Real.sqrt (u ^ 2 - normSq2 P)) = u / boostW u P :=
    mul_div_mul_left u (boostW u P) two_ne_zero
  rw [heq] at h2
  exact h2

/-- `∂_u √(w² / 4 - m²) = u / (4 √(w² / 4 - m²))`. -/
private lemma hasDerivAt_boostRad {m u : ℝ} {P : Vec2} (hpatch : 0 < u ^ 2 - normSq2 P)
    (hrad : 0 < boostW u P ^ 2 / 4 - m ^ 2) :
    HasDerivAt (fun r : ℝ => Real.sqrt (boostW r P ^ 2 / 4 - m ^ 2))
      (u / (4 * Real.sqrt (boostW u P ^ 2 / 4 - m ^ 2))) u := by
  have hw := boostW_pos hpatch
  have hq := Real.sqrt_pos.mpr hrad
  have h1 := ((((hasDerivAt_boostW hpatch).fun_pow 2).div_const 4).sub_const (m ^ 2)).sqrt hrad.ne'
  convert h1 using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

/-- `∂_u (d / (w (u + w))) = -d / w³`. -/
private lemma hasDerivAt_boostCoeff {u : ℝ} {P : Vec2} (d : ℝ) (hu : 0 < u)
    (hpatch : 0 < u ^ 2 - normSq2 P) :
    HasDerivAt (fun r : ℝ => d / (boostW r P * (r + boostW r P))) (-d / boostW u P ^ 3) u := by
  have hw := boostW_pos hpatch
  have hw1 := hasDerivAt_boostW hpatch
  have hden := hw1.fun_mul ((hasDerivAt_id' u).fun_add hw1)
  have h1 := (hasDerivAt_const u d).fun_div hden (mul_pos hw (add_pos hu hw)).ne'
  have huw : u + boostW u P ≠ 0 := (add_pos hu hw).ne'
  convert h1 using 1
  field_simp
  ring

/-- Algebraic value of the boost Jacobian determinant in terms of the partial derivatives. -/
private lemma boost_det_algebra (m u w rad c s p₁ p₂ : ℝ) (hu : 0 < u) (hw : 0 < w)
    (hrad : 0 < rad) (hrad_sq : rad ^ 2 = w ^ 2 / 4 - m ^ 2) (hcs : c ^ 2 + s ^ 2 = 1)
    (hP : p₁ ^ 2 + p₂ ^ 2 = u ^ 2 - w ^ 2) :
    let d := p₁ * c + p₂ * s
    let d' := p₁ * -s + p₂ * c
    let g := w * (u + w)
    (u / (4 * rad) * (c + d / g * p₁) + rad * (-d / w ^ 3 * p₁)) * (rad * (c + d' / g * p₂)) -
      (u / (4 * rad) * (s + d / g * p₂) + rad * (-d / w ^ 3 * p₂)) * (rad * (-s + d' / g * p₁)) =
      ((u ^ 2 - d ^ 2) * w ^ 2 + 4 * m ^ 2 * d ^ 2) / (4 * w ^ 3) := by
  intro d d' g
  have huw : u + w ≠ 0 := (add_pos hu hw).ne'
  have hN : (c + d / g * p₁) * (c + d' / g * p₂) - (s + d / g * p₂) * (-s + d' / g * p₁) = u / w := by
    have h1 : (c + d / g * p₁) * (c + d' / g * p₂) - (s + d / g * p₂) * (-s + d' / g * p₁) =
        (c ^ 2 + s ^ 2) * (1 + (p₁ ^ 2 + p₂ ^ 2) / g) := by
      dsimp only [d, d']; ring
    rw [h1, hcs, hP]
    dsimp only [g]
    field_simp
    ring
  have hY : p₁ * (c + d' / g * p₂) - p₂ * (-s + d' / g * p₁) = d := by
    dsimp only [d]; ring
  have hsplit :
      (u / (4 * rad) * (c + d / g * p₁) + rad * (-d / w ^ 3 * p₁)) * (rad * (c + d' / g * p₂)) -
        (u / (4 * rad) * (s + d / g * p₂) + rad * (-d / w ^ 3 * p₂)) * (rad * (-s + d' / g * p₁)) =
      (u / (4 * rad) * rad) *
          ((c + d / g * p₁) * (c + d' / g * p₂) - (s + d / g * p₂) * (-s + d' / g * p₁)) -
        rad ^ 2 * (d / w ^ 3) * (p₁ * (c + d' / g * p₂) - p₂ * (-s + d' / g * p₁)) := by
    ring
  rw [hsplit, hN, hY, hrad_sq]
  have hcancel : u / (4 * rad) * rad = u / 4 := by field_simp
  rw [hcancel]
  field_simp
  ring

/-- The inverse boost removes the longitudinal stretch: `invBoostRel m P (boostK m u P n) = rad • n`. -/
private lemma invBoostRel_boostK {m u : ℝ} {P n : Vec2} (hu : 0 < u)
    (hpatch : 0 < u ^ 2 - normSq2 P)
    (hsum : omega m (add2 (smul2 (1 / 2) P) (boostK m u P n)) +
      omega m (sub2 (smul2 (1 / 2) P) (boostK m u P n)) = u) :
    invBoostRel m P (boostK m u P n) = smul2 (Real.sqrt (boostW u P ^ 2 / 4 - m ^ 2)) n := by
  have hw := boostW_pos hpatch
  have huw : u + boostW u P ≠ 0 := (add_pos hu hw).ne'
  have hP : P.1 * P.1 + P.2 * P.2 = u ^ 2 - boostW u P ^ 2 := by
    have h1 := boostW_sq hpatch
    have h2 : normSq2 P = P.1 * P.1 + P.2 * P.2 := rfl
    linarith
  unfold invBoostRel
  rw [hsum]
  dsimp only [boostK, smul2]
  set w := boostW u P
  set rad := Real.sqrt (w ^ 2 / 4 - m ^ 2)
  set d := dot2 P n with hd
  have hdot : dot2 P (rad * (n.1 + d / (w * (u + w)) * P.1), rad * (n.2 + d / (w * (u + w)) * P.2)) =
      rad * d * (u / w) := by
    have h1 : dot2 P (rad * (n.1 + d / (w * (u + w)) * P.1),
        rad * (n.2 + d / (w * (u + w)) * P.2)) =
        rad * (dot2 P n + d / (w * (u + w)) * (P.1 * P.1 + P.2 * P.2)) := by
      dsimp only [dot2]; ring
    rw [h1, hP, ← hd]
    field_simp
    ring
  rw [hdot]
  ext
  · dsimp only
    field_simp
    ring
  · dsimp only
    field_simp
    ring

/-- Smoothness, exact inversion, and strict positivity of the Jacobian determinant of the
rest-frame boost map `(u, θ) ↦ boostK m u P (cos θ, sin θ)` on any physical patch
`u > 2m > 0`, `u² - |P|² > 4m²`. -/
theorem sec6_boost_inverse_and_jacobian
    (m u : ℝ) (P : Vec2) (θ : ℝ)
    (hm : 0 < m) (hu : 0 < u) (hphys : 4 * m ^ 2 < u ^ 2 - normSq2 P) :
    let n : Vec2 := (Real.cos θ, Real.sin θ)
    let k : Vec2 := boostK m u P n
    let w := boostW u P
    omega m (add2 (smul2 (1 / 2) P) k) + omega m (sub2 (smul2 (1 / 2) P) k) = u ∧
    invBoostDir m P k = n ∧
    (let f : ℝ × ℝ → Vec2 := fun p => boostK m p.1 P (Real.cos p.2, Real.sin p.2)
     let dk1_du := deriv (fun r => (f (r, θ)).1) u
     let dk2_du := deriv (fun r => (f (r, θ)).2) u
     let dk1_dθ := deriv (fun t => (f (u, t)).1) θ
     let dk2_dθ := deriv (fun t => (f (u, t)).2) θ
     dk1_du * dk2_dθ - dk2_du * dk1_dθ =
       ((u ^ 2 - (dot2 P n) ^ 2) * w ^ 2 + 4 * m ^ 2 * (dot2 P n) ^ 2) / (4 * w ^ 3) ∧
     0 < dk1_du * dk2_dθ - dk2_du * dk1_dθ) := by
  intro n k w
  have hpatch : 0 < u ^ 2 - normSq2 P := lt_of_le_of_lt (by positivity) hphys
  have hw : 0 < w := boostW_pos hpatch
  have hw_sq : w ^ 2 = u ^ 2 - normSq2 P := boostW_sq hpatch
  have hrad_arg : 0 < w ^ 2 / 4 - m ^ 2 := by rw [hw_sq]; linarith
  have hn : onUnitCircle n := (thetaToUnit θ).2
  have hsum : omega m (add2 (smul2 (1 / 2) P) k) + omega m (sub2 (smul2 (1 / 2) P) k) = u :=
    Proofs.sec6_boost_kinematics.1 m u P n hm hu hphys hn
  set rad : ℝ := Real.sqrt (w ^ 2 / 4 - m ^ 2) with hrad_def
  have hrad : 0 < rad := Real.sqrt_pos.mpr hrad_arg
  have hrad_sq : rad ^ 2 = w ^ 2 / 4 - m ^ 2 := Real.sq_sqrt hrad_arg.le
  have hP : P.1 ^ 2 + P.2 ^ 2 = u ^ 2 - w ^ 2 := by
    have h1 : normSq2 P = P.1 ^ 2 + P.2 ^ 2 := by dsimp only [normSq2, dot2]; ring
    linarith
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  refine ⟨hsum, ?_, ?_⟩
  · have hrel : invBoostRel m P k = smul2 rad n := invBoostRel_boostK hu hpatch hsum
    have hnorm : norm2 (smul2 rad n) = rad := by
      have h1 : normSq2 (smul2 rad n) = rad ^ 2 := by
        have h2 : normSq2 (smul2 rad n) = rad ^ 2 * normSq2 n := by
          dsimp only [normSq2, dot2, smul2]; ring
        rw [h2, show normSq2 n = 1 from hn, mul_one]
      rw [norm2, h1, Real.sqrt_sq hrad.le]
    unfold invBoostDir
    simp only [hrel, hnorm]
    ext
    · exact inv_mul_cancel_left₀ hrad.ne' _
    · exact inv_mul_cancel_left₀ hrad.ne' _
  · intro f dk1_du dk2_du dk1_dθ dk2_dθ
    have hradD := hasDerivAt_boostRad (m := m) hpatch hrad_arg
    have hcoD := hasDerivAt_boostCoeff (P := P) (dot2 P n) hu hpatch
    have hdθ : HasDerivAt (fun t : ℝ => dot2 P (Real.cos t, Real.sin t))
        (P.1 * -Real.sin θ + P.2 * Real.cos θ) θ :=
      ((Real.hasDerivAt_cos θ).const_mul P.1).fun_add ((Real.hasDerivAt_sin θ).const_mul P.2)
    have hcoθ := hdθ.div_const (w * (u + w))
    have h1u : dk1_du = u / (4 * rad) * (Real.cos θ + dot2 P n / (w * (u + w)) * P.1) +
        rad * (-dot2 P n / w ^ 3 * P.1) :=
      (hradD.fun_mul ((hcoD.mul_const P.1).const_add (Real.cos θ))).deriv
    have h2u : dk2_du = u / (4 * rad) * (Real.sin θ + dot2 P n / (w * (u + w)) * P.2) +
        rad * (-dot2 P n / w ^ 3 * P.2) :=
      (hradD.fun_mul ((hcoD.mul_const P.2).const_add (Real.sin θ))).deriv
    have h1θ : dk1_dθ = rad * (-Real.sin θ +
        (P.1 * -Real.sin θ + P.2 * Real.cos θ) / (w * (u + w)) * P.1) :=
      (((Real.hasDerivAt_cos θ).fun_add (hcoθ.mul_const P.1)).const_mul rad).deriv
    have h2θ : dk2_dθ = rad * (Real.cos θ +
        (P.1 * -Real.sin θ + P.2 * Real.cos θ) / (w * (u + w)) * P.2) :=
      (((Real.hasDerivAt_sin θ).fun_add (hcoθ.mul_const P.2)).const_mul rad).deriv
    have hdet : dk1_du * dk2_dθ - dk2_du * dk1_dθ =
        ((u ^ 2 - (dot2 P n) ^ 2) * w ^ 2 + 4 * m ^ 2 * (dot2 P n) ^ 2) / (4 * w ^ 3) := by
      rw [h1u, h2u, h1θ, h2θ]
      exact boost_det_algebra m u w rad (Real.cos θ) (Real.sin θ) P.1 P.2 hu hw hrad hrad_sq hcs hP
    refine ⟨hdet, ?_⟩
    rw [hdet]
    have hCS : (dot2 P n) ^ 2 ≤ u ^ 2 - w ^ 2 := by
      have hLagrange : (dot2 P n) ^ 2 + (P.1 * Real.sin θ - P.2 * Real.cos θ) ^ 2 =
          (P.1 ^ 2 + P.2 ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
        dsimp only [dot2, n]; ring
      rw [hcs, hP, mul_one] at hLagrange
      linarith [sq_nonneg (P.1 * Real.sin θ - P.2 * Real.cos θ)]
    have hgap : 0 < u ^ 2 - (dot2 P n) ^ 2 := by linarith [pow_pos hw 2]
    have hnum : 0 < (u ^ 2 - (dot2 P n) ^ 2) * w ^ 2 := mul_pos hgap (pow_pos hw 2)
    positivity

/-! #### Uniform bounds for the oscillatory half-line functionals -/

private lemma norm_osc_kernel_mul (r ξ : ℝ) (z : ℂ) :
    ‖Complex.exp (-(Complex.I * (r : ℂ) * (ξ : ℂ))) * z‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_exp]
  simp

private lemma hasCompactSupport_of_window {g : ℝ → ℂ} {R : ℝ} (hsupp : ∀ r, |r| > R → g r = 0) :
    HasCompactSupport g := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro r hr
  by_contra hnot
  exact hr (hsupp r (lt_of_not_ge fun hle => hnot (abs_le.mp hle)))

private lemma integral_norm_le_window {g : ℝ → ℂ} {R C : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ r, |r| > R → g r = 0) (hC : ∀ r, ‖g r‖ ≤ C) : ∫ r : ℝ, ‖g r‖ ≤ 2 * R * C := by
  have hset : ∫ r : ℝ, ‖g r‖ = ∫ r in Set.Icc (-R) R, ‖g r‖ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_).symm
    rw [hsupp r (lt_of_not_ge fun hle => hr (abs_le.mp hle)), norm_zero]
  have hbd := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (-R) R)
    (f := fun r => ‖g r‖) (C := C) measure_Icc_lt_top (fun r _ => by simpa using hC r)
  rw [Real.volume_real_Icc_of_le (by linarith)] at hbd
  rw [hset]
  calc ∫ r in Set.Icc (-R) R, ‖g r‖ ≤ C * (R - -R) := (le_abs_self _).trans hbd
    _ = 2 * R * C := by ring

private lemma norm_oscFourier_le_window {g : ℝ → ℂ} {R C : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ r, |r| > R → g r = 0) (hC : ∀ r, ‖g r‖ ≤ C) (ξ : ℝ) :
    ‖oscFourier g ξ‖ ≤ 2 * R * C := by
  refine le_trans (norm_integral_le_integral_norm _) ?_
  simp only [norm_osc_kernel_mul]
  exact integral_norm_le_window hR hsupp hC

private lemma deriv_eq_zero_of_window {g : ℝ → ℂ} {R : ℝ} (hsupp : ∀ r, |r| > R → g r = 0) :
    ∀ r, |r| > R → deriv g r = 0 := by
  intro r hr
  have hev : g =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hr] with t ht
    exact hsupp t ht
  rw [hev.deriv_eq, deriv_const]

/-- Two integrations by parts: quadratic decay of `oscFourier a` with a constant depending only on
the support window and the sup norms of `a` and `a''`. -/
private lemma norm_oscFourier_le_decay {a : ℝ → ℂ} {R A₀ A₂ : ℝ} (hR : 0 ≤ R)
    (ha : ContDiff ℝ 2 a) (hsupp : ∀ r, |r| > R → a r = 0) (h0 : ∀ r, ‖a r‖ ≤ A₀)
    (h2 : ∀ r, ‖deriv (deriv a) r‖ ≤ A₂) (ξ : ℝ) :
    ‖oscFourier a ξ‖ ≤ 2 * R * (A₀ + A₂) * (1 + ξ ^ 2)⁻¹ := by
  have hda : ContDiff ℝ 1 (deriv a) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) a by simpa [one_add_one_eq_two] using ha)).2.2
  have hsupp1 := deriv_eq_zero_of_window hsupp
  have hsupp2 := deriv_eq_zero_of_window hsupp1
  have hstep1 := Proofs.oscFourier_deriv_step (ha.of_le one_le_two)
    (hasCompactSupport_of_window hsupp) ξ
  have hstep2 := Proofs.oscFourier_deriv_step hda (hasCompactSupport_of_window hsupp1) ξ
  have hb0 := norm_oscFourier_le_window hR hsupp h0 ξ
  have hb2 := norm_oscFourier_le_window hR hsupp2 h2 ξ
  have hphase : ‖Complex.I * (ξ : ℂ)‖ = |ξ| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [← hstep2, ← hstep1, norm_mul (Complex.I * (ξ : ℂ)), norm_mul (Complex.I * (ξ : ℂ)), hphase,
    ← mul_assoc, abs_mul_abs_self] at hb2
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

private lemma continuous_oscFourier {a : ℝ → ℂ} (ha : Continuous a) (hsupp : HasCompactSupport a) :
    Continuous (oscFourier a) := by
  unfold oscFourier
  refine continuous_of_dominated (bound := fun r => ‖a r‖) (fun ξ => ?_) (fun ξ => ?_)
    (ha.integrable_of_hasCompactSupport hsupp).norm ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact Eventually.of_forall fun r => (norm_osc_kernel_mul r ξ (a r)).le
  · exact Eventually.of_forall fun r => by fun_prop

private lemma integrable_oscFourier_of_window {a : ℝ → ℂ} {R A₀ A₂ : ℝ} (hR : 0 ≤ R)
    (ha : ContDiff ℝ 2 a) (hsupp : ∀ r, |r| > R → a r = 0) (h0 : ∀ r, ‖a r‖ ≤ A₀)
    (h2 : ∀ r, ‖deriv (deriv a) r‖ ≤ A₂) : Integrable (oscFourier a) :=
  (integrable_inv_one_add_sq.const_mul (2 * R * (A₀ + A₂))).mono'
    (continuous_oscFourier ha.continuous (hasCompactSupport_of_window hsupp)).aestronglyMeasurable
    (Eventually.of_forall (norm_oscFourier_le_decay hR ha hsupp h0 h2))

private lemma setIntegral_norm_oscFourier_le {a : ℝ → ℂ} {R A₀ A₂ : ℝ} (hR : 0 ≤ R)
    (ha : ContDiff ℝ 2 a) (hsupp : ∀ r, |r| > R → a r = 0) (h0 : ∀ r, ‖a r‖ ≤ A₀)
    (h2 : ∀ r, ‖deriv (deriv a) r‖ ≤ A₂) (S : Set ℝ) :
    ∫ ξ in S, ‖oscFourier a ξ‖ ≤ 2 * R * Real.pi * (A₀ + A₂) := by
  have hint := integrable_oscFourier_of_window hR ha hsupp h0 h2
  calc ∫ ξ in S, ‖oscFourier a ξ‖ ≤ ∫ ξ : ℝ, ‖oscFourier a ξ‖ :=
        setIntegral_le_integral hint.norm (Eventually.of_forall fun ξ => norm_nonneg _)
    _ ≤ ∫ ξ : ℝ, 2 * R * (A₀ + A₂) * (1 + ξ ^ 2)⁻¹ :=
        integral_mono hint.norm (integrable_inv_one_add_sq.const_mul _)
          (norm_oscFourier_le_decay hR ha hsupp h0 h2)
    _ = 2 * R * Real.pi * (A₀ + A₂) := by
        rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring

/-- `polePlus1D` as an integral of `oscFourier` over the complementary frequency half-line. -/
private lemma polePlus1D_eq_Iic (a : ℝ → ℂ) (τ : ℝ) :
    polePlus1D a τ = -Complex.I * ∫ ξ in Set.Iic (-τ), oscFourier a ξ := by
  rw [polePlus1D, integral_comp_neg_Ioi τ (oscFourier a)]

private lemma norm_pole1D_le {a : ℝ → ℂ} {R A₀ A₂ : ℝ} (hR : 0 ≤ R)
    (ha : ContDiff ℝ 2 a) (hsupp : ∀ r, |r| > R → a r = 0) (h0 : ∀ r, ‖a r‖ ≤ A₀)
    (h2 : ∀ r, ‖deriv (deriv a) r‖ ≤ A₂) (τ : ℝ) :
    ‖poleMinus1D a τ‖ ≤ 2 * R * Real.pi * (A₀ + A₂) ∧
      ‖polePlus1D a τ‖ ≤ 2 * R * Real.pi * (A₀ + A₂) := by
  have hS := setIntegral_norm_oscFourier_le hR ha hsupp h0 h2
  constructor
  · rw [poleMinus1D, norm_mul, Complex.norm_I, one_mul]
    exact (norm_integral_le_integral_norm _).trans (hS _)
  · rw [polePlus1D_eq_Iic, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact (norm_integral_le_integral_norm _).trans (hS _)

/-- Two successive uses of dominated convergence: first in `r ∈ [-R, R]`, then in the frequency. -/
private lemma hasSum_setIntegral_oscFourier {ι : Type*} [Countable ι] {a : ι → ℝ → ℂ} {R : ℝ}
    {A₀ A₂ : ι → ℝ} (hR : 0 ≤ R) (ha : ∀ i, ContDiff ℝ 2 (a i))
    (hsupp : ∀ i r, |r| > R → a i r = 0) (hs0 : Summable A₀) (hs2 : Summable A₂)
    (h0 : ∀ i r, ‖a i r‖ ≤ A₀ i) (h2 : ∀ i r, ‖deriv (deriv (a i)) r‖ ≤ A₂ i) (S : Set ℝ) :
    HasSum (fun i => ∫ ξ in S, oscFourier (a i) ξ)
      (∫ ξ in S, oscFourier (fun r => ∑' i, a i r) ξ) := by
  have hosc : ∀ ξ : ℝ, oscFourier (fun r => ∑' i, a i r) ξ = ∑' i, oscFourier (a i) ξ := by
    intro ξ
    have hint : ∀ i, Integrable (a i) := fun i =>
      (ha i).continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_window (hsupp i))
    have hsum := hasSum_integral_of_summable_integral_norm (μ := volume)
      (F := fun i (r : ℝ) => Complex.exp (-(Complex.I * (r : ℂ) * (ξ : ℂ))) * a i r)
      (fun i => (hint i).norm.mono'
        (Continuous.aestronglyMeasurable (by have := (ha i).continuous; fun_prop))
        (Eventually.of_forall fun r => (norm_osc_kernel_mul r ξ (a i r)).le))
      (by
        simp only [norm_osc_kernel_mul]
        exact (hs0.mul_left (2 * R)).of_nonneg_of_le
          (fun i => integral_nonneg fun r => norm_nonneg _)
          (fun i => integral_norm_le_window hR (hsupp i) (h0 i)))
    simp only [tsum_mul_left] at hsum
    exact hsum.tsum_eq.symm
  simp only [hosc]
  exact hasSum_integral_of_summable_integral_norm
    (fun i => (integrable_oscFourier_of_window hR (ha i) (hsupp i) (h0 i) (h2 i)).integrableOn)
    (((hs0.add hs2).mul_left (2 * R * Real.pi)).of_nonneg_of_le
      (fun i => integral_nonneg fun ξ => norm_nonneg _)
      (fun i => setIntegral_norm_oscFourier_le hR (ha i) (hsupp i) (h0 i) (h2 i) S))

private lemma hasSum_pole1D {ι : Type*} [Countable ι] {a : ι → ℝ → ℂ} {R : ℝ}
    {A₀ A₂ : ι → ℝ} (hR : 0 ≤ R) (ha : ∀ i, ContDiff ℝ 2 (a i))
    (hsupp : ∀ i r, |r| > R → a i r = 0) (hs0 : Summable A₀) (hs2 : Summable A₂)
    (h0 : ∀ i r, ‖a i r‖ ≤ A₀ i) (h2 : ∀ i r, ‖deriv (deriv (a i)) r‖ ≤ A₂ i) (τ : ℝ) :
    HasSum (fun i => poleMinus1D (a i) τ) (poleMinus1D (fun r => ∑' i, a i r) τ) ∧
      HasSum (fun i => polePlus1D (a i) τ) (polePlus1D (fun r => ∑' i, a i r) τ) := by
  have hS := hasSum_setIntegral_oscFourier hR ha hsupp hs0 hs2 h0 h2
  simp only [polePlus1D_eq_Iic]
  exact ⟨(hS (Set.Ioi (-τ))).mul_left Complex.I, (hS (Set.Iic (-τ))).mul_left (-Complex.I)⟩

/-- Uniform commutation of the 1D oscillatory half-line pole functionals `poleMinus1D` and
`polePlus1D` with a uniformly `C²`-summable series of compactly supported smooth functions. -/
theorem sec6_pole1D_series_commute
    {ι : Type*} [Countable ι]
    (R : ℝ) (hR : 0 < R)
    (a : ι → ℝ → ℂ)
    (ha_smooth : ∀ i, ContDiff ℝ 2 (a i))
    (ha_supp : ∀ i r, |r| > R → a i r = 0)
    (M0 M1 M2 : ι → ℝ)
    (hM0_sum : Summable M0) (hM1_sum : Summable M1) (hM2_sum : Summable M2)
    (hM0 : ∀ i r, ‖a i r‖ ≤ M0 i)
    (hM1 : ∀ i r, ‖deriv (a i) r‖ ≤ M1 i)
    (hM2 : ∀ i r, ‖deriv (deriv (a i)) r‖ ≤ M2 i)
    (τ : ℝ) :
    Summable (fun i => poleMinus1D (a i) τ) ∧
    Summable (fun i => polePlus1D (a i) τ) ∧
    poleMinus1D (fun r => ∑' i, a i r) τ = ∑' i, poleMinus1D (a i) τ ∧
    polePlus1D (fun r => ∑' i, a i r) τ = ∑' i, polePlus1D (a i) τ := by
  -- The first-derivative bounds are not needed: the decay estimate uses only `a` and `a''`.
  have _first_derivative_data := And.intro hM1_sum hM1
  obtain ⟨hminus, hplus⟩ := hasSum_pole1D hR.le ha_smooth ha_supp hM0_sum hM2_sum hM0 hM2 τ
  exact ⟨hminus.summable, hplus.summable, hminus.tsum_eq.symm, hplus.tsum_eq.symm⟩

/-! #### Slices of joint tests and their partial derivatives -/

/-- Differentiating a fixed-direction component of `D^k b` along a line in the second slot. -/
private lemma hasDerivAt_iteratedFDeriv_snd {b : ℝ × ℝ → ℂ} (hb : ContDiff ℝ ∞ b) (k : ℕ)
    (v : Fin k → ℝ × ℝ) (r r' : ℝ) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ k b (r, t) v)
      (iteratedFDeriv ℝ (k + 1) b (r, r') (Fin.cons (0, 1) v)) r' := by
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k b) (r, r') :=
    (hb.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top k)) (r, r')
  have hline : HasDerivAt (fun t : ℝ => (r, t)) ((0 : ℝ), (1 : ℝ)) r' :=
    (hasDerivAt_const r' r).prodMk (hasDerivAt_id r')
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt r' hline
  have heval := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℂ
    v).hasFDerivAt.comp_hasDerivAt r' hcomp
  rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
  exact heval

private lemma norm_iteratedFDeriv_apply_le {b : ℝ × ℝ → ℂ} {k : ℕ} {C : ℝ} {p : ℝ × ℝ}
    (hC : ‖iteratedFDeriv ℝ k b p‖ ≤ C) (v : Fin k → ℝ × ℝ) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ‖iteratedFDeriv ℝ k b p v‖ ≤ C := by
  refine le_trans (ContinuousMultilinearMap.le_opNorm _ v) (le_trans ?_ hC)
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => hv j)

/-- Smoothness, support and sup-norm bounds for the slice `r' ↦ ∂₁^k b (r, r')`. -/
private lemma partial1_slice_bounds {b : ℝ × ℝ → ℂ} {R : ℝ} {C : ℕ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hsupp : ∀ p, R < max |p.1| |p.2| → b p = 0)
    (hC : ∀ k p, ‖iteratedFDeriv ℝ k b p‖ ≤ C k) (k : ℕ) (r : ℝ) :
    ContDiff ℝ 2 (fun r' : ℝ => Proofs.partial1 k b (r, r')) ∧
      (∀ r', |r'| > R → Proofs.partial1 k b (r, r') = 0) ∧
      (∀ r', ‖Proofs.partial1 k b (r, r')‖ ≤ C k) ∧
      ∀ r', ‖deriv (deriv fun t : ℝ => Proofs.partial1 k b (r, t)) r'‖ ≤ C (k + 2) := by
  have h10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have heq := Proofs.partial1_eq_iteratedFDeriv hb k
  have hd1 : (deriv fun t : ℝ => Proofs.partial1 k b (r, t)) = fun t : ℝ =>
      iteratedFDeriv ℝ (k + 1) b (r, t) (Fin.cons (0, 1) fun _ => ((1 : ℝ), (0 : ℝ))) := by
    simp only [heq]
    exact funext fun t => (hasDerivAt_iteratedFDeriv_snd hb k _ r t).deriv
  refine ⟨?_, fun r' hr' => ?_, fun r' => ?_, fun r' => ?_⟩
  · simp only [heq]
    have hcd : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        iteratedFDeriv ℝ k b p (fun _ => ((1 : ℝ), (0 : ℝ))) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℂ
        (fun _ => ((1 : ℝ), (0 : ℝ)))).contDiff.comp (hb.iteratedFDeriv_right (n := ∞) (by simp))
    exact_mod_cast contDiff_infty.mp (hcd.comp (contDiff_const.prodMk contDiff_id)) 2
  · have hzero : (fun t : ℝ => b (t, r')) = fun _ => 0 :=
      funext fun t => hsupp (t, r') (lt_of_lt_of_le hr' (le_max_right _ _))
    simp [Proofs.partial1, hzero]
  · rw [heq]
    exact norm_iteratedFDeriv_apply_le (hC k _) _ fun _ => h10
  · rw [hd1, (hasDerivAt_iteratedFDeriv_snd hb (k + 1) _ r r').deriv]
    refine norm_iteratedFDeriv_apply_le (hC (k + 2) _) _ fun j => ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · refine Fin.cases ?_ (fun j => ?_) j <;> simp

private lemma hasCompactSupport_of_square {b : ℝ × ℝ → ℂ} {R : ℝ}
    (hsupp : ∀ p : ℝ × ℝ, R < max |p.1| |p.2| → b p = 0) : HasCompactSupport b := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) R) ?_
  intro p hp
  by_contra hnot
  rw [mem_closedBall_zero_iff, not_le] at hnot
  exact hp (hsupp p hnot)

/-- The inner half-line functional applied to a joint test is again an admissible 1D test, with
second-derivative bounds controlled by the `C⁴` norms of the joint test. -/
private lemma pole1D_slice_bounds {b : ℝ × ℝ → ℂ} {R : ℝ} {C : ℕ → ℝ} (hR : 0 ≤ R)
    (hb : ContDiff ℝ ∞ b) (hsupp : ∀ p, R < max |p.1| |p.2| → b p = 0)
    (hC : ∀ k p, ‖iteratedFDeriv ℝ k b p‖ ≤ C k) (τ : ℝ) :
    let gm : ℝ → ℂ := fun r => poleMinus1D (fun r' => b (r, r')) τ
    let gp : ℝ → ℂ := fun r => polePlus1D (fun r' => b (r, r')) τ
    (ContDiff ℝ 2 gm ∧ (∀ r, |r| > R → gm r = 0) ∧
      (∀ r, ‖gm r‖ ≤ 2 * R * Real.pi * (C 0 + C 2)) ∧
      ∀ r, ‖deriv (deriv gm) r‖ ≤ 2 * R * Real.pi * (C 2 + C 4)) ∧
    (ContDiff ℝ 2 gp ∧ (∀ r, |r| > R → gp r = 0) ∧
      (∀ r, ‖gp r‖ ≤ 2 * R * Real.pi * (C 0 + C 2)) ∧
      ∀ r, ‖deriv (deriv gp) r‖ ≤ 2 * R * Real.pi * (C 2 + C 4)) := by
  intro gm gp
  have hb_supp : HasCompactSupport b := hasCompactSupport_of_square hsupp
  obtain ⟨hcm, -, him, hcp, -, hip⟩ := Proofs.pole1D_slice_contDiff_iteratedDeriv hb hb_supp τ
  have hbound : ∀ k r,
      ‖poleMinus1D (fun r' => Proofs.partial1 k b (r, r')) τ‖ ≤
        2 * R * Real.pi * (C k + C (k + 2)) ∧
      ‖polePlus1D (fun r' => Proofs.partial1 k b (r, r')) τ‖ ≤
        2 * R * Real.pi * (C k + C (k + 2)) := by
    intro k r
    obtain ⟨h1, h2, h3, h4⟩ := partial1_slice_bounds hb hsupp hC k r
    exact norm_pole1D_le hR h1 h2 h3 h4 τ
  have hslice : ∀ r, |r| > R → (fun r' : ℝ => b (r, r')) = fun _ => 0 := fun r hr =>
    funext fun r' => hsupp (r, r') (lt_of_lt_of_le hr (le_max_left _ _))
  have hdd : ∀ g : ℝ → ℂ, deriv (deriv g) = iteratedDeriv 2 g := fun g => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hC2 : ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → ContDiff ℝ 2 g := fun g hg => by
    exact_mod_cast contDiff_infty.mp hg 2
  refine ⟨⟨hC2 _ hcm, fun r hr => ?_, fun r => ?_, fun r => ?_⟩,
    ⟨hC2 _ hcp, fun r hr => ?_, fun r => ?_, fun r => ?_⟩⟩
  · change poleMinus1D (fun r' => b (r, r')) τ = 0
    rw [hslice r hr]
    simp [poleMinus1D, oscFourier]
  · simpa [Proofs.partial1] using (hbound 0 r).1
  · rw [hdd, him 2 r]; exact (hbound 2 r).1
  · change polePlus1D (fun r' => b (r, r')) τ = 0
    rw [hslice r hr]
    simp [polePlus1D, oscFourier]
  · simpa [Proofs.partial1] using (hbound 0 r).2
  · rw [hdd, hip 2 r]; exact (hbound 2 r).2

/-- Uniform commutation of the 2D oscillatory pole jump with a summable polydisk Taylor series
of compactly supported smooth functions `b_i : ℝ × ℝ → ℂ` (Section 6.3 core: yielding
`ContDiff ℝ ∞`, compact support, `B (0, 0) = ∑' i, b i (0, 0)`, and termwise
`poleMinus2D` / `polePlus2D` summation). -/
theorem sec6_pole2D_series_commute
    {ι : Type*} [Countable ι]
    (R : ℝ) (hR : 0 < R)
    (b : ι → ℝ × ℝ → ℂ)
    (hb_smooth : ∀ i, ContDiff ℝ ∞ (b i))
    (hb_supp : ∀ i p, R < max |p.1| |p.2| → b i p = 0)
    (M : ℕ → ι → ℝ)
    (hM_sum : ∀ k : ℕ, Summable (M k))
    (hM_bound : ∀ (k : ℕ) (i : ι) (p : ℝ × ℝ), ‖iteratedFDeriv ℝ k (b i) p‖ ≤ M k i) :
    let B : ℝ × ℝ → ℂ := fun p => ∑' i, b i p
    ContDiff ℝ ∞ B ∧
    HasCompactSupport B ∧
    B (0, 0) = ∑' i, b i (0, 0) ∧
    (∀ τ : ℝ, Summable (fun i => poleMinus2D (b i) τ) ∧
      poleMinus2D B τ = ∑' i, poleMinus2D (b i) τ) ∧
    (∀ τ : ℝ, Summable (fun i => polePlus2D (b i) τ) ∧
      polePlus2D B τ = ∑' i, polePlus2D (b i) τ) := by
  intro B
  have hB_smooth : ContDiff ℝ ∞ B :=
    contDiff_tsum (N := ⊤) hb_smooth (fun k _ => hM_sum k) (fun k i p _ => hM_bound k i p)
  have hB_supp : ∀ p : ℝ × ℝ, R < max |p.1| |p.2| → B p = 0 := fun p hp => by
    simp [B, hb_supp _ p hp]
  have hslice : ∀ i, _ := fun i => pole1D_slice_bounds (C := fun k => M k i) hR.le (hb_smooth i)
    (hb_supp i) (fun k p => hM_bound k i p)
  have hin : ∀ τ r : ℝ,
      HasSum (fun i => poleMinus1D (fun r' => b i (r, r')) τ) (poleMinus1D (fun r' => B (r, r')) τ) ∧
      HasSum (fun i => polePlus1D (fun r' => b i (r, r')) τ) (polePlus1D (fun r' => B (r, r')) τ) := by
    intro τ r
    have hdata := fun i => partial1_slice_bounds (C := fun k => M k i) (hb_smooth i) (hb_supp i)
      (fun k p => hM_bound k i p) 0 r
    simp only [Proofs.partial1, iteratedDeriv_zero] at hdata
    exact hasSum_pole1D hR.le (fun i => (hdata i).1) (fun i => (hdata i).2.1) (hM_sum 0) (hM_sum 2)
      (fun i => (hdata i).2.2.1) (fun i => (hdata i).2.2.2) τ
  have hs02 : Summable fun i => 2 * R * Real.pi * (M 0 i + M 2 i) :=
    ((hM_sum 0).add (hM_sum 2)).mul_left _
  have hs24 : Summable fun i => 2 * R * Real.pi * (M 2 i + M 4 i) :=
    ((hM_sum 2).add (hM_sum 4)).mul_left _
  have hminus : ∀ τ : ℝ, HasSum (fun i => poleMinus2D (b i) τ) (poleMinus2D B τ) := by
    intro τ
    have hout := (hasSum_pole1D hR.le (fun i => (hslice i τ).1.1) (fun i => (hslice i τ).1.2.1)
      hs02 hs24 (fun i => (hslice i τ).1.2.2.1) (fun i => (hslice i τ).1.2.2.2) τ).1
    simp only [fun r => (hin τ r).1.tsum_eq] at hout
    exact hout
  have hplus : ∀ τ : ℝ, HasSum (fun i => polePlus2D (b i) τ) (polePlus2D B τ) := by
    intro τ
    have hout := (hasSum_pole1D hR.le (fun i => (hslice i τ).2.1) (fun i => (hslice i τ).2.2.1)
      hs02 hs24 (fun i => (hslice i τ).2.2.2.1) (fun i => (hslice i τ).2.2.2.2) τ).2
    simp only [fun r => (hin τ r).2.tsum_eq] at hout
    exact hout
  exact ⟨hB_smooth, hasCompactSupport_of_square hB_supp, rfl,
    fun τ => ⟨(hminus τ).summable, (hminus τ).tsum_eq.symm⟩,
    fun τ => ⟨(hplus τ).summable, (hplus τ).tsum_eq.symm⟩⟩

end
end IsingNontrivialScattering
