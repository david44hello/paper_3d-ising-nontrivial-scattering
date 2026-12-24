-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec2OddSpectrum
import IsingNontrivialScattering.Proofs.Sec3Group5Join
import IsingNontrivialScattering.Proofs.Sec3SourceDecay
import IsingNontrivialScattering.Proofs.Sec4AmputationAndLattice
import IsingNontrivialScattering.Proofs.Sec4Group678Bridge
import IsingNontrivialScattering.Proofs.Sec5PairSmallAndCT
import IsingNontrivialScattering.Proofs.Sec5PairSpectralJoin
import IsingNontrivialScattering.Proofs.Sec6DoubleIntegral
import IsingNontrivialScattering.Proofs.Sec6Scattering
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open MeasureTheory Filter Topology

/-! ### Section 6.1: Absolute convergence of the integral in Eq. (6.3)

The right side of Eq. (6.3) is an integral over `(u, v) ∈ ℝ × ℝ`. This file proves that it converges absolutely,
for every total momentum `P`, when `z` is near `2m` with `z.re < 2m` and the other parameters are small.

The proof is a pointwise bound on the amputated connected function `U = Uj_dens` in all nine variables.
Write `Q = |s| + |s'| + |y| + |y'|`. There is one rate `c > 0` such that for every `η > 0`

`|U| ≤ K exp (-(2m - η) T - c Q - κ |X|)` for `T ≥ 0`, and `|U| ≤ K exp (-c |T| - c Q - κ |X|)` for `T < 0`.

The rate `c` does not depend on `η`. This is what allows a fixed neighborhood in the other parameters for all `z.re < 2m`.
1. For `T < 0`, and for `0 ≤ T ≤ Q + 4`, the diameter bound of Lemma 3.1 is enough.
2. For `T ≥ Q + 4` the Cauchy-Schwarz inequality for the pair kernel, with both reflection depths equal to `T / 2`,
   bounds the pair covariance by the reflected covariances. The mass gap `2m` of the even sector moves the depth `T / 2`
   back to a depth of order `|s| + |y|`, and Lemma 3.1 is applied there. This gives `exp (-2mT - c Q)` for every `X`.
3. For `T ≥ Q + 4` and `|X| ≤ 8 T` the factor `exp (-κ |X|)` costs a small part of the rate in `T`.
   For `|X| > 8 T` the diameter bound is enough. -/

/-! #### Part 1: Elementary estimates -/

private lemma s6c_norm2_nonneg (y : Vec2) : 0 ≤ norm2 y := Real.sqrt_nonneg _

private lemma s6c_norm2_sq (y : Vec2) : norm2 y ^ 2 = normSq2 y :=
  Real.sq_sqrt (by unfold normSq2 dot2; nlinarith [mul_self_nonneg y.1, mul_self_nonneg y.2])

private lemma s6c_norm2_zero : norm2 (0, 0) = 0 := by simp [norm2, normSq2, dot2]

private lemma s6c_poly_exp {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (1 + x) ^ 2 * Real.exp (-α * x) ≤ (max 1 (2 / α)) ^ 2 := by
  set L : ℝ := max 1 (2 / α) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have hx_le : x ≤ L * ((α / 2) * x) := by
    have h1 : (2 / α) * ((α / 2) * x) = x := by field_simp
    calc x = (2 / α) * ((α / 2) * x) := h1.symm
      _ ≤ L * ((α / 2) * x) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hlin : 1 + x ≤ L * Real.exp ((α / 2) * x) := by
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((α / 2) * x)) (zero_le_one.trans hL1)
    linarith
  calc (1 + x) ^ 2 * Real.exp (-α * x)
      ≤ (L * Real.exp ((α / 2) * x)) ^ 2 * Real.exp (-α * x) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hlin 2) (Real.exp_pos _).le
    _ = L ^ 2 * (Real.exp ((α / 2) * x) * Real.exp ((α / 2) * x) * Real.exp (-α * x)) := by ring
    _ = L ^ 2 := by
        rw [← Real.exp_add, ← Real.exp_add, show (α / 2) * x + (α / 2) * x + -α * x = 0 by ring,
          Real.exp_zero, mul_one]

private lemma s6c_diam_sq (T s s' : ℝ) (X y y' : Vec2) :
    T ^ 2 + normSq2 X + (s ^ 2 + s' ^ 2 + normSq2 y + normSq2 y') / 4 ≤
      fourDiam (pairCoords T s s' X y y') ^ 2 := by
  have hsq : ∀ (u v : Vec3) (D : ℝ), dist3 u v ≤ D → normSq3 (sub3 u v) ≤ D ^ 2 := by
    intro u v D h
    have h0 : 0 ≤ normSq3 (sub3 u v) := by
      unfold normSq3 dot3
      nlinarith [mul_self_nonneg (sub3 u v).1, mul_self_nonneg (sub3 u v).2.1,
        mul_self_nonneg (sub3 u v).2.2]
    calc normSq3 (sub3 u v) = dist3 u v ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have h02 := hsq (pairCoords T s s' X y y' 0) (pairCoords T s s' X y y' 2) _
    (show _ ≤ fourDiam (pairCoords T s s' X y y') by
      unfold fourDiam; exact le_max_of_le_left (le_max_right _ _))
  have h03 := hsq (pairCoords T s s' X y y' 0) (pairCoords T s s' X y y' 3) _
    (show _ ≤ fourDiam (pairCoords T s s' X y y') by
      unfold fourDiam; exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))
  have h12 := hsq (pairCoords T s s' X y y' 1) (pairCoords T s s' X y y' 2) _
    (show _ ≤ fourDiam (pairCoords T s s' X y y') by
      unfold fourDiam; exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))
  have h13 := hsq (pairCoords T s s' X y y' 1) (pairCoords T s s' X y y' 3) _
    (show _ ≤ fourDiam (pairCoords T s s' X y y') by
      unfold fourDiam; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  generalize fourDiam (pairCoords T s s' X y y') = D at h02 h03 h12 h13 ⊢
  simp only [pairCoords, normSq3, dot3, sub3] at h02 h03 h12 h13
  simp only [normSq2, dot2]
  nlinarith [h02, h03, h12, h13]

/-- The diameter controls all nine coordinates in the quadratic sense. -/
private lemma s6c_diam_lb (T s s' : ℝ) (X y y' : Vec2) :
    T ^ 2 + norm2 X ^ 2 + (|s| + |s'| + norm2 y + norm2 y') ^ 2 / 16 ≤
      fourDiam (pairCoords T s s' X y y') ^ 2 := by
  have h := s6c_diam_sq T s s' X y y'
  have hs := sq_abs s
  have hs' := sq_abs s'
  rw [← s6c_norm2_sq, ← s6c_norm2_sq, ← s6c_norm2_sq] at h
  nlinarith [sq_nonneg (|s| - |s'|), sq_nonneg (|s| - norm2 y), sq_nonneg (|s| - norm2 y'),
    sq_nonneg (|s'| - norm2 y), sq_nonneg (|s'| - norm2 y'), sq_nonneg (norm2 y - norm2 y')]

private lemma s6c_diam_nonneg (T s s' : ℝ) (X y y' : Vec2) :
    0 ≤ fourDiam (pairCoords T s s' X y y') := by
  refine le_trans ?_ (sec3_pair_coords_geometry.1 T s s' X y y').1
  positivity

/-- Linear lower bound on the diameter when the time separation is not the dominant length. -/
private lemma s6c_outer_lb {T Q N D : ℝ} (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hTQ : T ≤ Q + 4) (h : T ^ 2 + N ^ 2 + Q ^ 2 / 16 ≤ D ^ 2) :
    (101 / 100) * T + (1 / 100) * (Q + N) - 5 ≤ D := by
  set R : ℝ := max (T - 4) 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR1 : T - 4 ≤ R := le_max_left _ _
  have hRT : R ≤ T := max_le (by linarith) hT
  have hRQ : R ≤ Q := max_le (by linarith) hQ
  have hRsq : R ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hR0 hRT 2
  have hkey : (R + (R + Q + N) / 100) ^ 2 ≤ D ^ 2 := by
    have h1 : R * R ≤ Q * Q := mul_le_mul hRQ hRQ hR0 hQ
    have h2 : R * Q ≤ Q * Q := mul_le_mul_of_nonneg_right hRQ hQ
    have h3 : R * N ≤ Q * N := mul_le_mul_of_nonneg_right hRQ hN
    nlinarith [sq_nonneg (Q - N)]
  have := (abs_le_of_sq_le_sq' hkey hD).2
  linarith

private lemma s6c_neg_lb {T Q N D : ℝ} (hD : 0 ≤ D)
    (h : T ^ 2 + N ^ 2 + Q ^ 2 / 16 ≤ D ^ 2) : (|T| + N + Q) / 8 ≤ D := by
  refine (abs_le_of_sq_le_sq' ?_ hD).2
  have hT := sq_abs T
  nlinarith [sq_nonneg (|T| - N), sq_nonneg (|T| - Q), sq_nonneg (N - Q)]

/-! #### Part 2: The connected part and the pair covariance -/

/-- `ursell4 (a 0 x) = Uj_dens (x₀ - x₃, x₁ - x₃, x₂ - x₃)` at every configuration `x`. -/
private lemma s6c_ursell4_eq_Uj (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : FourCurrentTestedField S) (x : Fin 4 → Vec3) :
    ursell4 S.source.P (S.source.a 0 x) =
      S.Uj_dens (sub3 (x 0) (x 3), sub3 (x 1) (x 3), sub3 (x 2) (x 3)) := by
  let K : Vec3 → ℝ := ampKernel S.m S.oddMasses.toList S.b
  let u : Vec3 × Vec3 × Vec3 := (sub3 (x 0) (x 3), sub3 (x 1) (x 3), sub3 (x 2) (x 3))
  have hμD_ac : S.μ_D = volume.withDensity (fun v => ENNReal.ofReal (S.D_dens v)) :=
    (sec4_close_group6_and_7_unified S.pairings S.G S.hG_meas S.hG_nonneg S.hG_even S.hG_loc
      S.μ_D E.M E.hM_pos E.hM_top E.g E.hg_nn E.hg_sym1 E.hg_sym2 E.hg_sym3
      E.hg_step1 E.hg_step2 E.hg_step3 E.hCp E.hp0 E.hp E.hcent_maj E.hG2_weak
      E.D_diff E.hDn_nn E.hhuang25_1 E.hhuang25_2 E.hhuang213 E.hD4_weak).2.1
  have hK := sec4_laplace_ampKernel S.m S.oddMasses S.b S.hb_sm S.hb_supp
  have htest : ∀ v : Fin 4 → Vec3, ∀ i : Fin 4,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => K (sub3 (v i) z)) ∧
        HasCompactSupport (fun z => K (sub3 (v i) z)) := fun v i =>
    ⟨hK.1.comp (contDiff_const.sub contDiff_id),
      hK.2.1.comp_homeomorph (Homeomorph.subLeft (v i))⟩
  have ha0 : ∀ v : Fin 4 → Vec3,
      (fun i w => T.φ (fun z => K (sub3 (v i) z)) w) = S.source.a 0 v := fun v => by
    funext i w; exact (T.hsource_a0 v i w).symm
  have hx := T.hD_def_mu (fun i z => K (sub3 (x i) z)) (htest x)
  have hu := T.hD_def_mu (fun i z => K (sub3 (fourVec0 u i) z)) (htest (fourVec0 u))
  rw [ha0 x] at hx
  rw [ha0 (fourVec0 u)] at hu
  have h8 : S.Uj_dens u = ursell4 S.source.P (S.source.a 0 (fourVec0 u)) := by
    have h := (sec4_close_group8_from_muD_def S.source.P S.m S.oddMasses S.b S.hb_sm S.hb_supp
      S.μ_D hμD_ac T.φ T.hD_def_mu u).1
    dsimp only at h
    rw [show (fun i w => T.φ (fun z => ampKernel S.m S.oddMasses.toList S.b
      (sub3 (fourVec0 u i) z)) w) = S.source.a 0 (fourVec0 u) from ha0 (fourVec0 u)] at h
    exact h
  change _ = S.Uj_dens u
  rw [h8]
  refine hx.trans (Eq.trans ?_ hu.symm)
  congr 1
  have hHaar2 : (volume : Measure Vec2).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hHaar3 : (volume : Measure Vec3).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [← integral_add_right_eq_self (fun x4 : Vec3 => ∫ v : Vec3 × Vec3 × Vec3,
    K (sub3 (x 0) (add3 v.1 x4)) * K (sub3 (x 1) (add3 v.2.1 x4)) *
      K (sub3 (x 2) (add3 v.2.2 x4)) * K (sub3 (x 3) x4) ∂S.μ_D) (x 3)]
  refine integral_congr_ae (Eventually.of_forall fun x4 => ?_)
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have hshift : ∀ p q : Vec3, sub3 p (add3 q (x4 + x 3)) = sub3 (sub3 p (x 3)) (add3 q x4) := by
    intro p q
    ext <;> simp only [sub3, add3, Prod.fst_add, Prod.snd_add] <;> ring
  have hlast : sub3 (x 3) (x4 + x 3) = sub3 (0, 0, 0) x4 := by
    ext <;> simp only [sub3, Prod.fst_add, Prod.snd_add] <;> ring
  dsimp only
  rw [hshift, hshift, hshift, hlast]
  rfl

private lemma s6c_abs_Uj_eq (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : FourCurrentTestedField S) (τ s s' : ℝ) (X y y' : Vec2) :
    |S.Uj_dens (pairCoordsDiffFun ((τ, s, s'), (X, y, y')))| =
      S.source.UjDerivAbs 0 (pairCoords τ s s' X y y') :=
  congrArg abs (s6c_ursell4_eq_Uj S E T (pairCoords τ s s' X y y')).symm

private lemma s6c_cross_le (S : SourceDecaySystem) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hcov : ∀ x i j, i ≠ j →
      |∫ w, S.a 0 x i w * S.a 0 x j w ∂S.P| ≤ C₂ * Real.exp (-S.M * dist3 (x i) (x j)))
    (x : Fin 4 → Vec3) {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l) {d : ℝ}
    (hd : d ≤ dist3 (x i) (x j) + dist3 (x k) (x l)) :
    |(∫ w, S.a 0 x i w * S.a 0 x j w ∂S.P) * (∫ w, S.a 0 x k w * S.a 0 x l w ∂S.P)| ≤
      C₂ ^ 2 * Real.exp (-S.M * d) := by
  have hM : 0 < S.M := by linarith [S.hm_pos, S.hM_lower]
  rw [abs_mul]
  calc _ ≤ (C₂ * Real.exp (-S.M * dist3 (x i) (x j))) * (C₂ * Real.exp (-S.M * dist3 (x k) (x l))) :=
        mul_le_mul (hcov x i j hij) (hcov x k l hkl) (abs_nonneg _) (by positivity)
    _ = C₂ ^ 2 * (Real.exp (-S.M * dist3 (x i) (x j)) * Real.exp (-S.M * dist3 (x k) (x l))) := by
        ring
    _ ≤ _ := by
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)

private lemma s6c_two_norm3_le (u v : Vec3) (τ : ℝ) (X : Vec2)
    (h1 : u.1 + v.1 = -2 * τ) (h2 : u.2.1 + v.2.1 = -2 * X.1) (h3 : u.2.2 + v.2.2 = -2 * X.2) :
    τ + norm2 X ≤ norm3 u + norm3 v := by
  have hu : 0 ≤ normSq3 u := by unfold normSq3 dot3; nlinarith
  have hv : 0 ≤ normSq3 v := by unfold normSq3 dot3; nlinarith
  have hX : 0 ≤ normSq2 X := by unfold normSq2 dot2; nlinarith
  have hcs : dot3 u v ≤ norm3 u * norm3 v := by
    unfold norm3
    rw [← Real.sqrt_mul hu]
    refine Real.le_sqrt_of_sq_le ?_
    unfold normSq3 dot3
    nlinarith [sq_nonneg (u.1 * v.2.1 - u.2.1 * v.1), sq_nonneg (u.1 * v.2.2 - u.2.2 * v.1),
      sq_nonneg (u.2.1 * v.2.2 - u.2.2 * v.2.1)]
  have hsum : normSq3 u + normSq3 v + 2 * dot3 u v = 4 * τ ^ 2 + 4 * normSq2 X := by
    have e : normSq3 u + normSq3 v + 2 * dot3 u v =
        (u.1 + v.1) ^ 2 + (u.2.1 + v.2.1) ^ 2 + (u.2.2 + v.2.2) ^ 2 := by
      unfold normSq3 dot3; ring
    rw [e, h1, h2, h3]; unfold normSq2 dot2; ring
  have hu2 : norm3 u ^ 2 = normSq3 u := Real.sq_sqrt hu
  have hv2 : norm3 v ^ 2 = normSq3 v := Real.sq_sqrt hv
  have hX2 : norm2 X ^ 2 = normSq2 X := Real.sq_sqrt hX
  have hu0 : 0 ≤ norm3 u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ norm3 v := Real.sqrt_nonneg _
  refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
  nlinarith [sq_nonneg (τ - norm2 X), sq_nonneg (τ + norm2 X)]

/-- The pair covariance differs from the connected part by two crossed pairings, and both of them
span the time separation `τ` and the center separation `X`. -/
private lemma s6c_pairCov_sub_Uj (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : FourCurrentTestedField S) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hcov : ∀ x i j, i ≠ j →
      |∫ w, S.source.a 0 x i w * S.source.a 0 x j w ∂S.source.P| ≤
        C₂ * Real.exp (-S.source.M * dist3 (x i) (x j)))
    (τ s s' : ℝ) (X y y' : Vec2) :
    |S.source.pairCov (pairCoords τ s s' X y y') -
        S.Uj_dens (pairCoordsDiffFun ((τ, s, s'), (X, y, y')))| ≤
      2 * C₂ ^ 2 * Real.exp (-S.source.M * (τ + norm2 X)) := by
  set x := pairCoords τ s s' X y y' with hx
  have hdec : S.source.pairCov x - S.Uj_dens (pairCoordsDiffFun ((τ, s, s'), (X, y, y'))) =
      (∫ w, S.source.a 0 x 0 w * S.source.a 0 x 2 w ∂S.source.P) *
          (∫ w, S.source.a 0 x 1 w * S.source.a 0 x 3 w ∂S.source.P) +
        (∫ w, S.source.a 0 x 0 w * S.source.a 0 x 3 w ∂S.source.P) *
          (∫ w, S.source.a 0 x 1 w * S.source.a 0 x 2 w ∂S.source.P) := by
    change S.source.pairCov x - S.Uj_dens (sub3 (x 0) (x 3), sub3 (x 1) (x 3), sub3 (x 2) (x 3)) = _
    rw [← s6c_ursell4_eq_Uj S E T x]
    unfold SourceDecaySystem.pairCov ursell4
    ring
  have hg1 : τ + norm2 X ≤ dist3 (x 0) (x 2) + dist3 (x 1) (x 3) := by
    refine s6c_two_norm3_le _ _ τ X ?_ ?_ ?_ <;> simp only [hx, sub3, pairCoords] <;> ring
  have hg2 : τ + norm2 X ≤ dist3 (x 0) (x 3) + dist3 (x 1) (x 2) := by
    refine s6c_two_norm3_le _ _ τ X ?_ ?_ ?_ <;> simp only [hx, sub3, pairCoords] <;> ring
  have h1 := s6c_cross_le S.source hC₂ hcov x
    (show (0 : Fin 4) ≠ 2 by decide) (show (1 : Fin 4) ≠ 3 by decide) hg1
  have h2 := s6c_cross_le S.source hC₂ hcov x
    (show (0 : Fin 4) ≠ 3 by decide) (show (1 : Fin 4) ≠ 2 by decide) hg2
  rw [hdec]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- Diameter bound of Lemma 3.1 with the polynomial factor absorbed. -/
private lemma s6c_Uj_diam (S : SourceDecaySystem) {C : ℝ} (hC : 0 < C)
    (hdiam : ∀ x : Fin 4 → Vec3,
      S.UjDerivAbs 0 x ≤ C * (1 + fourDiam x) ^ 2 * Real.exp (-2 * S.m * fourDiam x))
    {ε : ℝ} (hε : 0 < ε) (T s s' : ℝ) (X y y' : Vec2) :
    S.UjDerivAbs 0 (pairCoords T s s' X y y') ≤ C * (max 1 (2 / ε)) ^ 2 *
      Real.exp (-(2 * S.m - ε) * fourDiam (pairCoords T s s' X y y')) := by
  have hD := s6c_diam_nonneg T s s' X y y'
  refine (hdiam _).trans ?_
  generalize fourDiam (pairCoords T s s' X y y') = D at hD ⊢
  have hsplit : Real.exp (-2 * S.m * D) = Real.exp (-ε * D) * Real.exp (-(2 * S.m - ε) * D) := by
    rw [← Real.exp_add]; congr 1; ring
  calc C * (1 + D) ^ 2 * Real.exp (-2 * S.m * D)
      = C * ((1 + D) ^ 2 * Real.exp (-ε * D)) * Real.exp (-(2 * S.m - ε) * D) := by
        rw [hsplit]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (s6c_poly_exp hε hD) hC.le) (Real.exp_pos _).le

/-! #### Part 3: Reflected pair covariances -/

/-- Mass gap of the even sector: the reflected spectral measures give no mass to energies below `2m`. -/
private lemma s6c_nu_low_zero (S : FixedDiskSystem) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) {a s : ℝ} (y : Vec2) (ha : |s| / 2 + 2 ≤ a) :
    PS.ν a s y { q | q.1 < 2 * S.m } = 0 := by
  have hm_eq : SL.oddSys.m = S.m := SL.hodd_m.trans (S.fourCurrent.hsource_m.trans S.hfc_m)
  refine measure_mono_null (fun q hq => ?_) (PS.hν_supp a s y ha)
  rintro ⟨h0, _, hspec⟩
  have hgap := prop_oddspectrum_even_gap SL.oddSys PS.evenRow _ hspec
  rw [hm_eq] at hgap
  have hle : Real.sqrt (q.1 ^ 2 - normSq2 q.2) ≤ q.1 := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq h0)
    have : 0 ≤ normSq2 q.2 := by unfold normSq2 dot2; nlinarith
    linarith
  have hq' : q.1 < 2 * S.m := hq
  linarith

/-- The reflected pair covariance decreases at least at the rate `4m` in the reflection depth. -/
private lemma s6c_reflCov_mono (S : FixedDiskSystem) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) {b a s : ℝ} (y : Vec2) (hb : |s| / 2 + 2 ≤ b) (hba : b ≤ a) :
    S.fourCurrent.source.pairCov (reflectedPairCoords a s y) ≤
      Real.exp (-4 * S.m * (a - b)) * S.fourCurrent.source.pairCov (reflectedPairCoords b s y) := by
  have hfin := PS.instFinν b s y hb
  have hshift := PS.hν_shift b (a - b) s y hb (sub_nonneg.mpr hba)
  rw [show b + (a - b) = a by ring] at hshift
  rw [← PS.hν_mass a s y (hb.trans hba), ← PS.hν_mass b s y hb, hshift,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hae : ∀ᵐ q ∂PS.ν b s y, 2 * S.m ≤ q.1 := by
    rw [ae_iff]
    simpa only [not_le] using s6c_nu_low_zero S SL PS y hb
  have hle : ∫⁻ q, ENNReal.ofReal (Real.exp (-2 * (a - b) * q.1)) ∂PS.ν b s y ≤
      ENNReal.ofReal (Real.exp (-4 * S.m * (a - b))) * PS.ν b s y Set.univ := by
    rw [← lintegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with q hq
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (by nlinarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hba)]))
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)) hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Cauchy-Schwarz inequality for the pair covariance at time separation `a + a'`. -/
private lemma s6c_pairCov_cs (S : FixedDiskSystem) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) {a s a' s' : ℝ} (X y y' : Vec2)
    (ha : |s| / 2 + 2 ≤ a) (ha' : |s'| / 2 + 2 ≤ a') :
    |S.fourCurrent.source.pairCov (pairCoords (a + a') s s' X y y')| ≤
      Real.sqrt (S.fourCurrent.source.pairCov (reflectedPairCoords a s y)) *
        Real.sqrt (S.fourCurrent.source.pairCov (reflectedPairCoords a' s' y')) := by
  have hfin := PS.instFinν a s y ha
  have hfin' := PS.instFinν a' s' y' ha'
  obtain ⟨-, h⟩ := PS.hκ_cs a s y a' s' y' ha ha' (fun _ => 1) (fun _ => 1)
    measurable_const measurable_const (fun _ => zero_le_one) (fun _ => zero_le_one)
    (integrable_const _) (integrable_const _)
  simp only [one_pow, one_mul, integral_const, smul_eq_mul, mul_one, measureReal_def] at h
  rw [PS.hν_mass a s y ha, PS.hν_mass a' s' y' ha'] at h
  refine le_trans ?_ h
  rw [← Real.norm_eq_abs, ← Complex.norm_real,
    PS.hpairCov_eq a s y a' s' y' (a + a') X ha ha' le_rfl]
  refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall fun q => ?_))
  dsimp only
  have hre : (-(((a + a' - a - a') * q.1 : ℝ) : ℂ) + Complex.I * ((dot2 q.2 X : ℝ) : ℂ)).re = 0 := by
    rw [show a + a' - a - a' = 0 by ring]; simp
  rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul]

/-- Decay of the reflected pair covariance: rate `4m` in the depth and a fixed rate in `|s| + |y|`. -/
private lemma s6c_reflCov_decay (S : FixedDiskSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (TF : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (s : ℝ) (y : Vec2) (a : ℝ), |s| / 2 + 2 ≤ a → norm2 y / 2 ≤ a →
      S.fourCurrent.source.pairCov (reflectedPairCoords a s y) ≤
        K * Real.exp (-4 * S.m * a - c * (|s| + norm2 y)) := by
  obtain ⟨C, hC, haxis, hdiam⟩ := lem_productgap S.fourCurrent.source SL 0
  obtain ⟨C₂f, -, hC₂f, -, hcovf, -⟩ := sec3_derive_hcov_and_slab_bounds S.fourCurrent.source SL
  have hC₂ : 0 ≤ C₂f 0 := hC₂f 0
  have hm_src : S.fourCurrent.source.m = S.m := S.fourCurrent.hsource_m.trans S.hfc_m
  have hM_src : S.fourCurrent.source.M = S.M := S.hfc_M
  have hm : 0 < S.m := S.hm_pos
  have hβ : 0 < S.M - 2 * S.m := by linarith [S.hB_lower, S.hB_upper]
  have hα : 0 < S.M - S.m := by linarith
  -- The reflected covariance is the connected part plus the crossed pairings.
  have hsplit : ∀ (b s : ℝ) (y : Vec2),
      S.fourCurrent.source.pairCov (reflectedPairCoords b s y) ≤
        S.fourCurrent.source.UjDerivAbs 0 (reflectedPairCoords b s y) +
          2 * C₂f 0 ^ 2 * Real.exp (-S.M * (2 * b)) := by
    intro b s y
    have h := s6c_pairCov_sub_Uj S.fourCurrent E TF hC₂ (hcovf 0) (2 * b) s s (0, 0) y y
    rw [s6c_norm2_zero, add_zero, hM_src] at h
    have h1 := s6c_abs_Uj_eq S.fourCurrent E TF (2 * b) s s (0, 0) y y
    have h2 := le_abs_self (S.fourCurrent.Uj_dens (pairCoordsDiffFun ((2 * b, s, s), ((0, 0), y, y))))
    rw [h1] at h2
    have h3 := (abs_le.mp h).2
    unfold reflectedPairCoords
    linarith
  set c : ℝ := min ((S.M - 2 * S.m) / 2) (S.m / 10) with hc
  have hc0 : 0 < c := lt_min (by linarith) (by linarith)
  have hcβ : c ≤ (S.M - 2 * S.m) / 2 := min_le_left _ _
  have hcm : c ≤ S.m / 10 := min_le_right _ _
  set K₁ : ℝ := C * 169 * (max 1 (2 / (S.M - S.m))) ^ 2 * Real.exp (2 * (S.M - S.m)) with hK₁
  set K₂ : ℝ := C * (max 1 (2 / (S.m / 6))) ^ 2 with hK₂
  set K₃ : ℝ := 2 * C₂f 0 ^ 2 with hK₃
  have hmax1 : 0 < max 1 (2 / (S.M - S.m)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmax2 : 0 < max 1 (2 / (S.m / 6)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  have hK₃0 : 0 ≤ K₃ := by positivity
  refine ⟨K₁ + K₂ + K₃, c, by positivity, hc0, fun s y a ha hya => ?_⟩
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hy0 : 0 ≤ norm2 y := s6c_norm2_nonneg y
  -- It is enough to have the bound at one admissible smaller depth.
  have hreduce : ∀ b : ℝ, |s| / 2 + 2 ≤ b → b ≤ a →
      S.fourCurrent.source.UjDerivAbs 0 (reflectedPairCoords b s y) ≤
        (K₁ + K₂) * Real.exp (-4 * S.m * b - c * (|s| + norm2 y)) →
      -S.M * (2 * b) ≤ -4 * S.m * b - c * (|s| + norm2 y) →
      S.fourCurrent.source.pairCov (reflectedPairCoords a s y) ≤
        (K₁ + K₂ + K₃) * Real.exp (-4 * S.m * a - c * (|s| + norm2 y)) := by
    intro b hb hba hU hX
    have h1 : S.fourCurrent.source.pairCov (reflectedPairCoords b s y) ≤
        (K₁ + K₂ + K₃) * Real.exp (-4 * S.m * b - c * (|s| + norm2 y)) := by
      have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hX) hK₃0
      have h3 := hsplit b s y
      linarith
    refine (s6c_reflCov_mono S SL PS y hb hba).trans
      ((mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq ?_)
    have hexp : Real.exp (-4 * S.m * (a - b)) * Real.exp (-4 * S.m * b - c * (|s| + norm2 y)) =
        Real.exp (-4 * S.m * a - c * (|s| + norm2 y)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  have hcsum : c * (|s| + norm2 y) ≤ (S.M - 2 * S.m) / 2 * (|s| + norm2 y) :=
    mul_le_mul_of_nonneg_right hcβ (by positivity)
  by_cases hcase : norm2 y ≤ |s| + 4
  · -- The time gaps of the reflected configuration are enough.
    refine hreduce (|s| / 2 + 2) le_rfl ha ?_ ?_
    · have hgeom := sec5_reflectedPairCoords_geometry (|s| / 2 + 2) s y (by linarith)
      have hU := haxis (reflectedPairCoords (|s| / 2 + 2) s y) (1, 0, 0) (by simp [normSq3, dot3])
      dsimp only at hU
      rw [hgeom.2.1, hm_src, hM_src] at hU
      have hD0 : 0 ≤ fourDiam (reflectedPairCoords (|s| / 2 + 2) s y) := hy0.trans hgeom.2.2.1
      have hD1 : 1 + fourDiam (reflectedPairCoords (|s| / 2 + 2) s y) ≤ 13 * (1 + |s|) := by
        linarith [hgeom.1]
      have hD2 : (1 + fourDiam (reflectedPairCoords (|s| / 2 + 2) s y)) ^ 2 ≤ 169 * (1 + |s|) ^ 2 :=
        (pow_le_pow_left₀ (by linarith) hD1 2).trans_eq (by ring)
      have hexp : Real.exp (-S.M * (|s| + |s|) - 2 * S.m * (2 * (|s| / 2 + 2) - |s|)) =
          Real.exp (-(S.M - S.m) * |s|) *
            Real.exp (-4 * S.m * (|s| / 2 + 2) - (S.M - S.m) * |s|) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp (-4 * S.m * (|s| / 2 + 2) - (S.M - S.m) * |s|) ≤
          Real.exp (2 * (S.M - S.m)) *
            Real.exp (-4 * S.m * (|s| / 2 + 2) - c * (|s| + norm2 y)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : (S.M - 2 * S.m) / 2 * (|s| + norm2 y) ≤ (S.M - S.m) / 2 * (2 * |s| + 4) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        linarith
      calc _ ≤ _ := hU
        _ ≤ C * (169 * (1 + |s|) ^ 2) * (Real.exp (-(S.M - S.m) * |s|) *
            Real.exp (-4 * S.m * (|s| / 2 + 2) - (S.M - S.m) * |s|)) := by
            rw [hexp]; gcongr
        _ = C * 169 * ((1 + |s|) ^ 2 * Real.exp (-(S.M - S.m) * |s|)) *
            Real.exp (-4 * S.m * (|s| / 2 + 2) - (S.M - S.m) * |s|) := by ring
        _ ≤ C * 169 * (max 1 (2 / (S.M - S.m))) ^ 2 * (Real.exp (2 * (S.M - S.m)) *
            Real.exp (-4 * S.m * (|s| / 2 + 2) - c * (|s| + norm2 y))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (s6c_poly_exp hα hs0) (by positivity)) hexp2
              (Real.exp_pos _).le (by positivity)
        _ = K₁ * Real.exp (-4 * S.m * (|s| / 2 + 2) - c * (|s| + norm2 y)) := by rw [hK₁]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    · have h1 : (S.M - 2 * S.m) / 2 * (|s| + norm2 y) ≤ (S.M - 2 * S.m) / 2 * (2 * (|s| + 4)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
  · -- The spatial extent dominates: the diameter bound at depth `|y| / 2`.
    push Not at hcase
    refine hreduce (norm2 y / 2) (by linarith) hya ?_ ?_
    · have hD0 := s6c_diam_nonneg (2 * (norm2 y / 2)) s s (0, 0) y y
      have hU := s6c_Uj_diam S.fourCurrent.source hC hdiam (show 0 < S.m / 6 by positivity)
        (2 * (norm2 y / 2)) s s (0, 0) y y
      have hDsq := s6c_diam_sq (2 * (norm2 y / 2)) s s (0, 0) y y
      rw [← s6c_norm2_sq, ← s6c_norm2_sq, s6c_norm2_zero] at hDsq
      rw [hm_src] at hU
      change S.fourCurrent.source.UjDerivAbs 0 (pairCoords (2 * (norm2 y / 2)) s s (0, 0) y y) ≤ _
      refine hU.trans ?_
      generalize fourDiam (pairCoords (2 * (norm2 y / 2)) s s (0, 0) y y) = D at hD0 hDsq ⊢
      have hD : 6 / 5 * norm2 y ≤ D := by
        refine (abs_le_of_sq_le_sq' ?_ hD0).2
        nlinarith [sq_nonneg s, sq_nonneg (norm2 y)]
      have hexp : -(2 * S.m - S.m / 6) * D ≤
          -4 * S.m * (norm2 y / 2) - c * (|s| + norm2 y) := by
        have h1 := mul_le_mul_of_nonneg_left hD (show 0 ≤ 2 * S.m - S.m / 6 by linarith)
        have h2 : c * (|s| + norm2 y) ≤ S.m / 10 * (2 * norm2 y) :=
          mul_le_mul hcm (by linarith) (by positivity) (by positivity)
        linarith
      calc _ ≤ K₂ * Real.exp (-4 * S.m * (norm2 y / 2) - c * (|s| + norm2 y)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hK₂0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    · have h1 : (S.M - 2 * S.m) / 2 * (|s| + norm2 y) ≤ (S.M - 2 * S.m) / 2 * (2 * norm2 y) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith

/-! #### Part 4: Pointwise decay of the connected part in all nine variables -/

/-- Separated times: a bound with the full rate `2m` in `T` and a fixed rate in the relative
coordinates, uniform in `X`. -/
private lemma s6c_Uj_inner (S : FixedDiskSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (TF : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (T s s' : ℝ) (X y y' : Vec2),
      |s| + |s'| + norm2 y + norm2 y' + 4 ≤ T →
      |S.fourCurrent.Uj_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y')))| ≤
        K * Real.exp (-2 * S.m * T - c * (|s| + |s'| + norm2 y + norm2 y')) := by
  obtain ⟨K, c, hK, hc, hrefl⟩ := s6c_reflCov_decay S E TF SL PS
  obtain ⟨C₂f, -, hC₂f, -, hcovf, -⟩ := sec3_derive_hcov_and_slab_bounds S.fourCurrent.source SL
  have hC₂ : 0 ≤ C₂f 0 := hC₂f 0
  have hM_src : S.fourCurrent.source.M = S.M := S.hfc_M
  have hm : 0 < S.m := S.hm_pos
  have hβ : 0 < S.M - 2 * S.m := by linarith [S.hB_lower, S.hB_upper]
  set c₁ : ℝ := min (c / 2) (S.M - 2 * S.m) with hc₁
  have hc₁0 : 0 < c₁ := lt_min (by linarith) hβ
  have hc₁c : c₁ ≤ c / 2 := min_le_left _ _
  have hc₁β : c₁ ≤ S.M - 2 * S.m := min_le_right _ _
  refine ⟨K + 2 * C₂f 0 ^ 2, c₁, by positivity, hc₁0, fun T s s' X y y' hT => ?_⟩
  have hs := abs_nonneg s
  have hs' := abs_nonneg s'
  have hy := s6c_norm2_nonneg y
  have hy' := s6c_norm2_nonneg y'
  have hX := s6c_norm2_nonneg X
  set Q : ℝ := |s| + |s'| + norm2 y + norm2 y' with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hcov : |S.fourCurrent.source.pairCov (pairCoords T s s' X y y')| ≤
      K * Real.exp (-2 * S.m * T - c₁ * Q) := by
    have h := s6c_pairCov_cs S SL PS (a := T / 2) (a' := T / 2) (s := s) (s' := s') X y y'
      (by linarith) (by linarith)
    rw [add_halves] at h
    have h1 := Real.sqrt_le_sqrt (hrefl s y (T / 2) (by linarith) (by linarith))
    have h2 := Real.sqrt_le_sqrt (hrefl s' y' (T / 2) (by linarith) (by linarith))
    refine h.trans ((mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_)
    have hsplit : ∀ t : ℝ, K * Real.exp (-4 * S.m * (T / 2) - c * t) =
        K * Real.exp (-S.m * T - c / 2 * t) ^ 2 := by
      intro t; rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [hsplit, hsplit, Real.sqrt_mul hK.le, Real.sqrt_mul hK.le,
      Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_sq (Real.exp_pos _).le]
    have hexp : Real.exp (-S.m * T - c / 2 * (|s| + norm2 y)) *
        Real.exp (-S.m * T - c / 2 * (|s'| + norm2 y')) = Real.exp (-2 * S.m * T - c / 2 * Q) := by
      rw [← Real.exp_add]; congr 1; rw [hQ]; ring
    calc _ = Real.sqrt K * Real.sqrt K * (Real.exp (-S.m * T - c / 2 * (|s| + norm2 y)) *
          Real.exp (-S.m * T - c / 2 * (|s'| + norm2 y'))) := by ring
      _ = K * Real.exp (-2 * S.m * T - c / 2 * Q) := by rw [Real.mul_self_sqrt hK.le, hexp]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by linarith [mul_le_mul_of_nonneg_right hc₁c hQ0])) hK.le
  have hcross := s6c_pairCov_sub_Uj S.fourCurrent E TF hC₂ (hcovf 0) T s s' X y y'
  rw [hM_src] at hcross
  have hexp : Real.exp (-S.M * (T + norm2 X)) ≤ Real.exp (-2 * S.m * T - c₁ * Q) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : c₁ * Q ≤ (S.M - 2 * S.m) * T := mul_le_mul hc₁β (by linarith) hQ0 hβ.le
    have h2 : 0 ≤ S.M * norm2 X := mul_nonneg (by linarith) hX
    linarith
  have h3 := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 * C₂f 0 ^ 2 by positivity)
  have h4 := abs_sub_abs_le_abs_sub (S.fourCurrent.Uj_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y'))))
    (S.fourCurrent.source.pairCov (pairCoords T s s' X y y'))
  rw [abs_sub_comm] at h4
  linarith

/-- Pointwise decay of the amputated connected function in the pair coordinates. The rate `c` in
the relative coordinates is fixed, while the rate in `T > 0` is as near to `2m` as desired. -/
theorem sec6_Uj_pointwise_decay (S : FixedDiskSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (TF : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧
      ∀ (T s s' : ℝ) (X y y' : Vec2),
        |S.fourCurrent.Uj_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y')))| ≤
          K * Real.exp (-(2 * S.m - η) * max T 0 - c * max (-T) 0 -
            c * (|s| + |s'| + norm2 y + norm2 y') - κ * norm2 X) := by
  obtain ⟨K₀, c₁, hK₀, hc₁, hinner⟩ := s6c_Uj_inner S E TF SL PS
  obtain ⟨C, hC, -, hdiam⟩ := lem_productgap S.fourCurrent.source SL 0
  have hm_src : S.fourCurrent.source.m = S.m := S.fourCurrent.hsource_m.trans S.hfc_m
  have hm : 0 < S.m := S.hm_pos
  set c : ℝ := min c₁ (S.m / 100) with hc
  have hc0 : 0 < c := lt_min hc₁ (by positivity)
  have hcc₁ : c ≤ c₁ := min_le_left _ _
  have hcm : c ≤ S.m / 100 := min_le_right _ _
  refine ⟨c, hc0, fun η hη => ?_⟩
  set κ : ℝ := min (S.m / 100) (η / 8) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have hκm : κ ≤ S.m / 100 := min_le_left _ _
  have hκη : κ ≤ η / 8 := min_le_right _ _
  set K₁ : ℝ := C * (max 1 (2 / S.m)) ^ 2 with hK₁
  set K₂ : ℝ := C * (max 1 (2 / (S.m / 100))) ^ 2 * Real.exp (10 * S.m) with hK₂
  have hmax1 : 0 < max 1 (2 / S.m) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmax2 : 0 < max 1 (2 / (S.m / 100)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  refine ⟨K₀ + K₁ + K₂, κ, by positivity, hκ0, fun T s s' X y y' => ?_⟩
  have hX := s6c_norm2_nonneg X
  set N : ℝ := norm2 X with hN
  set Q : ℝ := |s| + |s'| + norm2 y + norm2 y' with hQ
  have hQ0 : 0 ≤ Q := by
    have := s6c_norm2_nonneg y
    have := s6c_norm2_nonneg y'
    positivity
  have hD0 := s6c_diam_nonneg T s s' X y y'
  have hDsq := s6c_diam_lb T s s' X y y'
  rw [← hN, ← hQ] at hDsq
  have hU₁ := s6c_Uj_diam S.fourCurrent.source hC hdiam hm T s s' X y y'
  have hU₂ := s6c_Uj_diam S.fourCurrent.source hC hdiam (show 0 < S.m / 100 by positivity) T s s' X y y'
  rw [← s6c_abs_Uj_eq S.fourCurrent E TF, hm_src] at hU₁ hU₂
  generalize fourDiam (pairCoords T s s' X y y') = D at hD0 hDsq hU₁ hU₂
  have hcQ : c * Q ≤ S.m / 100 * Q := mul_le_mul_of_nonneg_right hcm hQ0
  have hκN : κ * N ≤ S.m / 100 * N := mul_le_mul_of_nonneg_right hκm hX
  have hmQ : 0 ≤ S.m * Q := by positivity
  have hmN : 0 ≤ S.m * N := by positivity
  -- One exponential bound with one of the three constants is enough.
  have hfin : ∀ {K' e : ℝ}, 0 ≤ K' → K' ≤ K₀ + K₁ + K₂ →
      |S.fourCurrent.Uj_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y')))| ≤ K' * Real.exp e →
      e ≤ -(2 * S.m - η) * max T 0 - c * max (-T) 0 - c * Q - κ * N →
      |S.fourCurrent.Uj_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y')))| ≤
        (K₀ + K₁ + K₂) * Real.exp (-(2 * S.m - η) * max T 0 - c * max (-T) 0 - c * Q - κ * N) :=
    fun h0 h1 h2 h3 => h2.trans
      (mul_le_mul h1 (Real.exp_le_exp.mpr h3) (Real.exp_pos _).le (h0.trans h1))
  rcases lt_or_ge T 0 with hT | hT
  · refine hfin hK₁0.le (by linarith) hU₁ ?_
    rw [max_eq_right hT.le, max_eq_left (by linarith)]
    have hD := s6c_neg_lb hD0 hDsq
    rw [abs_of_neg hT] at hD
    have h1 := mul_le_mul_of_nonneg_left hD hm.le
    have h2 : c * -T ≤ S.m / 100 * -T := mul_le_mul_of_nonneg_right hcm (by linarith)
    have h3 : 0 ≤ S.m * -T := mul_nonneg hm.le (by linarith)
    linarith
  · rw [max_eq_left hT, max_eq_right (by linarith : -T ≤ 0)] at hfin ⊢
    have hηT : 0 ≤ η * T := by positivity
    have hmT : 0 ≤ S.m * T := by positivity
    rcases lt_or_ge T (Q + 4) with hTQ | hTQ
    · have hD := s6c_outer_lb hT hQ0 hX hD0 hTQ.le hDsq
      have hU₃ : |S.fourCurrent.Uj_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y')))| ≤
          K₂ * Real.exp (-10 * S.m - (2 * S.m - S.m / 100) * D) := by
        have hexp : Real.exp (-(2 * S.m - S.m / 100) * D) =
            Real.exp (10 * S.m) * Real.exp (-10 * S.m - (2 * S.m - S.m / 100) * D) := by
          rw [← Real.exp_add]; congr 1; ring
        refine hU₂.trans_eq ?_
        rw [hK₂, hexp]; ring
      refine hfin hK₂0.le (by linarith) hU₃ ?_
      have h1 := mul_le_mul_of_nonneg_left hD (show 0 ≤ 2 * S.m - S.m / 100 by linarith)
      linarith
    · rcases le_or_gt N (8 * T) with hNT | hNT
      · refine hfin hK₀.le (by linarith) (hinner T s s' X y y' hTQ) ?_
        have h1 : c * Q ≤ c₁ * Q := mul_le_mul_of_nonneg_right hcc₁ hQ0
        have h2 : κ * N ≤ η / 8 * (8 * T) := mul_le_mul hκη hNT hX (by positivity)
        rw [← hQ]
        linarith
      · refine hfin hK₁0.le (by linarith) hU₁ ?_
        have hD : N ≤ D := by
          refine (abs_le_of_sq_le_sq' ?_ hD0).2
          nlinarith [sq_nonneg T, sq_nonneg Q]
        have h1 := mul_le_mul_of_nonneg_left hD hm.le
        have h2 := mul_le_mul_of_nonneg_left hNT.le hm.le
        have h3 := mul_le_mul_of_nonneg_left hTQ hm.le
        linarith

/-! #### Part 5: Fubini and Eq. (6.3) -/

private lemma s6c_integrable_exp_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : ℝ => Real.exp (-α * |x|)) := by
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-α * |x|)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).congr_fun
      (fun x hx => by dsimp only; rw [abs_of_pos hx]) measurableSet_Ioi
  have hIio : IntegrableOn (fun x : ℝ => Real.exp (-α * |x|)) (Set.Iio (0 : ℝ)) := by
    have hneg := hIoi.comp_neg
    rw [show -Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) by ext x; simp] at hneg
    exact hneg.congr_fun (fun x _ => by simp [abs_neg]) measurableSet_Iio
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact (hIio.congr_set_ae Iio_ae_eq_Iic.symm).union hIoi

private lemma s6c_integrable_exp_norm2 {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : Vec2 => Real.exp (-α * norm2 y)) := by
  have h1 := s6c_integrable_exp_abs (half_pos hα)
  refine (h1.mul_prod h1).mono'
    (Continuous.aestronglyMeasurable (by unfold norm2 normSq2 dot2; fun_prop)) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1y : |y.1| ≤ norm2 y := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have h2y : |y.2| ≤ norm2 y := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  nlinarith

private lemma s6c_abs_re_phase_le (k : CVec2) (y : Vec2) :
    |(Complex.I * cdot2 k (ofRealVec2 y)).re| ≤ imNorm2 k * norm2 y := by
  have hre : (Complex.I * cdot2 k (ofRealVec2 y)).re = -(k.1.im * y.1 + k.2.im * y.2) := by
    unfold cdot2 ofRealVec2; simp [Complex.mul_re, Complex.add_re]
  have hcs : (-(k.1.im * y.1 + k.2.im * y.2)) ^ 2 ≤ normSq2 (k.1.im, k.2.im) * normSq2 y := by
    unfold normSq2 dot2; nlinarith [sq_nonneg (k.1.im * y.2 - k.2.im * y.1)]
  rw [hre]
  unfold imNorm2 norm2
  rw [← Real.sqrt_mul (by unfold normSq2 dot2; nlinarith), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

private lemma s6c_imNorm2_le_cnorm2 (k : CVec2) : imNorm2 k ≤ cnorm2 k := by
  unfold imNorm2 norm2 normSq2 dot2 cnorm2
  refine Real.sqrt_le_sqrt ?_
  simp only [Complex.normSq_apply]
  nlinarith [mul_self_nonneg k.1.re, mul_self_nonneg k.2.re]

/-- The integral over `(u, v)` in Eq. (6.3) converges absolutely, for every `P`. The radius `r` is
fixed for all `z` with `z.re < 2m`. -/
theorem sec6_onshell_integral_converges (S : FixedDiskSystem)
    (E : FourCurrentLatticeLimit S.fourCurrent) (T : FourCurrentTestedField S.fourCurrent)
    (SL : SourceSlabLimit S.fourCurrent.source) (PS : PairSpectralLimit S SL) :
    ∃ r : ℝ, 0 < r ∧ r ≤ S.rP ∧
      ∀ (P : Vec2) (z : ℂ) (k k' : CVec2) (δ δ' : ℂ),
        ‖z - (2 * S.m : ℂ)‖ < r → z.re < 2 * S.m → imNorm2 k < r → imNorm2 k' < r →
        |δ.re| < r → |δ'.re| < r →
        Integrable (fun uv : ℝ × ℝ => Complex.exp (δ * (uv.1 : ℂ) + δ' * (uv.2 : ℂ)) *
          S.JVal z P uv.1 k uv.2 k') volume := by
  obtain ⟨c, hc, hdecay⟩ := sec6_Uj_pointwise_decay S E T SL PS
  have hm : 0 < S.m := S.hm_pos
  refine ⟨min (min (c / 2) S.m) S.rP, lt_min (lt_min (by positivity) hm) S.hrP_pos,
    min_le_right _ _, fun P z k k' δ δ' hz hzre hk hk' hδ hδ' => ?_⟩
  have hrc : min (min (c / 2) S.m) S.rP ≤ c / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hrm : min (min (c / 2) S.m) S.rP ≤ S.m := (min_le_left _ _).trans (min_le_right _ _)
  replace hk := (hk.le.trans hrc)
  replace hk' := (hk'.le.trans hrc)
  replace hδ := (hδ.le.trans hrc)
  replace hδ' := (hδ'.le.trans hrc)
  have hz0 : 0 ≤ z.re := by
    have h1 := (Complex.abs_re_le_norm (z - (2 * S.m : ℂ))).trans (hz.le.trans hrm)
    have h2 : (z - (2 * S.m : ℂ)).re = z.re - 2 * S.m := by simp
    rw [h2] at h1
    linarith [(abs_le.mp h1).1]
  set η : ℝ := (2 * S.m - z.re) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨K, κ, hK, hκ, hU⟩ := hdecay η hη0
  set μ : ℝ := min η c with hμ
  have hμ0 : 0 < μ := lt_min hη0 hc
  have hμη : μ ≤ η := min_le_left _ _
  have hμc : μ ≤ c := min_le_right _ _
  -- The integrand in all nine variables `((u, v), (T, y, y')), X`.
  let U : ((ℝ × ℝ) × (ℝ × Vec2 × Vec2)) × Vec2 → ℝ := fun w =>
    S.fourCurrent.Uj_dens (pairCoordsDiffFun ((w.1.2.1, w.1.1.1, w.1.1.2), (w.2, w.1.2.2.1, w.1.2.2.2)))
  let full : ((ℝ × ℝ) × (ℝ × Vec2 × Vec2)) × Vec2 → ℂ := fun w =>
    Complex.exp (δ * (w.1.1.1 : ℂ) + δ' * (w.1.1.2 : ℂ)) *
      (Complex.exp (z * (w.1.2.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 w.1.2.2.1) -
          Complex.I * cdot2 k' (ofRealVec2 w.1.2.2.2)) *
        (Complex.exp (-Complex.I * ((dot2 P w.2 : ℝ) : ℂ)) * (U w : ℂ)))
  have hU_meas : Measurable U := by
    refine (fourCurrent_Uj_measurable S.fourCurrent).comp ?_
    unfold pairCoordsDiffFun pairCoords sub3
    dsimp only
    fun_prop
  have hfull_meas : Measurable full := by
    refine Measurable.mul (by fun_prop) (Measurable.mul ?_ (Measurable.mul ?_
      (Complex.measurable_ofReal.comp hU_meas)))
    · unfold cdot2 ofRealVec2; fun_prop
    · unfold dot2; fun_prop
  have hbound : ∀ w, ‖full w‖ ≤ K *
      ((Real.exp (-(c / 2) * |w.1.1.1|) * Real.exp (-(c / 2) * |w.1.1.2|)) *
        (Real.exp (-μ * |w.1.2.1|) *
          (Real.exp (-(c / 2) * norm2 w.1.2.2.1) * Real.exp (-(c / 2) * norm2 w.1.2.2.2))) *
        Real.exp (-κ * norm2 w.2)) := by
    rintro ⟨⟨⟨u, v⟩, t, y, y'⟩, X⟩
    have hUw := hU t u v X y y'
    simp only [full, U, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre1 : (δ * (u : ℂ) + δ' * (v : ℂ)).re = δ.re * u + δ'.re * v := by simp
    have hre2 : (z * (t : ℂ) + Complex.I * cdot2 k (ofRealVec2 y) -
        Complex.I * cdot2 k' (ofRealVec2 y')).re = z.re * t + (Complex.I * cdot2 k (ofRealVec2 y)).re -
          (Complex.I * cdot2 k' (ofRealVec2 y')).re := by
      rw [Complex.sub_re, Complex.add_re, Complex.re_mul_ofReal]
    have hre3 : (-Complex.I * ((dot2 P X : ℝ) : ℂ)).re = 0 := by simp
    rw [hre1, hre2, hre3, Real.exp_zero, one_mul]
    have hy := s6c_norm2_nonneg y
    have hy' := s6c_norm2_nonneg y'
    have e1 : δ.re * u ≤ c / 2 * |u| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hδ (abs_nonneg _)
    have e2 : δ'.re * v ≤ c / 2 * |v| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hδ' (abs_nonneg _)
    have e3 : (Complex.I * cdot2 k (ofRealVec2 y)).re ≤ c / 2 * norm2 y :=
      (le_abs_self _).trans ((s6c_abs_re_phase_le k y).trans (mul_le_mul_of_nonneg_right hk hy))
    have e4 : -(Complex.I * cdot2 k' (ofRealVec2 y')).re ≤ c / 2 * norm2 y' :=
      (neg_le_abs _).trans ((s6c_abs_re_phase_le k' y').trans (mul_le_mul_of_nonneg_right hk' hy'))
    have e5 : z.re * t - (2 * S.m - η) * max t 0 - c * max (-t) 0 ≤ -μ * |t| := by
      rcases le_or_gt 0 t with ht | ht
      · rw [max_eq_left ht, max_eq_right (by linarith : -t ≤ 0), abs_of_nonneg ht]
        have h1 := mul_le_mul_of_nonneg_right hμη ht
        have h2 : z.re * t = (2 * S.m - 2 * η) * t := by rw [hη]; ring
        linarith
      · rw [max_eq_right ht.le, max_eq_left (by linarith), abs_of_neg ht]
        have h1 := mul_le_mul_of_nonneg_right hμc (show 0 ≤ -t by linarith)
        have h2 := mul_nonneg hz0 (show 0 ≤ -t by linarith)
        linarith
    have hcomb : ∀ a b d : ℝ, Real.exp a * (Real.exp b * (K * Real.exp d)) =
        K * Real.exp (a + (b + d)) := by
      intro a b d; rw [Real.exp_add, Real.exp_add]; ring
    calc _ ≤ Real.exp (δ.re * u + δ'.re * v) * (Real.exp (z.re * t +
            (Complex.I * cdot2 k (ofRealVec2 y)).re - (Complex.I * cdot2 k' (ofRealVec2 y')).re) *
          (K * Real.exp (-(2 * S.m - η) * max t 0 - c * max (-t) 0 -
            c * (|u| + |v| + norm2 y + norm2 y') - κ * norm2 X))) := by gcongr
      _ = K * Real.exp ((δ.re * u + δ'.re * v) + ((z.re * t +
            (Complex.I * cdot2 k (ofRealVec2 y)).re - (Complex.I * cdot2 k' (ofRealVec2 y')).re) +
          (-(2 * S.m - η) * max t 0 - c * max (-t) 0 -
            c * (|u| + |v| + norm2 y + norm2 y') - κ * norm2 X))) := hcomb _ _ _
      _ ≤ K * Real.exp ((-(c / 2) * |u| + -(c / 2) * |v|) + (-μ * |t| +
            (-(c / 2) * norm2 y + -(c / 2) * norm2 y')) + -κ * norm2 X) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK.le
      _ = _ := by simp only [Real.exp_add]
  have hs_int := s6c_integrable_exp_abs (half_pos hc)
  have hy_int := s6c_integrable_exp_norm2 (half_pos hc)
  have hfull_int : Integrable full volume :=
    ((((hs_int.mul_prod hs_int).mul_prod ((s6c_integrable_exp_abs hμ0).mul_prod
      (hy_int.mul_prod hy_int))).mul_prod (s6c_integrable_exp_norm2 hκ)).const_mul K).mono'
      hfull_meas.aestronglyMeasurable (Eventually.of_forall hbound)
  refine hfull_int.integral_prod_left.integral_prod_left.congr (Eventually.of_forall fun uv => ?_)
  dsimp only [full, U]
  simp only [integral_const_mul]
  rfl

/-- The same convergence in the form that uses the lengths of `k, k'` and an almost everywhere
quantifier in `P`: one null set of total momenta serves all other parameters. -/
theorem sec6_onshell_integral_converges_ae (S : FixedDiskSystem)
    (E : FourCurrentLatticeLimit S.fourCurrent) (T : FourCurrentTestedField S.fourCurrent)
    (SL : SourceSlabLimit S.fourCurrent.source) (PS : PairSpectralLimit S SL) :
    ∃ r : ℝ, 0 < r ∧ r ≤ S.rP ∧ ∀ᵐ P : Vec2, norm2 P < r →
      ∀ (z : ℂ) (k k' : CVec2) (δ δ' : ℂ),
        ‖z - (2 * S.m : ℂ)‖ < r → z.re < 2 * S.m → cnorm2 k < r → cnorm2 k' < r →
        |δ.re| < r → |δ'.re| < r →
        Integrable (fun uv : ℝ × ℝ => Complex.exp (δ * (uv.1 : ℂ) + δ' * (uv.2 : ℂ)) *
          S.JVal z P uv.1 k uv.2 k') volume := by
  obtain ⟨r, hr, hrP, h⟩ := sec6_onshell_integral_converges S E T SL PS
  exact ⟨r, hr, hrP, Eventually.of_forall fun P _ z k k' δ δ' hz hzre hk hk' =>
    h P z k k' δ δ' hz hzre ((s6c_imNorm2_le_cnorm2 k).trans_lt hk)
      ((s6c_imNorm2_le_cnorm2 k').trans_lt hk')⟩

/-- Convergence of the integral in Eq. (6.3) with `δ = (ω₁ - ω₂) / 2` and `δ' = (ω₁' - ω₂') / 2`,
for every small `P, k, k'` and every `z` near `2m` with `z.re < 2m`. -/
theorem sec6_eq63_integral_converges (S : FixedDiskSystem)
    (E : FourCurrentLatticeLimit S.fourCurrent) (T : FourCurrentTestedField S.fourCurrent)
    (SL : SourceSlabLimit S.fourCurrent.source) (PS : PairSpectralLimit S SL) :
    ∃ r : ℝ, 0 < r ∧ r ≤ S.rP ∧
      ∀ (z : ℂ) (P : Vec2) (k k' : CVec2), ‖z - (2 * S.m : ℂ)‖ < r → z.re < 2 * S.m →
        norm2 P < r → cnorm2 k < r → cnorm2 k' < r →
        let δ := (comegaPlus S.m P k - comegaMinus S.m P k) / 2
        let δ' := (comegaPlus S.m P k' - comegaMinus S.m P k') / 2
        Integrable (fun uv : ℝ × ℝ => Complex.exp (δ * (uv.1 : ℂ) + δ' * (uv.2 : ℂ)) *
          S.JVal z P uv.1 k uv.2 k') volume := by
  obtain ⟨r, hr, hrP, h⟩ := sec6_onshell_integral_converges S E T SL PS
  obtain ⟨rω, hrω, hω⟩ := sec6_comega_near_rest S.hm_pos hr
  refine ⟨min r rω, lt_min hr hrω, (min_le_left _ _).trans hrP,
    fun z P k k' hz hzre hP hk hk' => ?_⟩
  have hδ : ∀ q : CVec2, cnorm2 q < min r rω →
      |((comegaPlus S.m P q - comegaMinus S.m P q) / 2).re| < r := by
    intro q hq
    obtain ⟨h1, h2, -, -⟩ := hω P q (hP.trans_le (min_le_right _ _)) (hq.trans_le (min_le_right _ _))
    refine (Complex.abs_re_le_norm _).trans_lt ?_
    rw [show (comegaPlus S.m P q - comegaMinus S.m P q) / 2 =
      ((comegaPlus S.m P q - (S.m : ℂ)) - (comegaMinus S.m P q - (S.m : ℂ))) / 2 by ring,
      norm_div, Complex.norm_ofNat]
    linarith [norm_sub_le (comegaPlus S.m P q - (S.m : ℂ)) (comegaMinus S.m P q - (S.m : ℂ))]
  exact h P z k k' _ _ (hz.trans_le (min_le_left _ _)) hzre
    ((s6c_imNorm2_le_cnorm2 k).trans_lt (hk.trans_le (min_le_left _ _)))
    ((s6c_imNorm2_le_cnorm2 k').trans_lt (hk'.trans_le (min_le_left _ _))) (hδ k hk) (hδ k' hk')

/-- The relative momentum of the zero-momentum evaluation has length below `ρ` if `2m - z < ρ² / (2m)`. -/
theorem sec6_boostK_lt {m z ρ s s' : ℝ} {e : Vec2} (hm : 0 < m) (hρ : 0 < ρ) (hz0 : 0 < z) (hz : z < 2 * m)
    (hclose : 2 * m - z < ρ ^ 2 / (2 * m)) (he : onUnitCircle e) : cnorm2 (boostKSubthreshold m z e) < ρ := by
  have hp0 := sec6_lsz_subthreshold_p0 m z e s s' (fun _ _ => 0) hm hz0 hz he
  dsimp only at hp0
  rw [hp0.2.2.1]
  have h1 : (2 * m - z) * (2 * m) < ρ ^ 2 := (lt_div_iff₀ (by linarith)).mp hclose
  have h2 : m ^ 2 - z ^ 2 / 4 < ρ ^ 2 := by nlinarith [sq_nonneg (2 * m - z), sq_pos_of_pos hρ]
  calc Real.sqrt (m ^ 2 - z ^ 2 / 4) < Real.sqrt (ρ ^ 2) := Real.sqrt_lt_sqrt (by nlinarith) h2
    _ = ρ := Real.sqrt_sq hρ.le

/-- Eq. (6.3) together with the convergence of its integral, for the system `S` of Lemma 6.1. For small
`P, k, k'` the four energies are not zero, so this condition does not appear as a hypothesis. -/
theorem sec6_eq63_converges_and_holds (F : FixedDiskSystem) (E : FourCurrentLatticeLimit F.fourCurrent)
    (T : FourCurrentTestedField F.fourCurrent) (SL : SourceSlabLimit F.fourCurrent.source)
    (PS : PairSpectralLimit F SL) (s s' : ℝ) (hs : 2 < s) (hs' : 2 < s') :
    ∃ S : LSZDoubleSystem, S.fixedDisk = F ∧ S.s = s ∧ S.s' = s' ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ S.r₀ ∧
        ∀ (z : ℂ) (P : Vec2) (k k' : CVec2), ‖z - (2 * S.m : ℂ)‖ < r → z.re < 2 * S.m →
          norm2 P < r → cnorm2 k < r → cnorm2 k' < r →
          let ω₁ := comegaPlus S.m P k; let ω₂ := comegaMinus S.m P k
          let ω₁' := comegaPlus S.m P k'; let ω₂' := comegaMinus S.m P k'
          let δ := (ω₁ - ω₂) / 2; let δ' := (ω₁' - ω₂') / 2
          ω₁ * ω₂ * ω₁' * ω₂' ≠ 0 ∧
          Integrable (fun uv : ℝ × ℝ => Complex.exp (δ * (uv.1 : ℂ) + δ' * (uv.2 : ℂ)) *
            S.JDens z P uv.1 uv.2 k k') volume ∧
          (z = ω₁ + ω₂ → z = ω₁' + ω₂' →
            S.ADensity z P k k' =
              (Complex.exp (-δ * (S.s : ℂ) - δ' * (S.s' : ℂ)) / (16 * ω₁ * ω₂ * ω₁' * ω₂')) *
                ∫ uv : ℝ × ℝ, Complex.exp (δ * (uv.1 : ℂ) + δ' * (uv.2 : ℂ)) *
                  S.JDens z P uv.1 uv.2 k k') := by
  obtain ⟨S, h1, h2, h3, r_k, r', B₁, C_A, ρ₀, a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7,
    b8, b9, b10⟩ := lem_lszdouble F E T SL PS s s' hs hs'
  subst h1
  obtain ⟨r, hr, -, hconv⟩ := sec6_eq63_integral_converges S.fixedDisk E T SL PS
  obtain ⟨rω, hrω, hω⟩ := sec6_comega_near_rest S.fixedDisk.hm_pos one_pos
  refine ⟨S, rfl, h2, h3, min (min r rω) S.r₀, lt_min (lt_min hr hrω) S.hr₀, min_le_right _ _,
    fun z P k k' hz hzre hP hk hk' => ?_⟩
  have hle1 : min (min r rω) S.r₀ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hle2 : min (min r rω) S.r₀ ≤ rω := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨-, -, n1, n2⟩ := hω P k (hP.trans_le hle2) (hk.trans_le hle2)
  obtain ⟨-, -, n3, n4⟩ := hω P k' (hP.trans_le hle2) (hk'.trans_le hle2)
  exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero n1 n2) n3) n4,
    hconv z P k k' (hz.trans_le hle1) hzre (hP.trans_le hle1) (hk.trans_le hle1) (hk'.trans_le hle1),
    b9 z P k k'⟩

end IsingNontrivialScattering.Proofs
