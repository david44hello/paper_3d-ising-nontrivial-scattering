-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec6LSZFromFixedDisk
public import IsingNontrivialScattering.Proofs.Sec6PolydiskCoeffsFromLSZ
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators ContDiff Classical
open Filter Topology MeasureTheory

/-! ### Section 6.1 (Clause (e)): Joint Holomorphy of `(h, ρ₀)` in `(z, k, k')`

Summing the polydisk Taylor coefficients of `sec6_polydisk_taylor_from_lsz_double` inside a
shrunk polydisk produces a single `φ`-independent spectral density `ρ₀ q k k'` (holomorphic in
`(k, k')` for every `q`, with `L¹` bound `C_A`), and for each bounded measurable `φ` a jointly
holomorphic regular part `h (z, k, k')` bounded by `C_A * M_φ`, representing `S.ATest z φ k k'`
on `slitDisk (2 * S.m) r'`. -/

abbrev cBall2 (r : ℝ) : Set CVec2 := {k : CVec2 | cnorm2 k < r}

private lemma norm_fst_le_cnorm2_jh (k : CVec2) : ‖k.1‖ ≤ cnorm2 k := by
  unfold cnorm2
  rw [← Real.sqrt_sq (norm_nonneg k.1)]
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith [sq_nonneg ‖k.2‖]

private lemma norm_snd_le_cnorm2_jh (k : CVec2) : ‖k.2‖ ≤ cnorm2 k := by
  unfold cnorm2
  rw [← Real.sqrt_sq (norm_nonneg k.2)]
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith [sq_nonneg ‖k.1‖]

private lemma cnorm2_continuous : Continuous cnorm2 := by
  unfold cnorm2
  exact Real.continuous_sqrt.comp
    ((Complex.continuous_normSq.comp continuous_fst).add
      (Complex.continuous_normSq.comp continuous_snd))

private lemma isOpen_cBall2 (r : ℝ) : IsOpen (cBall2 r) :=
  isOpen_lt cnorm2_continuous continuous_const

private lemma cnorm2_add_le (a b : CVec2) : cnorm2 (a + b) ≤ cnorm2 a + cnorm2 b := by
  unfold cnorm2
  have ha : 0 ≤ Real.sqrt (Complex.normSq a.1 + Complex.normSq a.2) := Real.sqrt_nonneg _
  have hb : 0 ≤ Real.sqrt (Complex.normSq b.1 + Complex.normSq b.2) := Real.sqrt_nonneg _
  have h1 : Complex.normSq (a.1 + b.1) ≤ (‖a.1‖ + ‖b.1‖) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a.1 b.1) 2
  have h2 : Complex.normSq (a.2 + b.2) ≤ (‖a.2‖ + ‖b.2‖) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a.2 b.2) 2
  have hcs : ‖a.1‖ * ‖b.1‖ + ‖a.2‖ * ‖b.2‖ ≤
      Real.sqrt (Complex.normSq a.1 + Complex.normSq a.2) *
        Real.sqrt (Complex.normSq b.1 + Complex.normSq b.2) := by
    rw [← Real.sqrt_mul (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]
    have hnn : 0 ≤ ‖a.1‖ * ‖b.1‖ + ‖a.2‖ * ‖b.2‖ := by positivity
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖a.1‖ * ‖b.2‖ - ‖a.2‖ * ‖b.1‖)]
  have hsq : Complex.normSq (a.1 + b.1) + Complex.normSq (a.2 + b.2) ≤
      (Real.sqrt (Complex.normSq a.1 + Complex.normSq a.2) +
        Real.sqrt (Complex.normSq b.1 + Complex.normSq b.2)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)),
      Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]
    simp only [Complex.normSq_eq_norm_sq] at h1 h2 hcs ⊢
    nlinarith [h1, h2, hcs]
  calc Real.sqrt (Complex.normSq (a + b).1 + Complex.normSq (a + b).2)
      ≤ Real.sqrt ((Real.sqrt (Complex.normSq a.1 + Complex.normSq a.2) +
          Real.sqrt (Complex.normSq b.1 + Complex.normSq b.2)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq (add_nonneg ha hb)

private lemma cnorm2_smul_real {t : ℝ} (ht : 0 ≤ t) (a : CVec2) :
    cnorm2 (t • a) = t * cnorm2 a := by
  unfold cnorm2
  change Real.sqrt (Complex.normSq ((t : ℂ) * a.1) + Complex.normSq ((t : ℂ) * a.2)) = _
  rw [map_mul, map_mul, Complex.normSq_ofReal, ← mul_add, ← sq,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

private lemma convex_cBall2 (r : ℝ) : Convex ℝ (cBall2 r) := by
  intro x hx y hy a b ha hb hab
  calc cnorm2 (a • x + b • y)
      ≤ cnorm2 (a • x) + cnorm2 (b • y) := cnorm2_add_le _ _
    _ = a * cnorm2 x + b * cnorm2 y := by rw [cnorm2_smul_real ha, cnorm2_smul_real hb]
    _ < a * r + b * r := by
        by_cases ha0 : a = 0
        · have hb1 : b = 1 := by linarith
          subst ha0 hb1; simpa using hy
        · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 : a * cnorm2 x < a * r := mul_lt_mul_of_pos_left hx hap
          have h2 : b * cnorm2 y ≤ b * r := mul_le_mul_of_nonneg_left hy.le hb
          linarith
    _ = r := by rw [← add_mul, hab, one_mul]

private lemma isPreconnected_cBall2 (r : ℝ) : IsPreconnected (cBall2 r) :=
  (convex_cBall2 r).isPreconnected

private lemma zero_mem_cBall2 {r : ℝ} (hr : 0 < r) : ((0 : ℂ), (0 : ℂ)) ∈ cBall2 r := by
  simpa [cBall2, cnorm2] using hr

private abbrev multiDeg (α : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  α.1 + α.2.1 + α.2.2.1 + α.2.2.2

private def mono4 (α : ℕ × ℕ × ℕ × ℕ) (p : CVec2 × CVec2) : ℂ :=
  p.1.1 ^ α.1 * p.1.2 ^ α.2.1 * p.2.1 ^ α.2.2.1 * p.2.2 ^ α.2.2.2

private lemma norm_mono4_le {r : ℝ} (hr : 0 ≤ r) (α : ℕ × ℕ × ℕ × ℕ)
    {k k' : CVec2} (hk : cnorm2 k ≤ r) (hk' : cnorm2 k' ≤ r) :
    ‖mono4 α (k, k')‖ ≤ r ^ multiDeg α := by
  unfold mono4 multiDeg
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow,
    pow_add, pow_add, pow_add]
  have h1 : ‖k.1‖ ≤ r := (norm_fst_le_cnorm2_jh k).trans hk
  have h2 : ‖k.2‖ ≤ r := (norm_snd_le_cnorm2_jh k).trans hk
  have h3 : ‖k'.1‖ ≤ r := (norm_fst_le_cnorm2_jh k').trans hk'
  have h4 : ‖k'.2‖ ≤ r := (norm_snd_le_cnorm2_jh k').trans hk'
  gcongr

private lemma summable_multi_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun α : ℕ × ℕ × ℕ × ℕ => q ^ multiDeg α) := by
  have hg : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq0 hq1
  have h2 : Summable (fun p : ℕ × ℕ => q ^ p.1 * q ^ p.2) := hg.mul_of_nonneg hg
    (fun _ => pow_nonneg hq0 _) (fun _ => pow_nonneg hq0 _)
  have h3 : Summable (fun p : ℕ × ℕ × ℕ => q ^ p.1 * (q ^ p.2.1 * q ^ p.2.2)) :=
    hg.mul_of_nonneg h2 (fun _ => pow_nonneg hq0 _) (fun _ => mul_nonneg (pow_nonneg hq0 _) (pow_nonneg hq0 _))
  have h4 : Summable (fun p : ℕ × ℕ × ℕ × ℕ => q ^ p.1 * (q ^ p.2.1 * (q ^ p.2.2.1 * q ^ p.2.2.2))) :=
    hg.mul_of_nonneg h3 (fun _ => pow_nonneg hq0 _)
      (fun _ => mul_nonneg (pow_nonneg hq0 _) (mul_nonneg (pow_nonneg hq0 _) (pow_nonneg hq0 _)))
  refine h4.congr fun α => ?_
  simp only [multiDeg, pow_add]; ring

private lemma tsum_multi_geom_half :
    (∑' α : ℕ × ℕ × ℕ × ℕ, ((1 / 2 : ℝ) ^ multiDeg α)) = 16 := by
  have hg : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hts : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have h4 : (∑' α : ℕ × ℕ × ℕ × ℕ, (1 / 2 : ℝ) ^ multiDeg α) =
      (∑' a : ℕ, (1 / 2 : ℝ) ^ a) *
      ((∑' b : ℕ, (1 / 2 : ℝ) ^ b) *
      ((∑' c : ℕ, (1 / 2 : ℝ) ^ c) * (∑' d : ℕ, (1 / 2 : ℝ) ^ d))) := by
    have hrew : (fun α : ℕ × ℕ × ℕ × ℕ => (1 / 2 : ℝ) ^ multiDeg α) =
        fun α => (1 / 2 : ℝ) ^ α.1 * ((1 / 2 : ℝ) ^ α.2.1 * ((1 / 2 : ℝ) ^ α.2.2.1 * (1 / 2 : ℝ) ^ α.2.2.2)) := by
      ext α; simp only [multiDeg, pow_add]; ring
    rw [hrew]
    have hs1 : Summable (fun p : ℕ × ℕ => (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) :=
      hg.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity)
    have hs2 : Summable (fun p : ℕ × ℕ × ℕ => (1 / 2 : ℝ) ^ p.1 * ((1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2)) :=
      hg.mul_of_nonneg hs1 (fun _ => by positivity) (fun _ => by positivity)
    have hs3 : Summable (fun p : ℕ × ℕ × ℕ × ℕ => (1 / 2 : ℝ) ^ p.1 * ((1 / 2 : ℝ) ^ p.2.1 * ((1 / 2 : ℝ) ^ p.2.2.1 * (1 / 2 : ℝ) ^ p.2.2.2))) :=
      hg.mul_of_nonneg hs2 (fun _ => by positivity) (fun _ => by positivity)
    rw [hs3.tsum_prod]
    simp only [tsum_mul_left]
    rw [hs2.tsum_prod]
    simp only [tsum_mul_left]
    rw [hs1.tsum_prod]
    simp only [tsum_mul_left, tsum_mul_right]
  rw [h4, hts]; norm_num

private lemma summable_of_tsum_ofReal_lt_top {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hlt : ∑' i, ENNReal.ofReal (f i) < ⊤) : Summable f := by
  have h1 : Summable (fun i => (ENNReal.ofReal (f i)).toReal) := ENNReal.summable_toReal hlt.ne
  exact h1.congr fun i => ENNReal.toReal_ofReal (hf i)

private lemma nat_mul_pow_two_thirds_le (n : ℕ) : (n : ℝ) * (2 / 3 : ℝ) ^ n ≤ 2 := by
  have h1 : (1 + 1 / 2 : ℝ) ^ n ≥ 1 + (n : ℝ) * (1 / 2 : ℝ) :=
    one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) n
  have h2 : (3 / 2 : ℝ) ^ n * (2 / 3 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  have h3 : (1 + 1 / 2 : ℝ) ^ n = (3 / 2 : ℝ) ^ n := by norm_num
  rw [h3] at h1
  have hpos : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ n := by positivity
  have hmul := mul_le_mul_of_nonneg_right h1 hpos
  rw [h2] at hmul
  linarith

/-- Explicit Fréchet derivative of `mono4 α` on `CVec2 × CVec2` with a clean norm bound on `cBall2 r ×ˢ cBall2 r`. -/
private lemma hasFDerivAt_mono4_bound {r : ℝ} (hr : 0 < r) (α : ℕ × ℕ × ℕ × ℕ)
    (p : CVec2 × CVec2) (hp : p ∈ cBall2 r ×ˢ cBall2 r) :
    ∃ L : (CVec2 × CVec2) →L[ℂ] ℂ,
      HasFDerivAt (mono4 α) L p ∧
      ‖L‖ ≤ (multiDeg α : ℝ) * r⁻¹ * r ^ multiDeg α := by
  have h1 : HasFDerivAt (fun x : CVec2 × CVec2 => x.1.1)
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2)) p :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2) |>.hasFDerivAt
  have h2 : HasFDerivAt (fun x : CVec2 × CVec2 => x.1.2)
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2)) p :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2) |>.hasFDerivAt
  have h3 : HasFDerivAt (fun x : CVec2 × CVec2 => x.2.1)
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2)) p :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2) |>.hasFDerivAt
  have h4 : HasFDerivAt (fun x : CVec2 × CVec2 => x.2.2)
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2)) p :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2) |>.hasFDerivAt
  have hp1 := h1.pow α.1
  have hp2 := h2.pow α.2.1
  have hp3 := h3.pow α.2.2.1
  have hp4 := h4.pow α.2.2.2
  have hprod := ((hp1.mul hp2).mul hp3).mul hp4
  refine ⟨_, hprod, ?_⟩
  have hnorm_p1 : ‖p.1.1‖ ≤ r := (norm_fst_le_cnorm2_jh p.1).trans hp.1.le
  have hnorm_p2 : ‖p.1.2‖ ≤ r := (norm_snd_le_cnorm2_jh p.1).trans hp.1.le
  have hnorm_p3 : ‖p.2.1‖ ≤ r := (norm_fst_le_cnorm2_jh p.2).trans hp.2.le
  have hnorm_p4 : ‖p.2.2‖ ≤ r := (norm_snd_le_cnorm2_jh p.2).trans hp.2.le
  have hproj_le : ∀ (L : (CVec2 × CVec2) →L[ℂ] ℂ),
      L = (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2) ∨
      L = (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2) ∨
      L = (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2) ∨
      L = (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2) →
      ‖L‖ ≤ 1 := by
    intro L hL
    refine ContinuousLinearMap.opNorm_le_bound L zero_le_one fun v => ?_
    rw [one_mul]
    rcases hL with rfl | rfl | rfl | rfl
    · exact (norm_fst_le v.1).trans (norm_fst_le v)
    · exact (norm_snd_le v.1).trans (norm_fst_le v)
    · exact (norm_fst_le v.2).trans (norm_snd_le v)
    · exact (norm_snd_le v.2).trans (norm_snd_le v)
  have hterm : ∀ (n : ℕ) (w : ℂ) (L : (CVec2 × CVec2) →L[ℂ] ℂ),
      ‖w‖ ≤ r → ‖L‖ ≤ 1 → ‖(n • w ^ (n - 1)) • L‖ ≤ (n : ℝ) * r⁻¹ * r ^ n := by
    intro n w L hw hL
    rw [nsmul_eq_mul, norm_smul, norm_mul, Complex.norm_natCast, norm_pow]
    cases n with
    | zero => simp
    | succ k =>
      have hpow : ‖w‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg _) hw k
      calc ((k + 1 : ℕ) : ℝ) * ‖w‖ ^ k * ‖L‖
          ≤ ((k + 1 : ℕ) : ℝ) * r ^ k * 1 := by gcongr
        _ = ((k + 1 : ℕ) : ℝ) * r⁻¹ * r ^ (k + 1) := by
            rw [pow_succ]; field_simp [hr.ne']
  have hpow_le : ∀ (w : ℂ) (n : ℕ), ‖w‖ ≤ r → ‖w ^ n‖ ≤ r ^ n := fun w n hw => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw n
  have hb1 := hterm α.1 p.1.1 _ hnorm_p1 (hproj_le _ (Or.inl rfl))
  have hb2 := hterm α.2.1 p.1.2 _ hnorm_p2 (hproj_le _ (Or.inr (Or.inl rfl)))
  have hb3 := hterm α.2.2.1 p.2.1 _ hnorm_p3 (hproj_le _ (Or.inr (Or.inr (Or.inl rfl))))
  have hb4 := hterm α.2.2.2 p.2.2 _ hnorm_p4 (hproj_le _ (Or.inr (Or.inr (Or.inr rfl))))
  have hw1 := hpow_le p.1.1 α.1 hnorm_p1
  have hw2 := hpow_le p.1.2 α.2.1 hnorm_p2
  have hw3 := hpow_le p.2.1 α.2.2.1 hnorm_p3
  have hw4 := hpow_le p.2.2 α.2.2.2 hnorm_p4
  dsimp only [Pi.mul_apply]
  have ha : ‖(p.1.1 ^ α.1 * p.1.2 ^ α.2.1 * p.2.1 ^ α.2.2.1) •
      ((α.2.2.2 • p.2.2 ^ (α.2.2.2 - 1)) •
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2)))‖ ≤
      (α.2.2.2 : ℝ) * r⁻¹ * r ^ multiDeg α := by
    rw [norm_smul, norm_mul, norm_mul]
    calc ‖p.1.1 ^ α.1‖ * ‖p.1.2 ^ α.2.1‖ * ‖p.2.1 ^ α.2.2.1‖ * _
        ≤ r ^ α.1 * r ^ α.2.1 * r ^ α.2.2.1 * ((α.2.2.2 : ℝ) * r⁻¹ * r ^ α.2.2.2) := by gcongr
      _ = (α.2.2.2 : ℝ) * r⁻¹ * r ^ multiDeg α := by simp only [multiDeg, pow_add]; ring
  have hb : ‖p.2.2 ^ α.2.2.2‖ * (‖p.1.1 ^ α.1 * p.1.2 ^ α.2.1‖ *
      ‖(α.2.2.1 • p.2.1 ^ (α.2.2.1 - 1)) •
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2))‖) ≤
      (α.2.2.1 : ℝ) * r⁻¹ * r ^ multiDeg α := by
    rw [norm_mul]
    calc ‖p.2.2 ^ α.2.2.2‖ * (‖p.1.1 ^ α.1‖ * ‖p.1.2 ^ α.2.1‖ * _)
        ≤ r ^ α.2.2.2 * (r ^ α.1 * r ^ α.2.1 * ((α.2.2.1 : ℝ) * r⁻¹ * r ^ α.2.2.1)) := by gcongr
      _ = (α.2.2.1 : ℝ) * r⁻¹ * r ^ multiDeg α := by simp only [multiDeg, pow_add]; ring
  have hc : ‖p.2.2 ^ α.2.2.2‖ * (‖p.2.1 ^ α.2.2.1‖ * (‖p.1.1 ^ α.1‖ *
      ‖(α.2.1 • p.1.2 ^ (α.2.1 - 1)) •
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))‖)) ≤
      (α.2.1 : ℝ) * r⁻¹ * r ^ multiDeg α := by
    calc ‖p.2.2 ^ α.2.2.2‖ * (‖p.2.1 ^ α.2.2.1‖ * (‖p.1.1 ^ α.1‖ * _))
        ≤ r ^ α.2.2.2 * (r ^ α.2.2.1 * (r ^ α.1 * ((α.2.1 : ℝ) * r⁻¹ * r ^ α.2.1))) := by gcongr
      _ = (α.2.1 : ℝ) * r⁻¹ * r ^ multiDeg α := by simp only [multiDeg, pow_add]; ring
  have hd : ‖p.2.2 ^ α.2.2.2‖ * (‖p.2.1 ^ α.2.2.1‖ * (‖p.1.2 ^ α.2.1‖ *
      ‖(α.1 • p.1.1 ^ (α.1 - 1)) •
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))‖)) ≤
      (α.1 : ℝ) * r⁻¹ * r ^ multiDeg α := by
    calc ‖p.2.2 ^ α.2.2.2‖ * (‖p.2.1 ^ α.2.2.1‖ * (‖p.1.2 ^ α.2.1‖ * _))
        ≤ r ^ α.2.2.2 * (r ^ α.2.2.1 * (r ^ α.2.1 * ((α.1 : ℝ) * r⁻¹ * r ^ α.1))) := by gcongr
      _ = (α.1 : ℝ) * r⁻¹ * r ^ multiDeg α := by simp only [multiDeg, pow_add]; ring
  have hsum_deg : (multiDeg α : ℝ) = (α.1 : ℝ) + (α.2.1 : ℝ) + (α.2.2.1 : ℝ) + (α.2.2.2 : ℝ) := by
    unfold multiDeg; push_cast; ring
  have hstep1 := norm_add_le
    ((p.1.1 ^ α.1 * p.1.2 ^ α.2.1 * p.2.1 ^ α.2.2.1) •
      ((α.2.2.2 • p.2.2 ^ (α.2.2.2 - 1)) •
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2))))
    (p.2.2 ^ α.2.2.2 •
      ((p.1.1 ^ α.1 * p.1.2 ^ α.2.1) •
        ((α.2.2.1 • p.2.1 ^ (α.2.2.1 - 1)) •
          ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2))) +
      p.2.1 ^ α.2.2.1 •
        (p.1.1 ^ α.1 •
          ((α.2.1 • p.1.2 ^ (α.2.1 - 1)) •
            ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))) +
        p.1.2 ^ α.2.1 •
          ((α.1 • p.1.1 ^ (α.1 - 1)) •
            ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))))))
  have hstep2 : ‖p.2.2 ^ α.2.2.2 •
      ((p.1.1 ^ α.1 * p.1.2 ^ α.2.1) •
        ((α.2.2.1 • p.2.1 ^ (α.2.2.1 - 1)) •
          ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2))) +
      p.2.1 ^ α.2.2.1 •
        (p.1.1 ^ α.1 •
          ((α.2.1 • p.1.2 ^ (α.2.1 - 1)) •
            ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))) +
        p.1.2 ^ α.2.1 •
          ((α.1 • p.1.1 ^ (α.1 - 1)) •
            ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2)))))‖ ≤
      (α.2.2.1 : ℝ) * r⁻¹ * r ^ multiDeg α + (α.2.1 : ℝ) * r⁻¹ * r ^ multiDeg α +
        (α.1 : ℝ) * r⁻¹ * r ^ multiDeg α := by
    rw [norm_smul]
    have hmid := norm_add_le
      ((p.1.1 ^ α.1 * p.1.2 ^ α.2.1) •
        ((α.2.2.1 • p.2.1 ^ (α.2.2.1 - 1)) •
          ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2))))
      (p.2.1 ^ α.2.2.1 •
        (p.1.1 ^ α.1 •
          ((α.2.1 • p.1.2 ^ (α.2.1 - 1)) •
            ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))) +
        p.1.2 ^ α.2.1 •
          ((α.1 • p.1.1 ^ (α.1 - 1)) •
            ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2)))))
    have hin := norm_add_le
      (p.1.1 ^ α.1 •
        ((α.2.1 • p.1.2 ^ (α.2.1 - 1)) •
          ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))))
      (p.1.2 ^ α.2.1 •
        ((α.1 • p.1.1 ^ (α.1 - 1)) •
          ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))))
    rw [norm_smul (p.1.1 ^ α.1 * p.1.2 ^ α.2.1), norm_smul (p.2.1 ^ α.2.2.1)] at hmid
    rw [norm_smul (p.1.1 ^ α.1), norm_smul (p.1.2 ^ α.2.1)] at hin
    have hmul_in : ‖p.2.1 ^ α.2.2.1‖ *
        ‖p.1.1 ^ α.1 •
          ((α.2.1 • p.1.2 ^ (α.2.1 - 1)) •
            ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))) +
        p.1.2 ^ α.2.1 •
          ((α.1 • p.1.1 ^ (α.1 - 1)) •
            ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2)))‖ ≤
        ‖p.2.1 ^ α.2.2.1‖ *
          (‖p.1.1 ^ α.1‖ * ‖(α.2.1 • p.1.2 ^ (α.2.1 - 1)) •
            ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))‖ +
          ‖p.1.2 ^ α.2.1‖ * ‖(α.1 • p.1.1 ^ (α.1 - 1)) •
            ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))‖) :=
      mul_le_mul_of_nonneg_left hin (norm_nonneg _)
    have hcomb : ‖(p.1.1 ^ α.1 * p.1.2 ^ α.2.1) •
        ((α.2.2.1 • p.2.1 ^ (α.2.2.1 - 1)) •
          ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2))) +
      p.2.1 ^ α.2.2.1 •
        (p.1.1 ^ α.1 •
          ((α.2.1 • p.1.2 ^ (α.2.1 - 1)) •
            ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))) +
        p.1.2 ^ α.2.1 •
          ((α.1 • p.1.1 ^ (α.1 - 1)) •
            ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))))‖ ≤
        ‖p.1.1 ^ α.1 * p.1.2 ^ α.2.1‖ * ‖(α.2.2.1 • p.2.1 ^ (α.2.2.1 - 1)) •
            ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ CVec2 CVec2))‖ +
        ‖p.2.1 ^ α.2.2.1‖ * (‖p.1.1 ^ α.1‖ * ‖(α.2.1 • p.1.2 ^ (α.2.1 - 1)) •
            ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))‖ +
          ‖p.1.2 ^ α.2.1‖ * ‖(α.1 • p.1.1 ^ (α.1 - 1)) •
            ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ CVec2 CVec2))‖) :=
      hmid.trans (add_le_add_right hmul_in _)
    have hmul2 := mul_le_mul_of_nonneg_left hcomb (norm_nonneg (p.2.2 ^ α.2.2.2))
    linarith
  rw [hsum_deg]; linarith

/-- Cauchy-Fubini holomorphy and derivative bound for an integral of holomorphic functions on a ball. -/
theorem holo_and_deriv_bound_of_integral_ball
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {c : ℂ} {R_big M : ℝ} (hR : 0 < R_big) (_hM : 0 ≤ M)
    {S : Set X} (hS : MeasurableSet S)
    (F : ℂ → X → ℂ)
    (hF_meas : Measurable (fun p : ℂ × X => F p.1 p.2))
    (hF_holo : ∀ x ∈ S, DifferentiableOn ℂ (fun z => F z x) (Metric.ball c R_big))
    (hF_int : ∀ z ∈ Metric.ball c R_big, IntegrableOn (F z) S μ ∧ ∫ x in S, ‖F z x‖ ∂μ ≤ M) :
    let g : ℂ → ℂ := fun z => ∫ x in S, F z x ∂μ
    DifferentiableOn ℂ g (Metric.ball c (R_big / 2)) ∧
    (∀ z ∈ Metric.ball c (R_big / 2), ‖g z‖ ≤ M) ∧
    (∀ z ∈ Metric.ball c (R_big / 2), ‖deriv g z‖ ≤ (12 / R_big) * M) := by
  intro g
  let R₁ : ℝ := 3 * R_big / 4
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; linarith
  have hR₁_lt : R₁ < R_big := by dsimp only [R₁]; linarith
  have hgap : ∀ z ∈ Metric.ball c (R_big / 2), ∀ θ : ℝ, R_big / 4 ≤ ‖circleMap c R₁ θ - z‖ := by
    intro z hz θ
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have hcirc : ‖circleMap c R₁ θ - c‖ = R₁ := by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR₁_pos]
    have htri := norm_sub_norm_le (circleMap c R₁ θ - c) (z - c)
    rw [sub_sub_sub_cancel_right, hcirc] at htri
    dsimp only [R₁] at htri; linarith
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let pref : ℂ := (2 * Real.pi * Complex.I)⁻¹
  have hcirc_mem : ∀ θ : ℝ, circleMap c R₁ θ ∈ Metric.ball c R_big := fun θ => by
    rw [Metric.mem_ball, Complex.dist_eq, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR₁_pos]
    exact hR₁_lt
  have hswap : ∀ z ∈ Metric.ball c (R_big / 2),
      g z = pref * ∫ θ in Set.Ioc 0 (2 * Real.pi),
        (deriv (circleMap c R₁) θ * (circleMap c R₁ θ - z)⁻¹) *
          (∫ x in S, F (circleMap c R₁ θ) x ∂μ) := by
    intro z hz
    have hzR₁ : z ∈ Metric.ball c R₁ := Metric.ball_subset_ball (by dsimp only [R₁]; linarith) hz
    have hpt : ∀ x ∈ S, F z x = pref * ∫ θ in Set.Ioc 0 (2 * Real.pi),
        (deriv (circleMap c R₁) θ * (circleMap c R₁ θ - z)⁻¹) * F (circleMap c R₁ θ) x := by
      intro x hx
      have hdiff : DiffContOnCl ℂ (fun w => F w x) (Metric.ball c R₁) :=
        ((hF_holo x hx).mono (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hR₁_lt))).diffContOnCl
      have hcauchy := hdiff.circleIntegral_sub_inv_smul hzR₁
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      calc F z x = pref * ((2 * (Real.pi : ℂ) * Complex.I) • F z x) := by
            dsimp only [pref]; rw [smul_eq_mul, inv_mul_cancel_left₀ h2piI]
        _ = pref * ∮ w in C(c, R₁), (w - z)⁻¹ • F w x := by rw [← hcauchy]
        _ = pref * ∫ θ in Set.Ioc 0 (2 * Real.pi),
              (deriv (circleMap c R₁) θ * (circleMap c R₁ θ - z)⁻¹) * F (circleMap c R₁ θ) x := by
            unfold circleIntegral
            rw [intervalIntegral.integral_of_le h2pi_pos.le]
            congr 1
            refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
            simp only [smul_eq_mul]; ring
    have hF_prod : Integrable (fun p : ℝ × X =>
        (deriv (circleMap c R₁) p.1 * (circleMap c R₁ p.1 - z)⁻¹) * F (circleMap c R₁ p.1) p.2)
        ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod (μ.restrict S)) := by
      have hm : Measurable (fun p : ℝ × X =>
          (deriv (circleMap c R₁) p.1 * (circleMap c R₁ p.1 - z)⁻¹) * F (circleMap c R₁ p.1) p.2) := by
        have hc : Continuous (fun θ : ℝ => circleMap c R₁ θ) := continuous_circleMap c R₁
        have hdc : Continuous (fun θ : ℝ => deriv (circleMap c R₁) θ) := by
          have : (fun θ : ℝ => deriv (circleMap c R₁) θ) = fun θ => circleMap 0 R₁ θ * Complex.I :=
            funext fun θ => deriv_circleMap c R₁ θ
          rw [this]; exact (continuous_circleMap 0 R₁).mul continuous_const
        have hF' : Measurable (fun p : ℝ × X => F (circleMap c R₁ p.1) p.2) :=
          hF_meas.comp ((hc.measurable.comp measurable_fst).prodMk measurable_snd)
        exact (((hdc.measurable.comp measurable_fst).mul
          (((hc.measurable.comp measurable_fst).sub measurable_const).inv)).mul hF')
      rw [integrable_prod_iff hm.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun θ => by
        simpa only [] using (hF_int _ (hcirc_mem θ)).1.const_mul
          (deriv (circleMap c R₁) θ * (circleMap c R₁ θ - z)⁻¹), ?_⟩
      have hbd : ∀ θ : ℝ, ∫ x in S, ‖(deriv (circleMap c R₁) θ * (circleMap c R₁ θ - z)⁻¹) *
          F (circleMap c R₁ θ) x‖ ∂μ ≤ (R₁ / (R_big / 4)) * M := fun θ => by
        have hd_norm : ‖deriv (circleMap c R₁) θ‖ = R₁ := by
          rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hR₁_pos]
        have hinv : ‖(circleMap c R₁ θ - z)⁻¹‖ ≤ (R_big / 4)⁻¹ := by
          rw [norm_inv]; exact inv_anti₀ (by linarith) (hgap z hz θ)
        simp_rw [norm_mul]
        rw [integral_const_mul, hd_norm]
        calc R₁ * ‖(circleMap c R₁ θ - z)⁻¹‖ * ∫ x in S, ‖F (circleMap c R₁ θ) x‖ ∂μ
            ≤ R₁ * (R_big / 4)⁻¹ * M := by gcongr; exact (hF_int _ (hcirc_mem θ)).2
          _ = (R₁ / (R_big / 4)) * M := by ring
      have hmeas_int : AEStronglyMeasurable (fun θ : ℝ => ∫ x in S,
          ‖(deriv (circleMap c R₁) θ * (circleMap c R₁ θ - z)⁻¹) * F (circleMap c R₁ θ) x‖ ∂μ)
          (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
        hm.norm.aestronglyMeasurable.integral_prod_right'
      exact (integrableOn_const (C := (R₁ / (R_big / 4)) * M) measure_Ioc_lt_top.ne).mono' hmeas_int
        (Eventually.of_forall fun θ => by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          exact hbd θ)
    calc g z = ∫ (x : X) in S, (pref * ∫ (θ : ℝ) in Set.Ioc 0 (2 * Real.pi),
            (deriv (circleMap c R₁) θ * (circleMap c R₁ θ - z)⁻¹) * F (circleMap c R₁ θ) x) ∂μ :=
          setIntegral_congr_fun hS hpt
      _ = pref * ∫ (x : X) in S, (∫ (θ : ℝ) in Set.Ioc 0 (2 * Real.pi),
            (deriv (circleMap c R₁) θ * (circleMap c R₁ θ - z)⁻¹) * F (circleMap c R₁ θ) x) ∂μ :=
          integral_const_mul _ _
      _ = pref * ∫ (θ : ℝ) in Set.Ioc 0 (2 * Real.pi), (∫ (x : X) in S,
            (deriv (circleMap c R₁) θ * (circleMap c R₁ θ - z)⁻¹) * F (circleMap c R₁ θ) x ∂μ) := by
          rw [(integral_integral_swap hF_prod).symm]
      _ = pref * ∫ (θ : ℝ) in Set.Ioc 0 (2 * Real.pi),
            (deriv (circleMap c R₁) θ * (circleMap c R₁ θ - z)⁻¹) *
              (∫ (x : X) in S, F (circleMap c R₁ θ) x ∂μ) := by
          congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => integral_const_mul _ _
  let Φ : ℝ → ℂ := fun θ => ∫ x in S, F (circleMap c R₁ θ) x ∂μ
  have hΦ_meas : AEStronglyMeasurable Φ (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (hF_meas.comp (((continuous_circleMap c R₁).measurable.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable.integral_prod_right'
  have hΦ_bd : ∀ θ : ℝ, ‖Φ θ‖ ≤ M := fun θ =>
    (norm_integral_le_integral_norm _).trans (hF_int _ (hcirc_mem θ)).2
  have hderiv : ∀ z ∈ Metric.ball c (R_big / 2),
      HasDerivAt g
        (pref * ∫ θ in Set.Ioc 0 (2 * Real.pi),
          (deriv (circleMap c R₁) θ * ((circleMap c R₁ θ - z) ^ 2)⁻¹) * Φ θ) z := by
    intro z hz
    have hmem_nhds : Metric.ball c (R_big / 2) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
    let K_fn : ℂ → ℝ → ℂ := fun w θ => (deriv (circleMap c R₁) θ * (circleMap c R₁ θ - w)⁻¹) * Φ θ
    let K'_fn : ℂ → ℝ → ℂ := fun w θ => (deriv (circleMap c R₁) θ * ((circleMap c R₁ θ - w) ^ 2)⁻¹) * Φ θ
    have hdc : Continuous (fun θ : ℝ => deriv (circleMap c R₁) θ) := by
      have : (fun θ : ℝ => deriv (circleMap c R₁) θ) = fun θ => circleMap 0 R₁ θ * Complex.I :=
        funext fun θ => deriv_circleMap c R₁ θ
      rw [this]; exact (continuous_circleMap 0 R₁).mul continuous_const
    have hK_meas : ∀ w : ℂ, AEStronglyMeasurable (K_fn w) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun w =>
      (hdc.measurable.mul (((continuous_circleMap c R₁).measurable.sub measurable_const).inv)).aestronglyMeasurable.mul hΦ_meas
    have hK'_meas : ∀ w : ℂ, AEStronglyMeasurable (K'_fn w) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun w =>
      (hdc.measurable.mul ((((continuous_circleMap c R₁).measurable.sub measurable_const).pow_const 2).inv)).aestronglyMeasurable.mul hΦ_meas
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioc 0 (2 * Real.pi)))
      (F := K_fn) (F' := K'_fn) (s := Metric.ball c (R_big / 2))
      (bound := fun _ => R₁ * ((R_big / 4) ^ 2)⁻¹ * M)
      hmem_nhds (Eventually.of_forall hK_meas)
      (by
        refine (integrableOn_const (C := R₁ * (R_big / 4)⁻¹ * M) measure_Ioc_lt_top.ne).mono' (hK_meas z)
          (Eventually.of_forall fun θ => ?_)
        dsimp only [K_fn]
        rw [norm_mul, norm_mul, norm_inv]
        have hd_norm : ‖deriv (circleMap c R₁) θ‖ = R₁ := by
          rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hR₁_pos]
        rw [hd_norm]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (hgap z hz θ)) hR₁_pos.le)
          (hΦ_bd θ) (norm_nonneg _) (by positivity))
      (hK'_meas z)
      (Eventually.of_forall fun θ w hw => by
        dsimp only [K'_fn]
        rw [norm_mul, norm_mul, norm_inv, norm_pow]
        have hd_norm : ‖deriv (circleMap c R₁) θ‖ = R₁ := by
          rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hR₁_pos]
        rw [hd_norm]
        have hsq : (R_big / 4) ^ 2 ≤ ‖circleMap c R₁ θ - w‖ ^ 2 :=
          pow_le_pow_left₀ (by linarith) (hgap w hw θ) 2
        exact mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) hR₁_pos.le)
          (hΦ_bd θ) (norm_nonneg _) (by positivity))
      (integrableOn_const measure_Ioc_lt_top.ne)
      (Eventually.of_forall fun θ w hw => by
        have hne : circleMap c R₁ θ - w ≠ 0 := by
          intro h0; have := hgap w hw θ; rw [h0, norm_zero] at this; linarith
        have hsub : HasDerivAt (fun u => circleMap c R₁ θ - u) (-1) w := by
          simpa using (hasDerivAt_id w).const_sub (circleMap c R₁ θ)
        have hinv := hsub.inv hne
        have h1 : HasDerivAt (fun u => (circleMap c R₁ θ - u)⁻¹) (((circleMap c R₁ θ - w) ^ 2)⁻¹) w := by
          convert hinv using 1; ring
        have h2 := (h1.const_mul (deriv (circleMap c R₁) θ)).mul_const (Φ θ)
        exact h2)
    have hmul := hdom.2.const_mul pref
    refine hmul.congr_of_eventuallyEq (Filter.eventually_of_mem hmem_nhds fun w hw => ?_)
    exact hswap w hw
  refine ⟨fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt,
    fun z hz => (norm_integral_le_integral_norm _).trans (hF_int z (Metric.ball_subset_ball (by linarith) hz)).2,
    fun z hz => ?_⟩
  rw [(hderiv z hz).deriv, norm_mul]
  have hpref_norm : ‖pref‖ = (2 * Real.pi)⁻¹ := by
    dsimp only [pref]
    rw [norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hpref_norm]
  have hint_bd : ‖∫ θ in Set.Ioc 0 (2 * Real.pi),
      (deriv (circleMap c R₁) θ * ((circleMap c R₁ θ - z) ^ 2)⁻¹) * Φ θ‖ ≤
      (2 * Real.pi) * (R₁ * ((R_big / 4) ^ 2)⁻¹ * M) := by
    calc _ ≤ ∫ θ in Set.Ioc 0 (2 * Real.pi),
            ‖(deriv (circleMap c R₁) θ * ((circleMap c R₁ θ - z) ^ 2)⁻¹) * Φ θ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioc 0 (2 * Real.pi), (R₁ * ((R_big / 4) ^ 2)⁻¹ * M) := by
          refine setIntegral_mono_on ?_ (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun θ _ => ?_
          · have hdc : Continuous (fun θ : ℝ => deriv (circleMap c R₁) θ) := by
              have : (fun θ : ℝ => deriv (circleMap c R₁) θ) = fun θ => circleMap 0 R₁ θ * Complex.I :=
                funext fun θ => deriv_circleMap c R₁ θ
              rw [this]; exact (continuous_circleMap 0 R₁).mul continuous_const
            have hK'm : AEStronglyMeasurable (fun θ =>
                (deriv (circleMap c R₁) θ * ((circleMap c R₁ θ - z) ^ 2)⁻¹) * Φ θ)
                (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
              (hdc.measurable.mul ((((continuous_circleMap c R₁).measurable.sub measurable_const).pow_const 2).inv)).aestronglyMeasurable.mul hΦ_meas
            refine (integrableOn_const (C := R₁ * ((R_big / 4) ^ 2)⁻¹ * M) measure_Ioc_lt_top.ne).mono' hK'm.norm
              (Eventually.of_forall fun θ => ?_)
            rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, norm_inv, norm_pow]
            have hd_norm : ‖deriv (circleMap c R₁) θ‖ = R₁ := by
              rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hR₁_pos]
            rw [hd_norm]
            have hsq : (R_big / 4) ^ 2 ≤ ‖circleMap c R₁ θ - z‖ ^ 2 :=
              pow_le_pow_left₀ (by linarith) (hgap z hz θ) 2
            exact mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) hR₁_pos.le)
              (hΦ_bd θ) (norm_nonneg _) (by positivity)
          · rw [norm_mul, norm_mul, norm_inv, norm_pow]
            have hd_norm : ‖deriv (circleMap c R₁) θ‖ = R₁ := by
              rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hR₁_pos]
            rw [hd_norm]
            have hsq : (R_big / 4) ^ 2 ≤ ‖circleMap c R₁ θ - z‖ ^ 2 :=
              pow_le_pow_left₀ (by linarith) (hgap z hz θ) 2
            exact mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) hR₁_pos.le)
              (hΦ_bd θ) (norm_nonneg _) (by positivity)
      _ = (2 * Real.pi) * (R₁ * ((R_big / 4) ^ 2)⁻¹ * M) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal h2pi_pos.le, smul_eq_mul]
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in Set.Ioc 0 (2 * Real.pi),
          (deriv (circleMap c R₁) θ * ((circleMap c R₁ θ - z) ^ 2)⁻¹) * Φ θ‖
      ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * (R₁ * ((R_big / 4) ^ 2)⁻¹ * M)) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = (12 / R_big) * M := by
        dsimp only [R₁]
        field_simp [h2pi_pos.ne', hR.ne']
        ring

/-- Joint holomorphy of `(h, ρ₀)` in `(z, k, k')` for Lemma 6.1 (Clause (e)):
using `sec6_polydisk_taylor_from_lsz_double`, constructs a single `φ`-independent spectral density
`ρ₀ q k k'` (holomorphic in `(k, k')` for every `q`, with `L¹` bound `≤ C_A`) and, for every
bounded measurable `φ` supported in `ball2 r_k`, a jointly holomorphic `h (z, k, k')` bounded by
`C_A * M_φ` such that `S.ATest z φ k k' = h (z, k, k') + ∫ φ q.2 * ρ₀ q k k' / (q.1 - z) ∂μ_S`
on `slitDisk (2 * S.m) r'`. -/
theorem sec6_lsz_double_joint_holo (S : LSZDoubleSystem) :
    ∃ (r_k r' B₁ C_A : ℝ) (ρ₀ : (ℝ × Vec2) → CVec2 → CVec2 → ℂ),
      0 < r_k ∧ r_k ≤ S.r₀ ∧ 0 < r' ∧ r' ≤ S.r₀ ∧ 2 * S.m < B₁ ∧ B₁ ≤ S.B ∧ 0 ≤ C_A ∧
      (∀ q : ℝ × Vec2,
        DifferentiableOn ℂ (fun p : CVec2 × CVec2 => ρ₀ q p.1 p.2)
          (cBall2 r_k ×ˢ cBall2 r_k)) ∧
      (∀ k k' : CVec2, cnorm2 k < r_k → cnorm2 k' < r_k →
        Measurable (fun q : ℝ × Vec2 => ρ₀ q k k') ∧
        IntegrableOn (fun q : ℝ × Vec2 => ρ₀ q k k') (Set.Icc (2 * S.m) B₁ ×ˢ Set.univ) S.μ_S ∧
        ∫ q in Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2), ‖ρ₀ q k k'‖ ∂S.μ_S ≤ C_A) ∧
      (∀ (φ : Vec2 → ℂ) (M_φ : ℝ), 0 ≤ M_φ → Measurable φ →
        (∀ P : Vec2, ‖φ P‖ ≤ M_φ) → (∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0) →
        ∃ h : ℂ × CVec2 × CVec2 → ℂ,
          DifferentiableOn ℂ h
            (Metric.ball ((2 * S.m : ℝ) : ℂ) r' ×ˢ (cBall2 r_k ×ˢ cBall2 r_k)) ∧
          (∀ z ∈ Metric.ball ((2 * S.m : ℝ) : ℂ) r', ∀ k k' : CVec2,
            cnorm2 k < r_k → cnorm2 k' < r_k → ‖h (z, k, k')‖ ≤ C_A * M_φ) ∧
          (∀ z ∈ slitDisk (2 * S.m) r', ∀ k k' : CVec2,
            cnorm2 k < r_k → cnorm2 k' < r_k →
            S.ATest z φ k k' = h (z, k, k') +
              ∫ q in Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2),
                φ q.2 * ρ₀ q k k' / ((q.1 : ℂ) - z) ∂S.μ_S)) := by
  obtain ⟨r_c, r_s, rP_max, B₁, C₀, R_α, R_Sα, ν_α,
      hr_c, hr_c_lt, hr_s, hr_s_le, hrP_max, hrP_max_le, hB₁_gt, hB₁_le, hC₀_nn,
      hRα_meas, hRα_holo, hRα_int,
      hRSα_meas, hRSα_holo, hRSα_int,
      hνα_meas, hνα_int, hATest_sum, -⟩ :=
    sec6_polydisk_taylor_from_lsz_double S.m S.B S.r₀ S.C_J S.c_J S.s S.s'
      S.hm_pos S.hB_gt S.hr₀ S.hCJ S.hcJ S.hs_gt S.hs'_gt
      S.μ_R S.μ_S S.R_J S.ν_J
      S.hR_meas (fun k k' hk hk' P u v => by simpa [Complex.ofReal_mul] using (S.hR_props k k' hk hk').1 P u v)
      (fun z hz => S.hR_holo_k z (by simpa [Complex.ofReal_mul] using hz))
      (fun k k' hk hk' z hz u v => (S.hR_props k k' hk hk').2.2 z (by simpa [Complex.ofReal_mul] using hz) u v)
      S.hν_meas S.hν_holo_k
      (fun k k' hk hk' u v => (S.hν_props k k' hk hk').2 u v)
  let r_k : ℝ := min (r_c / 3) rP_max
  let r' : ℝ := r_s / 2
  let r_mid : ℝ := r_c / 2
  let C_A : ℝ := 32 * C₀
  have hr_k_pos : 0 < r_k := lt_min (by positivity) hrP_max
  have hr_k_le_rc3 : r_k ≤ r_c / 3 := min_le_left _ _
  have hr_k_le_rP : r_k ≤ rP_max := min_le_right _ _
  have hr_k_lt_rc : r_k < r_c := lt_of_le_of_lt hr_k_le_rc3 (by linarith)
  have hr_k_le_r0 : r_k ≤ S.r₀ := hr_k_le_rP.trans hrP_max_le
  have hr'_pos : 0 < r' := half_pos hr_s
  have hr'_le_r0 : r' ≤ S.r₀ := le_trans (by dsimp only [r']; linarith) hr_s_le
  have hr_mid_pos : 0 < r_mid := half_pos hr_c
  have hCA_nn : 0 ≤ C_A := by positivity
  let S₁ : Set (ℝ × Vec2) := Set.Icc (2 * S.m) B₁ ×ˢ Set.univ
  let S₁P : Set (ℝ × Vec2) := Set.Icc (2 * S.m) B₁ ×ˢ ball2 rP_max
  let SP : Set (ℝ × Vec2) := Set.Icc (2 * S.m) S.B ×ˢ ball2 rP_max
  have hball_meas : MeasurableSet (ball2 rP_max) :=
    (isOpen_lt (by unfold norm2 normSq2 dot2; fun_prop) continuous_const).measurableSet
  have hS₁_meas : MeasurableSet S₁ := measurableSet_Icc.prod MeasurableSet.univ
  have hS₁P_meas : MeasurableSet S₁P := measurableSet_Icc.prod hball_meas
  have hSP_meas : MeasurableSet SP := measurableSet_Icc.prod hball_meas
  -- Define `ρ₀ q k k'` supported on `q.2 ∈ ball2 rP_max` and convergent `q`
  let goodQ : Set (ℝ × Vec2) :=
    {q : ℝ × Vec2 | q.2 ∈ ball2 rP_max ∧
      Summable (fun α : ℕ × ℕ × ℕ × ℕ => r_mid ^ multiDeg α * ‖ν_α α q‖)}
  let ρ₀ : (ℝ × Vec2) → CVec2 → CVec2 → ℂ := fun q k k' =>
    if q ∈ goodQ then ∑' α : ℕ × ℕ × ℕ × ℕ, mono4 α (k, k') * ν_α α q else 0
  have hgoodQ_meas : MeasurableSet goodQ := by
    have h1 : MeasurableSet {q : ℝ × Vec2 | q.2 ∈ ball2 rP_max} := hball_meas.preimage measurable_snd
    have h2 : MeasurableSet {q : ℝ × Vec2 |
        Summable (fun α : ℕ × ℕ × ℕ × ℕ => r_mid ^ multiDeg α * ‖ν_α α q‖)} := by
      have heq : {q : ℝ × Vec2 |
          Summable (fun α : ℕ × ℕ × ℕ × ℕ => r_mid ^ multiDeg α * ‖ν_α α q‖)} =
          {q : ℝ × Vec2 | ∑' α : ℕ × ℕ × ℕ × ℕ, ENNReal.ofReal (r_mid ^ multiDeg α * ‖ν_α α q‖) < ⊤} := by
        ext q
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hs
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun α => by positivity) hs]
          exact ENNReal.ofReal_lt_top
        · intro hlt
          exact summable_of_tsum_ofReal_lt_top (fun α => by positivity) hlt
      rw [heq]
      refine measurableSet_lt ?_ measurable_const
      exact Measurable.tsum fun α =>
        ENNReal.measurable_ofReal.comp (measurable_const.mul (hνα_meas α).norm)
    exact h1.inter h2
  -- Tonelli: `∑' α, r_mid^|α| * ∫_{S₁P} ‖ν_α α q‖ ≤ 16 * C₀`, so `goodQ` is a.e. on `S₁P`!
  have htonelli_ν : ∫⁻ q in S₁P, ∑' α : ℕ × ℕ × ℕ × ℕ,
      ENNReal.ofReal (r_mid ^ multiDeg α * ‖ν_α α q‖) ∂S.μ_S ≤ ENNReal.ofReal (16 * C₀) := by
    rw [lintegral_tsum (f := fun α q => ENNReal.ofReal (r_mid ^ multiDeg α * ‖ν_α α q‖))
      fun α => (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (hνα_meas α).norm)).aemeasurable]
    have hterm : ∀ α : ℕ × ℕ × ℕ × ℕ,
        ∫⁻ q in S₁P, ENNReal.ofReal (r_mid ^ multiDeg α * ‖ν_α α q‖) ∂S.μ_S ≤
          ENNReal.ofReal (C₀ * (1 / 2 : ℝ) ^ multiDeg α) := by
      intro α
      obtain ⟨hi, hbd⟩ := hνα_int α
      have hpull : ∀ q : ℝ × Vec2,
          ENNReal.ofReal (r_mid ^ multiDeg α * ‖ν_α α q‖) =
            ENNReal.ofReal (r_mid ^ multiDeg α) * ‖ν_α α q‖ₑ := fun q => by
        rw [ENNReal.ofReal_mul (pow_nonneg hr_mid_pos.le _), ofReal_norm]
      simp_rw [hpull]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_norm_eq_lintegral_enorm hi,
        ← ENNReal.ofReal_mul (pow_nonneg hr_mid_pos.le _)]
      apply ENNReal.ofReal_le_ofReal
      calc r_mid ^ multiDeg α * ∫ q in S₁P, ‖ν_α α q‖ ∂S.μ_S
          ≤ r_mid ^ multiDeg α * (C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hbd (pow_nonneg hr_mid_pos.le _)
        _ = C₀ * (1 / 2 : ℝ) ^ multiDeg α := by
            rw [Real.rpow_neg hr_c.le, Real.rpow_natCast]
            dsimp only [r_mid]
            rw [div_pow, one_div, inv_pow]
            field_simp [hr_c.ne']
    calc ∑' α, ∫⁻ q in S₁P, ENNReal.ofReal (r_mid ^ multiDeg α * ‖ν_α α q‖) ∂S.μ_S
        ≤ ∑' α, ENNReal.ofReal (C₀ * (1 / 2 : ℝ) ^ multiDeg α) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' α : ℕ × ℕ × ℕ × ℕ, C₀ * (1 / 2 : ℝ) ^ multiDeg α) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun α => by positivity)
            ((summable_multi_geom (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left C₀)]
      _ = ENNReal.ofReal (16 * C₀) := by
          rw [tsum_mul_left, tsum_multi_geom_half]; congr 1; ring
  have hae_goodQ : ∀ᵐ q ∂(S.μ_S.restrict S₁P), q ∈ goodQ := by
    have hfin : ∀ᵐ q ∂(S.μ_S.restrict S₁P),
        ∑' α : ℕ × ℕ × ℕ × ℕ, ENNReal.ofReal (r_mid ^ multiDeg α * ‖ν_α α q‖) < ⊤ :=
      ae_lt_top (Measurable.tsum fun α =>
        ENNReal.measurable_ofReal.comp (measurable_const.mul (hνα_meas α).norm))
        (lt_of_le_of_lt htonelli_ν ENNReal.ofReal_lt_top).ne
    filter_upwards [ae_restrict_mem hS₁P_meas, hfin] with q hq hlt
    exact ⟨hq.2, summable_of_tsum_ofReal_lt_top (fun α => by positivity) hlt⟩
  -- 1. Joint holomorphy of `ρ₀ q` on `cBall2 r_k ×ˢ cBall2 r_k` for EVERY `q`
  have hρ₀_holo : ∀ q : ℝ × Vec2,
      DifferentiableOn ℂ (fun p : CVec2 × CVec2 => ρ₀ q p.1 p.2) (cBall2 r_k ×ˢ cBall2 r_k) := by
    intro q
    by_cases hq : q ∈ goodQ
    · have heq : (fun p : CVec2 × CVec2 => ρ₀ q p.1 p.2) =
          fun p => ∑' α : ℕ × ℕ × ℕ × ℕ, mono4 α p * ν_α α q := by
        ext p; simp only [ρ₀, hq, ↓reduceIte]
      rw [heq]
      have hopen : IsOpen (cBall2 r_k ×ˢ cBall2 r_k) := (isOpen_cBall2 r_k).prod (isOpen_cBall2 r_k)
      have hconn : IsPreconnected (cBall2 r_k ×ˢ cBall2 r_k) :=
        (isPreconnected_cBall2 r_k).prod (isPreconnected_cBall2 r_k)
      let f : (ℕ × ℕ × ℕ × ℕ) → (CVec2 × CVec2) → ℂ := fun α p => mono4 α p * ν_α α q
      let u : (ℕ × ℕ × ℕ × ℕ) → ℝ := fun α => (2 * r_k⁻¹) * (r_mid ^ multiDeg α * ‖ν_α α q‖)
      have hu : Summable u := hq.2.mul_left (2 * r_k⁻¹)
      have hf_diff : ∀ α (p : CVec2 × CVec2), p ∈ cBall2 r_k ×ˢ cBall2 r_k →
          ∃ L : (CVec2 × CVec2) →L[ℂ] ℂ, HasFDerivAt (f α) L p ∧ ‖L‖ ≤ u α := by
        intro α p hp
        obtain ⟨L₀, hL₀, hL₀_bd⟩ := hasFDerivAt_mono4_bound hr_k_pos α p hp
        refine ⟨(ν_α α q) • L₀, ?_, ?_⟩
        · exact hL₀.mul_const (ν_α α q)
        · rw [norm_smul]
          have hr_ratio : r_k ≤ (2 / 3 : ℝ) * r_mid := by
            dsimp only [r_mid]; linarith [hr_k_le_rc3]
          have hpow : r_k ^ multiDeg α ≤ ((2 / 3 : ℝ) * r_mid) ^ multiDeg α :=
            pow_le_pow_left₀ hr_k_pos.le hr_ratio _
          rw [mul_pow] at hpow
          have hdeg := nat_mul_pow_two_thirds_le (multiDeg α)
          calc ‖ν_α α q‖ * ‖L₀‖
              ≤ ‖ν_α α q‖ * ((multiDeg α : ℝ) * r_k⁻¹ * r_k ^ multiDeg α) :=
                mul_le_mul_of_nonneg_left hL₀_bd (norm_nonneg _)
            _ ≤ ‖ν_α α q‖ * ((multiDeg α : ℝ) * r_k⁻¹ * ((2 / 3 : ℝ) ^ multiDeg α * r_mid ^ multiDeg α)) := by
                gcongr
            _ = ((multiDeg α : ℝ) * (2 / 3 : ℝ) ^ multiDeg α) * r_k⁻¹ * (r_mid ^ multiDeg α * ‖ν_α α q‖) := by
                ring
            _ ≤ 2 * r_k⁻¹ * (r_mid ^ multiDeg α * ‖ν_α α q‖) := by
                gcongr
      intro p hp
      have hhas := hasFDerivAt_tsum_of_isPreconnected (s := cBall2 r_k ×ˢ cBall2 r_k)
        (x₀ := ((0, 0), (0, 0))) (f := f) (f' := fun α x =>
          if hx : x ∈ cBall2 r_k ×ˢ cBall2 r_k then (hf_diff α x hx).choose else 0)
        hu hopen hconn
        (fun α x hx => by simp only [hx, ↓reduceDIte]; exact (hf_diff α x hx).choose_spec.1)
        (fun α x hx => by simp only [hx, ↓reduceDIte]; exact (hf_diff α x hx).choose_spec.2)
        ⟨zero_mem_cBall2 hr_k_pos, zero_mem_cBall2 hr_k_pos⟩
        (by
          refine Summable.of_norm_bounded hq.2 fun α => ?_
          dsimp only [f]
          rw [norm_mul]
          have h0 : ‖mono4 α ((0, 0), (0, 0))‖ ≤ r_mid ^ multiDeg α :=
            norm_mono4_le hr_mid_pos.le α (by simp [cnorm2, hr_mid_pos.le]) (by simp [cnorm2, hr_mid_pos.le])
          exact mul_le_mul_of_nonneg_right h0 (norm_nonneg _))
        hp
      exact hhas.differentiableAt.differentiableWithinAt
    · have heq : (fun p : CVec2 × CVec2 => ρ₀ q p.1 p.2) = fun _ => 0 := by
        ext p; simp only [ρ₀, hq, ↓reduceIte]
      rw [heq]; exact differentiableOn_const 0
  -- 2. Measurability, integrability, and `L¹` bound of `ρ₀ · k k'` on `S₁`
  have hρ₀_L1 : ∀ k k' : CVec2, cnorm2 k < r_k → cnorm2 k' < r_k →
      Measurable (fun q : ℝ × Vec2 => ρ₀ q k k') ∧
      IntegrableOn (fun q : ℝ × Vec2 => ρ₀ q k k') S₁ S.μ_S ∧
      ∫ q in S₁, ‖ρ₀ q k k'‖ ∂S.μ_S ≤ C_A := by
    intro k k' hk hk'
    have hk_mid : cnorm2 k ≤ r_mid := hk.le.trans (by dsimp only [r_mid]; linarith [hr_k_le_rc3])
    have hk'_mid : cnorm2 k' ≤ r_mid := hk'.le.trans (by dsimp only [r_mid]; linarith [hr_k_le_rc3])
    have hmeas : Measurable (fun q : ℝ × Vec2 => ρ₀ q k k') :=
      Measurable.ite hgoodQ_meas
        (Measurable.tsum fun α => measurable_const.mul (hνα_meas α))
        measurable_const
    have hdom_enorm : ∫⁻ q in S₁, ‖ρ₀ q k k'‖ₑ ∂S.μ_S ≤ ENNReal.ofReal (16 * C₀) := by
      have hsupp : ∫⁻ q in S₁, ‖ρ₀ q k k'‖ₑ ∂S.μ_S = ∫⁻ q in S₁P, ‖ρ₀ q k k'‖ₑ ∂S.μ_S := by
        have hsub : S₁P ⊆ S₁ := Set.prod_mono subset_rfl (Set.subset_univ _)
        rw [← lintegral_indicator hS₁_meas, ← lintegral_indicator hS₁P_meas]
        refine lintegral_congr fun q => ?_
        by_cases hqP : q ∈ S₁P
        · rw [Set.indicator_of_mem (hsub hqP), Set.indicator_of_mem hqP]
        · rw [Set.indicator_of_notMem hqP]
          by_cases hq1 : q ∈ S₁
          · rw [Set.indicator_of_mem hq1]
            have hnot : q ∉ goodQ := fun hg => hqP ⟨hq1.1, hg.1⟩
            simp [ρ₀, hnot]
          · rw [Set.indicator_of_notMem hq1]
      rw [hsupp]
      refine (lintegral_mono fun q => ?_).trans htonelli_ν
      by_cases hq : q ∈ goodQ
      · simp only [ρ₀, hq, ↓reduceIte]
        have hs : Summable (fun α => ‖mono4 α (k, k') * ν_α α q‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun α => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (norm_mono4_le hr_mid_pos.le α hk_mid hk'_mid) (norm_nonneg _)) hq.2
        calc ‖∑' α, mono4 α (k, k') * ν_α α q‖ₑ
            ≤ ENNReal.ofReal (∑' α, ‖mono4 α (k, k') * ν_α α q‖) := by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)
          _ ≤ ENNReal.ofReal (∑' α, r_mid ^ multiDeg α * ‖ν_α α q‖) := by
              apply ENNReal.ofReal_le_ofReal
              exact hs.tsum_le_tsum (fun α => by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (norm_mono4_le hr_mid_pos.le α hk_mid hk'_mid) (norm_nonneg _)) hq.2
          _ = ∑' α, ENNReal.ofReal (r_mid ^ multiDeg α * ‖ν_α α q‖) :=
              ENNReal.ofReal_tsum_of_nonneg (fun α => by positivity) hq.2
      · simp [ρ₀, hq]
    have hint : IntegrableOn (fun q : ℝ × Vec2 => ρ₀ q k k') S₁ S.μ_S :=
      ⟨hmeas.aestronglyMeasurable, lt_of_le_of_lt hdom_enorm ENNReal.ofReal_lt_top⟩
    have hbd : ∫ q in S₁, ‖ρ₀ q k k'‖ ∂S.μ_S ≤ C_A := by
      rw [← ENNReal.ofReal_le_ofReal_iff hCA_nn, ofReal_integral_norm_eq_lintegral_enorm hint]
      exact hdom_enorm.trans (ENNReal.ofReal_le_ofReal (by dsimp only [C_A]; linarith))
    exact ⟨hmeas, hint, hbd⟩
  -- 3. Assemble final tuple
  refine ⟨r_k, r', B₁, C_A, ρ₀, hr_k_pos, hr_k_le_r0, hr'_pos, hr'_le_r0, hB₁_gt, hB₁_le, hCA_nn,
    hρ₀_holo, hρ₀_L1, ?_⟩
  -- 4. For each `φ`, build jointly holomorphic `h (z, k, k')` bounded by `C_A * M_φ`
  intro φ M_φ hMφ hφ_meas hφ_bd hφ_supp
  have hφ_supp_rP : ∀ P : Vec2, ¬ norm2 P < rP_max → φ P = 0 :=
    fun P hP => hφ_supp P (fun hlt => hP (lt_of_lt_of_le hlt hr_k_le_rP))
  let cR : (ℕ × ℕ × ℕ × ℕ) → ℂ → ℂ := fun α z => ∫ P in ball2 rP_max, φ P * R_α α z P ∂S.μ_R
  let cS : (ℕ × ℕ × ℕ × ℕ) → ℂ → ℂ := fun α z => ∫ q in SP, φ q.2 * R_Sα α z q ∂S.μ_S
  let cTot : (ℕ × ℕ × ℕ × ℕ) → ℂ → ℂ := fun α z => cR α z + cS α z
  have hcTot_props : ∀ α : ℕ × ℕ × ℕ × ℕ,
      DifferentiableOn ℂ (cTot α) (Metric.ball ((2 * S.m : ℝ) : ℂ) r') ∧
      (∀ z ∈ Metric.ball ((2 * S.m : ℝ) : ℂ) r',
        ‖cTot α z‖ ≤ 2 * M_φ * C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ))) ∧
      (∀ z ∈ Metric.ball ((2 * S.m : ℝ) : ℂ) r',
        ‖deriv (cTot α) z‖ ≤ (24 / r_s) * M_φ * C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ))) := by
    intro α
    have hR := holo_and_deriv_bound_of_integral_ball S.μ_R hr_s (by positivity : 0 ≤ M_φ * C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ)))
      hball_meas (fun z P => φ P * R_α α z P)
      ((hφ_meas.comp measurable_snd).mul (hRα_meas α))
      (fun P hP => (hRα_holo α P hP).const_mul (φ P))
      (fun z hz => by
        obtain ⟨hi, hbd⟩ := hRα_int α z hz
        refine ⟨hi.bdd_mul hφ_meas.aestronglyMeasurable (Eventually.of_forall hφ_bd), ?_⟩
        calc ∫ P in ball2 rP_max, ‖φ P * R_α α z P‖ ∂S.μ_R
            ≤ ∫ P in ball2 rP_max, M_φ * ‖R_α α z P‖ ∂S.μ_R := by
              refine setIntegral_mono_on (hi.bdd_mul hφ_meas.aestronglyMeasurable (Eventually.of_forall hφ_bd)).norm
                (hi.norm.const_mul M_φ) hball_meas fun P _ => ?_
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hφ_bd P) (norm_nonneg _)
          _ = M_φ * ∫ P in ball2 rP_max, ‖R_α α z P‖ ∂S.μ_R := integral_const_mul _ _
          _ ≤ M_φ * (C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left hbd hMφ
          _ = M_φ * C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ)) := by ring)
    have hS := holo_and_deriv_bound_of_integral_ball S.μ_S hr_s (by positivity : 0 ≤ M_φ * C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ)))
      hSP_meas (fun z q => φ q.2 * R_Sα α z q)
      ((hφ_meas.comp (measurable_snd.comp measurable_snd)).mul (hRSα_meas α))
      (fun q hq => (hRSα_holo α q hq).const_mul (φ q.2))
      (fun z hz => by
        obtain ⟨hi, hbd⟩ := hRSα_int α z hz
        refine ⟨hi.bdd_mul (hφ_meas.comp measurable_snd).aestronglyMeasurable (Eventually.of_forall fun q => hφ_bd q.2), ?_⟩
        calc ∫ q in SP, ‖φ q.2 * R_Sα α z q‖ ∂S.μ_S
            ≤ ∫ q in SP, M_φ * ‖R_Sα α z q‖ ∂S.μ_S := by
              refine setIntegral_mono_on
                (hi.bdd_mul (hφ_meas.comp measurable_snd).aestronglyMeasurable (Eventually.of_forall fun q => hφ_bd q.2)).norm
                (hi.norm.const_mul M_φ) hSP_meas fun q _ => ?_
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hφ_bd q.2) (norm_nonneg _)
          _ = M_φ * ∫ q in SP, ‖R_Sα α z q‖ ∂S.μ_S := integral_const_mul _ _
          _ ≤ M_φ * (C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left hbd hMφ
          _ = M_φ * C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ)) := by ring)
    refine ⟨hR.1.add hS.1, fun z hz => ?_, fun z hz => ?_⟩
    · exact (norm_add_le _ _).trans (by linarith [hR.2.1 z hz, hS.2.1 z hz])
    · have hdR : DifferentiableAt ℂ (cR α) z := hR.1.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
      have hdS : DifferentiableAt ℂ (cS α) z := hS.1.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
      have hdadd : deriv (cTot α) z = deriv (cR α) z + deriv (cS α) z :=
        (hdR.hasDerivAt.add hdS.hasDerivAt).deriv
      rw [hdadd]
      exact (norm_add_le _ _).trans (by
        have h1 := hR.2.2 z hz; have h2 := hS.2.2 z hz
        calc ‖deriv (cR α) z‖ + ‖deriv (cS α) z‖
            ≤ 12 / r_s * (M_φ * C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ))) +
              12 / r_s * (M_φ * C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ))) := add_le_add h1 h2
          _ = 24 / r_s * M_φ * C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ)) := by ring)
  let h : ℂ × CVec2 × CVec2 → ℂ := fun p =>
    ∑' α : ℕ × ℕ × ℕ × ℕ, mono4 α p.2 * cTot α p.1
  let dom : Set (ℂ × CVec2 × CVec2) :=
    Metric.ball ((2 * S.m : ℝ) : ℂ) r' ×ˢ (cBall2 r_k ×ˢ cBall2 r_k)
  have hdom_open : IsOpen dom := Metric.isOpen_ball.prod ((isOpen_cBall2 r_k).prod (isOpen_cBall2 r_k))
  have hdom_conn : IsPreconnected dom :=
    (convex_ball _ _).isPreconnected.prod ((isPreconnected_cBall2 r_k).prod (isPreconnected_cBall2 r_k))
  -- Joint holomorphy of `h` on `dom` via `hasFDerivAt_tsum_of_isPreconnected`
  have hh_holo : DifferentiableOn ℂ h dom := by
    let f : (ℕ × ℕ × ℕ × ℕ) → (ℂ × CVec2 × CVec2) → ℂ := fun α p => mono4 α p.2 * cTot α p.1
    let K_der : ℝ := ((24 / r_s) + 4 * r_k⁻¹) * M_φ * C₀
    let u : (ℕ × ℕ × ℕ × ℕ) → ℝ := fun α => K_der * (1 / 2 : ℝ) ^ multiDeg α
    have hu : Summable u := (summable_multi_geom (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left K_der
    have hf_diff : ∀ α (p : ℂ × CVec2 × CVec2), p ∈ dom →
        ∃ L : (ℂ × CVec2 × CVec2) →L[ℂ] ℂ, HasFDerivAt (f α) L p ∧ ‖L‖ ≤ u α := by
      intro α p hp
      obtain ⟨L_m, hLm, hLm_bd⟩ := hasFDerivAt_mono4_bound hr_k_pos α p.2 hp.2
      have hc_at : HasDerivAt (cTot α) (deriv (cTot α) p.1) p.1 :=
        ((hcTot_props α).1.differentiableAt (Metric.isOpen_ball.mem_nhds hp.1)).hasDerivAt
      have hf1 : HasFDerivAt (fun x : ℂ × CVec2 × CVec2 => mono4 α x.2)
          (L_m.comp (ContinuousLinearMap.snd ℂ ℂ (CVec2 × CVec2))) p :=
        hLm.comp p (ContinuousLinearMap.snd ℂ ℂ (CVec2 × CVec2)).hasFDerivAt
      have hf2 : HasFDerivAt (fun x : ℂ × CVec2 × CVec2 => cTot α x.1)
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (cTot α) p.1)).comp
            (ContinuousLinearMap.fst ℂ ℂ (CVec2 × CVec2))) p :=
        (hc_at.hasFDerivAt).comp p (ContinuousLinearMap.fst ℂ ℂ (CVec2 × CVec2)).hasFDerivAt
      refine ⟨_, hf1.mul hf2, ?_⟩
      have hsnd_le : ‖ContinuousLinearMap.snd ℂ ℂ (CVec2 × CVec2)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using norm_snd_le v
      have hfst_le : ‖ContinuousLinearMap.fst ℂ ℂ (CVec2 × CVec2)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using norm_fst_le v
      have hL1_le : ‖mono4 α p.2 • ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (cTot α) p.1)).comp
            (ContinuousLinearMap.fst ℂ ℂ (CVec2 × CVec2)))‖ ≤
          ((24 / r_s) * M_φ * C₀) * (1 / 2 : ℝ) ^ multiDeg α := by
        rw [norm_smul]
        have hcomp_le : ‖(ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (cTot α) p.1)).comp
            (ContinuousLinearMap.fst ℂ ℂ (CVec2 × CVec2))‖ ≤ ‖deriv (cTot α) p.1‖ := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          have hsr : ‖ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (cTot α) p.1)‖ ≤ ‖deriv (cTot α) p.1‖ := by
            rw [ContinuousLinearMap.norm_smulRight_apply]
            have : ‖(1 : ℂ →L[ℂ] ℂ)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp
            exact mul_le_of_le_one_left (norm_nonneg _) this
          exact (mul_le_mul hsr hfst_le (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
        have hm_le : ‖mono4 α p.2‖ ≤ r_mid ^ multiDeg α :=
          norm_mono4_le hr_mid_pos.le α (hp.2.1.le.trans (by dsimp only [r_mid]; linarith [hr_k_le_rc3]))
            (hp.2.2.le.trans (by dsimp only [r_mid]; linarith [hr_k_le_rc3]))
        have hd_le := (hcTot_props α).2.2 p.1 hp.1
        calc ‖mono4 α p.2‖ * _
            ≤ r_mid ^ multiDeg α * ((24 / r_s) * M_φ * C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ))) := by
              exact mul_le_mul hm_le (hcomp_le.trans hd_le) (norm_nonneg _) (pow_nonneg hr_mid_pos.le _)
          _ = ((24 / r_s) * M_φ * C₀) * (1 / 2 : ℝ) ^ multiDeg α := by
              rw [Real.rpow_neg hr_c.le, Real.rpow_natCast]
              dsimp only [r_mid]
              rw [div_pow, one_div, inv_pow]
              field_simp [hr_c.ne']
      have hL2_le : ‖cTot α p.1 • (L_m.comp (ContinuousLinearMap.snd ℂ ℂ (CVec2 × CVec2)))‖ ≤
          (4 * r_k⁻¹ * M_φ * C₀) * (1 / 2 : ℝ) ^ multiDeg α := by
        rw [norm_smul]
        have hcomp_le : ‖L_m.comp (ContinuousLinearMap.snd ℂ ℂ (CVec2 × CVec2))‖ ≤ ‖L_m‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul_of_nonneg_left hsnd_le (norm_nonneg _)).trans_eq (mul_one _))
        have hc_le := (hcTot_props α).2.1 p.1 hp.1
        have hr_ratio : r_k ≤ (2 / 3 : ℝ) * r_mid := by dsimp only [r_mid]; linarith [hr_k_le_rc3]
        have hpow : r_k ^ multiDeg α ≤ (2 / 3 : ℝ) ^ multiDeg α * r_mid ^ multiDeg α := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hr_k_pos.le hr_ratio _
        have hdeg := nat_mul_pow_two_thirds_le (multiDeg α)
        calc ‖cTot α p.1‖ * ‖L_m.comp (ContinuousLinearMap.snd ℂ ℂ (CVec2 × CVec2))‖
            ≤ (2 * M_φ * C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ))) *
                ((multiDeg α : ℝ) * r_k⁻¹ * r_k ^ multiDeg α) :=
              mul_le_mul hc_le (hcomp_le.trans hLm_bd) (norm_nonneg _) (by positivity)
          _ ≤ (2 * M_φ * C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ))) *
                ((multiDeg α : ℝ) * r_k⁻¹ * ((2 / 3 : ℝ) ^ multiDeg α * r_mid ^ multiDeg α)) := by
              gcongr
          _ = (2 * M_φ * C₀ * r_k⁻¹) * ((multiDeg α : ℝ) * (2 / 3 : ℝ) ^ multiDeg α) *
                (r_mid ^ multiDeg α * r_c ^ (-((multiDeg α : ℕ) : ℝ))) := by ring
          _ ≤ (2 * M_φ * C₀ * r_k⁻¹) * 2 * (r_mid ^ multiDeg α * r_c ^ (-((multiDeg α : ℕ) : ℝ))) := by
              gcongr
          _ = (4 * r_k⁻¹ * M_φ * C₀) * (1 / 2 : ℝ) ^ multiDeg α := by
              rw [Real.rpow_neg hr_c.le, Real.rpow_natCast]
              dsimp only [r_mid]
              rw [div_pow, one_div, inv_pow]
              field_simp [hr_c.ne']; ring
      have hadd := norm_add_le (mono4 α p.2 • ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (deriv (cTot α) p.1)).comp (ContinuousLinearMap.fst ℂ ℂ (CVec2 × CVec2))))
        (cTot α p.1 • (L_m.comp (ContinuousLinearMap.snd ℂ ℂ (CVec2 × CVec2))))
      dsimp only [u, K_der]
      linarith
    intro p hp
    have hhas := hasFDerivAt_tsum_of_isPreconnected (s := dom)
      (x₀ := (((2 * S.m : ℝ) : ℂ), ((0, 0), (0, 0)))) (f := f)
      (f' := fun α x => if hx : x ∈ dom then (hf_diff α x hx).choose else 0)
      hu hdom_open hdom_conn
      (fun α x hx => by simp only [hx, ↓reduceDIte]; exact (hf_diff α x hx).choose_spec.1)
      (fun α x hx => by simp only [hx, ↓reduceDIte]; exact (hf_diff α x hx).choose_spec.2)
      ⟨Metric.mem_ball_self hr'_pos, zero_mem_cBall2 hr_k_pos, zero_mem_cBall2 hr_k_pos⟩
      (by
        refine Summable.of_norm_bounded
          ((summable_multi_geom (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (2 * M_φ * C₀)) fun α => ?_
        dsimp only [f]
        rw [norm_mul]
        have hm0 : ‖mono4 α ((0, 0), (0, 0))‖ ≤ r_mid ^ multiDeg α :=
          norm_mono4_le hr_mid_pos.le α (by simp [cnorm2, hr_mid_pos.le]) (by simp [cnorm2, hr_mid_pos.le])
        have hc0 := (hcTot_props α).2.1 ((2 * S.m : ℝ) : ℂ) (Metric.mem_ball_self hr'_pos)
        calc ‖mono4 α ((0, 0), (0, 0))‖ * ‖cTot α ((2 * S.m : ℝ) : ℂ)‖
            ≤ r_mid ^ multiDeg α * (2 * M_φ * C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ))) :=
              mul_le_mul hm0 hc0 (norm_nonneg _) (pow_nonneg hr_mid_pos.le _)
          _ = 2 * M_φ * C₀ * (1 / 2 : ℝ) ^ multiDeg α := by
              rw [Real.rpow_neg hr_c.le, Real.rpow_natCast]
              dsimp only [r_mid]; rw [div_pow, one_div, inv_pow]; field_simp [hr_c.ne'])
      hp
    exact hhas.differentiableAt.differentiableWithinAt
  -- Bound on `‖h (z, k, k')‖ ≤ C_A * M_φ`
  have hh_bd : ∀ z ∈ Metric.ball ((2 * S.m : ℝ) : ℂ) r', ∀ k k' : CVec2,
      cnorm2 k < r_k → cnorm2 k' < r_k → ‖h (z, k, k')‖ ≤ C_A * M_φ := by
    intro z hz k k' hk hk'
    have hk_mid : cnorm2 k ≤ r_mid := hk.le.trans (by dsimp only [r_mid]; linarith [hr_k_le_rc3])
    have hk'_mid : cnorm2 k' ≤ r_mid := hk'.le.trans (by dsimp only [r_mid]; linarith [hr_k_le_rc3])
    have hdom_sum : Summable (fun α : ℕ × ℕ × ℕ × ℕ => (2 * M_φ * C₀) * (1 / 2 : ℝ) ^ multiDeg α) :=
      (summable_multi_geom (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left _
    have hterm_le : ∀ α : ℕ × ℕ × ℕ × ℕ,
        ‖mono4 α (k, k') * cTot α z‖ ≤ (2 * M_φ * C₀) * (1 / 2 : ℝ) ^ multiDeg α := fun α => by
      rw [norm_mul]
      calc ‖mono4 α (k, k')‖ * ‖cTot α z‖
          ≤ r_mid ^ multiDeg α * (2 * M_φ * C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ))) :=
            mul_le_mul (norm_mono4_le hr_mid_pos.le α hk_mid hk'_mid) ((hcTot_props α).2.1 z hz)
              (norm_nonneg _) (pow_nonneg hr_mid_pos.le _)
        _ = (2 * M_φ * C₀) * (1 / 2 : ℝ) ^ multiDeg α := by
            rw [Real.rpow_neg hr_c.le, Real.rpow_natCast]
            dsimp only [r_mid]; rw [div_pow, one_div, inv_pow]; field_simp [hr_c.ne']
    have hs : Summable (fun α => ‖mono4 α (k, k') * cTot α z‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hdom_sum
    calc ‖h (z, k, k')‖
        ≤ ∑' α, ‖mono4 α (k, k') * cTot α z‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' α, (2 * M_φ * C₀) * (1 / 2 : ℝ) ^ multiDeg α := hs.tsum_le_tsum hterm_le hdom_sum
      _ = (2 * M_φ * C₀) * 16 := by rw [tsum_mul_left, tsum_multi_geom_half]
      _ = C_A * M_φ := by dsimp only [C_A]; ring
  -- Representation `S.ATest z φ k k' = h (z, k, k') + ∫ φ q.2 * ρ₀ q k k' / (q.1 - z) ∂μ_S`
  refine ⟨h, hh_holo, hh_bd, fun z hz k k' hk hk' => ?_⟩
  have hz_s : z ∈ slitDisk (2 * S.m) r_s :=
    ⟨Metric.ball_subset_ball (by dsimp only [r']; linarith) hz.1, hz.2⟩
  have hk_rc : cnorm2 k < r_c := lt_of_lt_of_le hk hr_k_lt_rc.le
  have hk'_rc : cnorm2 k' < r_c := lt_of_lt_of_le hk' hr_k_lt_rc.le
  have hsum_eq := hATest_sum z hz_s k k' hk_rc hk'_rc φ M_φ hMφ hφ_meas hφ_bd hφ_supp_rP
  -- Gap `ε > 0` between `z` and `[2m, ∞)` on `slitDisk`
  have hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 2 * S.m ≤ t → ε ≤ ‖(t : ℂ) - z‖ := by
    by_cases him : z.im ≠ 0
    · refine ⟨|z.im|, abs_pos.mpr him, fun t _ => ?_⟩
      have h1 : |((t : ℂ) - z).im| = |z.im| := by simp
      rw [← h1]; exact Complex.abs_im_le_norm _
    · push Not at him
      have hre : z.re < 2 * S.m := by
        by_contra hge; push Not at hge; exact hz.2 ⟨him, hge⟩
      refine ⟨2 * S.m - z.re, by linarith, fun t ht => ?_⟩
      have h1 : 2 * S.m - z.re ≤ |((t : ℂ) - z).re| := by
        simp only [Complex.sub_re, Complex.ofReal_re]
        exact le_trans (by linarith) (le_abs_self _)
      exact h1.trans (Complex.abs_re_le_norm _)
  obtain ⟨ε, hε, hgap_t⟩ := hgap
  have hk_mid : cnorm2 k ≤ r_mid := hk.le.trans (by dsimp only [r_mid]; linarith [hr_k_le_rc3])
  have hk'_mid : cnorm2 k' ≤ r_mid := hk'.le.trans (by dsimp only [r_mid]; linarith [hr_k_le_rc3])
  -- Each integral in `hATest_sum` agrees with the restricted `ball2 rP_max` integral since `φ = 0` outside!
  have hR_eq : ∀ α, (∫ P : Vec2, φ P * R_α α z P ∂S.μ_R) = cR α z := fun α => by
    dsimp only [cR]
    rw [← integral_indicator hball_meas]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    by_cases hP : P ∈ ball2 rP_max
    · rw [Set.indicator_of_mem hP]
    · rw [Set.indicator_of_notMem hP]; dsimp only; rw [hφ_supp_rP P hP, zero_mul]
  have hS_eq : ∀ α, (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), φ q.2 * R_Sα α z q ∂S.μ_S) = cS α z := fun α => by
    dsimp only [cS, SP]
    rw [← integral_indicator (measurableSet_Icc.prod MeasurableSet.univ), ← integral_indicator hSP_meas]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ SP
    · rw [Set.indicator_of_mem (show q ∈ Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2) from ⟨hq.1, Set.mem_univ _⟩),
        Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq]
      by_cases hq1 : q ∈ Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)
      · rw [Set.indicator_of_mem hq1]
        have hnotP : ¬ norm2 q.2 < rP_max := fun hP => hq ⟨hq1.1, hP⟩
        rw [hφ_supp_rP q.2 hnotP, zero_mul]
      · rw [Set.indicator_of_notMem hq1]
  have hν_eq : ∀ α, (∫ q in S₁, φ q.2 * ν_α α q / ((q.1 : ℂ) - z) ∂S.μ_S) =
      ∫ q in S₁P, φ q.2 * ν_α α q / ((q.1 : ℂ) - z) ∂S.μ_S := fun α => by
    rw [← integral_indicator hS₁_meas, ← integral_indicator hS₁P_meas]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ S₁P
    · rw [Set.indicator_of_mem (show q ∈ S₁ from ⟨hq.1, Set.mem_univ _⟩), Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq]
      by_cases hq1 : q ∈ S₁
      · rw [Set.indicator_of_mem hq1]
        have hnotP : ¬ norm2 q.2 < rP_max := fun hP => hq ⟨hq1.1, hP⟩
        rw [hφ_supp_rP q.2 hnotP, zero_mul, zero_div]
      · rw [Set.indicator_of_notMem hq1]
  -- Summability of the regular and singular series
  have hsum_reg : Summable (fun α : ℕ × ℕ × ℕ × ℕ => mono4 α (k, k') * cTot α z) := by
    refine Summable.of_norm_bounded
      ((summable_multi_geom (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (2 * M_φ * C₀)) fun α => ?_
    rw [norm_mul]
    calc ‖mono4 α (k, k')‖ * ‖cTot α z‖
        ≤ r_mid ^ multiDeg α * (2 * M_φ * C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ))) :=
          mul_le_mul (norm_mono4_le hr_mid_pos.le α hk_mid hk'_mid) ((hcTot_props α).2.1 z hz.1)
            (norm_nonneg _) (pow_nonneg hr_mid_pos.le _)
      _ = 2 * M_φ * C₀ * (1 / 2 : ℝ) ^ multiDeg α := by
          rw [Real.rpow_neg hr_c.le, Real.rpow_natCast]
          dsimp only [r_mid]; rw [div_pow, one_div, inv_pow]; field_simp [hr_c.ne']
  have hterm_ν_int : ∀ α : ℕ × ℕ × ℕ × ℕ,
      IntegrableOn (fun q : ℝ × Vec2 => mono4 α (k, k') * (φ q.2 * ν_α α q / ((q.1 : ℂ) - z))) S₁P S.μ_S ∧
      ∫ q in S₁P, ‖mono4 α (k, k') * (φ q.2 * ν_α α q / ((q.1 : ℂ) - z))‖ ∂S.μ_S ≤
        (M_φ / ε * C₀) * (1 / 2 : ℝ) ^ multiDeg α := by
    intro α
    obtain ⟨hi, hbd⟩ := hνα_int α
    have hcoeff_meas : Measurable (fun q : ℝ × Vec2 => mono4 α (k, k') * (φ q.2 / ((q.1 : ℂ) - z))) :=
      measurable_const.mul ((hφ_meas.comp measurable_snd).div
        ((Complex.continuous_ofReal.measurable.comp measurable_fst).sub measurable_const))
    have hcoeff_bd : ∀ᵐ q ∂(S.μ_S.restrict S₁P),
        ‖mono4 α (k, k') * (φ q.2 / ((q.1 : ℂ) - z))‖ ≤ r_mid ^ multiDeg α * (M_φ / ε) := by
      filter_upwards [ae_restrict_mem hS₁P_meas] with q hq
      rw [norm_mul, norm_div]
      exact mul_le_mul (norm_mono4_le hr_mid_pos.le α hk_mid hk'_mid)
        (div_le_div₀ hMφ (hφ_bd q.2) hε (hgap_t q.1 hq.1.1)) (div_nonneg (norm_nonneg _) (norm_nonneg _))
        (pow_nonneg hr_mid_pos.le _)
    have hint1 : IntegrableOn (fun q : ℝ × Vec2 =>
        (mono4 α (k, k') * (φ q.2 / ((q.1 : ℂ) - z))) * ν_α α q) S₁P S.μ_S :=
      hi.bdd_mul hcoeff_meas.aestronglyMeasurable hcoeff_bd
    have hint : IntegrableOn (fun q : ℝ × Vec2 =>
        mono4 α (k, k') * (φ q.2 * ν_α α q / ((q.1 : ℂ) - z))) S₁P S.μ_S :=
      hint1.congr (Eventually.of_forall fun q => by dsimp only; ring)
    refine ⟨hint, ?_⟩
    calc ∫ q in S₁P, ‖mono4 α (k, k') * (φ q.2 * ν_α α q / ((q.1 : ℂ) - z))‖ ∂S.μ_S
        ≤ ∫ q in S₁P, (r_mid ^ multiDeg α * (M_φ / ε)) * ‖ν_α α q‖ ∂S.μ_S := by
          refine setIntegral_mono_ae_restrict hint.norm (hi.norm.const_mul _) ?_
          filter_upwards [ae_restrict_mem hS₁P_meas] with q hq
          rw [show mono4 α (k, k') * (φ q.2 * ν_α α q / ((q.1 : ℂ) - z)) =
              (mono4 α (k, k') * (φ q.2 / ((q.1 : ℂ) - z))) * ν_α α q by ring,
            norm_mul, norm_mul, norm_div]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (norm_mono4_le hr_mid_pos.le α hk_mid hk'_mid)
              (div_le_div₀ hMφ (hφ_bd q.2) hε (hgap_t q.1 hq.1.1))
              (div_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg hr_mid_pos.le _))
            (norm_nonneg _)
      _ = (r_mid ^ multiDeg α * (M_φ / ε)) * ∫ q in S₁P, ‖ν_α α q‖ ∂S.μ_S := integral_const_mul _ _
      _ ≤ (r_mid ^ multiDeg α * (M_φ / ε)) * (C₀ * r_c ^ (-((multiDeg α : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (M_φ / ε * C₀) * (1 / 2 : ℝ) ^ multiDeg α := by
          rw [Real.rpow_neg hr_c.le, Real.rpow_natCast]
          dsimp only [r_mid]; rw [div_pow, one_div, inv_pow]; field_simp [hr_c.ne']
  have hsum_sing : Summable (fun α : ℕ × ℕ × ℕ × ℕ =>
      mono4 α (k, k') * ∫ q in S₁P, φ q.2 * ν_α α q / ((q.1 : ℂ) - z) ∂S.μ_S) := by
    refine Summable.of_norm_bounded
      ((summable_multi_geom (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (M_φ / ε * C₀)) fun α => ?_
    rw [← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (hterm_ν_int α).2
  -- Interchange `∑'` and `∫_{S₁P}` via `integral_tsum_of_summable_integral_norm`!
  have htsum_int : (∑' α : ℕ × ℕ × ℕ × ℕ,
      mono4 α (k, k') * ∫ q in S₁P, φ q.2 * ν_α α q / ((q.1 : ℂ) - z) ∂S.μ_S) =
      ∫ q in S₁, φ q.2 * ρ₀ q k k' / ((q.1 : ℂ) - z) ∂S.μ_S := by
    have hpull : ∀ α, mono4 α (k, k') * ∫ q in S₁P, φ q.2 * ν_α α q / ((q.1 : ℂ) - z) ∂S.μ_S =
        ∫ q in S₁P, mono4 α (k, k') * (φ q.2 * ν_α α q / ((q.1 : ℂ) - z)) ∂S.μ_S :=
      fun α => (integral_const_mul _ _).symm
    simp_rw [hpull]
    have hswap_tsum := integral_tsum_of_summable_integral_norm (μ := S.μ_S.restrict S₁P)
      (F := fun α (q : ℝ × Vec2) => mono4 α (k, k') * (φ q.2 * ν_α α q / ((q.1 : ℂ) - z)))
      (fun α => (hterm_ν_int α).1)
      (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun α => (hterm_ν_int α).2)
        ((summable_multi_geom (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left _))
    rw [hswap_tsum]
    have hS₁_eq_S₁P : (∫ q in S₁, φ q.2 * ρ₀ q k k' / ((q.1 : ℂ) - z) ∂S.μ_S) =
        ∫ q in S₁P, φ q.2 * ρ₀ q k k' / ((q.1 : ℂ) - z) ∂S.μ_S := by
      rw [← integral_indicator hS₁_meas, ← integral_indicator hS₁P_meas]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      by_cases hq : q ∈ S₁P
      · rw [Set.indicator_of_mem (show q ∈ S₁ from ⟨hq.1, Set.mem_univ _⟩), Set.indicator_of_mem hq]
      · rw [Set.indicator_of_notMem hq]
        by_cases hq1 : q ∈ S₁
        · rw [Set.indicator_of_mem hq1]
          have hnot : q ∉ goodQ := fun hg => hq ⟨hq1.1, hg.1⟩
          simp [ρ₀, hnot]
        · rw [Set.indicator_of_notMem hq1]
    rw [hS₁_eq_S₁P]
    refine integral_congr_ae (hae_goodQ.mono fun q hq => ?_)
    simp only [ρ₀, hq, ↓reduceIte]
    have hs : Summable (fun α => mono4 α (k, k') * ν_α α q) :=
      Summable.of_norm_bounded hq.2 fun α => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_mono4_le hr_mid_pos.le α hk_mid hk'_mid) (norm_nonneg _)
    have hmul : (∑' α, mono4 α (k, k') * (φ q.2 * ν_α α q / ((q.1 : ℂ) - z))) =
        (φ q.2 / ((q.1 : ℂ) - z)) * ∑' α, mono4 α (k, k') * ν_α α q := by
      rw [← tsum_mul_left]
      exact tsum_congr fun α => by ring
    rw [hmul]; ring
  -- Combine `hsum_eq` + `tsum_add` + `htsum_int`
  change lszDoubleATest S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J z φ k k' = _
  rw [hsum_eq]
  have hsplit : (∑' α : ℕ × ℕ × ℕ × ℕ,
      k.1 ^ α.1 * k.2 ^ α.2.1 * k'.1 ^ α.2.2.1 * k'.2 ^ α.2.2.2 *
        ((∫ P : Vec2, φ P * R_α α z P ∂S.μ_R) +
         (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), φ q.2 * R_Sα α z q ∂S.μ_S) +
         (∫ q in S₁, φ q.2 * ν_α α q / ((q.1 : ℂ) - z) ∂S.μ_S))) =
      (∑' α : ℕ × ℕ × ℕ × ℕ,
        (mono4 α (k, k') * cTot α z +
          mono4 α (k, k') * ∫ q in S₁P, φ q.2 * ν_α α q / ((q.1 : ℂ) - z) ∂S.μ_S)) := by
    refine tsum_congr fun α => ?_
    rw [hR_eq α, hS_eq α, hν_eq α]
    dsimp only [mono4, cTot]; ring
  rw [hsplit, hsum_reg.tsum_add hsum_sing, htsum_int]

end
end IsingNontrivialScattering.Proofs
