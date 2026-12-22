-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec6JointAnalytic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Sections 6.1 & 6.4: Subthreshold Tested Polydisk Agreement (`ATested χ = ∫ χ ADensitySub`) -/

/-- Geometric series over four-fold multi-indices. -/
private lemma summable_geometric_multiIndex4 (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun α : ℕ × ℕ × ℕ × ℕ => q ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2)) := by
  have hg : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq0 hq1
  have hg0 : 0 ≤ (fun n : ℕ => q ^ n) := fun n => pow_nonneg hq0 n
  have hg2 : Summable (fun x : ℕ × ℕ => q ^ x.1 * q ^ x.2) := hg.mul_of_nonneg hg hg0 hg0
  have hg20 : 0 ≤ (fun x : ℕ × ℕ => q ^ x.1 * q ^ x.2) :=
    fun x => mul_nonneg (hg0 x.1) (hg0 x.2)
  have hg3 : Summable (fun x : ℕ × ℕ × ℕ => q ^ x.1 * (q ^ x.2.1 * q ^ x.2.2)) :=
    hg.mul_of_nonneg hg2 hg0 hg20
  have hg30 : 0 ≤ (fun x : ℕ × ℕ × ℕ => q ^ x.1 * (q ^ x.2.1 * q ^ x.2.2)) :=
    fun x => mul_nonneg (hg0 x.1) (hg20 x.2)
  refine (hg.mul_of_nonneg hg3 hg0 hg30).congr fun α => ?_
  simp only [pow_add]
  ring

private lemma norm_fst_le_cnorm2 (k : CVec2) : ‖k.1‖ ≤ cnorm2 k := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← Complex.normSq_eq_norm_sq]
  exact le_add_of_nonneg_right (Complex.normSq_nonneg _)

private lemma norm_snd_le_cnorm2 (k : CVec2) : ‖k.2‖ ≤ cnorm2 k := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← Complex.normSq_eq_norm_sq]
  exact le_add_of_nonneg_left (Complex.normSq_nonneg _)

/-- Cauchy estimate for one polydisk Taylor term at a point of the ball of radius `r₁ < r₀`. -/
private lemma norm_polydisk_term_le (r₀ r₁ C : ℝ) (hr₁ : 0 < r₁) (hr₀ : 0 < r₀)
    (k : CVec2) (hk : cnorm2 k ≤ r₁) (a b c e : ℕ) (d : ℂ)
    (hd : ‖d‖ ≤ C * r₀ ^ (-((a + b + c + e : ℕ) : ℝ))) :
    ‖k.1 ^ a * k.2 ^ b * k.1 ^ c * k.2 ^ e * d‖ ≤ C * (r₁ / r₀) ^ (a + b + c + e) := by
  have h1 : ‖k.1‖ ≤ r₁ := (norm_fst_le_cnorm2 k).trans hk
  have h2 : ‖k.2‖ ≤ r₁ := (norm_snd_le_cnorm2 k).trans hk
  have hpow : ‖k.1 ^ a * k.2 ^ b * k.1 ^ c * k.2 ^ e‖ ≤ r₁ ^ (a + b + c + e) := by
    simp only [norm_mul, norm_pow, pow_add]
    gcongr
  have hd' : ‖d‖ ≤ C * (r₀ ^ (a + b + c + e))⁻¹ := by
    rwa [Real.rpow_neg hr₀.le, Real.rpow_natCast] at hd
  calc ‖k.1 ^ a * k.2 ^ b * k.1 ^ c * k.2 ^ e * d‖
      = ‖k.1 ^ a * k.2 ^ b * k.1 ^ c * k.2 ^ e‖ * ‖d‖ := norm_mul _ _
    _ ≤ r₁ ^ (a + b + c + e) * (C * (r₀ ^ (a + b + c + e))⁻¹) :=
        mul_le_mul hpow hd' (norm_nonneg _) (pow_nonneg hr₁.le _)
    _ = C * (r₁ / r₀) ^ (a + b + c + e) := by
        rw [div_pow, div_eq_mul_inv]
        ring

/-- Section 6.1 + Section 6.4 tested subthreshold agreement:
for real `0 < z < 2m` with `2m - z < r₀`, if `ATested χ (z : ℂ) (θ : ℂ) (θ : ℂ)` is given by
substituting `k(P) = boostKSub m z P e` into the polydisk Taylor series
`∑' α, ∫ P, (χ P : ℂ) * (k P)^α * d_α(P)` where the summed density equals
`ADensitySub P = ∑' α, (k P)^α * d_α(P)` with geometric domination on `ball2 rP_sub`, then for
EVERY `χ ∈ C^∞_c(ball2 rP_sub)`,
  `ATested χ = ∫ P : Vec2, (χ P : ℂ) * ADensitySub P`!
Combined with `Sec6JointAnalytic.sec6_subthreshold_euclidean_density_continuous`, this bridges
the polydisk definition of `ATested` to the continuous Euclidean subthreshold density. -/
theorem sec6_subthreshold_polydisk_tested_eq_density
    (rP_sub r₀ r₁ C : ℝ) (hrP : 0 < rP_sub) (hr₁ : 0 < r₁) (hr₁_lt : r₁ < r₀) (hC : 0 ≤ C)
    (k : Vec2 → CVec2)
    (hk_meas : Measurable (fun P => (k P).1) ∧ Measurable (fun P => (k P).2))
    (hk_bd : ∀ P ∈ ball2 rP_sub, cnorm2 (k P) ≤ r₁)
    (d : (ℕ × ℕ × ℕ × ℕ) → Vec2 → ℂ)
    (hd_meas : ∀ α, AEStronglyMeasurable (d α) volume)
    (hd_bd : ∀ α, ∀ P ∈ ball2 rP_sub,
      ‖d α P‖ ≤ C * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) :
    let term : (ℕ × ℕ × ℕ × ℕ) → Vec2 → ℂ := fun α P =>
      (k P).1 ^ α.1 * (k P).2 ^ α.2.1 * (k P).1 ^ α.2.2.1 * (k P).2 ^ α.2.2.2 * d α P
    let ADensitySub : Vec2 → ℂ := fun P => ∑' α, term α P
    ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP_sub →
      (∑' α : ℕ × ℕ × ℕ × ℕ, ∫ P : Vec2, (χ P : ℂ) * term α P) =
      ∫ P : Vec2, (χ P : ℂ) * ADensitySub P := by
  intro term ADensitySub χ hχ hχc hχs
  -- The positivity of `rP_sub` and `C` is recorded in the statement but not needed below.
  have _ := hrP
  have _ := hC
  have hr₀ : 0 < r₀ := hr₁.trans hr₁_lt
  have hq0 : 0 ≤ r₁ / r₀ := (div_pos hr₁ hr₀).le
  have hq1 : r₁ / r₀ < 1 := (div_lt_one hr₀).2 hr₁_lt
  have hχC : Continuous (fun P : Vec2 => (χ P : ℂ)) :=
    Complex.continuous_ofReal.comp hχ.continuous
  have hχi : Integrable (fun P : Vec2 => (χ P : ℂ)) :=
    hχC.integrable_of_hasCompactSupport (hχc.comp_left Complex.ofReal_zero)
  -- Pointwise domination, valid at every `P` because `χ` vanishes outside `ball2 rP_sub`.
  have hbd : ∀ (α : ℕ × ℕ × ℕ × ℕ) (P : Vec2), ‖(χ P : ℂ) * term α P‖ ≤
      ‖(χ P : ℂ)‖ * (C * (r₁ / r₀) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2)) := by
    intro α P
    rw [norm_mul]
    by_cases hP : P ∈ ball2 rP_sub
    · exact mul_le_mul_of_nonneg_left
        (norm_polydisk_term_le r₀ r₁ C hr₁ hr₀ (k P) (hk_bd P hP) _ _ _ _ _ (hd_bd α P hP))
        (norm_nonneg _)
    · have hzero : χ P = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hP (hχs hmem)
      simp [hzero]
  have hmeas : ∀ α, AEStronglyMeasurable (fun P : Vec2 => (χ P : ℂ) * term α P) volume := by
    intro α
    have hpoly : Measurable (fun P : Vec2 =>
        (k P).1 ^ α.1 * (k P).2 ^ α.2.1 * (k P).1 ^ α.2.2.1 * (k P).2 ^ α.2.2.2) :=
      (((hk_meas.1.pow_const _).mul (hk_meas.2.pow_const _)).mul
        (hk_meas.1.pow_const _)).mul (hk_meas.2.pow_const _)
    exact hχC.aestronglyMeasurable.mul (hpoly.aestronglyMeasurable.mul (hd_meas α))
  have hint : ∀ α, Integrable (fun P : Vec2 => (χ P : ℂ) * term α P) volume := fun α =>
    (hχi.norm.mul_const _).mono' (hmeas α) (Eventually.of_forall (hbd α))
  have hsum : Summable (fun α => ∫ P : Vec2, ‖(χ P : ℂ) * term α P‖) := by
    refine Summable.of_nonneg_of_le (fun α => integral_nonneg fun P => norm_nonneg _)
      (fun α => ?_)
      (((summable_geometric_multiIndex4 (r₁ / r₀) hq0 hq1).mul_left C).mul_left
        (∫ P : Vec2, ‖(χ P : ℂ)‖))
    rw [← integral_mul_const]
    exact integral_mono (hint α).norm (hχi.norm.mul_const _) (hbd α)
  rw [integral_tsum_of_summable_integral_norm hint hsum]
  exact integral_congr_ae (Eventually.of_forall fun P => tsum_mul_left)

/-- Squared length of the on-shell subthreshold boost: the radial factor grows by at most
`|P|² / 4` and the directional factor by at most `(1 + 2 |P|² / z²)²`. -/
private lemma cnorm2_boostKSub_sq_le (m z : ℝ) (P e : Vec2) (hm : 0 < m) (hz0 : 0 < z)
    (hz2m : z < 2 * m) (hP : normSq2 P ≤ z ^ 2 / 4) (he : onUnitCircle e) :
    cnorm2 (boostKSub m z P e) ^ 2 ≤
      (m ^ 2 - z ^ 2 / 4 + normSq2 P / 4) * (1 + 2 * normSq2 P / z ^ 2) ^ 2 := by
  have hp0 : 0 ≤ normSq2 P := by
    unfold normSq2 dot2
    nlinarith [mul_self_nonneg P.1, mul_self_nonneg P.2]
  have hz2 : 0 < z ^ 2 := pow_pos hz0 2
  have hw2 : Real.sqrt (z ^ 2 - normSq2 P) ^ 2 = z ^ 2 - normSq2 P :=
    Real.sq_sqrt (by linarith)
  have hκ0 : 0 ≤ m ^ 2 - z ^ 2 / 4 + normSq2 P / 4 := by nlinarith
  have hκ2 : Real.sqrt (m ^ 2 - Real.sqrt (z ^ 2 - normSq2 P) ^ 2 / 4) ^ 2 =
      m ^ 2 - z ^ 2 / 4 + normSq2 P / 4 := by
    rw [hw2, Real.sq_sqrt (by linarith)]
    ring
  have hw0 : 0 ≤ Real.sqrt (z ^ 2 - normSq2 P) := Real.sqrt_nonneg _
  have hEq : cnorm2 (boostKSub m z P e) ^ 2 =
      Real.sqrt (m ^ 2 - Real.sqrt (z ^ 2 - normSq2 P) ^ 2 / 4) ^ 2 *
        ((e.1 + dot2 P e / (Real.sqrt (z ^ 2 - normSq2 P) *
            (z + Real.sqrt (z ^ 2 - normSq2 P))) * P.1) ^ 2 +
          (e.2 + dot2 P e / (Real.sqrt (z ^ 2 - normSq2 P) *
            (z + Real.sqrt (z ^ 2 - normSq2 P))) * P.2) ^ 2) := by
    unfold cnorm2 boostKSub
    rw [Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]
    simp only [Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal]
    ring
  rw [hEq, hκ2]
  refine mul_le_mul_of_nonneg_left ?_ hκ0
  generalize Real.sqrt (z ^ 2 - normSq2 P) = w at hw2 hw0
  have hD : z ^ 2 / 2 ≤ w * (z + w) := by nlinarith [mul_nonneg hw0 hz0.le]
  have hD0 : 0 < w * (z + w) := by linarith
  -- Cauchy–Schwarz for the unit direction `e`.
  have he' : e.1 * e.1 + e.2 * e.2 = 1 := he
  have hCS : dot2 P e ^ 2 ≤ normSq2 P := by
    have hid : normSq2 P * (e.1 * e.1 + e.2 * e.2) - dot2 P e ^ 2 =
        (P.1 * e.2 - P.2 * e.1) ^ 2 := by
      unfold normSq2 dot2
      ring
    rw [he', mul_one] at hid
    linarith [sq_nonneg (P.1 * e.2 - P.2 * e.1)]
  have hexp : (e.1 + dot2 P e / (w * (z + w)) * P.1) ^ 2 +
      (e.2 + dot2 P e / (w * (z + w)) * P.2) ^ 2 =
      1 + 2 * (dot2 P e ^ 2 / (w * (z + w))) +
        dot2 P e ^ 2 / (w * (z + w)) * (normSq2 P / (w * (z + w))) := by
    have h1 : (e.1 + dot2 P e / (w * (z + w)) * P.1) ^ 2 +
        (e.2 + dot2 P e / (w * (z + w)) * P.2) ^ 2 =
        (e.1 * e.1 + e.2 * e.2) + 2 * (dot2 P e / (w * (z + w))) * (P.1 * e.1 + P.2 * e.2) +
          (dot2 P e / (w * (z + w))) ^ 2 * (P.1 * P.1 + P.2 * P.2) := by ring
    rw [h1, he', show P.1 * e.1 + P.2 * e.2 = dot2 P e from rfl,
      show P.1 * P.1 + P.2 * P.2 = normSq2 P from rfl]
    ring
  have hx0 : 0 ≤ dot2 P e ^ 2 / (w * (z + w)) := div_nonneg (sq_nonneg _) hD0.le
  have hy0 : 0 ≤ normSq2 P / (w * (z + w)) := div_nonneg hp0 hD0.le
  have hxy : dot2 P e ^ 2 / (w * (z + w)) ≤ normSq2 P / (w * (z + w)) :=
    div_le_div_of_nonneg_right hCS hD0.le
  have hyz : normSq2 P / (w * (z + w)) ≤ 2 * normSq2 P / z ^ 2 := by
    rw [div_le_div_iff₀ hD0 hz2]
    nlinarith [mul_le_mul_of_nonneg_left hD hp0]
  rw [hexp]
  calc 1 + 2 * (dot2 P e ^ 2 / (w * (z + w))) +
        dot2 P e ^ 2 / (w * (z + w)) * (normSq2 P / (w * (z + w)))
      ≤ (1 + normSq2 P / (w * (z + w))) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hxy hy0]
    _ ≤ (1 + 2 * normSq2 P / z ^ 2) ^ 2 := by gcongr

/-- Subthreshold boost bound near `P = 0`: for `0 < z < 2m` with `subthresholdKappa m z < r₀`
(i.e. `2m - z` small enough that `√(m² - z²/4) < r₀`), there exists `rP_sub > 0` such that
`cnorm2 (boostKSub m z P e) ≤ (subthresholdKappa m z + r₀) / 2 < r₀` for all `P ∈ ball2 rP_sub`
and all unit vectors `e` (`onUnitCircle e`). -/
theorem sec6_boostKSub_in_polydisk_near_zero
    (m z r₀ : ℝ) (hm : 0 < m) (hz0 : 0 < z) (hz2m : z < 2 * m)
    (hkappa : subthresholdKappa m z < r₀) :
    ∃ rP_sub r₁ : ℝ, 0 < rP_sub ∧ rP_sub ≤ z / 2 ∧ 0 < r₁ ∧ r₁ < r₀ ∧
      ∀ (P : Vec2) (e : Vec2), P ∈ ball2 rP_sub → onUnitCircle e →
        cnorm2 (boostKSub m z P e) ≤ r₁ := by
  have hκ0 : 0 ≤ subthresholdKappa m z := Real.sqrt_nonneg _
  have hκ2 : subthresholdKappa m z ^ 2 = m ^ 2 - z ^ 2 / 4 :=
    Real.sq_sqrt (by nlinarith)
  have hr₁ : 0 < (subthresholdKappa m z + r₀) / 2 := by linarith
  -- The explicit bound tends to `κ²` as `|P|² → 0`.
  have hcont : Continuous (fun p : ℝ =>
      (m ^ 2 - z ^ 2 / 4 + p / 4) * (1 + 2 * p / z ^ 2) ^ 2) := by fun_prop
  have hlt : (m ^ 2 - z ^ 2 / 4 + (0 : ℝ) / 4) * (1 + 2 * 0 / z ^ 2) ^ 2 <
      ((subthresholdKappa m z + r₀) / 2) ^ 2 := by
    have hsimp : (m ^ 2 - z ^ 2 / 4 + (0 : ℝ) / 4) * (1 + 2 * 0 / z ^ 2) ^ 2 =
        subthresholdKappa m z ^ 2 := by
      rw [hκ2]
      simp
    rw [hsimp]
    exact pow_lt_pow_left₀ (by linarith) hκ0 two_ne_zero
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hcont.continuousAt.eventually_lt continuousAt_const hlt)
  have hrP : 0 < min (z / 2) (min 1 ε) := lt_min (by linarith) (lt_min one_pos hε)
  refine ⟨min (z / 2) (min 1 ε), (subthresholdKappa m z + r₀) / 2, hrP, min_le_left _ _, hr₁,
    by linarith, fun P e hP he => ?_⟩
  have hp0 : 0 ≤ normSq2 P := add_nonneg (mul_self_nonneg P.1) (mul_self_nonneg P.2)
  have hn0 : 0 ≤ norm2 P := Real.sqrt_nonneg _
  have hnsq : norm2 P ^ 2 = normSq2 P := Real.sq_sqrt hp0
  have hnlt : norm2 P < min (z / 2) (min 1 ε) := hP
  have hnz : norm2 P < z / 2 := hnlt.trans_le (min_le_left _ _)
  have hn1 : norm2 P < 1 := hnlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hnε : norm2 P < ε := hnlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpz : normSq2 P ≤ z ^ 2 / 4 := by
    rw [← hnsq]
    nlinarith
  have hpε : normSq2 P < ε := by
    rw [← hnsq]
    nlinarith
  have hdist : dist (normSq2 P) 0 < ε := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hp0]
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) hr₁.le).1
    ((cnorm2_boostKSub_sq_le m z P e hm hz0 hz2m hpz he).trans (hball hdist).le)

end
end IsingNontrivialScattering
