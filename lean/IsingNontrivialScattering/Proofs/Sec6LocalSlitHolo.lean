-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.Complex.Basic
import IsingNontrivialScattering.Proofs.Sec6Continuation
import IsingNontrivialScattering.Proofs.Sec6JointAnalytic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Section 6.4: Locally Uniform Slit-Disk Holomorphy for Polydisk Cauchy Expansions -/

/-- Each component of a complex pair is bounded by its Euclidean norm. -/
private lemma norm_components_le_cnorm2 (k : CVec2) : ‖k.1‖ ≤ cnorm2 k ∧ ‖k.2‖ ≤ cnorm2 k := by
  unfold cnorm2
  constructor <;> refine Real.le_sqrt_of_sq_le ?_ <;> rw [Complex.sq_norm]
  · linarith [Complex.normSq_nonneg k.2]
  · linarith [Complex.normSq_nonneg k.1]

/-- The geometric series `∑ x ^ |α|` over multi-indices `α ∈ ℕ⁴` converges for `0 ≤ x < 1`. -/
private lemma summable_geometric_multiIndex {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    Summable (fun α : ℕ × ℕ × ℕ × ℕ => x ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2)) := by
  have hg : Summable (fun n : ℕ => x ^ n) := summable_geometric_of_lt_one hx₀ hx₁
  have hg₀ : 0 ≤ fun n : ℕ => x ^ n := fun n => pow_nonneg hx₀ n
  have h₂ : Summable (fun p : ℕ × ℕ => x ^ p.1 * x ^ p.2) := hg.mul_of_nonneg hg hg₀ hg₀
  have h₂₀ : 0 ≤ fun p : ℕ × ℕ => x ^ p.1 * x ^ p.2 := fun p => mul_nonneg (hg₀ _) (hg₀ _)
  have h₃ : Summable (fun p : ℕ × ℕ × ℕ => x ^ p.1 * (x ^ p.2.1 * x ^ p.2.2)) :=
    hg.mul_of_nonneg h₂ hg₀ h₂₀
  have h₃₀ : 0 ≤ fun p : ℕ × ℕ × ℕ => x ^ p.1 * (x ^ p.2.1 * x ^ p.2.2) :=
    fun p => mul_nonneg (hg₀ _) (h₂₀ p.2)
  refine (hg.mul_of_nonneg h₃ hg₀ h₃₀).congr fun α => ?_
  simp only [pow_add, mul_assoc]

/-- A coefficient bounded by `C * r₀ ^ (-|α|)` times a monomial in entries of size at most `r₁`
is bounded by `C * (r₁ / r₀) ^ |α|`. -/
private lemma norm_polydisk_term_le {C r₀ r₁ : ℝ} (hC : 0 ≤ C) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    {a : ℂ} {k k' : CVec2} (hk : cnorm2 k ≤ r₁) (hk' : cnorm2 k' ≤ r₁) (α : ℕ × ℕ × ℕ × ℕ)
    (ha : ‖a‖ ≤ C * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) :
    ‖a * k.1 ^ α.1 * k.2 ^ α.2.1 * k'.1 ^ α.2.2.1 * k'.2 ^ α.2.2.2‖ ≤
      C * (r₁ / r₀) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) := by
  have hpow : ∀ (w : ℂ) (n : ℕ), ‖w‖ ≤ r₁ → ‖w‖ ^ n ≤ r₁ ^ n :=
    fun w n hw => pow_le_pow_left₀ (norm_nonneg w) hw n
  have hk₁ := hpow k.1 α.1 ((norm_components_le_cnorm2 k).1.trans hk)
  have hk₂ := hpow k.2 α.2.1 ((norm_components_le_cnorm2 k).2.trans hk)
  have hk₃ := hpow k'.1 α.2.2.1 ((norm_components_le_cnorm2 k').1.trans hk')
  have hk₄ := hpow k'.2 α.2.2.2 ((norm_components_le_cnorm2 k').2.trans hk')
  rw [Real.rpow_neg hr₀.le, Real.rpow_natCast] at ha
  simp only [norm_mul, norm_pow]
  calc ‖a‖ * ‖k.1‖ ^ α.1 * ‖k.2‖ ^ α.2.1 * ‖k'.1‖ ^ α.2.2.1 * ‖k'.2‖ ^ α.2.2.2
      ≤ C * (r₀ ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2))⁻¹ * r₁ ^ α.1 * r₁ ^ α.2.1 *
          r₁ ^ α.2.2.1 * r₁ ^ α.2.2.2 := by gcongr
    _ = C * (r₁ / r₀) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) := by
        rw [div_pow, div_eq_mul_inv, pow_add r₁, pow_add r₁, pow_add r₁]; ring

/-- A point of the slit disk has positive distance from the whole excluded ray `[a, ∞)`. -/
private lemma exists_dist_ray_of_mem_slitDisk {a r : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ slitDisk a r) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, a ≤ x → d ≤ ‖(x : ℂ) - z₀‖ := by
  by_cases him : z₀.im = 0
  · have hre : z₀.re < a := by
      by_contra hge
      exact hz₀.2 ⟨him, not_lt.mp hge⟩
    refine ⟨a - z₀.re, sub_pos.mpr hre, fun x hx => ?_⟩
    have h₁ : a - z₀.re ≤ ((x : ℂ) - z₀).re := by
      rw [Complex.sub_re, Complex.ofReal_re]; linarith
    exact h₁.trans (Complex.re_le_norm _)
  · refine ⟨|z₀.im|, abs_pos.mpr him, fun x _ => ?_⟩
    simpa [Complex.sub_im] using Complex.abs_im_le_norm ((x : ℂ) - z₀)

/-- Around each point of the slit disk there is a closed ball inside the slit disk on which the
distance to the excluded ray `[a, ∞)` is bounded below. -/
private lemma exists_closedBall_dist_ray {a r : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ slitDisk a r) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ Metric.closedBall z₀ ρ ⊆ slitDisk a r ∧
      ∀ z ∈ Metric.closedBall z₀ ρ, ∀ x : ℝ, a ≤ x → δ ≤ ‖(x : ℂ) - z‖ := by
  obtain ⟨d, hd, hd_le⟩ := exists_dist_ray_of_mem_slitDisk hz₀
  obtain ⟨ε, hε, hε_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp ((Proofs.isOpen_slitDisk a r).mem_nhds hz₀)
  refine ⟨min ε (d / 2), d / 2, lt_min hε (half_pos hd), half_pos hd,
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hε_sub, fun z hz x hx => ?_⟩
  have hz_le : ‖z - z₀‖ ≤ d / 2 := (mem_closedBall_iff_norm.mp hz).trans (min_le_right _ _)
  have htri : ‖(x : ℂ) - z₀‖ ≤ ‖(x : ℂ) - z‖ + ‖z - z₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith [hd_le x hx]

/-- A Cauchy integral over `[a, B] × ℝ²` is bounded by `δ⁻¹` times the `L¹` norm of its density
when the evaluation point stays at distance at least `δ` from the ray `[a, ∞)`. -/
private lemma norm_cauchyIntegral_le {a B δ : ℝ} (hδ : 0 < δ) (μ_S : Measure (ℝ × Vec2))
    {f : ℝ × Vec2 → ℂ} (hf : IntegrableOn f (Set.Icc a B ×ˢ (Set.univ : Set Vec2)) μ_S)
    {z : ℂ} (hz : ∀ x : ℝ, a ≤ x → δ ≤ ‖(x : ℂ) - z‖) :
    ‖∫ q in Set.Icc a B ×ˢ (Set.univ : Set Vec2), f q / ((q.1 : ℂ) - z) ∂μ_S‖ ≤
      δ⁻¹ * ∫ q in Set.Icc a B ×ˢ (Set.univ : Set Vec2), ‖f q‖ ∂μ_S := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hf.norm.const_mul δ⁻¹) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq
  rw [norm_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hz q.1 hq.1.1)) (norm_nonneg _)

/-- Section 6.4 local-ball slit-disk holomorphy (correctly handling Cauchy singularities on the
excluded cut `[2m, 2m + r_s)` where coefficients are unbounded globally on `slitDisk (2m) r_s`
but locally bounded on every closed ball `closedBall z₀ ρ ⊆ slitDisk (2m) r_s`!):
if each `c α : ℂ → ℂ` is holomorphic on `slitDisk (2m) r_s` and for every `z₀ ∈ slitDisk (2m) r_s`
there exist `ρ > 0` and `C_loc ≥ 0` with `Metric.closedBall z₀ ρ ⊆ slitDisk (2m) r_s` and
`‖c α z‖ ≤ C_loc * r₀ ^ (-|α|)` on `closedBall z₀ ρ`, while `k₁, k₂ : ℂ → CVec2` are holomorphic
on `slitDisk (2m) r_s` with `cnorm2 (k_j z) ≤ r₁ < r₀`, then the substituted polydisk series is
`DifferentiableOn ℂ` on the ENTIRE `slitDisk (2m) r_s`. -/
theorem sec6_slit_holo_of_local_ball_bounds
    (m r_s r₀ r₁ : ℝ) (hm : 0 < m) (hrs : 0 < r_s) (hr₁ : 0 < r₁) (hr₁_lt : r₁ < r₀)
    (k₁ k₂ : ℂ → CVec2)
    (hk₁_holo : DifferentiableOn ℂ (fun z => (k₁ z).1) (slitDisk (2 * m) r_s) ∧
                DifferentiableOn ℂ (fun z => (k₁ z).2) (slitDisk (2 * m) r_s))
    (hk₂_holo : DifferentiableOn ℂ (fun z => (k₂ z).1) (slitDisk (2 * m) r_s) ∧
                DifferentiableOn ℂ (fun z => (k₂ z).2) (slitDisk (2 * m) r_s))
    (hk₁_bd : ∀ z ∈ slitDisk (2 * m) r_s, cnorm2 (k₁ z) ≤ r₁)
    (hk₂_bd : ∀ z ∈ slitDisk (2 * m) r_s, cnorm2 (k₂ z) ≤ r₁)
    (c : (ℕ × ℕ × ℕ × ℕ) → ℂ → ℂ)
    (hc_holo : ∀ α, DifferentiableOn ℂ (c α) (slitDisk (2 * m) r_s))
    (hc_loc : ∀ z₀ ∈ slitDisk (2 * m) r_s, ∃ ρ C_loc : ℝ, 0 < ρ ∧ 0 ≤ C_loc ∧
      Metric.closedBall z₀ ρ ⊆ slitDisk (2 * m) r_s ∧
      ∀ α : ℕ × ℕ × ℕ × ℕ, ∀ z ∈ Metric.closedBall z₀ ρ,
        ‖c α z‖ ≤ C_loc * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) :
    DifferentiableOn ℂ
      (fun z => ∑' α : ℕ × ℕ × ℕ × ℕ,
        c α z * (k₁ z).1 ^ α.1 * (k₁ z).2 ^ α.2.1 * (k₂ z).1 ^ α.2.2.1 * (k₂ z).2 ^ α.2.2.2)
      (slitDisk (2 * m) r_s) := by
  have _ := And.intro hm hrs -- not needed for this argument
  have hr₀ : 0 < r₀ := hr₁.trans hr₁_lt
  intro z₀ hz₀
  obtain ⟨ρ, C_loc, hρ, hC_loc, hsub, hbd⟩ := hc_loc z₀ hz₀
  have hball : Metric.ball z₀ ρ ⊆ slitDisk (2 * m) r_s := Metric.ball_subset_closedBall.trans hsub
  have hsum : Summable (fun α : ℕ × ℕ × ℕ × ℕ =>
      C_loc * (r₁ / r₀) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2)) :=
    (summable_geometric_multiIndex (div_nonneg hr₁.le hr₀.le)
      ((div_lt_one hr₀).mpr hr₁_lt)).mul_left C_loc
  have hdiff := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun (α : ℕ × ℕ × ℕ × ℕ) (z : ℂ) =>
      c α z * (k₁ z).1 ^ α.1 * (k₁ z).2 ^ α.2.1 * (k₂ z).1 ^ α.2.2.1 * (k₂ z).2 ^ α.2.2.2)
    hsum
    (fun α => (((((hc_holo α).mul (hk₁_holo.1.pow _)).mul (hk₁_holo.2.pow _)).mul
      (hk₂_holo.1.pow _)).mul (hk₂_holo.2.pow _)).mono hball)
    Metric.isOpen_ball
    (fun α z hz => norm_polydisk_term_le hC_loc hr₀ hr₁ (hk₁_bd z (hball hz)) (hk₂_bd z (hball hz)) α
      (hbd α z (Metric.ball_subset_closedBall hz)))
  exact (hdiff.differentiableAt (Metric.ball_mem_nhds z₀ hρ)).differentiableWithinAt

/-- Verification that a Cauchy + holomorphic splitting `c α z = R α z + ∫_{[2m, B] × ℝ²} ν α q / (q.1 - z) ∂μ_S`
(from `LSZDoubleSystem` / `FixedDiskSystem` Taylor coefficients) satisfies BOTH `DifferentiableOn ℂ`
AND the locally uniform `closedBall` bound `hc_loc` on `slitDisk (2m) r_s`! -/
theorem sec6_cauchy_holo_split_satisfies_local_slit_bounds
    (m B r_s r₀ C : ℝ) (hm : 0 < m) (hB : 2 * m < B) (hrs : 0 < r_s) (hr₀ : 0 < r₀) (hC : 0 ≤ C)
    (μ_S : Measure (ℝ × Vec2)) [IsFiniteMeasure μ_S]
    (R : (ℕ × ℕ × ℕ × ℕ) → ℂ → ℂ)
    (ν : (ℕ × ℕ × ℕ × ℕ) → (ℝ × Vec2) → ℂ)
    (hR_holo : ∀ α, DifferentiableOn ℂ (R α) (Metric.ball ((2 * m : ℝ) : ℂ) r_s))
    (hR_bd : ∀ α, ∀ z ∈ Metric.ball ((2 * m : ℝ) : ℂ) r_s,
      ‖R α z‖ ≤ C * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ)))
    (hν_int : ∀ α, IntegrableOn (ν α) (Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2)) μ_S)
    (hν_bd : ∀ α, ∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2), ‖ν α q‖ ∂μ_S ≤
      C * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) :
    let c : (ℕ × ℕ × ℕ × ℕ) → ℂ → ℂ := fun α z =>
      R α z + ∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2), ν α q / ((q.1 : ℂ) - z) ∂μ_S
    (∀ α, DifferentiableOn ℂ (c α) (slitDisk (2 * m) r_s)) ∧
    (∀ z₀ ∈ slitDisk (2 * m) r_s, ∃ ρ C_loc : ℝ, 0 < ρ ∧ 0 ≤ C_loc ∧
      Metric.closedBall z₀ ρ ⊆ slitDisk (2 * m) r_s ∧
      ∀ α : ℕ × ℕ × ℕ × ℕ, ∀ z ∈ Metric.closedBall z₀ ρ,
        ‖c α z‖ ≤ C_loc * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) := by
  have _ := And.intro hm (And.intro hB hr₀) -- not needed for this argument
  intro c
  refine ⟨fun α => ?_, fun z₀ hz₀ => ?_⟩
  · refine (Proofs.sec6_cauchy_splitting_implies_box_L1 m r_s B (2 * m) (r_s / 4) hrs (by positivity)
      (fun x hx y hy => ?_) μ_S (R α) (hR_holo α) (ν α) (hν_int α) (c α) (fun z _ => rfl)).1
    have hx' : |x - 2 * m| ≤ r_s / 4 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : |y| ≤ r_s / 4 := abs_le.mpr hy
    have hnorm := Complex.norm_le_abs_re_add_abs_im
      ((x : ℂ) + (y : ℂ) * Complex.I - ((2 * m : ℝ) : ℂ))
    have hre : ((x : ℂ) + (y : ℂ) * Complex.I - ((2 * m : ℝ) : ℂ)).re = x - 2 * m := by simp
    have him : ((x : ℂ) + (y : ℂ) * Complex.I - ((2 * m : ℝ) : ℂ)).im = y := by simp
    rw [hre, him] at hnorm
    rw [mem_ball_iff_norm]
    linarith
  · obtain ⟨ρ, δ, hρ, hδ, hsub, hsep⟩ := exists_closedBall_dist_ray hz₀
    refine ⟨ρ, C + δ⁻¹ * C, hρ, by positivity, hsub, fun α z hz => ?_⟩
    have hcauchy := (norm_cauchyIntegral_le hδ μ_S (hν_int α) (hsep z hz)).trans
      (mul_le_mul_of_nonneg_left (hν_bd α) (inv_nonneg.mpr hδ.le))
    calc ‖c α z‖ ≤ ‖R α z‖ + ‖∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2),
            ν α q / ((q.1 : ℂ) - z) ∂μ_S‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hR_bd α z (hsub hz).1) hcauchy
      _ = _ := by ring

end
end IsingNontrivialScattering
