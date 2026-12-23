-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.Complex.Basic
import IsingNontrivialScattering.Proofs.Sec6Continuation
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.4: Uniform `ε ↓ 0` Boundary Limit, Polydisk Slit Holomorphy & Subthreshold Zero Propagation -/

/-- The four-fold geometric series `∑ q ^ |α|` over `ℕ × ℕ × ℕ × ℕ` is summable for `0 ≤ q < 1`. -/
private lemma summable_geometric_four {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun α : ℕ × ℕ × ℕ × ℕ => q ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2)) := by
  have hgeom : Summable (fun nn : ℕ => q ^ nn) := summable_geometric_of_lt_one hq0 hq1
  have hnn : 0 ≤ (fun nn : ℕ => q ^ nn) := fun nn => pow_nonneg hq0 nn
  have h2 := hgeom.mul_of_nonneg hgeom hnn hnn
  have hnn2 : 0 ≤ (fun β : ℕ × ℕ => q ^ β.1 * q ^ β.2) :=
    fun β => mul_nonneg (hnn β.1) (hnn β.2)
  have h3 := hgeom.mul_of_nonneg h2 hnn hnn2
  have hnn3 : 0 ≤ (fun β : ℕ × ℕ × ℕ => q ^ β.1 * (q ^ β.2.1 * q ^ β.2.2)) :=
    fun β => mul_nonneg (hnn β.1) (hnn2 β.2)
  have h4 := hgeom.mul_of_nonneg h3 hnn hnn3
  refine h4.congr fun α => ?_
  simp only [pow_add, mul_assoc]

private lemma isOpen_strip (δ : ℝ) : IsOpen (complexStrip δ) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

private lemma norm_fst_le_cnorm2 (k : CVec2) : ‖k.1‖ ≤ cnorm2 k := by
  unfold cnorm2
  refine Real.le_sqrt_of_sq_le ?_
  rw [← Complex.normSq_eq_norm_sq]
  exact le_add_of_nonneg_right (Complex.normSq_nonneg _)

private lemma norm_snd_le_cnorm2 (k : CVec2) : ‖k.2‖ ≤ cnorm2 k := by
  unfold cnorm2
  refine Real.le_sqrt_of_sq_le ?_
  rw [← Complex.normSq_eq_norm_sq]
  exact le_add_of_nonneg_left (Complex.normSq_nonneg _)

/-- Boundary limit and separate strip holomorphy of the tested series, for a boost that varies
with `(E, P)`:
given a polydisk series `F ε w₁ w₂ = ∑' α, term α ε w₁ w₂` where for each `α : ℕ × ℕ × ℕ × ℕ`,
`term α ε w₁ w₂` tends as `ε ↓ 0` to `L α w₁ w₂`, each `L α` is separately holomorphic in
`w₁, w₂ ∈ complexStrip δ`, and `‖term α ε w₁ w₂‖ ≤ C * (r₁ / r₀) ^ |α|` uniformly for
`ε ∈ (0, ε₀)` and `w₁, w₂ ∈ complexStrip δ` (`0 ≤ r₁ < r₀`), prove:
(a) `Tendsto (fun ε => F ε w₁ w₂) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑' α, L α w₁ w₂))`,
(b) `bdLimit w₁ w₂ := ∑' α, L α w₁ w₂` is separately holomorphic on `complexStrip δ`. -/
theorem sec6_varying_boost_boundary_limit_and_holo
    (δ ε₀ r₀ r₁ C : ℝ) (hδ : 0 < δ) (hε₀ : 0 < ε₀) (hr₀ : 0 < r₀) (hr₁ : 0 ≤ r₁) (hr₁_lt : r₁ < r₀) (hC : 0 ≤ C)
    (term : (ℕ × ℕ × ℕ × ℕ) → ℝ → ℂ → ℂ → ℂ)
    (L : (ℕ × ℕ × ℕ × ℕ) → ℂ → ℂ → ℂ)
    (hterm_lim : ∀ α w₁ w₂, w₁ ∈ complexStrip δ → w₂ ∈ complexStrip δ →
      Tendsto (fun ε => term α ε w₁ w₂) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L α w₁ w₂)))
    (hL_holo1 : ∀ α w₂, w₂ ∈ complexStrip δ → DifferentiableOn ℂ (fun w₁ => L α w₁ w₂) (complexStrip δ))
    (hL_holo2 : ∀ α w₁, w₁ ∈ complexStrip δ → DifferentiableOn ℂ (fun w₂ => L α w₁ w₂) (complexStrip δ))
    (hterm_bd : ∀ α, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ w₁ ∈ complexStrip δ, ∀ w₂ ∈ complexStrip δ,
      ‖term α ε w₁ w₂‖ ≤ C * (r₁ / r₀) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2)) :
    let F : ℝ → ℂ → ℂ → ℂ := fun ε w₁ w₂ => ∑' α, term α ε w₁ w₂
    let bdLimit : ℂ → ℂ → ℂ := fun w₁ w₂ => ∑' α, L α w₁ w₂
    (∀ w₁ ∈ complexStrip δ, ∀ w₂ ∈ complexStrip δ,
      Tendsto (fun ε => F ε w₁ w₂) (nhdsWithin 0 (Set.Ioi 0)) (nhds (bdLimit w₁ w₂))) ∧
    (∀ w₁ ∈ complexStrip δ, DifferentiableOn ℂ (bdLimit w₁) (complexStrip δ)) ∧
    (∀ w₂ ∈ complexStrip δ, DifferentiableOn ℂ (fun w₁ => bdLimit w₁ w₂) (complexStrip δ)) := by
  intro F bdLimit
  -- `0 < δ` and `0 ≤ C` are part of the setting but are not needed for the argument.
  have _ := hδ
  have _ := hC
  have hq0 : 0 ≤ r₁ / r₀ := div_nonneg hr₁ hr₀.le
  have hq1 : r₁ / r₀ < 1 := (div_lt_one hr₀).mpr hr₁_lt
  have hsum : Summable (fun α : ℕ × ℕ × ℕ × ℕ =>
      C * (r₁ / r₀) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2)) :=
    (summable_geometric_four hq0 hq1).mul_left C
  have hsmall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioo 0 ε₀ := Ioo_mem_nhdsGT hε₀
  have hL_bd : ∀ α, ∀ w₁ ∈ complexStrip δ, ∀ w₂ ∈ complexStrip δ,
      ‖L α w₁ w₂‖ ≤ C * (r₁ / r₀) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) :=
    fun α w₁ hw₁ w₂ hw₂ => le_of_tendsto (hterm_lim α w₁ w₂ hw₁ hw₂).norm
      (hsmall.mono fun ε hε => hterm_bd α ε hε w₁ hw₁ w₂ hw₂)
  refine ⟨fun w₁ hw₁ w₂ hw₂ => ?_, fun w₁ hw₁ => ?_, fun w₂ hw₂ => ?_⟩
  · exact tendsto_tsum_of_dominated_convergence hsum
      (fun α => hterm_lim α w₁ w₂ hw₁ hw₂)
      (hsmall.mono fun ε hε α => hterm_bd α ε hε w₁ hw₁ w₂ hw₂)
  · exact Complex.differentiableOn_tsum_of_summable_norm hsum (fun α => hL_holo2 α w₁ hw₁)
      (isOpen_strip δ) (fun α w₂ hw₂ => hL_bd α w₁ hw₁ w₂ hw₂)
  · exact Complex.differentiableOn_tsum_of_summable_norm hsum (fun α => hL_holo1 α w₂ hw₂)
      (isOpen_strip δ) (fun α w₁ hw₁ => hL_bd α w₁ hw₁ w₂ hw₂)

/-- Slit-disk holomorphy from polydisk Taylor substitution:
if each coefficient `c α : ℂ → ℂ` is holomorphic on `slitDisk (2m) r_s` with
`‖c α z‖ ≤ C * r₀ ^ (-|α|)` on `slitDisk (2m) r_s`, and `k₁, k₂ : ℂ → CVec2` are holomorphic on
`slitDisk (2m) r_s` with `cnorm2 (k_j z) ≤ r₁ < r₀`, then the substituted series
`z ↦ ∑' α, c α z * (k₁ z).1 ^ α₁ * (k₁ z).2 ^ α₂ * (k₂ z).1 ^ α₃ * (k₂ z).2 ^ α₄`
is `DifferentiableOn ℂ` on `slitDisk (2m) r_s`. -/
theorem sec6_slit_holo_from_polydisk_substitution
    (m r_s r₀ r₁ C : ℝ) (hm : 0 < m) (hrs : 0 < r_s) (hr₁ : 0 < r₁) (hr₁_lt : r₁ < r₀) (hC : 0 ≤ C)
    (k₁ k₂ : ℂ → CVec2)
    (hk₁_holo : DifferentiableOn ℂ (fun z => (k₁ z).1) (slitDisk (2 * m) r_s) ∧
                DifferentiableOn ℂ (fun z => (k₁ z).2) (slitDisk (2 * m) r_s))
    (hk₂_holo : DifferentiableOn ℂ (fun z => (k₂ z).1) (slitDisk (2 * m) r_s) ∧
                DifferentiableOn ℂ (fun z => (k₂ z).2) (slitDisk (2 * m) r_s))
    (hk₁_bd : ∀ z ∈ slitDisk (2 * m) r_s, cnorm2 (k₁ z) ≤ r₁)
    (hk₂_bd : ∀ z ∈ slitDisk (2 * m) r_s, cnorm2 (k₂ z) ≤ r₁)
    (c : (ℕ × ℕ × ℕ × ℕ) → ℂ → ℂ)
    (hc_holo : ∀ α, DifferentiableOn ℂ (c α) (slitDisk (2 * m) r_s))
    (hc_bd : ∀ α, ∀ z ∈ slitDisk (2 * m) r_s,
      ‖c α z‖ ≤ C * r₀ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) :
    DifferentiableOn ℂ
      (fun z => ∑' α : ℕ × ℕ × ℕ × ℕ,
        c α z * (k₁ z).1 ^ α.1 * (k₁ z).2 ^ α.2.1 * (k₂ z).1 ^ α.2.2.1 * (k₂ z).2 ^ α.2.2.2)
      (slitDisk (2 * m) r_s) := by
  -- `0 < m` and `0 < r_s` are part of the setting but are not needed for the argument.
  have _ := hm
  have _ := hrs
  have hr₀ : 0 < r₀ := hr₁.trans hr₁_lt
  have hsum : Summable (fun α : ℕ × ℕ × ℕ × ℕ =>
      C * (r₁ / r₀) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2)) :=
    (summable_geometric_four (div_nonneg hr₁.le hr₀.le) ((div_lt_one hr₀).mpr hr₁_lt)).mul_left C
  refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun α => ?_)
    (Proofs.isOpen_slitDisk (2 * m) r_s) (fun α z hz => ?_)
  · exact ((((hc_holo α).mul (hk₁_holo.1.pow _)).mul (hk₁_holo.2.pow _)).mul
      (hk₂_holo.1.pow _)).mul (hk₂_holo.2.pow _)
  · have hc' : ‖c α z‖ ≤ C * (r₀ ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2))⁻¹ := by
      have hcz := hc_bd α z hz
      rwa [Real.rpow_neg hr₀.le, Real.rpow_natCast] at hcz
    have h1 : ‖(k₁ z).1‖ ^ α.1 ≤ r₁ ^ α.1 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le_cnorm2 _).trans (hk₁_bd z hz)) _
    have h2 : ‖(k₁ z).2‖ ^ α.2.1 ≤ r₁ ^ α.2.1 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le_cnorm2 _).trans (hk₁_bd z hz)) _
    have h3 : ‖(k₂ z).1‖ ^ α.2.2.1 ≤ r₁ ^ α.2.2.1 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le_cnorm2 _).trans (hk₂_bd z hz)) _
    have h4 : ‖(k₂ z).2‖ ^ α.2.2.2 ≤ r₁ ^ α.2.2.2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le_cnorm2 _).trans (hk₂_bd z hz)) _
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow]
    calc ‖c α z‖ * ‖(k₁ z).1‖ ^ α.1 * ‖(k₁ z).2‖ ^ α.2.1 * ‖(k₂ z).1‖ ^ α.2.2.1 *
          ‖(k₂ z).2‖ ^ α.2.2.2
        ≤ C * (r₀ ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2))⁻¹ * r₁ ^ α.1 * r₁ ^ α.2.1 *
          r₁ ^ α.2.2.1 * r₁ ^ α.2.2.2 := by gcongr
      _ = C * (r₁ / r₀) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) := by
          rw [div_pow, div_eq_mul_inv, pow_add r₁, pow_add r₁, pow_add r₁]
          ring

/-- Subthreshold tested-integral zero propagation to `P = (0, 0)`:
if `ADensitySub : Vec2 → ℂ` is continuous on `ball2 r_sub` (`0 < r_sub`) and
`∫ P, (χ P : ℂ) * ADensitySub P = 0` for every smooth compactly supported `χ : Vec2 → ℝ`
with `tsupport χ ⊆ ball2 r_sub`, then `ADensitySub P = 0` for EVERY `P ∈ ball2 r_sub`,
and in particular `ADensitySub (0, 0) = 0`. -/
theorem sec6_subthreshold_tested_zero_at_origin
    (r_sub : ℝ) (hr : 0 < r_sub)
    (ADensitySub : Vec2 → ℂ)
    (hcont : ContinuousOn ADensitySub (ball2 r_sub))
    (hzero : ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 r_sub →
      ∫ P : Vec2, (χ P : ℂ) * ADensitySub P = 0) :
    (∀ P ∈ ball2 r_sub, ADensitySub P = 0) ∧ ADensitySub (0, 0) = 0 := by
  have hnorm_cont : Continuous norm2 := by
    unfold norm2 normSq2 dot2
    fun_prop
  have hopen : IsOpen (ball2 r_sub) := isOpen_lt hnorm_cont continuous_const
  have hall : ∀ P ∈ ball2 r_sub, ADensitySub P = 0 :=
    Proofs.sec6_continuous_eq_zero_of_integral_test_eq_zero hopen hcont hzero
  have horigin : ((0 : ℝ), (0 : ℝ)) ∈ ball2 r_sub := by
    change norm2 (0, 0) < r_sub
    simpa [norm2, normSq2, dot2] using hr
  exact ⟨hall, hall (0, 0) horigin⟩

end
end IsingNontrivialScattering
