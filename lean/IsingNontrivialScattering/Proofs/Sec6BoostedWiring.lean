-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec6LSZFromFixedDisk
public import IsingNontrivialScattering.Proofs.Sec6BoundaryCauchyHolo
public import IsingNontrivialScattering.Proofs.Sec6ComplexBoost
public import IsingNontrivialScattering.Proofs.Sec6PolydiskCoeffsFromLSZ
public import IsingNontrivialScattering.Proofs.Sec6RegularSpectralPart
public import IsingNontrivialScattering.Proofs.Sec6SlitAllAngles
import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators ContDiff Classical
open Filter Topology MeasureTheory

/-! ### Section 6.3–6.4: Unified Boosted Slit Holomorphy, Off-Cut Integrability, and Boundary Angular Analyticity -/

/-- Monomial weight in the boosted relative momenta `k₁, k₂`. -/
private noncomputable def boostMono (α : ℕ × ℕ × ℕ × ℕ) (k₁ k₂ : CVec2) : ℂ :=
  k₁.1 ^ α.1 * k₁.2 ^ α.2.1 * k₂.1 ^ α.2.2.1 * k₂.2 ^ α.2.2.2

/-- Shrinking a momentum ball around the compact support of a smooth compactly supported test `χ`. -/
private lemma exists_strict_subball_of_tsupport {rP₀ : ℝ} (hrP₀ : 0 < rP₀)
    {χ : Vec2 → ℝ} (hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ ball2 rP₀) :
    ∃ rP₁ : ℝ, 0 < rP₁ ∧ rP₁ < rP₀ ∧ tsupport χ ⊆ ball2 rP₁ := by
  rcases (tsupport χ).eq_empty_or_nonempty with hemp | hne
  · refine ⟨rP₀ / 2, half_pos hrP₀, half_lt_self hrP₀, ?_⟩
    rw [hemp]; exact Set.empty_subset _
  · have hcont : Continuous norm2 := by unfold norm2 normSq2 dot2; fun_prop
    obtain ⟨P₀, hP₀_mem, hP₀_max⟩ := hχ_supp.isCompact.exists_isMaxOn hne hcont.continuousOn
    have hlt : norm2 P₀ < rP₀ := hχ_sub hP₀_mem
    have hnn : 0 ≤ norm2 P₀ := Real.sqrt_nonneg _
    refine ⟨(norm2 P₀ + rP₀) / 2, by linarith, by linarith, fun P hP => ?_⟩
    change norm2 P < (norm2 P₀ + rP₀) / 2
    have hle : norm2 P ≤ norm2 P₀ := hP₀_max hP
    linarith

/-- Positive distance from a compact subset `K ⊆ (a, a + r)` to the boundary of `Metric.ball a r`. -/
private lemma exists_margin_of_compact_subset_Ioo {a r : ℝ} (hr : 0 < r)
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Set.Ioo a (a + r)) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K, ∀ z : ℂ, ‖z - (x : ℂ)‖ ≤ η →
      z ∈ Metric.ball (a : ℂ) r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨r / 2, half_pos hr, fun _ hx => hx.elim⟩
  · obtain ⟨x_max, hx_mem, hx_max⟩ := hK.exists_isMaxOn hne continuousOn_id
    have hlt : x_max < a + r := (hK_sub hx_mem).2
    let η : ℝ := (a + r - x_max) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    refine ⟨η, hη, fun x hx z hz => ?_⟩
    have hxa : a < x := (hK_sub hx).1
    have hxmax : x ≤ x_max := hx_max hx
    rw [Metric.mem_ball, Complex.dist_eq]
    have htri : ‖z - (a : ℂ)‖ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ) - (a : ℂ)‖ := by
      have : z - (a : ℂ) = (z - (x : ℂ)) + ((x : ℂ) - (a : ℂ)) := by ring
      rw [this]; exact norm_add_le _ _
    have hxnorm : ‖(x : ℂ) - (a : ℂ)‖ = x - a := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    dsimp [η] at hz
    linarith

/-- Splitting `∑' α, (a α + b α + c α) = (∑' α, (a α + c α)) + ∑' α, b α` under geometric bounds. -/
private lemma tsum_split_reg_and_main
    {a b c : (ℕ × ℕ × ℕ × ℕ) → ℂ} {K r₁ r_c : ℝ}
    (hr₁ : 0 < r₁) (hr₁_lt : r₁ < r_c)
    (ha : ∀ α, ‖a α‖ ≤ K * (r₁ / r_c) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2))
    (hb : ∀ α, ‖b α‖ ≤ K * (r₁ / r_c) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2))
    (hc : ∀ α, ‖c α‖ ≤ K * (r₁ / r_c) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2)) :
    (∑' α, (a α + b α + c α)) = (∑' α, (a α + c α)) + ∑' α, b α := by
  have hr_c : 0 < r_c := hr₁.trans hr₁_lt
  have hgeo : Summable fun n : ℕ => (r₁ / r_c) ^ n :=
    summable_geometric_of_lt_one (by positivity) ((div_lt_one hr_c).mpr hr₁_lt)
  have h4 : Summable fun α : ℕ × ℕ × ℕ × ℕ => (r₁ / r_c) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) := by
    have hprod : Summable fun α : ℕ × ℕ × ℕ × ℕ =>
        (r₁ / r_c) ^ α.1 * ((r₁ / r_c) ^ α.2.1 * ((r₁ / r_c) ^ α.2.2.1 * (r₁ / r_c) ^ α.2.2.2)) := by
      refine hgeo.mul_of_nonneg (hgeo.mul_of_nonneg (hgeo.mul_of_nonneg hgeo ?_ ?_) ?_ ?_) ?_ ?_ <;>
        intro n <;> simp only [Pi.zero_apply] <;> positivity
    exact hprod.congr fun α => by simp only [pow_add]; ring
  have hK4 : Summable fun α : ℕ × ℕ × ℕ × ℕ => K * (r₁ / r_c) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) :=
    h4.mul_left K
  have hsum_a : Summable a := Summable.of_norm_bounded hK4 ha
  have hsum_b : Summable b := Summable.of_norm_bounded hK4 hb
  have hsum_c : Summable c := Summable.of_norm_bounded hK4 hc
  have h1 : (fun α => a α + b α + c α) = fun α => (a α + c α) + b α := funext fun α => by ring
  rw [h1, (hsum_a.add hsum_c).tsum_add hsum_b]

/-- Geometric bound for a boosted integral term `∫ x in S, (χ (π x)) * M α * f x ∂μ`. -/
private lemma norm_boosted_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} {π : X → Vec2} {χ : Vec2 → ℝ} {f : X → ℂ} {k₁ k₂ : Vec2 → CVec2}
    {rP₀ M_χ r₁ r_c C : ℝ} {α : ℕ × ℕ × ℕ × ℕ}
    (hMχ : 0 ≤ M_χ) (hr₁ : 0 < r₁) (hr_c : 0 < r_c)
    (hχ_bd : ∀ P, ‖(χ P : ℂ)‖ ≤ M_χ)
    (hχ_zero : ∀ P ∉ ball2 rP₀, χ P = 0)
    (hk₁ : ∀ P ∈ ball2 rP₀, cnorm2 (k₁ P) ≤ r₁)
    (hk₂ : ∀ P ∈ ball2 rP₀, cnorm2 (k₂ P) ≤ r₁)
    (hf_int : IntegrableOn f (S ∩ π ⁻¹' ball2 rP₀) μ)
    (hf_bd : ∫ x in S ∩ π ⁻¹' ball2 rP₀, ‖f x‖ ∂μ ≤
      C * r_c ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ)))
    (hS : MeasurableSet S) (hball : MeasurableSet (π ⁻¹' ball2 rP₀)) :
    ‖∫ x in S, (χ (π x) : ℂ) * boostMono α (k₁ (π x)) (k₂ (π x)) * f x ∂μ‖ ≤
      (M_χ * C) * (r₁ / r_c) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) := by
  have heq : (∫ x in S, (χ (π x) : ℂ) * boostMono α (k₁ (π x)) (k₂ (π x)) * f x ∂μ) =
      ∫ x in S ∩ π ⁻¹' ball2 rP₀, (χ (π x) : ℂ) * boostMono α (k₁ (π x)) (k₂ (π x)) * f x ∂μ := by
    rw [← integral_indicator hS, ← integral_indicator (hS.inter hball)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hxS : x ∈ S
    · by_cases hxB : π x ∈ ball2 rP₀
      · simp [Set.indicator_of_mem hxS, Set.indicator_of_mem (show x ∈ S ∩ π ⁻¹' ball2 rP₀ from ⟨hxS, hxB⟩)]
      · simp [Set.indicator_of_mem hxS, Set.indicator_of_notMem (show x ∉ S ∩ π ⁻¹' ball2 rP₀ from fun h => hxB h.2),
          hχ_zero (π x) hxB]
    · simp [Set.indicator_of_notMem hxS, Set.indicator_of_notMem (show x ∉ S ∩ π ⁻¹' ball2 rP₀ from fun h => hxS h.1)]
  rw [heq]
  have hmono_bd : ∀ P ∈ ball2 rP₀, ‖boostMono α (k₁ P) (k₂ P)‖ ≤ r₁ ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) := by
    intro P hP
    have hk1P := hk₁ P hP
    have hk2P := hk₂ P hP
    unfold cnorm2 at hk1P hk2P
    simp only [Complex.normSq_eq_norm_sq] at hk1P hk2P
    have h1 : ‖(k₁ P).1‖ ≤ r₁ := (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans hk1P
    have h2 : ‖(k₁ P).2‖ ≤ r₁ := (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))).trans hk1P
    have h3 : ‖(k₂ P).1‖ ≤ r₁ := (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans hk2P
    have h4 : ‖(k₂ P).2‖ ≤ r₁ := (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))).trans hk2P
    simp only [boostMono, norm_mul, norm_pow, pow_add]
    gcongr
  have hpt : ∀ x ∈ S ∩ π ⁻¹' ball2 rP₀,
      ‖(χ (π x) : ℂ) * boostMono α (k₁ (π x)) (k₂ (π x)) * f x‖ ≤
        (M_χ * r₁ ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2)) * ‖f x‖ := by
    intro x hx
    rw [norm_mul, norm_mul]
    have h1 := hχ_bd (π x)
    have h2 := hmono_bd (π x) hx.2
    have h3 : ‖(χ (π x) : ℂ)‖ * ‖boostMono α (k₁ (π x)) (k₂ (π x))‖ ≤
        M_χ * r₁ ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) :=
      mul_le_mul h1 h2 (norm_nonneg _) hMχ
    exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  have hint_norm : IntegrableOn (fun x => (M_χ * r₁ ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2)) * ‖f x‖)
      (S ∩ π ⁻¹' ball2 rP₀) μ := hf_int.norm.const_mul _
  have h1 : ‖∫ x in S ∩ π ⁻¹' ball2 rP₀, (χ (π x) : ℂ) * boostMono α (k₁ (π x)) (k₂ (π x)) * f x ∂μ‖ ≤
      ∫ x in S ∩ π ⁻¹' ball2 rP₀, (M_χ * r₁ ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2)) * ‖f x‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_norm ?_
    filter_upwards [ae_restrict_mem (hS.inter hball)] with x hx
    exact hpt x hx
  have hpow : r₁ ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) *
      r_c ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ)) =
      (r₁ / r_c) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) := by
    rw [Real.rpow_neg hr_c.le, Real.rpow_natCast, div_pow, div_eq_mul_inv]
  calc ‖∫ x in S ∩ π ⁻¹' ball2 rP₀, (χ (π x) : ℂ) * boostMono α (k₁ (π x)) (k₂ (π x)) * f x ∂μ‖
      ≤ (M_χ * r₁ ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2)) * ∫ x in S ∩ π ⁻¹' ball2 rP₀, ‖f x‖ ∂μ := by
        rwa [integral_const_mul] at h1
    _ ≤ (M_χ * r₁ ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2)) *
          (C * r_c ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hf_bd (by positivity)
    _ = (M_χ * C) * (r₁ / r_c) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) := by
        rw [← hpow]; ring

/-- Positive distance from `z ∈ slitDisk a r` to `[a, ∞)`. -/
private lemma slitDisk_dist_pos {a r : ℝ} {z : ℂ} (hz : z ∈ slitDisk a r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, a ≤ t → ε ≤ ‖(t : ℂ) - z‖ := by
  by_cases him : z.im = 0
  · have hre : z.re < a := by
      by_contra h; exact hz.2 ⟨him, not_lt.mp h⟩
    refine ⟨a - z.re, sub_pos.mpr hre, fun t ht => ?_⟩
    have := (le_abs_self _).trans (Complex.abs_re_le_norm ((t : ℂ) - z))
    rw [Complex.sub_re, Complex.ofReal_re] at this; linarith
  · refine ⟨|z.im|, abs_pos.mpr him, fun t _ => ?_⟩
    have := Complex.abs_im_le_norm ((t : ℂ) - z)
    rwa [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at this

/-- Continuity of `x ↦ (φ x : ℂ) * f (x + i ε)` when `f` is holomorphic on `slitDisk a r`
and `tsupport φ + i ε ⊆ slitDisk a r`. -/
private lemma continuous_mul_slit_slice {a r ε : ℝ} {φ : ℝ → ℝ} {f : ℂ → ℂ}
    (hφ_sm : ContDiff ℝ ∞ φ) (hf_diff : DifferentiableOn ℂ f (slitDisk a r))
    (hsub : ∀ x ∈ tsupport φ, ((x : ℂ) + (ε : ℂ) * Complex.I) ∈ slitDisk a r) :
    Continuous (fun x : ℝ => (φ x : ℂ) * f ((x : ℂ) + (ε : ℂ) * Complex.I)) := by
  have hslit_open : IsOpen (slitDisk a r) := by
    have hclosed : IsClosed { z : ℂ | z.im = 0 ∧ a ≤ z.re } :=
      (isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_re)
    exact Metric.isOpen_ball.sdiff hclosed
  have hmap_cont : Continuous (fun x : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) := by fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport φ
  · have hmem : ((x : ℂ) + (ε : ℂ) * Complex.I) ∈ slitDisk a r := hsub x hx
    have hf_at : ContinuousAt f ((x : ℂ) + (ε : ℂ) * Complex.I) :=
      (hf_diff.continuousOn.continuousAt (hslit_open.mem_nhds hmem))
    exact (Complex.continuous_ofReal.comp hφ_sm.continuous).continuousAt.mul
      (hf_at.comp (f := fun y : ℝ => (y : ℂ) + (ε : ℂ) * Complex.I) hmap_cont.continuousAt)
  · have hnhds : (tsupport φ)ᶜ ∈ nhds x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hx
    have hzero : (fun y : ℝ => (φ y : ℂ) * f ((y : ℂ) + (ε : ℂ) * Complex.I)) =ᶠ[nhds x] fun _ => 0 :=
      Filter.mem_of_superset hnhds fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport hy]
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℂ)) x).congr hzero.symm

/-- Unified boosted analyticity, all-angle off-cut integrability, distributional boundary limit
with separate angular strip holomorphy, and local Cauchy splitting derived directly from
`LSZDoubleSystem` (`R_J`, `ν_J` with `SeparateHolo4`). -/
theorem sec6_lsz_boosted_all_analyticity (S : LSZDoubleSystem) :
    ∃ (eps_eff rP_eff : ℝ), 0 < eps_eff ∧ eps_eff ≤ S.m / 2 ∧ 0 < rP_eff ∧
      -- (1) All-angle off-cut integrability on every physical patch inside `(eps_eff, rP_eff)`
      (∀ (I₀ : Set ℝ) (rP₀ : ℝ), rP₀ ≤ rP_eff → IsPhysicalPatch S.m eps_eff I₀ rP₀ →
        ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
        ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I₀ →
        ∀ θ₁ θ₂ : ℝ,
          ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
            Integrable (fun x : ℝ => (φ x : ℂ) *
              lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J χ
                ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ))) ∧
      -- (2) Distributional boundary limit + separate angular strip holomorphy
      (∀ (I₀ : Set ℝ) (rP₀ : ℝ), rP₀ ≤ rP_eff → IsPhysicalPatch S.m eps_eff I₀ rP₀ →
        ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
        ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I₀ →
          ∃ (bdLimit : ℂ → ℂ → ℂ) (δ : ℝ), 0 < δ ∧
            (∀ θ₁ θ₂ : ℝ,
              Tendsto (fun ε : ℝ => ∫ x : ℝ, (φ x : ℂ) *
                lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J χ
                  ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds (bdLimit (θ₁ : ℂ) (θ₂ : ℂ)))) ∧
            (∀ w₁ ∈ complexStrip δ, DifferentiableOn ℂ (bdLimit w₁) (complexStrip δ)) ∧
            (∀ w₂ ∈ complexStrip δ, DifferentiableOn ℂ (fun w₁ => bdLimit w₁ w₂) (complexStrip δ))) ∧
      -- (3) Slit-disk holomorphy + local Cauchy splitting on a sub-box inside `I₀`
      (∀ (I₀ : Set ℝ) (rP₀ : ℝ) (θ : ℝ), rP₀ ≤ rP_eff → IsPhysicalPatch S.m eps_eff I₀ rP₀ →
        ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
          DifferentiableOn ℂ (fun z : ℂ =>
            lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J χ z (θ : ℂ) (θ : ℂ))
            (slitDisk (2 * S.m) eps_eff) ∧
          ∃ a b E₀ δ₀ : ℝ, 0 < δ₀ ∧
            Set.Icc (E₀ - δ₀) (E₀ + δ₀) ⊆ Set.Ioo a b ∧ Set.Ioo a b ⊆ I₀ ∧
            (∀ x ∈ Set.Icc (E₀ - δ₀) (E₀ + δ₀), ∀ y ∈ Set.Icc (-δ₀) δ₀,
              ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Metric.ball ((2 * S.m : ℝ) : ℂ) eps_eff) ∧
            ∃ (B_loc : ℝ) (μ_loc : Measure (ℝ × Vec2)) (_ : IsFiniteMeasure μ_loc) (h : ℂ → ℂ) (ρ : ℝ × Vec2 → ℂ),
              ContinuousOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
                (Set.Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Set.Icc (-δ₀) δ₀) ∧
              IntegrableOn ρ (Set.Icc (2 * S.m) B_loc ×ˢ (Set.univ : Set Vec2)) μ_loc ∧
              ∀ p ∈ Set.Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Set.Ioc 0 δ₀,
                lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J χ
                  ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) (θ : ℂ) (θ : ℂ) =
                  h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) +
                  ∫ q in Set.Icc (2 * S.m) B_loc ×ˢ (Set.univ : Set Vec2),
                    ρ q / ((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ∂μ_loc) := by
  -- Step 1: Extract polydisk Taylor coefficients `(R_α, R_Sα, ν_α)` from `S : LSZDoubleSystem`.
  obtain ⟨r_c, r_s0, rP_max, B₁, C_A, R_α, R_Sα, ν_α,
      hr_c, hr_c_r0, hr_s0, _, hrP_max, _, hB₁_gt, hB₁_le, hCA,
      hR_meas, hR_holo, hR_bd, hRS_meas, hRS_holo, hRS_bd, hν_meas, hν_bd, _, hboost_eq⟩ :=
    sec6_polydisk_taylor_from_lsz_double S.m S.B S.r₀ S.C_J S.c_J S.s S.s'
      S.hm_pos S.hB_gt S.hr₀ S.hCJ S.hcJ S.hs_gt S.hs'_gt S.μ_R S.μ_S S.R_J S.ν_J
      S.hR_meas (fun k k' hk hk' P u v => by simpa using (S.hR_props k k' hk hk').1 P u v)
      (fun z hz P u v => S.hR_holo_k z (by simpa using hz) P u v)
      (fun k k' hk hk' z hz u v => (S.hR_props k k' hk hk').2.2 z (by simpa using hz) u v)
      S.hν_meas S.hν_holo_k (fun k k' hk hk' u v => (S.hν_props k k' hk hk').2 u v)
  -- Step 2: Obtain complex boost radius `eps_max` for `r₁ := r_c / 2` and angular strip `δ := 1`.
  let r₁ : ℝ := r_c / 2
  have hr₁ : 0 < r₁ := half_pos hr_c
  have hr₁_lt : r₁ < r_c := half_lt_self hr_c
  obtain ⟨eps_max, heps_max, heps_max_le, hk_meas, hk_up_meas, hk_slit, hk_patch⟩ :=
    sec6_complexBoost_slit_and_upper_branch S.m r₁ 1 S.hm_pos hr₁ zero_lt_one
  let eps_eff : ℝ := min (min r_s0 eps_max) (B₁ - 2 * S.m)
  have heps_eff : 0 < eps_eff := lt_min (lt_min hr_s0 heps_max) (by linarith)
  have heps_le_rs0 : eps_eff ≤ r_s0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have heps_le_max : eps_eff ≤ eps_max := le_trans (min_le_left _ _) (min_le_right _ _)
  have heps_le_B1 : eps_eff ≤ B₁ - 2 * S.m := min_le_right _ _
  have heps_le_half : eps_eff ≤ S.m / 2 := heps_le_max.trans heps_max_le
  let rP_eff : ℝ := min rP_max (Real.sqrt (eps_max * (4 * S.m + eps_max)))
  have hrP_eff : 0 < rP_eff := lt_min hrP_max (Real.sqrt_pos.mpr (mul_pos heps_max (by linarith [S.hm_pos])))
  have hrP_le_max : rP_eff ≤ rP_max := min_le_left _ _
  have hrP_le_sqrt : rP_eff ≤ Real.sqrt (eps_max * (4 * S.m + eps_max)) := min_le_right _ _
  have hθ_strip : ∀ θ : ℝ, (θ : ℂ) ∈ complexStrip 1 := fun θ => by
    change |(θ : ℂ).im| < 1; simp
  have hball_meas : ∀ r : ℝ, MeasurableSet (ball2 r) := fun r => by
    have hcont : Continuous norm2 := by unfold norm2 normSq2 dot2; fun_prop
    exact (isOpen_lt hcont continuous_const).measurableSet
  -- Define the main (R_α + Cauchy ν_α) and regular (R_Sα) series pieces.
  let A_main : (Vec2 → ℝ) → ℂ → ℂ → ℂ → ℂ := fun χ z w₁ w₂ =>
    ∑' α : ℕ × ℕ × ℕ × ℕ,
      ((∫ P : Vec2, (χ P : ℂ) * boostMono α (complexBoostK S.m z P w₁) (complexBoostK S.m z P w₂) * R_α α z P ∂S.μ_R) +
       ∫ q in Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2),
         (χ q.2 : ℂ) * boostMono α (complexBoostK S.m z q.2 w₁) (complexBoostK S.m z q.2 w₂) *
           ν_α α q / ((q.1 : ℂ) - z) ∂S.μ_S)
  let A_reg : (Vec2 → ℝ) → ℂ → ℂ → ℂ → ℂ := fun χ z w₁ w₂ =>
    ∑' α : ℕ × ℕ × ℕ × ℕ,
      ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
        (χ q.2 : ℂ) * boostMono α (complexBoostK S.m z q.2 w₁) (complexBoostK S.m z q.2 w₂) * R_Sα α z q ∂S.μ_S
  -- Helper: `lszDoubleATestBoosted = A_main + A_reg` on `slitDisk (2m) eps_eff`.
  have hA_split : ∀ (rP₀ : ℝ), rP₀ ≤ rP_eff →
      ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
      ∀ z ∈ slitDisk (2 * S.m) eps_eff, ∀ θ₁ θ₂ : ℝ,
        lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J χ z (θ₁ : ℂ) (θ₂ : ℂ) =
          A_main χ z (θ₁ : ℂ) (θ₂ : ℂ) + A_reg χ z (θ₁ : ℂ) (θ₂ : ℂ) := by
    intro rP₀ hrP₀ χ hχ_sm hχ_supp hχ_sub z hz θ₁ θ₂
    have hz_rs0 : z ∈ slitDisk (2 * S.m) r_s0 := ⟨Metric.ball_subset_ball heps_le_rs0 hz.1, hz.2⟩
    have hz_max : z ∈ slitDisk (2 * S.m) eps_max := ⟨Metric.ball_subset_ball heps_le_max hz.1, hz.2⟩
    obtain ⟨Mχ, hMχ_bd⟩ := hχ_supp.exists_bound_of_continuous hχ_sm.continuous
    have hMχ : 0 ≤ Mχ := (norm_nonneg _).trans (hMχ_bd (0, 0))
    have hχ_bd : ∀ P, ‖(χ P : ℂ)‖ ≤ Mχ := fun P => by rw [Complex.norm_real]; exact hMχ_bd P
    have hχ_zero_eff : ∀ P, ¬ norm2 P < rP_eff → χ P = 0 := fun P hP =>
      image_eq_zero_of_notMem_tsupport fun hmem => hP (lt_of_lt_of_le (hχ_sub hmem) hrP₀)
    have hk_bd_eff : ∀ P, norm2 P < rP_eff →
        cnorm2 (complexBoostK S.m z P (θ₁ : ℂ)) ≤ r₁ ∧
        cnorm2 (complexBoostK S.m z P (θ₂ : ℂ)) ≤ r₁ := fun P hP => by
      have hP_sq : P ∈ ball2 (Real.sqrt (eps_max * (4 * S.m + eps_max))) :=
        lt_of_lt_of_le hP hrP_le_sqrt
      exact ⟨(hk_slit P hP_sq (θ₁ : ℂ) (hθ_strip θ₁)).2.2 z hz_max,
        (hk_slit P hP_sq (θ₂ : ℂ) (hθ_strip θ₂)).2.2 z hz_max⟩
    rw [hboost_eq z hz_rs0 rP_eff r₁ hrP_eff hrP_le_max hr₁.le hr₁_lt (θ₁ : ℂ) (θ₂ : ℂ)
      hk_bd_eff χ Mχ hMχ hχ_sm.continuous.measurable hχ_bd hχ_zero_eff]
    obtain ⟨ε_gap, hε_gap, hgap⟩ := slitDisk_dist_pos hz
    let K_tot : ℝ := Mχ * C_A * max 1 ε_gap⁻¹
    have hK_tot : 0 ≤ K_tot := by positivity
    have hball_sub : ball2 rP_eff ⊆ ball2 rP_max := fun P hP => lt_of_lt_of_le hP hrP_le_max
    have hR_le : ∀ α, ‖∫ P : Vec2, (χ P : ℂ) *
        boostMono α (complexBoostK S.m z P (θ₁ : ℂ)) (complexBoostK S.m z P (θ₂ : ℂ)) * R_α α z P ∂S.μ_R‖ ≤
        K_tot * (r₁ / r_c) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) := by
      intro α
      obtain ⟨hRi, hRb⟩ := hR_bd α z hz_rs0.1
      have h1 := norm_boosted_integral_le (μ := S.μ_R) (S := Set.univ) (π := id) (χ := χ)
        (f := R_α α z) (k₁ := fun P => complexBoostK S.m z P (θ₁ : ℂ))
        (k₂ := fun P => complexBoostK S.m z P (θ₂ : ℂ)) (rP₀ := rP_eff)
        (M_χ := Mχ) (r₁ := r₁) (r_c := r_c) (C := C_A) (α := α)
        hMχ hr₁ hr_c hχ_bd (fun P hP => hχ_zero_eff P hP)
        (fun P hP => (hk_bd_eff P hP).1) (fun P hP => (hk_bd_eff P hP).2)
        (by simpa using hRi.mono_set hball_sub)
        (by
          rw [Set.univ_inter]
          exact (setIntegral_mono_set hRi.norm (Eventually.of_forall fun _ => norm_nonneg _)
            hball_sub.eventuallyLE).trans hRb)
        MeasurableSet.univ (hball_meas rP_eff)
      rw [Measure.restrict_univ] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      dsimp [K_tot]
      exact le_mul_of_one_le_right (mul_nonneg hMχ hCA) (le_max_left 1 _)
    have hRS_le : ∀ α, ‖∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), (χ q.2 : ℂ) *
        boostMono α (complexBoostK S.m z q.2 (θ₁ : ℂ)) (complexBoostK S.m z q.2 (θ₂ : ℂ)) * R_Sα α z q ∂S.μ_S‖ ≤
        K_tot * (r₁ / r_c) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) := by
      intro α
      obtain ⟨hRSi, hRSb⟩ := hRS_bd α z hz_rs0.1
      have hset_eq : (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)) ∩ Prod.snd ⁻¹' ball2 rP_eff =
          Set.Icc (2 * S.m) S.B ×ˢ ball2 rP_eff := by ext ⟨x, y⟩; simp
      have hset_sub : Set.Icc (2 * S.m) S.B ×ˢ ball2 rP_eff ⊆ Set.Icc (2 * S.m) S.B ×ˢ ball2 rP_max :=
        Set.prod_mono_right hball_sub
      have h1 := norm_boosted_integral_le (μ := S.μ_S) (S := Set.Icc (2 * S.m) S.B ×ˢ Set.univ)
        (π := Prod.snd) (χ := χ) (f := R_Sα α z)
        (k₁ := fun P => complexBoostK S.m z P (θ₁ : ℂ))
        (k₂ := fun P => complexBoostK S.m z P (θ₂ : ℂ)) (rP₀ := rP_eff)
        (M_χ := Mχ) (r₁ := r₁) (r_c := r_c) (C := C_A) (α := α)
        hMχ hr₁ hr_c hχ_bd (fun P hP => hχ_zero_eff P hP)
        (fun P hP => (hk_bd_eff P hP).1) (fun P hP => (hk_bd_eff P hP).2)
        (by rw [hset_eq]; exact hRSi.mono_set hset_sub)
        (by
          rw [hset_eq]
          exact (setIntegral_mono_set hRSi.norm (Eventually.of_forall fun _ => norm_nonneg _)
            hset_sub.eventuallyLE).trans hRSb)
        (measurableSet_Icc.prod MeasurableSet.univ) ((hball_meas rP_eff).preimage measurable_snd)
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      dsimp [K_tot]
      exact le_mul_of_one_le_right (mul_nonneg hMχ hCA) (le_max_left 1 _)
    have hν_le : ∀ α, ‖∫ q in Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2), (χ q.2 : ℂ) *
        boostMono α (complexBoostK S.m z q.2 (θ₁ : ℂ)) (complexBoostK S.m z q.2 (θ₂ : ℂ)) *
          ν_α α q / ((q.1 : ℂ) - z) ∂S.μ_S‖ ≤
        K_tot * (r₁ / r_c) ^ (α.1 + α.2.1 + α.2.2.1 + α.2.2.2) := by
      intro α
      obtain ⟨hνi, hνb⟩ := hν_bd α
      have hset_eq : (Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2)) ∩ Prod.snd ⁻¹' ball2 rP_eff =
          Set.Icc (2 * S.m) B₁ ×ˢ ball2 rP_eff := by ext ⟨x, y⟩; simp
      have hset_sub : Set.Icc (2 * S.m) B₁ ×ˢ ball2 rP_eff ⊆ Set.Icc (2 * S.m) B₁ ×ˢ ball2 rP_max :=
        Set.prod_mono_right hball_sub
      have hcast : Measurable (fun q : ℝ × Vec2 => ((q.1 : ℂ) - z)⁻¹) :=
        ((Complex.continuous_ofReal.measurable.comp measurable_fst).sub_const z).inv
      have hinv_bd : ∀ᵐ q ∂(S.μ_S.restrict (Set.Icc (2 * S.m) B₁ ×ˢ ball2 rP_eff)),
          ‖((q.1 : ℂ) - z)⁻¹‖ ≤ ε_gap⁻¹ := by
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod (hball_meas rP_eff))] with q hq
        rw [norm_inv]
        exact inv_anti₀ hε_gap (hgap q.1 hq.1.1)
      have hdiv_int : IntegrableOn (fun q : ℝ × Vec2 => ν_α α q / ((q.1 : ℂ) - z))
          (Set.Icc (2 * S.m) B₁ ×ˢ ball2 rP_eff) S.μ_S := by
        have h1 := (hνi.mono_set hset_sub).bdd_mul (c := ε_gap⁻¹) hcast.aestronglyMeasurable hinv_bd
        exact h1.congr (Eventually.of_forall fun q => by dsimp only; rw [div_eq_inv_mul])
      have hdiv_bd : ∫ q in Set.Icc (2 * S.m) B₁ ×ˢ ball2 rP_eff, ‖ν_α α q / ((q.1 : ℂ) - z)‖ ∂S.μ_S ≤
          (ε_gap⁻¹ * C_A) * r_c ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ)) := by
        have h1 : ∫ q in Set.Icc (2 * S.m) B₁ ×ˢ ball2 rP_eff, ‖ν_α α q / ((q.1 : ℂ) - z)‖ ∂S.μ_S ≤
            ∫ q in Set.Icc (2 * S.m) B₁ ×ˢ ball2 rP_eff, ε_gap⁻¹ * ‖ν_α α q‖ ∂S.μ_S := by
          refine integral_mono_ae hdiv_int.norm ((hνi.mono_set hset_sub).norm.const_mul _) ?_
          filter_upwards [ae_restrict_mem (measurableSet_Icc.prod (hball_meas rP_eff))] with q hq
          rw [norm_div, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hε_gap (hgap q.1 hq.1.1)) (norm_nonneg _)
        rw [integral_const_mul] at h1
        have h2 := (setIntegral_mono_set hνi.norm (Eventually.of_forall fun _ => norm_nonneg _)
          hset_sub.eventuallyLE).trans hνb
        calc _ ≤ ε_gap⁻¹ * ∫ q in Set.Icc (2 * S.m) B₁ ×ˢ ball2 rP_eff, ‖ν_α α q‖ ∂S.μ_S := h1
          _ ≤ ε_gap⁻¹ * (C_A * r_c ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
      have h1 := norm_boosted_integral_le (μ := S.μ_S) (S := Set.Icc (2 * S.m) B₁ ×ˢ Set.univ)
        (π := Prod.snd) (χ := χ) (f := fun q => ν_α α q / ((q.1 : ℂ) - z))
        (k₁ := fun P => complexBoostK S.m z P (θ₁ : ℂ))
        (k₂ := fun P => complexBoostK S.m z P (θ₂ : ℂ)) (rP₀ := rP_eff)
        (M_χ := Mχ) (r₁ := r₁) (r_c := r_c) (C := ε_gap⁻¹ * C_A) (α := α)
        hMχ hr₁ hr_c hχ_bd (fun P hP => hχ_zero_eff P hP)
        (fun P hP => (hk_bd_eff P hP).1) (fun P hP => (hk_bd_eff P hP).2)
        (by rw [hset_eq]; exact hdiv_int)
        (by rw [hset_eq]; exact hdiv_bd)
        (measurableSet_Icc.prod MeasurableSet.univ) ((hball_meas rP_eff).preimage measurable_snd)
      have hcongr : (∫ q in Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2), (χ q.2 : ℂ) *
          boostMono α (complexBoostK S.m z q.2 (θ₁ : ℂ)) (complexBoostK S.m z q.2 (θ₂ : ℂ)) *
            ν_α α q / ((q.1 : ℂ) - z) ∂S.μ_S) =
          ∫ q in Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2), (χ q.2 : ℂ) *
            boostMono α (complexBoostK S.m z q.2 (θ₁ : ℂ)) (complexBoostK S.m z q.2 (θ₂ : ℂ)) *
            (ν_α α q / ((q.1 : ℂ) - z)) ∂S.μ_S := by
        refine setIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ) fun q _ => by ring
      rw [hcongr]
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have : Mχ * (ε_gap⁻¹ * C_A) = Mχ * C_A * ε_gap⁻¹ := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (le_max_right 1 _) (mul_nonneg hMχ hCA)
    exact tsum_split_reg_and_main hr₁ hr₁_lt hR_le hRS_le hν_le
  -- Instantiate slit-angle and regular-spectral helpers at any `rP_loc ≤ rP_eff`.
  have hW39b_at : ∀ rP_loc : ℝ, 0 < rP_loc → rP_loc ≤ rP_eff →
      (∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP_loc →
        ∀ θ₁ θ₂ : ℝ, DifferentiableOn ℂ (fun z => A_main χ z (θ₁ : ℂ) (θ₂ : ℂ)) (slitDisk (2 * S.m) eps_eff)) ∧
      (∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP_loc →
        ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∀ θ₁ θ₂ : ℝ, ∀ ε : ℝ, 0 < ε →
          (∀ x ∈ tsupport φ, ((x : ℂ) + (ε : ℂ) * Complex.I) ∈ slitDisk (2 * S.m) eps_eff) →
          Continuous (fun x : ℝ => (φ x : ℂ) * A_main χ ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ)) ∧
          HasCompactSupport (fun x : ℝ => (φ x : ℂ) * A_main χ ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ)) ∧
          Integrable (fun x : ℝ => (φ x : ℂ) * A_main χ ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ)) volume) ∧
      (∀ (E₀ δ₀ : ℝ), 0 < δ₀ → 2 * S.m < E₀ - δ₀ → E₀ + δ₀ < B₁ →
        (∀ x ∈ Set.Icc (E₀ - δ₀) (E₀ + δ₀), ∀ y ∈ Set.Icc (-δ₀) δ₀,
          ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Metric.ball ((2 * S.m : ℝ) : ℂ) eps_eff) →
        ∀ k_up : ℂ → Vec2 → ℝ → CVec2,
          (∀ θ : ℝ, Measurable (fun p : ℂ × Vec2 => k_up p.1 p.2 θ)) →
          (∀ P ∈ ball2 rP_loc, ∀ θ : ℝ,
            DifferentiableOn ℂ (fun z => (k_up z P θ).1) (Metric.ball (E₀ : ℂ) (2 * δ₀)) ∧
            DifferentiableOn ℂ (fun z => (k_up z P θ).2) (Metric.ball (E₀ : ℂ) (2 * δ₀)) ∧
            ∀ z ∈ Metric.ball (E₀ : ℂ) (2 * δ₀), cnorm2 (k_up z P θ) ≤ r₁) →
          (∀ P ∈ ball2 rP_loc, ∀ θ : ℝ, ∀ z ∈ slitDisk (2 * S.m) eps_eff,
            z ∈ Metric.ball (E₀ : ℂ) (2 * δ₀) → 0 < z.im → complexBoostK S.m z P (θ : ℂ) = k_up z P θ) →
          ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP_loc →
          ∀ θ₁ θ₂ : ℝ,
            ∃ (h : ℂ → ℂ) (ρ : ℝ × Vec2 → ℂ),
              ContinuousOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
                (Set.Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Set.Icc (-δ₀) δ₀) ∧
              IntegrableOn ρ (Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2)) S.μ_S ∧
              ∀ p ∈ Set.Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Set.Ioc 0 δ₀,
                A_main χ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ) =
                  h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) +
                  ∫ q in Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2),
                    ρ q / ((q.1 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ∂S.μ_S) := by
    intro rP_loc hrP_loc hrP_loc_le
    have hsub_max : ball2 rP_loc ⊆ ball2 rP_max := fun P hP => lt_of_lt_of_le hP (hrP_loc_le.trans hrP_le_max)
    have hsub_sq : ball2 rP_loc ⊆ ball2 (Real.sqrt (eps_max * (4 * S.m + eps_max))) :=
      fun P hP => lt_of_lt_of_le hP (hrP_loc_le.trans hrP_le_sqrt)
    have hslit_sub : slitDisk (2 * S.m) eps_eff ⊆ slitDisk (2 * S.m) eps_max :=
      fun z hz => ⟨Metric.ball_subset_ball heps_le_max hz.1, hz.2⟩
    have hball_rs0 : Metric.ball ((2 * S.m : ℝ) : ℂ) eps_eff ⊆ Metric.ball ((2 * S.m : ℝ) : ℂ) r_s0 :=
      Metric.ball_subset_ball heps_le_rs0
    exact sec6_measure_polydisk_slit_holo_and_local_cauchy
      S.m B₁ eps_eff rP_loc r_c r₁ C_A S.hm_pos hB₁_gt heps_eff hrP_loc hr₁ hr₁_lt hCA S.μ_R S.μ_S
      (fun z P θ => complexBoostK S.m z P (θ : ℂ))
      (fun θ => hk_meas (θ : ℂ))
      (fun P hP θ =>
        ⟨(hk_slit P (hsub_sq hP) (θ : ℂ) (hθ_strip θ)).1.mono hslit_sub,
         (hk_slit P (hsub_sq hP) (θ : ℂ) (hθ_strip θ)).2.1.mono hslit_sub⟩)
      (fun z hz P hP θ => (hk_slit P (hsub_sq hP) (θ : ℂ) (hθ_strip θ)).2.2 z (hslit_sub hz))
      R_α ν_α
      (fun α P hP => (hR_holo α P (hsub_max hP)).mono hball_rs0)
      hR_meas
      (fun α z hz =>
        let h := hR_bd α z (hball_rs0 hz)
        ⟨h.1.mono_set hsub_max,
         (setIntegral_mono_set h.1.norm (Eventually.of_forall fun _ => norm_nonneg _) hsub_max.eventuallyLE).trans h.2⟩)
      hν_meas
      (fun α =>
        let h := hν_bd α
        let hsub : Set.Icc (2 * S.m) B₁ ×ˢ ball2 rP_loc ⊆ Set.Icc (2 * S.m) B₁ ×ˢ ball2 rP_max :=
          Set.prod_mono_right hsub_max
        ⟨h.1.mono_set hsub,
         (setIntegral_mono_set h.1.norm (Eventually.of_forall fun _ => norm_nonneg _) hsub.eventuallyLE).trans h.2⟩)
  have hW45_at : ∀ rP_loc : ℝ, 0 < rP_loc → rP_loc ≤ rP_eff →
      (∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP_loc →
        ∀ θ₁ θ₂ : ℝ, DifferentiableOn ℂ (fun z => A_reg χ z (θ₁ : ℂ) (θ₂ : ℂ)) (slitDisk (2 * S.m) eps_eff)) ∧
      (∀ (E₀ δ₀ : ℝ), 0 < δ₀ →
        (∀ x ∈ Set.Icc (E₀ - δ₀) (E₀ + δ₀), ∀ y ∈ Set.Icc (-δ₀) δ₀,
          ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Metric.ball ((2 * S.m : ℝ) : ℂ) eps_eff) →
        ∀ k_up : ℂ → Vec2 → ℝ → CVec2,
          (∀ θ : ℝ, Measurable (fun p : ℂ × Vec2 => k_up p.1 p.2 θ)) →
          (∀ P ∈ ball2 rP_loc, ∀ θ : ℝ,
            DifferentiableOn ℂ (fun z => (k_up z P θ).1) (Metric.ball (E₀ : ℂ) (2 * δ₀)) ∧
            DifferentiableOn ℂ (fun z => (k_up z P θ).2) (Metric.ball (E₀ : ℂ) (2 * δ₀)) ∧
            ∀ z ∈ Metric.ball (E₀ : ℂ) (2 * δ₀), cnorm2 (k_up z P θ) ≤ r₁) →
          (∀ P ∈ ball2 rP_loc, ∀ θ : ℝ, ∀ z ∈ slitDisk (2 * S.m) eps_eff,
            z ∈ Metric.ball (E₀ : ℂ) (2 * δ₀) → 0 < z.im → complexBoostK S.m z P (θ : ℂ) = k_up z P θ) →
          ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP_loc →
          ∀ θ₁ θ₂ : ℝ,
            ∃ h_reg : ℂ → ℂ,
              ContinuousOn (fun p : ℝ × ℝ => h_reg ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
                (Set.Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Set.Icc (-δ₀) δ₀) ∧
              ∀ p ∈ Set.Icc (E₀ - δ₀) (E₀ + δ₀) ×ˢ Set.Ioc 0 δ₀,
                A_reg χ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ) =
                  h_reg ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ∧
      (∀ (δ r_z : ℝ), 0 < δ → 0 < r_z →
        ∀ (U_z : Set ℂ), IsOpen U_z → U_z ⊆ Metric.ball ((2 * S.m : ℝ) : ℂ) eps_eff →
        ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (∀ x ∈ tsupport φ, Metric.closedBall (x : ℂ) r_z ⊆ U_z) →
        ∀ (χ : Vec2 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP_loc →
        ∀ k_up : ℂ → Vec2 → ℂ → CVec2,
          (∀ w ∈ complexStrip δ, Measurable (fun p : ℂ × Vec2 => k_up p.1 p.2 w)) →
          (∀ P ∈ ball2 rP_loc, ∀ w ∈ complexStrip δ,
            DifferentiableOn ℂ (fun z => (k_up z P w).1) U_z ∧
            DifferentiableOn ℂ (fun z => (k_up z P w).2) U_z) →
          (∀ z ∈ U_z, ∀ P ∈ ball2 rP_loc,
            DifferentiableOn ℂ (fun w => (k_up z P w).1) (complexStrip δ) ∧
            DifferentiableOn ℂ (fun w => (k_up z P w).2) (complexStrip δ)) →
          (∀ z ∈ U_z, ∀ P ∈ ball2 rP_loc, ∀ w ∈ complexStrip δ, cnorm2 (k_up z P w) ≤ r₁) →
          (∀ z ∈ U_z, 0 < z.im → ∀ P ∈ ball2 rP_loc, ∀ θ : ℝ,
            complexBoostK S.m z P (θ : ℂ) = k_up z P (θ : ℂ)) →
          ∃ bdLimit_reg : ℂ → ℂ → ℂ,
            (∀ θ₁ θ₂ : ℝ,
              Tendsto (fun ε : ℝ => ∫ x : ℝ, (φ x : ℂ) * A_reg χ ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds (bdLimit_reg (θ₁ : ℂ) (θ₂ : ℂ)))) ∧
            (∀ w₁ ∈ complexStrip δ, DifferentiableOn ℂ (bdLimit_reg w₁) (complexStrip δ)) ∧
            (∀ w₂ ∈ complexStrip δ, DifferentiableOn ℂ (fun w₁ => bdLimit_reg w₁ w₂) (complexStrip δ))) := by
    intro rP_loc hrP_loc hrP_loc_le
    have hsub_max : ball2 rP_loc ⊆ ball2 rP_max := fun P hP => lt_of_lt_of_le hP (hrP_loc_le.trans hrP_le_max)
    have hsub_sq : ball2 rP_loc ⊆ ball2 (Real.sqrt (eps_max * (4 * S.m + eps_max))) :=
      fun P hP => lt_of_lt_of_le hP (hrP_loc_le.trans hrP_le_sqrt)
    have hslit_sub : slitDisk (2 * S.m) eps_eff ⊆ slitDisk (2 * S.m) eps_max :=
      fun z hz => ⟨Metric.ball_subset_ball heps_le_max hz.1, hz.2⟩
    have hball_rs0 : Metric.ball ((2 * S.m : ℝ) : ℂ) eps_eff ⊆ Metric.ball ((2 * S.m : ℝ) : ℂ) r_s0 :=
      Metric.ball_subset_ball heps_le_rs0
    exact sec6_regular_spectral_part_slit_box_and_boundary
      S.m S.B eps_eff rP_loc r_c r₁ C_A S.hm_pos S.hB_gt heps_eff hrP_loc hr₁ hr₁_lt hCA S.μ_S
      (complexBoostK S.m)
      (fun θ => hk_meas (θ : ℂ))
      (fun P hP θ =>
        ⟨(hk_slit P (hsub_sq hP) (θ : ℂ) (hθ_strip θ)).1.mono hslit_sub,
         (hk_slit P (hsub_sq hP) (θ : ℂ) (hθ_strip θ)).2.1.mono hslit_sub⟩)
      (fun z hz P hP θ => (hk_slit P (hsub_sq hP) (θ : ℂ) (hθ_strip θ)).2.2 z (hslit_sub hz))
      R_Sα hRS_meas
      (fun α q hq => (hRS_holo α q ⟨hq.1, hsub_max hq.2⟩).mono hball_rs0)
      (fun α z hz =>
        let h := hRS_bd α z (hball_rs0 hz)
        let hsub : Set.Icc (2 * S.m) S.B ×ˢ ball2 rP_loc ⊆ Set.Icc (2 * S.m) S.B ×ˢ ball2 rP_max :=
          Set.prod_mono_right hsub_max
        ⟨h.1.mono_set hsub,
         (setIntegral_mono_set h.1.norm (Eventually.of_forall fun _ => norm_nonneg _) hsub.eventuallyLE).trans h.2⟩)
  -- Helper: integrability of `φ * A_main` and `φ * A_reg` for small `ε > 0`.
  have hint_both : ∀ (I₀ : Set ℝ) (rP₀ : ℝ), rP₀ ≤ rP_eff → IsPhysicalPatch S.m eps_eff I₀ rP₀ →
      ∀ χ : Vec2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ →
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I₀ →
      ∀ θ₁ θ₂ : ℝ, ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε ≤ η →
        Integrable (fun x : ℝ => (φ x : ℂ) * A_main χ ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ)) volume ∧
        Integrable (fun x : ℝ => (φ x : ℂ) * A_reg χ ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ)) volume ∧
        (∀ x : ℝ, (φ x : ℂ) * lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J χ
            ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ) =
          (φ x : ℂ) * A_main χ ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ) +
          (φ x : ℂ) * A_reg χ ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ)) := by
    intro I₀ rP₀ hrP₀ hpatch χ hχ_sm hχ_supp hχ_sub φ hφ_sm hφ_supp hφ_sub θ₁ θ₂
    obtain ⟨η, hη, hη_ball⟩ :=
      exists_margin_of_compact_subset_Ioo heps_eff hφ_supp.isCompact (hφ_sub.trans hpatch.2.2.1)
    refine ⟨η, hη, fun ε hε0 hεη => ?_⟩
    have hslit_φ : ∀ x ∈ tsupport φ, ((x : ℂ) + (ε : ℂ) * Complex.I) ∈ slitDisk (2 * S.m) eps_eff := by
      intro x hx
      refine ⟨hη_ball x hx ((x : ℂ) + (ε : ℂ) * Complex.I) (by
        have hsub : ((x : ℂ) + (ε : ℂ) * Complex.I) - (x : ℂ) = (ε : ℂ) * Complex.I := by ring
        rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
        exact hεη), fun hbad => ?_⟩
      have him : (((x : ℂ) + (ε : ℂ) * Complex.I)).im = ε := by simp
      linarith [hbad.1]
    have hχ_eff : tsupport χ ⊆ ball2 rP_eff := hχ_sub.trans fun P hP => lt_of_lt_of_le hP hrP₀
    have hmain_int := ((hW39b_at rP_eff hrP_eff le_rfl).2.1 χ hχ_sm hχ_supp hχ_eff
      φ hφ_sm hφ_supp θ₁ θ₂ ε hε0 hslit_φ).2.2
    have hreg_cont := continuous_mul_slit_slice hφ_sm
      ((hW45_at rP_eff hrP_eff le_rfl).1 χ hχ_sm hχ_supp hχ_eff θ₁ θ₂) hslit_φ
    have hreg_supp : HasCompactSupport (fun x : ℝ => (φ x : ℂ) *
        A_reg χ ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ)) :=
      (hφ_supp.comp_left Complex.ofReal_zero).mul_right
    have hreg_int : Integrable (fun x : ℝ => (φ x : ℂ) *
        A_reg χ ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ)) volume :=
      hreg_cont.integrable_of_hasCompactSupport hreg_supp
    refine ⟨hmain_int, hreg_int, fun x => ?_⟩
    by_cases hx : x ∈ tsupport φ
    · rw [hA_split rP₀ hrP₀ χ hχ_sm hχ_supp hχ_sub _ (hslit_φ x hx) θ₁ θ₂, mul_add]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  refine ⟨eps_eff, rP_eff, heps_eff, heps_le_half, hrP_eff, ?_, ?_, ?_⟩
  · -- Part (1): All-angle off-cut integrability
    intro I₀ rP₀ hrP₀ hpatch χ hχ_sm hχ_supp hχ_sub φ hφ_sm hφ_supp hφ_sub θ₁ θ₂
    obtain ⟨η, hη, hη_int⟩ := hint_both I₀ rP₀ hrP₀ hpatch χ hχ_sm hχ_supp hχ_sub φ hφ_sm hφ_supp hφ_sub θ₁ θ₂
    filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
    obtain ⟨h1, h2, heq⟩ := hη_int ε hε.1 hε.2.le
    exact (h1.add h2).congr (Eventually.of_forall fun x => (heq x).symm)
  · -- Part (2): Boundary limit + separate angular strip holomorphy
    intro I₀ rP₀ hrP₀ hpatch χ hχ_sm hχ_supp hχ_sub φ hφ_sm hφ_supp hφ_sub
    obtain ⟨rP₁, hrP₁, hrP₁_lt, hχ_sub₁⟩ := exists_strict_subball_of_tsupport hpatch.2.2.2.1 hχ_supp hχ_sub
    have hpatch_max : IsPhysicalPatch S.m eps_max I₀ rP₀ :=
      ⟨hpatch.1, hpatch.2.1, hpatch.2.2.1.trans (Set.Ioo_subset_Ioo_right (by linarith)),
       hpatch.2.2.2.1, hpatch.2.2.2.2⟩
    obtain ⟨r_z0, hr_z0, _, hk_up_z0, hk_up_w0, hk_up_bd0, hk_up_agree0⟩ :=
      hk_patch I₀ rP₀ hpatch_max (tsupport φ) hφ_supp.isCompact hφ_sub rP₁ hrP₁ hrP₁_lt
    obtain ⟨η, hη, hη_ball⟩ :=
      exists_margin_of_compact_subset_Ioo heps_eff hφ_supp.isCompact (hφ_sub.trans hpatch.2.2.1)
    let r_z : ℝ := min (r_z0 / 2) (η / 2)
    have hr_z : 0 < r_z := lt_min (half_pos hr_z0) (half_pos hη)
    let U_z0 : Set ℂ := ⋃ x ∈ tsupport φ, Metric.ball (x : ℂ) r_z0
    let U_z : Set ℂ := U_z0 ∩ Metric.ball ((2 * S.m : ℝ) : ℂ) eps_eff
    have hU_open : IsOpen U_z :=
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball).inter Metric.isOpen_ball
    have hU_ball : U_z ⊆ Metric.ball ((2 * S.m : ℝ) : ℂ) eps_eff := Set.inter_subset_right
    have hU_sub0 : U_z ⊆ U_z0 := Set.inter_subset_left
    have hcover : ∀ x ∈ tsupport φ, Metric.closedBall (x : ℂ) r_z ⊆ U_z := by
      intro x hx z hz
      rw [Metric.mem_closedBall, Complex.dist_eq] at hz
      refine ⟨Set.mem_biUnion hx (by
        rw [Metric.mem_ball, Complex.dist_eq]
        exact lt_of_le_of_lt hz (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_z0))),
        hη_ball x hx z (hz.trans (le_trans (min_le_right _ _) (half_le_self hη.le)))⟩
    have hrP₁_le_eff : rP₁ ≤ rP_eff := hrP₁_lt.le.trans hrP₀
    have hsub_max₁ : ball2 rP₁ ⊆ ball2 rP_max := fun P hP => lt_of_lt_of_le hP (hrP₁_le_eff.trans hrP_le_max)
    have hball_rs0 : Metric.ball ((2 * S.m : ℝ) : ℂ) eps_eff ⊆ Metric.ball ((2 * S.m : ℝ) : ℂ) r_s0 :=
      Metric.ball_subset_ball heps_le_rs0
    obtain ⟨bd_main, hbd_main_lim, hbd_main_2, hbd_main_1⟩ :=
      sec6_polydisk_boundary_limit_and_angular_holo
        S.m B₁ eps_eff rP₁ r_c r₁ C_A 1 r_z S.hm_pos hB₁_gt heps_eff hrP₁ hr₁ hr₁_lt hCA
        zero_lt_one hr_z S.μ_R S.μ_S U_z hU_open hU_ball φ hφ_sm hφ_supp hcover
        χ hχ_sm hχ_supp hχ_sub₁ (complexBoostK S.m) (complexBoostKUp S.m)
        (fun w _ => hk_up_meas w)
        (fun P hP w hw =>
          ⟨(hk_up_z0 P hP w hw).1.mono hU_sub0, (hk_up_z0 P hP w hw).2.mono hU_sub0⟩)
        (fun z hz P hP => hk_up_w0 z (hU_sub0 hz) P hP)
        (fun z hz P hP w hw => hk_up_bd0 z (hU_sub0 hz) P hP w hw)
        (fun z hz him P hP θ => hk_up_agree0 z (hU_sub0 hz) P hP (θ : ℂ) (hθ_strip θ) him)
        R_α hR_meas
        (fun α P hP => (hR_holo α P (hsub_max₁ hP)).mono hball_rs0)
        (fun α z hz =>
          let h := hR_bd α z (hball_rs0 hz)
          ⟨h.1.mono_set hsub_max₁,
           (setIntegral_mono_set h.1.norm (Eventually.of_forall fun _ => norm_nonneg _) hsub_max₁.eventuallyLE).trans h.2⟩)
        ν_α hν_meas
        (fun α =>
          let h := hν_bd α
          let hsub : Set.Icc (2 * S.m) B₁ ×ˢ ball2 rP₁ ⊆ Set.Icc (2 * S.m) B₁ ×ˢ ball2 rP_max :=
            Set.prod_mono_right hsub_max₁
          ⟨h.1.mono_set hsub,
           (setIntegral_mono_set h.1.norm (Eventually.of_forall fun _ => norm_nonneg _) hsub.eventuallyLE).trans h.2⟩)
    obtain ⟨bd_reg, hbd_reg_lim, hbd_reg_2, hbd_reg_1⟩ :=
      (hW45_at rP₁ hrP₁ hrP₁_le_eff).2.2 1 r_z zero_lt_one hr_z U_z hU_open hU_ball
        φ hφ_sm hφ_supp hcover χ hχ_sm hχ_supp hχ_sub₁ (complexBoostKUp S.m)
        (fun w _ => hk_up_meas w)
        (fun P hP w hw =>
          ⟨(hk_up_z0 P hP w hw).1.mono hU_sub0, (hk_up_z0 P hP w hw).2.mono hU_sub0⟩)
        (fun z hz P hP => hk_up_w0 z (hU_sub0 hz) P hP)
        (fun z hz P hP w hw => hk_up_bd0 z (hU_sub0 hz) P hP w hw)
        (fun z hz him P hP θ => hk_up_agree0 z (hU_sub0 hz) P hP (θ : ℂ) (hθ_strip θ) him)
    refine ⟨fun w₁ w₂ => bd_main w₁ w₂ + bd_reg w₁ w₂, 1, zero_lt_one, ?_,
      fun w₁ hw₁ => (hbd_main_2 w₁ hw₁).add (hbd_reg_2 w₁ hw₁),
      fun w₂ hw₂ => (hbd_main_1 w₂ hw₂).add (hbd_reg_1 w₂ hw₂)⟩
    intro θ₁ θ₂
    obtain ⟨η', hη', hη'_int⟩ := hint_both I₀ rP₀ hrP₀ hpatch χ hχ_sm hχ_supp hχ_sub φ hφ_sm hφ_supp hφ_sub θ₁ θ₂
    refine ((hbd_main_lim θ₁ θ₂).add (hbd_reg_lim θ₁ θ₂)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hη'] with ε hε
    obtain ⟨h1, h2, heq⟩ := hη'_int ε hε.1 hε.2.le
    change (∫ x : ℝ, (φ x : ℂ) * A_main χ ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ)) +
      (∫ x : ℝ, (φ x : ℂ) * A_reg χ ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ)) = _
    rw [← integral_add h1 h2]
    exact integral_congr_ae (Eventually.of_forall fun x => (heq x).symm)
  · -- Part (3): Slit-disk holomorphy + local Cauchy splitting
    intro I₀ rP₀ θ hrP₀ hpatch χ hχ_sm hχ_supp hχ_sub
    have hχ_eff : tsupport χ ⊆ ball2 rP_eff := hχ_sub.trans fun P hP => lt_of_lt_of_le hP hrP₀
    have hslit_diff : DifferentiableOn ℂ (fun z : ℂ =>
        lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J χ z (θ : ℂ) (θ : ℂ))
        (slitDisk (2 * S.m) eps_eff) := by
      have hsum := ((hW39b_at rP_eff hrP_eff le_rfl).1 χ hχ_sm hχ_supp hχ_eff θ θ).add
        ((hW45_at rP_eff hrP_eff le_rfl).1 χ hχ_sm hχ_supp hχ_eff θ θ)
      exact hsum.congr fun z hz => hA_split rP₀ hrP₀ χ hχ_sm hχ_supp hχ_sub z hz θ θ
    obtain ⟨rP₁, hrP₁, hrP₁_lt, hχ_sub₁⟩ := exists_strict_subball_of_tsupport hpatch.2.2.2.1 hχ_supp hχ_sub
    have hrP₁_le_eff : rP₁ ≤ rP_eff := hrP₁_lt.le.trans hrP₀
    obtain ⟨E₀, hE₀⟩ := hpatch.2.1
    obtain ⟨ρ_I, hρ_I, hball_I⟩ := Metric.isOpen_iff.mp hpatch.1 E₀ hE₀
    have hE₀_mem : E₀ ∈ Set.Ioo (2 * S.m) (2 * S.m + eps_eff) := hpatch.2.2.1 hE₀
    have hpatch_max : IsPhysicalPatch S.m eps_max I₀ rP₀ :=
      ⟨hpatch.1, hpatch.2.1, hpatch.2.2.1.trans (Set.Ioo_subset_Ioo_right (by linarith)),
       hpatch.2.2.2.1, hpatch.2.2.2.2⟩
    obtain ⟨r_z, hr_z, _, hk_up_z, _, hk_up_bd, hk_up_agree⟩ :=
      hk_patch I₀ rP₀ hpatch_max {E₀} isCompact_singleton (Set.singleton_subset_iff.mpr hE₀) rP₁ hrP₁ hrP₁_lt
    let δ₀ : ℝ := min (min (ρ_I / 4) (r_z / 4)) (min ((E₀ - 2 * S.m) / 4) ((2 * S.m + eps_eff - E₀) / 4))
    have hδ₀ : 0 < δ₀ :=
      lt_min (lt_min (by positivity) (by positivity)) (lt_min (by linarith [hE₀_mem.1]) (by linarith [hE₀_mem.2]))
    have hδ₀_ρ : δ₀ ≤ ρ_I / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ₀_rz : δ₀ ≤ r_z / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ₀_lo : δ₀ ≤ (E₀ - 2 * S.m) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ₀_hi : δ₀ ≤ (2 * S.m + eps_eff - E₀) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hball_sub_U : Metric.ball (E₀ : ℂ) (2 * δ₀) ⊆ ⋃ x ∈ ({E₀} : Set ℝ), Metric.ball (x : ℂ) r_z := by
      intro z hz
      exact Set.mem_biUnion (Set.mem_singleton E₀) (Metric.ball_subset_ball (by linarith) hz)
    have hbox_ball : ∀ x ∈ Set.Icc (E₀ - δ₀) (E₀ + δ₀), ∀ y ∈ Set.Icc (-δ₀) δ₀,
        ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Metric.ball ((2 * S.m : ℝ) : ℂ) eps_eff := by
      intro x hx y hy
      rw [Metric.mem_ball, Complex.dist_eq]
      have hrew : ((x : ℂ) + (y : ℂ) * Complex.I) - ((2 * S.m : ℝ) : ℂ) =
          ((x - 2 * S.m : ℝ) : ℂ) + (y : ℂ) * Complex.I := by push_cast; ring
      rw [hrew]
      have hnorm : ‖((x - 2 * S.m : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ≤ |x - 2 * S.m| + |y| := by
        calc _ ≤ ‖((x - 2 * S.m : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |x - 2 * S.m| + |y| := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by linarith [hx.1])] at hnorm
      have haby : |y| ≤ δ₀ := abs_le.mpr ⟨hy.1, hy.2⟩
      linarith [hx.2]
    obtain ⟨h_main, ρ_sp, hh_main_cont, hρ_int, hmain_eq⟩ :=
      (hW39b_at rP₁ hrP₁ hrP₁_le_eff).2.2 E₀ δ₀ hδ₀ (by linarith) (by linarith) hbox_ball
        (fun z P θ' => complexBoostKUp S.m z P (θ' : ℂ))
        (fun θ' => hk_up_meas (θ' : ℂ))
        (fun P hP θ' =>
          ⟨(hk_up_z P hP (θ' : ℂ) (hθ_strip θ')).1.mono hball_sub_U,
           (hk_up_z P hP (θ' : ℂ) (hθ_strip θ')).2.mono hball_sub_U,
           fun z hz => hk_up_bd z (hball_sub_U hz) P hP (θ' : ℂ) (hθ_strip θ')⟩)
        (fun P hP θ' z _ hz him => hk_up_agree z (hball_sub_U hz) P hP (θ' : ℂ) (hθ_strip θ') him)
        χ hχ_sm hχ_supp hχ_sub₁ θ θ
    obtain ⟨h_reg, hh_reg_cont, hreg_eq⟩ :=
      (hW45_at rP₁ hrP₁ hrP₁_le_eff).2.1 E₀ δ₀ hδ₀ hbox_ball
        (fun z P θ' => complexBoostKUp S.m z P (θ' : ℂ))
        (fun θ' => hk_up_meas (θ' : ℂ))
        (fun P hP θ' =>
          ⟨(hk_up_z P hP (θ' : ℂ) (hθ_strip θ')).1.mono hball_sub_U,
           (hk_up_z P hP (θ' : ℂ) (hθ_strip θ')).2.mono hball_sub_U,
           fun z hz => hk_up_bd z (hball_sub_U hz) P hP (θ' : ℂ) (hθ_strip θ')⟩)
        (fun P hP θ' z _ hz him => hk_up_agree z (hball_sub_U hz) P hP (θ' : ℂ) (hθ_strip θ') him)
        χ hχ_sm hχ_supp hχ_sub₁ θ θ
    refine ⟨hslit_diff, E₀ - 2 * δ₀, E₀ + 2 * δ₀, E₀, δ₀, hδ₀,
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      fun x hx => hball_I (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]),
      hbox_ball, B₁, S.μ_S, inferInstance, fun z => h_main z + h_reg z, ρ_sp,
      hh_main_cont.add hh_reg_cont, hρ_int, fun p hp => ?_⟩
    have hp_slit : ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∈ slitDisk (2 * S.m) eps_eff := by
      refine ⟨hbox_ball p.1 hp.1 p.2 ⟨by linarith [hp.2.1], hp.2.2⟩, fun hbad => ?_⟩
      have him : (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)).im = p.2 := by simp
      linarith [hbad.1, hp.2.1]
    rw [hA_split rP₀ hrP₀ χ hχ_sm hχ_supp hχ_sub _ hp_slit θ θ, hmain_eq p hp, hreg_eq p hp]
    ring

end IsingNontrivialScattering.Proofs
