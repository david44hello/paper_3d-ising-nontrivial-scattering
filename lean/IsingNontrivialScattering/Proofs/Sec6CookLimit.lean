-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec6HilbertFourPoint
import IsingNontrivialScattering.Proofs.Sec3ClippedSlabProp
import IsingNontrivialScattering.Proofs.Sec4WeakMajorantAndQuadric
import IsingNontrivialScattering.Proofs.Sec6CommutatorDecay
import IsingNontrivialScattering.Proofs.Sec6CommutatorShell
import IsingNontrivialScattering.Proofs.Sec6CookSource
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators ContDiff Classical
open Filter Topology MeasureTheory

/-! ### Section 6.2: Mass-Shell Reduction and Asymptotic Cook Limit (Lemma 6.2)

Proves Lemma 6.2 (`sec6_cook_limit_of_spinPair`) directly from `SpinPairFieldLimit`,
`sec6_disjoint_velocity_commutator_decay`, `sec6_orderedPairTest_schwartz_and_ordered`,
`sec3_klein_gordon_ibp_halfspace`, `S.hb_norm_e1`, and `sec4_radial_bump_complex_quadric`.
The uniform-in-time bound comes from unit time steps, each `O((1 + |τ|)⁻²)` by exchanging the two
fields, and the limit extends from tensor products to all symbols by density in Schwartz space. -/

/-! #### Multiplication and integration in Schwartz space -/

/-- Derivatives of a slice of a function on a product. -/
private lemma iteratedFDeriv_slice {P V F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : P × V → F} (hG : ContDiff ℝ ∞ G) (n : ℕ) (p : P) (x : V) :
    iteratedFDeriv ℝ n (fun y : V => G (p, y)) x =
      (iteratedFDeriv ℝ n G (p, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ P V) := by
  have hshift : ContDiff ℝ ∞ (fun z : P × V => G (z + (p, 0))) :=
    hG.comp (contDiff_id.add contDiff_const)
  have h1 : (fun y : V => G (p, y)) =
      (fun z : P × V => G (z + (p, 0))) ∘ ContinuousLinearMap.inr ℝ P V := by
    funext y; simp
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ hshift x
    (i := n) (by exact_mod_cast le_top), iteratedFDeriv_comp_add_right]
  simp

private lemma norm_comp_inr_le {P V F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => P × V) F) :
    ‖A.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ P V)‖ ≤ ‖A‖ := by
  refine (A.norm_compContinuousLinearMap_le _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ P V

/-- Multiplication by a smooth function with polynomially bounded derivatives, with an explicit
constant. -/
private lemma seminorm_mul_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (k n N : ℕ)
    (g : V → ℂ) (Φ Ψ : SchwartzMap V ℂ) (B : ℝ) (hB : 0 ≤ B) (hg : ContDiff ℝ ∞ g)
    (hbd : ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ B * (1 + ‖x‖) ^ N)
    (hΨ : ∀ x, Ψ x = g x * Φ x) :
    SchwartzMap.seminorm ℂ k n Ψ ≤ 2 ^ n * 2 ^ (k + N) * B *
      (Finset.Iic (k + N, n)).sup (schwartzSeminormFamily ℂ V ℂ) Φ := by
  set s : ℝ := (Finset.Iic (k + N, n)).sup (schwartzSeminormFamily ℂ V ℂ) Φ with hs
  have hs0 : 0 ≤ s := apply_nonneg _ _
  refine Ψ.seminorm_le_bound ℂ k n (by positivity) fun x => ?_
  have hfun : (Ψ : V → ℂ) = fun x => g x * Φ x := funext hΨ
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (1 + ‖x‖) ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ *
        ‖iteratedFDeriv ℝ (n - i) Φ x‖) ≤ (n.choose i : ℝ) * (2 ^ (k + N) * B * s) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k + N, n))
      (k := k + N) (n := n - i) le_rfl (Nat.sub_le _ _) Φ x
    have h2 := hbd i hin x
    have hx : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
    calc (1 + ‖x‖) ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ *
          ‖iteratedFDeriv ℝ (n - i) Φ x‖)
        ≤ (1 + ‖x‖) ^ k * ((n.choose i : ℝ) * (B * (1 + ‖x‖) ^ N) *
          ‖iteratedFDeriv ℝ (n - i) Φ x‖) := by gcongr
      _ = (n.choose i : ℝ) * B * ((1 + ‖x‖) ^ (k + N) * ‖iteratedFDeriv ℝ (n - i) Φ x‖) := by
          rw [pow_add]; ring
      _ ≤ (n.choose i : ℝ) * B * (2 ^ (k + N) * s) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n Ψ x‖
      ≤ (1 + ‖x‖) ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i g x‖ * ‖iteratedFDeriv ℝ (n - i) Φ x‖ := by
        rw [hfun]
        gcongr
        · linarith
        · exact norm_iteratedFDeriv_mul_le hg (Φ.smooth ⊤) x (by exact_mod_cast le_top)
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 ^ (k + N) * B * s) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ = _ := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring

/-- Uniform bound for multiplication by the slices of a temperate function. -/
private lemma seminorm_slice_mul_le {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {G : P × V → ℂ} (hG : G.HasTemperateGrowth)
    (k n : ℕ) : ∃ (C : ℝ) (N : ℕ) (r : ℕ × ℕ), 0 ≤ C ∧ ∀ (p : P) (Φ Ψ : SchwartzMap V ℂ),
      (∀ x, Ψ x = G (p, x) * Φ x) → SchwartzMap.seminorm ℂ k n Ψ ≤
        C * (1 + ‖p‖) ^ N * (Finset.Iic r).sup (schwartzSeminormFamily ℂ V ℂ) Φ := by
  obtain ⟨N, C, hC, hbd⟩ := hG.norm_iteratedFDeriv_le_uniform n
  refine ⟨2 ^ n * 2 ^ (k + N) * C, N, (k + N, n), by positivity, fun p Φ Ψ hΨ => ?_⟩
  have hsm : ContDiff ℝ ∞ (fun x : V => G (p, x)) := hG.1.comp (contDiff_prodMk_right p)
  have h := seminorm_mul_le k n N (fun x => G (p, x)) Φ Ψ (C * (1 + ‖p‖) ^ N) (by positivity) hsm
    (fun i hi x => ?_) hΨ
  · refine h.trans (le_of_eq ?_); ring
  · rw [iteratedFDeriv_slice hG.1]
    refine (norm_comp_inr_le _).trans ((hbd i hi (p, x)).trans ?_)
    rw [mul_assoc, ← mul_pow]
    gcongr
    have : ‖(p, x)‖ ≤ ‖p‖ + ‖x‖ := by
      rw [Prod.norm_def]; exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg p, norm_nonneg x, mul_nonneg (norm_nonneg p) (norm_nonneg x)]

/-- Lipschitz dependence on the parameter of multiplication by slices of a temperate function. -/
private lemma seminorm_slice_sub_mul_le {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {G : P × V → ℂ} (hG : G.HasTemperateGrowth)
    (k n : ℕ) : ∃ (C : ℝ) (N : ℕ) (r : ℕ × ℕ), 0 ≤ C ∧ ∀ (p q : P) (Φ Ψ : SchwartzMap V ℂ),
      (∀ x, Ψ x = (G (p, x) - G (q, x)) * Φ x) → SchwartzMap.seminorm ℂ k n Ψ ≤
        C * (1 + ‖p‖ + ‖q‖) ^ N * ‖p - q‖ *
          (Finset.Iic r).sup (schwartzSeminormFamily ℂ V ℂ) Φ := by
  obtain ⟨N, C, hC, hbd⟩ := hG.norm_iteratedFDeriv_le_uniform (n + 1)
  refine ⟨2 ^ n * 2 ^ (k + N) * C, N, (k + N, n), by positivity, fun p q Φ Ψ hΨ => ?_⟩
  have hsm : ∀ p : P, ContDiff ℝ ∞ (fun x : V => G (p, x)) :=
    fun p => hG.1.comp (contDiff_prodMk_right p)
  have h := seminorm_mul_le k n N (fun x => G (p, x) - G (q, x)) Φ Ψ
    (C * (1 + ‖p‖ + ‖q‖) ^ N * ‖p - q‖) (by positivity) ((hsm p).sub (hsm q))
    (fun i hi x => ?_) hΨ
  · refine h.trans (le_of_eq ?_); ring
  · have hsub : iteratedFDeriv ℝ i (fun x => G (p, x) - G (q, x)) x =
        (iteratedFDeriv ℝ i G (p, x) - iteratedFDeriv ℝ i G (q, x)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ P V) := by
      have h1 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := i) (x := x)
        ((hsm p).of_le (m := i) (by exact_mod_cast le_top)).contDiffAt
        ((hsm q).of_le (m := i) (by exact_mod_cast le_top)).contDiffAt
      have h2 : iteratedFDeriv ℝ i (fun x => G (p, x) - G (q, x)) x =
          iteratedFDeriv ℝ i (fun x => G (p, x)) x - iteratedFDeriv ℝ i (fun x => G (q, x)) x := h1
      rw [h2, iteratedFDeriv_slice hG.1, iteratedFDeriv_slice hG.1]
      ext v
      simp
    rw [hsub]
    refine (norm_comp_inr_le _).trans ?_
    have hdiff : ∀ z : P × V, DifferentiableAt ℝ (iteratedFDeriv ℝ i G) z := fun z =>
      (hG.1.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top i)) z
    have hmem : ∀ r : P, ‖r‖ ≤ ‖p‖ + ‖q‖ → (r, x) ∈ Metric.closedBall (0 : P × V)
        (‖p‖ + ‖q‖ + ‖x‖) := fun r hr => by
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le (by linarith [norm_nonneg x]) (by linarith [norm_nonneg p, norm_nonneg q])
    have hmv := (convex_closedBall (0 : P × V) (‖p‖ + ‖q‖ + ‖x‖)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := iteratedFDeriv ℝ i G) (C := C * (1 + (‖p‖ + ‖q‖ + ‖x‖)) ^ N)
      (fun z _ => hdiff z) (fun z hz => ?_)
      (hmem q (by linarith [norm_nonneg p])) (hmem p (by linarith [norm_nonneg q]))
    · refine hmv.trans ?_
      have hpq : ‖((p, x) : P × V) - (q, x)‖ = ‖p - q‖ := by
        rw [Prod.mk_sub_mk, sub_self, Prod.norm_def]; simp
      rw [hpq]
      have hle : (1 + (‖p‖ + ‖q‖ + ‖x‖)) ^ N ≤ (1 + ‖p‖ + ‖q‖) ^ N * (1 + ‖x‖) ^ N := by
        rw [← mul_pow]
        gcongr
        nlinarith [norm_nonneg p, norm_nonneg q, norm_nonneg x,
          mul_nonneg (norm_nonneg p) (norm_nonneg x), mul_nonneg (norm_nonneg q) (norm_nonneg x)]
      calc C * (1 + (‖p‖ + ‖q‖ + ‖x‖)) ^ N * ‖p - q‖
          ≤ C * ((1 + ‖p‖ + ‖q‖) ^ N * (1 + ‖x‖) ^ N) * ‖p - q‖ := by gcongr
        _ = _ := by ring
    · rw [norm_fderiv_iteratedFDeriv]
      refine (hbd (i + 1) (by omega) z).trans ?_
      have := mem_closedBall_zero_iff.mp hz
      gcongr

/-- A Schwartz-valued integral: integrating a family with integrable seminorms gives a Schwartz
function, with the expected seminorm bound. -/
private lemma exists_schwartz_integral {V Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace Ω] {μ : Measure Ω} (F : Ω → SchwartzMap V ℂ) (b : ℕ → ℕ → Ω → ℝ)
    (hb : ∀ k n, Integrable (b k n) μ)
    (hF : ∀ k n u, SchwartzMap.seminorm ℂ k n (F u) ≤ b k n u)
    (hmeas : ∀ n x, AEStronglyMeasurable (fun u => iteratedFDeriv ℝ n (F u) x) μ) :
    ∃ Ψ : SchwartzMap V ℂ, (∀ x, Ψ x = ∫ u, F u x ∂μ) ∧
      ∀ k n, SchwartzMap.seminorm ℂ k n Ψ ≤ ∫ u, b k n u ∂μ := by
  have hpt : ∀ k n u x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (F u) x‖ ≤ b k n u := fun k n u x =>
    ((F u).le_seminorm ℂ k n x).trans (hF k n u)
  have hpt0 : ∀ n u x, ‖iteratedFDeriv ℝ n (F u) x‖ ≤ b 0 n u := fun n u x => by
    simpa using hpt 0 n u x
  have hint : ∀ n x, Integrable (fun u => iteratedFDeriv ℝ n (F u) x) μ := fun n x =>
    (hb 0 n).mono' (hmeas n x) (Eventually.of_forall fun u => hpt0 n u x)
  set p : V → FormalMultilinearSeries ℝ V ℂ := fun x n => ∫ u, iteratedFDeriv ℝ n (F u) x ∂μ
    with hp
  have hderiv : ∀ n x, HasFDerivAt (fun y => p y n) (p x (n + 1)).curryLeft x := by
    intro n x
    have hdiff : ∀ u y, HasFDerivAt (fun y => iteratedFDeriv ℝ n (F u) y)
        (iteratedFDeriv ℝ (n + 1) (F u) y).curryLeft y := by
      intro u y
      have h1 := (((F u).smooth ⊤).differentiable_iteratedFDeriv
        (m := n) (by exact_mod_cast ENat.natCast_lt_top n) y).hasFDerivAt
      rw [fderiv_iteratedFDeriv] at h1
      exact h1
    have hcurry : (p x (n + 1)).curryLeft =
        ∫ u, (iteratedFDeriv ℝ (n + 1) (F u) x).curryLeft ∂μ := by
      let Lc : (V [×(n + 1)]→L[ℝ] ℂ) →L[ℝ] (V →L[ℝ] V [×n]→L[ℝ] ℂ) :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V)
          ℂ).toContinuousLinearEquiv.toContinuousLinearMap
      exact (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
        (Fₗ := V →L[ℝ] V [×n]→L[ℝ] ℂ) Lc
        (hint (n + 1) x)).symm
    rw [hcurry]
    change HasFDerivAt (fun y => ∫ u, iteratedFDeriv ℝ n (F u) y ∂μ) _ x
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) (bound := b 0 (n + 1))
      (F' := fun y u => (iteratedFDeriv ℝ (n + 1) (F u) y).curryLeft)
      Filter.univ_mem (Eventually.of_forall fun y => hmeas n y) (hint n x) ?_ ?_ (hb 0 (n + 1)) ?_
    · exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V)
        ℂ).continuous.comp_aestronglyMeasurable (hmeas (n + 1) x)
    · refine Eventually.of_forall fun u y _ => ?_
      rw [ContinuousMultilinearMap.curryLeft_norm]
      exact hpt0 (n + 1) u y
    · exact Eventually.of_forall fun u y _ => hdiff u y
  have hts : HasFTaylorSeriesUpTo ∞ (fun x => ∫ u, F u x ∂μ) p := by
    refine ⟨fun x => ?_, fun n _ x => hderiv n x, fun n _ => ?_⟩
    · have := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ℂ 0).integral_comp_comm
        (hint 0 x)
      simp only [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_zero_apply] at this
      rw [this]
      rfl
    · exact continuous_iff_continuousAt.mpr fun x => (hderiv n x).continuousAt
  have hcd : ContDiff ℝ ∞ (fun x => ∫ u, F u x ∂μ) := hts.contDiff
  have hiter : ∀ n x, iteratedFDeriv ℝ n (fun x => ∫ u, F u x ∂μ) x =
      ∫ u, iteratedFDeriv ℝ n (F u) x ∂μ := fun n x =>
    (hts.eq_iteratedFDeriv (by exact_mod_cast le_top) x).symm
  have hbound : ∀ k n x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => ∫ u, F u x ∂μ) x‖ ≤
      ∫ u, b k n u ∂μ := by
    intro k n x
    rw [hiter]
    calc ‖x‖ ^ k * ‖∫ u, iteratedFDeriv ℝ n (F u) x ∂μ‖
        ≤ ‖x‖ ^ k * ∫ u, ‖iteratedFDeriv ℝ n (F u) x‖ ∂μ := by
          gcongr; exact norm_integral_le_integral_norm _
      _ = ∫ u, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (F u) x‖ ∂μ := (integral_const_mul _ _).symm
      _ ≤ _ := integral_mono ((hint n x).norm.const_mul _) (hb k n) fun u => hpt k n u x
  refine ⟨⟨fun x => ∫ u, F u x ∂μ, hcd, fun k n => ⟨_, hbound k n⟩⟩, fun x => rfl, fun k n => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k n _ ?_ (hbound k n)
  exact integral_nonneg fun u => (apply_nonneg _ _).trans (hF k n u)

/-- Schwartz-valued integral of the slices of a temperate function. -/
private lemma exists_schwartz_slice_integral {P V Ω : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace Ω] {μ : Measure Ω}
    {G : P × V → ℂ} (hG : G.HasTemperateGrowth) (Φ : SchwartzMap V ℂ) (a : Ω → P) (w : Ω → ℂ)
    (ha : AEStronglyMeasurable a μ) (hw : AEStronglyMeasurable w μ) (κ : ℕ → ℕ → P → ℝ)
    (hκ : ∀ k n p (Ψ : SchwartzMap V ℂ), (∀ x, Ψ x = G (p, x) * Φ x) →
      SchwartzMap.seminorm ℂ k n Ψ ≤ κ k n p)
    (hint : ∀ k n, Integrable (fun u => ‖w u‖ * κ k n (a u)) μ) :
    ∃ Ψ : SchwartzMap V ℂ, (∀ x, Ψ x = ∫ u, w u * (G (a u, x) * Φ x) ∂μ) ∧
      ∀ k n, SchwartzMap.seminorm ℂ k n Ψ ≤ ∫ u, ‖w u‖ * κ k n (a u) ∂μ := by
  have hsl : ∀ p : P, (fun x : V => G (p, x)).HasTemperateGrowth := fun p =>
    hG.comp (f := fun x : V => (p, x)) (by
      have h1 : (fun x : V => ((p, x) : P × V)) =
          fun x => ((p, 0) : P × V) + ContinuousLinearMap.inr ℝ P V x := by funext x; simp
      rw [h1]; fun_prop)
  set Gs : P → SchwartzMap V ℂ := fun p => SchwartzMap.smulLeftCLM ℂ (fun x => G (p, x)) Φ with hGs
  have hGs_apply : ∀ p x, Gs p x = G (p, x) * Φ x := fun p x => by
    simp [hGs, SchwartzMap.smulLeftCLM_apply_apply (hsl p)]
  have hJ : ContDiff ℝ ∞ (fun z : P × V => G z * Φ z.2) :=
    hG.1.mul ((Φ.smooth ⊤).comp contDiff_snd)
  have hcont : ∀ n x, Continuous fun p => iteratedFDeriv ℝ n (Gs p) x := by
    intro n x
    have h1 : (fun p => iteratedFDeriv ℝ n (Gs p) x) = fun p =>
        (iteratedFDeriv ℝ n (fun z : P × V => G z * Φ z.2) (p, x)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ P V) := by
      funext p
      rw [← iteratedFDeriv_slice hJ n p x]
      congr 1
      funext y
      exact hGs_apply p y
    rw [h1]
    exact (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n => ContinuousLinearMap.inr ℝ P V)).continuous.comp
      ((hJ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp (by fun_prop))
  obtain ⟨Ψ, hΨ, hsem⟩ := exists_schwartz_integral (μ := μ) (fun u => w u • Gs (a u))
    (fun k n u => ‖w u‖ * κ k n (a u)) hint
    (fun k n u => by
      rw [map_smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hκ k n _ _ (hGs_apply _)) (norm_nonneg _))
    (fun n x => by
      have h1 : (fun u => iteratedFDeriv ℝ n (w u • Gs (a u)) x) =
          fun u => w u • iteratedFDeriv ℝ n (Gs (a u)) x := by
        funext u
        exact iteratedFDeriv_const_smul_apply (((Gs (a u)).smooth ⊤).of_le
          (by exact_mod_cast le_top)).contDiffAt
      rw [h1]
      exact hw.smul ((hcont n x).comp_aestronglyMeasurable ha))
  refine ⟨Ψ, fun x => ?_, hsem⟩
  rw [hΨ x]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp [hGs_apply]

/-- The tensor product of two Schwartz functions is a Schwartz function. -/
private lemma exists_schwartz_tensor {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] (f : SchwartzMap V₁ ℂ) (g : SchwartzMap V₂ ℂ) :
    ∃ Ψ : SchwartzMap (V₁ × V₂) ℂ, ∀ x y, Ψ (x, y) = f x * g y := by
  have hf : ContDiff ℝ ∞ (fun z : V₁ × V₂ => f z.1) := (f.smooth ⊤).comp contDiff_fst
  have hg : ContDiff ℝ ∞ (fun z : V₁ × V₂ => g z.2) := (g.smooth ⊤).comp contDiff_snd
  have hfn : ∀ i (z : V₁ × V₂), ‖iteratedFDeriv ℝ i (fun z : V₁ × V₂ => f z.1) z‖ ≤
      ‖iteratedFDeriv ℝ i f z.1‖ := fun i z => by
    have h1 := ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.fst ℝ V₁ V₂)
      (f.smooth ⊤) z (i := i) (by exact_mod_cast le_top)
    change ‖iteratedFDeriv ℝ i (f ∘ ContinuousLinearMap.fst ℝ V₁ V₂) z‖ ≤ _
    rw [h1]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun _ _ => ContinuousLinearMap.norm_fst_le ℝ V₁ V₂)
  have hgn : ∀ i (z : V₁ × V₂), ‖iteratedFDeriv ℝ i (fun z : V₁ × V₂ => g z.2) z‖ ≤
      ‖iteratedFDeriv ℝ i g z.2‖ := fun i z => by
    have h1 := ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.snd ℝ V₁ V₂)
      (g.smooth ⊤) z (i := i) (by exact_mod_cast le_top)
    change ‖iteratedFDeriv ℝ i (g ∘ ContinuousLinearMap.snd ℝ V₁ V₂) z‖ ≤ _
    rw [h1]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun _ _ => ContinuousLinearMap.norm_snd_le ℝ V₁ V₂)
  refine ⟨⟨fun z => f z.1 * g z.2, hf.mul hg, fun k n => ?_⟩, fun x y => rfl⟩
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    (SchwartzMap.seminorm ℂ k i f * SchwartzMap.seminorm ℂ 0 (n - i) g +
      SchwartzMap.seminorm ℂ 0 i f * SchwartzMap.seminorm ℂ k (n - i) g), fun z => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hf hg z
    (by exact_mod_cast le_top : (n : WithTop ℕ∞) ≤ ∞)) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have f1 := f.le_seminorm ℂ k i z.1
  have f0 := f.le_seminorm ℂ 0 i z.1
  have g1 := g.le_seminorm ℂ k (n - i) z.2
  have g0 := g.le_seminorm ℂ 0 (n - i) z.2
  rw [pow_zero, one_mul] at f0 g0
  have hz : ‖z‖ ^ k ≤ ‖z.1‖ ^ k + ‖z.2‖ ^ k := by
    rw [Prod.norm_def]
    rcases max_cases ‖z.1‖ ‖z.2‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      linarith [pow_nonneg (norm_nonneg z.1) k, pow_nonneg (norm_nonneg z.2) k]
  calc ‖z‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z : V₁ × V₂ => f z.1) z‖ *
        ‖iteratedFDeriv ℝ (n - i) (fun z : V₁ × V₂ => g z.2) z‖)
      ≤ (‖z.1‖ ^ k + ‖z.2‖ ^ k) * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f z.1‖ *
        ‖iteratedFDeriv ℝ (n - i) g z.2‖) := by gcongr; exacts [hfn i z, hgn (n - i) z]
    _ = (n.choose i : ℝ) * ((‖z.1‖ ^ k * ‖iteratedFDeriv ℝ i f z.1‖) *
          ‖iteratedFDeriv ℝ (n - i) g z.2‖ + ‖iteratedFDeriv ℝ i f z.1‖ *
          (‖z.2‖ ^ k * ‖iteratedFDeriv ℝ (n - i) g z.2‖)) := by ring
    _ ≤ _ := by gcongr

/-! #### Finite sums of tensor products are dense -/

/-- The linear span of tensor products inside the Schwartz space of a product. -/
private noncomputable def tensorSpan (V₁ V₂ : Type*) [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] : Submodule ℂ (SchwartzMap (V₁ × V₂) ℂ) :=
  Submodule.span ℂ {Ψ | ∃ (f : SchwartzMap V₁ ℂ) (g : SchwartzMap V₂ ℂ),
    ∀ x y, Ψ (x, y) = f x * g y}

/-- Euclidean model of a finite-dimensional space. -/
private abbrev EuModel (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

/-- The character `x ↦ exp (2 π i ⟪ξ, T x⟫)`, with `T` the Euclidean model map. -/
private noncomputable def character {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (z : EuModel V × V) : ℂ :=
  Complex.exp (((2 * Real.pi * inner ℝ z.1 (toEuclidean z.2) : ℝ) : ℂ) * Complex.I)

/-- Characters are jointly of temperate growth. -/
private lemma hasTemperateGrowth_character {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : (character (V := V)).HasTemperateGrowth := by
  have h1 : (fun z : EuModel V × V => z.1).HasTemperateGrowth :=
    (ContinuousLinearMap.fst ℝ (EuModel V) V).hasTemperateGrowth
  have h2 : (fun z : EuModel V × V => (toEuclidean z.2 : EuModel V)).HasTemperateGrowth :=
    ((toEuclidean : V ≃L[ℝ] EuModel V).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ (EuModel V) V)).hasTemperateGrowth
  have hinner : (fun z : EuModel V × V => (inner ℝ z.1 (toEuclidean z.2) : ℝ)).HasTemperateGrowth :=
    ContinuousLinearMap.bilinear_hasTemperateGrowth (innerSL ℝ) h1 h2
  exact Complex.hasTemperateGrowth_exp_mul_I.comp ((Function.HasTemperateGrowth.const
    (2 * Real.pi)).mul hinner)

private lemma norm_character {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (z : EuModel V × V) : ‖character z‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma character_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ξ : EuModel V) (x y : V) :
    character (ξ, x + y) = character (ξ, x) * character (ξ, y) := by
  simp only [character]
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← mul_add, ← inner_add_right, ← map_add]

/-- Slices of temperate functions are temperate. -/
private lemma hasTemperateGrowth_slice {P V F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : P × V → F} (hG : G.HasTemperateGrowth) (p : P) :
    (fun x : V => G (p, x)).HasTemperateGrowth := by
  have h := hG.comp ((Function.HasTemperateGrowth.const ((p, 0) : P × V)).add
    (ContinuousLinearMap.inr ℝ P V).hasTemperateGrowth)
  have h2 : (fun x : V => G (p, x)) =
      G ∘ ((fun _ : V => ((p, 0) : P × V)) + ⇑(ContinuousLinearMap.inr ℝ P V)) := by
    funext x; simp
  rw [h2]; exact h

/-- Fourier inversion on a finite-dimensional space, written with characters. -/
private lemma exists_character_representation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (M : SchwartzMap V ℂ) :
    ∃ g : SchwartzMap (EuModel V) ℂ, ∀ x : V, M x = ∫ ξ, g ξ * character (ξ, x) := by
  let M' : SchwartzMap (EuModel V) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEuclidean : V ≃L[ℝ] EuModel V).symm M
  refine ⟨FourierTransform.fourier M', fun x => ?_⟩
  have h1 : FourierTransformInv.fourierInv (FourierTransform.fourier M') = M' :=
    FourierPair.fourierInv_fourier_eq M'
  have h2 : M x = M' (toEuclidean x) := by simp [M']
  rw [h2]
  conv_lhs => rw [← h1, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [smul_eq_mul, character]
  rw [mul_comm]

/-- Integrating a function of a simple function against an integrable weight gives a finite sum. -/
private lemma integral_mul_simpleFunc {Ω P : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : SimpleFunc Ω P) (w : Ω → ℂ) (hw : Integrable w μ) (c : P → ℂ) :
    ∫ u, w u * c (s u) ∂μ = ∑ v ∈ s.range, (∫ u in s ⁻¹' {v}, w u ∂μ) * c v := by
  have hpt : ∀ u, w u * c (s u) = ∑ v ∈ s.range, (s ⁻¹' {v}).indicator w u * c v := by
    intro u
    rw [Finset.sum_eq_single (s u)]
    · rw [Set.indicator_of_mem (by simp)]
    · intro v _ hv
      rw [Set.indicator_of_notMem (by simpa using fun h => hv h.symm), zero_mul]
    · intro h; exact absurd (s.mem_range_self u) h
  simp_rw [hpt]
  rw [integral_finsetSum _ fun v _ => (hw.indicator (s.measurableSet_fiber v)).mul_const _]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [integral_mul_const, integral_indicator (s.measurableSet_fiber v)]

/-- A sequence of simple functions tending pointwise to the identity with a norm bound. -/
private lemma exists_simpleFunc_tendsto_id (Eu : Type*) [NormedAddCommGroup Eu]
    [NormedSpace ℝ Eu] [FiniteDimensional ℝ Eu] [MeasurableSpace Eu] [BorelSpace Eu] :
    ∃ s : ℕ → SimpleFunc Eu Eu, (∀ ξ, Tendsto (fun j => s j ξ) atTop (nhds ξ)) ∧
      ∀ j ξ, ‖s j ξ‖ ≤ 2 * ‖ξ‖ := by
  have : ProperSpace Eu := FiniteDimensional.proper_real Eu
  refine ⟨fun j => SimpleFunc.approxOn id measurable_id Set.univ 0 (Set.mem_univ _) j,
    fun ξ => SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ _) (by simp), fun j ξ => ?_⟩
  have := SimpleFunc.norm_approxOn_zero_le (measurable_id (α := Eu)) (Set.mem_univ (0 : Eu)) ξ j
  simpa [two_mul] using this

/-- Schwartz decay beats any polynomial weight. -/
private lemma integrable_schwartz_mul_pow {Eu : Type*} [NormedAddCommGroup Eu]
    [InnerProductSpace ℝ Eu] [FiniteDimensional ℝ Eu] [MeasurableSpace Eu] [BorelSpace Eu]
    (g : SchwartzMap Eu ℂ) (N : ℕ) :
    Integrable (fun ξ => ‖g ξ‖ * (3 * (1 + ‖ξ‖ ^ 2)) ^ N) := by
  have ht : (fun ξ : Eu => (((3 * (1 + ‖ξ‖ ^ 2)) ^ N : ℝ) : ℂ)).HasTemperateGrowth := by
    have h1 : (fun ξ : Eu => (3 * (1 + ‖ξ‖ ^ 2) : ℝ)).HasTemperateGrowth := by fun_prop
    exact Complex.hasTemperateGrowth_ofReal.comp (h1.pow _)
  refine ((SchwartzMap.smulLeftCLM ℂ (fun ξ : Eu => (((3 * (1 + ‖ξ‖ ^ 2)) ^ N : ℝ) : ℂ))
    g).integrable (μ := volume)).norm.congr (Eventually.of_forall fun ξ => ?_)
  simp only [SchwartzMap.smulLeftCLM_apply_apply ht, norm_smul]
  rw [mul_comm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Replacing the frequency by a simple approximation gives a small error in the Schwartz
topology. -/
private lemma exists_character_error {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (Φ : SchwartzMap V ℂ) (g : SchwartzMap (EuModel V) ℂ)
    (s : ℕ → SimpleFunc (EuModel V) (EuModel V))
    (hs : ∀ ξ, Tendsto (fun j => s j ξ) atTop (nhds ξ)) (hsn : ∀ j ξ, ‖s j ξ‖ ≤ 2 * ‖ξ‖) :
    ∃ Ψ : ℕ → SchwartzMap V ℂ, (∀ j x, Ψ j x =
        ∫ ξ, g ξ * ((character (ξ, x) - character (s j ξ, x)) * Φ x)) ∧
      ∀ k n, Tendsto (fun j => SchwartzMap.seminorm ℂ k n (Ψ j)) atTop (nhds 0) := by
  have hGtemp : (fun q : (EuModel V × EuModel V) × V =>
      character (q.1.1, q.2) - character (q.1.2, q.2)).HasTemperateGrowth := by
    have h1 : (fun q : (EuModel V × EuModel V) × V =>
        character (q.1.1, q.2)).HasTemperateGrowth :=
      hasTemperateGrowth_character.comp (((ContinuousLinearMap.fst ℝ (EuModel V) (EuModel V)).comp
        (ContinuousLinearMap.fst ℝ (EuModel V × EuModel V) V)).prod
        (ContinuousLinearMap.snd ℝ (EuModel V × EuModel V) V)).hasTemperateGrowth
    have h2 : (fun q : (EuModel V × EuModel V) × V =>
        character (q.1.2, q.2)).HasTemperateGrowth :=
      hasTemperateGrowth_character.comp (((ContinuousLinearMap.snd ℝ (EuModel V) (EuModel V)).comp
        (ContinuousLinearMap.fst ℝ (EuModel V × EuModel V) V)).prod
        (ContinuousLinearMap.snd ℝ (EuModel V × EuModel V) V)).hasTemperateGrowth
    exact h1.sub h2
  choose C N r hC hbd using fun k n =>
    seminorm_slice_sub_mul_le (hasTemperateGrowth_character (V := V)) k n
  let κ : ℕ → ℕ → EuModel V × EuModel V → ℝ := fun k n p =>
    C k n * (1 + ‖p.1‖ + ‖p.2‖) ^ N k n * ‖p.1 - p.2‖ *
      (Finset.Iic (r k n)).sup (schwartzSeminormFamily ℂ V ℂ) Φ
  have hκcont : ∀ k n, Continuous (κ k n) := fun k n => by simp only [κ]; fun_prop
  have hκ0 : ∀ k n p, 0 ≤ κ k n p := fun k n p =>
    mul_nonneg (mul_nonneg (mul_nonneg (hC k n) (by positivity)) (norm_nonneg _))
      (apply_nonneg _ _)
  let dom : ℕ → ℕ → EuModel V → ℝ := fun k n ξ =>
    (‖g ξ‖ * (3 * (1 + ‖ξ‖ ^ 2)) ^ (N k n + 1)) *
      (C k n * (Finset.Iic (r k n)).sup (schwartzSeminormFamily ℂ V ℂ) Φ)
  have hdom_le : ∀ k n j ξ, ‖‖g ξ‖ * κ k n (ξ, s j ξ)‖ ≤ dom k n ξ := by
    intro k n j ξ
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hκ0 k n _))]
    have h1 := hsn j ξ
    have h2 : 1 + ‖ξ‖ + ‖s j ξ‖ ≤ 3 * (1 + ‖ξ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖ξ‖ - 1), norm_nonneg ξ]
    have h3 : ‖ξ - s j ξ‖ ≤ 3 * (1 + ‖ξ‖ ^ 2) := by
      have := norm_sub_le ξ (s j ξ)
      nlinarith [sq_nonneg (‖ξ‖ - 1), norm_nonneg ξ]
    have h4 : (0 : ℝ) ≤ (Finset.Iic (r k n)).sup (schwartzSeminormFamily ℂ V ℂ) Φ :=
      apply_nonneg _ _
    have h5 := hC k n
    calc ‖g ξ‖ * κ k n (ξ, s j ξ)
        ≤ ‖g ξ‖ * (C k n * (3 * (1 + ‖ξ‖ ^ 2)) ^ N k n * (3 * (1 + ‖ξ‖ ^ 2)) *
          (Finset.Iic (r k n)).sup (schwartzSeminormFamily ℂ V ℂ) Φ) := by
          simp only [κ]; gcongr
      _ = dom k n ξ := by simp only [dom]; ring
  have hdom_int : ∀ k n, Integrable (dom k n) := fun k n =>
    (integrable_schwartz_mul_pow g (N k n + 1)).mul_const _
  have hmeas : ∀ j, AEStronglyMeasurable
      (fun ξ => ((ξ, s j ξ) : EuModel V × EuModel V)) volume := fun j =>
    (measurable_id.prodMk (s j).measurable).aestronglyMeasurable
  have hint : ∀ j k n, Integrable (fun ξ => ‖g ξ‖ * κ k n (ξ, s j ξ)) := fun j k n =>
    (hdom_int k n).mono' (g.continuous.norm.aestronglyMeasurable.mul
      ((hκcont k n).comp_aestronglyMeasurable (hmeas j))) (Eventually.of_forall (hdom_le k n j))
  choose Ψ hΨ hΨsem using fun j => exists_schwartz_slice_integral hGtemp Φ
    (fun ξ => ((ξ, s j ξ) : EuModel V × EuModel V)) g (hmeas j) g.continuous.aestronglyMeasurable κ
    (fun k n p Ψ hΨ => hbd k n p.1 p.2 Φ Ψ hΨ) (hint j)
  refine ⟨Ψ, hΨ, fun k n => ?_⟩
  have hI : Tendsto (fun j => ∫ ξ, ‖g ξ‖ * κ k n (ξ, s j ξ)) atTop
      (nhds (∫ _ : EuModel V, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (dom k n) (fun j => (hint j k n).1)
      (hdom_int k n) (fun j => Eventually.of_forall (hdom_le k n j))
      (Eventually.of_forall fun ξ => ?_)
    have h1 : Tendsto (fun j => ((ξ, s j ξ) : EuModel V × EuModel V)) atTop (nhds (ξ, ξ)) :=
      tendsto_const_nhds.prodMk_nhds (hs ξ)
    have h2 := (((hκcont k n).tendsto (ξ, ξ)).comp h1).const_mul ‖g ξ‖
    have h3 : κ k n (ξ, ξ) = 0 := by simp [κ]
    simpa [h3] using h2
  rw [integral_zero] at hI
  exact squeeze_zero (fun j => apply_nonneg _ _) (fun j => hΨsem j k n) hI

/-- If a subspace contains all characters cut off by `Φ`, its closure contains `Φ M` for every
Schwartz function `M`. -/
private lemma mul_mem_closure_of_characters {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (Φ M Θ : SchwartzMap V ℂ) (hΘ : ∀ x, Θ x = Φ x * M x)
    (W : Submodule ℂ (SchwartzMap V ℂ))
    (hW : ∀ ξ : EuModel V, ∃ Ψ ∈ W, ∀ x, Ψ x = character (ξ, x) * Φ x) :
    Θ ∈ closure (W : Set (SchwartzMap V ℂ)) := by
  obtain ⟨g, hg⟩ := exists_character_representation M
  choose Ch hCh_mem hCh using hW
  obtain ⟨s, hs, hsn⟩ := exists_simpleFunc_tendsto_id (EuModel V)
  obtain ⟨Ψ, hΨ, hΨ0⟩ := exists_character_error Φ g s hs hsn
  have hgint : Integrable (g : EuModel V → ℂ) := g.integrable
  have hcont : ∀ x : V, Continuous fun v : EuModel V => character (v, x) := fun x =>
    hasTemperateGrowth_character.1.continuous.comp (by fun_prop)
  have hexp_int : ∀ x : V, ∀ s' : EuModel V → EuModel V, Measurable s' →
      Integrable (fun ξ => g ξ * character (s' ξ, x)) := fun x s' hs' =>
    hgint.mul_bdd (c := 1) ((hcont x).measurable.comp hs').aestronglyMeasurable
      (Eventually.of_forall fun ξ => (norm_character _).le)
  have hdiff : ∀ j, Θ - Ψ j = ∑ v ∈ (s j).range, (∫ ξ in s j ⁻¹' {v}, g ξ) • Ch v := by
    intro j
    ext x
    have hΘx : Θ x = (∫ ξ, g ξ * character (ξ, x)) * Φ x := by
      rw [hΘ, hg x, mul_comm]
    have hΨx : Ψ j x = (∫ ξ, g ξ * character (ξ, x)) * Φ x -
        (∫ ξ, g ξ * character (s j ξ, x)) * Φ x := by
      have h0 : Integrable (fun ξ => g ξ * character (ξ, x)) := hexp_int x id measurable_id
      rw [hΨ j x, ← sub_mul, ← integral_sub h0 (hexp_int x _ (s j).measurable),
        ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      ring
    have hsum : (∑ v ∈ (s j).range, (∫ ξ in s j ⁻¹' {v}, g ξ) • Ch v) x =
        ∑ v ∈ (s j).range, (∫ ξ in s j ⁻¹' {v}, g ξ) * (character (v, x) * Φ x) := by
      rw [sum_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [smul_apply, hCh v x, smul_eq_mul]
    rw [hsum, sub_apply, hΘx, hΨx, sub_sub_cancel,
      integral_mul_simpleFunc (s j) g hgint (fun v => character (v, x)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hmem : ∀ j, Θ - Ψ j ∈ W := fun j => by
    rw [hdiff j]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (hCh_mem v)
  have hlim : Tendsto (fun j => Θ - Ψ j) atTop (nhds Θ) := by
    rw [(schwartz_withSeminorms ℂ V ℂ).tendsto_nhds]
    rintro ⟨k, n⟩ ε hε
    filter_upwards [(hΨ0 k n).eventually (gt_mem_nhds hε)] with j hj
    have h4 : Θ - Ψ j - Θ = -Ψ j := by abel
    rw [h4, map_neg_eq_map]
    exact hj
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hmem)

/-- A Schwartz function times a tensor product cutoff is a limit of finite sums of tensor
products. -/
private lemma mul_tensor_mem_closure {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    (z₁ : SchwartzMap V₁ ℂ) (z₂ : SchwartzMap V₂ ℂ) (M Θ : SchwartzMap (V₁ × V₂) ℂ)
    (hΘ : ∀ x y, Θ (x, y) = z₁ x * z₂ y * M (x, y)) :
    Θ ∈ closure (tensorSpan V₁ V₂ : Set (SchwartzMap (V₁ × V₂) ℂ)) := by
  obtain ⟨Φ, hΦ⟩ := exists_schwartz_tensor z₁ z₂
  refine mul_mem_closure_of_characters Φ M Θ (fun ⟨x, y⟩ => by rw [hΘ, hΦ]) _ fun ξ => ?_
  have hsl := hasTemperateGrowth_slice (hasTemperateGrowth_character (V := V₁ × V₂)) ξ
  have h1 : (fun x : V₁ => character (ξ, ((x, 0) : V₁ × V₂))).HasTemperateGrowth :=
    hsl.comp (ContinuousLinearMap.inl ℝ V₁ V₂).hasTemperateGrowth
  have h2 : (fun y : V₂ => character (ξ, ((0, y) : V₁ × V₂))).HasTemperateGrowth :=
    hsl.comp (ContinuousLinearMap.inr ℝ V₁ V₂).hasTemperateGrowth
  obtain ⟨Ψ, hΨ⟩ := exists_schwartz_tensor
    (SchwartzMap.smulLeftCLM ℂ (fun x => character (ξ, ((x, 0) : V₁ × V₂))) z₁)
    (SchwartzMap.smulLeftCLM ℂ (fun y => character (ξ, ((0, y) : V₁ × V₂))) z₂)
  refine ⟨Ψ, Submodule.subset_span ⟨_, _, hΨ⟩, ?_⟩
  rintro ⟨x, y⟩
  have hmul : character (ξ, (x, y)) =
      character (ξ, ((x, 0) : V₁ × V₂)) * character (ξ, ((0, y) : V₁ × V₂)) := by
    rw [← character_add]; simp
  rw [hΨ, hΦ, hmul, SchwartzMap.smulLeftCLM_apply_apply h1,
    SchwartzMap.smulLeftCLM_apply_apply h2]
  simp only [smul_eq_mul]; ring

/-- A smooth compactly supported function equal to one at the origin. -/
private lemma exists_bump_at_zero (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ f : V → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f 0 = 1 := by
  obtain ⟨f, -, hf2, hf3, -, hf5⟩ := exists_contDiff_tsupport_subset (E := V) (n := ⊤)
    (s := Set.univ) (x := 0) Filter.univ_mem
  exact ⟨fun x => (f x : ℂ), Complex.ofRealCLM.contDiff.comp hf3,
    hf2.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero, by simp [hf5]⟩

/-- Dilation cutoffs `z₁ (h x) z₂ (h y)` are jointly temperate. -/
private lemma hasTemperateGrowth_dilation {V₁ V : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [NormedAddCommGroup V] [NormedSpace ℝ V] {z : V → ℂ}
    (hz : z.HasTemperateGrowth) (L : V₁ →L[ℝ] V) :
    (fun q : ℝ × V₁ => z (q.1 • L q.2)).HasTemperateGrowth :=
  hz.comp ((ContinuousLinearMap.fst ℝ ℝ V₁).hasTemperateGrowth.smul
    (L.comp (ContinuousLinearMap.snd ℝ ℝ V₁)).hasTemperateGrowth)

/-- Dilates of smooth compactly supported functions are Schwartz functions. -/
private lemma exists_schwartz_dilate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {h : ℝ} (hh : h ≠ 0) :
    ∃ F : SchwartzMap V ℂ, ∀ x, F x = f (h • x) :=
  ⟨(hfc.comp_homeomorph (Homeomorph.smulOfNeZero _ hh)).toSchwartzMap
    (show ContDiff ℝ ∞ (fun x => f (h • x)) from hf.comp (contDiff_id.const_smul h)), fun _ => rfl⟩

/-- Finite sums of tensor products are dense in the Schwartz space of a product. -/
private lemma dense_tensorSpan (V₁ V₂ : Type*) [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] :
    Dense (tensorSpan V₁ V₂ : Set (SchwartzMap (V₁ × V₂) ℂ)) := by
  obtain ⟨z₁, hz₁, hz₁c, hz₁0⟩ := exists_bump_at_zero V₁
  obtain ⟨z₂, hz₂, hz₂c, hz₂0⟩ := exists_bump_at_zero V₂
  intro M
  have hGtemp : (fun q : ℝ × (V₁ × V₂) => z₁ (q.1 • q.2.1) * z₂ (q.1 • q.2.2)).HasTemperateGrowth :=
    (hasTemperateGrowth_dilation (hz₁c.hasTemperateGrowth hz₁)
      (ContinuousLinearMap.fst ℝ V₁ V₂)).mul
      (hasTemperateGrowth_dilation (hz₂c.hasTemperateGrowth hz₂)
      (ContinuousLinearMap.snd ℝ V₁ V₂))
  have hslice := fun h : ℝ => hasTemperateGrowth_slice hGtemp h
  let Mh : ℝ → SchwartzMap (V₁ × V₂) ℂ := fun h =>
    SchwartzMap.smulLeftCLM ℂ (fun x : V₁ × V₂ => z₁ (h • x.1) * z₂ (h • x.2)) M
  have hMh_apply : ∀ h x, Mh h x = z₁ (h • x.1) * z₂ (h • x.2) * M x := fun h x =>
    SchwartzMap.smulLeftCLM_apply_apply (hslice h) M x
  have hseq : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun j : ℕ => Mh (1 / ((j : ℝ) + 1))) atTop (nhds M) := by
    rw [(schwartz_withSeminorms ℂ (V₁ × V₂) ℂ).tendsto_nhds]
    rintro ⟨k, n⟩ ε hε
    obtain ⟨C, N, r, hC, hbd⟩ := seminorm_slice_sub_mul_le hGtemp k n
    have hz : Tendsto (fun j : ℕ => C * (1 + ‖1 / ((j : ℝ) + 1)‖ + ‖(0 : ℝ)‖) ^ N *
        ‖1 / ((j : ℝ) + 1) - 0‖ *
          (Finset.Iic r).sup (schwartzSeminormFamily ℂ (V₁ × V₂) ℂ) M) atTop
        (nhds (C * (1 + ‖(0 : ℝ)‖ + ‖(0 : ℝ)‖) ^ N * ‖(0 : ℝ) - 0‖ *
          (Finset.Iic r).sup (schwartzSeminormFamily ℂ (V₁ × V₂) ℂ) M)) :=
      (((((hseq.norm.const_add 1).add_const _).pow N).const_mul C).mul
        (hseq.sub_const 0).norm).mul_const _
    have hz0 : C * (1 + ‖(0 : ℝ)‖ + ‖(0 : ℝ)‖) ^ N * ‖(0 : ℝ) - 0‖ *
          (Finset.Iic r).sup (schwartzSeminormFamily ℂ (V₁ × V₂) ℂ) M = 0 := by simp
    rw [hz0] at hz
    filter_upwards [hz.eventually (gt_mem_nhds hε)] with j hj
    refine lt_of_le_of_lt (hbd (1 / ((j : ℝ) + 1)) 0 M (Mh (1 / ((j : ℝ) + 1)) - M) fun x => ?_) hj
    rw [sub_apply, hMh_apply]
    simp [hz₁0, hz₂0, sub_mul]
  refine isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun j => ?_)
  have hj : (1 / ((j : ℝ) + 1)) ≠ 0 := by positivity
  obtain ⟨F₁, hF₁⟩ := exists_schwartz_dilate hz₁ hz₁c hj
  obtain ⟨F₂, hF₂⟩ := exists_schwartz_dilate hz₂ hz₂c hj
  refine mul_tensor_mem_closure F₁ F₂ M _ fun x y => ?_
  rw [hMh_apply, hF₁, hF₂]

/-! #### Special temperate functions and cutoffs -/

/-- The smooth step function has temperate growth. -/
private lemma hasTemperateGrowth_smoothTransition :
    Real.smoothTransition.HasTemperateGrowth := by
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hsupp : HasCompactSupport (fderiv ℝ Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx => ?_
    rcases lt_or_ge x 0 with h | h
    · have : Real.smoothTransition =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [this.fderiv_eq]; simp
    · have h1 : 1 < x := by
        by_contra hcon; exact hx ⟨h, not_lt.mp hcon⟩
      have : Real.smoothTransition =ᶠ[nhds x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h1] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [this.fderiv_eq]; simp
  refine Function.HasTemperateGrowth.of_fderiv (hsupp.hasTemperateGrowth
    (hsm.fderiv_right (by simp))) (hsm.differentiable (by simp)) (k := 0) (C := 1) fun x => ?_
  rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg x)]
  simpa using Real.smoothTransition.le_one x

/-- Polynomials times `exp (-t)` are bounded on `t ≥ -1`. -/
private lemma exists_bound_pow_mul_exp_neg (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, -1 ≤ t → (1 + ‖t‖) ^ K * Real.exp (-t) ≤ C := by
  refine ⟨K.factorial * Real.exp 3, by positivity, fun t ht => ?_⟩
  have h1 : 1 + ‖t‖ ≤ t + 3 := by
    rw [Real.norm_eq_abs]; rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have h2 := Real.pow_div_factorial_le_exp (t + 3) (by linarith) K
  have h3 : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  rw [div_le_iff₀ h3] at h2
  calc (1 + ‖t‖) ^ K * Real.exp (-t) ≤ (t + 3) ^ K * Real.exp (-t) := by gcongr
    _ ≤ (Real.exp (t + 3) * K.factorial) * Real.exp (-t) := by gcongr
    _ = K.factorial * (Real.exp (t + 3) * Real.exp (-t)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- A Schwartz function on the line equal to `exp (-t)` for `t ≥ 0`. -/
private lemma exists_schwartz_exp_neg :
    ∃ rho : SchwartzMap ℝ ℂ, ∀ t : ℝ, 0 ≤ t → rho t = Complex.exp (-(t : ℂ)) := by
  let st : ℝ → ℝ := fun t => Real.smoothTransition (t + 1)
  have hst : st.HasTemperateGrowth := hasTemperateGrowth_smoothTransition.comp
    ((Function.HasTemperateGrowth.id').add (Function.HasTemperateGrowth.const 1))
  have hexp : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-t)) := Real.contDiff_exp.comp contDiff_neg
  let f : ℝ → ℝ := fun t => st t * Real.exp (-t)
  have hf : ContDiff ℝ ∞ f := hst.1.mul hexp
  have hexpn : ∀ j t, ‖iteratedFDeriv ℝ j (fun t : ℝ => Real.exp (-t)) t‖ = Real.exp (-t) := by
    intro j t
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_neg, iteratedDeriv_eq_iterate,
      Real.iter_deriv_exp, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsupp : tsupport f ⊆ Set.Ici (-1) := by
    refine closure_minimal (fun t ht => ?_) isClosed_Ici
    by_contra hcon
    refine ht ?_
    have h0 : st t = 0 := Real.smoothTransition.zero_of_nonpos (by
      have := not_le.mp (fun h => hcon (Set.mem_Ici.mpr h)); linarith)
    simp [f, h0]
  have hdecay : ∀ k n : ℕ, ∃ C : ℝ, ∀ t, ‖t‖ ^ k * ‖iteratedFDeriv ℝ n f t‖ ≤ C := by
    intro k n
    obtain ⟨N, C, hC, hbd⟩ := hst.norm_iteratedFDeriv_le_uniform n
    obtain ⟨C', hC', hbd'⟩ := exists_bound_pow_mul_exp_neg (k + N)
    refine ⟨2 ^ n * C * C', fun t => ?_⟩
    by_cases ht : -1 ≤ t
    · have h1 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hst.1 hexp t
        (by exact_mod_cast le_top : (n : WithTop ℕ∞) ≤ ∞)
      calc ‖t‖ ^ k * ‖iteratedFDeriv ℝ n f t‖
          ≤ (1 + ‖t‖) ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i st t‖ *
              ‖iteratedFDeriv ℝ (n - i) (fun t : ℝ => Real.exp (-t)) t‖ := by
            gcongr
            linarith
        _ ≤ (1 + ‖t‖) ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
              (C * (1 + ‖t‖) ^ N) * Real.exp (-t) := by
            gcongr with i hi
            · exact hbd i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) t
            · exact (hexpn _ t).le
        _ = 2 ^ n * C * ((1 + ‖t‖) ^ (k + N) * Real.exp (-t)) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, pow_add]
            push_cast; ring
        _ ≤ 2 ^ n * C * C' := by gcongr; exact hbd' t ht
    · have h0 : iteratedFDeriv ℝ n f t = 0 := by
        by_contra hcon
        exact ht (hsupp (support_iteratedFDeriv_subset n hcon))
      rw [h0]; simp; positivity
  let F : SchwartzMap ℝ ℝ := ⟨f, hf, hdecay⟩
  refine ⟨SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM F, fun t ht => ?_⟩
  have h1 : st t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h2 : F t = Real.exp (-t) := by change st t * Real.exp (-t) = _; rw [h1, one_mul]
  rw [SchwartzMap.postcompCLM_apply, h2]
  simp

/-- The relativistic energy has temperate growth. -/
private lemma hasTemperateGrowth_omega {m : ℝ} (hm : 0 < m) :
    (fun p : Vec2 => omega m p).HasTemperateGrowth := by
  have h1 : (fun p : Vec2 => omega m p) = fun p =>
      m * (1 + ‖(m⁻¹ • Complex.equivRealProdCLM.symm.toContinuousLinearMap) p‖ ^ 2) ^
        (1 / 2 : ℝ) := by
    funext p
    have h2 : ‖(m⁻¹ • Complex.equivRealProdCLM.symm.toContinuousLinearMap) p‖ ^ 2 =
        (m⁻¹) ^ 2 * normSq2 p := by
      have h4 : (Complex.equivRealProdCLM.symm.toContinuousLinearMap) p =
          (p.1 : ℂ) + p.2 * Complex.I := Complex.equivRealProdCLM_symm_apply p
      rw [smul_apply, h4, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
      simp only [normSq2, dot2]; ring
    rw [h2, ← Real.sqrt_eq_rpow, omega]
    have h3 : m ^ 2 + normSq2 p = m ^ 2 * (1 + m⁻¹ ^ 2 * normSq2 p) := by
      field_simp
    rw [h3, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
  rw [h1]
  exact (Function.HasTemperateGrowth.const m).mul
    ((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℂ (1 / 2)).comp
      (ContinuousLinearMap.hasTemperateGrowth _))

/-- Smooth cutoffs between a compact set and an open set. -/
private lemma exists_smooth_cutoff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {W O : Set V} (hW : IsCompact W) (hO : IsOpen O) (hWO : W ⊆ O) :
    ∃ chi : V → ℝ, ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ O ∧
      (∀ x ∈ W, chi x = 1) ∧ ∀ x, 0 ≤ chi x ∧ chi x ≤ 1 := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  obtain ⟨K, hK, hWK, hKO⟩ := exists_compact_between hW hO hWO
  obtain ⟨f, hf1, hf0, hf⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    (modelWithCornersSelf ℝ V) hW.isClosed hWK
  have hsub : tsupport (f : V → ℝ) ⊆ K := closure_minimal (fun x hx => by
    by_contra hcon; exact hx (hf0 x hcon)) hK.isClosed
  exact ⟨f, f.contMDiff.contDiff, hK.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans hKO, fun x hx => hf1.self_of_nhdsSet x hx, fun x => hf x⟩

/-- Compact momentum sets with disjoint velocities have open neighbourhoods with disjoint
velocities. -/
private lemma exists_open_disjointVelocities {m : ℝ} (hm : 0 < m) {K₁ K₂ : Set Vec2}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : DisjointVelocities m K₁ K₂) :
    ∃ U₁ U₂ : Set Vec2, IsOpen U₁ ∧ IsOpen U₂ ∧ K₁ ⊆ U₁ ∧ K₂ ⊆ U₂ ∧
      DisjointVelocities m U₁ U₂ := by
  have hpos : ∀ p : Vec2, 0 < omega m p := fun p => Real.sqrt_pos.mpr (by
    have : 0 ≤ normSq2 p := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    positivity)
  have hv : Continuous fun p : Vec2 => smul2 (omega m p)⁻¹ p := by
    have h1 : Continuous fun p : Vec2 => (omega m p)⁻¹ :=
      (hasTemperateGrowth_omega hm).1.continuous.inv₀ fun p => (hpos p).ne'
    exact (h1.mul continuous_fst).prodMk (h1.mul continuous_snd)
  have hsep : Disjoint ((fun p : Vec2 => smul2 (omega m p)⁻¹ p) '' K₁)
      ((fun p : Vec2 => smul2 (omega m p)⁻¹ p) '' K₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, h⟩
    exact hdisj p₁ hp₁ p₂ hp₂ h.symm
  obtain ⟨O₁, O₂, hO₁, hO₂, h1, h2, h3⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hK₁.image hv) (hK₂.image hv) hsep
  refine ⟨_, _, hO₁.preimage hv, hO₂.preimage hv, fun p hp => h1 ⟨p, hp, rfl⟩,
    fun p hp => h2 ⟨p, hp, rfl⟩, fun p₁ hp₁ p₂ hp₂ h => ?_⟩
  refine Set.disjoint_left.mp h3 hp₁ ?_
  change smul2 (omega m p₁)⁻¹ p₁ ∈ O₂
  rw [h]; exact hp₂

/-! #### Fourier inversion for pairs of planar momenta -/

/-- Euclidean model of pairs of planar momenta. -/
private abbrev EuPair : Type := WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ))

/-- The linear identification of `Vec2 × Vec2` with its Euclidean model. -/
private noncomputable def euPairEquiv : (Vec2 × Vec2) ≃L[ℝ] EuPair :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.prodCongr
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ))).symm

private lemma inner_euPairEquiv (p y : Vec2 × Vec2) :
    inner ℝ (euPairEquiv p) (euPairEquiv y) = dot2 p.1 y.1 + dot2 p.2 y.2 := by
  change inner ℝ (WithLp.toLp 2 (WithLp.toLp 2 p.1, WithLp.toLp 2 p.2))
    (WithLp.toLp 2 (WithLp.toLp 2 y.1, WithLp.toLp 2 y.2)) = _
  simp only [WithLp.prod_inner_apply, dot2, RCLike.inner_apply, conj_trivial]
  ring

private lemma measurePreserving_euPairEquiv : MeasurePreserving euPairEquiv volume volume :=
  (WithLp.volume_preserving_toLp (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ))).comp
    ((WithLp.volume_preserving_toLp ℝ ℝ).prod (WithLp.volume_preserving_toLp ℝ ℝ))

private lemma integral_comp_euPairEquiv (g : EuPair → ℂ) :
    ∫ p, g (euPairEquiv p) = ∫ v, g v :=
  measurePreserving_euPairEquiv.integral_comp
    euPairEquiv.toHomeomorph.measurableEmbedding g

/-- Fourier inversion for pairs of planar momenta in the angular-frequency normalisation: the
inverse transform of a Schwartz function is a Schwartz function, and transforming back gives the
original function. -/
private lemma exists_schwartz_inverse_fourier (G : SchwartzMap (Vec2 × Vec2) ℂ) :
    ∃ g : SchwartzMap (Vec2 × Vec2) ℂ,
      (∀ y : Vec2 × Vec2, g y = ((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ p : Vec2 × Vec2, G p *
        Complex.exp (Complex.I * ((dot2 p.1 y.1 + dot2 p.2 y.2 : ℝ) : ℂ))) ∧
      ∀ p : Vec2 × Vec2, ∫ y : Vec2 × Vec2, g y *
        Complex.exp (-(Complex.I * ((dot2 p.1 y.1 + dot2 p.2 y.2 : ℝ) : ℂ))) = G p := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpir : (2 * Real.pi) ≠ 0 := by positivity
  let G' : SchwartzMap EuPair ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euPairEquiv.symm G
  have hG' : ∀ p, G' (euPairEquiv p) = G p := fun p => by simp [G']
  let gh : SchwartzMap EuPair ℂ := FourierTransformInv.fourierInv G'
  let sc : (Vec2 × Vec2) ≃L[ℝ] (Vec2 × Vec2) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero hpir))
  have hsc : ∀ y, sc y = (2 * Real.pi)⁻¹ • y := fun y => rfl
  let g : SchwartzMap (Vec2 × Vec2) ℂ := ((2 * Real.pi : ℂ) ^ 4)⁻¹ •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (sc.trans euPairEquiv) gh
  have hg : ∀ y, g y = ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
      gh (euPairEquiv ((2 * Real.pi)⁻¹ • y)) := fun y => rfl
  refine ⟨g, fun y => ?_, fun p => ?_⟩
  · rw [hg]
    congr 1
    change (FourierTransformInv.fourierInv G') _ = _
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_comp_euPairEquiv]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [inner_euPairEquiv, hG', smul_eq_mul]
    rw [mul_comm (G p)]
    congr 2
    simp only [dot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast
    field_simp
  · have hinv : ∫ y : Vec2 × Vec2, Complex.exp (((-2 * Real.pi *
        (dot2 y.1 p.1 + dot2 y.2 p.2) : ℝ) : ℂ) * Complex.I) * gh (euPairEquiv y) = G p := by
      have h0 : (FourierTransform.fourier gh) (euPairEquiv p) = G p := by
        have h1 : FourierTransform.fourier gh = G' := FourierTransform.fourier_fourierInv_eq G'
        rw [h1, hG']
      rw [← h0, SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_comp_euPairEquiv]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [inner_euPairEquiv, smul_eq_mul]
    have hhaar2 : (volume : Measure Vec2).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have hhaar : (volume : Measure (Vec2 × Vec2)).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure _ _
    have hscale := Measure.integral_comp_smul (volume : Measure (Vec2 × Vec2))
      (fun y : Vec2 × Vec2 => Complex.exp (((-2 * Real.pi *
        (dot2 y.1 p.1 + dot2 y.2 p.2) : ℝ) : ℂ) * Complex.I) * gh (euPairEquiv y)) (2 * Real.pi)⁻¹
    rw [hinv] at hscale
    have hfin : Module.finrank ℝ (Vec2 × Vec2) = 4 := by simp [Vec2]
    rw [hfin, inv_pow, inv_inv, abs_of_nonneg (by positivity), Complex.real_smul] at hscale
    have h2 : ∀ y : Vec2 × Vec2, g y *
        Complex.exp (-(Complex.I * ((dot2 p.1 y.1 + dot2 p.2 y.2 : ℝ) : ℂ))) =
        ((2 * Real.pi : ℂ) ^ 4)⁻¹ * (Complex.exp (((-2 * Real.pi *
          (dot2 ((2 * Real.pi)⁻¹ • y).1 p.1 + dot2 ((2 * Real.pi)⁻¹ • y).2 p.2) : ℝ) : ℂ) *
            Complex.I) * gh (euPairEquiv ((2 * Real.pi)⁻¹ • y))) := by
      intro y
      rw [hg, mul_assoc]
      congr 1
      rw [mul_comm]
      congr 2
      simp only [dot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      push_cast
      field_simp
    simp_rw [h2]
    rw [integral_const_mul, hscale]
    push_cast
    field_simp

/-- The change of variables from total and relative momentum to particle momenta preserves
Lebesgue measure. -/
private lemma measurePreserving_pairMomenta :
    MeasurePreserving (fun q : Vec2 × Vec2 =>
      (add2 (smul2 (1 / 2) q.1) q.2, sub2 (smul2 (1 / 2) q.1) q.2)) volume volume := by
  have hhaar2 : (volume : Measure Vec2).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hshift : ∀ v : Vec2, Measure.map (fun k : Vec2 => k + v) volume = volume := fun v =>
    map_add_right_eq_self volume v
  -- `(P, k) ↦ (P, k + P / 2)`
  have h1 : MeasurePreserving (fun q : Vec2 × Vec2 => (q.1, q.2 + (1 / 2 : ℝ) • q.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun P k => k + (1 / 2 : ℝ) • P)
      (by fun_prop) (Eventually.of_forall fun P => hshift _)
  -- `(P, p₁) ↦ (p₁, P)`
  have h2 : MeasurePreserving (Prod.swap : Vec2 × Vec2 → Vec2 × Vec2)
      (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
  -- `(p₁, P) ↦ (p₁, P - p₁)`
  have h3 : MeasurePreserving (fun q : Vec2 × Vec2 => (q.1, q.2 + -q.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun p P => P + -p)
      (by fun_prop) (Eventually.of_forall fun P => hshift _)
  have h4 := h3.comp (h2.comp h1)
  convert h4 using 1
  funext q
  simp only [Function.comp, Prod.swap]
  ext <;> simp [add2, sub2, smul2] <;> ring

/-! #### The filtered bump kernel and its Laplace–Fourier transform -/

/-- Coordinate partials of a differentiable function as directional derivatives. -/
private lemma partial3_eq_fderiv {f : Vec3 → ℝ} (hf : Differentiable ℝ f) :
    partial3_1 f = (fun x => fderiv ℝ f x (1, 0, 0)) ∧
    partial3_2 f = (fun x => fderiv ℝ f x (0, 1, 0)) ∧
    partial3_3 f = (fun x => fderiv ℝ f x (0, 0, 1)) := by
  refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩
  · have hline : HasDerivAt (fun s : ℝ => (s, x.2.1, x.2.2)) (1, 0, 0) x.1 :=
      (hasDerivAt_id x.1).prodMk ((hasDerivAt_const x.1 x.2.1).prodMk (hasDerivAt_const x.1 x.2.2))
    exact ((hf x).hasFDerivAt.comp_hasDerivAt x.1 hline).deriv
  · have hline : HasDerivAt (fun s : ℝ => (x.1, s, x.2.2)) (0, 1, 0) x.2.1 :=
      (hasDerivAt_const x.2.1 x.1).prodMk
        ((hasDerivAt_id x.2.1).prodMk (hasDerivAt_const x.2.1 x.2.2))
    exact ((hf x).hasFDerivAt.comp_hasDerivAt x.2.1 hline).deriv
  · have hline : HasDerivAt (fun s : ℝ => (x.1, x.2.1, s)) (0, 0, 1) x.2.2 :=
      (hasDerivAt_const x.2.2 x.1).prodMk
        ((hasDerivAt_const x.2.2 x.2.1).prodMk (hasDerivAt_id x.2.2))
    exact ((hf x).hasFDerivAt.comp_hasDerivAt x.2.2 hline).deriv

/-- Coordinate partials preserve smoothness and do not enlarge supports. -/
private lemma partial3_smooth_tsupport {f : Vec3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    (ContDiff ℝ ∞ (partial3_1 f) ∧ tsupport (partial3_1 f) ⊆ tsupport f) ∧
    (ContDiff ℝ ∞ (partial3_2 f) ∧ tsupport (partial3_2 f) ⊆ tsupport f) ∧
    (ContDiff ℝ ∞ (partial3_3 f) ∧ tsupport (partial3_3 f) ⊆ tsupport f) := by
  have hdir : ∀ v : Vec3, ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) ∧
      tsupport (fun x => fderiv ℝ f x v) ⊆ tsupport f := fun v =>
    ⟨(hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const,
      tsupport_fderiv_apply_subset ℝ v⟩
  obtain ⟨h1, h2, h3⟩ := partial3_eq_fderiv (hf.differentiable (by simp))
  rw [h1, h2, h3]
  exact ⟨hdir _, hdir _, hdir _⟩

/-- The Laplacian preserves smoothness and does not enlarge supports. -/
private lemma lap3_smooth_tsupport {f : Vec3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (lap3 f) ∧ tsupport (lap3 f) ⊆ tsupport f := by
  obtain ⟨h1, h2, h3⟩ := partial3_smooth_tsupport hf
  have h11 := (partial3_smooth_tsupport h1.1).1
  have h22 := (partial3_smooth_tsupport h2.1).2.1
  have h33 := (partial3_smooth_tsupport h3.1).2.2
  refine ⟨(h11.1.add h22.1).add h33.1, ?_⟩
  exact (tsupport_add _ _).trans (Set.union_subset ((tsupport_add _ _).trans
    (Set.union_subset (h11.2.trans h1.2) (h22.2.trans h2.2))) (h33.2.trans h3.2))

/-- The Laplacian commutes with translations in the first coordinate. -/
private lemma lap3_shift (a : ℝ) (g : Vec3 → ℝ) (x : Vec3) :
    lap3 (fun y => g (y.1 - a, y.2)) x = lap3 g (x.1 - a, x.2) := by
  have hpartial : ∀ f : Vec3 → ℝ, partial3_1 (fun y => f (y.1 - a, y.2)) =
      fun y => partial3_1 f (y.1 - a, y.2) := fun f => funext fun y =>
    deriv_comp_sub_const (f := fun s => f (s, y.2)) a y.1
  unfold lap3
  rw [hpartial, hpartial]
  rfl

private lemma isAddHaarMeasure_vec3 : (volume : Measure Vec3).IsAddHaarMeasure := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  exact Measure.prod.instIsAddHaarMeasure _ _

/-- Translating the integrand in the first coordinate rescales the half-space exponential test. -/
private lemma integral_halfspaceExp_shift (w_E a : ℝ) (p : Vec2) (F : Vec3 → ℂ) :
    (∫ x : Vec3, halfspaceExp w_E p x * F (x.1 - a, x.2)) =
      Complex.exp (-((w_E * a : ℝ) : ℂ)) * ∫ x : Vec3, halfspaceExp w_E p x * F x := by
  have := isAddHaarMeasure_vec3
  rw [← integral_const_mul, ← integral_sub_right_eq_self
    (fun x : Vec3 => Complex.exp (-((w_E * a : ℝ) : ℂ)) * (halfspaceExp w_E p x * F x))
    ((a, 0, 0) : Vec3)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hx : x - ((a, 0, 0) : Vec3) = (x.1 - a, x.2) := by ext <;> simp
  simp only [hx, ← mul_assoc]
  congr 1
  unfold halfspaceExp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Klein–Gordon integration by parts with an arbitrary mass parameter and no condition on the
location of the support. -/
private lemma klein_gordon_ibp (l w_E lam : ℝ) (p : Vec2) (hdisp : w_E ^ 2 - normSq2 p = lam ^ 2)
    (g : Vec3 → ℝ) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) :
    (∫ x : Vec3, halfspaceExp w_E p x * ((-lap3 g x + l ^ 2 * g x : ℝ) : ℂ)) =
      ((l ^ 2 - lam ^ 2 : ℝ) : ℂ) * ∫ x : Vec3, halfspaceExp w_E p x * (g x : ℂ) := by
  obtain ⟨b, hb⟩ := hgs.isCompact.bddBelow_image (f := Prod.fst) continuous_fst.continuousOn
  set a : ℝ := 1 - b with ha
  have hcont : Continuous fun y : Vec3 => ((y.1 - a, y.2) : Vec3) := by fun_prop
  have hsm : ContDiff ℝ ∞ fun y : Vec3 => g (y.1 - a, y.2) :=
    hg.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have hsupp : HasCompactSupport fun y : Vec3 => g (y.1 - a, y.2) :=
    hgs.comp_homeomorph ((Homeomorph.subRight a).prodCongr (Homeomorph.refl (ℝ × ℝ)))
  have hpos : ∀ x ∈ tsupport (fun y : Vec3 => g (y.1 - a, y.2)), 0 < x.1 := fun x hx => by
    have hmem : ((x.1 - a, x.2) : Vec3) ∈ tsupport g := tsupport_comp_subset_preimage g hcont hx
    have hle : b ≤ x.1 - a := hb ⟨_, hmem, rfl⟩
    linarith
  have hibp := sec3_klein_gordon_ibp_halfspace l w_E lam p hdisp _ hsm hsupp hpos
  simp only [lap3_shift] at hibp
  have hleft := integral_halfspaceExp_shift w_E a p
    (fun x => ((-lap3 g x + l ^ 2 * g x : ℝ) : ℂ))
  have hright := integral_halfspaceExp_shift w_E a p (fun x => (g x : ℂ))
  refine mul_left_cancel₀ (Complex.exp_ne_zero (-((w_E * a : ℝ) : ℂ))) ?_
  rw [← hleft, mul_left_comm, ← hright]
  exact hibp

/-- On the mass shell the iterated filter acts trivially on half-space exponential integrals. -/
private lemma filterOpList_on_shell (m w_E : ℝ) (hm : 0 < m) (p : Vec2)
    (hdisp : w_E ^ 2 - normSq2 p = m ^ 2) (ψ : Vec3 → ℝ) (hψ_sm : ContDiff ℝ ∞ ψ)
    (hψ_supp : HasCompactSupport ψ) (ls : List ℝ) (hls : ∀ l ∈ ls, m < l) :
    ContDiff ℝ ∞ (filterOpList m ls ψ) ∧ tsupport (filterOpList m ls ψ) ⊆ tsupport ψ ∧
    (∫ x : Vec3, halfspaceExp w_E p x * (filterOpList m ls ψ x : ℂ)) =
      ∫ x : Vec3, halfspaceExp w_E p x * (ψ x : ℂ) := by
  induction ls with
  | nil => exact ⟨hψ_sm, subset_rfl, rfl⟩
  | cons l tl ih =>
    obtain ⟨hsm, hts, hint⟩ := ih fun l' hl' => hls l' (List.mem_cons_of_mem _ hl')
    have hsupp : HasCompactSupport (filterOpList m tl ψ) :=
      hψ_supp.of_isClosed_subset (isClosed_tsupport _) hts
    obtain ⟨hlap, hlaps⟩ := lap3_smooth_tsupport hsm
    have hml : m < l := hls l List.mem_cons_self
    have hne : l ^ 2 - m ^ 2 ≠ 0 := by nlinarith
    have hstep : filterOpList m (l :: tl) ψ = fun x =>
        (l ^ 2 - m ^ 2)⁻¹ * (-lap3 (filterOpList m tl ψ) x + l ^ 2 * filterOpList m tl ψ x) :=
      funext fun x => div_eq_inv_mul _ _
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep]
      exact contDiff_const.mul (hlap.neg.add (contDiff_const.mul hsm))
    · rw [hstep]
      refine tsupport_mul_subset_right.trans ((tsupport_add _ _).trans (Set.union_subset ?_
        (tsupport_mul_subset_right.trans hts)))
      rw [show (fun x => -lap3 (filterOpList m tl ψ) x) = -lap3 (filterOpList m tl ψ) from rfl,
        tsupport_neg]
      exact hlaps.trans hts
    · simp only [hstep, Complex.ofReal_mul (l ^ 2 - m ^ 2)⁻¹, mul_left_comm (halfspaceExp w_E p _)]
      rw [integral_const_mul, klein_gordon_ibp l w_E m p hdisp _ hsm hsupp, hint, ← mul_assoc,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, one_mul]

/-- The Euclidean plane wave `exp (- e x⁰ - i p · x)`. -/
private noncomputable def planeWave (k x : Vec3) : ℂ :=
  Complex.exp (-((k.1 * x.1 : ℝ) : ℂ) - Complex.I * ((dot2 k.2 x.2 : ℝ) : ℂ))

private lemma planeWave_add (k x y : Vec3) :
    planeWave k (x + y) = planeWave k x * planeWave k y := by
  simp only [planeWave]
  rw [← Complex.exp_add]
  congr 1
  simp only [dot2, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

private lemma continuous_planeWave (k : Vec3) : Continuous (planeWave k) := by
  unfold planeWave dot2
  fun_prop

/-- Laplace–Fourier transform of the filtered bump kernel at Euclidean momentum `k`. -/
private noncomputable def kernelLaplace (S : FourCurrentSystem) (k : Vec3) : ℂ :=
  ∫ x : Vec3, planeWave k x * (psiKernelOf S x : ℂ)

private lemma oddMasses_gt (S : FourCurrentSystem) : ∀ l ∈ S.oddMasses.toList, S.m < l := by
  intro l hl
  rw [Finset.mem_toList, ← S.hsource_odd] at hl
  rw [← S.hsource_m]
  exact (S.source.hoddMasses l hl).1

private lemma omega_sq (m : ℝ) (p : Vec2) : omega m p ^ 2 - normSq2 p = m ^ 2 := by
  have hn : 0 ≤ normSq2 p := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  rw [omega, Real.sq_sqrt (by positivity)]; ring

/-- The kernel is smooth with compact support in the open unit ball. -/
private lemma psiKernel_smooth (S : FourCurrentSystem) :
    ContDiff ℝ ∞ (psiKernelOf S) ∧ HasCompactSupport (psiKernelOf S) ∧
      ∀ x, psiKernelOf S x ≠ 0 → |x.1| < 1 := by
  obtain ⟨h1, h2, -⟩ := filterOpList_on_shell S.m (omega S.m (0, 0)) S.hm_pos (0, 0)
    (omega_sq _ _) S.b S.hb_sm S.hb_supp S.oddMasses.toList (oddMasses_gt S)
  refine ⟨h1, S.hb_supp.of_isClosed_subset (isClosed_tsupport _) h2, fun x hx => ?_⟩
  have h3 : norm3 x < 1 := S.hb_ball (h2 (subset_tsupport _ hx))
  have h4 : normSq3 x < 1 := by
    have := (Real.sqrt_lt' one_pos).mp h3
    simpa using this
  rw [← sq_lt_one_iff_abs_lt_one]
  simp only [normSq3, dot3] at h4
  nlinarith [mul_self_nonneg x.2.1, mul_self_nonneg x.2.2]

/-- The Laplace–Fourier transform of the kernel equals one on the mass shell. -/
private lemma kernelLaplace_onShell (S : FourCurrentSystem) (p : Vec2) :
    kernelLaplace S (omega S.m p, p) = 1 := by
  have hdisp : omega S.m p ^ 2 - normSq2 (neg2 p) = S.m ^ 2 := by
    rw [← omega_sq S.m p]; simp [normSq2, dot2, neg2]
  obtain ⟨-, -, hint⟩ := filterOpList_on_shell S.m (omega S.m p) S.hm_pos (neg2 p) hdisp S.b
    S.hb_sm S.hb_supp S.oddMasses.toList (oddMasses_gt S)
  have h1 : kernelLaplace S (omega S.m p, p) =
      ∫ x : Vec3, halfspaceExp (omega S.m p) (neg2 p) x * (psiKernelOf S x : ℂ) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [planeWave, halfspaceExp, dot2, neg2]
    congr 2
    push_cast; ring
  rw [h1]
  refine hint.trans ?_
  obtain ⟨g_rad, hg_rad⟩ := S.hb_radial
  have hquad := (sec4_radial_bump_complex_quadric S.b g_rad hg_rad S.hb_sm.continuous
    S.hb_supp).2 S.m ?_ (-(Complex.I * (omega S.m p : ℂ)), (p.1 : ℂ), (p.2 : ℂ)) ?_
  · rw [← hquad]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [halfspaceExp, neg2]
    congr 2
    push_cast
    linear_combination (-(omega S.m p : ℂ) * (x.1 : ℂ)) * Complex.I_sq
  · have h2 : bumpFourierComplex S.b (Complex.I * (S.m : ℂ), 0, 0) =
        ∫ y : Vec3, ((Real.exp (S.m * y.1) * S.b y : ℝ) : ℂ) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2
      linear_combination (-(S.m : ℂ) * (x.1 : ℂ)) * Complex.I_sq
    rw [h2, integral_complex_ofReal, S.hb_norm_e1, Complex.ofReal_one]
  · have h3 : ((omega S.m p : ℂ)) ^ 2 - ((p.1 : ℂ) * p.1 + p.2 * p.2) = (S.m : ℂ) ^ 2 := by
      exact_mod_cast omega_sq S.m p
    simp only
    linear_combination (omega S.m p : ℂ) ^ 2 * Complex.I_sq - h3

/-! #### Laplace–Fourier transform of the ordered pair test -/

/-- The profile in particle momenta: `(p₁, p₂) ↦ f(p₁ + p₂, (p₁ - p₂) / 2)`. -/
private noncomputable def pairProfile (f : Vec2 × Vec2 → ℂ) (p : Vec2 × Vec2) : ℂ :=
  f (add2 p.1 p.2, smul2 (1 / 2) (sub2 p.1 p.2))

/-- The profile in particle momenta is a Schwartz function. -/
private lemma exists_schwartz_pairProfile (f : Vec2 × Vec2 → ℂ) (hf : IsSmoothCompactProfile f) :
    ∃ G : SchwartzMap (Vec2 × Vec2) ℂ, ∀ p, G p = pairProfile f p := by
  let e : (Vec2 × Vec2) ≃ (Vec2 × Vec2) :=
    { toFun := fun p => (add2 p.1 p.2, smul2 (1 / 2) (sub2 p.1 p.2))
      invFun := fun q => (add2 (smul2 (1 / 2) q.1) q.2, sub2 (smul2 (1 / 2) q.1) q.2)
      left_inv := fun p => by ext <;> simp [add2, sub2, smul2] <;> ring
      right_inv := fun q => by ext <;> simp [add2, sub2, smul2] <;> ring }
  have hcd : ContDiff ℝ ∞ (fun p : Vec2 × Vec2 =>
      ((add2 p.1 p.2, smul2 (1 / 2) (sub2 p.1 p.2)) : Vec2 × Vec2)) := by
    unfold add2 sub2 smul2; fun_prop
  let eh : (Vec2 × Vec2) ≃ₜ (Vec2 × Vec2) :=
    { e with
      continuous_toFun := hcd.continuous
      continuous_invFun := by
        change Continuous fun q : Vec2 × Vec2 =>
          ((add2 (smul2 (1 / 2) q.1) q.2, sub2 (smul2 (1 / 2) q.1) q.2) : Vec2 × Vec2)
        unfold add2 sub2 smul2; fun_prop }
  exact ⟨HasCompactSupport.toSchwartzMap (f := pairProfile f) (hf.2.comp_homeomorph eh)
    (hf.1.comp hcd), fun p => rfl⟩

/-- The Laplace–Fourier transform of the ordered pair test factorizes. -/
private lemma laplace_orderedPairTest (S : FourCurrentSystem) (s c : ℝ) (f : Vec2 × Vec2 → ℂ)
    (hf : IsSmoothCompactProfile f) (h : SchwartzMap (Vec3 × Vec3) ℂ)
    (hh : ∀ x₁ x₂ : Vec3, h (x₁, x₂) = orderedPairTestFun S s c f x₁ x₂) (k₁ k₂ : Vec3) :
    ∫ x : Vec3 × Vec3, h x * (planeWave k₁ x.1 * planeWave k₂ x.2) =
      Complex.exp (-(((c + s / 2) * k₁.1 + (c - s / 2) * k₂.1 : ℝ) : ℂ)) *
        kernelLaplace S k₁ * kernelLaplace S k₂ * pairProfile f (k₁.2, k₂.2) := by
  obtain ⟨hKsm, hKc, -⟩ := psiKernel_smooth S
  obtain ⟨G, hG⟩ := exists_schwartz_pairProfile f hf
  obtain ⟨g, hg, hginv⟩ := exists_schwartz_inverse_fourier G
  have hprof : ∀ y : Vec2 × Vec2, orderedPairProfileFT f y.1 y.2 = g y := by
    intro y
    rw [hg, orderedPairProfileFT]
    congr 1
    have hcont : Continuous fun p : Vec2 × Vec2 => G p *
        Complex.exp (Complex.I * ((dot2 p.1 y.1 + dot2 p.2 y.2 : ℝ) : ℂ)) := by
      unfold dot2; exact G.continuous.mul (by fun_prop)
    have hmap := integral_map (μ := (volume : Measure (Vec2 × Vec2)))
      measurePreserving_pairMomenta.measurable.aemeasurable
      (f := fun p : Vec2 × Vec2 => G p *
        Complex.exp (Complex.I * ((dot2 p.1 y.1 + dot2 p.2 y.2 : ℝ) : ℂ)))
      hcont.aestronglyMeasurable
    rw [measurePreserving_pairMomenta.map_eq] at hmap
    rw [hmap]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [hG, pairProfile]
    congr 2
    ext <;> simp [add2, sub2, smul2] <;> ring
  have hhaar2 : (volume : Measure Vec2).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hhaar4 : (volume : Measure (Vec2 × Vec2)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  -- the kernels multiplied by plane waves
  let kap : Vec3 → Vec3 → ℂ := fun k x => planeWave k x * (psiKernelOf S x : ℂ)
  have hkap_cont : ∀ k, Continuous (kap k) := fun k =>
    (continuous_planeWave k).mul (Complex.continuous_ofReal.comp hKsm.continuous)
  have hkap_int : ∀ k, Integrable (kap k) := fun k =>
    (hkap_cont k).integrable_of_hasCompactSupport
      ((hKc.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero).mul_left)
  let u₁ : Vec2 × Vec2 → Vec3 := fun y => (c + s / 2, y.1)
  let u₂ : Vec2 × Vec2 → Vec3 := fun y => (c - s / 2, y.2)
  let w : Vec2 × Vec2 → ℂ := fun y => planeWave k₁ (u₁ y) * planeWave k₂ (u₂ y) * g y
  have hw : ∀ y, w y = Complex.exp (-(((c + s / 2) * k₁.1 + (c - s / 2) * k₂.1 : ℝ) : ℂ)) *
      (g y * Complex.exp (-(Complex.I * ((dot2 k₁.2 y.1 + dot2 k₂.2 y.2 : ℝ) : ℂ)))) := by
    intro y
    simp only [w, u₁, u₂, planeWave]
    rw [mul_left_comm, mul_comm, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hexp_bd : ∀ y : Vec2 × Vec2,
      ‖Complex.exp (-(Complex.I * ((dot2 k₁.2 y.1 + dot2 k₂.2 y.2 : ℝ) : ℂ)))‖ ≤ 1 := fun y => by
    rw [show -(Complex.I * ((dot2 k₁.2 y.1 + dot2 k₂.2 y.2 : ℝ) : ℂ)) =
      ((-(dot2 k₁.2 y.1 + dot2 k₂.2 y.2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hw_int : Integrable w := by
    have h1 : Integrable fun y : Vec2 × Vec2 => g y *
        Complex.exp (-(Complex.I * ((dot2 k₁.2 y.1 + dot2 k₂.2 y.2 : ℝ) : ℂ))) := by
      refine g.integrable.mul_bdd (c := 1) ?_ (Eventually.of_forall hexp_bd)
      unfold dot2; exact (by fun_prop : Continuous _).aestronglyMeasurable
    exact (h1.const_mul _).congr (Eventually.of_forall fun y => (hw y).symm)
  have hhaar3 := isAddHaarMeasure_vec3
  have hhaar6 : (volume : Measure (Vec3 × Vec3)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  -- the double integrand
  let F : (Vec3 × Vec3) → (Vec2 × Vec2) → ℂ := fun x y =>
    kap k₁ (x.1 - u₁ y) * kap k₂ (x.2 - u₂ y) * w y
  have hFeq : ∀ x, h x * (planeWave k₁ x.1 * planeWave k₂ x.2) = ∫ y, F x y := by
    rintro ⟨x₁, x₂⟩
    rw [hh, orderedPairTestFun, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have e1 : planeWave k₁ x₁ = planeWave k₁ (x₁ - u₁ y) * planeWave k₁ (u₁ y) := by
      rw [← planeWave_add, sub_add_cancel]
    have e2 : planeWave k₂ x₂ = planeWave k₂ (x₂ - u₂ y) * planeWave k₂ (u₂ y) := by
      rw [← planeWave_add, sub_add_cancel]
    have e3 : sub3 x₁ (c + s / 2, y.1) = x₁ - u₁ y := rfl
    have e4 : sub3 x₂ (c - s / 2, y.2) = x₂ - u₂ y := rfl
    simp only [F, kap, w, hprof y, e3, e4]
    rw [e1, e2]
    push_cast; ring
  have hFint : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hbase : Integrable (fun q : (Vec2 × Vec2) × (Vec3 × Vec3) =>
        w q.1 * (kap k₁ q.2.1 * kap k₂ q.2.2)) (volume.prod volume) :=
      hw_int.mul_prod ((hkap_int k₁).mul_prod (hkap_int k₂))
    have hu : Continuous fun y : Vec2 × Vec2 => ((u₁ y, u₂ y) : Vec3 × Vec3) := by
      simp only [u₁, u₂]; fun_prop
    have hshear : MeasurePreserving
        (fun q : (Vec2 × Vec2) × (Vec3 × Vec3) => (q.1, q.2 + -((u₁ q.1, u₂ q.1) : Vec3 × Vec3)))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product
        (g := fun y x => x + -((u₁ y, u₂ y) : Vec3 × Vec3))
        (measurable_snd.add (hu.measurable.comp measurable_fst).neg)
        (Eventually.of_forall fun y => map_add_right_eq_self volume _)
    have h1 := (hshear.integrable_comp_of_integrable hbase).swap
    refine h1.congr (Eventually.of_forall fun q => ?_)
    simp only [Function.comp, Prod.swap, Function.uncurry, F, ← sub_eq_add_neg, Prod.fst_sub,
      Prod.snd_sub]
    ring
  simp_rw [hFeq]
  rw [integral_integral_swap hFint]
  have hinner : ∀ y, ∫ x, F x y = kernelLaplace S k₁ * kernelLaplace S k₂ * w y := by
    intro y
    simp only [F]
    rw [integral_mul_const]
    congr 1
    have h1 := integral_sub_right_eq_self (μ := (volume : Measure (Vec3 × Vec3)))
      (fun x : Vec3 × Vec3 => kap k₁ x.1 * kap k₂ x.2) ((u₁ y, u₂ y) : Vec3 × Vec3)
    simp only [Prod.fst_sub, Prod.snd_sub] at h1
    rw [h1]
    exact integral_prod_mul (kap k₁) (kap k₂)
  simp_rw [hinner, hw]
  rw [integral_const_mul, integral_const_mul]
  have h2 := hginv (k₁.2, k₂.2)
  simp only at h2
  rw [h2, hG]
  ring

/-- The linear change of variables `(k₁, k₂) ↦ ((β e₁, α (e₁ + e₂)), (p₁, p₂))`. -/
private lemma exists_depthEquiv {al be : ℝ} (hal : al ≠ 0) (hbe : be ≠ 0) :
    ∃ L : (Vec3 × Vec3) ≃L[ℝ] ((ℝ × ℝ) × (Vec2 × Vec2)), ∀ k : Vec3 × Vec3,
      L k = ((be * k.1.1, al * (k.1.1 + k.2.1)), (k.1.2, k.2.2)) := by
  let e : (Vec3 × Vec3) ≃ₗ[ℝ] ((ℝ × ℝ) × (Vec2 × Vec2)) :=
    { toFun := fun k => ((be * k.1.1, al * (k.1.1 + k.2.1)), (k.1.2, k.2.2))
      invFun := fun q => ((be⁻¹ * q.1.1, q.2.1), (al⁻¹ * q.1.2 - be⁻¹ * q.1.1, q.2.2))
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun r x => by ext <;> simp <;> ring
      left_inv := fun k => by ext <;> simp [hal, hbe]
      right_inv := fun q => by ext <;> simp [hal, hbe] }
  exact ⟨e.toContinuousLinearEquiv, fun k => rfl⟩

/-- Composition of a Schwartz function on the line with a product of temperate functions. -/
private lemma hasTemperateGrowth_schwartz_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rho : SchwartzMap ℝ ℂ) {u v : E → ℝ} (hu : u.HasTemperateGrowth) (hv : v.HasTemperateGrowth) :
    (fun x => rho (u x * v x)).HasTemperateGrowth :=
  rho.hasTemperateGrowth.comp (hu.mul hv)

/-- The Laplace–Fourier transform of the ordered pair test on the ordered energy region extends to
a Schwartz symbol on two-particle momentum space. -/
private lemma exists_laplace_symbol (S : FourCurrentSystem) (s c : ℝ) (hs : 2 < s)
    (hc : s / 2 + 1 < c) (f : Vec2 × Vec2 → ℂ) (hf : IsSmoothCompactProfile f) :
    ∃ M : SchwartzMap (Vec3 × Vec3) ℂ,
      (∀ k₁ k₂ : Vec3, 0 ≤ k₁.1 → 0 ≤ k₁.1 + k₂.1 → M (k₁, k₂) =
        Complex.exp (-(((c + s / 2) * k₁.1 + (c - s / 2) * k₂.1 : ℝ) : ℂ)) *
          kernelLaplace S k₁ * kernelLaplace S k₂ * pairProfile f (k₁.2, k₂.2)) ∧
      ∀ k₁ k₂ : Vec3, M (k₁, k₂) ≠ 0 → pairProfile f (k₁.2, k₂.2) ≠ 0 := by
  obtain ⟨hKsm, hKc, hKt⟩ := psiKernel_smooth S
  obtain ⟨G, hG⟩ := exists_schwartz_pairProfile f hf
  obtain ⟨rho, hrho⟩ := exists_schwartz_exp_neg
  obtain ⟨al, hal⟩ : ∃ al, al = (c - s / 2 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be, be = (s - 2) / 2 := ⟨_, rfl⟩
  have hal0 : 0 < al := by rw [hal]; linarith
  have hbe0 : 0 < be := by rw [hbe]; linarith
  -- the fixed Schwartz factor
  obtain ⟨T₁, hT₁⟩ := exists_schwartz_tensor rho rho
  obtain ⟨T₂, hT₂⟩ := exists_schwartz_tensor T₁ G
  obtain ⟨L, hL⟩ := exists_depthEquiv hal0.ne' hbe0.ne'
  let S₀ : SchwartzMap (Vec3 × Vec3) ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L T₂
  have hS₀ : ∀ k : Vec3 × Vec3, S₀ k =
      rho (be * k.1.1) * rho (al * (k.1.1 + k.2.1)) * G (k.1.2, k.2.2) := fun k => by
    change T₂ (L k) = _
    rw [hL, hT₂, hT₁]
  -- the parameter-dependent temperate factor
  let Gam : (Vec3 × Vec3) × (Vec3 × Vec3) → ℂ := fun q =>
    rho ((s + q.1.1.1 - q.1.2.1 - be) * q.2.1.1) *
      rho ((c - s / 2 + q.1.2.1 - al) * (q.2.1.1 + q.2.2.1)) *
      Complex.exp (((-(q.2.1.2.1 * q.1.1.2.1 + q.2.1.2.2 * q.1.1.2.2 +
        (q.2.2.2.1 * q.1.2.2.1 + q.2.2.2.2 * q.1.2.2.2)) : ℝ) : ℂ) * Complex.I)
  have hGam : Gam.HasTemperateGrowth := by
    have hcl : ∀ l : (Vec3 × Vec3) × (Vec3 × Vec3) →L[ℝ] ℝ,
        (fun q => l q).HasTemperateGrowth := fun l => l.hasTemperateGrowth
    let P := (Vec3 × Vec3) × (Vec3 × Vec3)
    let f1 : P →L[ℝ] Vec3 × Vec3 := ContinuousLinearMap.fst ℝ _ _
    let f2 : P →L[ℝ] Vec3 × Vec3 := ContinuousLinearMap.snd ℝ _ _
    let g1 : Vec3 × Vec3 →L[ℝ] Vec3 := ContinuousLinearMap.fst ℝ _ _
    let g2 : Vec3 × Vec3 →L[ℝ] Vec3 := ContinuousLinearMap.snd ℝ _ _
    let c0 : Vec3 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _
    let c1 : Vec3 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)
    let c2 : Vec3 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)
    have x10 := hcl (c0.comp (g1.comp f1))
    have x11 := hcl (c1.comp (g1.comp f1))
    have x12 := hcl (c2.comp (g1.comp f1))
    have x20 := hcl (c0.comp (g2.comp f1))
    have x21 := hcl (c1.comp (g2.comp f1))
    have x22 := hcl (c2.comp (g2.comp f1))
    have k10 := hcl (c0.comp (g1.comp f2))
    have k11 := hcl (c1.comp (g1.comp f2))
    have k12 := hcl (c2.comp (g1.comp f2))
    have k20 := hcl (c0.comp (g2.comp f2))
    have k21 := hcl (c1.comp (g2.comp f2))
    have k22 := hcl (c2.comp (g2.comp f2))
    have hconst : ∀ r : ℝ, (fun _ : P => r).HasTemperateGrowth := fun r =>
      Function.HasTemperateGrowth.const r
    exact ((hasTemperateGrowth_schwartz_mul rho ((((hconst s).add x10).sub x20).sub (hconst be))
      k10).mul (hasTemperateGrowth_schwartz_mul rho (((hconst (c - s / 2)).add x20).sub (hconst al))
      (k10.add k20))).mul (Complex.hasTemperateGrowth_exp_mul_I.comp
        (((k11.mul x11).add (k12.mul x12)).add ((k21.mul x21).add (k22.mul x22))).neg)
  let w : Vec3 × Vec3 → ℂ := fun x => (psiKernelOf S x.1 : ℂ) * (psiKernelOf S x.2 : ℂ)
  have hw_cont : Continuous w :=
    (Complex.continuous_ofReal.comp (hKsm.continuous.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp (hKsm.continuous.comp continuous_snd))
  have hw_supp : HasCompactSupport w := by
    refine HasCompactSupport.intro (hKc.isCompact.prod hKc.isCompact) fun x hx => ?_
    by_contra hne
    refine hx ⟨subset_tsupport _ fun h0 => hne ?_, subset_tsupport _ fun h0 => hne ?_⟩ <;>
      simp [w, h0]
  choose C N r hC hbd using fun k n => seminorm_slice_mul_le hGam k n
  obtain ⟨M, hM, -⟩ := exists_schwartz_slice_integral (μ := (volume : Measure (Vec3 × Vec3)))
    hGam S₀ (fun x => x) w continuous_id.aestronglyMeasurable hw_cont.aestronglyMeasurable
    (fun k n p => C k n * (1 + ‖p‖) ^ N k n *
      (Finset.Iic (r k n)).sup (schwartzSeminormFamily ℂ (Vec3 × Vec3) ℂ) S₀)
    (fun k n p Ψ hΨ => hbd k n p S₀ Ψ hΨ) (fun k n => by
      refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
      exact (hw_supp.norm).mul_right)
  refine ⟨M, fun k₁ k₂ h1 h2 => ?_, fun k₁ k₂ hne h0 => ?_⟩
  · have hpt : ∀ x : Vec3 × Vec3, w x * (Gam (x, (k₁, k₂)) * S₀ (k₁, k₂)) =
        (Complex.exp (-(((c + s / 2) * k₁.1 + (c - s / 2) * k₂.1 : ℝ) : ℂ)) *
          pairProfile f (k₁.2, k₂.2)) * ((planeWave k₁ x.1 * (psiKernelOf S x.1 : ℂ)) *
            (planeWave k₂ x.2 * (psiKernelOf S x.2 : ℂ))) := by
      rintro ⟨x₁, x₂⟩
      by_cases h3 : psiKernelOf S x₁ = 0
      · simp [w, h3]
      by_cases h4 : psiKernelOf S x₂ = 0
      · simp [w, h4]
      have h5 := abs_lt.mp (hKt x₁ h3)
      have h6 := abs_lt.mp (hKt x₂ h4)
      have r1 : 0 ≤ (s + x₁.1 - x₂.1 - be) * k₁.1 := mul_nonneg (by linarith) h1
      have r2 : 0 ≤ (c - s / 2 + x₂.1 - al) * (k₁.1 + k₂.1) := mul_nonneg (by linarith) h2
      have r3 : 0 ≤ be * k₁.1 := mul_nonneg hbe0.le h1
      have r4 : 0 ≤ al * (k₁.1 + k₂.1) := mul_nonneg hal0.le h2
      have hexp : rho ((s + x₁.1 - x₂.1 - be) * k₁.1) *
          rho ((c - s / 2 + x₂.1 - al) * (k₁.1 + k₂.1)) *
          Complex.exp (((-(k₁.2.1 * x₁.2.1 + k₁.2.2 * x₁.2.2 +
            (k₂.2.1 * x₂.2.1 + k₂.2.2 * x₂.2.2)) : ℝ) : ℂ) * Complex.I) *
          (rho (be * k₁.1) * rho (al * (k₁.1 + k₂.1))) =
          Complex.exp (-(((c + s / 2) * k₁.1 + (c - s / 2) * k₂.1 : ℝ) : ℂ)) *
            (planeWave k₁ x₁ * planeWave k₂ x₂) := by
        rw [hrho _ r1, hrho _ r2, hrho _ r3, hrho _ r4]
        simp only [planeWave, dot2, ← Complex.exp_add]
        congr 1
        push_cast; ring
      simp only [w, Gam, hS₀, hG]
      linear_combination ((psiKernelOf S x₁ : ℂ) * (psiKernelOf S x₂ : ℂ) *
        pairProfile f (k₁.2, k₂.2)) * hexp
    rw [hM]
    simp_rw [hpt]
    rw [integral_const_mul]
    have h3 := integral_prod_mul (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))
      (fun x => planeWave k₁ x * (psiKernelOf S x : ℂ))
      (fun x => planeWave k₂ x * (psiKernelOf S x : ℂ))
    have h4 : ∫ x : Vec3 × Vec3, (planeWave k₁ x.1 * (psiKernelOf S x.1 : ℂ)) *
        (planeWave k₂ x.2 * (psiKernelOf S x.2 : ℂ)) = kernelLaplace S k₁ * kernelLaplace S k₂ := h3
    rw [h4]; ring
  · refine hne ?_
    rw [hM]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    simp [hS₀, hG, h0]

/-! #### Two-field states, exchange of the fields, and uniform bounds in time -/

private lemma hasTemperateGrowth_comp_fst {P V F : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : P → F} (hg : g.HasTemperateGrowth) :
    (fun q : P × V => g q.1).HasTemperateGrowth :=
  hg.comp (ContinuousLinearMap.fst ℝ P V).hasTemperateGrowth

private lemma hasTemperateGrowth_comp_snd {P V F : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : V → F} (hg : g.HasTemperateGrowth) :
    (fun q : P × V => g q.2).HasTemperateGrowth :=
  hg.comp (ContinuousLinearMap.snd ℝ P V).hasTemperateGrowth

/-- Finite suprema of Schwartz seminorms under multiplication by slices of a temperate function. -/
private lemma sup_seminorm_slice_mul_le {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {G : P × V → ℂ} (hG : G.HasTemperateGrowth)
    (s : Finset (ℕ × ℕ)) : ∃ (C : ℝ) (N : ℕ) (r : ℕ × ℕ), 0 ≤ C ∧
      ∀ (p : P) (Φ Ψ : SchwartzMap V ℂ), (∀ x, Ψ x = G (p, x) * Φ x) →
        s.sup (schwartzSeminormFamily ℂ V ℂ) Ψ ≤
          C * (1 + ‖p‖) ^ N * (Finset.Iic r).sup (schwartzSeminormFamily ℂ V ℂ) Φ := by
  choose C N r hC hbd using fun i : ℕ × ℕ => seminorm_slice_mul_le hG i.1 i.2
  refine ⟨∑ i ∈ s, C i, s.sup N, s.sup r, Finset.sum_nonneg fun i _ => hC i, fun p Φ Ψ hΨ => ?_⟩
  have hS : (0 : ℝ) ≤ (Finset.Iic (s.sup r)).sup (schwartzSeminormFamily ℂ V ℂ) Φ :=
    apply_nonneg _ _
  refine Seminorm.finset_sup_apply_le (mul_nonneg (mul_nonneg
    (Finset.sum_nonneg fun i _ => hC i) (by positivity)) hS) fun i hi => ?_
  refine (hbd i p Φ Ψ hΨ).trans ?_
  have h1 : C i ≤ ∑ i ∈ s, C i := Finset.single_le_sum (fun j _ => hC j) hi
  have h2 : (1 + ‖p‖) ^ N i ≤ (1 + ‖p‖) ^ s.sup N :=
    pow_le_pow_right₀ (by linarith [norm_nonneg p]) (Finset.le_sup hi)
  have h3 : (Finset.Iic (r i)).sup (schwartzSeminormFamily ℂ V ℂ) Φ ≤
      (Finset.Iic (s.sup r)).sup (schwartzSeminormFamily ℂ V ℂ) Φ :=
    (Finset.sup_mono (Finset.Iic_subset_Iic.mpr (Finset.le_sup hi)) :
      (Finset.Iic (r i)).sup (schwartzSeminormFamily ℂ V ℂ) ≤ _) Φ
  have h4 : (0 : ℝ) ≤ (Finset.Iic (r i)).sup (schwartzSeminormFamily ℂ V ℂ) Φ := apply_nonneg _ _
  have h5 := hC i
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ i ∈ s, C i := ⟨_, rfl⟩
  rw [← hA] at h1 ⊢
  have h6 : 0 ≤ A := h5.trans h1
  gcongr

/-- Schwartz seminorms over the reals are dominated by those over the complex numbers. -/
private lemma sup_seminorm_real_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Finset (ℕ × ℕ)) (M : SchwartzMap V ℂ) :
    s.sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) M ≤
      s.sup (schwartzSeminormFamily ℂ V ℂ) M := by
  refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun i hi => ?_
  refine (M.seminorm_le_bound ℝ i.1 i.2 (apply_nonneg _ _) fun x =>
    M.le_seminorm ℂ i.1 i.2 x).trans ?_
  exact (Finset.le_sup (f := schwartzSeminormFamily ℂ V ℂ) hi) M

/-- One-particle phase `exp (i τ (e - ω(p)))`. -/
private noncomputable def phaseOne (m : ℝ) (q : ℝ × Vec3) : ℂ :=
  Complex.exp (Complex.I * (q.1 : ℂ) * ((q.2.1 - omega m q.2.2 : ℝ) : ℂ))

/-- Two-particle phase `exp (i τ (e₁ - ω(p₁) + e₂ - ω(p₂)))`. -/
private noncomputable def phaseTwo (m : ℝ) (q : ℝ × (Vec3 × Vec3)) : ℂ :=
  Complex.exp (Complex.I * (q.1 : ℂ) *
    ((q.2.1.1 - omega m q.2.1.2 + q.2.2.1 - omega m q.2.2.2 : ℝ) : ℂ))

private lemma phaseTwo_eq (m τ : ℝ) (k₁ k₂ : Vec3) :
    phaseTwo m (τ, (k₁, k₂)) = phaseOne m (τ, k₁) * phaseOne m (τ, k₂) := by
  simp only [phaseTwo, phaseOne]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma phaseOne_add (m τ h : ℝ) (k : Vec3) :
    phaseOne m (τ + h, k) = phaseOne m (τ, k) * phaseOne m (h, k) := by
  simp only [phaseOne]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma hasTemperateGrowth_phaseOne {m : ℝ} (hm : 0 < m) :
    (phaseOne m).HasTemperateGrowth := by
  have h1 : (fun q : ℝ × Vec3 => q.1 * (q.2.1 - omega m q.2.2)).HasTemperateGrowth :=
    (hasTemperateGrowth_comp_fst Function.HasTemperateGrowth.id').mul
      (hasTemperateGrowth_comp_snd ((hasTemperateGrowth_comp_fst (V := ℝ × ℝ)
        Function.HasTemperateGrowth.id').sub
        (hasTemperateGrowth_comp_snd (P := ℝ) (hasTemperateGrowth_omega hm))))
  have h2 : phaseOne m = (fun x : ℝ => Complex.exp (x * Complex.I)) ∘
      fun q : ℝ × Vec3 => q.1 * (q.2.1 - omega m q.2.2) := by
    funext q
    simp only [phaseOne, Function.comp]
    congr 1; push_cast; ring
  rw [h2]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp h1

private lemma hasTemperateGrowth_phaseTwo {m : ℝ} (hm : 0 < m) (τ : ℝ) :
    (fun k : Vec3 × Vec3 => phaseTwo m (τ, k)).HasTemperateGrowth := by
  have h1 := hasTemperateGrowth_slice (hasTemperateGrowth_phaseOne hm) τ
  have h2 : (fun k : Vec3 × Vec3 => phaseTwo m (τ, k)) =
      fun k : Vec3 × Vec3 => phaseOne m (τ, k.1) * phaseOne m (τ, k.2) :=
    funext fun k => phaseTwo_eq m τ k.1 k.2
  rw [h2]
  exact (hasTemperateGrowth_comp_fst h1).mul (hasTemperateGrowth_comp_snd h1)

section Field

variable {S : FourCurrentSystem} {SL : SourceSlabLimit S.source} (SP : SpinPairFieldLimit S SL)

/-- A one-particle symbol vanishing on the one-spin spectral support. -/
private def VanishesOnSpectrum (a : Vec3 → ℂ) : Prop :=
  ∀ (lam : ℝ) (p : Vec2), lam = S.m ∨ S.m + SP.ε₁ ≤ lam →
    a (Real.sqrt (lam ^ 2 + normSq2 p), p) = 0

/-- One-field states only see the one-spin spectral support. -/
private lemma field1_eq_zero (f : SchwartzMap Vec3 ℂ) (hf : VanishesOnSpectrum SP f) :
    SP.field1 f = 0 := by
  have hae : ∀ᵐ lam ∂SP.σ, lam = S.m ∨ S.m + SP.ε₁ ≤ lam := by
    have hnull : SP.σ (Set.Iio S.m ∪ Set.Ioo S.m (S.m + SP.ε₁)) = 0 :=
      measure_union_null SP.hσ_gap_low SP.hσ_gap_hi
    refine measure_mono_null (fun lam hlam => ?_) hnull
    have h1 : ¬(lam = S.m ∨ S.m + SP.ε₁ ≤ lam) := hlam
    push Not at h1
    rcases lt_or_gt_of_ne h1.1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, h1.2⟩
  have hinner : inner ℂ (SP.field1 f) (SP.field1 f) = 0 := by
    refine (SP.hfield1_inner f f).trans ?_
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with lam hlam
    refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
    simp [hf lam p hlam]
  exact inner_self_eq_zero.mp hinner

/-- Two-field states whose first-particle symbol vanishes on the one-spin spectrum are zero. -/
private lemma field2_eq_zero (a : Vec3 → ℂ) (ha : a.HasTemperateGrowth)
    (hav : VanishesOnSpectrum SP a) (M M' : SchwartzMap (Vec3 × Vec3) ℂ)
    (hM : ∀ k₁ k₂, M' (k₁, k₂) = a k₁ * M (k₁, k₂)) : SP.field2 M' = 0 := by
  have ha' : (fun k : Vec3 × Vec3 => a k.1).HasTemperateGrowth := hasTemperateGrowth_comp_fst ha
  let T : SchwartzMap (Vec3 × Vec3) ℂ →L[ℂ] Lp ℂ 2 SP.ν :=
    SP.field2.comp (SchwartzMap.smulLeftCLM ℂ (fun k : Vec3 × Vec3 => a k.1))
  have hT : ∀ Ψ ∈ (tensorSpan Vec3 Vec3 : Set (SchwartzMap (Vec3 × Vec3) ℂ)), T Ψ = 0 := by
    intro Ψ hΨ
    refine Submodule.span_induction (p := fun Ψ _ => T Ψ = 0) ?_ (map_zero T) ?_ ?_ hΨ
    · rintro Ψ ⟨f, g, hfg⟩
      refine SP.hfield2_zero_of_field1 (SchwartzMap.smulLeftCLM ℂ a f) g _ (fun k₁ k₂ => ?_)
        (field1_eq_zero SP _ fun lam p hlam => ?_)
      · change SchwartzMap.smulLeftCLM ℂ (fun k : Vec3 × Vec3 => a k.1) Ψ (k₁, k₂) = _
        rw [SchwartzMap.smulLeftCLM_apply_apply ha', SchwartzMap.smulLeftCLM_apply_apply ha, hfg]
        simp only [smul_eq_mul]; ring
      · rw [SchwartzMap.smulLeftCLM_apply_apply ha, hav lam p hlam, zero_smul]
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro c x _ hx; rw [map_smul, hx, smul_zero]
  have hext : (T : SchwartzMap (Vec3 × Vec3) ℂ → Lp ℂ 2 SP.ν) = fun _ => 0 :=
    Continuous.ext_on (dense_tensorSpan Vec3 Vec3) T.continuous continuous_const hT
  have h1 : M' = SchwartzMap.smulLeftCLM ℂ (fun k : Vec3 × Vec3 => a k.1) M := by
    ext ⟨k₁, k₂⟩
    rw [hM, SchwartzMap.smulLeftCLM_apply_apply ha', smul_eq_mul]
  rw [h1]
  exact congrFun hext M

/-- Two-field states whose second-particle symbol vanishes on the one-spin spectrum decay like
`(1 + |τ|)⁻²`, by exchanging the two fields. -/
private lemma exists_field2_decay {K₁ K₂ : Set Vec2} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hdisj : DisjointVelocities S.m K₁ K₂) :
    ∃ (C : ℝ) (r : ℕ × ℕ), 0 ≤ C ∧ ∀ (a : Vec3 → ℂ), a.HasTemperateGrowth →
      VanishesOnSpectrum SP a → ∀ N M : SchwartzMap (Vec3 × Vec3) ℂ,
      (∀ k₁ k₂, M (k₁, k₂) = a k₂ * N (k₁, k₂)) →
      (∀ k₁ k₂ : Vec3, M (k₁, k₂) ≠ 0 → k₁.2 ∈ K₁ ∧ k₂.2 ∈ K₂) →
      ∀ (τ : ℝ) (Mτ : SchwartzMap (Vec3 × Vec3) ℂ),
      (∀ k, Mτ k = phaseTwo S.m (τ, k) * M k) →
      ‖SP.field2 Mτ‖ ≤ C * (Finset.Iic r).sup (schwartzSeminormFamily ℂ (Vec3 × Vec3) ℂ) M /
        (1 + |τ|) ^ 2 := by
  obtain ⟨N_k, N_n, C, hC, hbd⟩ :=
    sec6_disjoint_velocity_commutator_decay S SL SP K₁ K₂ hK₁ hK₂ hdisj
  refine ⟨C, (N_k, N_n), hC, fun a ha hav N M hM hsupp τ Mτ hMτ => ?_⟩
  let sw : (Vec3 × Vec3) ≃L[ℝ] (Vec3 × Vec3) := ContinuousLinearEquiv.prodComm ℝ Vec3 Vec3
  let Ms : SchwartzMap (Vec3 × Vec3) ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ sw Mτ
  have hMs : ∀ k₁ k₂, Ms (k₁, k₂) = Mτ (k₂, k₁) := fun k₁ k₂ => rfl
  let Ns : SchwartzMap (Vec3 × Vec3) ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ sw
    (SchwartzMap.smulLeftCLM ℂ (fun k => phaseTwo S.m (τ, k)) N)
  have hNs : ∀ k₁ k₂, Ns (k₁, k₂) = phaseTwo S.m (τ, (k₂, k₁)) * N (k₂, k₁) := fun k₁ k₂ => by
    change (SchwartzMap.smulLeftCLM ℂ (fun k => phaseTwo S.m (τ, k)) N) (k₂, k₁) = _
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_phaseTwo S.hm_pos τ), smul_eq_mul]
  have hzero : SP.field2 Ms = 0 := by
    refine field2_eq_zero SP a ha hav Ns Ms fun k₁ k₂ => ?_
    rw [hMs, hMτ, hM, hNs]; ring
  have h1 := hbd M hsupp τ Mτ Ms (fun k₁ k₂ => by rw [hMτ, mul_comm]; rfl) hMs
  rw [hzero, sub_zero] at h1
  have h2 := sup_seminorm_real_le (Finset.Iic (N_k, N_n)) M
  exact h1.trans (by gcongr)

/-- Discrete Cook estimate: unit steps bounded by `D / (1 + |τ|)²` give a uniform bound. -/
private lemma norm_sub_le_of_unit_steps {E : Type*} [NormedAddCommGroup E] (u : ℝ → E) (D : ℝ)
    (hD : 0 ≤ D) (hu : ∀ τ h : ℝ, |h| ≤ 1 → ‖u (τ + h) - u τ‖ ≤ D / (1 + |τ|) ^ 2) (τ : ℝ) :
    ‖u τ - u 0‖ ≤ D * ((∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2) + 1) := by
  have hsum : Summable fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2 := by
    have h1 : Summable fun j : ℕ => 1 / (j : ℝ) ^ 2 := Real.summable_one_div_nat_pow.mpr one_lt_two
    simpa using (summable_nat_add_iff 1).mpr h1
  obtain ⟨sg, hsg, t, ht, hτ⟩ : ∃ sg : ℝ, |sg| = 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ τ = sg * t := by
    rcases le_total 0 τ with h | h
    · exact ⟨1, abs_one, τ, h, (one_mul _).symm⟩
    · exact ⟨-1, by simp, -τ, by linarith, by ring⟩
  have hstep : ∀ n : ℕ, ‖u (sg * n) - u 0‖ ≤ D * ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hu (sg * n) sg hsg.le
      have h2 : |sg * (n : ℝ)| = n := by rw [abs_mul, hsg, one_mul, Nat.abs_cast]
      rw [h2] at h1
      have h3 : sg * ((n + 1 : ℕ) : ℝ) = sg * n + sg := by push_cast; ring
      rw [h3, Finset.sum_range_succ, mul_add]
      have h4 : u (sg * n + sg) - u 0 = (u (sg * n) - u 0) + (u (sg * n + sg) - u (sg * n)) := by
        abel
      rw [h4]
      refine (norm_add_le _ _).trans (add_le_add ih (h1.trans (le_of_eq ?_)))
      rw [mul_one_div, add_comm (1 : ℝ)]
  have hfl : t - ⌊t⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one t]
  have hfl0 : 0 ≤ t - ⌊t⌋₊ := by linarith [Nat.floor_le ht]
  have h1 := hu (sg * ⌊t⌋₊) (sg * (t - ⌊t⌋₊)) (by
    rw [abs_mul, hsg, one_mul, abs_of_nonneg hfl0]; exact hfl)
  have h2 : sg * (⌊t⌋₊ : ℝ) + sg * (t - ⌊t⌋₊) = τ := by rw [hτ]; ring
  rw [h2] at h1
  have h3 : D / (1 + |sg * (⌊t⌋₊ : ℝ)|) ^ 2 ≤ D := by
    refine div_le_self hD ?_
    exact one_le_pow₀ (by linarith [abs_nonneg (sg * (⌊t⌋₊ : ℝ))])
  have h4 : u τ - u 0 = (u τ - u (sg * ⌊t⌋₊)) + (u (sg * ⌊t⌋₊) - u 0) := by abel
  have h5 : ∑ j ∈ Finset.range ⌊t⌋₊, 1 / ((j : ℝ) + 1) ^ 2 ≤ ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 :=
    hsum.sum_le_tsum _ fun j _ => by positivity
  rw [h4]
  calc _ ≤ D + D * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 :=
        (norm_add_le _ _).trans (add_le_add (h1.trans h3)
          ((hstep _).trans (mul_le_mul_of_nonneg_left h5 hD)))
    _ = _ := by ring

/-- A smooth compactly supported one-particle cutoff in the mass window `(a, b)`. -/
private structure IsWindowCutoff (a b : ℝ) (chi : Vec3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ chi
  supp : HasCompactSupport chi
  window : ∀ k ∈ tsupport chi, 0 < k.1 ∧ a ^ 2 < k.1 ^ 2 - normSq2 k.2 ∧
    k.1 ^ 2 - normSq2 k.2 < b ^ 2
  bound : ∀ k, 0 ≤ chi k ∧ chi k ≤ 1

private lemma IsWindowCutoff.temperate {a b : ℝ} {chi : Vec3 → ℝ} (h : IsWindowCutoff a b chi) :
    (fun k => (chi k : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (h.supp.hasTemperateGrowth h.smooth)

/-- The product cutoff on two-particle momentum space. -/
private def cutTwo (chi₁ chi₂ : Vec3 → ℝ) (k : Vec3 × Vec3) : ℂ := (chi₁ k.1 : ℂ) * (chi₂ k.2 : ℂ)

private lemma hasTemperateGrowth_cutTwo {a b : ℝ} {chi₁ chi₂ : Vec3 → ℝ}
    (h₁ : IsWindowCutoff a b chi₁) (h₂ : IsWindowCutoff a b chi₂) :
    (cutTwo chi₁ chi₂).HasTemperateGrowth :=
  (hasTemperateGrowth_comp_fst h₁.temperate).mul (hasTemperateGrowth_comp_snd h₂.temperate)

/-- The evolved two-field state with cutoffs, as a continuous linear map of the symbol. -/
private noncomputable def cookState (chi₁ chi₂ : Vec3 → ℝ) (τ : ℝ) :
    SchwartzMap (Vec3 × Vec3) ℂ →L[ℂ] Lp ℂ 2 SP.ν :=
  SP.field2.comp (SchwartzMap.smulLeftCLM ℂ
    (fun k => phaseTwo S.m (τ, k) * cutTwo chi₁ chi₂ k))

private lemma cookState_eq {a b : ℝ} {chi₁ chi₂ : Vec3 → ℝ}
    (h₁ : IsWindowCutoff a b chi₁) (h₂ : IsWindowCutoff a b chi₂) (τ : ℝ)
    (M Mτ : SchwartzMap (Vec3 × Vec3) ℂ)
    (hM : ∀ k, Mτ k = phaseTwo S.m (τ, k) * cutTwo chi₁ chi₂ k * M k) :
    cookState SP chi₁ chi₂ τ M = SP.field2 Mτ := by
  have ht : (fun k => phaseTwo S.m (τ, k) * cutTwo chi₁ chi₂ k).HasTemperateGrowth :=
    (hasTemperateGrowth_phaseTwo S.hm_pos τ).mul (hasTemperateGrowth_cutTwo h₁ h₂)
  have h : SchwartzMap.smulLeftCLM ℂ (fun k => phaseTwo S.m (τ, k) * cutTwo chi₁ chi₂ k) M = Mτ := by
    ext k
    rw [SchwartzMap.smulLeftCLM_apply_apply ht, hM, smul_eq_mul]
  change SP.field2 (SchwartzMap.smulLeftCLM ℂ _ M) = _
  rw [h]

/-- `(exp (i h (e - ω)) - 1) χ` vanishes on the one-spin spectrum: on the shell the phase is one,
and above the gap the cutoff is zero. -/
private lemma vanishesOnSpectrum_phase {a b : ℝ} (hb : 0 ≤ b) (hbε : b ≤ S.m + SP.ε₁)
    {chi : Vec3 → ℝ} (h : IsWindowCutoff a b chi) (t : ℝ) :
    VanishesOnSpectrum SP (fun k => (phaseOne S.m (t, k) - 1) * (chi k : ℂ)) := by
  rintro lam p (rfl | hlam)
  · have h1 : phaseOne S.m (t, (Real.sqrt (S.m ^ 2 + normSq2 p), p)) = 1 := by
      simp [phaseOne, omega]
    simp only [h1, sub_self, zero_mul]
  · have hn : 0 ≤ normSq2 p := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have h1 : chi (Real.sqrt (lam ^ 2 + normSq2 p), p) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
      have h2 := (h.window _ hmem).2.2
      simp only at h2
      rw [Real.sq_sqrt (by positivity)] at h2
      nlinarith
    simp only [h1, Complex.ofReal_zero, mul_zero]

/-- Unit time steps of the cut-off evolved state are `O((1 + |τ|)⁻²)`. -/
private lemma exists_cookState_step {a b : ℝ} (hb : 0 ≤ b) (hbε : b ≤ S.m + SP.ε₁)
    {chi₁ chi₂ : Vec3 → ℝ} (h₁ : IsWindowCutoff a b chi₁) (h₂ : IsWindowCutoff a b chi₂)
    (hdisj : DisjointVelocities S.m (Prod.snd '' tsupport chi₁) (Prod.snd '' tsupport chi₂)) :
    ∃ (C : ℝ) (r : ℕ × ℕ), 0 ≤ C ∧ ∀ (M : SchwartzMap (Vec3 × Vec3) ℂ) (τ h : ℝ), |h| ≤ 1 →
      ‖cookState SP chi₁ chi₂ (τ + h) M - cookState SP chi₁ chi₂ τ M‖ ≤
        C * (Finset.Iic r).sup (schwartzSeminormFamily ℂ (Vec3 × Vec3) ℂ) M / (1 + |τ|) ^ 2 := by
  obtain ⟨C₁, r₁, hC₁, hdec⟩ := exists_field2_decay SP
    (h₁.supp.isCompact.image continuous_snd) (h₂.supp.isCompact.image continuous_snd) hdisj
  have hphase := hasTemperateGrowth_phaseOne S.hm_pos
  have hG : (fun q : ℝ × (Vec3 × Vec3) => (phaseOne S.m (q.1, q.2.2) - 1) *
      (chi₂ q.2.2 : ℂ) * (chi₁ q.2.1 : ℂ)).HasTemperateGrowth := by
    have e1 : (fun q : ℝ × (Vec3 × Vec3) => phaseOne S.m (q.1, q.2.2)).HasTemperateGrowth :=
      hphase.comp ((ContinuousLinearMap.fst ℝ ℝ (Vec3 × Vec3)).prod
        ((ContinuousLinearMap.snd ℝ Vec3 Vec3).comp
          (ContinuousLinearMap.snd ℝ ℝ (Vec3 × Vec3)))).hasTemperateGrowth
    exact ((e1.sub (Function.HasTemperateGrowth.const 1)).mul
      (hasTemperateGrowth_comp_snd (P := ℝ)
        (hasTemperateGrowth_comp_snd (P := Vec3) h₂.temperate))).mul
      (hasTemperateGrowth_comp_snd (P := ℝ)
        (hasTemperateGrowth_comp_fst (V := Vec3) h₁.temperate))
  obtain ⟨C₂, N, r₂, hC₂, hsem⟩ := sup_seminorm_slice_mul_le hG (Finset.Iic r₁)
  refine ⟨C₁ * (C₂ * 2 ^ N), r₂, by positivity, fun M τ h hh => ?_⟩
  have hφ := hasTemperateGrowth_phaseTwo S.hm_pos τ
  have hφh := hasTemperateGrowth_slice hphase h
  have ha : ∀ {chi : Vec3 → ℝ}, IsWindowCutoff a b chi →
      (fun k : Vec3 => (phaseOne S.m (h, k) - 1) * (chi k : ℂ)).HasTemperateGrowth := fun hchi =>
    (hφh.sub (Function.HasTemperateGrowth.const 1)).mul hchi.temperate
  have hGh := hasTemperateGrowth_slice hG h
  -- the part vanishing on the first shell
  have hA : (fun k : Vec3 × Vec3 => phaseTwo S.m (τ, k) * phaseOne S.m (h, k.2) *
      (chi₂ k.2 : ℂ)).HasTemperateGrowth :=
    (hφ.mul (hasTemperateGrowth_comp_snd hφh)).mul (hasTemperateGrowth_comp_snd h₂.temperate)
  let M₁ := SchwartzMap.smulLeftCLM ℂ (fun k : Vec3 × Vec3 => phaseTwo S.m (τ, k) *
    phaseOne S.m (h, k.2) * (chi₂ k.2 : ℂ)) M
  let M₁' := SchwartzMap.smulLeftCLM ℂ
    (fun k : Vec3 × Vec3 => (phaseOne S.m (h, k.1) - 1) * (chi₁ k.1 : ℂ)) M₁
  have hM₁' : ∀ k : Vec3 × Vec3, M₁' k = (phaseOne S.m (h, k.1) - 1) * (chi₁ k.1 : ℂ) *
      (phaseTwo S.m (τ, k) * phaseOne S.m (h, k.2) * (chi₂ k.2 : ℂ) * M k) := fun k => by
    simp only [M₁', M₁]
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_comp_fst (ha h₁)),
      SchwartzMap.smulLeftCLM_apply_apply hA, smul_eq_mul, smul_eq_mul]
  have hzero : SP.field2 M₁' = 0 := by
    refine field2_eq_zero SP _ (ha h₁) (vanishesOnSpectrum_phase SP hb hbε h₁ h) M₁ M₁'
      fun k₁ k₂ => ?_
    simp only [M₁']
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_comp_fst (ha h₁)), smul_eq_mul]
  -- the part vanishing on the second shell
  let N₂ := SchwartzMap.smulLeftCLM ℂ (fun k : Vec3 × Vec3 => (chi₁ k.1 : ℂ)) M
  let M₂ := SchwartzMap.smulLeftCLM ℂ (fun k : Vec3 × Vec3 => (phaseOne S.m (h, k.2) - 1) *
      (chi₂ k.2 : ℂ) * (chi₁ k.1 : ℂ)) M
  let M₂' := SchwartzMap.smulLeftCLM ℂ (fun k : Vec3 × Vec3 => phaseTwo S.m (τ, k)) M₂
  have hM₂ : ∀ k : Vec3 × Vec3, M₂ k = (phaseOne S.m (h, k.2) - 1) *
      (chi₂ k.2 : ℂ) * (chi₁ k.1 : ℂ) * M k := fun k => SchwartzMap.smulLeftCLM_apply_apply hGh M k
  have hM₂' : ∀ k : Vec3 × Vec3, M₂' k = phaseTwo S.m (τ, k) * M₂ k := fun k =>
    SchwartzMap.smulLeftCLM_apply_apply hφ M₂ k
  have hN₂ : ∀ k : Vec3 × Vec3, N₂ k = (chi₁ k.1 : ℂ) * M k := fun k =>
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_comp_fst h₁.temperate) M k
  have hdec₂ := hdec _ (ha h₂) (vanishesOnSpectrum_phase SP hb hbε h₂ h) N₂ M₂
    (fun k₁ k₂ => by rw [hM₂, hN₂]; ring) (fun k₁ k₂ hne => by
      rw [hM₂] at hne
      have h3 : chi₁ k₁ ≠ 0 := fun h0 => hne (by simp [h0])
      have h4 : chi₂ k₂ ≠ 0 := fun h0 => hne (by simp [h0])
      exact ⟨⟨k₁, subset_tsupport _ h3, rfl⟩, ⟨k₂, subset_tsupport _ h4, rfl⟩⟩) τ M₂' hM₂'
  have hsplit : cookState SP chi₁ chi₂ (τ + h) M - cookState SP chi₁ chi₂ τ M =
      SP.field2 M₂' := by
    have h5 : SP.field2 (M₁' + M₂') = SP.field2 M₂' := by rw [map_add, hzero, zero_add]
    rw [← h5]
    have ht : ∀ τ : ℝ, (fun k => phaseTwo S.m (τ, k) * cutTwo chi₁ chi₂ k).HasTemperateGrowth :=
      fun τ => (hasTemperateGrowth_phaseTwo S.hm_pos τ).mul (hasTemperateGrowth_cutTwo h₁ h₂)
    change SP.field2 (SchwartzMap.smulLeftCLM ℂ _ M) - SP.field2 (SchwartzMap.smulLeftCLM ℂ _ M) = _
    rw [← map_sub]
    congr 1
    ext ⟨k₁, k₂⟩
    rw [sub_apply, add_apply, SchwartzMap.smulLeftCLM_apply_apply (ht _),
      SchwartzMap.smulLeftCLM_apply_apply (ht _), hM₁', hM₂', hM₂]
    simp only [phaseTwo_eq, phaseOne_add, cutTwo, smul_eq_mul]
    ring
  rw [hsplit]
  refine hdec₂.trans ?_
  have h6 := hsem h M M₂ hM₂
  have h7 : (0 : ℝ) ≤ (Finset.Iic r₂).sup (schwartzSeminormFamily ℂ (Vec3 × Vec3) ℂ) M :=
    apply_nonneg _ _
  have h8 : (1 + ‖h‖) ^ N ≤ 2 ^ N := by
    gcongr; rw [Real.norm_eq_abs]; linarith
  have h9 : C₁ * (Finset.Iic r₁).sup (schwartzSeminormFamily ℂ (Vec3 × Vec3) ℂ) M₂ ≤
      C₁ * (C₂ * 2 ^ N) * (Finset.Iic r₂).sup (schwartzSeminormFamily ℂ (Vec3 × Vec3) ℂ) M := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h6.trans ?_) hC₁
    gcongr
  gcongr

/-- A continuous linear map out of Schwartz space is bounded by finitely many seminorms. -/
private lemma exists_clm_bound {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (T : SchwartzMap V ℂ →L[ℂ] H) :
    ∃ (C : ℝ) (r : ℕ × ℕ), 0 ≤ C ∧ ∀ M,
      ‖T M‖ ≤ C * (Finset.Iic r).sup (schwartzSeminormFamily ℂ V ℂ) M := by
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ V ℂ)
    ((normSeminorm ℂ H).comp (T : SchwartzMap V ℂ →ₗ[ℂ] H)) (continuous_norm.comp T.continuous)
  refine ⟨C, s.sup id, C.2, fun M => (hC M).trans ?_⟩
  have h1 : s ⊆ Finset.Iic (s.sup id) := fun i hi => Finset.mem_Iic.mpr (Finset.le_sup (f := id) hi)
  exact mul_le_mul_of_nonneg_left ((Finset.sup_mono h1 :
    s.sup (schwartzSeminormFamily ℂ V ℂ) ≤ _) M) C.2

private lemma sup_seminorm_mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r r' : ℕ × ℕ} (h : r ≤ r') (M : SchwartzMap V ℂ) :
    (Finset.Iic r).sup (schwartzSeminormFamily ℂ V ℂ) M ≤
      (Finset.Iic r').sup (schwartzSeminormFamily ℂ V ℂ) M :=
  (Finset.sup_mono (Finset.Iic_subset_Iic.mpr h) :
    (Finset.Iic r).sup (schwartzSeminormFamily ℂ V ℂ) ≤ _) M

/-- The cut-off evolved states are bounded uniformly in time by one Schwartz seminorm. -/
private lemma exists_cookState_bound {a b : ℝ} (hb : 0 ≤ b) (hbε : b ≤ S.m + SP.ε₁)
    {chi₁ chi₂ : Vec3 → ℝ} (h₁ : IsWindowCutoff a b chi₁) (h₂ : IsWindowCutoff a b chi₂)
    (hdisj : DisjointVelocities S.m (Prod.snd '' tsupport chi₁) (Prod.snd '' tsupport chi₂)) :
    ∃ (C : ℝ) (r : ℕ × ℕ), 0 ≤ C ∧ ∀ (τ : ℝ) (M : SchwartzMap (Vec3 × Vec3) ℂ),
      ‖cookState SP chi₁ chi₂ τ M‖ ≤
        C * (Finset.Iic r).sup (schwartzSeminormFamily ℂ (Vec3 × Vec3) ℂ) M := by
  obtain ⟨C₁, r₁, hC₁, hstep⟩ := exists_cookState_step SP hb hbε h₁ h₂ hdisj
  obtain ⟨C₀, r₀, hC₀, hzero⟩ := exists_clm_bound (cookState SP chi₁ chi₂ 0)
  set Z : ℝ := (∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2) + 1 with hZ
  have hZ0 : 0 ≤ Z := add_nonneg (tsum_nonneg fun j => by positivity) zero_le_one
  refine ⟨C₀ + C₁ * Z, r₀ ⊔ r₁, by positivity, fun τ M => ?_⟩
  have hs₀ := sup_seminorm_mono (le_sup_left : r₀ ≤ r₀ ⊔ r₁) M
  have hs₁ := sup_seminorm_mono (le_sup_right : r₁ ≤ r₀ ⊔ r₁) M
  have hn₁ : (0 : ℝ) ≤ (Finset.Iic r₁).sup (schwartzSeminormFamily ℂ (Vec3 × Vec3) ℂ) M :=
    apply_nonneg _ _
  have h3 := norm_sub_le_of_unit_steps (fun τ => cookState SP chi₁ chi₂ τ M) _
    (mul_nonneg hC₁ hn₁) (hstep M) τ
  have h4 : cookState SP chi₁ chi₂ τ M = cookState SP chi₁ chi₂ 0 M +
      (cookState SP chi₁ chi₂ τ M - cookState SP chi₁ chi₂ 0 M) := by abel
  rw [h4]
  refine (norm_add_le _ _).trans ((add_le_add (hzero M) h3).trans ?_)
  rw [← hZ, add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hs₀ hC₀) ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left hs₁ (mul_nonneg hC₁ hZ0)

/-- Convergence on tensor products extends to all Schwartz symbols under a uniform bound. -/
private lemma tendsto_of_tensor {V₁ V₂ H : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {l : Filter ℝ}
    (U : ℝ → SchwartzMap (V₁ × V₂) ℂ →L[ℂ] H) (W : SchwartzMap (V₁ × V₂) ℂ →ₗ[ℂ] H)
    (C : ℝ) (r : ℕ × ℕ) (hC : 0 ≤ C)
    (hU : ∀ τ M, ‖U τ M‖ ≤ C * (Finset.Iic r).sup (schwartzSeminormFamily ℂ (V₁ × V₂) ℂ) M)
    (hW : ∀ M, ‖W M‖ ≤ C * (Finset.Iic r).sup (schwartzSeminormFamily ℂ (V₁ × V₂) ℂ) M)
    (hprod : ∀ (Ψ : SchwartzMap (V₁ × V₂) ℂ) (f : SchwartzMap V₁ ℂ) (g : SchwartzMap V₂ ℂ),
      (∀ x y, Ψ (x, y) = f x * g y) → Tendsto (fun τ => U τ Ψ) l (nhds (W Ψ)))
    (M : SchwartzMap (V₁ × V₂) ℂ) : Tendsto (fun τ => U τ M) l (nhds (W M)) := by
  have hspan : ∀ Ψ ∈ tensorSpan V₁ V₂, Tendsto (fun τ => U τ Ψ) l (nhds (W Ψ)) := by
    intro Ψ hΨ
    refine Submodule.span_induction (p := fun Ψ _ => Tendsto (fun τ => U τ Ψ) l (nhds (W Ψ)))
      ?_ ?_ ?_ ?_ hΨ
    · rintro Ψ ⟨f, g, hfg⟩; exact hprod Ψ f g hfg
    · simp only [map_zero]; exact tendsto_const_nhds
    · intro x y _ _ hx hy; simp only [map_add]; exact hx.add hy
    · intro c x _ hx; simp only [map_smul]; exact hx.const_smul c
  obtain ⟨Φ, hΦ, hΦM⟩ := mem_closure_iff_seq_limit.mp (dense_tensorSpan V₁ V₂ M)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨j, hj⟩ := (((schwartz_withSeminorms ℂ (V₁ × V₂) ℂ).tendsto_nhds' _ _).mp hΦM
    (Finset.Iic r) (ε / 3 / (C + 1)) (by positivity)).exists
  have hsmall : C * (Finset.Iic r).sup (schwartzSeminormFamily ℂ (V₁ × V₂) ℂ) (Φ j - M) <
      ε / 3 := by
    have h1 : (0 : ℝ) ≤ (Finset.Iic r).sup (schwartzSeminormFamily ℂ (V₁ × V₂) ℂ) (Φ j - M) :=
      apply_nonneg _ _
    rw [lt_div_iff₀ (by positivity)] at hj
    linarith
  filter_upwards [Metric.tendsto_nhds.mp (hspan _ (hΦ j)) (ε / 3) (by positivity)] with τ hτ
  rw [dist_eq_norm] at hτ ⊢
  have h2 : U τ M - W M = (U τ (Φ j) - W (Φ j)) - U τ (Φ j - M) + W (Φ j - M) := by
    rw [map_sub, map_sub]; abel
  rw [h2]
  have h3 := norm_add_le ((U τ (Φ j) - W (Φ j)) - U τ (Φ j - M)) (W (Φ j - M))
  have h4 := norm_sub_le (U τ (Φ j) - W (Φ j)) (U τ (Φ j - M))
  linarith [hU τ (Φ j - M), hW (Φ j - M)]

/-! #### Ordered pair states: from compactly supported tests to all ordered tests -/

/-- A small shift changes every Schwartz seminorm by at most a multiple of the shift. -/
private lemma exists_shift_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : SchwartzMap V ℂ) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : V,
      SchwartzMap.seminorm ℂ k n (SchwartzMap.compSubConstCLM ℂ (-v) M - M) ≤
        C * ((1 + ‖v‖) ^ k * ‖v‖) := by
  set s : ℝ := 2 ^ k * ((Finset.Iic (k, n + 1)).sup fun m => SchwartzMap.seminorm ℂ m.1 m.2) M
    with hs
  have hs0 : 0 ≤ s := mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨s, hs0, fun v => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
  have hder : iteratedFDeriv ℝ n (⇑(SchwartzMap.compSubConstCLM ℂ (-v) M - M)) x =
      iteratedFDeriv ℝ n M (x + v) - iteratedFDeriv ℝ n M x := by
    have h1 : (⇑(SchwartzMap.compSubConstCLM ℂ (-v) M - M) : V → ℂ) =
        (fun y => M (y + v)) - ⇑M := by
      funext y; simp
    have h2 : ContDiff ℝ ∞ (fun y => M (y + v)) :=
      (M.smooth ⊤).comp (contDiff_id.add contDiff_const)
    rw [h1, iteratedFDeriv_sub_apply (h2.of_le (by exact_mod_cast le_top)).contDiffAt
      ((M.smooth ⊤).of_le (by exact_mod_cast le_top)).contDiffAt, iteratedFDeriv_comp_add_right]
  have hx0 : 0 < (1 + ‖x‖) ^ k := by positivity
  have hmv : ‖iteratedFDeriv ℝ n M (x + v) - iteratedFDeriv ℝ n M x‖ ≤
      s * (1 + ‖v‖) ^ k / (1 + ‖x‖) ^ k * ‖(x + v) - x‖ := by
    refine (convex_segment x (x + v)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := iteratedFDeriv ℝ n M) (fun z _ => ((M.smooth ⊤).differentiable_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top n)) z) (fun z hz => ?_)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ hx0]
    have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, n + 1)) le_rfl le_rfl M z
    have h2 : ‖z - x‖ ≤ ‖v‖ := by simpa using norm_sub_le_of_mem_segment hz
    have h3 : 1 + ‖x‖ ≤ (1 + ‖z‖) * (1 + ‖v‖) := by
      have := norm_sub_norm_le x z
      rw [norm_sub_rev] at this
      nlinarith [norm_nonneg z, norm_nonneg v, mul_nonneg (norm_nonneg z) (norm_nonneg v)]
    calc ‖iteratedFDeriv ℝ (n + 1) M z‖ * (1 + ‖x‖) ^ k
        ≤ ‖iteratedFDeriv ℝ (n + 1) M z‖ * ((1 + ‖z‖) * (1 + ‖v‖)) ^ k := by gcongr
      _ = ((1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ (n + 1) M z‖) * (1 + ‖v‖) ^ k := by
        rw [mul_pow]; ring
      _ ≤ s * (1 + ‖v‖) ^ k := by gcongr
  rw [hder]
  rw [add_sub_cancel_left] at hmv
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n M (x + v) - iteratedFDeriv ℝ n M x‖
      ≤ (1 + ‖x‖) ^ k * (s * (1 + ‖v‖) ^ k / (1 + ‖x‖) ^ k * ‖v‖) := by
        gcongr; linarith [norm_nonneg x]
    _ = _ := by field_simp

/-- The planar momentum shift of a pair of momenta. -/
private noncomputable def planarShift : (Vec2 × Vec2) →L[ℝ] (Vec3 × Vec3) :=
  (ContinuousLinearMap.inr ℝ ℝ Vec2).prodMap (ContinuousLinearMap.inr ℝ ℝ Vec2)

/-- The planar components of a pair of points. -/
private noncomputable def planarPart : (Vec3 × Vec3) →L[ℝ] (Vec2 × Vec2) :=
  (ContinuousLinearMap.snd ℝ ℝ Vec2).prodMap (ContinuousLinearMap.snd ℝ ℝ Vec2)

private lemma planarShift_apply (q : Vec2 × Vec2) : planarShift q = ((0, q.1), (0, q.2)) := rfl

private lemma planarPart_apply (x : Vec3 × Vec3) : planarPart x = (x.1.2, x.2.2) := rfl

private lemma norm_planarShift (q : Vec2 × Vec2) : ‖planarShift q‖ = ‖q‖ := by
  simp [planarShift_apply, Prod.norm_def]

private lemma norm_planarPart_le (x : Vec3 × Vec3) : ‖planarPart x‖ ≤ ‖x‖ := by
  rw [planarPart_apply]
  exact max_le ((norm_snd_le x.1).trans (norm_fst_le x)) ((norm_snd_le x.2).trans (norm_snd_le x))

/-- Averaging the planar shifts of a symbol: the average differs from the symbol by a Schwartz
function whose seminorms are at most a multiple of the scale of the shifts. -/
private lemma exists_shift_average (a : SchwartzMap (Vec2 × Vec2) ℂ)
    (M : SchwartzMap (Vec3 × Vec3) ℂ) :
    ∃ J : ℕ → ℕ → ℝ, (∀ k n, 0 ≤ J k n) ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      ∃ Ψ : SchwartzMap (Vec3 × Vec3) ℂ,
        (∀ x, Ψ x = ∫ q, a q * (M (x + r • planarShift q) - M x)) ∧
        ∀ k n, SchwartzMap.seminorm ℂ k n Ψ ≤ J k n * r := by
  have hhaar2 : (volume : Measure Vec2).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hhaar : (volume : Measure (Vec2 × Vec2)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  choose C hC0 hC using fun k n => exists_shift_bound M k n
  have hint : ∀ N : ℕ, Integrable (fun q => (1 + ‖q‖) ^ N * ‖a q‖) (volume : Measure (Vec2 × Vec2)) := by
    intro N
    have h1 := ((a.integrable_pow_mul volume 0).add (a.integrable_pow_mul volume N)).const_mul
      (2 ^ N : ℝ)
    refine h1.mono' (by fun_prop) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h2 : (1 + ‖q‖) ^ N ≤ 2 ^ N * (1 + ‖q‖ ^ N) := by
      rcases le_total ‖q‖ 1 with h | h
      · calc (1 + ‖q‖) ^ N ≤ 2 ^ N := by gcongr; linarith
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg q) N])
      · calc (1 + ‖q‖) ^ N ≤ (2 * ‖q‖) ^ N := by gcongr; linarith
          _ = 2 ^ N * ‖q‖ ^ N := mul_pow _ _ _
          _ ≤ _ := by gcongr; linarith
    calc (1 + ‖q‖) ^ N * ‖a q‖ ≤ 2 ^ N * (1 + ‖q‖ ^ N) * ‖a q‖ := by gcongr
      _ = _ := by simp only [Pi.add_apply, pow_zero]; ring
  refine ⟨fun k n => ∫ q, C k n * ((1 + ‖q‖) ^ (k + 1) * ‖a q‖), fun k n =>
    integral_nonneg fun q => mul_nonneg (hC0 k n) (by positivity), fun r hr hr1 => ?_⟩
  have hder : ∀ n (x : Vec3 × Vec3) q, iteratedFDeriv ℝ n
      (⇑(a q • (SchwartzMap.compSubConstCLM ℂ (-(r • planarShift q)) M - M))) x =
        a q • (iteratedFDeriv ℝ n M (x + r • planarShift q) - iteratedFDeriv ℝ n M x) := by
    intro n x q
    have h1 : (⇑(a q • (SchwartzMap.compSubConstCLM ℂ (-(r • planarShift q)) M - M)) :
        Vec3 × Vec3 → ℂ) = a q • ((fun y => M (y + r • planarShift q)) - ⇑M) := by
      funext y; simp
    have h2 : ContDiff ℝ n (fun y => M (y + r • planarShift q)) :=
      ((M.smooth ⊤).comp (contDiff_id.add contDiff_const)).of_le (by exact_mod_cast le_top)
    have h3 : ContDiff ℝ n M := (M.smooth ⊤).of_le (by exact_mod_cast le_top)
    have h4 : ContDiffAt ℝ n ((fun y => M (y + r • planarShift q)) - ⇑M) x :=
      (h2.sub h3).contDiffAt
    rw [h1, iteratedFDeriv_const_smul_apply h4,
      iteratedFDeriv_sub_apply h2.contDiffAt h3.contDiffAt, iteratedFDeriv_comp_add_right]
  obtain ⟨Ψ, hΨ, hsem⟩ := exists_schwartz_integral (μ := (volume : Measure (Vec2 × Vec2)))
    (fun q => a q • (SchwartzMap.compSubConstCLM ℂ (-(r • planarShift q)) M - M))
    (fun k n q => C k n * ((1 + ‖q‖) ^ (k + 1) * ‖a q‖) * r)
    (fun k n => ((hint (k + 1)).const_mul _).mul_const _)
    (fun k n q => by
      rw [map_smul_eq_mul]
      have h1 : ‖r • planarShift q‖ = r * ‖q‖ := by
        rw [norm_smul, norm_planarShift, Real.norm_of_nonneg hr]
      have h2 := hC k n (r • planarShift q)
      rw [h1] at h2
      have h3 : r * ‖q‖ ≤ ‖q‖ := mul_le_of_le_one_left (norm_nonneg _) hr1
      calc _ ≤ ‖a q‖ * (C k n * ((1 + r * ‖q‖) ^ k * (r * ‖q‖))) := by gcongr
        _ ≤ ‖a q‖ * (C k n * ((1 + ‖q‖) ^ k * (r * (1 + ‖q‖)))) := by
          have := hC0 k n
          gcongr
          linarith
        _ = _ := by ring)
    (fun n x => by
      simp_rw [hder]
      have h1 : Continuous (iteratedFDeriv ℝ n M) :=
        (M.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)
      exact (a.continuous.smul ((h1.comp (by fun_prop)).sub continuous_const)).aestronglyMeasurable)
  refine ⟨Ψ, fun x => ?_, fun k n => (hsem k n).trans (le_of_eq (integral_mul_const _ _))⟩
  rw [hΨ]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp

/-- The Laplace–Fourier kernel of an ordered Euclidean pair. -/
private noncomputable def pairLaplace (k p : Vec3 × Vec3) : ℂ :=
  Complex.exp (-((p.2.1 * (k.1.1 + k.2.1) + (p.1.1 - p.2.1) * k.1.1 : ℝ) : ℂ) -
    Complex.I * ((dot2 k.1.2 p.1.2 + dot2 k.2.2 p.2.2 : ℝ) : ℂ))

private lemma continuous_pairLaplace :
    Continuous (fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => pairLaplace z.1 z.2) := by
  unfold pairLaplace dot2
  fun_prop

private lemma pairLaplace_shift (k p : Vec3 × Vec3) (r : ℝ) (q : Vec2 × Vec2) :
    pairLaplace (k + r • planarShift q) p = pairLaplace k p *
      Complex.exp (-(Complex.I * ((dot2 (r • planarPart p).1 q.1 +
        dot2 (r • planarPart p).2 q.2 : ℝ) : ℂ))) := by
  rw [pairLaplace, pairLaplace, ← Complex.exp_add]
  congr 1
  simp only [planarShift_apply, planarPart_apply, dot2, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
  push_cast
  ring

private lemma norm_pairLaplace_le {k p : Vec3 × Vec3} (hk₁ : 0 ≤ k.1.1) (hk₂ : 0 ≤ k.1.1 + k.2.1)
    (hp₁ : 0 ≤ p.2.1) (hp₂ : p.2.1 ≤ p.1.1) : ‖pairLaplace k p‖ ≤ 1 := by
  rw [pairLaplace, Complex.norm_exp, Real.exp_le_one_iff]
  have h1 := mul_nonneg hp₁ hk₂
  have h2 := mul_nonneg (sub_nonneg.mpr hp₂) hk₁
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im]
  linarith

/-- An identification of ordered pair states with field states that holds for compactly supported
tests holds for all ordered Schwartz tests. The planar cutoff `z (r x)` of the test corresponds to
an average of the symbol over planar momentum shifts of size `r`, and both errors are `O(r)`. -/
private lemma pairState_eq_of_compact {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (E : SchwartzMap (Vec3 × Vec3) ℂ → H) (T : SchwartzMap (Vec3 × Vec3) ℂ →L[ℂ] H)
    (hadd : ∀ h₁ h₂ : SchwartzMap (Vec3 × Vec3) ℂ, IsOrderedEuclSupp h₁ → IsOrderedEuclSupp h₂ →
      E (h₁ + h₂) = E h₁ + E h₂)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : SchwartzMap (Vec3 × Vec3) ℂ, IsOrderedEuclSupp h → ∀ B : ℝ,
      (∀ x₁ x₂ : Vec3, ‖h (x₁, x₂)‖ * (1 + normSq3 x₁) ^ 3 * (1 + normSq3 x₂) ^ 3 ≤ B) →
      ‖E h‖ ≤ C * B)
    (hcompact : ∀ h M : SchwartzMap (Vec3 × Vec3) ℂ, HasCompactSupport (h : Vec3 × Vec3 → ℂ) →
      IsOrderedEuclSupp h → (∀ k : Vec3 × Vec3, 0 ≤ k.1.1 → 0 ≤ k.1.1 + k.2.1 →
        M k = ∫ p, h p * pairLaplace k p) → E h = T M)
    (h M : SchwartzMap (Vec3 × Vec3) ℂ) (hord : IsOrderedEuclSupp h)
    (hM : ∀ k : Vec3 × Vec3, 0 ≤ k.1.1 → 0 ≤ k.1.1 + k.2.1 → M k = ∫ p, h p * pairLaplace k p) :
    E h = T M := by
  have hhaar2 : (volume : Measure Vec2).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hhaar : (volume : Measure (Vec2 × Vec2)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hhaar3 : (volume : Measure Vec3).IsAddHaarMeasure := isAddHaarMeasure_vec3
  have hhaar6 : (volume : Measure (Vec3 × Vec3)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨z, hz, hzc, hz0⟩ := exists_bump_at_zero (Vec2 × Vec2)
  obtain ⟨a, -, ha⟩ := exists_schwartz_inverse_fourier (hzc.toSchwartzMap hz)
  replace ha : ∀ p : Vec2 × Vec2, ∫ y : Vec2 × Vec2, a y *
      Complex.exp (-(Complex.I * ((dot2 p.1 y.1 + dot2 p.2 y.2 : ℝ) : ℂ))) = z p := ha
  have ha0 : ∫ q, a q = 1 := by
    have h1 := ha 0
    rw [hz0] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp [dot2]
  obtain ⟨J, hJ0, hJ⟩ := exists_shift_average a M
  obtain ⟨Cb, hCb, hEb⟩ := hbound
  obtain ⟨Ct, s, hCt, hTb⟩ := exists_clm_bound T
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hzc hz (by simp)
  obtain ⟨α, β, hα, hsupp⟩ := hord
  -- the weighted error of the cutoff
  set w : ℝ := K * 3 ^ 6 * (2 ^ 13 *
    ((Finset.Iic (13, 0)).sup fun m => SchwartzMap.seminorm ℂ m.1 m.2) h) with hw
  have hkey : ∀ r : ℝ, 0 < r → r ≤ 1 →
      ‖E h - T M‖ ≤ (Ct * (∑ i ∈ Finset.Iic s, J i.1 i.2) + Cb * w) * r := by
    intro r hr hr1
    have hcut : (fun x : Vec3 × Vec3 => z (r • planarPart x)).HasTemperateGrowth :=
      (hzc.hasTemperateGrowth hz).comp (r • planarPart).hasTemperateGrowth
    let hc : SchwartzMap (Vec3 × Vec3) ℂ :=
      SchwartzMap.smulLeftCLM ℂ (fun x : Vec3 × Vec3 => z (r • planarPart x)) h
    have hhc : ∀ x, hc x = z (r • planarPart x) * h x := fun x =>
      SchwartzMap.smulLeftCLM_apply_apply hcut h x
    have hord₁ : IsOrderedEuclSupp hc := ⟨α, β, hα, fun x hx => hsupp x fun h0 => hx (by
      rw [hhc, h0, mul_zero])⟩
    have hord₂ : IsOrderedEuclSupp (h - hc) := ⟨α, β, hα, fun x hx => hsupp x fun h0 => hx (by
      rw [sub_apply, hhc, h0, mul_zero, sub_zero])⟩
    have hcomp : HasCompactSupport (hc : Vec3 × Vec3 → ℂ) := by
      obtain ⟨R, hR⟩ := hzc.isCompact.isBounded.subset_closedBall (0 : Vec2 × Vec2)
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Vec3 × Vec3) (max β (R / r))) fun x hx => ?_
      rw [Function.mem_support, hhc] at hx
      obtain ⟨h1, h2, h3⟩ := hsupp x (right_ne_zero_of_mul hx)
      have h4 : r • planarPart x ∈ Metric.closedBall (0 : Vec2 × Vec2) R :=
        hR (subset_tsupport _ (left_ne_zero_of_mul hx))
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, ← le_div_iff₀' hr,
        planarPart_apply, norm_prod_le_iff] at h4
      have h5 : ∀ t : ℝ, 0 ≤ t → t ≤ β → ‖t‖ ≤ max β (R / r) := fun t ht htβ => by
        rw [Real.norm_of_nonneg ht]; exact le_max_of_le_left htβ
      rw [mem_closedBall_zero_iff]
      exact norm_prod_le_iff.mpr
        ⟨norm_prod_le_iff.mpr ⟨h5 _ (by linarith) h3, le_max_of_le_right h4.1⟩,
          norm_prod_le_iff.mpr ⟨h5 _ (by linarith) (by linarith), le_max_of_le_right h4.2⟩⟩
    obtain ⟨Ψ, hΨ, hΨs⟩ := hJ r hr.le hr1
    -- the averaged symbol represents the cut test
    have hsym : ∀ k : Vec3 × Vec3, 0 ≤ k.1.1 → 0 ≤ k.1.1 + k.2.1 →
        (M + Ψ) k = ∫ p, hc p * pairLaplace k p := by
      intro k hk₁ hk₂
      have hbd : ∃ B, ∀ y, ‖M y‖ ≤ B := ⟨_, M.norm_le_seminorm ℂ⟩
      obtain ⟨B, hB⟩ := hbd
      have hi₁ : Integrable (fun q => a q * M (k + r • planarShift q)) :=
        a.integrable.mul_bdd (c := B) (by
          exact (M.continuous.comp (by fun_prop)).aestronglyMeasurable)
          (Eventually.of_forall fun q => hB _)
      have h1 : (M + Ψ) k = ∫ q, a q * M (k + r • planarShift q) := by
        rw [add_apply, hΨ]
        simp_rw [mul_sub]
        rw [integral_sub hi₁ (a.integrable.mul_const _), integral_mul_const, ha0]
        ring
      have h2 : ∀ q, M (k + r • planarShift q) =
          ∫ p, h p * pairLaplace (k + r • planarShift q) p := fun q =>
        hM _ (by simpa [planarShift_apply] using hk₁) (by simpa [planarShift_apply] using hk₂)
      have hi₂ : Integrable (Function.uncurry fun (q : Vec2 × Vec2) (p : Vec3 × Vec3) =>
          a q * (h p * pairLaplace (k + r • planarShift q) p)) (volume.prod volume) := by
        refine (a.integrable.mul_prod h.integrable).mono ?_ (Eventually.of_forall fun y => ?_)
        · refine Continuous.aestronglyMeasurable ?_
          exact (a.continuous.comp continuous_fst).mul ((h.continuous.comp continuous_snd).mul
            (continuous_pairLaplace.comp (by fun_prop :
              Continuous fun y : (Vec2 × Vec2) × (Vec3 × Vec3) =>
                (k + r • planarShift y.1, y.2))))
        · obtain ⟨q, p⟩ := y
          simp only [Function.uncurry_apply_pair, norm_mul]
          gcongr
          by_cases hp : h p = 0
          · simp [hp]
          obtain ⟨h3, h4, -⟩ := hsupp p hp
          refine mul_le_of_le_one_right (norm_nonneg _) (norm_pairLaplace_le ?_ ?_ (by linarith)
            (by linarith))
          · simpa [planarShift_apply] using hk₁
          · simpa [planarShift_apply] using hk₂
      rw [h1]
      simp_rw [h2, ← integral_const_mul]
      rw [integral_integral_swap hi₂]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only
      rw [hhc, ← ha (r • planarPart p), mul_assoc, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only
      rw [pairLaplace_shift]
      ring
    have hstate := hcompact hc (M + Ψ) hcomp hord₁ hsym
    have hsplit : E h = E hc + E (h - hc) := by
      rw [← hadd _ _ hord₁ hord₂, add_sub_cancel]
    have hT : ‖T Ψ‖ ≤ Ct * ((∑ i ∈ Finset.Iic s, J i.1 i.2) * r) := by
      refine (hTb Ψ).trans (mul_le_mul_of_nonneg_left ?_ hCt)
      refine Seminorm.finset_sup_apply_le
        (mul_nonneg (Finset.sum_nonneg fun i _ => hJ0 _ _) hr.le) fun i hi => ?_
      refine (hΨs i.1 i.2).trans (mul_le_mul_of_nonneg_right ?_ hr.le)
      exact Finset.single_le_sum (f := fun i : ℕ × ℕ => J i.1 i.2) (fun i _ => hJ0 _ _) hi
    have hE : ‖E (h - hc)‖ ≤ Cb * (w * r) := by
      refine hEb _ hord₂ _ fun x₁ x₂ => ?_
      set x : Vec3 × Vec3 := (x₁, x₂) with hx
      have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (13, 0)) le_rfl le_rfl h x
      rw [norm_iteratedFDeriv_zero] at h1
      have h2 : ‖(h - hc) x‖ ≤ K * r * (1 + ‖x‖) * ‖h x‖ := by
        have h3 : (h - hc) x = (z 0 - z (r • planarPart x)) * h x := by
          rw [sub_apply, hhc, hz0]; ring
        rw [h3, norm_mul]
        gcongr
        refine (hK.norm_sub_le _ _).trans ?_
        rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hr.le, mul_assoc]
        gcongr
        linarith [norm_planarPart_le x]
      have h4 : ∀ y : Vec3, ‖y‖ ≤ ‖x‖ → 1 + normSq3 y ≤ 3 * (1 + ‖x‖) ^ 2 := by
        intro y hy
        have hy1 : |y.1| ≤ ‖x‖ := (norm_fst_le y).trans hy
        have hy2 : |y.2.1| ≤ ‖x‖ := ((norm_fst_le y.2).trans (norm_snd_le y)).trans hy
        have hy3 : |y.2.2| ≤ ‖x‖ := ((norm_snd_le y.2).trans (norm_snd_le y)).trans hy
        have hsq : ∀ t : ℝ, |t| ≤ ‖x‖ → t * t ≤ ‖x‖ ^ 2 := fun t ht => by
          rw [← abs_mul_abs_self, sq]; gcongr
        simp only [normSq3, dot3]
        nlinarith [hsq _ hy1, hsq _ hy2, hsq _ hy3, norm_nonneg x]
      have hn : ∀ y : Vec3, 0 ≤ normSq3 y := fun y => by
        simp only [normSq3, dot3]
        linarith [mul_self_nonneg y.1, mul_self_nonneg y.2.1, mul_self_nonneg y.2.2]
      have hx₁ := h4 x₁ (norm_fst_le x)
      have hx₂ := h4 x₂ (norm_snd_le x)
      have hn₁ := hn x₁
      have hn₂ := hn x₂
      calc ‖(h - hc) x‖ * (1 + normSq3 x₁) ^ 3 * (1 + normSq3 x₂) ^ 3
          ≤ (K * r * (1 + ‖x‖) * ‖h x‖) * (3 * (1 + ‖x‖) ^ 2) ^ 3 * (3 * (1 + ‖x‖) ^ 2) ^ 3 := by
            gcongr
        _ = K * 3 ^ 6 * ((1 + ‖x‖) ^ 13 * ‖h x‖) * r := by ring
        _ ≤ w * r := by rw [hw]; gcongr
    calc ‖E h - T M‖ = ‖T Ψ + E (h - hc)‖ := by
          rw [hsplit, hstate, map_add]; congr 1; abel
      _ ≤ Ct * ((∑ i ∈ Finset.Iic s, J i.1 i.2) * r) + Cb * (w * r) :=
          (norm_add_le _ _).trans (add_le_add hT hE)
      _ = _ := by ring
  have hlim : Tendsto (fun n : ℕ => (Ct * (∑ i ∈ Finset.Iic s, J i.1 i.2) + Cb * w) *
      (1 / ((n : ℝ) + 1))) atTop (nhds 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
      (Ct * (∑ i ∈ Finset.Iic s, J i.1 i.2) + Cb * w)
  have h0 : ‖E h - T M‖ ≤ 0 := ge_of_tendsto' hlim fun n => hkey _ (by positivity) (by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- An ordered Euclidean pair state is the field state of its Laplace–Fourier symbol, for every
ordered Schwartz test. The input `hpairE_eq_field2` states this for compactly supported tests. -/
theorem _root_.IsingNontrivialScattering.SpinPairFieldLimit.pairE_eq_field2 {S : FourCurrentSystem}
    {SL : SourceSlabLimit S.source} (SP : SpinPairFieldLimit S SL) :
    ∀ h M : SchwartzMap (Vec3 × Vec3) ℂ, IsOrderedEuclSupp h →
      (∀ k₁ k₂ : Vec3, 0 ≤ k₁.1 → 0 ≤ k₁.1 + k₂.1 → M (k₁, k₂) = ∫ p : Vec3 × Vec3, h p *
        Complex.exp (-((p.2.1 * (k₁.1 + k₂.1) + (p.1.1 - p.2.1) * k₁.1 : ℝ) : ℂ) -
          Complex.I * ((dot2 k₁.2 p.1.2 + dot2 k₂.2 p.2.2 : ℝ) : ℂ))) →
      SP.pairE h = SP.field2 M := fun h M hord hM =>
  pairState_eq_of_compact SP.pairE SP.field2 SP.hpairE_add SP.hpairE_bound
    (fun h M hc hord hM => SP.hpairE_eq_field2 h M hc hord fun k₁ k₂ => hM (k₁, k₂)) h M hord
    fun k => hM k.1 k.2

/-! #### Product limits: from smeared fields to cutoffs in the mass window with disjoint velocities -/

/-- The Lorentz pairing of `Vec3`, scaled to the normalisation of the Fourier integral. -/
private noncomputable def lorentzForm : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ :=
  (-(2 * Real.pi)⁻¹) • ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.fst ℝ ℝ Vec2) (ContinuousLinearMap.fst ℝ ℝ Vec2) -
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Vec2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Vec2)) -
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Vec2))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Vec2)))

private lemma lorentzForm_apply (x k : Vec3) :
    lorentzForm x k = -(2 * Real.pi)⁻¹ * (k.1 * x.1 - dot2 k.2 x.2) := by
  simp only [lorentzForm, dot2, smul_apply, sub_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- The Fourier transform of a Schwartz smear is smooth. -/
private lemma contDiff_minkowskiFT (g : SchwartzMap Vec3 ℂ) : ContDiff ℝ ∞ (minkowskiFT g) := by
  have hhaar3 : (volume : Measure Vec3).IsAddHaarMeasure := isAddHaarMeasure_vec3
  have h1 : minkowskiFT g = VectorFourier.fourierIntegral Real.fourierChar volume
      lorentzForm.toLinearMap₁₂ g := by
    funext k
    simp only [minkowskiFT, VectorFourier.fourierIntegral]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h2 : lorentzForm.toLinearMap₁₂ x k = lorentzForm x k := rfl
    simp only [h2, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    rw [mul_comm, lorentzForm_apply]
    congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  rw [h1]
  exact VectorFourier.contDiff_fourierIntegral (N := ⊤) lorentzForm fun n _ =>
    g.integrable_pow_mul volume n

/-- A smooth compactly supported cutoff is the product of a cutoff with the same support and the
Fourier transform of a compactly supported smear: the transform of a narrow bump has no zero on a
given compact set. -/
private lemma exists_smear_division (m : SchwartzMap Vec3 ℂ)
    (hm : HasCompactSupport (m : Vec3 → ℂ)) :
    ∃ g m' : SchwartzMap Vec3 ℂ, HasCompactSupport (g : Vec3 → ℂ) ∧
      tsupport (m' : Vec3 → ℂ) ⊆ tsupport (m : Vec3 → ℂ) ∧
      ∀ k, m' k * minkowskiFT g k = m k := by
  have hhaar3 : (volume : Measure Vec3).IsAddHaarMeasure := isAddHaarMeasure_vec3
  obtain ⟨R, hR⟩ := hm.isCompact.isBounded.subset_closedBall (0 : Vec3)
  set δ : ℝ := (6 * (|R| + 1))⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  let φ : ContDiffBump (0 : Vec3) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hφc : HasCompactSupport (fun x => (φ x : ℂ)) :=
    φ.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  let g : SchwartzMap Vec3 ℂ := hφc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  have hg : ∀ x, g x = (φ x : ℂ) := fun _ => rfl
  have hφi : Integrable (fun x => φ x) (volume : Measure Vec3) := φ.integrable
  have hne : ∀ k ∈ tsupport (m : Vec3 → ℂ), minkowskiFT g k ≠ 0 := by
    intro k hk h0
    have hkR : ‖k‖ ≤ |R| := (mem_closedBall_zero_iff.mp (hR hk)).trans (le_abs_self R)
    have hpt : ∀ x : Vec3, ‖g x * Complex.exp (Complex.I * ((k.1 * x.1 - dot2 k.2 x.2 : ℝ) : ℂ)) -
        g x‖ ≤ φ x * (1 / 2) := by
      intro x
      by_cases hx : φ x = 0
      · simp [hg, hx]
      have hxδ : ‖x‖ ≤ δ := by
        have h1 : x ∈ Function.support φ := hx
        rw [φ.support_eq] at h1
        exact (mem_ball_zero_iff.mp h1).le
      have h1 : g x * Complex.exp (Complex.I * ((k.1 * x.1 - dot2 k.2 x.2 : ℝ) : ℂ)) - g x =
          g x * (Complex.exp (Complex.I * ((k.1 * x.1 - dot2 k.2 x.2 : ℝ) : ℂ)) - 1) := by ring
      rw [h1, norm_mul, hg, Complex.norm_real, Real.norm_of_nonneg φ.nonneg]
      refine mul_le_mul_of_nonneg_left ((Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_) φ.nonneg
      have hc : ∀ s t : ℝ, |s| ≤ ‖k‖ → |t| ≤ ‖x‖ → |s * t| ≤ |R| * δ := fun s t hs ht => by
        rw [abs_mul]
        exact mul_le_mul (hs.trans hkR) (ht.trans hxδ) (abs_nonneg _) (abs_nonneg _)
      have h2 := hc k.1 x.1 (norm_fst_le k) (norm_fst_le x)
      have h3 := hc k.2.1 x.2.1 ((norm_fst_le k.2).trans (norm_snd_le k))
        ((norm_fst_le x.2).trans (norm_snd_le x))
      have h4 := hc k.2.2 x.2.2 ((norm_snd_le k.2).trans (norm_snd_le k))
        ((norm_snd_le x.2).trans (norm_snd_le x))
      have h5 : |R| * δ ≤ 1 / 6 := by
        rw [hδ, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
      rw [Real.norm_eq_abs, dot2]
      rw [abs_le] at h2 h3 h4 ⊢
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
    have hi : Integrable (fun x : Vec3 => g x *
        Complex.exp (Complex.I * ((k.1 * x.1 - dot2 k.2 x.2 : ℝ) : ℂ))) := by
      refine g.integrable.mono (Continuous.aestronglyMeasurable (g.continuous.mul (by
        unfold dot2; fun_prop))) (Eventually.of_forall fun x => ?_)
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 : ‖minkowskiFT g k - ∫ x, g x‖ ≤ (∫ x, φ x) * (1 / 2) := by
      rw [minkowskiFT, ← integral_sub hi g.integrable, ← integral_mul_const]
      exact norm_integral_le_of_norm_le (hφi.mul_const _) (Eventually.of_forall hpt)
    have h2 : ∫ x, g x = ((∫ x, φ x : ℝ) : ℂ) := by
      simp_rw [hg]; exact integral_ofReal
    have h3 : 0 < ∫ x, φ x := φ.integral_pos
    rw [h0, zero_sub, norm_neg, h2, Complex.norm_real, Real.norm_of_nonneg h3.le] at h1
    linarith
  have hsub : tsupport (fun k => m k / minkowskiFT g k) ⊆ tsupport (m : Vec3 → ℂ) :=
    closure_mono fun k hk h0 => hk (by simp [h0])
  have hsm : ContDiff ℝ ∞ (fun k => m k / minkowskiFT g k) :=
    contDiff_iff_contDiffAt.mpr fun k => by
      by_cases hk : k ∈ tsupport (m : Vec3 → ℂ)
      · simp only [div_eq_mul_inv]
        exact ((m.smooth ⊤).contDiffAt).mul ((contDiff_minkowskiFT g).contDiffAt.inv (hne k hk))
      · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          ((notMem_tsupport_iff_eventuallyEq.mp hk).mono fun y hy => by
            simp only [hy, Pi.zero_apply, zero_div])
  have hsc : HasCompactSupport (fun k => m k / minkowskiFT g k) :=
    hm.of_isClosed_subset (isClosed_tsupport _) hsub
  let m' : SchwartzMap Vec3 ℂ := hsc.toSchwartzMap hsm
  refine ⟨g, m', hφc, hsub, fun k => ?_⟩
  change m k / minkowskiFT g k * minkowskiFT g k = m k
  by_cases hk : k ∈ tsupport (m : Vec3 → ℂ)
  · exact div_mul_cancel₀ _ (hne k hk)
  · rw [image_eq_zero_of_notMem_tsupport hk]; simp

/-- The Haag–Ruelle product limit for all pairs of compactly supported Schwartz cutoffs with positive energy, masses in the
mass window, and disjoint velocities. The input `hW_product_limit` states it for fields with a compactly supported smear. -/
theorem _root_.IsingNontrivialScattering.SpinPairFieldLimit.W_product_limit {S : FourCurrentSystem}
    {SL : SourceSlabLimit S.source} (SP : SpinPairFieldLimit S SL) :
    ∀ a b : ℝ, 0 < a → a < S.m → S.m < b → b ≤ S.m + SP.ε₁ → b - a < S.m →
      ∀ m₁ m₂ : SchwartzMap Vec3 ℂ, HasCompactSupport (m₁ : Vec3 → ℂ) →
        HasCompactSupport (m₂ : Vec3 → ℂ) →
        (∀ k ∈ tsupport (m₁ : Vec3 → ℂ),
          0 < k.1 ∧ a ^ 2 < k.1 ^ 2 - normSq2 k.2 ∧ k.1 ^ 2 - normSq2 k.2 < b ^ 2) →
        (∀ k ∈ tsupport (m₂ : Vec3 → ℂ),
          0 < k.1 ∧ a ^ 2 < k.1 ^ 2 - normSq2 k.2 ∧ k.1 ^ 2 - normSq2 k.2 < b ^ 2) →
        DisjointVelocities S.m (Prod.snd '' tsupport (m₁ : Vec3 → ℂ))
          (Prod.snd '' tsupport (m₂ : Vec3 → ℂ)) →
        ∀ Mτ : ℝ → SchwartzMap (Vec3 × Vec3) ℂ,
          (∀ τ k₁ k₂, Mτ τ (k₁, k₂) =
            m₁ k₁ * Complex.exp (Complex.I * (τ : ℂ) * ((k₁.1 - omega S.m k₁.2 : ℝ) : ℂ)) *
              (m₂ k₂ * Complex.exp (Complex.I * (τ : ℂ) * ((k₂.1 - omega S.m k₂.2 : ℝ) : ℂ)))) →
          Tendsto (fun τ : ℝ => SP.field2 (Mτ τ)) atTop
            (nhds (SP.Wout (fun p => m₁ (omega S.m p.1, p.1) * m₂ (omega S.m p.2, p.2)))) ∧
          Tendsto (fun τ : ℝ => SP.field2 (Mτ τ)) atBot
            (nhds (SP.Win (fun p => m₁ (omega S.m p.1, p.1) * m₂ (omega S.m p.2, p.2)))) := by
  intro a b ha ham hmb hbε hab m₁ m₂ hc₁ hc₂ hw₁ hw₂ hdisj Mτ hMτ
  obtain ⟨g₁, n₁, hg₁, hs₁, hn₁⟩ := exists_smear_division m₁ hc₁
  obtain ⟨g₂, n₂, hg₂, hs₂, hn₂⟩ := exists_smear_division m₂ hc₂
  have h1 := SP.hW_product_limit a b ha ham hmb hbε hab g₁ g₂ hg₁ hg₂ n₁ n₂
    (hc₁.of_isClosed_subset (isClosed_tsupport _) hs₁)
    (hc₂.of_isClosed_subset (isClosed_tsupport _) hs₂)
    (fun k hk => hw₁ k (hs₁ hk)) (fun k hk => hw₂ k (hs₂ hk))
    (fun p₁ hp₁ p₂ hp₂ => hdisj p₁ (Set.image_mono hs₁ hp₁) p₂ (Set.image_mono hs₂ hp₂)) Mτ
    (fun τ k₁ k₂ => by rw [hn₁, hn₂, hMτ])
  simpa only [hn₁, hn₂] using h1

/-! #### Asymptotic states of on-shell restrictions -/

/-- The on-shell embedding `(p₁, p₂) ↦ ((ω(p₁), p₁), (ω(p₂), p₂))`. -/
private noncomputable def onShell (m : ℝ) (p : Vec2 × Vec2) : Vec3 × Vec3 :=
  ((omega m p.1, p.1), (omega m p.2, p.2))

private lemma contDiff_onShell {m : ℝ} (hm : 0 < m) : ContDiff ℝ ∞ (onShell m) := by
  have hω := (hasTemperateGrowth_omega hm).1
  exact ((hω.comp contDiff_fst).prodMk contDiff_fst).prodMk
    ((hω.comp contDiff_snd).prodMk contDiff_snd)

/-- On-shell restriction of a cut-off two-particle symbol. -/
private noncomputable def shellProfile (m : ℝ) (chi₁ chi₂ : Vec3 → ℝ)
    (M : SchwartzMap (Vec3 × Vec3) ℂ) (p : Vec2 × Vec2) : ℂ :=
  cutTwo chi₁ chi₂ (onShell m p) * M (onShell m p)

private lemma shellProfile_support (m : ℝ) (chi₁ chi₂ : Vec3 → ℝ)
    (M : SchwartzMap (Vec3 × Vec3) ℂ) (p : Vec2 × Vec2) (hp : shellProfile m chi₁ chi₂ M p ≠ 0) :
    p ∈ (Prod.snd '' tsupport chi₁) ×ˢ (Prod.snd '' tsupport chi₂) := by
  have h1 : chi₁ (omega m p.1, p.1) ≠ 0 := fun h0 => hp (by simp [shellProfile, cutTwo, onShell, h0])
  have h2 : chi₂ (omega m p.2, p.2) ≠ 0 := fun h0 => hp (by simp [shellProfile, cutTwo, onShell, h0])
  exact ⟨⟨_, subset_tsupport _ h1, rfl⟩, ⟨_, subset_tsupport _ h2, rfl⟩⟩

private lemma isSmoothCompactProfile_shellProfile {m : ℝ} (hm : 0 < m) {a b : ℝ}
    {chi₁ chi₂ : Vec3 → ℝ} (h₁ : IsWindowCutoff a b chi₁) (h₂ : IsWindowCutoff a b chi₂)
    (M : SchwartzMap (Vec3 × Vec3) ℂ) : IsSmoothCompactProfile (shellProfile m chi₁ chi₂ M) := by
  refine ⟨((hasTemperateGrowth_cutTwo h₁ h₂).1.comp (contDiff_onShell hm)).mul
    ((M.smooth ⊤).comp (contDiff_onShell hm)), ?_⟩
  refine HasCompactSupport.intro ((h₁.supp.isCompact.image continuous_snd).prod
    (h₂.supp.isCompact.image continuous_snd)) fun p hp => ?_
  by_contra hne
  exact hp (shellProfile_support m chi₁ chi₂ M p hne)

private lemma omega_ge (m : ℝ) (p : Vec2) : m ≤ omega m p := by
  have hn : 0 ≤ normSq2 p := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- A free-field isometry is bounded by a Schwartz seminorm on on-shell restrictions. -/
private lemma exists_wave_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {m Z : ℝ} (hm : 0 < m) {a b : ℝ} {chi₁ chi₂ : Vec3 → ℝ}
    (h₁ : IsWindowCutoff a b chi₁) (h₂ : IsWindowCutoff a b chi₂) (F : (Vec2 × Vec2 → ℂ) → H)
    (hF : ∀ g f, IsSmoothCompactProfile g → IsSmoothCompactProfile f →
      inner ℂ (F g) (F f) = freePair m Z g f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ × ℕ) (M : SchwartzMap (Vec3 × Vec3) ℂ),
      ‖F (shellProfile m chi₁ chi₂ M)‖ ≤
        C * (Finset.Iic r).sup (schwartzSeminormFamily ℂ (Vec3 × Vec3) ℂ) M := by
  set Kc : Set (Vec2 × Vec2) := (Prod.snd '' tsupport chi₁) ×ˢ (Prod.snd '' tsupport chi₂) with hKc
  have hKcc : IsCompact Kc := (h₁.supp.isCompact.image continuous_snd).prod
    (h₂.supp.isCompact.image continuous_snd)
  set w₀ : ℝ := Z ^ 2 / ((2 * Real.pi) ^ 4 * 4 * m * m) with hw₀
  have hw₀0 : 0 ≤ w₀ := by positivity
  refine ⟨Real.sqrt (2 * w₀ * volume.real Kc), Real.sqrt_nonneg _, fun r M => ?_⟩
  set s : ℝ := (Finset.Iic r).sup (schwartzSeminormFamily ℂ (Vec3 × Vec3) ℂ) M with hs
  have hs0 : 0 ≤ s := apply_nonneg _ _
  have hMs : ∀ k, ‖M k‖ ≤ s := fun k => by
    refine (SchwartzMap.norm_le_seminorm ℂ M k).trans ?_
    exact (Finset.le_sup (f := schwartzSeminormFamily ℂ (Vec3 × Vec3) ℂ)
      (Finset.mem_Iic.mpr (zero_le (a := r))) : schwartzSeminormFamily ℂ (Vec3 × Vec3) ℂ 0 ≤ _) M
  set G := shellProfile m chi₁ chi₂ M with hG
  have hGs : ∀ p, ‖G p‖ ≤ s := fun p => by
    simp only [hG, shellProfile, cutTwo, norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (h₁.bound _).1, Real.norm_of_nonneg (h₂.bound _).1]
    refine (mul_le_mul (mul_le_mul (h₁.bound _).2 (h₂.bound _).2 (h₂.bound _).1 zero_le_one)
      (hMs _) (norm_nonneg _) (by norm_num)).trans (le_of_eq ?_)
    ring
  have hGc := isSmoothCompactProfile_shellProfile hm h₁ h₂ M
  have hpt : ∀ p : Vec2 × Vec2, ‖starRingEnd ℂ (G p) * (G p + G (p.2, p.1)) *
      (((Z ^ 2 / ((2 * Real.pi) ^ 4 * 4 * omega m p.1 * omega m p.2) : ℝ) : ℂ))‖ ≤
      Kc.indicator (fun _ => 2 * w₀ * s ^ 2) p := by
    intro p
    by_cases hp : p ∈ Kc
    · rw [Set.indicator_of_mem hp, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real]
      have e1 := omega_ge m p.1
      have e2 := omega_ge m p.2
      have e1' := hm.trans_le e1
      have e2' := hm.trans_le e2
      have e3 : ‖Z ^ 2 / ((2 * Real.pi) ^ 4 * 4 * omega m p.1 * omega m p.2)‖ ≤ w₀ := by
        rw [Real.norm_of_nonneg (by positivity)]
        rw [hw₀]
        gcongr
      have e4 : ‖G p + G (p.2, p.1)‖ ≤ s + s := (norm_add_le _ _).trans (add_le_add (hGs _) (hGs _))
      calc _ ≤ s * (s + s) * w₀ := by
            gcongr
            exact hGs p
        _ = _ := by ring
    · have : G p = 0 := by
        by_contra hne
        exact hp (shellProfile_support m chi₁ chi₂ M p hne)
      rw [Set.indicator_of_notMem hp, this]; simp
  have hint : Integrable (Kc.indicator fun _ : Vec2 × Vec2 => 2 * w₀ * s ^ 2) volume :=
    (integrable_indicator_iff hKcc.measurableSet).mpr
      (integrableOn_const hKcc.measure_lt_top.ne)
  have h3 : ‖freePair m Z G G‖ ≤ 2 * w₀ * volume.real Kc * s ^ 2 := by
    refine (norm_integral_le_of_norm_le hint (Eventually.of_forall hpt)).trans (le_of_eq ?_)
    rw [integral_indicator_const _ hKcc.measurableSet, smul_eq_mul]; ring
  have h4 : ‖F G‖ ^ 2 ≤ 2 * w₀ * volume.real Kc * s ^ 2 := by
    rw [← hF G G hGc hGc] at h3
    have h5 : ‖inner ℂ (F G) (F G)‖ = ‖F G‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rwa [h5] at h3
  have h5 : ‖F G‖ ≤ Real.sqrt (2 * w₀ * volume.real Kc * s ^ 2) :=
    Real.le_sqrt_of_sq_le h4
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq hs0] at h5

/-- A map linear on smooth compact profiles, evaluated on on-shell restrictions. -/
private noncomputable def waveMap {H : Type*} [AddCommGroup H] [Module ℂ H] {m : ℝ} (hm : 0 < m)
    {a b : ℝ} {chi₁ chi₂ : Vec3 → ℝ} (h₁ : IsWindowCutoff a b chi₁) (h₂ : IsWindowCutoff a b chi₂)
    (F : (Vec2 × Vec2 → ℂ) → H)
    (hadd : ∀ f g, IsSmoothCompactProfile f → IsSmoothCompactProfile g →
      F (fun p => f p + g p) = F f + F g)
    (hsmul : ∀ (c : ℂ) f, IsSmoothCompactProfile f → F (fun p => c * f p) = c • F f) :
    SchwartzMap (Vec3 × Vec3) ℂ →ₗ[ℂ] H where
  toFun M := F (shellProfile m chi₁ chi₂ M)
  map_add' M N := by
    rw [← hadd _ _ (isSmoothCompactProfile_shellProfile hm h₁ h₂ M)
      (isSmoothCompactProfile_shellProfile hm h₁ h₂ N)]
    congr 1
    funext p
    simp only [shellProfile, add_apply]; ring
  map_smul' c M := by
    rw [RingHom.id_apply, ← hsmul _ _ (isSmoothCompactProfile_shellProfile hm h₁ h₂ M)]
    congr 1
    funext p
    simp only [shellProfile, smul_apply, smul_eq_mul]; ring

/-- Two-sided limits of the cut-off evolved states for every two-particle symbol. -/
private lemma tendsto_cookState {a b : ℝ} (ha : 0 < a) (ham : a < S.m) (hmb : S.m < b)
    (hbε : b ≤ S.m + SP.ε₁) (hab : b - a < S.m) {chi₁ chi₂ : Vec3 → ℝ}
    (h₁ : IsWindowCutoff a b chi₁) (h₂ : IsWindowCutoff a b chi₂)
    (hdisj : DisjointVelocities S.m (Prod.snd '' tsupport chi₁) (Prod.snd '' tsupport chi₂))
    (M : SchwartzMap (Vec3 × Vec3) ℂ) :
    Tendsto (fun τ => cookState SP chi₁ chi₂ τ M) atTop
      (nhds (SP.Wout (shellProfile S.m chi₁ chi₂ M))) ∧
    Tendsto (fun τ => cookState SP chi₁ chi₂ τ M) atBot
      (nhds (SP.Win (shellProfile S.m chi₁ chi₂ M))) := by
  obtain ⟨C, r, hC, hbd⟩ := exists_cookState_bound SP (by linarith) hbε h₁ h₂ hdisj
  obtain ⟨Co, hCo, hout⟩ := exists_wave_bound S.hm_pos h₁ h₂ SP.Wout SP.hWout_inner
  obtain ⟨Ci, hCi, hin⟩ := exists_wave_bound S.hm_pos h₁ h₂ SP.Win SP.hWin_inner
  -- convergence on tensor products
  have hprod : ∀ (Ψ : SchwartzMap (Vec3 × Vec3) ℂ) (f g : SchwartzMap Vec3 ℂ),
      (∀ x y, Ψ (x, y) = f x * g y) →
      Tendsto (fun τ => cookState SP chi₁ chi₂ τ Ψ) atTop
        (nhds (SP.Wout (shellProfile S.m chi₁ chi₂ Ψ))) ∧
      Tendsto (fun τ => cookState SP chi₁ chi₂ τ Ψ) atBot
        (nhds (SP.Win (shellProfile S.m chi₁ chi₂ Ψ))) := by
    intro Ψ f g hΨ
    let m₁ := SchwartzMap.smulLeftCLM ℂ (fun k => (chi₁ k : ℂ)) f
    let m₂ := SchwartzMap.smulLeftCLM ℂ (fun k => (chi₂ k : ℂ)) g
    have hm₁ : ∀ k, m₁ k = (chi₁ k : ℂ) * f k :=
      fun k => SchwartzMap.smulLeftCLM_apply_apply h₁.temperate f k
    have hm₂ : ∀ k, m₂ k = (chi₂ k : ℂ) * g k :=
      fun k => SchwartzMap.smulLeftCLM_apply_apply h₂.temperate g k
    have hsub : ∀ {chi : Vec3 → ℝ} {q : SchwartzMap Vec3 ℂ} {f : SchwartzMap Vec3 ℂ},
        (∀ k, q k = (chi k : ℂ) * f k) → tsupport (q : Vec3 → ℂ) ⊆ tsupport chi := by
      intro chi q f hq
      refine closure_mono fun k hk => ?_
      intro h0
      exact hk (by rw [hq, h0]; simp)
    have ht : ∀ τ, (fun k => phaseTwo S.m (τ, k) * cutTwo chi₁ chi₂ k).HasTemperateGrowth :=
      fun τ => (hasTemperateGrowth_phaseTwo S.hm_pos τ).mul (hasTemperateGrowth_cutTwo h₁ h₂)
    let Mτ : ℝ → SchwartzMap (Vec3 × Vec3) ℂ := fun τ =>
      SchwartzMap.smulLeftCLM ℂ (fun k => phaseTwo S.m (τ, k) * cutTwo chi₁ chi₂ k) Ψ
    have hMτ : ∀ τ k, Mτ τ k = phaseTwo S.m (τ, k) * cutTwo chi₁ chi₂ k * Ψ k := fun τ k =>
      SchwartzMap.smulLeftCLM_apply_apply (ht τ) Ψ k
    have hlim := SP.W_product_limit a b ha ham hmb hbε hab m₁ m₂
      (h₁.supp.of_isClosed_subset (isClosed_tsupport _) (hsub hm₁))
      (h₂.supp.of_isClosed_subset (isClosed_tsupport _) (hsub hm₂))
      (fun k hk => h₁.window k (hsub hm₁ hk)) (fun k hk => h₂.window k (hsub hm₂ hk))
      (fun p₁ hp₁ p₂ hp₂ => hdisj p₁ (Set.image_mono (hsub hm₁) hp₁) p₂
        (Set.image_mono (hsub hm₂) hp₂)) Mτ (fun τ k₁ k₂ => by
          rw [hMτ, phaseTwo_eq, hΨ, hm₁, hm₂]
          simp only [phaseOne, cutTwo]
          ring)
    have hprof : (fun p : Vec2 × Vec2 => m₁ (omega S.m p.1, p.1) * m₂ (omega S.m p.2, p.2)) =
        shellProfile S.m chi₁ chi₂ Ψ := by
      funext p
      simp only [shellProfile, cutTwo, onShell]
      rw [hm₁, hm₂, hΨ]; ring
    rw [hprof] at hlim
    have hstate : (fun τ => cookState SP chi₁ chi₂ τ Ψ) = fun τ => SP.field2 (Mτ τ) :=
      funext fun τ => cookState_eq SP h₁ h₂ τ Ψ (Mτ τ) (hMτ τ)
    rw [hstate]
    exact hlim
  have hmax : ∀ {c c' s : ℝ}, c ≤ c' → 0 ≤ s → c * s ≤ c' * s := fun h hs =>
    mul_le_mul_of_nonneg_right h hs
  constructor
  · exact tendsto_of_tensor (cookState SP chi₁ chi₂)
      (waveMap S.hm_pos h₁ h₂ SP.Wout SP.hWout_add SP.hWout_smul) (max C Co) r
      (le_max_of_le_left hC) (fun τ M => (hbd τ M).trans (hmax (le_max_left _ _) (apply_nonneg _ _)))
      (fun M => (hout r M).trans (hmax (le_max_right _ _) (apply_nonneg _ _)))
      (fun Ψ f g hΨ => (hprod Ψ f g hΨ).1) M
  · exact tendsto_of_tensor (cookState SP chi₁ chi₂)
      (waveMap S.hm_pos h₁ h₂ SP.Win SP.hWin_add SP.hWin_smul) (max C Ci) r
      (le_max_of_le_left hC) (fun τ M => (hbd τ M).trans (hmax (le_max_left _ _) (apply_nonneg _ _)))
      (fun M => (hin r M).trans (hmax (le_max_right _ _) (apply_nonneg _ _)))
      (fun Ψ f g hΨ => (hprod Ψ f g hΨ).2) M

/-! #### Mass-shell reduction in the ordered energy window -/

/-- Smooth step in the energy above the mass shell: zero for `e ≤ ω(p) - 2h`, one for
`e ≥ ω(p) - h`. -/
private noncomputable def shellStep (m h : ℝ) (k : Vec3) : ℝ :=
  Real.smoothTransition (h⁻¹ * (k.1 - omega m k.2 + 2 * h))

private lemma hasTemperateGrowth_shellStep {m : ℝ} (hm : 0 < m) (h : ℝ) :
    (fun k => (shellStep m h k : ℂ)).HasTemperateGrowth := by
  have h1 : (fun k : Vec3 => h⁻¹ * (k.1 - omega m k.2 + 2 * h)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const h⁻¹).mul (((hasTemperateGrowth_comp_fst (V := ℝ × ℝ)
      Function.HasTemperateGrowth.id').sub (hasTemperateGrowth_comp_snd (P := ℝ)
        (hasTemperateGrowth_omega hm))).add (Function.HasTemperateGrowth.const (2 * h)))
  exact Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_smoothTransition.comp h1)

private lemma shellStep_eq_one {m h : ℝ} (hh : 0 < h) {k : Vec3} (hk : omega m k.2 - h ≤ k.1) :
    shellStep m h k = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [inv_mul_eq_div, le_div_iff₀ hh]; linarith

private lemma shellStep_ne_zero {m h : ℝ} (hh : 0 < h) {k : Vec3} (hk : shellStep m h k ≠ 0) :
    omega m k.2 - 2 * h < k.1 := by
  by_contra hcon
  refine hk (Real.smoothTransition.zero_of_nonpos ?_)
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh.le) (by linarith [not_lt.mp hcon])

/-- The complement of the step vanishes on the whole one-spin spectrum. -/
private lemma vanishesOnSpectrum_step {h : ℝ} (hh : 0 < h) :
    VanishesOnSpectrum SP (fun k => 1 - (shellStep S.m h k : ℂ)) := by
  intro lam p hlam
  have h1 : S.m ≤ lam := by
    rcases hlam with rfl | h2
    · exact le_rfl
    · linarith [SP.hε₁_pos]
  have h3 : omega S.m p ≤ Real.sqrt (lam ^ 2 + normSq2 p) := by
    refine Real.sqrt_le_sqrt ?_
    have := pow_le_pow_left₀ S.hm_pos.le h1 2
    linarith
  have h4 : shellStep S.m h (Real.sqrt (lam ^ 2 + normSq2 p), p) = 1 :=
    shellStep_eq_one hh (by simp only; linarith)
  simp only [h4, Complex.ofReal_one, sub_self]

/-- Window cutoffs equal to one on the ordered energy window, with momentum supports having
disjoint velocities. -/
private lemma exists_windowCutoffs {h : ℝ} (hh : 0 < h) (hm32 : 32 * h ≤ S.m)
    {K₁ K₂ : Set Vec2} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hdisj : DisjointVelocities S.m K₁ K₂) :
    ∃ chi₁ chi₂ : Vec3 → ℝ, IsWindowCutoff (S.m / 2) (S.m + 4 * h) chi₁ ∧
      IsWindowCutoff (S.m / 2) (S.m + 4 * h) chi₂ ∧
      DisjointVelocities S.m (Prod.snd '' tsupport chi₁) (Prod.snd '' tsupport chi₂) ∧
      (∀ k : Vec3, k.2 ∈ K₁ → omega S.m k.2 - 2 * h ≤ k.1 → k.1 ≤ S.m + 3 * h → chi₁ k = 1) ∧
      (∀ k : Vec3, k.2 ∈ K₂ → omega S.m k.2 - 2 * h ≤ k.1 → k.1 ≤ S.m + 3 * h → chi₂ k = 1) := by
  have hm := S.hm_pos
  have hω : Continuous fun p : Vec2 => omega S.m p := (hasTemperateGrowth_omega hm).1.continuous
  have hn : Continuous fun k : Vec3 => normSq2 k.2 := by unfold normSq2 dot2; fun_prop
  obtain ⟨U₁, U₂, hU₁, hU₂, hKU₁, hKU₂, hUd⟩ := exists_open_disjointVelocities hm hK₁ hK₂ hdisj
  have key : ∀ {K U : Set Vec2}, IsCompact K → IsOpen U → K ⊆ U → ∃ chi : Vec3 → ℝ,
      IsWindowCutoff (S.m / 2) (S.m + 4 * h) chi ∧ (Prod.snd '' tsupport chi ⊆ U) ∧
      ∀ k : Vec3, k.2 ∈ K → omega S.m k.2 - 2 * h ≤ k.1 → k.1 ≤ S.m + 3 * h → chi k = 1 := by
    intro K U hK hU hKU
    let W : Set Vec3 := {k | k.2 ∈ K ∧ omega S.m k.2 - 2 * h ≤ k.1 ∧ k.1 ≤ S.m + 3 * h}
    let O : Set Vec3 := {k | k.2 ∈ U ∧ 0 < k.1 ∧ (S.m / 2) ^ 2 < k.1 ^ 2 - normSq2 k.2 ∧
      k.1 ^ 2 - normSq2 k.2 < (S.m + 4 * h) ^ 2}
    have hWc : IsCompact W := by
      have hsub : W ⊆ Set.Icc (S.m - 2 * h) (S.m + 3 * h) ×ˢ K := fun k hk =>
        ⟨⟨by linarith [hk.2.1, omega_ge S.m k.2], hk.2.2⟩, hk.1⟩
      have hcl : IsClosed W := (hK.isClosed.preimage continuous_snd).inter
        ((isClosed_le ((hω.comp continuous_snd).sub continuous_const) continuous_fst).inter
          (isClosed_le continuous_fst continuous_const))
      exact (isCompact_Icc.prod hK).of_isClosed_subset hcl hsub
    have hOo : IsOpen O := (hU.preimage continuous_snd).inter
      ((isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const ((continuous_fst.pow 2).sub hn)).inter
          (isOpen_lt ((continuous_fst.pow 2).sub hn) continuous_const)))
    have hWO : W ⊆ O := by
      rintro k ⟨hkK, hk1, hk2⟩
      have e1 := omega_ge S.m k.2
      have e2 := omega_sq S.m k.2
      refine ⟨hKU hkK, by linarith, ?_, ?_⟩
      · have e3 : (omega S.m k.2 - 2 * h) ^ 2 ≤ k.1 ^ 2 :=
          pow_le_pow_left₀ (by linarith) hk1 2
        have e4 : omega S.m k.2 ≤ S.m + 5 * h := by linarith
        nlinarith
      · have e3 : k.1 ^ 2 ≤ (S.m + 3 * h) ^ 2 := pow_le_pow_left₀ (by linarith) hk2 2
        have e4 : 0 ≤ normSq2 k.2 := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
        nlinarith
    obtain ⟨chi, hc1, hc2, hc3, hc4, hc5⟩ := exists_smooth_cutoff hWc hOo hWO
    refine ⟨chi, ⟨hc1, hc2, fun k hk => (hc3 hk).2, hc5⟩, ?_, fun k h1 h2 h3 => hc4 k ⟨h1, h2, h3⟩⟩
    rintro _ ⟨k, hk, rfl⟩
    exact (hc3 hk).1
  obtain ⟨chi₁, hc₁, hs₁, h1₁⟩ := key hK₁ hU₁ hKU₁
  obtain ⟨chi₂, hc₂, hs₂, h1₂⟩ := key hK₂ hU₂ hKU₂
  exact ⟨chi₁, chi₂, hc₁, hc₂, fun p₁ hp₁ p₂ hp₂ => hUd p₁ (hs₁ hp₁) p₂ (hs₂ hp₂), h1₁, h1₂⟩

/-- Mass-shell reduction: the evolved two-field state of any symbol whose total energy stays below
`2 m + h` and whose momenta have disjoint velocities converges to the asymptotic states of its
on-shell restriction. -/
private lemma tendsto_field2_evolved {h : ℝ} (hh : 0 < h) (hm32 : 32 * h ≤ S.m)
    (hε : 16 * h ≤ SP.ε₁) {K₁ K₂ : Set Vec2} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hdisj : DisjointVelocities S.m K₁ K₂) (A : SchwartzMap (Vec3 × Vec3) ℂ)
    (hA : ∀ k₁ k₂ : Vec3, A (k₁, k₂) ≠ 0 → k₁.2 ∈ K₁ ∧ k₂.2 ∈ K₂ ∧ k₁.1 + k₂.1 < 2 * S.m + h)
    (Aτ : ℝ → SchwartzMap (Vec3 × Vec3) ℂ) (hAτ : ∀ τ k, Aτ τ k = phaseTwo S.m (τ, k) * A k) :
    Tendsto (fun τ => SP.field2 (Aτ τ)) atTop (nhds (SP.Wout fun p => A (onShell S.m p))) ∧
    Tendsto (fun τ => SP.field2 (Aτ τ)) atBot (nhds (SP.Win fun p => A (onShell S.m p))) := by
  have hm := S.hm_pos
  obtain ⟨chi₁, chi₂, h₁, h₂, hcd, hone₁, hone₂⟩ := exists_windowCutoffs hh hm32 hK₁ hK₂ hdisj
  have hθ := hasTemperateGrowth_shellStep hm h
  have hθc : (fun k => 1 - (shellStep S.m h k : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).sub hθ
  have hph := fun τ => hasTemperateGrowth_phaseTwo hm τ
  -- the window part
  have hθθ : (fun k : Vec3 × Vec3 => (shellStep S.m h k.1 : ℂ) *
      (shellStep S.m h k.2 : ℂ)).HasTemperateGrowth :=
    (hasTemperateGrowth_comp_fst hθ).mul (hasTemperateGrowth_comp_snd hθ)
  let A₀ := SchwartzMap.smulLeftCLM ℂ (fun k : Vec3 × Vec3 => (shellStep S.m h k.1 : ℂ) *
      (shellStep S.m h k.2 : ℂ)) A
  have hA₀ : ∀ k, A₀ k = (shellStep S.m h k.1 : ℂ) * (shellStep S.m h k.2 : ℂ) * A k := fun k =>
    SchwartzMap.smulLeftCLM_apply_apply hθθ A k
  have hcutA₀ : ∀ k, cutTwo chi₁ chi₂ k * A₀ k = A₀ k := by
    rintro ⟨k₁, k₂⟩
    by_cases hz : A₀ (k₁, k₂) = 0
    · rw [hz, mul_zero]
    · rw [hA₀] at hz
      have z1 : shellStep S.m h k₁ ≠ 0 := fun h0 => hz (by simp [h0])
      have z2 : shellStep S.m h k₂ ≠ 0 := fun h0 => hz (by simp [h0])
      have z3 : A (k₁, k₂) ≠ 0 := fun h0 => hz (by simp [h0])
      obtain ⟨hk₁, hk₂, hsum⟩ := hA k₁ k₂ z3
      have e1 := shellStep_ne_zero hh z1
      have e2 := shellStep_ne_zero hh z2
      have o1 := omega_ge S.m k₁.2
      have o2 := omega_ge S.m k₂.2
      simp only [cutTwo]
      rw [hone₁ k₁ hk₁ e1.le (by linarith), hone₂ k₂ hk₂ e2.le (by linarith)]
      simp
  -- the part below the first shell
  let B : ℝ → SchwartzMap (Vec3 × Vec3) ℂ := fun τ => SchwartzMap.smulLeftCLM ℂ
    (fun k : Vec3 × Vec3 => 1 - (shellStep S.m h k.1 : ℂ)) (Aτ τ)
  have hB : ∀ τ k, B τ k = (1 - (shellStep S.m h k.1 : ℂ)) * Aτ τ k := fun τ k =>
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_comp_fst hθc) (Aτ τ) k
  have hBzero : ∀ τ, SP.field2 (B τ) = 0 := fun τ =>
    field2_eq_zero SP _ hθc (vanishesOnSpectrum_step SP hh) (Aτ τ) (B τ) fun k₁ k₂ => hB τ _
  -- the part below the second shell
  let N₂ := SchwartzMap.smulLeftCLM ℂ (fun k : Vec3 × Vec3 => (shellStep S.m h k.1 : ℂ)) A
  have hN₂ : ∀ k, N₂ k = (shellStep S.m h k.1 : ℂ) * A k := fun k =>
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_comp_fst hθ) A k
  let A₂ := SchwartzMap.smulLeftCLM ℂ (fun k : Vec3 × Vec3 => 1 - (shellStep S.m h k.2 : ℂ)) N₂
  have hA₂ : ∀ k, A₂ k = (1 - (shellStep S.m h k.2 : ℂ)) * N₂ k := fun k =>
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_comp_snd hθc) N₂ k
  let D : ℝ → SchwartzMap (Vec3 × Vec3) ℂ := fun τ =>
    SchwartzMap.smulLeftCLM ℂ (fun k => phaseTwo S.m (τ, k)) A₂
  have hD : ∀ τ k, D τ k = phaseTwo S.m (τ, k) * A₂ k := fun τ k =>
    SchwartzMap.smulLeftCLM_apply_apply (hph τ) A₂ k
  obtain ⟨C, r, hC, hdec⟩ := exists_field2_decay SP hK₁ hK₂ hdisj
  have hDbound : ∀ τ, ‖SP.field2 (D τ)‖ ≤
      C * (Finset.Iic r).sup (schwartzSeminormFamily ℂ (Vec3 × Vec3) ℂ) A₂ / (1 + |τ|) ^ 2 :=
    fun τ => hdec _ hθc (vanishesOnSpectrum_step SP hh) N₂ A₂ (fun k₁ k₂ => hA₂ _)
      (fun k₁ k₂ hne => by
        have z3 : A (k₁, k₂) ≠ 0 := fun h0 => hne (by rw [hA₂, hN₂, h0]; simp)
        exact ⟨(hA k₁ k₂ z3).1, (hA k₁ k₂ z3).2.1⟩) τ (D τ) (hD τ)
  have hDlim : ∀ {l : Filter ℝ}, Tendsto (fun τ : ℝ => |τ|) l atTop →
      Tendsto (fun τ => SP.field2 (D τ)) l (nhds 0) := by
    intro l hl
    refine squeeze_zero_norm hDbound ?_
    have h3 : Tendsto (fun τ : ℝ => (1 + |τ|) ^ 2) l atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_left l 1 hl)
    exact h3.const_div_atTop _
  -- assembling the three parts
  let P : ℝ → SchwartzMap (Vec3 × Vec3) ℂ := fun τ =>
    SchwartzMap.smulLeftCLM ℂ (fun k => phaseTwo S.m (τ, k)) A₀
  have hP : ∀ τ k, P τ k = phaseTwo S.m (τ, k) * A₀ k := fun τ k =>
    SchwartzMap.smulLeftCLM_apply_apply (hph τ) A₀ k
  have hsplit : ∀ τ, SP.field2 (Aτ τ) = cookState SP chi₁ chi₂ τ A₀ + SP.field2 (D τ) := by
    intro τ
    have h3 : Aτ τ = P τ + B τ + D τ := by
      ext k
      rw [add_apply, add_apply, hP, hB, hD, hA₀, hA₂, hN₂, hAτ]
      ring
    rw [cookState_eq SP h₁ h₂ τ A₀ (P τ) (fun k => by rw [hP, mul_assoc, hcutA₀]), h3, map_add,
      map_add, hBzero, add_zero]
  have hprof : shellProfile S.m chi₁ chi₂ A₀ = fun p => A (onShell S.m p) := by
    funext p
    rw [shellProfile, hcutA₀, hA₀]
    have e1 : shellStep S.m h (onShell S.m p).1 = 1 :=
      shellStep_eq_one hh (by simp only [onShell]; linarith)
    have e2 : shellStep S.m h (onShell S.m p).2 = 1 :=
      shellStep_eq_one hh (by simp only [onShell]; linarith)
    rw [e1, e2]; simp
  have hcook := tendsto_cookState SP (a := S.m / 2) (b := S.m + 4 * h) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) h₁ h₂ hcd A₀
  rw [hprof] at hcook
  have hfun : (fun τ => SP.field2 (Aτ τ)) =
      fun τ => cookState SP chi₁ chi₂ τ A₀ + SP.field2 (D τ) := funext hsplit
  rw [hfun]
  constructor
  · simpa using hcook.1.add (hDlim tendsto_abs_atTop_atTop)
  · simpa using hcook.2.add (hDlim tendsto_abs_atBot_atTop)

/-- Spectral multiplication acts on two-field states by multiplying the symbol, and removes the
vacuum component when the multiplier vanishes at zero energy. -/
private lemma specMul_orderedPairY (F : ℝ → ℂ)
    (hF : (fun k : Vec3 => F k.1).HasTemperateGrowth) (hF0 : F 0 = 0) (s c : ℝ)
    (f : Vec2 × Vec2 → ℂ) (h : SchwartzMap (Vec3 × Vec3) ℂ)
    (hh : ∀ x₁ x₂ : Vec3, h (x₁, x₂) = orderedPairTestFun S s c f x₁ x₂)
    (hord : IsOrderedEuclSupp h) (M M' : SchwartzMap (Vec3 × Vec3) ℂ)
    (hM : SP.pairE h = SP.field2 M)
    (hM' : ∀ k₁ k₂ : Vec3, M' (k₁, k₂) = F (k₁.1 + k₂.1) * M (k₁, k₂)) :
    specMul SP (fun q => F q.1) (orderedPairY SP s c f) = SP.field2 M' := by
  have hex : ∃ h_f : SchwartzMap (Vec3 × Vec3) ℂ,
      (∀ x₁ x₂ : Vec3, h_f (x₁, x₂) = orderedPairTestFun S s c f x₁ x₂) ∧
        IsOrderedEuclSupp h_f := ⟨h, hh, hord⟩
  have hch : hex.choose = h := by
    ext ⟨x₁, x₂⟩
    rw [hex.choose_spec.1, hh]
  have hY : orderedPairY SP s c f = SP.field2 M - inner ℂ SP.vac (SP.field2 M) • SP.vac := by
    rw [orderedPairY, dite_eq_left hex, hch, hM]
  have hspec := SP.hfield2_specMul (fun k => F k.1) hF M M' (fun k₁ k₂ => hM' k₁ k₂)
  set z : ℂ := inner ℂ SP.vac (SP.field2 M) with hz
  have hae : (fun x : SP.X => F (SP.en x) * (orderedPairY SP s c f : SP.X → ℂ) x) =ᵐ[SP.ν]
      (SP.field2 M' : SP.X → ℂ) := by
    rw [hY]
    filter_upwards [hspec, SP.hvac_supp, Lp.coeFn_sub (SP.field2 M) (z • SP.vac),
      Lp.coeFn_smul z SP.vac] with x h1 h2 h3 h4
    rw [h3, Pi.sub_apply, h4, Pi.smul_apply, smul_eq_mul, mul_sub]
    have h5 : F (SP.en x) * (z * (SP.vac : SP.X → ℂ) x) = 0 := by
      by_cases hen : SP.en x = 0
      · rw [hen, hF0, zero_mul]
      · rw [h2 (Or.inl hen), mul_zero, mul_zero]
    rw [h5, sub_zero]
    exact h1
  have hmem : MemLp (fun x : SP.X => F (SP.en x) * (orderedPairY SP s c f : SP.X → ℂ) x) 2 SP.ν :=
    (memLp_congr_ae hae).mpr (Lp.memLp _)
  rw [specMul, dite_eq_left hmem]
  refine Lp.ext ?_
  exact hmem.coeFn_toLp.trans hae

end Field

/-- Lemma 6.2 (as printed): for fixed `s > 2`, `c > s / 2 + 1`, there is `h₀ > 0` such that
for every smooth compactly supported cutoff `η` supported in `|E - 2m| < h₀` and every smooth
compactly supported `(P, k)` profile `f` whose two particles have disjoint velocities, the evolved
ordered pair `evolvedOrderedPair SP s c η τ f` converges in norm as `τ → +∞` to `SP.Wout f₀` and
as `τ → -∞` to `SP.Win f₀`. -/
theorem sec6_cook_limit_of_spinPair
    (S : FourCurrentSystem) (SL : SourceSlabLimit S.source) (SP : SpinPairFieldLimit S SL)
    (s c : ℝ) (hs : 2 < s) (hc : s / 2 + 1 < c) :
    ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (η : ℝ → ℂ), ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioo (2 * S.m - h₀) (2 * S.m + h₀) →
      ∀ (f : Vec2 × Vec2 → ℂ), IsSmoothCompactProfile f →
        DisjointVelocities S.m
          ((fun q : Vec2 × Vec2 => add2 (smul2 (1 / 2) q.1) q.2) '' tsupport f)
          ((fun q : Vec2 × Vec2 => sub2 (smul2 (1 / 2) q.1) q.2) '' tsupport f) →
        Tendsto (fun τ : ℝ => evolvedOrderedPair SP s c η τ f) atTop
          (nhds (SP.Wout (weightedAsymptoticProfile S.m s c η f))) ∧
        Tendsto (fun τ : ℝ => evolvedOrderedPair SP s c η τ f) atBot
          (nhds (SP.Win (weightedAsymptoticProfile S.m s c η f))) := by
  have hm := S.hm_pos
  have hε := SP.hε₁_pos
  obtain ⟨h₀, hh₀, hm32, hε16⟩ : ∃ h₀ : ℝ, 0 < h₀ ∧ 32 * h₀ ≤ S.m ∧ 16 * h₀ ≤ SP.ε₁ :=
    ⟨min (S.m / 32) (SP.ε₁ / 16), lt_min (by positivity) (by positivity),
      by linarith [min_le_left (S.m / 32) (SP.ε₁ / 16)],
      by linarith [min_le_right (S.m / 32) (SP.ε₁ / 16)]⟩
  refine ⟨h₀, hh₀, fun η hη hηc hηs f hf hdisj => ?_⟩
  have hηne : ∀ E, η E ≠ 0 → 2 * S.m - h₀ < E ∧ E < 2 * S.m + h₀ := fun E hE =>
    hηs (subset_tsupport _ hE)
  have hη0 : η 0 = 0 := by
    by_contra hne
    linarith [(hηne 0 hne).1]
  have hω := hasTemperateGrowth_omega hm
  have hηt : η.HasTemperateGrowth := hηc.hasTemperateGrowth hη
  obtain ⟨M, hM, hMs⟩ := exists_laplace_symbol S s c hs hc f hf
  -- the time-independent symbol
  have hηsum : (fun k : Vec3 × Vec3 => η (k.1.1 + k.2.1)).HasTemperateGrowth :=
    hηt.comp ((hasTemperateGrowth_comp_fst (hasTemperateGrowth_comp_fst (V := ℝ × ℝ)
      (Function.HasTemperateGrowth.id' (E := ℝ)))).add (hasTemperateGrowth_comp_snd
        (hasTemperateGrowth_comp_fst (V := ℝ × ℝ) (Function.HasTemperateGrowth.id' (E := ℝ)))))
  let A := SchwartzMap.smulLeftCLM ℂ (fun k : Vec3 × Vec3 => η (k.1.1 + k.2.1)) M
  have hA : ∀ k, A k = η (k.1.1 + k.2.1) * M k := fun k =>
    SchwartzMap.smulLeftCLM_apply_apply hηsum M k
  let Aτ : ℝ → SchwartzMap (Vec3 × Vec3) ℂ := fun τ =>
    SchwartzMap.smulLeftCLM ℂ (fun k => phaseTwo S.m (τ, k)) A
  have hAτ : ∀ τ k, Aτ τ k = phaseTwo S.m (τ, k) * A k := fun τ k =>
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_phaseTwo hm τ) A k
  have hcontA : Continuous fun q : Vec2 × Vec2 => add2 (smul2 (1 / 2) q.1) q.2 := by
    unfold add2 smul2; fun_prop
  have hcontS : Continuous fun q : Vec2 × Vec2 => sub2 (smul2 (1 / 2) q.1) q.2 := by
    unfold sub2 smul2; fun_prop
  -- the evolved ordered pair is the two-field state of the evolved symbol
  have hstate : ∀ τ, evolvedOrderedPair SP s c η τ f = SP.field2 (Aτ τ) := by
    intro τ
    let fτ : Vec2 × Vec2 → ℂ := fun q => Complex.exp (-(Complex.I * ((τ *
      (omega S.m (add2 (smul2 (1 / 2) q.1) q.2) + omega S.m (sub2 (smul2 (1 / 2) q.1) q.2)) : ℝ) :
        ℂ))) * f q
    have hfτ : IsSmoothCompactProfile fτ := by
      refine ⟨ContDiff.mul ?_ hf.1, hf.2.mul_left⟩
      have h1 : ContDiff ℝ ∞ fun q : Vec2 × Vec2 => omega S.m (add2 (smul2 (1 / 2) q.1) q.2) :=
        hω.1.comp (by unfold add2 smul2; fun_prop)
      have h2 : ContDiff ℝ ∞ fun q : Vec2 × Vec2 => omega S.m (sub2 (smul2 (1 / 2) q.1) q.2) :=
        hω.1.comp (by unfold sub2 smul2; fun_prop)
      exact Complex.contDiff_exp.comp ((contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (h1.add h2)))).neg)
    obtain ⟨h, hh, hord⟩ := sec6_orderedPairTest_schwartz_and_ordered S s c hs hc fτ hfτ
    let osc : Vec3 × Vec3 → ℂ := fun k =>
      Complex.exp (((-(τ * (omega S.m k.1.2 + omega S.m k.2.2)) : ℝ) : ℂ) * Complex.I)
    have hosc : osc.HasTemperateGrowth :=
      Complex.hasTemperateGrowth_exp_mul_I.comp (((Function.HasTemperateGrowth.const τ).mul
        ((hasTemperateGrowth_comp_fst (hasTemperateGrowth_comp_snd (P := ℝ) hω)).add
          (hasTemperateGrowth_comp_snd (hasTemperateGrowth_comp_snd (P := ℝ) hω)))).neg)
    let Mτ := SchwartzMap.smulLeftCLM ℂ osc M
    have hMτ : ∀ k, Mτ k = osc k * M k := fun k => SchwartzMap.smulLeftCLM_apply_apply hosc M k
    have hpair : SP.pairE h = SP.field2 Mτ := by
      refine SP.pairE_eq_field2 h Mτ hord fun k₁ k₂ h1 h2 => ?_
      have h3 := laplace_orderedPairTest S s c fτ hfτ h hh k₁ k₂
      have h4 : ∫ p : Vec3 × Vec3, h p * Complex.exp (-((p.2.1 * (k₁.1 + k₂.1) +
          (p.1.1 - p.2.1) * k₁.1 : ℝ) : ℂ) - Complex.I * ((dot2 k₁.2 p.1.2 +
            dot2 k₂.2 p.2.2 : ℝ) : ℂ)) =
          ∫ x : Vec3 × Vec3, h x * (planeWave k₁ x.1 * planeWave k₂ x.2) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [planeWave]
        rw [← Complex.exp_add]
        congr 2
        push_cast; ring
      rw [h4, h3, hMτ, hM k₁ k₂ h1 h2]
      have h5 : pairProfile fτ (k₁.2, k₂.2) = osc (k₁, k₂) * pairProfile f (k₁.2, k₂.2) := by
        have e1 : add2 (smul2 (1 / 2) (add2 k₁.2 k₂.2)) (smul2 (1 / 2) (sub2 k₁.2 k₂.2)) = k₁.2 := by
          ext <;> simp only [add2, sub2, smul2] <;> ring
        have e2 : sub2 (smul2 (1 / 2) (add2 k₁.2 k₂.2)) (smul2 (1 / 2) (sub2 k₁.2 k₂.2)) = k₂.2 := by
          ext <;> simp only [add2, sub2, smul2] <;> ring
        simp only [pairProfile, fτ, osc, e1, e2]
        congr 2
        push_cast; ring
      rw [h5]; ring
    have hFt : (fun k : Vec3 => Complex.exp (Complex.I * ((τ * k.1 : ℝ) : ℂ)) *
        η k.1).HasTemperateGrowth := by
      have h1 : (fun e : ℝ => Complex.exp (Complex.I * ((τ * e : ℝ) : ℂ))).HasTemperateGrowth := by
        have h2 := Complex.hasTemperateGrowth_exp_mul_I.comp
          ((Function.HasTemperateGrowth.const (E := ℝ) τ).mul Function.HasTemperateGrowth.id')
        refine (congrArg _ ?_).mp h2
        funext e
        simp only [Function.comp, Pi.mul_apply]
        rw [mul_comm]
      exact hasTemperateGrowth_comp_fst (V := ℝ × ℝ) (h1.mul hηt)
    refine specMul_orderedPairY SP (fun e => Complex.exp (Complex.I * ((τ * e : ℝ) : ℂ)) * η e)
      hFt (by rw [hη0, mul_zero]) s c fτ h hh hord Mτ (Aτ τ) hpair fun k₁ k₂ => ?_
    rw [hAτ, hA, hMτ]
    have h6 : phaseTwo S.m (τ, (k₁, k₂)) =
        Complex.exp (Complex.I * ((τ * (k₁.1 + k₂.1) : ℝ) : ℂ)) * osc (k₁, k₂) := by
      simp only [phaseTwo, osc]
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [h6]; ring
  -- the on-shell restriction is the weighted profile
  have hshell : (fun p => A (onShell S.m p)) = weightedAsymptoticProfile S.m s c η f := by
    funext p
    have o1 := omega_ge S.m p.1
    have o2 := omega_ge S.m p.2
    rw [hA]
    simp only [onShell]
    rw [hM _ _ (by simp only; linarith) (by simp only; linarith), kernelLaplace_onShell,
      kernelLaplace_onShell]
    simp only [weightedAsymptoticProfile, pairProfile, mul_one]
    rw [← mul_assoc]
    congr 3
    push_cast; ring
  have hmain := tendsto_field2_evolved SP hh₀ hm32 hε16 (hf.2.isCompact.image hcontA)
    (hf.2.isCompact.image hcontS) hdisj A (fun k₁ k₂ hne => ?_) Aτ hAτ
  · rw [hshell] at hmain
    rw [show (fun τ : ℝ => evolvedOrderedPair SP s c η τ f) = fun τ => SP.field2 (Aτ τ) from
      funext hstate]
    exact hmain
  · rw [hA] at hne
    have h1 : f (add2 k₁.2 k₂.2, smul2 (1 / 2) (sub2 k₁.2 k₂.2)) ≠ 0 :=
      hMs k₁ k₂ (right_ne_zero_of_mul hne)
    refine ⟨⟨_, subset_tsupport _ h1, ?_⟩, ⟨_, subset_tsupport _ h1, ?_⟩,
      (hηne _ (left_ne_zero_of_mul hne)).2⟩
    · ext <;> simp only [add2, sub2, smul2] <;> ring
    · ext <;> simp only [add2, sub2, smul2] <;> ring

private lemma evolvedOrderedPair_eq_field2_of_symbol
    (S : FourCurrentSystem) (SL : SourceSlabLimit S.source) (SP : SpinPairFieldLimit S SL)
    (s c : ℝ) (hs : 2 < s) (hc : s / 2 + 1 < c)
    (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη0 : η 0 = 0) (τ : ℝ)
    (f : Vec2 × Vec2 → ℂ) (hf : IsSmoothCompactProfile f)
    (M : SchwartzMap (Vec3 × Vec3) ℂ)
    (hM : ∀ k₁ k₂ : Vec3, 0 ≤ k₁.1 → 0 ≤ k₁.1 + k₂.1 → M (k₁, k₂) =
      Complex.exp (-(((c + s / 2) * k₁.1 + (c - s / 2) * k₂.1 : ℝ) : ℂ)) *
        kernelLaplace S k₁ * kernelLaplace S k₂ * pairProfile f (k₁.2, k₂.2)) :
    let A := SchwartzMap.smulLeftCLM ℂ (fun k : Vec3 × Vec3 => η (k.1.1 + k.2.1)) M
    let Aτ := SchwartzMap.smulLeftCLM ℂ (fun k => phaseTwo S.m (τ, k)) A
    evolvedOrderedPair SP s c η τ f = SP.field2 Aτ := by
  intro A Aτ
  have hηt : η.HasTemperateGrowth := hηc.hasTemperateGrowth hη
  have hηsum : (fun k : Vec3 × Vec3 => η (k.1.1 + k.2.1)).HasTemperateGrowth :=
    hηt.comp ((hasTemperateGrowth_comp_fst (hasTemperateGrowth_comp_fst (V := ℝ × ℝ)
      (Function.HasTemperateGrowth.id' (E := ℝ)))).add (hasTemperateGrowth_comp_snd
        (hasTemperateGrowth_comp_fst (V := ℝ × ℝ) (Function.HasTemperateGrowth.id' (E := ℝ)))))
  have hm := S.hm_pos
  have hω := hasTemperateGrowth_omega hm
  have hA : ∀ k, A k = η (k.1.1 + k.2.1) * M k := fun k =>
    SchwartzMap.smulLeftCLM_apply_apply hηsum M k
  have hAτ : ∀ k, Aτ k = phaseTwo S.m (τ, k) * A k := fun k =>
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_phaseTwo hm τ) A k
  let fτ : Vec2 × Vec2 → ℂ := fun q => Complex.exp (-(Complex.I * ((τ *
    (omega S.m (add2 (smul2 (1 / 2) q.1) q.2) + omega S.m (sub2 (smul2 (1 / 2) q.1) q.2)) : ℝ) :
      ℂ))) * f q
  have hfτ : IsSmoothCompactProfile fτ := by
    refine ⟨ContDiff.mul ?_ hf.1, hf.2.mul_left⟩
    have h1 : ContDiff ℝ ∞ fun q : Vec2 × Vec2 => omega S.m (add2 (smul2 (1 / 2) q.1) q.2) :=
      hω.1.comp (by unfold add2 smul2; fun_prop)
    have h2 : ContDiff ℝ ∞ fun q : Vec2 × Vec2 => omega S.m (sub2 (smul2 (1 / 2) q.1) q.2) :=
      hω.1.comp (by unfold sub2 smul2; fun_prop)
    exact Complex.contDiff_exp.comp ((contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (h1.add h2)))).neg)
  obtain ⟨h, hh, hord⟩ := sec6_orderedPairTest_schwartz_and_ordered S s c hs hc fτ hfτ
  let osc : Vec3 × Vec3 → ℂ := fun k =>
    Complex.exp (((-(τ * (omega S.m k.1.2 + omega S.m k.2.2)) : ℝ) : ℂ) * Complex.I)
  have hosc : osc.HasTemperateGrowth :=
    Complex.hasTemperateGrowth_exp_mul_I.comp (((Function.HasTemperateGrowth.const τ).mul
      ((hasTemperateGrowth_comp_fst (hasTemperateGrowth_comp_snd (P := ℝ) hω)).add
        (hasTemperateGrowth_comp_snd (hasTemperateGrowth_comp_snd (P := ℝ) hω)))).neg)
  let Mτ := SchwartzMap.smulLeftCLM ℂ osc M
  have hMτ : ∀ k, Mτ k = osc k * M k := fun k => SchwartzMap.smulLeftCLM_apply_apply hosc M k
  have hpair : SP.pairE h = SP.field2 Mτ := by
    refine SP.pairE_eq_field2 h Mτ hord fun k₁ k₂ h1 h2 => ?_
    have h3 := laplace_orderedPairTest S s c fτ hfτ h hh k₁ k₂
    have h4 : ∫ p : Vec3 × Vec3, h p * Complex.exp (-((p.2.1 * (k₁.1 + k₂.1) +
        (p.1.1 - p.2.1) * k₁.1 : ℝ) : ℂ) - Complex.I * ((dot2 k₁.2 p.1.2 +
          dot2 k₂.2 p.2.2 : ℝ) : ℂ)) =
        ∫ x : Vec3 × Vec3, h x * (planeWave k₁ x.1 * planeWave k₂ x.2) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [planeWave]
      rw [← Complex.exp_add]
      congr 2; push_cast; ring
    rw [h4, h3, hMτ, hM k₁ k₂ h1 h2]
    have h5 : pairProfile fτ (k₁.2, k₂.2) = osc (k₁, k₂) * pairProfile f (k₁.2, k₂.2) := by
      have e1 : add2 (smul2 (1 / 2) (add2 k₁.2 k₂.2)) (smul2 (1 / 2) (sub2 k₁.2 k₂.2)) = k₁.2 := by
        ext <;> simp only [add2, sub2, smul2] <;> ring
      have e2 : sub2 (smul2 (1 / 2) (add2 k₁.2 k₂.2)) (smul2 (1 / 2) (sub2 k₁.2 k₂.2)) = k₂.2 := by
        ext <;> simp only [add2, sub2, smul2] <;> ring
      simp only [pairProfile, fτ, osc, e1, e2]
      congr 2; push_cast; ring
    rw [h5]; ring
  have hFt : (fun k : Vec3 => Complex.exp (Complex.I * ((τ * k.1 : ℝ) : ℂ)) *
      η k.1).HasTemperateGrowth := by
    have h1 : (fun e : ℝ => Complex.exp (Complex.I * ((τ * e : ℝ) : ℂ))).HasTemperateGrowth := by
      have h2 := Complex.hasTemperateGrowth_exp_mul_I.comp
        ((Function.HasTemperateGrowth.const (E := ℝ) τ).mul Function.HasTemperateGrowth.id')
      refine (congrArg _ ?_).mp h2
      funext e; simp only [Function.comp, Pi.mul_apply]; rw [mul_comm]
    exact hasTemperateGrowth_comp_fst (V := ℝ × ℝ) (h1.mul hηt)
  refine specMul_orderedPairY SP (fun e => Complex.exp (Complex.I * ((τ * e : ℝ) : ℂ)) * η e)
    hFt (by rw [hη0, mul_zero]) s c fτ h hh hord Mτ Aτ hpair fun k₁ k₂ => ?_
  rw [hAτ, hA, hMτ]
  have h6 : phaseTwo S.m (τ, (k₁, k₂)) =
      Complex.exp (Complex.I * ((τ * (k₁.1 + k₂.1) : ℝ) : ℂ)) * osc (k₁, k₂) := by
    simp only [phaseTwo, osc]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h6]; ring

/-- Zero-profile vanishing of `evolvedOrderedPair` when `η 0 = 0`. -/
theorem sec6_evolvedOrderedPair_zero
    (S : FourCurrentSystem) (SL : SourceSlabLimit S.source) (SP : SpinPairFieldLimit S SL)
    (s c : ℝ) (hs : 2 < s) (hc : s / 2 + 1 < c)
    (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη0 : η 0 = 0) (τ : ℝ) :
    evolvedOrderedPair SP s c η τ (fun _ => 0) = 0 := by
  have h0 : IsSmoothCompactProfile (fun _ : Vec2 × Vec2 => (0 : ℂ)) :=
    ⟨contDiff_const, HasCompactSupport.zero⟩
  have h := evolvedOrderedPair_eq_field2_of_symbol S SL SP s c hs hc η hη hηc hη0 τ
    (fun _ => 0) h0 0 (fun k₁ k₂ _ _ => by simp [pairProfile])
  simpa using h

/-- Additivity of `evolvedOrderedPair` in smooth compactly supported profiles `f` when `η 0 = 0`. -/
theorem sec6_evolvedOrderedPair_add
    (S : FourCurrentSystem) (SL : SourceSlabLimit S.source) (SP : SpinPairFieldLimit S SL)
    (s c : ℝ) (hs : 2 < s) (hc : s / 2 + 1 < c)
    (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη0 : η 0 = 0) (τ : ℝ)
    (f₁ f₂ : Vec2 × Vec2 → ℂ) (hf₁ : IsSmoothCompactProfile f₁) (hf₂ : IsSmoothCompactProfile f₂) :
    evolvedOrderedPair SP s c η τ (fun q => f₁ q + f₂ q) =
      evolvedOrderedPair SP s c η τ f₁ + evolvedOrderedPair SP s c η τ f₂ := by
  obtain ⟨M₁, hM₁, _⟩ := exists_laplace_symbol S s c hs hc f₁ hf₁
  obtain ⟨M₂, hM₂, _⟩ := exists_laplace_symbol S s c hs hc f₂ hf₂
  have hf12 : IsSmoothCompactProfile (fun q => f₁ q + f₂ q) :=
    ⟨hf₁.1.add hf₂.1, hf₁.2.add hf₂.2⟩
  have h1 := evolvedOrderedPair_eq_field2_of_symbol S SL SP s c hs hc η hη hηc hη0 τ f₁ hf₁ M₁ hM₁
  have h2 := evolvedOrderedPair_eq_field2_of_symbol S SL SP s c hs hc η hη hηc hη0 τ f₂ hf₂ M₂ hM₂
  have h12 := evolvedOrderedPair_eq_field2_of_symbol S SL SP s c hs hc η hη hηc hη0 τ
    (fun q => f₁ q + f₂ q) hf12 (M₁ + M₂) (fun k₁ k₂ hk1 hk2 => by
      change M₁ (k₁, k₂) + M₂ (k₁, k₂) = _
      rw [hM₁ k₁ k₂ hk1 hk2, hM₂ k₁ k₂ hk1 hk2]
      simp only [pairProfile]; ring)
  rw [h1, h2, h12]
  simp only [map_add]

end IsingNontrivialScattering.Proofs
