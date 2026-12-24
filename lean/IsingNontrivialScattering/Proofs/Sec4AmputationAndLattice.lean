-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators ContDiff
open MeasureTheory Filter Topology

/-! ### Section 4.1: Finite-Lattice Weighted Eq. (4.4) Cauchy–Schwarz & Distributional Amputation Eq. (3.1)

We prove two core internal derivations of Section 4:
1. **Finite-lattice weighted four-current inequality (`sec4_lattice_weighted_eq44` &
   `sec4_lattice_eq44_homogeneity`):** Starting from Huang's 4-site lattice inequality
   (Hexagon 2612.02399v2 Prop. 2.2, Eq. (2.13)), taking square roots, summing against nonnegative
   external weights `f₀, f₁, f₂, f₃`, and applying Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`)
   yields the exact weighted lattice convolution inequality Eq. (4.4), together with spin-rescaling
   and site-volume homogeneity.
2. **Distributional amputation identity Eq. (3.1) (`sec4_laplace_ampKernel`,
   `sec4_amputation_convolution_factor`, `sec4_amputation_id_from_bump`):** Using the Euclidean
   Laplacian (sum of second partials) `lap3 = ∂₁² + ∂₂² + ∂₃²`, the operator `(m² - Δ) Q(-Δ)`
   applied to a smooth (`ContDiff ℝ ∞`) compactly supported bump `b` has Laplace transform
   `(m² - |a|²) Q(-|a|²) b̂(i a)`, and 4-fold difference-space convolution with `D_dens` factors by
   Fubini + translation invariance (using `q₃ = -(q₀ + q₁ + q₂)`), which proves the amputation identity. -/

/-! #### Part 1: Finite-Lattice Weighted Four-Current Cauchy–Schwarz (Section 4) -/

private lemma sum_fin4_prod {Λ : Type*} [Fintype Λ] (a : Fin 4 → Λ → ℝ) :
    (∑ x : Fin 4 → Λ, a 0 (x 0) * a 1 (x 1) * a 2 (x 2) * a 3 (x 3)) =
      (∑ x₀ : Λ, a 0 x₀) * (∑ x₁ : Λ, a 1 x₁) * (∑ x₂ : Λ, a 2 x₂) * (∑ x₃ : Λ, a 3 x₃) := by
  have h := (Fintype.prod_sum a).symm
  rw [Fin.prod_univ_four] at h
  have h1 : (∑ x : Fin 4 → Λ, ∏ i : Fin 4, a i (x i)) =
      ∑ x : Fin 4 → Λ, a 0 (x 0) * a 1 (x 1) * a 2 (x 2) * a 3 (x 3) :=
    Finset.sum_congr rfl fun x _ => Fin.prod_univ_four _
  linarith

private lemma sum_site_pairingH {Λ : Type*} [Fintype Λ]
    (G : Λ → Λ → ℝ) (f : Fin 4 → Λ → ℝ) (u v : Λ) (π : Pairing4) :
    (∑ x : Fin 4 → Λ, (∏ i : Fin 4, f i (x i)) * latSitePairingH G x u v π) =
      latPairingH G f u v π := by
  have hterm : ∀ (p q r s : Λ),
      ∀ (a₀ a₁ a₂ a₃ : Λ → ℝ),
      (∑ x : Fin 4 → Λ, (∏ i : Fin 4, f i (x i)) *
        (a₀ (x 0) * a₁ (x 1) * a₂ (x 2) * a₃ (x 3))) =
      (∑ y : Λ, a₀ y * f 0 y) * (∑ y : Λ, a₁ y * f 1 y) *
        (∑ y : Λ, a₂ y * f 2 y) * (∑ y : Λ, a₃ y * f 3 y) := by
    intro _ _ _ _ a₀ a₁ a₂ a₃
    have hrew : (∑ x : Fin 4 → Λ, (∏ i : Fin 4, f i (x i)) *
        (a₀ (x 0) * a₁ (x 1) * a₂ (x 2) * a₃ (x 3))) =
        ∑ x : Fin 4 → Λ, (a₀ (x 0) * f 0 (x 0)) * (a₁ (x 1) * f 1 (x 1)) *
          (a₂ (x 2) * f 2 (x 2)) * (a₃ (x 3) * f 3 (x 3)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fin.prod_univ_four]; ring
    rw [hrew]
    exact sum_fin4_prod ![fun y => a₀ y * f 0 y, fun y => a₁ y * f 1 y,
      fun y => a₂ y * f 2 y, fun y => a₃ y * f 3 y]
  have hsum4 : ∀ (a₀ a₁ a₂ a₃ : Λ → ℝ),
      (∑ x : Fin 4 → Λ, (∏ i : Fin 4, f i (x i)) *
        (a₀ (x 0) * a₁ (x 1) * a₂ (x 2) * a₃ (x 3))) =
      (∑ y : Λ, a₀ y * f 0 y) * (∑ y : Λ, a₁ y * f 1 y) *
        (∑ y : Λ, a₂ y * f 2 y) * (∑ y : Λ, a₃ y * f 3 y) :=
    hterm u u u u
  cases π
  · -- p12_34
    have hexp : ∀ x : Fin 4 → Λ,
        (∏ i : Fin 4, f i (x i)) * latSitePairingH G x u v .p12_34 =
        (∏ i : Fin 4, f i (x i)) * (G u (x 0) * G v (x 1) * G u (x 2) * G v (x 3)) +
        (∏ i : Fin 4, f i (x i)) * (G u (x 0) * G v (x 1) * G v (x 2) * G u (x 3)) +
        (∏ i : Fin 4, f i (x i)) * (G v (x 0) * G u (x 1) * G u (x 2) * G v (x 3)) +
        (∏ i : Fin 4, f i (x i)) * (G v (x 0) * G u (x 1) * G v (x 2) * G u (x 3)) := by
      intro x; simp only [latSitePairingH, latSiteH]; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [hsum4 (G u) (G v) (G u) (G v), hsum4 (G u) (G v) (G v) (G u),
        hsum4 (G v) (G u) (G u) (G v), hsum4 (G v) (G u) (G v) (G u)]
    simp only [latPairingH, latH, latConv]; ring
  · -- p13_24
    have hexp : ∀ x : Fin 4 → Λ,
        (∏ i : Fin 4, f i (x i)) * latSitePairingH G x u v .p13_24 =
        (∏ i : Fin 4, f i (x i)) * (G u (x 0) * G u (x 1) * G v (x 2) * G v (x 3)) +
        (∏ i : Fin 4, f i (x i)) * (G u (x 0) * G v (x 1) * G v (x 2) * G u (x 3)) +
        (∏ i : Fin 4, f i (x i)) * (G v (x 0) * G u (x 1) * G u (x 2) * G v (x 3)) +
        (∏ i : Fin 4, f i (x i)) * (G v (x 0) * G v (x 1) * G u (x 2) * G u (x 3)) := by
      intro x; simp only [latSitePairingH, latSiteH]; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [hsum4 (G u) (G u) (G v) (G v), hsum4 (G u) (G v) (G v) (G u),
        hsum4 (G v) (G u) (G u) (G v), hsum4 (G v) (G v) (G u) (G u)]
    simp only [latPairingH, latH, latConv]; ring
  · -- p14_23
    have hexp : ∀ x : Fin 4 → Λ,
        (∏ i : Fin 4, f i (x i)) * latSitePairingH G x u v .p14_23 =
        (∏ i : Fin 4, f i (x i)) * (G u (x 0) * G u (x 1) * G v (x 2) * G v (x 3)) +
        (∏ i : Fin 4, f i (x i)) * (G u (x 0) * G v (x 1) * G u (x 2) * G v (x 3)) +
        (∏ i : Fin 4, f i (x i)) * (G v (x 0) * G u (x 1) * G v (x 2) * G u (x 3)) +
        (∏ i : Fin 4, f i (x i)) * (G v (x 0) * G v (x 1) * G u (x 2) * G u (x 3)) := by
      intro x; simp only [latSitePairingH, latSiteH]; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [hsum4 (G u) (G u) (G v) (G v), hsum4 (G u) (G v) (G u) (G v),
        hsum4 (G v) (G u) (G v) (G u), hsum4 (G v) (G v) (G u) (G u)]
    simp only [latPairingH, latH, latConv]; ring

/-- **Section 4 (Finite-Lattice Weighted Four-Current Inequality from Huang Eq. (2.13)):**
Taking square roots of Huang's 4-site inequality, summing over the four external sites with
product weight `∏_i f_i(x_i)`, and applying Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`)
produces the weighted lattice convolution inequality Eq. (4.4). -/
theorem sec4_lattice_weighted_eq44
    {Λ : Type*} [Fintype Λ]
    (pairings : Finset Pairing4)
    (G : Λ → Λ → ℝ) (hG_nn : ∀ u v, 0 ≤ G u v)
    (D : (Fin 4 → Λ) → ℝ) (hD_nn : ∀ x, 0 ≤ D x)
    (w : Λ → ℝ) (hw_nn : ∀ u, 0 ≤ w u)
    (f : Fin 4 → Λ → ℝ) (hf_nn : ∀ i x, 0 ≤ f i x)
    (hhuang_site : ∀ x : Fin 4 → Λ,
      (∑ u : Λ, w u * G u (x 0) * G u (x 1) * G u (x 2) * G u (x 3)) ^ 2 ≤
        D x * ∑ π ∈ pairings, ∑ u : Λ, ∑ v : Λ,
          w u * w v * G u v ^ 2 * latSitePairingH G x u v π) :
    (∑ u : Λ, w u * latConv G (f 0) u * latConv G (f 1) u *
        latConv G (f 2) u * latConv G (f 3) u) ^ 2 ≤
      (∑ x : Fin 4 → Λ, D x * ∏ i : Fin 4, f i (x i)) *
      (∑ π ∈ pairings, ∑ u : Λ, ∑ v : Λ,
        w u * w v * G u v ^ 2 * latPairingH G f u v π) := by
  let wf : (Fin 4 → Λ) → ℝ := fun x => ∏ i : Fin 4, f i (x i)
  have hwf_nn : ∀ x, 0 ≤ wf x := fun x => Finset.prod_nonneg fun i _ => hf_nn i (x i)
  let Rsite : (Fin 4 → Λ) → ℝ := fun x =>
    ∑ π ∈ pairings, ∑ u : Λ, ∑ v : Λ, w u * w v * G u v ^ 2 * latSitePairingH G x u v π
  have hRsite_nn : ∀ x, 0 ≤ Rsite x := fun x =>
    Finset.sum_nonneg fun π _ => Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
      have hH_nn : 0 ≤ latSitePairingH G x u v π := by
        cases π <;> exact mul_nonneg
          (add_nonneg (mul_nonneg (hG_nn _ _) (hG_nn _ _)) (mul_nonneg (hG_nn _ _) (hG_nn _ _)))
          (add_nonneg (mul_nonneg (hG_nn _ _) (hG_nn _ _)) (mul_nonneg (hG_nn _ _) (hG_nn _ _)))
      exact mul_nonneg (mul_nonneg (mul_nonneg (hw_nn u) (hw_nn v)) (sq_nonneg _)) hH_nn
  -- Rewrite LHS as `∑ x, wf x * ∑ u, w u * G u (x 0) * ... * G u (x 3)`
  have hlhs_eq :
      (∑ u : Λ, w u * latConv G (f 0) u * latConv G (f 1) u *
          latConv G (f 2) u * latConv G (f 3) u) =
      ∑ x : Fin 4 → Λ, wf x * (∑ u : Λ, w u * G u (x 0) * G u (x 1) * G u (x 2) * G u (x 3)) := by
    have h1 : ∀ u : Λ,
        w u * latConv G (f 0) u * latConv G (f 1) u * latConv G (f 2) u * latConv G (f 3) u =
        ∑ x : Fin 4 → Λ, wf x * (w u * G u (x 0) * G u (x 1) * G u (x 2) * G u (x 3)) := by
      intro u
      have hprod := sum_fin4_prod (fun i y => G u y * f i y)
      have hrew : w u * latConv G (f 0) u * latConv G (f 1) u * latConv G (f 2) u * latConv G (f 3) u =
          w u * ((∑ y, G u y * f 0 y) * (∑ y, G u y * f 1 y) *
            (∑ y, G u y * f 2 y) * (∑ y, G u y * f 3 y)) := by
        simp only [latConv]; ring
      rw [hrew, ← hprod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [wf]; rw [Fin.prod_univ_four]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  -- Rewrite second RHS factor as `∑ x, wf x * Rsite x`
  have hrhs2_eq :
      (∑ π ∈ pairings, ∑ u : Λ, ∑ v : Λ, w u * w v * G u v ^ 2 * latPairingH G f u v π) =
      ∑ x : Fin 4 → Λ, wf x * Rsite x := by
    have h1 : ∀ π : Pairing4, ∀ u v : Λ,
        w u * w v * G u v ^ 2 * latPairingH G f u v π =
        ∑ x : Fin 4 → Λ, wf x * (w u * w v * G u v ^ 2 * latSitePairingH G x u v π) := by
      intro π u v
      rw [← sum_site_pairingH G f u v π, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by dsimp only [wf]; ring
    simp_rw [h1]
    calc ∑ π ∈ pairings, ∑ u : Λ, ∑ v : Λ, ∑ x : Fin 4 → Λ,
            wf x * (w u * w v * G u v ^ 2 * latSitePairingH G x u v π)
        = ∑ π ∈ pairings, ∑ u : Λ, ∑ x : Fin 4 → Λ, ∑ v : Λ,
            wf x * (w u * w v * G u v ^ 2 * latSitePairingH G x u v π) := by
          refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ π ∈ pairings, ∑ x : Fin 4 → Λ, ∑ u : Λ, ∑ v : Λ,
            wf x * (w u * w v * G u v ^ 2 * latSitePairingH G x u v π) := by
          refine Finset.sum_congr rfl fun π _ => Finset.sum_comm
      _ = ∑ x : Fin 4 → Λ, ∑ π ∈ pairings, ∑ u : Λ, ∑ v : Λ,
            wf x * (w u * w v * G u v ^ 2 * latSitePairingH G x u v π) := Finset.sum_comm
      _ = ∑ x : Fin 4 → Λ, wf x * Rsite x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [Rsite]
          simp_rw [Finset.mul_sum]
  -- Apply square root on each `x` + Cauchy–Schwarz!
  have hlhs_nn : 0 ≤ ∑ x : Fin 4 → Λ, wf x * (∑ u : Λ, w u * G u (x 0) * G u (x 1) * G u (x 2) * G u (x 3)) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hwf_nn x) (Finset.sum_nonneg fun u _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw_nn u) (hG_nn _ _)) (hG_nn _ _)) (hG_nn _ _)) (hG_nn _ _))
  have hsqrt_le : ∀ x : Fin 4 → Λ,
      wf x * (∑ u : Λ, w u * G u (x 0) * G u (x 1) * G u (x 2) * G u (x 3)) ≤
      Real.sqrt (D x * wf x) * Real.sqrt (wf x * Rsite x) := by
    intro x
    have hL_nn : 0 ≤ ∑ u : Λ, w u * G u (x 0) * G u (x 1) * G u (x 2) * G u (x 3) :=
      Finset.sum_nonneg fun u _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw_nn u) (hG_nn _ _)) (hG_nn _ _)) (hG_nn _ _)) (hG_nn _ _)
    have h1 : (∑ u : Λ, w u * G u (x 0) * G u (x 1) * G u (x 2) * G u (x 3)) ≤
        Real.sqrt (D x) * Real.sqrt (Rsite x) := by
      rw [← Real.sqrt_mul (hD_nn x), ← Real.sqrt_sq hL_nn]
      exact Real.sqrt_le_sqrt (hhuang_site x)
    have hmul := mul_le_mul_of_nonneg_left h1 (hwf_nn x)
    have hrhs_eq : wf x * (Real.sqrt (D x) * Real.sqrt (Rsite x)) =
        Real.sqrt (D x * wf x) * Real.sqrt (wf x * Rsite x) := by
      rw [Real.sqrt_mul (hD_nn x), Real.sqrt_mul (hwf_nn x)]
      have hsq : Real.sqrt (wf x) * Real.sqrt (wf x) = wf x := Real.mul_self_sqrt (hwf_nn x)
      calc wf x * (Real.sqrt (D x) * Real.sqrt (Rsite x))
          = (Real.sqrt (wf x) * Real.sqrt (wf x)) * (Real.sqrt (D x) * Real.sqrt (Rsite x)) := by rw [hsq]
        _ = Real.sqrt (D x) * Real.sqrt (wf x) * (Real.sqrt (wf x) * Real.sqrt (Rsite x)) := by ring
    linarith
  rw [hlhs_eq, hrhs2_eq]
  have hsum_le :
      (∑ x : Fin 4 → Λ, wf x * (∑ u : Λ, w u * G u (x 0) * G u (x 1) * G u (x 2) * G u (x 3))) ≤
      ∑ x : Fin 4 → Λ, Real.sqrt (D x * wf x) * Real.sqrt (wf x * Rsite x) :=
    Finset.sum_le_sum fun x _ => hsqrt_le x
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4 → Λ))
    (fun x => Real.sqrt (D x * wf x)) (fun x => Real.sqrt (wf x * Rsite x))
  have hsq1 : (∑ x : Fin 4 → Λ, Real.sqrt (D x * wf x) ^ 2) = ∑ x : Fin 4 → Λ, D x * wf x :=
    Finset.sum_congr rfl fun x _ => Real.sq_sqrt (mul_nonneg (hD_nn x) (hwf_nn x))
  have hsq2 : (∑ x : Fin 4 → Λ, Real.sqrt (wf x * Rsite x) ^ 2) = ∑ x : Fin 4 → Λ, wf x * Rsite x :=
    Finset.sum_congr rfl fun x _ => Real.sq_sqrt (mul_nonneg (hwf_nn x) (hRsite_nn x))
  rw [hsq1, hsq2] at hcs
  exact le_trans (pow_le_pow_left₀ hlhs_nn hsum_le 2) hcs

/-- **Section 4 (Homogeneity of Weighted Eq. (4.4) Under Spin & Site-Volume Rescaling):**
Rescaling each spin by `c > 0` (`G ↦ c² G`, `D ↦ c⁴ D`) and each site volume by `v > 0`
(`w ↦ v w`, `f_i ↦ v f_i`) preserves the weighted lattice inequality identically. -/
theorem sec4_lattice_eq44_homogeneity
    {Λ : Type*} [Fintype Λ]
    (pairings : Finset Pairing4)
    (G : Λ → Λ → ℝ) (D : (Fin 4 → Λ) → ℝ) (w : Λ → ℝ) (f : Fin 4 → Λ → ℝ)
    (c v : ℝ) (hc : 0 < c) (hv : 0 < v)
    (h : (∑ u : Λ, w u * latConv G (f 0) u * latConv G (f 1) u *
        latConv G (f 2) u * latConv G (f 3) u) ^ 2 ≤
      (∑ x : Fin 4 → Λ, D x * ∏ i : Fin 4, f i (x i)) *
      (∑ π ∈ pairings, ∑ u : Λ, ∑ v' : Λ,
        w u * w v' * G u v' ^ 2 * latPairingH G f u v' π)) :
    let G' : Λ → Λ → ℝ := fun u v' => c ^ 2 * G u v'
    let D' : (Fin 4 → Λ) → ℝ := fun x => c ^ 4 * D x
    let w' : Λ → ℝ := fun u => v * w u
    let f' : Fin 4 → Λ → ℝ := fun i x => v * f i x
    (∑ u : Λ, w' u * latConv G' (f' 0) u * latConv G' (f' 1) u *
        latConv G' (f' 2) u * latConv G' (f' 3) u) ^ 2 ≤
      (∑ x : Fin 4 → Λ, D' x * ∏ i : Fin 4, f' i (x i)) *
      (∑ π ∈ pairings, ∑ u : Λ, ∑ v' : Λ,
        w' u * w' v' * G' u v' ^ 2 * latPairingH G' f' u v' π) := by
  intro G' D' w' f'
  have hconv : ∀ i u, latConv G' (f' i) u = (c ^ 2 * v) * latConv G (f i) u := by
    intro i u; unfold latConv; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by dsimp only [G', f']; ring
  have hpairH : ∀ π u v', latPairingH G' f' u v' π = (c ^ 2 * v) ^ 4 * latPairingH G f u v' π := by
    intro π u v'
    cases π <;> simp only [latPairingH, latH, hconv] <;> ring
  have hlhs : (∑ u : Λ, w' u * latConv G' (f' 0) u * latConv G' (f' 1) u *
      latConv G' (f' 2) u * latConv G' (f' 3) u) ^ 2 =
      (c ^ 16 * v ^ 10) *
        (∑ u : Λ, w u * latConv G (f 0) u * latConv G (f 1) u *
          latConv G (f 2) u * latConv G (f 3) u) ^ 2 := by
    have h1 : (∑ u : Λ, w' u * latConv G' (f' 0) u * latConv G' (f' 1) u *
        latConv G' (f' 2) u * latConv G' (f' 3) u) =
        (c ^ 8 * v ^ 5) * (∑ u : Λ, w u * latConv G (f 0) u * latConv G (f 1) u *
          latConv G (f 2) u * latConv G (f 3) u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by dsimp only [w']; rw [hconv, hconv, hconv, hconv]; ring
    rw [h1, mul_pow]; ring
  have hrhs1 : (∑ x : Fin 4 → Λ, D' x * ∏ i : Fin 4, f' i (x i)) =
      (c ^ 4 * v ^ 4) * ∑ x : Fin 4 → Λ, D x * ∏ i : Fin 4, f i (x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by
      dsimp only [D', f']; rw [Fin.prod_univ_four, Fin.prod_univ_four]; ring
  have hrhs2 : (∑ π ∈ pairings, ∑ u : Λ, ∑ v' : Λ,
      w' u * w' v' * G' u v' ^ 2 * latPairingH G' f' u v' π) =
      (c ^ 12 * v ^ 6) * (∑ π ∈ pairings, ∑ u : Λ, ∑ v' : Λ,
        w u * w v' * G u v' ^ 2 * latPairingH G f u v' π) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v' _ => by dsimp only [w', G']; rw [hpairH]; ring
  rw [hlhs, hrhs1, hrhs2]
  have hfac : (c ^ 4 * v ^ 4) * (∑ x : Fin 4 → Λ, D x * ∏ i : Fin 4, f i (x i)) *
      ((c ^ 12 * v ^ 6) * (∑ π ∈ pairings, ∑ u : Λ, ∑ v' : Λ,
        w u * w v' * G u v' ^ 2 * latPairingH G f u v' π)) =
      (c ^ 16 * v ^ 10) * ((∑ x : Fin 4 → Λ, D x * ∏ i : Fin 4, f i (x i)) *
        (∑ π ∈ pairings, ∑ u : Λ, ∑ v' : Λ,
          w u * w v' * G u v' ^ 2 * latPairingH G f u v' π)) := by ring
  rw [hfac]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-! #### Part 2: 3D Laplacian `Δ`, Filter Operator `Q(-Δ)`, IBP, and Distributional Amputation Eq. (3.1) -/

private abbrev partial1 := partial3_1
private abbrev partial2 := partial3_2
private abbrev partial3 := partial3_3

/-- 1D integration by parts against `e^{α t}` for a `C¹` compactly supported function `g : ℝ → ℝ`:
`∫ t, e^{α t} g'(t) dt = -α ∫ t, e^{α t} g(t) dt`. -/
theorem sec4_ibp_exp_deriv_1d (α : ℝ) (g : ℝ → ℝ)
    (hg_diff : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g) :
    (∫ t : ℝ, Real.exp (α * t) * deriv g t) = -α * ∫ t : ℝ, Real.exp (α * t) * g t := by
  obtain ⟨R, hR_pos, hR_zero⟩ : ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, R ≤ |t| → g t = 0 ∧ deriv g t = 0 := by
    have hbd := hg_supp.isBounded
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hbd
    refine ⟨max C 0 + 1, by positivity, fun t ht => ?_⟩
    have ht_not : t ∉ tsupport g := by
      intro hmem
      have hle : |t| ≤ C := by simpa [Metric.mem_closedBall, Real.dist_eq] using hC hmem
      linarith [le_max_left C 0]
    have hg0 : g t = 0 := image_eq_zero_of_notMem_tsupport ht_not
    have hd0 : deriv g t = 0 := by
      have hsub : tsupport (deriv g) ⊆ tsupport g := tsupport_deriv_subset
      exact image_eq_zero_of_notMem_tsupport fun hmem => ht_not (hsub hmem)
    exact ⟨hg0, hd0⟩
  have hg_cont : Continuous g := hg_diff.continuous
  have hdg_cont : Continuous (deriv g) := hg_diff.continuous_deriv (by simp)
  have hexp_cont : Continuous (fun t : ℝ => Real.exp (α * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  -- FTC on `[-R, R]` for `F t = exp(α t) * g t`
  have hderivF : ∀ t ∈ Set.uIcc (-R) R,
      HasDerivAt (fun s : ℝ => Real.exp (α * s) * g s)
        (α * Real.exp (α * t) * g t + Real.exp (α * t) * deriv g t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (α * s)) (Real.exp (α * t) * α) t := by
      simpa using ((hasDerivAt_id t).const_mul α).exp
    have h2 : HasDerivAt g (deriv g t) t := (hg_diff.differentiable (by simp) t).hasDerivAt
    have hmul := h1.mul h2
    convert hmul using 1; ring
  have hint_derivF : IntervalIntegrable
      (fun t : ℝ => α * Real.exp (α * t) * g t + Real.exp (α * t) * deriv g t) volume (-R) R :=
    (((continuous_const.mul hexp_cont).mul hg_cont).add (hexp_cont.mul hdg_cont)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivF hint_derivF
  have hFR : Real.exp (α * R) * g R = 0 := by
    rw [(hR_zero R (by rw [abs_of_pos hR_pos])).1, mul_zero]
  have hFmR : Real.exp (α * (-R)) * g (-R) = 0 := by
    rw [(hR_zero (-R) (by rw [abs_neg, abs_of_pos hR_pos])).1, mul_zero]
  rw [hFR, hFmR, sub_zero] at hftc
  -- Convert `∫_{-R}^R` to `∫_ℝ` since `g` and `deriv g` vanish outside `[-R, R]`
  have hto_full : ∀ (h : ℝ → ℝ), Continuous h → (∀ t, R ≤ |t| → h t = 0) →
      (∫ t in (-R)..R, h t) = ∫ t : ℝ, h t := by
    intro h hh_cont hh0
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hsupp : Function.support h ⊆ Set.Ioc (-R) R := by
      intro t ht
      by_contra hnot
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
      have habs : R ≤ |t| := by
        rcases hnot with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact ht (hh0 t habs)
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      Function.notMem_support.mp fun hm => ht (hsupp hm)
  have hint1 : Integrable (fun t : ℝ => Real.exp (α * t) * g t) volume :=
    (hexp_cont.mul hg_cont).integrable_of_hasCompactSupport (hg_supp.mul_left)
  have hint2 : Integrable (fun t : ℝ => Real.exp (α * t) * deriv g t) volume :=
    (hexp_cont.mul hdg_cont).integrable_of_hasCompactSupport ((hg_supp.deriv).mul_left)
  have hfull : (∫ t : ℝ, (α * Real.exp (α * t) * g t + Real.exp (α * t) * deriv g t)) = 0 := by
    rw [← hto_full (fun t => α * Real.exp (α * t) * g t + Real.exp (α * t) * deriv g t)
      (((continuous_const.mul hexp_cont).mul hg_cont).add (hexp_cont.mul hdg_cont))
      (fun t ht => by rw [(hR_zero t ht).1, (hR_zero t ht).2]; ring)]
    exact hftc
  have hsplit : (∫ t : ℝ, (α * Real.exp (α * t) * g t + Real.exp (α * t) * deriv g t)) =
      α * (∫ t : ℝ, Real.exp (α * t) * g t) + ∫ t : ℝ, Real.exp (α * t) * deriv g t := by
    have hrew : (fun t : ℝ => α * Real.exp (α * t) * g t + Real.exp (α * t) * deriv g t) =
        fun t => α * (Real.exp (α * t) * g t) + Real.exp (α * t) * deriv g t := by ext t; ring
    rw [hrew, integral_add (hint1.const_mul α) hint2, integral_const_mul]
  linarith

/-- Helper: `ContDiff ℝ ∞` and `HasCompactSupport` imply `ContDiff ℝ ∞` and `HasCompactSupport`
of `partial1`, `partial2`, `partial3`, and `lap3`. -/
private lemma partial1_smooth_compact (f : Vec3 → ℝ)
    (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    ContDiff ℝ ∞ (partial1 f) ∧ HasCompactSupport (partial1 f) := by
  have hEq : partial1 f = fun x : Vec3 => fderiv ℝ f x (1, 0, 0) := by
    ext x
    unfold partial1
    have hcomp : HasDerivAt (fun s : ℝ => f (s, x.2.1, x.2.2)) (fderiv ℝ f x (1, 0, 0)) x.1 := by
      have hf' : HasFDerivAt f (fderiv ℝ f x) x := (hf_sm.differentiable (by simp) x).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => (s, x.2.1, x.2.2)) (1, 0, 0) x.1 :=
        (hasDerivAt_id x.1).prodMk ((hasDerivAt_const x.1 x.2.1).prodMk (hasDerivAt_const x.1 x.2.2))
      exact hf'.comp_hasDerivAt x.1 hline
    exact hcomp.deriv
  rw [hEq]
  refine ⟨?_, ?_⟩
  · exact (hf_sm.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
  · refine HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact fun x hx => ?_
    contrapose! hx
    have hzero : f =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have hfd : fderiv ℝ f x = fderiv ℝ (0 : Vec3 → ℝ) x := hzero.fderiv_eq
    simp [Function.mem_support, hfd]

private lemma partial2_smooth_compact (f : Vec3 → ℝ)
    (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    ContDiff ℝ ∞ (partial2 f) ∧ HasCompactSupport (partial2 f) := by
  have hEq : partial2 f = fun x : Vec3 => fderiv ℝ f x (0, 1, 0) := by
    ext x
    unfold partial2
    have hcomp : HasDerivAt (fun s : ℝ => f (x.1, s, x.2.2)) (fderiv ℝ f x (0, 1, 0)) x.2.1 := by
      have hf' : HasFDerivAt f (fderiv ℝ f x) x := (hf_sm.differentiable (by simp) x).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => (x.1, s, x.2.2)) (0, 1, 0) x.2.1 :=
        (hasDerivAt_const x.2.1 x.1).prodMk ((hasDerivAt_id x.2.1).prodMk (hasDerivAt_const x.2.1 x.2.2))
      exact hf'.comp_hasDerivAt x.2.1 hline
    exact hcomp.deriv
  rw [hEq]
  refine ⟨?_, ?_⟩
  · exact (hf_sm.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
  · refine HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact fun x hx => ?_
    contrapose! hx
    have hzero : f =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have hfd : fderiv ℝ f x = fderiv ℝ (0 : Vec3 → ℝ) x := hzero.fderiv_eq
    simp [Function.mem_support, hfd]

private lemma partial3_smooth_compact (f : Vec3 → ℝ)
    (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    ContDiff ℝ ∞ (partial3 f) ∧ HasCompactSupport (partial3 f) := by
  have hEq : partial3 f = fun x : Vec3 => fderiv ℝ f x (0, 0, 1) := by
    ext x
    unfold partial3
    have hcomp : HasDerivAt (fun s : ℝ => f (x.1, x.2.1, s)) (fderiv ℝ f x (0, 0, 1)) x.2.2 := by
      have hf' : HasFDerivAt f (fderiv ℝ f x) x := (hf_sm.differentiable (by simp) x).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => (x.1, x.2.1, s)) (0, 0, 1) x.2.2 :=
        (hasDerivAt_const x.2.2 x.1).prodMk ((hasDerivAt_const x.2.2 x.2.1).prodMk (hasDerivAt_id x.2.2))
      exact hf'.comp_hasDerivAt x.2.2 hline
    exact hcomp.deriv
  rw [hEq]
  refine ⟨?_, ?_⟩
  · exact (hf_sm.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
  · refine HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact fun x hx => ?_
    contrapose! hx
    have hzero : f =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have hfd : fderiv ℝ f x = fderiv ℝ (0 : Vec3 → ℝ) x := hzero.fderiv_eq
    simp [Function.mem_support, hfd]

private lemma lap3_smooth_compact (f : Vec3 → ℝ)
    (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    ContDiff ℝ ∞ (lap3 f) ∧ HasCompactSupport (lap3 f) := by
  have h1 := partial1_smooth_compact f hf_sm hf_supp
  have h11 := partial1_smooth_compact _ h1.1 h1.2
  have h2 := partial2_smooth_compact f hf_sm hf_supp
  have h22 := partial2_smooth_compact _ h2.1 h2.2
  have h3 := partial3_smooth_compact f hf_sm hf_supp
  have h33 := partial3_smooth_compact _ h3.1 h3.2
  exact ⟨(h11.1.add h22.1).add h33.1, (h11.2.add h22.2).add h33.2⟩

/-- 3D Laplace transform of `lap3 f`: `∫ y, e^{a · y} Δ f(y) dy = |a|² ∫ y, e^{a · y} f(y) dy`
for smooth (`ContDiff ℝ ∞`) compactly supported `f : Vec3 → ℝ`. -/
theorem sec4_laplace_lap3 (a : Vec3) (f : Vec3 → ℝ)
    (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    (∫ y : Vec3, Real.exp (dot3 a y) * lap3 f y) =
      normSq3 a * ∫ y : Vec3, Real.exp (dot3 a y) * f y := by
  have hexp_cont : Continuous (fun y : Vec3 => Real.exp (dot3 a y)) := by
    unfold dot3
    exact Real.continuous_exp.comp (((continuous_const.mul continuous_fst).add
      (continuous_const.mul (continuous_fst.comp continuous_snd))).add
      (continuous_const.mul (continuous_snd.comp continuous_snd)))
  have h1 := partial1_smooth_compact f hf_sm hf_supp
  have h11 := partial1_smooth_compact _ h1.1 h1.2
  have h2 := partial2_smooth_compact f hf_sm hf_supp
  have h22 := partial2_smooth_compact _ h2.1 h2.2
  have h3 := partial3_smooth_compact f hf_sm hf_supp
  have h33 := partial3_smooth_compact _ h3.1 h3.2
  have hint : ∀ g : Vec3 → ℝ, Continuous g → HasCompactSupport g →
      Integrable (fun y : Vec3 => Real.exp (dot3 a y) * g y) volume :=
    fun g hgc hgs => (hexp_cont.mul hgc).integrable_of_hasCompactSupport hgs.mul_left
  -- Coordinate-wise IBP helper via Fubini on `Vec3 = ℝ × ℝ × ℝ`
  have hibp1 : ∀ g : Vec3 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ y : Vec3, Real.exp (dot3 a y) * partial1 g y) =
        -a.1 * ∫ y : Vec3, Real.exp (dot3 a y) * g y := by
    intro g hg_sm hg_supp
    have hp1 := partial1_smooth_compact g hg_sm hg_supp
    have hi_g := hint g hg_sm.continuous hg_supp
    have hi_dg := hint (partial1 g) hp1.1.continuous hp1.2
    rw [Measure.volume_eq_prod, integral_prod_symm _ hi_dg, integral_prod_symm _ hi_g, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y23 : ℝ × ℝ => ?_)
    have hslice_sm : ContDiff ℝ 1 (fun s : ℝ => g (s, y23.1, y23.2)) :=
      (hg_sm.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
    have hslice_supp : HasCompactSupport (fun s : ℝ => g (s, y23.1, y23.2)) := by
      have hclose : IsClosed ((fun s : ℝ => (s, y23)) ⁻¹' tsupport g) :=
        (isClosed_tsupport g).preimage (continuous_id.prodMk continuous_const)
      have hbd : Bornology.IsBounded ((fun s : ℝ => (s, y23)) ⁻¹' tsupport g) := by
        obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : Vec3) |>.mp hg_supp.isBounded
        refine Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mpr ⟨C, fun s hs => ?_⟩
        have hmem := hC hs
        rw [Metric.mem_closedBall, Prod.dist_eq] at hmem
        exact Metric.mem_closedBall.mpr (le_trans (le_max_left _ _) hmem)
      exact (Metric.isCompact_of_isClosed_isBounded hclose hbd).of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun s hs => subset_tsupport g hs) hclose)
    have hsplit_exp : ∀ s : ℝ, Real.exp (dot3 a (s, y23.1, y23.2)) =
        Real.exp (a.2.1 * y23.1 + a.2.2 * y23.2) * Real.exp (a.1 * s) := fun s => by
      unfold dot3; rw [← Real.exp_add]; congr 1; ring
    have hstep := sec4_ibp_exp_deriv_1d a.1 (fun s => g (s, y23.1, y23.2)) hslice_sm hslice_supp
    have hrew1 : (∫ s : ℝ, Real.exp (dot3 a (s, y23.1, y23.2)) * partial1 g (s, y23.1, y23.2)) =
        Real.exp (a.2.1 * y23.1 + a.2.2 * y23.2) *
          ∫ s : ℝ, Real.exp (a.1 * s) * deriv (fun t => g (t, y23.1, y23.2)) s := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only; rw [hsplit_exp s]; unfold partial1 partial3_1; ring
    have hrew2 : (∫ s : ℝ, Real.exp (dot3 a (s, y23.1, y23.2)) * g (s, y23.1, y23.2)) =
        Real.exp (a.2.1 * y23.1 + a.2.2 * y23.2) * ∫ s : ℝ, Real.exp (a.1 * s) * g (s, y23.1, y23.2) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only; rw [hsplit_exp s]; ring
    change (∫ s : ℝ, Real.exp (dot3 a (s, y23.1, y23.2)) * partial1 g (s, y23.1, y23.2)) =
        -a.1 * ∫ s : ℝ, Real.exp (dot3 a (s, y23.1, y23.2)) * g (s, y23.1, y23.2)
    rw [hrew1, hrew2, hstep]; ring
  have hibp2 : ∀ g : Vec3 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ y : Vec3, Real.exp (dot3 a y) * partial2 g y) =
        -a.2.1 * ∫ y : Vec3, Real.exp (dot3 a y) * g y := by
    intro g hg_sm hg_supp
    have hp2 := partial2_smooth_compact g hg_sm hg_supp
    have hi_g := hint g hg_sm.continuous hg_supp
    have hi_dg := hint (partial2 g) hp2.1.continuous hp2.2
    rw [Measure.volume_eq_prod, integral_prod _ hi_dg, integral_prod _ hi_g, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y1 : ℝ => ?_)
    have hslice_int_g : Integrable (fun y23 : ℝ × ℝ => Real.exp (dot3 a (y1, y23)) * g (y1, y23)) volume := by
      have hcont : Continuous (fun y23 : ℝ × ℝ => Real.exp (dot3 a (y1, y23)) * g (y1, y23)) :=
        (hexp_cont.comp (continuous_const.prodMk continuous_id)).mul
          (hg_sm.continuous.comp (continuous_const.prodMk continuous_id))
      have hsupp : HasCompactSupport (fun y23 : ℝ × ℝ => Real.exp (dot3 a (y1, y23)) * g (y1, y23)) := by
        have hclose : IsClosed ((fun y23 : ℝ × ℝ => (y1, y23)) ⁻¹' tsupport g) :=
          (isClosed_tsupport g).preimage (continuous_const.prodMk continuous_id)
        have hbd : Bornology.IsBounded ((fun y23 : ℝ × ℝ => (y1, y23)) ⁻¹' tsupport g) := by
          obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : Vec3) |>.mp hg_supp.isBounded
          refine Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ) |>.mpr ⟨C, fun y23 hy => ?_⟩
          have hmem := hC hy
          rw [Metric.mem_closedBall, Prod.dist_eq] at hmem
          exact Metric.mem_closedBall.mpr (le_trans (le_max_right _ _) hmem)
        have hsupp_g : HasCompactSupport (fun y23 : ℝ × ℝ => g (y1, y23)) :=
          (Metric.isCompact_of_isClosed_isBounded hclose hbd).of_isClosed_subset (isClosed_tsupport _)
            (closure_minimal (fun y23 hy => subset_tsupport g hy) hclose)
        exact hsupp_g.mul_left
      exact hcont.integrable_of_hasCompactSupport hsupp
    have hslice_int_dg : Integrable (fun y23 : ℝ × ℝ => Real.exp (dot3 a (y1, y23)) * partial2 g (y1, y23)) volume := by
      have hcont : Continuous (fun y23 : ℝ × ℝ => Real.exp (dot3 a (y1, y23)) * partial2 g (y1, y23)) :=
        (hexp_cont.comp (continuous_const.prodMk continuous_id)).mul
          (hp2.1.continuous.comp (continuous_const.prodMk continuous_id))
      have hsupp : HasCompactSupport (fun y23 : ℝ × ℝ => Real.exp (dot3 a (y1, y23)) * partial2 g (y1, y23)) := by
        have hclose : IsClosed ((fun y23 : ℝ × ℝ => (y1, y23)) ⁻¹' tsupport (partial2 g)) :=
          (isClosed_tsupport _).preimage (continuous_const.prodMk continuous_id)
        have hbd : Bornology.IsBounded ((fun y23 : ℝ × ℝ => (y1, y23)) ⁻¹' tsupport (partial2 g)) := by
          obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : Vec3) |>.mp hp2.2.isBounded
          refine Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ) |>.mpr ⟨C, fun y23 hy => ?_⟩
          have hmem := hC hy
          rw [Metric.mem_closedBall, Prod.dist_eq] at hmem
          exact Metric.mem_closedBall.mpr (le_trans (le_max_right _ _) hmem)
        have hsupp_dg : HasCompactSupport (fun y23 : ℝ × ℝ => partial2 g (y1, y23)) :=
          (Metric.isCompact_of_isClosed_isBounded hclose hbd).of_isClosed_subset (isClosed_tsupport _)
            (closure_minimal (fun y23 hy => subset_tsupport _ hy) hclose)
        exact hsupp_dg.mul_left
      exact hcont.integrable_of_hasCompactSupport hsupp
    have hstep2 : (∫ y23 : ℝ × ℝ, Real.exp (dot3 a (y1, y23)) * partial2 g (y1, y23)) =
        -a.2.1 * ∫ y23 : ℝ × ℝ, Real.exp (dot3 a (y1, y23)) * g (y1, y23) := by
      rw [Measure.volume_eq_prod, integral_prod_symm _ hslice_int_dg, integral_prod_symm _ hslice_int_g,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y3 : ℝ => ?_)
      have hslice_sm : ContDiff ℝ 1 (fun s : ℝ => g (y1, s, y3)) :=
        (hg_sm.of_le (by simp)).comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
      have hslice_supp : HasCompactSupport (fun s : ℝ => g (y1, s, y3)) := by
        have hclose : IsClosed ((fun s : ℝ => (y1, s, y3)) ⁻¹' tsupport g) :=
          (isClosed_tsupport g).preimage (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        have hbd : Bornology.IsBounded ((fun s : ℝ => (y1, s, y3)) ⁻¹' tsupport g) := by
          obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : Vec3) |>.mp hg_supp.isBounded
          refine Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mpr ⟨C, fun s hs => ?_⟩
          have hmem := hC hs
          rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq] at hmem
          exact Metric.mem_closedBall.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmem)
        exact (Metric.isCompact_of_isClosed_isBounded hclose hbd).of_isClosed_subset (isClosed_tsupport _)
          (closure_minimal (fun s hs => subset_tsupport g hs) hclose)
      have hsplit_exp : ∀ s : ℝ, Real.exp (dot3 a (y1, s, y3)) =
          Real.exp (a.1 * y1 + a.2.2 * y3) * Real.exp (a.2.1 * s) := fun s => by
        unfold dot3; rw [← Real.exp_add]; congr 1; ring
      have hstep := sec4_ibp_exp_deriv_1d a.2.1 (fun s => g (y1, s, y3)) hslice_sm hslice_supp
      have hrew1 : (∫ s : ℝ, Real.exp (dot3 a (y1, s, y3)) * partial2 g (y1, s, y3)) =
          Real.exp (a.1 * y1 + a.2.2 * y3) *
            ∫ s : ℝ, Real.exp (a.2.1 * s) * deriv (fun t => g (y1, t, y3)) s := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        dsimp only; rw [hsplit_exp s]; unfold partial2 partial3_2; ring
      have hrew2 : (∫ s : ℝ, Real.exp (dot3 a (y1, s, y3)) * g (y1, s, y3)) =
          Real.exp (a.1 * y1 + a.2.2 * y3) * ∫ s : ℝ, Real.exp (a.2.1 * s) * g (y1, s, y3) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        dsimp only; rw [hsplit_exp s]; ring
      change (∫ s : ℝ, Real.exp (dot3 a (y1, s, y3)) * partial2 g (y1, s, y3)) =
          -a.2.1 * ∫ s : ℝ, Real.exp (dot3 a (y1, s, y3)) * g (y1, s, y3)
      rw [hrew1, hrew2, hstep]; ring
    exact hstep2
  have hibp3 : ∀ g : Vec3 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ y : Vec3, Real.exp (dot3 a y) * partial3 g y) =
        -a.2.2 * ∫ y : Vec3, Real.exp (dot3 a y) * g y := by
    intro g hg_sm hg_supp
    have hp3 := partial3_smooth_compact g hg_sm hg_supp
    have hi_g := hint g hg_sm.continuous hg_supp
    have hi_dg := hint (partial3 g) hp3.1.continuous hp3.2
    rw [Measure.volume_eq_prod, integral_prod _ hi_dg, integral_prod _ hi_g, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y1 : ℝ => ?_)
    have hslice_int_g : Integrable (fun y23 : ℝ × ℝ => Real.exp (dot3 a (y1, y23)) * g (y1, y23)) volume := by
      have hcont : Continuous (fun y23 : ℝ × ℝ => Real.exp (dot3 a (y1, y23)) * g (y1, y23)) :=
        (hexp_cont.comp (continuous_const.prodMk continuous_id)).mul
          (hg_sm.continuous.comp (continuous_const.prodMk continuous_id))
      have hsupp : HasCompactSupport (fun y23 : ℝ × ℝ => Real.exp (dot3 a (y1, y23)) * g (y1, y23)) := by
        have hclose : IsClosed ((fun y23 : ℝ × ℝ => (y1, y23)) ⁻¹' tsupport g) :=
          (isClosed_tsupport g).preimage (continuous_const.prodMk continuous_id)
        have hbd : Bornology.IsBounded ((fun y23 : ℝ × ℝ => (y1, y23)) ⁻¹' tsupport g) := by
          obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : Vec3) |>.mp hg_supp.isBounded
          refine Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ) |>.mpr ⟨C, fun y23 hy => ?_⟩
          have hmem := hC hy
          rw [Metric.mem_closedBall, Prod.dist_eq] at hmem
          exact Metric.mem_closedBall.mpr (le_trans (le_max_right _ _) hmem)
        have hsupp_g : HasCompactSupport (fun y23 : ℝ × ℝ => g (y1, y23)) :=
          (Metric.isCompact_of_isClosed_isBounded hclose hbd).of_isClosed_subset (isClosed_tsupport _)
            (closure_minimal (fun y23 hy => subset_tsupport g hy) hclose)
        exact hsupp_g.mul_left
      exact hcont.integrable_of_hasCompactSupport hsupp
    have hslice_int_dg : Integrable (fun y23 : ℝ × ℝ => Real.exp (dot3 a (y1, y23)) * partial3 g (y1, y23)) volume := by
      have hcont : Continuous (fun y23 : ℝ × ℝ => Real.exp (dot3 a (y1, y23)) * partial3 g (y1, y23)) :=
        (hexp_cont.comp (continuous_const.prodMk continuous_id)).mul
          (hp3.1.continuous.comp (continuous_const.prodMk continuous_id))
      have hsupp : HasCompactSupport (fun y23 : ℝ × ℝ => Real.exp (dot3 a (y1, y23)) * partial3 g (y1, y23)) := by
        have hclose : IsClosed ((fun y23 : ℝ × ℝ => (y1, y23)) ⁻¹' tsupport (partial3 g)) :=
          (isClosed_tsupport _).preimage (continuous_const.prodMk continuous_id)
        have hbd : Bornology.IsBounded ((fun y23 : ℝ × ℝ => (y1, y23)) ⁻¹' tsupport (partial3 g)) := by
          obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : Vec3) |>.mp hp3.2.isBounded
          refine Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ) |>.mpr ⟨C, fun y23 hy => ?_⟩
          have hmem := hC hy
          rw [Metric.mem_closedBall, Prod.dist_eq] at hmem
          exact Metric.mem_closedBall.mpr (le_trans (le_max_right _ _) hmem)
        have hsupp_dg : HasCompactSupport (fun y23 : ℝ × ℝ => partial3 g (y1, y23)) :=
          (Metric.isCompact_of_isClosed_isBounded hclose hbd).of_isClosed_subset (isClosed_tsupport _)
            (closure_minimal (fun y23 hy => subset_tsupport _ hy) hclose)
        exact hsupp_dg.mul_left
      exact hcont.integrable_of_hasCompactSupport hsupp
    have hstep3 : (∫ y23 : ℝ × ℝ, Real.exp (dot3 a (y1, y23)) * partial3 g (y1, y23)) =
        -a.2.2 * ∫ y23 : ℝ × ℝ, Real.exp (dot3 a (y1, y23)) * g (y1, y23) := by
      rw [Measure.volume_eq_prod, integral_prod _ hslice_int_dg, integral_prod _ hslice_int_g,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y2 : ℝ => ?_)
      have hslice_sm : ContDiff ℝ 1 (fun s : ℝ => g (y1, y2, s)) :=
        (hg_sm.of_le (by simp)).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
      have hslice_supp : HasCompactSupport (fun s : ℝ => g (y1, y2, s)) := by
        have hclose : IsClosed ((fun s : ℝ => (y1, y2, s)) ⁻¹' tsupport g) :=
          (isClosed_tsupport g).preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        have hbd : Bornology.IsBounded ((fun s : ℝ => (y1, y2, s)) ⁻¹' tsupport g) := by
          obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : Vec3) |>.mp hg_supp.isBounded
          refine Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mpr ⟨C, fun s hs => ?_⟩
          have hmem := hC hs
          rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq] at hmem
          exact Metric.mem_closedBall.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmem)
        exact (Metric.isCompact_of_isClosed_isBounded hclose hbd).of_isClosed_subset (isClosed_tsupport _)
          (closure_minimal (fun s hs => subset_tsupport g hs) hclose)
      have hsplit_exp : ∀ s : ℝ, Real.exp (dot3 a (y1, y2, s)) =
          Real.exp (a.1 * y1 + a.2.1 * y2) * Real.exp (a.2.2 * s) := fun s => by
        unfold dot3; rw [← Real.exp_add]
      have hstep := sec4_ibp_exp_deriv_1d a.2.2 (fun s => g (y1, y2, s)) hslice_sm hslice_supp
      have hrew1 : (∫ s : ℝ, Real.exp (dot3 a (y1, y2, s)) * partial3 g (y1, y2, s)) =
          Real.exp (a.1 * y1 + a.2.1 * y2) *
            ∫ s : ℝ, Real.exp (a.2.2 * s) * deriv (fun t => g (y1, y2, t)) s := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        dsimp only; rw [hsplit_exp s]; unfold partial3 partial3_3; ring
      have hrew2 : (∫ s : ℝ, Real.exp (dot3 a (y1, y2, s)) * g (y1, y2, s)) =
          Real.exp (a.1 * y1 + a.2.1 * y2) * ∫ s : ℝ, Real.exp (a.2.2 * s) * g (y1, y2, s) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        dsimp only; rw [hsplit_exp s]; ring
      change (∫ s : ℝ, Real.exp (dot3 a (y1, y2, s)) * partial3 g (y1, y2, s)) =
          -a.2.2 * ∫ s : ℝ, Real.exp (dot3 a (y1, y2, s)) * g (y1, y2, s)
      rw [hrew1, hrew2, hstep]; ring
    exact hstep3
  -- Combine all three second-order IBPs!
  have hi11 := hint _ h11.1.continuous h11.2
  have hi22 := hint _ h22.1.continuous h22.2
  have hi33 := hint _ h33.1.continuous h33.2
  have hsum_eq : (∫ y : Vec3, Real.exp (dot3 a y) * lap3 f y) =
      (∫ y : Vec3, Real.exp (dot3 a y) * partial1 (partial1 f) y) +
      (∫ y : Vec3, Real.exp (dot3 a y) * partial2 (partial2 f) y) +
      (∫ y : Vec3, Real.exp (dot3 a y) * partial3 (partial3 f) y) := by
    have hrew : (fun y : Vec3 => Real.exp (dot3 a y) * lap3 f y) =
        fun y => (Real.exp (dot3 a y) * partial1 (partial1 f) y +
          Real.exp (dot3 a y) * partial2 (partial2 f) y) +
          Real.exp (dot3 a y) * partial3 (partial3 f) y := by
      ext y; unfold lap3; ring
    rw [hrew]
    have ha1 := integral_add hi11 hi22
    have ha2 := integral_add (hi11.add hi22) hi33
    dsimp only [Pi.add_apply] at ha2
    exact ha2.trans (by rw [ha1])
  rw [hsum_eq, hibp1 _ h1.1 h1.2, hibp1 _ hf_sm hf_supp,
      hibp2 _ h2.1 h2.2, hibp2 _ hf_sm hf_supp,
      hibp3 _ h3.1 h3.2, hibp3 _ hf_sm hf_supp]
  unfold normSq3 dot3; ring

/-- **Section 3 / Section 4 (Exact Laplace Transform of `ampKernel = (m² - Δ) Q(-Δ) b`):**
Preserves `ContDiff ℝ ∞` and `HasCompactSupport`, and satisfies
`∫ y, e^{a · y} ampKernel m D.toList b y = (m² - |a|²) Q(-|a|²) ∫ y, e^{a · y} b y`. -/
theorem sec4_laplace_ampKernel
    (m : ℝ) (D : Finset ℝ) (b : Vec3 → ℝ)
    (hb_sm : ContDiff ℝ ∞ b) (hb_supp : HasCompactSupport b) :
    ContDiff ℝ ∞ (ampKernel m D.toList b) ∧
    HasCompactSupport (ampKernel m D.toList b) ∧
    ∀ a : Vec3,
      (∫ y : Vec3, Real.exp (dot3 a y) * ampKernel m D.toList b y) =
        (m ^ 2 - normSq3 a) * filterPoly m D (-(normSq3 a)) *
          ∫ y : Vec3, Real.exp (dot3 a y) * b y := by
  have hlist : ∀ ls : List ℝ,
      ContDiff ℝ ∞ (filterOpList m ls b) ∧
      HasCompactSupport (filterOpList m ls b) ∧
      ∀ a : Vec3,
        (∫ y : Vec3, Real.exp (dot3 a y) * filterOpList m ls b y) =
          (ls.map fun l => (-(normSq3 a) + l ^ 2) / (l ^ 2 - m ^ 2)).prod *
            ∫ y : Vec3, Real.exp (dot3 a y) * b y := by
    intro ls
    induction ls with
    | nil =>
      refine ⟨hb_sm, hb_supp, fun a => by simp [filterOpList]⟩
    | cons l tl ih =>
      obtain ⟨hsm, hsupp, hlap⟩ := ih
      have hL := lap3_smooth_compact _ hsm hsupp
      have hstep_sm : ContDiff ℝ ∞ (filterStepOp m l (filterOpList m tl b)) := by
        unfold filterStepOp
        exact ((hL.1.neg).add (contDiff_const.mul hsm)).div_const (l ^ 2 - m ^ 2)
      have hstep_supp : HasCompactSupport (filterStepOp m l (filterOpList m tl b)) := by
        have hrew_op : filterStepOp m l (filterOpList m tl b) =
            fun x => (-(lap3 (filterOpList m tl b) x) + l ^ 2 * filterOpList m tl b x) * (l ^ 2 - m ^ 2)⁻¹ := by
          ext x; unfold filterStepOp; ring
        rw [hrew_op]
        exact ((hL.2.neg).add (hsupp.mul_left)).mul_right
      refine ⟨hstep_sm, hstep_supp, fun a => ?_⟩
      have hexp_cont : Continuous (fun y : Vec3 => Real.exp (dot3 a y)) := by
        unfold dot3
        exact Real.continuous_exp.comp (((continuous_const.mul continuous_fst).add
          (continuous_const.mul (continuous_fst.comp continuous_snd))).add
          (continuous_const.mul (continuous_snd.comp continuous_snd)))
      have hi1 : Integrable (fun y : Vec3 => Real.exp (dot3 a y) * lap3 (filterOpList m tl b) y) volume :=
        (hexp_cont.mul hL.1.continuous).integrable_of_hasCompactSupport hL.2.mul_left
      have hi2 : Integrable (fun y : Vec3 => Real.exp (dot3 a y) * filterOpList m tl b y) volume :=
        (hexp_cont.mul hsm.continuous).integrable_of_hasCompactSupport hsupp.mul_left
      have hrew : (fun y : Vec3 => Real.exp (dot3 a y) * filterStepOp m l (filterOpList m tl b) y) =
          fun y => (1 / (l ^ 2 - m ^ 2)) *
            (-(Real.exp (dot3 a y) * lap3 (filterOpList m tl b) y) +
              l ^ 2 * (Real.exp (dot3 a y) * filterOpList m tl b y)) := by
        ext y; unfold filterStepOp; ring
      change (∫ y : Vec3, Real.exp (dot3 a y) * filterStepOp m l (filterOpList m tl b) y) = _
      have ha1 := integral_add hi1.neg (hi2.const_mul (l ^ 2))
      dsimp only [Pi.neg_apply] at ha1
      rw [hrew, integral_const_mul, ha1, integral_neg, integral_const_mul,
        sec4_laplace_lap3 a _ hsm hsupp, hlap a]
      simp only [List.map_cons, List.prod_cons]
      ring
  obtain ⟨hQ_sm, hQ_supp, hQ_lap⟩ := hlist D.toList
  have hQL := lap3_smooth_compact _ hQ_sm hQ_supp
  refine ⟨(contDiff_const.mul hQ_sm).sub hQL.1, (hQ_supp.mul_left).sub hQL.2, fun a => ?_⟩
  have hexp_cont : Continuous (fun y : Vec3 => Real.exp (dot3 a y)) := by
    unfold dot3
    exact Real.continuous_exp.comp (((continuous_const.mul continuous_fst).add
      (continuous_const.mul (continuous_fst.comp continuous_snd))).add
      (continuous_const.mul (continuous_snd.comp continuous_snd)))
  have hiQ : Integrable (fun y : Vec3 => Real.exp (dot3 a y) * filterOpList m D.toList b y) volume :=
    (hexp_cont.mul hQ_sm.continuous).integrable_of_hasCompactSupport hQ_supp.mul_left
  have hiQL : Integrable (fun y : Vec3 => Real.exp (dot3 a y) * lap3 (filterOpList m D.toList b) y) volume :=
    (hexp_cont.mul hQL.1.continuous).integrable_of_hasCompactSupport hQL.2.mul_left
  have hrew : (fun y : Vec3 => Real.exp (dot3 a y) * ampKernel m D.toList b y) =
      fun y => m ^ 2 * (Real.exp (dot3 a y) * filterOpList m D.toList b y) -
        Real.exp (dot3 a y) * lap3 (filterOpList m D.toList b) y := by
    ext y; unfold ampKernel; ring
  have hprod_eq : (D.toList.map fun l => (-(normSq3 a) + l ^ 2) / (l ^ 2 - m ^ 2)).prod =
      filterPoly m D (-(normSq3 a)) := by
    unfold filterPoly
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hrew, integral_sub (hiQ.const_mul (m ^ 2)) hiQL, integral_const_mul,
    sec4_laplace_lap3 a _ hQ_sm hQ_supp, hQ_lap a, hprod_eq]
  ring

private def shiftVec9 (s₁ s₂ s₃ : Vec3) : (Vec3 × Vec3 × Vec3) ≃ᵐ (Vec3 × Vec3 × Vec3) :=
  let e := fun s : Vec3 => (MeasurableEquiv.addRight s.1).prodCongr
    ((MeasurableEquiv.addRight s.2.1).prodCongr (MeasurableEquiv.addRight s.2.2))
  (e s₁).prodCongr ((e s₂).prodCongr (e s₃))

private lemma measurePreserving_shiftVec9 (s₁ s₂ s₃ : Vec3) :
    MeasurePreserving (shiftVec9 s₁ s₂ s₃) volume volume := by
  have he : ∀ s : Vec3, MeasurePreserving
      ((MeasurableEquiv.addRight s.1).prodCongr
        ((MeasurableEquiv.addRight s.2.1).prodCongr (MeasurableEquiv.addRight s.2.2)))
      volume volume := fun s => by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasureTheory.measurePreserving_add_right volume s.1).prod
      ((MeasureTheory.measurePreserving_add_right volume s.2.1).prod
        (MeasureTheory.measurePreserving_add_right volume s.2.2))
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact (he s₁).prod ((he s₂).prod (he s₃))

/-- **Section 4 (4-Fold Difference-Space Convolution Factorization):**
For zero-sum weights `q 0 + q 1 + q 2 + q 3 = 0` (`q 3 = -(q 0 + q 1 + q 2)`), Fubini and
translation invariance factor the Laplace transform of `ampConv4 K D_dens` into
`(LqD q) * ∏ i : Fin 4, ∫ y, e^{q_i · y} K y`. -/
theorem sec4_amputation_convolution_factor
    (K : Vec3 → ℝ) (D_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (q : Fin 4 → Vec3)
    (hq_sum : add3 (add3 (q 0) (q 1)) (add3 (q 2) (q 3)) = (0, 0, 0))
    (hK_int : ∀ i : Fin 4, Integrable (fun y : Vec3 => Real.exp (dot3 (q i) y) * K y) volume)
    (hD_int : Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * D_dens u) volume) :
    (∫ u : Vec3 × Vec3 × Vec3,
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * ampConv4 K D_dens u) =
      (∫ u : Vec3 × Vec3 × Vec3,
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * D_dens u) *
      ∏ i : Fin 4, ∫ y : Vec3, Real.exp (dot3 (q i) y) * K y := by
  have hq_zero : ∀ w : Vec3, dot3 (q 0) w + dot3 (q 1) w + dot3 (q 2) w + dot3 (q 3) w = 0 := by
    intro w
    have h1 := congrArg Prod.fst hq_sum
    have h2 := congrArg (fun p => p.2.1) hq_sum
    have h3 := congrArg (fun p => p.2.2) hq_sum
    dsimp [add3] at h1 h2 h3
    unfold dot3
    linear_combination w.1 * h1 + w.2.1 * h2 + w.2.2 * h3
  -- Define the joint integrand `F (u, y)` and prove `Integrable F (volume.prod volume)` via the
  -- measure-preserving shear `(u, y) ↦ (u - (y₁ - y₄, y₂ - y₄, y₃ - y₄), y)`!
  let F : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) → ℝ := fun p =>
    Real.exp (dot3 (q 0) p.1.1 + dot3 (q 1) p.1.2.1 + dot3 (q 2) p.1.2.2) *
      (K p.2.1 * K p.2.2.1 * K p.2.2.2.1 * K p.2.2.2.2 *
        D_dens (sub3 p.1.1 (sub3 p.2.1 p.2.2.2.2),
                sub3 p.1.2.1 (sub3 p.2.2.1 p.2.2.2.2),
                sub3 p.1.2.2 (sub3 p.2.2.2.1 p.2.2.2.2)))
  let shear : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) →
      (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) := fun p =>
    ((sub3 p.1.1 (sub3 p.2.1 p.2.2.2.2),
      sub3 p.1.2.1 (sub3 p.2.2.1 p.2.2.2.2),
      sub3 p.1.2.2 (sub3 p.2.2.2.1 p.2.2.2.2)), p.2)
  have hshear_mp : MeasurePreserving shear volume volume := by
    have hmeas : Measurable shear := by
      have hsub : ∀ (f g : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) → Vec3),
          Measurable f → Measurable g → Measurable (fun p => sub3 (f p) (g p)) := fun f g hf hg => by
        unfold sub3
        exact (hf.fst.sub hg.fst).prodMk ((hf.snd.fst.sub hg.snd.fst).prodMk (hf.snd.snd.sub hg.snd.snd))
      exact (hsub _ _ measurable_fst.fst (hsub _ _ measurable_snd.fst measurable_snd.snd.snd.snd)).prodMk
        ((hsub _ _ measurable_fst.snd.fst (hsub _ _ measurable_snd.snd.fst measurable_snd.snd.snd.snd)).prodMk
          (hsub _ _ measurable_fst.snd.snd (hsub _ _ measurable_snd.snd.snd.fst measurable_snd.snd.snd.snd)))
        |>.prodMk measurable_snd
    refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hmeas hs, Measure.volume_eq_prod,
      Measure.prod_apply_symm (hs.preimage hmeas), Measure.prod_apply_symm hs]
    refine lintegral_congr fun y => ?_
    let s₁ := sub3 y.1 y.2.2.2; let s₂ := sub3 y.2.1 y.2.2.2; let s₃ := sub3 y.2.2.1 y.2.2.2
    have hslice : (fun u => (u, y)) ⁻¹' (shear ⁻¹' s) =
        (shiftVec9 (neg3 s₁) (neg3 s₂) (neg3 s₃)) ⁻¹' ((fun u => (u, y)) ⁻¹' s) := by
      ext ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩⟩
      have heq : (sub3 (a1, a2, a3) s₁, sub3 (b1, b2, b3) s₂, sub3 (c1, c2, c3) s₃) =
          shiftVec9 (neg3 s₁) (neg3 s₂) (neg3 s₃) ((a1, a2, a3), (b1, b2, b3), (c1, c2, c3)) := by
        simp only [shiftVec9, sub3, neg3, MeasurableEquiv.prodCongr, MeasurableEquiv.addRight,
          MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, Prod.map_apply,
          Equiv.coe_addRight, sub_eq_add_neg]
      change ((sub3 (a1, a2, a3) s₁, sub3 (b1, b2, b3) s₂, sub3 (c1, c2, c3) s₃), y) ∈ s ↔
        (shiftVec9 (neg3 s₁) (neg3 s₂) (neg3 s₃) ((a1, a2, a3), (b1, b2, b3), (c1, c2, c3)), y) ∈ s
      rw [heq]
    rw [hslice]
    have hsm : MeasurableSet ((fun u => (u, y)) ⁻¹' s) := hs.preimage (measurable_id.prodMk measurable_const)
    exact (measurePreserving_shiftVec9 (neg3 s₁) (neg3 s₂) (neg3 s₃)).measure_preimage hsm.nullMeasurableSet
  -- Product integrand `G_prod (v, y) = [e^{q₀·v₁ + q₁·v₂ + q₂·v₃} D_dens v] * [∏_i e^{q_i·y_i} K y_i]`
  let K4 : Vec3 × Vec3 × Vec3 × Vec3 → ℝ := fun y =>
    (Real.exp (dot3 (q 0) y.1) * K y.1) *
    ((Real.exp (dot3 (q 1) y.2.1) * K y.2.1) *
     ((Real.exp (dot3 (q 2) y.2.2.1) * K y.2.2.1) *
      (Real.exp (dot3 (q 3) y.2.2.2) * K y.2.2.2)))
  have hK4_int : Integrable K4 volume := by
    have h23 : Integrable (fun p : Vec3 × Vec3 =>
        (Real.exp (dot3 (q 2) p.1) * K p.1) * (Real.exp (dot3 (q 3) p.2) * K p.2)) volume := by
      rw [Measure.volume_eq_prod]; exact (hK_int 2).mul_prod (hK_int 3)
    have h123 : Integrable (fun p : Vec3 × Vec3 × Vec3 =>
        (Real.exp (dot3 (q 1) p.1) * K p.1) *
          ((Real.exp (dot3 (q 2) p.2.1) * K p.2.1) * (Real.exp (dot3 (q 3) p.2.2) * K p.2.2))) volume := by
      rw [Measure.volume_eq_prod]; exact (hK_int 1).mul_prod h23
    rw [Measure.volume_eq_prod]; exact (hK_int 0).mul_prod h123
  let G_prod : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) → ℝ := fun p =>
    (Real.exp (dot3 (q 0) p.1.1 + dot3 (q 1) p.1.2.1 + dot3 (q 2) p.1.2.2) * D_dens p.1) * K4 p.2
  have hG_int : Integrable G_prod volume := by
    rw [Measure.volume_eq_prod]; exact hD_int.mul_prod hK4_int
  have hF_eq : F = fun p => G_prod (shear p) := by
    ext ⟨u, y⟩
    dsimp only [F, G_prod, shear, K4]
    have hexp_shift :
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) =
        Real.exp (dot3 (q 0) (sub3 u.1 (sub3 y.1 y.2.2.2)) +
          dot3 (q 1) (sub3 u.2.1 (sub3 y.2.1 y.2.2.2)) +
          dot3 (q 2) (sub3 u.2.2 (sub3 y.2.2.1 y.2.2.2))) *
        (Real.exp (dot3 (q 0) y.1) * Real.exp (dot3 (q 1) y.2.1) *
          Real.exp (dot3 (q 2) y.2.2.1) * Real.exp (dot3 (q 3) y.2.2.2)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have h0 : dot3 (q 0) (sub3 u.1 (sub3 y.1 y.2.2.2)) =
          dot3 (q 0) u.1 - dot3 (q 0) y.1 + dot3 (q 0) y.2.2.2 := by unfold dot3 sub3; ring
      have h1 : dot3 (q 1) (sub3 u.2.1 (sub3 y.2.1 y.2.2.2)) =
          dot3 (q 1) u.2.1 - dot3 (q 1) y.2.1 + dot3 (q 1) y.2.2.2 := by unfold dot3 sub3; ring
      have h2 : dot3 (q 2) (sub3 u.2.2 (sub3 y.2.2.1 y.2.2.2)) =
          dot3 (q 2) u.2.2 - dot3 (q 2) y.2.2.1 + dot3 (q 2) y.2.2.2 := by unfold dot3 sub3; ring
      linarith [hq_zero y.2.2.2]
    rw [hexp_shift]; ring
  have hF_int : Integrable F volume := by
    rw [hF_eq]; exact hshear_mp.integrable_comp_of_integrable hG_int
  -- Swap integrals via Fubini and evaluate each shifted inner `u`-integral!
  have hlhs_fub :
      (∫ u : Vec3 × Vec3 × Vec3,
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * ampConv4 K D_dens u) =
      ∫ y : Vec3 × Vec3 × Vec3 × Vec3, ∫ u : Vec3 × Vec3 × Vec3, F (u, y) := by
    have hpull : ∀ u : Vec3 × Vec3 × Vec3,
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * ampConv4 K D_dens u =
        ∫ y : Vec3 × Vec3 × Vec3 × Vec3, F (u, y) := fun u => by
      unfold ampConv4; exact (integral_const_mul _ _).symm
    simp_rw [hpull]
    rw [Measure.volume_eq_prod] at hF_int
    exact integral_integral_swap hF_int
  rw [hlhs_fub]
  have hinner : ∀ y : Vec3 × Vec3 × Vec3 × Vec3,
      (∫ u : Vec3 × Vec3 × Vec3, F (u, y)) =
      (∫ v : Vec3 × Vec3 × Vec3,
        Real.exp (dot3 (q 0) v.1 + dot3 (q 1) v.2.1 + dot3 (q 2) v.2.2) * D_dens v) * K4 y := by
    intro y
    let s₁ := sub3 y.1 y.2.2.2; let s₂ := sub3 y.2.1 y.2.2.2; let s₃ := sub3 y.2.2.1 y.2.2.2
    let g_y : Vec3 × Vec3 × Vec3 → ℝ := fun v =>
      (Real.exp (dot3 (q 0) v.1 + dot3 (q 1) v.2.1 + dot3 (q 2) v.2.2) * D_dens v) * K4 y
    have hrew : (fun u : Vec3 × Vec3 × Vec3 => F (u, y)) =
        fun u => g_y (shiftVec9 (neg3 s₁) (neg3 s₂) (neg3 s₃) u) := by
      ext u
      have h1 := congrFun hF_eq (u, y)
      dsimp only [G_prod, shear, g_y] at h1 ⊢
      rw [h1]
      have hsh : shiftVec9 (neg3 s₁) (neg3 s₂) (neg3 s₃) u =
          (sub3 u.1 s₁, sub3 u.2.1 s₂, sub3 u.2.2 s₃) := by
        rcases u with ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩⟩
        simp only [shiftVec9, sub3, neg3, MeasurableEquiv.prodCongr, MeasurableEquiv.addRight,
          MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, Prod.map_apply,
          Equiv.coe_addRight, sub_eq_add_neg]
      rw [hsh]
    rw [hrew, (measurePreserving_shiftVec9 (neg3 s₁) (neg3 s₂) (neg3 s₃)).integral_comp
      (shiftVec9 (neg3 s₁) (neg3 s₂) (neg3 s₃)).measurableEmbedding g_y]
    exact integral_mul_const _ _
  simp_rw [hinner]
  rw [integral_const_mul]
  congr 1
  -- Evaluate `∫ y, K4 y = ∏ i : Fin 4, ∫ y, exp(q_i · y) * K y`
  dsimp only [K4]
  rw [Fin.prod_univ_four]
  have h23 : (∫ p : Vec3 × Vec3, (Real.exp (dot3 (q 2) p.1) * K p.1) * (Real.exp (dot3 (q 3) p.2) * K p.2)) =
      (∫ y, Real.exp (dot3 (q 2) y) * K y) * (∫ y, Real.exp (dot3 (q 3) y) * K y) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod_mul (fun y => Real.exp (dot3 (q 2) y) * K y) (fun y => Real.exp (dot3 (q 3) y) * K y)
  have h123 : (∫ p : Vec3 × Vec3 × Vec3,
      (Real.exp (dot3 (q 1) p.1) * K p.1) *
        ((Real.exp (dot3 (q 2) p.2.1) * K p.2.1) * (Real.exp (dot3 (q 3) p.2.2) * K p.2.2))) =
      (∫ y, Real.exp (dot3 (q 1) y) * K y) *
        ((∫ y, Real.exp (dot3 (q 2) y) * K y) * (∫ y, Real.exp (dot3 (q 3) y) * K y)) := by
    rw [Measure.volume_eq_prod]
    rw [integral_prod_mul (fun y => Real.exp (dot3 (q 1) y) * K y)
      (fun p : Vec3 × Vec3 => (Real.exp (dot3 (q 2) p.1) * K p.1) * (Real.exp (dot3 (q 3) p.2) * K p.2))]
    rw [h23]
  have h0123 : (∫ p : Vec3 × Vec3 × Vec3 × Vec3,
      (Real.exp (dot3 (q 0) p.1) * K p.1) *
        ((Real.exp (dot3 (q 1) p.2.1) * K p.2.1) *
          ((Real.exp (dot3 (q 2) p.2.2.1) * K p.2.2.1) * (Real.exp (dot3 (q 3) p.2.2.2) * K p.2.2.2)))) =
      (∫ y, Real.exp (dot3 (q 0) y) * K y) *
        ((∫ y, Real.exp (dot3 (q 1) y) * K y) *
          ((∫ y, Real.exp (dot3 (q 2) y) * K y) * (∫ y, Real.exp (dot3 (q 3) y) * K y))) := by
    rw [Measure.volume_eq_prod]
    rw [integral_prod_mul (fun y => Real.exp (dot3 (q 0) y) * K y)
      (fun p : Vec3 × Vec3 × Vec3 => (Real.exp (dot3 (q 1) p.1) * K p.1) *
        ((Real.exp (dot3 (q 2) p.2.1) * K p.2.1) * (Real.exp (dot3 (q 3) p.2.2) * K p.2.2)))]
    rw [h123]
  rw [h0123]; ring

/-- **Section 4 (The Amputation Identity from the Smooth Compact Bump `b`):**
Combining `sec4_amputation_convolution_factor` and `sec4_laplace_ampKernel` at the subthreshold
scaled momenta `rq i = smul3 r (subthresholdMomenta m z e i)` directly yields Eq. (3.1). -/
theorem sec4_amputation_id_from_bump
    (m : ℝ) (hm : 0 < m) (D_masses : Finset ℝ)
    (b : Vec3 → ℝ) (hb_sm : ContDiff ℝ ∞ b) (hb_supp : HasCompactSupport b)
    (D_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (z : ℝ) (e : Vec2) (hz0 : 0 < z) (hz2m : z < 2 * m) (he : onUnitCircle e)
    (r : ℝ) (_hr0 : 0 < r) (_hr1 : r < 1)
    (hD_int : let rq := fun i => smul3 r (subthresholdMomenta m z e i)
      Integrable (fun u : Vec3 × Vec3 × Vec3 =>
        Real.exp (dot3 (rq 0) u.1 + dot3 (rq 1) u.2.1 + dot3 (rq 2) u.2.2) * D_dens u) volume) :
    let rq := fun i => smul3 r (subthresholdMomenta m z e i)
    let K := ampKernel m D_masses.toList b
    let bHat : Vec3 → ℝ := fun a => ∫ y : Vec3, Real.exp (dot3 a y) * b y
    (∫ u : Vec3 × Vec3 × Vec3,
      Real.exp (dot3 (rq 0) u.1 + dot3 (rq 1) u.2.1 + dot3 (rq 2) u.2.2) * ampConv4 K D_dens u) =
    (∫ u : Vec3 × Vec3 × Vec3,
      Real.exp (dot3 (rq 0) u.1 + dot3 (rq 1) u.2.1 + dot3 (rq 2) u.2.2) * D_dens u) *
      ∏ i : Fin 4,
        ((m ^ 2 - r ^ 2 * m ^ 2) * filterPoly m D_masses (-(r ^ 2 * m ^ 2)) * bHat (rq i)) := by
  intro rq K bHat
  obtain ⟨hK_sm, hK_supp, hK_lap⟩ := sec4_laplace_ampKernel m D_masses b hb_sm hb_supp
  have hK_int : ∀ i : Fin 4, Integrable (fun y : Vec3 => Real.exp (dot3 (rq i) y) * K y) volume := by
    intro i
    have hexp_cont : Continuous (fun y : Vec3 => Real.exp (dot3 (rq i) y)) := by
      unfold dot3
      exact Real.continuous_exp.comp (((continuous_const.mul continuous_fst).add
        (continuous_const.mul (continuous_fst.comp continuous_snd))).add
        (continuous_const.mul (continuous_snd.comp continuous_snd)))
    exact (hexp_cont.mul hK_sm.continuous).integrable_of_hasCompactSupport hK_supp.mul_left
  have hq_sum : add3 (add3 (rq 0) (rq 1)) (add3 (rq 2) (rq 3)) = (0, 0, 0) := by
    simp only [rq, subthresholdMomenta, smul3, add3]; ext <;> ring
  rw [sec4_amputation_convolution_factor K D_dens rq hq_sum hK_int hD_int]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hK_lap (rq i)]
  have hnorm_sq : normSq3 (rq i) = r ^ 2 * m ^ 2 := by
    have hrad : 0 ≤ m ^ 2 - z ^ 2 / 4 := by nlinarith
    have hksq : subthresholdKappa m z ^ 2 = m ^ 2 - z ^ 2 / 4 := Real.sq_sqrt hrad
    have he1 : e.1 * e.1 + e.2 * e.2 = 1 := he
    fin_cases i <;>
      (simp only [rq, subthresholdMomenta, smul3, normSq3, dot3]
       linear_combination r ^ 2 * hksq + r ^ 2 * subthresholdKappa m z ^ 2 * he1)
  rw [hnorm_sq]

end

end IsingNontrivialScattering.Proofs
