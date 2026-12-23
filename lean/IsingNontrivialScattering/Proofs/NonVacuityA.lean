-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec3Margin
import IsingNontrivialScattering.Proofs.Sec3SourceDecay
import IsingNontrivialScattering.Proofs.Sec3PairCoordsChange
import IsingNontrivialScattering.Proofs.Sec4AmputationAndLattice
import IsingNontrivialScattering.Proofs.Sec4FourCurrent
import IsingNontrivialScattering.Proofs.Sec4Integrals
import IsingNontrivialScattering.Proofs.Sec4WeakMajorantAndQuadric
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators ContDiff Classical
open Filter Topology MeasureTheory Set

private lemma projGaps_sum_le_fourDiam (e : Vec3) (he : normSq3 e = 1) (x : Fin 4 → Vec3) :
    let g := projGaps e x
    g.1 + g.2.1 + g.2.2 ≤ fourDiam x := by
  have hcs : ∀ a b : Vec3, dot3 e a - dot3 e b ≤ dist3 a b := by
    intro a b
    have hsub : dot3 e a - dot3 e b = dot3 e (sub3 a b) := by unfold dot3 sub3; ring
    rw [hsub]
    have hsq : (dot3 e (sub3 a b)) ^ 2 ≤ normSq3 e * normSq3 (sub3 a b) := by
      unfold normSq3 dot3
      nlinarith [sq_nonneg (e.1 * (sub3 a b).2.1 - e.2.1 * (sub3 a b).1),
        sq_nonneg (e.1 * (sub3 a b).2.2 - e.2.2 * (sub3 a b).1),
        sq_nonneg (e.2.1 * (sub3 a b).2.2 - e.2.2 * (sub3 a b).2.1)]
    rw [he, one_mul] at hsq
    unfold dist3 norm3
    exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
  have hd : ∀ i j : Fin 4, dist3 (x i) (x j) ≤ fourDiam x := by
    intro i j
    have hsym : ∀ a b : Vec3, dist3 a b = dist3 b a := fun a b => by
      unfold dist3 norm3 normSq3 dot3 sub3; congr 1; ring
    have hself : ∀ a : Vec3, dist3 a a = 0 := fun a => by
      unfold dist3 norm3 normSq3 dot3 sub3; simp
    have hd_nn : 0 ≤ fourDiam x := by
      unfold fourDiam
      exact le_trans (Real.sqrt_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hself, hd_nn] <;>
      unfold fourDiam <;>
      first
      | exact le_trans (le_max_left _ _) (le_max_left _ _)
      | exact le_trans (le_max_right _ _) (le_max_left _ _)
      | exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      | exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      | exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      | exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      | (rw [hsym]; exact le_trans (le_max_left _ _) (le_max_left _ _))
      | (rw [hsym]; exact le_trans (le_max_right _ _) (le_max_left _ _))
      | (rw [hsym]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      | (rw [hsym]; exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      | (rw [hsym]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      | (rw [hsym]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  dsimp only [projGaps, sort4]
  have hsum :
      (min (max (min (dot3 e (x 0)) (dot3 e (x 1))) (min (dot3 e (x 2)) (dot3 e (x 3))))
           (min (max (dot3 e (x 0)) (dot3 e (x 1))) (max (dot3 e (x 2)) (dot3 e (x 3)))) -
       min (min (dot3 e (x 0)) (dot3 e (x 1))) (min (dot3 e (x 2)) (dot3 e (x 3)))) +
      (max (max (min (dot3 e (x 0)) (dot3 e (x 1))) (min (dot3 e (x 2)) (dot3 e (x 3))))
           (min (max (dot3 e (x 0)) (dot3 e (x 1))) (max (dot3 e (x 2)) (dot3 e (x 3)))) -
       min (max (min (dot3 e (x 0)) (dot3 e (x 1))) (min (dot3 e (x 2)) (dot3 e (x 3))))
           (min (max (dot3 e (x 0)) (dot3 e (x 1))) (max (dot3 e (x 2)) (dot3 e (x 3))))) +
      (max (max (dot3 e (x 0)) (dot3 e (x 1))) (max (dot3 e (x 2)) (dot3 e (x 3))) -
       max (max (min (dot3 e (x 0)) (dot3 e (x 1))) (min (dot3 e (x 2)) (dot3 e (x 3))))
           (min (max (dot3 e (x 0)) (dot3 e (x 1))) (max (dot3 e (x 2)) (dot3 e (x 3))))) =
      max (max (dot3 e (x 0)) (dot3 e (x 1))) (max (dot3 e (x 2)) (dot3 e (x 3))) -
      min (min (dot3 e (x 0)) (dot3 e (x 1))) (min (dot3 e (x 2)) (dot3 e (x 3))) := by ring
  rw [hsum]
  have hbound : ∀ i j : Fin 4, dot3 e (x i) - dot3 e (x j) ≤ fourDiam x := fun i j =>
    le_trans (hcs (x i) (x j)) (hd i j)
  have h01 := hbound 0 1; have h02 := hbound 0 2; have h03 := hbound 0 3
  have h10 := hbound 1 0; have h12 := hbound 1 2; have h13 := hbound 1 3
  have h20 := hbound 2 0; have h21 := hbound 2 1; have h23 := hbound 2 3
  have h30 := hbound 3 0; have h31 := hbound 3 1; have h32 := hbound 3 2
  have h00 := hbound 0 0; have h11 := hbound 1 1; have h22 := hbound 2 2; have h33 := hbound 3 3
  rw [sub_le_comm]
  simp only [le_min_iff, sub_le_iff_le_add, max_le_iff]
  refine ⟨⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
           ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩,
          ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
           ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩⟩

private lemma projGaps_nonneg_nw (e : Vec3) (x : Fin 4 → Vec3) :
    let g := projGaps e x
    0 ≤ g.1 ∧ 0 ≤ g.2.1 ∧ 0 ≤ g.2.2 := by
  dsimp only [projGaps, sort4]
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_nonneg]; exact le_min (le_trans (min_le_left _ _) (le_max_left _ _))
      (le_min (le_trans (min_le_left _ _) (min_le_max)) (le_trans (min_le_right _ _) (min_le_max)))
  · rw [sub_nonneg]; exact min_le_max
  · rw [sub_nonneg]; exact max_le
      (max_le (le_trans min_le_max (le_max_left _ _)) (le_trans min_le_max (le_max_right _ _)))
      (le_trans (min_le_left _ _) (le_max_left _ _))

/-- Bounded even 3D Yukawa difference `Gw0(x) = Y₁(x) - Y₄(x)` (`3/(4π)` at `0`; smooth off `0`). -/
private noncomputable def Gw0 (x : Vec3) : ℝ :=
  if norm3 x = 0 then 3 / (4 * Real.pi) else yukawaKernel 1 x - yukawaKernel 4 x

/-- Bounded even two-point witness `Gw(x) = Gw0(x) + 10000 * exp(-10 * |x|)` satisfying Zenodo 25438636
Yukawa asymptotics at infinity, local `L¹`/`L²` on `{|x| ≤ 1}`, global Harnack on `|h| ≤ 1/10`,
and exact continuum weighted Eq. (4.4) with `Dw`. -/
private noncomputable def Gw (x : Vec3) : ℝ :=
  Gw0 x + 10000 * Real.exp (-10 * norm3 x)


/-- Non-degenerate 4-leg star four-point cumulant `D_w(u) = ∫_w G_w(u₁-w) G_w(u₂-w) G_w(u₃-w) G_w(-w) dw`. -/
private noncomputable def Dw (u : Vec3 × Vec3 × Vec3) : ℝ :=
  ∫ w : Vec3, Gw (sub3 u.1 w) * Gw (sub3 u.2.1 w) * Gw (sub3 u.2.2 w) * Gw (neg3 w)


/-- Laplace transform `LGw(a) = ∫ e^{a · x} Gw(x) dx`. -/
private noncomputable def LGw (a : Vec3) : ℝ :=
  ∫ x : Vec3, Real.exp (dot3 a x) * Gw x


private lemma norm3_measurable_nw : Measurable (fun x : Vec3 => norm3 x) := by
  unfold norm3 normSq3 dot3; fun_prop

private lemma yukawa_diff_bounds (m₁ m₂ : ℝ) (hm_ge : 1 ≤ m₂ - m₁) (x : Vec3) :
    0 ≤ yukawaKernel m₁ x - yukawaKernel m₂ x ∧
    yukawaKernel m₁ x - yukawaKernel m₂ x ≤
      ((m₂ - m₁) / (2 * Real.pi)) * Real.exp (-m₁ * norm3 x) / (1 + norm3 x) := by
  have hm : m₁ < m₂ := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold yukawaKernel
  set r : ℝ := norm3 x
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hr with hr0 | hr_pos
  · rw [← hr0]; simp; positivity
  · have h4π : 0 < 4 * Real.pi * r := by positivity
    have hdiff : Real.exp (-m₁ * r) / (4 * Real.pi * r) - Real.exp (-m₂ * r) / (4 * Real.pi * r) =
        Real.exp (-m₁ * r) * (1 - Real.exp (-(m₂ - m₁) * r)) / (4 * Real.pi * r) := by
      have hexp : Real.exp (-m₁ * r) * Real.exp (-(m₂ - m₁) * r) = Real.exp (-m₂ * r) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← sub_div, mul_sub, mul_one, hexp]
    rw [hdiff]
    have h1sub_nn : 0 ≤ 1 - Real.exp (-(m₂ - m₁) * r) := by
      have : Real.exp (-(m₂ - m₁) * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    refine ⟨div_nonneg (mul_nonneg (Real.exp_pos _).le h1sub_nn) h4π.le, ?_⟩
    have h1sub_le_lin : 1 - Real.exp (-(m₂ - m₁) * r) ≤ (m₂ - m₁) * r := by
      have := Real.add_one_le_exp (-(m₂ - m₁) * r); linarith
    have h1sub_le_one : 1 - Real.exp (-(m₂ - m₁) * r) ≤ 1 := by linarith [Real.exp_pos (-(m₂ - m₁) * r)]
    have h1sub_le : (1 - Real.exp (-(m₂ - m₁) * r)) / r ≤ 2 * (m₂ - m₁) / (1 + r) := by
      rw [div_le_div_iff₀ hr_pos (by linarith)]
      by_cases h1 : r ≤ 1
      · calc (1 - Real.exp (-(m₂ - m₁) * r)) * (1 + r)
            ≤ ((m₂ - m₁) * r) * (1 + 1) := mul_le_mul h1sub_le_lin (by linarith) (by linarith) (by nlinarith)
          _ = 2 * (m₂ - m₁) * r := by ring
      · push Not at h1
        calc (1 - Real.exp (-(m₂ - m₁) * r)) * (1 + r)
            ≤ 1 * (2 * r) := mul_le_mul h1sub_le_one (by linarith) (by linarith) zero_le_one
          _ ≤ 2 * (m₂ - m₁) * r := by nlinarith
    have hrew : Real.exp (-m₁ * r) * (1 - Real.exp (-(m₂ - m₁) * r)) / (4 * Real.pi * r) =
        (Real.exp (-m₁ * r) / (4 * Real.pi)) * ((1 - Real.exp (-(m₂ - m₁) * r)) / r) := by ring
    rw [hrew]
    calc (Real.exp (-m₁ * r) / (4 * Real.pi)) * ((1 - Real.exp (-(m₂ - m₁) * r)) / r)
        ≤ (Real.exp (-m₁ * r) / (4 * Real.pi)) * (2 * (m₂ - m₁) / (1 + r)) :=
          mul_le_mul_of_nonneg_left h1sub_le (by positivity)
      _ = ((m₂ - m₁) / (2 * Real.pi)) * Real.exp (-m₁ * r) / (1 + r) := by ring

private lemma Gw0_bounds (x : Vec3) :
    (1 / (4 * Real.pi)) * Real.exp (-norm3 x) / (1 + norm3 x) ≤ Gw0 x ∧
    Gw0 x ≤ (3 / (2 * Real.pi)) * Real.exp (-norm3 x) / (1 + norm3 x) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold Gw0
  set r : ℝ := norm3 x
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte, neg_zero, Real.exp_zero, add_zero, mul_one, div_one]
    exact ⟨by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith,
           by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith⟩
  · simp only [hr0, ↓reduceIte]
    have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hup := (yukawa_diff_bounds 1 4 (by norm_num) x).2
    have h41 : (4 - 1 : ℝ) = 3 := by norm_num
    rw [h41, neg_one_mul] at hup
    refine ⟨?_, hup⟩
    unfold yukawaKernel
    change (1 / (4 * Real.pi)) * Real.exp (-r) / (1 + r) ≤
      Real.exp (-1 * r) / (4 * Real.pi * r) - Real.exp (-4 * r) / (4 * Real.pi * r)
    have hdiff : Real.exp (-1 * r) / (4 * Real.pi * r) - Real.exp (-4 * r) / (4 * Real.pi * r) =
        Real.exp (-r) * (1 - Real.exp (-3 * r)) / (4 * Real.pi * r) := by
      have hexp : Real.exp (-r) * Real.exp (-3 * r) = Real.exp (-4 * r) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [neg_one_mul, ← sub_div, mul_sub, mul_one, hexp]
    rw [hdiff]
    have h1sub : r / (1 + r) ≤ 1 - Real.exp (-3 * r) := by
      have hexp : 1 + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
      have hinv : Real.exp (-r) ≤ (1 + r)⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by linarith) hexp
      have h3 : Real.exp (-3 * r) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by linarith)
      have hsub : 1 - (1 + r)⁻¹ = r / (1 + r) := by field_simp [show (1 : ℝ) + r ≠ 0 by linarith]; ring
      linarith
    have hmul : Real.exp (-r) * (r / (1 + r)) ≤ Real.exp (-r) * (1 - Real.exp (-3 * r)) :=
      mul_le_mul_of_nonneg_left h1sub (Real.exp_pos _).le
    calc (1 / (4 * Real.pi)) * Real.exp (-r) / (1 + r)
        = Real.exp (-r) * (r / (1 + r)) / (4 * Real.pi * r) := by
          field_simp [ne_of_gt hr_pos, ne_of_gt hpi, show (1 : ℝ) + r ≠ 0 by linarith]
      _ ≤ Real.exp (-r) * (1 - Real.exp (-3 * r)) / (4 * Real.pi * r) :=
          div_le_div_of_nonneg_right hmul (by positivity)

private lemma Gw_bounds (x : Vec3) :
    (1 / (4 * Real.pi)) * Real.exp (-norm3 x) / (1 + norm3 x) ≤ Gw x ∧
    Gw x ≤ 10001 * Real.exp (-norm3 x) / (1 + norm3 x) := by
  have h0 := Gw0_bounds x
  have hr : 0 ≤ norm3 x := Real.sqrt_nonneg _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hb_nn : 0 ≤ 10000 * Real.exp (-10 * norm3 x) := by positivity
  refine ⟨by unfold Gw; linarith [h0.1], ?_⟩
  have h2pi : (3 / (2 * Real.pi)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.two_le_pi]
  have h0_le : Gw0 x ≤ Real.exp (-norm3 x) / (1 + norm3 x) := by
    calc Gw0 x ≤ (3 / (2 * Real.pi)) * Real.exp (-norm3 x) / (1 + norm3 x) := h0.2
      _ ≤ 1 * Real.exp (-norm3 x) / (1 + norm3 x) := by gcongr
      _ = Real.exp (-norm3 x) / (1 + norm3 x) := by ring
  have hexp9 : Real.exp (-10 * norm3 x) ≤ Real.exp (-norm3 x) / (1 + norm3 x) := by
    rw [le_div_iff₀ (by linarith)]
    have hsplit : Real.exp (-10 * norm3 x) = Real.exp (-norm3 x) * Real.exp (-(9 * norm3 x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h9 : 1 + norm3 x ≤ Real.exp (9 * norm3 x) := by
      linarith [Real.add_one_le_exp (9 * norm3 x)]
    have h9' : Real.exp (-(9 * norm3 x)) * (1 + norm3 x) ≤ 1 := by
      rw [Real.exp_neg]
      calc (Real.exp (9 * norm3 x))⁻¹ * (1 + norm3 x)
          ≤ (Real.exp (9 * norm3 x))⁻¹ * Real.exp (9 * norm3 x) :=
            mul_le_mul_of_nonneg_left h9 (by positivity)
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
    rw [hsplit]
    calc Real.exp (-norm3 x) * Real.exp (-(9 * norm3 x)) * (1 + norm3 x)
        = Real.exp (-norm3 x) * (Real.exp (-(9 * norm3 x)) * (1 + norm3 x)) := by ring
      _ ≤ Real.exp (-norm3 x) * 1 := mul_le_mul_of_nonneg_left h9' (Real.exp_pos _).le
      _ = Real.exp (-norm3 x) := mul_one _
  have hsum : Real.exp (-norm3 x) / (1 + norm3 x) + 10000 * (Real.exp (-norm3 x) / (1 + norm3 x)) =
      10001 * Real.exp (-norm3 x) / (1 + norm3 x) := by ring
  unfold Gw; linarith

private lemma Gw_nonneg (x : Vec3) : 0 ≤ Gw x :=
  le_trans (by have : 0 ≤ norm3 x := Real.sqrt_nonneg _; positivity [Real.pi_pos]) (Gw_bounds x).1

private lemma Gw_le_const (x : Vec3) : Gw x ≤ 10001 := by
  have hnx : 0 ≤ norm3 x := Real.sqrt_nonneg _
  have he : Real.exp (-norm3 x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc Gw x ≤ 10001 * Real.exp (-norm3 x) / (1 + norm3 x) := (Gw_bounds x).2
    _ ≤ 10001 * 1 / 1 := div_le_div₀ (by positivity) (by linarith) zero_lt_one (by linarith)
    _ = 10001 := by ring

private lemma norm3_neg3_nw (x : Vec3) : norm3 (neg3 x) = norm3 x := by
  unfold norm3 normSq3 dot3 neg3; congr 1; ring

private lemma Gw_even (x : Vec3) : Gw (neg3 x) = Gw x := by
  unfold Gw Gw0 yukawaKernel; simp only [norm3_neg3_nw]

private lemma Gw_measurable : Measurable Gw := by
  have hGw0 : Measurable Gw0 := by
    unfold Gw0 yukawaKernel
    exact Measurable.ite (measurableSet_eq_fun norm3_measurable_nw measurable_const) measurable_const
      ((Measurable.div (Real.continuous_exp.measurable.comp
        (measurable_const.mul norm3_measurable_nw)) (measurable_const.mul norm3_measurable_nw)).sub
       (Measurable.div (Real.continuous_exp.measurable.comp
        (measurable_const.mul norm3_measurable_nw)) (measurable_const.mul norm3_measurable_nw)))
  exact hGw0.add (measurable_const.mul (Real.continuous_exp.measurable.comp
    (measurable_const.mul norm3_measurable_nw)))


private lemma integrable_inv_one_add_norm3_pow4 :
    Integrable (fun w : Vec3 => ((1 + norm3 w)⁻¹) ^ 4) volume := by
  have h1d : Integrable (fun t : ℝ => (1 / 3 + t ^ 2) ^ (-(2 / 3 : ℝ))) volume := by
    have hcont : Continuous (fun t : ℝ => (1 / 3 + t ^ 2) ^ (-(2 / 3 : ℝ))) := by
      refine Continuous.rpow (by fun_prop) continuous_const (fun t => Or.inl (by positivity))
    have hIcc : IntegrableOn (fun t : ℝ => (1 / 3 + t ^ 2) ^ (-(2 / 3 : ℝ))) (Icc (-1) 1) :=
      hcont.continuousOn.integrableOn_compact isCompact_Icc
    have hIoi : IntegrableOn (fun t : ℝ => (1 / 3 + t ^ 2) ^ (-(2 / 3 : ℝ))) (Ioi 1) := by
      have hpow : IntegrableOn (fun t : ℝ => t ^ (-(4 / 3 : ℝ))) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
      refine hpow.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      calc (1 / 3 + t ^ 2) ^ (-(2 / 3 : ℝ))
          ≤ (t ^ 2) ^ (-(2 / 3 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht_pos) (by linarith) (by norm_num)
        _ = t ^ (-(4 / 3 : ℝ)) := by
            rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]; norm_num
    have hIio : IntegrableOn (fun t : ℝ => (1 / 3 + t ^ 2) ^ (-(2 / 3 : ℝ))) (Iio (-1)) := by
      have h1 : Integrable (fun t : ℝ => (Ioi (1 : ℝ)).indicator (fun s => (1 / 3 + s ^ 2) ^ (-(2 / 3 : ℝ))) (-t)) volume :=
        ((integrable_indicator_iff measurableSet_Ioi).mpr hIoi).comp_neg
      rw [← integrable_indicator_iff measurableSet_Iio]
      refine h1.congr (ae_of_all _ fun t => ?_)
      dsimp only
      by_cases ht : t ∈ Iio (-1 : ℝ)
      · have ht' : -t ∈ Ioi (1 : ℝ) := by simp only [mem_Iio, mem_Ioi] at *; linarith
        rw [indicator_of_mem ht, indicator_of_mem ht', neg_sq]
      · have ht' : -t ∉ Ioi (1 : ℝ) := fun h => ht (by simp only [mem_Iio, mem_Ioi] at *; linarith)
        rw [indicator_of_notMem ht, indicator_of_notMem ht']
    have huniv : (univ : Set ℝ) = Iio (-1) ∪ (Icc (-1) 1 ∪ Ioi 1) := by
      ext t; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
      rcases lt_or_ge t (-1) with h1 | h1
      · exact Or.inl h1
      · rcases le_or_gt t 1 with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h2)
    rw [← integrableOn_univ, huniv]
    exact hIio.union (hIcc.union hIoi)
  have h2d : Integrable (fun p : ℝ × ℝ =>
      (1 / 3 + p.1 ^ 2) ^ (-(2 / 3 : ℝ)) * (1 / 3 + p.2 ^ 2) ^ (-(2 / 3 : ℝ))) volume := by
    rw [Measure.volume_eq_prod]; exact h1d.mul_prod h1d
  have h3d : Integrable (fun w : Vec3 =>
      (1 / 3 + w.1 ^ 2) ^ (-(2 / 3 : ℝ)) *
      ((1 / 3 + w.2.1 ^ 2) ^ (-(2 / 3 : ℝ)) * (1 / 3 + w.2.2 ^ 2) ^ (-(2 / 3 : ℝ)))) volume := by
    rw [Measure.volume_eq_prod]; exact h1d.mul_prod h2d
  refine (h3d.const_mul (1 / 9 : ℝ)).mono'
    ((Continuous.inv₀ (by unfold norm3 normSq3 dot3; fun_prop)
      (fun w => by
        have hnn : 0 ≤ Real.sqrt (normSq3 w) := Real.sqrt_nonneg _
        unfold norm3; linarith)).pow 4).aestronglyMeasurable ?_
  refine ae_of_all _ fun w => ?_
  have hnw_nn : 0 ≤ norm3 w := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (by positivity)]
  set a : ℝ := 1 / 3 + w.1 ^ 2
  set b : ℝ := 1 / 3 + w.2.1 ^ 2
  set c : ℝ := 1 / 3 + w.2.2 ^ 2
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hc : 0 < c := by positivity
  have habc_sum : a + b + c = 1 + normSq3 w := by unfold a b c normSq3 dot3; ring
  have hamgm : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
    have h1 : 0 ≤ (a - b) ^ 2 * (a + b) + (b - c) ^ 2 * (b + c) + (c - a) ^ 2 * (c + a) := by positivity
    have h2 : 0 ≤ a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2 := by positivity
    nlinarith
  have hrpow_amgm : (a * b * c) ^ (2 / 3 : ℝ) ≤ ((a + b + c) ^ 2) / 9 := by
    have hcube : ((a * b * c) ^ (2 / 3 : ℝ)) ^ 3 ≤ (((a + b + c) ^ 2) / 9) ^ 3 := by
      have hl : ((a * b * c) ^ (2 / 3 : ℝ)) ^ 3 = (a * b * c) ^ 2 := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hl]
      have hsq : (27 * (a * b * c)) ^ 2 ≤ ((a + b + c) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hamgm 2
      linarith
    have hl_nn : 0 ≤ (a * b * c) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
    have hr_nn : 0 ≤ (a + b + c) ^ 2 / 9 := by positivity
    by_contra hgt; push Not at hgt
    have hcube_gt : (((a + b + c) ^ 2) / 9) ^ 3 < ((a * b * c) ^ (2 / 3 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hgt hr_nn (by norm_num)
    linarith
  have h1n_sq : 1 + normSq3 w ≤ (1 + norm3 w) ^ 2 := by
    have hsq : norm3 w ^ 2 = normSq3 w := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
    nlinarith
  have h1n_pow4 : (a + b + c) ^ 2 ≤ (1 + norm3 w) ^ 4 := by
    have hnsq_nn : 0 ≤ normSq3 w := by unfold normSq3 dot3; nlinarith
    rw [habc_sum]
    calc (1 + normSq3 w) ^ 2 ≤ ((1 + norm3 w) ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) h1n_sq 2
      _ = (1 + norm3 w) ^ 4 := by ring
  have hinv_le : ((1 + norm3 w)⁻¹) ^ 4 ≤ (1 / 9 : ℝ) * (a * b * c) ^ (-(2 / 3 : ℝ)) := by
    have h1nw_pos : 0 < 1 + norm3 w := by linarith
    have habc_pos : 0 < a * b * c := mul_pos (mul_pos ha hb) hc
    rw [inv_pow, Real.rpow_neg habc_pos.le, one_div, ← mul_inv]
    apply inv_anti₀ (mul_pos (by norm_num) (Real.rpow_pos_of_pos habc_pos _))
    calc 9 * (a * b * c) ^ (2 / 3 : ℝ) ≤ (a + b + c) ^ 2 := by linarith
      _ ≤ (1 + norm3 w) ^ 4 := h1n_pow4
  have hprod_rpow : (a * b * c) ^ (-(2 / 3 : ℝ)) =
      a ^ (-(2 / 3 : ℝ)) * (b ^ (-(2 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ))) := by
    rw [Real.mul_rpow (by positivity) hc.le, Real.mul_rpow ha.le hb.le, mul_assoc]
  rwa [hprod_rpow] at hinv_le

private lemma amgm4 (a b c d : ℝ) : a * b * c * d ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2), sq_nonneg (a * b - c * d)]

private lemma Gw_yukawa_witness :
    ∃ R₀ ε C_G : ℝ, 0 < R₀ ∧ 0 < ε ∧ 0 ≤ C_G ∧
      IntegrableOn Gw { x : Vec3 | norm3 x ≤ R₀ } volume ∧
      IntegrableOn (fun x : Vec3 => (Gw x) ^ 2) { x : Vec3 | norm3 x ≤ R₀ } volume ∧
      ∀ x : Vec3, R₀ < norm3 x →
        |Gw x - 1 * yukawaKernel 1 x| ≤ C_G * Real.exp (-(1 + ε) * norm3 x) / norm3 x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨1, 1, 1 / (4 * Real.pi) + 10000, zero_lt_one, zero_lt_one, by positivity, ?_, ?_, ?_⟩
  · have hsub : { x : Vec3 | norm3 x ≤ 1 } ⊆ cube3 1 := by
      intro x hx
      have hsq : normSq3 x ≤ 1 := by
        have hx' : norm3 x ≤ 1 := hx
        have h1 : norm3 x ^ 2 = normSq3 x := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
        have hnn : 0 ≤ norm3 x := Real.sqrt_nonneg _
        nlinarith
      unfold normSq3 dot3 at hsq
      have h1 : |x.1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2], by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2]⟩
      have h2 : |x.2.1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg x.1, sq_nonneg x.2.2], by nlinarith [sq_nonneg x.1, sq_nonneg x.2.2]⟩
      have h3 : |x.2.2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1], by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1]⟩
      exact ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩
    have hvol : volume ({ x : Vec3 | norm3 x ≤ 1 } : Set Vec3) < ⊤ :=
      lt_of_le_of_lt (measure_mono hsub) (volume_cube3_lt_top 1 zero_le_one)
    refine (integrableOn_const (C := (10001 : ℝ)) hvol.ne).mono' Gw_measurable.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Gw_nonneg x)]
    exact Gw_le_const x
  · have hsub : { x : Vec3 | norm3 x ≤ 1 } ⊆ cube3 1 := by
      intro x hx
      have hsq : normSq3 x ≤ 1 := by
        have hx' : norm3 x ≤ 1 := hx
        have h1 : norm3 x ^ 2 = normSq3 x := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
        have hnn : 0 ≤ norm3 x := Real.sqrt_nonneg _
        nlinarith
      unfold normSq3 dot3 at hsq
      have h1 : |x.1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2], by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2]⟩
      have h2 : |x.2.1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg x.1, sq_nonneg x.2.2], by nlinarith [sq_nonneg x.1, sq_nonneg x.2.2]⟩
      have h3 : |x.2.2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1], by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1]⟩
      exact ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩
    have hvol : volume ({ x : Vec3 | norm3 x ≤ 1 } : Set Vec3) < ⊤ :=
      lt_of_le_of_lt (measure_mono hsub) (volume_cube3_lt_top 1 zero_le_one)
    refine (integrableOn_const (C := (10001 : ℝ) ^ 2) hvol.ne).mono'
      (Gw_measurable.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (Gw_nonneg x) (Gw_le_const x) 2
  · intro x hx
    have hne : norm3 x ≠ 0 := by linarith
    have hrew : Gw x - 1 * yukawaKernel 1 x = 10000 * Real.exp (-10 * norm3 x) - yukawaKernel 4 x := by
      unfold Gw Gw0; simp only [hne, ↓reduceIte]; ring
    rw [hrew]
    have htri : |10000 * Real.exp (-10 * norm3 x) - yukawaKernel 4 x| ≤
        |10000 * Real.exp (-10 * norm3 x)| + |yukawaKernel 4 x| := abs_sub _ _
    have hY4_nn : 0 ≤ yukawaKernel 4 x := by
      unfold yukawaKernel; have : 0 ≤ norm3 x := Real.sqrt_nonneg _; positivity
    have h10_pos : |10000 * Real.exp (-10 * norm3 x)| = 10000 * Real.exp (-10 * norm3 x) :=
      abs_of_pos (mul_pos (by norm_num) (Real.exp_pos _))
    rw [h10_pos, abs_of_nonneg hY4_nn] at htri
    have hexp10 : Real.exp (-10 * norm3 x) ≤ Real.exp (-2 * norm3 x) / norm3 x := by
      rw [le_div_iff₀ (by linarith)]
      have hsplit : Real.exp (-10 * norm3 x) = Real.exp (-2 * norm3 x) * Real.exp (-(8 * norm3 x)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h8 : norm3 x ≤ Real.exp (8 * norm3 x) := by linarith [Real.add_one_le_exp (8 * norm3 x)]
      have h8' : Real.exp (-(8 * norm3 x)) * norm3 x ≤ 1 := by
        rw [Real.exp_neg]
        calc (Real.exp (8 * norm3 x))⁻¹ * norm3 x
            ≤ (Real.exp (8 * norm3 x))⁻¹ * Real.exp (8 * norm3 x) :=
              mul_le_mul_of_nonneg_left h8 (by positivity)
          _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
      rw [hsplit]
      calc Real.exp (-2 * norm3 x) * Real.exp (-(8 * norm3 x)) * norm3 x
          = Real.exp (-2 * norm3 x) * (Real.exp (-(8 * norm3 x)) * norm3 x) := by ring
        _ ≤ Real.exp (-2 * norm3 x) * 1 := mul_le_mul_of_nonneg_left h8' (Real.exp_pos _).le
        _ = Real.exp (-2 * norm3 x) := mul_one _
    have hY4_le : yukawaKernel 4 x ≤ (1 / (4 * Real.pi)) * Real.exp (-2 * norm3 x) / norm3 x := by
      unfold yukawaKernel
      have hnx : 0 ≤ norm3 x := Real.sqrt_nonneg _
      have hexp42 : Real.exp (-4 * norm3 x) ≤ Real.exp (-2 * norm3 x) := Real.exp_le_exp.mpr (by linarith)
      calc Real.exp (-4 * norm3 x) / (4 * Real.pi * norm3 x)
          ≤ Real.exp (-2 * norm3 x) / (4 * Real.pi * norm3 x) :=
            div_le_div_of_nonneg_right hexp42 (by positivity)
        _ = (1 / (4 * Real.pi)) * Real.exp (-2 * norm3 x) / norm3 x := by ring
    have h11 : (1 + 1 : ℝ) = 2 := by norm_num
    rw [h11]
    calc |10000 * Real.exp (-10 * norm3 x) - yukawaKernel 4 x|
        ≤ 10000 * Real.exp (-10 * norm3 x) + yukawaKernel 4 x := htri
      _ ≤ 10000 * (Real.exp (-2 * norm3 x) / norm3 x) +
          (1 / (4 * Real.pi)) * Real.exp (-2 * norm3 x) / norm3 x := by linarith
      _ = (1 / (4 * Real.pi) + 10000) * Real.exp (-2 * norm3 x) / norm3 x := by ring

private lemma L_Gw_eq (a : Vec3) (ha : norm3 a < 1) :
    Integrable (fun x : Vec3 => Real.exp (dot3 a x) * Gw x) volume ∧ 0 < LGw a := by
  obtain ⟨R₀, ε, C_G, hR₀, hε, hCG, hloc, _, hasymp⟩ := Gw_yukawa_witness
  exact sec4_yukawa_L_integrable_and_pos 1 1 R₀ ε C_G zero_lt_one zero_lt_one hR₀.le hε hCG
    Gw Gw_measurable.aestronglyMeasurable Gw_nonneg hloc hasymp a ha


private lemma sub3_meas : Measurable (fun p : Vec3 × Vec3 => sub3 p.1 p.2) := by
  unfold sub3; fun_prop

private lemma neg3_meas : Measurable (fun x : Vec3 => neg3 x) := by
  unfold neg3; fun_prop

/-- Coordinatewise translation/negation preservation on `Vec3 = ℝ × ℝ × ℝ`. -/
private def vec3SubLeftEquiv (c : Vec3) : Vec3 ≃ᵐ Vec3 :=
  (MeasurableEquiv.subLeft c.1).prodCongr
    ((MeasurableEquiv.subLeft c.2.1).prodCongr (MeasurableEquiv.subLeft c.2.2))

private def vec3SubRightEquiv (c : Vec3) : Vec3 ≃ᵐ Vec3 :=
  (MeasurableEquiv.subRight c.1).prodCongr
    ((MeasurableEquiv.subRight c.2.1).prodCongr (MeasurableEquiv.subRight c.2.2))

private def vec3NegEquiv : Vec3 ≃ᵐ Vec3 :=
  (MeasurableEquiv.neg ℝ).prodCongr
    ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ))

private lemma measurePreserving_vec3SubLeft (c : Vec3) :
    MeasurePreserving (vec3SubLeftEquiv c) volume volume := by
  rw [Measure.volume_eq_prod]
  refine (Measure.measurePreserving_sub_left volume c.1).prod ?_
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_sub_left volume c.2.1).prod (Measure.measurePreserving_sub_left volume c.2.2)

private lemma measurePreserving_vec3SubRight (c : Vec3) :
    MeasurePreserving (vec3SubRightEquiv c) volume volume := by
  rw [Measure.volume_eq_prod]
  refine (measurePreserving_sub_right volume c.1).prod ?_
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_sub_right volume c.2.1).prod (measurePreserving_sub_right volume c.2.2)

private lemma measurePreserving_vec3Neg :
    MeasurePreserving vec3NegEquiv volume volume := by
  rw [Measure.volume_eq_prod]
  refine (Measure.measurePreserving_neg volume).prod ?_
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)

private lemma integrable_comp_sub3_left {f : Vec3 → ℝ} (hf : Integrable f volume) (c : Vec3) :
    Integrable (fun w : Vec3 => f (sub3 c w)) volume :=
  (measurePreserving_vec3SubLeft c).integrable_comp_emb (vec3SubLeftEquiv c).measurableEmbedding |>.mpr hf

private lemma integral_sub3_left_eq_self (f : Vec3 → ℝ) (c : Vec3) :
    ∫ w : Vec3, f (sub3 c w) = ∫ w : Vec3, f w :=
  (measurePreserving_vec3SubLeft c).integral_comp (vec3SubLeftEquiv c).measurableEmbedding f

private lemma integrable_comp_sub3_right {f : Vec3 → ℝ} (hf : Integrable f volume) (c : Vec3) :
    Integrable (fun w : Vec3 => f (sub3 w c)) volume :=
  (measurePreserving_vec3SubRight c).integrable_comp_emb (vec3SubRightEquiv c).measurableEmbedding |>.mpr hf

private lemma integral_sub3_right_eq_self (f : Vec3 → ℝ) (c : Vec3) :
    ∫ w : Vec3, f (sub3 w c) = ∫ w : Vec3, f w :=
  (measurePreserving_vec3SubRight c).integral_comp (vec3SubRightEquiv c).measurableEmbedding f

private lemma integrable_comp_neg3 {f : Vec3 → ℝ} (hf : Integrable f volume) :
    Integrable (fun w : Vec3 => f (neg3 w)) volume :=
  measurePreserving_vec3Neg.integrable_comp_emb vec3NegEquiv.measurableEmbedding |>.mpr hf

private lemma integral_neg3_eq_self (f : Vec3 → ℝ) :
    ∫ w : Vec3, f (neg3 w) = ∫ w : Vec3, f w :=
  measurePreserving_vec3Neg.integral_comp vec3NegEquiv.measurableEmbedding f

private lemma Dw_majorant_bound :
    ∃ C_D : ℝ, 0 ≤ C_D ∧ ∀ u : Vec3 × Vec3 × Vec3,
      Dw u ≤ C_D * min
        (Real.exp (-(dist3 u.1 u.2.2 + norm3 u.2.1)))
        (Real.exp (-(dist3 u.1 u.2.1 + norm3 u.2.2))) := by
  let I4 : ℝ := ∫ w : Vec3, ((1 + norm3 w)⁻¹) ^ 4
  have hI4_nn : 0 ≤ I4 := integral_nonneg (fun _ => by positivity)
  refine ⟨(10001 : ℝ) ^ 4 * I4, by positivity, fun u => ?_⟩
  have htri : ∀ a b : Vec3, dist3 a b ≤ norm3 a + norm3 b := by
    intro a b
    have hsq : normSq3 (sub3 a b) ≤ (norm3 a + norm3 b) ^ 2 := by
      have ha : norm3 a ^ 2 = normSq3 a := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
      have hb : norm3 b ^ 2 = normSq3 b := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
      have hcs : (-dot3 a b) ^ 2 ≤ normSq3 a * normSq3 b := by
        unfold normSq3 dot3
        nlinarith [sq_nonneg (a.1 * b.2.1 - a.2.1 * b.1),
          sq_nonneg (a.1 * b.2.2 - a.2.2 * b.1),
          sq_nonneg (a.2.1 * b.2.2 - a.2.2 * b.2.1)]
      have hcs' : -dot3 a b ≤ norm3 a * norm3 b := by
        unfold norm3
        rw [← Real.sqrt_mul (by unfold normSq3 dot3; nlinarith)]
        exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
      have hexp : normSq3 (sub3 a b) = normSq3 a + normSq3 b - 2 * dot3 a b := by
        unfold normSq3 dot3 sub3; ring
      nlinarith
    unfold dist3 norm3
    calc Real.sqrt (normSq3 (sub3 a b)) ≤ Real.sqrt ((norm3 a + norm3 b) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = norm3 a + norm3 b := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsub_tri : ∀ a b w : Vec3, dist3 a b ≤ norm3 (sub3 a w) + norm3 (sub3 b w) := by
    intro a b w
    have h1 : sub3 a b = sub3 (sub3 a w) (sub3 b w) := by unfold sub3; ext <;> ring
    change norm3 (sub3 a b) ≤ _
    rw [h1]; exact htri (sub3 a w) (sub3 b w)
  have hnorm_neg : ∀ w : Vec3, norm3 (neg3 w) = norm3 w := fun w => by
    unfold norm3 normSq3 dot3 neg3; congr 1; ring
  have hnorm_tri0 : ∀ a w : Vec3, norm3 a ≤ norm3 (sub3 a w) + norm3 (neg3 w) := fun a w => by
    have h1 : a = sub3 (sub3 a w) (neg3 w) := by unfold sub3 neg3; ext <;> ring
    conv_lhs => rw [h1]
    exact htri (sub3 a w) (neg3 w)
  let E_min : ℝ := min (Real.exp (-(dist3 u.1 u.2.2 + norm3 u.2.1)))
                       (Real.exp (-(dist3 u.1 u.2.1 + norm3 u.2.2)))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpt : ∀ w : Vec3,
      Gw (sub3 u.1 w) * Gw (sub3 u.2.1 w) * Gw (sub3 u.2.2 w) * Gw (neg3 w) ≤
      (10001 : ℝ) ^ 4 * E_min *
        ((((1 + norm3 (sub3 u.1 w))⁻¹) ^ 4 + ((1 + norm3 (sub3 u.2.1 w))⁻¹) ^ 4 +
          ((1 + norm3 (sub3 u.2.2 w))⁻¹) ^ 4 + ((1 + norm3 (neg3 w))⁻¹) ^ 4) / 4) := by
    intro w
    have hg1 := Gw_bounds (sub3 u.1 w)
    have hg2 := Gw_bounds (sub3 u.2.1 w)
    have hg3 := Gw_bounds (sub3 u.2.2 w)
    have hg4 := Gw_bounds (neg3 w)
    have hn1 : 0 ≤ norm3 (sub3 u.1 w) := Real.sqrt_nonneg _
    have hn2 : 0 ≤ norm3 (sub3 u.2.1 w) := Real.sqrt_nonneg _
    have hn3 : 0 ≤ norm3 (sub3 u.2.2 w) := Real.sqrt_nonneg _
    have hn4 : 0 ≤ norm3 (neg3 w) := Real.sqrt_nonneg _
    have hexp_le : Real.exp (-(norm3 (sub3 u.1 w) + norm3 (sub3 u.2.1 w) +
        norm3 (sub3 u.2.2 w) + norm3 (neg3 w))) ≤ E_min := by
      refine le_min (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
      · linarith [hsub_tri u.1 u.2.2 w, hnorm_tri0 u.2.1 w]
      · linarith [hsub_tri u.1 u.2.1 w, hnorm_tri0 u.2.2 w]
    have hprod_le : Gw (sub3 u.1 w) * Gw (sub3 u.2.1 w) * Gw (sub3 u.2.2 w) * Gw (neg3 w) ≤
        (10001 : ℝ) ^ 4 *
          Real.exp (-(norm3 (sub3 u.1 w) + norm3 (sub3 u.2.1 w) +
            norm3 (sub3 u.2.2 w) + norm3 (neg3 w))) *
          ((1 + norm3 (sub3 u.1 w))⁻¹ * (1 + norm3 (sub3 u.2.1 w))⁻¹ *
           (1 + norm3 (sub3 u.2.2 w))⁻¹ * (1 + norm3 (neg3 w))⁻¹) := by
      have h12 := mul_le_mul hg1.2 hg2.2 (Gw_nonneg _) (by positivity)
      have h123 := mul_le_mul h12 hg3.2 (Gw_nonneg _) (by positivity)
      have h1234 := mul_le_mul h123 hg4.2 (Gw_nonneg _) (by positivity)
      have hrew :
          (10001 * Real.exp (-norm3 (sub3 u.1 w)) / (1 + norm3 (sub3 u.1 w))) *
          (10001 * Real.exp (-norm3 (sub3 u.2.1 w)) / (1 + norm3 (sub3 u.2.1 w))) *
          (10001 * Real.exp (-norm3 (sub3 u.2.2 w)) / (1 + norm3 (sub3 u.2.2 w))) *
          (10001 * Real.exp (-norm3 (neg3 w)) / (1 + norm3 (neg3 w))) =
          (10001 : ℝ) ^ 4 *
            Real.exp (-(norm3 (sub3 u.1 w) + norm3 (sub3 u.2.1 w) +
              norm3 (sub3 u.2.2 w) + norm3 (neg3 w))) *
            ((1 + norm3 (sub3 u.1 w))⁻¹ * (1 + norm3 (sub3 u.2.1 w))⁻¹ *
             (1 + norm3 (sub3 u.2.2 w))⁻¹ * (1 + norm3 (neg3 w))⁻¹) := by
        have he : Real.exp (-norm3 (sub3 u.1 w)) * Real.exp (-norm3 (sub3 u.2.1 w)) *
            Real.exp (-norm3 (sub3 u.2.2 w)) * Real.exp (-norm3 (neg3 w)) =
            Real.exp (-(norm3 (sub3 u.1 w) + norm3 (sub3 u.2.1 w) +
              norm3 (sub3 u.2.2 w) + norm3 (neg3 w))) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [← he]; simp only [div_eq_mul_inv]; ring
      rwa [hrew] at h1234
    have ham := amgm4 (1 + norm3 (sub3 u.1 w))⁻¹ (1 + norm3 (sub3 u.2.1 w))⁻¹
      (1 + norm3 (sub3 u.2.2 w))⁻¹ (1 + norm3 (neg3 w))⁻¹
    have hstep1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ (10001 : ℝ) ^ 4))
      (by positivity : 0 ≤ (1 + norm3 (sub3 u.1 w))⁻¹ * (1 + norm3 (sub3 u.2.1 w))⁻¹ *
        (1 + norm3 (sub3 u.2.2 w))⁻¹ * (1 + norm3 (neg3 w))⁻¹)
    have hE_nn : 0 ≤ E_min := le_min (Real.exp_pos _).le (Real.exp_pos _).le
    have hstep2 := mul_le_mul_of_nonneg_left ham (mul_nonneg (by positivity : (0 : ℝ) ≤ (10001 : ℝ) ^ 4) hE_nn)
    exact le_trans hprod_le (le_trans hstep1 hstep2)
  have hint_shift : ∀ c : Vec3, Integrable (fun w : Vec3 => ((1 + norm3 (sub3 c w))⁻¹) ^ 4) volume ∧
      (∫ w : Vec3, ((1 + norm3 (sub3 c w))⁻¹) ^ 4) = I4 := fun c =>
    ⟨integrable_comp_sub3_left integrable_inv_one_add_norm3_pow4 c,
     integral_sub3_left_eq_self (fun w => ((1 + norm3 w)⁻¹) ^ 4) c⟩
  have hint_neg : Integrable (fun w : Vec3 => ((1 + norm3 (neg3 w))⁻¹) ^ 4) volume ∧
      (∫ w : Vec3, ((1 + norm3 (neg3 w))⁻¹) ^ 4) = I4 :=
    ⟨integrable_comp_neg3 integrable_inv_one_add_norm3_pow4,
     integral_neg3_eq_self (fun w => ((1 + norm3 w)⁻¹) ^ 4)⟩
  have hdom_int : Integrable (fun w : Vec3 =>
      (10001 : ℝ) ^ 4 * E_min *
        ((((1 + norm3 (sub3 u.1 w))⁻¹) ^ 4 + ((1 + norm3 (sub3 u.2.1 w))⁻¹) ^ 4 +
          ((1 + norm3 (sub3 u.2.2 w))⁻¹) ^ 4 + ((1 + norm3 (neg3 w))⁻¹) ^ 4) / 4)) volume :=
    (((((hint_shift u.1).1.add (hint_shift u.2.1).1).add (hint_shift u.2.2).1).add
      hint_neg.1).div_const 4).const_mul _
  have hmeas_w : AEStronglyMeasurable
      (fun w : Vec3 => Gw (sub3 u.1 w) * Gw (sub3 u.2.1 w) * Gw (sub3 u.2.2 w) * Gw (neg3 w)) volume :=
    (((Gw_measurable.comp (sub3_meas.comp (measurable_const.prodMk measurable_id))).mul
      (Gw_measurable.comp (sub3_meas.comp (measurable_const.prodMk measurable_id)))).mul
      (Gw_measurable.comp (sub3_meas.comp (measurable_const.prodMk measurable_id)))).mul
      (Gw_measurable.comp neg3_meas) |>.aestronglyMeasurable
  have hlhs_int : Integrable
      (fun w : Vec3 => Gw (sub3 u.1 w) * Gw (sub3 u.2.1 w) * Gw (sub3 u.2.2 w) * Gw (neg3 w)) volume :=
    hdom_int.mono' hmeas_w (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Gw_nonneg _) (Gw_nonneg _))
        (Gw_nonneg _)) (Gw_nonneg _))]
      exact hpt w)
  have hle := integral_mono hlhs_int hdom_int hpt
  have ha1 := integral_add (hint_shift u.1).1 (hint_shift u.2.1).1
  have ha2 := integral_add ((hint_shift u.1).1.add (hint_shift u.2.1).1) (hint_shift u.2.2).1
  have ha3 := integral_add (((hint_shift u.1).1.add (hint_shift u.2.1).1).add (hint_shift u.2.2).1) hint_neg.1
  dsimp only [Pi.add_apply] at ha1 ha2 ha3
  rw [integral_const_mul, integral_div, ha3, ha2, ha1,
    (hint_shift u.1).2, (hint_shift u.2.1).2, (hint_shift u.2.2).2, hint_neg.2] at hle
  have h4 : (I4 + I4 + I4 + I4) / 4 = I4 := by ring
  rw [h4, mul_right_comm] at hle
  exact hle

private lemma LqD_Dw_eq (q : Fin 4 → Vec3)
    (hq02 : q 0 = neg3 (q 2)) (hq13 : q 1 = neg3 (q 3))
    (hq_lt : ∀ i : Fin 4, norm3 (q i) < 1) :
    Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Dw u) volume ∧
    (∫ u : Vec3 × Vec3 × Vec3,
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Dw u) =
    ∏ i : Fin 4, (∫ x : Vec3, Real.exp (dot3 (q i) x) * Gw x) := by
  have hint : ∀ i : Fin 4, Integrable (fun x : Vec3 => Real.exp (dot3 (q i) x) * Gw x) volume :=
    fun i => (L_Gw_eq (q i) (hq_lt i)).1
  have hsum_exp : ∀ (u : Vec3 × Vec3 × Vec3) (w : Vec3),
      dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2 =
      dot3 (q 0) (sub3 u.1 w) + dot3 (q 1) (sub3 u.2.1 w) +
      dot3 (q 2) (sub3 u.2.2 w) + dot3 (q 3) (neg3 w) := by
    intro u w
    have hq2 : q 2 = neg3 (q 0) := by rw [hq02]; unfold neg3; ext <;> simp
    have hq3 : q 3 = neg3 (q 1) := by rw [hq13]; unfold neg3; ext <;> simp
    rw [hq2, hq3]; unfold dot3 sub3 neg3; ring
  let F : (Vec3 × Vec3 × Vec3) × Vec3 → ℝ := fun p =>
    (Real.exp (dot3 (q 0) (sub3 p.1.1 p.2)) * Gw (sub3 p.1.1 p.2)) *
    ((Real.exp (dot3 (q 1) (sub3 p.1.2.1 p.2)) * Gw (sub3 p.1.2.1 p.2)) *
     ((Real.exp (dot3 (q 2) (sub3 p.1.2.2 p.2)) * Gw (sub3 p.1.2.2 p.2)) *
      (Real.exp (dot3 (q 3) (neg3 p.2)) * Gw (neg3 p.2))))
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    refine (((((Real.continuous_exp.measurable.comp (by unfold dot3 sub3; fun_prop)).mul
      (Gw_measurable.comp (sub3_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).mul
      (((Real.continuous_exp.measurable.comp (by unfold dot3 sub3; fun_prop)).mul
        (Gw_measurable.comp (sub3_meas.comp (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)))).mul
      (((Real.continuous_exp.measurable.comp (by unfold dot3 sub3; fun_prop)).mul
        (Gw_measurable.comp (sub3_meas.comp (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)))).mul
      ((Real.continuous_exp.measurable.comp (by unfold dot3 neg3; fun_prop)).mul
        (Gw_measurable.comp (neg3_meas.comp measurable_snd)))))))).aestronglyMeasurable
  have hinner_w : ∀ w : Vec3,
      Integrable (fun u : Vec3 × Vec3 × Vec3 => F (u, w)) volume ∧
      (∫ u : Vec3 × Vec3 × Vec3, F (u, w)) =
        (∫ x : Vec3, Real.exp (dot3 (q 0) x) * Gw x) *
        (∫ x : Vec3, Real.exp (dot3 (q 1) x) * Gw x) *
        (∫ x : Vec3, Real.exp (dot3 (q 2) x) * Gw x) *
        (Real.exp (dot3 (q 3) (neg3 w)) * Gw (neg3 w)) := by
    intro w
    have hi0 : Integrable (fun x : Vec3 => Real.exp (dot3 (q 0) (sub3 x w)) * Gw (sub3 x w)) volume :=
      integrable_comp_sub3_right (hint 0) w
    have hi1 : Integrable (fun x : Vec3 => Real.exp (dot3 (q 1) (sub3 x w)) * Gw (sub3 x w)) volume :=
      integrable_comp_sub3_right (hint 1) w
    have hi2 : Integrable (fun x : Vec3 => Real.exp (dot3 (q 2) (sub3 x w)) * Gw (sub3 x w)) volume :=
      integrable_comp_sub3_right (hint 2) w
    have h23 : Integrable (fun p : Vec3 × Vec3 =>
        (Real.exp (dot3 (q 1) (sub3 p.1 w)) * Gw (sub3 p.1 w)) *
        ((Real.exp (dot3 (q 2) (sub3 p.2 w)) * Gw (sub3 p.2 w)) *
         (Real.exp (dot3 (q 3) (neg3 w)) * Gw (neg3 w)))) volume := by
      rw [Measure.volume_eq_prod]
      exact hi1.mul_prod (hi2.mul_const _)
    have h123 : Integrable (fun u : Vec3 × Vec3 × Vec3 => F (u, w)) volume := by
      rw [Measure.volume_eq_prod]
      exact hi0.mul_prod h23
    refine ⟨h123, ?_⟩
    have hprod1 : (∫ u : Vec3 × Vec3 × Vec3, F (u, w)) =
        (∫ x : Vec3, Real.exp (dot3 (q 0) (sub3 x w)) * Gw (sub3 x w)) *
        (∫ p : Vec3 × Vec3,
          (Real.exp (dot3 (q 1) (sub3 p.1 w)) * Gw (sub3 p.1 w)) *
          ((Real.exp (dot3 (q 2) (sub3 p.2 w)) * Gw (sub3 p.2 w)) *
           (Real.exp (dot3 (q 3) (neg3 w)) * Gw (neg3 w)))) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod_mul (f := fun x : Vec3 => Real.exp (dot3 (q 0) (sub3 x w)) * Gw (sub3 x w))
        (g := fun p : Vec3 × Vec3 => (Real.exp (dot3 (q 1) (sub3 p.1 w)) * Gw (sub3 p.1 w)) *
          ((Real.exp (dot3 (q 2) (sub3 p.2 w)) * Gw (sub3 p.2 w)) *
           (Real.exp (dot3 (q 3) (neg3 w)) * Gw (neg3 w))))
    have hprod2 : (∫ p : Vec3 × Vec3,
          (Real.exp (dot3 (q 1) (sub3 p.1 w)) * Gw (sub3 p.1 w)) *
          ((Real.exp (dot3 (q 2) (sub3 p.2 w)) * Gw (sub3 p.2 w)) *
           (Real.exp (dot3 (q 3) (neg3 w)) * Gw (neg3 w)))) =
        (∫ x : Vec3, Real.exp (dot3 (q 1) (sub3 x w)) * Gw (sub3 x w)) *
        ((∫ x : Vec3, Real.exp (dot3 (q 2) (sub3 x w)) * Gw (sub3 x w)) *
         (Real.exp (dot3 (q 3) (neg3 w)) * Gw (neg3 w))) := by
      rw [Measure.volume_eq_prod,
        integral_prod_mul (f := fun x : Vec3 => Real.exp (dot3 (q 1) (sub3 x w)) * Gw (sub3 x w))
          (g := fun x : Vec3 => (Real.exp (dot3 (q 2) (sub3 x w)) * Gw (sub3 x w)) *
            (Real.exp (dot3 (q 3) (neg3 w)) * Gw (neg3 w))),
        integral_mul_const]
    rw [hprod1, hprod2,
      integral_sub3_right_eq_self (fun x => Real.exp (dot3 (q 0) x) * Gw x) w,
      integral_sub3_right_eq_self (fun x => Real.exp (dot3 (q 1) x) * Gw x) w,
      integral_sub3_right_eq_self (fun x => Real.exp (dot3 (q 2) x) * Gw x) w]
    ring
  have hF_nn : ∀ p, 0 ≤ F p := fun p =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Gw_nonneg _))
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Gw_nonneg _))
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Gw_nonneg _))
          (mul_nonneg (Real.exp_pos _).le (Gw_nonneg _))))
  have hF_int : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨ae_of_all _ fun w => (hinner_w w).1, ?_⟩
    have heq_norm : (fun w : Vec3 => ∫ u : Vec3 × Vec3 × Vec3, ‖F (u, w)‖) =
        fun w => ((∫ x : Vec3, Real.exp (dot3 (q 0) x) * Gw x) *
          (∫ x : Vec3, Real.exp (dot3 (q 1) x) * Gw x) *
          (∫ x : Vec3, Real.exp (dot3 (q 2) x) * Gw x)) *
          (Real.exp (dot3 (q 3) (neg3 w)) * Gw (neg3 w)) := by
      ext w
      have : (fun u => ‖F (u, w)‖) = fun u => F (u, w) := by
        ext u; exact Real.norm_of_nonneg (hF_nn (u, w))
      rw [this, (hinner_w w).2]
    rw [heq_norm]
    exact (integrable_comp_neg3 (hint 3)).const_mul _
  have hswap := integral_integral_swap (f := fun u w => F (u, w)) hF_int
  have hlhs_pt : ∀ u : Vec3 × Vec3 × Vec3,
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Dw u =
      ∫ w : Vec3, F (u, w) := fun u => by
    dsimp only [Dw]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only [F]
    rw [hsum_exp u w, Real.exp_add, Real.exp_add, Real.exp_add]
    ring
  refine ⟨hF_int.integral_prod_left.congr (ae_of_all _ fun u => (hlhs_pt u).symm), ?_⟩
  have hlhs_eq : (∫ u : Vec3 × Vec3 × Vec3,
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Dw u) =
      ∫ u : Vec3 × Vec3 × Vec3, ∫ w : Vec3, F (u, w) :=
    integral_congr_ae (ae_of_all _ hlhs_pt)
  rw [hlhs_eq, hswap]
  have hrhs_eq : (∫ w : Vec3, ∫ u : Vec3 × Vec3 × Vec3, F (u, w)) =
      (∫ x : Vec3, Real.exp (dot3 (q 0) x) * Gw x) *
      (∫ x : Vec3, Real.exp (dot3 (q 1) x) * Gw x) *
      (∫ x : Vec3, Real.exp (dot3 (q 2) x) * Gw x) *
      (∫ x : Vec3, Real.exp (dot3 (q 3) x) * Gw x) := by
    simp_rw [(hinner_w _).2]
    rw [integral_const_mul, integral_neg3_eq_self (fun x => Real.exp (dot3 (q 3) x) * Gw x)]
  rw [hrhs_eq, Fin.prod_univ_four]


private lemma Gw_harnack (u v x : Vec3) (huv : norm3 (sub3 u v) ≤ 1 / 10) :
    (1 / 10 : ℝ) * Gw (sub3 u x) ≤ Gw (sub3 v x) := by
  have htri : ∀ a b : Vec3, norm3 (sub3 a b) ≤ norm3 a + norm3 b := fun a b => by
    have hsq : normSq3 (sub3 a b) ≤ (norm3 a + norm3 b) ^ 2 := by
      have ha : norm3 a ^ 2 = normSq3 a := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
      have hb : norm3 b ^ 2 = normSq3 b := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
      have hcs : (-dot3 a b) ^ 2 ≤ normSq3 a * normSq3 b := by
        unfold normSq3 dot3
        nlinarith [sq_nonneg (a.1 * b.2.1 - a.2.1 * b.1),
          sq_nonneg (a.1 * b.2.2 - a.2.2 * b.1),
          sq_nonneg (a.2.1 * b.2.2 - a.2.2 * b.2.1)]
      have hcs' : -dot3 a b ≤ norm3 a * norm3 b := by
        unfold norm3
        rw [← Real.sqrt_mul (by unfold normSq3 dot3; nlinarith)]
        exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
      have hexp : normSq3 (sub3 a b) = normSq3 a + normSq3 b - 2 * dot3 a b := by
        unfold normSq3 dot3 sub3; ring
      nlinarith
    unfold norm3
    calc Real.sqrt (normSq3 (sub3 a b)) ≤ Real.sqrt ((norm3 a + norm3 b) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = norm3 a + norm3 b := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hvx : norm3 (sub3 v x) ≤ norm3 (sub3 u x) + 1 / 10 := by
    have heq : sub3 v x = sub3 (sub3 u x) (sub3 u v) := by unfold sub3; ext <;> ring
    rw [heq]; linarith [htri (sub3 u x) (sub3 u v)]
  have hnu : 0 ≤ norm3 (sub3 u x) := Real.sqrt_nonneg _
  have hnv : 0 ≤ norm3 (sub3 v x) := Real.sqrt_nonneg _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp_m1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hsq : Real.exp (-1) = Real.exp (-(1 / 2 : ℝ)) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [hsq]; nlinarith
  have hexp_m01 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have hG0 : (1 / 10 : ℝ) * Gw0 (sub3 u x) ≤ Gw0 (sub3 v x) := by
    have h1 : 1 + norm3 (sub3 v x) ≤ (11 / 10) * (1 + norm3 (sub3 u x)) := by linarith
    have h2 : (9 / 10 : ℝ) * Real.exp (-norm3 (sub3 u x)) ≤ Real.exp (-norm3 (sub3 v x)) := by
      calc (9 / 10 : ℝ) * Real.exp (-norm3 (sub3 u x))
          ≤ Real.exp (-(1 / 10 : ℝ)) * Real.exp (-norm3 (sub3 u x)) :=
            mul_le_mul_of_nonneg_right hexp_m01 (Real.exp_pos _).le
        _ = Real.exp (-(norm3 (sub3 u x) + 1 / 10)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-norm3 (sub3 v x)) := Real.exp_le_exp.mpr (by linarith)
    calc (1 / 10 : ℝ) * Gw0 (sub3 u x)
        ≤ (1 / 10 : ℝ) * ((3 / (2 * Real.pi)) * Real.exp (-norm3 (sub3 u x)) / (1 + norm3 (sub3 u x))) :=
          mul_le_mul_of_nonneg_left (Gw0_bounds _).2 (by norm_num)
      _ ≤ (1 / (4 * Real.pi)) * ((9 / 10 : ℝ) * Real.exp (-norm3 (sub3 u x))) /
            ((11 / 10) * (1 + norm3 (sub3 u x))) := by
          have hden : 0 < 1 + norm3 (sub3 u x) := by linarith
          have hrew1 : (1 / 10 : ℝ) * ((3 / (2 * Real.pi)) * Real.exp (-norm3 (sub3 u x)) / (1 + norm3 (sub3 u x))) =
              (3 / 20 : ℝ) * (Real.exp (-norm3 (sub3 u x)) / (Real.pi * (1 + norm3 (sub3 u x)))) := by
            field_simp [ne_of_gt hpi, ne_of_gt hden]; ring
          have hrew2 : (1 / (4 * Real.pi)) * ((9 / 10 : ℝ) * Real.exp (-norm3 (sub3 u x))) /
              ((11 / 10) * (1 + norm3 (sub3 u x))) =
              (9 / 44 : ℝ) * (Real.exp (-norm3 (sub3 u x)) / (Real.pi * (1 + norm3 (sub3 u x)))) := by
            field_simp [ne_of_gt hpi, ne_of_gt hden]; ring
          rw [hrew1, hrew2]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ (1 / (4 * Real.pi)) * Real.exp (-norm3 (sub3 v x)) / (1 + norm3 (sub3 v x)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2 (by positivity)) (by linarith) h1
      _ ≤ Gw0 (sub3 v x) := (Gw0_bounds _).1
  have hB : (1 / 10 : ℝ) * (10000 * Real.exp (-10 * norm3 (sub3 u x))) ≤
      10000 * Real.exp (-10 * norm3 (sub3 v x)) := by
    have h1 : (1 / 4 : ℝ) * Real.exp (-10 * norm3 (sub3 u x)) ≤ Real.exp (-10 * norm3 (sub3 v x)) := by
      calc (1 / 4 : ℝ) * Real.exp (-10 * norm3 (sub3 u x))
          ≤ Real.exp (-1) * Real.exp (-10 * norm3 (sub3 u x)) :=
            mul_le_mul_of_nonneg_right hexp_m1 (Real.exp_pos _).le
        _ = Real.exp (-10 * (norm3 (sub3 u x) + 1 / 10)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-10 * norm3 (sub3 v x)) := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_pos (-10 * norm3 (sub3 u x))]
  unfold Gw; linarith

private lemma cubeDN_Dw_ge_sqrt_LHS (q : Fin 4 → Vec3) (N : ℕ) :
    (∫ u in cube3 (N : ℝ), ∏ i : Fin 4, cubeConv Gw (N : ℝ) (q i) u) ≤
      cubeDN Dw q (N : ℝ) := by
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hvol_lt : volume (cube3 (N : ℝ)) < ⊤ := volume_cube3_lt_top (N : ℝ) hN_nn
  have hDw_shift : ∀ (x₁ x₂ x₃ x₄ : Vec3),
      Dw (sub3 x₁ x₄, sub3 x₂ x₄, sub3 x₃ x₄) =
      ∫ v : Vec3, Gw (sub3 v x₁) * Gw (sub3 v x₂) * Gw (sub3 v x₃) * Gw (sub3 v x₄) := by
    intro x₁ x₂ x₃ x₄
    unfold Dw
    rw [← integral_sub3_right_eq_self (fun w => Gw (sub3 (sub3 x₁ x₄) w) * Gw (sub3 (sub3 x₂ x₄) w) *
      Gw (sub3 (sub3 x₃ x₄) w) * Gw (neg3 w)) x₄]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    have h1 : sub3 (sub3 x₁ x₄) (sub3 v x₄) = neg3 (sub3 v x₁) := by unfold sub3 neg3; ext <;> ring
    have h2 : sub3 (sub3 x₂ x₄) (sub3 v x₄) = neg3 (sub3 v x₂) := by unfold sub3 neg3; ext <;> ring
    have h3 : sub3 (sub3 x₃ x₄) (sub3 v x₄) = neg3 (sub3 v x₃) := by unfold sub3 neg3; ext <;> ring
    rw [h1, h2, h3, Gw_even, Gw_even, Gw_even, Gw_even]
  let μC : Measure Vec3 := volume.restrict (cube3 (N : ℝ))
  have : IsFiniteMeasure μC := ⟨by simp [μC, hvol_lt]⟩
  let μ3 : Measure (Vec3 × Vec3 × Vec3) := volume.restrict (cube3 (N : ℝ) ×ˢ (cube3 (N : ℝ) ×ˢ cube3 (N : ℝ)))
  have hμ3_eq : μ3 = μC.prod (μC.prod μC) := by
    dsimp only [μ3, μC]
    have hv1 : (volume : Measure (Vec3 × Vec3)) = volume.prod volume := Measure.volume_eq_prod Vec3 Vec3
    have hv2 : (volume : Measure (Vec3 × Vec3 × Vec3)) = volume.prod volume := Measure.volume_eq_prod Vec3 (Vec3 × Vec3)
    rw [Measure.prod_restrict, Measure.prod_restrict, ← hv1, ← hv2]
  have : IsFiniteMeasure μ3 := by rw [hμ3_eq]; infer_instance
  let Φ : (Vec3 × (Vec3 × Vec3 × Vec3)) × Vec3 → ℝ := fun p =>
    (Gw (sub3 p.2 p.1.2.1) * Real.exp (dot3 (q 0) p.1.2.1)) *
    ((Gw (sub3 p.2 p.1.2.2.1) * Real.exp (dot3 (q 1) p.1.2.2.1)) *
     ((Gw (sub3 p.2 p.1.2.2.2) * Real.exp (dot3 (q 2) p.1.2.2.2)) *
      (Gw (sub3 p.2 p.1.1) * Real.exp (dot3 (q 3) p.1.1))))
  have hΦ_nn : ∀ p, 0 ≤ Φ p := fun p =>
    mul_nonneg (mul_nonneg (Gw_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg (Gw_nonneg _) (Real.exp_pos _).le)
        (mul_nonneg (mul_nonneg (Gw_nonneg _) (Real.exp_pos _).le)
          (mul_nonneg (Gw_nonneg _) (Real.exp_pos _).le)))
  have hΦ_meas : AEStronglyMeasurable Φ ((μC.prod μ3).prod volume) := by
    have hdot : ∀ (a : Vec3), Measurable (fun x : Vec3 => Real.exp (dot3 a x)) := fun a =>
      Real.continuous_exp.measurable.comp (by unfold dot3; fun_prop)
    have hm1 : Measurable (fun p : (Vec3 × (Vec3 × Vec3 × Vec3)) × Vec3 =>
        Gw (sub3 p.2 p.1.2.1) * Real.exp (dot3 (q 0) p.1.2.1)) :=
      (Gw_measurable.comp (sub3_meas.comp (measurable_snd.prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst))))).mul
        ((hdot (q 0)).comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))
    have hm2 : Measurable (fun p : (Vec3 × (Vec3 × Vec3 × Vec3)) × Vec3 =>
        Gw (sub3 p.2 p.1.2.2.1) * Real.exp (dot3 (q 1) p.1.2.2.1)) :=
      (Gw_measurable.comp (sub3_meas.comp (measurable_snd.prodMk (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))))).mul
        ((hdot (q 1)).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    have hm3 : Measurable (fun p : (Vec3 × (Vec3 × Vec3 × Vec3)) × Vec3 =>
        Gw (sub3 p.2 p.1.2.2.2) * Real.exp (dot3 (q 2) p.1.2.2.2)) :=
      (Gw_measurable.comp (sub3_meas.comp (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))))).mul
        ((hdot (q 2)).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    have hm4 : Measurable (fun p : (Vec3 × (Vec3 × Vec3 × Vec3)) × Vec3 =>
        Gw (sub3 p.2 p.1.1) * Real.exp (dot3 (q 3) p.1.1)) :=
      (Gw_measurable.comp (sub3_meas.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))).mul
        ((hdot (q 3)).comp (measurable_fst.comp measurable_fst))
    exact (hm1.mul (hm2.mul (hm3.mul hm4))).aestronglyMeasurable
  obtain ⟨C_D, hCD_nn, hCD⟩ := Dw_majorant_bound
  have hinner_v : ∀ p : Vec3 × (Vec3 × Vec3 × Vec3),
      Integrable (fun v : Vec3 => Φ (p, v)) volume ∧
      (∫ v : Vec3, Φ (p, v)) =
        Dw (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1) *
          Real.exp (dot3 (q 0) p.2.1 + dot3 (q 1) p.2.2.1 + dot3 (q 2) p.2.2.2 + dot3 (q 3) p.1) := by
    intro p
    have hrew : (fun v : Vec3 => Φ (p, v)) = fun v =>
        Real.exp (dot3 (q 0) p.2.1 + dot3 (q 1) p.2.2.1 + dot3 (q 2) p.2.2.2 + dot3 (q 3) p.1) *
          (Gw (sub3 v p.2.1) * Gw (sub3 v p.2.2.1) * Gw (sub3 v p.2.2.2) * Gw (sub3 v p.1)) := by
      ext v; dsimp only [Φ]; rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
    have hg_int : Integrable (fun v : Vec3 =>
        Gw (sub3 v p.2.1) * Gw (sub3 v p.2.2.1) * Gw (sub3 v p.2.2.2) * Gw (sub3 v p.1)) volume := by
      have hdom : Integrable (fun v : Vec3 => (10001 : ℝ) ^ 4 * (((1 + norm3 (sub3 v p.2.1))⁻¹) ^ 4 +
          ((1 + norm3 (sub3 v p.2.2.1))⁻¹) ^ 4 + ((1 + norm3 (sub3 v p.2.2.2))⁻¹) ^ 4 +
          ((1 + norm3 (sub3 v p.1))⁻¹) ^ 4) / 4) volume := by
        have hsh : ∀ c : Vec3, Integrable (fun v : Vec3 => ((1 + norm3 (sub3 v c))⁻¹) ^ 4) volume :=
          fun c => integrable_comp_sub3_right integrable_inv_one_add_norm3_pow4 c
        exact (((((hsh p.2.1).add (hsh p.2.2.1)).add (hsh p.2.2.2)).add (hsh p.1)).const_mul _).div_const 4
      have hmeas : AEStronglyMeasurable (fun v : Vec3 =>
          Gw (sub3 v p.2.1) * Gw (sub3 v p.2.2.1) * Gw (sub3 v p.2.2.2) * Gw (sub3 v p.1)) volume :=
        (((Gw_measurable.comp (sub3_meas.comp (measurable_id.prodMk measurable_const))).mul
          (Gw_measurable.comp (sub3_meas.comp (measurable_id.prodMk measurable_const)))).mul
          (Gw_measurable.comp (sub3_meas.comp (measurable_id.prodMk measurable_const)))).mul
          (Gw_measurable.comp (sub3_meas.comp (measurable_id.prodMk measurable_const))) |>.aestronglyMeasurable
      refine hdom.mono' hmeas (ae_of_all _ fun v => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Gw_nonneg _) (Gw_nonneg _)) (Gw_nonneg _)) (Gw_nonneg _))]
      have hb : ∀ c : Vec3, Gw (sub3 v c) ≤ 10001 * (1 + norm3 (sub3 v c))⁻¹ := fun c => by
        have h1 := (Gw_bounds (sub3 v c)).2
        have hnc : 0 ≤ norm3 (sub3 v c) := Real.sqrt_nonneg _
        have he : Real.exp (-norm3 (sub3 v c)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hnn : 0 ≤ 1 + norm3 (sub3 v c) := by linarith
        rw [div_eq_mul_inv] at h1
        calc Gw (sub3 v c) ≤ 10001 * Real.exp (-norm3 (sub3 v c)) * (1 + norm3 (sub3 v c))⁻¹ := h1
          _ ≤ 10001 * 1 * (1 + norm3 (sub3 v c))⁻¹ := by gcongr
          _ = 10001 * (1 + norm3 (sub3 v c))⁻¹ := by ring
      have hinv_nn : ∀ c : Vec3, 0 ≤ 10001 * (1 + norm3 (sub3 v c))⁻¹ := fun c =>
        mul_nonneg (by norm_num) (inv_nonneg.mpr (by have : 0 ≤ norm3 (sub3 v c) := Real.sqrt_nonneg _; linarith))
      have h12 := mul_le_mul (hb p.2.1) (hb p.2.2.1) (Gw_nonneg _) (hinv_nn p.2.1)
      have h123 := mul_le_mul h12 (hb p.2.2.2) (Gw_nonneg _) (mul_nonneg (hinv_nn p.2.1) (hinv_nn p.2.2.1))
      have h1234 := mul_le_mul h123 (hb p.1) (Gw_nonneg _)
        (mul_nonneg (mul_nonneg (hinv_nn p.2.1) (hinv_nn p.2.2.1)) (hinv_nn p.2.2.2))
      have ham := amgm4 (1 + norm3 (sub3 v p.2.1))⁻¹ (1 + norm3 (sub3 v p.2.2.1))⁻¹
        (1 + norm3 (sub3 v p.2.2.2))⁻¹ (1 + norm3 (sub3 v p.1))⁻¹
      calc Gw (sub3 v p.2.1) * Gw (sub3 v p.2.2.1) * Gw (sub3 v p.2.2.2) * Gw (sub3 v p.1)
          ≤ (10001 : ℝ) ^ 4 * ((1 + norm3 (sub3 v p.2.1))⁻¹ * (1 + norm3 (sub3 v p.2.2.1))⁻¹ *
              (1 + norm3 (sub3 v p.2.2.2))⁻¹ * (1 + norm3 (sub3 v p.1))⁻¹) := by linarith
        _ ≤ (10001 : ℝ) ^ 4 * ((((1 + norm3 (sub3 v p.2.1))⁻¹) ^ 4 + ((1 + norm3 (sub3 v p.2.2.1))⁻¹) ^ 4 +
              ((1 + norm3 (sub3 v p.2.2.2))⁻¹) ^ 4 + ((1 + norm3 (sub3 v p.1))⁻¹) ^ 4) / 4) :=
            mul_le_mul_of_nonneg_left ham (by positivity)
        _ = (10001 : ℝ) ^ 4 * (((1 + norm3 (sub3 v p.2.1))⁻¹) ^ 4 + ((1 + norm3 (sub3 v p.2.2.1))⁻¹) ^ 4 +
              ((1 + norm3 (sub3 v p.2.2.2))⁻¹) ^ 4 + ((1 + norm3 (sub3 v p.1))⁻¹) ^ 4) / 4 := by ring
    rw [hrew]
    refine ⟨hg_int.const_mul _, ?_⟩
    rw [integral_const_mul, ← hDw_shift p.2.1 p.2.2.1 p.2.2.2 p.1, mul_comm]
  have hΦ_int : Integrable Φ ((μC.prod μ3).prod volume) := by
    rw [integrable_prod_iff hΦ_meas]
    refine ⟨ae_of_all _ fun p => (hinner_v p).1, ?_⟩
    let M_exp : ℝ := Real.exp ((|((q 0).1)| + |((q 0).2.1)| + |((q 0).2.2)| +
      |((q 1).1)| + |((q 1).2.1)| + |((q 1).2.2)| +
      |((q 2).1)| + |((q 2).2.1)| + |((q 2).2.2)| +
      |((q 3).1)| + |((q 3).2.1)| + |((q 3).2.2)|) * (N : ℝ))
    have hdot_le : ∀ (a x : Vec3), x ∈ cube3 (N : ℝ) →
        dot3 a x ≤ (|a.1| + |a.2.1| + |a.2.2|) * (N : ℝ) := fun a x hx => by
      have h1 : a.1 * x.1 ≤ |a.1| * (N : ℝ) := by
        calc a.1 * x.1 ≤ |a.1 * x.1| := le_abs_self _
          _ = |a.1| * |x.1| := abs_mul _ _
          _ ≤ |a.1| * (N : ℝ) := mul_le_mul_of_nonneg_left (abs_le.mpr hx.1) (abs_nonneg _)
      have h2 : a.2.1 * x.2.1 ≤ |a.2.1| * (N : ℝ) := by
        calc a.2.1 * x.2.1 ≤ |a.2.1 * x.2.1| := le_abs_self _
          _ = |a.2.1| * |x.2.1| := abs_mul _ _
          _ ≤ |a.2.1| * (N : ℝ) := mul_le_mul_of_nonneg_left (abs_le.mpr hx.2.1) (abs_nonneg _)
      have h3 : a.2.2 * x.2.2 ≤ |a.2.2| * (N : ℝ) := by
        calc a.2.2 * x.2.2 ≤ |a.2.2 * x.2.2| := le_abs_self _
          _ = |a.2.2| * |x.2.2| := abs_mul _ _
          _ ≤ |a.2.2| * (N : ℝ) := mul_le_mul_of_nonneg_left (abs_le.mpr hx.2.2) (abs_nonneg _)
      unfold dot3; linarith
    refine (integrable_const (C_D * M_exp)).mono' ?_ ?_
    · exact hΦ_meas.norm.integral_prod_right'
    · have hprod_eq : μC.prod μ3 = volume.restrict
          (cube3 (N : ℝ) ×ˢ (cube3 (N : ℝ) ×ˢ (cube3 (N : ℝ) ×ˢ cube3 (N : ℝ)))) := by
        dsimp only [μC, μ3]
        have hv : (volume : Measure (Vec3 × (Vec3 × Vec3 × Vec3))) = volume.prod volume :=
          Measure.volume_eq_prod Vec3 (Vec3 × Vec3 × Vec3)
        rw [Measure.prod_restrict, ← hv]
      have hae : ∀ᵐ p : Vec3 × (Vec3 × Vec3 × Vec3) ∂(μC.prod μ3),
          p.1 ∈ cube3 (N : ℝ) ∧ p.2.1 ∈ cube3 (N : ℝ) ∧ p.2.2.1 ∈ cube3 (N : ℝ) ∧ p.2.2.2 ∈ cube3 (N : ℝ) := by
        rw [hprod_eq]
        have hS : MeasurableSet (cube3 (N : ℝ) ×ˢ (cube3 (N : ℝ) ×ˢ (cube3 (N : ℝ) ×ˢ cube3 (N : ℝ)))) :=
          (measurableSet_cube3 _).prod ((measurableSet_cube3 _).prod ((measurableSet_cube3 _).prod (measurableSet_cube3 _)))
        exact (ae_restrict_mem hS).mono fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
      filter_upwards [hae] with p ⟨hp4, hp1, hp2, hp3⟩
      have hnorm_eq : (∫ v : Vec3, ‖Φ (p, v)‖) = ∫ v : Vec3, Φ (p, v) :=
        integral_congr_ae (ae_of_all _ fun v => Real.norm_of_nonneg (hΦ_nn (p, v)))
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hnorm_eq, (hinner_v p).2]
      have hDw_le : Dw (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1) ≤ C_D := by
        have h1 := hCD (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1)
        have hd1 : 0 ≤ dist3 (sub3 p.2.1 p.1) (sub3 p.2.2.2 p.1) := Real.sqrt_nonneg _
        have hd2 : 0 ≤ norm3 (sub3 p.2.2.1 p.1) := Real.sqrt_nonneg _
        have hmin : min (Real.exp (-(dist3 (sub3 p.2.1 p.1) (sub3 p.2.2.2 p.1) + norm3 (sub3 p.2.2.1 p.1))))
            (Real.exp (-(dist3 (sub3 p.2.1 p.1) (sub3 p.2.2.1 p.1) + norm3 (sub3 p.2.2.2 p.1)))) ≤ 1 :=
          le_trans (min_le_left _ _) (Real.exp_le_one_iff.mpr (by linarith))
        exact le_trans h1 (by nlinarith)
      have hexp_le : Real.exp (dot3 (q 0) p.2.1 + dot3 (q 1) p.2.2.1 + dot3 (q 2) p.2.2.2 + dot3 (q 3) p.1) ≤ M_exp := by
        apply Real.exp_le_exp.mpr
        linarith [hdot_le (q 0) p.2.1 hp1, hdot_le (q 1) p.2.2.1 hp2, hdot_le (q 2) p.2.2.2 hp3, hdot_le (q 3) p.1 hp4]
      exact mul_le_mul hDw_le hexp_le (Real.exp_pos _).le hCD_nn
  have hfactor : ∀ v : Vec3, (∫ p : Vec3 × (Vec3 × Vec3 × Vec3), Φ (p, v) ∂(μC.prod μ3)) =
      ∏ i : Fin 4, cubeConv Gw (N : ℝ) (q i) v := by
    intro v
    rw [hμ3_eq]
    have hrew : (fun p : Vec3 × (Vec3 × Vec3 × Vec3) => Φ (p, v)) =
        fun p => (Gw (sub3 v p.1) * Real.exp (dot3 (q 3) p.1)) *
          ((Gw (sub3 v p.2.1) * Real.exp (dot3 (q 0) p.2.1)) *
           ((Gw (sub3 v p.2.2.1) * Real.exp (dot3 (q 1) p.2.2.1)) *
            (Gw (sub3 v p.2.2.2) * Real.exp (dot3 (q 2) p.2.2.2)))) := by
      ext p; dsimp only [Φ]; ring
    rw [hrew,
      integral_prod_mul (f := fun x : Vec3 => Gw (sub3 v x) * Real.exp (dot3 (q 3) x))
        (g := fun u : Vec3 × Vec3 × Vec3 => (Gw (sub3 v u.1) * Real.exp (dot3 (q 0) u.1)) *
          ((Gw (sub3 v u.2.1) * Real.exp (dot3 (q 1) u.2.1)) *
           (Gw (sub3 v u.2.2) * Real.exp (dot3 (q 2) u.2.2)))),
      integral_prod_mul (f := fun x : Vec3 => Gw (sub3 v x) * Real.exp (dot3 (q 0) x))
        (g := fun u : Vec3 × Vec3 => (Gw (sub3 v u.1) * Real.exp (dot3 (q 1) u.1)) *
          (Gw (sub3 v u.2) * Real.exp (dot3 (q 2) u.2))),
      integral_prod_mul (f := fun x : Vec3 => Gw (sub3 v x) * Real.exp (dot3 (q 1) x))
        (g := fun x : Vec3 => Gw (sub3 v x) * Real.exp (dot3 (q 2) x)),
      Fin.prod_univ_four]
    unfold cubeConv; dsimp only [μC]; ring
  have hDN_eq : cubeDN Dw q (N : ℝ) = ∫ v : Vec3, ∏ i : Fin 4, cubeConv Gw (N : ℝ) (q i) v := by
    have h1 : cubeDN Dw q (N : ℝ) = ∫ p : Vec3 × (Vec3 × Vec3 × Vec3), ∫ v : Vec3, Φ (p, v) ∂volume ∂(μC.prod μ3) := by
      rw [integral_prod _ hΦ_int.integral_prod_left]
      unfold cubeDN
      refine integral_congr_ae (ae_of_all _ fun x4 => ?_)
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      exact ((hinner_v (x4, u)).2).symm
    rw [h1, integral_integral_swap (f := fun p v => Φ (p, v)) hΦ_int]
    exact integral_congr_ae (ae_of_all _ hfactor)
  rw [hDN_eq]
  have hint_prod : Integrable (fun v : Vec3 => ∏ i : Fin 4, cubeConv Gw (N : ℝ) (q i) v) volume :=
    hΦ_int.integral_prod_right.congr (ae_of_all _ hfactor)
  exact setIntegral_le_integral hint_prod (ae_of_all _ fun v => Finset.prod_nonneg fun i _ =>
    setIntegral_nonneg (measurableSet_cube3 (N : ℝ)) fun x _ => mul_nonneg (Gw_nonneg _) (Real.exp_pos _).le)

private lemma cubeRN_Gw_ge_sqrt_LHS (q : Fin 4 → Vec3) (N : ℕ) (hN : 1 ≤ N) :
    (∫ u in cube3 (N : ℝ), ∏ i : Fin 4, cubeConv Gw (N : ℝ) (q i) u) ≤
      cubeRN ({.p12_34, .p13_24} : Finset Pairing4) Gw q (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by linarith
  have hvol_lt : volume (cube3 (N : ℝ)) < ⊤ := volume_cube3_lt_top (N : ℝ) hN_nn
  have hF_nn : ∀ i u, 0 ≤ cubeConv Gw (N : ℝ) (q i) u := fun i u =>
    setIntegral_nonneg (measurableSet_cube3 (N : ℝ)) fun x _ => mul_nonneg (Gw_nonneg _) (Real.exp_pos _).le
  have hF_ub : ∃ M_F : ℝ, 0 ≤ M_F ∧ ∀ i : Fin 4, ∀ u : Vec3, cubeConv Gw (N : ℝ) (q i) u ≤ M_F := by
    let M_exp : ℝ := Real.exp ((max (max (|((q 0).1)| + |((q 0).2.1)| + |((q 0).2.2)|)
      (|((q 1).1)| + |((q 1).2.1)| + |((q 1).2.2)|))
      (max (|((q 2).1)| + |((q 2).2.1)| + |((q 2).2.2)|)
      (|((q 3).1)| + |((q 3).2.1)| + |((q 3).2.2)|))) * (N : ℝ))
    refine ⟨(2 * (N : ℝ)) ^ 3 * (10001 * M_exp), by positivity, fun i u => ?_⟩
    have hpt : ∀ x ∈ cube3 (N : ℝ), Gw (sub3 u x) * Real.exp (dot3 (q i) x) ≤ 10001 * M_exp := fun x hx => by
      have hG : Gw (sub3 u x) ≤ 10001 := Gw_le_const (sub3 u x)
      have hdot : dot3 (q i) x ≤ (|((q i).1)| + |((q i).2.1)| + |((q i).2.2)|) * (N : ℝ) := by
        have h1 : (q i).1 * x.1 ≤ |((q i).1)| * (N : ℝ) :=
          le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hx.1) (abs_nonneg _))
        have h2 : (q i).2.1 * x.2.1 ≤ |((q i).2.1)| * (N : ℝ) :=
          le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hx.2.1) (abs_nonneg _))
        have h3 : (q i).2.2 * x.2.2 ≤ |((q i).2.2)| * (N : ℝ) :=
          le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hx.2.2) (abs_nonneg _))
        unfold dot3; linarith
      have hmax_i : |((q i).1)| + |((q i).2.1)| + |((q i).2.2)| ≤
          max (max (|((q 0).1)| + |((q 0).2.1)| + |((q 0).2.2)|)
            (|((q 1).1)| + |((q 1).2.1)| + |((q 1).2.2)|))
            (max (|((q 2).1)| + |((q 2).2.1)| + |((q 2).2.2)|)
            (|((q 3).1)| + |((q 3).2.1)| + |((q 3).2.2)|)) := by
        fin_cases i
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      have he : Real.exp (dot3 (q i) x) ≤ M_exp := Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul hG he (Real.exp_pos _).le (by norm_num)
    have hmeas : AEStronglyMeasurable (fun x : Vec3 => Gw (sub3 u x) * Real.exp (dot3 (q i) x))
        (volume.restrict (cube3 (N : ℝ))) :=
      ((Gw_measurable.comp (sub3_meas.comp (measurable_const.prodMk measurable_id))).mul
        (Real.continuous_exp.measurable.comp (by unfold dot3; fun_prop))).aestronglyMeasurable
    have hint : IntegrableOn (fun x : Vec3 => Gw (sub3 u x) * Real.exp (dot3 (q i) x)) (cube3 (N : ℝ)) volume :=
      (integrableOn_const (C := 10001 * M_exp) hvol_lt.ne).mono' hmeas
        ((ae_restrict_mem (measurableSet_cube3 (N : ℝ))).mono fun x hx => by
          rw [Real.norm_of_nonneg (mul_nonneg (Gw_nonneg _) (Real.exp_pos _).le)]; exact hpt x hx)
    calc cubeConv Gw (N : ℝ) (q i) u
        ≤ ∫ _ in cube3 (N : ℝ), (10001 * M_exp) :=
          setIntegral_mono_on hint (integrableOn_const hvol_lt.ne) (measurableSet_cube3 (N : ℝ)) hpt
      _ = (2 * (N : ℝ)) ^ 3 * (10001 * M_exp) := by
          rw [setIntegral_const, smul_eq_mul, volume_cube3_real (N : ℝ) hN_nn]
  obtain ⟨M_F, hMF_nn, hMF⟩ := hF_ub
  have hF_meas : ∀ i : Fin 4, AEStronglyMeasurable (fun u : Vec3 => cubeConv Gw (N : ℝ) (q i) u) volume := by
    intro i
    have hm : Measurable (fun p : Vec3 × Vec3 => Gw (sub3 p.1 p.2) * Real.exp (dot3 (q i) p.2)) :=
      (Gw_measurable.comp sub3_meas).mul
        ((Real.continuous_exp.measurable.comp (by unfold dot3; fun_prop)).comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hpair_ge : ∀ u ∈ cube3 (N : ℝ),
      (∏ i : Fin 4, cubeConv Gw (N : ℝ) (q i) u) ≤
      ∫ v in cube3 (N : ℝ), (Gw (sub3 u v)) ^ 2 * cubePairingH Gw q (N : ℝ) u v .p12_34 := by
    intro u hu
    let seg : ℝ → Set ℝ := fun t => if t ≤ 0 then Icc t (t + 1 / 20) else Icc (t - 1 / 20) t
    let box : Set Vec3 := seg u.1 ×ˢ (seg u.2.1 ×ˢ seg u.2.2)
    have hseg_meas : ∀ t : ℝ, MeasurableSet (seg t) := fun t => by dsimp only [seg]; split_ifs <;> exact measurableSet_Icc
    have hbox_meas : MeasurableSet box := (hseg_meas u.1).prod ((hseg_meas u.2.1).prod (hseg_meas u.2.2))
    have hseg_sub : ∀ t : ℝ, t ∈ Icc (-(N : ℝ)) (N : ℝ) → seg t ⊆ Icc (-(N : ℝ)) (N : ℝ) := by
      intro t ht s hs; dsimp only [seg] at hs; split_ifs at hs <;> constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    have hbox_sub : box ⊆ cube3 (N : ℝ) :=
      prod_mono (hseg_sub u.1 hu.1) (prod_mono (hseg_sub u.2.1 hu.2.1) (hseg_sub u.2.2 hu.2.2))
    have hseg_vol : ∀ t : ℝ, volume (seg t) = ENNReal.ofReal (1 / 20) := fun t => by
      dsimp only [seg]; split_ifs <;> rw [Real.volume_Icc] <;> congr 1 <;> ring
    have hbox_vol : volume.real box = 1 / 8000 := by
      rw [Measure.real_def, Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
        hseg_vol, hseg_vol, hseg_vol, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    have hbox_lt : volume box < ⊤ := lt_of_le_of_lt (measure_mono hbox_sub) hvol_lt
    have hdist_box : ∀ v ∈ box, norm3 (sub3 u v) ≤ 1 / 10 := by
      intro v hv
      have hdiff : ∀ t s : ℝ, s ∈ seg t → |t - s| ≤ 1 / 20 := fun t s hs => by
        dsimp only [seg] at hs; split_ifs at hs <;> exact abs_le.mpr ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      have h1 := hdiff u.1 v.1 hv.1
      have h2 := hdiff u.2.1 v.2.1 hv.2.1
      have h3 := hdiff u.2.2 v.2.2 hv.2.2
      have hsq : normSq3 (sub3 u v) ≤ (1 / 10 : ℝ) ^ 2 := by
        unfold normSq3 dot3 sub3
        have s1 : (u.1 - v.1) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith [abs_le.mp h1]
        have s2 : (u.2.1 - v.2.1) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith [abs_le.mp h2]
        have s3 : (u.2.2 - v.2.2) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith [abs_le.mp h3]
        nlinarith
      unfold norm3
      calc Real.sqrt (normSq3 (sub3 u v)) ≤ Real.sqrt ((1 / 10 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 1 / 10 := Real.sqrt_sq (by norm_num)
    have hpt_box : ∀ v ∈ box, 62500 * (∏ i : Fin 4, cubeConv Gw (N : ℝ) (q i) u) ≤
        (Gw (sub3 u v)) ^ 2 * cubePairingH Gw q (N : ℝ) u v .p12_34 := by
      intro v hv
      have hd := hdist_box v hv
      have hG2 : (2500 : ℝ) ^ 2 ≤ (Gw (sub3 u v)) ^ 2 := by
        have hexp_m1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
          have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
          have hsq : Real.exp (-1) = Real.exp (-(1 / 2 : ℝ)) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
          rw [hsq]; nlinarith
        have hG_lb : (2500 : ℝ) ≤ Gw (sub3 u v) := by
          unfold Gw
          have h0_nn : 0 ≤ Gw0 (sub3 u v) :=
            le_trans (by have : 0 ≤ norm3 (sub3 u v) := Real.sqrt_nonneg _; have := Real.pi_pos; positivity) (Gw0_bounds _).1
          have he : Real.exp (-1) ≤ Real.exp (-10 * norm3 (sub3 u v)) := Real.exp_le_exp.mpr (by linarith)
          linarith
        exact pow_le_pow_left₀ (by norm_num) hG_lb 2
      have hconv_lb : ∀ i : Fin 4, (1 / 10 : ℝ) * cubeConv Gw (N : ℝ) (q i) u ≤ cubeConv Gw (N : ℝ) (q i) v := by
        intro i
        unfold cubeConv
        rw [← integral_const_mul]
        have hint_u : IntegrableOn (fun x : Vec3 => Gw (sub3 u x) * Real.exp (dot3 (q i) x)) (cube3 (N : ℝ)) volume :=
          (integrableOn_const (C := 10001 * Real.exp ((|((q i).1)| + |((q i).2.1)| + |((q i).2.2)|) * (N : ℝ))) hvol_lt.ne).mono'
            (((Gw_measurable.comp (sub3_meas.comp (measurable_const.prodMk measurable_id))).mul
              (Real.continuous_exp.measurable.comp (by unfold dot3; fun_prop))).aestronglyMeasurable)
            ((ae_restrict_mem (measurableSet_cube3 (N : ℝ))).mono fun x hx => by
              rw [Real.norm_of_nonneg (mul_nonneg (Gw_nonneg _) (Real.exp_pos _).le)]
              have hG : Gw (sub3 u x) ≤ 10001 := Gw_le_const (sub3 u x)
              have hdot : dot3 (q i) x ≤ (|((q i).1)| + |((q i).2.1)| + |((q i).2.2)|) * (N : ℝ) := by
                have h1 : (q i).1 * x.1 ≤ |((q i).1)| * (N : ℝ) :=
                  le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hx.1) (abs_nonneg _))
                have h2 : (q i).2.1 * x.2.1 ≤ |((q i).2.1)| * (N : ℝ) :=
                  le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hx.2.1) (abs_nonneg _))
                have h3 : (q i).2.2 * x.2.2 ≤ |((q i).2.2)| * (N : ℝ) :=
                  le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hx.2.2) (abs_nonneg _))
                unfold dot3; linarith
              exact mul_le_mul hG (Real.exp_le_exp.mpr hdot) (Real.exp_pos _).le (by norm_num))
        have hint_v : IntegrableOn (fun x : Vec3 => Gw (sub3 v x) * Real.exp (dot3 (q i) x)) (cube3 (N : ℝ)) volume :=
          (integrableOn_const (C := 10001 * Real.exp ((|((q i).1)| + |((q i).2.1)| + |((q i).2.2)|) * (N : ℝ))) hvol_lt.ne).mono'
            (((Gw_measurable.comp (sub3_meas.comp (measurable_const.prodMk measurable_id))).mul
              (Real.continuous_exp.measurable.comp (by unfold dot3; fun_prop))).aestronglyMeasurable)
            ((ae_restrict_mem (measurableSet_cube3 (N : ℝ))).mono fun x hx => by
              rw [Real.norm_of_nonneg (mul_nonneg (Gw_nonneg _) (Real.exp_pos _).le)]
              have hG : Gw (sub3 v x) ≤ 10001 := Gw_le_const (sub3 v x)
              have hdot : dot3 (q i) x ≤ (|((q i).1)| + |((q i).2.1)| + |((q i).2.2)|) * (N : ℝ) := by
                have h1 : (q i).1 * x.1 ≤ |((q i).1)| * (N : ℝ) :=
                  le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hx.1) (abs_nonneg _))
                have h2 : (q i).2.1 * x.2.1 ≤ |((q i).2.1)| * (N : ℝ) :=
                  le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hx.2.1) (abs_nonneg _))
                have h3 : (q i).2.2 * x.2.2 ≤ |((q i).2.2)| * (N : ℝ) :=
                  le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hx.2.2) (abs_nonneg _))
                unfold dot3; linarith
              exact mul_le_mul hG (Real.exp_le_exp.mpr hdot) (Real.exp_pos _).le (by norm_num))
        refine setIntegral_mono_on (hint_u.const_mul _) hint_v (measurableSet_cube3 (N : ℝ)) fun x _ => ?_
        have := mul_le_mul_of_nonneg_right (Gw_harnack u v x hd) (Real.exp_pos (dot3 (q i) x)).le
        linarith
      have hH_lb : (1 / 100 : ℝ) * (∏ i : Fin 4, cubeConv Gw (N : ℝ) (q i) u) ≤
          cubePairingH Gw q (N : ℝ) u v .p12_34 := by
        unfold cubePairingH cubeH
        rw [Fin.prod_univ_four]
        have h1 : cubeConv Gw (N : ℝ) (q 0) u * ((1 / 10 : ℝ) * cubeConv Gw (N : ℝ) (q 1) u) ≤
            cubeConv Gw (N : ℝ) (q 0) u * cubeConv Gw (N : ℝ) (q 1) v +
            cubeConv Gw (N : ℝ) (q 0) v * cubeConv Gw (N : ℝ) (q 1) u := by
          have ha := mul_le_mul_of_nonneg_left (hconv_lb 1) (hF_nn 0 u)
          have hb : 0 ≤ cubeConv Gw (N : ℝ) (q 0) v * cubeConv Gw (N : ℝ) (q 1) u := mul_nonneg (hF_nn 0 v) (hF_nn 1 u)
          linarith
        have h2 : cubeConv Gw (N : ℝ) (q 2) u * ((1 / 10 : ℝ) * cubeConv Gw (N : ℝ) (q 3) u) ≤
            cubeConv Gw (N : ℝ) (q 2) u * cubeConv Gw (N : ℝ) (q 3) v +
            cubeConv Gw (N : ℝ) (q 2) v * cubeConv Gw (N : ℝ) (q 3) u := by
          have ha := mul_le_mul_of_nonneg_left (hconv_lb 3) (hF_nn 2 u)
          have hb : 0 ≤ cubeConv Gw (N : ℝ) (q 2) v * cubeConv Gw (N : ℝ) (q 3) u := mul_nonneg (hF_nn 2 v) (hF_nn 3 u)
          linarith
        have hmul := mul_le_mul h1 h2 (mul_nonneg (hF_nn 2 u) (mul_nonneg (by norm_num) (hF_nn 3 u)))
          (add_nonneg (mul_nonneg (hF_nn 0 u) (hF_nn 1 v)) (mul_nonneg (hF_nn 0 v) (hF_nn 1 u)))
        linarith
      have hmul := mul_le_mul hG2 hH_lb (mul_nonneg (by norm_num) (Finset.prod_nonneg fun i _ => hF_nn i u)) (sq_nonneg _)
      linarith
    have hint_v : IntegrableOn (fun v : Vec3 => (Gw (sub3 u v)) ^ 2 * cubePairingH Gw q (N : ℝ) u v .p12_34)
        (cube3 (N : ℝ)) volume := by
      have hmeas : AEStronglyMeasurable (fun v : Vec3 => (Gw (sub3 u v)) ^ 2 * cubePairingH Gw q (N : ℝ) u v .p12_34)
          (volume.restrict (cube3 (N : ℝ))) := by
        have h1 : AEStronglyMeasurable (fun v : Vec3 => (Gw (sub3 u v)) ^ 2) (volume.restrict (cube3 (N : ℝ))) :=
          ((Gw_measurable.comp (sub3_meas.comp (measurable_const.prodMk measurable_id))).pow_const 2).aestronglyMeasurable
        have hH : ∀ i j : Fin 4, AEStronglyMeasurable (fun v : Vec3 => cubeH Gw q (N : ℝ) i j u v)
            (volume.restrict (cube3 (N : ℝ))) := fun i j =>
          (aestronglyMeasurable_const.mul ((hF_meas j).mono_measure Measure.restrict_le_self)).add
          (((hF_meas i).mono_measure Measure.restrict_le_self).mul aestronglyMeasurable_const)
        exact h1.mul ((hH 0 1).mul (hH 2 3))
      refine (integrableOn_const (C := (10001 : ℝ) ^ 2 * (4 * M_F ^ 4)) hvol_lt.ne).mono' hmeas
        (ae_of_all _ fun v => ?_)
      have hG_le : Gw (sub3 u v) ≤ 10001 := Gw_le_const (sub3 u v)
      have hP_nn : 0 ≤ cubePairingH Gw q (N : ℝ) u v .p12_34 := by
        unfold cubePairingH cubeH
        exact mul_nonneg (add_nonneg (mul_nonneg (hF_nn 0 u) (hF_nn 1 v)) (mul_nonneg (hF_nn 0 v) (hF_nn 1 u)))
          (add_nonneg (mul_nonneg (hF_nn 2 u) (hF_nn 3 v)) (mul_nonneg (hF_nn 2 v) (hF_nn 3 u)))
      have hP_le : cubePairingH Gw q (N : ℝ) u v .p12_34 ≤ 4 * M_F ^ 4 := by
        unfold cubePairingH cubeH
        have h1 : cubeConv Gw (N : ℝ) (q 0) u * cubeConv Gw (N : ℝ) (q 1) v +
            cubeConv Gw (N : ℝ) (q 0) v * cubeConv Gw (N : ℝ) (q 1) u ≤ 2 * M_F ^ 2 := by
          have ha := mul_le_mul (hMF 0 u) (hMF 1 v) (hF_nn 1 v) hMF_nn
          have hb := mul_le_mul (hMF 0 v) (hMF 1 u) (hF_nn 1 u) hMF_nn
          nlinarith
        have h2 : cubeConv Gw (N : ℝ) (q 2) u * cubeConv Gw (N : ℝ) (q 3) v +
            cubeConv Gw (N : ℝ) (q 2) v * cubeConv Gw (N : ℝ) (q 3) u ≤ 2 * M_F ^ 2 := by
          have ha := mul_le_mul (hMF 2 u) (hMF 3 v) (hF_nn 3 v) hMF_nn
          have hb := mul_le_mul (hMF 2 v) (hMF 3 u) (hF_nn 3 u) hMF_nn
          nlinarith
        have hmul := mul_le_mul h1 h2 (add_nonneg (mul_nonneg (hF_nn 2 u) (hF_nn 3 v)) (mul_nonneg (hF_nn 2 v) (hF_nn 3 u))) (by positivity)
        linarith
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hP_nn)]
      exact mul_le_mul (pow_le_pow_left₀ (Gw_nonneg _) hG_le 2) hP_le hP_nn (by positivity)
    have hbox_int := setIntegral_mono_on (integrableOn_const hbox_lt.ne) (hint_v.mono_set hbox_sub) hbox_meas hpt_box
    rw [setIntegral_const, smul_eq_mul, hbox_vol] at hbox_int
    have hset_mono : (∫ v in box, (Gw (sub3 u v)) ^ 2 * cubePairingH Gw q (N : ℝ) u v .p12_34) ≤
        ∫ v in cube3 (N : ℝ), (Gw (sub3 u v)) ^ 2 * cubePairingH Gw q (N : ℝ) u v .p12_34 :=
      setIntegral_mono_set hint_v (ae_of_all _ fun v => mul_nonneg (sq_nonneg _) (by
        unfold cubePairingH cubeH
        exact mul_nonneg (add_nonneg (mul_nonneg (hF_nn 0 u) (hF_nn 1 v)) (mul_nonneg (hF_nn 0 v) (hF_nn 1 u)))
          (add_nonneg (mul_nonneg (hF_nn 2 u) (hF_nn 3 v)) (mul_nonneg (hF_nn 2 v) (hF_nn 3 u))))) hbox_sub.eventuallyLE
    have hprod_nn : 0 ≤ ∏ i : Fin 4, cubeConv Gw (N : ℝ) (q i) u := Finset.prod_nonneg fun i _ => hF_nn i u
    linarith
  have hint_lhs : IntegrableOn (fun u : Vec3 => ∏ i : Fin 4, cubeConv Gw (N : ℝ) (q i) u) (cube3 (N : ℝ)) volume := by
    have hmeas : AEStronglyMeasurable (fun u : Vec3 => ∏ i : Fin 4, cubeConv Gw (N : ℝ) (q i) u)
        (volume.restrict (cube3 (N : ℝ))) := by
      rw [show (fun u : Vec3 => ∏ i : Fin 4, cubeConv Gw (N : ℝ) (q i) u) =
          fun u => cubeConv Gw (N : ℝ) (q 0) u * (cubeConv Gw (N : ℝ) (q 1) u *
            (cubeConv Gw (N : ℝ) (q 2) u * cubeConv Gw (N : ℝ) (q 3) u)) by
            ext u; rw [Fin.prod_univ_four]; ring]
      exact ((hF_meas 0).mono_measure Measure.restrict_le_self).mul
        (((hF_meas 1).mono_measure Measure.restrict_le_self).mul
          (((hF_meas 2).mono_measure Measure.restrict_le_self).mul
            ((hF_meas 3).mono_measure Measure.restrict_le_self)))
    refine (integrableOn_const (C := M_F ^ 4) hvol_lt.ne).mono' hmeas (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hF_nn i u), Fin.prod_univ_four]
    have h12 := mul_le_mul (hMF 0 u) (hMF 1 u) (hF_nn 1 u) hMF_nn
    have h123 := mul_le_mul h12 (hMF 2 u) (hF_nn 2 u) (by positivity)
    have h1234 := mul_le_mul h123 (hMF 3 u) (hF_nn 3 u) (by positivity)
    linarith
  have hint_rhs : IntegrableOn (fun u : Vec3 => ∫ v in cube3 (N : ℝ),
      (Gw (sub3 u v)) ^ 2 * cubePairingH Gw q (N : ℝ) u v .p12_34) (cube3 (N : ℝ)) volume := by
    have hmeas2 : AEStronglyMeasurable (fun p : Vec3 × Vec3 =>
        (Gw (sub3 p.1 p.2)) ^ 2 * cubePairingH Gw q (N : ℝ) p.1 p.2 .p12_34)
        (volume.prod (volume.restrict (cube3 (N : ℝ)))) := by
      have h1 : AEStronglyMeasurable (fun p : Vec3 × Vec3 => (Gw (sub3 p.1 p.2)) ^ 2)
          (volume.prod (volume.restrict (cube3 (N : ℝ)))) :=
        ((Gw_measurable.comp sub3_meas).pow_const 2).aestronglyMeasurable
      have hH : ∀ i j : Fin 4, AEStronglyMeasurable (fun p : Vec3 × Vec3 => cubeH Gw q (N : ℝ) i j p.1 p.2)
          (volume.prod (volume.restrict (cube3 (N : ℝ)))) := fun i j =>
        (((hF_meas i).comp_fst).mul (((hF_meas j).mono_measure Measure.restrict_le_self).comp_snd)).add
        ((((hF_meas i).mono_measure Measure.restrict_le_self).comp_snd).mul ((hF_meas j).comp_fst))
      exact h1.mul ((hH 0 1).mul (hH 2 3))
    refine (integrableOn_const (C := (2 * (N : ℝ)) ^ 3 * ((10001 : ℝ) ^ 2 * (4 * M_F ^ 4))) hvol_lt.ne).mono'
      (hmeas2.integral_prod_right'.mono_measure Measure.restrict_le_self) (ae_of_all _ fun u => ?_)
    have hnn_int : 0 ≤ ∫ v in cube3 (N : ℝ), (Gw (sub3 u v)) ^ 2 * cubePairingH Gw q (N : ℝ) u v .p12_34 :=
      setIntegral_nonneg (measurableSet_cube3 (N : ℝ)) fun v _ => mul_nonneg (sq_nonneg _) (by
        unfold cubePairingH cubeH
        exact mul_nonneg (add_nonneg (mul_nonneg (hF_nn 0 u) (hF_nn 1 v)) (mul_nonneg (hF_nn 0 v) (hF_nn 1 u)))
          (add_nonneg (mul_nonneg (hF_nn 2 u) (hF_nn 3 v)) (mul_nonneg (hF_nn 2 v) (hF_nn 3 u))))
    rw [Real.norm_of_nonneg hnn_int]
    have hpt_u : ∀ v ∈ cube3 (N : ℝ), (Gw (sub3 u v)) ^ 2 * cubePairingH Gw q (N : ℝ) u v .p12_34 ≤
        (10001 : ℝ) ^ 2 * (4 * M_F ^ 4) := fun v _ => by
      have hG_le : Gw (sub3 u v) ≤ 10001 := Gw_le_const (sub3 u v)
      have hP_nn : 0 ≤ cubePairingH Gw q (N : ℝ) u v .p12_34 := by
        unfold cubePairingH cubeH
        exact mul_nonneg (add_nonneg (mul_nonneg (hF_nn 0 u) (hF_nn 1 v)) (mul_nonneg (hF_nn 0 v) (hF_nn 1 u)))
          (add_nonneg (mul_nonneg (hF_nn 2 u) (hF_nn 3 v)) (mul_nonneg (hF_nn 2 v) (hF_nn 3 u)))
      have hP_le : cubePairingH Gw q (N : ℝ) u v .p12_34 ≤ 4 * M_F ^ 4 := by
        unfold cubePairingH cubeH
        have h1 : cubeConv Gw (N : ℝ) (q 0) u * cubeConv Gw (N : ℝ) (q 1) v +
            cubeConv Gw (N : ℝ) (q 0) v * cubeConv Gw (N : ℝ) (q 1) u ≤ 2 * M_F ^ 2 := by
          have ha := mul_le_mul (hMF 0 u) (hMF 1 v) (hF_nn 1 v) hMF_nn
          have hb := mul_le_mul (hMF 0 v) (hMF 1 u) (hF_nn 1 u) hMF_nn
          nlinarith
        have h2 : cubeConv Gw (N : ℝ) (q 2) u * cubeConv Gw (N : ℝ) (q 3) v +
            cubeConv Gw (N : ℝ) (q 2) v * cubeConv Gw (N : ℝ) (q 3) u ≤ 2 * M_F ^ 2 := by
          have ha := mul_le_mul (hMF 2 u) (hMF 3 v) (hF_nn 3 v) hMF_nn
          have hb := mul_le_mul (hMF 2 v) (hMF 3 u) (hF_nn 3 u) hMF_nn
          nlinarith
        have hmul := mul_le_mul h1 h2 (add_nonneg (mul_nonneg (hF_nn 2 u) (hF_nn 3 v)) (mul_nonneg (hF_nn 2 v) (hF_nn 3 u))) (by positivity)
        linarith
      exact mul_le_mul (pow_le_pow_left₀ (Gw_nonneg _) hG_le 2) hP_le hP_nn (by positivity)
    have hint_v' : IntegrableOn (fun v : Vec3 => (Gw (sub3 u v)) ^ 2 * cubePairingH Gw q (N : ℝ) u v .p12_34)
        (cube3 (N : ℝ)) volume := by
      have h1 : AEStronglyMeasurable (fun v : Vec3 => (Gw (sub3 u v)) ^ 2) (volume.restrict (cube3 (N : ℝ))) :=
        ((Gw_measurable.comp (sub3_meas.comp (measurable_const.prodMk measurable_id))).pow_const 2).aestronglyMeasurable
      have hH : ∀ i j : Fin 4, AEStronglyMeasurable (fun v : Vec3 => cubeH Gw q (N : ℝ) i j u v)
          (volume.restrict (cube3 (N : ℝ))) := fun i j =>
        (aestronglyMeasurable_const.mul ((hF_meas j).mono_measure Measure.restrict_le_self)).add
        (((hF_meas i).mono_measure Measure.restrict_le_self).mul aestronglyMeasurable_const)
      exact (integrableOn_const (C := (10001 : ℝ) ^ 2 * (4 * M_F ^ 4)) hvol_lt.ne).mono'
        (h1.mul ((hH 0 1).mul (hH 2 3))) ((ae_restrict_mem (measurableSet_cube3 (N : ℝ))).mono fun v hv => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by
            unfold cubePairingH cubeH
            exact mul_nonneg (add_nonneg (mul_nonneg (hF_nn 0 u) (hF_nn 1 v)) (mul_nonneg (hF_nn 0 v) (hF_nn 1 u)))
              (add_nonneg (mul_nonneg (hF_nn 2 u) (hF_nn 3 v)) (mul_nonneg (hF_nn 2 v) (hF_nn 3 u)))))]
          exact hpt_u v hv)
    calc ∫ v in cube3 (N : ℝ), (Gw (sub3 u v)) ^ 2 * cubePairingH Gw q (N : ℝ) u v .p12_34
        ≤ ∫ _ in cube3 (N : ℝ), ((10001 : ℝ) ^ 2 * (4 * M_F ^ 4)) :=
          setIntegral_mono_on hint_v' (integrableOn_const hvol_lt.ne) (measurableSet_cube3 (N : ℝ)) hpt_u
      _ = (2 * (N : ℝ)) ^ 3 * ((10001 : ℝ) ^ 2 * (4 * M_F ^ 4)) := by
          rw [setIntegral_const, smul_eq_mul, volume_cube3_real (N : ℝ) hN_nn]
  have h12 := setIntegral_mono_on hint_lhs hint_rhs (measurableSet_cube3 (N : ℝ)) hpair_ge
  have h13_nn : 0 ≤ ∫ u in cube3 (N : ℝ), ∫ v in cube3 (N : ℝ),
      (Gw (sub3 u v)) ^ 2 * cubePairingH Gw q (N : ℝ) u v .p13_24 :=
    setIntegral_nonneg (measurableSet_cube3 (N : ℝ)) fun u _ =>
      setIntegral_nonneg (measurableSet_cube3 (N : ℝ)) fun v _ => mul_nonneg (sq_nonneg _) (by
        unfold cubePairingH cubeH
        exact mul_nonneg (add_nonneg (mul_nonneg (hF_nn 0 u) (hF_nn 2 v)) (mul_nonneg (hF_nn 0 v) (hF_nn 2 u)))
          (add_nonneg (mul_nonneg (hF_nn 1 u) (hF_nn 3 v)) (mul_nonneg (hF_nn 1 v) (hF_nn 3 u))))
  have hsum : cubeRN ({.p12_34, .p13_24} : Finset Pairing4) Gw q (N : ℝ) =
      (∫ u in cube3 (N : ℝ), ∫ v in cube3 (N : ℝ), (Gw (sub3 u v)) ^ 2 * cubePairingH Gw q (N : ℝ) u v .p12_34) +
      (∫ u in cube3 (N : ℝ), ∫ v in cube3 (N : ℝ), (Gw (sub3 u v)) ^ 2 * cubePairingH Gw q (N : ℝ) u v .p13_24) := by
    unfold cubeRN; rw [Finset.sum_pair (by decide)]
  linarith


/-! ### Section A: Smooth Compactly Supported Radial Bump `bw` Normalized on `{|a| = 1}` -/

private noncomputable def bump1D : ContDiffBump (0 : ℝ) :=
  ⟨1 / 16, 1 / 9, by norm_num, by norm_num⟩

private noncomputable def b0w (x : Vec3) : ℝ := bump1D (normSq3 x)

private lemma b0w_contDiff : ContDiff ℝ ∞ b0w := by
  have hsq : ContDiff ℝ ∞ (fun x : Vec3 => normSq3 x) := by
    unfold normSq3 dot3; fun_prop
  exact bump1D.contDiff.comp hsq

private lemma b0w_nonneg (x : Vec3) : 0 ≤ b0w x := bump1D.nonneg

private lemma b0w_zero_of_norm_ge (x : Vec3) (hx : 1 / 3 ≤ norm3 x) : b0w x = 0 := by
  unfold b0w
  apply bump1D.zero_of_le_dist
  rw [Real.dist_eq, sub_zero]
  have hnsq_nn : 0 ≤ normSq3 x := by unfold normSq3 dot3; nlinarith
  rw [abs_of_nonneg hnsq_nn]
  have hsq : norm3 x ^ 2 = normSq3 x := Real.sq_sqrt hnsq_nn
  change (1 / 9 : ℝ) ≤ normSq3 x
  nlinarith

private lemma b0w_one_of_norm_le (x : Vec3) (hx : norm3 x ≤ 1 / 4) : b0w x = 1 := by
  unfold b0w
  apply bump1D.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  have hnsq_nn : 0 ≤ normSq3 x := by unfold normSq3 dot3; nlinarith
  rw [abs_of_nonneg hnsq_nn]
  have hsq : norm3 x ^ 2 = normSq3 x := Real.sq_sqrt hnsq_nn
  have hnn : 0 ≤ norm3 x := Real.sqrt_nonneg _
  change normSq3 x ≤ (1 / 16 : ℝ)
  nlinarith

private lemma isCompact_cube3 (R : ℝ) : IsCompact (cube3 R) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private lemma b0w_hasCompactSupport : HasCompactSupport b0w := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_cube3 (1 / 3)) ?_
  intro x hx
  have hlt : norm3 x < 1 / 3 := by
    by_contra hge; push Not at hge
    exact hx (b0w_zero_of_norm_ge x hge)
  have hnsq_nn : 0 ≤ normSq3 x := by unfold normSq3 dot3; nlinarith
  have hsq : normSq3 x ≤ (1 / 3 : ℝ) ^ 2 := by
    have h1 : norm3 x ^ 2 = normSq3 x := Real.sq_sqrt hnsq_nn
    have hnn : 0 ≤ norm3 x := Real.sqrt_nonneg _
    nlinarith
  unfold normSq3 dot3 at hsq
  have h1 : |x.1| ≤ 1 / 3 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2], by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2]⟩
  have h2 : |x.2.1| ≤ 1 / 3 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg x.1, sq_nonneg x.2.2], by nlinarith [sq_nonneg x.1, sq_nonneg x.2.2]⟩
  have h3 : |x.2.2| ≤ 1 / 3 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1], by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1]⟩
  exact ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩

/-- Measurable equivalence `Vec3 ≃ᵐ (Fin 3 → ℝ)`. -/
private def vec3ToFin3 : Vec3 ≃ᵐ (Fin 3 → ℝ) where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv x := by rcases x with ⟨a, b, c⟩; rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  measurable_invFun :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))

private lemma measurePreserving_vec3ToFin3 : MeasurePreserving vec3ToFin3 volume volume := by
  refine ⟨vec3ToFin3.measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply vec3ToFin3.measurable (MeasurableSet.univ_pi hs)]
  have hpre : vec3ToFin3 ⁻¹' (Set.univ.pi s) = s 0 ×ˢ (s 1 ×ˢ s 2) := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      vec3ToFin3, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
  rw [hpre, Fin.prod_univ_three]
  simp only [Measure.volume_eq_prod, Measure.prod_prod]
  ac_rfl

/-- Orthogonal Householder 3×3 matrix mapping `e₁ = (1, 0, 0)` to any unit vector `a`. -/
private noncomputable def householderMat (a : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s : ℝ := if a.1 ≤ 0 then 1 else -1
  let d : ℝ := 2 * (1 - s * a.1)
  let v : Fin 3 → ℝ := ![a.1 - s, a.2.1, a.2.2]
  Matrix.of fun i j => s * ((if i = j then 1 else 0) - (2 / d) * v i * v j)

private lemma householder_props (a : Vec3) (ha : norm3 a = 1) :
    let Q := householderMat a
    Q * Q = 1 ∧ |Q.det| = 1 ∧
    (∀ y : Vec3, dot3 a (vec3ToFin3.symm (Q.mulVec (vec3ToFin3 y))) = y.1) ∧
    (∀ y : Vec3, normSq3 (vec3ToFin3.symm (Q.mulVec (vec3ToFin3 y))) = normSq3 y) := by
  intro Q
  have hnsq : a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2 = 1 := by
    have h1 := congrArg (fun t => t ^ 2) ha
    dsimp only [norm3] at h1
    rw [Real.sq_sqrt (by unfold normSq3 dot3; nlinarith), one_pow] at h1
    unfold normSq3 dot3 at h1; linarith
  set s : ℝ := if a.1 ≤ 0 then 1 else -1
  set d : ℝ := 2 * (1 - s * a.1)
  set v : Fin 3 → ℝ := ![a.1 - s, a.2.1, a.2.2]
  have hs2 : s ^ 2 = 1 := by by_cases h : a.1 ≤ 0 <;> simp [s, h]
  have hd_pos : 0 < d := by
    by_cases h : a.1 ≤ 0 <;> simp only [d, s, h, ↓reduceIte] <;> linarith
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hv_sq : ∑ j : Fin 3, v j * v j = d := by
    simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, d]
    nlinarith [hnsq, hs2]
  have hQ_apply : ∀ i j : Fin 3, Q i j = s * ((if i = j then 1 else 0) - (2 / d) * v i * v j) :=
    fun _ _ => rfl
  have hQQ : Q * Q = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hss : s * s = 1 := by nlinarith [hs2]
    have hsum_eq : ∑ j : Fin 3, Q i j * Q j k =
        (∑ j : Fin 3, if i = j then (if j = k then (1 : ℝ) else 0) else 0) -
        (2 / d) * (∑ j : Fin 3, if i = j then v j * v k else 0) -
        (2 / d) * (∑ j : Fin 3, if j = k then v i * v j else 0) +
        (4 / d ^ 2) * v i * v k * (∑ j : Fin 3, v j * v j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hQ_apply i j, hQ_apply j k]
      have hfactor : s * ((if i = j then (1 : ℝ) else 0) - 2 / d * v i * v j) *
          (s * ((if j = k then (1 : ℝ) else 0) - 2 / d * v j * v k)) =
          (s * s) * (((if i = j then (1 : ℝ) else 0) - 2 / d * v i * v j) *
            ((if j = k then (1 : ℝ) else 0) - 2 / d * v j * v k)) := by ring
      rw [hfactor, hss, one_mul]
      by_cases hij : i = j
      · subst hij
        by_cases hjk : i = k
        · subst hjk; simp; field_simp [hd_ne]; ring
        · simp [hjk]; field_simp [hd_ne]; ring
      · by_cases hjk : j = k
        · subst hjk; simp [hij]; field_simp [hd_ne]; ring
        · simp [hij, hjk]; field_simp [hd_ne]; ring
    rw [hsum_eq, hv_sq]
    have h1 : (∑ j : Fin 3, if i = j then (if j = k then (1 : ℝ) else 0) else 0) = if i = k then 1 else 0 := by
      simp
    have h2 : (∑ j : Fin 3, if i = j then v j * v k else 0) = v i * v k := by simp
    have h3 : (∑ j : Fin 3, if j = k then v i * v j else 0) = v i * v k := by simp
    rw [h1, h2, h3]
    field_simp [hd_ne]; ring
  have hdet_abs : |Q.det| = 1 := by
    have h1 : Q.det * Q.det = 1 := by rw [← Matrix.det_mul, hQQ, Matrix.det_one]
    have h2 : |Q.det| ^ 2 = 1 := by rw [sq_abs, sq, h1]
    nlinarith [abs_nonneg Q.det]
  have hQ_vec : ∀ y : Vec3, ∀ i : Fin 3,
      Q.mulVec (vec3ToFin3 y) i =
        s * (vec3ToFin3 y i - (2 / d) * (∑ j : Fin 3, v j * vec3ToFin3 y j) * v i) := by
    intro y i
    rw [Matrix.mulVec, dotProduct]
    have hrew : (∑ j : Fin 3, Q i j * vec3ToFin3 y j) =
        (∑ j : Fin 3, s * (if i = j then vec3ToFin3 y j else 0)) -
          ∑ j : Fin 3, s * ((2 / d) * v i * v j * vec3ToFin3 y j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hQ_apply i j]
      by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> ring
    have h1 : (∑ j : Fin 3, s * (if i = j then vec3ToFin3 y j else 0)) = s * vec3ToFin3 y i := by
      rw [← Finset.mul_sum]; simp
    have h2 : (∑ j : Fin 3, s * ((2 / d) * v i * v j * vec3ToFin3 y j)) =
        s * ((2 / d) * (∑ j : Fin 3, v j * vec3ToFin3 y j) * v i) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, h1, h2]; ring
  refine ⟨hQQ, hdet_abs, ?_, ?_⟩
  · intro y
    set vy : ℝ := ∑ j : Fin 3, v j * vec3ToFin3 y j
    have hvy_def : vy = (a.1 - s) * y.1 + a.2.1 * y.2.1 + a.2.2 * y.2.2 := by
      simp only [vy, Fin.sum_univ_three, v, vec3ToFin3, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h0 := hQ_vec y 0; have h1 := hQ_vec y 1; have h2 := hQ_vec y 2
    change a.1 * Q.mulVec (vec3ToFin3 y) 0 + a.2.1 * Q.mulVec (vec3ToFin3 y) 1 +
      a.2.2 * Q.mulVec (vec3ToFin3 y) 2 = y.1
    rw [h0, h1, h2]
    change a.1 * (s * (y.1 - 2 / d * vy * (a.1 - s))) +
      a.2.1 * (s * (y.2.1 - 2 / d * vy * a.2.1)) +
      a.2.2 * (s * (y.2.2 - 2 / d * vy * a.2.2)) = y.1
    have hsum_a : a.1 * (a.1 - s) + a.2.1 * a.2.1 + a.2.2 * a.2.2 = 1 - s * a.1 := by nlinarith [hnsq]
    have hss : s * s = 1 := by nlinarith [hs2]
    have hlin : a.1 * y.1 + a.2.1 * y.2.1 + a.2.2 * y.2.2 = vy + s * y.1 := by linarith [hvy_def]
    calc a.1 * (s * (y.1 - 2 / d * vy * (a.1 - s))) +
          a.2.1 * (s * (y.2.1 - 2 / d * vy * a.2.1)) +
          a.2.2 * (s * (y.2.2 - 2 / d * vy * a.2.2))
        = s * ((a.1 * y.1 + a.2.1 * y.2.1 + a.2.2 * y.2.2) -
            (2 / d) * vy * (a.1 * (a.1 - s) + a.2.1 * a.2.1 + a.2.2 * a.2.2)) := by ring
      _ = s * ((vy + s * y.1) - (2 / d) * vy * (1 - s * a.1)) := by rw [hlin, hsum_a]
      _ = (s * s) * y.1 + s * vy * (1 - (2 * (1 - s * a.1)) / d) := by ring
      _ = y.1 := by rw [hss, one_mul, div_self hd_ne]; ring
  · intro y
    set vy : ℝ := ∑ j : Fin 3, v j * vec3ToFin3 y j
    have hvy_def : vy = (a.1 - s) * y.1 + a.2.1 * y.2.1 + a.2.2 * y.2.2 := by
      simp only [vy, Fin.sum_univ_three, v, vec3ToFin3, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h0 := hQ_vec y 0; have h1 := hQ_vec y 1; have h2 := hQ_vec y 2
    change Q.mulVec (vec3ToFin3 y) 0 * Q.mulVec (vec3ToFin3 y) 0 +
      Q.mulVec (vec3ToFin3 y) 1 * Q.mulVec (vec3ToFin3 y) 1 +
      Q.mulVec (vec3ToFin3 y) 2 * Q.mulVec (vec3ToFin3 y) 2 =
      y.1 * y.1 + y.2.1 * y.2.1 + y.2.2 * y.2.2
    rw [h0, h1, h2]
    change (s * (y.1 - 2 / d * vy * (a.1 - s))) * (s * (y.1 - 2 / d * vy * (a.1 - s))) +
      (s * (y.2.1 - 2 / d * vy * a.2.1)) * (s * (y.2.1 - 2 / d * vy * a.2.1)) +
      (s * (y.2.2 - 2 / d * vy * a.2.2)) * (s * (y.2.2 - 2 / d * vy * a.2.2)) =
      y.1 * y.1 + y.2.1 * y.2.1 + y.2.2 * y.2.2
    have hv_sum : (a.1 - s) ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2 = d := by
      have h := hv_sq
      simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h
      linarith
    have hss : s * s = 1 := by nlinarith [hs2]
    calc _ = (s * s) * ((y.1 * y.1 + y.2.1 * y.2.1 + y.2.2 * y.2.2) -
              (4 / d) * vy * ((a.1 - s) * y.1 + a.2.1 * y.2.1 + a.2.2 * y.2.2) +
              (4 / d ^ 2) * vy ^ 2 * ((a.1 - s) ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2)) := by
            field_simp [hd_ne]; ring
      _ = (y.1 * y.1 + y.2.1 * y.2.1 + y.2.2 * y.2.2) - (4 / d) * vy * vy + (4 / d ^ 2) * vy ^ 2 * d := by
            rw [hss, one_mul, ← hvy_def, hv_sum]
      _ = y.1 * y.1 + y.2.1 * y.2.1 + y.2.2 * y.2.2 := by
            have hcan : (4 / d ^ 2) * vy ^ 2 * d = (4 / d) * vy * vy := by
              field_simp [hd_ne]
            rw [hcan]; ring

private lemma b0w_laplace_unit (a : Vec3) (ha : norm3 a = 1) :
    (∫ y : Vec3, Real.exp (dot3 a y) * b0w y) = ∫ y : Vec3, Real.exp y.1 * b0w y := by
  obtain ⟨hQQ, hdet_abs, hdot, hnorm⟩ := householder_props a ha
  set Q := householderMat a
  have hdet_ne : Q.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet_abs; norm_num at hdet_abs
  let Qlin : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    { toFun := fun v => Q.mulVec v
      invFun := fun v => Q.mulVec v
      left_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
      right_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
      measurable_toFun := (Matrix.toLin' Q).continuous_of_finiteDimensional.measurable
      measurable_invFun := (Matrix.toLin' Q).continuous_of_finiteDimensional.measurable }
  have hQlin_mp : MeasurePreserving Qlin volume volume := by
    refine ⟨Qlin.measurable, ?_⟩
    have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne
    change Measure.map (Matrix.toLin' Q) volume = volume
    rw [hmap, abs_inv, hdet_abs]; simp
  let eQ : Vec3 ≃ᵐ Vec3 := (vec3ToFin3.trans Qlin).trans vec3ToFin3.symm
  have heQ_mp : MeasurePreserving eQ volume volume :=
    (measurePreserving_vec3ToFin3.symm vec3ToFin3).comp (hQlin_mp.comp measurePreserving_vec3ToFin3)
  rw [← heQ_mp.integral_comp eQ.measurableEmbedding (fun y : Vec3 => Real.exp (dot3 a y) * b0w y)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  have heQ_apply : eQ y = vec3ToFin3.symm (Q.mulVec (vec3ToFin3 y)) := rfl
  rw [heQ_apply, hdot y]
  unfold b0w
  rw [hnorm y]

private noncomputable def b0wNormConst : ℝ := ∫ y : Vec3, Real.exp y.1 * b0w y

private lemma b0wNormConst_pos : 0 < b0wNormConst := by
  unfold b0wNormConst
  have hcont : Continuous (fun y : Vec3 => Real.exp y.1 * b0w y) :=
    (Real.continuous_exp.comp continuous_fst).mul b0w_contDiff.continuous
  have hint : Integrable (fun y : Vec3 => Real.exp y.1 * b0w y) volume :=
    hcont.integrable_of_hasCompactSupport b0w_hasCompactSupport.mul_left
  have hsub : cube3 (1 / 10) ⊆ { y : Vec3 | norm3 y ≤ 1 / 4 } := by
    intro y hy
    have h1 : y.1 ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith [hy.1.1, hy.1.2]
    have h2 : y.2.1 ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith [hy.2.1.1, hy.2.1.2]
    have h3 : y.2.2 ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith [hy.2.2.1, hy.2.2.2]
    have hsq : normSq3 y ≤ (1 / 4 : ℝ) ^ 2 := by unfold normSq3 dot3; nlinarith
    unfold norm3
    calc Real.sqrt (normSq3 y) ≤ Real.sqrt ((1 / 4 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 / 4 := Real.sqrt_sq (by norm_num)
  have hvol_lt : volume (cube3 (1 / 10)) < ⊤ := volume_cube3_lt_top (1 / 10) (by norm_num)
  have hge_set : ∫ y in cube3 (1 / 10), Real.exp y.1 * b0w y ≤ ∫ y : Vec3, Real.exp y.1 * b0w y :=
    setIntegral_le_integral hint (ae_of_all _ fun y => mul_nonneg (Real.exp_pos _).le (b0w_nonneg y))
  have hge_const : ∫ _ in cube3 (1 / 10), Real.exp (-1) ≤ ∫ y in cube3 (1 / 10), Real.exp y.1 * b0w y := by
    refine setIntegral_mono_on (integrableOn_const hvol_lt.ne) hint.integrableOn
      (measurableSet_cube3 (1 / 10)) fun y hy => ?_
    rw [b0w_one_of_norm_le y (hsub hy), mul_one]
    exact Real.exp_le_exp.mpr (by linarith [hy.1.1])
  have hconst_val : (∫ _ in cube3 (1 / 10), Real.exp (-1)) = (2 * (1 / 10 : ℝ)) ^ 3 * Real.exp (-1) := by
    rw [setIntegral_const, smul_eq_mul, volume_cube3_real (1 / 10) (by norm_num)]
  have hpos : 0 < (2 * (1 / 10 : ℝ)) ^ 3 * Real.exp (-1) := by positivity
  linarith

private noncomputable def bw (x : Vec3) : ℝ := b0wNormConst⁻¹ * b0w x

private lemma bw_contDiff : ContDiff ℝ ∞ bw :=
  contDiff_const.mul b0w_contDiff

private lemma bw_hasCompactSupport : HasCompactSupport bw :=
  b0w_hasCompactSupport.mul_left

private lemma bw_nonneg (x : Vec3) : 0 ≤ bw x :=
  mul_nonneg (inv_nonneg.mpr b0wNormConst_pos.le) (b0w_nonneg x)

private lemma bw_zero_of_norm_ge (x : Vec3) (hx : 1 / 3 ≤ norm3 x) : bw x = 0 := by
  unfold bw; rw [b0w_zero_of_norm_ge x hx, mul_zero]

private lemma bw_norm (a : Vec3) (ha : norm3 a = 1) :
    ∫ y : Vec3, Real.exp (dot3 a y) * bw y = 1 := by
  have hrew : (fun y : Vec3 => Real.exp (dot3 a y) * bw y) =
      fun y => b0wNormConst⁻¹ * (Real.exp (dot3 a y) * b0w y) := by
    ext y; unfold bw; ring
  rw [hrew, integral_const_mul, b0w_laplace_unit a ha]
  exact inv_mul_cancel₀ b0wNormConst_pos.ne'

/-! ### Section B: Amputated Single-Leg Kernel `Hw = (1 - Δ) bw * Gw` and Exponential Decay `O(e^{-4|x|})` -/

private noncomputable def Kw (x : Vec3) : ℝ := ampKernel 1 [] bw x

private noncomputable def Hw (x : Vec3) : ℝ := ∫ y : Vec3, Kw y * Gw (sub3 x y)

private lemma Kw_eq (x : Vec3) : Kw x = bw x - lap3 bw x := by
  unfold Kw ampKernel filterOpList; ring

private lemma Kw_contDiff : ContDiff ℝ ∞ Kw := by
  change ContDiff ℝ ∞ (ampKernel 1 [] bw)
  have h := (sec4_laplace_ampKernel 1 ∅ bw bw_contDiff bw_hasCompactSupport).1
  simpa using h

private lemma Kw_hasCompactSupport : HasCompactSupport Kw := by
  change HasCompactSupport (ampKernel 1 [] bw)
  have h := (sec4_laplace_ampKernel 1 ∅ bw bw_contDiff bw_hasCompactSupport).2.1
  simpa using h

private lemma partial3_zero_of_norm_gt {f : Vec3 → ℝ} (hf : ∀ x, 1 / 3 ≤ norm3 x → f x = 0)
    (x : Vec3) (hx : 1 / 3 < norm3 x) :
    partial3_1 f x = 0 ∧ partial3_2 f x = 0 ∧ partial3_3 f x = 0 := by
  have hopen : IsOpen { y : Vec3 | 1 / 3 < norm3 y } :=
    isOpen_lt continuous_const (by unfold norm3 normSq3 dot3; fun_prop)
  have h1 : (fun s : ℝ => f (s, x.2.1, x.2.2)) =ᶠ[𝓝 x.1] (fun _ => (0 : ℝ)) := by
    have hc : Continuous (fun s : ℝ => (s, x.2.1, x.2.2)) := by fun_prop
    filter_upwards [(hopen.preimage hc).mem_nhds hx] with s hs
    exact hf _ (le_of_lt hs)
  have h2 : (fun s : ℝ => f (x.1, s, x.2.2)) =ᶠ[𝓝 x.2.1] (fun _ => (0 : ℝ)) := by
    have hc : Continuous (fun s : ℝ => (x.1, s, x.2.2)) := by fun_prop
    filter_upwards [(hopen.preimage hc).mem_nhds hx] with s hs
    exact hf _ (le_of_lt hs)
  have h3 : (fun s : ℝ => f (x.1, x.2.1, s)) =ᶠ[𝓝 x.2.2] (fun _ => (0 : ℝ)) := by
    have hc : Continuous (fun s : ℝ => (x.1, x.2.1, s)) := by fun_prop
    filter_upwards [(hopen.preimage hc).mem_nhds hx] with s hs
    exact hf _ (le_of_lt hs)
  exact ⟨by unfold partial3_1; rw [h1.deriv_eq, deriv_const],
         by unfold partial3_2; rw [h2.deriv_eq, deriv_const],
         by unfold partial3_3; rw [h3.deriv_eq, deriv_const]⟩

private lemma partial3_11_bw_zero {x : Vec3} (hx : 1 / 3 < norm3 x) :
    partial3_1 (partial3_1 bw) x = 0 := by
  have hopen : IsOpen { y : Vec3 | 1 / 3 < norm3 y } :=
    isOpen_lt continuous_const (by unfold norm3 normSq3 dot3; fun_prop)
  have hc : Continuous (fun s : ℝ => (s, x.2.1, x.2.2)) := by fun_prop
  have hev : (fun s : ℝ => partial3_1 bw (s, x.2.1, x.2.2)) =ᶠ[𝓝 x.1] (fun _ => (0 : ℝ)) :=
    Filter.Eventually.mono ((hopen.preimage hc).mem_nhds hx) fun s hs =>
      (partial3_zero_of_norm_gt bw_zero_of_norm_ge _ hs).1
  change deriv (fun s : ℝ => partial3_1 bw (s, x.2.1, x.2.2)) x.1 = 0
  rw [hev.deriv_eq, deriv_const]

private lemma partial3_22_bw_zero {x : Vec3} (hx : 1 / 3 < norm3 x) :
    partial3_2 (partial3_2 bw) x = 0 := by
  have hopen : IsOpen { y : Vec3 | 1 / 3 < norm3 y } :=
    isOpen_lt continuous_const (by unfold norm3 normSq3 dot3; fun_prop)
  have hc : Continuous (fun s : ℝ => (x.1, s, x.2.2)) := by fun_prop
  have hev : (fun s : ℝ => partial3_2 bw (x.1, s, x.2.2)) =ᶠ[𝓝 x.2.1] (fun _ => (0 : ℝ)) :=
    Filter.Eventually.mono ((hopen.preimage hc).mem_nhds hx) fun s hs =>
      (partial3_zero_of_norm_gt bw_zero_of_norm_ge _ hs).2.1
  change deriv (fun s : ℝ => partial3_2 bw (x.1, s, x.2.2)) x.2.1 = 0
  rw [hev.deriv_eq, deriv_const]

private lemma partial3_33_bw_zero {x : Vec3} (hx : 1 / 3 < norm3 x) :
    partial3_3 (partial3_3 bw) x = 0 := by
  have hopen : IsOpen { y : Vec3 | 1 / 3 < norm3 y } :=
    isOpen_lt continuous_const (by unfold norm3 normSq3 dot3; fun_prop)
  have hc : Continuous (fun s : ℝ => (x.1, x.2.1, s)) := by fun_prop
  have hev : (fun s : ℝ => partial3_3 bw (x.1, x.2.1, s)) =ᶠ[𝓝 x.2.2] (fun _ => (0 : ℝ)) :=
    Filter.Eventually.mono ((hopen.preimage hc).mem_nhds hx) fun s hs =>
      (partial3_zero_of_norm_gt bw_zero_of_norm_ge _ hs).2.2
  change deriv (fun s : ℝ => partial3_3 bw (x.1, x.2.1, s)) x.2.2 = 0
  rw [hev.deriv_eq, deriv_const]

private lemma Kw_zero_of_norm_ge (x : Vec3) (hx : 2 / 5 ≤ norm3 x) : Kw x = 0 := by
  have hgt : 1 / 3 < norm3 x := by linarith
  rw [Kw_eq, bw_zero_of_norm_ge x (by linarith)]
  unfold lap3
  rw [partial3_11_bw_zero hgt, partial3_22_bw_zero hgt, partial3_33_bw_zero hgt]; ring

/-- 1D double integration by parts on `[-1/2, 1/2]` for a `C²` function `f` vanishing for `|t| ≥ 2/5`. -/
private lemma ibp2_1d_half {f g g' g'' : ℝ → ℝ}
    (hf : ContDiff ℝ (1 + 1 : ℕ) f)
    (hf_supp : ∀ t : ℝ, 2 / 5 ≤ |t| → f t = 0)
    (hg1 : ∀ t ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt g (g' t) t)
    (hg2 : ∀ t ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt g' (g'' t) t)
    (hg'_cont : ContinuousOn g' (Set.uIcc (-(1 / 2 : ℝ)) (1 / 2)))
    (hg''_cont : ContinuousOn g'' (Set.uIcc (-(1 / 2 : ℝ)) (1 / 2))) :
    (∫ t : ℝ, deriv (deriv f) t * g t) = ∫ t : ℝ, f t * g'' t := by
  have hle : (-(1 / 2 : ℝ)) ≤ 1 / 2 := by norm_num
  have hf_diff1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hf'_c1 : ContDiff ℝ (1 : ℕ) (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hf'_diff : Differentiable ℝ (deriv f) := hf'_c1.differentiable (by simp)
  have hf'_cont : Continuous (deriv f) := hf'_c1.continuous
  have hf''_cont : Continuous (deriv (deriv f)) := hf'_c1.continuous_deriv (by simp)
  have hfd_zero : ∀ t : ℝ, 2 / 5 < |t| → deriv f t = 0 := by
    intro t ht
    have hopen : IsOpen { s : ℝ | 2 / 5 < |s| } := isOpen_lt continuous_const continuous_abs
    have hev : f =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.Eventually.mono (hopen.mem_nhds ht) fun s hs => hf_supp s (le_of_lt hs)
    rw [hev.deriv_eq, deriv_const]
  have hfdd_zero : ∀ t : ℝ, 2 / 5 < |t| → deriv (deriv f) t = 0 := by
    intro t ht
    have hopen : IsOpen { s : ℝ | 2 / 5 < |s| } := isOpen_lt continuous_const continuous_abs
    have hev : deriv f =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.Eventually.mono (hopen.mem_nhds ht) fun s hs => hfd_zero s hs
    rw [hev.deriv_eq, deriv_const]
  have hf_endL : f (-(1 / 2 : ℝ)) = 0 := hf_supp _ (by norm_num)
  have hf_endR : f (1 / 2 : ℝ) = 0 := hf_supp _ (by norm_num)
  have hfd_endL : deriv f (-(1 / 2 : ℝ)) = 0 := hfd_zero _ (by norm_num)
  have hfd_endR : deriv f (1 / 2 : ℝ) = 0 := hfd_zero _ (by norm_num)
  have hlhs_int : (∫ t : ℝ, deriv (deriv f) t * g t) = ∫ t in (-(1 / 2 : ℝ))..(1 / 2), deriv (deriv f) t * g t := by
    rw [intervalIntegral.integral_of_le hle, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    have hgt : 2 / 5 < |t| := by
      simp only [Set.mem_Ioc, not_and, not_le] at ht
      by_cases h1 : -(1 / 2 : ℝ) < t
      · have h2 := ht h1; rw [abs_of_pos (by linarith)]; linarith
      · push Not at h1; rw [abs_of_nonpos (by linarith)]; linarith
    rw [hfdd_zero t hgt, zero_mul]
  have hrhs_int : (∫ t : ℝ, f t * g'' t) = ∫ t in (-(1 / 2 : ℝ))..(1 / 2), f t * g'' t := by
    rw [intervalIntegral.integral_of_le hle, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    have hgt : 2 / 5 < |t| := by
      simp only [Set.mem_Ioc, not_and, not_le] at ht
      by_cases h1 : -(1 / 2 : ℝ) < t
      · have h2 := ht h1; rw [abs_of_pos (by linarith)]; linarith
      · push Not at h1; rw [abs_of_nonpos (by linarith)]; linarith
    rw [hf_supp t (le_of_lt hgt), zero_mul]
  rw [hlhs_int, hrhs_int]
  have hstep1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := g) (v := deriv f) (u' := g') (v' := deriv (deriv f))
    (a := -(1 / 2 : ℝ)) (b := 1 / 2)
    hg1
    (fun t _ => (hf'_diff t).hasDerivAt)
    hg'_cont.intervalIntegrable
    (hf''_cont.intervalIntegrable _ _)
  have hstep2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := f) (v := g') (u' := deriv f) (v' := g'')
    (a := -(1 / 2 : ℝ)) (b := 1 / 2)
    (fun t _ => (hf_diff1 t).hasDerivAt)
    hg2
    (hf'_cont.intervalIntegrable _ _)
    hg''_cont.intervalIntegrable
  rw [hfd_endR, hfd_endL] at hstep1
  rw [hf_endR, hf_endL] at hstep2
  simp only [mul_zero, zero_mul, sub_zero, zero_sub] at hstep1 hstep2
  have hcomm1 : (∫ t in (-(1 / 2 : ℝ))..(1 / 2), deriv (deriv f) t * g t) =
      ∫ t in (-(1 / 2 : ℝ))..(1 / 2), g t * deriv (deriv f) t :=
    intervalIntegral.integral_congr fun t _ => mul_comm _ _
  have hcomm2 : (∫ t in (-(1 / 2 : ℝ))..(1 / 2), deriv f t * g' t) =
      ∫ t in (-(1 / 2 : ℝ))..(1 / 2), g' t * deriv f t :=
    intervalIntegral.integral_congr fun t _ => mul_comm _ _
  rw [hcomm1, hstep1, ← hcomm2]
  linarith

/-- Explicit 1D radial profile of `Gw` for `r > 0`: `Y₁(r) - Y₄(r) + 10000 e^{-10 r}`. -/
private noncomputable def phiGw (r : ℝ) : ℝ :=
  Real.exp (-r) / (4 * Real.pi * r) - Real.exp (-4 * r) / (4 * Real.pi * r) + 10000 * Real.exp (-10 * r)

private noncomputable def phiGw' (r : ℝ) : ℝ :=
  (-r - 1) * Real.exp (-r) / (4 * Real.pi * r ^ 2) -
  (-4 * r - 1) * Real.exp (-4 * r) / (4 * Real.pi * r ^ 2) -
  100000 * Real.exp (-10 * r)

private noncomputable def phiGw'' (r : ℝ) : ℝ :=
  (r ^ 2 + 2 * r + 2) * Real.exp (-r) / (4 * Real.pi * r ^ 3) -
  (16 * r ^ 2 + 8 * r + 2) * Real.exp (-4 * r) / (4 * Real.pi * r ^ 3) +
  1000000 * Real.exp (-10 * r)

private lemma hasDerivAt_exp_cmul (c r : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (c * t)) (c * Real.exp (c * r)) r := by
  have ha : HasDerivAt (fun t : ℝ => c * t) c r := by
    simpa using (hasDerivAt_id r).const_mul c
  have he := ha.exp
  convert he using 1; ring

private lemma hasDerivAt_phiGw {r : ℝ} (hr : 0 < r) : HasDerivAt phiGw (phiGw' r) r := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have h1 : HasDerivAt (fun t => Real.exp (-t) / (4 * Real.pi * t))
      ((-r - 1) * Real.exp (-r) / (4 * Real.pi * r ^ 2)) r := by
    have hnum : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-r)) r := by
      simpa only [neg_one_mul] using hasDerivAt_exp_cmul (-1) r
    have hden : HasDerivAt (fun t => 4 * Real.pi * t) (4 * Real.pi) r := by
      simpa using (hasDerivAt_id r).const_mul (4 * Real.pi)
    have hq := hnum.div hden (by positivity)
    convert hq using 1
    field_simp [hr_ne, hpi_ne]
  have h4 : HasDerivAt (fun t => Real.exp (-4 * t) / (4 * Real.pi * t))
      ((-4 * r - 1) * Real.exp (-4 * r) / (4 * Real.pi * r ^ 2)) r := by
    have hnum := hasDerivAt_exp_cmul (-4) r
    have hden : HasDerivAt (fun t => 4 * Real.pi * t) (4 * Real.pi) r := by
      simpa using (hasDerivAt_id r).const_mul (4 * Real.pi)
    have hq := hnum.div hden (by positivity)
    convert hq using 1
    field_simp [hr_ne, hpi_ne]
  have h10 : HasDerivAt (fun t => 10000 * Real.exp (-10 * t)) (-100000 * Real.exp (-10 * r)) r := by
    have he := (hasDerivAt_exp_cmul (-10) r).const_mul (10000 : ℝ)
    convert he using 1; ring
  show HasDerivAt (fun t => Real.exp (-t) / (4 * Real.pi * t) - Real.exp (-4 * t) / (4 * Real.pi * t) +
      10000 * Real.exp (-10 * t)) (phiGw' r) r
  have hall := (h1.sub h4).add h10
  convert hall using 1
  unfold phiGw'; ring

private lemma hasDerivAt_phiGw' {r : ℝ} (hr : 0 < r) : HasDerivAt phiGw' (phiGw'' r) r := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have h1 : HasDerivAt (fun t => (-t - 1) * Real.exp (-t) / (4 * Real.pi * t ^ 2))
      ((r ^ 2 + 2 * r + 2) * Real.exp (-r) / (4 * Real.pi * r ^ 3)) r := by
    have hlin : HasDerivAt (fun t : ℝ => -t - 1) (-1) r := by
      simpa using (hasDerivAt_id r).neg.sub_const 1
    have hexp : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-r)) r := by
      simpa only [neg_one_mul] using hasDerivAt_exp_cmul (-1) r
    have hden : HasDerivAt (fun t => 4 * Real.pi * t ^ 2) (8 * Real.pi * r) r := by
      have hp := (hasDerivAt_pow 2 r).const_mul (4 * Real.pi)
      convert hp using 1; ring
    have hq : HasDerivAt (fun t => (-t - 1) * Real.exp (-t) / (4 * Real.pi * t ^ 2))
        ((((-1) * Real.exp (-r) + (-r - 1) * (-Real.exp (-r))) * (4 * Real.pi * r ^ 2) -
          (-r - 1) * Real.exp (-r) * (8 * Real.pi * r)) / (4 * Real.pi * r ^ 2) ^ 2) r :=
      (hlin.mul hexp).div hden (by positivity)
    convert hq using 1
    field_simp [hr_ne, hpi_ne]; ring
  have h4 : HasDerivAt (fun t => (-4 * t - 1) * Real.exp (-4 * t) / (4 * Real.pi * t ^ 2))
      ((16 * r ^ 2 + 8 * r + 2) * Real.exp (-4 * r) / (4 * Real.pi * r ^ 3)) r := by
    have hlin : HasDerivAt (fun t : ℝ => -4 * t - 1) (-4) r := by
      simpa using ((hasDerivAt_id r).const_mul (-4 : ℝ)).sub_const 1
    have hexp := hasDerivAt_exp_cmul (-4) r
    have hden : HasDerivAt (fun t => 4 * Real.pi * t ^ 2) (8 * Real.pi * r) r := by
      have hp := (hasDerivAt_pow 2 r).const_mul (4 * Real.pi)
      convert hp using 1; ring
    have hq : HasDerivAt (fun t => (-4 * t - 1) * Real.exp (-4 * t) / (4 * Real.pi * t ^ 2))
        ((((-4) * Real.exp (-4 * r) + (-4 * r - 1) * (-4 * Real.exp (-4 * r))) * (4 * Real.pi * r ^ 2) -
          (-4 * r - 1) * Real.exp (-4 * r) * (8 * Real.pi * r)) / (4 * Real.pi * r ^ 2) ^ 2) r :=
      (hlin.mul hexp).div hden (by positivity)
    convert hq using 1
    field_simp [hr_ne, hpi_ne]; ring
  have h10 : HasDerivAt (fun t => 100000 * Real.exp (-10 * t)) (-1000000 * Real.exp (-10 * r)) r := by
    have he := (hasDerivAt_exp_cmul (-10) r).const_mul (100000 : ℝ)
    convert he using 1; ring
  show HasDerivAt (fun t => (-t - 1) * Real.exp (-t) / (4 * Real.pi * t ^ 2) -
      (-4 * t - 1) * Real.exp (-4 * t) / (4 * Real.pi * t ^ 2) - 100000 * Real.exp (-10 * t)) (phiGw'' r) r
  have hall := (h1.sub h4).sub h10
  convert hall using 1
  unfold phiGw''; ring

/-- Exact `(1 - Δ) Gw` identity off `0`: the `Y₁` mass-`1` term cancels identically! -/
private lemma phiGw_one_sub_lap {r : ℝ} (hr : 0 < r) :
    phiGw r - (phiGw'' r + (2 / r) * phiGw' r) =
      15 * Real.exp (-4 * r) / (4 * Real.pi * r) + 10000 * (20 / r - 99) * Real.exp (-10 * r) := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  unfold phiGw phiGw' phiGw''
  field_simp [hr_ne, hpi_ne]
  ring

private lemma Gw_eq_phiGw {z : Vec3} (hz : norm3 z ≠ 0) : Gw z = phiGw (norm3 z) := by
  unfold Gw Gw0 yukawaKernel phiGw
  simp only [hz, ↓reduceIte, neg_one_mul]

/-- 1D slice derivatives of `t ↦ phiGw (√((a - t)^2 + c))` when `(a - t)^2 + c > 0`. -/
private lemma hasDerivAt_phiGw_slice (a c t : ℝ) (hpos : 0 < (a - t) ^ 2 + c) :
    let r : ℝ := Real.sqrt ((a - t) ^ 2 + c)
    HasDerivAt (fun s : ℝ => phiGw (Real.sqrt ((a - s) ^ 2 + c)))
      (phiGw' r * (-(a - t) / r)) t ∧
    HasDerivAt (fun s : ℝ => phiGw' (Real.sqrt ((a - s) ^ 2 + c)) * (-(a - s) / Real.sqrt ((a - s) ^ 2 + c)))
      (phiGw'' r * ((a - t) ^ 2 / r ^ 2) + phiGw' r * (1 / r - (a - t) ^ 2 / r ^ 3)) t := by
  intro r
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr_sq : r ^ 2 = (a - t) ^ 2 + c := Real.sq_sqrt hpos.le
  have hsub : HasDerivAt (fun s : ℝ => a - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub a
  have hq : HasDerivAt (fun s : ℝ => (a - s) ^ 2 + c) (-2 * (a - t)) t := by
    have hsq := (hsub.pow 2).add_const c
    convert hsq using 1; ring
  have hrad : HasDerivAt (fun s : ℝ => Real.sqrt ((a - s) ^ 2 + c)) (-(a - t) / r) t := by
    have h1 := hq.sqrt (ne_of_gt hpos)
    convert h1 using 1
    field_simp [hr_ne]; ring
  have hcomp1 : HasDerivAt (fun s : ℝ => phiGw (Real.sqrt ((a - s) ^ 2 + c)))
      (phiGw' r * (-(a - t) / r)) t := by
    have hc := HasDerivAt.comp t (hasDerivAt_phiGw hr_pos) hrad
    exact hc
  refine ⟨hcomp1, ?_⟩
  have h1 : HasDerivAt (fun s : ℝ => phiGw' (Real.sqrt ((a - s) ^ 2 + c)))
      (phiGw'' r * (-(a - t) / r)) t := by
    have hc := HasDerivAt.comp t (hasDerivAt_phiGw' hr_pos) hrad
    exact hc
  have hnum : HasDerivAt (fun s : ℝ => -(a - s)) 1 t := by
    have h := hsub.neg; convert h using 1; ring
  have hfrac : HasDerivAt (fun s : ℝ => -(a - s) / Real.sqrt ((a - s) ^ 2 + c))
      (1 / r - (a - t) ^ 2 / r ^ 3) t := by
    have hq2 := hnum.div hrad hr_ne
    convert hq2 using 1
    field_simp [hr_ne]; ring
  have hprod := h1.mul hfrac
  convert hprod using 1
  field_simp [hr_ne]; ring

private lemma norm3_sub3_pos_on_cube_half {x y : Vec3} (hx : 1 < norm3 x) (hy : y ∈ cube3 (1 / 2)) :
    1 / 10 < norm3 (sub3 x y) := by
  have hy1 : y.1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hy.1.1, hy.1.2]
  have hy2 : y.2.1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hy.2.1.1, hy.2.1.2]
  have hy3 : y.2.2 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hy.2.2.1, hy.2.2.2]
  have hny_sq : normSq3 y ≤ 3 / 4 := by unfold normSq3 dot3; nlinarith
  have hny : norm3 y ≤ 9 / 10 := by
    unfold norm3
    calc Real.sqrt (normSq3 y) ≤ Real.sqrt ((9 / 10 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 9 / 10 := Real.sqrt_sq (by norm_num)
  have htri : norm3 x ≤ norm3 (sub3 x y) + norm3 y := by
    have hsq : normSq3 x ≤ (norm3 (sub3 x y) + norm3 y) ^ 2 := by
      have ha : norm3 (sub3 x y) ^ 2 = normSq3 (sub3 x y) := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
      have hb : norm3 y ^ 2 = normSq3 y := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
      have hcs : (dot3 (sub3 x y) y) ^ 2 ≤ normSq3 (sub3 x y) * normSq3 y := by
        unfold normSq3 dot3
        nlinarith [sq_nonneg ((sub3 x y).1 * y.2.1 - (sub3 x y).2.1 * y.1),
          sq_nonneg ((sub3 x y).1 * y.2.2 - (sub3 x y).2.2 * y.1),
          sq_nonneg ((sub3 x y).2.1 * y.2.2 - (sub3 x y).2.2 * y.2.1)]
      have hcs' : dot3 (sub3 x y) y ≤ norm3 (sub3 x y) * norm3 y := by
        unfold norm3
        rw [← Real.sqrt_mul (by unfold normSq3 dot3; nlinarith)]
        exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
      have hexp : normSq3 x = normSq3 (sub3 x y) + normSq3 y + 2 * dot3 (sub3 x y) y := by
        unfold normSq3 dot3 sub3; ring
      nlinarith
    unfold norm3
    calc Real.sqrt (normSq3 x) ≤ Real.sqrt ((norm3 (sub3 x y) + norm3 y) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = norm3 (sub3 x y) + norm3 y := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  linarith

private lemma partial3_1_smooth_compact (f : Vec3 → ℝ)
    (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    ContDiff ℝ ∞ (partial3_1 f) ∧ HasCompactSupport (partial3_1 f) := by
  have hEq : partial3_1 f = fun x : Vec3 => fderiv ℝ f x (1, 0, 0) := by
    ext x; unfold partial3_1
    have hcomp : HasDerivAt (fun s : ℝ => f (s, x.2.1, x.2.2)) (fderiv ℝ f x (1, 0, 0)) x.1 := by
      have hf' : HasFDerivAt f (fderiv ℝ f x) x := (hf_sm.differentiable (by simp) x).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => (s, x.2.1, x.2.2)) (1, 0, 0) x.1 :=
        (hasDerivAt_id x.1).prodMk ((hasDerivAt_const x.1 x.2.1).prodMk (hasDerivAt_const x.1 x.2.2))
      exact hf'.comp_hasDerivAt x.1 hline
    exact hcomp.deriv
  rw [hEq]
  refine ⟨(hf_sm.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const, ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact fun x hx => ?_
  contrapose! hx
  have hzero : f =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hfd : fderiv ℝ f x = fderiv ℝ (0 : Vec3 → ℝ) x := hzero.fderiv_eq
  simp [hfd]

private lemma partial3_2_smooth_compact (f : Vec3 → ℝ)
    (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    ContDiff ℝ ∞ (partial3_2 f) ∧ HasCompactSupport (partial3_2 f) := by
  have hEq : partial3_2 f = fun x : Vec3 => fderiv ℝ f x (0, 1, 0) := by
    ext x; unfold partial3_2
    have hcomp : HasDerivAt (fun s : ℝ => f (x.1, s, x.2.2)) (fderiv ℝ f x (0, 1, 0)) x.2.1 := by
      have hf' : HasFDerivAt f (fderiv ℝ f x) x := (hf_sm.differentiable (by simp) x).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => (x.1, s, x.2.2)) (0, 1, 0) x.2.1 :=
        (hasDerivAt_const x.2.1 x.1).prodMk ((hasDerivAt_id x.2.1).prodMk (hasDerivAt_const x.2.1 x.2.2))
      exact hf'.comp_hasDerivAt x.2.1 hline
    exact hcomp.deriv
  rw [hEq]
  refine ⟨(hf_sm.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const, ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact fun x hx => ?_
  contrapose! hx
  have hzero : f =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hfd : fderiv ℝ f x = fderiv ℝ (0 : Vec3 → ℝ) x := hzero.fderiv_eq
  simp [hfd]

private lemma partial3_3_smooth_compact (f : Vec3 → ℝ)
    (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    ContDiff ℝ ∞ (partial3_3 f) ∧ HasCompactSupport (partial3_3 f) := by
  have hEq : partial3_3 f = fun x : Vec3 => fderiv ℝ f x (0, 0, 1) := by
    ext x; unfold partial3_3
    have hcomp : HasDerivAt (fun s : ℝ => f (x.1, x.2.1, s)) (fderiv ℝ f x (0, 0, 1)) x.2.2 := by
      have hf' : HasFDerivAt f (fderiv ℝ f x) x := (hf_sm.differentiable (by simp) x).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => (x.1, x.2.1, s)) (0, 0, 1) x.2.2 :=
        (hasDerivAt_const x.2.2 x.1).prodMk ((hasDerivAt_const x.2.2 x.2.1).prodMk (hasDerivAt_id x.2.2))
      exact hf'.comp_hasDerivAt x.2.2 hline
    exact hcomp.deriv
  rw [hEq]
  refine ⟨(hf_sm.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const, ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact fun x hx => ?_
  contrapose! hx
  have hzero : f =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hfd : fderiv ℝ f x = fderiv ℝ (0 : Vec3 → ℝ) x := hzero.fderiv_eq
  simp [hfd]

private lemma bw_zero_of_not_cube_half {y : Vec3} (hy : y ∉ cube3 (1 / 2)) : bw y = 0 := by
  apply bw_zero_of_norm_ge y
  by_contra hlt; push Not at hlt
  have hsq : normSq3 y ≤ (1 / 3 : ℝ) ^ 2 := by
    have h1 : norm3 y ^ 2 = normSq3 y := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
    have hnn : 0 ≤ norm3 y := Real.sqrt_nonneg _
    nlinarith
  unfold normSq3 dot3 at hsq
  apply hy
  exact ⟨abs_le.mp (abs_le.mpr ⟨by nlinarith [sq_nonneg y.2.1, sq_nonneg y.2.2], by nlinarith [sq_nonneg y.2.1, sq_nonneg y.2.2]⟩),
         abs_le.mp (abs_le.mpr ⟨by nlinarith [sq_nonneg y.1, sq_nonneg y.2.2], by nlinarith [sq_nonneg y.1, sq_nonneg y.2.2]⟩),
         abs_le.mp (abs_le.mpr ⟨by nlinarith [sq_nonneg y.1, sq_nonneg y.2.1], by nlinarith [sq_nonneg y.1, sq_nonneg y.2.1]⟩)⟩

/-- Measure-preserving coordinate swaps on `Vec3` via 3×3 permutation matrices (`|det| = 1`). -/
private def swap12Vec3 : Vec3 ≃ᵐ Vec3 where
  toFun y := (y.2.1, y.1, y.2.2)
  invFun y := (y.2.1, y.1, y.2.2)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl
  measurable_toFun := (measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun := (measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

private def swap13Vec3 : Vec3 ≃ᵐ Vec3 where
  toFun y := (y.2.2, y.2.1, y.1)
  invFun y := (y.2.2, y.2.1, y.1)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl
  measurable_toFun := (measurable_snd.comp measurable_snd).prodMk ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  measurable_invFun := (measurable_snd.comp measurable_snd).prodMk ((measurable_fst.comp measurable_snd).prodMk measurable_fst)

private lemma measurePreserving_swap12Vec3 : MeasurePreserving swap12Vec3 volume volume := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
  have hdet : M.det = -1 := by simp [M, Matrix.det_fin_three]
  have hdet_ne : M.det ≠ 0 := by rw [hdet]; norm_num
  have hM_mp : MeasurePreserving (fun v : Fin 3 → ℝ => M.mulVec v) volume volume := by
    refine ⟨(Matrix.toLin' M).continuous_of_finiteDimensional.measurable, ?_⟩
    have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne
    change Measure.map (Matrix.toLin' M) volume = volume
    rw [hmap, hdet]; simp
  have hcomp : (swap12Vec3 : Vec3 → Vec3) = vec3ToFin3.symm ∘ (fun v : Fin 3 → ℝ => M.mulVec v) ∘ vec3ToFin3 := by
    ext ⟨a, b, c⟩ <;> simp [swap12Vec3, vec3ToFin3, M, dotProduct, Fin.sum_univ_three]
  rw [hcomp]
  exact (measurePreserving_vec3ToFin3.symm vec3ToFin3).comp (hM_mp.comp measurePreserving_vec3ToFin3)

private lemma measurePreserving_swap13Vec3 : MeasurePreserving swap13Vec3 volume volume := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
  have hdet : M.det = -1 := by simp [M, Matrix.det_fin_three]
  have hdet_ne : M.det ≠ 0 := by rw [hdet]; norm_num
  have hM_mp : MeasurePreserving (fun v : Fin 3 → ℝ => M.mulVec v) volume volume := by
    refine ⟨(Matrix.toLin' M).continuous_of_finiteDimensional.measurable, ?_⟩
    have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne
    change Measure.map (Matrix.toLin' M) volume = volume
    rw [hmap, hdet]; simp
  have hcomp : (swap13Vec3 : Vec3 → Vec3) = vec3ToFin3.symm ∘ (fun v : Fin 3 → ℝ => M.mulVec v) ∘ vec3ToFin3 := by
    ext ⟨a, b, c⟩ <;> simp [swap13Vec3, vec3ToFin3, M, dotProduct, Fin.sum_univ_three]
  rw [hcomp]
  exact (measurePreserving_vec3ToFin3.symm vec3ToFin3).comp (hM_mp.comp measurePreserving_vec3ToFin3)

/-- For `|x| > 1`, 3D IBP moves `(1 - Δ)` from `bw` onto `Gw`, cancelling `Y₁` identically! -/
private lemma Hw_eq_ibp_of_norm_gt_one {x : Vec3} (hx : 1 < norm3 x) :
    Hw x = ∫ y : Vec3, bw y *
      (15 * Real.exp (-4 * norm3 (sub3 x y)) / (4 * Real.pi * norm3 (sub3 x y)) +
        10000 * (20 / norm3 (sub3 x y) - 99) * Real.exp (-10 * norm3 (sub3 x y))) := by
  let g1 : Vec3 → ℝ := fun y =>
    let r := norm3 (sub3 x y)
    phiGw'' r * ((x.1 - y.1) ^ 2 / r ^ 2) + phiGw' r * (1 / r - (x.1 - y.1) ^ 2 / r ^ 3)
  let g2 : Vec3 → ℝ := fun y =>
    let r := norm3 (sub3 x y)
    phiGw'' r * ((x.2.1 - y.2.1) ^ 2 / r ^ 2) + phiGw' r * (1 / r - (x.2.1 - y.2.1) ^ 2 / r ^ 3)
  let g3 : Vec3 → ℝ := fun y =>
    let r := norm3 (sub3 x y)
    phiGw'' r * ((x.2.2 - y.2.2) ^ 2 / r ^ 2) + phiGw' r * (1 / r - (x.2.2 - y.2.2) ^ 2 / r ^ 3)
  have hsum_g : ∀ y : Vec3, y ∈ cube3 (1 / 2) →
      Gw (sub3 x y) - (g1 y + g2 y + g3 y) =
      15 * Real.exp (-4 * norm3 (sub3 x y)) / (4 * Real.pi * norm3 (sub3 x y)) +
        10000 * (20 / norm3 (sub3 x y) - 99) * Real.exp (-10 * norm3 (sub3 x y)) := by
    intro y hy
    have hr_pos : 0 < norm3 (sub3 x y) := lt_trans (by norm_num) (norm3_sub3_pos_on_cube_half hx hy)
    have hr_ne : norm3 (sub3 x y) ≠ 0 := ne_of_gt hr_pos
    have hsq : (x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2 = norm3 (sub3 x y) ^ 2 := by
      have h1 : norm3 (sub3 x y) ^ 2 = normSq3 (sub3 x y) :=
        Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
      rw [h1]; unfold normSq3 dot3 sub3; ring
    have hlap : g1 y + g2 y + g3 y = phiGw'' (norm3 (sub3 x y)) + (2 / norm3 (sub3 x y)) * phiGw' (norm3 (sub3 x y)) := by
      dsimp only [g1, g2, g3]
      field_simp [hr_ne]
      linear_combination
        (phiGw'' (norm3 (sub3 x y)) * norm3 (sub3 x y) - phiGw' (norm3 (sub3 x y))) * hsq
    rw [Gw_eq_phiGw hr_ne, hlap, phiGw_one_sub_lap hr_pos]
  have h1s := partial3_1_smooth_compact bw bw_contDiff bw_hasCompactSupport
  have h11s := partial3_1_smooth_compact _ h1s.1 h1s.2
  have h2s := partial3_2_smooth_compact bw bw_contDiff bw_hasCompactSupport
  have h22s := partial3_2_smooth_compact _ h2s.1 h2s.2
  have h3s := partial3_3_smooth_compact bw bw_contDiff bw_hasCompactSupport
  have h33s := partial3_3_smooth_compact _ h3s.1 h3s.2
  have hint_G : ∀ (F : Vec3 → ℝ), Continuous F → HasCompactSupport F →
      Integrable (fun y : Vec3 => F y * Gw (sub3 x y)) volume := fun F hFc hFs => by
    refine ((hFc.norm.integrable_of_hasCompactSupport hFs.norm).const_mul (10001 : ℝ)).mono'
      (hFc.aestronglyMeasurable.mul
        (Gw_measurable.comp (sub3_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Gw_nonneg _)]
    calc |F y| * Gw (sub3 x y) ≤ |F y| * 10001 := mul_le_mul_of_nonneg_left (Gw_le_const _) (abs_nonneg _)
      _ = 10001 * ‖F y‖ := by rw [Real.norm_eq_abs, mul_comm]
  have hi0 := hint_G bw bw_contDiff.continuous bw_hasCompactSupport
  have hi1 := hint_G _ h11s.1.continuous h11s.2
  have hi2 := hint_G _ h22s.1.continuous h22s.2
  have hi3 := hint_G _ h33s.1.continuous h33s.2
  have hHw_split : Hw x =
      (∫ y : Vec3, bw y * Gw (sub3 x y)) -
      ((∫ y : Vec3, partial3_1 (partial3_1 bw) y * Gw (sub3 x y)) +
       (∫ y : Vec3, partial3_2 (partial3_2 bw) y * Gw (sub3 x y)) +
       (∫ y : Vec3, partial3_3 (partial3_3 bw) y * Gw (sub3 x y))) := by
    unfold Hw
    have hrew : (fun y : Vec3 => Kw y * Gw (sub3 x y)) =
        fun y => bw y * Gw (sub3 x y) -
          ((partial3_1 (partial3_1 bw) y * Gw (sub3 x y) +
            partial3_2 (partial3_2 bw) y * Gw (sub3 x y)) +
           partial3_3 (partial3_3 bw) y * Gw (sub3 x y)) := by
      ext y; rw [Kw_eq]; unfold lap3; ring
    rw [hrew]
    have hi12 : Integrable (fun y : Vec3 =>
        partial3_1 (partial3_1 bw) y * Gw (sub3 x y) + partial3_2 (partial3_2 bw) y * Gw (sub3 x y)) volume :=
      hi1.add hi2
    have hi123 : Integrable (fun y : Vec3 =>
        (partial3_1 (partial3_1 bw) y * Gw (sub3 x y) + partial3_2 (partial3_2 bw) y * Gw (sub3 x y)) +
        partial3_3 (partial3_3 bw) y * Gw (sub3 x y)) volume :=
      hi12.add hi3
    rw [integral_sub hi0 hi123, integral_add hi12 hi3, integral_add hi1 hi2]
  have hr_cont_cube : ContinuousOn (fun y : Vec3 => norm3 (sub3 x y)) (cube3 (1 / 2)) :=
    (by unfold norm3 normSq3 dot3 sub3; fun_prop : Continuous (fun y : Vec3 => norm3 (sub3 x y))).continuousOn
  have hphi'_cont : ContinuousOn (fun r : ℝ => phiGw' r) (Set.Ioi 0) := by
    unfold phiGw'
    refine ((ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => by
      have := Real.pi_pos; have : 0 < r := hr; positivity).sub
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => by
        have := Real.pi_pos; have : 0 < r := hr; positivity)).sub (by fun_prop)
  have hphi''_cont : ContinuousOn (fun r : ℝ => phiGw'' r) (Set.Ioi 0) := by
    unfold phiGw''
    refine ((ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => by
      have := Real.pi_pos; have : 0 < r := hr; positivity).sub
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => by
        have := Real.pi_pos; have : 0 < r := hr; positivity)).add (by fun_prop)
  have hbg_int : ∀ (g : Vec3 → ℝ), ContinuousOn g (cube3 (1 / 2)) →
      Integrable (fun y : Vec3 => bw y * g y) volume := fun g hgc => by
    obtain ⟨M, hM⟩ := (isCompact_cube3 (1 / 2)).exists_bound_of_continuousOn hgc
    refine ((bw_contDiff.continuous.norm.integrable_of_hasCompactSupport bw_hasCompactSupport.norm).const_mul (max M 0)).mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun y : Vec3 => (cube3 (1 / 2)).indicator (fun y => bw y * g y) y) volume :=
        (aestronglyMeasurable_indicator_iff (measurableSet_cube3 (1 / 2))).mpr
          ((bw_contDiff.continuous.continuousOn.mul hgc).aestronglyMeasurable (measurableSet_cube3 (1 / 2)))
      refine h1.congr (ae_of_all _ fun y => ?_)
      dsimp only
      by_cases hy : y ∈ cube3 (1 / 2)
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, bw_zero_of_not_cube_half hy, zero_mul]
    · refine ae_of_all _ fun y => ?_
      by_cases hy : y ∈ cube3 (1 / 2)
      · rw [Real.norm_eq_abs, abs_mul]
        calc |bw y| * |g y| ≤ |bw y| * max M 0 :=
              mul_le_mul_of_nonneg_left (le_trans (by simpa [Real.norm_eq_abs] using hM y hy) (le_max_left M 0)) (abs_nonneg _)
          _ = max M 0 * ‖bw y‖ := by rw [Real.norm_eq_abs, mul_comm]
      · rw [bw_zero_of_not_cube_half hy, zero_mul, norm_zero, mul_zero]
  have hg1_cont : ContinuousOn g1 (cube3 (1 / 2)) := by
    have hr_pos : ∀ y ∈ cube3 (1 / 2), norm3 (sub3 x y) ∈ Set.Ioi (0 : ℝ) := fun y hy =>
      lt_trans (by norm_num) (norm3_sub3_pos_on_cube_half hx hy)
    have h1 : ContinuousOn (fun y => phiGw'' (norm3 (sub3 x y))) (cube3 (1 / 2)) :=
      hphi''_cont.comp hr_cont_cube hr_pos
    have h2 : ContinuousOn (fun y => phiGw' (norm3 (sub3 x y))) (cube3 (1 / 2)) :=
      hphi'_cont.comp hr_cont_cube hr_pos
    refine (h1.mul (ContinuousOn.div (by fun_prop) (hr_cont_cube.pow 2) fun y hy =>
      pow_ne_zero 2 (ne_of_gt (hr_pos y hy)))).add
      (h2.mul ((ContinuousOn.div continuousOn_const hr_cont_cube fun y hy => ne_of_gt (hr_pos y hy)).sub
        (ContinuousOn.div (by fun_prop) (hr_cont_cube.pow 3) fun y hy =>
          pow_ne_zero 3 (ne_of_gt (hr_pos y hy)))))
  have hg2_cont : ContinuousOn g2 (cube3 (1 / 2)) := by
    have hr_pos : ∀ y ∈ cube3 (1 / 2), norm3 (sub3 x y) ∈ Set.Ioi (0 : ℝ) := fun y hy =>
      lt_trans (by norm_num) (norm3_sub3_pos_on_cube_half hx hy)
    have h1 : ContinuousOn (fun y => phiGw'' (norm3 (sub3 x y))) (cube3 (1 / 2)) :=
      hphi''_cont.comp hr_cont_cube hr_pos
    have h2 : ContinuousOn (fun y => phiGw' (norm3 (sub3 x y))) (cube3 (1 / 2)) :=
      hphi'_cont.comp hr_cont_cube hr_pos
    refine (h1.mul (ContinuousOn.div (by fun_prop) (hr_cont_cube.pow 2) fun y hy =>
      pow_ne_zero 2 (ne_of_gt (hr_pos y hy)))).add
      (h2.mul ((ContinuousOn.div continuousOn_const hr_cont_cube fun y hy => ne_of_gt (hr_pos y hy)).sub
        (ContinuousOn.div (by fun_prop) (hr_cont_cube.pow 3) fun y hy =>
          pow_ne_zero 3 (ne_of_gt (hr_pos y hy)))))
  have hg3_cont : ContinuousOn g3 (cube3 (1 / 2)) := by
    have hr_pos : ∀ y ∈ cube3 (1 / 2), norm3 (sub3 x y) ∈ Set.Ioi (0 : ℝ) := fun y hy =>
      lt_trans (by norm_num) (norm3_sub3_pos_on_cube_half hx hy)
    have h1 : ContinuousOn (fun y => phiGw'' (norm3 (sub3 x y))) (cube3 (1 / 2)) :=
      hphi''_cont.comp hr_cont_cube hr_pos
    have h2 : ContinuousOn (fun y => phiGw' (norm3 (sub3 x y))) (cube3 (1 / 2)) :=
      hphi'_cont.comp hr_cont_cube hr_pos
    refine (h1.mul (ContinuousOn.div (by fun_prop) (hr_cont_cube.pow 2) fun y hy =>
      pow_ne_zero 2 (ne_of_gt (hr_pos y hy)))).add
      (h2.mul ((ContinuousOn.div continuousOn_const hr_cont_cube fun y hy => ne_of_gt (hr_pos y hy)).sub
        (ContinuousOn.div (by fun_prop) (hr_cont_cube.pow 3) fun y hy =>
          pow_ne_zero 3 (ne_of_gt (hr_pos y hy)))))
  have hg1_int := hbg_int g1 hg1_cont
  have hg2_int := hbg_int g2 hg2_cont
  have hg3_int := hbg_int g3 hg3_cont
  have hI1 : (∫ y : Vec3, partial3_1 (partial3_1 bw) y * Gw (sub3 x y)) = ∫ y : Vec3, bw y * g1 y := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ hi1, integral_prod_symm _ hg1_int]
    refine integral_congr_ae (ae_of_all _ fun y23 => ?_)
    dsimp only
    by_cases h23 : y23.1 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ y23.2 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
    · have hf2 : ContDiff ℝ (1 + 1 : ℕ) (fun t : ℝ => bw (t, y23.1, y23.2)) :=
        (bw_contDiff.of_le (by simp)).comp (by fun_prop)
      have hf_supp : ∀ t : ℝ, 2 / 5 ≤ |t| → bw (t, y23.1, y23.2) = 0 := fun t ht =>
        bw_zero_of_norm_ge _ (by
          have h1 : |t| ≤ norm3 (t, y23.1, y23.2) := by
            unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y23.1, sq_nonneg y23.2])
          linarith)
      let c := (x.2.1 - y23.1) ^ 2 + (x.2.2 - y23.2) ^ 2
      have hsub_pos : ∀ t ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2), 0 < (x.1 - t) ^ 2 + c := fun t ht => by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        have hmem : ((t, y23.1, y23.2) : Vec3) ∈ cube3 (1 / 2) := ⟨ht, h23.1, h23.2⟩
        have hr := norm3_sub3_pos_on_cube_half hx hmem
        have hsq : norm3 (sub3 x (t, y23.1, y23.2)) ^ 2 = normSq3 (sub3 x (t, y23.1, y23.2)) :=
          Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
        have hsq' : (x.1 - t) ^ 2 + c = norm3 (sub3 x (t, y23.1, y23.2)) ^ 2 := by
          rw [hsq]; unfold normSq3 dot3 sub3 c; ring
        nlinarith [hr, hsq']
      have hG_lhs : (∫ t : ℝ, partial3_1 (partial3_1 bw) (t, y23.1, y23.2) * Gw (sub3 x (t, y23.1, y23.2))) =
          ∫ t : ℝ, deriv (deriv (fun s => bw (s, y23.1, y23.2))) t *
            phiGw (Real.sqrt ((x.1 - t) ^ 2 + c)) := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only
        by_cases ht : t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
        · have hpos := hsub_pos t (by rwa [Set.uIcc_of_le (by norm_num)])
          have hnr : norm3 (sub3 x (t, y23.1, y23.2)) = Real.sqrt ((x.1 - t) ^ 2 + c) := by
            unfold norm3 normSq3 dot3 sub3 c; congr 1; ring
          rw [Gw_eq_phiGw (by rw [hnr]; exact ne_of_gt (Real.sqrt_pos.mpr hpos)), hnr]; rfl
        · have hgt : 1 / 3 < norm3 (t, y23.1, y23.2) := by
            have : 1 / 2 < |t| := by
              simp only [Set.mem_Icc, not_and, not_le] at ht
              by_cases h1 : -(1 / 2 : ℝ) ≤ t
              · rw [abs_of_nonneg (by linarith [ht h1])]; exact ht h1
              · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
            have h1 : |t| ≤ norm3 (t, y23.1, y23.2) := by
              unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y23.1, sq_nonneg y23.2])
            linarith
          change partial3_1 (partial3_1 bw) (t, y23.1, y23.2) * _ =
            partial3_1 (partial3_1 bw) (t, y23.1, y23.2) * _
          rw [partial3_11_bw_zero hgt, zero_mul, zero_mul]
      change (∫ t : ℝ, partial3_1 (partial3_1 bw) (t, y23.1, y23.2) * Gw (sub3 x (t, y23.1, y23.2))) =
        ∫ t : ℝ, bw (t, y23.1, y23.2) * g1 (t, y23.1, y23.2)
      rw [hG_lhs]
      have hstep := ibp2_1d_half hf2 hf_supp
        (g := fun s => phiGw (Real.sqrt ((x.1 - s) ^ 2 + c)))
        (g' := fun s => phiGw' (Real.sqrt ((x.1 - s) ^ 2 + c)) * (-(x.1 - s) / Real.sqrt ((x.1 - s) ^ 2 + c)))
        (g'' := fun s => phiGw'' (Real.sqrt ((x.1 - s) ^ 2 + c)) * ((x.1 - s) ^ 2 / Real.sqrt ((x.1 - s) ^ 2 + c) ^ 2) +
          phiGw' (Real.sqrt ((x.1 - s) ^ 2 + c)) * (1 / Real.sqrt ((x.1 - s) ^ 2 + c) - (x.1 - s) ^ 2 / Real.sqrt ((x.1 - s) ^ 2 + c) ^ 3))
        (fun t ht => (hasDerivAt_phiGw_slice x.1 c t (hsub_pos t ht)).1)
        (fun t ht => (hasDerivAt_phiGw_slice x.1 c t (hsub_pos t ht)).2)
        (by
          have hrc : ContinuousOn (fun s : ℝ => Real.sqrt ((x.1 - s) ^ 2 + c)) (Set.uIcc (-(1 / 2 : ℝ)) (1 / 2)) := by fun_prop
          exact (hphi'_cont.comp hrc fun t ht => Real.sqrt_pos.mpr (hsub_pos t ht)).mul
            (ContinuousOn.div (by fun_prop) hrc fun t ht => ne_of_gt (Real.sqrt_pos.mpr (hsub_pos t ht))))
        (by
          have hrc : ContinuousOn (fun s : ℝ => Real.sqrt ((x.1 - s) ^ 2 + c)) (Set.uIcc (-(1 / 2 : ℝ)) (1 / 2)) := by fun_prop
          exact ((hphi''_cont.comp hrc fun t ht => Real.sqrt_pos.mpr (hsub_pos t ht)).mul
            (ContinuousOn.div (by fun_prop) (hrc.pow 2) fun t ht => pow_ne_zero 2 (ne_of_gt (Real.sqrt_pos.mpr (hsub_pos t ht))))).add
            ((hphi'_cont.comp hrc fun t ht => Real.sqrt_pos.mpr (hsub_pos t ht)).mul
              ((ContinuousOn.div continuousOn_const hrc fun t ht => ne_of_gt (Real.sqrt_pos.mpr (hsub_pos t ht))).sub
                (ContinuousOn.div (by fun_prop) (hrc.pow 3) fun t ht => pow_ne_zero 3 (ne_of_gt (Real.sqrt_pos.mpr (hsub_pos t ht)))))))
      rw [hstep]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      have hnr : norm3 (sub3 x (t, y23.1, y23.2)) = Real.sqrt ((x.1 - t) ^ 2 + c) := by
        unfold norm3 normSq3 dot3 sub3 c; congr 1; ring
      dsimp only [g1]; rw [hnr]
    · have hgt_all : ∀ t : ℝ, 1 / 3 < norm3 (t, y23.1, y23.2) := fun t => by
        have hbig : 1 / 2 < max |y23.1| |y23.2| := by
          rw [not_and_or] at h23
          rcases h23 with h1 | h2
          · refine lt_of_lt_of_le ?_ (le_max_left _ _)
            simp only [Set.mem_Icc, not_and, not_le] at h1
            by_cases ha : -(1 / 2 : ℝ) ≤ y23.1
            · rw [abs_of_nonneg (by linarith [h1 ha])]; exact h1 ha
            · push Not at ha; rw [abs_of_neg (by linarith)]; linarith
          · refine lt_of_lt_of_le ?_ (le_max_right _ _)
            simp only [Set.mem_Icc, not_and, not_le] at h2
            by_cases ha : -(1 / 2 : ℝ) ≤ y23.2
            · rw [abs_of_nonneg (by linarith [h2 ha])]; exact h2 ha
            · push Not at ha; rw [abs_of_neg (by linarith)]; linarith
        have hm_le : max |y23.1| |y23.2| ≤ norm3 (t, y23.1, y23.2) := by
          refine max_le ?_ ?_
          · unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t, sq_nonneg y23.2])
          · unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t, sq_nonneg y23.1])
        linarith
      change (∫ t : ℝ, partial3_1 (partial3_1 bw) (t, y23.1, y23.2) * Gw (sub3 x (t, y23.1, y23.2))) =
        ∫ t : ℝ, bw (t, y23.1, y23.2) * g1 (t, y23.1, y23.2)
      have hzeroL : (fun t : ℝ => partial3_1 (partial3_1 bw) (t, y23.1, y23.2) * Gw (sub3 x (t, y23.1, y23.2))) = 0 := by
        ext t; simp only [Pi.zero_apply]; rw [partial3_11_bw_zero (hgt_all t), zero_mul]
      have hzeroR : (fun t : ℝ => bw (t, y23.1, y23.2) * g1 (t, y23.1, y23.2)) = 0 := by
        ext t; simp only [Pi.zero_apply]; rw [bw_zero_of_norm_ge _ (le_of_lt (hgt_all t)), zero_mul]
      rw [hzeroL, hzeroR]
  have hI2 : (∫ y : Vec3, partial3_2 (partial3_2 bw) y * Gw (sub3 x y)) = ∫ y : Vec3, bw y * g2 y := by
    rw [← measurePreserving_swap12Vec3.integral_comp swap12Vec3.measurableEmbedding
          (fun y => partial3_2 (partial3_2 bw) y * Gw (sub3 x y)),
        ← measurePreserving_swap12Vec3.integral_comp swap12Vec3.measurableEmbedding
          (fun y => bw y * g2 y)]
    have hiL : Integrable (fun y : Vec3 => partial3_2 (partial3_2 bw) (swap12Vec3 y) * Gw (sub3 x (swap12Vec3 y))) volume :=
      measurePreserving_swap12Vec3.integrable_comp_of_integrable hi2
    have hiR : Integrable (fun y : Vec3 => bw (swap12Vec3 y) * g2 (swap12Vec3 y)) volume :=
      measurePreserving_swap12Vec3.integrable_comp_of_integrable hg2_int
    rw [Measure.volume_eq_prod, integral_prod_symm _ hiL, integral_prod_symm _ hiR]
    refine integral_congr_ae (ae_of_all _ fun y13 => ?_)
    dsimp only [swap12Vec3, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    by_cases h13 : y13.1 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ y13.2 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
    · have hf2 : ContDiff ℝ (1 + 1 : ℕ) (fun t : ℝ => bw (y13.1, t, y13.2)) :=
        (bw_contDiff.of_le (by simp)).comp (by fun_prop)
      have hf_supp : ∀ t : ℝ, 2 / 5 ≤ |t| → bw (y13.1, t, y13.2) = 0 := fun t ht =>
        bw_zero_of_norm_ge _ (by
          have h1 : |t| ≤ norm3 (y13.1, t, y13.2) := by
            unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y13.1, sq_nonneg y13.2])
          linarith)
      let c := (x.1 - y13.1) ^ 2 + (x.2.2 - y13.2) ^ 2
      have hsub_pos : ∀ t ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2), 0 < (x.2.1 - t) ^ 2 + c := fun t ht => by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        have hmem : ((y13.1, t, y13.2) : Vec3) ∈ cube3 (1 / 2) := ⟨h13.1, ht, h13.2⟩
        have hr := norm3_sub3_pos_on_cube_half hx hmem
        have hsq : norm3 (sub3 x (y13.1, t, y13.2)) ^ 2 = normSq3 (sub3 x (y13.1, t, y13.2)) :=
          Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
        have hsq' : (x.2.1 - t) ^ 2 + c = norm3 (sub3 x (y13.1, t, y13.2)) ^ 2 := by
          rw [hsq]; unfold normSq3 dot3 sub3 c; ring
        nlinarith [hr, hsq']
      have hG_lhs : (∫ t : ℝ, partial3_2 (partial3_2 bw) (y13.1, t, y13.2) * Gw (sub3 x (y13.1, t, y13.2))) =
          ∫ t : ℝ, deriv (deriv (fun s => bw (y13.1, s, y13.2))) t *
            phiGw (Real.sqrt ((x.2.1 - t) ^ 2 + c)) := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only
        by_cases ht : t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
        · have hpos := hsub_pos t (by rwa [Set.uIcc_of_le (by norm_num)])
          have hnr : norm3 (sub3 x (y13.1, t, y13.2)) = Real.sqrt ((x.2.1 - t) ^ 2 + c) := by
            unfold norm3 normSq3 dot3 sub3 c; congr 1; ring
          rw [Gw_eq_phiGw (by rw [hnr]; exact ne_of_gt (Real.sqrt_pos.mpr hpos)), hnr]; rfl
        · have hgt : 1 / 3 < norm3 (y13.1, t, y13.2) := by
            have : 1 / 2 < |t| := by
              simp only [Set.mem_Icc, not_and, not_le] at ht
              by_cases h1 : -(1 / 2 : ℝ) ≤ t
              · rw [abs_of_nonneg (by linarith [ht h1])]; exact ht h1
              · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
            have h1 : |t| ≤ norm3 (y13.1, t, y13.2) := by
              unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y13.1, sq_nonneg y13.2])
            linarith
          change partial3_2 (partial3_2 bw) (y13.1, t, y13.2) * _ =
            partial3_2 (partial3_2 bw) (y13.1, t, y13.2) * _
          rw [partial3_22_bw_zero hgt, zero_mul, zero_mul]
      rw [hG_lhs]
      have hstep := ibp2_1d_half hf2 hf_supp
        (g := fun s => phiGw (Real.sqrt ((x.2.1 - s) ^ 2 + c)))
        (g' := fun s => phiGw' (Real.sqrt ((x.2.1 - s) ^ 2 + c)) * (-(x.2.1 - s) / Real.sqrt ((x.2.1 - s) ^ 2 + c)))
        (g'' := fun s => phiGw'' (Real.sqrt ((x.2.1 - s) ^ 2 + c)) * ((x.2.1 - s) ^ 2 / Real.sqrt ((x.2.1 - s) ^ 2 + c) ^ 2) +
          phiGw' (Real.sqrt ((x.2.1 - s) ^ 2 + c)) * (1 / Real.sqrt ((x.2.1 - s) ^ 2 + c) - (x.2.1 - s) ^ 2 / Real.sqrt ((x.2.1 - s) ^ 2 + c) ^ 3))
        (fun t ht => (hasDerivAt_phiGw_slice x.2.1 c t (hsub_pos t ht)).1)
        (fun t ht => (hasDerivAt_phiGw_slice x.2.1 c t (hsub_pos t ht)).2)
        (by
          have hrc : ContinuousOn (fun s : ℝ => Real.sqrt ((x.2.1 - s) ^ 2 + c)) (Set.uIcc (-(1 / 2 : ℝ)) (1 / 2)) := by fun_prop
          exact (hphi'_cont.comp hrc fun t ht => Real.sqrt_pos.mpr (hsub_pos t ht)).mul
            (ContinuousOn.div (by fun_prop) hrc fun t ht => ne_of_gt (Real.sqrt_pos.mpr (hsub_pos t ht))))
        (by
          have hrc : ContinuousOn (fun s : ℝ => Real.sqrt ((x.2.1 - s) ^ 2 + c)) (Set.uIcc (-(1 / 2 : ℝ)) (1 / 2)) := by fun_prop
          exact ((hphi''_cont.comp hrc fun t ht => Real.sqrt_pos.mpr (hsub_pos t ht)).mul
            (ContinuousOn.div (by fun_prop) (hrc.pow 2) fun t ht => pow_ne_zero 2 (ne_of_gt (Real.sqrt_pos.mpr (hsub_pos t ht))))).add
            ((hphi'_cont.comp hrc fun t ht => Real.sqrt_pos.mpr (hsub_pos t ht)).mul
              ((ContinuousOn.div continuousOn_const hrc fun t ht => ne_of_gt (Real.sqrt_pos.mpr (hsub_pos t ht))).sub
                (ContinuousOn.div (by fun_prop) (hrc.pow 3) fun t ht => pow_ne_zero 3 (ne_of_gt (Real.sqrt_pos.mpr (hsub_pos t ht)))))))
      rw [hstep]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      have hnr : norm3 (sub3 x (y13.1, t, y13.2)) = Real.sqrt ((x.2.1 - t) ^ 2 + c) := by
        unfold norm3 normSq3 dot3 sub3 c; congr 1; ring
      dsimp only [g2]; rw [hnr]
    · have hgt_all : ∀ t : ℝ, 1 / 3 < norm3 (y13.1, t, y13.2) := fun t => by
        have hbig : 1 / 2 < max |y13.1| |y13.2| := by
          rw [not_and_or] at h13
          rcases h13 with h1 | h2
          · refine lt_of_lt_of_le ?_ (le_max_left _ _)
            simp only [Set.mem_Icc, not_and, not_le] at h1
            by_cases ha : -(1 / 2 : ℝ) ≤ y13.1
            · rw [abs_of_nonneg (by linarith [h1 ha])]; exact h1 ha
            · push Not at ha; rw [abs_of_neg (by linarith)]; linarith
          · refine lt_of_lt_of_le ?_ (le_max_right _ _)
            simp only [Set.mem_Icc, not_and, not_le] at h2
            by_cases ha : -(1 / 2 : ℝ) ≤ y13.2
            · rw [abs_of_nonneg (by linarith [h2 ha])]; exact h2 ha
            · push Not at ha; rw [abs_of_neg (by linarith)]; linarith
        have hm_le : max |y13.1| |y13.2| ≤ norm3 (y13.1, t, y13.2) := by
          refine max_le ?_ ?_
          · unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t, sq_nonneg y13.2])
          · unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t, sq_nonneg y13.1])
        linarith
      have hzeroL : (fun t : ℝ => partial3_2 (partial3_2 bw) (y13.1, t, y13.2) * Gw (sub3 x (y13.1, t, y13.2))) = 0 := by
        ext t; simp only [Pi.zero_apply]; rw [partial3_22_bw_zero (hgt_all t), zero_mul]
      have hzeroR : (fun t : ℝ => bw (y13.1, t, y13.2) * g2 (y13.1, t, y13.2)) = 0 := by
        ext t; simp only [Pi.zero_apply]; rw [bw_zero_of_norm_ge _ (le_of_lt (hgt_all t)), zero_mul]
      rw [hzeroL, hzeroR]
  have hI3 : (∫ y : Vec3, partial3_3 (partial3_3 bw) y * Gw (sub3 x y)) = ∫ y : Vec3, bw y * g3 y := by
    rw [← measurePreserving_swap13Vec3.integral_comp swap13Vec3.measurableEmbedding
          (fun y => partial3_3 (partial3_3 bw) y * Gw (sub3 x y)),
        ← measurePreserving_swap13Vec3.integral_comp swap13Vec3.measurableEmbedding
          (fun y => bw y * g3 y)]
    have hiL : Integrable (fun y : Vec3 => partial3_3 (partial3_3 bw) (swap13Vec3 y) * Gw (sub3 x (swap13Vec3 y))) volume :=
      measurePreserving_swap13Vec3.integrable_comp_of_integrable hi3
    have hiR : Integrable (fun y : Vec3 => bw (swap13Vec3 y) * g3 (swap13Vec3 y)) volume :=
      measurePreserving_swap13Vec3.integrable_comp_of_integrable hg3_int
    rw [Measure.volume_eq_prod, integral_prod_symm _ hiL, integral_prod_symm _ hiR]
    refine integral_congr_ae (ae_of_all _ fun y21 => ?_)
    dsimp only [swap13Vec3, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    by_cases h21 : y21.1 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ y21.2 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
    · have hf2 : ContDiff ℝ (1 + 1 : ℕ) (fun t : ℝ => bw (y21.2, y21.1, t)) :=
        (bw_contDiff.of_le (by simp)).comp (by fun_prop)
      have hf_supp : ∀ t : ℝ, 2 / 5 ≤ |t| → bw (y21.2, y21.1, t) = 0 := fun t ht =>
        bw_zero_of_norm_ge _ (by
          have h1 : |t| ≤ norm3 (y21.2, y21.1, t) := by
            unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y21.1, sq_nonneg y21.2])
          linarith)
      let c := (x.1 - y21.2) ^ 2 + (x.2.1 - y21.1) ^ 2
      have hsub_pos : ∀ t ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2), 0 < (x.2.2 - t) ^ 2 + c := fun t ht => by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        have hmem : ((y21.2, y21.1, t) : Vec3) ∈ cube3 (1 / 2) := ⟨h21.2, h21.1, ht⟩
        have hr := norm3_sub3_pos_on_cube_half hx hmem
        have hsq : norm3 (sub3 x (y21.2, y21.1, t)) ^ 2 = normSq3 (sub3 x (y21.2, y21.1, t)) :=
          Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
        have hsq' : (x.2.2 - t) ^ 2 + c = norm3 (sub3 x (y21.2, y21.1, t)) ^ 2 := by
          rw [hsq]; unfold normSq3 dot3 sub3 c; ring
        nlinarith [hr, hsq']
      have hG_lhs : (∫ t : ℝ, partial3_3 (partial3_3 bw) (y21.2, y21.1, t) * Gw (sub3 x (y21.2, y21.1, t))) =
          ∫ t : ℝ, deriv (deriv (fun s => bw (y21.2, y21.1, s))) t *
            phiGw (Real.sqrt ((x.2.2 - t) ^ 2 + c)) := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only
        by_cases ht : t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
        · have hpos := hsub_pos t (by rwa [Set.uIcc_of_le (by norm_num)])
          have hnr : norm3 (sub3 x (y21.2, y21.1, t)) = Real.sqrt ((x.2.2 - t) ^ 2 + c) := by
            unfold norm3 normSq3 dot3 sub3 c; congr 1; ring
          rw [Gw_eq_phiGw (by rw [hnr]; exact ne_of_gt (Real.sqrt_pos.mpr hpos)), hnr]; rfl
        · have hgt : 1 / 3 < norm3 (y21.2, y21.1, t) := by
            have : 1 / 2 < |t| := by
              simp only [Set.mem_Icc, not_and, not_le] at ht
              by_cases h1 : -(1 / 2 : ℝ) ≤ t
              · rw [abs_of_nonneg (by linarith [ht h1])]; exact ht h1
              · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
            have h1 : |t| ≤ norm3 (y21.2, y21.1, t) := by
              unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y21.1, sq_nonneg y21.2])
            linarith
          change partial3_3 (partial3_3 bw) (y21.2, y21.1, t) * _ =
            partial3_3 (partial3_3 bw) (y21.2, y21.1, t) * _
          rw [partial3_33_bw_zero hgt, zero_mul, zero_mul]
      rw [hG_lhs]
      have hstep := ibp2_1d_half hf2 hf_supp
        (g := fun s => phiGw (Real.sqrt ((x.2.2 - s) ^ 2 + c)))
        (g' := fun s => phiGw' (Real.sqrt ((x.2.2 - s) ^ 2 + c)) * (-(x.2.2 - s) / Real.sqrt ((x.2.2 - s) ^ 2 + c)))
        (g'' := fun s => phiGw'' (Real.sqrt ((x.2.2 - s) ^ 2 + c)) * ((x.2.2 - s) ^ 2 / Real.sqrt ((x.2.2 - s) ^ 2 + c) ^ 2) +
          phiGw' (Real.sqrt ((x.2.2 - s) ^ 2 + c)) * (1 / Real.sqrt ((x.2.2 - s) ^ 2 + c) - (x.2.2 - s) ^ 2 / Real.sqrt ((x.2.2 - s) ^ 2 + c) ^ 3))
        (fun t ht => (hasDerivAt_phiGw_slice x.2.2 c t (hsub_pos t ht)).1)
        (fun t ht => (hasDerivAt_phiGw_slice x.2.2 c t (hsub_pos t ht)).2)
        (by
          have hrc : ContinuousOn (fun s : ℝ => Real.sqrt ((x.2.2 - s) ^ 2 + c)) (Set.uIcc (-(1 / 2 : ℝ)) (1 / 2)) := by fun_prop
          exact (hphi'_cont.comp hrc fun t ht => Real.sqrt_pos.mpr (hsub_pos t ht)).mul
            (ContinuousOn.div (by fun_prop) hrc fun t ht => ne_of_gt (Real.sqrt_pos.mpr (hsub_pos t ht))))
        (by
          have hrc : ContinuousOn (fun s : ℝ => Real.sqrt ((x.2.2 - s) ^ 2 + c)) (Set.uIcc (-(1 / 2 : ℝ)) (1 / 2)) := by fun_prop
          exact ((hphi''_cont.comp hrc fun t ht => Real.sqrt_pos.mpr (hsub_pos t ht)).mul
            (ContinuousOn.div (by fun_prop) (hrc.pow 2) fun t ht => pow_ne_zero 2 (ne_of_gt (Real.sqrt_pos.mpr (hsub_pos t ht))))).add
            ((hphi'_cont.comp hrc fun t ht => Real.sqrt_pos.mpr (hsub_pos t ht)).mul
              ((ContinuousOn.div continuousOn_const hrc fun t ht => ne_of_gt (Real.sqrt_pos.mpr (hsub_pos t ht))).sub
                (ContinuousOn.div (by fun_prop) (hrc.pow 3) fun t ht => pow_ne_zero 3 (ne_of_gt (Real.sqrt_pos.mpr (hsub_pos t ht)))))))
      rw [hstep]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      have hnr : norm3 (sub3 x (y21.2, y21.1, t)) = Real.sqrt ((x.2.2 - t) ^ 2 + c) := by
        unfold norm3 normSq3 dot3 sub3 c; congr 1; ring
      dsimp only [g3]; rw [hnr]
    · have hgt_all : ∀ t : ℝ, 1 / 3 < norm3 (y21.2, y21.1, t) := fun t => by
        have hbig : 1 / 2 < max |y21.1| |y21.2| := by
          rw [not_and_or] at h21
          rcases h21 with h1 | h2
          · refine lt_of_lt_of_le ?_ (le_max_left _ _)
            simp only [Set.mem_Icc, not_and, not_le] at h1
            by_cases ha : -(1 / 2 : ℝ) ≤ y21.1
            · rw [abs_of_nonneg (by linarith [h1 ha])]; exact h1 ha
            · push Not at ha; rw [abs_of_neg (by linarith)]; linarith
          · refine lt_of_lt_of_le ?_ (le_max_right _ _)
            simp only [Set.mem_Icc, not_and, not_le] at h2
            by_cases ha : -(1 / 2 : ℝ) ≤ y21.2
            · rw [abs_of_nonneg (by linarith [h2 ha])]; exact h2 ha
            · push Not at ha; rw [abs_of_neg (by linarith)]; linarith
        have hm_le : max |y21.1| |y21.2| ≤ norm3 (y21.2, y21.1, t) := by
          refine max_le ?_ ?_
          · unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t, sq_nonneg y21.2])
          · unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t, sq_nonneg y21.1])
        linarith
      have hzeroL : (fun t : ℝ => partial3_3 (partial3_3 bw) (y21.2, y21.1, t) * Gw (sub3 x (y21.2, y21.1, t))) = 0 := by
        ext t; simp only [Pi.zero_apply]; rw [partial3_33_bw_zero (hgt_all t), zero_mul]
      have hzeroR : (fun t : ℝ => bw (y21.2, y21.1, t) * g3 (y21.2, y21.1, t)) = 0 := by
        ext t; simp only [Pi.zero_apply]; rw [bw_zero_of_norm_ge _ (le_of_lt (hgt_all t)), zero_mul]
      rw [hzeroL, hzeroR]
  rw [hHw_split, hI1, hI2, hI3]
  have hg12_int : Integrable (fun y : Vec3 => bw y * g1 y + bw y * g2 y) volume := hg1_int.add hg2_int
  have hg123_int : Integrable (fun y : Vec3 => (bw y * g1 y + bw y * g2 y) + bw y * g3 y) volume :=
    hg12_int.add hg3_int
  rw [← integral_add hg1_int hg2_int, ← integral_add hg12_int hg3_int, ← integral_sub hi0 hg123_int]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  by_cases hy : y ∈ cube3 (1 / 2)
  · have hrew : bw y * Gw (sub3 x y) - (bw y * g1 y + bw y * g2 y + bw y * g3 y) =
        bw y * (Gw (sub3 x y) - (g1 y + g2 y + g3 y)) := by ring
    rw [hrew, hsum_g y hy]
  · rw [bw_zero_of_not_cube_half hy]; ring

private noncomputable def CHw : ℝ :=
  max ((∫ y : Vec3, |Kw y|) * 10001 * Real.exp 4)
      ((∫ y : Vec3, bw y) * 3000000 * Real.exp (4 / 3)) + 1

private lemma CHw_pos : 0 < CHw := by
  unfold CHw
  have h1 : 0 ≤ (∫ y : Vec3, |Kw y|) * 10001 * Real.exp 4 :=
    mul_nonneg (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)) (Real.exp_pos _).le
  linarith [le_max_left ((∫ y : Vec3, |Kw y|) * 10001 * Real.exp 4)
    ((∫ y : Vec3, bw y) * 3000000 * Real.exp (4 / 3))]

private lemma Hw_exp4_bound (x : Vec3) : |Hw x| ≤ CHw * Real.exp (-4 * norm3 x) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnx_nn : 0 ≤ norm3 x := Real.sqrt_nonneg _
  by_cases hx : 1 < norm3 x
  · rw [Hw_eq_ibp_of_norm_gt_one hx]
    have hpt : ∀ y : Vec3,
        |bw y * (15 * Real.exp (-4 * norm3 (sub3 x y)) / (4 * Real.pi * norm3 (sub3 x y)) +
          10000 * (20 / norm3 (sub3 x y) - 99) * Real.exp (-10 * norm3 (sub3 x y)))| ≤
        (3000000 * Real.exp (4 / 3) * Real.exp (-4 * norm3 x)) * bw y := by
      intro y
      by_cases hy : 1 / 3 ≤ norm3 y
      · rw [bw_zero_of_norm_ge y hy, zero_mul, mul_zero, abs_zero]
      · push Not at hy
        have htri : norm3 x ≤ norm3 (sub3 x y) + norm3 y := by
          have hsq : normSq3 x ≤ (norm3 (sub3 x y) + norm3 y) ^ 2 := by
            have ha : norm3 (sub3 x y) ^ 2 = normSq3 (sub3 x y) := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
            have hb : norm3 y ^ 2 = normSq3 y := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
            have hcs : (dot3 (sub3 x y) y) ^ 2 ≤ normSq3 (sub3 x y) * normSq3 y := by
              unfold normSq3 dot3
              nlinarith [sq_nonneg ((sub3 x y).1 * y.2.1 - (sub3 x y).2.1 * y.1),
                sq_nonneg ((sub3 x y).1 * y.2.2 - (sub3 x y).2.2 * y.1),
                sq_nonneg ((sub3 x y).2.1 * y.2.2 - (sub3 x y).2.2 * y.2.1)]
            have hcs' : dot3 (sub3 x y) y ≤ norm3 (sub3 x y) * norm3 y := by
              unfold norm3
              rw [← Real.sqrt_mul (by unfold normSq3 dot3; nlinarith)]
              exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
            have hexp : normSq3 x = normSq3 (sub3 x y) + normSq3 y + 2 * dot3 (sub3 x y) y := by
              unfold normSq3 dot3 sub3; ring
            nlinarith
          unfold norm3
          calc Real.sqrt (normSq3 x) ≤ Real.sqrt ((norm3 (sub3 x y) + norm3 y) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = norm3 (sub3 x y) + norm3 y := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        set r := norm3 (sub3 x y)
        have hr_ge : 2 / 3 ≤ r := by linarith
        have hr_pos : 0 < r := by linarith
        have hexp4 : Real.exp (-4 * r) ≤ Real.exp (4 / 3) * Real.exp (-4 * norm3 x) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have hexp10 : Real.exp (-10 * r) ≤ Real.exp (-4 * r) := Real.exp_le_exp.mpr (by linarith)
        have ht1 : |15 * Real.exp (-4 * r) / (4 * Real.pi * r)| ≤ 15 * Real.exp (-4 * r) := by
          rw [abs_of_nonneg (by positivity)]
          have hden : (1 : ℝ) ≤ 4 * Real.pi * r := by nlinarith [Real.two_le_pi]
          exact div_le_self (by positivity) hden
        have ht2 : |10000 * (20 / r - 99) * Real.exp (-10 * r)| ≤ 2000000 * Real.exp (-4 * r) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10000), abs_of_pos (Real.exp_pos _)]
          have h20 : |20 / r - 99| ≤ 200 := by
            have h1 : 20 / r ≤ 30 := by rw [div_le_iff₀ hr_pos]; linarith
            have h2 : 0 ≤ 20 / r := by positivity
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          calc 10000 * |20 / r - 99| * Real.exp (-10 * r)
              ≤ 10000 * 200 * Real.exp (-4 * r) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h20 (by norm_num)) hexp10 (Real.exp_pos _).le (by norm_num)
            _ = 2000000 * Real.exp (-4 * r) := by ring
        have hsum_abs : |15 * Real.exp (-4 * r) / (4 * Real.pi * r) +
            10000 * (20 / r - 99) * Real.exp (-10 * r)| ≤ 3000000 * Real.exp (4 / 3) * Real.exp (-4 * norm3 x) := by
          calc _ ≤ |15 * Real.exp (-4 * r) / (4 * Real.pi * r)| + |10000 * (20 / r - 99) * Real.exp (-10 * r)| :=
                abs_add_le _ _
            _ ≤ 15 * Real.exp (-4 * r) + 2000000 * Real.exp (-4 * r) := add_le_add ht1 ht2
            _ ≤ 3000000 * Real.exp (-4 * r) := by linarith [Real.exp_pos (-4 * r)]
            _ ≤ 3000000 * (Real.exp (4 / 3) * Real.exp (-4 * norm3 x)) :=
                mul_le_mul_of_nonneg_left hexp4 (by norm_num)
            _ = 3000000 * Real.exp (4 / 3) * Real.exp (-4 * norm3 x) := by ring
        rw [abs_mul, abs_of_nonneg (bw_nonneg y), mul_comm]
        exact mul_le_mul_of_nonneg_right hsum_abs (bw_nonneg y)
    have hbw_int : Integrable bw volume :=
      bw_contDiff.continuous.integrable_of_hasCompactSupport bw_hasCompactSupport
    have hle := norm_integral_le_of_norm_le (hbw_int.const_mul (3000000 * Real.exp (4 / 3) * Real.exp (-4 * norm3 x)))
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hpt y)
    rw [Real.norm_eq_abs, integral_const_mul] at hle
    have hC : (∫ y : Vec3, bw y) * 3000000 * Real.exp (4 / 3) ≤ CHw := by
      unfold CHw; linarith [le_max_right ((∫ y : Vec3, |Kw y|) * 10001 * Real.exp 4)
        ((∫ y : Vec3, bw y) * 3000000 * Real.exp (4 / 3))]
    calc |∫ y : Vec3, bw y * (15 * Real.exp (-4 * norm3 (sub3 x y)) / (4 * Real.pi * norm3 (sub3 x y)) +
            10000 * (20 / norm3 (sub3 x y) - 99) * Real.exp (-10 * norm3 (sub3 x y)))|
        ≤ 3000000 * Real.exp (4 / 3) * Real.exp (-4 * norm3 x) * ∫ y : Vec3, bw y := hle
      _ = ((∫ y : Vec3, bw y) * 3000000 * Real.exp (4 / 3)) * Real.exp (-4 * norm3 x) := by ring
      _ ≤ CHw * Real.exp (-4 * norm3 x) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
  · push Not at hx
    unfold Hw
    have hK_int : Integrable (fun y : Vec3 => |Kw y|) volume :=
      Kw_contDiff.continuous.abs.integrable_of_hasCompactSupport Kw_hasCompactSupport.abs
    have hle := norm_integral_le_of_norm_le
      (f := fun y : Vec3 => Kw y * Gw (sub3 x y))
      (hK_int.const_mul (10001 : ℝ))
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Gw_nonneg (sub3 x y))]
        calc |Kw y| * Gw (sub3 x y) ≤ |Kw y| * 10001 := mul_le_mul_of_nonneg_left (Gw_le_const (sub3 x y)) (abs_nonneg (Kw y))
          _ = 10001 * |Kw y| := mul_comm _ _)
    rw [Real.norm_eq_abs, integral_const_mul] at hle
    have hexp : 1 ≤ Real.exp 4 * Real.exp (-4 * norm3 x) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have hC : (∫ y : Vec3, |Kw y|) * 10001 * Real.exp 4 ≤ CHw := by
      unfold CHw; linarith [le_max_left ((∫ y : Vec3, |Kw y|) * 10001 * Real.exp 4)
        ((∫ y : Vec3, bw y) * 3000000 * Real.exp (4 / 3))]
    have hK_nn : 0 ≤ (∫ y : Vec3, |Kw y|) * 10001 :=
      mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)
    calc |∫ y : Vec3, Kw y * Gw (sub3 x y)|
        ≤ 10001 * ∫ y : Vec3, |Kw y| := hle
      _ = ((∫ y : Vec3, |Kw y|) * 10001) * 1 := by ring
      _ ≤ ((∫ y : Vec3, |Kw y|) * 10001) * (Real.exp 4 * Real.exp (-4 * norm3 x)) :=
          mul_le_mul_of_nonneg_left hexp hK_nn
      _ = ((∫ y : Vec3, |Kw y|) * 10001 * Real.exp 4) * Real.exp (-4 * norm3 x) := by ring
      _ ≤ CHw * Real.exp (-4 * norm3 x) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le

private lemma Hw_measurable : Measurable Hw := by
  have hmeas : Measurable (fun p : Vec3 × Vec3 => Kw p.2 * Gw (sub3 p.1 p.2)) :=
    (Kw_contDiff.continuous.measurable.comp measurable_snd).mul
      (Gw_measurable.comp (sub3_meas.comp (measurable_fst.prodMk measurable_snd)))
  exact hmeas.stronglyMeasurable.integral_prod_right'.measurable

/-! ### Section C: Amputated Four-Point Source `Ujw := -2 * ampConv4 Kw Dw` and Star Factorization -/

private noncomputable def Ujw (u : Vec3 × Vec3 × Vec3) : ℝ :=
  -2 * ampConv4 Kw Dw u

private lemma integrable_exp_neg_norm3 : Integrable (fun w : Vec3 => Real.exp (-norm3 w)) volume := by
  have h1 : Integrable (fun t : ℝ => Real.exp (-(1 / 3 : ℝ) * |t|)) volume := by
    have hpos : IntegrableOn (fun t : ℝ => Real.exp (-(1 / 3 : ℝ) * t)) (Ioi 0) := by
      simpa using integrableOn_exp_mul_Ioi (a := -(1 / 3 : ℝ)) (by norm_num) 0
    have hneg : IntegrableOn (fun t : ℝ => Real.exp (-(1 / 3 : ℝ) * (-t))) (Iio 0) := by
      have h1 := ((integrable_indicator_iff measurableSet_Ioi).mpr hpos).comp_neg
      rw [← integrable_indicator_iff measurableSet_Iio]
      refine h1.congr (ae_of_all _ fun t => ?_)
      dsimp only
      by_cases ht : t ∈ Iio (0 : ℝ)
      · have ht' : -t ∈ Ioi (0 : ℝ) := by simp only [mem_Iio, mem_Ioi] at *; linarith
        rw [indicator_of_mem ht, indicator_of_mem ht']
      · have ht' : -t ∉ Ioi (0 : ℝ) := fun h => ht (by simp only [mem_Iio, mem_Ioi] at *; linarith)
        rw [indicator_of_notMem ht, indicator_of_notMem ht']
    have huniv : (univ : Set ℝ) = Iio 0 ∪ ({0} ∪ Ioi 0) := by
      ext t; simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, true_iff]
      exact lt_trichotomy t 0
    rw [← integrableOn_univ, huniv]
    refine (hneg.congr_fun (fun t ht => by rw [abs_of_neg ht]) measurableSet_Iio).union
      ((integrableOn_singleton (hx := by simp)).union
        (hpos.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi))
  have h2 : Integrable (fun p : ℝ × ℝ => Real.exp (-(1 / 3 : ℝ) * |p.1|) * Real.exp (-(1 / 3 : ℝ) * |p.2|)) volume := by
    rw [Measure.volume_eq_prod]; exact h1.mul_prod h1
  have h3 : Integrable (fun w : Vec3 =>
      Real.exp (-(1 / 3 : ℝ) * |w.1|) * (Real.exp (-(1 / 3 : ℝ) * |w.2.1|) * Real.exp (-(1 / 3 : ℝ) * |w.2.2|))) volume := by
    rw [Measure.volume_eq_prod]; exact h1.mul_prod h2
  have hcont_exp : Continuous (fun w : Vec3 => Real.exp (-norm3 w)) := by
    unfold norm3 normSq3 dot3; fun_prop
  refine h3.mono' hcont_exp.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1' : |w.1| ≤ norm3 w := by
    unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.2.1, sq_nonneg w.2.2])
  have h2' : |w.2.1| ≤ norm3 w := by
    unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.1, sq_nonneg w.2.2])
  have h3' : |w.2.2| ≤ norm3 w := by
    unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.1, sq_nonneg w.2.1])
  linarith

private lemma ampConv4_Kw_Dw_eq_star (u : Vec3 × Vec3 × Vec3) :
    ampConv4 Kw Dw u =
      ∫ w : Vec3, Hw (sub3 u.1 w) * Hw (sub3 u.2.1 w) * Hw (sub3 u.2.2 w) * Hw (neg3 w) := by
  unfold ampConv4
  let F : (Vec3 × Vec3 × Vec3 × Vec3) × Vec3 → ℝ := fun p =>
    (Kw p.1.1 * Gw (sub3 (sub3 u.1 p.2) p.1.1)) *
    ((Kw p.1.2.1 * Gw (sub3 (sub3 u.2.1 p.2) p.1.2.1)) *
     ((Kw p.1.2.2.1 * Gw (sub3 (sub3 u.2.2 p.2) p.1.2.2.1)) *
      (Kw p.1.2.2.2 * Gw (sub3 (neg3 p.2) p.1.2.2.2))))
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    have hKw_m : Measurable Kw := Kw_contDiff.continuous.measurable
    have hm1 : Measurable (fun p : (Vec3 × Vec3 × Vec3 × Vec3) × Vec3 =>
        Kw p.1.1 * Gw (sub3 (sub3 u.1 p.2) p.1.1)) :=
      (hKw_m.comp (measurable_fst.comp measurable_fst)).mul
        (Gw_measurable.comp (sub3_meas.comp ((sub3_meas.comp (measurable_const.prodMk measurable_snd)).prodMk
          (measurable_fst.comp measurable_fst))))
    have hm2 : Measurable (fun p : (Vec3 × Vec3 × Vec3 × Vec3) × Vec3 =>
        Kw p.1.2.1 * Gw (sub3 (sub3 u.2.1 p.2) p.1.2.1)) :=
      (hKw_m.comp ((measurable_fst.comp measurable_snd).comp measurable_fst)).mul
        (Gw_measurable.comp (sub3_meas.comp ((sub3_meas.comp (measurable_const.prodMk measurable_snd)).prodMk
          ((measurable_fst.comp measurable_snd).comp measurable_fst))))
    have hm3 : Measurable (fun p : (Vec3 × Vec3 × Vec3 × Vec3) × Vec3 =>
        Kw p.1.2.2.1 * Gw (sub3 (sub3 u.2.2 p.2) p.1.2.2.1)) :=
      (hKw_m.comp (((measurable_fst.comp measurable_snd).comp measurable_snd).comp measurable_fst)).mul
        (Gw_measurable.comp (sub3_meas.comp ((sub3_meas.comp (measurable_const.prodMk measurable_snd)).prodMk
          (((measurable_fst.comp measurable_snd).comp measurable_snd).comp measurable_fst))))
    have hm4 : Measurable (fun p : (Vec3 × Vec3 × Vec3 × Vec3) × Vec3 =>
        Kw p.1.2.2.2 * Gw (sub3 (neg3 p.2) p.1.2.2.2)) :=
      (hKw_m.comp (((measurable_snd.comp measurable_snd).comp measurable_snd).comp measurable_fst)).mul
        (Gw_measurable.comp (sub3_meas.comp ((neg3_meas.comp measurable_snd).prodMk
          (((measurable_snd.comp measurable_snd).comp measurable_snd).comp measurable_fst))))
    exact (hm1.mul (hm2.mul (hm3.mul hm4))).aestronglyMeasurable
  have hK_abs_int : Integrable (fun y : Vec3 => |Kw y|) volume :=
    Kw_contDiff.continuous.abs.integrable_of_hasCompactSupport Kw_hasCompactSupport.abs
  have hF_dom : Integrable (fun p : (Vec3 × Vec3 × Vec3 × Vec3) × Vec3 =>
      ((10001 : ℝ) ^ 4 * Real.exp (2 / 5)) *
        ((|Kw p.1.1| * (|Kw p.1.2.1| * (|Kw p.1.2.2.1| * |Kw p.1.2.2.2|))) * Real.exp (-norm3 p.2)))
      (volume.prod volume) := by
    have h2 : Integrable (fun p : Vec3 × Vec3 => |Kw p.1| * |Kw p.2|) volume := by
      rw [Measure.volume_eq_prod]; exact hK_abs_int.mul_prod hK_abs_int
    have h3 : Integrable (fun p : Vec3 × Vec3 × Vec3 => |Kw p.1| * (|Kw p.2.1| * |Kw p.2.2|)) volume := by
      rw [Measure.volume_eq_prod]; exact hK_abs_int.mul_prod h2
    have h4 : Integrable (fun y : Vec3 × Vec3 × Vec3 × Vec3 =>
        |Kw y.1| * (|Kw y.2.1| * (|Kw y.2.2.1| * |Kw y.2.2.2|))) volume := by
      rw [Measure.volume_eq_prod]; exact hK_abs_int.mul_prod h3
    exact (h4.mul_prod integrable_exp_neg_norm3).const_mul _
  have hF_int : Integrable F (volume.prod volume) := by
    refine hF_dom.mono' hF_meas (ae_of_all _ fun p => ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Gw_nonneg _), abs_of_nonneg (Gw_nonneg _), abs_of_nonneg (Gw_nonneg _),
      abs_of_nonneg (Gw_nonneg _)]
    by_cases hy4 : 2 / 5 ≤ norm3 p.1.2.2.2
    · rw [Kw_zero_of_norm_ge _ hy4, abs_zero]; simp
    · push Not at hy4
      have htri : norm3 p.2 ≤ norm3 (sub3 (neg3 p.2) p.1.2.2.2) + norm3 p.1.2.2.2 := by
        have h1 : norm3 p.2 = norm3 (neg3 p.2) := (norm3_neg3_nw p.2).symm
        rw [h1]
        have hsq : normSq3 (neg3 p.2) ≤ (norm3 (sub3 (neg3 p.2) p.1.2.2.2) + norm3 p.1.2.2.2) ^ 2 := by
          set a := sub3 (neg3 p.2) p.1.2.2.2
          set b := p.1.2.2.2
          have ha : norm3 a ^ 2 = normSq3 a := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
          have hb : norm3 b ^ 2 = normSq3 b := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
          have hcs : (dot3 a b) ^ 2 ≤ normSq3 a * normSq3 b := by
            unfold normSq3 dot3
            nlinarith [sq_nonneg (a.1 * b.2.1 - a.2.1 * b.1),
              sq_nonneg (a.1 * b.2.2 - a.2.2 * b.1),
              sq_nonneg (a.2.1 * b.2.2 - a.2.2 * b.2.1)]
          have hcs' : dot3 a b ≤ norm3 a * norm3 b := by
            unfold norm3; rw [← Real.sqrt_mul (by unfold normSq3 dot3; nlinarith)]
            exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
          have hexp : normSq3 (neg3 p.2) = normSq3 a + normSq3 b + 2 * dot3 a b := by
            unfold a b normSq3 dot3 sub3 neg3; ring
          nlinarith
        unfold norm3
        calc Real.sqrt (normSq3 (neg3 p.2))
            ≤ Real.sqrt ((norm3 (sub3 (neg3 p.2) p.1.2.2.2) + norm3 p.1.2.2.2) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = norm3 (sub3 (neg3 p.2) p.1.2.2.2) + norm3 p.1.2.2.2 :=
              Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hG4 : Gw (sub3 (neg3 p.2) p.1.2.2.2) ≤ 10001 * Real.exp (2 / 5) * Real.exp (-norm3 p.2) := by
        have h1 := (Gw_bounds (sub3 (neg3 p.2) p.1.2.2.2)).2
        have hn : 0 ≤ norm3 (sub3 (neg3 p.2) p.1.2.2.2) := Real.sqrt_nonneg _
        have h2 : 10001 * Real.exp (-norm3 (sub3 (neg3 p.2) p.1.2.2.2)) / (1 + norm3 (sub3 (neg3 p.2) p.1.2.2.2)) ≤
            10001 * Real.exp (-norm3 (sub3 (neg3 p.2) p.1.2.2.2)) :=
          div_le_self (by positivity) (by linarith)
        have h3 : Real.exp (-norm3 (sub3 (neg3 p.2) p.1.2.2.2)) ≤ Real.exp (2 / 5) * Real.exp (-norm3 p.2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        calc Gw (sub3 (neg3 p.2) p.1.2.2.2)
            ≤ 10001 * Real.exp (-norm3 (sub3 (neg3 p.2) p.1.2.2.2)) := le_trans h1 h2
          _ ≤ 10001 * (Real.exp (2 / 5) * Real.exp (-norm3 p.2)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
          _ = 10001 * Real.exp (2 / 5) * Real.exp (-norm3 p.2) := by ring
      have h1 := Gw_le_const (sub3 (sub3 u.1 p.2) p.1.1)
      have h2 := Gw_le_const (sub3 (sub3 u.2.1 p.2) p.1.2.1)
      have h3 := Gw_le_const (sub3 (sub3 u.2.2 p.2) p.1.2.2.1)
      have hm1 : |Kw p.1.1| * Gw (sub3 (sub3 u.1 p.2) p.1.1) ≤ |Kw p.1.1| * 10001 :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have hm2 : |Kw p.1.2.1| * Gw (sub3 (sub3 u.2.1 p.2) p.1.2.1) ≤ |Kw p.1.2.1| * 10001 :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have hm3 : |Kw p.1.2.2.1| * Gw (sub3 (sub3 u.2.2 p.2) p.1.2.2.1) ≤ |Kw p.1.2.2.1| * 10001 :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      have hm4 : |Kw p.1.2.2.2| * Gw (sub3 (neg3 p.2) p.1.2.2.2) ≤
          |Kw p.1.2.2.2| * (10001 * Real.exp (2 / 5) * Real.exp (-norm3 p.2)) :=
        mul_le_mul_of_nonneg_left hG4 (abs_nonneg _)
      have hprod := mul_le_mul hm1 (mul_le_mul hm2 (mul_le_mul hm3 hm4
        (mul_nonneg (abs_nonneg _) (Gw_nonneg _)) (by positivity))
        (mul_nonneg (mul_nonneg (abs_nonneg _) (Gw_nonneg _)) (mul_nonneg (abs_nonneg _) (Gw_nonneg _))) (by positivity))
        (mul_nonneg (mul_nonneg (abs_nonneg _) (Gw_nonneg _))
          (mul_nonneg (mul_nonneg (abs_nonneg _) (Gw_nonneg _)) (mul_nonneg (abs_nonneg _) (Gw_nonneg _)))) (by positivity)
      calc _ ≤ _ := hprod
        _ = _ := by ring
  have hlhs : (∫ y : Vec3 × Vec3 × Vec3 × Vec3,
      Kw y.1 * Kw y.2.1 * Kw y.2.2.1 * Kw y.2.2.2 *
        Dw (sub3 u.1 (sub3 y.1 y.2.2.2), sub3 u.2.1 (sub3 y.2.1 y.2.2.2), sub3 u.2.2 (sub3 y.2.2.1 y.2.2.2))) =
      ∫ y : Vec3 × Vec3 × Vec3 × Vec3, ∫ w : Vec3, F (y, w) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [Dw]
    rw [← integral_const_mul, ← integral_sub3_right_eq_self _ (neg3 y.2.2.2)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only [F]
    have h1 : sub3 (sub3 u.1 (sub3 y.1 y.2.2.2)) (sub3 w (neg3 y.2.2.2)) = sub3 (sub3 u.1 w) y.1 := by
      unfold sub3 neg3; ext <;> ring
    have h2 : sub3 (sub3 u.2.1 (sub3 y.2.1 y.2.2.2)) (sub3 w (neg3 y.2.2.2)) = sub3 (sub3 u.2.1 w) y.2.1 := by
      unfold sub3 neg3; ext <;> ring
    have h3 : sub3 (sub3 u.2.2 (sub3 y.2.2.1 y.2.2.2)) (sub3 w (neg3 y.2.2.2)) = sub3 (sub3 u.2.2 w) y.2.2.1 := by
      unfold sub3 neg3; ext <;> ring
    have h4 : neg3 (sub3 w (neg3 y.2.2.2)) = sub3 (neg3 w) y.2.2.2 := by
      unfold sub3 neg3; ext <;> ring
    rw [h1, h2, h3, h4]; ring
  rw [hlhs, integral_integral_swap (f := fun y w => F (y, w)) hF_int]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only [F, Hw]
  have hp1 : (∫ x : Vec3 × Vec3 × Vec3 × Vec3,
      (Kw x.1 * Gw (sub3 (sub3 u.1 w) x.1)) *
      ((Kw x.2.1 * Gw (sub3 (sub3 u.2.1 w) x.2.1)) *
       ((Kw x.2.2.1 * Gw (sub3 (sub3 u.2.2 w) x.2.2.1)) *
        (Kw x.2.2.2 * Gw (sub3 (neg3 w) x.2.2.2))))) =
      (∫ y : Vec3, Kw y * Gw (sub3 (sub3 u.1 w) y)) *
      (∫ q : Vec3 × Vec3 × Vec3,
        (Kw q.1 * Gw (sub3 (sub3 u.2.1 w) q.1)) *
        ((Kw q.2.1 * Gw (sub3 (sub3 u.2.2 w) q.2.1)) *
         (Kw q.2.2 * Gw (sub3 (neg3 w) q.2.2)))) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod_mul (f := fun y : Vec3 => Kw y * Gw (sub3 (sub3 u.1 w) y))
      (g := fun q : Vec3 × Vec3 × Vec3 => (Kw q.1 * Gw (sub3 (sub3 u.2.1 w) q.1)) *
        ((Kw q.2.1 * Gw (sub3 (sub3 u.2.2 w) q.2.1)) * (Kw q.2.2 * Gw (sub3 (neg3 w) q.2.2))))
  have hp2 : (∫ q : Vec3 × Vec3 × Vec3,
      (Kw q.1 * Gw (sub3 (sub3 u.2.1 w) q.1)) *
      ((Kw q.2.1 * Gw (sub3 (sub3 u.2.2 w) q.2.1)) *
       (Kw q.2.2 * Gw (sub3 (neg3 w) q.2.2)))) =
      (∫ y : Vec3, Kw y * Gw (sub3 (sub3 u.2.1 w) y)) *
      (∫ q : Vec3 × Vec3,
        (Kw q.1 * Gw (sub3 (sub3 u.2.2 w) q.1)) *
        (Kw q.2 * Gw (sub3 (neg3 w) q.2))) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod_mul (f := fun y : Vec3 => Kw y * Gw (sub3 (sub3 u.2.1 w) y))
      (g := fun q : Vec3 × Vec3 => (Kw q.1 * Gw (sub3 (sub3 u.2.2 w) q.1)) * (Kw q.2 * Gw (sub3 (neg3 w) q.2)))
  have hp3 : (∫ q : Vec3 × Vec3,
      (Kw q.1 * Gw (sub3 (sub3 u.2.2 w) q.1)) * (Kw q.2 * Gw (sub3 (neg3 w) q.2))) =
      (∫ y : Vec3, Kw y * Gw (sub3 (sub3 u.2.2 w) y)) *
      (∫ y : Vec3, Kw y * Gw (sub3 (neg3 w) y)) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod_mul (f := fun y : Vec3 => Kw y * Gw (sub3 (sub3 u.2.2 w) y))
      (g := fun y : Vec3 => Kw y * Gw (sub3 (neg3 w) y))
  rw [hp1, hp2, hp3]; ring

private lemma Ujw_measurable : Measurable Ujw := by
  have heq : Ujw = fun u => -2 * ∫ w : Vec3, Hw (sub3 u.1 w) * Hw (sub3 u.2.1 w) * Hw (sub3 u.2.2 w) * Hw (neg3 w) := by
    ext u; unfold Ujw; rw [ampConv4_Kw_Dw_eq_star]
  rw [heq]
  have hmeas : Measurable (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
      Hw (sub3 p.1.1 p.2) * Hw (sub3 p.1.2.1 p.2) * Hw (sub3 p.1.2.2 p.2) * Hw (neg3 p.2)) :=
    (((Hw_measurable.comp (sub3_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
      (Hw_measurable.comp (sub3_meas.comp (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)))).mul
      (Hw_measurable.comp (sub3_meas.comp (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)))).mul
      (Hw_measurable.comp (neg3_meas.comp measurable_snd))
  exact measurable_const.mul hmeas.stronglyMeasurable.integral_prod_right'.measurable

private noncomputable def CUjwStar : ℝ :=
  2 * CHw ^ 4 * (∫ w : Vec3, Real.exp (-norm3 w)) + 1

private lemma CUjwStar_pos : 0 < CUjwStar := by
  unfold CUjwStar
  have h1 : 0 ≤ 2 * CHw ^ 4 * (∫ w : Vec3, Real.exp (-norm3 w)) :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg CHw_pos.le 4)) (integral_nonneg fun _ => (Real.exp_pos _).le)
  linarith

private lemma Ujw_diam_bound (u : Vec3 × Vec3 × Vec3) :
    |Ujw u| ≤ CUjwStar * Real.exp (-3 * fourDiam (fourVec0 u)) := by
  unfold Ujw
  rw [ampConv4_Kw_Dw_eq_star, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri : ∀ a b : Vec3, dist3 a b ≤ norm3 a + norm3 b := fun a b => by
    have hsq : normSq3 (sub3 a b) ≤ (norm3 a + norm3 b) ^ 2 := by
      have ha : norm3 a ^ 2 = normSq3 a := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
      have hb : norm3 b ^ 2 = normSq3 b := Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)
      have hcs : (-dot3 a b) ^ 2 ≤ normSq3 a * normSq3 b := by
        unfold normSq3 dot3
        nlinarith [sq_nonneg (a.1 * b.2.1 - a.2.1 * b.1),
          sq_nonneg (a.1 * b.2.2 - a.2.2 * b.1),
          sq_nonneg (a.2.1 * b.2.2 - a.2.2 * b.2.1)]
      have hcs' : -dot3 a b ≤ norm3 a * norm3 b := by
        unfold norm3; rw [← Real.sqrt_mul (by unfold normSq3 dot3; nlinarith)]
        exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
      have hexp : normSq3 (sub3 a b) = normSq3 a + normSq3 b - 2 * dot3 a b := by
        unfold normSq3 dot3 sub3; ring
      nlinarith
    unfold dist3 norm3
    calc Real.sqrt (normSq3 (sub3 a b)) ≤ Real.sqrt ((norm3 a + norm3 b) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = norm3 a + norm3 b := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hdiam_le_sum : ∀ w : Vec3,
      fourDiam (fourVec0 u) ≤ norm3 (sub3 u.1 w) + norm3 (sub3 u.2.1 w) + norm3 (sub3 u.2.2 w) + norm3 (neg3 w) := by
    intro w
    have hsub_tri : ∀ a b : Vec3, dist3 a b ≤ norm3 (sub3 a w) + norm3 (sub3 b w) := fun a b => by
      have h1 : sub3 a b = sub3 (sub3 a w) (sub3 b w) := by unfold sub3; ext <;> ring
      change norm3 (sub3 a b) ≤ _; rw [h1]; exact htri _ _
    have h0_tri : ∀ a : Vec3, dist3 a (0, 0, 0) ≤ norm3 (sub3 a w) + norm3 (neg3 w) := fun a => by
      have h1 : sub3 a (0, 0, 0) = sub3 (sub3 a w) (neg3 w) := by unfold sub3 neg3; ext <;> ring
      change norm3 (sub3 a (0, 0, 0)) ≤ _; rw [h1]; exact htri _ _
    have hn1 : 0 ≤ norm3 (sub3 u.1 w) := Real.sqrt_nonneg _
    have hn2 : 0 ≤ norm3 (sub3 u.2.1 w) := Real.sqrt_nonneg _
    have hn3 : 0 ≤ norm3 (sub3 u.2.2 w) := Real.sqrt_nonneg _
    have hn4 : 0 ≤ norm3 (neg3 w) := Real.sqrt_nonneg _
    unfold fourDiam fourVec0
    simp only [max_le_iff]
    exact ⟨⟨by linarith [hsub_tri u.1 u.2.1], by linarith [hsub_tri u.1 u.2.2]⟩,
           ⟨⟨by linarith [h0_tri u.1], by linarith [hsub_tri u.2.1 u.2.2]⟩,
            ⟨by linarith [h0_tri u.2.1], by linarith [h0_tri u.2.2]⟩⟩⟩
  have hCH : 0 ≤ CHw := CHw_pos.le
  have hpt : ∀ w : Vec3,
      ‖Hw (sub3 u.1 w) * Hw (sub3 u.2.1 w) * Hw (sub3 u.2.2 w) * Hw (neg3 w)‖ ≤
        (CHw ^ 4 * Real.exp (-3 * fourDiam (fourVec0 u))) * Real.exp (-norm3 w) := by
    intro w
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h1 := Hw_exp4_bound (sub3 u.1 w)
    have h2 := Hw_exp4_bound (sub3 u.2.1 w)
    have h3 := Hw_exp4_bound (sub3 u.2.2 w)
    have h4 := Hw_exp4_bound (neg3 w)
    have hprod := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3 (abs_nonneg _) (by positivity))
      h4 (abs_nonneg _) (by positivity)
    have hexp_eq :
        (CHw * Real.exp (-4 * norm3 (sub3 u.1 w))) * (CHw * Real.exp (-4 * norm3 (sub3 u.2.1 w))) *
        (CHw * Real.exp (-4 * norm3 (sub3 u.2.2 w))) * (CHw * Real.exp (-4 * norm3 (neg3 w))) =
        CHw ^ 4 * Real.exp (-4 * (norm3 (sub3 u.1 w) + norm3 (sub3 u.2.1 w) + norm3 (sub3 u.2.2 w) + norm3 (neg3 w))) := by
      have he : Real.exp (-4 * norm3 (sub3 u.1 w)) * Real.exp (-4 * norm3 (sub3 u.2.1 w)) *
          Real.exp (-4 * norm3 (sub3 u.2.2 w)) * Real.exp (-4 * norm3 (neg3 w)) =
          Real.exp (-4 * (norm3 (sub3 u.1 w) + norm3 (sub3 u.2.1 w) + norm3 (sub3 u.2.2 w) + norm3 (neg3 w))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [← he]; ring
    rw [hexp_eq] at hprod
    have h4sum : 3 * fourDiam (fourVec0 u) + norm3 w ≤
        4 * (norm3 (sub3 u.1 w) + norm3 (sub3 u.2.1 w) + norm3 (sub3 u.2.2 w) + norm3 (neg3 w)) := by
      have hd := hdiam_le_sum w
      have hnw : norm3 w = norm3 (neg3 w) := (norm3_neg3_nw w).symm
      have hn1 : 0 ≤ norm3 (sub3 u.1 w) := Real.sqrt_nonneg _
      have hn2 : 0 ≤ norm3 (sub3 u.2.1 w) := Real.sqrt_nonneg _
      have hn3 : 0 ≤ norm3 (sub3 u.2.2 w) := Real.sqrt_nonneg _
      linarith
    have hexp_le : Real.exp (-4 * (norm3 (sub3 u.1 w) + norm3 (sub3 u.2.1 w) + norm3 (sub3 u.2.2 w) + norm3 (neg3 w))) ≤
        Real.exp (-3 * fourDiam (fourVec0 u)) * Real.exp (-norm3 w) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc _ ≤ CHw ^ 4 * Real.exp (-4 * (norm3 (sub3 u.1 w) + norm3 (sub3 u.2.1 w) + norm3 (sub3 u.2.2 w) + norm3 (neg3 w))) := hprod
      _ ≤ CHw ^ 4 * (Real.exp (-3 * fourDiam (fourVec0 u)) * Real.exp (-norm3 w)) :=
          mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hCH 4)
      _ = _ := by ring
  have hle := norm_integral_le_of_norm_le
    (integrable_exp_neg_norm3.const_mul (CHw ^ 4 * Real.exp (-3 * fourDiam (fourVec0 u))))
    (ae_of_all _ hpt)
  rw [Real.norm_eq_abs, integral_const_mul] at hle
  have hC : 2 * CHw ^ 4 * (∫ w : Vec3, Real.exp (-norm3 w)) ≤ CUjwStar := by
    unfold CUjwStar; linarith
  calc 2 * |∫ w : Vec3, Hw (sub3 u.1 w) * Hw (sub3 u.2.1 w) * Hw (sub3 u.2.2 w) * Hw (neg3 w)|
      ≤ 2 * (CHw ^ 4 * Real.exp (-3 * fourDiam (fourVec0 u)) * ∫ w : Vec3, Real.exp (-norm3 w)) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
    _ = (2 * CHw ^ 4 * ∫ w : Vec3, Real.exp (-norm3 w)) * Real.exp (-3 * fourDiam (fourVec0 u)) := by ring
    _ ≤ CUjwStar * Real.exp (-3 * fourDiam (fourVec0 u)) :=
        mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le

/-! ### Section D: `witnessSourceDecay`, `witnessFourCurrent`, and `nonvacuity_parts_A` -/

private def sign3 : Fin 4 → Bool × Bool × Bool → ℝ
  | ⟨0, _⟩, w => spinVal w.1
  | ⟨1, _⟩, w => spinVal w.2.1
  | ⟨2, _⟩, w => spinVal w.2.2
  | ⟨3, _⟩, w => spinVal w.1 * spinVal w.2.1 * spinVal w.2.2

private lemma sign3_abs (i : Fin 4) (w : Bool × Bool × Bool) : |sign3 i w| = 1 := by
  fin_cases i <;> rcases w with ⟨a, b, c⟩ <;> cases a <;> cases b <;> cases c <;>
    simp [sign3, spinVal]

private lemma sign3_oddClip (D r : ℝ) (hD : 0 ≤ D) (i : Fin 4) (w : Bool × Bool × Bool) :
    oddClip D (r * sign3 i w) = oddClip D r * sign3 i w := by
  have hcases : sign3 i w = 1 ∨ sign3 i w = -1 := by
    fin_cases i <;> rcases w with ⟨a, b, c⟩ <;> cases a <;> cases b <;> cases c <;>
      simp [sign3, spinVal]
  rcases hcases with h | h <;> rw [h]
  · simp
  · rw [mul_neg_one, mul_neg_one]; unfold oddClip; simp only [min_def, max_def]
    split_ifs <;> linarith

private lemma sign3_pair_sum_zero (i j : Fin 4) (hij : i ≠ j) :
    ∑ w : Bool × Bool × Bool, sign3 i w * sign3 j w = 0 := by
  fin_cases i <;> fin_cases j <;> try (exact False.elim (hij rfl))
  all_goals simp [sign3, spinVal, Fintype.sum_prod_type]

private lemma sign3_quad_sum :
    ∑ w : Bool × Bool × Bool, sign3 0 w * sign3 1 w * sign3 2 w * sign3 3 w = 8 := by
  simp [sign3, spinVal, Fintype.sum_prod_type]; norm_num

private noncomputable def uniform3 : Measure (Bool × Bool × Bool) :=
  ((1 / 8 : ENNReal)) • Measure.count

private lemma uniform3_isFinite : IsFiniteMeasure uniform3 := by
  refine ⟨?_⟩
  unfold uniform3
  simp only [Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, one_div]
  norm_num
  rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  exact ENNReal.one_lt_top

private lemma integral_uniform3 (f : Bool × Bool × Bool → ℝ) :
    (∫ w, f w ∂uniform3) = (1 / 8 : ℝ) * ∑ w : Bool × Bool × Bool, f w := by
  have : IsFiniteMeasure (Measure.count : Measure (Bool × Bool × Bool)) := ⟨by
    simp only [Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_bool]
    norm_num⟩
  change ∫ w, f w ∂(((1 / 8 : ENNReal)) • Measure.count) = _
  rw [integral_smul_measure, integral_fintype Integrable.of_finite]
  simp [Measure.real, Measure.count_singleton']

private noncomputable def rStar (x : Fin 4 → Vec3) : ℝ :=
  (CUjwStar * Real.exp (-3 * fourDiam x)) ^ (1 / 4 : ℝ)

private lemma rStar_pow4 (x : Fin 4 → Vec3) : rStar x ^ 4 = CUjwStar * Real.exp (-3 * fourDiam x) := by
  unfold rStar
  have hpos : 0 ≤ CUjwStar * Real.exp (-3 * fourDiam x) := mul_nonneg CUjwStar_pos.le (Real.exp_pos _).le
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]; norm_num

private lemma rStar_nonneg (x : Fin 4 → Vec3) : 0 ≤ rStar x :=
  Real.rpow_nonneg (mul_nonneg CUjwStar_pos.le (Real.exp_pos _).le) _

private lemma rStar_le_const (x : Fin 4 → Vec3) : rStar x ≤ CUjwStar ^ (1 / 4 : ℝ) := by
  have hd_nn : 0 ≤ fourDiam x := by
    have hsum := projGaps_sum_le_fourDiam (1, 0, 0) (by simp [normSq3, dot3]) x
    have hgnn := projGaps_nonneg_nw (1, 0, 0) x
    linarith [hsum, hgnn.1, hgnn.2.1, hgnn.2.2]
  have hexp : Real.exp (-3 * fourDiam x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact Real.rpow_le_rpow (mul_nonneg CUjwStar_pos.le (Real.exp_pos _).le)
    (by nlinarith [CUjwStar_pos.le]) (by norm_num)

private noncomputable def witnessSourceDecay : SourceDecaySystem where
  m := 1
  M := 5 / 2
  hm_pos := zero_lt_one
  hM_lower := by norm_num
  hM_upper := by norm_num
  oddMasses := ∅
  hoddMasses := fun _ hl => False.elim (Finset.notMem_empty _ hl)
  Ω := Bool × Bool × Bool
  instMeas := inferInstance
  P := uniform3
  instFinP := uniform3_isFinite
  a := fun _ x i w => rStar x * sign3 i w
  C₀ := fun _ => CUjwStar ^ (1 / 4 : ℝ)
  hC₀ := fun _ => Real.rpow_pos_of_pos CUjwStar_pos _
  ha_meas := fun _ _ _ => (measurable_of_countable _).aestronglyMeasurable
  ha_int := fun _ _ _ _ _ => by
    have := uniform3_isFinite
    exact Integrable.of_finite
  ha_mom := fun _ x i q hq => by
    dsimp only
    rw [integral_uniform3]
    have hterm : ∀ w : Bool × Bool × Bool, |rStar x * sign3 i w| ^ (2 * q) = rStar x ^ (2 * q) := fun w => by
      rw [abs_mul, sign3_abs, mul_one, abs_of_nonneg (rStar_nonneg x)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ]
    have hcard : (Fintype.card (Bool × Bool × Bool) : ℝ) = 8 := by simp
    rw [nsmul_eq_mul, hcard, one_div, inv_mul_cancel_left₀ (by norm_num : (8 : ℝ) ≠ 0)]
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * (q : ℝ)) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hle : rStar x ≤ CUjwStar ^ (1 / 4 : ℝ) * Real.sqrt (2 * (q : ℝ)) :=
      le_trans (rStar_le_const x) (le_mul_of_one_le_right (Real.rpow_pos_of_pos CUjwStar_pos _).le hsqrt)
    exact pow_le_pow_left₀ (rStar_nonneg x) hle (2 * q)

private lemma witnessSourceDecay_UjDerivAbs_eq (k : ℕ) (x : Fin 4 → Vec3) :
    witnessSourceDecay.UjDerivAbs k x = CUjwStar * Real.exp (-3 * fourDiam x) := by
  unfold SourceDecaySystem.UjDerivAbs witnessSourceDecay ursell4
  dsimp only
  have hpair : ∀ i j : Fin 4, i ≠ j →
      ∫ w, (rStar x * sign3 i w) * (rStar x * sign3 j w) ∂uniform3 = 0 := fun i j hij => by
    rw [integral_uniform3]
    have hfac : ∑ w : Bool × Bool × Bool, (rStar x * sign3 i w) * (rStar x * sign3 j w) =
        rStar x ^ 2 * ∑ w : Bool × Bool × Bool, sign3 i w * sign3 j w := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
    rw [hfac, sign3_pair_sum_zero i j hij]; simp
  have hquad : ∫ w, (rStar x * sign3 0 w) * (rStar x * sign3 1 w) * (rStar x * sign3 2 w) * (rStar x * sign3 3 w) ∂uniform3 =
      CUjwStar * Real.exp (-3 * fourDiam x) := by
    rw [integral_uniform3]
    have hfac : ∑ w : Bool × Bool × Bool, (rStar x * sign3 0 w) * (rStar x * sign3 1 w) * (rStar x * sign3 2 w) * (rStar x * sign3 3 w) =
        rStar x ^ 4 * ∑ w : Bool × Bool × Bool, sign3 0 w * sign3 1 w * sign3 2 w * sign3 3 w := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
    rw [hfac, sign3_quad_sum, rStar_pow4]; ring
  rw [hquad, hpair 0 1 (by decide), hpair 0 2 (by decide), hpair 0 3 (by decide)]
  simp [abs_of_nonneg (mul_nonneg CUjwStar_pos.le (Real.exp_pos _).le)]

private lemma Dw_measurable : Measurable Dw := by
  have hmeas : Measurable (fun p : (Vec3 × Vec3 × Vec3) × Vec3 =>
      Gw (sub3 p.1.1 p.2) * Gw (sub3 p.1.2.1 p.2) * Gw (sub3 p.1.2.2 p.2) * Gw (neg3 p.2)) :=
    (((Gw_measurable.comp (sub3_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
      (Gw_measurable.comp (sub3_meas.comp (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)))).mul
      (Gw_measurable.comp (sub3_meas.comp (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)))).mul
      (Gw_measurable.comp (neg3_meas.comp measurable_snd))
  exact hmeas.stronglyMeasurable.integral_prod_right'.measurable

private lemma Dw_nonneg (u : Vec3 × Vec3 × Vec3) : 0 ≤ Dw u :=
  integral_nonneg (fun _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (Gw_nonneg _) (Gw_nonneg _)) (Gw_nonneg _)) (Gw_nonneg _))

private lemma Dw_locallyIntegrable : LocallyIntegrable Dw volume := by
  obtain ⟨C_D, hCD_nn, hCD⟩ := Dw_majorant_bound
  have hle : ∀ u : Vec3 × Vec3 × Vec3, ‖Dw u‖ ≤ C_D := fun u => by
    rw [Real.norm_of_nonneg (Dw_nonneg u)]
    have h1 := le_trans (hCD u) (mul_le_mul_of_nonneg_left (min_le_left _ _) hCD_nn)
    have hn1 : 0 ≤ dist3 u.1 u.2.2 := Real.sqrt_nonneg _
    have hn2 : 0 ≤ norm3 u.2.1 := Real.sqrt_nonneg _
    have hexp : Real.exp (-(dist3 u.1 u.2.2 + norm3 u.2.1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    linarith [mul_le_of_le_one_right hCD_nn hexp]
  exact (locallyIntegrable_const C_D).mono Dw_measurable.aestronglyMeasurable
    (ae_of_all _ fun u => by simpa [Real.norm_of_nonneg hCD_nn] using hle u)

private noncomputable def μDw : Measure (Vec3 × Vec3 × Vec3) :=
  volume.withDensity (fun u => ENNReal.ofReal (Dw u))

private lemma μDw_locallyFinite : IsLocallyFiniteMeasure μDw :=
  sec4_withDensity_locallyFinite Dw Dw_locallyIntegrable

private lemma μDw_rnDeriv_ae :
    ∀ᵐ u : Vec3 × Vec3 × Vec3 ∂volume, (μDw.rnDeriv volume u).toReal = Dw u := by
  unfold μDw
  filter_upwards [Measure.rnDeriv_withDensity volume Dw_measurable.ennreal_ofReal] with u hu
  rw [hu, ENNReal.toReal_ofReal (Dw_nonneg u)]

private lemma cubeDN_μDw_eq (q : Fin 4 → Vec3) (N : ℝ) :
    cubeDN (fun u => (μDw.rnDeriv volume u).toReal) q N = cubeDN Dw q N := by
  unfold cubeDN
  refine setIntegral_congr_fun (measurableSet_cube3 N) fun x4 _ => ?_
  have hmp3 : MeasurePreserving (fun v : Vec3 => sub3 v x4) volume volume := by
    have h1 := measurePreserving_sub_right (volume : Measure ℝ) x4.1
    have h2 := measurePreserving_sub_right (volume : Measure ℝ) x4.2.1
    have h3 := measurePreserving_sub_right (volume : Measure ℝ) x4.2.2
    have hp : MeasurePreserving
        (Prod.map (fun a : ℝ => a - x4.1) (Prod.map (fun a : ℝ => a - x4.2.1) (fun a : ℝ => a - x4.2.2)))
        volume volume := by simpa only [Measure.volume_eq_prod] using h1.prod (h2.prod h3)
    have heq : (fun v : Vec3 => sub3 v x4) =
        Prod.map (fun a : ℝ => a - x4.1) (Prod.map (fun a : ℝ => a - x4.2.1) (fun a : ℝ => a - x4.2.2)) := by
      ext ⟨a, b, c⟩ <;> rfl
    rwa [heq]
  have hmp9 : MeasurePreserving (fun u : Vec3 × Vec3 × Vec3 => (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4))
      volume volume := by
    have hp : MeasurePreserving (Prod.map (fun v : Vec3 => sub3 v x4)
        (Prod.map (fun v : Vec3 => sub3 v x4) (fun v : Vec3 => sub3 v x4))) volume volume := by
      simpa only [Measure.volume_eq_prod] using hmp3.prod (hmp3.prod hmp3)
    have heq : (fun u : Vec3 × Vec3 × Vec3 => (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4)) =
        Prod.map (fun v : Vec3 => sub3 v x4) (Prod.map (fun v : Vec3 => sub3 v x4) (fun v : Vec3 => sub3 v x4)) := by
      ext ⟨a, b, c⟩ <;> rfl
    rwa [heq]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hmp9.quasiMeasurePreserving.ae μDw_rnDeriv_ae] with u hu
  rw [hu]

private lemma smearedUrsell4_μDw_eq_Ujw :
    smearedUrsell4 Kw (fun u => (μDw.rnDeriv volume u).toReal) = Ujw := by
  ext u
  have hmp_sub3 : ∀ c : Vec3, MeasurePreserving (fun v : Vec3 => sub3 c v) volume volume := fun c => by
    have h1 := Measure.measurePreserving_sub_left (volume : Measure ℝ) c.1
    have h2 := Measure.measurePreserving_sub_left (volume : Measure ℝ) c.2.1
    have h3 := Measure.measurePreserving_sub_left (volume : Measure ℝ) c.2.2
    have hp : MeasurePreserving
        (Prod.map (fun a : ℝ => c.1 - a) (Prod.map (fun a : ℝ => c.2.1 - a) (fun a : ℝ => c.2.2 - a)))
        volume volume := by simpa only [Measure.volume_eq_prod] using h1.prod (h2.prod h3)
    have heq : (fun v : Vec3 => sub3 c v) =
        Prod.map (fun a : ℝ => c.1 - a) (Prod.map (fun a : ℝ => c.2.1 - a) (fun a : ℝ => c.2.2 - a)) := by
      ext ⟨a, b, c'⟩ <;> rfl
    rwa [heq]
  have hae : ∀ᵐ y : Vec3 × Vec3 × Vec3 × Vec3 ∂volume,
      (μDw.rnDeriv volume (sub3 (sub3 u.1 y.1) (neg3 y.2.2.2),
        sub3 (sub3 u.2.1 y.2.1) (neg3 y.2.2.2),
        sub3 (sub3 u.2.2 y.2.2.1) (neg3 y.2.2.2))).toReal =
      Dw (sub3 (sub3 u.1 y.1) (neg3 y.2.2.2),
        sub3 (sub3 u.2.1 y.2.1) (neg3 y.2.2.2),
        sub3 (sub3 u.2.2 y.2.2.1) (neg3 y.2.2.2)) := by
    let F : Vec3 × Vec3 × Vec3 × Vec3 → Vec3 × Vec3 × Vec3 := fun y =>
      (sub3 (sub3 u.1 y.1) (neg3 y.2.2.2), sub3 (sub3 u.2.1 y.2.1) (neg3 y.2.2.2),
       sub3 (sub3 u.2.2 y.2.2.1) (neg3 y.2.2.2))
    have hF_meas : Measurable F := by
      unfold F sub3 neg3; fun_prop
    have hqmp : QuasiMeasurePreserving F volume volume := by
      refine ⟨hF_meas, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
      rw [Measure.map_apply hF_meas hs]
      let T : Set (Vec3 × Vec3 × Vec3 × Vec3) := F ⁻¹' s
      have hT : MeasurableSet T := hF_meas hs
      have hstep1 : volume T = ∫⁻ p : Vec3 × Vec3 × Vec3, volume ((fun y1 : Vec3 => (y1, p)) ⁻¹' T) := by
        rw [Measure.volume_eq_prod, Measure.prod_apply_symm hT]
      have hm1 : Measurable (fun p : Vec3 × Vec3 × Vec3 => volume ((fun y1 : Vec3 => (y1, p)) ⁻¹' T)) :=
        measurable_measure_prodMk_right hT
      have hstep2 : (∫⁻ p : Vec3 × Vec3 × Vec3, volume ((fun y1 : Vec3 => (y1, p)) ⁻¹' T)) =
          ∫⁻ q : Vec3 × Vec3, ∫⁻ y2 : Vec3, volume ((fun y1 : Vec3 => (y1, y2, q)) ⁻¹' T) := by
        rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm1.aemeasurable]
      have hm2 : Measurable (fun q : Vec3 × Vec3 => ∫⁻ y2 : Vec3, volume ((fun y1 : Vec3 => (y1, y2, q)) ⁻¹' T)) :=
        hm1.lintegral_prod_left'
      have hstep3 : (∫⁻ q : Vec3 × Vec3, ∫⁻ y2 : Vec3, volume ((fun y1 : Vec3 => (y1, y2, q)) ⁻¹' T)) =
          ∫⁻ y4 : Vec3, ∫⁻ y3 : Vec3, ∫⁻ y2 : Vec3, volume ((fun y1 : Vec3 => (y1, y2, y3, y4)) ⁻¹' T) := by
        rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm2.aemeasurable]
      rw [hstep1, hstep2, hstep3]
      have hzero : ∀ y4 : Vec3,
          (∫⁻ y3 : Vec3, ∫⁻ y2 : Vec3, volume ((fun y1 : Vec3 => (y1, y2, y3, y4)) ⁻¹' T)) = 0 := fun y4 => by
        let G9 : Vec3 × Vec3 × Vec3 → Vec3 × Vec3 × Vec3 := fun z =>
          (sub3 (add3 u.1 y4) z.1, sub3 (add3 u.2.1 y4) z.2.1, sub3 (add3 u.2.2 y4) z.2.2)
        have hmpG9 : MeasurePreserving G9 volume volume := by
          have hp := (hmp_sub3 (add3 u.1 y4)).prod ((hmp_sub3 (add3 u.2.1 y4)).prod (hmp_sub3 (add3 u.2.2 y4)))
          have hp' : MeasurePreserving (Prod.map (fun v => sub3 (add3 u.1 y4) v)
              (Prod.map (fun v => sub3 (add3 u.2.1 y4) v) (fun v => sub3 (add3 u.2.2 y4) v))) volume volume := by
            simpa only [Measure.volume_eq_prod] using hp
          have heqG : G9 = Prod.map (fun v => sub3 (add3 u.1 y4) v)
              (Prod.map (fun v => sub3 (add3 u.2.1 y4) v) (fun v => sub3 (add3 u.2.2 y4) v)) := by
            ext ⟨a, b, c⟩ <;> rfl
          rwa [heqG]
        have hG9s : MeasurableSet (G9 ⁻¹' s) := hmpG9.measurable hs
        have hvol_G9 : volume (G9 ⁻¹' s) =
            ∫⁻ y3 : Vec3, ∫⁻ y2 : Vec3, volume ((fun y1 : Vec3 => (y1, y2, y3)) ⁻¹' (G9 ⁻¹' s)) := by
          rw [Measure.volume_eq_prod, Measure.prod_apply_symm hG9s, Measure.volume_eq_prod,
            lintegral_prod_symm _ (measurable_measure_prodMk_right hG9s).aemeasurable]
        have hslice_eq : ∀ y3 y2 : Vec3,
            ((fun y1 : Vec3 => (y1, y2, y3, y4)) ⁻¹' T) = ((fun y1 : Vec3 => (y1, y2, y3)) ⁻¹' (G9 ⁻¹' s)) := by
          intro y3 y2
          ext y1
          have hsub : ∀ a b c : Vec3, sub3 (sub3 a b) (neg3 c) = sub3 (add3 a c) b := fun a b c => by
            unfold sub3 add3 neg3; ext <;> dsimp only <;> ring
          simp only [Set.mem_preimage, T, F, G9, hsub]
        simp_rw [hslice_eq]
        rw [← hvol_G9, hmpG9.measure_preimage hs.nullMeasurableSet, hs0]
      simp [hzero]
    exact hqmp.ae μDw_rnDeriv_ae
  unfold smearedUrsell4 Ujw ampConv4
  rw [← integral_const_mul]
  refine integral_congr_ae (hae.mono fun y hy => ?_)
  dsimp only
  rw [hy]
  have hsub : ∀ a b c : Vec3, sub3 (sub3 a b) (neg3 c) = sub3 a (sub3 b c) := fun a b c => by
    unfold sub3 neg3; ext <;> dsimp only <;> ring
  rw [hsub, hsub, hsub]
  ring

private noncomputable def witnessFourCurrent : FourCurrentSystem where
  m := 1
  Z := 1
  hm_pos := zero_lt_one
  hZ_pos := zero_lt_one
  source := witnessSourceDecay
  hsource_m := rfl
  oddMasses := ∅
  hsource_odd := rfl
  pairings := {.p12_34, .p13_24}
  hpairings_card := by decide
  G := Gw
  hG_meas := Gw_measurable.aestronglyMeasurable
  hG_nonneg := Gw_nonneg
  hG_even := Gw_even
  hG_loc := (locallyIntegrable_const (10001 : ℝ)).mono Gw_measurable.aestronglyMeasurable
    (ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (Gw_nonneg u), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10001)]
      have h1 := (Gw_bounds u).2
      have hr : 0 ≤ norm3 u := Real.sqrt_nonneg _
      have hexp : Real.exp (-norm3 u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hden : (1 : ℝ) ≤ 1 + norm3 u := by linarith
      calc Gw u ≤ 10001 * Real.exp (-norm3 u) / (1 + norm3 u) := h1
        _ ≤ 10001 * 1 / 1 := div_le_div₀ (by positivity) (by linarith) zero_lt_one hden
        _ = 10001 := by norm_num)
  hG_yukawa := by
    obtain ⟨R₀, ε, C_G, hR₀, hε, hCG, _, _, htail⟩ := Gw_yukawa_witness
    exact ⟨R₀, ε, C_G, hR₀, hε, hCG, htail⟩
  μ_D := μDw
  instLocFinD := μDw_locallyFinite
  b := bw
  hb_sm := bw_contDiff
  hb_supp := bw_hasCompactSupport
  hb_ball := by
    have hcl : IsClosed { y : Vec3 | norm3 y ≤ 1 / 3 } :=
      isClosed_le (by unfold norm3 normSq3 dot3; fun_prop) continuous_const
    have hsub : tsupport bw ⊆ { y : Vec3 | norm3 y ≤ 1 / 3 } := by
      refine closure_minimal (fun y hy => ?_) hcl
      rw [Function.mem_support] at hy
      by_contra hgt
      change ¬ (norm3 y ≤ 1 / 3) at hgt
      apply hy
      simp [bw, b0w_zero_of_norm_ge y (le_of_not_ge hgt)]
    exact hsub.trans fun y hy => show norm3 y < 1 from lt_of_le_of_lt hy (by norm_num)
  hb_radial := ⟨fun r => b0wNormConst⁻¹ * bump1D (r ^ 2), fun y => by
    unfold bw b0w norm3
    dsimp only
    rw [Real.sq_sqrt (by unfold normSq3 dot3; nlinarith)]⟩
  hb_norm_e1 := by
    have h := bw_norm (1, 0, 0) (by unfold norm3 normSq3 dot3; norm_num)
    convert h using 2 with y
    unfold dot3; ring_nf

private lemma witnessFourCurrent_intJ_eq_neg_two
    (z : ℝ) (e : Vec2) (hz0 : 0 < z) (hz2 : z < 2) (he : onUnitCircle e) :
    witnessFourCurrent.intJ z e = -2 := by
  set q := subthresholdMomenta 1 z e
  have hgeom := sec3_pair_coords_geometry.2 1 z e zero_lt_one hz0 (by linarith) he
  dsimp only at hgeom
  rcases hgeom with ⟨hq02, hq13, hq_norm, _⟩
  have hCU_pos : 0 < CUjwStar := CUjwStar_pos
  have hUj_dec : ∀ (u : Vec3 × Vec3 × Vec3) (e₃ : Vec3), normSq3 e₃ = 1 →
      let x := fourVec0 u; let g := projGaps e₃ x
      |Ujw u| ≤ CUjwStar * (1 + fourDiam x) ^ 2 *
        Real.exp (-(5 / 2 : ℝ) * (g.1 + g.2.2) - 2 * 1 * g.2.1) := fun u e₃ he₃ => by
    have hsum := projGaps_sum_le_fourDiam e₃ he₃ (fourVec0 u)
    have hgnn := projGaps_nonneg_nw e₃ (fourVec0 u)
    have hd_nn : 0 ≤ fourDiam (fourVec0 u) := by linarith [hsum, hgnn.1, hgnn.2.1, hgnn.2.2]
    have hpow : (1 : ℝ) ≤ (1 + fourDiam (fourVec0 u)) ^ 2 := by nlinarith
    have hexp : Real.exp (-3 * fourDiam (fourVec0 u)) ≤
        Real.exp (-(5 / 2 : ℝ) * ((projGaps e₃ (fourVec0 u)).1 + (projGaps e₃ (fourVec0 u)).2.2) -
          2 * 1 * (projGaps e₃ (fourVec0 u)).2.1) :=
      Real.exp_le_exp.mpr (by linarith [hsum, hgnn.1, hgnn.2.1, hgnn.2.2])
    calc |Ujw u| ≤ CUjwStar * Real.exp (-3 * fourDiam (fourVec0 u)) := Ujw_diam_bound u
      _ = CUjwStar * 1 * Real.exp (-3 * fourDiam (fourVec0 u)) := by ring
      _ ≤ CUjwStar * (1 + fourDiam (fourVec0 u)) ^ 2 *
            Real.exp (-(5 / 2 : ℝ) * ((projGaps e₃ (fourVec0 u)).1 + (projGaps e₃ (fourVec0 u)).2.2) -
              2 * 1 * (projGaps e₃ (fourVec0 u)).2.1) := by
          have := CUjwStar_pos.le; gcongr
  have hUj_eq : witnessFourCurrent.Uj_dens = Ujw := by
    unfold FourCurrentSystem.Uj_dens FourCurrentSystem.D_dens witnessFourCurrent
    simp only [Finset.toList_empty]
    exact smearedUrsell4_μDw_eq_Ujw
  have hUj_int : Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * witnessFourCurrent.Uj_dens u) volume := by
    rw [hUj_eq]
    exact sec4_Uj_dens_integrable 1 (5 / 2) CUjwStar zero_lt_one (by norm_num) hCU_pos
      Ujw Ujw_measurable.aestronglyMeasurable hUj_dec z e hz0 (by linarith) he
  have hint_eq : witnessFourCurrent.intJ z e = witnessFourCurrent.LqUj q :=
    sec3_iterated_intJ_eq_LqUj 1 z e witnessFourCurrent.Uj_dens hUj_int
  rw [hint_eq]
  have hLqUj_lim : Tendsto (fun r : ℝ => witnessFourCurrent.LqUj (fun i => smul3 r (q i)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (witnessFourCurrent.LqUj q)) := by
    simp only [FourCurrentSystem.LqUj, hUj_eq]
    exact sec4_Uj_dens_tendsto 1 (5 / 2) CUjwStar zero_lt_one (by norm_num) hCU_pos
      Ujw Ujw_measurable.aestronglyMeasurable hUj_dec z e hz0 (by linarith) he
  have hlim_lhs : Tendsto (fun r : ℝ => -(1 / 2 : ℝ) * witnessFourCurrent.LqUj (fun i => smul3 r (q i)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-(1 / 2 : ℝ) * witnessFourCurrent.LqUj q)) :=
    tendsto_const_nhds.mul hLqUj_lim
  obtain ⟨R₀, ε, C_G, hR₀, hε, hCG, hloc, _, hasymp⟩ := Gw_yukawa_witness
  obtain ⟨C_L, hCL_nn, hpole⟩ := sec4_yukawa_pole_uniform_error 1 1 ε C_G R₀
    zero_lt_one hε hCG hR₀.le Gw Gw_measurable.aestronglyMeasurable hloc hasymp
  have hlim_L : ∀ i : Fin 4,
      Tendsto (fun r : ℝ => (1 ^ 2 - r ^ 2 * 1 ^ 2) * LGw (smul3 r (q i)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := fun i =>
    sec4_subthreshold_pole_limit 1 1 C_L zero_lt_one hCL_nn LGw (q i) (hq_norm i) hpole
  let bHat : Vec3 → ℝ := fun a => ∫ y : Vec3, Real.exp (dot3 a y) * bw y
  have hlim_b : ∀ i : Fin 4,
      Tendsto (fun r : ℝ => bHat (smul3 r (q i))) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    intro i
    have hcont : Continuous (fun r : ℝ => bHat (smul3 r (q i))) := by
      rw [continuous_iff_continuousAt]; intro r₀
      have hbound_int : Integrable (fun y : Vec3 => Real.exp ((|r₀| + 1) * 1) * |bw y|) volume :=
        (bw_contDiff.continuous.abs.integrable_of_hasCompactSupport bw_hasCompactSupport.abs).const_mul _
      refine continuousAt_of_dominated
        (bound := fun y : Vec3 => Real.exp ((|r₀| + 1) * 1) * |bw y|) ?_ ?_ hbound_int ?_
      · refine Eventually.of_forall fun r => ?_
        have hce : Continuous (fun y : Vec3 => Real.exp (dot3 (smul3 r (q i)) y)) := by
          unfold dot3 smul3; fun_prop
        exact (hce.mul bw_contDiff.continuous).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds r₀ zero_lt_one] with r hr
        filter_upwards with y
        by_cases hy : 1 / 3 ≤ norm3 y
        · rw [bw_zero_of_norm_ge y hy]; simp
        · push Not at hy
          have hr_abs : |r| ≤ |r₀| + 1 := by
            rw [Metric.mem_ball, Real.dist_eq] at hr
            have := abs_sub_abs_le_abs_sub r r₀; linarith
          have hcs : dot3 (smul3 r (q i)) y ≤ |r| * norm3 (q i) * norm3 y := by
            have h1 : dot3 (smul3 r (q i)) y = r * dot3 (q i) y := by unfold dot3 smul3; ring
            have hcs_sq : (dot3 (q i) y) ^ 2 ≤ normSq3 (q i) * normSq3 y := by
              unfold normSq3 dot3
              nlinarith [sq_nonneg ((q i).1 * y.2.1 - (q i).2.1 * y.1),
                sq_nonneg ((q i).1 * y.2.2 - (q i).2.2 * y.1),
                sq_nonneg ((q i).2.1 * y.2.2 - (q i).2.2 * y.2.1)]
            have hcs' : |dot3 (q i) y| ≤ norm3 (q i) * norm3 y := by
              unfold norm3; rw [← Real.sqrt_mul (by unfold normSq3 dot3; nlinarith), ← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt hcs_sq
            rw [h1]
            calc r * dot3 (q i) y ≤ |r * dot3 (q i) y| := le_abs_self _
              _ = |r| * |dot3 (q i) y| := abs_mul _ _
              _ ≤ |r| * (norm3 (q i) * norm3 y) := mul_le_mul_of_nonneg_left hcs' (abs_nonneg _)
              _ = |r| * norm3 (q i) * norm3 y := by ring
          rw [hq_norm i, mul_one] at hcs
          have hdot : dot3 (smul3 r (q i)) y ≤ (|r₀| + 1) * 1 := by nlinarith [abs_nonneg r, abs_nonneg r₀]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdot) (abs_nonneg _)
      · filter_upwards with y; unfold dot3 smul3; fun_prop
    have hsm1 : smul3 1 (q i) = q i := by unfold smul3; ext <;> ring
    have h1 := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    dsimp only [bHat] at h1 ⊢
    rwa [hsm1, bw_norm (q i) (hq_norm i)] at h1
  have hlim_rhs : Tendsto
      (fun r : ℝ => ∏ i : Fin 4, (((1 ^ 2 - r ^ 2 * 1 ^ 2) * LGw (smul3 r (q i))) * bHat (smul3 r (q i))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    have h1 := tendsto_finsetProd Finset.univ (fun i _ => by
      have hm := (hlim_L i).mul (hlim_b i); simpa using hm)
    simpa using h1
  have hev_eq : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1),
      -(1 / 2 : ℝ) * witnessFourCurrent.LqUj (fun i => smul3 r (q i)) =
      ∏ i : Fin 4, (((1 ^ 2 - r ^ 2 * 1 ^ 2) * LGw (smul3 r (q i))) * bHat (smul3 r (q i))) := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with r hr0 hr1
    have hrq02 : smul3 r (q 0) = neg3 (smul3 r (q 2)) := by
      dsimp only [q]; rw [hq02]; unfold neg3 smul3; ext <;> ring
    have hrq13 : smul3 r (q 1) = neg3 (smul3 r (q 3)) := by
      dsimp only [q]; rw [hq13]; unfold neg3 smul3; ext <;> ring
    have hrq_lt : ∀ i : Fin 4, norm3 (smul3 r (q i)) < 1 := fun i => by
      have hsq : normSq3 (smul3 r (q i)) = r ^ 2 * normSq3 (q i) := by unfold normSq3 dot3 smul3; ring
      have h1 : norm3 (smul3 r (q i)) = r * norm3 (q i) := by
        unfold norm3; rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le]
      rw [h1, hq_norm i, mul_one]; exact hr1
    have hD_int := (LqD_Dw_eq (fun i => smul3 r (q i)) hrq02 hrq13 hrq_lt).1
    have hamp := sec4_amputation_id_from_bump 1 zero_lt_one ∅ bw bw_contDiff bw_hasCompactSupport
      Dw z e hz0 (by linarith) he r hr0 hr1 hD_int
    dsimp only at hamp
    have hlhs_rew : -(1 / 2 : ℝ) * witnessFourCurrent.LqUj (fun i => smul3 r (q i)) =
        ∫ u : Vec3 × Vec3 × Vec3,
          Real.exp (dot3 (smul3 r (q 0)) u.1 + dot3 (smul3 r (q 1)) u.2.1 + dot3 (smul3 r (q 2)) u.2.2) *
            ampConv4 (ampKernel 1 (∅ : Finset ℝ).toList bw) Dw u := by
      dsimp only [FourCurrentSystem.LqUj, FourCurrentSystem.Uj_dens, FourCurrentSystem.D_dens, witnessFourCurrent]
      simp only [Finset.toList_empty]
      change -(1 / 2 : ℝ) * ∫ u : Vec3 × Vec3 × Vec3,
        Real.exp (dot3 (smul3 r (q 0)) u.1 + dot3 (smul3 r (q 1)) u.2.1 + dot3 (smul3 r (q 2)) u.2.2) *
          smearedUrsell4 Kw (fun v => (μDw.rnDeriv volume v).toReal) u = _
      rw [smearedUrsell4_μDw_eq_Ujw, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only; unfold Ujw Kw; ring
    rw [hlhs_rew, hamp, (LqD_Dw_eq (fun i => smul3 r (q i)) hrq02 hrq13 hrq_lt).2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [filterPoly, Finset.prod_empty, mul_one]
    change LGw (smul3 r (q i)) * ((1 ^ 2 - r ^ 2 * 1 ^ 2) * bHat (smul3 r (q i))) = _
    ring
  have hval : -(1 / 2 : ℝ) * witnessFourCurrent.LqUj q = 1 :=
    tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (hev_eq.mono fun _ h => h.symm))
  change witnessFourCurrent.LqUj q = -2
  linarith

private lemma witnessFourCurrent_Uj_integrable
    (z : ℝ) (e : Vec2) (hz0 : 0 < z) (hz2 : z < 2) (he : onUnitCircle e) :
    let q := subthresholdMomenta witnessFourCurrent.m z e
    Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * witnessFourCurrent.Uj_dens u) volume := by
  have hCU_pos : 0 < CUjwStar := CUjwStar_pos
  have hUj_dec : ∀ (u : Vec3 × Vec3 × Vec3) (e₃ : Vec3), normSq3 e₃ = 1 →
      let x := fourVec0 u; let g := projGaps e₃ x
      |Ujw u| ≤ CUjwStar * (1 + fourDiam x) ^ 2 *
        Real.exp (-(5 / 2 : ℝ) * (g.1 + g.2.2) - 2 * 1 * g.2.1) := fun u e₃ he₃ => by
    have hsum := projGaps_sum_le_fourDiam e₃ he₃ (fourVec0 u)
    have hgnn := projGaps_nonneg_nw e₃ (fourVec0 u)
    have hd_nn : 0 ≤ fourDiam (fourVec0 u) := by linarith [hsum, hgnn.1, hgnn.2.1, hgnn.2.2]
    have hpow : (1 : ℝ) ≤ (1 + fourDiam (fourVec0 u)) ^ 2 := by nlinarith
    have hexp : Real.exp (-3 * fourDiam (fourVec0 u)) ≤
        Real.exp (-(5 / 2 : ℝ) * ((projGaps e₃ (fourVec0 u)).1 + (projGaps e₃ (fourVec0 u)).2.2) -
          2 * 1 * (projGaps e₃ (fourVec0 u)).2.1) :=
      Real.exp_le_exp.mpr (by linarith [hsum, hgnn.1, hgnn.2.1, hgnn.2.2])
    calc |Ujw u| ≤ CUjwStar * Real.exp (-3 * fourDiam (fourVec0 u)) := Ujw_diam_bound u
      _ = CUjwStar * 1 * Real.exp (-3 * fourDiam (fourVec0 u)) := by ring
      _ ≤ CUjwStar * (1 + fourDiam (fourVec0 u)) ^ 2 *
            Real.exp (-(5 / 2 : ℝ) * ((projGaps e₃ (fourVec0 u)).1 + (projGaps e₃ (fourVec0 u)).2.2) -
              2 * 1 * (projGaps e₃ (fourVec0 u)).2.1) := by
          have := CUjwStar_pos.le; gcongr
  have hUj_eq : witnessFourCurrent.Uj_dens = Ujw := by
    unfold FourCurrentSystem.Uj_dens FourCurrentSystem.D_dens witnessFourCurrent
    simp only [Finset.toList_empty]
    exact smearedUrsell4_μDw_eq_Ujw
  change Integrable (fun u : Vec3 × Vec3 × Vec3 =>
    Real.exp (dot3 (subthresholdMomenta 1 z e 0) u.1 + dot3 (subthresholdMomenta 1 z e 1) u.2.1 +
      dot3 (subthresholdMomenta 1 z e 2) u.2.2) * witnessFourCurrent.Uj_dens u) volume
  rw [hUj_eq]
  exact sec4_Uj_dens_integrable 1 (5 / 2) CUjwStar zero_lt_one (by norm_num) hCU_pos
    Ujw Ujw_measurable.aestronglyMeasurable hUj_dec z e hz0 (by linarith) he

theorem nonvacuity_parts_A :
    Nonempty SourceDecaySystem ∧
    ∃ fc : FourCurrentSystem,
      fc.m = 1 ∧
      fc.source.M = 5 / 2 ∧
      (∃ C_U : ℝ, 0 < C_U ∧ ∀ u : Vec3 × Vec3 × Vec3,
        |fc.Uj_dens u| ≤ C_U * Real.exp (-3 * fourDiam (fourVec0 u))) ∧
      (∀ z e, 0 < z → z < 2 → onUnitCircle e → fc.intJ z e = -2) ∧
      (∀ z e, 0 < z → z < 2 → onUnitCircle e →
        let q := subthresholdMomenta fc.m z e
        Integrable (fun u : Vec3 × Vec3 × Vec3 =>
          Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * fc.Uj_dens u) volume) :=
  ⟨⟨witnessSourceDecay⟩, witnessFourCurrent, rfl, rfl,
    ⟨CUjwStar, CUjwStar_pos, fun u => by
      have hUj_eq : witnessFourCurrent.Uj_dens = Ujw := by
        unfold FourCurrentSystem.Uj_dens FourCurrentSystem.D_dens witnessFourCurrent
        simp only [Finset.toList_empty]
        exact smearedUrsell4_μDw_eq_Ujw
      rw [hUj_eq]; exact Ujw_diam_bound u⟩,
    witnessFourCurrent_intJ_eq_neg_two,
    witnessFourCurrent_Uj_integrable⟩

end IsingNontrivialScattering.Proofs
