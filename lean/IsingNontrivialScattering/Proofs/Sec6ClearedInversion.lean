-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Proofs.Sec6KernelIntegral
public import IsingNontrivialScattering.Proofs.Sec6DoubleIntegral

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open MeasureTheory Filter Topology Metric Set

/-! ### Section 6.1: Concrete Un-Cleared Double-Kernel Functional `lszDoubleFTest`,
Weighted Absolute Integrability, Pole-Separation Lemmas, and Cleared Inversion (`lem:lszdouble`)

This file formalizes the analytic clearing/inversion step of Lemma 6.1 (`Eq. (6.2)`):
1. Concrete un-cleared double-kernel functional `lszDoubleFTest` using `lszKernelK`, matching
   `lszDoubleATest` (which uses the cleared kernel `lszKernelL = (Ω - z) * lszKernelK`).
2. Algebraic kernel relation `(ω₁ + ω₂ - z) * lszKernelK = lszKernelL` and slow exponential
   growth bound `‖lszKernelK z ω₁ ω₂ r‖ ≤ (C_L / ρ) * (1 + |r|) * exp(ε * |r|)` under
   uniform pole separation `ρ ≤ ‖ω₁ + ω₂ - z‖` (off the pole alone `K_z` need not decay in `r`;
   integrability comes from pairing slow growth `ε = c_J / 4` against `J`'s exponential decay
   `exp(-c_J * (|u| + |v|))`).
3. Two automatic uniform pole-separation results:
   - For **real** spatial momenta `k, k'` (`ofRealVec2`), `Ω(P, k) ∈ [2m, ∞)` is real, so
     every `z ∈ slitDisk (2m) r` is uniformly separated from `Ω(P, k)` for ALL `P ∈ ℝ²`
     without needing any strict support margin.
   - For **complex** spatial momenta `k, k'` near `0`, `P ↦ comegaPlus m P k + comegaMinus m P k`
     is continuous on `{P | norm2 P ≤ m / 2}`, so pointwise nonvanishing on a compact subset
     (e.g. a closed ball `{P | norm2 P ≤ r_in}` strictly inside the pole-free region) yields
     a uniform lower bound `ρ > 0` automatically, avoiding open-ball boundary-pole divergence.
4. Genuine **joint absolute integrability** (on `ℝ² × Vec2` and `ℝ² × ([2m, B] × ℝ²)`) and
   exact cleared-inversion identity `lszDoubleFTest ... z φ k k' = lszDoubleATest ... z ψ k k'`
   under uniform separation, together with the forward clearing identity
   `lszDoubleFTest ... z ((Ω - z)(Ω' - z) φ) = lszDoubleATest ... z φ = h + Cauchy`
   on a common slit disk.
5. Exact algebraic/totalized identity for the cleared inversion with
   `FTest := lszDoubleFTest`.

**Scope note:** In this file the identification of the physical Euclidean/Wightman four-point transform `F` of
Section 6.1 with `lszDoubleFTest` (the distributional Klein–Gordon inversion `F = K_z * K'_z * J`)
is not used. `lem_lszdouble` does not assume it. Its inputs are the structures in its statement. This module establishes the concrete double-kernel clearing,
weighted absolute integrability, and pole-separation analysis between `lszDoubleFTest` and
`lszDoubleATest`. -/

/-- Algebraic clearing relation `L_z(r) = (ω₁ + ω₂ - z) * K_z(r)` whenever `z ≠ ω₁ + ω₂`. -/
theorem sec6_lszKernelK_mul_eq_L (z ω₁ ω₂ : ℂ) (r : ℝ) (hne : z ≠ ω₁ + ω₂) :
    (ω₁ + ω₂ - z) * lszKernelK z ω₁ ω₂ r = lszKernelL z ω₁ ω₂ r := by
  have hsub : ω₁ + ω₂ - z ≠ 0 := sub_ne_zero.mpr hne.symm
  unfold lszKernelK lszKernelL
  dsimp only
  rw [show (ω₁ + ω₂ - z) * (1 / (4 * ω₁ * ω₂) *
      (Complex.exp ((z / 2 - ω₁) * (r : ℂ) + (ω₁ + ω₂ - z) * ((min (0 : ℝ) r : ℝ) : ℂ)) / (ω₁ + ω₂ - z) +
       lszMiddleIntegral z ω₁ ω₂ r +
       Complex.exp ((z / 2 + ω₁) * (r : ℂ) - (ω₁ + ω₂ + z) * ((max (0 : ℝ) r : ℝ) : ℂ)) / (ω₁ + ω₂ + z))) =
      1 / (4 * ω₁ * ω₂) *
      ((ω₁ + ω₂ - z) * (Complex.exp ((z / 2 - ω₁) * (r : ℂ) + (ω₁ + ω₂ - z) * ((min (0 : ℝ) r : ℝ) : ℂ)) / (ω₁ + ω₂ - z)) +
       (ω₁ + ω₂ - z) * lszMiddleIntegral z ω₁ ω₂ r +
       (ω₁ + ω₂ - z) / (ω₁ + ω₂ + z) *
         Complex.exp ((z / 2 + ω₁) * (r : ℂ) - (ω₁ + ω₂ + z) * ((max (0 : ℝ) r : ℝ) : ℂ))) by ring]
  rw [mul_div_cancel₀ _ hsub]

/-- Algebraic inversion relation `K_z(r) = L_z(r) / (ω₁ + ω₂ - z)` whenever `z ≠ ω₁ + ω₂`. -/
theorem sec6_lszKernelK_eq_div_L (z ω₁ ω₂ : ℂ) (r : ℝ) (hne : z ≠ ω₁ + ω₂) :
    lszKernelK z ω₁ ω₂ r = lszKernelL z ω₁ ω₂ r / (ω₁ + ω₂ - z) := by
  have hsub : ω₁ + ω₂ - z ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [← sec6_lszKernelK_mul_eq_L z ω₁ ω₂ r hne, mul_div_cancel_left₀ _ hsub]

/-- Slow exponential growth bound for `lszKernelK` near `(2m, m, m)` under a uniform positive
separation `ρ ≤ ‖ω₁ + ω₂ - z‖`. Off the pole alone `K_z` need not decay in `r`; its slow
growth `(1 + |r|) * exp(ε * |r|)` is absorbed by `J`'s exponential decay `exp(-c_J (|u| + |v|))`. -/
theorem sec6_lszKernelK_bound (m ε : ℝ) (hm : 0 < m) (hε : 0 < ε) :
    ∃ δ C_L : ℝ, 0 < δ ∧ 0 < C_L ∧
      ∀ (ρ : ℝ) (z ω₁ ω₂ : ℂ) (r : ℝ), 0 < ρ →
        ‖z - (2 * m : ℂ)‖ < δ → ‖ω₁ - (m : ℂ)‖ < δ → ‖ω₂ - (m : ℂ)‖ < δ →
        ρ ≤ ‖ω₁ + ω₂ - z‖ →
        ‖lszKernelK z ω₁ ω₂ r‖ ≤ (C_L / ρ) * (1 + |r|) * Real.exp (ε * |r|) := by
  obtain ⟨δ, C_L, hδ, hCL, hL⟩ := sec6_lsz_kernel_holo_and_bound.2 m ε hm hε
  refine ⟨δ, C_L, hδ, hCL, fun ρ z ω₁ ω₂ r hρ hz hω₁ hω₂ hsep => ?_⟩
  have hne : z ≠ ω₁ + ω₂ := by
    intro heq
    rw [heq, sub_self, norm_zero] at hsep
    linarith
  rw [sec6_lszKernelK_eq_div_L z ω₁ ω₂ r hne, norm_div]
  have hnum := hL z ω₁ ω₂ r hz hω₁ hω₂
  have hdiv := div_le_div₀ (by positivity) hnum hρ hsep
  linarith [show C_L * (1 + |r|) * Real.exp (ε * |r|) / ρ =
    (C_L / ρ) * (1 + |r|) * Real.exp (ε * |r|) by ring]

private lemma measurable_cpow_const_cleared (c : ℂ) : Measurable (fun w : ℂ => w ^ c) := by
  have heq : (fun w : ℂ => w ^ c) =
      fun w : ℂ => if w = 0 then (if c = 0 then 1 else 0) else Complex.exp (Complex.log w * c) := by
    ext w; exact Complex.cpow_def w c
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (Complex.continuous_exp.measurable.comp (Complex.measurable_log.mul measurable_const))

private lemma measurable_comegaPlus (m : ℝ) (k : CVec2) :
    Measurable (fun P : Vec2 => comegaPlus m P k) := by
  unfold comegaPlus cdot2
  exact (measurable_cpow_const_cleared _).comp (by fun_prop)

private lemma measurable_comegaMinus (m : ℝ) (k : CVec2) :
    Measurable (fun P : Vec2 => comegaMinus m P k) := by
  unfold comegaMinus cdot2
  exact (measurable_cpow_const_cleared _).comp (by fun_prop)

private lemma measurable_lszKernelK :
    Measurable (fun t : ℂ × ℂ × ℂ × ℝ => lszKernelK t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  have hmid : Measurable (fun t : ℂ × ℂ × ℂ × ℝ => lszMiddleIntegral t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    unfold lszMiddleIntegral
    have hle : MeasurableSet { t : ℂ × ℂ × ℂ × ℝ | (0 : ℝ) ≤ t.2.2.2 } :=
      measurableSet_le measurable_const (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hz1 : MeasurableSet { t : ℂ × ℂ × ℂ × ℝ | t.2.1 - t.2.2.1 - t.1 = 0 } :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    have hz2 : MeasurableSet { t : ℂ × ℂ × ℂ × ℝ | t.2.2.1 - t.2.1 - t.1 = 0 } :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    have hbr1 : Measurable (fun t : ℂ × ℂ × ℂ × ℝ =>
        if t.2.1 - t.2.2.1 - t.1 = 0 then
          (t.2.2.2 : ℂ) * Complex.exp ((t.1 / 2 - t.2.1) * (t.2.2.2 : ℂ))
        else
          Complex.exp ((t.1 / 2 - t.2.1) * (t.2.2.2 : ℂ)) *
            (Complex.exp ((t.2.1 - t.2.2.1 - t.1) * (t.2.2.2 : ℂ)) - 1) / (t.2.1 - t.2.2.1 - t.1)) :=
      Measurable.ite hz1 (by fun_prop) (by fun_prop)
    have hbr2 : Measurable (fun t : ℂ × ℂ × ℂ × ℝ =>
        if t.2.2.1 - t.2.1 - t.1 = 0 then
          -(t.2.2.2 : ℂ) * Complex.exp ((t.1 / 2 + t.2.1) * (t.2.2.2 : ℂ))
        else
          Complex.exp ((t.1 / 2 + t.2.1) * (t.2.2.2 : ℂ)) *
            (1 - Complex.exp ((t.2.2.1 - t.2.1 - t.1) * (t.2.2.2 : ℂ))) / (t.2.2.1 - t.2.1 - t.1)) :=
      Measurable.ite hz2 (by fun_prop) (by fun_prop)
    exact Measurable.ite hle hbr1 hbr2
  unfold lszKernelK
  have hmin : Measurable (fun t : ℂ × ℂ × ℂ × ℝ => min (0 : ℝ) t.2.2.2) :=
    measurable_const.min (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hmax : Measurable (fun t : ℂ × ℂ × ℂ × ℝ => max (0 : ℝ) t.2.2.2) :=
    measurable_const.max (measurable_snd.comp (measurable_snd.comp measurable_snd))
  refine (by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => 1 / (4 * t.2.1 * t.2.2.1)).mul ?_
  refine (((Measurable.cexp ?_).div (by fun_prop)).add hmid).add ?_
  · exact (by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => (t.1 / 2 - t.2.1) * (t.2.2.2 : ℂ)).add
      ((by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => t.2.1 + t.2.2.1 - t.1).mul
        (Complex.continuous_ofReal.measurable.comp hmin))
  · exact (Measurable.cexp ((by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ =>
        (t.1 / 2 + t.2.1) * (t.2.2.2 : ℂ)).sub
      ((by fun_prop : Measurable fun t : ℂ × ℂ × ℂ × ℝ => t.2.1 + t.2.2.1 + t.1).mul
        (Complex.continuous_ofReal.measurable.comp hmax)))).div (by fun_prop)

private lemma kernel_growth_absorb_cleared {c : ℝ} (hc : 0 < c) (s u : ℝ) :
    (1 + |s - u|) * Real.exp ((c / 4) * |s - u|) ≤
      (1 + |s| + 4 / c) * Real.exp ((c / 4) * |s|) * Real.exp ((c / 2) * |u|) := by
  have habs : |s - u| ≤ |s| + |u| := by
    have := abs_add_le s (-u); rwa [abs_neg, ← sub_eq_add_neg] at this
  have hu_lin : (c / 4) * |u| ≤ Real.exp ((c / 4) * |u|) := by
    linarith [Real.add_one_le_exp ((c / 4) * |u|)]
  have h1 : 1 + |s - u| ≤ (1 + |s| + 4 / c) * Real.exp ((c / 4) * |u|) := by
    have hu_le : |u| ≤ (4 / c) * Real.exp ((c / 4) * |u|) := by
      have hm := mul_le_mul_of_nonneg_left hu_lin (show 0 ≤ 4 / c by positivity)
      have hsimp : (4 / c) * ((c / 4) * |u|) = |u| := by field_simp [ne_of_gt hc]
      linarith
    have h1e : (1 : ℝ) ≤ Real.exp ((c / 4) * |u|) := Real.one_le_exp (by positivity)
    nlinarith [abs_nonneg s]
  have h2 : Real.exp ((c / 4) * |s - u|) ≤ Real.exp ((c / 4) * |s|) * Real.exp ((c / 4) * |u|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  calc (1 + |s - u|) * Real.exp ((c / 4) * |s - u|)
      ≤ ((1 + |s| + 4 / c) * Real.exp ((c / 4) * |u|)) *
          (Real.exp ((c / 4) * |s|) * Real.exp ((c / 4) * |u|)) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = (1 + |s| + 4 / c) * Real.exp ((c / 4) * |s|) *
          (Real.exp ((c / 4) * |u|) * Real.exp ((c / 4) * |u|)) := by ring
    _ = (1 + |s| + 4 / c) * Real.exp ((c / 4) * |s|) * Real.exp ((c / 2) * |u|) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma integrable_exp_neg_uv {α : ℝ} (hα : 0 < α) :
    Integrable (fun uv : ℝ × ℝ => Real.exp (-α * (|uv.1| + |uv.2|))) := by
  have h1 : Integrable (fun u : ℝ => Real.exp (-α * |u|)) := by
    have hIoi : IntegrableOn (fun u : ℝ => Real.exp (-α * |u|)) (Ioi (0 : ℝ)) := by
      let F : ℝ → ℝ := fun a => -Real.exp (-α * a) / α
      have hd : ∀ a ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-α * a)) a := by
        intro a _
        have h0 : HasDerivAt (fun t : ℝ => -α * t) (-α) a := by
          simpa using (hasDerivAt_id a).const_mul (-α)
        convert (h0.exp.neg).div_const α using 1; field_simp [ne_of_gt hα]
      have ht : Tendsto F atTop (nhds 0) := by
        simpa [F] using ((Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (show -α < 0 by linarith) tendsto_id)).neg).div_const α
      exact (integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => (Real.exp_pos _).le) ht).congr_fun
        (fun u hu => by dsimp only; rw [abs_of_pos hu]) measurableSet_Ioi
    have hIic : IntegrableOn (fun u : ℝ => Real.exp (-α * |u|)) (Iic (0 : ℝ)) := by
      have h2 := hIoi.comp_neg
      have hset : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
      rw [hset] at h2
      exact (integrableOn_Iic_iff_integrableOn_Iio).mpr
        (h2.congr_fun (fun u _ => by dsimp only; rw [abs_neg]) measurableSet_Iio)
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi
  exact (h1.mul_prod h1).congr
    (Eventually.of_forall fun uv => by dsimp only; rw [← Real.exp_add]; congr 1; ring)

/-! ### Pole-Separation Lemmas (Real Momenta on Slit Disk & Complex Momenta on Compact Support) -/

/-- For real spatial momenta `P, k_r : Vec2` and `m > 0`, `comegaPlus` and `comegaMinus` are
real and at least `m`, so `Ω(P, ofRealVec2 k_r)` is real and `≥ 2m`. -/
theorem sec6_comega_real_momenta_ge (m : ℝ) (hm : 0 < m) (P k_r : Vec2) :
    (comegaPlus m P (ofRealVec2 k_r) + comegaMinus m P (ofRealVec2 k_r)).im = 0 ∧
    2 * m ≤ (comegaPlus m P (ofRealVec2 k_r) + comegaMinus m P (ofRealVec2 k_r)).re := by
  have hreal : ∀ (a b : ℝ),
      (((m ^ 2 : ℝ) : ℂ) + (((a : ℂ) * (a : ℂ)) + ((b : ℂ) * (b : ℂ)))) ^ ((1 / 2 : ℝ) : ℂ) =
      ((Real.sqrt (m ^ 2 + (a * a + b * b)) : ℝ) : ℂ) := by
    intro a b
    have hnn : 0 ≤ m ^ 2 + (a * a + b * b) := by nlinarith [sq_nonneg m, mul_self_nonneg a, mul_self_nonneg b]
    have hcast : ((m ^ 2 : ℝ) : ℂ) + (((a : ℂ) * (a : ℂ)) + ((b : ℂ) * (b : ℂ))) =
        ((m ^ 2 + (a * a + b * b) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ← Complex.ofReal_cpow hnn, ← Real.sqrt_eq_rpow]
  have hp : comegaPlus m P (ofRealVec2 k_r) =
      ((Real.sqrt (m ^ 2 + ((P.1 / 2 + k_r.1) * (P.1 / 2 + k_r.1) +
        (P.2 / 2 + k_r.2) * (P.2 / 2 + k_r.2))) : ℝ) : ℂ) := by
    unfold comegaPlus ofRealVec2 cdot2
    have h1 := hreal (P.1 / 2 + k_r.1) (P.2 / 2 + k_r.2)
    simpa [Complex.ofReal_add] using h1
  have hm_eq : comegaMinus m P (ofRealVec2 k_r) =
      ((Real.sqrt (m ^ 2 + ((P.1 / 2 - k_r.1) * (P.1 / 2 - k_r.1) +
        (P.2 / 2 - k_r.2) * (P.2 / 2 - k_r.2))) : ℝ) : ℂ) := by
    unfold comegaMinus ofRealVec2 cdot2
    have h1 := hreal (P.1 / 2 - k_r.1) (P.2 / 2 - k_r.2)
    simpa [Complex.ofReal_sub] using h1
  rw [hp, hm_eq]
  constructor
  · simp
  · simp only [Complex.add_re, Complex.ofReal_re]
    have h1 : m ≤ Real.sqrt (m ^ 2 + ((P.1 / 2 + k_r.1) * (P.1 / 2 + k_r.1) +
        (P.2 / 2 + k_r.2) * (P.2 / 2 + k_r.2))) :=
      calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg (P.1 / 2 + k_r.1), mul_self_nonneg (P.2 / 2 + k_r.2)])
    have h2 : m ≤ Real.sqrt (m ^ 2 + ((P.1 / 2 - k_r.1) * (P.1 / 2 - k_r.1) +
        (P.2 / 2 - k_r.2) * (P.2 / 2 - k_r.2))) :=
      calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg (P.1 / 2 - k_r.1), mul_self_nonneg (P.2 / 2 - k_r.2)])
    linarith

/-- Automatic uniform pole separation for **real** spatial momenta `k_r : Vec2` and ANY off-cut
`z` (`z.im ≠ 0 ∨ z.re < 2 * m`): holds uniformly over ALL `P : Vec2` with no support margin needed. -/
theorem sec6_real_momenta_slitDisk_pole_separation (m : ℝ) (hm : 0 < m)
    (z : ℂ) (hz_off : z.im ≠ 0 ∨ z.re < 2 * m) (k_r : Vec2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ P : Vec2,
      ρ ≤ ‖comegaPlus m P (ofRealVec2 k_r) + comegaMinus m P (ofRealVec2 k_r) - z‖ := by
  rcases hz_off with him | hre
  · refine ⟨|z.im|, abs_pos.mpr him, fun P => ?_⟩
    obtain ⟨hΩim, _⟩ := sec6_comega_real_momenta_ge m hm P k_r
    have h1 := Complex.abs_im_le_norm (comegaPlus m P (ofRealVec2 k_r) + comegaMinus m P (ofRealVec2 k_r) - z)
    rw [Complex.sub_im, hΩim, zero_sub, abs_neg] at h1
    exact h1
  · refine ⟨2 * m - z.re, by linarith, fun P => ?_⟩
    obtain ⟨_, hΩre⟩ := sec6_comega_real_momenta_ge m hm P k_r
    have h1 : 2 * m - z.re ≤ (comegaPlus m P (ofRealVec2 k_r) + comegaMinus m P (ofRealVec2 k_r) - z).re := by
      rw [Complex.sub_re]; linarith
    exact le_trans h1 (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))

/-- Continuity of `P ↦ comegaPlus m P k` and `P ↦ comegaMinus m P k` on the closed ball
`{P | norm2 P ≤ m / 2}` for every complex momentum `k` with `cnorm2 k ≤ m / 2`. -/
theorem sec6_comega_continuousOn_closedBall (m : ℝ) (hm : 0 < m) (k : CVec2)
    (hk : cnorm2 k ≤ m / 2) :
    ContinuousOn (fun P : Vec2 => comegaPlus m P k) { P : Vec2 | norm2 P ≤ m / 2 } ∧
    ContinuousOn (fun P : Vec2 => comegaMinus m P k) { P : Vec2 | norm2 P ≤ m / 2 } := by
  have hcpow_cont : ∀ w : ℂ, 0 < w.re → ContinuousAt (fun u : ℂ => u ^ ((1 / 2 : ℝ) : ℂ)) w := by
    intro w hw
    have hne : w ≠ 0 := by intro h0; rw [h0] at hw; simp at hw
    have hev : (fun u : ℂ => u ^ ((1 / 2 : ℝ) : ℂ)) =ᶠ[𝓝 w]
        fun u : ℂ => Complex.exp (Complex.log u * ((1 / 2 : ℝ) : ℂ)) := by
      filter_upwards [isOpen_ne.mem_nhds hne] with u hu
      rw [Complex.cpow_def_of_ne_zero hu]
    exact ((Complex.continuous_exp.continuousAt.comp
      ((Complex.hasDerivAt_log (Or.inl hw)).continuousAt.mul continuousAt_const))).congr hev.symm
  have hre_pos : ∀ (P : Vec2) (s : ℝ), norm2 P ≤ m / 2 → |s| = 1 →
      0 < (((m ^ 2 : ℝ) : ℂ) + cdot2
        (((P.1 / 2 : ℝ) : ℂ) + (s : ℂ) * k.1, ((P.2 / 2 : ℝ) : ℂ) + (s : ℂ) * k.2)
        (((P.1 / 2 : ℝ) : ℂ) + (s : ℂ) * k.1, ((P.2 / 2 : ℝ) : ℂ) + (s : ℂ) * k.2)).re := by
    intro P s hP hs
    set p1 : ℂ := ((P.1 / 2 : ℝ) : ℂ) + (s : ℂ) * k.1
    set p2 : ℂ := ((P.2 / 2 : ℝ) : ℂ) + (s : ℂ) * k.2
    have hnorm_bound : ‖cdot2 (p1, p2) (p1, p2)‖ ≤ 5 * m ^ 2 / 8 := by
      have h1 : ‖p1‖ ^ 2 ≤ 2 * ((P.1 / 2) ^ 2 + ‖k.1‖ ^ 2) := by
        have htri : ‖p1‖ ≤ |P.1 / 2| + ‖k.1‖ := by
          calc ‖p1‖ ≤ ‖((P.1 / 2 : ℝ) : ℂ)‖ + ‖(s : ℂ) * k.1‖ := norm_add_le _ _
            _ = |P.1 / 2| + |s| * ‖k.1‖ := by rw [Complex.norm_real, norm_mul, Complex.norm_real]; rfl
            _ = |P.1 / 2| + ‖k.1‖ := by rw [hs, one_mul]
        have hsq := pow_le_pow_left₀ (norm_nonneg p1) htri 2
        nlinarith [sq_nonneg (|P.1 / 2| - ‖k.1‖), sq_abs (P.1 / 2)]
      have h2 : ‖p2‖ ^ 2 ≤ 2 * ((P.2 / 2) ^ 2 + ‖k.2‖ ^ 2) := by
        have htri : ‖p2‖ ≤ |P.2 / 2| + ‖k.2‖ := by
          calc ‖p2‖ ≤ ‖((P.2 / 2 : ℝ) : ℂ)‖ + ‖(s : ℂ) * k.2‖ := norm_add_le _ _
            _ = |P.2 / 2| + |s| * ‖k.2‖ := by rw [Complex.norm_real, norm_mul, Complex.norm_real]; rfl
            _ = |P.2 / 2| + ‖k.2‖ := by rw [hs, one_mul]
        have hsq := pow_le_pow_left₀ (norm_nonneg p2) htri 2
        nlinarith [sq_nonneg (|P.2 / 2| - ‖k.2‖), sq_abs (P.2 / 2)]
      have hPsq : P.1 * P.1 + P.2 * P.2 ≤ (m / 2) ^ 2 := by
        have hnn : 0 ≤ normSq2 P := by unfold normSq2 dot2; nlinarith [mul_self_nonneg P.1, mul_self_nonneg P.2]
        have hsq : normSq2 P ≤ (m / 2) ^ 2 := by
          rw [← Real.sq_sqrt hnn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hP 2
        exact hsq
      have hksq : ‖k.1‖ ^ 2 + ‖k.2‖ ^ 2 ≤ (m / 2) ^ 2 := by
        have hnn : 0 ≤ Complex.normSq k.1 + Complex.normSq k.2 :=
          add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
        have hsq : Complex.normSq k.1 + Complex.normSq k.2 ≤ (m / 2) ^ 2 := by
          rw [← Real.sq_sqrt hnn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hk 2
        rwa [← Complex.sq_norm, ← Complex.sq_norm] at hsq
      calc ‖cdot2 (p1, p2) (p1, p2)‖ = ‖p1 * p1 + p2 * p2‖ := rfl
        _ ≤ ‖p1 * p1‖ + ‖p2 * p2‖ := norm_add_le _ _
        _ = ‖p1‖ ^ 2 + ‖p2‖ ^ 2 := by rw [norm_mul, norm_mul, sq, sq]
        _ ≤ 2 * ((P.1 / 2) ^ 2 + ‖k.1‖ ^ 2) + 2 * ((P.2 / 2) ^ 2 + ‖k.2‖ ^ 2) := by linarith
        _ = (P.1 * P.1 + P.2 * P.2) / 2 + 2 * (‖k.1‖ ^ 2 + ‖k.2‖ ^ 2) := by ring
        _ ≤ (m / 2) ^ 2 / 2 + 2 * (m / 2) ^ 2 := by linarith
        _ = 5 * m ^ 2 / 8 := by ring
    have hre_ge : -‖cdot2 (p1, p2) (p1, p2)‖ ≤ (cdot2 (p1, p2) (p1, p2)).re :=
      (abs_le.mp (Complex.abs_re_le_norm _)).1
    simp only [Complex.add_re, Complex.ofReal_re]
    nlinarith [sq_pos_of_pos hm]
  constructor
  · intro P hP
    let fp : Vec2 → ℂ := fun Q =>
      let p : CVec2 := (((Q.1 / 2 : ℝ) : ℂ) + k.1, ((Q.2 / 2 : ℝ) : ℂ) + k.2)
      ((m ^ 2 : ℝ) : ℂ) + cdot2 p p
    have hfp_cont : Continuous fp := by unfold fp cdot2; fun_prop
    have hre : 0 < (fp P).re := by
      have h1 := hre_pos P 1 hP (by norm_num)
      simpa [fp, Complex.ofReal_one, one_mul] using h1
    exact ((hcpow_cont (fp P) hre).comp hfp_cont.continuousAt).continuousWithinAt
  · intro P hP
    let fm : Vec2 → ℂ := fun Q =>
      let p : CVec2 := (((Q.1 / 2 : ℝ) : ℂ) - k.1, ((Q.2 / 2 : ℝ) : ℂ) - k.2)
      ((m ^ 2 : ℝ) : ℂ) + cdot2 p p
    have hfm_cont : Continuous fm := by unfold fm cdot2; fun_prop
    have hre : 0 < (fm P).re := by
      have h1 := hre_pos P (-1) hP (by norm_num)
      simpa [fm, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_eq_add_neg] using h1
    exact ((hcpow_cont (fm P) hre).comp hfm_cont.continuousAt).continuousWithinAt

/-- Compactness of the closed Euclidean ball `{P : Vec2 | norm2 P ≤ r}`. -/
private lemma isCompact_closedBall2 (r : ℝ) : IsCompact { P : Vec2 | norm2 P ≤ r } := by
  have hcont : Continuous norm2 := by unfold norm2 normSq2 dot2; fun_prop
  have hclosed : IsClosed { P : Vec2 | norm2 P ≤ r } := isClosed_le hcont continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_closedBall ((0 : ℝ), (0 : ℝ)) (max r 0)) hclosed ?_
  intro P hP
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  have h1 : |P.1| ≤ norm2 P := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg P.2])
  have h2 : |P.2| ≤ norm2 P := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg P.1])
  exact ⟨by rw [Real.dist_eq, sub_zero]; exact le_trans h1 (le_trans hP (le_max_left r 0)),
         by rw [Real.dist_eq, sub_zero]; exact le_trans h2 (le_trans hP (le_max_left r 0))⟩

/-- Automatic uniform pole separation on any compact set `K ⊆ Vec2` on which `Ω(P, k)` is
continuous and avoids `z`. In particular, for any closed ball `{P | norm2 P ≤ r_in}` with
`r_in ≤ m / 2` and `cnorm2 k ≤ m / 2`, pointwise nonvanishing on the closed ball forces a
uniform lower bound `ρ > 0` (avoiding the open-ball boundary-pole divergence). -/
theorem sec6_compact_support_pole_separation {m : ℝ} {K : Set Vec2} {k : CVec2} {z : ℂ}
    (hK : IsCompact K)
    (hcont : ContinuousOn (fun P : Vec2 => comegaPlus m P k + comegaMinus m P k) K)
    (hne : ∀ P ∈ K, z ≠ comegaPlus m P k + comegaMinus m P k) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ P ∈ K, ρ ≤ ‖comegaPlus m P k + comegaMinus m P k - z‖ := by
  by_cases hneK : K.Nonempty
  · have hnorm_cont : ContinuousOn (fun P : Vec2 => ‖comegaPlus m P k + comegaMinus m P k - z‖) K :=
      (hcont.sub continuousOn_const).norm
    obtain ⟨P₀, hP₀K, hmin⟩ := hK.exists_isMinOn hneK hnorm_cont
    refine ⟨‖comegaPlus m P₀ k + comegaMinus m P₀ k - z‖, ?_, fun P hP => hmin hP⟩
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hne P₀ hP₀K).symm)
  · rw [Set.not_nonempty_iff_eq_empty] at hneK
    subst hneK
    exact ⟨1, one_pos, fun _ h => False.elim h⟩

/-- Concrete closed-ball specialization of `sec6_compact_support_pole_separation`: for `r_in ≤ m / 2`
and `cnorm2 k ≤ m / 2`, `cnorm2 k' ≤ m / 2`, pointwise pole-avoidance on `{P | norm2 P ≤ r_in}`
automatically gives a common uniform separation `ρ > 0` for both `k` and `k'`. -/
theorem sec6_closedBall_pole_separation (m r_in : ℝ) (hm : 0 < m) (hr_in : r_in ≤ m / 2)
    (k k' : CVec2) (hk : cnorm2 k ≤ m / 2) (hk' : cnorm2 k' ≤ m / 2) (z : ℂ)
    (hne : ∀ P : Vec2, norm2 P ≤ r_in →
      z ≠ comegaPlus m P k + comegaMinus m P k ∧ z ≠ comegaPlus m P k' + comegaMinus m P k') :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ P : Vec2, norm2 P ≤ r_in →
      ρ ≤ ‖comegaPlus m P k + comegaMinus m P k - z‖ ∧
      ρ ≤ ‖comegaPlus m P k' + comegaMinus m P k' - z‖ := by
  have hsub : { P : Vec2 | norm2 P ≤ r_in } ⊆ { P : Vec2 | norm2 P ≤ m / 2 } :=
    fun _ hP => le_trans hP hr_in
  have hc1 := sec6_comega_continuousOn_closedBall m hm k hk
  have hc2 := sec6_comega_continuousOn_closedBall m hm k' hk'
  obtain ⟨ρ₁, hρ₁, h1⟩ := sec6_compact_support_pole_separation (isCompact_closedBall2 r_in)
    ((hc1.1.add hc1.2).mono hsub) (fun P hP => (hne P hP).1)
  obtain ⟨ρ₂, hρ₂, h2⟩ := sec6_compact_support_pole_separation (isCompact_closedBall2 r_in)
    ((hc2.1.add hc2.2).mono hsub) (fun P hP => (hne P hP).2)
  exact ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun P hP =>
    ⟨le_trans (min_le_left _ _) (h1 P hP), le_trans (min_le_right _ _) (h2 P hP)⟩⟩

/-! ### Joint Absolute Integrability & Cleared Inversion (`lem:lszdouble`) -/

/-- Exact algebraic/totalized identity between `lszDoubleFTest` and `lszDoubleATest`:
pointwise everywhere on the integrands, assuming `φ P ≠ 0 → z ≠ Ω(P, k) ∧ z ≠ Ω(P, k')`.
Note: without uniform pole separation (e.g. open-ball tests approaching a boundary pole),
the underlying double integrals may fail to be absolutely integrable; see
`sec6_lszDoubleFTest_integrable_and_eq_ATest` below for genuine joint absolute integrability. -/
theorem sec6_lszDoubleFTest_eq_ATest_algebraic
    (m B s s' : ℝ) (μ_R : Measure Vec2) (μ_S : Measure (ℝ × Vec2))
    (R_J : ℂ → Vec2 → ℝ → ℝ → CVec2 → CVec2 → ℂ)
    (ν_J : (ℝ × Vec2) → ℝ → ℝ → CVec2 → CVec2 → ℂ)
    (z : ℂ) (φ : Vec2 → ℂ) (k k' : CVec2)
    (havoid : ∀ P : Vec2, φ P ≠ 0 →
      z ≠ comegaPlus m P k + comegaMinus m P k ∧ z ≠ comegaPlus m P k' + comegaMinus m P k') :
    lszDoubleFTest m B s s' μ_R μ_S R_J ν_J z φ k k' =
      lszDoubleATest m B s s' μ_R μ_S R_J ν_J z
        (fun P => φ P / ((comegaPlus m P k + comegaMinus m P k - z) *
          (comegaPlus m P k' + comegaMinus m P k' - z))) k k' := by
  have hpt : ∀ (P : Vec2) (u v : ℝ),
      φ P * lszKernelK z (comegaPlus m P k) (comegaMinus m P k) (s - u) *
        lszKernelK z (comegaPlus m P k') (comegaMinus m P k') (s' - v) =
      (φ P / ((comegaPlus m P k + comegaMinus m P k - z) *
          (comegaPlus m P k' + comegaMinus m P k' - z))) *
        lszKernelL z (comegaPlus m P k) (comegaMinus m P k) (s - u) *
        lszKernelL z (comegaPlus m P k') (comegaMinus m P k') (s' - v) := by
    intro P u v
    by_cases hφ : φ P = 0
    · simp [hφ]
    · obtain ⟨h1, h2⟩ := havoid P hφ
      rw [sec6_lszKernelK_eq_div_L _ _ _ _ h1, sec6_lszKernelK_eq_div_L _ _ _ _ h2]
      simp only [div_eq_mul_inv, mul_inv]
      ring
  unfold lszDoubleFTest lszDoubleATest
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun uv =>
      integral_congr_ae (Eventually.of_forall fun P => ?_))
    dsimp only; rw [hpt P uv.1 uv.2]
  · refine integral_congr_ae (Eventually.of_forall fun uv =>
      setIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ) (fun q _ => ?_))
    dsimp only; rw [hpt q.2 uv.1 uv.2]

/-- Main analytic cleared-inversion theorem under TV exponential decay (`lem:lszdouble`):
Produces ONE common momentum radius `r_k` (`0 < r_k ≤ min r₀ (m / 2)`), ONE common slit-disk
radius `r'` (`0 < r' ≤ r₀`), and ONE common shortened cut `[2m, B₁]` such that:
1. **(Weighted joint absolute integrability + cleared inversion under uniform separation `ρ > 0`):**
   For any `k, k'` with `cnorm2 k < r_k`, `cnorm2 k' < r_k`, any `z ∈ slitDisk (2m) r'`, any
   bounded measurable `φ` supported in `ball2 r_k`, and any uniform separation `ρ > 0` on
   `support φ`:
   - The divided test `ψ P := φ P / ((Ω(P, k) - z) * (Ω(P, k') - z))` is measurable,
     supported in `ball2 r_k`, and uniformly bounded by `M_φ / ρ ^ 2`.
   - Both the regular `R_J` double integral (on `ℝ² × Vec2`, measure `volume.prod μ_R`) and the
     spectral `ν_J` double integral (on `ℝ² × ([2m, B] × ℝ²)`, measure
     `volume.prod (μ_S.restrict ([2m, B] × ℝ²))`) in `lszDoubleFTest` are **genuinely jointly
     absolutely integrable** (and identically equal to those in `lszDoubleATest ... z ψ k k'`).
   - `lszDoubleFTest m B s s' μ_R μ_S R_J ν_J z φ k k' = lszDoubleATest m B s s' μ_R μ_S R_J ν_J z ψ k k'`.
2. **(Forward clearing + holomorphic-plus-Cauchy representation on `slitDisk (2m) r'`):**
   For any `z`-independent bounded measurable `φ` supported in `ball2 r_k`, there exist
   `h` holomorphic on `ball (2m) r'` and `ρ_spec` integrable on `[2m, B₁] × ℝ²` such that
   for every `z ∈ slitDisk (2m) r'` avoiding `Ω(P, k)` and `Ω(P, k')` on `support φ`,
   `lszDoubleFTest ... z (fun P => (Ω_k - z) * (Ω_{k'} - z) * φ P) k k' = lszDoubleATest ... z φ k k' = h z + ∫_{[2m, B₁] × ℝ²} ρ_spec q / (q.1 - z) ∂μ_S`. -/
theorem sec6_lszDoubleFTest_integrable_and_eq_ATest
    (m B r₀ C_J c_J s s' : ℝ)
    (hm : 0 < m) (hB_gt : 2 * m < B) (hr₀ : 0 < r₀) (hCJ : 0 < C_J) (hcJ : 0 < c_J)
    (μ_R : Measure Vec2) [IsFiniteMeasure μ_R]
    (μ_S : Measure (ℝ × Vec2)) [IsFiniteMeasure μ_S]
    (R_J : ℂ → Vec2 → ℝ → ℝ → CVec2 → CVec2 → ℂ)
    (ν_J : (ℝ × Vec2) → ℝ → ℝ → CVec2 → CVec2 → ℂ)
    (hR_holo : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ (P : Vec2) (u v : ℝ), DifferentiableOn ℂ (fun z => R_J z P u v k k') (ball (2 * m : ℂ) r₀))
    (hR_meas : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      Measurable (fun q : ℂ × Vec2 × ℝ × ℝ => R_J q.1 q.2.1 q.2.2.1 q.2.2.2 k k'))
    (hR_tv : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ z ∈ ball (2 * m : ℂ) r₀, ∀ u v : ℝ,
        ∫ P : Vec2, ‖R_J z P u v k k'‖ ∂μ_R ≤ C_J * Real.exp (-c_J * (|u| + |v|)))
    (hR_int : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ z ∈ ball (2 * m : ℂ) r₀, ∀ u v : ℝ, Integrable (fun P : Vec2 => R_J z P u v k k') μ_R)
    (hν_meas : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      Measurable (fun q : (ℝ × Vec2) × ℝ × ℝ => ν_J q.1 q.2.1 q.2.2 k k'))
    (hν_tv : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ u v : ℝ,
        ∫ q in Icc (2 * m) B ×ˢ (univ : Set Vec2), ‖ν_J q u v k k'‖ ∂μ_S ≤
          C_J * Real.exp (-c_J * (|u| + |v|)))
    (hν_int : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ u v : ℝ, IntegrableOn (fun q : ℝ × Vec2 => ν_J q u v k k')
        (Icc (2 * m) B ×ˢ (univ : Set Vec2)) μ_S) :
    ∃ (r_k r' B₁ : ℝ), 0 < r_k ∧ r_k ≤ r₀ ∧ r_k ≤ m / 2 ∧ 0 < r' ∧ r' ≤ r₀ ∧
      2 * m < B₁ ∧ B₁ ≤ B ∧
      -- (1) Genuine joint absolute integrability and cleared inversion under uniform pole separation
      (∀ (k k' : CVec2), cnorm2 k < r_k → cnorm2 k' < r_k →
       ∀ (z : ℂ), z ∈ slitDisk (2 * m) r' →
       ∀ (φ : Vec2 → ℂ) (M_φ ρ : ℝ), 0 ≤ M_φ → 0 < ρ → Measurable φ →
         (∀ P : Vec2, ‖φ P‖ ≤ M_φ) → (∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0) →
         (∀ P : Vec2, φ P ≠ 0 →
           ρ ≤ ‖comegaPlus m P k + comegaMinus m P k - z‖ ∧
           ρ ≤ ‖comegaPlus m P k' + comegaMinus m P k' - z‖) →
         let ψ : Vec2 → ℂ := fun P =>
           φ P / ((comegaPlus m P k + comegaMinus m P k - z) *
             (comegaPlus m P k' + comegaMinus m P k' - z))
         Measurable ψ ∧
         (∀ P : Vec2, ‖ψ P‖ ≤ M_φ / ρ ^ 2) ∧
         (∀ P : Vec2, ¬ norm2 P < r_k → ψ P = 0) ∧
         Integrable (fun t : (ℝ × ℝ) × Vec2 =>
           φ t.2 * lszKernelK z (comegaPlus m t.2 k) (comegaMinus m t.2 k) (s - t.1.1) *
             lszKernelK z (comegaPlus m t.2 k') (comegaMinus m t.2 k') (s' - t.1.2) *
             R_J z t.2 t.1.1 t.1.2 k k')
           (volume.prod μ_R) ∧
         Integrable (fun t : (ℝ × ℝ) × (ℝ × Vec2) =>
           φ t.2.2 * lszKernelK z (comegaPlus m t.2.2 k) (comegaMinus m t.2.2 k) (s - t.1.1) *
             lszKernelK z (comegaPlus m t.2.2 k') (comegaMinus m t.2.2 k') (s' - t.1.2) *
             ν_J t.2 t.1.1 t.1.2 k k' / ((t.2.1 : ℂ) - z))
           (volume.prod (μ_S.restrict (Icc (2 * m) B ×ˢ (univ : Set Vec2)))) ∧
         lszDoubleFTest m B s s' μ_R μ_S R_J ν_J z φ k k' =
           lszDoubleATest m B s s' μ_R μ_S R_J ν_J z ψ k k') ∧
      -- (2) Forward clearing into holomorphic + shortened Cauchy integral on `slitDisk (2m) r'`
      (∀ (k k' : CVec2), cnorm2 k < r_k → cnorm2 k' < r_k →
       ∀ (φ : Vec2 → ℂ) (M_φ : ℝ), 0 ≤ M_φ → Measurable φ →
         (∀ P : Vec2, ‖φ P‖ ≤ M_φ) → (∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0) →
         ∃ (h : ℂ → ℂ) (ρ_spec : ℝ × Vec2 → ℂ),
           DifferentiableOn ℂ h (ball (2 * m : ℂ) r') ∧
           IntegrableOn ρ_spec (Icc (2 * m) B₁ ×ˢ (univ : Set Vec2)) μ_S ∧
           ∀ z ∈ slitDisk (2 * m) r',
             (∀ P : Vec2, φ P ≠ 0 →
               z ≠ comegaPlus m P k + comegaMinus m P k ∧
               z ≠ comegaPlus m P k' + comegaMinus m P k') →
             lszDoubleFTest m B s s' μ_R μ_S R_J ν_J z
               (fun P => (comegaPlus m P k + comegaMinus m P k - z) *
                 (comegaPlus m P k' + comegaMinus m P k' - z) * φ P) k k' =
               lszDoubleATest m B s s' μ_R μ_S R_J ν_J z φ k k' ∧
             lszDoubleATest m B s s' μ_R μ_S R_J ν_J z φ k k' =
               h z + ∫ q in Icc (2 * m) B₁ ×ˢ (univ : Set Vec2),
                 ρ_spec q / ((q.1 : ℂ) - z) ∂μ_S) := by
  obtain ⟨r_k0, r'0, B₁, hrk0_pos, hrk0_r0, hr'0_pos, hB1_gt, hB1_le, hcauchy⟩ :=
    sec6_lsz_double_integral_cauchy m B r₀ C_J c_J s s' hm hB_gt hr₀ hCJ hcJ
      μ_R μ_S R_J ν_J hR_holo hR_meas hR_tv hR_int hν_meas hν_tv hν_int
  obtain ⟨δ, C_L, hδ_pos, hCL_pos, hK_bound⟩ :=
    sec6_lszKernelK_bound m (c_J / 4) hm (by positivity)
  obtain ⟨r_ω, hrω_pos, hcomega⟩ := sec6_comega_near_rest hm hδ_pos
  let r_k : ℝ := min r_k0 (min r_ω (m / 2))
  let r' : ℝ := min r'0 (min r₀ δ)
  have hrk_pos : 0 < r_k := lt_min hrk0_pos (lt_min hrω_pos (by positivity))
  have hrk_rk0 : r_k ≤ r_k0 := min_le_left _ _
  have hrk_rω : r_k ≤ r_ω := le_trans (min_le_right _ _) (min_le_left _ _)
  have hrk_m2 : r_k ≤ m / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hrk_r0 : r_k ≤ r₀ := le_trans hrk_rk0 hrk0_r0
  have hr'_pos : 0 < r' := lt_min hr'0_pos (lt_min hr₀ hδ_pos)
  have hr'_r'0 : r' ≤ r'0 := min_le_left _ _
  have hr'_r0 : r' ≤ r₀ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr'_δ : r' ≤ δ := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨r_k, r', B₁, hrk_pos, hrk_r0, hrk_m2, hr'_pos, hr'_r0, hB1_gt, hB1_le, ?_, ?_⟩
  · -- Part (1): joint absolute integrability + cleared inversion
    intro k k' hk hk' z hz φ M_φ ρ hMφ hρ hφ_meas hφ_bd hφ_supp hsep
    dsimp only
    have hk_r0 : cnorm2 k < r₀ := lt_of_lt_of_le hk hrk_r0
    have hk'_r0 : cnorm2 k' < r₀ := lt_of_lt_of_le hk' hrk_r0
    have hk_rω : cnorm2 k < r_ω := lt_of_lt_of_le hk hrk_rω
    have hk'_rω : cnorm2 k' < r_ω := lt_of_lt_of_le hk' hrk_rω
    have hz_ball_r' : z ∈ ball (2 * m : ℂ) r' := by simpa [Complex.ofReal_mul] using hz.1
    have hz_dist : ‖z - (2 * m : ℂ)‖ < r' := by rwa [mem_ball, Complex.dist_eq] at hz_ball_r'
    have hz_r0 : z ∈ ball (2 * m : ℂ) r₀ := ball_subset_ball hr'_r0 hz_ball_r'
    have hz_δ : ‖z - (2 * m : ℂ)‖ < δ := lt_of_lt_of_le hz_dist hr'_δ
    have havoid : ∀ P : Vec2, φ P ≠ 0 →
        z ≠ comegaPlus m P k + comegaMinus m P k ∧ z ≠ comegaPlus m P k' + comegaMinus m P k' := by
      intro P hP
      obtain ⟨hs1, hs2⟩ := hsep P hP
      constructor
      · intro heq; rw [heq, sub_self, norm_zero] at hs1; linarith
      · intro heq; rw [heq, sub_self, norm_zero] at hs2; linarith
    have hψ_meas : Measurable (fun P : Vec2 =>
        φ P / ((comegaPlus m P k + comegaMinus m P k - z) *
          (comegaPlus m P k' + comegaMinus m P k' - z))) :=
      hφ_meas.div
        ((((measurable_comegaPlus m k).add (measurable_comegaMinus m k)).sub measurable_const).mul
          (((measurable_comegaPlus m k').add (measurable_comegaMinus m k')).sub measurable_const))
    have hψ_bd : ∀ P : Vec2,
        ‖φ P / ((comegaPlus m P k + comegaMinus m P k - z) *
          (comegaPlus m P k' + comegaMinus m P k' - z))‖ ≤ M_φ / ρ ^ 2 := by
      intro P
      by_cases hφ0 : φ P = 0
      · rw [hφ0, zero_div, norm_zero]; positivity
      · obtain ⟨hs1, hs2⟩ := hsep P hφ0
        rw [norm_div, norm_mul]
        have hden : ρ ^ 2 ≤ ‖comegaPlus m P k + comegaMinus m P k - z‖ *
            ‖comegaPlus m P k' + comegaMinus m P k' - z‖ := by
          rw [sq]; exact mul_le_mul hs1 hs2 hρ.le (norm_nonneg _)
        exact div_le_div₀ hMφ (hφ_bd P) (sq_pos_of_pos hρ) hden
    have hψ_supp : ∀ P : Vec2, ¬ norm2 P < r_k →
        φ P / ((comegaPlus m P k + comegaMinus m P k - z) *
          (comegaPlus m P k' + comegaMinus m P k' - z)) = 0 := by
      intro P hP; rw [hφ_supp P hP, zero_div]
    -- Exponential-growth majorant on `φ P * K_z(s - u) * K'_z(s' - v)`
    let M_K : ℝ := ((C_L / ρ) * (1 + |s| + 4 / c_J) * Real.exp ((c_J / 4) * |s|)) *
      ((C_L / ρ) * (1 + |s'| + 4 / c_J) * Real.exp ((c_J / 4) * |s'|))
    have hMK_pos : 0 < M_K := by dsimp [M_K]; positivity
    have hφKK_bd : ∀ (P : Vec2) (u v : ℝ),
        ‖φ P * lszKernelK z (comegaPlus m P k) (comegaMinus m P k) (s - u) *
          lszKernelK z (comegaPlus m P k') (comegaMinus m P k') (s' - v)‖ ≤
        M_φ * M_K * Real.exp ((c_J / 2) * (|u| + |v|)) := by
      intro P u v
      by_cases hφ0 : φ P = 0
      · rw [hφ0, zero_mul, zero_mul, norm_zero]
        exact mul_nonneg (mul_nonneg hMφ hMK_pos.le) (Real.exp_pos _).le
      · have hP : norm2 P < r_k := by
          by_contra hnot; exact hφ0 (hφ_supp P hnot)
        have hP_rω : norm2 P < r_ω := lt_of_lt_of_le hP hrk_rω
        obtain ⟨h1p, h1m, _, _⟩ := hcomega P k hP_rω hk_rω
        obtain ⟨h2p, h2m, _, _⟩ := hcomega P k' hP_rω hk'_rω
        obtain ⟨hs1, hs2⟩ := hsep P hφ0
        have hb1 : ‖lszKernelK z (comegaPlus m P k) (comegaMinus m P k) (s - u)‖ ≤
            ((C_L / ρ) * (1 + |s| + 4 / c_J) * Real.exp ((c_J / 4) * |s|)) *
              Real.exp ((c_J / 2) * |u|) := by
          have hk1 := hK_bound ρ z _ _ (s - u) hρ hz_δ h1p h1m hs1
          have ha1 := kernel_growth_absorb_cleared hcJ s u
          calc _ ≤ (C_L / ρ) * ((1 + |s - u|) * Real.exp ((c_J / 4) * |s - u|)) := by linarith
            _ ≤ (C_L / ρ) * ((1 + |s| + 4 / c_J) * Real.exp ((c_J / 4) * |s|) *
                  Real.exp ((c_J / 2) * |u|)) :=
                mul_le_mul_of_nonneg_left ha1 (by positivity)
            _ = _ := by ring
        have hb2 : ‖lszKernelK z (comegaPlus m P k') (comegaMinus m P k') (s' - v)‖ ≤
            ((C_L / ρ) * (1 + |s'| + 4 / c_J) * Real.exp ((c_J / 4) * |s'|)) *
              Real.exp ((c_J / 2) * |v|) := by
          have hk2 := hK_bound ρ z _ _ (s' - v) hρ hz_δ h2p h2m hs2
          have ha2 := kernel_growth_absorb_cleared hcJ s' v
          calc _ ≤ (C_L / ρ) * ((1 + |s' - v|) * Real.exp ((c_J / 4) * |s' - v|)) := by linarith
            _ ≤ (C_L / ρ) * ((1 + |s'| + 4 / c_J) * Real.exp ((c_J / 4) * |s'|) *
                  Real.exp ((c_J / 2) * |v|)) :=
                mul_le_mul_of_nonneg_left ha2 (by positivity)
            _ = _ := by ring
        rw [norm_mul, norm_mul]
        calc ‖φ P‖ * ‖lszKernelK z (comegaPlus m P k) (comegaMinus m P k) (s - u)‖ *
              ‖lszKernelK z (comegaPlus m P k') (comegaMinus m P k') (s' - v)‖
            ≤ M_φ * (((C_L / ρ) * (1 + |s| + 4 / c_J) * Real.exp ((c_J / 4) * |s|)) *
                Real.exp ((c_J / 2) * |u|)) *
              (((C_L / ρ) * (1 + |s'| + 4 / c_J) * Real.exp ((c_J / 4) * |s'|)) *
                Real.exp ((c_J / 2) * |v|)) := by
              refine mul_le_mul ?_ hb2 (norm_nonneg _) (mul_nonneg hMφ (by positivity))
              exact mul_le_mul (hφ_bd P) hb1 (norm_nonneg _) hMφ
          _ = M_φ * M_K * (Real.exp ((c_J / 2) * |u|) * Real.exp ((c_J / 2) * |v|)) := by
              dsimp [M_K]; ring
          _ = M_φ * M_K * Real.exp ((c_J / 2) * (|u| + |v|)) := by
              rw [← Real.exp_add]; congr 2; ring
    have hint_exp : Integrable (fun uv : ℝ × ℝ => Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|))) :=
      integrable_exp_neg_uv (by positivity)
    -- Joint integrability of the `R_J` double integral
    have hR_joint : Integrable (fun t : (ℝ × ℝ) × Vec2 =>
        φ t.2 * lszKernelK z (comegaPlus m t.2 k) (comegaMinus m t.2 k) (s - t.1.1) *
          lszKernelK z (comegaPlus m t.2 k') (comegaMinus m t.2 k') (s' - t.1.2) *
          R_J z t.2 t.1.1 t.1.2 k k')
        (volume.prod μ_R) := by
      have hmR : Measurable (fun t : (ℝ × ℝ) × Vec2 =>
          φ t.2 * lszKernelK z (comegaPlus m t.2 k) (comegaMinus m t.2 k) (s - t.1.1) *
            lszKernelK z (comegaPlus m t.2 k') (comegaMinus m t.2 k') (s' - t.1.2) *
            R_J z t.2 t.1.1 t.1.2 k k') := by
        have hK1 : Measurable (fun t : (ℝ × ℝ) × Vec2 =>
            lszKernelK z (comegaPlus m t.2 k) (comegaMinus m t.2 k) (s - t.1.1)) :=
          measurable_lszKernelK.comp (measurable_const.prodMk
            (((measurable_comegaPlus m k).comp measurable_snd).prodMk
              (((measurable_comegaMinus m k).comp measurable_snd).prodMk
                (measurable_const.sub (measurable_fst.comp measurable_fst)))))
        have hK2 : Measurable (fun t : (ℝ × ℝ) × Vec2 =>
            lszKernelK z (comegaPlus m t.2 k') (comegaMinus m t.2 k') (s' - t.1.2)) :=
          measurable_lszKernelK.comp (measurable_const.prodMk
            (((measurable_comegaPlus m k').comp measurable_snd).prodMk
              (((measurable_comegaMinus m k').comp measurable_snd).prodMk
                (measurable_const.sub (measurable_snd.comp measurable_fst)))))
        have hRJ : Measurable (fun t : (ℝ × ℝ) × Vec2 => R_J z t.2 t.1.1 t.1.2 k k') :=
          (hR_meas k k' hk_r0 hk'_r0).comp (measurable_const.prodMk
            (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
              (measurable_snd.comp measurable_fst))))
        exact (((hφ_meas.comp measurable_snd).mul hK1).mul hK2).mul hRJ
      rw [integrable_prod_iff hmR.aestronglyMeasurable]
      constructor
      · refine Eventually.of_forall fun uv => ?_
        refine ((hR_int k k' hk_r0 hk'_r0 z hz_r0 uv.1 uv.2).norm.const_mul
          (M_φ * M_K * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)))).mono'
          (hmR.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Eventually.of_forall fun P => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hφKK_bd P uv.1 uv.2) (norm_nonneg _))
      · refine (hint_exp.const_mul (M_φ * M_K * C_J)).mono'
          hmR.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
          (Eventually.of_forall fun uv => ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hintP : Integrable (fun P : Vec2 =>
            ‖φ P * lszKernelK z (comegaPlus m P k) (comegaMinus m P k) (s - uv.1) *
              lszKernelK z (comegaPlus m P k') (comegaMinus m P k') (s' - uv.2) *
              R_J z P uv.1 uv.2 k k'‖) μ_R :=
          ((hR_int k k' hk_r0 hk'_r0 z hz_r0 uv.1 uv.2).norm.const_mul
            (M_φ * M_K * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)))).mono'
            (hmR.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
            (Eventually.of_forall fun P => by
              rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
              exact mul_le_mul_of_nonneg_right (hφKK_bd P uv.1 uv.2) (norm_nonneg _))
        calc _ ≤ ∫ P : Vec2, (M_φ * M_K * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|))) *
                ‖R_J z P uv.1 uv.2 k k'‖ ∂μ_R :=
              integral_mono hintP ((hR_int k k' hk_r0 hk'_r0 z hz_r0 uv.1 uv.2).norm.const_mul _)
                (fun P => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hφKK_bd P uv.1 uv.2) (norm_nonneg _))
          _ = M_φ * M_K * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) *
                ∫ P : Vec2, ‖R_J z P uv.1 uv.2 k k'‖ ∂μ_R := integral_const_mul _ _
          _ ≤ M_φ * M_K * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) *
                (C_J * Real.exp (-c_J * (|uv.1| + |uv.2|))) :=
              mul_le_mul_of_nonneg_left (hR_tv k k' hk_r0 hk'_r0 z hz_r0 uv.1 uv.2)
                (mul_nonneg (mul_nonneg hMφ hMK_pos.le) (Real.exp_pos _).le)
          _ = M_φ * M_K * C_J * Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by
              have hex : Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * Real.exp (-c_J * (|uv.1| + |uv.2|)) =
                  Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by rw [← Real.exp_add]; congr 1; ring
              linear_combination (M_φ * M_K * C_J) * hex
    -- Joint integrability of the `ν_J` spectral double integral
    have hz_off : z.im ≠ 0 ∨ z.re < 2 * m := by
      by_cases him : z.im ≠ 0
      · exact Or.inl him
      · push Not at him; refine Or.inr ?_; by_contra hge; push Not at hge; exact hz.2 ⟨him, hge⟩
    have hsep_cut : ∃ cz > 0, ∀ q ∈ Icc (2 * m) B ×ˢ (univ : Set Vec2), cz ≤ ‖(q.1 : ℂ) - z‖ := by
      rcases hz_off with him | hre
      · refine ⟨|z.im|, abs_pos.mpr him, fun q _ => ?_⟩
        simpa [Complex.sub_im] using Complex.abs_im_le_norm ((q.1 : ℂ) - z)
      · refine ⟨2 * m - z.re, by linarith, fun q hq => ?_⟩
        have h1 : 2 * m - z.re ≤ ((q.1 : ℂ) - z).re := by simp [Complex.sub_re]; linarith [hq.1.1]
        exact le_trans h1 (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    obtain ⟨cz, hcz_pos, hcz⟩ := hsep_cut
    let S_B : Set (ℝ × Vec2) := Icc (2 * m) B ×ˢ (univ : Set Vec2)
    have hSB_meas : MeasurableSet S_B := measurableSet_Icc.prod MeasurableSet.univ
    have hS_joint : Integrable (fun t : (ℝ × ℝ) × (ℝ × Vec2) =>
        φ t.2.2 * lszKernelK z (comegaPlus m t.2.2 k) (comegaMinus m t.2.2 k) (s - t.1.1) *
          lszKernelK z (comegaPlus m t.2.2 k') (comegaMinus m t.2.2 k') (s' - t.1.2) *
          ν_J t.2 t.1.1 t.1.2 k k' / ((t.2.1 : ℂ) - z))
        (volume.prod (μ_S.restrict S_B)) := by
      have hmS : Measurable (fun t : (ℝ × ℝ) × (ℝ × Vec2) =>
          φ t.2.2 * lszKernelK z (comegaPlus m t.2.2 k) (comegaMinus m t.2.2 k) (s - t.1.1) *
            lszKernelK z (comegaPlus m t.2.2 k') (comegaMinus m t.2.2 k') (s' - t.1.2) *
            ν_J t.2 t.1.1 t.1.2 k k' / ((t.2.1 : ℂ) - z)) := by
        have hK1 : Measurable (fun t : (ℝ × ℝ) × (ℝ × Vec2) =>
            lszKernelK z (comegaPlus m t.2.2 k) (comegaMinus m t.2.2 k) (s - t.1.1)) :=
          measurable_lszKernelK.comp (measurable_const.prodMk
            (((measurable_comegaPlus m k).comp (measurable_snd.comp measurable_snd)).prodMk
              (((measurable_comegaMinus m k).comp (measurable_snd.comp measurable_snd)).prodMk
                (measurable_const.sub (measurable_fst.comp measurable_fst)))))
        have hK2 : Measurable (fun t : (ℝ × ℝ) × (ℝ × Vec2) =>
            lszKernelK z (comegaPlus m t.2.2 k') (comegaMinus m t.2.2 k') (s' - t.1.2)) :=
          measurable_lszKernelK.comp (measurable_const.prodMk
            (((measurable_comegaPlus m k').comp (measurable_snd.comp measurable_snd)).prodMk
              (((measurable_comegaMinus m k').comp (measurable_snd.comp measurable_snd)).prodMk
                (measurable_const.sub (measurable_snd.comp measurable_fst)))))
        have hνJ : Measurable (fun t : (ℝ × ℝ) × (ℝ × Vec2) => ν_J t.2 t.1.1 t.1.2 k k') :=
          (hν_meas k k' hk_r0 hk'_r0).comp (measurable_snd.prodMk
            ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)))
        exact ((((hφ_meas.comp (measurable_snd.comp measurable_snd)).mul hK1).mul hK2).mul hνJ).div
          ((Complex.continuous_ofReal.measurable.comp (measurable_fst.comp measurable_snd)).sub measurable_const)
      have hptS : ∀ (uv : ℝ × ℝ) (q : ℝ × Vec2), q ∈ S_B →
          ‖φ q.2 * lszKernelK z (comegaPlus m q.2 k) (comegaMinus m q.2 k) (s - uv.1) *
            lszKernelK z (comegaPlus m q.2 k') (comegaMinus m q.2 k') (s' - uv.2) *
            ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z)‖ ≤
          (M_φ * M_K * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / cz) * ‖ν_J q uv.1 uv.2 k k'‖ := by
        intro uv q hq
        rw [norm_div, norm_mul]
        have h1 := hφKK_bd q.2 uv.1 uv.2
        have hnn : 0 ≤ M_φ * M_K * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * ‖ν_J q uv.1 uv.2 k k'‖ :=
          mul_nonneg (mul_nonneg (mul_nonneg hMφ hMK_pos.le) (Real.exp_pos _).le) (norm_nonneg _)
        have h2 := div_le_div₀ hnn (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hcz_pos (hcz q hq)
        linarith [show M_φ * M_K * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * ‖ν_J q uv.1 uv.2 k k'‖ / cz =
          (M_φ * M_K * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / cz) * ‖ν_J q uv.1 uv.2 k k'‖ by ring]
      rw [integrable_prod_iff hmS.aestronglyMeasurable]
      constructor
      · refine Eventually.of_forall fun uv => ?_
        refine ((hν_int k k' hk_r0 hk'_r0 uv.1 uv.2).norm.const_mul
          (M_φ * M_K * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / cz)).mono'
          (hmS.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hSB_meas] with q hq; exact hptS uv q hq
      · refine (hint_exp.const_mul (M_φ * M_K * C_J / cz)).mono'
          hmS.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
          (Eventually.of_forall fun uv => ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hintq : IntegrableOn (fun q : ℝ × Vec2 =>
            ‖φ q.2 * lszKernelK z (comegaPlus m q.2 k) (comegaMinus m q.2 k) (s - uv.1) *
              lszKernelK z (comegaPlus m q.2 k') (comegaMinus m q.2 k') (s' - uv.2) *
              ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z)‖) S_B μ_S := by
          refine ((hν_int k k' hk_r0 hk'_r0 uv.1 uv.2).norm.const_mul
            (M_φ * M_K * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / cz)).mono'
            (hmS.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem hSB_meas] with q hq
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hptS uv q hq
        calc _ ≤ ∫ q in S_B, (M_φ * M_K * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / cz) *
                ‖ν_J q uv.1 uv.2 k k'‖ ∂μ_S :=
              setIntegral_mono_on hintq ((hν_int k k' hk_r0 hk'_r0 uv.1 uv.2).norm.const_mul _)
                hSB_meas (hptS uv)
          _ = (M_φ * M_K * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / cz) *
                ∫ q in S_B, ‖ν_J q uv.1 uv.2 k k'‖ ∂μ_S := integral_const_mul _ _
          _ ≤ (M_φ * M_K * Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) / cz) *
                (C_J * Real.exp (-c_J * (|uv.1| + |uv.2|))) :=
              mul_le_mul_of_nonneg_left (hν_tv k k' hk_r0 hk'_r0 uv.1 uv.2)
                (div_nonneg (mul_nonneg (mul_nonneg hMφ hMK_pos.le) (Real.exp_pos _).le) hcz_pos.le)
          _ = M_φ * M_K * C_J / cz * Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by
              have hex : Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * Real.exp (-c_J * (|uv.1| + |uv.2|)) =
                  Real.exp (-(c_J / 2) * (|uv.1| + |uv.2|)) := by rw [← Real.exp_add]; congr 1; ring
              calc _ = (M_φ * M_K * C_J / cz) *
                      (Real.exp ((c_J / 2) * (|uv.1| + |uv.2|)) * Real.exp (-c_J * (|uv.1| + |uv.2|))) := by ring
                _ = _ := by rw [hex]
    exact ⟨hψ_meas, hψ_bd, hψ_supp, hR_joint, hS_joint,
      sec6_lszDoubleFTest_eq_ATest_algebraic m B s s' μ_R μ_S R_J ν_J z φ k k' havoid⟩
  · -- Part (2): forward clearing into holomorphic + Cauchy representation
    intro k k' hk hk' φ M_φ hMφ hφ_meas hφ_bd hφ_supp
    have hk_rk0 : cnorm2 k < r_k0 := lt_of_lt_of_le hk hrk_rk0
    have hk'_rk0 : cnorm2 k' < r_k0 := lt_of_lt_of_le hk' hrk_rk0
    have hφ_supp0 : ∀ P : Vec2, ¬ norm2 P < r_k0 → φ P = 0 :=
      fun P hP => hφ_supp P (fun h => hP (lt_of_lt_of_le h hrk_rk0))
    obtain ⟨h, ρ_spec, hh_diff, hρ_int, heq_cauchy⟩ :=
      hcauchy k k' hk_rk0 hk'_rk0 φ M_φ hMφ hφ_meas hφ_bd hφ_supp0
    refine ⟨h, ρ_spec, hh_diff.mono (ball_subset_ball hr'_r'0), hρ_int, fun z hz havoid => ?_⟩
    have hz0 : z ∈ slitDisk (2 * m) r'0 := ⟨ball_subset_ball hr'_r'0 hz.1, hz.2⟩
    constructor
    · have hpt_fwd : ∀ (P : Vec2) (u v : ℝ),
          ((comegaPlus m P k + comegaMinus m P k - z) *
            (comegaPlus m P k' + comegaMinus m P k' - z) * φ P) *
            lszKernelK z (comegaPlus m P k) (comegaMinus m P k) (s - u) *
            lszKernelK z (comegaPlus m P k') (comegaMinus m P k') (s' - v) =
          φ P * lszKernelL z (comegaPlus m P k) (comegaMinus m P k) (s - u) *
            lszKernelL z (comegaPlus m P k') (comegaMinus m P k') (s' - v) := by
        intro P u v
        by_cases hφ0 : φ P = 0
        · simp [hφ0]
        · obtain ⟨h1, h2⟩ := havoid P hφ0
          have hm1 := sec6_lszKernelK_mul_eq_L z (comegaPlus m P k) (comegaMinus m P k) (s - u) h1
          have hm2 := sec6_lszKernelK_mul_eq_L z (comegaPlus m P k') (comegaMinus m P k') (s' - v) h2
          calc ((comegaPlus m P k + comegaMinus m P k - z) *
                (comegaPlus m P k' + comegaMinus m P k' - z) * φ P) *
                lszKernelK z (comegaPlus m P k) (comegaMinus m P k) (s - u) *
                lszKernelK z (comegaPlus m P k') (comegaMinus m P k') (s' - v)
              = φ P * ((comegaPlus m P k + comegaMinus m P k - z) *
                  lszKernelK z (comegaPlus m P k) (comegaMinus m P k) (s - u)) *
                ((comegaPlus m P k' + comegaMinus m P k' - z) *
                  lszKernelK z (comegaPlus m P k') (comegaMinus m P k') (s' - v)) := by ring
            _ = _ := by rw [hm1, hm2]
      unfold lszDoubleFTest lszDoubleATest
      congr 1
      · refine integral_congr_ae (Eventually.of_forall fun uv =>
          integral_congr_ae (Eventually.of_forall fun P => ?_))
        dsimp only; rw [hpt_fwd P uv.1 uv.2]
      · refine integral_congr_ae (Eventually.of_forall fun uv =>
          setIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ) (fun q _ => ?_))
        dsimp only; rw [hpt_fwd q.2 uv.1 uv.2]
    · exact heq_cauchy z hz0

/-- Corollary 1 (**Real spatial momenta**, Lemma 6.1 as stated):
For real spatial momenta `k_r, k'_r : Vec2` with `norm2 k_r < r_k`, `norm2 k'_r < r_k`, and ANY
bounded measurable test `φ` supported in `ball2 r_k`, pole separation on `slitDisk (2m) r'` is
**automatic** (no strict support margin needed), giving genuine joint absolute integrability of
both `R_J` and `ν_J` integrals and exact cleared inversion `lszDoubleFTest = lszDoubleATest ψ`. -/
theorem sec6_lszDoubleFTest_real_momenta_inversion
    (m B r₀ C_J c_J s s' : ℝ)
    (hm : 0 < m) (hB_gt : 2 * m < B) (hr₀ : 0 < r₀) (hCJ : 0 < C_J) (hcJ : 0 < c_J)
    (μ_R : Measure Vec2) [IsFiniteMeasure μ_R]
    (μ_S : Measure (ℝ × Vec2)) [IsFiniteMeasure μ_S]
    (R_J : ℂ → Vec2 → ℝ → ℝ → CVec2 → CVec2 → ℂ)
    (ν_J : (ℝ × Vec2) → ℝ → ℝ → CVec2 → CVec2 → ℂ)
    (hR_holo : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ (P : Vec2) (u v : ℝ), DifferentiableOn ℂ (fun z => R_J z P u v k k') (ball (2 * m : ℂ) r₀))
    (hR_meas : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      Measurable (fun q : ℂ × Vec2 × ℝ × ℝ => R_J q.1 q.2.1 q.2.2.1 q.2.2.2 k k'))
    (hR_tv : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ z ∈ ball (2 * m : ℂ) r₀, ∀ u v : ℝ,
        ∫ P : Vec2, ‖R_J z P u v k k'‖ ∂μ_R ≤ C_J * Real.exp (-c_J * (|u| + |v|)))
    (hR_int : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ z ∈ ball (2 * m : ℂ) r₀, ∀ u v : ℝ, Integrable (fun P : Vec2 => R_J z P u v k k') μ_R)
    (hν_meas : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      Measurable (fun q : (ℝ × Vec2) × ℝ × ℝ => ν_J q.1 q.2.1 q.2.2 k k'))
    (hν_tv : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ u v : ℝ,
        ∫ q in Icc (2 * m) B ×ˢ (univ : Set Vec2), ‖ν_J q u v k k'‖ ∂μ_S ≤
          C_J * Real.exp (-c_J * (|u| + |v|)))
    (hν_int : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ u v : ℝ, IntegrableOn (fun q : ℝ × Vec2 => ν_J q u v k k')
        (Icc (2 * m) B ×ˢ (univ : Set Vec2)) μ_S) :
    ∃ (r_k r' : ℝ), 0 < r_k ∧ r_k ≤ r₀ ∧ 0 < r' ∧ r' ≤ r₀ ∧
      ∀ (k_r k'_r : Vec2), norm2 k_r < r_k → norm2 k'_r < r_k →
      ∀ (z : ℂ), z ∈ slitDisk (2 * m) r' →
      ∀ (φ : Vec2 → ℂ) (M_φ : ℝ), 0 ≤ M_φ → Measurable φ →
        (∀ P : Vec2, ‖φ P‖ ≤ M_φ) → (∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0) →
        let k := ofRealVec2 k_r
        let k' := ofRealVec2 k'_r
        Integrable (fun t : (ℝ × ℝ) × Vec2 =>
          φ t.2 * lszKernelK z (comegaPlus m t.2 k) (comegaMinus m t.2 k) (s - t.1.1) *
            lszKernelK z (comegaPlus m t.2 k') (comegaMinus m t.2 k') (s' - t.1.2) *
            R_J z t.2 t.1.1 t.1.2 k k')
          (volume.prod μ_R) ∧
        Integrable (fun t : (ℝ × ℝ) × (ℝ × Vec2) =>
          φ t.2.2 * lszKernelK z (comegaPlus m t.2.2 k) (comegaMinus m t.2.2 k) (s - t.1.1) *
            lszKernelK z (comegaPlus m t.2.2 k') (comegaMinus m t.2.2 k') (s' - t.1.2) *
            ν_J t.2 t.1.1 t.1.2 k k' / ((t.2.1 : ℂ) - z))
          (volume.prod (μ_S.restrict (Icc (2 * m) B ×ˢ (univ : Set Vec2)))) ∧
        lszDoubleFTest m B s s' μ_R μ_S R_J ν_J z φ k k' =
          lszDoubleATest m B s s' μ_R μ_S R_J ν_J z
            (fun P => φ P / ((comegaPlus m P k + comegaMinus m P k - z) *
              (comegaPlus m P k' + comegaMinus m P k' - z))) k k' := by
  obtain ⟨r_k, r', _, hrk_pos, hrk_r0, _, hr'_pos, hr'_r0, _, _, hmain, _⟩ :=
    sec6_lszDoubleFTest_integrable_and_eq_ATest m B r₀ C_J c_J s s' hm hB_gt hr₀ hCJ hcJ
      μ_R μ_S R_J ν_J hR_holo hR_meas hR_tv hR_int hν_meas hν_tv hν_int
  refine ⟨r_k, r', hrk_pos, hrk_r0, hr'_pos, hr'_r0,
    fun k_r k'_r hkr hk'r z hz φ M_φ hMφ hφ_meas hφ_bd hφ_supp => ?_⟩
  have hcnorm : ∀ v : Vec2, cnorm2 (ofRealVec2 v) = norm2 v := by
    intro v; unfold cnorm2 ofRealVec2 norm2 normSq2 dot2
    simp [Complex.normSq_ofReal]
  have hk : cnorm2 (ofRealVec2 k_r) < r_k := by rwa [hcnorm]
  have hk' : cnorm2 (ofRealVec2 k'_r) < r_k := by rwa [hcnorm]
  have hz_off : z.im ≠ 0 ∨ z.re < 2 * m := by
    by_cases him : z.im ≠ 0
    · exact Or.inl him
    · push Not at him; refine Or.inr ?_; by_contra hge; push Not at hge; exact hz.2 ⟨him, hge⟩
  obtain ⟨ρ₁, hρ₁, hsep1⟩ := sec6_real_momenta_slitDisk_pole_separation m hm z hz_off k_r
  obtain ⟨ρ₂, hρ₂, hsep2⟩ := sec6_real_momenta_slitDisk_pole_separation m hm z hz_off k'_r
  have hres := hmain (ofRealVec2 k_r) (ofRealVec2 k'_r) hk hk' z hz φ M_φ (min ρ₁ ρ₂)
    hMφ (lt_min hρ₁ hρ₂) hφ_meas hφ_bd hφ_supp
    (fun P _ => ⟨le_trans (min_le_left _ _) (hsep1 P), le_trans (min_le_right _ _) (hsep2 P)⟩)
  exact ⟨hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2⟩

/-- Corollary 2 (**Complex spatial momenta with strict closed-ball support margin**):
For complex momenta `k, k'` with `cnorm2 k < r_k`, `cnorm2 k' < r_k`, any closed ball
`{P | norm2 P ≤ r_in}` strictly inside `ball2 r_k` (`r_in < r_k`), and any `z ∈ slitDisk (2m) r'`
avoiding `Ω(P, k)` and `Ω(P, k')` on `{P | norm2 P ≤ r_in}`, the uniform separation `ρ > 0`
is deduced automatically from compactness, avoiding open-ball boundary-pole divergence, and
yielding genuine joint absolute integrability plus cleared inversion. -/
theorem sec6_lszDoubleFTest_compact_support_inversion
    (m B r₀ C_J c_J s s' : ℝ)
    (hm : 0 < m) (hB_gt : 2 * m < B) (hr₀ : 0 < r₀) (hCJ : 0 < C_J) (hcJ : 0 < c_J)
    (μ_R : Measure Vec2) [IsFiniteMeasure μ_R]
    (μ_S : Measure (ℝ × Vec2)) [IsFiniteMeasure μ_S]
    (R_J : ℂ → Vec2 → ℝ → ℝ → CVec2 → CVec2 → ℂ)
    (ν_J : (ℝ × Vec2) → ℝ → ℝ → CVec2 → CVec2 → ℂ)
    (hR_holo : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ (P : Vec2) (u v : ℝ), DifferentiableOn ℂ (fun z => R_J z P u v k k') (ball (2 * m : ℂ) r₀))
    (hR_meas : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      Measurable (fun q : ℂ × Vec2 × ℝ × ℝ => R_J q.1 q.2.1 q.2.2.1 q.2.2.2 k k'))
    (hR_tv : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ z ∈ ball (2 * m : ℂ) r₀, ∀ u v : ℝ,
        ∫ P : Vec2, ‖R_J z P u v k k'‖ ∂μ_R ≤ C_J * Real.exp (-c_J * (|u| + |v|)))
    (hR_int : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ z ∈ ball (2 * m : ℂ) r₀, ∀ u v : ℝ, Integrable (fun P : Vec2 => R_J z P u v k k') μ_R)
    (hν_meas : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      Measurable (fun q : (ℝ × Vec2) × ℝ × ℝ => ν_J q.1 q.2.1 q.2.2 k k'))
    (hν_tv : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ u v : ℝ,
        ∫ q in Icc (2 * m) B ×ˢ (univ : Set Vec2), ‖ν_J q u v k k'‖ ∂μ_S ≤
          C_J * Real.exp (-c_J * (|u| + |v|)))
    (hν_int : ∀ (k k' : CVec2), cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ u v : ℝ, IntegrableOn (fun q : ℝ × Vec2 => ν_J q u v k k')
        (Icc (2 * m) B ×ˢ (univ : Set Vec2)) μ_S) :
    ∃ (r_k r' : ℝ), 0 < r_k ∧ r_k ≤ r₀ ∧ 0 < r' ∧ r' ≤ r₀ ∧
      ∀ (k k' : CVec2), cnorm2 k < r_k → cnorm2 k' < r_k →
      ∀ (r_in : ℝ), r_in < r_k →
      ∀ (z : ℂ), z ∈ slitDisk (2 * m) r' →
      (∀ P : Vec2, norm2 P ≤ r_in →
        z ≠ comegaPlus m P k + comegaMinus m P k ∧ z ≠ comegaPlus m P k' + comegaMinus m P k') →
      ∀ (φ : Vec2 → ℂ) (M_φ : ℝ), 0 ≤ M_φ → Measurable φ →
        (∀ P : Vec2, ‖φ P‖ ≤ M_φ) → (∀ P : Vec2, ¬ norm2 P ≤ r_in → φ P = 0) →
        Integrable (fun t : (ℝ × ℝ) × Vec2 =>
          φ t.2 * lszKernelK z (comegaPlus m t.2 k) (comegaMinus m t.2 k) (s - t.1.1) *
            lszKernelK z (comegaPlus m t.2 k') (comegaMinus m t.2 k') (s' - t.1.2) *
            R_J z t.2 t.1.1 t.1.2 k k')
          (volume.prod μ_R) ∧
        Integrable (fun t : (ℝ × ℝ) × (ℝ × Vec2) =>
          φ t.2.2 * lszKernelK z (comegaPlus m t.2.2 k) (comegaMinus m t.2.2 k) (s - t.1.1) *
            lszKernelK z (comegaPlus m t.2.2 k') (comegaMinus m t.2.2 k') (s' - t.1.2) *
            ν_J t.2 t.1.1 t.1.2 k k' / ((t.2.1 : ℂ) - z))
          (volume.prod (μ_S.restrict (Icc (2 * m) B ×ˢ (univ : Set Vec2)))) ∧
        lszDoubleFTest m B s s' μ_R μ_S R_J ν_J z φ k k' =
          lszDoubleATest m B s s' μ_R μ_S R_J ν_J z
            (fun P => φ P / ((comegaPlus m P k + comegaMinus m P k - z) *
              (comegaPlus m P k' + comegaMinus m P k' - z))) k k' := by
  obtain ⟨r_k, r', _, hrk_pos, hrk_r0, hrk_m2, hr'_pos, hr'_r0, _, _, hmain, _⟩ :=
    sec6_lszDoubleFTest_integrable_and_eq_ATest m B r₀ C_J c_J s s' hm hB_gt hr₀ hCJ hcJ
      μ_R μ_S R_J ν_J hR_holo hR_meas hR_tv hR_int hν_meas hν_tv hν_int
  refine ⟨r_k, r', hrk_pos, hrk_r0, hr'_pos, hr'_r0,
    fun k k' hk hk' r_in hrin z hz hne φ M_φ hMφ hφ_meas hφ_bd hφ_supp => ?_⟩
  obtain ⟨ρ, hρ, hsep⟩ := sec6_closedBall_pole_separation m r_in hm
    (le_trans hrin.le hrk_m2) k k' (le_trans hk.le hrk_m2) (le_trans hk'.le hrk_m2) z hne
  have hφ_supp_open : ∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0 :=
    fun P hP => hφ_supp P (fun hle => hP (lt_of_le_of_lt hle hrin))
  have hsep_supp : ∀ P : Vec2, φ P ≠ 0 →
      ρ ≤ ‖comegaPlus m P k + comegaMinus m P k - z‖ ∧
      ρ ≤ ‖comegaPlus m P k' + comegaMinus m P k' - z‖ := by
    intro P hφ0
    have hP : norm2 P ≤ r_in := by by_contra hnot; exact hφ0 (hφ_supp P hnot)
    exact hsep P hP
  have hres := hmain k k' hk hk' z hz φ M_φ ρ hMφ hρ hφ_meas hφ_bd hφ_supp_open hsep_supp
  exact ⟨hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2⟩

end IsingNontrivialScattering.Proofs
