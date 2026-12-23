-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec3PairCoordsChange
import IsingNontrivialScattering.Proofs.Sec5FixedDisk
import IsingNontrivialScattering.Proofs.Sec6DoubleIntegral
import IsingNontrivialScattering.Proofs.Sec6KernelIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace IsingNontrivialScattering

open MeasureTheory Filter Topology Metric Set

/-! ### Section 6.1 Bridge from Proposition 5.1 (`FixedDiskSystem` → `LSZDoubleSystem`) -/

private lemma imNorm2_le_cnorm2 (k : CVec2) : imNorm2 k ≤ cnorm2 k := by
  unfold imNorm2 cnorm2 norm2 normSq2 dot2
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_apply, Complex.normSq_apply]
  nlinarith [mul_self_nonneg k.1.re, mul_self_nonneg k.2.re]

/-- Every `FixedDiskSystem` together with the Proposition 5.1 scaling-limit inputs `(E, T, SL, PS)`
and `s, s' > 2` yields an `LSZDoubleSystem` via `prop_fixedisk`, so `LSZDoubleSystem.hradius` is
proved, not assumed. -/
theorem lszDoubleSystem_of_fixedDisk (F : FixedDiskSystem)
    (E : FourCurrentLatticeLimit F.fourCurrent) (T : FourCurrentTestedField F.fourCurrent)
    (SL : SourceSlabLimit F.fourCurrent.source) (PS : PairSpectralLimit F SL)
    (s s' : ℝ) (hs : 2 < s) (hs' : 2 < s') :
    ∃ S : LSZDoubleSystem, S.fixedDisk = F ∧ S.s = s ∧ S.s' = s' := by
  obtain ⟨r, C, c, hr_pos, hr_le, hC_pos, hc_pos, hrad⟩ := Proofs.prop_fixedisk F E T SL PS
  exact ⟨LSZDoubleSystem.mk F r C c s s' hr_pos hr_le hC_pos hc_pos hs hs' hrad, rfl, rfl, rfl⟩

/-- Derived joint measurability of `S.R_J` from Proposition 5.1 (`S.hradius`). -/
theorem LSZDoubleSystem.hR_meas (S : LSZDoubleSystem) :
    Measurable (fun q : ℂ × Vec2 × ℝ × ℝ × CVec2 × CVec2 =>
      S.R_J q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) :=
  S.hradius.1

/-- Derived joint measurability of `S.ν_J` from Proposition 5.1 (`S.hradius`). -/
theorem LSZDoubleSystem.hν_meas (S : LSZDoubleSystem) :
    Measurable (fun q : (ℝ × Vec2) × ℝ × ℝ × CVec2 × CVec2 =>
      S.ν_J q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  S.hradius.2.1

/-- Derived separate holomorphy of `S.R_J` in `(k, k')` from joint Fréchet holomorphy in `S.hradius`. -/
theorem LSZDoubleSystem.hR_holo_k (S : LSZDoubleSystem) :
    ∀ z ∈ Metric.ball (2 * S.m : ℂ) S.r₀, ∀ (P : Vec2) (u v : ℝ),
      SeparateHolo4 S.r₀ (fun k k' => S.R_J z P u v k k') := by
  intro z hz P u v
  have hjoint := S.hradius.2.2.1 P u v
  have hz' : ‖z - (2 * S.m : ℂ)‖ < S.r₀ := by
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    simpa [LSZDoubleSystem.m] using hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k2 k1' k2'
    have hg : DifferentiableOn ℂ (fun ζ : ℂ => (z, (ζ, k2), (k1', k2')))
        { ζ : ℂ | cnorm2 (ζ, k2) < S.r₀ ∧ cnorm2 (k1', k2') < S.r₀ } := by
      exact (differentiable_const z |>.prodMk
        ((differentiable_id.prodMk (differentiable_const k2)).prodMk (differentiable_const (k1', k2')))).differentiableOn
    exact hjoint.comp hg fun ζ hζ =>
      ⟨hz', lt_of_le_of_lt (imNorm2_le_cnorm2 _) hζ.1, lt_of_le_of_lt (imNorm2_le_cnorm2 _) hζ.2⟩
  · intro k1 k1' k2'
    have hg : DifferentiableOn ℂ (fun ζ : ℂ => (z, (k1, ζ), (k1', k2')))
        { ζ : ℂ | cnorm2 (k1, ζ) < S.r₀ ∧ cnorm2 (k1', k2') < S.r₀ } :=
      (differentiable_const z |>.prodMk
        (((differentiable_const k1).prodMk differentiable_id).prodMk (differentiable_const (k1', k2')))).differentiableOn
    exact hjoint.comp hg fun ζ hζ =>
      ⟨hz', lt_of_le_of_lt (imNorm2_le_cnorm2 _) hζ.1, lt_of_le_of_lt (imNorm2_le_cnorm2 _) hζ.2⟩
  · intro k1 k2 k2'
    have hg : DifferentiableOn ℂ (fun ζ : ℂ => (z, (k1, k2), (ζ, k2')))
        { ζ : ℂ | cnorm2 (k1, k2) < S.r₀ ∧ cnorm2 (ζ, k2') < S.r₀ } :=
      (differentiable_const z |>.prodMk
        ((differentiable_const (k1, k2)).prodMk (differentiable_id.prodMk (differentiable_const k2')))).differentiableOn
    exact hjoint.comp hg fun ζ hζ =>
      ⟨hz', lt_of_le_of_lt (imNorm2_le_cnorm2 _) hζ.1, lt_of_le_of_lt (imNorm2_le_cnorm2 _) hζ.2⟩
  · intro k1 k2 k1'
    have hg : DifferentiableOn ℂ (fun ζ : ℂ => (z, (k1, k2), (k1', ζ)))
        { ζ : ℂ | cnorm2 (k1, k2) < S.r₀ ∧ cnorm2 (k1', ζ) < S.r₀ } :=
      (differentiable_const z |>.prodMk
        ((differentiable_const (k1, k2)).prodMk ((differentiable_const k1').prodMk differentiable_id))).differentiableOn
    exact hjoint.comp hg fun ζ hζ =>
      ⟨hz', lt_of_le_of_lt (imNorm2_le_cnorm2 _) hζ.1, lt_of_le_of_lt (imNorm2_le_cnorm2 _) hζ.2⟩

private lemma differentiableOn_separate_of_joint (f : CVec2 × CVec2 → ℂ) (r : ℝ)
    (hf : DifferentiableOn ℂ f { w : CVec2 × CVec2 | imNorm2 w.1 < r ∧ imNorm2 w.2 < r }) :
    SeparateHolo4 r (fun k k' => f (k, k')) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k2 k1' k2'
    have hg : DifferentiableOn ℂ (fun ζ : ℂ => ((ζ, k2), (k1', k2')))
        { ζ : ℂ | cnorm2 (ζ, k2) < r ∧ cnorm2 (k1', k2') < r } :=
      ((differentiable_id.prodMk (differentiable_const k2)).prodMk (differentiable_const (k1', k2'))).differentiableOn
    exact hf.comp hg fun ζ hζ =>
      ⟨lt_of_le_of_lt (imNorm2_le_cnorm2 _) hζ.1, lt_of_le_of_lt (imNorm2_le_cnorm2 _) hζ.2⟩
  · intro k1 k1' k2'
    have hg : DifferentiableOn ℂ (fun ζ : ℂ => ((k1, ζ), (k1', k2')))
        { ζ : ℂ | cnorm2 (k1, ζ) < r ∧ cnorm2 (k1', k2') < r } :=
      (((differentiable_const k1).prodMk differentiable_id).prodMk (differentiable_const (k1', k2'))).differentiableOn
    exact hf.comp hg fun ζ hζ =>
      ⟨lt_of_le_of_lt (imNorm2_le_cnorm2 _) hζ.1, lt_of_le_of_lt (imNorm2_le_cnorm2 _) hζ.2⟩
  · intro k1 k2 k2'
    have hg : DifferentiableOn ℂ (fun ζ : ℂ => ((k1, k2), (ζ, k2')))
        { ζ : ℂ | cnorm2 (k1, k2) < r ∧ cnorm2 (ζ, k2') < r } :=
      ((differentiable_const (k1, k2)).prodMk (differentiable_id.prodMk (differentiable_const k2'))).differentiableOn
    exact hf.comp hg fun ζ hζ =>
      ⟨lt_of_le_of_lt (imNorm2_le_cnorm2 _) hζ.1, lt_of_le_of_lt (imNorm2_le_cnorm2 _) hζ.2⟩
  · intro k1 k2 k1'
    have hg : DifferentiableOn ℂ (fun ζ : ℂ => ((k1, k2), (k1', ζ)))
        { ζ : ℂ | cnorm2 (k1, k2) < r ∧ cnorm2 (k1', ζ) < r } :=
      ((differentiable_const (k1, k2)).prodMk ((differentiable_const k1').prodMk differentiable_id)).differentiableOn
    exact hf.comp hg fun ζ hζ =>
      ⟨lt_of_le_of_lt (imNorm2_le_cnorm2 _) hζ.1, lt_of_le_of_lt (imNorm2_le_cnorm2 _) hζ.2⟩

/-- Derived separate holomorphy of `S.ν_J` in `(k, k')` from joint Fréchet holomorphy in `S.hradius`. -/
theorem LSZDoubleSystem.hν_holo_k (S : LSZDoubleSystem) :
    ∀ (q : ℝ × Vec2) (u v : ℝ), SeparateHolo4 S.r₀ (fun k k' => S.ν_J q u v k k') := fun q u v =>
  differentiableOn_separate_of_joint (fun w : CVec2 × CVec2 => S.fixedDisk.nuDens S.r₀ q u v w.1 w.2)
    S.r₀ (S.hradius.2.2.2.1 q u v)

/-- Derived `z`-holomorphy, slice measurability, integrability, and `L¹` decay of `S.R_J`
from Proposition 5.1 (`S.hradius`). -/
theorem LSZDoubleSystem.hR_props (S : LSZDoubleSystem) :
    ∀ k k' : CVec2, cnorm2 k < S.r₀ → cnorm2 k' < S.r₀ →
      (∀ (P : Vec2) (u v : ℝ),
        DifferentiableOn ℂ (fun z => S.R_J z P u v k k') (Metric.ball (2 * S.m : ℂ) S.r₀)) ∧
      Measurable (fun q : ℂ × Vec2 × ℝ × ℝ => S.R_J q.1 q.2.1 q.2.2.1 q.2.2.2 k k') ∧
      (∀ z ∈ Metric.ball (2 * S.m : ℂ) S.r₀, ∀ u v : ℝ,
        Integrable (fun P : Vec2 => S.R_J z P u v k k') S.μ_R ∧
        ∫ P : Vec2, ‖S.R_J z P u v k k'‖ ∂S.μ_R ≤ S.C_J * Real.exp (-S.c_J * (|u| + |v|))) := by
  intro k k' hk hk'
  have hk_im : imNorm2 k < S.r₀ := lt_of_le_of_lt (imNorm2_le_cnorm2 _) hk
  have hk'_im : imNorm2 k' < S.r₀ := lt_of_le_of_lt (imNorm2_le_cnorm2 _) hk'
  refine ⟨?_, ?_, ?_⟩
  · intro P u v
    have hjoint := S.hradius.2.2.1 P u v
    have hg : DifferentiableOn ℂ (fun z : ℂ => (z, k, k')) (Metric.ball (2 * S.m : ℂ) S.r₀) :=
      (differentiable_id.prodMk (differentiable_const (k, k'))).differentiableOn
    exact hjoint.comp hg fun z hz => by
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      exact ⟨by simpa [LSZDoubleSystem.m] using hz, hk_im, hk'_im⟩
  · exact S.hR_meas.comp
      (show Measurable (fun q : ℂ × Vec2 × ℝ × ℝ => (q.1, q.2.1, q.2.2.1, q.2.2.2, k, k')) by fun_prop)
  · intro z hz u v
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have hz' : ‖z - (2 * S.m : ℂ)‖ < S.r₀ := by simpa [LSZDoubleSystem.m] using hz
    obtain ⟨hR_int, _, hsum⟩ := S.hradius.2.2.2.2.2.1 z u v k k' hz' hk_im hk'_im
    unfold LSZDoubleSystem.R_J
    have hS_nn : 0 ≤ ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
        ‖S.fixedDisk.nuDens S.r₀ q u v k k'‖ ∂S.μ_S :=
      integral_nonneg fun _ => norm_nonneg _
    exact ⟨hR_int, by linarith⟩

/-- Derived slice measurability, integrability, and `L¹` decay of `S.ν_J`
from Proposition 5.1 (`S.hradius`). -/
theorem LSZDoubleSystem.hν_props (S : LSZDoubleSystem) :
    ∀ k k' : CVec2, cnorm2 k < S.r₀ → cnorm2 k' < S.r₀ →
      Measurable (fun q : (ℝ × Vec2) × ℝ × ℝ => S.ν_J q.1 q.2.1 q.2.2 k k') ∧
      (∀ u v : ℝ,
        IntegrableOn (fun q : ℝ × Vec2 => S.ν_J q u v k k')
          (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)) S.μ_S ∧
        ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), ‖S.ν_J q u v k k'‖ ∂S.μ_S ≤
          S.C_J * Real.exp (-S.c_J * (|u| + |v|))) := by
  intro k k' hk hk'
  have hk_im : imNorm2 k < S.r₀ := lt_of_le_of_lt (imNorm2_le_cnorm2 _) hk
  have hk'_im : imNorm2 k' < S.r₀ := lt_of_le_of_lt (imNorm2_le_cnorm2 _) hk'
  refine ⟨?_, ?_⟩
  · exact S.hν_meas.comp
      (show Measurable (fun q : (ℝ × Vec2) × ℝ × ℝ => (q.1, q.2.1, q.2.2, k, k')) by fun_prop)
  · intro u v
    have hz0 : ‖((2 * S.m : ℝ) : ℂ) - (2 * S.m : ℂ)‖ < S.r₀ := by
      simp [S.hr₀]
    obtain ⟨_, hS_int, hsum⟩ := S.hradius.2.2.2.2.2.1 ((2 * S.m : ℝ) : ℂ) u v k k' hz0 hk_im hk'_im
    unfold LSZDoubleSystem.ν_J
    have hR_nn : 0 ≤ ∫ P : Vec2, ‖S.fixedDisk.RDens S.r₀ ((2 * S.m : ℝ) : ℂ) P u v k k'‖ ∂S.μ_R :=
      integral_nonneg fun _ => norm_nonneg _
    exact ⟨hS_int, by linarith⟩

/-- Derived subthreshold `L¹(ball2 rP)` bound on `S.JDens` from Proposition 5.1 (`S.hradius`)
by testing the left-half-plane Cauchy identity with the measurable phase of `JVal`. -/
theorem LSZDoubleSystem.hJ_L1_bound (S : LSZDoubleSystem)
    (z : ℝ) (hz2m : z < 2 * S.m) (hz_r0 : 2 * S.m - z < S.r₀)
    (k k' : CVec2) (hk : cnorm2 k < S.r₀) (hk' : cnorm2 k' < S.r₀)
    (u v : ℝ) :
    IntegrableOn (fun P : Vec2 => S.JDens (z : ℂ) P u v k k') (ball2 S.fixedDisk.rP) volume ∧
    (∫ P in ball2 S.fixedDisk.rP, ‖S.JDens (z : ℂ) P u v k k'‖) ≤
      (1 + (2 * S.m - z)⁻¹) * S.C_J * Real.exp (-S.c_J * (|u| + |v|)) := by
  have hk_im : imNorm2 k < S.r₀ := lt_of_le_of_lt (imNorm2_le_cnorm2 _) hk
  have hk'_im : imNorm2 k' < S.r₀ := lt_of_le_of_lt (imNorm2_le_cnorm2 _) hk'
  have hz_ball : ‖(z : ℂ) - (2 * S.m : ℂ)‖ < S.r₀ := by
    have hsub : (z : ℂ) - (2 * S.m : ℂ) = ((z - 2 * S.m : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hz_re : (z : ℂ).re < 2 * S.m := by simpa using hz2m
  obtain ⟨hc_prod_int, hid⟩ := S.hradius.2.2.2.2.2.2 (z : ℂ) u v k k' hz_ball hz_re hk_im hk'_im
  have hJ_int : IntegrableOn (fun P : Vec2 => S.JDens (z : ℂ) P u v k k') (ball2 S.fixedDisk.rP) volume :=
    hc_prod_int.integral_prod_left
  refine ⟨hJ_int, ?_⟩
  have hJ_meas : Measurable (fun P : Vec2 => S.JDens (z : ℂ) P u v k k') := by
    unfold LSZDoubleSystem.JDens FixedDiskSystem.JVal
    have hph : Measurable (fun x : Vec2 × (ℝ × Vec2 × Vec2) =>
        Complex.exp ((z : ℂ) * (x.2.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 x.2.2.1) -
          Complex.I * cdot2 k' (ofRealVec2 x.2.2.2))) := by
      unfold cdot2 ofRealVec2; fun_prop
    have hc_m : Measurable (fun x : Vec2 × (ℝ × Vec2 × Vec2) => S.fixedDisk.c_T x.2.1 x.1 u x.2.2.1 v x.2.2.2) :=
      (Proofs.fixedDiskCT_measurable S.fourCurrent).comp
        (show Measurable (fun x : Vec2 × (ℝ × Vec2 × Vec2) => (x.2.1, x.1, u, x.2.2.1, v, x.2.2.2)) by fun_prop)
    exact (hph.mul hc_m).stronglyMeasurable.integral_prod_right'.measurable
  let φ : Vec2 → ℂ := fun P =>
    if norm2 P < S.fixedDisk.rP then
      if S.JDens (z : ℂ) P u v k k' = 0 then 0
      else starRingEnd ℂ (S.JDens (z : ℂ) P u v k k') / ((‖S.JDens (z : ℂ) P u v k k'‖ : ℝ) : ℂ)
    else 0
  have hball_meas : MeasurableSet (ball2 S.fixedDisk.rP) :=
    (isOpen_lt (by unfold norm2 normSq2 dot2; fun_prop) continuous_const).measurableSet
  have hφ_meas : Measurable φ :=
    Measurable.ite hball_meas
      (Measurable.ite (hJ_meas (measurableSet_singleton 0)) measurable_const
        ((Complex.continuous_conj.measurable.comp hJ_meas).div
          (Complex.continuous_ofReal.measurable.comp hJ_meas.norm)))
      measurable_const
  have hφ_bd : ∀ P : Vec2, ‖φ P‖ ≤ 1 := fun P => by
    dsimp only [φ]
    split_ifs with h1 h2
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h2)]
    · simp
  have hφ_supp : ∀ P : Vec2, ¬ norm2 P < S.fixedDisk.rP → φ P = 0 := fun P hP => by simp [φ, hP]
  have heq := hid φ hφ_meas ⟨1, hφ_bd⟩ hφ_supp
  have hLHS : (∫ P in ball2 S.fixedDisk.rP, φ P * S.JDens (z : ℂ) P u v k k') =
      Complex.ofReal (∫ P in ball2 S.fixedDisk.rP, ‖S.JDens (z : ℂ) P u v k k'‖) := by
    have hcomm : Complex.ofReal (∫ P in ball2 S.fixedDisk.rP, ‖S.JDens (z : ℂ) P u v k k'‖) =
        ∫ P in ball2 S.fixedDisk.rP, Complex.ofReal ‖S.JDens (z : ℂ) P u v k k'‖ :=
      (Complex.ofRealCLM.integral_comp_comm hJ_int.norm).symm
    rw [hcomm]
    refine setIntegral_congr_fun hball_meas fun P hP => ?_
    dsimp only [φ]
    rw [ite_eq_left (show norm2 P < S.fixedDisk.rP from hP)]
    by_cases hc0 : S.JDens (z : ℂ) P u v k k' = 0
    · simp [hc0]
    · rw [ite_eq_right hc0]
      have hne : ((‖S.JDens (z : ℂ) P u v k k'‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0)
      have hmul : starRingEnd ℂ (S.JDens (z : ℂ) P u v k k') * S.JDens (z : ℂ) P u v k k' =
          ((‖S.JDens (z : ℂ) P u v k k'‖ : ℝ) : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [div_mul_eq_mul_div, hmul, sq, mul_div_cancel_right₀ _ hne]
  have hnorm_lhs : ‖∫ P in ball2 S.fixedDisk.rP, φ P * S.JDens (z : ℂ) P u v k k'‖ =
      ∫ P in ball2 S.fixedDisk.rP, ‖S.JDens (z : ℂ) P u v k k'‖ := by
    rw [hLHS, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  obtain ⟨hR_int, hS_int, hsum⟩ := S.hradius.2.2.2.2.2.1 (z : ℂ) u v k k' hz_ball hk_im hk'_im
  have hnorm_R : ‖∫ P : Vec2, φ P * S.R_J (z : ℂ) P u v k k' ∂S.μ_R‖ ≤
      ∫ P : Vec2, ‖S.R_J (z : ℂ) P u v k k'‖ ∂S.μ_R := by
    calc _ ≤ ∫ P : Vec2, ‖φ P * S.R_J (z : ℂ) P u v k k'‖ ∂S.μ_R := norm_integral_le_integral_norm _
      _ ≤ ∫ P : Vec2, ‖S.R_J (z : ℂ) P u v k k'‖ ∂S.μ_R := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hR_int.norm
          (Eventually.of_forall fun P => ?_)
        dsimp only; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hφ_bd P)
  have hgap : 0 < 2 * S.m - z := by linarith
  have hnorm_S : ‖∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
        φ q.2 * S.ν_J q u v k k' / ((q.1 : ℂ) - (z : ℂ)) ∂S.μ_S‖ ≤
      (2 * S.m - z)⁻¹ *
        ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), ‖S.ν_J q u v k k'‖ ∂S.μ_S := by
    calc _ ≤ ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
            ‖φ q.2 * S.ν_J q u v k k' / ((q.1 : ℂ) - (z : ℂ))‖ ∂S.μ_S := norm_integral_le_integral_norm _
      _ ≤ ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
            (2 * S.m - z)⁻¹ * ‖S.ν_J q u v k k'‖ ∂S.μ_S := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hS_int.norm.const_mul _) ?_
          filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq
          rw [norm_div, norm_mul, div_eq_inv_mul]
          have hden : 2 * S.m - z ≤ ‖(q.1 : ℂ) - (z : ℂ)‖ := by
            have hsub : (q.1 : ℂ) - (z : ℂ) = ((q.1 - z : ℝ) : ℂ) := by push_cast; ring
            rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith [hq.1.1])]
            linarith [hq.1.1]
          have hinv : ‖(q.1 : ℂ) - (z : ℂ)‖⁻¹ ≤ (2 * S.m - z)⁻¹ := inv_anti₀ hgap hden
          have h1 : ‖φ q.2‖ * ‖S.ν_J q u v k k'‖ ≤ ‖S.ν_J q u v k k'‖ :=
            mul_le_of_le_one_left (norm_nonneg _) (hφ_bd q.2)
          exact mul_le_mul hinv h1 (by positivity) (by positivity)
      _ = _ := integral_const_mul _ _
  have hR_nn : 0 ≤ ∫ P : Vec2, ‖S.R_J (z : ℂ) P u v k k'‖ ∂S.μ_R := integral_nonneg fun _ => norm_nonneg _
  have hS_nn : 0 ≤ ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), ‖S.ν_J q u v k k'‖ ∂S.μ_S :=
    integral_nonneg fun _ => norm_nonneg _
  have hsum' : (∫ P : Vec2, ‖S.R_J (z : ℂ) P u v k k'‖ ∂S.μ_R) +
      (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), ‖S.ν_J q u v k k'‖ ∂S.μ_S) ≤
      S.C_J * Real.exp (-S.c_J * (|u| + |v|)) := hsum
  have hR_le : (∫ P : Vec2, ‖S.R_J (z : ℂ) P u v k k'‖ ∂S.μ_R) ≤ S.C_J * Real.exp (-S.c_J * (|u| + |v|)) := by
    linarith
  have hS_le : (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), ‖S.ν_J q u v k k'‖ ∂S.μ_S) ≤
      S.C_J * Real.exp (-S.c_J * (|u| + |v|)) := by linarith
  calc ∫ P in ball2 S.fixedDisk.rP, ‖S.JDens (z : ℂ) P u v k k'‖
      = ‖∫ P in ball2 S.fixedDisk.rP, φ P * S.JDens (z : ℂ) P u v k k'‖ := hnorm_lhs.symm
    _ ≤ ‖∫ P : Vec2, φ P * S.R_J (z : ℂ) P u v k k' ∂S.μ_R‖ +
        ‖∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
          φ q.2 * S.ν_J q u v k k' / ((q.1 : ℂ) - (z : ℂ)) ∂S.μ_S‖ := by
        change ‖∫ P in ball2 S.fixedDisk.rP, φ P * S.fixedDisk.JVal (z : ℂ) P u k v k'‖ ≤ _
        rw [heq]; exact norm_add_le _ _
    _ ≤ (∫ P : Vec2, ‖S.R_J (z : ℂ) P u v k k'‖ ∂S.μ_R) +
        (2 * S.m - z)⁻¹ *
          (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), ‖S.ν_J q u v k k'‖ ∂S.μ_S) :=
        add_le_add hnorm_R hnorm_S
    _ ≤ S.C_J * Real.exp (-S.c_J * (|u| + |v|)) +
        (2 * S.m - z)⁻¹ * (S.C_J * Real.exp (-S.c_J * (|u| + |v|))) :=
        add_le_add hR_le (mul_le_mul_of_nonneg_left hS_le (by positivity))
    _ = (1 + (2 * S.m - z)⁻¹) * S.C_J * Real.exp (-S.c_J * (|u| + |v|)) := by ring

private lemma lsz_integrable_kernel_decay {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Integrable (fun u : ℝ => (1 + |s - u|) * Real.exp ((c / 4) * |s - u|) * Real.exp (-c * |u|)) volume := by
  have h1 : Integrable (fun u : ℝ => Real.exp (-(c / 2) * |u|)) volume := by
    have hIoi : IntegrableOn (fun u : ℝ => Real.exp (-(c / 2) * |u|)) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (show -(c / 2) < 0 by linarith) 0).congr_fun
        (fun u hu => by dsimp only; rw [abs_of_pos hu]) measurableSet_Ioi
    have hIio : IntegrableOn (fun u : ℝ => Real.exp (-(c / 2) * |u|)) (Iio (0 : ℝ)) := by
      have hneg := hIoi.comp_neg
      rw [show -Ioi (0 : ℝ) = Iio (0 : ℝ) by ext x; simp] at hneg
      exact hneg.congr_fun (fun u _ => by simp [abs_neg]) measurableSet_Iio
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact (hIio.congr_set_ae Iio_ae_eq_Iic.symm).union hIoi
  let K : ℝ := max 1 (4 / c) * Real.exp ((c / 2) * |s|)
  refine (h1.const_mul K).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (by positivity)]
  have htri : |s - u| ≤ |s| + |u| := by
    have := abs_sub s u; linarith [abs_nonneg s, abs_nonneg u]
  have habs_lin : 1 + |s - u| ≤ max 1 (4 / c) * Real.exp ((c / 4) * |s - u|) := by
    have hM1 : 1 ≤ max 1 (4 / c) := le_max_left _ _
    have hM2 : 4 / c ≤ max 1 (4 / c) := le_max_right _ _
    have hlin : 1 + |s - u| ≤ max 1 (4 / c) * (1 + (c / 4) * |s - u|) := by
      have h2 : (4 / c) * ((c / 4) * |s - u|) = |s - u| := by field_simp [ne_of_gt hc]
      have h3 : |s - u| ≤ max 1 (4 / c) * ((c / 4) * |s - u|) := by
        calc |s - u| = (4 / c) * ((c / 4) * |s - u|) := h2.symm
          _ ≤ max 1 (4 / c) * ((c / 4) * |s - u|) := mul_le_mul_of_nonneg_right hM2 (by positivity)
      linarith
    exact hlin.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((c / 4) * |s - u|)]) (by positivity))
  calc (1 + |s - u|) * Real.exp ((c / 4) * |s - u|) * Real.exp (-c * |u|)
      ≤ (max 1 (4 / c) * Real.exp ((c / 4) * |s - u|)) * Real.exp ((c / 4) * |s - u|) * Real.exp (-c * |u|) := by gcongr
    _ = max 1 (4 / c) * Real.exp ((c / 2) * |s - u| - c * |u|) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ ≤ max 1 (4 / c) * Real.exp ((c / 2) * |s| + (-(c / 2) * |u|)) := by
        gcongr; nlinarith [htri]
    _ = K * Real.exp (-(c / 2) * |u|) := by rw [Real.exp_add]; dsimp [K]; ring

/-- Derived subthreshold double-kernel tested identity (`hJ_sub_same`) on a common smaller radius
`r₁ ≤ S.r₀`, proved directly from Proposition 5.1 (`S.hradius`) + `lszKernelL` exponential bound. -/
theorem LSZDoubleSystem.hJ_sub_same (S : LSZDoubleSystem) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ S.r₀ ∧
      ∀ (z : ℝ) (k k' : CVec2), 0 < z → z < 2 * S.m → 2 * S.m - z < r₁ →
        cnorm2 k < r₁ → cnorm2 k' < r₁ →
        ∀ (φ : Vec2 → ℂ), Measurable φ → (∃ M : ℝ, ∀ P : Vec2, ‖φ P‖ ≤ M) →
          (∀ P : Vec2, ¬ norm2 P < r₁ → φ P = 0) →
          S.ATest (z : ℂ) φ k k' = ∫ P : Vec2, φ P * S.ADensity (z : ℂ) P k k' := by
  obtain ⟨δ, C_L, hδ_pos, hCL_pos, hker⟩ :=
    Proofs.sec6_lsz_kernel_holo_and_bound.2 S.m (S.c_J / 4) S.hm_pos (by linarith [S.hcJ])
  obtain ⟨r_ω, hrω_pos, hω⟩ := Proofs.sec6_comega_near_rest S.hm_pos hδ_pos
  let r₁ : ℝ := min (min S.r₀ δ) r_ω
  have hr₁_pos : 0 < r₁ := lt_min (lt_min S.hr₀ hδ_pos) hrω_pos
  have hr₁_r0 : r₁ ≤ S.r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₁_δ : r₁ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₁_ω : r₁ ≤ r_ω := min_le_right _ _
  have hr₁_rP : r₁ ≤ S.fixedDisk.rP := hr₁_r0.trans S.hr₀_le
  refine ⟨r₁, hr₁_pos, hr₁_r0, ?_⟩
  intro z k k' _ hz2m hz_r1 hk hk' φ hφ_meas ⟨M_φ, hφ_bd⟩ hφ_supp
  have hMφ_nn : 0 ≤ M_φ := le_trans (norm_nonneg _) (hφ_bd (0, 0))
  have hk_r0 : cnorm2 k < S.r₀ := lt_of_lt_of_le hk hr₁_r0
  have hk'_r0 : cnorm2 k' < S.r₀ := lt_of_lt_of_le hk' hr₁_r0
  have hk_im : imNorm2 k < S.r₀ := lt_of_le_of_lt (imNorm2_le_cnorm2 _) hk_r0
  have hk'_im : imNorm2 k' < S.r₀ := lt_of_le_of_lt (imNorm2_le_cnorm2 _) hk'_r0
  have hz_r0 : 2 * S.m - z < S.r₀ := lt_of_lt_of_le hz_r1 hr₁_r0
  have hz_norm : ‖(z : ℂ) - (2 * S.m : ℂ)‖ < δ := by
    have hsub : (z : ℂ) - (2 * S.m : ℂ) = ((z - 2 * S.m : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hz_ball : ‖(z : ℂ) - (2 * S.m : ℂ)‖ < S.r₀ := by
    have hsub : (z : ℂ) - (2 * S.m : ℂ) = ((z - 2 * S.m : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hz_re : (z : ℂ).re < 2 * S.m := by simpa using hz2m
  have hgap : 0 < 2 * S.m - z := by linarith
  -- Kernel domination for `P ∈ ball2 r₁`
  let L_P : Vec2 → ℝ → ℝ → ℂ := fun P u v =>
    lszKernelL (z : ℂ) (comegaPlus S.m P k) (comegaMinus S.m P k) (S.s - u) *
    lszKernelL (z : ℂ) (comegaPlus S.m P k') (comegaMinus S.m P k') (S.s' - v)
  let B_uv : ℝ × ℝ → ℝ := fun uv =>
    M_φ * (C_L * (1 + |S.s - uv.1|) * Real.exp ((S.c_J / 4) * |S.s - uv.1|)) *
      (C_L * (1 + |S.s' - uv.2|) * Real.exp ((S.c_J / 4) * |S.s' - uv.2|))
  have hφL_bd : ∀ (P : Vec2) (uv : ℝ × ℝ), ‖φ P * L_P P uv.1 uv.2‖ ≤ B_uv uv := by
    intro P uv
    by_cases hP : norm2 P < r₁
    · have hω1 := hω P k (lt_of_lt_of_le hP hr₁_ω) (lt_of_lt_of_le hk hr₁_ω)
      have hω2 := hω P k' (lt_of_lt_of_le hP hr₁_ω) (lt_of_lt_of_le hk' hr₁_ω)
      have hL1 := hker (z : ℂ) (comegaPlus S.m P k) (comegaMinus S.m P k) (S.s - uv.1)
        hz_norm hω1.1 hω1.2.1
      have hL2 := hker (z : ℂ) (comegaPlus S.m P k') (comegaMinus S.m P k') (S.s' - uv.2)
        hz_norm hω2.1 hω2.2.1
      dsimp only [L_P, B_uv]
      rw [norm_mul, norm_mul]
      calc ‖φ P‖ * (‖lszKernelL (z : ℂ) (comegaPlus S.m P k) (comegaMinus S.m P k) (S.s - uv.1)‖ *
            ‖lszKernelL (z : ℂ) (comegaPlus S.m P k') (comegaMinus S.m P k') (S.s' - uv.2)‖)
          ≤ M_φ * ((C_L * (1 + |S.s - uv.1|) * Real.exp ((S.c_J / 4) * |S.s - uv.1|)) *
            (C_L * (1 + |S.s' - uv.2|) * Real.exp ((S.c_J / 4) * |S.s' - uv.2|))) :=
            mul_le_mul (hφ_bd P) (mul_le_mul hL1 hL2 (norm_nonneg _) (by positivity)) (by positivity) hMφ_nn
        _ = _ := by ring
    · rw [hφ_supp P hP, zero_mul, norm_zero]
      dsimp only [B_uv]; positivity
  have hB_exp_int : Integrable (fun uv : ℝ × ℝ => B_uv uv * Real.exp (-S.c_J * (|uv.1| + |uv.2|))) volume := by
    have h1 := lsz_integrable_kernel_decay S.hcJ S.s
    have h2 := lsz_integrable_kernel_decay S.hcJ S.s'
    exact ((h1.mul_prod h2).const_mul (M_φ * C_L ^ 2)).congr (Eventually.of_forall fun uv => by
      dsimp only [B_uv]
      have hexp : Real.exp (-S.c_J * (|uv.1| + |uv.2|)) =
          Real.exp (-S.c_J * |uv.1|) * Real.exp (-S.c_J * |uv.2|) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring)
  have hL_meas : Measurable (fun x : (ℝ × ℝ) × Vec2 => φ x.2 * L_P x.2 x.1.1 x.1.2) := by
    have hcp1 : Measurable (fun P : Vec2 => comegaPlus S.m P k) := by
      unfold comegaPlus cdot2; fun_prop
    have hcm1 : Measurable (fun P : Vec2 => comegaMinus S.m P k) := by
      unfold comegaMinus cdot2; fun_prop
    have hcp2 : Measurable (fun P : Vec2 => comegaPlus S.m P k') := by
      unfold comegaPlus cdot2; fun_prop
    have hcm2 : Measurable (fun P : Vec2 => comegaMinus S.m P k') := by
      unfold comegaMinus cdot2; fun_prop
    have hker_m : Measurable (fun q : ℂ × ℂ × ℂ × ℝ => lszKernelL q.1 q.2.1 q.2.2.1 q.2.2.2) := by
      unfold lszKernelL lszMiddleIntegral
      have hm_le : MeasurableSet { q : ℂ × ℂ × ℂ × ℝ | (0 : ℝ) ≤ q.2.2.2 } :=
        measurableSet_le measurable_const (by fun_prop)
      have hm_a : MeasurableSet { q : ℂ × ℂ × ℂ × ℝ | q.2.1 - q.2.2.1 - q.1 = 0 } :=
        (by fun_prop : Measurable (fun q : ℂ × ℂ × ℂ × ℝ => q.2.1 - q.2.2.1 - q.1)) (measurableSet_singleton 0)
      have hm_b : MeasurableSet { q : ℂ × ℂ × ℂ × ℝ | q.2.2.1 - q.2.1 - q.1 = 0 } :=
        (by fun_prop : Measurable (fun q : ℂ × ℂ × ℂ × ℝ => q.2.2.1 - q.2.1 - q.1)) (measurableSet_singleton 0)
      have hmid : Measurable (fun q : ℂ × ℂ × ℂ × ℝ =>
          if 0 ≤ q.2.2.2 then
            let α := q.2.1 - q.2.2.1 - q.1
            if α = 0 then (q.2.2.2 : ℂ) * Complex.exp ((q.1 / 2 - q.2.1) * (q.2.2.2 : ℂ))
            else Complex.exp ((q.1 / 2 - q.2.1) * (q.2.2.2 : ℂ)) * (Complex.exp (α * (q.2.2.2 : ℂ)) - 1) / α
          else
            let β := q.2.2.1 - q.2.1 - q.1
            if β = 0 then (-(q.2.2.2 : ℂ)) * Complex.exp ((q.1 / 2 + q.2.1) * (q.2.2.2 : ℂ))
            else Complex.exp ((q.1 / 2 + q.2.1) * (q.2.2.2 : ℂ)) * (1 - Complex.exp (β * (q.2.2.2 : ℂ))) / β) :=
        Measurable.ite hm_le (Measurable.ite hm_a (by fun_prop) (by fun_prop))
          (Measurable.ite hm_b (by fun_prop) (by fun_prop))
      exact (by fun_prop : Measurable (fun q : ℂ × ℂ × ℂ × ℝ => 1 / (4 * q.2.1 * q.2.2.1))).mul
        (((by fun_prop : Measurable (fun q : ℂ × ℂ × ℂ × ℝ =>
            Complex.exp ((q.1 / 2 - q.2.1) * (q.2.2.2 : ℂ) +
              (q.2.1 + q.2.2.1 - q.1) * ((min (0 : ℝ) q.2.2.2 : ℝ) : ℂ)))).add
          ((by fun_prop : Measurable (fun q : ℂ × ℂ × ℂ × ℝ => q.2.1 + q.2.2.1 - q.1)).mul hmid)).add
          (by fun_prop))
    have hL1 : Measurable (fun x : (ℝ × ℝ) × Vec2 =>
        lszKernelL (z : ℂ) (comegaPlus S.m x.2 k) (comegaMinus S.m x.2 k) (S.s - x.1.1)) :=
      hker_m.comp
        (measurable_const.prodMk ((hcp1.comp measurable_snd).prodMk
          ((hcm1.comp measurable_snd).prodMk (measurable_const.sub (measurable_fst.comp measurable_fst)))))
    have hL2 : Measurable (fun x : (ℝ × ℝ) × Vec2 =>
        lszKernelL (z : ℂ) (comegaPlus S.m x.2 k') (comegaMinus S.m x.2 k') (S.s' - x.1.2)) :=
      hker_m.comp
        (measurable_const.prodMk ((hcp2.comp measurable_snd).prodMk
          ((hcm2.comp measurable_snd).prodMk (measurable_const.sub (measurable_snd.comp measurable_fst)))))
    exact (hφ_meas.comp measurable_snd).mul (hL1.mul hL2)
  have hJ_meas_all : Measurable (fun x : (ℝ × ℝ) × Vec2 => S.JDens (z : ℂ) x.2 x.1.1 x.1.2 k k') := by
    unfold LSZDoubleSystem.JDens FixedDiskSystem.JVal
    have hph : Measurable (fun y : ((ℝ × ℝ) × Vec2) × (ℝ × Vec2 × Vec2) =>
        Complex.exp ((z : ℂ) * (y.2.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 y.2.2.1) -
          Complex.I * cdot2 k' (ofRealVec2 y.2.2.2))) := by
      unfold cdot2 ofRealVec2; fun_prop
    have hc_m : Measurable (fun y : ((ℝ × ℝ) × Vec2) × (ℝ × Vec2 × Vec2) =>
        S.fixedDisk.c_T y.2.1 y.1.2 y.1.1.1 y.2.2.1 y.1.1.2 y.2.2.2) :=
      (Proofs.fixedDiskCT_measurable S.fourCurrent).comp
        (show Measurable (fun y : ((ℝ × ℝ) × Vec2) × (ℝ × Vec2 × Vec2) =>
          (y.2.1, y.1.2, y.1.1.1, y.2.2.1, y.1.1.2, y.2.2.2)) by fun_prop)
    exact (hph.mul hc_m).stronglyMeasurable.integral_prod_right'.measurable
  -- Joint integrability on `(ℝ × ℝ) × Vec2` wrt `volume.prod (volume.restrict (ball2 rP))`
  have hprod_m : Measurable (fun x : (ℝ × ℝ) × Vec2 =>
      φ x.2 * L_P x.2 x.1.1 x.1.2 * S.JDens (z : ℂ) x.2 x.1.1 x.1.2 k k') :=
    hL_meas.mul hJ_meas_all
  have hJ_prod_int : Integrable (fun x : (ℝ × ℝ) × Vec2 =>
      φ x.2 * L_P x.2 x.1.1 x.1.2 * S.JDens (z : ℂ) x.2 x.1.1 x.1.2 k k')
      (volume.prod (volume.restrict (ball2 S.fixedDisk.rP))) := by
    refine ⟨hprod_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, lintegral_prod _ hprod_m.norm.ennreal_ofReal.aemeasurable]
    have hinner : ∀ uv : ℝ × ℝ,
        ∫⁻ P : Vec2, ENNReal.ofReal ‖φ P * L_P P uv.1 uv.2 * S.JDens (z : ℂ) P uv.1 uv.2 k k'‖
          ∂(volume.restrict (ball2 S.fixedDisk.rP)) ≤
        ENNReal.ofReal (B_uv uv * ((1 + (2 * S.m - z)⁻¹) * S.C_J * Real.exp (-S.c_J * (|uv.1| + |uv.2|)))) := by
      intro uv
      obtain ⟨hJ_int_uv, hJ_bd_uv⟩ := S.hJ_L1_bound z hz2m hz_r0 k k' hk_r0 hk'_r0 uv.1 uv.2
      have hB_nn : 0 ≤ B_uv uv := by dsimp [B_uv]; positivity
      calc ∫⁻ P : Vec2, ENNReal.ofReal ‖φ P * L_P P uv.1 uv.2 * S.JDens (z : ℂ) P uv.1 uv.2 k k'‖
            ∂(volume.restrict (ball2 S.fixedDisk.rP))
          ≤ ∫⁻ P : Vec2, ENNReal.ofReal (B_uv uv) * ENNReal.ofReal ‖S.JDens (z : ℂ) P uv.1 uv.2 k k'‖
            ∂(volume.restrict (ball2 S.fixedDisk.rP)) := by
            refine lintegral_mono fun P => ?_
            rw [← ENNReal.ofReal_mul hB_nn, norm_mul]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hφL_bd P uv) (norm_nonneg _))
        _ = ENNReal.ofReal (B_uv uv * ∫ P in ball2 S.fixedDisk.rP, ‖S.JDens (z : ℂ) P uv.1 uv.2 k k'‖) := by
            have hJ_m_uv : Measurable (fun P : Vec2 => S.JDens (z : ℂ) P uv.1 uv.2 k k') :=
              hJ_meas_all.comp (measurable_const.prodMk measurable_id)
            rw [lintegral_const_mul _ hJ_m_uv.norm.ennreal_ofReal,
              ← ofReal_integral_eq_lintegral_ofReal hJ_int_uv.norm (Eventually.of_forall fun _ => norm_nonneg _),
              ← ENNReal.ofReal_mul hB_nn]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hJ_bd_uv hB_nn)
    have hdom_int : Integrable (fun uv : ℝ × ℝ =>
        (1 + (2 * S.m - z)⁻¹) * S.C_J * (B_uv uv * Real.exp (-S.c_J * (|uv.1| + |uv.2|)))) volume :=
      hB_exp_int.const_mul _
    calc _ ≤ ∫⁻ uv : ℝ × ℝ, ENNReal.ofReal ((1 + (2 * S.m - z)⁻¹) * S.C_J *
            (B_uv uv * Real.exp (-S.c_J * (|uv.1| + |uv.2|)))) :=
          lintegral_mono fun uv => (hinner uv).trans (by
            apply ENNReal.ofReal_le_ofReal; ring_nf; exact le_rfl)
      _ < ⊤ := by
          rw [← hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun uv => by
            have : 0 ≤ B_uv uv := by dsimp [B_uv]; positivity
            have : 0 < S.C_J := S.hCJ
            positivity)]
          exact hdom_int.hasFiniteIntegral
  -- Integrability of the two RHS terms over `(u, v)`
  have hR_uv_int : Integrable (fun uv : ℝ × ℝ =>
      ∫ P : Vec2, φ P * L_P P uv.1 uv.2 * S.R_J (z : ℂ) P uv.1 uv.2 k k' ∂S.μ_R) volume := by
    have hm_R : Measurable (fun x : (ℝ × ℝ) × Vec2 =>
        φ x.2 * L_P x.2 x.1.1 x.1.2 * S.R_J (z : ℂ) x.2 x.1.1 x.1.2 k k') :=
      hL_meas.mul (S.hR_meas.comp
        (show Measurable (fun x : (ℝ × ℝ) × Vec2 => ((z : ℂ), x.2, x.1.1, x.1.2, k, k')) by fun_prop))
    refine (hB_exp_int.const_mul S.C_J).mono' hm_R.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with uv
    have hB_nn : 0 ≤ B_uv uv := by dsimp [B_uv]; positivity
    obtain ⟨hR_int, hR_bd⟩ := (S.hR_props k k' hk_r0 hk'_r0).2.2 (z : ℂ)
      (by rw [Metric.mem_ball, Complex.dist_eq]; exact hz_ball) uv.1 uv.2
    calc ‖∫ P : Vec2, φ P * L_P P uv.1 uv.2 * S.R_J (z : ℂ) P uv.1 uv.2 k k' ∂S.μ_R‖
        ≤ ∫ P : Vec2, ‖φ P * L_P P uv.1 uv.2 * S.R_J (z : ℂ) P uv.1 uv.2 k k'‖ ∂S.μ_R :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ P : Vec2, B_uv uv * ‖S.R_J (z : ℂ) P uv.1 uv.2 k k'‖ ∂S.μ_R :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hR_int.norm.const_mul _)
            (Eventually.of_forall fun P => by
              dsimp only; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hφL_bd P uv) (norm_nonneg _))
      _ = B_uv uv * ∫ P : Vec2, ‖S.R_J (z : ℂ) P uv.1 uv.2 k k'‖ ∂S.μ_R := integral_const_mul _ _
      _ ≤ B_uv uv * (S.C_J * Real.exp (-S.c_J * (|uv.1| + |uv.2|))) :=
          mul_le_mul_of_nonneg_left hR_bd hB_nn
      _ = _ := by ring
  have hS_uv_int : Integrable (fun uv : ℝ × ℝ =>
      ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
        φ q.2 * L_P q.2 uv.1 uv.2 * S.ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - (z : ℂ)) ∂S.μ_S) volume := by
    have hm_S : Measurable (fun x : (ℝ × ℝ) × (ℝ × Vec2) =>
        φ x.2.2 * L_P x.2.2 x.1.1 x.1.2 * S.ν_J x.2 x.1.1 x.1.2 k k' / ((x.2.1 : ℂ) - (z : ℂ))) :=
      ((hL_meas.comp (show Measurable (fun x : (ℝ × ℝ) × (ℝ × Vec2) => (x.1, x.2.2)) by fun_prop)).mul
        (S.hν_meas.comp (show Measurable (fun x : (ℝ × ℝ) × (ℝ × Vec2) => (x.2, x.1.1, x.1.2, k, k')) by fun_prop))).div
        (by fun_prop)
    refine (hB_exp_int.const_mul ((2 * S.m - z)⁻¹ * S.C_J)).mono'
      hm_S.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with uv
    have hB_nn : 0 ≤ B_uv uv := by dsimp [B_uv]; positivity
    obtain ⟨hS_int, hS_bd⟩ := (S.hν_props k k' hk_r0 hk'_r0).2 uv.1 uv.2
    calc ‖∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
            φ q.2 * L_P q.2 uv.1 uv.2 * S.ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - (z : ℂ)) ∂S.μ_S‖
        ≤ ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
            ‖φ q.2 * L_P q.2 uv.1 uv.2 * S.ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - (z : ℂ))‖ ∂S.μ_S :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
            ((2 * S.m - z)⁻¹ * B_uv uv) * ‖S.ν_J q uv.1 uv.2 k k'‖ ∂S.μ_S := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hS_int.norm.const_mul _) ?_
          filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq
          rw [norm_div, norm_mul, div_eq_inv_mul]
          have hden : 2 * S.m - z ≤ ‖(q.1 : ℂ) - (z : ℂ)‖ := by
            have hsub : (q.1 : ℂ) - (z : ℂ) = ((q.1 - z : ℝ) : ℂ) := by push_cast; ring
            rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith [hq.1.1])]
            linarith [hq.1.1]
          have hinv : ‖(q.1 : ℂ) - (z : ℂ)‖⁻¹ ≤ (2 * S.m - z)⁻¹ := inv_anti₀ hgap hden
          calc ‖(q.1 : ℂ) - (z : ℂ)‖⁻¹ * (‖φ q.2 * L_P q.2 uv.1 uv.2‖ * ‖S.ν_J q uv.1 uv.2 k k'‖)
              ≤ (2 * S.m - z)⁻¹ * (B_uv uv * ‖S.ν_J q uv.1 uv.2 k k'‖) :=
                mul_le_mul hinv (mul_le_mul_of_nonneg_right (hφL_bd q.2 uv) (norm_nonneg _))
                  (by positivity) (by positivity)
            _ = _ := by ring
      _ = ((2 * S.m - z)⁻¹ * B_uv uv) *
            ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), ‖S.ν_J q uv.1 uv.2 k k'‖ ∂S.μ_S :=
          integral_const_mul _ _
      _ ≤ ((2 * S.m - z)⁻¹ * B_uv uv) * (S.C_J * Real.exp (-S.c_J * (|uv.1| + |uv.2|))) :=
          mul_le_mul_of_nonneg_left hS_bd (by positivity)
      _ = _ := by ring
  -- Combine pointwise `S.hradius` Cauchy identity + Fubini in `((u, v), P)`
  have hpoint : ∀ uv : ℝ × ℝ,
      (∫ P in ball2 S.fixedDisk.rP, φ P * L_P P uv.1 uv.2 * S.JDens (z : ℂ) P uv.1 uv.2 k k') =
        (∫ P : Vec2, φ P * L_P P uv.1 uv.2 * S.R_J (z : ℂ) P uv.1 uv.2 k k' ∂S.μ_R) +
        (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
          φ q.2 * L_P q.2 uv.1 uv.2 * S.ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - (z : ℂ)) ∂S.μ_S) := by
    intro uv
    let ψ : Vec2 → ℂ := fun P => φ P * L_P P uv.1 uv.2
    have hψ_meas : Measurable ψ := hL_meas.comp (measurable_const.prodMk measurable_id)
    have hψ_supp : ∀ P : Vec2, ¬ norm2 P < S.fixedDisk.rP → ψ P = 0 := fun P hP => by
      dsimp only [ψ]; rw [hφ_supp P (fun hlt => hP (lt_of_lt_of_le hlt hr₁_rP)), zero_mul]
    have hid := (S.hradius.2.2.2.2.2.2 (z : ℂ) uv.1 uv.2 k k' hz_ball hz_re hk_im hk'_im).2
      ψ hψ_meas ⟨B_uv uv, fun P => hφL_bd P uv⟩ hψ_supp
    simpa only [ψ, LSZDoubleSystem.JDens, LSZDoubleSystem.R_J, LSZDoubleSystem.ν_J] using hid
  have hATest_eq : S.ATest (z : ℂ) φ k k' =
      ∫ uv : ℝ × ℝ, ∫ P in ball2 S.fixedDisk.rP,
        φ P * L_P P uv.1 uv.2 * S.JDens (z : ℂ) P uv.1 uv.2 k k' := by
    have hrew_AT : S.ATest (z : ℂ) φ k k' =
        (∫ uv : ℝ × ℝ, ∫ P : Vec2, φ P * L_P P uv.1 uv.2 * S.R_J (z : ℂ) P uv.1 uv.2 k k' ∂S.μ_R) +
        (∫ uv : ℝ × ℝ, ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
          φ q.2 * L_P q.2 uv.1 uv.2 * S.ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - (z : ℂ)) ∂S.μ_S) := by
      unfold LSZDoubleSystem.ATest lszDoubleATest
      congr 1
      · refine integral_congr_ae (Eventually.of_forall fun uv => ?_)
        dsimp only
        refine integral_congr_ae (Eventually.of_forall fun P => by dsimp only [L_P]; ring)
      · refine integral_congr_ae (Eventually.of_forall fun uv => ?_)
        dsimp only
        refine integral_congr_ae (Eventually.of_forall fun q => by dsimp only [L_P]; ring)
    rw [hrew_AT, ← integral_add hR_uv_int hS_uv_int]
    refine integral_congr_ae (Eventually.of_forall fun uv => (hpoint uv).symm)
  rw [hATest_eq, integral_integral_swap hJ_prod_int]
  have hball_meas : MeasurableSet (ball2 S.fixedDisk.rP) :=
    (isOpen_lt (by unfold norm2 normSq2 dot2; fun_prop) continuous_const).measurableSet
  rw [← integral_indicator hball_meas]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  dsimp only
  by_cases hP : P ∈ ball2 S.fixedDisk.rP
  · rw [Set.indicator_of_mem hP]
    unfold LSZDoubleSystem.ADensity lszDoubleADensity
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun uv => by dsimp only [L_P]; ring)
  · rw [Set.indicator_of_notMem hP]
    have hP_out : ¬ norm2 P < r₁ := fun hlt => hP (lt_of_lt_of_le hlt hr₁_rP)
    rw [hφ_supp P hP_out, zero_mul]

/-- Measure-preserving reorder `((T, y, y'), X) ↦ (T, X, y, y')`. -/
def lszInnerSwapEquiv : ((ℝ × Vec2 × Vec2) × Vec2) ≃ᵐ (ℝ × Vec2 × Vec2 × Vec2) where
  toFun b := (b.1.1, b.2, b.1.2.1, b.1.2.2)
  invFun c := ((c.1, c.2.2.1, c.2.2.2), c.2.1)
  left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl
  measurable_toFun :=
    measurable_fst.fst.prodMk (measurable_snd.prodMk (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd))
  measurable_invFun :=
    (measurable_fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd)).prodMk measurable_snd.fst

lemma measurePreserving_lszInnerSwapEquiv :
    MeasurePreserving lszInnerSwapEquiv volume volume := by
  refine ⟨lszInnerSwapEquiv.measurable, ?_⟩
  symm
  rw [Measure.volume_eq_prod]
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply lszInnerSwapEquiv.measurable (hs.prod ht)]
  have hpre : lszInnerSwapEquiv ⁻¹' (s ×ˢ t) =
      { b : (ℝ × Vec2 × Vec2) × Vec2 | b.1.1 ∈ s ∧ (b.2, b.1.2) ∈ t } := by
    ext ⟨⟨T, y, y'⟩, X⟩; rfl
  have hm_pre : MeasurableSet { b : (ℝ × Vec2 × Vec2) × Vec2 | b.1.1 ∈ s ∧ (b.2, b.1.2) ∈ t } :=
    hpre ▸ lszInnerSwapEquiv.measurable (hs.prod ht)
  rw [hpre, Measure.volume_eq_prod, Measure.prod_apply hm_pre]
  have hinner : ∀ p : ℝ × Vec2 × Vec2,
      volume (Prod.mk p ⁻¹' { b : (ℝ × Vec2 × Vec2) × Vec2 | b.1.1 ∈ s ∧ (b.2, b.1.2) ∈ t }) =
        s.indicator (fun _ => (1 : ENNReal)) p.1 * volume ((fun X : Vec2 => (X, p.2)) ⁻¹' t) := by
    intro ⟨T, yy⟩
    by_cases hT : T ∈ s
    · rw [Set.indicator_of_mem hT, one_mul]
      congr 1; ext X; simp [hT]
    · rw [Set.indicator_of_notMem hT, zero_mul]
      have hemp : Prod.mk (T, yy) ⁻¹' { b : (ℝ × Vec2 × Vec2) × Vec2 | b.1.1 ∈ s ∧ (b.2, b.1.2) ∈ t } = ∅ := by
        ext X; simp [hT]
      rw [hemp, measure_empty]
  simp_rw [hinner]
  rw [Measure.volume_eq_prod, lintegral_prod_mul (measurable_const.indicator hs).aemeasurable
    (measurable_measure_prodMk_right ht).aemeasurable]
  rw [lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ]
  congr 1
  symm
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm ht]

/-- Auxiliary measure-preserving reorder `((s, s'), ((T, y, y'), X)) ↦ ((T, s, s'), (X, y, y'))`. -/
private def pairJValEquiv :
    ((ℝ × ℝ) × ((ℝ × Vec2 × Vec2) × Vec2)) ≃ᵐ ((ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2)) :=
  ((MeasurableEquiv.refl (ℝ × ℝ)).prodCongr lszInnerSwapEquiv).trans Proofs.pairReorderEquiv

private lemma measurePreserving_pairJValEquiv :
    MeasurePreserving pairJValEquiv volume volume := by
  have h1 : MeasurePreserving ((MeasurableEquiv.refl (ℝ × ℝ)).prodCongr lszInnerSwapEquiv) volume volume := by
    have hp := (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).prod measurePreserving_lszInnerSwapEquiv
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact hp
  exact Proofs.measurePreserving_pairReorderEquiv.comp h1

/-- Derived `P = 0` subthreshold Fubini identification (§3(b)):
under `L_q U_j` integrability, `fixedDisk.JVal (z : ℂ) (0, 0) uv.1 k uv.2 k` agrees with
`(JSliceSubthreshold m z e Uj_dens uv.1 uv.2 : ℂ)` for `volume`-a.e. `uv : ℝ × ℝ`. -/
theorem lszDouble_p0_JVal_ae_eq
    (m z : ℝ) (e : Vec2) (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hInt : let q := subthresholdMomenta m z e
      Integrable (fun u : Vec3 × Vec3 × Vec3 =>
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Uj_dens u) volume) :
    let k := boostKSubthreshold m z e
    ∀ᵐ uv : ℝ × ℝ ∂volume,
      (∫ p : ℝ × Vec2 × Vec2,
        Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
          Complex.I * cdot2 k (ofRealVec2 p.2.2)) *
        fixedDiskCT Uj_dens p.1 (0, 0) uv.1 p.2.1 uv.2 p.2.2) =
      (JSliceSubthreshold m z e Uj_dens uv.1 uv.2 : ℂ) := by
  intro k
  let q := subthresholdMomenta m z e
  let F : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) → ℝ := fun p =>
    Real.exp (z * p.1.1 - subthresholdKappa m z * dot2 e p.2.2.1 +
      subthresholdKappa m z * dot2 e p.2.2.2) * Uj_dens (pairCoordsDiffFun p)
  have hF_int : Integrable F volume := by
    have hcongr : F = fun p =>
        (fun u : Vec3 × Vec3 × Vec3 =>
          Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Uj_dens u)
          (Proofs.pairCoordsDiffEquiv p) := by
      ext p; dsimp only [F]
      rw [Proofs.pairCoordsDiffEquiv_apply p, Proofs.sec3_subthreshold_exponent_match m z e p]
    rw [hcongr]
    exact Proofs.sec3_pairCoordsDiff_measurePreserving.integrable_comp_of_integrable hInt
  have hG_int : Integrable (fun a : (ℝ × ℝ) × ((ℝ × Vec2 × Vec2) × Vec2) => F (pairJValEquiv a)) volume :=
    measurePreserving_pairJValEquiv.integrable_comp_of_integrable hF_int
  have hinner_eq : ∀ (uv : ℝ × ℝ) (p : ℝ × Vec2 × Vec2) (X : Vec2),
      Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
        Complex.I * cdot2 k (ofRealVec2 p.2.2)) *
      (Complex.exp (-Complex.I * ((dot2 (0, 0) X : ℝ) : ℂ)) *
        (Uj_dens (pairCoordsDiffFun ((p.1, uv.1, uv.2), (X, p.2.1, p.2.2))) : ℂ)) =
      Complex.ofReal (F (pairJValEquiv (uv, (p, X)))) := by
    intro uv p X
    have hdot0 : dot2 (0, 0) X = 0 := by unfold dot2; ring
    rw [hdot0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    have hexp_match : (z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
        Complex.I * cdot2 k (ofRealVec2 p.2.2) =
        ((z * p.1 - subthresholdKappa m z * dot2 e p.2.1 +
          subthresholdKappa m z * dot2 e p.2.2 : ℝ) : ℂ) := by
      dsimp only [k]
      unfold boostKSubthreshold cdot2 ofRealVec2 dot2
      push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (subthresholdKappa m z : ℂ) * (e.1 : ℂ) * (p.2.1.1 : ℂ) * hI2 +
        (subthresholdKappa m z : ℂ) * (e.2 : ℂ) * (p.2.1.2 : ℂ) * hI2 -
        (subthresholdKappa m z : ℂ) * (e.1 : ℂ) * (p.2.2.1 : ℂ) * hI2 -
        (subthresholdKappa m z : ℂ) * (e.2 : ℂ) * (p.2.2.2 : ℂ) * hI2
    rw [hexp_match, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rfl
  have hae_J := hG_int.prod_right_ae
  have hG2_int : Integrable (fun a : (ℝ × ℝ) × (ℝ × Vec2 × Vec2 × Vec2) => F (Proofs.pairReorderEquiv a)) volume :=
    Proofs.measurePreserving_pairReorderEquiv.integrable_comp_of_integrable hF_int
  have hinner_slice : ∀ᵐ ss : ℝ × ℝ ∂volume,
      (∫ b : ℝ × Vec2 × Vec2 × Vec2, F (Proofs.pairReorderEquiv (ss, b))) =
        JSliceSubthreshold m z e Uj_dens ss.1 ss.2 := by
    refine hG2_int.prod_right_ae.mono fun ss hb => ?_
    unfold JSliceSubthreshold
    rw [Measure.volume_eq_prod, integral_prod _ hb]
    refine integral_congr_ae (hb.prod_right_ae.mono fun T hT => ?_)
    dsimp only
    rw [Measure.volume_eq_prod, integral_prod _ hT]
    refine integral_congr_ae (hT.prod_right_ae.mono fun X hX => ?_)
    dsimp only
    rw [Measure.volume_eq_prod, integral_prod _ hX]
    rfl
  refine (hae_J.and hinner_slice).mono fun uv ⟨huv_J, huv_slice⟩ => ?_
  have hLHS_real : (∫ p : ℝ × Vec2 × Vec2,
        Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
          Complex.I * cdot2 k (ofRealVec2 p.2.2)) *
        fixedDiskCT Uj_dens p.1 (0, 0) uv.1 p.2.1 uv.2 p.2.2) =
      Complex.ofReal (∫ b : (ℝ × Vec2 × Vec2) × Vec2, F (pairJValEquiv (uv, b))) := by
    have hC_int : Integrable (fun b : (ℝ × Vec2 × Vec2) × Vec2 =>
        Complex.ofReal (F (pairJValEquiv (uv, b)))) volume :=
      Complex.ofRealCLM.integrable_comp huv_J
    have hcomm : Complex.ofReal (∫ b : (ℝ × Vec2 × Vec2) × Vec2, F (pairJValEquiv (uv, b))) =
        ∫ b : (ℝ × Vec2 × Vec2) × Vec2, Complex.ofReal (F (pairJValEquiv (uv, b))) :=
      (Complex.ofRealCLM.integral_comp_comm huv_J).symm
    rw [hcomm]
    symm
    rw [Measure.volume_eq_prod, integral_prod _ hC_int]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only [fixedDiskCT]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    exact (hinner_eq uv p X).symm
  rw [hLHS_real]
  congr 1
  rw [← huv_slice]
  exact measurePreserving_lszInnerSwapEquiv.integral_comp lszInnerSwapEquiv.measurableEmbedding
    (fun b => F (Proofs.pairReorderEquiv (uv, b)))

end IsingNontrivialScattering
