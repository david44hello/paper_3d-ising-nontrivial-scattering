-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec6LSZJointHolo
public import IsingNontrivialScattering.Proofs.Sec6PsiTransformB
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 6.1 (Lemma 6.1, part C): Tested `FVal` Agreement and Holomorphy of `FTest` on `slitDisk` (Clause (c)) -/

/-- Shared measurability helper for `a ↦ lszKernelK (fw a) (ω₁ (fP a)) (ω₂ (fP a)) (fr a)` at fixed real `kv`. -/
private lemma measurable_lszKernelK_real_mom (m : ℝ) (hm : 0 < m) (kv : Vec2)
    {α : Type*} [MeasurableSpace α] (fw : α → ℂ) (fP : α → Vec2) (fr : α → ℝ)
    (hfw : Measurable fw) (hfP : Measurable fP) (hfr : Measurable fr) :
    Measurable (fun a : α =>
      lszKernelK (fw a) (comegaPlus m (fP a) (ofRealVec2 kv))
        (comegaMinus m (fP a) (ofRealVec2 kv)) (fr a)) := by
  have hcp : Continuous (fun P : Vec2 => comegaPlus m P (ofRealVec2 kv)) := by
    have : (fun P : Vec2 => comegaPlus m P (ofRealVec2 kv)) =
        fun P => (omega m (add2 (smul2 (1 / 2) P) kv) : ℂ) := funext fun P => comegaPlus_ofReal m hm P kv
    rw [this]; unfold omega add2 smul2 normSq2 dot2; fun_prop
  have hcm : Continuous (fun P : Vec2 => comegaMinus m P (ofRealVec2 kv)) := by
    have : (fun P : Vec2 => comegaMinus m P (ofRealVec2 kv)) =
        fun P => (omega m (sub2 (smul2 (1 / 2) P) kv) : ℂ) := funext fun P => comegaMinus_ofReal m hm P kv
    rw [this]; unfold omega sub2 smul2 normSq2 dot2; fun_prop
  have hcp' : Measurable (fun a : α => comegaPlus m (fP a) (ofRealVec2 kv)) := hcp.measurable.comp hfP
  have hcm' : Measurable (fun a : α => comegaMinus m (fP a) (ofRealVec2 kv)) := hcm.measurable.comp hfP
  have hw' : Measurable fw := hfw
  have hr' : Measurable (fun a : α => (fr a : ℂ)) := Complex.continuous_ofReal.measurable.comp hfr
  unfold lszKernelK lszMiddleIntegral
  have hm_le : MeasurableSet {a : α | (0 : ℝ) ≤ fr a} := measurableSet_le measurable_const hfr
  have hm_a : MeasurableSet {a : α | comegaPlus m (fP a) (ofRealVec2 kv) - comegaMinus m (fP a) (ofRealVec2 kv) - fw a = 0} :=
    ((hcp'.sub hcm').sub hw') (measurableSet_singleton 0)
  have hm_b : MeasurableSet {a : α | comegaMinus m (fP a) (ofRealVec2 kv) - comegaPlus m (fP a) (ofRealVec2 kv) - fw a = 0} :=
    ((hcm'.sub hcp').sub hw') (measurableSet_singleton 0)
  have hmid : Measurable (fun a : α =>
      if 0 ≤ fr a then
        let α₀ := comegaPlus m (fP a) (ofRealVec2 kv) - comegaMinus m (fP a) (ofRealVec2 kv) - fw a
        if α₀ = 0 then (fr a : ℂ) * Complex.exp ((fw a / 2 - comegaPlus m (fP a) (ofRealVec2 kv)) * (fr a : ℂ))
        else Complex.exp ((fw a / 2 - comegaPlus m (fP a) (ofRealVec2 kv)) * (fr a : ℂ)) *
          (Complex.exp (α₀ * (fr a : ℂ)) - 1) / α₀
      else
        let β₀ := comegaMinus m (fP a) (ofRealVec2 kv) - comegaPlus m (fP a) (ofRealVec2 kv) - fw a
        if β₀ = 0 then (-(fr a : ℂ)) * Complex.exp ((fw a / 2 + comegaPlus m (fP a) (ofRealVec2 kv)) * (fr a : ℂ))
        else Complex.exp ((fw a / 2 + comegaPlus m (fP a) (ofRealVec2 kv)) * (fr a : ℂ)) *
          (1 - Complex.exp (β₀ * (fr a : ℂ))) / β₀) :=
    Measurable.ite hm_le
      (Measurable.ite hm_a (hr'.mul (Complex.continuous_exp.measurable.comp (((hw'.div_const 2).sub hcp').mul hr')))
        (((Complex.continuous_exp.measurable.comp (((hw'.div_const 2).sub hcp').mul hr')).mul
          ((Complex.continuous_exp.measurable.comp (((hcp'.sub hcm').sub hw').mul hr')).sub measurable_const)).div
          ((hcp'.sub hcm').sub hw')))
      (Measurable.ite hm_b (hr'.neg.mul (Complex.continuous_exp.measurable.comp (((hw'.div_const 2).add hcp').mul hr')))
        (((Complex.continuous_exp.measurable.comp (((hw'.div_const 2).add hcp').mul hr')).mul
          (measurable_const.sub (Complex.continuous_exp.measurable.comp (((hcm'.sub hcp').sub hw').mul hr')))).div
          ((hcm'.sub hcp').sub hw')))
  have hmin : Measurable (fun a : α => ((min (0 : ℝ) (fr a) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_const.min hfr)
  have hmax : Measurable (fun a : α => ((max (0 : ℝ) (fr a) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_const.max hfr)
  exact (measurable_const.div ((measurable_const.mul hcp').mul hcm')).mul
    ((((Complex.continuous_exp.measurable.comp ((((hw'.div_const 2).sub hcp').mul hr').add
      (((hcp'.add hcm').sub hw').mul hmin))).div ((hcp'.add hcm').sub hw')).add hmid).add
      ((Complex.continuous_exp.measurable.comp ((((hw'.div_const 2).add hcp').mul hr').sub
        (((hcp'.add hcm').add hw').mul hmax))).div ((hcp'.add hcm').add hw')))

/-- Uniform subthreshold bound on `lszKernelK` for real `0 < z < 2m` and all real momenta `(P, k_v)`. -/
private lemma lszKernelK_unif_bound_subthreshold (m z : ℝ) (hm : 0 < m) (hz0 : 0 < z) (hz2m : z < 2 * m)
    (P k_v : Vec2) (r : ℝ) :
    ‖lszKernelK (z : ℂ) (comegaPlus m P (ofRealVec2 k_v)) (comegaMinus m P (ofRealVec2 k_v)) r‖ ≤
      (2 * m)⁻¹ * ((2 * m)⁻¹ * (2 / (m - z / 2))) := by
  have hω_ge : ∀ v : Vec2, m ≤ omega m v := fun v => by
    unfold omega normSq2 dot2
    refine le_trans (le_of_eq (Real.sqrt_sq hm.le).symm)
      (Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]))
  let δ : ℝ := m - z / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let w1 := comegaPlus m P (ofRealVec2 k_v)
  let w2 := comegaMinus m P (ofRealVec2 k_v)
  have hw1 := comegaPlus_ofReal m hm P k_v
  have hw2 := comegaMinus_ofReal m hm P k_v
  have h1m : 0 < (w1 - (z : ℂ) / 2).re := by
    dsimp [w1]; rw [hw1]; simp only [Complex.ofReal_re, Complex.div_ofNat_re]; linarith [hω_ge (add2 (smul2 (1 / 2) P) k_v)]
  have h1p : 0 < (w1 + (z : ℂ) / 2).re := by
    dsimp [w1]; rw [hw1]; simp only [Complex.ofReal_re, Complex.div_ofNat_re]; linarith [hω_ge (add2 (smul2 (1 / 2) P) k_v)]
  have h2m : 0 < (w2 - (z : ℂ) / 2).re := by
    dsimp [w2]; rw [hw2]; simp only [Complex.ofReal_re, Complex.div_ofNat_re]; linarith [hω_ge (sub2 (smul2 (1 / 2) P) k_v)]
  have h2p : 0 < (w2 + (z : ℂ) / 2).re := by
    dsimp [w2]; rw [hw2]; simp only [Complex.ofReal_re, Complex.div_ofNat_re]; linarith [hω_ge (sub2 (smul2 (1 / 2) P) k_v)]
  have hnw1 : m ≤ ‖w1‖ := by
    dsimp [w1]; rw [hw1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hm (hω_ge _))]
    exact hω_ge _
  have hnw2 : m ≤ ‖w2‖ := by
    dsimp [w2]; rw [hw2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hm (hω_ge _))]
    exact hω_ge _
  have hsup1 : ∀ t : ℝ, ‖kgGreen1D ((z : ℂ) / 2) w1 t‖ ≤ (2 * m)⁻¹ := fun t => by
    rw [norm_kgGreen1D, div_eq_mul_inv]
    have hle : ((z : ℂ) / 2).re * t - w1.re * |t| ≤ 0 := by
      dsimp [w1]; rw [hw1]; simp only [Complex.div_ofNat_re, Complex.ofReal_re]
      have h1' : (z / 2) * t ≤ (z / 2) * |t| := mul_le_mul_of_nonneg_left (le_abs_self t) (by linarith)
      nlinarith [hω_ge (add2 (smul2 (1 / 2) P) k_v), abs_nonneg t]
    calc Real.exp (((z : ℂ) / 2).re * t - w1.re * |t|) * (2 * ‖w1‖)⁻¹
        ≤ 1 * (2 * m)⁻¹ := mul_le_mul (Real.exp_le_one_iff.mpr hle)
          (inv_anti₀ (by linarith) (by linarith)) (by positivity) zero_le_one
      _ = (2 * m)⁻¹ := one_mul _
  have hint2 := (integrable_exp_neg_abs_1d hδ).const_mul (2 * m)⁻¹
  rw [← sec6_kgGreen1D_conv_eq_lszKernelK r h1m h1p h2m h2p]
  calc ‖∫ t : ℝ, kgGreen1D ((z : ℂ) / 2) w1 (r - t) * kgGreen1D (-((z : ℂ) / 2)) w2 t‖
      ≤ ∫ t : ℝ, ‖kgGreen1D ((z : ℂ) / 2) w1 (r - t) * kgGreen1D (-((z : ℂ) / 2)) w2 t‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (2 * m)⁻¹ * ((2 * m)⁻¹ * Real.exp (-δ * |t|)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hint2.const_mul _)
          (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_mul]
        refine mul_le_mul (hsup1 _) ?_ (norm_nonneg _) (by positivity)
        rw [norm_kgGreen1D, div_eq_mul_inv]
        have hle : (-((z : ℂ) / 2)).re * t - w2.re * |t| ≤ -δ * |t| := by
          dsimp [w2, δ]; rw [hw2]; simp only [Complex.div_ofNat_re, Complex.ofReal_re]
          have h1' : -(z / 2) * t ≤ (z / 2) * |t| := by
            calc -(z / 2) * t ≤ |-(z / 2) * t| := le_abs_self _
              _ = (z / 2) * |t| := by rw [abs_mul, abs_neg, abs_of_pos (by linarith)]
          nlinarith [hω_ge (sub2 (smul2 (1 / 2) P) k_v), abs_nonneg t]
        calc Real.exp ((-((z : ℂ) / 2)).re * t - w2.re * |t|) * (2 * ‖w2‖)⁻¹
            ≤ Real.exp (-δ * |t|) * (2 * m)⁻¹ :=
              mul_le_mul (Real.exp_le_exp.mpr hle) (inv_anti₀ (by linarith) (by linarith))
                (by positivity) (Real.exp_pos _).le
          _ = (2 * m)⁻¹ * Real.exp (-δ * |t|) := mul_comm _ _
    _ = (2 * m)⁻¹ * ((2 * m)⁻¹ * (2 / δ)) := by
        rw [integral_const_mul, integral_const_mul, integral_exp_neg_abs_1d hδ]

/-- Measurability of `(P, (u, v)) ↦ S.JDens z P u v k k'` at fixed `(z, k, k')`. -/
private lemma measurable_JDens_real_mom (S : LSZDoubleSystem) (z : ℝ) (k_r k'_r : Vec2) :
    Measurable (fun a : Vec2 × (ℝ × ℝ) =>
      S.JDens (z : ℂ) a.1 a.2.1 a.2.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)) := by
  have hD_meas : Measurable S.fourCurrent.D_dens :=
    (Measure.measurable_rnDeriv S.fourCurrent.μ_D volume).ennreal_toReal
  obtain ⟨hj_sm, _, _⟩ := sec4_laplace_ampKernel S.fourCurrent.m S.fourCurrent.oddMasses
    S.fourCurrent.b S.fourCurrent.hb_sm S.fourCurrent.hb_supp
  unfold LSZDoubleSystem.JDens FixedDiskSystem.JVal FixedDiskSystem.c_T fixedDiskCT
  have hUj_m : Measurable S.fourCurrent.Uj_dens := by
    have hKm := hj_sm.continuous.measurable
    have hsub3_m : Measurable (fun p : Vec3 × Vec3 => sub3 p.1 p.2) := by
      unfold sub3
      exact (measurable_fst.fst.sub measurable_snd.fst).prodMk
        ((measurable_fst.snd.fst.sub measurable_snd.snd.fst).prodMk
          (measurable_fst.snd.snd.sub measurable_snd.snd.snd))
    have hneg3_m : Measurable neg3 := by
      unfold neg3
      exact measurable_fst.neg.prodMk (measurable_snd.fst.neg.prodMk measurable_snd.snd.neg)
    have hu : Measurable (fun a : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) =>
        (sub3 (sub3 a.1.1 a.2.1) (neg3 a.2.2.2.2),
         sub3 (sub3 a.1.2.1 a.2.2.1) (neg3 a.2.2.2.2),
         sub3 (sub3 a.1.2.2 a.2.2.2.1) (neg3 a.2.2.2.2))) :=
      (hsub3_m.comp ((hsub3_m.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk (hneg3_m.comp measurable_snd.snd.snd.snd))).prodMk
        ((hsub3_m.comp ((hsub3_m.comp (measurable_fst.snd.fst.prodMk measurable_snd.snd.fst)).prodMk (hneg3_m.comp measurable_snd.snd.snd.snd))).prodMk
          (hsub3_m.comp ((hsub3_m.comp (measurable_fst.snd.snd.prodMk measurable_snd.snd.snd.fst)).prodMk (hneg3_m.comp measurable_snd.snd.snd.snd))))
    exact (((((hKm.comp measurable_snd.fst).mul (hKm.comp measurable_snd.snd.fst)).mul
      (hKm.comp measurable_snd.snd.snd.fst)).mul (hKm.comp measurable_snd.snd.snd.snd)).mul
      (measurable_const.mul (hD_meas.comp hu))).stronglyMeasurable.integral_prod_right'.measurable
  have hCT_m : Measurable (fun b : (Vec2 × (ℝ × ℝ)) × (ℝ × Vec2 × Vec2) =>
      fixedDiskCT S.fourCurrent.Uj_dens b.2.1 b.1.1 b.1.2.1 b.2.2.1 b.1.2.2 b.2.2.2) := by
    have hp : Measurable (fun c : ((Vec2 × (ℝ × ℝ)) × (ℝ × Vec2 × Vec2)) × Vec2 =>
        pairCoordsDiffFun ((c.1.2.1, c.1.1.2.1, c.1.1.2.2), (c.2, c.1.2.2.1, c.1.2.2.2))) :=
      measurable_pairCoordsDiffFun_psi.comp
        ((measurable_fst.snd.fst.prodMk (measurable_fst.fst.snd.fst.prodMk measurable_fst.fst.snd.snd)).prodMk
          (measurable_snd.prodMk (measurable_fst.snd.snd.fst.prodMk measurable_fst.snd.snd.snd)))
    have he0 : Measurable (fun p : Vec2 × Vec2 => Complex.exp (-Complex.I * ((dot2 p.1 p.2 : ℝ) : ℂ))) :=
      (by unfold dot2; fun_prop : Continuous _).measurable
    have he : Measurable (fun c : ((Vec2 × (ℝ × ℝ)) × (ℝ × Vec2 × Vec2)) × Vec2 =>
        Complex.exp (-Complex.I * ((dot2 c.1.1.1 c.2 : ℝ) : ℂ))) :=
      he0.comp (measurable_fst.fst.fst.prodMk measurable_snd)
    exact (he.mul (Complex.continuous_ofReal.measurable.comp (hUj_m.comp hp))).stronglyMeasurable.integral_prod_right'.measurable
  have he0 : Measurable (fun q : ℝ × Vec2 × Vec2 =>
      Complex.exp ((z : ℂ) * (q.1 : ℂ) + Complex.I * cdot2 (ofRealVec2 k_r) (ofRealVec2 q.2.1) -
        Complex.I * cdot2 (ofRealVec2 k'_r) (ofRealVec2 q.2.2))) :=
    (by unfold cdot2 ofRealVec2; fun_prop : Continuous _).measurable
  have he := he0.comp (measurable_snd : Measurable (Prod.snd : (Vec2 × (ℝ × ℝ)) × (ℝ × Vec2 × Vec2) → ℝ × Vec2 × Vec2))
  exact (he.mul hCT_m).stronglyMeasurable.integral_prod_right'.measurable

/-- **Lemma 6.1, clause (c), part 1:** For real `k_r, k'_r` with `norm2 k_r, norm2 k'_r < r_k`,
bounded measurable `φ` supported in `ball2 r_k`, and real `z` with `0 < z` and `2m - z < r_use`
(`r_use ≤ S.r₀`), `∫ P, φ P * FVal z P s k s' k' = S.FTest z φ k k'`. -/
theorem sec6_FTest_eq_tested_FVal (S : LSZDoubleSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (r_k r_use : ℝ) (_hrk_pos : 0 < r_k) (hrk_le : r_k ≤ S.r₀) (hruse_le : r_use ≤ S.r₀)
    (k_r k'_r : Vec2) (hkr : norm2 k_r < r_k) (hk'r : norm2 k'_r < r_k)
    (φ : Vec2 → ℂ) (M_φ : ℝ) (hMφ : 0 ≤ M_φ) (hφ_meas : Measurable φ)
    (hφ_bd : ∀ P : Vec2, ‖φ P‖ ≤ M_φ) (hφ_supp : ∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0)
    (z : ℝ) (hz0 : 0 < z) (hz2m : z < 2 * S.m) (hclose : 2 * S.m - z < r_use) :
    (∫ P : Vec2, φ P * FVal S.fixedDisk (z : ℂ) P S.s (ofRealVec2 k_r) S.s' (ofRealVec2 k'_r)) =
      S.FTest (z : ℂ) φ (ofRealVec2 k_r) (ofRealVec2 k'_r) := by
  have hD_int := sec6_D_exp_z_integrable S.fourCurrent E z hz0 (by rwa [S.hm_eq])
  have hD_meas : Measurable S.fourCurrent.D_dens :=
    (Measure.measurable_rnDeriv S.fourCurrent.μ_D volume).ennreal_toReal
  have hD_nn : ∀ u, 0 ≤ S.fourCurrent.D_dens u := fun _ => ENNReal.toReal_nonneg
  obtain ⟨hj_sm, hj_supp, _⟩ := sec4_laplace_ampKernel S.fourCurrent.m S.fourCurrent.oddMasses
    S.fourCurrent.b S.fourCurrent.hb_sm S.fourCurrent.hb_supp
  obtain ⟨C_J_L1, hCJL1_nn, hJ_L1⟩ := sec6_smeared_L1_uniform_bound z
    (ampKernel S.fourCurrent.m S.fourCurrent.oddMasses.toList S.fourCurrent.b)
    hj_sm hj_supp S.fourCurrent.D_dens hD_meas hD_nn hD_int
  have hω_ge : ∀ v : Vec2, S.m ≤ omega S.m v := fun v => by
    unfold omega normSq2 dot2
    refine le_trans (le_of_eq (Real.sqrt_sq S.hm_pos.le).symm)
      (Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]))
  let δ : ℝ := S.m - z / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let C_K : ℝ := (2 * S.m)⁻¹ * ((2 * S.m)⁻¹ * (2 / δ))
  have hCK_nn : 0 ≤ C_K := by dsimp [C_K]; have := S.hm_pos; positivity
  have hCK : ∀ (P k_v : Vec2) (r : ℝ),
      ‖lszKernelK (z : ℂ) (comegaPlus S.m P (ofRealVec2 k_v)) (comegaMinus S.m P (ofRealVec2 k_v)) r‖ ≤ C_K :=
    fun P k_v r => lszKernelK_unif_bound_subthreshold S.m z S.hm_pos hz0 hz2m P k_v r
  have hFVal_K : ∀ P : Vec2,
      FVal S.fixedDisk (z : ℂ) P S.s (ofRealVec2 k_r) S.s' (ofRealVec2 k'_r) =
      ∫ uv : ℝ × ℝ,
        lszKernelK (z : ℂ) (comegaPlus S.m P (ofRealVec2 k_r)) (comegaMinus S.m P (ofRealVec2 k_r)) (S.s - uv.1) *
        lszKernelK (z : ℂ) (comegaPlus S.m P (ofRealVec2 k'_r)) (comegaMinus S.m P (ofRealVec2 k'_r)) (S.s' - uv.2) *
        S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r) := fun P => by
    rw [(sec6_psi_subthreshold_eq S E z hz0 hz2m P k_r k'_r).2]
    have hne1 : (z : ℂ) ≠ comegaPlus S.m P (ofRealVec2 k_r) + comegaMinus S.m P (ofRealVec2 k_r) := by
      intro heq; have hre := congrArg Complex.re heq
      rw [comegaPlus_ofReal S.m S.hm_pos, comegaMinus_ofReal S.m S.hm_pos] at hre
      simp only [Complex.add_re, Complex.ofReal_re] at hre; linarith [hω_ge (add2 (smul2 (1 / 2) P) k_r), hω_ge (sub2 (smul2 (1 / 2) P) k_r)]
    have hne2 : (z : ℂ) ≠ comegaPlus S.m P (ofRealVec2 k'_r) + comegaMinus S.m P (ofRealVec2 k'_r) := by
      intro heq; have hre := congrArg Complex.re heq
      rw [comegaPlus_ofReal S.m S.hm_pos, comegaMinus_ofReal S.m S.hm_pos] at hre
      simp only [Complex.add_re, Complex.ofReal_re] at hre; linarith [hω_ge (add2 (smul2 (1 / 2) P) k'_r), hω_ge (sub2 (smul2 (1 / 2) P) k'_r)]
    unfold LSZDoubleSystem.ADensity lszDoubleADensity
    rw [div_eq_mul_inv, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun uv => ?_)
    dsimp only
    rw [sec6_lszKernelK_eq_div_L (z : ℂ) _ _ (S.s - uv.1) hne1,
      sec6_lszKernelK_eq_div_L (z : ℂ) _ _ (S.s' - uv.2) hne2,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  simp_rw [hFVal_K, ← integral_const_mul]
  let F_Puv : Vec2 × (ℝ × ℝ) → ℂ := fun ⟨P, uv⟩ =>
    φ P * (lszKernelK (z : ℂ) (comegaPlus S.m P (ofRealVec2 k_r)) (comegaMinus S.m P (ofRealVec2 k_r)) (S.s - uv.1) *
      lszKernelK (z : ℂ) (comegaPlus S.m P (ofRealVec2 k'_r)) (comegaMinus S.m P (ofRealVec2 k'_r)) (S.s' - uv.2) *
      S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r))
  have hFP_int : Integrable F_Puv volume := by
    have hJD_m : Measurable (fun a : Vec2 × (ℝ × ℝ) =>
        S.JDens (z : ℂ) a.1 a.2.1 a.2.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)) :=
      measurable_JDens_real_mom S z k_r k'_r
    have hK1 := measurable_lszKernelK_real_mom S.m S.hm_pos k_r
      (fun _ : Vec2 × (ℝ × ℝ) => (z : ℂ)) (fun a : Vec2 × (ℝ × ℝ) => a.1) (fun a : Vec2 × (ℝ × ℝ) => S.s - a.2.1)
      measurable_const measurable_fst (measurable_const.sub measurable_snd.fst)
    have hK2 := measurable_lszKernelK_real_mom S.m S.hm_pos k'_r
      (fun _ : Vec2 × (ℝ × ℝ) => (z : ℂ)) (fun a : Vec2 × (ℝ × ℝ) => a.1) (fun a : Vec2 × (ℝ × ℝ) => S.s' - a.2.2)
      measurable_const measurable_fst (measurable_const.sub measurable_snd.snd)
    have hF_m : Measurable F_Puv := (hφ_meas.comp measurable_fst).mul ((hK1.mul hK2).mul hJD_m)
    rw [Measure.volume_eq_prod, integrable_prod_iff hF_m.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun P => ?_, ?_⟩
    · have hJD_def : (fun uv : ℝ × ℝ => S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)) =
          fun uv => ∫ p : ℝ × Vec2 × Vec2,
            Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 (ofRealVec2 k_r) (ofRealVec2 p.2.1) -
              Complex.I * cdot2 (ofRealVec2 k'_r) (ofRealVec2 p.2.2)) *
            fixedDiskCT (smearedUrsell4 (ampKernel S.fourCurrent.m S.fourCurrent.oddMasses.toList S.fourCurrent.b)
              S.fourCurrent.D_dens) p.1 P uv.1 p.2.1 uv.2 p.2.2 := rfl
      have hJP : Integrable (fun uv : ℝ × ℝ => S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)) volume := by
        rw [hJD_def]; exact (hJ_L1 P k_r k'_r).1
      refine (hJP.norm.const_mul (M_φ * (C_K * C_K))).mono'
        (hF_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (Eventually.of_forall fun uv => ?_)
      dsimp only [F_Puv]; rw [norm_mul, norm_mul, norm_mul]
      have h1 := mul_le_mul (hCK P k_r (S.s - uv.1)) (hCK P k'_r (S.s' - uv.2)) (norm_nonneg _) hCK_nn
      calc ‖φ P‖ * (‖lszKernelK (z : ℂ) (comegaPlus S.m P (ofRealVec2 k_r)) (comegaMinus S.m P (ofRealVec2 k_r)) (S.s - uv.1)‖ *
              ‖lszKernelK (z : ℂ) (comegaPlus S.m P (ofRealVec2 k'_r)) (comegaMinus S.m P (ofRealVec2 k'_r)) (S.s' - uv.2)‖ *
              ‖S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖)
          ≤ M_φ * ((C_K * C_K) * ‖S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖) := by
            gcongr; exact hφ_bd P
        _ = M_φ * (C_K * C_K) * ‖S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ := by ring
    · have hball_m : MeasurableSet (ball2 r_k) :=
        (isOpen_lt (by unfold norm2 normSq2 dot2; fun_prop) continuous_const).measurableSet
      have hball_fin : volume (ball2 r_k) < ⊤ := by
        have hsub : ball2 r_k ⊆ Set.Icc (-r_k) r_k ×ˢ Set.Icc (-r_k) r_k := fun P hP => by
          have h1 : |P.1| ≤ r_k := le_of_lt (lt_of_le_of_lt
            (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2 dot2; nlinarith [mul_self_nonneg P.1, mul_self_nonneg P.2])) hP)
          have h2 : |P.2| ≤ r_k := le_of_lt (lt_of_le_of_lt
            (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2 dot2; nlinarith [mul_self_nonneg P.1, mul_self_nonneg P.2])) hP)
          exact ⟨abs_le.mp h1, abs_le.mp h2⟩
        exact lt_of_le_of_lt (measure_mono hsub) (isCompact_Icc.prod isCompact_Icc).measure_lt_top
      have hdom : Integrable ((ball2 r_k).indicator fun _ : Vec2 => M_φ * (C_K * C_K) * C_J_L1) volume :=
        (integrable_indicator_iff hball_m).mpr (integrableOn_const hball_fin.ne)
      refine hdom.mono' hF_m.norm.aestronglyMeasurable.integral_prod_right' (Eventually.of_forall fun P => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      by_cases hP : P ∈ ball2 r_k
      · rw [Set.indicator_of_mem hP]
        have hJD_def : (fun uv : ℝ × ℝ => S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)) =
            fun uv => ∫ p : ℝ × Vec2 × Vec2,
              Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 (ofRealVec2 k_r) (ofRealVec2 p.2.1) -
                Complex.I * cdot2 (ofRealVec2 k'_r) (ofRealVec2 p.2.2)) *
              fixedDiskCT (smearedUrsell4 (ampKernel S.fourCurrent.m S.fourCurrent.oddMasses.toList S.fourCurrent.b)
                S.fourCurrent.D_dens) p.1 P uv.1 p.2.1 uv.2 p.2.2 := rfl
        obtain ⟨hJP0, hJP_bd0⟩ := hJ_L1 P k_r k'_r
        have hJP : Integrable (fun uv : ℝ × ℝ => S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)) volume := by
          rw [hJD_def]; exact hJP0
        have hJP_bd : (∫ uv : ℝ × ℝ, ‖S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖) ≤ C_J_L1 := by
          have hpt : ∀ uv : ℝ × ℝ, S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r) =
              ∫ p : ℝ × Vec2 × Vec2,
                Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 (ofRealVec2 k_r) (ofRealVec2 p.2.1) -
                  Complex.I * cdot2 (ofRealVec2 k'_r) (ofRealVec2 p.2.2)) *
                fixedDiskCT (smearedUrsell4 (ampKernel S.fourCurrent.m S.fourCurrent.oddMasses.toList S.fourCurrent.b)
                  S.fourCurrent.D_dens) p.1 P uv.1 p.2.1 uv.2 p.2.2 := fun _ => rfl
          simp_rw [hpt]; exact hJP_bd0
        calc ∫ uv : ℝ × ℝ, ‖F_Puv (P, uv)‖
            ≤ ∫ uv : ℝ × ℝ, (M_φ * (C_K * C_K)) * ‖S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hJP.norm.const_mul _)
                (Eventually.of_forall fun uv => ?_)
              dsimp only [F_Puv]; rw [norm_mul, norm_mul, norm_mul]
              have h1 := mul_le_mul (hCK P k_r (S.s - uv.1)) (hCK P k'_r (S.s' - uv.2)) (norm_nonneg _) hCK_nn
              calc ‖φ P‖ * (‖lszKernelK (z : ℂ) (comegaPlus S.m P (ofRealVec2 k_r)) (comegaMinus S.m P (ofRealVec2 k_r)) (S.s - uv.1)‖ *
                      ‖lszKernelK (z : ℂ) (comegaPlus S.m P (ofRealVec2 k'_r)) (comegaMinus S.m P (ofRealVec2 k'_r)) (S.s' - uv.2)‖ *
                      ‖S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖)
                  ≤ M_φ * ((C_K * C_K) * ‖S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖) := by
                    gcongr; exact hφ_bd P
                _ = M_φ * (C_K * C_K) * ‖S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ := by ring
          _ = (M_φ * (C_K * C_K)) * ∫ uv : ℝ × ℝ, ‖S.JDens (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ :=
              integral_const_mul _ _
          _ ≤ M_φ * (C_K * C_K) * C_J_L1 := by gcongr
      · rw [Set.indicator_of_notMem hP]
        have h0 : ∀ uv : ℝ × ℝ, ‖F_Puv (P, uv)‖ = 0 := fun uv => by simp [F_Puv, hφ_supp P hP]
        simp [h0]
  change (∫ P : Vec2, ∫ uv : ℝ × ℝ, F_Puv (P, uv)) = _
  rw [integral_integral_swap hFP_int]
  have hz_ball : (z : ℂ) ∈ Metric.ball (2 * (S.m : ℂ)) S.r₀ := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith [hclose, hruse_le]
  have hk_r0 : cnorm2 (ofRealVec2 k_r) < S.r₀ := by
    have : cnorm2 (ofRealVec2 k_r) = norm2 k_r := by unfold cnorm2 ofRealVec2 norm2 normSq2 dot2; simp [Complex.normSq_ofReal]
    rw [this]; exact lt_of_lt_of_le hkr hrk_le
  have hk'_r0 : cnorm2 (ofRealVec2 k'_r) < S.r₀ := by
    have : cnorm2 (ofRealVec2 k'_r) = norm2 k'_r := by unfold cnorm2 ofRealVec2 norm2 normSq2 dot2; simp [Complex.normSq_ofReal]
    rw [this]; exact lt_of_lt_of_le hk'r hrk_le
  have hfixed_uv : ∀ uv : ℝ × ℝ,
      (∫ P : Vec2, F_Puv (P, uv)) =
      (∫ P : Vec2,
        (φ P * lszKernelK (z : ℂ) (comegaPlus S.m P (ofRealVec2 k_r)) (comegaMinus S.m P (ofRealVec2 k_r)) (S.s - uv.1) *
          lszKernelK (z : ℂ) (comegaPlus S.m P (ofRealVec2 k'_r)) (comegaMinus S.m P (ofRealVec2 k'_r)) (S.s' - uv.2)) *
        S.R_J (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r) ∂S.μ_R) +
      (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
        (φ q.2 * lszKernelK (z : ℂ) (comegaPlus S.m q.2 (ofRealVec2 k_r)) (comegaMinus S.m q.2 (ofRealVec2 k_r)) (S.s - uv.1) *
          lszKernelK (z : ℂ) (comegaPlus S.m q.2 (ofRealVec2 k'_r)) (comegaMinus S.m q.2 (ofRealVec2 k'_r)) (S.s' - uv.2)) *
        S.ν_J q uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r) / ((q.1 : ℂ) - (z : ℂ)) ∂S.μ_S) := fun uv => by
    let ψ : Vec2 → ℂ := fun P =>
      φ P * lszKernelK (z : ℂ) (comegaPlus S.m P (ofRealVec2 k_r)) (comegaMinus S.m P (ofRealVec2 k_r)) (S.s - uv.1) *
        lszKernelK (z : ℂ) (comegaPlus S.m P (ofRealVec2 k'_r)) (comegaMinus S.m P (ofRealVec2 k'_r)) (S.s' - uv.2)
    have hψ_m : Measurable ψ :=
      (hφ_meas.mul (measurable_lszKernelK_real_mom S.m S.hm_pos k_r
        (fun _ : Vec2 => (z : ℂ)) (fun P : Vec2 => P) (fun _ : Vec2 => S.s - uv.1)
        measurable_const measurable_id measurable_const)).mul
      (measurable_lszKernelK_real_mom S.m S.hm_pos k'_r
        (fun _ : Vec2 => (z : ℂ)) (fun P : Vec2 => P) (fun _ : Vec2 => S.s' - uv.2)
        measurable_const measurable_id measurable_const)
    have hψ_bd : ∀ P : Vec2, ‖ψ P‖ ≤ M_φ * C_K * C_K := fun P => by
      dsimp only [ψ]; rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hφ_bd P) (hCK P k_r _) (norm_nonneg _) hMφ) (hCK P k'_r _) (norm_nonneg _) (by positivity)
    have hψ_supp : ∀ P : Vec2, ¬ norm2 P < S.fixedDisk.rP → ψ P = 0 := fun P hP => by
      dsimp only [ψ]; rw [hφ_supp P (fun hlt => hP (lt_of_lt_of_le (lt_of_lt_of_le hlt hrk_le) S.hr₀_le)), zero_mul, zero_mul]
    have hz_norm : ‖(z : ℂ) - (2 * S.m : ℂ)‖ < S.r₀ := by
      have h1 := Metric.mem_ball.mp hz_ball; rwa [Complex.dist_eq] at h1
    have him0 : ∀ v : Vec2, imNorm2 (ofRealVec2 v) < S.r₀ := fun v => by
      unfold imNorm2 ofRealVec2 norm2 normSq2 dot2; simp [S.hr₀]
    obtain ⟨_, hid⟩ := S.hradius.2.2.2.2.2.2 (z : ℂ) uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)
      hz_norm (by simpa using hz2m) (him0 k_r) (him0 k'_r)
    have hrep := hid ψ hψ_m ⟨M_φ * C_K * C_K, hψ_bd⟩ hψ_supp
    have hcongr : (∫ P : Vec2, F_Puv (P, uv)) =
        ∫ P in ball2 S.fixedDisk.rP, ψ P * S.fixedDisk.JVal (z : ℂ) P uv.1 (ofRealVec2 k_r) uv.2 (ofRealVec2 k'_r) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun P hP => by
        rw [hψ_supp P hP, zero_mul])]
      exact integral_congr_ae (Eventually.of_forall fun P => by dsimp only [F_Puv, ψ, LSZDoubleSystem.JDens]; ring)
    rw [hcongr, hrep]; rfl
  simp_rw [hfixed_uv]
  have h2d_exp : Integrable (fun uv : ℝ × ℝ => Real.exp (-S.c_J * (|uv.1| + |uv.2|))) volume :=
    ((integrable_exp_neg_abs_1d S.hcJ).mul_prod (integrable_exp_neg_abs_1d S.hcJ)).congr
      (Eventually.of_forall fun uv => by dsimp only; rw [← Real.exp_add]; congr 1; ring)
  have hR_uv_int : Integrable (fun uv : ℝ × ℝ => ∫ P : Vec2,
      (φ P * lszKernelK (z : ℂ) (comegaPlus S.m P (ofRealVec2 k_r)) (comegaMinus S.m P (ofRealVec2 k_r)) (S.s - uv.1) *
        lszKernelK (z : ℂ) (comegaPlus S.m P (ofRealVec2 k'_r)) (comegaMinus S.m P (ofRealVec2 k'_r)) (S.s' - uv.2)) *
      S.R_J (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r) ∂S.μ_R) volume := by
    have hR_m : Measurable (fun a : (ℝ × ℝ) × Vec2 =>
        S.R_J (z : ℂ) a.2 a.1.1 a.1.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)) :=
      S.hR_meas.comp (show Measurable (fun a : (ℝ × ℝ) × Vec2 =>
          ((z : ℂ), a.2, a.1.1, a.1.2, ofRealVec2 k_r, ofRealVec2 k'_r)) from
        measurable_const.prodMk (measurable_snd.prodMk
          (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk (measurable_const.prodMk measurable_const)))))
    have hK1_r := measurable_lszKernelK_real_mom S.m S.hm_pos k_r
      (fun _ : (ℝ × ℝ) × Vec2 => (z : ℂ)) (fun a : (ℝ × ℝ) × Vec2 => a.2) (fun a : (ℝ × ℝ) × Vec2 => S.s - a.1.1)
      measurable_const measurable_snd (measurable_const.sub measurable_fst.fst)
    have hK2_r := measurable_lszKernelK_real_mom S.m S.hm_pos k'_r
      (fun _ : (ℝ × ℝ) × Vec2 => (z : ℂ)) (fun a : (ℝ × ℝ) × Vec2 => a.2) (fun a : (ℝ × ℝ) × Vec2 => S.s' - a.1.2)
      measurable_const measurable_snd (measurable_const.sub measurable_fst.snd)
    have htot : Measurable (fun a : (ℝ × ℝ) × Vec2 =>
        (φ a.2 * lszKernelK (z : ℂ) (comegaPlus S.m a.2 (ofRealVec2 k_r)) (comegaMinus S.m a.2 (ofRealVec2 k_r)) (S.s - a.1.1) *
          lszKernelK (z : ℂ) (comegaPlus S.m a.2 (ofRealVec2 k'_r)) (comegaMinus S.m a.2 (ofRealVec2 k'_r)) (S.s' - a.1.2)) *
        S.R_J (z : ℂ) a.2 a.1.1 a.1.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)) :=
      (((hφ_meas.comp measurable_snd).mul hK1_r).mul hK2_r).mul hR_m
    refine (h2d_exp.const_mul (M_φ * C_K * C_K * S.C_J)).mono'
      htot.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall fun uv => ?_)
    obtain ⟨hRi, hRbd⟩ := (S.hR_props (ofRealVec2 k_r) (ofRealVec2 k'_r) hk_r0 hk'_r0).2.2 (z : ℂ) hz_ball uv.1 uv.2
    calc ‖∫ P : Vec2, _ ∂S.μ_R‖
        ≤ ∫ P : Vec2, ‖(φ P * lszKernelK (z : ℂ) (comegaPlus S.m P (ofRealVec2 k_r)) (comegaMinus S.m P (ofRealVec2 k_r)) (S.s - uv.1) *
          lszKernelK (z : ℂ) (comegaPlus S.m P (ofRealVec2 k'_r)) (comegaMinus S.m P (ofRealVec2 k'_r)) (S.s' - uv.2)) *
          S.R_J (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ ∂S.μ_R := norm_integral_le_integral_norm _
      _ ≤ ∫ P : Vec2, (M_φ * C_K * C_K) * ‖S.R_J (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ ∂S.μ_R := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hRi.norm.const_mul _)
            (Eventually.of_forall fun P => ?_)
          dsimp only
          rw [norm_mul, norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul (hφ_bd P) (hCK P k_r _) (norm_nonneg _) hMφ) (hCK P k'_r _) (norm_nonneg _) (by positivity))
            (norm_nonneg _)
      _ = (M_φ * C_K * C_K) * ∫ P : Vec2, ‖S.R_J (z : ℂ) P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ ∂S.μ_R := integral_const_mul _ _
      _ ≤ (M_φ * C_K * C_K) * (S.C_J * Real.exp (-S.c_J * (|uv.1| + |uv.2|))) := by gcongr
      _ = M_φ * C_K * C_K * S.C_J * Real.exp (-S.c_J * (|uv.1| + |uv.2|)) := by ring
  have hS_uv_int : Integrable (fun uv : ℝ × ℝ => ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
      (φ q.2 * lszKernelK (z : ℂ) (comegaPlus S.m q.2 (ofRealVec2 k_r)) (comegaMinus S.m q.2 (ofRealVec2 k_r)) (S.s - uv.1) *
        lszKernelK (z : ℂ) (comegaPlus S.m q.2 (ofRealVec2 k'_r)) (comegaMinus S.m q.2 (ofRealVec2 k'_r)) (S.s' - uv.2)) *
      S.ν_J q uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r) / ((q.1 : ℂ) - (z : ℂ)) ∂S.μ_S) volume := by
    have hν_m : Measurable (fun a : (ℝ × ℝ) × (ℝ × Vec2) =>
        S.ν_J a.2 a.1.1 a.1.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)) :=
      S.hν_meas.comp (show Measurable (fun a : (ℝ × ℝ) × (ℝ × Vec2) =>
          (a.2, a.1.1, a.1.2, ofRealVec2 k_r, ofRealVec2 k'_r)) from
        measurable_snd.prodMk (measurable_fst.fst.prodMk
          (measurable_fst.snd.prodMk (measurable_const.prodMk measurable_const))))
    have hK1_s := measurable_lszKernelK_real_mom S.m S.hm_pos k_r
      (fun _ : (ℝ × ℝ) × (ℝ × Vec2) => (z : ℂ)) (fun a : (ℝ × ℝ) × (ℝ × Vec2) => a.2.2) (fun a : (ℝ × ℝ) × (ℝ × Vec2) => S.s - a.1.1)
      measurable_const measurable_snd.snd (measurable_const.sub measurable_fst.fst)
    have hK2_s := measurable_lszKernelK_real_mom S.m S.hm_pos k'_r
      (fun _ : (ℝ × ℝ) × (ℝ × Vec2) => (z : ℂ)) (fun a : (ℝ × ℝ) × (ℝ × Vec2) => a.2.2) (fun a : (ℝ × ℝ) × (ℝ × Vec2) => S.s' - a.1.2)
      measurable_const measurable_snd.snd (measurable_const.sub measurable_fst.snd)
    have htot : Measurable (fun a : (ℝ × ℝ) × (ℝ × Vec2) =>
        (φ a.2.2 * lszKernelK (z : ℂ) (comegaPlus S.m a.2.2 (ofRealVec2 k_r)) (comegaMinus S.m a.2.2 (ofRealVec2 k_r)) (S.s - a.1.1) *
          lszKernelK (z : ℂ) (comegaPlus S.m a.2.2 (ofRealVec2 k'_r)) (comegaMinus S.m a.2.2 (ofRealVec2 k'_r)) (S.s' - a.1.2)) *
        S.ν_J a.2 a.1.1 a.1.2 (ofRealVec2 k_r) (ofRealVec2 k'_r) / ((a.2.1 : ℂ) - (z : ℂ))) :=
      ((((hφ_meas.comp measurable_snd.snd).mul hK1_s).mul hK2_s).mul hν_m).div
        ((Complex.continuous_ofReal.measurable.comp measurable_snd.fst).sub measurable_const)
    have hgap_z : 0 < 2 * S.m - z := by linarith
    refine (h2d_exp.const_mul (M_φ * C_K * C_K / (2 * S.m - z) * S.C_J)).mono'
      htot.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall fun uv => ?_)
    obtain ⟨hνi, hνbd⟩ := (S.hν_props (ofRealVec2 k_r) (ofRealVec2 k'_r) hk_r0 hk'_r0).2 uv.1 uv.2
    calc ‖∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), _ ∂S.μ_S‖
        ≤ ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
          ‖(φ q.2 * lszKernelK (z : ℂ) (comegaPlus S.m q.2 (ofRealVec2 k_r)) (comegaMinus S.m q.2 (ofRealVec2 k_r)) (S.s - uv.1) *
            lszKernelK (z : ℂ) (comegaPlus S.m q.2 (ofRealVec2 k'_r)) (comegaMinus S.m q.2 (ofRealVec2 k'_r)) (S.s' - uv.2)) *
          S.ν_J q uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r) / ((q.1 : ℂ) - (z : ℂ))‖ ∂S.μ_S := norm_integral_le_integral_norm _
      _ ≤ ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
          (M_φ * C_K * C_K / (2 * S.m - z)) * ‖S.ν_J q uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ ∂S.μ_S := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hνi.norm.const_mul _) ?_
          filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq
          rw [norm_div, norm_mul, norm_mul, norm_mul]
          have hden : 2 * S.m - z ≤ ‖(q.1 : ℂ) - (z : ℂ)‖ := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hq.1.1])]
            linarith [hq.1.1]
          have hnum : ‖φ q.2‖ * ‖lszKernelK (z : ℂ) (comegaPlus S.m q.2 (ofRealVec2 k_r)) (comegaMinus S.m q.2 (ofRealVec2 k_r)) (S.s - uv.1)‖ *
              ‖lszKernelK (z : ℂ) (comegaPlus S.m q.2 (ofRealVec2 k'_r)) (comegaMinus S.m q.2 (ofRealVec2 k'_r)) (S.s' - uv.2)‖ ≤
              M_φ * C_K * C_K :=
            mul_le_mul (mul_le_mul (hφ_bd q.2) (hCK q.2 k_r _) (norm_nonneg _) hMφ) (hCK q.2 k'_r _) (norm_nonneg _) (by positivity)
          calc ‖φ q.2‖ * _ * _ * ‖S.ν_J q uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ / ‖(q.1 : ℂ) - (z : ℂ)‖
              = (‖φ q.2‖ * _ * _ / ‖(q.1 : ℂ) - (z : ℂ)‖) * ‖S.ν_J q uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ := by ring
            _ ≤ (M_φ * C_K * C_K / (2 * S.m - z)) * ‖S.ν_J q uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ :=
                mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hnum hgap_z hden) (norm_nonneg _)
      _ = (M_φ * C_K * C_K / (2 * S.m - z)) * ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2),
            ‖S.ν_J q uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ ∂S.μ_S := integral_const_mul _ _
      _ ≤ (M_φ * C_K * C_K / (2 * S.m - z)) * (S.C_J * Real.exp (-S.c_J * (|uv.1| + |uv.2|))) := by gcongr
      _ = M_φ * C_K * C_K / (2 * S.m - z) * S.C_J * Real.exp (-S.c_J * (|uv.1| + |uv.2|)) := by ring
  rw [integral_add hR_uv_int hS_uv_int]; rfl

/-- **Lemma 6.1, clause (c), part 2:** `z ↦ S.FTest z φ (ofRealVec2 k_r) (ofRealVec2 k'_r)` is
holomorphic (`DifferentiableOn ℂ`) on `slitDisk (2 * S.m) r'` for real `k_r, k'_r` in `ball2 r_k`
and bounded measurable `φ` supported in `ball2 r_k`. -/
theorem sec6_FTest_holo_slitDisk (S : LSZDoubleSystem) :
    ∃ (r_k r' : ℝ), 0 < r_k ∧ r_k ≤ S.r₀ ∧ 0 < r' ∧ r' ≤ S.r₀ ∧
      ∀ (k_r k'_r : Vec2), norm2 k_r < r_k → norm2 k'_r < r_k →
      ∀ (φ : Vec2 → ℂ) (M_φ : ℝ), 0 ≤ M_φ → Measurable φ →
        (∀ P : Vec2, ‖φ P‖ ≤ M_φ) → (∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0) →
        DifferentiableOn ℂ (fun z => S.FTest z φ (ofRealVec2 k_r) (ofRealVec2 k'_r))
          (slitDisk (2 * S.m) r') := by
  have hm_pos := S.hm_pos
  have hcJ_pos := S.hcJ
  have hCJ_pos := S.hCJ
  obtain ⟨δ_L, C_L, hδL_pos, hCL_pos, hL_bd⟩ :=
    sec6_lsz_kernel_holo_and_bound.2 S.m (S.c_J / 4) hm_pos (by positivity)
  let δ : ℝ := min δ_L (S.m / 4)
  have hδ_pos : 0 < δ := lt_min hδL_pos (by positivity)
  obtain ⟨r_ω, hrω_pos, hω_near⟩ := sec6_comega_near_rest hm_pos hδ_pos
  let r_k : ℝ := min r_ω S.r₀
  let r' : ℝ := min δ S.r₀
  have hrk_pos : 0 < r_k := lt_min hrω_pos S.hr₀
  have hr'_pos : 0 < r' := lt_min hδ_pos S.hr₀
  refine ⟨r_k, r', hrk_pos, min_le_right _ _, hr'_pos, min_le_right _ _,
    fun k_r k'_r hkr hk'r φ M_φ hMφ hφ_meas hφ_bd hφ_supp => ?_⟩
  have hcnorm : ∀ v : Vec2, cnorm2 (ofRealVec2 v) = norm2 v := fun v => by
    unfold cnorm2 ofRealVec2 norm2 normSq2 dot2; simp [Complex.normSq_ofReal]
  have hk_r0 : cnorm2 (ofRealVec2 k_r) < S.r₀ := by rw [hcnorm]; exact lt_of_lt_of_le hkr (min_le_right _ _)
  have hk'_r0 : cnorm2 (ofRealVec2 k'_r) < S.r₀ := by rw [hcnorm]; exact lt_of_lt_of_le hk'r (min_le_right _ _)
  have hω_ge : ∀ v : Vec2, S.m ≤ omega S.m v := fun v => by
    unfold omega normSq2 dot2
    refine le_trans (le_of_eq (Real.sqrt_sq hm_pos.le).symm)
      (Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]))
  intro z₀ hz₀
  have hz₀_dist : ‖z₀ - ((2 * S.m : ℝ) : ℂ)‖ < r' := by
    have h1 := Metric.mem_ball.mp hz₀.1; rwa [Complex.dist_eq] at h1
  have hgap0 : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ t : ℝ, 2 * S.m ≤ t → ε₀ ≤ ‖(t : ℂ) - z₀‖ := by
    by_cases him : z₀.im ≠ 0
    · refine ⟨|z₀.im|, abs_pos.mpr him, fun t _ => ?_⟩
      have : |((t : ℂ) - z₀).im| = |z₀.im| := by simp
      rw [← this]; exact Complex.abs_im_le_norm _
    · push Not at him
      have hre : z₀.re < 2 * S.m := by
        by_contra hge; push Not at hge; exact hz₀.2 ⟨him, hge⟩
      refine ⟨2 * S.m - z₀.re, by linarith, fun t ht => ?_⟩
      have h1 : 2 * S.m - z₀.re ≤ |((t : ℂ) - z₀).re| := by
        simp only [Complex.sub_re, Complex.ofReal_re]; exact le_trans (by linarith) (le_abs_self _)
      exact h1.trans (Complex.abs_re_le_norm _)
  obtain ⟨ε₀, hε₀_pos, hgap_z0⟩ := hgap0
  let R_big : ℝ := min ((r' - ‖z₀ - ((2 * S.m : ℝ) : ℂ)‖) / 2) (ε₀ / 2)
  have hR_big : 0 < R_big := lt_min (by linarith) (half_pos hε₀_pos)
  have hball_sub_r' : ∀ w ∈ Metric.ball z₀ R_big, w ∈ Metric.ball ((2 * S.m : ℝ) : ℂ) r' := fun w hw => by
    rw [Metric.mem_ball, Complex.dist_eq] at hw ⊢
    have htri := norm_add_le (w - z₀) (z₀ - ((2 * S.m : ℝ) : ℂ))
    rw [sub_add_sub_cancel] at htri
    linarith [min_le_left ((r' - ‖z₀ - ((2 * S.m : ℝ) : ℂ)‖) / 2) (ε₀ / 2)]
  have hball_gap : ∀ w ∈ Metric.ball z₀ R_big, ∀ t : ℝ, 2 * S.m ≤ t → ε₀ / 2 ≤ ‖(t : ℂ) - w‖ := fun w hw t ht => by
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have htri := norm_sub_norm_le ((t : ℂ) - z₀) (w - z₀)
    rw [sub_sub_sub_cancel_right] at htri
    linarith [hgap_z0 t ht, min_le_right ((r' - ‖z₀ - ((2 * S.m : ℝ) : ℂ)‖) / 2) (ε₀ / 2)]
  have hball_sub_r0 : Metric.ball z₀ R_big ⊆ Metric.ball (2 * (S.m : ℂ)) S.r₀ := fun w hw => by
    have h1 := hball_sub_r' w hw
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at h1
    exact Metric.ball_subset_ball (min_le_right _ _) h1
  have hL_unif : ∀ (s₀ u : ℝ) (w : ℂ), w ∈ Metric.ball z₀ R_big → ∀ (P kv : Vec2),
      norm2 P < r_k → norm2 kv < r_k →
      ‖lszKernelL w (comegaPlus S.m P (ofRealVec2 kv)) (comegaMinus S.m P (ofRealVec2 kv)) (s₀ - u)‖ ≤
        (C_L * (1 + |s₀| + 4 / S.c_J) * Real.exp ((S.c_J / 4) * |s₀|)) * Real.exp ((S.c_J / 2) * |u|) := by
    intro s₀ u w hw P kv hP hkv
    have hnear := hω_near P (ofRealVec2 kv) (lt_of_lt_of_le hP (min_le_left _ _))
      (by rw [hcnorm]; exact lt_of_lt_of_le hkv (min_le_left _ _))
    have hw_δ : ‖w - (2 * (S.m : ℂ))‖ < δ_L := by
      have h1 := Metric.mem_ball.mp (hball_sub_r' w hw)
      rw [Complex.dist_eq, Complex.ofReal_mul, Complex.ofReal_ofNat] at h1
      exact lt_of_lt_of_le h1 ((min_le_left _ _).trans (min_le_left _ _))
    have hb := hL_bd w _ _ (s₀ - u) hw_δ (lt_of_lt_of_le hnear.1 (min_le_left _ _))
      (lt_of_lt_of_le hnear.2.1 (min_le_left _ _))
    have habs : (1 + |s₀ - u|) * Real.exp ((S.c_J / 4) * |s₀ - u|) ≤
        ((1 + |s₀| + 4 / S.c_J) * Real.exp ((S.c_J / 4) * |s₀|)) * Real.exp ((S.c_J / 2) * |u|) := by
      have htri : |s₀ - u| ≤ |s₀| + |u| := abs_sub s₀ u
      have hlin : |u| ≤ (4 / S.c_J) * Real.exp ((S.c_J / 4) * |u|) := by
        have h1 := Real.add_one_le_exp ((S.c_J / 4) * |u|)
        have h2 : (S.c_J / 4) * |u| ≤ Real.exp ((S.c_J / 4) * |u|) := by linarith
        calc |u| = (4 / S.c_J) * ((S.c_J / 4) * |u|) := by field_simp [hcJ_pos.ne']
          _ ≤ (4 / S.c_J) * Real.exp ((S.c_J / 4) * |u|) := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h1_le : 1 ≤ Real.exp ((S.c_J / 4) * |u|) := Real.one_le_exp (by positivity)
      have hpoly : 1 + |s₀ - u| ≤ (1 + |s₀| + 4 / S.c_J) * Real.exp ((S.c_J / 4) * |u|) := by
        have hbase : 1 + |s₀| ≤ (1 + |s₀|) * Real.exp ((S.c_J / 4) * |u|) :=
          le_mul_of_one_le_right (by positivity) h1_le
        linarith
      calc (1 + |s₀ - u|) * Real.exp ((S.c_J / 4) * |s₀ - u|)
          ≤ ((1 + |s₀| + 4 / S.c_J) * Real.exp ((S.c_J / 4) * |u|)) * Real.exp ((S.c_J / 4) * (|s₀| + |u|)) :=
            mul_le_mul hpoly (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri (by positivity)))
              (Real.exp_pos _).le (by positivity)
        _ = ((1 + |s₀| + 4 / S.c_J) * Real.exp ((S.c_J / 4) * |s₀|)) * Real.exp ((S.c_J / 2) * |u|) := by
            rw [mul_add, Real.exp_add]
            have h2e : Real.exp ((S.c_J / 4) * |u|) * Real.exp ((S.c_J / 4) * |u|) = Real.exp ((S.c_J / 2) * |u|) := by
              rw [← Real.exp_add]; congr 1; ring
            calc _ = ((1 + |s₀| + 4 / S.c_J) * Real.exp ((S.c_J / 4) * |s₀|)) *
                  (Real.exp ((S.c_J / 4) * |u|) * Real.exp ((S.c_J / 4) * |u|)) := by ring
              _ = _ := by rw [h2e]
    calc ‖lszKernelL w _ _ (s₀ - u)‖
        ≤ C_L * (1 + |s₀ - u|) * Real.exp ((S.c_J / 4) * |s₀ - u|) := hb
      _ = C_L * ((1 + |s₀ - u|) * Real.exp ((S.c_J / 4) * |s₀ - u|)) := by ring
      _ ≤ C_L * (((1 + |s₀| + 4 / S.c_J) * Real.exp ((S.c_J / 4) * |s₀|)) * Real.exp ((S.c_J / 2) * |u|)) :=
          mul_le_mul_of_nonneg_left habs hCL_pos.le
      _ = _ := by ring
  have hK_holo : ∀ (P kv : Vec2) (r : ℝ), norm2 P < r_k → norm2 kv < r_k →
      DifferentiableOn ℂ (fun w => lszKernelK w (comegaPlus S.m P (ofRealVec2 kv))
        (comegaMinus S.m P (ofRealVec2 kv)) r) (Metric.ball z₀ R_big) := by
    intro P kv r hP hkv
    have hge : 2 * S.m ≤ omega S.m (add2 (smul2 (1 / 2) P) kv) + omega S.m (sub2 (smul2 (1 / 2) P) kv) := by
      linarith [hω_ge (add2 (smul2 (1 / 2) P) kv), hω_ge (sub2 (smul2 (1 / 2) P) kv)]
    have hsum : ((omega S.m (add2 (smul2 (1 / 2) P) kv) + omega S.m (sub2 (smul2 (1 / 2) P) kv) : ℝ) : ℂ) =
        comegaPlus S.m P (ofRealVec2 kv) + comegaMinus S.m P (ofRealVec2 kv) := by
      rw [comegaPlus_ofReal S.m hm_pos, comegaMinus_ofReal S.m hm_pos]; push_cast; ring
    have heq_on : Set.EqOn (fun w => lszKernelK w (comegaPlus S.m P (ofRealVec2 kv))
        (comegaMinus S.m P (ofRealVec2 kv)) r)
        (fun w => lszKernelL w (comegaPlus S.m P (ofRealVec2 kv))
          (comegaMinus S.m P (ofRealVec2 kv)) r /
          (comegaPlus S.m P (ofRealVec2 kv) + comegaMinus S.m P (ofRealVec2 kv) - w)) (Metric.ball z₀ R_big) := by
      intro w hw
      have hne : w ≠ comegaPlus S.m P (ofRealVec2 kv) + comegaMinus S.m P (ofRealVec2 kv) := fun h0 => by
        have hgap := hball_gap w hw _ hge; rw [hsum, h0, sub_self, norm_zero] at hgap; linarith
      exact sec6_lszKernelK_eq_div_L w _ _ r hne
    refine (DifferentiableOn.div ?_ ((differentiableOn_const _).sub differentiableOn_id) ?_).congr heq_on
    · refine (sec6_lsz_kernel_holo_and_bound.1 _ _ r).mono fun w hw h0 => ?_
      have hre := congrArg Complex.re h0
      rw [Complex.neg_re, comegaPlus_ofReal S.m hm_pos, comegaMinus_ofReal S.m hm_pos] at hre
      simp only [Complex.add_re, Complex.ofReal_re] at hre
      have hw1 := Metric.mem_ball.mp (hball_sub_r' w hw)
      rw [Complex.dist_eq] at hw1
      have hre_w : |w.re - 2 * S.m| < r' := by
        simpa [Complex.sub_re] using lt_of_le_of_lt (Complex.abs_re_le_norm (w - ((2 * S.m : ℝ) : ℂ))) hw1
      have hr'_le : r' ≤ S.m / 4 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [(abs_lt.mp hre_w).1, hω_ge (add2 (smul2 (1 / 2) P) kv), hω_ge (sub2 (smul2 (1 / 2) P) kv)]
    · intro w hw h0
      have hgap := hball_gap w hw _ hge; rw [hsum, h0, norm_zero] at hgap; linarith
  let N_s : ℝ := C_L * (1 + |S.s| + 4 / S.c_J) * Real.exp ((S.c_J / 4) * |S.s|)
  let N_s' : ℝ := C_L * (1 + |S.s'| + 4 / S.c_J) * Real.exp ((S.c_J / 4) * |S.s'|)
  have hNs_nn : 0 ≤ N_s := by dsimp [N_s]; positivity
  have hNs'_nn : 0 ≤ N_s' := by dsimp [N_s']; positivity
  have h2d_half : Integrable (fun uv : ℝ × ℝ => Real.exp (-(S.c_J / 2) * (|uv.1| + |uv.2|))) volume :=
    ((integrable_exp_neg_abs_1d (half_pos hcJ_pos)).mul_prod (integrable_exp_neg_abs_1d (half_pos hcJ_pos))).congr
      (Eventually.of_forall fun uv => by dsimp only; rw [← Real.exp_add]; congr 1; ring)
  let I_half : ℝ := ∫ uv : ℝ × ℝ, Real.exp (-(S.c_J / 2) * (|uv.1| + |uv.2|))
  have hIhalf_nn : 0 ≤ I_half := integral_nonneg fun _ => (Real.exp_pos _).le
  -- Shared bound for `‖lszKernelK w (ω₁ P) (ω₂ P) (s₀ - u₀)‖` on `ball z₀ R_big`:
  have hK_le : ∀ (w : ℂ), w ∈ Metric.ball z₀ R_big → ∀ (P kv : Vec2) (s₀ u₀ : ℝ),
      norm2 P < r_k → norm2 kv < r_k →
      ‖lszKernelK w (comegaPlus S.m P (ofRealVec2 kv)) (comegaMinus S.m P (ofRealVec2 kv)) (s₀ - u₀)‖ ≤
      (C_L * (1 + |s₀| + 4 / S.c_J) * Real.exp ((S.c_J / 4) * |s₀|) / (ε₀ / 2)) * Real.exp ((S.c_J / 2) * |u₀|) := by
    intro w hw P kv s₀ u₀ hP hkv
    have hge : 2 * S.m ≤ omega S.m (add2 (smul2 (1 / 2) P) kv) + omega S.m (sub2 (smul2 (1 / 2) P) kv) := by
      linarith [hω_ge (add2 (smul2 (1 / 2) P) kv), hω_ge (sub2 (smul2 (1 / 2) P) kv)]
    have hsum : ((omega S.m (add2 (smul2 (1 / 2) P) kv) + omega S.m (sub2 (smul2 (1 / 2) P) kv) : ℝ) : ℂ) =
        comegaPlus S.m P (ofRealVec2 kv) + comegaMinus S.m P (ofRealVec2 kv) := by
      rw [comegaPlus_ofReal S.m hm_pos, comegaMinus_ofReal S.m hm_pos]; push_cast; ring
    have hgap := hball_gap w hw _ hge; rw [hsum] at hgap
    have hne : w ≠ comegaPlus S.m P (ofRealVec2 kv) + comegaMinus S.m P (ofRealVec2 kv) := fun h0 => by
      rw [h0, sub_self, norm_zero] at hgap; linarith
    rw [sec6_lszKernelK_eq_div_L w _ _ (s₀ - u₀) hne, norm_div]
    have hL := hL_unif s₀ u₀ w hw P kv hP hkv
    calc ‖lszKernelL w _ _ (s₀ - u₀)‖ / ‖comegaPlus S.m P (ofRealVec2 kv) + comegaMinus S.m P (ofRealVec2 kv) - w‖
        ≤ ((C_L * (1 + |s₀| + 4 / S.c_J) * Real.exp ((S.c_J / 4) * |s₀|)) * Real.exp ((S.c_J / 2) * |u₀|)) / (ε₀ / 2) :=
          div_le_div₀ (by positivity) hL (half_pos hε₀_pos) hgap
      _ = _ := by ring
  -- Term 1 (`R_J`)
  let FR : ℂ → ((ℝ × ℝ) × Vec2) → ℂ := fun w x =>
    φ x.2 * lszKernelK w (comegaPlus S.m x.2 (ofRealVec2 k_r)) (comegaMinus S.m x.2 (ofRealVec2 k_r)) (S.s - x.1.1) *
      lszKernelK w (comegaPlus S.m x.2 (ofRealVec2 k'_r)) (comegaMinus S.m x.2 (ofRealVec2 k'_r)) (S.s' - x.1.2) *
      S.R_J w x.2 x.1.1 x.1.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)
  have hFR_meas : Measurable (fun p : ℂ × ((ℝ × ℝ) × Vec2) => FR p.1 p.2) :=
    (((hφ_meas.comp measurable_snd.snd).mul
      (measurable_lszKernelK_real_mom S.m hm_pos k_r
        (fun p : ℂ × ((ℝ × ℝ) × Vec2) => p.1) (fun p => p.2.2) (fun p => S.s - p.2.1.1)
        measurable_fst measurable_snd.snd (measurable_const.sub measurable_snd.fst.fst))).mul
      (measurable_lszKernelK_real_mom S.m hm_pos k'_r
        (fun p : ℂ × ((ℝ × ℝ) × Vec2) => p.1) (fun p => p.2.2) (fun p => S.s' - p.2.1.2)
        measurable_fst measurable_snd.snd (measurable_const.sub measurable_snd.fst.snd))).mul
      (S.hR_meas.comp (measurable_fst.prodMk (measurable_snd.snd.prodMk
        (measurable_snd.fst.fst.prodMk (measurable_snd.fst.snd.prodMk (measurable_const.prodMk measurable_const))))))
  have hFR_int : ∀ w ∈ Metric.ball z₀ R_big, Integrable (FR w) (volume.prod S.μ_R) ∧
      ∫ x : (ℝ × ℝ) × Vec2, ‖FR w x‖ ∂(volume.prod S.μ_R) ≤ M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) * S.C_J * I_half := by
    intro w hw
    have hw_r0 := hball_sub_r0 hw
    have hFR_m : Measurable (FR w) := hFR_meas.comp (measurable_const.prodMk measurable_id)
    have hbound_uv : ∀ uv : ℝ × ℝ, Integrable (fun P : Vec2 => FR w (uv, P)) S.μ_R ∧
        ∫ P : Vec2, ‖FR w (uv, P)‖ ∂S.μ_R ≤
          (M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) * S.C_J) * Real.exp (-(S.c_J / 2) * (|uv.1| + |uv.2|)) := fun uv => by
      obtain ⟨hRi, hRbd⟩ := (S.hR_props (ofRealVec2 k_r) (ofRealVec2 k'_r) hk_r0 hk'_r0).2.2 w hw_r0 uv.1 uv.2
      have hpt : ∀ P : Vec2, ‖FR w (uv, P)‖ ≤
          (M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) * Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|))) *
          ‖S.R_J w P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ := fun P => by
        by_cases hP : norm2 P < r_k
        · dsimp only [FR]; rw [norm_mul, norm_mul, norm_mul]
          have hk1 := hK_le w hw P k_r S.s uv.1 hP hkr
          have hk2 := hK_le w hw P k'_r S.s' uv.2 hP hk'r
          calc ‖φ P‖ * ‖lszKernelK w _ _ (S.s - uv.1)‖ * ‖lszKernelK w _ _ (S.s' - uv.2)‖ * ‖S.R_J w P uv.1 uv.2 _ _‖
              ≤ M_φ * ((N_s / (ε₀ / 2)) * Real.exp ((S.c_J / 2) * |uv.1|)) *
                ((N_s' / (ε₀ / 2)) * Real.exp ((S.c_J / 2) * |uv.2|)) * ‖S.R_J w P uv.1 uv.2 _ _‖ := by
                gcongr; exact hφ_bd P
            _ = _ := by rw [mul_add, Real.exp_add]; ring
        · simp [FR, hφ_supp P hP]; positivity
      have hi : Integrable (fun P : Vec2 => FR w (uv, P)) S.μ_R :=
        (hRi.norm.const_mul _).mono' (hFR_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Eventually.of_forall hpt)
      refine ⟨hi, ?_⟩
      calc ∫ P : Vec2, ‖FR w (uv, P)‖ ∂S.μ_R
          ≤ ∫ P : Vec2, (M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) * Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|))) *
              ‖S.R_J w P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ ∂S.μ_R :=
            integral_mono hi.norm (hRi.norm.const_mul _) hpt
        _ = (M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) * Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|))) *
              ∫ P : Vec2, ‖S.R_J w P uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ ∂S.μ_R := integral_const_mul _ _
        _ ≤ (M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) * Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|))) *
              (S.C_J * Real.exp (-S.c_J * (|uv.1| + |uv.2|))) := by gcongr
        _ = (M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) * S.C_J) * Real.exp (-(S.c_J / 2) * (|uv.1| + |uv.2|)) := by
            have he : Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|)) * Real.exp (-S.c_J * (|uv.1| + |uv.2|)) =
                Real.exp (-(S.c_J / 2) * (|uv.1| + |uv.2|)) := by rw [← Real.exp_add]; congr 1; ring
            calc _ = (M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) * S.C_J) *
                  (Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|)) * Real.exp (-S.c_J * (|uv.1| + |uv.2|))) := by ring
              _ = _ := by rw [he]
    have hprod : Integrable (FR w) (volume.prod S.μ_R) := by
      rw [integrable_prod_iff hFR_m.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun uv => (hbound_uv uv).1,
        (h2d_half.const_mul _).mono' hFR_m.norm.aestronglyMeasurable.integral_prod_right'
          (Eventually.of_forall fun uv => by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact (hbound_uv uv).2)⟩
    refine ⟨hprod, ?_⟩
    rw [integral_prod _ hprod.norm]
    calc ∫ uv : ℝ × ℝ, ∫ P : Vec2, ‖FR w (uv, P)‖ ∂S.μ_R
        ≤ ∫ uv : ℝ × ℝ, (M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) * S.C_J) *
            Real.exp (-(S.c_J / 2) * (|uv.1| + |uv.2|)) :=
          integral_mono hprod.norm.integral_prod_left (h2d_half.const_mul _) (fun uv => (hbound_uv uv).2)
      _ = M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) * S.C_J * I_half := integral_const_mul _ _
  have hFR_holo_tot := holo_and_deriv_bound_of_integral_ball (volume.prod S.μ_R) hR_big
    (by positivity : 0 ≤ M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) * S.C_J * I_half)
    MeasurableSet.univ FR hFR_meas
    (fun ⟨uv, P⟩ _ => by
      by_cases hP : norm2 P < r_k
      · exact (((differentiableOn_const (φ P)).mul (hK_holo P k_r (S.s - uv.1) hP hkr)).mul
          (hK_holo P k'_r (S.s' - uv.2) hP hk'r)).mul
          (((S.hR_props (ofRealVec2 k_r) (ofRealVec2 k'_r) hk_r0 hk'_r0).1 P uv.1 uv.2).mono hball_sub_r0)
      · have heq : (fun w => FR w (uv, P)) = fun _ => 0 := funext fun w => by simp [FR, hφ_supp P hP]
        rw [heq]; exact differentiableOn_const 0)
    (fun w hw => by
      obtain ⟨hi, hbd⟩ := hFR_int w hw
      exact ⟨hi.integrableOn, by simpa only [Measure.restrict_univ] using hbd⟩)
  -- Term 2 (`ν_J` on `S_cut`)
  let S_cut : Set (ℝ × Vec2) := Set.Icc (2 * S.m) S.B ×ˢ Set.univ
  have hScut_m : MeasurableSet S_cut := measurableSet_Icc.prod MeasurableSet.univ
  let FS : ℂ → ((ℝ × ℝ) × (ℝ × Vec2)) → ℂ := fun w x =>
    φ x.2.2 * lszKernelK w (comegaPlus S.m x.2.2 (ofRealVec2 k_r)) (comegaMinus S.m x.2.2 (ofRealVec2 k_r)) (S.s - x.1.1) *
      lszKernelK w (comegaPlus S.m x.2.2 (ofRealVec2 k'_r)) (comegaMinus S.m x.2.2 (ofRealVec2 k'_r)) (S.s' - x.1.2) *
      S.ν_J x.2 x.1.1 x.1.2 (ofRealVec2 k_r) (ofRealVec2 k'_r) / ((x.2.1 : ℂ) - w)
  have hFS_meas : Measurable (fun p : ℂ × ((ℝ × ℝ) × (ℝ × Vec2)) => FS p.1 p.2) :=
    ((((hφ_meas.comp measurable_snd.snd.snd).mul
      (measurable_lszKernelK_real_mom S.m hm_pos k_r
        (fun p : ℂ × ((ℝ × ℝ) × (ℝ × Vec2)) => p.1) (fun p => p.2.2.2) (fun p => S.s - p.2.1.1)
        measurable_fst measurable_snd.snd.snd (measurable_const.sub measurable_snd.fst.fst))).mul
      (measurable_lszKernelK_real_mom S.m hm_pos k'_r
        (fun p : ℂ × ((ℝ × ℝ) × (ℝ × Vec2)) => p.1) (fun p => p.2.2.2) (fun p => S.s' - p.2.1.2)
        measurable_fst measurable_snd.snd.snd (measurable_const.sub measurable_snd.fst.snd))).mul
      (S.hν_meas.comp (measurable_snd.snd.prodMk
        (measurable_snd.fst.fst.prodMk (measurable_snd.fst.snd.prodMk (measurable_const.prodMk measurable_const)))))).div
      ((Complex.continuous_ofReal.measurable.comp measurable_snd.snd.fst).sub measurable_fst)
  have hFS_int : ∀ w ∈ Metric.ball z₀ R_big, Integrable (FS w) (volume.prod (S.μ_S.restrict S_cut)) ∧
      ∫ x : (ℝ × ℝ) × (ℝ × Vec2), ‖FS w x‖ ∂(volume.prod (S.μ_S.restrict S_cut)) ≤
        M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) / (ε₀ / 2) * S.C_J * I_half := by
    intro w hw
    have hFS_m : Measurable (FS w) := hFS_meas.comp (measurable_const.prodMk measurable_id)
    have hbound_uv : ∀ uv : ℝ × ℝ, Integrable (fun q : ℝ × Vec2 => FS w (uv, q)) (S.μ_S.restrict S_cut) ∧
        ∫ q in S_cut, ‖FS w (uv, q)‖ ∂S.μ_S ≤
          (M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) / (ε₀ / 2) * S.C_J) *
            Real.exp (-(S.c_J / 2) * (|uv.1| + |uv.2|)) := fun uv => by
      obtain ⟨hνi, hνbd⟩ := (S.hν_props (ofRealVec2 k_r) (ofRealVec2 k'_r) hk_r0 hk'_r0).2 uv.1 uv.2
      have hpt : ∀ᵐ q ∂(S.μ_S.restrict S_cut), ‖FS w (uv, q)‖ ≤
          (M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) / (ε₀ / 2) * Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|))) *
          ‖S.ν_J q uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ := by
        filter_upwards [ae_restrict_mem hScut_m] with q hq
        by_cases hP : norm2 q.2 < r_k
        · dsimp only [FS]; rw [norm_div, norm_mul, norm_mul, norm_mul]
          have hk1 := hK_le w hw q.2 k_r S.s uv.1 hP hkr
          have hk2 := hK_le w hw q.2 k'_r S.s' uv.2 hP hk'r
          have hden := hball_gap w hw q.1 hq.1.1
          calc ‖φ q.2‖ * ‖lszKernelK w _ _ (S.s - uv.1)‖ * ‖lszKernelK w _ _ (S.s' - uv.2)‖ *
                ‖S.ν_J q uv.1 uv.2 _ _‖ / ‖(q.1 : ℂ) - w‖
              ≤ (M_φ * ((N_s / (ε₀ / 2)) * Real.exp ((S.c_J / 2) * |uv.1|)) *
                ((N_s' / (ε₀ / 2)) * Real.exp ((S.c_J / 2) * |uv.2|)) * ‖S.ν_J q uv.1 uv.2 _ _‖) / (ε₀ / 2) :=
                div_le_div₀ (by positivity) (by gcongr; exact hφ_bd q.2) (half_pos hε₀_pos) hden
            _ = _ := by rw [mul_add, Real.exp_add]; ring
        · simp [FS, hφ_supp q.2 hP]; positivity
      have hi : Integrable (fun q : ℝ × Vec2 => FS w (uv, q)) (S.μ_S.restrict S_cut) :=
        (hνi.norm.const_mul _).mono' (hFS_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hpt
      refine ⟨hi, ?_⟩
      calc ∫ q in S_cut, ‖FS w (uv, q)‖ ∂S.μ_S
          ≤ ∫ q in S_cut, (M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) / (ε₀ / 2) *
              Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|))) *
              ‖S.ν_J q uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ ∂S.μ_S :=
            integral_mono_ae hi.norm (hνi.norm.const_mul _) hpt
        _ = (M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) / (ε₀ / 2) * Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|))) *
              ∫ q in S_cut, ‖S.ν_J q uv.1 uv.2 (ofRealVec2 k_r) (ofRealVec2 k'_r)‖ ∂S.μ_S := integral_const_mul _ _
        _ ≤ (M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) / (ε₀ / 2) * Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|))) *
              (S.C_J * Real.exp (-S.c_J * (|uv.1| + |uv.2|))) := by gcongr
        _ = (M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) / (ε₀ / 2) * S.C_J) *
              Real.exp (-(S.c_J / 2) * (|uv.1| + |uv.2|)) := by
            have he : Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|)) * Real.exp (-S.c_J * (|uv.1| + |uv.2|)) =
                Real.exp (-(S.c_J / 2) * (|uv.1| + |uv.2|)) := by rw [← Real.exp_add]; congr 1; ring
            calc _ = (M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) / (ε₀ / 2) * S.C_J) *
                  (Real.exp ((S.c_J / 2) * (|uv.1| + |uv.2|)) * Real.exp (-S.c_J * (|uv.1| + |uv.2|))) := by ring
              _ = _ := by rw [he]
    have hprod : Integrable (FS w) (volume.prod (S.μ_S.restrict S_cut)) := by
      rw [integrable_prod_iff hFS_m.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun uv => (hbound_uv uv).1,
        (h2d_half.const_mul _).mono' hFS_m.norm.aestronglyMeasurable.integral_prod_right'
          (Eventually.of_forall fun uv => by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact (hbound_uv uv).2)⟩
    refine ⟨hprod, ?_⟩
    rw [integral_prod _ hprod.norm]
    calc ∫ uv : ℝ × ℝ, ∫ q in S_cut, ‖FS w (uv, q)‖ ∂S.μ_S
        ≤ ∫ uv : ℝ × ℝ, (M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) / (ε₀ / 2) * S.C_J) *
            Real.exp (-(S.c_J / 2) * (|uv.1| + |uv.2|)) :=
          integral_mono hprod.norm.integral_prod_left (h2d_half.const_mul _) (fun uv => (hbound_uv uv).2)
      _ = M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) / (ε₀ / 2) * S.C_J * I_half := integral_const_mul _ _
  have hFS_holo_tot := holo_and_deriv_bound_of_integral_ball (volume.prod (S.μ_S.restrict S_cut)) hR_big
    (by positivity : 0 ≤ M_φ * (N_s / (ε₀ / 2)) * (N_s' / (ε₀ / 2)) / (ε₀ / 2) * S.C_J * I_half)
    (S := (Set.univ : Set (ℝ × ℝ)) ×ˢ S_cut) (MeasurableSet.univ.prod hScut_m) FS hFS_meas
    (fun ⟨uv, q⟩ hxq => by
      by_cases hP : norm2 q.2 < r_k
      · refine ((((differentiableOn_const (φ q.2)).mul (hK_holo q.2 k_r (S.s - uv.1) hP hkr)).mul
          (hK_holo q.2 k'_r (S.s' - uv.2) hP hk'r)).mul (differentiableOn_const _)).div
          ((differentiableOn_const _).sub differentiableOn_id) fun w hw h0 => ?_
        have hgap := hball_gap w hw q.1 hxq.2.1.1; rw [h0, norm_zero] at hgap; linarith
      · have heq : (fun w => FS w (uv, q)) = fun _ => 0 := funext fun w => by simp [FS, hφ_supp q.2 hP]
        rw [heq]; exact differentiableOn_const 0)
    (fun w hw => by
      obtain ⟨hi, hbd⟩ := hFS_int w hw
      have hsub_eq : (volume.prod (S.μ_S.restrict S_cut)).restrict ((Set.univ : Set (ℝ × ℝ)) ×ˢ S_cut) =
          volume.prod (S.μ_S.restrict S_cut) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict hScut_m, Set.inter_self]
      exact ⟨by rw [IntegrableOn, hsub_eq]; exact hi, by rw [hsub_eq]; exact hbd⟩)
  have hsum_diff : DifferentiableAt ℂ
      (fun w => (∫ x in Set.univ, FR w x ∂(volume.prod S.μ_R)) +
        ∫ x in ((Set.univ : Set (ℝ × ℝ)) ×ˢ S_cut), FS w x ∂(volume.prod (S.μ_S.restrict S_cut))) z₀ :=
    (hFR_holo_tot.1.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hR_big)))).add
      (hFS_holo_tot.1.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hR_big))))
  have hev_eq : (fun w => S.FTest w φ (ofRealVec2 k_r) (ofRealVec2 k'_r)) =ᶠ[𝓝 z₀]
      (fun w => (∫ x in Set.univ, FR w x ∂(volume.prod S.μ_R)) +
        ∫ x in ((Set.univ : Set (ℝ × ℝ)) ×ˢ S_cut), FS w x ∂(volume.prod (S.μ_S.restrict S_cut))) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR_big)] with w hw
    have hsub_eq : (volume.prod (S.μ_S.restrict S_cut)).restrict ((Set.univ : Set (ℝ × ℝ)) ×ˢ S_cut) =
        volume.prod (S.μ_S.restrict S_cut) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict hScut_m, Set.inter_self]
    rw [Measure.restrict_univ, hsub_eq, integral_prod _ (hFR_int w hw).1, integral_prod _ (hFS_int w hw).1]; rfl
  exact (hsum_diff.congr_of_eventuallyEq hev_eq).differentiableWithinAt

end
end IsingNontrivialScattering.Proofs
