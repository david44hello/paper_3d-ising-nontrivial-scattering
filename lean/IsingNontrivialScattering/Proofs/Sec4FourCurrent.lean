-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec3SourceDecay
import IsingNontrivialScattering.Proofs.Sec3PairCoordsChange
import IsingNontrivialScattering.Proofs.Sec4Integrals
import IsingNontrivialScattering.Proofs.Sec4AmputationAndLattice
import IsingNontrivialScattering.Proofs.Sec4CoordMonotoneAndL2
import IsingNontrivialScattering.Proofs.Sec4AmpConvIdent
import IsingNontrivialScattering.Proofs.Sec4PairMajorants
import IsingNontrivialScattering.Proofs.Sec4WeakMajorantAndQuadric
import IsingNontrivialScattering.Proofs.Sec4Group678Bridge
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators
open Filter Topology

private lemma normSq3_nonneg_sec4 (x : Vec3) : 0 ≤ normSq3 x := by
  unfold normSq3 dot3
  nlinarith

private lemma norm3_add3_le (a b : Vec3) : norm3 (add3 a b) ≤ norm3 a + norm3 b := by
  unfold norm3
  have ha : 0 ≤ normSq3 a := normSq3_nonneg_sec4 a
  have hb : 0 ≤ normSq3 b := normSq3_nonneg_sec4 b
  have hcs_sq : (dot3 a b) ^ 2 ≤ normSq3 a * normSq3 b := by
    unfold normSq3 dot3
    nlinarith [sq_nonneg (a.1 * b.2.1 - a.2.1 * b.1),
      sq_nonneg (a.1 * b.2.2 - a.2.2 * b.1),
      sq_nonneg (a.2.1 * b.2.2 - a.2.2 * b.2.1)]
  have hcs : dot3 a b ≤ Real.sqrt (normSq3 a) * Real.sqrt (normSq3 b) := by
    rw [← Real.sqrt_mul ha]
    exact le_trans (le_abs_self _) (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs_sq)
  have hsq : normSq3 (add3 a b) ≤ (Real.sqrt (normSq3 a) + Real.sqrt (normSq3 b)) ^ 2 := by
    have hexp : normSq3 (add3 a b) = normSq3 a + normSq3 b + 2 * dot3 a b := by
      unfold normSq3 dot3 add3
      ring
    rw [hexp]
    have h1 : (Real.sqrt (normSq3 a) + Real.sqrt (normSq3 b)) ^ 2 =
        normSq3 a + normSq3 b + 2 * (Real.sqrt (normSq3 a) * Real.sqrt (normSq3 b)) := by
      ring_nf
      rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith
  calc
    Real.sqrt (normSq3 (add3 a b))
      ≤ Real.sqrt ((Real.sqrt (normSq3 a) + Real.sqrt (normSq3 b)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (normSq3 a) + Real.sqrt (normSq3 b) :=
        Real.sqrt_sq (by positivity)

private lemma normSq3_smul3 (r : ℝ) (a : Vec3) : normSq3 (smul3 r a) = r ^ 2 * normSq3 a := by
  unfold normSq3 dot3 smul3
  ring

private lemma norm3_smul3_of_nonneg {r : ℝ} (hr : 0 ≤ r) (a : Vec3) :
    norm3 (smul3 r a) = r * norm3 a := by
  unfold norm3
  rw [normSq3_smul3, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

private lemma smul3_add3 (r : ℝ) (a b : Vec3) :
    add3 (smul3 r a) (smul3 r b) = smul3 r (add3 a b) := by
  unfold add3 smul3
  ext <;> ring

private lemma smul3_neg3 (r : ℝ) (a : Vec3) :
    smul3 r (neg3 a) = neg3 (smul3 r a) := by
  unfold neg3 smul3
  ext <;> ring

private lemma BScript_pos_of_lt {Pset : Finset Pairing4} (hP : Pset.Nonempty)
    {B : Vec3 → ℝ} {m : ℝ} (hB_pos : ∀ a : Vec3, norm3 a < 2 * m → 0 < B a)
    {q : Fin 4 → Vec3} (hq : ∀ i j : Fin 4, i ≠ j → norm3 (add3 (q i) (q j)) < 2 * m) :
    0 < BScript Pset B q := by
  unfold BScript
  apply Finset.sum_pos
  · intro π _
    cases π <;> simp only [pairingBubbleSum]
    · have h02 := hB_pos _ (hq 0 2 (by decide))
      have h03 := hB_pos _ (hq 0 3 (by decide))
      have h12 := hB_pos _ (hq 1 2 (by decide))
      have h13 := hB_pos _ (hq 1 3 (by decide))
      linarith
    · have h01 := hB_pos _ (hq 0 1 (by decide))
      have h03 := hB_pos _ (hq 0 3 (by decide))
      have h21 := hB_pos _ (hq 2 1 (by decide))
      have h23 := hB_pos _ (hq 2 3 (by decide))
      linarith
    · have h01 := hB_pos _ (hq 0 1 (by decide))
      have h02 := hB_pos _ (hq 0 2 (by decide))
      have h31 := hB_pos _ (hq 3 1 (by decide))
      have h32 := hB_pos _ (hq 3 2 (by decide))
      linarith
  · exact hP

theorem sec4_volume_limit_fourrows
    (P_cut : ℕ → ℝ) (P B D : ℝ)
    (hP : 0 < P) (hB : 0 < B)
    (_hP_nonneg : ∀ r, 0 ≤ P_cut r)
    (hP_lim : Tendsto P_cut atTop (nhds P))
    (hbound : ∀ r N : ℕ, r < N →
      ((((N - r : ℕ) : ℝ) / (N : ℝ)) ^ 3 * P_cut r) ^ 2 ≤ D * (B * P)) :
    P / B ≤ D := by
  have hstep : ∀ r : ℕ, (P_cut r) ^ 2 ≤ D * (B * P) := by
    intro r
    have hratio : Tendsto (fun N : ℕ => (((N - r : ℕ) : ℝ) / (N : ℝ))) atTop (nhds 1) := by
      have hinv : Tendsto (fun N : ℕ => (r : ℝ) / (N : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := (r : ℝ))).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have h1 : Tendsto (fun N : ℕ => 1 - (r : ℝ) / (N : ℝ)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop r] with N hN
      have hNpos_nat : 0 < N := lt_of_le_of_lt (Nat.zero_le r) hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
      have hle : r ≤ N := le_of_lt hN
      rw [Nat.cast_sub hle]
      field_simp [ne_of_gt hNpos]
    have hlimN : Tendsto (fun N : ℕ => ((((N - r : ℕ) : ℝ) / (N : ℝ)) ^ 3 * P_cut r) ^ 2)
        atTop (nhds ((1 ^ 3 * P_cut r) ^ 2)) :=
      ((hratio.pow 3).mul tendsto_const_nhds).pow 2
    rw [one_pow, one_mul] at hlimN
    apply le_of_tendsto hlimN
    filter_upwards [eventually_gt_atTop r] with N hN
    exact hbound r N hN
  have hPsq : P ^ 2 ≤ D * (B * P) := by
    apply le_of_tendsto (hP_lim.pow 2)
    exact Eventually.of_forall hstep
  rw [div_le_iff₀ hB]
  nlinarith

theorem sec4_subthreshold_pole_limit
    (m Z C_L : ℝ) (hm : 0 < m) (_hCL : 0 ≤ C_L)
    (L : Vec3 → ℝ) (q : Vec3) (hq : norm3 q = m)
    (hpole : ∀ a : Vec3, norm3 a < m → |L a - Z / (m ^ 2 - normSq3 a)| ≤ C_L) :
    Tendsto (fun r : ℝ => (m ^ 2 - r ^ 2 * m ^ 2) * L (smul3 r q))
      (nhdsWithin 1 (Set.Iio 1)) (nhds Z) := by
  have hq_sq : normSq3 q = m ^ 2 := by
    have h1 : Real.sqrt (normSq3 q) = m := hq
    rw [← h1, Real.sq_sqrt (normSq3_nonneg_sec4 q)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound_lim : Tendsto (fun r : ℝ => (m ^ 2 - r ^ 2 * m ^ 2) * C_L)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hcont : Continuous (fun r : ℝ => (m ^ 2 - r ^ 2 * m ^ 2) * C_L) := by fun_prop
    have h1 : Tendsto (fun r : ℝ => (m ^ 2 - r ^ 2 * m ^ 2) * C_L)
        (nhdsWithin 1 (Set.Iio 1)) (nhds ((m ^ 2 - 1 ^ 2 * m ^ 2) * C_L)) :=
      (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa using h1
  refine squeeze_zero' ?_ ?_ hbound_lim
  · exact Eventually.of_forall (fun r => norm_nonneg _)
  · have hpos_ev : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < r :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hlt_ev : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), r < 1 :=
      self_mem_nhdsWithin
    filter_upwards [hpos_ev, hlt_ev] with r hr0 hr1
    have hnorm : norm3 (smul3 r q) < m := by
      rw [norm3_smul3_of_nonneg (le_of_lt hr0), hq]
      nlinarith
    have hdenom_pos : 0 < m ^ 2 - r ^ 2 * m ^ 2 := by
      have hr2 : r ^ 2 < 1 := by nlinarith
      have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
      nlinarith
    have hsq_r : normSq3 (smul3 r q) = r ^ 2 * m ^ 2 := by
      rw [normSq3_smul3, hq_sq]
    have h1 := hpole (smul3 r q) hnorm
    rw [hsq_r] at h1
    rw [Real.norm_eq_abs]
    have heq : (m ^ 2 - r ^ 2 * m ^ 2) * L (smul3 r q) - Z =
        (m ^ 2 - r ^ 2 * m ^ 2) * (L (smul3 r q) - Z / (m ^ 2 - r ^ 2 * m ^ 2)) := by
      rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hdenom_pos)]
    rw [heq, abs_mul, abs_of_pos hdenom_pos]
    exact mul_le_mul_of_nonneg_left h1 (le_of_lt hdenom_pos)

/-- Derive all four Section 4 lattice-to-continuum bridges simultaneously from ONE shared
lattice sequence `E : FourCurrentLatticeLimit S` (`sec4_close_group6_and_7_unified`). -/
private lemma fourCurrent_from_lattice (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S) :
    (∀ᵐ u : Vec3 ∂MeasureTheory.volume, |S.G u| ≤ E.C_p * (norm3 u) ^ (-E.p)) ∧
    S.μ_D = MeasureTheory.volume.withDensity (fun u => ENNReal.ofReal (S.D_dens u)) ∧
    (∀ᵐ u : Vec3 × Vec3 × Vec3 ∂MeasureTheory.volume,
      S.D_dens u ≤ S.G (sub3 u.1 u.2.2) * S.G u.2.1 ∧
      S.D_dens u ≤ S.G (sub3 u.1 u.2.1) * S.G u.2.2) ∧
    (∀ (q : Fin 4 → Vec3) (N : ℕ),
      (∫ u in cube3 (N : ℝ), ∏ i : Fin 4, cubeConv S.G (N : ℝ) (q i) u) ^ 2 ≤
        cubeDN S.D_dens q (N : ℝ) * cubeRN S.pairings S.G q (N : ℝ)) :=
  sec4_close_group6_and_7_unified S.pairings S.G S.hG_meas S.hG_nonneg S.hG_even S.hG_loc
    S.μ_D E.M E.hM_pos E.hM_top E.g E.hg_nn E.hg_sym1 E.hg_sym2 E.hg_sym3
    E.hg_step1 E.hg_step2 E.hg_step3 E.hCp E.hp0 E.hp E.hcent_maj E.hG2_weak
    E.D_diff E.hDn_nn E.hhuang25_1 E.hhuang25_2 E.hhuang213 E.hD4_weak

/-- Derive local `L¹` and `L²` integrability of `S.G` on `cube3 R₀` from the `p < 3/2`
power majorant derived in `fourCurrent_from_lattice`. -/
private lemma fourCurrent_G_cube3_L1_L2 (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    MeasureTheory.IntegrableOn S.G (cube3 R₀) MeasureTheory.volume ∧
    MeasureTheory.IntegrableOn (fun x : Vec3 => (S.G x) ^ 2) (cube3 R₀) MeasureTheory.volume := by
  have hpow := (fourCurrent_from_lattice S E).1
  have hrpow_int : MeasureTheory.IntegrableOn (fun u : Vec3 => (norm3 u) ^ (-2 * E.p)) (cube3 R₀) MeasureTheory.volume :=
    sec4_integrableOn_norm3_rpow_cube3 E.hp0 E.hp hR₀
  have hG2_cube : MeasureTheory.IntegrableOn (fun x : Vec3 => (S.G x) ^ 2) (cube3 R₀) MeasureTheory.volume := by
    refine (hrpow_int.const_mul (E.C_p ^ 2)).mono' (S.hG_meas.pow 2).restrict ?_
    filter_upwards [MeasureTheory.ae_restrict_of_ae hpow] with u hu
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (S.G u)]
    have hsq_rpow : ((norm3 u) ^ (-E.p)) ^ 2 = (norm3 u) ^ (-2 * E.p) := by
      have hnn : 0 ≤ norm3 u := Real.sqrt_nonneg _
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]; congr 1; push_cast; ring
    calc |S.G u| ^ 2 ≤ (E.C_p * (norm3 u) ^ (-E.p)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
      _ = E.C_p ^ 2 * ((norm3 u) ^ (-E.p)) ^ 2 := by ring
      _ = E.C_p ^ 2 * (norm3 u) ^ (-2 * E.p) := by rw [hsq_rpow]
  have hvol_cube : MeasureTheory.volume (cube3 R₀) ≠ ⊤ := by
    have h1 : MeasureTheory.volume (Set.Icc (-R₀) R₀) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    unfold cube3
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    exact ENNReal.mul_ne_top h1 (ENNReal.mul_ne_top h1 h1)
  have hG1_cube : MeasureTheory.IntegrableOn S.G (cube3 R₀) MeasureTheory.volume := by
    refine ((MeasureTheory.integrableOn_const (C := (1 : ℝ)) (hs := hvol_cube)).add hG2_cube).mono'
      S.hG_meas.restrict (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|S.G u| - 1), sq_abs (S.G u)]
  exact ⟨hG1_cube, hG2_cube⟩

/-- Derive local `L¹` and `L²` integrability of `S.G` on `{norm3 x ≤ R₀}` from the `p < 3/2`
power majorant derived in `fourCurrent_from_lattice`. -/
private lemma fourCurrent_G_local_L1_L2 (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    MeasureTheory.IntegrableOn S.G { x : Vec3 | norm3 x ≤ R₀ } MeasureTheory.volume ∧
    MeasureTheory.IntegrableOn (fun x : Vec3 => (S.G x) ^ 2) { x : Vec3 | norm3 x ≤ R₀ } MeasureTheory.volume := by
  have hsub : { x : Vec3 | norm3 x ≤ R₀ } ⊆ cube3 R₀ := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    have h1 : |x.1| ≤ norm3 x := by unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    have h2 : |x.2.1| ≤ norm3 x := by unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    have h3 : |x.2.2| ≤ norm3 x := by unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    simp only [cube3, Set.mem_prod, Set.mem_Icc]
    exact ⟨abs_le.mp (le_trans h1 hx), abs_le.mp (le_trans h2 hx), abs_le.mp (le_trans h3 hx)⟩
  obtain ⟨hG1, hG2⟩ := fourCurrent_G_cube3_L1_L2 S E hR₀
  exact ⟨hG1.mono_set hsub, hG2.mono_set hsub⟩

private lemma fourCurrent_D_meas (S : FourCurrentSystem) :
    MeasureTheory.AEStronglyMeasurable S.D_dens MeasureTheory.volume :=
  (MeasureTheory.Measure.measurable_rnDeriv S.μ_D MeasureTheory.volume).ennreal_toReal.aestronglyMeasurable

private lemma fourCurrent_D_nonneg (S : FourCurrentSystem) (u : Vec3 × Vec3 × Vec3) :
    0 ≤ S.D_dens u :=
  ENNReal.toReal_nonneg

/-- Derive `AEStronglyMeasurable S.Uj_dens volume` unconditionally from Fubini measurability of
the parametric integral `smearedUrsell4 (ampKernel ...) S.D_dens`. -/
theorem fourCurrent_Uj_meas (S : FourCurrentSystem) :
    MeasureTheory.AEStronglyMeasurable S.Uj_dens MeasureTheory.volume := by
  let K : Vec3 → ℝ := ampKernel S.m S.oddMasses.toList S.b
  have hK_cont : Continuous K :=
    (sec4_laplace_ampKernel S.m S.oddMasses S.b S.hb_sm S.hb_supp).1.continuous
  have hD_meas : Measurable S.D_dens :=
    (MeasureTheory.Measure.measurable_rnDeriv S.μ_D MeasureTheory.volume).ennreal_toReal
  have hF_meas : Measurable (fun p : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) =>
      K p.2.1 * K p.2.2.1 * K p.2.2.2.1 * K p.2.2.2.2 *
        (-2 * S.D_dens (sub3 (sub3 p.1.1 p.2.1) (neg3 p.2.2.2.2),
          sub3 (sub3 p.1.2.1 p.2.2.1) (neg3 p.2.2.2.2),
          sub3 (sub3 p.1.2.2 p.2.2.2.1) (neg3 p.2.2.2.2)))) := by
    have hK1 : Measurable (fun p : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) => K p.2.1) :=
      hK_cont.measurable.comp (measurable_fst.comp measurable_snd)
    have hK2 : Measurable (fun p : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) => K p.2.2.1) :=
      hK_cont.measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have hK3 : Measurable (fun p : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) => K p.2.2.2.1) :=
      hK_cont.measurable.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hK4 : Measurable (fun p : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) => K p.2.2.2.2) :=
      hK_cont.measurable.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have harg : Measurable (fun p : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) =>
        (sub3 (sub3 p.1.1 p.2.1) (neg3 p.2.2.2.2),
         sub3 (sub3 p.1.2.1 p.2.2.1) (neg3 p.2.2.2.2),
         sub3 (sub3 p.1.2.2 p.2.2.2.1) (neg3 p.2.2.2.2))) := by
      change Measurable (fun p : (Vec3 × Vec3 × Vec3) × (Vec3 × Vec3 × Vec3 × Vec3) =>
        (((p.1.1.1 - p.2.1.1 - -p.2.2.2.2.1, p.1.1.2.1 - p.2.1.2.1 - -p.2.2.2.2.2.1, p.1.1.2.2 - p.2.1.2.2 - -p.2.2.2.2.2.2),
          (p.1.2.1.1 - p.2.2.1.1 - -p.2.2.2.2.1, p.1.2.1.2.1 - p.2.2.1.2.1 - -p.2.2.2.2.2.1, p.1.2.1.2.2 - p.2.2.1.2.2 - -p.2.2.2.2.2.2),
          (p.1.2.2.1 - p.2.2.2.1.1 - -p.2.2.2.2.1, p.1.2.2.2.1 - p.2.2.2.1.2.1 - -p.2.2.2.2.2.1, p.1.2.2.2.2 - p.2.2.2.1.2.2 - -p.2.2.2.2.2.2))))
      fun_prop
    exact (((hK1.mul hK2).mul hK3).mul hK4).mul (measurable_const.mul (hD_meas.comp harg))
  exact hF_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

/-- Derive `|S.Uj_dens u| = S.source.UjDerivAbs 0 (fourVec0 u)` from Section 4 absolute continuity
and `FourCurrentTestedField S` (`sec4_close_group8_from_muD_def`). -/
private lemma fourCurrent_Uj_eq_source0 (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : FourCurrentTestedField S) (u : Vec3 × Vec3 × Vec3) :
    |S.Uj_dens u| = S.source.UjDerivAbs 0 (fourVec0 u) := by
  have hμD_ac := (fourCurrent_from_lattice S E).2.1
  have h8 := (sec4_close_group8_from_muD_def S.source.P S.m S.oddMasses S.b S.hb_sm S.hb_supp
    S.μ_D hμD_ac T.φ T.hD_def_mu u).2
  have ha0 : (fun i ω => T.φ (fun z => ampKernel S.m S.oddMasses.toList S.b (sub3 (fourVec0 u i) z)) ω) =
      S.source.a 0 (fourVec0 u) := by
    funext i ω; exact (T.hsource_a0 (fourVec0 u) i ω).symm
  dsimp only at h8
  rw [ha0] at h8
  exact h8

/-- Derive polynomially relaxed pair bounds (with `C_D = 1`) from `fourCurrent_from_lattice`. -/
private lemma fourCurrent_D_pair_bound (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S) :
    ∃ C_D : ℝ, 0 ≤ C_D ∧ ∀ᵐ u : Vec3 × Vec3 × Vec3 ∂MeasureTheory.volume,
      S.D_dens u ≤ C_D * (1 + norm3 (sub3 u.1 u.2.2) + norm3 u.2.1) ^ 2 * (S.G (sub3 u.1 u.2.2) * S.G u.2.1) ∧
      S.D_dens u ≤ C_D * (1 + norm3 (sub3 u.1 u.2.1) + norm3 u.2.2) ^ 2 * (S.G (sub3 u.1 u.2.1) * S.G u.2.2) := by
  refine ⟨1, zero_le_one, (fourCurrent_from_lattice S E).2.2.1.mono fun u hu => ?_⟩
  have hpoly1 : (1 : ℝ) ≤ (1 + norm3 (sub3 u.1 u.2.2) + norm3 u.2.1) ^ 2 := by
    have h1 : 0 ≤ norm3 (sub3 u.1 u.2.2) := Real.sqrt_nonneg _
    have h2 : 0 ≤ norm3 u.2.1 := Real.sqrt_nonneg _
    nlinarith
  have hpoly2 : (1 : ℝ) ≤ (1 + norm3 (sub3 u.1 u.2.1) + norm3 u.2.2) ^ 2 := by
    have h1 : 0 ≤ norm3 (sub3 u.1 u.2.1) := Real.sqrt_nonneg _
    have h2 : 0 ≤ norm3 u.2.2 := Real.sqrt_nonneg _
    nlinarith
  have hGG1 : 0 ≤ S.G (sub3 u.1 u.2.2) * S.G u.2.1 := mul_nonneg (S.hG_nonneg _) (S.hG_nonneg _)
  have hGG2 : 0 ≤ S.G (sub3 u.1 u.2.1) * S.G u.2.2 := mul_nonneg (S.hG_nonneg _) (S.hG_nonneg _)
  exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩

/-- Derive full spherical normalization `∫ exp(a·y) b(y) = 1` on `{norm3 a = m}` from radial
symmetry `S.hb_radial` and single-axis normalization `S.hb_norm_e1` (`Sec4AmpConvIdent`). -/
private lemma fourCurrent_b_norm (S : FourCurrentSystem) (a : Vec3) (ha : norm3 a = S.m) :
    ∫ y : Vec3, Real.exp (dot3 a y) * S.b y = 1 := by
  obtain ⟨g_rad, hrad⟩ := S.hb_radial
  let e₁ : Vec3 := (1, 0, 0)
  let e₂ : Vec3 := smul3 (1 / S.m) a
  have he₁ : normSq3 e₁ = 1 := by unfold e₁ normSq3 dot3; norm_num
  have hnsq_a : normSq3 a = S.m ^ 2 := by
    have h1 : (norm3 a) ^ 2 = normSq3 a := Real.sq_sqrt (normSq3_nonneg_sec4 a)
    rw [← h1, ha]
  have he₂ : normSq3 e₂ = 1 := by
    unfold e₂ normSq3 dot3 smul3
    have hm_ne : S.m ≠ 0 := ne_of_gt S.hm_pos
    have hnsq : a.1 * a.1 + a.2.1 * a.2.1 + a.2.2 * a.2.2 = S.m ^ 2 := hnsq_a
    field_simp [hm_ne]
    linarith
  have hrot := sec4_radial_bump_quadric_const S.b g_rad hrad S.hb_sm.continuous S.hb_supp S.m e₁ e₂ he₁ he₂
  have hleft : (∫ y : Vec3, Real.exp (S.m * dot3 e₁ y) * S.b y) = 1 := by
    convert S.hb_norm_e1 using 2 with y
    unfold e₁ dot3; ring_nf
  have hright : (∫ y : Vec3, Real.exp (S.m * dot3 e₂ y) * S.b y) =
      ∫ y : Vec3, Real.exp (dot3 a y) * S.b y := by
    congr 1; ext y
    have hm_ne : S.m ≠ 0 := ne_of_gt S.hm_pos
    unfold e₂ dot3 smul3
    congr 2; field_simp [hm_ne]
  rw [← hright, ← hrot, hleft]

theorem lem_fourrows (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (q : Fin 4 → Vec3)
    (hq13 : q 0 = neg3 (q 2)) (hq24 : q 1 = neg3 (q 3))
    (hq_lt : ∀ i : Fin 4, norm3 (q i) < S.m) :
    0 < (∏ i : Fin 4, S.L (q i)) / BScript S.pairings S.B q ∧
    (∏ i : Fin 4, S.L (q i)) / BScript S.pairings S.B q ≤ S.LqD q ∧
    MeasureTheory.Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * S.D_dens u)
      MeasureTheory.volume := by
  obtain ⟨R₀, ε, C_G, hR₀, hε, hCG, hG_asymp⟩ := S.hG_yukawa
  obtain ⟨hG_loc, hG_sq_loc⟩ := fourCurrent_G_local_L1_L2 S E hR₀
  have hL_info : ∀ i : Fin 4,
      MeasureTheory.Integrable (fun x : Vec3 => Real.exp (dot3 (q i) x) * S.G x) MeasureTheory.volume ∧
      0 < S.L (q i) := fun i =>
    sec4_yukawa_L_integrable_and_pos S.m S.Z R₀ ε C_G S.hm_pos S.hZ_pos hR₀.le hε hCG
      S.G S.hG_meas S.hG_nonneg hG_loc hG_asymp (q i) (hq_lt i)
  have hL_int : ∀ i : Fin 4,
      MeasureTheory.Integrable (fun x : Vec3 => Real.exp (dot3 (q i) x) * S.G x) MeasureTheory.volume :=
    fun i => (hL_info i).1
  have hP_pos : 0 < ∏ i : Fin 4, S.L (q i) := Finset.prod_pos (fun i _ => (hL_info i).2)
  have hpairings_ne : S.pairings.Nonempty :=
    Finset.card_pos.mp (by rw [S.hpairings_card]; omega)
  have hB_info : ∀ a : Vec3, norm3 a < 2 * S.m →
      MeasureTheory.Integrable (fun x : Vec3 => Real.exp (dot3 a x) * (S.G x) ^ 2) MeasureTheory.volume ∧
      0 < S.B a := fun a ha => by
    have h := sec4_B_integrable_pos_tendsto S.m S.Z R₀ ε C_G S.hm_pos S.hZ_pos hR₀ hε hCG
      S.G S.hG_meas S.hG_nonneg hG_sq_loc hG_asymp a ha
    exact ⟨h.1, h.2.1⟩
  have hq_pair_lt : ∀ i j : Fin 4, i ≠ j → norm3 (add3 (q i) (q j)) < 2 * S.m := fun i j _ => by
    calc norm3 (add3 (q i) (q j)) ≤ norm3 (q i) + norm3 (q j) := norm3_add3_le _ _
      _ < S.m + S.m := add_lt_add (hq_lt i) (hq_lt j)
      _ = 2 * S.m := by ring
  have hB_pos : 0 < BScript S.pairings S.B q :=
    BScript_pos_of_lt hpairings_ne (fun a ha => (hB_info a ha).2) hq_pair_lt
  obtain ⟨C_D, hCD, hD_pair⟩ := fourCurrent_D_pair_bound S E
  have hLqD_int : MeasureTheory.Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * S.D_dens u)
      MeasureTheory.volume :=
    sec4_D_dens_integrable_from_poly_pair_bounds S.m S.Z R₀ ε C_G C_D
      S.hm_pos S.hZ_pos hR₀.le hε hCG hCD S.G S.hG_meas S.hG_nonneg hG_loc hG_asymp
      S.D_dens (fourCurrent_D_meas S) (fourCurrent_D_nonneg S) hD_pair q hq13 hq24 hq_lt
  refine ⟨div_pos hP_pos hB_pos, ?_, hLqD_int⟩
  apply sec4_volume_limit_fourrows (fun r => ∏ i : Fin 4, cubeLaplace S.G (r : ℝ) (q i))
    (∏ i : Fin 4, S.L (q i)) (BScript S.pairings S.B q) (S.LqD q) hP_pos hB_pos
  · intro r
    exact Finset.prod_nonneg (fun i _ =>
      MeasureTheory.setIntegral_nonneg (measurableSet_cube3 (r : ℝ)) fun x _ =>
        mul_nonneg (Real.exp_pos _).le (S.hG_nonneg x))
  · exact tendsto_finsetProd Finset.univ (fun i _ =>
      sec4_cubeLaplace_tendsto S.G (q i) (hL_int i))
  · intro r N hrN
    exact sec4_cube_convolution_to_bound S.pairings S.G S.hG_meas S.hG_nonneg S.hG_even
      S.D_dens (fourCurrent_D_meas S) (fourCurrent_D_nonneg S) q hq13 hq24 hL_int hLqD_int
      (fun i j hij => (hB_info _ (hq_pair_lt i j hij)).1) S.B
      (fun _ _ _ => le_rfl) r N hrN ((fourCurrent_from_lattice S E).2.2.2 q N)

/-- Helper: derive `Uj_dens` four-point decay and `L_q U_j` integrability at `r = 1` directly
from `S.source` (`lem_productgap`) + `FourCurrentLatticeLimit S` + `FourCurrentTestedField S`. -/
theorem fourCurrent_Uj_integrable (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : FourCurrentTestedField S) (SL : SourceSlabLimit S.source)
    (z : ℝ) (e : Vec2) (hz0 : 0 < z) (hz2m : z < 2 * S.m) (he : onUnitCircle e) :
    let q := subthresholdMomenta S.m z e
    MeasureTheory.Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * S.Uj_dens u)
      MeasureTheory.volume := by
  obtain ⟨C_U, hCU_pos, hsrc0, _⟩ := lem_productgap S.source SL 0
  have hM_gt : 2 * S.m < S.source.M := by rw [← S.hsource_m]; exact S.source.hM_lower
  have hUj_dec : ∀ (u : Vec3 × Vec3 × Vec3) (e₃ : Vec3), normSq3 e₃ = 1 →
      let x := fourVec0 u; let g := projGaps e₃ x
      |S.Uj_dens u| ≤ C_U * (1 + fourDiam x) ^ 2 *
        Real.exp (-S.source.M * (g.1 + g.2.2) - 2 * S.m * g.2.1) := by
    intro u e₃ he₃
    have h1 := (fourCurrent_Uj_eq_source0 S E T u).le
    have h2 := hsrc0 (fourVec0 u) e₃ he₃
    rw [S.hsource_m] at h2
    exact le_trans h1 h2
  exact sec4_Uj_dens_integrable S.m S.source.M C_U S.hm_pos hM_gt hCU_pos
    S.Uj_dens (fourCurrent_Uj_meas S) hUj_dec z e hz0 hz2m he

theorem prop_strict (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : FourCurrentTestedField S) (SL : SourceSlabLimit S.source)
    (z : ℝ) (e : Vec2) (hz0 : 0 < z) (hz2m : z < 2 * S.m) (he : onUnitCircle e) :
    let q := subthresholdMomenta S.m z e
    S.intJ z e = S.LqUj q ∧
    S.LqUj q ≤ -(2 * S.Z ^ 4) / BScript S.pairings S.B q ∧
    -(2 * S.Z ^ 4) / BScript S.pairings S.B q < 0 := by
  dsimp only
  set q := subthresholdMomenta S.m z e
  have hgeom := sec3_pair_coords_geometry.2 S.m z e S.hm_pos hz0 hz2m he
  dsimp only at hgeom
  rcases hgeom with ⟨hq13, hq24, hq_norm, hq_sum⟩
  obtain ⟨R₀, ε, C_G, hR₀, hε, hCG, hG_asymp⟩ := S.hG_yukawa
  obtain ⟨hG_loc, hG_sq_loc⟩ := fourCurrent_G_local_L1_L2 S E hR₀
  have hB_pos_fn : ∀ a : Vec3, norm3 a < 2 * S.m → 0 < S.B a := fun a ha =>
    (sec4_B_integrable_pos_tendsto S.m S.Z R₀ ε C_G S.hm_pos S.hZ_pos hR₀ hε hCG
      S.G S.hG_meas S.hG_nonneg hG_sq_loc hG_asymp a ha).2.1
  have hB_tendsto_fn : ∀ a : Vec3, norm3 a < 2 * S.m →
      Tendsto (fun r : ℝ => S.B (smul3 r a)) (nhdsWithin 1 (Set.Iio 1)) (nhds (S.B a)) := fun a ha =>
    (sec4_B_integrable_pos_tendsto S.m S.Z R₀ ε C_G S.hm_pos S.hZ_pos hR₀ hε hCG
      S.G S.hG_meas S.hG_nonneg hG_sq_loc hG_asymp a ha).2.2
  have hpairings_ne : S.pairings.Nonempty :=
    Finset.card_pos.mp (by rw [S.hpairings_card]; omega)
  have hB_pos : 0 < BScript S.pairings S.B q :=
    BScript_pos_of_lt hpairings_ne hB_pos_fn hq_sum
  have hneg : -(2 * S.Z ^ 4) / BScript S.pairings S.B q < 0 := by
    apply div_neg_of_neg_of_pos
    · have hZ4 : 0 < S.Z ^ 4 := pow_pos S.hZ_pos 4
      linarith
    · exact hB_pos
  have hUj_int1 := fourCurrent_Uj_integrable S E T SL z e hz0 hz2m he
  have hintJ_eq : S.intJ z e = S.LqUj q :=
    sec3_iterated_intJ_eq_LqUj S.m z e S.Uj_dens hUj_int1
  refine ⟨hintJ_eq, ?_, hneg⟩
  obtain ⟨C_L, hCL_nonneg, hL_pole⟩ :=
    sec4_yukawa_pole_uniform_error S.m S.Z ε C_G R₀ S.hm_pos hε hCG hR₀.le
      S.G S.hG_meas hG_loc hG_asymp
  obtain ⟨C_U, hCU_pos, hsrc0, _⟩ := lem_productgap S.source SL 0
  have hM_gt : 2 * S.m < S.source.M := by rw [← S.hsource_m]; exact S.source.hM_lower
  have hUj_dec : ∀ (u : Vec3 × Vec3 × Vec3) (e₃ : Vec3), normSq3 e₃ = 1 →
      let x := fourVec0 u; let g := projGaps e₃ x
      |S.Uj_dens u| ≤ C_U * (1 + fourDiam x) ^ 2 *
        Real.exp (-S.source.M * (g.1 + g.2.2) - 2 * S.m * g.2.1) := by
    intro u e₃ he₃
    have h1 := (fourCurrent_Uj_eq_source0 S E T u).le
    have h2 := hsrc0 (fourVec0 u) e₃ he₃
    rw [S.hsource_m] at h2
    exact le_trans h1 h2
  have hodd_gt : ∀ l ∈ S.oddMasses, S.m < l := by
    intro l hl
    rw [← S.hsource_odd] at hl
    have h := (S.source.hoddMasses l hl).1
    rwa [S.hsource_m] at h
  have hLqUj_lim : Tendsto (fun r : ℝ => S.LqUj (fun i => smul3 r (q i)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (S.LqUj q)) :=
    sec4_Uj_dens_tendsto S.m S.source.M C_U S.hm_pos hM_gt hCU_pos
      S.Uj_dens (fourCurrent_Uj_meas S) hUj_dec z e hz0 hz2m he
  let bHat : Vec3 → ℝ := fun a => ∫ y : Vec3, Real.exp (dot3 a y) * S.b y
  have hbHat_tendsto : ∀ i : Fin 4,
      Tendsto (fun r : ℝ => bHat (smul3 r (q i))) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    intro i
    have hnorm_i : norm3 (q i) = S.m := hq_norm i
    have hval1 : bHat (q i) = 1 := fourCurrent_b_norm S (q i) hnorm_i
    obtain ⟨Rb, hRb⟩ := S.hb_supp.isCompact.isBounded.subset_closedBall (0 : Vec3)
    let R : ℝ := max Rb 0 + 1
    have hR_pos : 0 < R := by dsimp [R]; linarith [le_max_right Rb 0]
    have hcont : Continuous (fun r : ℝ => bHat (smul3 r (q i))) := by
      rw [continuous_iff_continuousAt]
      intro r₀
      have hbound_int : MeasureTheory.Integrable
          (fun y : Vec3 => Real.exp ((|r₀| + 1) * S.m * (3 * R)) * |S.b y|)
          MeasureTheory.volume :=
        (S.hb_sm.continuous.integrable_of_hasCompactSupport S.hb_supp).norm.const_mul _
      refine MeasureTheory.continuousAt_of_dominated
        (bound := fun y : Vec3 => Real.exp ((|r₀| + 1) * S.m * (3 * R)) * |S.b y|) ?_ ?_ hbound_int ?_
      · refine Eventually.of_forall fun r => ?_
        have hce : Continuous (fun y : Vec3 => Real.exp (dot3 (smul3 r (q i)) y)) := by
          unfold dot3 smul3; fun_prop
        exact (hce.mul S.hb_sm.continuous).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds r₀ zero_lt_one] with r hr
        filter_upwards with y
        by_cases hy : y ∈ tsupport S.b
        · have hmem := hRb hy
          rw [Metric.mem_closedBall, dist_zero_right] at hmem
          have hy1 : |y.1| ≤ R := by
            have := le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le y) hmem
            dsimp [R]; linarith [le_max_left Rb 0]
          have hy2 : |y.2.1| ≤ R := by
            have := le_trans (by simpa [Real.norm_eq_abs] using (le_trans (norm_fst_le y.2) (norm_snd_le y))) hmem
            dsimp [R]; linarith [le_max_left Rb 0]
          have hy3 : |y.2.2| ≤ R := by
            have := le_trans (by simpa [Real.norm_eq_abs] using (le_trans (norm_snd_le y.2) (norm_snd_le y))) hmem
            dsimp [R]; linarith [le_max_left Rb 0]
          have hq1 : |(q i).1| ≤ S.m := by
            rw [← hnorm_i]; unfold norm3 normSq3 dot3
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
          have hq2 : |(q i).2.1| ≤ S.m := by
            rw [← hnorm_i]; unfold norm3 normSq3 dot3
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
          have hq3 : |(q i).2.2| ≤ S.m := by
            rw [← hnorm_i]; unfold norm3 normSq3 dot3
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
          have hr_abs : |r| ≤ |r₀| + 1 := by
            rw [Metric.mem_ball, Real.dist_eq] at hr
            have := abs_sub_abs_le_abs_sub r r₀; linarith
          have hdot : dot3 (smul3 r (q i)) y ≤ (|r₀| + 1) * S.m * (3 * R) := by
            unfold dot3 smul3
            have h1 : r * (q i).1 * y.1 ≤ |r| * |(q i).1| * |y.1| := by
              calc _ ≤ |r * (q i).1 * y.1| := le_abs_self _
                _ = |r| * |(q i).1| * |y.1| := by rw [abs_mul, abs_mul]
            have h2 : r * (q i).2.1 * y.2.1 ≤ |r| * |(q i).2.1| * |y.2.1| := by
              calc _ ≤ |r * (q i).2.1 * y.2.1| := le_abs_self _
                _ = |r| * |(q i).2.1| * |y.2.1| := by rw [abs_mul, abs_mul]
            have h3 : r * (q i).2.2 * y.2.2 ≤ |r| * |(q i).2.2| * |y.2.2| := by
              calc _ ≤ |r * (q i).2.2 * y.2.2| := le_abs_self _
                _ = |r| * |(q i).2.2| * |y.2.2| := by rw [abs_mul, abs_mul]
            have hb1 : |r| * |(q i).1| * |y.1| ≤ (|r₀| + 1) * S.m * R :=
              mul_le_mul (mul_le_mul hr_abs hq1 (abs_nonneg _) (by positivity)) hy1 (abs_nonneg _) (mul_nonneg (by positivity) S.hm_pos.le)
            have hb2 : |r| * |(q i).2.1| * |y.2.1| ≤ (|r₀| + 1) * S.m * R :=
              mul_le_mul (mul_le_mul hr_abs hq2 (abs_nonneg _) (by positivity)) hy2 (abs_nonneg _) (mul_nonneg (by positivity) S.hm_pos.le)
            have hb3 : |r| * |(q i).2.2| * |y.2.2| ≤ (|r₀| + 1) * S.m * R :=
              mul_le_mul (mul_le_mul hr_abs hq3 (abs_nonneg _) (by positivity)) hy3 (abs_nonneg _) (mul_nonneg (by positivity) S.hm_pos.le)
            linarith
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdot) (abs_nonneg _)
        · have hb0 : S.b y = 0 := image_eq_zero_of_notMem_tsupport hy
          simp [hb0]
      · filter_upwards with y
        unfold dot3 smul3; fun_prop
    have h1 : Tendsto (fun r : ℝ => bHat (smul3 r (q i))) (nhdsWithin 1 (Set.Iio 1)) (nhds (bHat (smul3 1 (q i)))) :=
      (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hsmul1 : smul3 1 (q i) = q i := by unfold smul3; ext <;> ring
    rwa [hsmul1, hval1] at h1
  let F_lhs : ℝ → ℝ := fun r => -(1 / 2 : ℝ) * S.LqUj (fun i => smul3 r (q i))
  let F_rhs : ℝ → ℝ := fun r =>
    ((∏ i : Fin 4, ((S.m ^ 2 - r ^ 2 * S.m ^ 2) * S.L (smul3 r (q i)))) /
      BScript S.pairings S.B (fun i => smul3 r (q i))) *
    ∏ i : Fin 4,
      (filterPoly S.m S.oddMasses (-(r ^ 2 * S.m ^ 2)) * bHat (smul3 r (q i)))
  have hlim_lhs : Tendsto F_lhs (nhdsWithin 1 (Set.Iio 1)) (nhds (-(1 / 2 : ℝ) * S.LqUj q)) :=
    tendsto_const_nhds.mul hLqUj_lim
  have hlim_num : Tendsto
      (fun r : ℝ => ∏ i : Fin 4, ((S.m ^ 2 - r ^ 2 * S.m ^ 2) * S.L (smul3 r (q i))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (S.Z ^ 4)) := by
    have h1 := tendsto_finsetProd Finset.univ (fun i _ =>
      sec4_subthreshold_pole_limit S.m S.Z C_L S.hm_pos hCL_nonneg S.L (q i) (hq_norm i) hL_pole)
    simpa using h1
  have hlim_B : Tendsto
      (fun r : ℝ => BScript S.pairings S.B (fun i => smul3 r (q i)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (BScript S.pairings S.B q)) := by
    unfold BScript
    apply tendsto_finsetSum
    intro π _
    cases π <;> simp only [pairingBubbleSum, smul3_add3]
    · exact (((hB_tendsto_fn _ (hq_sum 0 2 (by decide))).add
        (hB_tendsto_fn _ (hq_sum 0 3 (by decide)))).add
        (hB_tendsto_fn _ (hq_sum 1 2 (by decide)))).add
        (hB_tendsto_fn _ (hq_sum 1 3 (by decide)))
    · exact (((hB_tendsto_fn _ (hq_sum 0 1 (by decide))).add
        (hB_tendsto_fn _ (hq_sum 0 3 (by decide)))).add
        (hB_tendsto_fn _ (hq_sum 2 1 (by decide)))).add
        (hB_tendsto_fn _ (hq_sum 2 3 (by decide)))
    · exact (((hB_tendsto_fn _ (hq_sum 0 1 (by decide))).add
        (hB_tendsto_fn _ (hq_sum 0 2 (by decide)))).add
        (hB_tendsto_fn _ (hq_sum 3 1 (by decide)))).add
        (hB_tendsto_fn _ (hq_sum 3 2 (by decide)))
  have hlim_Q : Tendsto
      (fun r : ℝ => filterPoly S.m S.oddMasses (-(r ^ 2 * S.m ^ 2)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    (sec3_filter_poly_properties S.m S.hm_pos S.oddMasses hodd_gt).2.2.mono_left
      nhdsWithin_le_nhds
  have hlim_mult : Tendsto
      (fun r : ℝ => ∏ i : Fin 4,
        (filterPoly S.m S.oddMasses (-(r ^ 2 * S.m ^ 2)) * bHat (smul3 r (q i))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    have h1 := tendsto_finsetProd Finset.univ (fun i _ => by
      have hm := hlim_Q.mul (hbHat_tendsto i)
      simpa using hm)
    simpa using h1
  have hlim_rhs : Tendsto F_rhs (nhdsWithin 1 (Set.Iio 1))
      (nhds (S.Z ^ 4 / BScript S.pairings S.B q)) := by
    have h1 := (hlim_num.div hlim_B (ne_of_gt hB_pos)).mul hlim_mult
    simpa using h1
  have hev_le : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), F_rhs r ≤ F_lhs r := by
    have hpos_ev : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < r :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hlt_ev : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), r < 1 :=
      self_mem_nhdsWithin
    have hb_ev : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), ∀ i : Fin 4, 0 < bHat (smul3 r (q i)) := by
      rw [eventually_all]
      intro i
      exact (hbHat_tendsto i).eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hpos_ev, hlt_ev, hb_ev] with r hr0 hr1 hbpos
    have hq13_r : smul3 r (q 0) = neg3 (smul3 r (q 2)) := by
      change smul3 r (subthresholdMomenta S.m z e 0) = neg3 (smul3 r (subthresholdMomenta S.m z e 2))
      rw [hq13, smul3_neg3]
    have hq24_r : smul3 r (q 1) = neg3 (smul3 r (q 3)) := by
      change smul3 r (subthresholdMomenta S.m z e 1) = neg3 (smul3 r (subthresholdMomenta S.m z e 3))
      rw [hq24, smul3_neg3]
    have hq_lt_r : ∀ i : Fin 4, norm3 (smul3 r (q i)) < S.m := by
      intro i
      rw [norm3_smul3_of_nonneg (le_of_lt hr0), hq_norm i]
      nlinarith [S.hm_pos]
    have hfour_all := lem_fourrows S E (fun i => smul3 r (q i)) hq13_r hq24_r hq_lt_r
    have hfour := hfour_all.2.1
    have hD_int_r := hfour_all.2.2
    have hr2 : r ^ 2 < 1 := by nlinarith
    have hm2 : 0 < S.m ^ 2 := sq_pos_of_pos S.hm_pos
    have hfac_nonneg : 0 ≤ ∏ i : Fin 4,
        ((S.m ^ 2 - r ^ 2 * S.m ^ 2) *
          filterPoly S.m S.oddMasses (-(r ^ 2 * S.m ^ 2)) * bHat (smul3 r (q i))) := by
      apply Finset.prod_nonneg
      intro i _
      have h1 : 0 ≤ S.m ^ 2 - r ^ 2 * S.m ^ 2 := by nlinarith
      have h2 : 0 ≤ filterPoly S.m S.oddMasses (-(r ^ 2 * S.m ^ 2)) := by
        unfold filterPoly
        apply Finset.prod_nonneg
        intro l hl
        have hml : S.m < l := hodd_gt l hl
        apply div_nonneg <;> nlinarith [S.hm_pos]
      have h3 : 0 ≤ bHat (smul3 r (q i)) := le_of_lt (hbpos i)
      positivity
    have hmul := mul_le_mul_of_nonneg_right hfour hfac_nonneg
    dsimp only [F_lhs, F_rhs, FourCurrentSystem.LqUj]
    have hamp_conv : (-(1 / 2 : ℝ)) * (∫ u : Vec3 × Vec3 × Vec3,
        Real.exp (dot3 (smul3 r (q 0)) u.1 + dot3 (smul3 r (q 1)) u.2.1 + dot3 (smul3 r (q 2)) u.2.2) *
          S.Uj_dens u) =
      ∫ u : Vec3 × Vec3 × Vec3,
        Real.exp (dot3 (smul3 r (q 0)) u.1 + dot3 (smul3 r (q 1)) u.2.1 + dot3 (smul3 r (q 2)) u.2.2) *
          ampConv4 (ampKernel S.m S.oddMasses.toList S.b) S.D_dens u := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [← sec4_ampConv4_from_translation_invariant_ursell
        (ampKernel S.m S.oddMasses.toList S.b) S.D_dens S.Uj_dens (fun _ => rfl) u]
      ring
    have hamp := sec4_amputation_id_from_bump S.m S.hm_pos S.oddMasses S.b S.hb_sm S.hb_supp
      S.D_dens z e hz0 hz2m he r hr0 hr1 hD_int_r
    dsimp only at hamp
    rw [hamp_conv, hamp]
    change _ ≤ S.LqD (fun i => smul3 r (q i)) * _
    have hrew :
        ((∏ i : Fin 4, ((S.m ^ 2 - r ^ 2 * S.m ^ 2) * S.L (smul3 r (q i)))) /
          BScript S.pairings S.B (fun i => smul3 r (q i))) *
        ∏ i : Fin 4,
          (filterPoly S.m S.oddMasses (-(r ^ 2 * S.m ^ 2)) * bHat (smul3 r (q i))) =
        ((∏ i : Fin 4, S.L (smul3 r (q i))) /
          BScript S.pairings S.B (fun i => smul3 r (q i))) *
        ∏ i : Fin 4,
          ((S.m ^ 2 - r ^ 2 * S.m ^ 2) *
            filterPoly S.m S.oddMasses (-(r ^ 2 * S.m ^ 2)) * bHat (smul3 r (q i))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib]
      ring
    rw [hrew]
    exact hmul
  have hle_lim : S.Z ^ 4 / BScript S.pairings S.B q ≤ -(1 / 2 : ℝ) * S.LqUj q :=
    le_of_tendsto_of_tendsto hlim_rhs hlim_lhs hev_le
  have hdiv : -(2 * S.Z ^ 4) / BScript S.pairings S.B q =
      -2 * (S.Z ^ 4 / BScript S.pairings S.B q) := by ring
  rw [hdiv]
  linarith

end IsingNontrivialScattering.Proofs
