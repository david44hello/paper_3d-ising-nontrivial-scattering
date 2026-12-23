-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec3PairCoordsChange
public import IsingNontrivialScattering.Proofs.Sec4FourCurrent
public import IsingNontrivialScattering.Proofs.Sec6ClearedInversion
import IsingNontrivialScattering.Proofs.Sec6DoubleIntegral
public import IsingNontrivialScattering.Proofs.Sec6LSZFromFixedDisk
public import IsingNontrivialScattering.Proofs.Sec6LSZJointHolo
public import IsingNontrivialScattering.Proofs.Sec6PsiTransformA
public import IsingNontrivialScattering.Proofs.Sec6PsiTransformB
public import IsingNontrivialScattering.Proofs.Sec6PsiTransformC
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open Filter Topology MeasureTheory

/-! ### Section 6.1: Complete Unified Lemma 6.1 (`lem_lszdouble_of_system`)

Every clause with a test function `φ`, also those on `FTest` and `ATest`, is for bounded measurable `φ` that vanish outside
`ball2 r_k` and for `k, k'` of length below `r_k`. Combines all five Section 6.1 transform & holomorphy clauses —
- **(a)** `ursell4` of `ψ`-smeared field equals `Upsi_dens` (`sec6_psi_ursell4_eq`),
- **(b)** subthreshold exponential integrability of `Upsi_dens` and pointwise Eq. (6.2)
  `FVal = ADensity / ((Ω - z) * (Ω' - z))` (`sec6_psi_subthreshold_eq`),
- **(c)** for real `k, k'`, tested `∫ φ * FVal = S.FTest` for `0 < z < 2m` with `2m - z < min r_k r'`, and holomorphy of `S.FTest` on
  `slitDisk (2m) (min r_k r')` (`sec6_FTest_eq_tested_FVal`, `sec6_FTest_holo_slitDisk`),
- **(d)** `ATest = ∫ φ * ADensity` for `0 < z < 2m` with `2m - z < min r_k r'` (`S.hJ_sub_same`),
- **(e)** joint holomorphy of `(h, ρ₀)` in `(z, k, k')` with `ρ₀` chosen before `φ` and uniform
  bounds `‖h‖ ≤ C_A * M_φ`, `∫ ‖ρ₀‖ ≤ C_A` (`sec6_lsz_double_joint_holo`) —
together with the cleared inversion off the cut where `z ≠ Ω` and `z ≠ Ω'` for all `|P| < r₀`, on-shell Eq. (6.3),
and forward `P = 0` evaluation linked to `intJ`, all on a single common `(r_k, r', B₁, C_A, ρ₀)`.
-/

theorem lem_lszdouble_of_system (S : LSZDoubleSystem)
    (E : FourCurrentLatticeLimit S.fourCurrent)
    (T : FourCurrentTestedField S.fourCurrent)
    (SL : SourceSlabLimit S.fourCurrent.source) :
    ∃ (r_k r' B₁ C_A : ℝ) (ρ₀ : (ℝ × Vec2) → CVec2 → CVec2 → ℂ),
      0 < r_k ∧ r_k ≤ S.r₀ ∧ 0 < r' ∧ r' ≤ S.r₀ ∧ 2 * S.m < B₁ ∧ B₁ ≤ S.B ∧ 0 ≤ C_A ∧
      -- Clause (e): joint holomorphy of `(h, ρ₀)` in `(z, k, k')` with `ρ₀` chosen before `φ`
      (∀ q : ℝ × Vec2,
        DifferentiableOn ℂ (fun p : CVec2 × CVec2 => ρ₀ q p.1 p.2)
          ({k : CVec2 | cnorm2 k < r_k} ×ˢ {k' : CVec2 | cnorm2 k' < r_k})) ∧
      (∀ k k' : CVec2, cnorm2 k < r_k → cnorm2 k' < r_k →
        Measurable (fun q : ℝ × Vec2 => ρ₀ q k k') ∧
        IntegrableOn (fun q : ℝ × Vec2 => ρ₀ q k k')
          (Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2)) S.μ_S ∧
        ∫ q in Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2), ‖ρ₀ q k k'‖ ∂S.μ_S ≤ C_A) ∧
      (∀ (φ : Vec2 → ℂ) (M_φ : ℝ), 0 ≤ M_φ → Measurable φ →
        (∀ P : Vec2, ‖φ P‖ ≤ M_φ) → (∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0) →
        ∃ h : ℂ × CVec2 × CVec2 → ℂ,
          DifferentiableOn ℂ h
            (Metric.ball ((2 * S.m : ℝ) : ℂ) r' ×ˢ
              ({k : CVec2 | cnorm2 k < r_k} ×ˢ {k' : CVec2 | cnorm2 k' < r_k})) ∧
          (∀ z ∈ Metric.ball ((2 * S.m : ℝ) : ℂ) r', ∀ k k' : CVec2,
            cnorm2 k < r_k → cnorm2 k' < r_k → ‖h (z, k, k')‖ ≤ C_A * M_φ) ∧
          (∀ z ∈ slitDisk (2 * S.m) r', ∀ k k' : CVec2,
            cnorm2 k < r_k → cnorm2 k' < r_k →
            S.ATest z φ k k' = h (z, k, k') +
              ∫ q in Set.Icc (2 * S.m) B₁ ×ˢ (Set.univ : Set Vec2),
                φ q.2 * ρ₀ q k k' / ((q.1 : ℂ) - z) ∂S.μ_S)) ∧
      -- Clause (a): `Upsi_dens` is the connected 4-point function of `ψ`
      (∀ x : Fin 4 → Vec3,
        ursell4 S.fourCurrent.source.P
          (fun i w => T.φ (fun y => psiKernel S.fourCurrent (sub3 (x i) y)) w) =
          Upsi_dens S.fourCurrent
            (sub3 (x 0) (x 3), sub3 (x 1) (x 3), sub3 (x 2) (x 3))) ∧
      -- Clause (b): subthreshold exponential integrability of `Upsi_dens` and pointwise Eq. (6.2)
      (∀ (z : ℝ) (P k k' : Vec2), 0 < z → z < 2 * S.m →
        let Ω : ℂ := comegaPlus S.m P (ofRealVec2 k) + comegaMinus S.m P (ofRealVec2 k)
        let Ω' : ℂ := comegaPlus S.m P (ofRealVec2 k') + comegaMinus S.m P (ofRealVec2 k')
        Integrable (fun p : ℝ × (Vec2 × Vec2 × Vec2) =>
          Real.exp (z * p.1) *
            |Upsi_dens S.fourCurrent (pairCoordsDiffFun ((p.1, S.s, S.s'), p.2))|) volume ∧
        FVal S.fixedDisk (z : ℂ) P S.s (ofRealVec2 k) S.s' (ofRealVec2 k') =
          S.ADensity (z : ℂ) P (ofRealVec2 k) (ofRealVec2 k') / ((Ω - (z : ℂ)) * (Ω' - (z : ℂ)))) ∧
      -- Clause (c): `S.FTest` agrees with tested `FVal` below threshold and is holomorphic on `slitDisk`
      (∀ (k k' : Vec2), norm2 k < r_k → norm2 k' < r_k →
        ∀ (φ : Vec2 → ℂ) (M_φ : ℝ), 0 ≤ M_φ → Measurable φ →
          (∀ P : Vec2, ‖φ P‖ ≤ M_φ) → (∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0) →
          (∀ z : ℝ, 0 < z → z < 2 * S.m → 2 * S.m - z < min r_k r' →
            (∫ P : Vec2, φ P * FVal S.fixedDisk (z : ℂ) P S.s (ofRealVec2 k) S.s' (ofRealVec2 k')) =
              S.FTest (z : ℂ) φ (ofRealVec2 k) (ofRealVec2 k')) ∧
          DifferentiableOn ℂ (fun z => S.FTest z φ (ofRealVec2 k) (ofRealVec2 k'))
            (slitDisk (2 * S.m) (min r_k r'))) ∧
      -- Clause (d): `S.ATest` agrees with tested `S.ADensity` below threshold on the common radius
      (∀ (z : ℝ) (k k' : CVec2), 0 < z → z < 2 * S.m → 2 * S.m - z < min r_k r' →
        cnorm2 k < r_k → cnorm2 k' < r_k →
        ∀ (φ : Vec2 → ℂ), Measurable φ → (∃ M : ℝ, ∀ P : Vec2, ‖φ P‖ ≤ M) →
          (∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0) →
          S.ATest (z : ℂ) φ k k' = ∫ P : Vec2, φ P * S.ADensity (z : ℂ) P k k') ∧
      -- Cleared inversion identity
      (∀ (z : ℂ) (φ : Vec2 → ℂ) (k k' : CVec2),
        ‖z - (2 * S.m : ℂ)‖ < min r_k r' → (z.im ≠ 0 ∨ z.re < 2 * S.m) →
        cnorm2 k < r_k → cnorm2 k' < r_k → Measurable φ → (∃ M, ∀ P, ‖φ P‖ ≤ M) →
        (∀ P, ¬ norm2 P < r_k → φ P = 0) →
        (∀ P, norm2 P < S.r₀ →
          z ≠ comegaPlus S.m P k + comegaMinus S.m P k ∧
          z ≠ comegaPlus S.m P k' + comegaMinus S.m P k') →
        S.FTest z φ k k' = S.ATest z
          (fun P => φ P / ((comegaPlus S.m P k + comegaMinus S.m P k - z) *
            (comegaPlus S.m P k' + comegaMinus S.m P k' - z))) k k') ∧
      -- On-shell Eq. (6.3)
      (∀ (z : ℂ) (P : Vec2) (k k' : CVec2),
        let ω₁ := comegaPlus S.m P k; let ω₂ := comegaMinus S.m P k
        let ω₁' := comegaPlus S.m P k'; let ω₂' := comegaMinus S.m P k'
        let δ := (ω₁ - ω₂) / 2; let δ' := (ω₁' - ω₂') / 2
        z = ω₁ + ω₂ → z = ω₁' + ω₂' →
        S.ADensity z P k k' =
          (Complex.exp (-δ * (S.s : ℂ) - δ' * (S.s' : ℂ)) / (16 * ω₁ * ω₂ * ω₁' * ω₂')) *
            ∫ uv : ℝ × ℝ, Complex.exp (δ * (uv.1 : ℂ) + δ' * (uv.2 : ℂ)) * S.JDens z P uv.1 uv.2 k k') ∧
      -- Forward `P = 0` evaluation linked to `intJ`
      (∀ (z : ℝ) (e : Vec2), 0 < z → z < 2 * S.m → 2 * S.m - z < min r_k (r_k ^ 2 / (2 * S.m)) →
        onUnitCircle e →
        let k := boostKSubthreshold S.m z e
        cnorm2 k < r_k ∧ comegaPlus S.m (0, 0) k = ((z / 2 : ℝ) : ℂ) ∧
        comegaMinus S.m (0, 0) k = ((z / 2 : ℝ) : ℂ) ∧
        S.ADensity (z : ℂ) (0, 0) k k =
          (1 / (16 * ((z / 2 : ℝ) : ℂ) ^ 4)) * (S.fourCurrent.intJ z e : ℂ)) := by
  obtain ⟨r_k_e, r'_e, B₁, C_A, ρ₀, hrke_pos, hrke_r0, hr'e_pos, hr'e_r0, hB₁_gt, hB₁_le, hCA_nn,
      hρ_holo, hρ_int, hATest_e⟩ := sec6_lsz_double_joint_holo S
  obtain ⟨r_k_c, r'_c, hrkc_pos, hrkc_r0, hr'c_pos, hr'c_r0, hFTest_holo⟩ := sec6_FTest_holo_slitDisk S
  obtain ⟨r₁, hr₁_pos, hr₁_r0, hJ_sub⟩ := S.hJ_sub_same
  obtain ⟨r_k_cl, r'_cl, hr_kcl_pos, _, hr'_cl_pos, _, hcleared⟩ :=
    sec6_lszDoubleFTest_compact_support_inversion S.m S.B S.r₀ S.C_J S.c_J S.s S.s'
      S.hm_pos S.hB_gt S.hr₀ S.hCJ S.hcJ S.μ_R S.μ_S S.R_J S.ν_J
      (fun k k' hk hk' => (S.hR_props k k' hk hk').1)
      (fun k k' hk hk' => (S.hR_props k k' hk hk').2.1)
      (fun k k' hk hk' z hz u v => ((S.hR_props k k' hk hk').2.2 z hz u v).2)
      (fun k k' hk hk' z hz u v => ((S.hR_props k k' hk hk').2.2 z hz u v).1)
      (fun k k' hk hk' => (S.hν_props k k' hk hk').1)
      (fun k k' hk hk' u v => ((S.hν_props k k' hk hk').2 u v).2)
      (fun k k' hk hk' u v => ((S.hν_props k k' hk hk').2 u v).1)
  let r_k : ℝ := min r_k_e (min r_k_c (min r₁ (min (r_k_cl / 2) (S.r₀ / 2))))
  let r' : ℝ := min r'_e (min r'_c (min r₁ r'_cl))
  have hrk_pos : 0 < r_k :=
    lt_min hrke_pos (lt_min hrkc_pos (lt_min hr₁_pos (lt_min (half_pos hr_kcl_pos) (half_pos S.hr₀))))
  have hr'_pos : 0 < r' := lt_min hr'e_pos (lt_min hr'c_pos (lt_min hr₁_pos hr'_cl_pos))
  have hrk_le_e : r_k ≤ r_k_e := min_le_left _ _
  have hrk_le_c : r_k ≤ r_k_c := (min_le_right _ _).trans (min_le_left _ _)
  have hrk_le_1 : r_k ≤ r₁ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hrk_lt_cl : r_k < r_k_cl :=
    lt_of_le_of_lt ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
      (half_lt_self hr_kcl_pos)
  have hrk_lt_r0 : r_k < S.r₀ :=
    lt_of_le_of_lt ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
      (half_lt_self S.hr₀)
  have hrk_r0 : r_k ≤ S.r₀ := hrk_lt_r0.le
  have hr'_le_e : r' ≤ r'_e := min_le_left _ _
  have hr'_le_c : r' ≤ r'_c := (min_le_right _ _).trans (min_le_left _ _)
  have hr'_le_1 : r' ≤ r₁ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr'_le_cl : r' ≤ r'_cl := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hr'_r0 : r' ≤ S.r₀ := hr'_le_e.trans hr'e_r0
  refine ⟨r_k, r', B₁, C_A, ρ₀, hrk_pos, hrk_r0, hr'_pos, hr'_r0, hB₁_gt, hB₁_le, hCA_nn,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (e1) Holomorphy of `ρ₀ q`
  · intro q
    exact (hρ_holo q).mono (Set.prod_mono (fun k hk => lt_of_lt_of_le hk hrk_le_e)
      (fun k' hk' => lt_of_lt_of_le hk' hrk_le_e))
  -- (e2) Measurability, integrability, and `C_A` bound of `ρ₀`
  · intro k k' hk hk'
    exact hρ_int k k' (lt_of_lt_of_le hk hrk_le_e) (lt_of_lt_of_le hk' hrk_le_e)
  -- (e3) Holomorphic remainder `h` with `C_A * M_φ` bound and splitting
  · intro φ M_φ hMφ hφ_meas hφ_bd hφ_supp
    have hφ_supp_e : ∀ P : Vec2, ¬ norm2 P < r_k_e → φ P = 0 :=
      fun P hP => hφ_supp P (fun hlt => hP (lt_of_lt_of_le hlt hrk_le_e))
    obtain ⟨h, hh_holo, hh_bd, hh_eq⟩ := hATest_e φ M_φ hMφ hφ_meas hφ_bd hφ_supp_e
    refine ⟨h, hh_holo.mono (Set.prod_mono (Metric.ball_subset_ball hr'_le_e)
      (Set.prod_mono (fun k hk => lt_of_lt_of_le hk hrk_le_e) (fun k' hk' => lt_of_lt_of_le hk' hrk_le_e))),
      fun z hz k k' hk hk' => hh_bd z (Metric.ball_subset_ball hr'_le_e hz) k k'
        (lt_of_lt_of_le hk hrk_le_e) (lt_of_lt_of_le hk' hrk_le_e),
      fun z hz k k' hk hk' => hh_eq z ⟨Metric.ball_subset_ball hr'_le_e hz.1, hz.2⟩ k k'
        (lt_of_lt_of_le hk hrk_le_e) (lt_of_lt_of_le hk' hrk_le_e)⟩
  -- (a) `ursell4` of `ψ` = `Upsi_dens`
  · exact sec6_psi_ursell4_eq S.fourCurrent E T
  -- (b) Subthreshold integrability + pointwise Eq. (6.2)
  · intro z P k k' hz0 hz2m
    exact sec6_psi_subthreshold_eq S E z hz0 hz2m P k k'
  -- (c) Tested `FVal` = `S.FTest` + holomorphy of `S.FTest` on `slitDisk (2m) (min r_k r')`
  · intro k k' hk hk' φ M_φ hMφ hφ_meas hφ_bd hφ_supp
    refine ⟨fun z hz0 hz2m hclose =>
        sec6_FTest_eq_tested_FVal S E r_k (min r_k r') hrk_pos hrk_r0
          ((min_le_left _ _).trans hrk_r0) k k' hk hk' φ M_φ hMφ hφ_meas hφ_bd hφ_supp
          z hz0 hz2m hclose, ?_⟩
    have hφ_supp_c : ∀ P : Vec2, ¬ norm2 P < r_k_c → φ P = 0 :=
      fun P hP => hφ_supp P (fun hlt => hP (lt_of_lt_of_le hlt hrk_le_c))
    have hdiff := hFTest_holo k k' (lt_of_lt_of_le hk hrk_le_c) (lt_of_lt_of_le hk' hrk_le_c)
      φ M_φ hMφ hφ_meas hφ_bd hφ_supp_c
    exact hdiff.mono fun z hz =>
      ⟨Metric.ball_subset_ball ((min_le_right _ _).trans hr'_le_c) hz.1, hz.2⟩
  -- (d) `hJ_sub_same` on common radius
  · intro z k k' hz0 hz2m hclose hk hk' φ hφ_meas hφ_bd hφ_supp
    exact hJ_sub z k k' hz0 hz2m
      (lt_of_lt_of_le hclose ((min_le_right _ _).trans hr'_le_1))
      (lt_of_lt_of_le hk hrk_le_1) (lt_of_lt_of_le hk' hrk_le_1)
      φ hφ_meas hφ_bd (fun P hP => hφ_supp P (fun hlt => hP (lt_of_lt_of_le hlt hrk_le_1)))
  -- Cleared inversion identity
  · intro z φ k k' hz hoff hk hk' hφ_meas hφ_bd hφ_supp hne
    obtain ⟨M, hM⟩ := hφ_bd
    have hz_slit : z ∈ slitDisk (2 * S.m) r'_cl := by
      refine ⟨Metric.mem_ball.mpr ?_, fun ⟨him, hre⟩ => hoff.elim (fun h => h him) (fun h => not_le_of_gt h hre)⟩
      rw [Complex.dist_eq, Complex.ofReal_mul, Complex.ofReal_ofNat]
      exact lt_of_lt_of_le hz ((min_le_right _ _).trans hr'_le_cl)
    have hne_in : ∀ P : Vec2, norm2 P ≤ r_k →
        z ≠ comegaPlus S.m P k + comegaMinus S.m P k ∧ z ≠ comegaPlus S.m P k' + comegaMinus S.m P k' :=
      fun P hP => hne P (lt_of_le_of_lt hP hrk_lt_r0)
    have hφ_supp_in : ∀ P : Vec2, ¬ norm2 P ≤ r_k → φ P = 0 :=
      fun P hP => hφ_supp P (fun hlt => hP hlt.le)
    have hcl := hcleared k k' (lt_trans hk hrk_lt_cl) (lt_trans hk' hrk_lt_cl) r_k hrk_lt_cl
      z hz_slit hne_in φ (max M 0) (le_max_right M 0) hφ_meas
      (fun P => le_trans (hM P) (le_max_left M 0)) hφ_supp_in
    exact hcl.2.2
  -- On-shell Eq. (6.3)
  · intro z P k k'
    dsimp only
    intro hz1 hz2
    exact sec6_lsz_double_onshell z (comegaPlus S.m P k) (comegaMinus S.m P k)
      (comegaPlus S.m P k') (comegaMinus S.m P k') S.s S.s' (fun u v => S.JDens z P u v k k') hz1 hz2
  -- Forward `P = 0` evaluation linked to `intJ`
  · intro z e hz0 hz2m hclose he
    dsimp only
    have hp0 := sec6_lsz_subthreshold_p0 S.m z e S.s S.s'
      (fun u v => S.JDens (z : ℂ) (0, 0) u v (boostKSubthreshold S.m z e) (boostKSubthreshold S.m z e))
      S.hm_pos hz0 hz2m he
    dsimp only at hp0
    obtain ⟨hwp, hwm, hcnorm, hint_eq⟩ := hp0
    have hk_lt : cnorm2 (boostKSubthreshold S.m z e) < r_k := by
      rw [hcnorm]
      have hclose2 : 2 * S.m - z < r_k ^ 2 / (2 * S.m) := lt_of_lt_of_le hclose (min_le_right _ _)
      have hprod : (2 * S.m - z) * (2 * S.m + z) < 4 * S.m * (r_k ^ 2 / (2 * S.m)) := by
        have hsum : 2 * S.m + z < 4 * S.m := by linarith
        have hpos2 : 0 < 2 * S.m + z := by linarith
        have hmul1 : (2 * S.m - z) * (2 * S.m + z) < (r_k ^ 2 / (2 * S.m)) * (2 * S.m + z) :=
          mul_lt_mul_of_pos_right hclose2 hpos2
        have hmul2 : (r_k ^ 2 / (2 * S.m)) * (2 * S.m + z) < (r_k ^ 2 / (2 * S.m)) * (4 * S.m) :=
          mul_lt_mul_of_pos_left hsum (div_pos (sq_pos_of_pos hrk_pos) (by linarith [S.hm_pos]))
        linarith
      have h4m : 4 * S.m * (r_k ^ 2 / (2 * S.m)) = 2 * r_k ^ 2 := by
        field_simp [ne_of_gt S.hm_pos]; ring
      have hsq_lt : S.m ^ 2 - z ^ 2 / 4 < r_k ^ 2 := by
        have hfac : S.m ^ 2 - z ^ 2 / 4 = (2 * S.m - z) * (2 * S.m + z) / 4 := by ring
        rw [h4m] at hprod
        rw [hfac]
        linarith [sq_pos_of_pos hrk_pos]
      calc Real.sqrt (S.m ^ 2 - z ^ 2 / 4) < Real.sqrt (r_k ^ 2) :=
            Real.sqrt_lt_sqrt (by nlinarith) hsq_lt
        _ = r_k := Real.sqrt_sq hrk_pos.le
    refine ⟨hk_lt, hwp, hwm, ?_⟩
    unfold LSZDoubleSystem.ADensity lszDoubleADensity
    rw [hint_eq]
    have hz2m' : z < 2 * S.fourCurrent.m := by rwa [S.hm_eq]
    have hUj_int := fourCurrent_Uj_integrable S.fourCurrent E T SL z e hz0 hz2m' he
    have hprod_c := (sec3_prod_intJ_complex_eq_LqUj S.fourCurrent.m z e S.fourCurrent.Uj_dens hUj_int).2
    have hintJ_eq := (prop_strict S.fourCurrent E T SL z e hz0 hz2m' he).1
    dsimp only [FourCurrentSystem.LqUj] at hintJ_eq
    have hae_p0 := lszDouble_p0_JVal_ae_eq S.fourCurrent.m z e S.fourCurrent.Uj_dens hUj_int
    have hcongr : (∫ uv : ℝ × ℝ, S.JDens (z : ℂ) (0, 0) uv.1 uv.2
        (boostKSubthreshold S.m z e) (boostKSubthreshold S.m z e)) =
        ∫ uv : ℝ × ℝ, (JSliceSubthreshold S.fourCurrent.m z e S.fourCurrent.Uj_dens uv.1 uv.2 : ℂ) := by
      refine MeasureTheory.integral_congr_ae (hae_p0.mono fun uv huv => ?_)
      dsimp only [LSZDoubleSystem.JDens, FixedDiskSystem.JVal, FixedDiskSystem.c_T]
      rw [← S.hm_eq]
      exact huv
    rw [hcongr, hprod_c, ← hintJ_eq]

end
end IsingNontrivialScattering.Proofs
