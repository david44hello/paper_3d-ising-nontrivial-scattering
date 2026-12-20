-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec3SourceDecay
import Mathlib.Analysis.SpecificLimits.Basic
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

theorem lem_fourrows (S : FourCurrentSystem)
    (q : Fin 4 → Vec3)
    (hq13 : q 0 = neg3 (q 2)) (hq24 : q 1 = neg3 (q 3))
    (hq_lt : ∀ i : Fin 4, norm3 (q i) < S.m) :
    0 < (∏ i : Fin 4, S.L (q i)) / BScript S.pairings S.B q ∧
    (∏ i : Fin 4, S.L (q i)) / BScript S.pairings S.B q ≤ S.LqD q ∧
    S.LqD_abs_convergent q := by
  have hP_pos : 0 < ∏ i : Fin 4, S.L (q i) :=
    Finset.prod_pos (fun i _ => S.hL_pos (q i) (hq_lt i))
  have hpairings_ne : S.pairings.Nonempty :=
    Finset.card_pos.mp (by rw [S.hpairings_card]; omega)
  have hB_pos : 0 < BScript S.pairings S.B q := by
    apply BScript_pos_of_lt hpairings_ne S.hB_pos
    intro i j _
    calc
      norm3 (add3 (q i) (q j)) ≤ norm3 (q i) + norm3 (q j) := norm3_add3_le _ _
      _ < S.m + S.m := add_lt_add (hq_lt i) (hq_lt j)
      _ = 2 * S.m := by ring
  refine ⟨div_pos hP_pos hB_pos, ?_, S.hLqD_convergent q hq13 hq24 hq_lt⟩
  apply sec4_volume_limit_fourrows (fun r => ∏ i : Fin 4, S.L_cutoff r (q i))
    (∏ i : Fin 4, S.L (q i)) (BScript S.pairings S.B q) (S.LqD q) hP_pos hB_pos
  · intro r
    exact Finset.prod_nonneg (fun i _ => S.hL_cutoff_nonneg r (q i) (hq_lt i))
  · exact tendsto_finsetProd Finset.univ (fun i _ => S.hL_cutoff_tendsto (q i) (hq_lt i))
  · intro r N hrN
    exact S.hhuang_cube_bound q hq13 hq24 hq_lt r N hrN

theorem prop_strict (S : FourCurrentSystem)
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
  have hpairings_ne : S.pairings.Nonempty :=
    Finset.card_pos.mp (by rw [S.hpairings_card]; omega)
  have hB_pos : 0 < BScript S.pairings S.B q :=
    BScript_pos_of_lt hpairings_ne S.hB_pos hq_sum
  have hneg : -(2 * S.Z ^ 4) / BScript S.pairings S.B q < 0 := by
    apply div_neg_of_neg_of_pos
    · have hZ4 : 0 < S.Z ^ 4 := pow_pos S.hZ_pos 4
      linarith
    · exact hB_pos
  refine ⟨S.hintJ_eq_LqUj z e hz0 hz2m he, ?_, hneg⟩
  obtain ⟨C_L, hCL_nonneg, hL_pole⟩ := S.hL_pole
  let F_lhs : ℝ → ℝ := fun r => -(1 / 2 : ℝ) * S.LqUj (fun i => smul3 r (q i))
  let F_rhs : ℝ → ℝ := fun r =>
    ((∏ i : Fin 4, ((S.m ^ 2 - r ^ 2 * S.m ^ 2) * S.L (smul3 r (q i)))) /
      BScript S.pairings S.B (fun i => smul3 r (q i))) *
    ∏ i : Fin 4,
      (filterPoly S.m S.oddMasses (-(r ^ 2 * S.m ^ 2)) * S.bHat (smul3 r (q i)))
  have hlim_lhs : Tendsto F_lhs (nhdsWithin 1 (Set.Iio 1)) (nhds (-(1 / 2 : ℝ) * S.LqUj q)) :=
    tendsto_const_nhds.mul (S.hLqUj_tendsto z e hz0 hz2m he)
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
    · exact (((S.hB_tendsto _ (hq_sum 0 2 (by decide))).add
        (S.hB_tendsto _ (hq_sum 0 3 (by decide)))).add
        (S.hB_tendsto _ (hq_sum 1 2 (by decide)))).add
        (S.hB_tendsto _ (hq_sum 1 3 (by decide)))
    · exact (((S.hB_tendsto _ (hq_sum 0 1 (by decide))).add
        (S.hB_tendsto _ (hq_sum 0 3 (by decide)))).add
        (S.hB_tendsto _ (hq_sum 2 1 (by decide)))).add
        (S.hB_tendsto _ (hq_sum 2 3 (by decide)))
    · exact (((S.hB_tendsto _ (hq_sum 0 1 (by decide))).add
        (S.hB_tendsto _ (hq_sum 0 2 (by decide)))).add
        (S.hB_tendsto _ (hq_sum 3 1 (by decide)))).add
        (S.hB_tendsto _ (hq_sum 3 2 (by decide)))
  have hlim_Q : Tendsto
      (fun r : ℝ => filterPoly S.m S.oddMasses (-(r ^ 2 * S.m ^ 2)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    (sec3_filter_poly_properties S.m S.hm_pos S.oddMasses S.hoddMasses).2.2.mono_left
      nhdsWithin_le_nhds
  have hlim_mult : Tendsto
      (fun r : ℝ => ∏ i : Fin 4,
        (filterPoly S.m S.oddMasses (-(r ^ 2 * S.m ^ 2)) * S.bHat (smul3 r (q i))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    have h1 := tendsto_finsetProd Finset.univ (fun i _ => by
      have hm := hlim_Q.mul (S.hbHat_tendsto z e hz0 hz2m he i)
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
    have hb_ev : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), ∀ i : Fin 4, 0 < S.bHat (smul3 r (q i)) := by
      rw [eventually_all]
      intro i
      exact (S.hbHat_tendsto z e hz0 hz2m he i).eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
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
    have hfour := (lem_fourrows S (fun i => smul3 r (q i)) hq13_r hq24_r hq_lt_r).2.1
    have hr2 : r ^ 2 < 1 := by nlinarith
    have hm2 : 0 < S.m ^ 2 := sq_pos_of_pos S.hm_pos
    have hfac_nonneg : 0 ≤ ∏ i : Fin 4,
        ((S.m ^ 2 - r ^ 2 * S.m ^ 2) *
          filterPoly S.m S.oddMasses (-(r ^ 2 * S.m ^ 2)) * S.bHat (smul3 r (q i))) := by
      apply Finset.prod_nonneg
      intro i _
      have h1 : 0 ≤ S.m ^ 2 - r ^ 2 * S.m ^ 2 := by nlinarith
      have h2 : 0 ≤ filterPoly S.m S.oddMasses (-(r ^ 2 * S.m ^ 2)) := by
        unfold filterPoly
        apply Finset.prod_nonneg
        intro l hl
        have hml : S.m < l := S.hoddMasses l hl
        apply div_nonneg <;> nlinarith [S.hm_pos]
      have h3 : 0 ≤ S.bHat (smul3 r (q i)) := le_of_lt (hbpos i)
      positivity
    have hmul := mul_le_mul_of_nonneg_right hfour hfac_nonneg
    dsimp only [F_lhs, F_rhs]
    rw [S.hamputation_id z e hz0 hz2m he r hr0 hr1]
    have hrew :
        ((∏ i : Fin 4, ((S.m ^ 2 - r ^ 2 * S.m ^ 2) * S.L (smul3 r (q i)))) /
          BScript S.pairings S.B (fun i => smul3 r (q i))) *
        ∏ i : Fin 4,
          (filterPoly S.m S.oddMasses (-(r ^ 2 * S.m ^ 2)) * S.bHat (smul3 r (q i))) =
        ((∏ i : Fin 4, S.L (smul3 r (q i))) /
          BScript S.pairings S.B (fun i => smul3 r (q i))) *
        ∏ i : Fin 4,
          ((S.m ^ 2 - r ^ 2 * S.m ^ 2) *
            filterPoly S.m S.oddMasses (-(r ^ 2 * S.m ^ 2)) * S.bHat (smul3 r (q i))) := by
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
