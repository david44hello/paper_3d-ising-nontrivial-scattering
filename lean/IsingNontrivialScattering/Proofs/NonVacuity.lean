-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec2OddSpectrum
import IsingNontrivialScattering.Proofs.Sec3SourceDecay

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators
open Filter Topology

private noncomputable def witnessOddSpectrum : OddSpectrumSystem where
  m := 1
  hm_pos := zero_lt_one
  evenSpec := Set.Ici 2
  oddSpec := {1} ∪ Set.Ici 3
  oddMult := fun _ => 1
  hodd_lower_gap := fun μ hμ => by
    rcases hμ with h1 | h3
    · rw [Set.mem_singleton_iff] at h1; linarith
    · have : (3 : ℝ) ≤ μ := h3; linarith
  even_cylinder_doubling := fun γ _ hγ μ hμ => by
    have : (2 : ℝ) ≤ μ := hμ
    linarith
  oddCount := fun _ _ => 0
  oddCount_nonneg := fun _ _ => le_rfl
  oddCount_mono := fun _ _ _ _ => le_rfl
  dyadic_odd_recursion := fun b _ hb => by
    refine ⟨(b + 3) / 2, (b + 9) / 4, by linarith, by linarith, by linarith,
      0, fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl,
      ⟨0, by linarith, fun _ => by simp⟩, ⟨0, fun _ => by simp⟩, ?_⟩
    intro k z _ _
    norm_num
  odd_sampling_lower := fun b _ h1b hby hy3 hnot => by
    exfalso
    apply hnot
    have hb3 : b < 3 := by linarith
    have hsub : ({(1 : ℝ)} ∪ Set.Ici 3) ∩ Set.Iic b = {1} := by
      ext μ
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ici,
        Set.mem_Iic]
      constructor
      · rintro ⟨h1 | h3, hleb⟩
        · exact h1
        · linarith
      · intro h
        subst h
        exact ⟨Or.inl rfl, h1b⟩
    rw [FiniteIsolatedShells, hsub]
    refine ⟨Set.finite_singleton 1, ?_⟩
    intro μ hμ
    rw [Set.mem_singleton_iff] at hμ
    subst hμ
    refine ⟨⟨1, zero_lt_one, ?_⟩, by simp⟩
    intro μ' hμ' hdist
    rcases hμ' with h1 | h3
    · exact h1
    · have : (3 : ℝ) ≤ μ' := h3
      rw [abs_lt] at hdist
      linarith
  two_particle_in_even := fun p₁ p₂ => by
    have h := (sec2_multiparticle_kinematics 1 zero_lt_one).1 p₁ p₂
    simpa using h
  three_particle_in_odd := fun p₁ p₂ p₃ => by
    have h := (sec2_multiparticle_kinematics 1 zero_lt_one).2.2.1 p₁ p₂ p₃
    exact Or.inr (by simpa using h)
  evenPushforwardMass := fun _ => 1
  oddPushforwardMass := fun _ => 1
  evenPushforwardAC := True
  oddPushforwardAC := True
  heven_ac := trivial
  hodd_ac := trivial
  heven_charged_of_attained := fun _ _ _ _ _ => zero_lt_one
  hodd_charged_of_attained := fun _ _ _ _ _ => zero_lt_one

private noncomputable def witnessSourceDecay : SourceDecaySystem where
  m := 1
  M := 5 / 2
  hm_pos := zero_lt_one
  hM_lower := by norm_num
  hM_upper := by norm_num
  oddMasses := ∅
  hoddMasses := fun _ hl => False.elim (Finset.notMem_empty _ hl)
  UjDerivAbs := fun _ _ => 0
  hUjDerivAbs_nonneg := fun _ _ => le_rfl
  axis_gamma_bound := fun _ => ⟨1, zero_lt_one, fun _ _ _ _ _ _ => by positivity⟩

private noncomputable def witnessFourCurrent : FourCurrentSystem where
  m := 1
  Z := 1
  hm_pos := zero_lt_one
  hZ_pos := zero_lt_one
  oddMasses := ∅
  hoddMasses := fun _ hl => False.elim (Finset.notMem_empty _ hl)
  pairings := {.p12_34, .p13_24}
  hpairings_card := by decide
  L := fun a => 1 / (1 - normSq3 a)
  B := fun _ => 1
  LqD := fun q => (∏ i : Fin 4, (1 / (1 - normSq3 (q i)))) / 8
  LqD_abs_convergent := fun _ => True
  LqUj := fun _ => -(1 / 4)
  intJ := fun _ _ => -(1 / 4)
  bHat := fun _ => 1
  hL_pos := fun a ha => by
    have hsq_nonneg : 0 ≤ normSq3 a := by unfold normSq3 dot3; nlinarith
    have hsq_lt : normSq3 a < 1 := by
      have h2 := pow_lt_pow_left₀ ha (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      dsimp only [norm3] at h2
      rw [Real.sq_sqrt hsq_nonneg, one_pow] at h2
      exact h2
    have hpos : 0 < 1 - normSq3 a := by linarith
    positivity
  hB_pos := fun _ _ => zero_lt_one
  hL_pole := ⟨0, le_rfl, fun a _ => by simp⟩
  L_cutoff := fun _ a => 1 / (1 - normSq3 a)
  hL_cutoff_tendsto := fun _ _ => tendsto_const_nhds
  hL_cutoff_nonneg := fun _ a ha => by
    have hsq_nonneg : 0 ≤ normSq3 a := by unfold normSq3 dot3; nlinarith
    have hsq_lt : normSq3 a < 1 := by
      have h2 := pow_lt_pow_left₀ ha (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      dsimp only [norm3] at h2
      rw [Real.sq_sqrt hsq_nonneg, one_pow] at h2
      exact h2
    have hpos : 0 < 1 - normSq3 a := by linarith
    positivity
  hhuang_cube_bound := fun q _ _ hq_lt r N hrN => by
    have hB8 : BScript ({.p12_34, .p13_24} : Finset Pairing4) (fun _ => 1) q = 8 := by
      simp [BScript, pairingBubbleSum]; norm_num
    rw [hB8]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le r) hrN)
    have hfrac_le : ((N - r : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]
      exact Nat.cast_le.mpr (Nat.sub_le N r)
    have hfrac_nonneg : 0 ≤ ((N - r : ℕ) : ℝ) / (N : ℝ) := by positivity
    have hcube_le : (((N - r : ℕ) : ℝ) / (N : ℝ)) ^ 3 ≤ 1 := by
      calc (((N - r : ℕ) : ℝ) / (N : ℝ)) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hfrac_nonneg hfrac_le 3
        _ = 1 := one_pow 3
    set P : ℝ := ∏ i : Fin 4, (1 / (1 - normSq3 (q i)))
    have hP_nonneg : 0 ≤ P := by
      apply Finset.prod_nonneg
      intro i _
      have hsq_nonneg : 0 ≤ normSq3 (q i) := by unfold normSq3 dot3; nlinarith
      have hsq_lt : normSq3 (q i) < 1 := by
        have h2 := pow_lt_pow_left₀ (hq_lt i) (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
        dsimp only [norm3] at h2
        rw [Real.sq_sqrt hsq_nonneg, one_pow] at h2
        exact h2
      have hpos : 0 < 1 - normSq3 (q i) := by linarith
      positivity
    have hrhs : P / 8 * (8 * P) = P ^ 2 := by ring
    rw [hrhs]
    have hmul : (((N - r : ℕ) : ℝ) / (N : ℝ)) ^ 3 * P ≤ P := by
      calc (((N - r : ℕ) : ℝ) / (N : ℝ)) ^ 3 * P ≤ 1 * P := mul_le_mul_of_nonneg_right hcube_le hP_nonneg
        _ = P := one_mul P
    exact pow_le_pow_left₀ (by positivity) hmul 2
  hLqD_convergent := fun _ _ _ _ => trivial
  hamputation_id := fun z e hz0 hz2m he r hr0 hr1 => by
    have hq_norm := (sec3_pair_coords_geometry.2 1 z e zero_lt_one hz0 (by linarith) he).2.2.1
    have h1r : (1 : ℝ) - r ^ 2 ≠ 0 := by nlinarith
    have hterm : ∀ i : Fin 4,
        normSq3 (smul3 r (subthresholdMomenta 1 z e i)) = r ^ 2 := by
      intro i
      have hqi := hq_norm i
      have hsq_nonneg : 0 ≤ normSq3 (subthresholdMomenta 1 z e i) := by
        unfold normSq3 dot3; nlinarith
      have hsq1 : normSq3 (subthresholdMomenta 1 z e i) = 1 := by
        have h2 := congrArg (fun t => t ^ 2) hqi
        dsimp only [norm3] at h2
        rw [Real.sq_sqrt hsq_nonneg, one_pow] at h2
        exact h2
      unfold normSq3 dot3 at hsq1
      unfold normSq3 dot3 smul3
      nlinarith
    simp only [filterPoly, Finset.prod_empty, mul_one, one_pow]
    have hprod_eq :
        (∏ i : Fin 4, (1 / (1 - normSq3 (smul3 r (subthresholdMomenta 1 z e i))))) / 8 *
          (∏ _i : Fin 4, (1 - r ^ 2)) = 1 / 8 := by
      have hp1 : (∏ i : Fin 4, (1 / (1 - normSq3 (smul3 r (subthresholdMomenta 1 z e i))))) =
          (1 / (1 - r ^ 2)) ^ 4 := by
        have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
            1 / (1 - normSq3 (smul3 r (subthresholdMomenta 1 z e i))) = 1 / (1 - r ^ 2) :=
          fun i _ => by rw [hterm i]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hp2 : (∏ _i : Fin 4, (1 - r ^ 2)) = (1 - r ^ 2) ^ 4 := by
        simp [Finset.prod_const]
      rw [hp1, hp2]
      field_simp [h1r]
    rw [hprod_eq]
    norm_num
  hbHat_tendsto := fun _ _ _ _ _ _ => tendsto_const_nhds
  hB_tendsto := fun _ _ => tendsto_const_nhds
  hLqUj_tendsto := fun _ _ _ _ _ => tendsto_const_nhds
  hintJ_eq_LqUj := fun _ _ _ _ _ => rfl

private noncomputable def witnessFixedDisk : FixedDiskSystem where
  m := 1
  B := 5 / 2
  M := 11 / 4
  hm_pos := zero_lt_one
  hB_lower := by norm_num
  hB_upper := by norm_num
  MeasK := Unit
  JVal := fun _ _ _ _ _ => ()
  RVal := fun _ _ _ _ _ => ()
  CauchyVal := fun _ _ _ _ _ => ()
  addMeas := fun _ _ => ()
  RTV := fun _ _ _ _ _ => 0
  nuTV := fun _ _ _ _ => 0
  RHolomorphicOn := fun _ => True
  nuHolomorphicOn := fun _ => True
  WNorm := fun _ _ => 0
  hWNorm_nonneg := fun _ _ => le_rfl
  hWNorm_time_bound := ⟨1, zero_lt_one, fun _ _ _ _ => by simp; positivity⟩
  hWNorm_space_bound := ⟨1, zero_lt_one, fun _ _ _ _ _ => by simp; positivity⟩
  DT_TV := fun _ _ _ _ _ => 0
  hDT_nonneg := fun _ _ _ _ _ => le_rfl
  hDT_diam_bound := fun _ _ _ => ⟨1, zero_lt_one, fun _ _ _ _ _ _ => by positivity⟩
  hDT_high_energy_bound := ⟨1, zero_lt_one, fun _ _ _ _ _ _ => by positivity⟩
  hlaplace_fourier_from_decay := fun _ _ =>
    ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, trivial, trivial,
      fun _ _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ => by simp; positivity⟩

private noncomputable def witnessLSZDouble : LSZDoubleSystem where
  m := 1
  hm_pos := zero_lt_one
  s := 3
  s' := 3
  hs_gt := by norm_num
  hs'_gt := by norm_num
  TestP := Unit
  testSupport := fun _ => ∅
  mulDenom := fun _ _ _ _ => ()
  mulInvDenom := fun _ _ _ _ => ()
  hmulInvDenom_support := fun _ _ _ _ => Set.Subset.rfl
  FTest := fun _ _ _ _ => 0
  ATest := fun _ _ _ _ => 0
  ADensity := fun _ _ _ _ => 0
  omega1 := fun _ _ => 1
  omega2 := fun _ _ => 1
  weightedJInt := fun _ _ _ _ => 0
  A_is_holo_plus_cauchy := fun _ => True
  hconvolution_factor := ⟨1, zero_lt_one, trivial,
    fun _ _ _ _ => ⟨one_ne_zero, one_ne_zero⟩,
    fun _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp⟩

private noncomputable def witnessLSZSource : LSZSourceSystem where
  m := 1
  hm_pos := zero_lt_one
  cDepth := 3
  s := 3
  hs_gt := by norm_num
  hc_large := by norm_num
  State := ℝ
  instNormed := inferInstance
  Profile := Unit
  Cutoff := Unit
  nearThresholdCutoff := fun _ => True
  evolvedOrderedPair := fun _ _ _ => 0
  retainedCookState := fun _ _ _ => 0
  outgoingLimit := fun _ _ => 0
  incomingLimit := fun _ _ => 0
  hcommutator_tendsto := fun _ _ _ => by simp
  hcook_tendsto := fun _ _ _ => by simp

private noncomputable def witnessScattering : ScatteringSystem where
  m := 1
  hm_pos := zero_lt_one
  fourCurrent := witnessFourCurrent
  hm_eq := rfl
  Packet := ℂ × UnitCircle × Vec2 × ℝ
  PhysState := ℂ × Bool
  W_in := fun p => (p.1, false)
  W_out := fun p => (p.1, true)
  smulPacket := fun c p => (c * p.1, p.2)
  smulState := fun c x => (c * x.1, x.2)
  physInner := fun x y => if x.2 = y.2 then 0 else starRingEnd ℂ x.1 * y.1
  freeInner := fun _ _ => 0
  hW_in_smul := fun _ _ => rfl
  hW_out_smul := fun _ _ => rfl
  hphysInner_conj_left := fun c x y => by
    by_cases h : x.2 = y.2
    · simp [h]
    · simp [h, map_mul, mul_assoc]
  hphysInner_linear_right := fun c x y => by
    by_cases h : x.2 = y.2
    · simp [h]
    · simp [h]; ring
  hfreeInner_conj_left := fun _ _ _ => by simp
  hfreeInner_linear_right := fun _ _ _ => by simp
  hW_in_isometry := fun _ _ => by simp
  hW_out_isometry := fun _ _ => by simp
  energySupport := fun p => {p.2.2.2}
  momSupport := fun p => {p.2.2.1}
  arcSupport := fun p => {p.2.1}
  directOverlap := fun _ _ => 0
  exchangedOverlap := fun _ _ => 0
  hfreeInner_eq_sum := fun _ _ => by simp
  hdirect_zero_of_disjoint := fun _ _ _ => rfl
  hexchanged_zero_of_disjoint := fun _ _ _ => rfl
  eps0 := 1
  heps0_pos := zero_lt_one
  heps0_lt := by norm_num
  jumpLimit := fun _ _ g f => starRingEnd ℂ g.1 * f.1
  polePrefactor := 1
  hpolePrefactor_ne := one_ne_zero
  upperBoundaryPairing := fun _ _ g f => starRingEnd ℂ g.1 * f.1
  upperBoundaryZeroAt := fun _ _ _ _ => False
  hjump_eq_connected := fun _ _ _ _ _ _ _ _ _ => by simp
  hjump_eq_pole_pairing := fun _ _ _ _ _ _ _ _ _ => by simp
  htest_separation := fun I₀ rP₀ U V hpatch _ _ hall n hn n' hn' => by
    obtain ⟨_, ⟨E, hE⟩, _, hrP₀, _⟩ := hpatch
    have h0 : norm2 (0, 0) < rP₀ := by
      unfold norm2 normSq2 dot2
      simpa using hrP₀
    have hval := hall (1, n, (0, 0), E) (1, n', (0, 0), E)
      (Set.singleton_subset_iff.mpr hE)
      (Set.singleton_subset_iff.mpr hE)
      (Set.singleton_subset_iff.mpr h0)
      (Set.singleton_subset_iff.mpr h0)
      (Set.singleton_subset_iff.mpr hn)
      (Set.singleton_subset_iff.mpr hn')
    simp at hval
  hangular_analyticity := fun _ _ _ _ _ _ ⟨n, hn⟩ _ ⟨n', hn'⟩ hall _ _ => hall n hn n' hn'
  hsubthreshold_continuation := fun _ _ _ _ h => False.elim h

theorem interfaces_nonvacuous :
    Nonempty OddSpectrumSystem ∧
    Nonempty SourceDecaySystem ∧
    Nonempty FourCurrentSystem ∧
    Nonempty FixedDiskSystem ∧
    Nonempty LSZDoubleSystem ∧
    Nonempty LSZSourceSystem ∧
    Nonempty ScatteringSystem :=
  ⟨⟨witnessOddSpectrum⟩, ⟨witnessSourceDecay⟩, ⟨witnessFourCurrent⟩,
   ⟨witnessFixedDisk⟩, ⟨witnessLSZDouble⟩, ⟨witnessLSZSource⟩, ⟨witnessScattering⟩⟩

end IsingNontrivialScattering.Proofs
