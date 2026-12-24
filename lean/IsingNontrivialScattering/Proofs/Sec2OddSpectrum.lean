-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec2DyadicFilter
import IsingNontrivialScattering.Proofs.Sec2DyadicDerive
import IsingNontrivialScattering.Proofs.Sec2TwistedSeam
import IsingNontrivialScattering.Proofs.Sec2TorusRotationEquiv
import IsingNontrivialScattering.Proofs.Sec2OriginalAxisFlipTrace
import IsingNontrivialScattering.Proofs.Sec2TorusEvenGapDoubling
import IsingNontrivialScattering.Proofs.Sec2TorusRowExpansion
import IsingNontrivialScattering.Proofs.Sec2OddSamplingJoin
import IsingNontrivialScattering.Proofs.Sec2EvenTransfer
import IsingNontrivialScattering.Proofs.Sec2PushforwardAC
import IsingNontrivialScattering.Proofs.Sec2WavePacketSupport
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators
open Filter Topology MeasureTheory

private lemma dyadic_step_induction
    (M : ℕ → ℝ → ℝ) (shift err : ℕ → ℝ) (y y₁ : ℝ)
    (hshift_nonneg : ∀ k, 0 ≤ shift k)
    (herr_nonneg : ∀ k, 0 ≤ err k)
    (hrec : ∀ k z, y ≤ z → z + shift k ≤ y₁ →
      M (k + 1) z ≤ 4 * (1 + err k) * M k (z + shift k)) :
    ∀ n : ℕ, ∀ z : ℝ, y ≤ z → z + ∑ k ∈ Finset.range n, shift k ≤ y₁ →
      M n z ≤ (4 : ℝ) ^ n * (∏ k ∈ Finset.range n, (1 + err k)) *
        M 0 (z + ∑ k ∈ Finset.range n, shift k) := by
  intro n
  induction n with
  | zero =>
    intro z _ _
    simp
  | succ n ih =>
    intro z hyz hsum
    have hsum_split : ∑ k ∈ Finset.range (n + 1), shift k =
        (∑ k ∈ Finset.range n, shift k) + shift n :=
      Finset.sum_range_succ shift n
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range n, shift k :=
      Finset.sum_nonneg (fun k _ => hshift_nonneg k)
    have hz_shift : z + shift n ≤ y₁ := by linarith
    have hstep := hrec n z hyz hz_shift
    have hih := ih (z + shift n) (by linarith [hshift_nonneg n]) (by linarith)
    have hfac_nonneg : 0 ≤ 4 * (1 + err n) := by linarith [herr_nonneg n]
    have hmul := mul_le_mul_of_nonneg_left hih hfac_nonneg
    have hle := le_trans hstep hmul
    rw [Finset.prod_range_succ, pow_succ, hsum_split]
    have harg : z + shift n + ∑ k ∈ Finset.range n, shift k =
        z + ((∑ k ∈ Finset.range n, shift k) + shift n) := by ring
    rw [harg] at hle
    calc
      M (n + 1) z
        ≤ 4 * (1 + err n) *
          ((4 : ℝ) ^ n * (∏ k ∈ Finset.range n, (1 + err k)) *
            M 0 (z + ((∑ k ∈ Finset.range n, shift k) + shift n))) := hle
      _ = (4 : ℝ) ^ n * 4 * ((∏ k ∈ Finset.range n, (1 + err k)) * (1 + err n)) *
            M 0 (z + ((∑ k ∈ Finset.range n, shift k) + shift n)) := by ring

theorem sec2_dyadic_count_and_sampling :
    (∀ (M : ℕ → ℝ → ℝ) (shift err : ℕ → ℝ) (y y₁ S_tot E_tot : ℝ),
      (∀ k z, 0 ≤ M k z) →
      (∀ k z₁ z₂, z₁ ≤ z₂ → M k z₁ ≤ M k z₂) →
      (∀ k, 0 ≤ shift k) →
      (∀ k, 0 ≤ err k) →
      S_tot ≤ y₁ - y →
      (∀ n : ℕ, ∑ k ∈ Finset.range n, shift k ≤ S_tot) →
      (∀ n : ℕ, ∑ k ∈ Finset.range n, err k ≤ E_tot) →
      (∀ k z, y ≤ z → z + shift k ≤ y₁ → M (k + 1) z ≤ 4 * (1 + err k) * M k (z + shift k)) →
      ∀ n : ℕ, M n y ≤ (4 : ℝ) ^ n * Real.exp E_tot * M 0 y₁) ∧
    (∀ (c C_y : ℝ), 0 < c →
      ¬ (∀ n : ℕ, 1 ≤ n → ∃ J : ℕ, ∀ j ≥ J,
        c * (n : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ C_y * ((2 : ℝ) ^ j) ^ 2)) := by
  constructor
  · intro M shift err y y₁ S_tot E_tot hM_nonneg hM_mono hshift_nonneg herr_nonneg
      hStot hshift_sum herr_sum hrec n
    have hy_sum : y + ∑ k ∈ Finset.range n, shift k ≤ y₁ := by
      linarith [hshift_sum n]
    have hind := dyadic_step_induction M shift err y y₁ hshift_nonneg herr_nonneg hrec
      n y le_rfl hy_sum
    have hprod_exp : ∀ m : ℕ, ∏ k ∈ Finset.range m, (1 + err k) ≤
        Real.exp (∑ k ∈ Finset.range m, err k) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
        have hstep : 1 + err m ≤ Real.exp (err m) := by linarith [Real.add_one_le_exp (err m)]
        exact mul_le_mul ihm hstep (by linarith [herr_nonneg m]) (Real.exp_nonneg _)
    have hprod_le : ∏ k ∈ Finset.range n, (1 + err k) ≤ Real.exp E_tot :=
      le_trans (hprod_exp n) (Real.exp_le_exp.mpr (herr_sum n))
    have hM0_le : M 0 (y + ∑ k ∈ Finset.range n, shift k) ≤ M 0 y₁ :=
      hM_mono 0 _ _ hy_sum
    have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range n, (1 + err k) :=
      Finset.prod_nonneg (fun k _ => by linarith [herr_nonneg k])
    have h4_nonneg : (0 : ℝ) ≤ (4 : ℝ) ^ n := by positivity
    have hstep1 : (4 : ℝ) ^ n * (∏ k ∈ Finset.range n, (1 + err k)) *
        M 0 (y + ∑ k ∈ Finset.range n, shift k) ≤
        (4 : ℝ) ^ n * Real.exp E_tot * M 0 y₁ := by
      have h1 : (4 : ℝ) ^ n * (∏ k ∈ Finset.range n, (1 + err k)) ≤
          (4 : ℝ) ^ n * Real.exp E_tot :=
        mul_le_mul_of_nonneg_left hprod_le h4_nonneg
      exact mul_le_mul h1 hM0_le (hM_nonneg 0 _) (by positivity)
    exact le_trans hind hstep1
  · intro c C_y hc h
    obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (C_y / c))
    have hn1_real : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
    have hn1 : 1 ≤ n := by
      have hpos : (0 : ℝ) < (n : ℝ) := by linarith
      have hpos_nat : 0 < n := Nat.cast_pos.mp hpos
      omega
    have hcn : C_y < c * (n : ℝ) := by
      have hgt : C_y / c < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
      linarith [(div_lt_iff₀ hc).mp hgt]
    obtain ⟨J, hJ⟩ := h n hn1
    have hle := hJ J le_rfl
    have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ J) ^ 2 := by positivity
    have hle' : c * (n : ℝ) ≤ C_y := le_of_mul_le_mul_right hle hpow_pos
    linarith

private lemma omega_pair_lower (m : ℝ) (p q : Vec2) :
    m ^ 2 + dot2 p q ≤ omega m p * omega m q := by
  have hp_nonneg : 0 ≤ m ^ 2 + normSq2 p := by
    unfold normSq2 dot2; nlinarith
  have hq_nonneg : 0 ≤ m ^ 2 + normSq2 q := by
    unfold normSq2 dot2; nlinarith
  have hsq : (m ^ 2 + dot2 p q) ^ 2 ≤ (m ^ 2 + normSq2 p) * (m ^ 2 + normSq2 q) := by
    unfold normSq2 dot2
    nlinarith [sq_nonneg (m * (p.1 - q.1)), sq_nonneg (m * (p.2 - q.2)),
      sq_nonneg (p.1 * q.2 - p.2 * q.1)]
  unfold omega
  rw [← Real.sqrt_mul hp_nonneg]
  exact le_trans (le_abs_self _) (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq)

private lemma omega_sq (m : ℝ) (p : Vec2) : omega m p ^ 2 = m ^ 2 + normSq2 p := by
  unfold omega
  apply Real.sq_sqrt
  unfold normSq2 dot2
  nlinarith

theorem sec2_multiparticle_kinematics (m : ℝ) (hm : 0 < m) :
    (∀ p₁ p₂ : Vec2, 2 * m ≤ twoParticleInvMass m p₁ p₂) ∧
    (∀ M : ℝ, 2 * m ≤ M → ∃ p₁ p₂ : Vec2, twoParticleInvMass m p₁ p₂ = M) ∧
    (∀ p₁ p₂ p₃ : Vec2, 3 * m ≤ threeParticleInvMass m p₁ p₂ p₃) ∧
    (∀ M : ℝ, 3 * m ≤ M → ∃ p₁ p₂ p₃ : Vec2, threeParticleInvMass m p₁ p₂ p₃ = M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p₁ p₂
    unfold twoParticleInvMass
    have hpair := omega_pair_lower m p₁ p₂
    have h1 := omega_sq m p₁
    have h2 := omega_sq m p₂
    have hadd : normSq2 (add2 p₁ p₂) = normSq2 p₁ + normSq2 p₂ + 2 * dot2 p₁ p₂ := by
      unfold normSq2 dot2 add2; ring
    have hge : (2 * m) ^ 2 ≤ (omega m p₁ + omega m p₂) ^ 2 - normSq2 (add2 p₁ p₂) := by
      nlinarith
    calc
      2 * m = Real.sqrt ((2 * m) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt ((omega m p₁ + omega m p₂) ^ 2 - normSq2 (add2 p₁ p₂)) :=
        Real.sqrt_le_sqrt hge
  · intro M hM
    let t := Real.sqrt (M ^ 2 / 4 - m ^ 2)
    have hrad : 0 ≤ M ^ 2 / 4 - m ^ 2 := by nlinarith
    have ht_sq : t ^ 2 = M ^ 2 / 4 - m ^ 2 := Real.sq_sqrt hrad
    refine ⟨(t, 0), (-t, 0), ?_⟩
    unfold twoParticleInvMass
    have hadd : normSq2 (add2 (t, 0) (-t, 0)) = 0 := by
      simp [normSq2, dot2, add2]
    have hω1 : omega m (t, 0) = M / 2 := by
      unfold omega normSq2 dot2
      have harg : m ^ 2 + (t * t + 0 * 0) = (M / 2) ^ 2 := by nlinarith [ht_sq]
      rw [harg, Real.sqrt_sq (by linarith)]
    have hω2 : omega m (-t, 0) = M / 2 := by
      unfold omega normSq2 dot2
      have harg : m ^ 2 + (-t * -t + 0 * 0) = (M / 2) ^ 2 := by nlinarith [ht_sq]
      rw [harg, Real.sqrt_sq (by linarith)]
    rw [hω1, hω2, hadd]
    have harg : (M / 2 + M / 2) ^ 2 - 0 = M ^ 2 := by ring
    rw [harg, Real.sqrt_sq (by linarith)]
  · intro p₁ p₂ p₃
    unfold threeParticleInvMass
    have h12 := omega_pair_lower m p₁ p₂
    have h13 := omega_pair_lower m p₁ p₃
    have h23 := omega_pair_lower m p₂ p₃
    have h1 := omega_sq m p₁
    have h2 := omega_sq m p₂
    have h3 := omega_sq m p₃
    have hadd : normSq2 (add2 (add2 p₁ p₂) p₃) =
        normSq2 p₁ + normSq2 p₂ + normSq2 p₃ +
          2 * dot2 p₁ p₂ + 2 * dot2 p₁ p₃ + 2 * dot2 p₂ p₃ := by
      unfold normSq2 dot2 add2; ring
    have hge : (3 * m) ^ 2 ≤
        (omega m p₁ + omega m p₂ + omega m p₃) ^ 2 - normSq2 (add2 (add2 p₁ p₂) p₃) := by
      nlinarith
    calc
      3 * m = Real.sqrt ((3 * m) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt ((omega m p₁ + omega m p₂ + omega m p₃) ^ 2 -
            normSq2 (add2 (add2 p₁ p₂) p₃)) :=
        Real.sqrt_le_sqrt hge
  · intro M hM
    let t := Real.sqrt (((M - m) / 2) ^ 2 - m ^ 2)
    have hrad : 0 ≤ ((M - m) / 2) ^ 2 - m ^ 2 := by nlinarith
    have ht_sq : t ^ 2 = ((M - m) / 2) ^ 2 - m ^ 2 := Real.sq_sqrt hrad
    refine ⟨(t, 0), (-t, 0), (0, 0), ?_⟩
    unfold threeParticleInvMass
    have hadd : normSq2 (add2 (add2 (t, 0) (-t, 0)) (0, 0)) = 0 := by
      simp [normSq2, dot2, add2]
    have hω1 : omega m (t, 0) = (M - m) / 2 := by
      unfold omega normSq2 dot2
      have harg : m ^ 2 + (t * t + 0 * 0) = ((M - m) / 2) ^ 2 := by nlinarith [ht_sq]
      rw [harg, Real.sqrt_sq (by linarith)]
    have hω2 : omega m (-t, 0) = (M - m) / 2 := by
      unfold omega normSq2 dot2
      have harg : m ^ 2 + (-t * -t + 0 * 0) = ((M - m) / 2) ^ 2 := by nlinarith [ht_sq]
      rw [harg, Real.sqrt_sq (by linarith)]
    have hω3 : omega m (0, 0) = m := by
      unfold omega normSq2 dot2
      have harg : m ^ 2 + (0 * 0 + 0 * 0) = m ^ 2 := by ring
      rw [harg, Real.sqrt_sq (le_of_lt hm)]
    rw [hω1, hω2, hω3, hadd]
    have harg : ((M - m) / 2 + (M - m) / 2 + m) ^ 2 - 0 = M ^ 2 := by ring
    rw [harg, Real.sqrt_sq (by linarith)]

theorem prop_oddspectrum_even_gap (S : OddSpectrumSystem) (E : EvenRowLimit S) :
    ∀ μ ∈ S.evenSpec, 2 * S.m ≤ μ := by
  have hdecay_D : ∀ γ : ℝ, 0 < γ → γ < S.m → ∀ v ∈ E.D, ∀ t : ℝ, 0 ≤ t →
      E.semigroupForm t v ≤ ‖v‖ ^ 2 * Real.exp (-2 * γ * t) := by
    intro γ hγ hγm v hv t ht
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨J_g, hJg⟩ := S.hspec_gap γ hγ hγm
    obtain ⟨J₁, hJ₁⟩ := E.hrow_conv v hv t ht (ε / 3) (by positivity)
    obtain ⟨J₂, hJ₂⟩ := E.hrow_norm v hv (ε / 3) (by positivity)
    let j : ℕ := max J_g (max J₁ J₂)
    obtain ⟨R_g, hRg_ge, hRg⟩ := hJg j (le_max_left _ _)
    obtain ⟨R₁, hR₁_ge, hR₁⟩ := hJ₁ j ((le_max_right _ _).trans' (le_max_left _ _))
    obtain ⟨R₂, hR₂_ge, hR₂⟩ := hJ₂ j ((le_max_right _ _).trans' (le_max_right _ _))
    have hlim_exp : Tendsto (fun R : ℝ => (‖v‖ ^ 2 + ε / 3) * Real.exp (-2 * γ * t) * Real.exp (2 * γ / R))
        atTop (nhds ((‖v‖ ^ 2 + ε / 3) * Real.exp (-2 * γ * t) * 1)) := by
      have hdiv : Tendsto (fun R : ℝ => (2 * γ) / R) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hexp : Tendsto (fun R : ℝ => Real.exp (2 * γ / R)) atTop (nhds (Real.exp 0)) :=
        (Real.continuous_exp.tendsto 0).comp hdiv
      simpa using tendsto_const_nhds.mul hexp
    have hlt_lim : (‖v‖ ^ 2 + ε / 3) * Real.exp (-2 * γ * t) * 1 <
        ‖v‖ ^ 2 * Real.exp (-2 * γ * t) + 2 * ε / 3 := by
      have hexp_le : Real.exp (-2 * γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
    obtain ⟨R₃, hR₃⟩ := eventually_atTop.mp (hlim_exp.eventually (gt_mem_nhds hlt_lim))
    let R : ℝ := max (max R_g (max R₁ R₂)) (max R₃ 2)
    have hR_Rg : R_g ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    have hR_R₁ : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    have hR_R₂ : R₂ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    have hR_R₃ : R₃ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ((le_max_right _ _).trans (le_max_right _ _))
    set R_nat : ℕ := Nat.floor R
    set w : ℕ := 2 ^ j
    have hRn : 1 ≤ R_nat := Nat.le_floor (by simpa using le_trans hRg_ge hR_Rg)
    have hRn_pos : (0 : ℝ) < R_nat := by exact_mod_cast hRn
    obtain ⟨i₀, hi₀_ev, hi₀_en, hnonvac⟩ := hRg R hR_Rg
    have hev2 := sec2_torus_even_gap_doubling (R_nat * w) (R_nat * w) R_nat
      (Nat.mul_pos hRn Nat.one_le_two_pow) (Nat.mul_pos hRn Nat.one_le_two_pow) hRn
      (S.β R) γ (S.hβ_pos R) hγ i₀ hi₀_ev hi₀_en hnonvac
    have hrow := (sec2_torus_even_row_reflected_decay (R_nat * w) (R_nat * w) R_nat
      (Nat.mul_pos hRn Nat.one_le_two_pow) (Nat.mul_pos hRn Nat.one_le_two_pow) hRn
      (S.β R) γ (S.hβ_pos R) hγ i₀ hi₀_ev hi₀_en hev2 (E.rowVec v j R) (E.hrow_even v hv j R)).2 (Nat.floor (R * t))
    have hconv := (abs_lt.mp (hR₁ R hR_R₁)).1
    have hnorm := hR₂ R hR_R₂
    have hk_ge : t - 1 / R ≤ ((Nat.floor (R * t) : ℕ) : ℝ) / (R_nat : ℝ) := by
      have hfl : R * t - 1 < ((Nat.floor (R * t) : ℕ) : ℝ) := Nat.sub_one_lt_floor (R * t)
      have hRn_le : (R_nat : ℝ) ≤ R := Nat.floor_le hR_pos.le
      rw [le_div_iff₀ hRn_pos]
      rcases le_or_gt 0 (t - 1 / R) with hpos | hneg
      · have h1 : (t - 1 / R) * R = R * t - 1 := by field_simp [hR_pos.ne']
        have h2 : (t - 1 / R) * (R_nat : ℝ) ≤ (t - 1 / R) * R := mul_le_mul_of_nonneg_left hRn_le hpos
        linarith
      · have hneg1 : (t - 1 / R) * (R_nat : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le hRn_pos.le
        have hk0 : (0 : ℝ) ≤ ((Nat.floor (R * t) : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
    have hexp_le : Real.exp (-2 * γ * (((Nat.floor (R * t) : ℕ) : ℝ) / (R_nat : ℝ))) ≤
        Real.exp (-2 * γ * t) * Real.exp (2 * γ / R) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hmul : -2 * γ * (((Nat.floor (R * t) : ℕ) : ℝ) / (R_nat : ℝ)) ≤ -2 * γ * (t - 1 / R) := by
        nlinarith
      have heq : -2 * γ * (t - 1 / R) = -2 * γ * t + 2 * γ / R := by ring
      linarith
    have hnorm_nn : 0 ≤ E.rowVec v j R ⬝ᵥ E.rowVec v j R :=
      Finset.sum_nonneg fun σ _ => mul_self_nonneg _
    have hbound1 : torusReflectedCorr (R_nat * w) (R_nat * w) (Nat.floor (R * t)) (S.β R) (E.rowVec v j R) -
        torusVacInnerSq (R_nat * w) (R_nat * w) (S.β R) (E.rowVec v j R) ≤
        (‖v‖ ^ 2 + ε / 3) * Real.exp (-2 * γ * t) * Real.exp (2 * γ / R) := by
      calc _ ≤ (E.rowVec v j R ⬝ᵥ E.rowVec v j R) *
            Real.exp (-2 * γ * (((Nat.floor (R * t) : ℕ) : ℝ) / (R_nat : ℝ))) := hrow.2.2
        _ ≤ (‖v‖ ^ 2 + ε / 3) * (Real.exp (-2 * γ * t) * Real.exp (2 * γ / R)) :=
            mul_le_mul hnorm hexp_le (Real.exp_pos _).le (by positivity)
        _ = (‖v‖ ^ 2 + ε / 3) * Real.exp (-2 * γ * t) * Real.exp (2 * γ / R) := by ring
    have hbound2 := hR₃ R hR_R₃
    linarith
  have hdecay_all : ∀ γ : ℝ, 0 < γ → γ < S.m → ∀ v : S.H, S.J v = v → inner ℝ v S.Ω_vac = 0 →
      ∀ t : ℝ, 0 ≤ t → E.semigroupForm t v ≤ ‖v‖ ^ 2 * Real.exp (-2 * γ * t) := by
    intro γ hγ hγm v hJv hvac t ht
    have hclosed : IsClosed {u : S.H | E.semigroupForm t u ≤ ‖u‖ ^ 2 * Real.exp (-2 * γ * t)} :=
      isClosed_le (E.hform_cont t ht) (by fun_prop)
    exact (hclosed.closure_subset_iff.mpr fun u hu => hdecay_D γ hγ hγm u hu t ht) (E.hD_dense v hJv hvac)
  have henergy : ∀ γ : ℝ, 0 < γ → γ < S.m → ∀ q ∈ E.evenJointSpec, 2 * γ ≤ q.1 := by
    intro γ hγ hγm q hq
    obtain ⟨v, ν, hJv, hvac, hfin, hneg, hcharge, hform⟩ := E.hspec_witness q hq
    refine sec2_even_cylinder_doubling_from_spectral_measures {q.1} γ ?_ q.1 rfl
    rintro _ rfl δ hδ
    refine ⟨ν, hfin, ‖v‖ ^ 2, fun n => (n : ℝ), hneg, hcharge δ hδ,
      fun n => Nat.cast_nonneg n, tendsto_natCast_atTop_atTop, fun n => ?_⟩
    have hrestrict : ν.restrict (Set.Ici (0 : ℝ)) = ν := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      rw [ae_iff]; simp only [Set.mem_Ici, not_le]; exact hneg
    rw [hrestrict]
    have h := hdecay_all γ hγ hγm v hJv hvac n (Nat.cast_nonneg n)
    rw [hform n (Nat.cast_nonneg n)] at h
    simpa only [neg_mul, mul_comm (n : ℝ)] using h
  have hmass_γ : ∀ γ : ℝ, 0 < γ → γ < S.m → ∀ μ ∈ S.evenSpec, 2 * γ ≤ μ := by
    intro γ hγ hγm μ hμ
    obtain ⟨q, hq, rfl⟩ := E.heven_mass_sub μ hμ
    have hqpos : 0 < q.1 := lt_of_lt_of_le (by linarith) (henergy γ hγ hγm q hq)
    rcases (E.heven_cone q hq).2.lt_or_eq with hlt | heq
    · exact henergy γ hγ hγm _ (E.hboost_timelike q hq hqpos hlt)
    · exfalso
      have hη : 0 < q.1 / (2 * γ) := div_pos hqpos (by linarith)
      have hboosted : 2 * γ ≤ Real.exp (-(q.1 / (2 * γ))) * q.1 :=
        henergy γ hγ hγm _ (E.hboost_lightlike q hq heq _ hη)
      have hmul := mul_le_mul_of_nonneg_left hboosted (Real.exp_pos (q.1 / (2 * γ))).le
      have hrhs : Real.exp (q.1 / (2 * γ)) * (Real.exp (-(q.1 / (2 * γ))) * q.1) = q.1 := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [hrhs] at hmul
      have hexp := mul_lt_mul_of_pos_right (Real.add_one_lt_exp hη.ne') (show 0 < 2 * γ by linarith)
      rw [add_mul, div_mul_cancel₀ _ (show 2 * γ ≠ 0 by linarith)] at hexp
      linarith
  intro μ hμ
  by_contra hlt
  push Not at hlt
  have hmax : max 0 (μ / 2) < S.m := max_lt S.hm_pos (by linarith)
  have hle₀ := le_max_left 0 (μ / 2)
  have hle₁ := le_max_right 0 (μ / 2)
  linarith [hmass_γ ((max 0 (μ / 2) + S.m) / 2) (by linarith) (by linarith) μ hμ]

private lemma eq_of_pow_sandwich {a b C₁ C₂ : ℝ} {f : ℕ → ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h1 : ∀ s : ℕ, 1 ≤ s → a ^ s ≤ f s ∧ f s ≤ C₁ * a ^ s)
    (h2 : ∀ s : ℕ, 1 ≤ s → b ^ s ≤ f s ∧ f s ≤ C₂ * b ^ s) : a = b := by
  have hle : ∀ {x y C : ℝ}, 0 < x → 0 < y → (∀ s : ℕ, 1 ≤ s → x ^ s ≤ C * y ^ s) → x ≤ y := by
    intro x y C hx hy hxy
    by_contra hgt
    push Not at hgt
    have hq : 1 < x / y := (one_lt_div hy).mpr hgt
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hq) (C + 1))
    have hstep := hxy (max N 1) (le_max_right N 1)
    have hpow : C + 1 ≤ (x / y) ^ (max N 1) := hN (max N 1) (le_max_left N 1)
    rw [div_pow, le_div_iff₀ (pow_pos hy _)] at hpow
    have hypos : 0 < y ^ max N 1 := pow_pos hy _
    nlinarith
  exact le_antisymm
    (hle ha hb fun s hs => (h1 s hs).1.trans (h2 s hs).2)
    (hle hb ha fun s hs => (h2 s hs).1.trans (h1 s hs).2)

theorem prop_oddspectrum_odd_discrete (S : OddSpectrumSystem) (O : OddRowLimit S)
    (b : ℝ) (hb : b < 3 * S.m) :
    FiniteIsolatedShells S.oddSpec S.oddMult b := by
  rcases lt_or_ge b S.m with hbm | hmb
  · have hempty : S.oddSpec ∩ Set.Iic b = ∅ := by
      ext μ
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_and]
      intro hμ hμb
      linarith [S.hodd_lower_gap μ hμ]
    unfold FiniteIsolatedShells
    rw [hempty]
    exact ⟨Set.finite_empty, fun _ h => False.elim h⟩
  by_contra hnot
  let γ : ℝ := (b + 3 * S.m) / 6
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith [S.hm_pos]
  have hγ_lt : γ < S.m := by dsimp [γ]; linarith
  have hb3g : b < 3 * γ := by dsimp [γ]; linarith
  have hseam_derived :
      ∃ J₀ : ℕ, ∀ j ≥ J₀, ∃ R₀ : ℝ, ∀ R ≥ R₀,
        let w := 2 ^ j
        ∃ (Z0 Z1 R0 R1 : ℕ → ℕ → ℕ → ℝ) (lam : ℕ → ℕ → ℝ),
          (∀ t ∈ Finset.Icc (S.L j) w,
            R0 w w t = traceR0 (S.energy R j) t ∧
            R0 (2 * w) (2 * w) t = traceR0 (S.energy R (j + 1)) t ∧
            R1 w w t = traceR1 (S.parity R j) (S.energy R j) t ∧
            R1 (2 * w) (2 * w) t = traceR1 (S.parity R (j + 1)) (S.energy R (j + 1)) t ∧
            R0 (2 * w) w t = R0 w (2 * w) t ∧
            R1 (2 * w) w t = R1 w (2 * w) t) ∧
          (∀ u v, S.L j ≤ u → u ≤ 2 * w → S.L j ≤ v → v ≤ 2 * w → 0 < lam u v) ∧
          (∀ u v s, S.L j ≤ u → u ≤ 2 * w → S.L j ≤ v → v ≤ 2 * w → S.L j ≤ s → s ≤ 2 * w →
            Z0 u v s = (lam u v) ^ s * R0 u v s ∧
            Z1 u v s = (lam u v) ^ s * R1 u v s ∧
            0 ≤ R0 u v s - 1 ∧ R0 u v s - 1 ≤ Real.exp (-S.c_seam * (s : ℝ)) ∧
            |R1 u v s - 1| ≤ R0 u v s - 1) ∧
          (∀ t ∈ Finset.Icc (S.L j) w, ∀ v s_t, (v = w ∨ v = 2 * w) → (s_t = t ∨ s_t = w) →
            (∃ Λ0 : ℝ, 0 < Λ0 ∧
              ∀ s ∈ ({S.L j, 2 * S.L j, w, 2 * w} : Finset ℕ), Z0 s v s_t = Λ0 ^ s * R0 v s_t s) ∧
            (∃ (Λ1 : ℝ) (κ : Type) (_ : Fintype κ) (μ : κ → ℝ),
              0 < Λ1 ∧ (∀ k, 0 ≤ μ k ∧ μ k ≤ 1) ∧
              ∀ s ∈ ({S.L j, 2 * S.L j, w, 2 * w} : Finset ℕ),
                Z1 s v s_t = Λ1 ^ s * (1 + ∑ k : κ, (μ k) ^ s))) := by
    obtain ⟨J₀, hJ₀⟩ := S.hseam_short_clock
    refine ⟨J₀, fun j hj => ?_⟩
    obtain ⟨R₀, hR₀_ge, hR₀⟩ := hJ₀ j hj
    refine ⟨R₀, fun R hR => ?_⟩
    set w : ℕ := 2 ^ j
    set R_nat : ℕ := Nat.floor R
    have hRn : 1 ≤ R_nat := Nat.le_floor (by simpa using le_trans hR₀_ge hR)
    have hβ : 0 < S.β R := S.hβ_pos R
    have hshort_clk := hR₀ R hR
    let Z0 : ℕ → ℕ → ℕ → ℝ := fun u v s => torusIsingZ (R_nat * u) (R_nat * v) (R_nat * s) false (S.β R)
    let Z1 : ℕ → ℕ → ℕ → ℝ := fun u v s => torusIsingZ (R_nat * u) (R_nat * v) (R_nat * s) true (S.β R)
    let lam : ℕ → ℕ → ℝ := fun u v => (torusLamTop (R_nat * u) (R_nat * v) (S.β R)) ^ R_nat
    let R0 : ℕ → ℕ → ℕ → ℝ := fun u v s => Z0 u v s / (lam u v) ^ s
    let R1 : ℕ → ℕ → ℕ → ℝ := fun u v s => Z1 u v s / (lam u v) ^ s
    have hLj : 1 ≤ S.L j := S.hL_pos j
    have hlam_pos : ∀ u v, S.L j ≤ u → u ≤ 2 * w → S.L j ≤ v → v ≤ 2 * w → 0 < lam u v := by
      intro u v hu1 _ hv1 _
      exact pow_pos (sec2_torusIsingZ_concrete_parity_spectrum (R_nat * u) (R_nat * v)
        (Nat.mul_pos hRn (by omega)) (Nat.mul_pos hRn (by omega)) (S.β R) hβ).1 R_nat
    have hrect_bounds : ∀ u v s, S.L j ≤ u → u ≤ 2 * w → S.L j ≤ v → v ≤ 2 * w → 1 ≤ s →
        0 ≤ R0 u v s - 1 ∧ |R1 u v s - 1| ≤ R0 u v s - 1 := by
      intro u v s hu1 hu2 hv1 hv2 hs
      obtain ⟨hlt_pos, -, -, huniv⟩ := sec2_torusIsingZ_concrete_parity_spectrum (R_nat * u) (R_nat * v)
        (Nat.mul_pos hRn (by omega)) (Nat.mul_pos hRn (by omega)) (S.β R) hβ
      obtain ⟨hZ0s, hZ1s, hR0_nn, hR1_le⟩ := huniv R_nat s hRn hs
      have hden_ne : (lam u v) ^ s ≠ 0 := (pow_pos (pow_pos hlt_pos R_nat) s).ne'
      have hR0_eq : R0 u v s = traceR0 (torusSpecEnergy R_nat (R_nat * u) (R_nat * v) (S.β R)) s := by
        dsimp only [R0, Z0, lam]; rw [hZ0s, mul_div_cancel_left₀ _ hden_ne]
      have hR1_eq : R1 u v s = traceR1 (@torusSpecParity (R_nat * u) (R_nat * v) (S.β R))
          (torusSpecEnergy R_nat (R_nat * u) (R_nat * v) (S.β R)) s := by
        dsimp only [R1, Z1, lam]; rw [hZ1s, mul_div_cancel_left₀ _ hden_ne]
      rw [hR0_eq, hR1_eq]
      exact ⟨hR0_nn, hR1_le⟩
    have hlam_sandwich : ∀ u v, 1 ≤ u → 1 ≤ v →
        ∃ C : ℝ, ∀ s' : ℕ, 1 ≤ s' →
          (lam u v) ^ s' ≤ torusIsingZ (R_nat * u) (R_nat * v) (R_nat * s') false (S.β R) ∧
          torusIsingZ (R_nat * u) (R_nat * v) (R_nat * s') false (S.β R) ≤ C * (lam u v) ^ s' := by
      intro u v hu hv
      classical
      obtain ⟨hlt_pos, -, hen_nn, huniv⟩ := sec2_torusIsingZ_concrete_parity_spectrum (R_nat * u) (R_nat * v)
        (Nat.mul_pos hRn hu) (Nat.mul_pos hRn hv) (S.β R) hβ
      refine ⟨(Fintype.card (TorusSpecIdx (R_nat * u) (R_nat * v) (S.β R)) : ℝ), fun s' hs' => ?_⟩
      obtain ⟨hZ0', -, hR0_nn', -⟩ := huniv R_nat s' hRn hs'
      have htr_le : traceR0 (torusSpecEnergy R_nat (R_nat * u) (R_nat * v) (S.β R)) s' ≤
          (Fintype.card (TorusSpecIdx (R_nat * u) (R_nat * v) (S.β R)) : ℝ) := by
        unfold traceR0
        calc ∑ i, Real.exp (-(s' : ℝ) * torusSpecEnergy R_nat (R_nat * u) (R_nat * v) (S.β R) i)
            ≤ ∑ _i : TorusSpecIdx (R_nat * u) (R_nat * v) (S.β R), (1 : ℝ) := Finset.sum_le_sum fun i _ =>
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr (Nat.cast_nonneg s')) (hen_nn R_nat i))
          _ = (Fintype.card (TorusSpecIdx (R_nat * u) (R_nat * v) (S.β R)) : ℝ) := by simp
      have hpow_pos : 0 < (lam u v) ^ s' := pow_pos (pow_pos hlt_pos R_nat) s'
      dsimp only [lam] at hpow_pos ⊢
      rw [hZ0']
      exact ⟨by nlinarith, by nlinarith⟩
    refine ⟨Z0, Z1, R0, R1, lam, ?_, hlam_pos, ?_, ?_⟩
    · intro t ht
      have hLw : S.L j ≤ w := le_trans (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
      have ht1 : 1 ≤ t := by have := (Finset.mem_Icc.mp ht).1; omega
      have hw1 : 1 ≤ w := Nat.one_le_two_pow
      have h2w1 : 1 ≤ 2 * w := by omega
      have h2w_eq : 2 * w = 2 ^ (j + 1) := by dsimp only [w]; rw [pow_succ']
      have hlam_ww : (lam w w) ^ t ≠ 0 := (pow_pos (hlam_pos w w hLw (by omega) hLw (by omega)) t).ne'
      have hlam_22 : (lam (2 * w) (2 * w)) ^ t ≠ 0 :=
        (pow_pos (hlam_pos (2 * w) (2 * w) (by omega) le_rfl (by omega) le_rfl) t).ne'
      have hlam_symm : lam (2 * w) w = lam w (2 * w) := by
        obtain ⟨C₁, hC₁⟩ := hlam_sandwich (2 * w) w h2w1 hw1
        obtain ⟨C₂, hC₂⟩ := hlam_sandwich w (2 * w) hw1 h2w1
        refine eq_of_pow_sandwich
          (hlam_pos (2 * w) w (by omega) le_rfl hLw (by omega))
          (hlam_pos w (2 * w) hLw (by omega) (by omega) le_rfl) hC₁ (C₂ := C₂) fun s' hs' => ?_
        rw [(sec2_torusIsingZ_axis_symmetries (R_nat * (2 * w)) (R_nat * w) (R_nat * s') false (S.β R)).1]
        exact hC₂ s' hs'
      have hspec_w := (sec2_torusIsingZ_concrete_parity_spectrum (R_nat * w) (R_nat * w)
        (Nat.mul_pos hRn hw1) (Nat.mul_pos hRn hw1) (S.β R) hβ).2.2.2 R_nat t hRn ht1
      have hspec_j1 := (sec2_torusIsingZ_concrete_parity_spectrum (R_nat * 2 ^ (j + 1)) (R_nat * 2 ^ (j + 1))
        (Nat.mul_pos hRn Nat.one_le_two_pow) (Nat.mul_pos hRn Nat.one_le_two_pow) (S.β R) hβ).2.2.2 R_nat t hRn ht1
      have hlam_j1 : ((torusLamTop (R_nat * 2 ^ (j + 1)) (R_nat * 2 ^ (j + 1)) (S.β R)) ^ R_nat) ^ t ≠ 0 := by
        rw [← h2w_eq]; exact hlam_22
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [R0, Z0, lam, OddSpectrumSystem.energy]
        rw [hspec_w.1, mul_div_cancel_left₀ _ hlam_ww]
      · dsimp only [R0, Z0, lam, OddSpectrumSystem.energy]
        rw [h2w_eq, hspec_j1.1, mul_div_cancel_left₀ _ hlam_j1]
      · dsimp only [R1, Z1, lam, OddSpectrumSystem.parity, OddSpectrumSystem.energy]
        rw [hspec_w.2.1, mul_div_cancel_left₀ _ hlam_ww]
      · dsimp only [R1, Z1, lam, OddSpectrumSystem.parity, OddSpectrumSystem.energy]
        rw [h2w_eq, hspec_j1.2.1, mul_div_cancel_left₀ _ hlam_j1]
      · dsimp only [R0, Z0]
        rw [(sec2_torusIsingZ_axis_symmetries (R_nat * (2 * w)) (R_nat * w) (R_nat * t) false (S.β R)).1,
          hlam_symm]
      · dsimp only [R1, Z1]
        rw [(sec2_torusIsingZ_axis_symmetries (R_nat * (2 * w)) (R_nat * w) (R_nat * t) true (S.β R)).1,
          hlam_symm]
    · intro u v s hu1 hu2 hv1 hv2 hs1 hs2
      have hden_ne : (lam u v) ^ s ≠ 0 := (pow_pos (hlam_pos u v hu1 hu2 hv1 hv2) s).ne'
      obtain ⟨hR0_nn, hR1_le⟩ := hrect_bounds u v s hu1 hu2 hv1 hv2 (by omega)
      refine ⟨?_, ?_, hR0_nn, ?_, hR1_le⟩
      · dsimp only [R0]; exact (mul_div_cancel₀ _ hden_ne).symm
      · dsimp only [R1]; exact (mul_div_cancel₀ _ hden_ne).symm
      · dsimp only [R0, Z0, lam]
        rw [← pow_mul]
        exact hshort_clk u v s hu1 hu2 hv1 hv2 hs1 hs2
    · intro t ht v s_t hv hst
      have ht1 : S.L j ≤ t := (Finset.mem_Icc.mp ht).1
      have ht2 : t ≤ w := (Finset.mem_Icc.mp ht).2
      have hv_bounds : S.L j ≤ v ∧ v ≤ 2 * w := by rcases hv with rfl | rfl <;> omega
      have hst_bounds : S.L j ≤ s_t ∧ s_t ≤ 2 * w := by rcases hst with rfl | rfl <;> omega
      constructor
      · refine ⟨lam v s_t, hlam_pos v s_t hv_bounds.1 hv_bounds.2 hst_bounds.1 hst_bounds.2, fun s hs => ?_⟩
        have hden_ne : (lam v s_t) ^ s ≠ 0 :=
          (pow_pos (hlam_pos v s_t hv_bounds.1 hv_bounds.2 hst_bounds.1 hst_bounds.2) s).ne'
        dsimp only [Z0, R0]
        rw [(sec2_torusIsingZ_axis_symmetries (R_nat * s) (R_nat * v) (R_nat * s_t) false (S.β R)).2,
          mul_div_cancel₀ _ hden_ne]
      · have hv_pos : 1 ≤ v := by omega
        have hst_pos : 1 ≤ s_t := by omega
        obtain ⟨-, Λ₁, κ, hκ, μ, hΛ₁, hμ, hspec⟩ :=
          sec2_torusIsingZ_rotated_R_layer_spectral R_nat (R_nat * v) (R_nat * s_t)
            hRn (Nat.mul_pos hRn hv_pos) (Nat.mul_pos hRn hst_pos) true (S.β R) hβ
        refine ⟨Λ₁, κ, hκ, μ, hΛ₁, hμ, fun s hs => ?_⟩
        have hs_pos : 1 ≤ s := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl <;> omega
        exact hspec s hs_pos
  obtain ⟨⟨M_R0, hMR0, hshort⟩, ⟨C_tr, c', hCtr, hc', heq23⟩⟩ :=
    sec2_derive_hshort_trace_and_heq23_from_twisted_seam S.ι S.parity S.energy
      S.L S.hL_pos S.hL_lin S.hL_tendsto S.c_seam S.hc_seam hseam_derived
  have hspec_gap_w : ∀ γ : ℝ, 0 < γ → γ < S.m → ∃ J_g : ℕ, ∀ j ≥ J_g, ∃ R_g : ℝ, ∀ R ≥ R_g,
      ∃ i₀ : S.ι R j, S.parity R j i₀ = .even ∧ S.energy R j i₀ = 0 ∧
        (∀ i, S.energy R j i = 0 → i = i₀) ∧
        (∀ i, S.parity R j i = .even → S.energy R j i = 0 ∨ 2 * γ ≤ S.energy R j i) ∧
        (∀ i, S.parity R j i = .odd → γ ≤ S.energy R j i) := by
    intro γ' hγ'0 hγ'm
    obtain ⟨J_g, hJg⟩ := S.hspec_gap γ' hγ'0 hγ'm
    refine ⟨J_g, fun j hj => ?_⟩
    obtain ⟨R_g, hRg_ge, hRg⟩ := hJg j hj
    refine ⟨R_g, fun R hR => ?_⟩
    obtain ⟨i₀, hi₀_ev, hi₀_en, hnonvac⟩ := hRg R hR
    have hRn : 1 ≤ Nat.floor R := Nat.le_floor (by simpa using le_trans hRg_ge hR)
    have hev2 := sec2_torus_even_gap_doubling (Nat.floor R * 2 ^ j) (Nat.floor R * 2 ^ j) (Nat.floor R)
      (Nat.mul_pos hRn Nat.one_le_two_pow) (Nat.mul_pos hRn Nat.one_le_two_pow) hRn
      (S.β R) γ' (S.hβ_pos R) hγ'0 i₀ hi₀_ev hi₀_en hnonvac
    refine ⟨i₀, hi₀_ev, hi₀_en, ?_, ?_, ?_⟩
    · intro i hi0
      change torusSpecEnergy (Nat.floor R) (Nat.floor R * 2 ^ j) (Nat.floor R * 2 ^ j) (S.β R) i = 0 at hi0
      by_contra hne; linarith [hnonvac i hne]
    · intro i hi_ev
      by_cases hne : i = i₀
      · left; rw [hne]; exact hi₀_en
      · right; exact hev2 i hi_ev hne
    · intro i hi_odd
      have hne : i ≠ i₀ := fun heq => by
        change torusSpecParity i = .odd at hi_odd
        rw [heq, hi₀_ev] at hi_odd; cases hi_odd
      exact hnonvac i hne
  obtain ⟨y, y₁, hby, hyy₁, hy₁3m, j₀, C₀, hC₀_nn, shift, ε, δ,
    hshift_nn, hε_bounds, hδ_nn, ⟨S_tot, hStot_lt, hshift_sum⟩, ⟨E_tot, hE_sum⟩, hstep_all⟩ :=
    sec2_derive_dyadic_odd_step S.m b γ S.hm_pos hmb hb3g hγ_lt
      S.ι S.parity S.energy (hspec_gap_w γ hγ_pos hγ_lt)
      S.L S.hL_pos S.hL_lin M_R0 C_tr c' hMR0 hCtr hc' hshort heq23
  have hodd_nn : ∀ R j z, 0 ≤ S.oddCount R j z := fun R j z => by
    unfold OddSpectrumSystem.oddCount; exact Nat.cast_nonneg _
  have hodd_mono : ∀ R j z₁ z₂, z₁ ≤ z₂ → S.oddCount R j z₁ ≤ S.oddCount R j z₂ := fun R j z₁ z₂ hle => by
    unfold OddSpectrumSystem.oddCount oddCountFin
    exact Nat.cast_le.mpr (Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi.1, le_trans hi.2 hle⟩)
  let err : ℕ → ℝ := fun k => (ε k + δ k / 4) / (1 - ε k)
  have herr_nn : ∀ k, 0 ≤ err k := fun k =>
    div_nonneg (by linarith [(hε_bounds k).1, hδ_nn k]) (by linarith [(hε_bounds k).2])
  have herr_sum : ∀ n : ℕ, ∑ k ∈ Finset.range n, err k ≤ 2 * E_tot := by
    intro n
    have hpt : ∀ k ∈ Finset.range n, err k ≤ 2 * (ε k + δ k / 4) := by
      intro k _
      dsimp only [err]
      have hden : 1 / 2 < 1 - ε k := by linarith [(hε_bounds k).2]
      have hnum : 0 ≤ ε k + δ k / 4 := by linarith [(hε_bounds k).1, hδ_nn k]
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc ∑ k ∈ Finset.range n, err k
        ≤ ∑ k ∈ Finset.range n, 2 * (ε k + δ k / 4) := Finset.sum_le_sum hpt
      _ = 2 * ∑ k ∈ Finset.range n, (ε k + δ k / 4) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * E_tot := mul_le_mul_of_nonneg_left (hE_sum n) (by norm_num)
  have hupper : ∀ j : ℕ, j₀ ≤ j → ∃ R₀ : ℝ, ∀ R ≥ R₀,
      1 + S.oddCount R j y ≤ (4 : ℝ) ^ (j - j₀) * Real.exp (2 * E_tot) * (1 + C₀) := by
    intro j hjj₀
    let n : ℕ := j - j₀
    obtain ⟨R₀, hR₀⟩ := hstep_all n
    refine ⟨R₀, fun R hR => ?_⟩
    obtain ⟨hinit, hstep⟩ := hR₀ R hR
    let M : ℕ → ℝ → ℝ := fun k z => 1 + S.oddCount R (j₀ + min k n) z
    have hrec : ∀ k z, y ≤ z → z + shift k ≤ y₁ →
        M (k + 1) z ≤ 4 * (1 + err k) * M k (z + shift k) := by
      intro k z hyz hzy₁
      dsimp only [M]
      by_cases hkn : k < n
      · have h1 : min (k + 1) n = k + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hkn)
        have h2 : min k n = k := Nat.min_eq_left (le_of_lt hkn)
        rw [h1, h2]
        have habs := sec2_dyadic_absorb_additive
          (S.oddCount R (j₀ + k) (z + shift k)) (S.oddCount R (j₀ + k + 1) z) (ε k) (δ k)
          (hodd_nn R (j₀ + k) (z + shift k))
          (hε_bounds k).1 (by linarith [(hε_bounds k).2]) (hδ_nn k)
          (hstep k hkn z hyz hzy₁)
        simpa [err, Nat.add_assoc] using habs
      · have hge : n ≤ k := not_lt.mp hkn
        have h1 : min (k + 1) n = n := Nat.min_eq_right (Nat.le_succ_of_le hge)
        have h2 : min k n = n := Nat.min_eq_right hge
        rw [h1, h2]
        have hmono : 1 + S.oddCount R (j₀ + n) z ≤ 1 + S.oddCount R (j₀ + n) (z + shift k) := by
          linarith [hodd_mono R (j₀ + n) z (z + shift k) (by linarith [hshift_nn k])]
        have hnn : 0 ≤ 1 + S.oddCount R (j₀ + n) (z + shift k) := by
          linarith [hodd_nn R (j₀ + n) (z + shift k)]
        nlinarith [herr_nn k]
    have hdyad := sec2_dyadic_count_and_sampling.1 M shift err y y₁ S_tot (2 * E_tot)
      (fun k z => by dsimp only [M]; linarith [hodd_nn R (j₀ + min k n) z])
      (fun k z₁ z₂ hle => by dsimp only [M]; linarith [hodd_mono R (j₀ + min k n) z₁ z₂ hle])
      hshift_nn herr_nn (le_of_lt hStot_lt) hshift_sum herr_sum hrec n
    have hMn : M n y = 1 + S.oddCount R j y := by
      dsimp only [M, n]; rw [min_self, Nat.add_sub_of_le hjj₀]
    have hM0 : M 0 y₁ ≤ 1 + C₀ := by
      dsimp only [M]
      simp only [Nat.zero_min, Nat.add_zero]
      linarith [show S.oddCount R j₀ y₁ ≤ C₀ from hinit]
    rw [hMn] at hdyad
    exact le_trans hdyad (mul_le_mul_of_nonneg_left hM0 (by positivity))
  obtain ⟨c, hc_pos, hgram⟩ := sec2_odd_sampling_from_row_limit S O b y hmb hby (lt_trans hyy₁ hy₁3m) hnot
  let C_y : ℝ := Real.exp (2 * E_tot) * (1 + C₀) / ((2 : ℝ) ^ j₀) ^ 2
  have hcontrad := sec2_dyadic_count_and_sampling.2 c C_y hc_pos
  apply hcontrad
  intro n hn1
  obtain ⟨J, hJ⟩ := hgram n hn1
  refine ⟨max J j₀, fun j hj => ?_⟩
  have hjJ : J ≤ j := le_trans (le_max_left _ _) hj
  have hjj₀ : j₀ ≤ j := le_trans (le_max_right _ _) hj
  obtain ⟨R₀, hR₀⟩ := hupper j hjj₀
  obtain ⟨R₁, hR₁⟩ := hJ j hjJ
  let R : ℝ := max R₀ R₁
  obtain ⟨M, A, L, μ, β, hμ0, hμ1, hμ_high, hβ, hL_le, hgap⟩ := hR₁ R (le_max_right _ _)
  have hrank := sec2_odd_sampling_trace_rank A L μ β hμ0 hμ1 hμ_high hβ
  have hlow_4j : c * (n : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ S.oddCount R j y := by
    have hcast : ((n * 4 ^ j : ℕ) : ℝ) = (n : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by
      push_cast
      have h4 : (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      rw [h4]
    have h1 : c * ((n * 4 ^ j : ℕ) : ℝ) ≤ (L.card : ℝ) := le_trans hgap hrank
    rw [hcast, ← mul_assoc] at h1
    exact le_trans h1 hL_le
  have hup := hR₀ R (le_max_left _ _)
  have hadd : j₀ + (j - j₀) = j := Nat.add_sub_of_le hjj₀
  have hpow : (4 : ℝ) ^ (j - j₀) = ((2 : ℝ) ^ j) ^ 2 / ((2 : ℝ) ^ j₀) ^ 2 := by
    have h4 : (4 : ℝ) ^ (j - j₀) = ((2 : ℝ) ^ (j - j₀)) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [h4]
    have h2 : (2 : ℝ) ^ j = (2 : ℝ) ^ j₀ * (2 : ℝ) ^ (j - j₀) := by rw [← pow_add, hadd]
    have hden_ne : ((2 : ℝ) ^ j₀) ^ 2 ≠ 0 := by positivity
    rw [h2, mul_pow, mul_div_cancel_left₀ _ hden_ne]
  have hodd_le : S.oddCount R j y ≤ C_y * ((2 : ℝ) ^ j) ^ 2 := by
    have h1 : S.oddCount R j y ≤ (4 : ℝ) ^ (j - j₀) * Real.exp (2 * E_tot) * (1 + C₀) := by linarith
    rw [hpow] at h1
    dsimp only [C_y]
    linarith [show ((2 : ℝ) ^ j) ^ 2 / ((2 : ℝ) ^ j₀) ^ 2 * Real.exp (2 * E_tot) * (1 + C₀) =
        Real.exp (2 * E_tot) * (1 + C₀) / ((2 : ℝ) ^ j₀) ^ 2 * ((2 : ℝ) ^ j) ^ 2 by ring]
  exact le_trans hlow_4j hodd_le

theorem sec2_continuum_thresholds (S : OddSpectrumSystem) :
    (∀ M : ℝ, 2 * S.m ≤ M → M ∈ S.evenSpec) ∧
    (∀ M : ℝ, 3 * S.m ≤ M → M ∈ S.oddSpec) ∧
    evenPushforwardMeasure S.m ≪ MeasureTheory.volume ∧
    oddPushforwardMeasure S.m ≪ MeasureTheory.volume ∧
    (∀ a b : ℝ, 2 * S.m ≤ a → a < b → 0 < evenPushforwardMeasure S.m (Set.Ioo a b)) ∧
    (∀ a b : ℝ, 3 * S.m ≤ a → a < b → 0 < oddPushforwardMeasure S.m (Set.Ioo a b)) := by
  have hkin := sec2_multiparticle_kinematics S.m S.hm_pos
  have heven := sec2_even_pushforward_ac_and_pos S.m S.hm_pos
  have hodd := sec2_odd_pushforward_ac_and_pos S.m S.hm_pos
  have hwp := sec2_oddSpectrum_wave_packet_inclusions S
  refine ⟨?_, ?_, heven.1, hodd.1, heven.2, hodd.2⟩
  · intro M hM
    obtain ⟨p₁, p₂, hp⟩ := hkin.2.1 M hM
    rw [← hp]
    exact hwp.1 p₁ p₂
  · intro M hM
    obtain ⟨p₁, p₂, p₃, hp⟩ := hkin.2.2.2 M hM
    rw [← hp]
    exact hwp.2 p₁ p₂ p₃

end IsingNontrivialScattering.Proofs
