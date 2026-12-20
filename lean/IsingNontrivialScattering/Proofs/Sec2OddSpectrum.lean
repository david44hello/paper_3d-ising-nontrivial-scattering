-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators
open Filter Topology

private lemma twisted_trace_doubling_pos (R2 R1 η : ℝ)
    (hR1_pos : 0 < R1) (hR1_le : R1 ≤ 2)
    (hR2_pos : 0 < R2) (hR2_le : R2 ≤ 2)
    (hη : 0 ≤ η)
    (hlog : |Real.log R2 - 4 * Real.log R1| ≤ η) :
    |R2 - R1 ^ 4| ≤ 16 * (Real.exp η - 1) := by
  set u : ℝ := Real.log R2 - 4 * Real.log R1
  have hu_le : u ≤ η := (abs_le.mp hlog).2
  have hu_ge : -η ≤ u := (abs_le.mp hlog).1
  have hexp_u : Real.exp u = R2 / R1 ^ 4 := by
    rw [show u = Real.log R2 - 4 * Real.log R1 from rfl, Real.exp_sub,
      Real.exp_log hR2_pos, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hR1_pos]
  have hR1_pow_pos : 0 < R1 ^ 4 := pow_pos hR1_pos 4
  have hR1_pow_le : R1 ^ 4 ≤ 16 := by
    have h1 : R1 ^ 4 ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hR1_pos) hR1_le 4
    norm_num at h1
    exact h1
  have hR2_eq : R2 = R1 ^ 4 * Real.exp u := by
    rw [hexp_u, mul_div_cancel₀ _ (ne_of_gt hR1_pow_pos)]
  have hexp_η_ge : 1 ≤ Real.exp η := by
    simpa using Real.exp_le_exp.mpr hη
  rcases le_total (R1 ^ 4) R2 with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle), hR2_eq]
    have hfactor : Real.exp u - 1 ≤ Real.exp η - 1 := sub_le_sub_right (Real.exp_le_exp.mpr hu_le) 1
    have h1 : R1 ^ 4 * Real.exp u - R1 ^ 4 = R1 ^ 4 * (Real.exp u - 1) := by ring
    rw [h1]
    nlinarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hR1_eq : R1 ^ 4 = R2 * Real.exp (-u) := by
      rw [hR2_eq, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [hR1_eq]
    have hfactor : Real.exp (-u) - 1 ≤ Real.exp η - 1 :=
      sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) 1
    have h1 : R2 * Real.exp (-u) - R2 = R2 * (Real.exp (-u) - 1) := by ring
    rw [h1]
    nlinarith

theorem sec2_twisted_trace_doubling :
    (∀ (R2 R1 η : ℝ), 0 < R1 → R1 ≤ 2 → 0 < R2 → R2 ≤ 2 → 0 ≤ η →
      |Real.log R2 - 4 * Real.log R1| ≤ η →
      |R2 - R1 ^ 4| ≤ 16 * (Real.exp η - 1)) ∧
    (∀ (D B : ℝ → ℝ) (w t : ℝ) (c : ℝ), 0 < w →
      (∀ s, D s + s * c = B s) →
      D t = B t + (t / w) * (D w - B w)) := by
  constructor
  · intro R2 R1 η hR1_pos hR1_le hR2_pos hR2_le hη hlog
    exact twisted_trace_doubling_pos R2 R1 η hR1_pos hR1_le hR2_pos hR2_le hη hlog
  · intro D B w t c hw h
    have hw_eq := h w
    have ht_eq := h t
    have hw_ne : w ≠ 0 := ne_of_gt hw
    have hc : c = (B w - D w) / w := by
      field_simp [hw_ne]
      linarith
    rw [hc] at ht_eq
    field_simp [hw_ne] at ht_eq ⊢
    linarith

theorem sec2_odd_quadruple_threshold
    (γ : ℝ) (hγ : 0 < γ)
    (p₁ p₂ p₃ p₄ : SpinParity) (e₁ e₂ e₃ e₄ : ℝ)
    (hodd : quadParity p₁ p₂ p₃ p₄ = .odd)
    (h1 : (p₁ = .even ∧ e₁ = 0) ∨ (p₁ = .even ∧ 2 * γ ≤ e₁) ∨ (p₁ = .odd ∧ γ ≤ e₁))
    (h2 : (p₂ = .even ∧ e₂ = 0) ∨ (p₂ = .even ∧ 2 * γ ≤ e₂) ∨ (p₂ = .odd ∧ γ ≤ e₂))
    (h3 : (p₃ = .even ∧ e₃ = 0) ∨ (p₃ = .even ∧ 2 * γ ≤ e₃) ∨ (p₃ = .odd ∧ γ ≤ e₃))
    (h4 : (p₄ = .even ∧ e₄ = 0) ∨ (p₄ = .even ∧ 2 * γ ≤ e₄) ∨ (p₄ = .odd ∧ γ ≤ e₄))
    (htwo : 2 ≤ (if e₁ > 0 then 1 else 0) + (if e₂ > 0 then 1 else 0) +
                (if e₃ > 0 then 1 else 0) + (if e₄ > 0 then 1 else 0)) :
    3 * γ ≤ e₁ + e₂ + e₃ + e₄ := by
  rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
    rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩ <;>
    rcases h4 with ⟨rfl, h4⟩ | ⟨rfl, h4⟩ | ⟨rfl, h4⟩ <;>
    (try simp [quadParity, parityAdd] at hodd) <;>
    (try split_ifs at htwo <;> linarith)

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

theorem prop_oddspectrum_even_gap (S : OddSpectrumSystem) :
    ∀ μ ∈ S.evenSpec, 2 * S.m ≤ μ := by
  intro μ hμ
  let γ : ℕ → ℝ := fun n => S.m * (1 - 1 / ((n : ℝ) + 2))
  have hγ_lim : Tendsto (fun n : ℕ => 2 * γ n) atTop (nhds (2 * S.m)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h0.congr (fun n => ?_)
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    have h2 : Tendsto (fun n : ℕ => 2 * (S.m * (1 - 1 / ((n : ℝ) + 2)))) atTop
        (nhds (2 * (S.m * (1 - 0)))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.sub h1))
    simpa [γ] using h2
  apply le_of_tendsto hγ_lim
  refine Eventually.of_forall (fun n => ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlt1 : 1 / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one hn_pos]
    linarith
  have hpos1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have hγ_pos : 0 < γ n := mul_pos S.hm_pos (by linarith)
  have hγ_lt : γ n < S.m := by
    dsimp only [γ]
    nlinarith [S.hm_pos]
  exact S.even_cylinder_doubling (γ n) hγ_pos hγ_lt μ hμ

theorem prop_oddspectrum_odd_discrete (S : OddSpectrumSystem)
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
  obtain ⟨y, y₁, hby, hyy₁, hy₁3m, j₀, shift, err, hshift_nn, herr_nn,
    ⟨S_tot, hStot_lt, hshift_sum⟩, ⟨E_tot, herr_sum⟩, hrec⟩ :=
    S.dyadic_odd_recursion b hmb hb
  have hupper : ∀ n : ℕ, 1 + S.oddCount (j₀ + n) y ≤
      (4 : ℝ) ^ n * Real.exp E_tot * (1 + S.oddCount j₀ y₁) := by
    have hdyad := sec2_dyadic_count_and_sampling.1
      (fun k z => 1 + S.oddCount (j₀ + k) z) shift err y y₁ S_tot E_tot
      (fun k z => by linarith [S.oddCount_nonneg (j₀ + k) z])
      (fun k z₁ z₂ hle => by linarith [S.oddCount_mono (j₀ + k) z₁ z₂ hle])
      hshift_nn herr_nn (le_of_lt hStot_lt) hshift_sum herr_sum hrec
    simpa using hdyad
  obtain ⟨c, hc_pos, hlower⟩ := S.odd_sampling_lower b y hmb hby (lt_trans hyy₁ hy₁3m) hnot
  let C_y : ℝ := Real.exp E_tot * (1 + S.oddCount j₀ y₁) / ((2 : ℝ) ^ j₀) ^ 2
  have hcontrad := sec2_dyadic_count_and_sampling.2 c C_y hc_pos
  apply hcontrad
  intro n hn1
  obtain ⟨J, hJ⟩ := hlower n hn1
  refine ⟨max J j₀, fun j hj => ?_⟩
  have hjJ : J ≤ j := le_trans (le_max_left _ _) hj
  have hjj₀ : j₀ ≤ j := le_trans (le_max_right _ _) hj
  have hlow := hJ j hjJ
  have hup := hupper (j - j₀)
  have hadd : j₀ + (j - j₀) = j := Nat.add_sub_of_le hjj₀
  rw [hadd] at hup
  have hpow : (4 : ℝ) ^ (j - j₀) = ((2 : ℝ) ^ j) ^ 2 / ((2 : ℝ) ^ j₀) ^ 2 := by
    have h4 : (4 : ℝ) ^ (j - j₀) = ((2 : ℝ) ^ (j - j₀)) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [h4]
    have h2 : (2 : ℝ) ^ j = (2 : ℝ) ^ j₀ * (2 : ℝ) ^ (j - j₀) := by
      rw [← pow_add, hadd]
    have hden_ne : ((2 : ℝ) ^ j₀) ^ 2 ≠ 0 := by positivity
    rw [h2, mul_pow, mul_div_cancel_left₀ _ hden_ne]
  have hodd_le : S.oddCount j y ≤ C_y * ((2 : ℝ) ^ j) ^ 2 := by
    have h1 : S.oddCount j y ≤ (4 : ℝ) ^ (j - j₀) * Real.exp E_tot * (1 + S.oddCount j₀ y₁) := by
      linarith
    rw [hpow] at h1
    dsimp only [C_y]
    linarith [show ((2 : ℝ) ^ j) ^ 2 / ((2 : ℝ) ^ j₀) ^ 2 * Real.exp E_tot *
        (1 + S.oddCount j₀ y₁) =
        Real.exp E_tot * (1 + S.oddCount j₀ y₁) / ((2 : ℝ) ^ j₀) ^ 2 * ((2 : ℝ) ^ j) ^ 2 by ring]
  exact le_trans hlow hodd_le

theorem sec2_continuum_thresholds (S : OddSpectrumSystem) :
    (∀ M : ℝ, 2 * S.m ≤ M → M ∈ S.evenSpec) ∧
    (∀ M : ℝ, 3 * S.m ≤ M → M ∈ S.oddSpec) ∧
    S.evenPushforwardAC ∧
    S.oddPushforwardAC ∧
    (∀ a b : ℝ, 2 * S.m ≤ a → a < b → 0 < S.evenPushforwardMass (Set.Ioo a b)) ∧
    (∀ a b : ℝ, 3 * S.m ≤ a → a < b → 0 < S.oddPushforwardMass (Set.Ioo a b)) := by
  have hkin := sec2_multiparticle_kinematics S.m S.hm_pos
  refine ⟨?_, ?_, S.heven_ac, S.hodd_ac, ?_, ?_⟩
  · intro M hM
    obtain ⟨p₁, p₂, hp⟩ := hkin.2.1 M hM
    rw [← hp]
    exact S.two_particle_in_even p₁ p₂
  · intro M hM
    obtain ⟨p₁, p₂, p₃, hp⟩ := hkin.2.2.2 M hM
    rw [← hp]
    exact S.three_particle_in_odd p₁ p₂ p₃
  · intro a b ha hab
    have hmid : 2 * S.m ≤ (a + b) / 2 := by linarith
    obtain ⟨p₁, p₂, hp⟩ := hkin.2.1 ((a + b) / 2) hmid
    apply S.heven_charged_of_attained a b ha hab
    exact ⟨p₁, p₂, by rw [hp]; exact ⟨by linarith, by linarith⟩⟩
  · intro a b ha hab
    have hmid : 3 * S.m ≤ (a + b) / 2 := by linarith
    obtain ⟨p₁, p₂, p₃, hp⟩ := hkin.2.2.2 ((a + b) / 2) hmid
    apply S.hodd_charged_of_attained a b ha hab
    exact ⟨p₁, p₂, p₃, by rw [hp]; exact ⟨by linarith, by linarith⟩⟩

end IsingNontrivialScattering.Proofs
