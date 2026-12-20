-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec4FourCurrent

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open Filter Topology

theorem sec6_lsz_kernel_onshell (z ω₁ ω₂ : ℂ) (r : ℝ) :
    (z ≠ ω₁ + ω₂ → lszKernelL z ω₁ ω₂ r = (ω₁ + ω₂ - z) * lszKernelK z ω₁ ω₂ r) ∧
    lszKernelL (ω₁ + ω₂) ω₁ ω₂ r =
      Complex.exp (-((ω₁ - ω₂) / 2) * (r : ℂ)) / (4 * ω₁ * ω₂) := by
  constructor
  · intro hne
    have hsub : ω₁ + ω₂ - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    unfold lszKernelL lszKernelK
    dsimp only
    field_simp [hsub]
  · unfold lszKernelL
    dsimp only
    rw [sub_self, zero_mul, add_zero, zero_mul, add_zero, zero_div, zero_mul, add_zero]
    have hexp : ((ω₁ + ω₂) / 2 - ω₁) * (r : ℂ) = -((ω₁ - ω₂) / 2) * (r : ℂ) := by ring
    rw [hexp, one_div, inv_mul_eq_div]

theorem sec6_boost_kinematics :
    (∀ (m u : ℝ) (P n : Vec2), 0 < m → 0 < u → 4 * m ^ 2 < u ^ 2 - normSq2 P →
      onUnitCircle n →
      let k := boostK m u P n
      omega m (add2 (smul2 (1 / 2) P) k) + omega m (sub2 (smul2 (1 / 2) P) k) = u) ∧
    (∀ (m z : ℝ) (e : Vec2), 0 < m → 0 < z → z < 2 * m → onUnitCircle e →
      cdot2 (boostKSubthreshold m z e) (boostKSubthreshold m z e) =
        -((m ^ 2 - z ^ 2 / 4 : ℝ) : ℂ)) := by
  constructor
  · intro m u P n hm hu hcond hn
    dsimp only [boostK, boostW, omega, add2, sub2, smul2]
    set w : ℝ := Real.sqrt (u ^ 2 - normSq2 P)
    have hw_sq : w ^ 2 = u ^ 2 - normSq2 P := Real.sq_sqrt (by nlinarith)
    have hw_pos : 0 < w := Real.sqrt_pos.mpr (by nlinarith)
    have huw_pos : 0 < u + w := by linarith
    set rad : ℝ := Real.sqrt (w ^ 2 / 4 - m ^ 2)
    have hrad_sq : rad ^ 2 = w ^ 2 / 4 - m ^ 2 := Real.sq_sqrt (by nlinarith)
    set d : ℝ := dot2 P n
    set c : ℝ := d / (w * (u + w))
    set k : Vec2 := (rad * (n.1 + c * P.1), rad * (n.2 + c * P.2))
    have hP_sq : P.1 * P.1 + P.2 * P.2 = u ^ 2 - w ^ 2 := by
      have : normSq2 P = P.1 * P.1 + P.2 * P.2 := rfl
      linarith
    have hn_sq : n.1 * n.1 + n.2 * n.2 = 1 := hn
    have hd_def : P.1 * n.1 + P.2 * n.2 = d := rfl
    have hPk : P.1 * k.1 + P.2 * k.2 = (u / w) * rad * d := by
      dsimp only [k, c]
      have h1 : P.1 * (rad * (n.1 + d / (w * (u + w)) * P.1)) +
                P.2 * (rad * (n.2 + d / (w * (u + w)) * P.2)) =
                rad * ((P.1 * n.1 + P.2 * n.2) +
                  d / (w * (u + w)) * (P.1 * P.1 + P.2 * P.2)) := by ring
      rw [h1, hd_def, hP_sq]
      field_simp [ne_of_gt hw_pos, ne_of_gt huw_pos]
      ring
    have hk_sq : k.1 * k.1 + k.2 * k.2 = rad ^ 2 * (1 + d ^ 2 / w ^ 2) := by
      dsimp only [k, c]
      have h1 : (rad * (n.1 + d / (w * (u + w)) * P.1)) * (rad * (n.1 + d / (w * (u + w)) * P.1)) +
                (rad * (n.2 + d / (w * (u + w)) * P.2)) * (rad * (n.2 + d / (w * (u + w)) * P.2)) =
                rad ^ 2 * ((n.1 * n.1 + n.2 * n.2) +
                  2 * (d / (w * (u + w))) * (P.1 * n.1 + P.2 * n.2) +
                  (d / (w * (u + w))) ^ 2 * (P.1 * P.1 + P.2 * P.2)) := by ring
      rw [h1, hn_sq, hd_def, hP_sq]
      field_simp [ne_of_gt hw_pos, ne_of_gt huw_pos]
      ring
    set t : ℝ := rad * d / w
    have hbase_id : m ^ 2 + (u ^ 2 - w ^ 2) / 4 + rad ^ 2 = u ^ 2 / 4 := by linarith
    have hplus_sq :
        m ^ 2 + normSq2 (1 / 2 * P.1 + k.1, 1 / 2 * P.2 + k.2) = (u / 2 + t) ^ 2 := by
      change m ^ 2 + ((1 / 2 * P.1 + k.1) * (1 / 2 * P.1 + k.1) +
        (1 / 2 * P.2 + k.2) * (1 / 2 * P.2 + k.2)) = (u / 2 + t) ^ 2
      have h1 : (1 / 2 * P.1 + k.1) * (1 / 2 * P.1 + k.1) +
                (1 / 2 * P.2 + k.2) * (1 / 2 * P.2 + k.2) =
                (P.1 * P.1 + P.2 * P.2) / 4 + (P.1 * k.1 + P.2 * k.2) +
                  (k.1 * k.1 + k.2 * k.2) := by ring
      rw [h1, hP_sq, hPk, hk_sq]
      have h2 : m ^ 2 + ((u ^ 2 - w ^ 2) / 4 + (u / w) * rad * d + rad ^ 2 * (1 + d ^ 2 / w ^ 2)) =
          (m ^ 2 + (u ^ 2 - w ^ 2) / 4 + rad ^ 2) + (u / w) * rad * d + rad ^ 2 * (d ^ 2 / w ^ 2) := by
        ring
      rw [h2, hbase_id]
      dsimp only [t]
      field_simp [ne_of_gt hw_pos]
      ring
    have hminus_sq :
        m ^ 2 + normSq2 (1 / 2 * P.1 - k.1, 1 / 2 * P.2 - k.2) = (u / 2 - t) ^ 2 := by
      change m ^ 2 + ((1 / 2 * P.1 - k.1) * (1 / 2 * P.1 - k.1) +
        (1 / 2 * P.2 - k.2) * (1 / 2 * P.2 - k.2)) = (u / 2 - t) ^ 2
      have h1 : (1 / 2 * P.1 - k.1) * (1 / 2 * P.1 - k.1) +
                (1 / 2 * P.2 - k.2) * (1 / 2 * P.2 - k.2) =
                (P.1 * P.1 + P.2 * P.2) / 4 - (P.1 * k.1 + P.2 * k.2) +
                  (k.1 * k.1 + k.2 * k.2) := by ring
      rw [h1, hP_sq, hPk, hk_sq]
      have h2 : m ^ 2 + ((u ^ 2 - w ^ 2) / 4 - (u / w) * rad * d + rad ^ 2 * (1 + d ^ 2 / w ^ 2)) =
          (m ^ 2 + (u ^ 2 - w ^ 2) / 4 + rad ^ 2) - (u / w) * rad * d + rad ^ 2 * (d ^ 2 / w ^ 2) := by
        ring
      rw [h2, hbase_id]
      dsimp only [t]
      field_simp [ne_of_gt hw_pos]
      ring
    have hCS : d ^ 2 ≤ u ^ 2 - w ^ 2 := by
      have hLagrange : (P.1 * n.1 + P.2 * n.2) ^ 2 + (P.1 * n.2 - P.2 * n.1) ^ 2 =
          (P.1 * P.1 + P.2 * P.2) * (n.1 * n.1 + n.2 * n.2) := by ring
      have hsq0 : 0 ≤ (P.1 * n.2 - P.2 * n.1) ^ 2 := sq_nonneg _
      rw [hd_def, hP_sq, hn_sq, mul_one] at hLagrange
      linarith
    have hP_nonneg : 0 ≤ u ^ 2 - w ^ 2 := by
      have h1 : 0 ≤ P.1 * P.1 + P.2 * P.2 := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      linarith
    have hrad_lt : rad ^ 2 < w ^ 2 / 4 := by
      have : 0 < m ^ 2 := sq_pos_of_pos hm
      linarith
    have hnum : rad ^ 2 * d ^ 2 < (u / 2) ^ 2 * w ^ 2 := by
      have h1 : rad ^ 2 * d ^ 2 ≤ rad ^ 2 * (u ^ 2 - w ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (sq_nonneg rad)
      have h2 : rad ^ 2 * (u ^ 2 - w ^ 2) ≤ (w ^ 2 / 4) * (u ^ 2 - w ^ 2) :=
        mul_le_mul_of_nonneg_right hrad_lt.le hP_nonneg
      have h3 : (w ^ 2 / 4) * (u ^ 2 - w ^ 2) < (u / 2) ^ 2 * w ^ 2 := by
        have hw4 : 0 < w ^ 2 * w ^ 2 := mul_pos (sq_pos_of_pos hw_pos) (sq_pos_of_pos hw_pos)
        linarith
      linarith
    have ht_sq_lt : t ^ 2 < (u / 2) ^ 2 := by
      dsimp only [t]
      rw [div_pow, mul_pow, div_lt_iff₀ (sq_pos_of_pos hw_pos)]
      exact hnum
    have ht_abs : |t| < u / 2 := by
      have h1 : |t| ^ 2 < (u / 2) ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg t]
    have hplus_nonneg : 0 ≤ u / 2 + t := by linarith [(abs_lt.mp ht_abs).1]
    have hminus_nonneg : 0 ≤ u / 2 - t := by linarith [(abs_lt.mp ht_abs).2]
    change Real.sqrt (m ^ 2 + normSq2 (1 / 2 * P.1 + k.1, 1 / 2 * P.2 + k.2)) +
      Real.sqrt (m ^ 2 + normSq2 (1 / 2 * P.1 - k.1, 1 / 2 * P.2 - k.2)) = u
    rw [hplus_sq, hminus_sq, Real.sqrt_sq hplus_nonneg, Real.sqrt_sq hminus_nonneg]
    ring
  · intro m z e hm hz0 hz2m he
    unfold cdot2 boostKSubthreshold subthresholdKappa
    have hnonneg : 0 ≤ m ^ 2 - z ^ 2 / 4 := by nlinarith
    have h1 :
        Complex.I * ↑(Real.sqrt (m ^ 2 - z ^ 2 / 4)) * ↑e.1 *
          (Complex.I * ↑(Real.sqrt (m ^ 2 - z ^ 2 / 4)) * ↑e.1) +
        Complex.I * ↑(Real.sqrt (m ^ 2 - z ^ 2 / 4)) * ↑e.2 *
          (Complex.I * ↑(Real.sqrt (m ^ 2 - z ^ 2 / 4)) * ↑e.2) =
        Complex.I ^ 2 * (↑(Real.sqrt (m ^ 2 - z ^ 2 / 4)) : ℂ) ^ 2 *
          (((e.1 * e.1 + e.2 * e.2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [h1, Complex.I_sq]
    have he_eq : e.1 * e.1 + e.2 * e.2 = 1 := he
    rw [he_eq]
    have hsq : ((Real.sqrt (m ^ 2 - z ^ 2 / 4) : ℝ) : ℂ) ^ 2 = ((m ^ 2 - z ^ 2 / 4 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hnonneg]
    rw [hsq]
    push_cast
    ring

theorem sec6_disjoint_arcs_exist :
    ∃ U V : Set UnitCircle, IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧
      DisjointModAntipodal U V := by
  let U : Set UnitCircle := { n : UnitCircle | (3 / 4 : ℝ) < n.1.1 }
  let V : Set UnitCircle := { n : UnitCircle | (3 / 4 : ℝ) < n.1.2 }
  refine ⟨U, V, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
  · refine ⟨thetaToUnit 0, ?_⟩
    change (3 / 4 : ℝ) < Real.cos 0
    rw [Real.cos_zero]
    norm_num
  · exact isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  · refine ⟨thetaToUnit (Real.pi / 2), ?_⟩
    change (3 / 4 : ℝ) < Real.sin (Real.pi / 2)
    rw [Real.sin_pi_div_two]
    norm_num
  · intro n hn
    have h1 : (3 / 4 : ℝ) < n.1.1 := hn
    have hsq : n.1.1 * n.1.1 + n.1.2 * n.1.2 = 1 := n.2
    constructor
    · intro hV
      have h2 : (3 / 4 : ℝ) < n.1.2 := hV
      nlinarith
    · intro hVa
      have h2 : (3 / 4 : ℝ) < -n.1.2 := hVa
      nlinarith

theorem lem_lszdouble (S : LSZDoubleSystem) :
    ∃ r : ℝ, 0 < r ∧ S.A_is_holo_plus_cauchy r ∧
      (∀ z : ℂ, ∀ φ : S.TestP, ∀ k k' : CVec2,
        ‖z - (2 * S.m : ℂ)‖ < r → S.testSupport φ ⊆ ball2 r →
        cnorm2 k < r → cnorm2 k' < r →
        (z.im ≠ 0 ∨ z.re < 2 * S.m) →
        (∀ P ∈ S.testSupport φ,
          z ≠ S.omega1 P k + S.omega2 P k ∧ z ≠ S.omega1 P k' + S.omega2 P k') →
        S.FTest z φ k k' = S.ATest z (S.mulInvDenom z k k' φ) k k') ∧
      (∀ z : ℂ, ∀ P : Vec2, ∀ k k' : CVec2,
        ‖z - (2 * S.m : ℂ)‖ < r → norm2 P < r → cnorm2 k < r → cnorm2 k' < r →
        z.im = 0 → z.re < 2 * S.m →
        let ω₁ := S.omega1 P k
        let ω₂ := S.omega2 P k
        let ω₁' := S.omega1 P k'
        let ω₂' := S.omega2 P k'
        let δ := (ω₁ - ω₂) / 2
        let δ' := (ω₁' - ω₂') / 2
        z = ω₁ + ω₂ → z = ω₁' + ω₂' →
        S.ADensity z P k k' =
          (Complex.exp (-δ * (S.s : ℂ) - δ' * (S.s' : ℂ)) /
            (16 * ω₁ * ω₂ * ω₁' * ω₂')) * S.weightedJInt z P k k') := by
  obtain ⟨r, hr, hholo, _hω_ne, hcancel, hF, hA⟩ := S.hconvolution_factor
  refine ⟨r, hr, hholo, ?_, ?_⟩
  · intro z φ k k' hz hφ hk hk' hoff hne
    have hsupp_sub : S.testSupport (S.mulInvDenom z k k' φ) ⊆ S.testSupport φ :=
      S.hmulInvDenom_support z k k' φ
    have hsupp_ball : S.testSupport (S.mulInvDenom z k k' φ) ⊆ ball2 r :=
      Set.Subset.trans hsupp_sub hφ
    have hne_sub : ∀ P ∈ S.testSupport (S.mulInvDenom z k k' φ),
        z ≠ S.omega1 P k + S.omega2 P k ∧ z ≠ S.omega1 P k' + S.omega2 P k' :=
      fun P hP => hne P (hsupp_sub hP)
    have hclear := hF z (S.mulInvDenom z k k' φ) k k' hz hsupp_ball hk hk' hoff hne_sub
    have hcomp := hcancel z φ k k' hz hφ hk hk' hne
    rw [hcomp] at hclear
    exact hclear
  · intro z P k k' hz hP hk hk' him hre
    dsimp only
    intro h1 h2
    have hAval := hA z P k k' hz hP hk hk' him hre h1 h2
    rw [hAval, h1]
    have hk1 := (sec6_lsz_kernel_onshell z (S.omega1 P k) (S.omega2 P k) S.s).2
    have hk2 := (sec6_lsz_kernel_onshell z (S.omega1 P k') (S.omega2 P k') S.s').2
    rw [hk1]
    have h12 : S.omega1 P k + S.omega2 P k = S.omega1 P k' + S.omega2 P k' := by
      rw [← h1, h2]
    rw [h12, hk2]
    have hexp :
        Complex.exp (-((S.omega1 P k - S.omega2 P k) / 2) * (S.s : ℂ)) *
          Complex.exp (-((S.omega1 P k' - S.omega2 P k') / 2) * (S.s' : ℂ)) =
        Complex.exp (-((S.omega1 P k - S.omega2 P k) / 2) * (S.s : ℂ) -
          ((S.omega1 P k' - S.omega2 P k') / 2) * (S.s' : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; ring
    have hmul :
        Complex.exp (-((S.omega1 P k - S.omega2 P k) / 2) * (S.s : ℂ)) /
            (4 * S.omega1 P k * S.omega2 P k) *
          (Complex.exp (-((S.omega1 P k' - S.omega2 P k') / 2) * (S.s' : ℂ)) /
            (4 * S.omega1 P k' * S.omega2 P k')) =
        Complex.exp (-((S.omega1 P k - S.omega2 P k) / 2) * (S.s : ℂ) -
            ((S.omega1 P k' - S.omega2 P k') / 2) * (S.s' : ℂ)) /
          (16 * S.omega1 P k * S.omega2 P k * S.omega1 P k' * S.omega2 P k') := by
      rw [div_mul_div_comm, hexp]
      congr 1; ring
    rw [hmul]

theorem lem_lszsource (S : LSZSourceSystem)
    (η : S.Cutoff) (hη : S.nearThresholdCutoff η) (f : S.Profile) :
    Tendsto (fun τ : ℝ => ‖S.evolvedOrderedPair η τ f - S.outgoingLimit η f‖)
      atTop (nhds 0) ∧
    Tendsto (fun τ : ℝ => ‖S.evolvedOrderedPair η τ f - S.incomingLimit η f‖)
      atBot (nhds 0) := by
  obtain ⟨hc_top, hc_bot⟩ := S.hcommutator_tendsto η hη f
  obtain ⟨hk_top, hk_bot⟩ := S.hcook_tendsto η hη f
  constructor
  · have hsum : Tendsto
        (fun τ : ℝ =>
          ‖S.evolvedOrderedPair η τ f - S.retainedCookState η τ f‖ +
          ‖S.retainedCookState η τ f - S.outgoingLimit η f‖)
        atTop (nhds (0 + 0)) := hc_top.add hk_top
    rw [add_zero] at hsum
    exact squeeze_zero
      (fun τ => norm_nonneg _)
      (fun τ => norm_sub_le_norm_sub_add_norm_sub _ (S.retainedCookState η τ f) _)
      hsum
  · have hsum : Tendsto
        (fun τ : ℝ =>
          ‖S.evolvedOrderedPair η τ f - S.retainedCookState η τ f‖ +
          ‖S.retainedCookState η τ f - S.incomingLimit η f‖)
        atBot (nhds (0 + 0)) := hc_bot.add hk_bot
    rw [add_zero] at hsum
    exact squeeze_zero
      (fun τ => norm_nonneg _)
      (fun τ => norm_sub_le_norm_sub_add_norm_sub _ (S.retainedCookState η τ f) _)
      hsum

/-- Derivation of zero free overlap for arcs disjoint modulo antipodal map from the direct
and exchanged contraction support rules. -/
private lemma freeInner_zero_of_disjoint_arcs (S : ScatteringSystem)
    (f g : S.Packet) (U V : Set UnitCircle)
    (hfU : S.arcSupport f ⊆ U) (hgV : S.arcSupport g ⊆ V)
    (hdisj : DisjointModAntipodal U V) :
    S.freeInner g f = 0 := by
  have hdir : Disjoint (S.arcSupport f) (S.arcSupport g) := by
    rw [Set.disjoint_left]
    intro n hnf hng
    exact (hdisj n (hfU hnf)).1 (hgV hng)
  have hexch : Disjoint (S.arcSupport f) (antipodal '' S.arcSupport g) := by
    rw [Set.disjoint_left]
    intro n hnf ⟨n', hn'g, hne⟩
    have hant : antipodal n = n' := by
      rw [← hne]
      apply Subtype.ext
      change (-(-n'.1.1), -(-n'.1.2)) = n'.1
      simp
    have hmem : antipodal n ∈ V := by rw [hant]; exact hgV hn'g
    exact (hdisj n (hfU hnf)).2 hmem
  rw [S.hfreeInner_eq_sum g f,
      S.hdirect_zero_of_disjoint g f hdir,
      S.hexchanged_zero_of_disjoint g f hexch,
      add_zero]

/-- Arc-local Proposition 6.3 derived from the two-way evaluation of the common jump limit
Eq. (6.5), the nonzero upper-pole prefactor, and test separation. -/
private lemma prop_lszphysical_local (S : ScatteringSystem)
    (I₀ : Set ℝ) (rP₀ : ℝ) (U V : Set UnitCircle)
    (hpatch : IsPhysicalPatch S.m S.eps0 I₀ rP₀)
    (hU_open : IsOpen U) (hV_open : IsOpen V)
    (hvanish : ∀ f g : S.Packet,
      S.energySupport f ⊆ I₀ → S.energySupport g ⊆ I₀ →
      S.momSupport f ⊆ ball2 rP₀ → S.momSupport g ⊆ ball2 rP₀ →
      S.arcSupport f ⊆ U → S.arcSupport g ⊆ V →
      S.connectedAmp g f = 0) :
    ∀ n ∈ U, ∀ n' ∈ V, S.upperBoundaryZeroAt I₀ rP₀ n n' := by
  apply S.htest_separation I₀ rP₀ U V hpatch hU_open hV_open
  intro f g hfI hgI hfP hgP hfU hgV
  have h1 := S.hjump_eq_connected I₀ rP₀ hpatch f g hfI hgI hfP hgP
  have h2 := S.hjump_eq_pole_pairing I₀ rP₀ hpatch f g hfI hgI hfP hgP
  have h0 := hvanish f g hfI hgI hfP hgP hfU hgV
  have hmul : S.polePrefactor * S.upperBoundaryPairing I₀ rP₀ g f = 0 := by
    rw [← h2, h1]; exact h0
  exact (mul_eq_zero.mp hmul).resolve_left S.hpolePrefactor_ne

theorem prop_lszphysical (S : ScatteringSystem)
    (I₀ : Set ℝ) (rP₀ : ℝ)
    (hpatch : IsPhysicalPatch S.m S.eps0 I₀ rP₀)
    (hvanish : ∀ f g : S.Packet, S.connectedAmp g f = 0) :
    ∀ n n' : UnitCircle, S.upperBoundaryZeroAt I₀ rP₀ n n' := by
  have h := prop_lszphysical_local S I₀ rP₀ Set.univ Set.univ hpatch isOpen_univ isOpen_univ
    (fun f g _ _ _ _ _ _ => hvanish f g)
  intro n n'
  exact h n (Set.mem_univ n) n' (Set.mem_univ n')

/-- Shrinking any open near-threshold window `(I, rP)` to a physical patch `(I₀, rP₀)` with
`E² - |P|² > 4m²` throughout `I₀ × ball2 rP₀`. -/
private lemma shrink_to_physical_patch {m eps0 rP : ℝ} {I : Set ℝ}
    (hm : 0 < m) (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (hI_sub : I ⊆ Set.Ioo (2 * m) (2 * m + eps0)) (hrP : 0 < rP) :
    ∃ (I₀ : Set ℝ) (rP₀ : ℝ),
      I₀ ⊆ I ∧ rP₀ ≤ rP ∧ IsPhysicalPatch m eps0 I₀ rP₀ := by
  obtain ⟨E₀, hE₀⟩ := hI_ne
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hI_open E₀ hE₀
  have hE₀_gt : 2 * m < E₀ := (hI_sub hE₀).1
  let δ' : ℝ := min (δ / 2) ((E₀ - 2 * m) / 2)
  have hδ'_pos : 0 < δ' := lt_min (by positivity) (by linarith)
  let I₀ : Set ℝ := Set.Ioo (E₀ - δ') (E₀ + δ')
  have hI₀_sub_I : I₀ ⊆ I := by
    intro E hE
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : δ' ≤ δ / 2 := min_le_left _ _
    constructor <;> linarith [hE.1, hE.2]
  have hElow_gt : 2 * m < E₀ - δ' := by
    have hle : δ' ≤ (E₀ - 2 * m) / 2 := min_le_right _ _
    linarith
  have hgap_pos : 0 < (E₀ - δ') ^ 2 - 4 * m ^ 2 := by nlinarith
  let rP₀ : ℝ := min rP (Real.sqrt ((E₀ - δ') ^ 2 - 4 * m ^ 2))
  have hrP₀_pos : 0 < rP₀ := lt_min hrP (Real.sqrt_pos.mpr hgap_pos)
  refine ⟨I₀, rP₀, hI₀_sub_I, min_le_left _ _, isOpen_Ioo, ⟨E₀, by linarith, by linarith⟩,
    Set.Subset.trans hI₀_sub_I hI_sub, hrP₀_pos, ?_⟩
  intro E hE P hP
  have hP_lt : norm2 P < rP₀ := hP
  have hrP₀_le : rP₀ ≤ Real.sqrt ((E₀ - δ') ^ 2 - 4 * m ^ 2) := min_le_right _ _
  have hP_lt_sqrt : norm2 P < Real.sqrt ((E₀ - δ') ^ 2 - 4 * m ^ 2) := lt_of_lt_of_le hP_lt hrP₀_le
  have hP_sq_nonneg : 0 ≤ normSq2 P := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hnormSq_lt : normSq2 P < (E₀ - δ') ^ 2 - 4 * m ^ 2 := by
    have hsq := pow_lt_pow_left₀ hP_lt_sqrt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    dsimp only [norm2] at hsq
    rw [Real.sq_sqrt hP_sq_nonneg, Real.sq_sqrt hgap_pos.le] at hsq
    exact hsq
  have hE_gt : E₀ - δ' < E := hE.1
  have hE_sq : (E₀ - δ') ^ 2 < E ^ 2 := by nlinarith
  linarith

theorem cor_lszangles (S : ScatteringSystem)
    (I : Set ℝ) (rP : ℝ) (U V : Set UnitCircle)
    (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (hI_sub : I ⊆ Set.Ioo (2 * S.m) (2 * S.m + S.eps0))
    (hrP : 0 < rP)
    (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hV_open : IsOpen V) (hV_ne : V.Nonempty) :
    ∃ f g : S.Packet,
      S.energySupport f ⊆ I ∧ S.energySupport g ⊆ I ∧
      S.momSupport f ⊆ ball2 rP ∧ S.momSupport g ⊆ ball2 rP ∧
      S.arcSupport f ⊆ U ∧ S.arcSupport g ⊆ V ∧
      S.connectedAmp g f ≠ 0 ∧
      (DisjointModAntipodal U V →
        S.freeInner g f = 0 ∧ S.physInner (S.W_out g) (S.W_in f) ≠ 0) := by
  obtain ⟨I₀, rP₀, hI₀_sub, hrP₀_le, hpatch⟩ :=
    shrink_to_physical_patch S.hm_pos hI_open hI_ne hI_sub hrP
  have hball_sub : ball2 rP₀ ⊆ ball2 rP := fun P hP => lt_of_lt_of_le hP hrP₀_le
  by_contra hnone
  have hall_zero :
      ∀ f g : S.Packet,
        S.energySupport f ⊆ I₀ → S.energySupport g ⊆ I₀ →
        S.momSupport f ⊆ ball2 rP₀ → S.momSupport g ⊆ ball2 rP₀ →
        S.arcSupport f ⊆ U → S.arcSupport g ⊆ V →
        S.connectedAmp g f = 0 := by
    intro f g hfI hgI hfP hgP hfU hgV
    by_contra hne
    apply hnone
    refine ⟨f, g,
      Set.Subset.trans hfI hI₀_sub, Set.Subset.trans hgI hI₀_sub,
      Set.Subset.trans hfP hball_sub, Set.Subset.trans hgP hball_sub,
      hfU, hgV, hne, ?_⟩
    intro hdisj
    have hfree : S.freeInner g f = 0 :=
      freeInner_zero_of_disjoint_arcs S f g U V hfU hgV hdisj
    refine ⟨hfree, ?_⟩
    intro hphys
    apply hne
    unfold ScatteringSystem.connectedAmp
    rw [hphys, hfree, sub_zero]
  have hbd_UV : ∀ n ∈ U, ∀ n' ∈ V, S.upperBoundaryZeroAt I₀ rP₀ n n' :=
    prop_lszphysical_local S I₀ rP₀ U V hpatch hU_open hV_open hall_zero
  have hbd_all : ∀ n n' : UnitCircle, S.upperBoundaryZeroAt I₀ rP₀ n n' :=
    S.hangular_analyticity I₀ rP₀ U V hpatch hU_open hU_ne hV_open hV_ne hbd_UV
  let e : UnitCircle := thetaToUnit 0
  obtain ⟨z, hz0, hz2m, hJ0⟩ :=
    S.hsubthreshold_continuation I₀ rP₀ e hpatch (hbd_all e e)
  have hz2m' : z < 2 * S.fourCurrent.m := by rwa [S.hm_eq]
  have hstrict := prop_strict S.fourCurrent z e.1 hz0 hz2m' e.2
  have hneg : S.fourCurrent.intJ z e.1 < 0 := by
    rw [hstrict.1]
    exact lt_of_le_of_lt hstrict.2.1 hstrict.2.2
  linarith

theorem thm_main_scattering (S : ScatteringSystem) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (I : Set ℝ), IsOpen I → I.Nonempty → I ⊆ Set.Ioo (2 * S.m) (2 * S.m + ε₀) →
      ∀ (rP : ℝ), 0 < rP →
      ∀ (U V : Set UnitCircle), IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ f g : S.Packet,
          S.energySupport f ⊆ I ∧ S.energySupport g ⊆ I ∧
          S.momSupport f ⊆ ball2 rP ∧ S.momSupport g ⊆ ball2 rP ∧
          S.arcSupport f ⊆ antipodalClosure U ∧ S.arcSupport g ⊆ antipodalClosure V ∧
          S.connectedAmp g f ≠ 0 ∧
          (DisjointModAntipodal U V →
            S.freeInner g f = 0 ∧ S.physInner (S.W_out g) (S.W_in f) ≠ 0)) ∧
    S.W_out ≠ S.W_in := by
  constructor
  · refine ⟨S.eps0, S.heps0_pos, ?_⟩
    intro I hI_open hI_ne hI_sub rP hrP U V hU_open hU_ne hV_open hV_ne
    obtain ⟨f, g, hfI, hgI, hfP, hgP, hfU, hgV, hamp, hdisj⟩ :=
      cor_lszangles S I rP U V hI_open hI_ne hI_sub hrP hU_open hU_ne hV_open hV_ne
    refine ⟨f, g, hfI, hgI, hfP, hgP,
      Set.Subset.trans hfU Set.subset_union_left,
      Set.Subset.trans hgV Set.subset_union_left,
      hamp, hdisj⟩
  · intro heq
    let I : Set ℝ := Set.Ioo (2 * S.m) (2 * S.m + S.eps0)
    have hI_ne : I.Nonempty :=
      ⟨2 * S.m + S.eps0 / 2, by linarith [S.heps0_pos], by linarith [S.heps0_pos]⟩
    have hU_ne : (Set.univ : Set UnitCircle).Nonempty := ⟨thetaToUnit 0, Set.mem_univ _⟩
    obtain ⟨f, g, _, _, _, _, _, _, hamp, _⟩ :=
      cor_lszangles S I 1 Set.univ Set.univ
        isOpen_Ioo hI_ne Set.Subset.rfl zero_lt_one
        isOpen_univ hU_ne isOpen_univ hU_ne
    apply hamp
    unfold ScatteringSystem.connectedAmp
    rw [heq, S.hW_in_isometry g f, sub_self]

end IsingNontrivialScattering.Proofs
