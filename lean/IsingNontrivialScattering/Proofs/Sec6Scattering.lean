-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec3PairCoordsChange
import IsingNontrivialScattering.Proofs.Sec4FourCurrent
import IsingNontrivialScattering.Proofs.Sec6BoostedWiring
import IsingNontrivialScattering.Proofs.Sec6ClearedInversion
import IsingNontrivialScattering.Proofs.Sec6LSZDoubleJoin
import IsingNontrivialScattering.Proofs.Sec6LSZFromFixedDisk
import IsingNontrivialScattering.Proofs.Sec6Continuation
import IsingNontrivialScattering.Proofs.Sec6CookSource
import IsingNontrivialScattering.Proofs.Sec6DoubleIntegral
import IsingNontrivialScattering.Proofs.Sec6JointAnalytic
import IsingNontrivialScattering.Proofs.Sec6Oscillatory
import IsingNontrivialScattering.Proofs.Sec6SubthresholdJoin

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open Filter Topology MeasureTheory
open scoped ContDiff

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

theorem lem_lszdouble (F : FixedDiskSystem) (E : FourCurrentLatticeLimit F.fourCurrent)
    (T : FourCurrentTestedField F.fourCurrent) (SL : SourceSlabLimit F.fourCurrent.source)
    (PS : PairSpectralLimit F SL) (s s' : ℝ) (hs : 2 < s) (hs' : 2 < s') :
    ∃ S : LSZDoubleSystem, S.fixedDisk = F ∧ S.s = s ∧ S.s' = s' ∧
      ∃ (r_k r' B₁ C_A : ℝ) (ρ₀ : (ℝ × Vec2) → CVec2 → CVec2 → ℂ),
        0 < r_k ∧ r_k ≤ S.r₀ ∧ 0 < r' ∧ r' ≤ S.r₀ ∧ 2 * S.m < B₁ ∧ B₁ ≤ S.B ∧ 0 ≤ C_A ∧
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
        (∀ x : Fin 4 → Vec3,
          ursell4 F.fourCurrent.source.P
            (fun i w => T.φ (fun y => F.fourCurrent.psiKernel (sub3 (x i) y)) w) =
            F.fourCurrent.Upsi_dens
              (sub3 (x 0) (x 3), sub3 (x 1) (x 3), sub3 (x 2) (x 3))) ∧
        (∀ (z : ℝ) (P k k' : Vec2), 0 < z → z < 2 * S.m →
          let Ω : ℂ := comegaPlus S.m P (ofRealVec2 k) + comegaMinus S.m P (ofRealVec2 k)
          let Ω' : ℂ := comegaPlus S.m P (ofRealVec2 k') + comegaMinus S.m P (ofRealVec2 k')
          Integrable (fun p : ℝ × (Vec2 × Vec2 × Vec2) =>
            Real.exp (z * p.1) *
              |S.fourCurrent.Upsi_dens (pairCoordsDiffFun ((p.1, S.s, S.s'), p.2))|) volume ∧
          S.fixedDisk.FVal (z : ℂ) P S.s (ofRealVec2 k) S.s' (ofRealVec2 k') =
            S.ADensity (z : ℂ) P (ofRealVec2 k) (ofRealVec2 k') / ((Ω - (z : ℂ)) * (Ω' - (z : ℂ)))) ∧
        (∀ (k k' : Vec2), norm2 k < r_k → norm2 k' < r_k →
          ∀ (φ : Vec2 → ℂ) (M_φ : ℝ), 0 ≤ M_φ → Measurable φ →
            (∀ P : Vec2, ‖φ P‖ ≤ M_φ) → (∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0) →
            (∀ z : ℝ, 0 < z → z < 2 * S.m → 2 * S.m - z < min r_k r' →
              (∫ P : Vec2, φ P * S.fixedDisk.FVal (z : ℂ) P S.s (ofRealVec2 k) S.s' (ofRealVec2 k')) =
                S.FTest (z : ℂ) φ (ofRealVec2 k) (ofRealVec2 k')) ∧
            DifferentiableOn ℂ (fun z => S.FTest z φ (ofRealVec2 k) (ofRealVec2 k'))
              (slitDisk (2 * S.m) (min r_k r'))) ∧
        (∀ (z : ℝ) (k k' : CVec2), 0 < z → z < 2 * S.m → 2 * S.m - z < min r_k r' →
          cnorm2 k < r_k → cnorm2 k' < r_k →
          ∀ (φ : Vec2 → ℂ), Measurable φ → (∃ M : ℝ, ∀ P : Vec2, ‖φ P‖ ≤ M) →
            (∀ P : Vec2, ¬ norm2 P < r_k → φ P = 0) →
            S.ATest (z : ℂ) φ k k' = ∫ P : Vec2, φ P * S.ADensity (z : ℂ) P k k') ∧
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
        (∀ (z : ℂ) (P : Vec2) (k k' : CVec2),
          let ω₁ := comegaPlus S.m P k; let ω₂ := comegaMinus S.m P k
          let ω₁' := comegaPlus S.m P k'; let ω₂' := comegaMinus S.m P k'
          let δ := (ω₁ - ω₂) / 2; let δ' := (ω₁' - ω₂') / 2
          z = ω₁ + ω₂ → z = ω₁' + ω₂' →
          S.ADensity z P k k' =
            (Complex.exp (-δ * (S.s : ℂ) - δ' * (S.s' : ℂ)) / (16 * ω₁ * ω₂ * ω₁' * ω₂')) *
              ∫ uv : ℝ × ℝ, Complex.exp (δ * (uv.1 : ℂ) + δ' * (uv.2 : ℂ)) * S.JDens z P uv.1 uv.2 k k') ∧
        (∀ (z : ℝ) (e : Vec2), 0 < z → z < 2 * S.m → 2 * S.m - z < min r_k (r_k ^ 2 / (2 * S.m)) →
          onUnitCircle e →
          let k := boostKSubthreshold S.m z e
          cnorm2 k < r_k ∧ comegaPlus S.m (0, 0) k = ((z / 2 : ℝ) : ℂ) ∧
          comegaMinus S.m (0, 0) k = ((z / 2 : ℝ) : ℂ) ∧
          S.ADensity (z : ℂ) (0, 0) k k =
            (1 / (16 * ((z / 2 : ℝ) : ℂ) ^ 4)) * (S.fourCurrent.intJ z e : ℂ)) := by
  obtain ⟨S, hF, hs_eq, hs'_eq⟩ := lszDoubleSystem_of_fixedDisk F E T SL PS s s' hs hs'
  subst hF
  exact ⟨S, rfl, hs_eq, hs'_eq, lem_lszdouble_of_system S E T SL⟩

end IsingNontrivialScattering.Proofs
