-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import IsingNontrivialScattering.Proofs.Sec2OddSpectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Section 2.3: Spin-Flip Parity of Wave Maps, Sector Inclusions & Velocity-Gradient Null Set -/

/-- Continuity of spin-flip parity under strong limits of asymptotic wave states:
if a continuous linear involution `J` satisfies `J (u τ) = ((-1 : ℝ) ^ n) • u τ` for all `τ`
and `u τ → w`, then `J w = ((-1 : ℝ) ^ n) • w`. In particular, 2-particle states are even
(`J w = w`) and 3-particle states are odd (`J w = -w`). -/
theorem sec2_wave_map_spin_parity
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : H →L[ℝ] H) (n : ℕ) (u : ℝ → H) (w : H)
    (hparity : ∀ τ : ℝ, J (u τ) = ((-1 : ℝ) ^ n) • u τ)
    (htendsto : Tendsto u atTop (nhds w)) :
    J w = ((-1 : ℝ) ^ n) • w := by
  have hleft : Tendsto (fun τ => J (u τ)) atTop (nhds (J w)) :=
    (J.continuous.tendsto w).comp htendsto
  have hright : Tendsto (fun τ => J (u τ)) atTop (nhds (((-1 : ℝ) ^ n) • w)) := by
    simp_rw [hparity]
    exact htendsto.const_smul _
  exact tendsto_nhds_unique hleft hright

/-- Two-particle even and three-particle odd sector inclusions,
from spin-flip parity of the asymptotic wave maps and energy-momentum
intertwining. -/
theorem sec2_two_three_particle_sector_inclusions
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (m : ℝ) (hm : 0 < m)
    (J : H →L[ℝ] H)
    (evenSpec oddSpec : Set ℝ)
    (w2 : Vec2 × Vec2 → H) (w3 : Vec2 × Vec2 × Vec2 → H)
    (hw2_even : ∀ p, J (w2 p) = w2 p)
    (hw3_odd : ∀ p, J (w3 p) = -w3 p)
    (hw2_spec : ∀ p : Vec2 × Vec2, J (w2 p) = w2 p → twoParticleInvMass m p.1 p.2 ∈ evenSpec)
    (hw3_spec : ∀ p : Vec2 × Vec2 × Vec2, J (w3 p) = -w3 p → threeParticleInvMass m p.1 p.2.1 p.2.2 ∈ oddSpec) :
    (∀ p₁ p₂ : Vec2, twoParticleInvMass m p₁ p₂ ∈ evenSpec) ∧
    (∀ p₁ p₂ p₃ : Vec2, threeParticleInvMass m p₁ p₂ p₃ ∈ oddSpec) := by
  have _ := hm
  exact ⟨fun p₁ p₂ => hw2_spec (p₁, p₂) (hw2_even (p₁, p₂)),
    fun p₁ p₂ p₃ => hw3_spec (p₁, p₂, p₃) (hw3_odd (p₁, p₂, p₃))⟩

/-- Relativistic velocity of a mass-`m` particle with spatial momentum `p`. -/
def relVelocity (m : ℝ) (p : Vec2) : Vec2 := smul2 (omega m p)⁻¹ p

private lemma energy_radicand_pos {m : ℝ} (hm : 0 < m) (p : Vec2) : 0 < m ^ 2 + normSq2 p := by
  unfold normSq2 dot2
  nlinarith [sq_pos_of_pos hm, mul_self_nonneg p.1, mul_self_nonneg p.2]

private lemma energy_pos {m : ℝ} (hm : 0 < m) (p : Vec2) : 0 < omega m p :=
  Real.sqrt_pos.mpr (energy_radicand_pos hm p)

private lemma energy_sq {m : ℝ} (hm : 0 < m) (p : Vec2) :
    omega m p ^ 2 = m ^ 2 + (p.1 ^ 2 + p.2 ^ 2) := by
  have hsq : omega m p ^ 2 = m ^ 2 + normSq2 p := Real.sq_sqrt (energy_radicand_pos hm p).le
  rw [hsq]
  unfold normSq2 dot2
  ring

/-- The squared speed determines the energy, `ω² (1 - |v|²) = m²`, so the relativistic
velocity map is injective. -/
private lemma eq_of_velocity_eq {m : ℝ} (hm : 0 < m) {p q : Vec2}
    (h1 : p.1 / omega m p = q.1 / omega m q) (h2 : p.2 / omega m p = q.2 / omega m q) :
    p = q := by
  have hωp := energy_pos hm p
  have hωq := energy_pos hm q
  have hsp := energy_sq hm p
  have hsq := energy_sq hm q
  rw [div_eq_div_iff hωp.ne' hωq.ne'] at h1 h2
  have hmul : m ^ 2 * (omega m q ^ 2 - omega m p ^ 2) = 0 := by
    linear_combination (-omega m q ^ 2) * hsp + omega m p ^ 2 * hsq +
      (-(p.1 * omega m q + q.1 * omega m p)) * h1 + (-(p.2 * omega m q + q.2 * omega m p)) * h2
  have hω : omega m p = omega m q := by
    have hdiff : omega m q ^ 2 - omega m p ^ 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (pow_pos hm 2).ne'
    nlinarith
  rw [hω] at h1 h2
  exact Prod.ext (mul_right_cancel₀ hωq.ne' h1) (mul_right_cancel₀ hωq.ne' h2)

/-- One-variable criterion: with the other momenta frozen, the invariant mass is
`t ↦ √((√(c + t²) + E)² - ((t + a)² + b))`, and its derivative vanishes exactly when the total
energy times the velocity component equals the total momentum component. -/
private lemma deriv_mass_slice_eq_zero_iff (c E a b x : ℝ) (hc : 0 < c + x ^ 2)
    (hG : 0 < (Real.sqrt (c + x ^ 2) + E) ^ 2 - ((x + a) ^ 2 + b)) :
    deriv (fun t => Real.sqrt ((Real.sqrt (c + t ^ 2) + E) ^ 2 - ((t + a) ^ 2 + b))) x = 0 ↔
      (Real.sqrt (c + x ^ 2) + E) * (x / Real.sqrt (c + x ^ 2)) = x + a := by
  have hs : 0 < Real.sqrt (c + x ^ 2) := Real.sqrt_pos.mpr hc
  have hpoly : HasDerivAt (fun t : ℝ => c + t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add c
  have henergy := ((hpoly.sqrt hc.ne').add_const E).pow 2
  have hmomentum := (((hasDerivAt_id x).add_const a).pow 2).add_const b
  have hradicand : HasDerivAt (fun t => (Real.sqrt (c + t ^ 2) + E) ^ 2 - ((t + a) ^ 2 + b))
      (2 * ((Real.sqrt (c + x ^ 2) + E) * (x / Real.sqrt (c + x ^ 2)) - (x + a))) x := by
    refine (henergy.sub hmomentum).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
  have hroot : 0 < Real.sqrt ((Real.sqrt (c + x ^ 2) + E) ^ 2 - ((x + a) ^ 2 + b)) :=
    Real.sqrt_pos.mpr hG
  have hvalue := (hradicand.sqrt hG.ne').deriv
  rw [mul_div_mul_left _ _ two_ne_zero] at hvalue
  rw [hvalue, div_eq_zero_iff, or_iff_left hroot.ne', sub_eq_zero]

/-- Both partial derivatives of the invariant mass in one particle's momentum `p`, the rest of the
system having energy `E` and momentum `Q`, vanish iff `(ω(p) + E) • v(p) = p + Q`. -/
private lemma deriv_mass_fst_eq_zero_iff {m : ℝ} (hm : 0 < m) (E : ℝ) (p Q : Vec2)
    (hG : 0 < (omega m p + E) ^ 2 - normSq2 (add2 p Q)) :
    deriv (fun t => Real.sqrt ((omega m (t, p.2) + E) ^ 2 - normSq2 (add2 (t, p.2) Q))) p.1 = 0 ↔
      (omega m p + E) * (p.1 / omega m p) = p.1 + Q.1 := by
  have hω : ∀ t : ℝ, omega m (t, p.2) = Real.sqrt (m ^ 2 + p.2 ^ 2 + t ^ 2) := fun t => by
    unfold omega normSq2 dot2
    congr 1
    ring
  have hP : ∀ t : ℝ, normSq2 (add2 (t, p.2) Q) = (t + Q.1) ^ 2 + (p.2 + Q.2) ^ 2 := fun t => by
    unfold normSq2 dot2 add2
    ring
  have hωp : omega m p = Real.sqrt (m ^ 2 + p.2 ^ 2 + p.1 ^ 2) := hω p.1
  have hPp : normSq2 (add2 p Q) = (p.1 + Q.1) ^ 2 + (p.2 + Q.2) ^ 2 := hP p.1
  simp_rw [hω, hP]
  rw [hωp, hPp] at hG
  exact deriv_mass_slice_eq_zero_iff _ _ _ _ _ (by positivity) hG

private lemma deriv_mass_snd_eq_zero_iff {m : ℝ} (hm : 0 < m) (E : ℝ) (p Q : Vec2)
    (hG : 0 < (omega m p + E) ^ 2 - normSq2 (add2 p Q)) :
    deriv (fun t => Real.sqrt ((omega m (p.1, t) + E) ^ 2 - normSq2 (add2 (p.1, t) Q))) p.2 = 0 ↔
      (omega m p + E) * (p.2 / omega m p) = p.2 + Q.2 := by
  have hω : ∀ t : ℝ, omega m (p.1, t) = Real.sqrt (m ^ 2 + p.1 ^ 2 + t ^ 2) := fun t => by
    unfold omega normSq2 dot2
    congr 1
    ring
  have hP : ∀ t : ℝ, normSq2 (add2 (p.1, t) Q) = (t + Q.2) ^ 2 + (p.1 + Q.1) ^ 2 := fun t => by
    unfold normSq2 dot2 add2
    ring
  have hωp : omega m p = Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2) := hω p.2
  have hPp : normSq2 (add2 p Q) = (p.2 + Q.2) ^ 2 + (p.1 + Q.1) ^ 2 := hP p.2
  simp_rw [hω, hP]
  rw [hωp, hPp] at hG
  exact deriv_mass_slice_eq_zero_iff _ _ _ _ _ (by positivity) hG

private lemma twoParticle_radicand_pos {m : ℝ} (hm : 0 < m) (p₁ p₂ : Vec2) :
    0 < (omega m p₁ + omega m p₂) ^ 2 - normSq2 (add2 p₁ p₂) :=
  Real.sqrt_pos.mp (lt_of_lt_of_le (by positivity : 0 < 2 * m)
    ((Proofs.sec2_multiparticle_kinematics m hm).1 p₁ p₂))

private lemma threeParticle_radicand_pos {m : ℝ} (hm : 0 < m) (p₁ p₂ p₃ : Vec2) :
    0 < (omega m p₁ + omega m p₂ + omega m p₃) ^ 2 - normSq2 (add2 (add2 p₁ p₂) p₃) :=
  Real.sqrt_pos.mp (lt_of_lt_of_le (by positivity : 0 < 3 * m)
    ((Proofs.sec2_multiparticle_kinematics m hm).2.2.1 p₁ p₂ p₃))

private lemma twoParticleInvMass_comm (m : ℝ) (p₁ p₂ : Vec2) :
    twoParticleInvMass m p₁ p₂ = twoParticleInvMass m p₂ p₁ := by
  unfold twoParticleInvMass normSq2 dot2 add2
  congr 1
  ring

/-- Isolate the first particle of a three-particle system. -/
private lemma threeParticleInvMass_eq_first (m : ℝ) (p₁ p₂ p₃ : Vec2) :
    threeParticleInvMass m p₁ p₂ p₃ =
      Real.sqrt ((omega m p₁ + (omega m p₂ + omega m p₃)) ^ 2 -
        normSq2 (add2 p₁ (add2 p₂ p₃))) := by
  unfold threeParticleInvMass normSq2 dot2 add2
  congr 1
  ring

private lemma threeParticleInvMass_rotate (m : ℝ) (p₁ p₂ p₃ : Vec2) :
    threeParticleInvMass m p₁ p₂ p₃ = threeParticleInvMass m p₂ p₃ p₁ := by
  unfold threeParticleInvMass normSq2 dot2 add2
  congr 1
  ring

private lemma twoParticle_partials_iff {m : ℝ} (hm : 0 < m) (p₁ p₂ : Vec2) :
    (deriv (fun t => twoParticleInvMass m (t, p₁.2) p₂) p₁.1 = 0 ↔
      (omega m p₁ + omega m p₂) * (p₁.1 / omega m p₁) = p₁.1 + p₂.1) ∧
    (deriv (fun t => twoParticleInvMass m (p₁.1, t) p₂) p₁.2 = 0 ↔
      (omega m p₁ + omega m p₂) * (p₁.2 / omega m p₁) = p₁.2 + p₂.2) :=
  ⟨deriv_mass_fst_eq_zero_iff hm _ p₁ p₂ (twoParticle_radicand_pos hm p₁ p₂),
    deriv_mass_snd_eq_zero_iff hm _ p₁ p₂ (twoParticle_radicand_pos hm p₁ p₂)⟩

private lemma threeParticle_partials_iff {m : ℝ} (hm : 0 < m) (p₁ p₂ p₃ : Vec2) :
    (deriv (fun t => threeParticleInvMass m (t, p₁.2) p₂ p₃) p₁.1 = 0 ↔
      (omega m p₁ + (omega m p₂ + omega m p₃)) * (p₁.1 / omega m p₁) = p₁.1 + (p₂.1 + p₃.1)) ∧
    (deriv (fun t => threeParticleInvMass m (p₁.1, t) p₂ p₃) p₁.2 = 0 ↔
      (omega m p₁ + (omega m p₂ + omega m p₃)) * (p₁.2 / omega m p₁) = p₁.2 + (p₂.2 + p₃.2)) := by
  have hG : 0 < (omega m p₁ + (omega m p₂ + omega m p₃)) ^ 2 -
      normSq2 (add2 p₁ (add2 p₂ p₃)) := by
    have hpos := threeParticle_radicand_pos hm p₁ p₂ p₃
    unfold normSq2 dot2 add2 at hpos ⊢
    linarith
  simp_rw [threeParticleInvMass_eq_first]
  exact ⟨deriv_mass_fst_eq_zero_iff hm _ p₁ (add2 p₂ p₃) hG,
    deriv_mass_snd_eq_zero_iff hm _ p₁ (add2 p₂ p₃) hG⟩

private lemma volume_pair_diagonal : volume { p : Vec2 × Vec2 | p.1 = p.2 } = 0 := by
  have hmeas : MeasurableSet { p : Vec2 × Vec2 | p.1 = p.2 } :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hmeas]
  refine Eventually.of_forall fun q => ?_
  have hslice : Prod.mk q ⁻¹' { p : Vec2 × Vec2 | p.1 = p.2 } = {q} := by
    ext r
    simp [eq_comm]
  change volume (Prod.mk q ⁻¹' { p : Vec2 × Vec2 | p.1 = p.2 }) = 0
  rw [hslice, Measure.volume_eq_prod]
  exact measure_singleton q

private lemma volume_triple_diagonal :
    volume { p : Vec2 × Vec2 × Vec2 | p.1 = p.2.1 ∧ p.2.1 = p.2.2 } = 0 := by
  have hnull : volume (Prod.snd ⁻¹' { q : Vec2 × Vec2 | q.1 = q.2 } : Set (Vec2 × Vec2 × Vec2)) = 0 :=
    Measure.quasiMeasurePreserving_snd.preimage_null volume_pair_diagonal
  exact measure_mono_null (fun _ hp => hp.2) hnull

/-- Two- and three-particle invariant-mass critical-point characterization and Lebesgue nullity:
for `m > 0`, `relVelocity m p₁ = relVelocity m p₂ ↔ p₁ = p₂`, the partial derivatives of
`twoParticleInvMass m p₁ p₂` vanish simultaneously iff `p₁ = p₂`, the partial derivatives of
`threeParticleInvMass m p₁ p₂ p₃` vanish simultaneously iff `p₁ = p₂ ∧ p₂ = p₃`, and both
coincidence sets have Lebesgue measure zero. -/
theorem sec2_mass_gradient_vanishes_iff_equal_velocities
    (m : ℝ) (hm : 0 < m) :
    (∀ p₁ p₂ : Vec2, relVelocity m p₁ = relVelocity m p₂ ↔ p₁ = p₂) ∧
    (∀ p₁ p₂ : Vec2,
      (deriv (fun t => twoParticleInvMass m (t, p₁.2) p₂) p₁.1 = 0 ∧
       deriv (fun t => twoParticleInvMass m (p₁.1, t) p₂) p₁.2 = 0 ∧
       deriv (fun t => twoParticleInvMass m p₁ (t, p₂.2)) p₂.1 = 0 ∧
       deriv (fun t => twoParticleInvMass m p₁ (p₂.1, t)) p₂.2 = 0) ↔ p₁ = p₂) ∧
    (∀ p₁ p₂ p₃ : Vec2,
      (deriv (fun t => threeParticleInvMass m (t, p₁.2) p₂ p₃) p₁.1 = 0 ∧
       deriv (fun t => threeParticleInvMass m (p₁.1, t) p₂ p₃) p₁.2 = 0 ∧
       deriv (fun t => threeParticleInvMass m p₁ (t, p₂.2) p₃) p₂.1 = 0 ∧
       deriv (fun t => threeParticleInvMass m p₁ (p₂.1, t) p₃) p₂.2 = 0 ∧
       deriv (fun t => threeParticleInvMass m p₁ p₂ (t, p₃.2)) p₃.1 = 0 ∧
       deriv (fun t => threeParticleInvMass m p₁ p₂ (p₃.1, t)) p₃.2 = 0) ↔ (p₁ = p₂ ∧ p₂ = p₃)) ∧
    (volume { p : Vec2 × Vec2 | p.1 = p.2 } = 0) ∧
    (volume { p : Vec2 × Vec2 × Vec2 | p.1 = p.2.1 ∧ p.2.1 = p.2.2 } = 0) := by
  refine ⟨fun p₁ p₂ => ⟨fun h => ?_, fun h => h ▸ rfl⟩, fun p₁ p₂ => ?_, fun p₁ p₂ p₃ => ?_,
    volume_pair_diagonal, volume_triple_diagonal⟩
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [relVelocity, smul2, inv_mul_eq_div] at h1 h2
    exact eq_of_velocity_eq hm h1 h2
  · have hω₁ := energy_pos hm p₁
    have hω₂ := energy_pos hm p₂
    simp_rw [twoParticleInvMass_comm m p₁ (_, p₂.2), twoParticleInvMass_comm m p₁ (p₂.1, _)]
    rw [(twoParticle_partials_iff hm p₁ p₂).1, (twoParticle_partials_iff hm p₁ p₂).2,
      (twoParticle_partials_iff hm p₂ p₁).1, (twoParticle_partials_iff hm p₂ p₁).2]
    constructor
    · rintro ⟨h11, h12, h21, h22⟩
      have hE : omega m p₁ + omega m p₂ ≠ 0 := by positivity
      exact eq_of_velocity_eq hm (mul_left_cancel₀ hE (by linear_combination h11 - h21))
        (mul_left_cancel₀ hE (by linear_combination h12 - h22))
    · rintro rfl
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  · have hω₁ := energy_pos hm p₁
    have hω₂ := energy_pos hm p₂
    have hω₃ := energy_pos hm p₃
    simp_rw [threeParticleInvMass_rotate m p₁ (_, p₂.2) p₃,
      threeParticleInvMass_rotate m p₁ (p₂.1, _) p₃,
      ← threeParticleInvMass_rotate m (_, p₃.2) p₁ p₂,
      ← threeParticleInvMass_rotate m (p₃.1, _) p₁ p₂]
    rw [(threeParticle_partials_iff hm p₁ p₂ p₃).1, (threeParticle_partials_iff hm p₁ p₂ p₃).2,
      (threeParticle_partials_iff hm p₂ p₃ p₁).1, (threeParticle_partials_iff hm p₂ p₃ p₁).2,
      (threeParticle_partials_iff hm p₃ p₁ p₂).1, (threeParticle_partials_iff hm p₃ p₁ p₂).2]
    constructor
    · rintro ⟨h11, h12, h21, h22, h31, h32⟩
      have hE : omega m p₁ + omega m p₂ + omega m p₃ ≠ 0 := by positivity
      exact ⟨eq_of_velocity_eq hm (mul_left_cancel₀ hE (by linear_combination h11 - h21))
          (mul_left_cancel₀ hE (by linear_combination h12 - h22)),
        eq_of_velocity_eq hm (mul_left_cancel₀ hE (by linear_combination h21 - h31))
          (mul_left_cancel₀ hE (by linear_combination h22 - h32))⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp

end
end IsingNontrivialScattering
