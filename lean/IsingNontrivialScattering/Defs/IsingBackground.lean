-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# Shared 3D Ising Field Theory Background Assumptions

This module collects the named background facts from the 3D Ising scaling-limit
literature in a single common vocabulary shared between Goel (*Stable Particles and
Scattering States Proven in the 3D Ising Scaling Limit*, Zenodo 25438636) and the
present paper (*Particles Proven to Scatter in 3D Ising Field Theory*,
Zenodo 25448736).

The structures record a part of these facts. They have only the fields listed here, and the cited
papers print more. No main statement uses them.
1. `ZeroFieldIsingThermalLimit` (Zenodo 25438018 Thm 1.1; Zenodo 25438636 §§2.1, 5.1–5.2): a real
   Hilbert space with a vacuum, a contraction semigroup, an isometric spin-flip involution
   `J_flip` that commutes with it, two sets `evenJointSpec` and `oddJointSpec` in the forward
   light cone, and `m > 0`, a lower bound for the invariant mass on the odd set. It is not a field
   that these sets are the spectral supports of the semigroup, or that they are Lorentz invariant.
2. `IsingFiniteVolumeComparison` (Zenodo 25438636 Thm 1.1, Lemma 4.3, §5.3): a nonnegative even
   function `G` with its Yukawa tail for `R₀ < norm3 x`, and the ordinary periodic short-time
   trace bound `0 ≤ R^0_{u,v}(t) - 1 ≤ exp(-c_trace * t)`. The gap for large `R, w`, the local
   comparison and the moment bounds of the source are not fields, and neither are reversed-seam
   traces or local `L²` integrability of `G`.
3. `IsingScatteringIsometries` (Zenodo 25438636 §5.3–5.4, Prop. 5.4): two maps `W_in`, `W_out`
   from a type `Packet` into the Hilbert space which preserve a given inner product `freeInner`.
   In the source they act on multiparticle packets from shells in `[m, 2m)` and intertwine energy
   and momentum. Neither is a field here, and spin parity is not assumed.
4. `IsingRandomCurrentIdentities` (`Huang` Hexagon 2612.02399v2, Eq. (2.5) and Prop. 2.2
   Eq. (2.13)): finite-volume zero-field ferromagnetic site two-current pair bounds and
   four-current two-pairing site inequality (repeated labels allowed; finite-graph switching
   Eq. (2.2), continuum density/majorants, and continuum Eq. (4.4) are proved in Sections 2 and 4).
-/

namespace IsingBackground
noncomputable section

open scoped BigOperators
open Filter Topology MeasureTheory
open IsingNontrivialScattering

/-- Massive scaling regime (matching `CoreMath.Regime` of Goel, Zenodo 25438636).
The present paper operates in the zero-field thermal regime `Regime.thermal 0`. -/
inductive Regime where
  | thermal (u : ℝ)
  | magnetic (u : ℝ) (hu : u ≠ 0)

/-- Common radial Yukawa kernel `e^{-λ r} / (4 π r)` (matching `CoreMath.yukawaKernel r lam`
of Goel, Zenodo 25438636). -/
def yukawaKernelRadial (r lam : ℝ) : ℝ := Real.exp (-lam * r) / (4 * Real.pi * r)

/-- Bridge lemma aligning `yukawaKernelRadial (norm3 x) m` with
`IsingNontrivialScattering.yukawaKernel m x`. -/
theorem yukawaKernelRadial_eq_yukawaKernel (m : ℝ) (x : Vec3) :
    yukawaKernelRadial (norm3 x) m = IsingNontrivialScattering.yukawaKernel m x := by
  rfl

/-- Common Källén–Lehmann two-point representation `∫_{λ ≥ m} yukawaKernelRadial r λ ∂σ`
(matching `CoreMath.kallenLehmannCov` of Goel, Zenodo 25438636). -/
def kallenLehmannCov (σ : Measure ℝ) (m r : ℝ) : ℝ :=
  ∫ lam in Set.Ici m, yukawaKernelRadial r lam ∂σ

/-- Uncurried two-particle invariant mass (matching `CoreMath.twoParticleInvMass m p`
of Goel, Zenodo 25438636). -/
def twoParticleInvMassPair (m : ℝ) (p : Vec2 × Vec2) : ℝ :=
  IsingNontrivialScattering.twoParticleInvMass m p.1 p.2

theorem twoParticleInvMassPair_eq_twoParticleInvMass (m : ℝ) (p₁ p₂ : Vec2) :
    twoParticleInvMassPair m (p₁, p₂) = IsingNontrivialScattering.twoParticleInvMass m p₁ p₂ := by
  rfl

/-- Block 1 (Zenodo 25438018 Thm 1.1; Zenodo 25438636 §§2.1, 5.1–5.2): a real Hilbert space with
vacuum, contraction semigroup `semigroup t`, isometric spin-flip involution `J_flip`, two sets
`evenJointSpec`, `oddJointSpec` in the forward light cone, and `m > 0`, a lower bound for the
invariant mass on the odd set. That the sets are joint spectral supports, and Lorentz invariant,
is where they come from; it is not a field. -/
structure ZeroFieldIsingThermalLimit where
  regime : Regime := Regime.thermal 0
  hregime : regime = Regime.thermal 0
  m : ℝ
  hm_pos : 0 < m
  PhysSpace : Type
  instNormed : NormedAddCommGroup PhysSpace
  instInner : @InnerProductSpace ℝ PhysSpace _ instNormed.toSeminormedAddCommGroup
  instComplete : @CompleteSpace PhysSpace instNormed.toUniformSpace
  vacuum : PhysSpace
  J_flip : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) PhysSpace instNormed.toUniformSpace.toTopologicalSpace
    instNormed.toAddCommMonoid PhysSpace instNormed.toUniformSpace.toTopologicalSpace instNormed.toAddCommMonoid
    instInner.toModule instInner.toModule
  hJ_invol : ∀ v, J_flip (J_flip v) = v
  hJ_iso : ∀ v, @Norm.norm PhysSpace instNormed.toNorm (J_flip v) = @Norm.norm PhysSpace instNormed.toNorm v
  hJ_vac : J_flip vacuum = vacuum
  /-- Euclidean contraction semigroup `e^{-t H}` (`t ≥ 0`) commuting with `J_flip`. -/
  semigroup : ℝ → @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) PhysSpace instNormed.toUniformSpace.toTopologicalSpace
    instNormed.toAddCommMonoid PhysSpace instNormed.toUniformSpace.toTopologicalSpace instNormed.toAddCommMonoid
    instInner.toModule instInner.toModule
  hsemi_zero : ∀ v, semigroup 0 v = v
  hsemi_add : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ v, semigroup (s + t) v = semigroup s (semigroup t v)
  hsemi_contr : ∀ t, 0 ≤ t → ∀ v,
    @Norm.norm PhysSpace instNormed.toNorm (semigroup t v) ≤ @Norm.norm PhysSpace instNormed.toNorm v
  hsemi_comm_J : ∀ t, 0 ≤ t → ∀ v, semigroup t (J_flip v) = J_flip (semigroup t v)
  /-- Two sets in the forward light cone. In the source they are the nonvacuum even and odd joint
  energy-momentum spectral supports. -/
  evenJointSpec : Set (ℝ × Vec2)
  oddJointSpec : Set (ℝ × Vec2)
  oddMult : ℝ → ℕ∞
  heven_cone : ∀ q ∈ evenJointSpec, 0 ≤ q.1 ∧ normSq2 q.2 ≤ q.1 ^ 2
  hodd_cone : ∀ q ∈ oddJointSpec, 0 ≤ q.1 ∧ normSq2 q.2 ≤ q.1 ^ 2
  hodd_mass_gap : ∀ q ∈ oddJointSpec, m ≤ Real.sqrt (q.1 ^ 2 - normSq2 q.2)

/-- Block 2 (Zenodo 25438636 Thm 1.1, Lemma 4.3, §5.3): large-distance Yukawa tail of `G` away
from `0`, and the ordinary periodic short-time trace bound `R^0`. Local `L²`, reversed-seam traces
and the gap for large `R, w` are not fields. -/
structure IsingFiniteVolumeComparison (Base : ZeroFieldIsingThermalLimit) where
  Z : ℝ
  hZ_pos : 0 < Z
  G : Vec3 → ℝ
  hG_meas : AEStronglyMeasurable G volume
  hG_nonneg : ∀ x : Vec3, 0 ≤ G x
  hG_even : ∀ x : Vec3, G (neg3 x) = G x
  /-- Large-distance Yukawa tail ONLY (Zenodo 25438636 §5.3; local `L²` on `{norm3 x ≤ R₀}` is NOT assumed here). -/
  hG_yukawa_tail : ∃ R₀ ε C_G : ℝ, 0 < R₀ ∧ 0 < ε ∧ 0 ≤ C_G ∧
    ∀ x : Vec3, R₀ < norm3 x →
      |G x - Z * yukawaKernelRadial (norm3 x) Base.m| ≤
        C_G * Real.exp (-(Base.m + ε) * norm3 x) / norm3 x
  /-- Ordinary periodic short-time trace bound (Zenodo 25438636 Lemma 4.3, ordinary trace `R^0` only). -/
  c_trace : ℝ
  hc_trace : 0 < c_trace
  R0_periodic : ℝ → ℕ → ℕ → ℕ → ℝ
  L_scale : ℕ → ℕ
  hR0_short_clock : ∀ w, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ u v t : ℕ,
    L_scale w ≤ u → u ≤ 2 * w → L_scale w ≤ v → v ≤ 2 * w → L_scale w ≤ t →
      0 ≤ R0_periodic R u v t - 1 ∧ R0_periodic R u v t - 1 ≤ Real.exp (-c_trace * (t : ℝ))

/-- Block 3 (Zenodo 25438636 §5.3–5.4, Prop. 5.4): two maps `W_in`, `W_out` from a type `Packet`
into `Base.PhysSpace` which preserve the inner product `freeInner`. The structure does not say
what the packets are, and it has no field on energy, momentum or spin parity. -/
structure IsingScatteringIsometries (Base : ZeroFieldIsingThermalLimit) where
  Packet : Type
  W_in : Packet → Base.PhysSpace
  W_out : Packet → Base.PhysSpace
  freeInner : Packet → Packet → ℝ
  hW_in_isometry : ∀ g f : Packet,
    @Inner.inner ℝ Base.PhysSpace Base.instInner.toInner (W_in g) (W_in f) = freeInner g f
  hW_out_isometry : ∀ g f : Packet,
    @Inner.inner ℝ Base.PhysSpace Base.instInner.toInner (W_out g) (W_out f) = freeInner g f

/-- Block 4 (`Huang` Hexagon 2612.02399v2, Eq. (2.5) & Prop. 2.2 Eq. (2.13)):
Finite-volume zero-field ferromagnetic site two-current pair bounds and four-current two-pairing
site inequality (repeated labels allowed). Finite-graph switching Eq. (2.2), continuum pair
majorants, and continuum Eq. (4.4) are proved in Sections 2 and 4, not assumed here. -/
structure IsingRandomCurrentIdentities (Λ : Type) [Fintype Λ] where
  G_lat : Λ → Λ → ℝ
  D_lat : (Fin 4 → Λ) → ℝ
  hG_nonneg : ∀ u v, 0 ≤ G_lat u v
  hD_nonneg : ∀ x, 0 ≤ D_lat x
  hpair_13_24 : ∀ x : Fin 4 → Λ, D_lat x ≤ G_lat (x 0) (x 2) * G_lat (x 1) (x 3)
  hpair_12_34 : ∀ x : Fin 4 → Λ, D_lat x ≤ G_lat (x 0) (x 1) * G_lat (x 2) (x 3)
  hfour_current_site :
    ∀ (pairings : Finset Pairing4), pairings.card = 2 →
    ∀ (w : Λ → ℝ), (∀ u, 0 ≤ w u) →
    ∀ x : Fin 4 → Λ,
      (∑ u : Λ, w u * (G_lat u (x 0) * G_lat u (x 1) * G_lat u (x 2) * G_lat u (x 3))) ^ 2 ≤
        D_lat x * (∑ π ∈ pairings, ∑ u : Λ, ∑ v : Λ,
          w u * w v * (G_lat u v) ^ 2 * latSitePairingH G_lat x u v π)

end
end IsingBackground
