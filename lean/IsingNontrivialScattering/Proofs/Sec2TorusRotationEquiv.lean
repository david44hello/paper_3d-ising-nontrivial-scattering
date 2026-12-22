-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec2RotatedPartition

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators
open Matrix

/-! ### Section 2.2: Exact 3D Periodic Torus Partition Function Axis-Rotation & `R`-Layer Scaling -/

/-- Intra-slice energy on a single `(y, z)`-slice `τ : SliceSpin ny nz` containing all `y`-bonds
and all `z`-bonds (with the `z`-seam sign `-1` at `c.1 + 1 = nz` when `seam = true`). -/
def sliceIntraEnergy (ny nz : ℕ) (hny : 1 ≤ ny) (hnz : 1 ≤ nz) (seam : Bool) (β : ℝ)
    (τ : SliceSpin ny nz) : ℝ :=
  (∑ b : Fin ny, ∑ c : Fin nz,
    β * (spinVal (τ (b, c)) * spinVal (τ (⟨(b.1 + 1) % ny, Nat.mod_lt _ (by omega)⟩, c)))) +
  (∑ b : Fin ny, ∑ c : Fin nz,
    let sign_z : ℝ := if seam && (c.1 + 1 = nz) then -1 else 1
    sign_z * β * (spinVal (τ (b, c)) * spinVal (τ (b, ⟨(c.1 + 1) % nz, Nat.mod_lt _ (by omega)⟩))))

/-- Grouping the spins of the 3D torus by `x`-slices turns `torusIsingZ` into `torusSliceZ`:
the `y`- and `z`-bonds become the intra-slice energy and the `x`-bonds the inter-slice coupling. -/
private lemma torusIsingZ_eq_torusSliceZ (nx ny nz : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny)
    (hnz : 1 ≤ nz) (seam : Bool) (β : ℝ) :
    torusIsingZ nx ny nz seam β =
      torusSliceZ nx ny nz hnx β (sliceIntraEnergy ny nz hny hnz seam β) := by
  unfold torusIsingZ torusSliceZ
  simp only [hnx, hny, hnz, and_self, ↓reduceDIte]
  refine Fintype.sum_equiv (Equiv.curry (Fin nx) (Fin ny × Fin nz) Bool) _ _ fun σ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [sliceIntraEnergy, Real.exp_add, Real.exp_sum, Fintype.prod_prod_type,
    Equiv.curry_apply, Function.curry_apply]
  ring

/-- Exact 3D torus axis-rotation identity and `R`-layer spectral representation (`Section 2.2`):
1. Reindexing `σ : (Fin nx × Fin ny × Fin nz) → Bool` by `x`-slices `Fin nx → SliceSpin ny nz`
   yields exact equality `torusIsingZ nx ny nz seam β = torusSliceZ nx ny nz hnx β (sliceIntraEnergy ny nz hny hnz seam β)`.
2. For EVERY mesh refinement `R ≥ 1`, `ny ≥ 1`, `nz ≥ 1`, `seam : Bool`, and `β > 0`, there exist
   `Λ_R > 0`, a finite type `κ`, and `μ_R : κ → ℝ` with `∀ k, 0 ≤ μ_R k ∧ μ_R k ≤ 1` such that
   for EVERY physical length `s ≥ 1` (with `nx = R * s` lattice layers along the first direction):
     `torusIsingZ (R * s) ny nz seam β = Λ_R ^ s * (1 + ∑ k : κ, (μ_R k) ^ s)`! -/
theorem sec2_torusIsingZ_rotated_R_layer_spectral
    (R ny nz : ℕ) (hR : 1 ≤ R) (hny : 1 ≤ ny) (hnz : 1 ≤ nz)
    (seam : Bool) (β : ℝ) (hβ : 0 < β) :
    (∀ (nx : ℕ) (hnx : 1 ≤ nx),
      torusIsingZ nx ny nz seam β =
        torusSliceZ nx ny nz hnx β (sliceIntraEnergy ny nz hny hnz seam β)) ∧
    (∃ (Λ_R : ℝ) (κ : Type) (_ : Fintype κ) (μ_R : κ → ℝ),
      0 < Λ_R ∧ (∀ k, 0 ≤ μ_R k ∧ μ_R k ≤ 1) ∧
      ∀ (s : ℕ), 1 ≤ s →
        torusIsingZ (R * s) ny nz seam β =
          Λ_R ^ s * (1 + ∑ k : κ, (μ_R k) ^ s)) := by
  refine ⟨fun nx hnx => torusIsingZ_eq_torusSliceZ nx ny nz hnx hny hnz seam β, ?_⟩
  obtain ⟨-, -, Λ₁, κ, hκ, μ, hΛ, hμ, hsum⟩ :=
    sec2_rotated_torus_partition_spectral ny nz β hβ (sliceIntraEnergy ny nz hny hnz seam β)
  refine ⟨Λ₁ ^ R, κ, hκ, fun k => μ k ^ R, pow_pos hΛ R,
    fun k => ⟨pow_nonneg (hμ k).1 R, pow_le_one₀ (hμ k).1 (hμ k).2⟩, fun s hs => ?_⟩
  rw [torusIsingZ_eq_torusSliceZ (R * s) ny nz (Nat.mul_pos hR hs) hny hnz, hsum (R * s) (Nat.mul_pos hR hs)]
  simp only [pow_mul]

/-- Exact 3D periodic torus axis-permutation symmetries for `torusIsingZ`:
1. Swapping `x ↔ y` leaves `torusIsingZ nx ny nz seam β` invariant for BOTH `seam = false`
   and `seam = true` (since the `z`-seam only affects closing `z`-bonds);
2. Cyclic permutation `(x, y, z) ↦ (y, z, x)` leaves untwisted `torusIsingZ nx ny nz false β`
   invariant. -/
theorem sec2_torusIsingZ_axis_symmetries
    (nx ny nz : ℕ) (seam : Bool) (β : ℝ) :
    torusIsingZ nx ny nz seam β = torusIsingZ ny nx nz seam β ∧
    torusIsingZ nx ny nz false β = torusIsingZ ny nz nx false β := by
  constructor
  · unfold torusIsingZ
    by_cases h : 1 ≤ nx ∧ 1 ≤ ny ∧ 1 ≤ nz
    · simp only [h.1, h.2.1, h.2.2, and_self, ↓reduceDIte]
      let e : ((Fin nx × Fin ny × Fin nz) → Bool) ≃ ((Fin ny × Fin nx × Fin nz) → Bool) :=
        Equiv.arrowCongr
          { toFun := fun p => (p.2.1, p.1, p.2.2)
            invFun := fun p => (p.2.1, p.1, p.2.2)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
          (Equiv.refl Bool)
      refine Fintype.sum_equiv e _ _ fun σ => ?_
      have h1 :
          (∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz,
            Real.exp (β * (spinVal (σ (a, b, c)) *
              spinVal (σ (⟨(a.1 + 1) % nx, Nat.mod_lt _ (by omega)⟩, b, c))))) =
          (∏ b : Fin ny, ∏ a : Fin nx, ∏ c : Fin nz,
            Real.exp (β * (spinVal (e σ (b, a, c)) *
              spinVal (e σ (b, ⟨(a.1 + 1) % nx, Nat.mod_lt _ (by omega)⟩, c))))) := by
        rw [Finset.prod_comm]
        rfl
      have h2 :
          (∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz,
            Real.exp (β * (spinVal (σ (a, b, c)) *
              spinVal (σ (a, ⟨(b.1 + 1) % ny, Nat.mod_lt _ (by omega)⟩, c))))) =
          (∏ b : Fin ny, ∏ a : Fin nx, ∏ c : Fin nz,
            Real.exp (β * (spinVal (e σ (b, a, c)) *
              spinVal (e σ (⟨(b.1 + 1) % ny, Nat.mod_lt _ (by omega)⟩, a, c))))) := by
        rw [Finset.prod_comm]
        rfl
      have h3 :
          (∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz,
            Real.exp ((if seam && (c.1 + 1 = nz) then -1 else 1) * β *
              (spinVal (σ (a, b, c)) *
                spinVal (σ (a, b, ⟨(c.1 + 1) % nz, Nat.mod_lt _ (by omega)⟩))))) =
          (∏ b : Fin ny, ∏ a : Fin nx, ∏ c : Fin nz,
            Real.exp ((if seam && (c.1 + 1 = nz) then -1 else 1) * β *
              (spinVal (e σ (b, a, c)) *
                spinVal (e σ (b, a, ⟨(c.1 + 1) % nz, Nat.mod_lt _ (by omega)⟩))))) := by
        rw [Finset.prod_comm]
        rfl
      rw [h1, h2, h3]
      ring
    · have h' : ¬ (1 ≤ ny ∧ 1 ≤ nx ∧ 1 ≤ nz) := fun ⟨h1, h2, h3⟩ => h ⟨h2, h1, h3⟩
      simp only [h, h', ↓reduceDIte]
  · unfold torusIsingZ
    by_cases h : 1 ≤ nx ∧ 1 ≤ ny ∧ 1 ≤ nz
    · simp only [h.1, h.2.1, h.2.2, and_self, ↓reduceDIte, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul]
      let e : ((Fin nx × Fin ny × Fin nz) → Bool) ≃ ((Fin ny × Fin nz × Fin nx) → Bool) :=
        Equiv.arrowCongr
          { toFun := fun p => (p.2.1, p.2.2, p.1)
            invFun := fun p => (p.2.2, p.1, p.2.1)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
          (Equiv.refl Bool)
      refine Fintype.sum_equiv e _ _ fun σ => ?_
      have hrot : ∀ (F : Fin nx → Fin ny → Fin nz → ℝ),
          (∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz, F a b c) =
          (∏ b : Fin ny, ∏ c : Fin nz, ∏ a : Fin nx, F a b c) := fun F => by
        rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun b _ => Finset.prod_comm
      rw [hrot, hrot, hrot]
      have h1 :
          (∏ b : Fin ny, ∏ c : Fin nz, ∏ a : Fin nx,
            Real.exp (β * (spinVal (σ (a, b, c)) *
              spinVal (σ (⟨(a.1 + 1) % nx, Nat.mod_lt _ (by omega)⟩, b, c))))) =
          (∏ b : Fin ny, ∏ c : Fin nz, ∏ a : Fin nx,
            Real.exp (β * (spinVal (e σ (b, c, a)) *
              spinVal (e σ (b, c, ⟨(a.1 + 1) % nx, Nat.mod_lt _ (by omega)⟩))))) := rfl
      have h2 :
          (∏ b : Fin ny, ∏ c : Fin nz, ∏ a : Fin nx,
            Real.exp (β * (spinVal (σ (a, b, c)) *
              spinVal (σ (a, ⟨(b.1 + 1) % ny, Nat.mod_lt _ (by omega)⟩, c))))) =
          (∏ b : Fin ny, ∏ c : Fin nz, ∏ a : Fin nx,
            Real.exp (β * (spinVal (e σ (b, c, a)) *
              spinVal (e σ (⟨(b.1 + 1) % ny, Nat.mod_lt _ (by omega)⟩, c, a))))) := rfl
      have h3 :
          (∏ b : Fin ny, ∏ c : Fin nz, ∏ a : Fin nx,
            Real.exp (β * (spinVal (σ (a, b, c)) *
              spinVal (σ (a, b, ⟨(c.1 + 1) % nz, Nat.mod_lt _ (by omega)⟩))))) =
          (∏ b : Fin ny, ∏ c : Fin nz, ∏ a : Fin nx,
            Real.exp (β * (spinVal (e σ (b, c, a)) *
              spinVal (e σ (b, ⟨(c.1 + 1) % nz, Nat.mod_lt _ (by omega)⟩, a))))) := rfl
      rw [h1, h2, h3]
      ring
    · have h' : ¬ (1 ≤ ny ∧ 1 ≤ nz ∧ 1 ≤ nx) := fun ⟨h1, h2, h3⟩ => h ⟨h3, h1, h2⟩
      simp only [h, h', ↓reduceDIte]

end
end IsingNontrivialScattering
