-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Main
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

public section

/-!
# The lattice observables of `SourceSlabLimit.hlat_conv` sample all of space

`latSmear` puts the lattice point with index `(p, q)` of an `nx × ny` torus at the transverse coordinates
`(p - nx/2)/R` and `(q - ny/2)/R`. So the grid is centred: it covers both sides of each transverse coordinate plane, and
with the torus of `hlat_conv`, of `⌊R⌋ 2^j` points in each direction, it fills all of space as `j` and `R` grow.
No statement of the paper uses this file.
-/

namespace IsingNontrivialScattering.Proofs

open scoped ContDiff

/-- The lattice point with index `0` lies at the transverse coordinate `-2^j`, on a torus of width `N 2^(j+1)` with `R = N`. -/
theorem first_sampled_coordinate (j N : ℕ) (hN : 1 ≤ N) :
    (((0 : ℕ) : ℝ) - ((N * 2 ^ (j + 1) : ℕ) : ℝ) / 2) / (N : ℝ) = -(2 : ℝ) ^ j := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  push_cast; field_simp; ring

/-- Every real number `y`, positive or negative, is the limit of sampled transverse coordinates. The order of the limits is the
one of `SourceSlabLimit.hlat_conv`: first the point, then the width `2^j`, then `R`. -/
theorem sampled_coordinates_dense (y δ : ℝ) (hδ : 0 < δ) :
    ∃ J₀ : ℕ, ∀ j ≥ J₀, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∃ p : Fin (Nat.floor R * 2 ^ j),
      |((p.1 : ℝ) - ((Nat.floor R * 2 ^ j : ℕ) : ℝ) / 2) / R - y| < δ := by
  obtain ⟨J₀, hJ₀⟩ := pow_unbounded_of_one_lt (4 * |y| + 4) (one_lt_two (α := ℝ))
  refine ⟨J₀, fun j hj => ⟨1 + 1 / δ, by have := one_div_pos.mpr hδ; linarith, fun R hR => ?_⟩⟩
  have hδ' : 0 < 1 / δ := one_div_pos.mpr hδ
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hpow : 4 * |y| + 4 < (2 : ℝ) ^ j := lt_of_lt_of_le hJ₀ (pow_le_pow_right₀ one_le_two hj)
  have hfloor : R / 2 ≤ (Nat.floor R : ℝ) := by
    have h1 : R < (Nat.floor R : ℝ) + 1 := Nat.lt_floor_add_one R
    have h2 : (1 : ℝ) ≤ (Nat.floor R : ℝ) := by exact_mod_cast (Nat.one_le_floor_iff R).mpr hR1
    linarith
  set W : ℝ := ((Nat.floor R * 2 ^ j : ℕ) : ℝ) with hW
  have hWge : R * (2 * |y| + 2) ≤ W := by
    rw [hW]; push_cast
    calc R * (2 * |y| + 2) = R / 2 * (4 * |y| + 4) := by ring
      _ ≤ (Nat.floor R : ℝ) * 2 ^ j := mul_le_mul hfloor hpow.le (by positivity) (by positivity)
  have hRy : |R * y| ≤ R * |y| := by rw [abs_mul, abs_of_pos hR0]
  have hlow : 0 ≤ W / 2 + R * y := by
    have := (abs_le.mp hRy).1; nlinarith
  have hhigh : W / 2 + R * y < W := by
    have := (abs_le.mp hRy).2; nlinarith
  refine ⟨⟨Nat.floor (W / 2 + R * y), ?_⟩, ?_⟩
  · exact (Nat.floor_lt hlow).mpr hhigh
  · have h1 : (Nat.floor (W / 2 + R * y) : ℝ) ≤ W / 2 + R * y := Nat.floor_le hlow
    have h2 : W / 2 + R * y < (Nat.floor (W / 2 + R * y) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : 1 < δ * R := by
      have h4 : 1 / δ < R := by linarith
      rwa [div_lt_iff₀ hδ, mul_comm] at h4
    show |((Nat.floor (W / 2 + R * y) : ℝ) - W / 2) / R - y| < δ
    rw [div_sub' hR0.ne', abs_div, abs_of_pos hR0, div_lt_iff₀ hR0, abs_lt]
    constructor <;> nlinarith

/-- A smooth test function with compact support strictly on the negative side of the plane `y₂ = 0` for which the lattice
observable is not zero: with the identity frame, on the torus of width `N 2^(j+1)` with `R = N`, for a slab of `2 l + 1`
rows centred at `0`, its value at the configuration "all spins up" is at least `zR`. -/
theorem latSmear_sees_the_negative_side :
    ∃ g : Vec3 → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ {y : Vec3 | y.2.1 < 0} ∧
      ∀ (zR : ℝ), 0 < zR → ∀ (j N l : ℕ), 1 ≤ N →
        zR ≤ latSmear zR id 0 g (N : ℝ) (2 * l)
          (fun _ _ => true : Fin (2 * l + 1) → TorusSlice (N * 2 ^ (j + 1)) (N * 2 ^ (j + 1))) := by
  let bump : ContDiffBump ((0, -1, 0) : Vec3) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨bump, bump.contDiff, bump.hasCompactSupport, ?_, ?_⟩
  · rw [bump.tsupport_eq]
    intro y hy
    have h1 : dist y ((0, -1, 0) : Vec3) ≤ 1 / 2 := hy
    have h2 : dist y.2.1 (-1) ≤ 1 / 2 :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1
    rw [Real.dist_eq, abs_le] at h2
    show y.2.1 < 0
    linarith [h2.2]
  · intro zR hz j N l hN
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hle : N ≤ N * 2 ^ j := Nat.le_mul_of_pos_right N hpow
    have hlt : N * 2 ^ j < N * 2 ^ (j + 1) := by
      rw [pow_succ]; nlinarith
    let p : Fin (N * 2 ^ (j + 1)) × Fin (N * 2 ^ (j + 1)) :=
      (⟨N * 2 ^ j - N, by omega⟩, ⟨N * 2 ^ j, hlt⟩)
    let i : Fin (2 * l + 1) := ⟨l, by omega⟩
    have hpoint : ((0 + ((i.1 : ℝ) - ((2 * l : ℕ) : ℝ) / 2) / (N : ℝ),
        ((p.1.1 : ℝ) - ((N * 2 ^ (j + 1) : ℕ) : ℝ) / 2) / (N : ℝ),
        ((p.2.1 : ℝ) - ((N * 2 ^ (j + 1) : ℕ) : ℝ) / 2) / (N : ℝ)) : Vec3) = (0, -1, 0) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show 0 + ((l : ℝ) - ((2 * l : ℕ) : ℝ) / 2) / (N : ℝ) = 0
        push_cast; ring
      · show (((N * 2 ^ j - N : ℕ) : ℝ) - ((N * 2 ^ (j + 1) : ℕ) : ℝ) / 2) / (N : ℝ) = -1
        rw [Nat.cast_sub hle]; push_cast; field_simp; ring
      · show (((N * 2 ^ j : ℕ) : ℝ) - ((N * 2 ^ (j + 1) : ℕ) : ℝ) / 2) / (N : ℝ) = 0
        push_cast; field_simp; ring
    unfold latSmear
    refine le_mul_of_one_le_right hz.le ?_
    have hterm : ∀ (a : Fin (2 * l + 1)) (q : Fin (N * 2 ^ (j + 1)) × Fin (N * 2 ^ (j + 1))),
        0 ≤ bump (id (0 + ((a.1 : ℝ) - ((2 * l : ℕ) : ℝ) / 2) / (N : ℝ),
          ((q.1.1 : ℝ) - ((N * 2 ^ (j + 1) : ℕ) : ℝ) / 2) / (N : ℝ),
          ((q.2.1 : ℝ) - ((N * 2 ^ (j + 1) : ℕ) : ℝ) / 2) / (N : ℝ))) * spinVal true := by
      intro a q
      simpa [spinVal] using bump.nonneg
    refine le_trans ?_ (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun q _ => hterm a q) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (fun q _ => hterm i q) (Finset.mem_univ p))
    rw [hpoint]
    have hone : bump ((0, -1, 0) : Vec3) = 1 :=
      bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [bump]))
    simp [spinVal, hone]

end IsingNontrivialScattering.Proofs
