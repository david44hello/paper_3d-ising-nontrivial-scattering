-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.Main
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology Set

/-! ### Section 4: Lemma 4.1 Auxiliary-Spin Coordinate Monotonicity, FKG, and Local `L²` Convergence

Formalizes the finite-box reflection monotonicity and monotone octant `L²` convergence arguments
in the first half of the proof of Lemma 4.1 (`lem:fourrows`, Section 4):
1. **Unconditional FKG positive association** on finite Boolean cubes (`sec4_fkg_bool_cube`,
   `sec4_fkg_finite_bool`) for any strictly positive weight satisfying the log-supermodular
   lattice condition `w σ * w τ ≤ w (σ ⊔ τ) * w (σ ⊓ τ)`;
2. **Ferromagnetic Ising with arbitrary real magnetic field `h : V → ℝ`** satisfies the FKG
   lattice condition and has nonnegative pairwise covariances (`sec4_ising_external_field_fkg`,
   `sec4_ising_external_field_cov_nonneg`);
3. **Exact auxiliary-spin bond-splitting identity** (`sec4_auxiliary_spin_bond_identity`): for
   every `β ≥ 0`, with `K = (1/2) log(e^{2β} + √(e^{4β} - 1)) ≥ 0` (`cosh(2K) = e^{2β}`),
   `∑ τ : Bool, exp(K s_τ s₁ + K s_τ s₂) = (2 e^β) exp(β s₁ s₂)`;
4. **Unconditional finite-box reflection-plane coordinate monotonicity**
   (`sec4_reflection_plane_monotonicity`, Section 4): on any finite reflection-symmetric
   ferromagnetic Ising box `L ⊕ L`, summing out the auxiliary spins on crossing bonds yields
   `⟨σ_{inl x} σ_{inr y}⟩ ≤ ⟨σ_{inl x} σ_{inl y}⟩` as the average of conditional FKG covariances;
5. **Octant box-squeeze & `p_+ < 3/2` strong local `L²` convergence**
   (`sec4_octant_box_squeeze`, `sec4_octant_squeeze_tendsto`, `sec4_octant_boundary_measure_zero`,
   `sec4_integrableOn_norm3_rpow_cube3`, `sec4_monotone_local_L2_and_sq_L1_convergence`,
   Lemma 4.1): coordinate-nonincreasing kernels with box-average convergence and the uniform
   power majorant `C |u|^{-p}` (`0 ≤ p < 3/2`) converge strongly in `L²(cube3 R)` and their
   squares converge strongly in `L¹(cube3 R)` (eliminating contact terms).

In this file the free-exhaustion passage from finite boxes to the infinite-volume lattice pair, passing from
Zenodo 25438636 Theorem 2.1 Schwartz moment convergence to difference-space box averages via indicator
approximation, Lebesgue-point box differentiation, and two-variable cell comparison are
hypotheses of the lemmas. `lem_fourrows` does not assume them. Its inputs are
the structures in its statement. -/

/-! #### Part 1: Unconditional FKG Positive Association on Finite Boolean Cubes -/

private def consBool {n : ℕ} (b : Bool) (τ : Fin n → Bool) : Fin (n + 1) → Bool :=
  @Fin.cons n (fun _ => Bool) b τ

private def splitBoolEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun σ := (σ 0, fun i => σ i.succ)
  invFun p := consBool p.1 p.2
  left_inv σ := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp [consBool]
  right_inv p := by
    rcases p with ⟨b, τ⟩
    simp [consBool]

private lemma consBool_le_iff {n : ℕ} {b₁ b₂ : Bool} {τ₁ τ₂ : Fin n → Bool} :
    consBool b₁ τ₁ ≤ consBool b₂ τ₂ ↔ b₁ ≤ b₂ ∧ τ₁ ≤ τ₂ := by
  constructor
  · intro h
    refine ⟨h 0, fun i => h i.succ⟩
  · rintro ⟨hb, hτ⟩ i
    refine Fin.cases ?_ ?_ i
    · simpa [consBool] using hb
    · intro j; simpa [consBool] using hτ j

private lemma consBool_sup {n : ℕ} (b₁ b₂ : Bool) (τ₁ τ₂ : Fin n → Bool) :
    consBool b₁ τ₁ ⊔ consBool b₂ τ₂ = consBool (b₁ ⊔ b₂) (τ₁ ⊔ τ₂) := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp [consBool]

private lemma consBool_inf {n : ℕ} (b₁ b₂ : Bool) (τ₁ τ₂ : Fin n → Bool) :
    consBool b₁ τ₁ ⊓ consBool b₂ τ₂ = consBool (b₁ ⊓ b₂) (τ₁ ⊓ τ₂) := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp [consBool]

private lemma sum_fin_succ_bool {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ σ : Fin (n + 1) → Bool, F σ =
      (∑ τ : Fin n → Bool, F (consBool false τ)) +
      (∑ τ : Fin n → Bool, F (consBool true τ)) := by
  rw [Fintype.sum_equiv (splitBoolEquiv n) _ (fun p => F (consBool p.1 p.2))
      (fun σ => by
        simp only [splitBoolEquiv, Equiv.coe_fn_mk]
        congr 1
        funext i
        refine Fin.cases ?_ ?_ i <;> simp [consBool]),
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

/-- Unconditional FKG positive association on `Fin n → Bool`: for any strictly positive
log-supermodular weight `w` and any two coordinatewise monotone functions `f, g`,
`(∑ w) * (∑ w f g) ≥ (∑ w f) * (∑ w g)`. -/
theorem sec4_fkg_bool_cube : ∀ (n : ℕ) (w f g : (Fin n → Bool) → ℝ),
    (∀ σ, 0 < w σ) →
    (∀ σ τ, w σ * w τ ≤ w (σ ⊔ τ) * w (σ ⊓ τ)) →
    Monotone f → Monotone g →
    (∑ σ, w σ * f σ) * (∑ σ, w σ * g σ) ≤
      (∑ σ, w σ) * (∑ σ, w σ * f σ * g σ)
  | 0, w, f, g, _, _, _, _ => by
    have huniq : ∀ σ : Fin 0 → Bool, σ = Fin.elim0 := fun σ => by funext i; exact Fin.elim0 i
    have hsum : ∀ F : (Fin 0 → Bool) → ℝ, ∑ σ : Fin 0 → Bool, F σ = F Fin.elim0 := fun F => by
      rw [Fintype.sum_eq_single Fin.elim0 (fun σ hσ => absurd (huniq σ) hσ)]
    rw [hsum, hsum, hsum, hsum]
    exact le_of_eq (by ring)
  | n + 1, w, f, g, hw_pos, hw_fkg, hf_mono, hg_mono => by
    let w₀ : (Fin n → Bool) → ℝ := fun τ => w (consBool false τ)
    let w₁ : (Fin n → Bool) → ℝ := fun τ => w (consBool true τ)
    let f₀ : (Fin n → Bool) → ℝ := fun τ => f (consBool false τ)
    let f₁ : (Fin n → Bool) → ℝ := fun τ => f (consBool true τ)
    let g₀ : (Fin n → Bool) → ℝ := fun τ => g (consBool false τ)
    let g₁ : (Fin n → Bool) → ℝ := fun τ => g (consBool true τ)
    have hw₀_pos : ∀ τ, 0 < w₀ τ := fun τ => hw_pos _
    have hw₁_pos : ∀ τ, 0 < w₁ τ := fun τ => hw_pos _
    have hw₀_fkg : ∀ τ₁ τ₂, w₀ τ₁ * w₀ τ₂ ≤ w₀ (τ₁ ⊔ τ₂) * w₀ (τ₁ ⊓ τ₂) := fun τ₁ τ₂ => by
      simpa [w₀, consBool_sup, consBool_inf] using hw_fkg (consBool false τ₁) (consBool false τ₂)
    have hw₁_fkg : ∀ τ₁ τ₂, w₁ τ₁ * w₁ τ₂ ≤ w₁ (τ₁ ⊔ τ₂) * w₁ (τ₁ ⊓ τ₂) := fun τ₁ τ₂ => by
      simpa [w₁, consBool_sup, consBool_inf] using hw_fkg (consBool true τ₁) (consBool true τ₂)
    have hf₀_mono : Monotone f₀ := fun _ _ h => hf_mono (consBool_le_iff.mpr ⟨le_rfl, h⟩)
    have hf₁_mono : Monotone f₁ := fun _ _ h => hf_mono (consBool_le_iff.mpr ⟨le_rfl, h⟩)
    have hg₀_mono : Monotone g₀ := fun _ _ h => hg_mono (consBool_le_iff.mpr ⟨le_rfl, h⟩)
    have hg₁_mono : Monotone g₁ := fun _ _ h => hg_mono (consBool_le_iff.mpr ⟨le_rfl, h⟩)
    have hZ₀_pos : 0 < ∑ τ, w₀ τ :=
      Finset.sum_pos (fun τ _ => hw₀_pos τ) Finset.univ_nonempty
    have hZ₁_pos : 0 < ∑ τ, w₁ τ :=
      Finset.sum_pos (fun τ _ => hw₁_pos τ) Finset.univ_nonempty
    let r : (Fin n → Bool) → ℝ := fun τ => w₁ τ / w₀ τ
    have hr_mono : Monotone r := by
      intro τ₁ τ₂ hle
      dsimp only [r]
      rw [div_le_div_iff₀ (hw₀_pos τ₁) (hw₀_pos τ₂)]
      have hlat := hw_fkg (consBool true τ₁) (consBool false τ₂)
      rw [consBool_sup, consBool_inf] at hlat
      have hsup : τ₁ ⊔ τ₂ = τ₂ := sup_eq_right.mpr hle
      have hinf : τ₁ ⊓ τ₂ = τ₁ := inf_eq_left.mpr hle
      have hbt : (true ⊔ false : Bool) = true := rfl
      have hbf : (true ⊓ false : Bool) = false := rfl
      rw [hsup, hinf, hbt, hbf] at hlat
      exact hlat
    have hih₀ := sec4_fkg_bool_cube n w₀ f₀ g₀ hw₀_pos hw₀_fkg hf₀_mono hg₀_mono
    have hih₁ := sec4_fkg_bool_cube n w₁ f₁ g₁ hw₁_pos hw₁_fkg hf₁_mono hg₁_mono
    have hcond_mono : ∀ (u : (Fin (n + 1) → Bool) → ℝ), Monotone u →
        (∑ τ, w₀ τ * u (consBool false τ)) / (∑ τ, w₀ τ) ≤
        (∑ τ, w₁ τ * u (consBool true τ)) / (∑ τ, w₁ τ) := by
      intro u hu_mono
      let u₀ : (Fin n → Bool) → ℝ := fun τ => u (consBool false τ)
      have hu₀_mono : Monotone u₀ := fun _ _ h => hu_mono (consBool_le_iff.mpr ⟨le_rfl, h⟩)
      have hih_r := sec4_fkg_bool_cube n w₀ u₀ r hw₀_pos hw₀_fkg hu₀_mono hr_mono
      have hwr : ∀ τ, w₀ τ * r τ = w₁ τ := fun τ =>
        mul_div_cancel₀ (w₁ τ) (ne_of_gt (hw₀_pos τ))
      have hwur : ∀ τ, w₀ τ * u₀ τ * r τ = w₁ τ * u₀ τ := fun τ => by
        rw [mul_right_comm, hwr τ]
      simp_rw [hwr, hwur] at hih_r
      have hstep1 :
          (∑ τ, w₀ τ * u₀ τ) / (∑ τ, w₀ τ) ≤ (∑ τ, w₁ τ * u₀ τ) / (∑ τ, w₁ τ) := by
        rw [div_le_div_iff₀ hZ₀_pos hZ₁_pos]
        linarith only [hih_r]
      have hstep2 :
          (∑ τ, w₁ τ * u₀ τ) / (∑ τ, w₁ τ) ≤ (∑ τ, w₁ τ * u (consBool true τ)) / (∑ τ, w₁ τ) := by
        apply div_le_div_of_nonneg_right _ hZ₁_pos.le
        refine Finset.sum_le_sum fun τ _ => ?_
        exact mul_le_mul_of_nonneg_left
          (hu_mono (consBool_le_iff.mpr ⟨Bool.false_le true, le_rfl⟩)) (hw₁_pos τ).le
      exact le_trans hstep1 hstep2
    have hEf_le := hcond_mono f hf_mono
    have hEg_le := hcond_mono g hg_mono
    set Z₀ := ∑ τ, w₀ τ
    set Z₁ := ∑ τ, w₁ τ
    set Sf₀ := ∑ τ, w₀ τ * f₀ τ
    set Sf₁ := ∑ τ, w₁ τ * f₁ τ
    set Sg₀ := ∑ τ, w₀ τ * g₀ τ
    set Sg₁ := ∑ τ, w₁ τ * g₁ τ
    set Sfg₀ := ∑ τ, w₀ τ * f₀ τ * g₀ τ
    set Sfg₁ := ∑ τ, w₁ τ * f₁ τ * g₁ τ
    have hcheb : 0 ≤ Z₀ * Z₁ * ((Sf₁ / Z₁ - Sf₀ / Z₀) * (Sg₁ / Z₁ - Sg₀ / Z₀)) :=
      mul_nonneg (mul_nonneg hZ₀_pos.le hZ₁_pos.le)
        (mul_nonneg (sub_nonneg.mpr hEf_le) (sub_nonneg.mpr hEg_le))
    have hdiv0 : Sf₀ * Sg₀ / Z₀ ≤ Sfg₀ := (div_le_iff₀ hZ₀_pos).mpr (by linarith only [hih₀])
    have hdiv1 : Sf₁ * Sg₁ / Z₁ ≤ Sfg₁ := (div_le_iff₀ hZ₁_pos).mpr (by linarith only [hih₁])
    have hident :
        (Z₀ + Z₁) * (Sf₀ * Sg₀ / Z₀ + Sf₁ * Sg₁ / Z₁) - (Sf₀ + Sf₁) * (Sg₀ + Sg₁) =
        Z₀ * Z₁ * ((Sf₁ / Z₁ - Sf₀ / Z₀) * (Sg₁ / Z₁ - Sg₀ / Z₀)) := by
      field_simp [ne_of_gt hZ₀_pos, ne_of_gt hZ₁_pos]
      ring
    have hmain : (Sf₀ + Sf₁) * (Sg₀ + Sg₁) ≤ (Z₀ + Z₁) * (Sfg₀ + Sfg₁) := by
      have h1 : (Z₀ + Z₁) * (Sf₀ * Sg₀ / Z₀ + Sf₁ * Sg₁ / Z₁) ≤ (Z₀ + Z₁) * (Sfg₀ + Sfg₁) :=
        mul_le_mul_of_nonneg_left (add_le_add hdiv0 hdiv1) (add_nonneg hZ₀_pos.le hZ₁_pos.le)
      linarith only [hcheb, hident, h1]
    rw [sum_fin_succ_bool w, sum_fin_succ_bool (fun σ => w σ * f σ),
      sum_fin_succ_bool (fun σ => w σ * g σ), sum_fin_succ_bool (fun σ => w σ * f σ * g σ)]
    exact hmain

/-- Unconditional FKG positive association on `V → Bool` for any finite vertex set `V`. -/
theorem sec4_fkg_finite_bool {V : Type*} [Fintype V] [DecidableEq V] (w f g : (V → Bool) → ℝ)
    (hw_pos : ∀ σ, 0 < w σ)
    (hw_fkg : ∀ σ τ, w σ * w τ ≤ w (σ ⊔ τ) * w (σ ⊓ τ))
    (hf_mono : Monotone f) (hg_mono : Monotone g) :
    (∑ σ, w σ * f σ) * (∑ σ, w σ * g σ) ≤
      (∑ σ, w σ) * (∑ σ, w σ * f σ * g σ) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let pull : (Fin (Fintype.card V) → Bool) ≃ (V → Bool) :=
    { toFun := fun τ x => τ (e x)
      invFun := fun σ i => σ (e.symm i)
      left_inv := fun τ => by funext i; simp
      right_inv := fun σ => by funext x; simp }
  have hpull_mono : Monotone pull := fun _ _ h x => h (e x)
  have hpull_sup : ∀ τ₁ τ₂, pull (τ₁ ⊔ τ₂) = pull τ₁ ⊔ pull τ₂ := fun _ _ => rfl
  have hpull_inf : ∀ τ₁ τ₂, pull (τ₁ ⊓ τ₂) = pull τ₁ ⊓ pull τ₂ := fun _ _ => rfl
  have h := sec4_fkg_bool_cube (Fintype.card V) (w ∘ pull) (f ∘ pull) (g ∘ pull)
    (fun τ => hw_pos (pull τ))
    (fun τ₁ τ₂ => by
      dsimp only [Function.comp_apply]
      rw [hpull_sup, hpull_inf]
      exact hw_fkg (pull τ₁) (pull τ₂))
    (hf_mono.comp hpull_mono)
    (hg_mono.comp hpull_mono)
  have heq : ∀ F : (V → Bool) → ℝ, ∑ τ : Fin (Fintype.card V) → Bool, F (pull τ) = ∑ σ : V → Bool, F σ :=
    fun F => Fintype.sum_equiv pull (fun τ => F (pull τ)) F (fun _ => rfl)
  dsimp only [Function.comp_apply] at h
  rwa [heq w, heq (fun σ => w σ * f σ), heq (fun σ => w σ * g σ),
    heq (fun σ => w σ * f σ * g σ)] at h

/-! #### Part 2: Ferromagnetic Ising with Arbitrary Real External Field Satisfies FKG -/

/-- Boltzmann weight for a finite ferromagnetic Ising model with arbitrary real magnetic field `h`. -/
def isingFieldWeight {V E : Type*} [Fintype V] [Fintype E]
    (u v : E → V) (β : E → ℝ) (h : V → ℝ) (σ : V → Bool) : ℝ :=
  isingWeight u v β σ * Real.exp (∑ x : V, h x * spinVal (σ x))

theorem sec4_ising_external_field_fkg {V E : Type*} [Fintype V] [Fintype E]
    (u v : E → V) (β : E → ℝ) (hβ : ∀ e, 0 ≤ β e) (h : V → ℝ) :
    (∀ σ, 0 < isingFieldWeight u v β h σ) ∧
    (∀ σ τ, isingFieldWeight u v β h σ * isingFieldWeight u v β h τ ≤
      isingFieldWeight u v β h (σ ⊔ τ) * isingFieldWeight u v β h (σ ⊓ τ)) := by
  have hpos : ∀ σ, 0 < isingFieldWeight u v β h σ := fun σ => by
    unfold isingFieldWeight isingWeight
    exact mul_pos (Finset.prod_pos fun _ _ => Real.exp_pos _) (Real.exp_pos _)
  refine ⟨hpos, fun σ τ => ?_⟩
  have hspin_lin : ∀ a b : Bool, spinVal (a ⊔ b) + spinVal (a ⊓ b) = spinVal a + spinVal b := by
    intro a b; cases a <;> cases b <;> simp [spinVal]
  have hspin_quad : ∀ a₁ a₂ b₁ b₂ : Bool,
      spinVal a₁ * spinVal b₁ + spinVal a₂ * spinVal b₂ ≤
        spinVal (a₁ ⊔ a₂) * spinVal (b₁ ⊔ b₂) + spinVal (a₁ ⊓ a₂) * spinVal (b₁ ⊓ b₂) := by
    intro a₁ a₂ b₁ b₂
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> norm_num [spinVal]
  have hfield_eq :
      Real.exp (∑ x : V, h x * spinVal (σ x)) * Real.exp (∑ x : V, h x * spinVal (τ x)) =
      Real.exp (∑ x : V, h x * spinVal ((σ ⊔ τ) x)) *
        Real.exp (∑ x : V, h x * spinVal ((σ ⊓ τ) x)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hl := hspin_lin (σ x) (τ x)
    change h x * spinVal (σ x) + h x * spinVal (τ x) =
      h x * spinVal (σ x ⊔ τ x) + h x * spinVal (σ x ⊓ τ x)
    linarith [show h x * (spinVal (σ x ⊔ τ x) + spinVal (σ x ⊓ τ x)) =
      h x * (spinVal (σ x) + spinVal (τ x)) by rw [hl]]
  have hedge_le :
      isingWeight u v β σ * isingWeight u v β τ ≤
      isingWeight u v β (σ ⊔ τ) * isingWeight u v β (σ ⊓ τ) := by
    unfold isingWeight
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_sum,
      ← Real.exp_add, ← Real.exp_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Real.exp_le_exp.mpr
    refine Finset.sum_le_sum fun e _ => ?_
    have hq := hspin_quad (σ (u e)) (τ (u e)) (σ (v e)) (τ (v e))
    have hmul := mul_le_mul_of_nonneg_left hq (hβ e)
    change β e * (spinVal (σ (u e)) * spinVal (σ (v e))) +
        β e * (spinVal (τ (u e)) * spinVal (τ (v e))) ≤
      β e * (spinVal (σ (u e) ⊔ τ (u e)) * spinVal (σ (v e) ⊔ τ (v e))) +
        β e * (spinVal (σ (u e) ⊓ τ (u e)) * spinVal (σ (v e) ⊓ τ (v e)))
    linarith
  unfold isingFieldWeight
  calc
    isingWeight u v β σ * Real.exp (∑ x : V, h x * spinVal (σ x)) *
        (isingWeight u v β τ * Real.exp (∑ x : V, h x * spinVal (τ x)))
        = (isingWeight u v β σ * isingWeight u v β τ) *
          (Real.exp (∑ x : V, h x * spinVal (σ x)) * Real.exp (∑ x : V, h x * spinVal (τ x))) := by
        ring
    _ ≤ (isingWeight u v β (σ ⊔ τ) * isingWeight u v β (σ ⊓ τ)) *
          (Real.exp (∑ x : V, h x * spinVal ((σ ⊔ τ) x)) *
            Real.exp (∑ x : V, h x * spinVal ((σ ⊓ τ) x))) := by
        rw [hfield_eq]
        exact mul_le_mul_of_nonneg_right hedge_le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = isingWeight u v β (σ ⊔ τ) * Real.exp (∑ x : V, h x * spinVal ((σ ⊔ τ) x)) *
        (isingWeight u v β (σ ⊓ τ) * Real.exp (∑ x : V, h x * spinVal ((σ ⊓ τ) x))) := by ring

/-- Nonnegativity of two-spin covariance under any finite ferromagnetic Ising measure with
arbitrary real magnetic field `h : V → ℝ`. -/
theorem sec4_ising_external_field_cov_nonneg {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (u v : E → V) (β : E → ℝ) (hβ : ∀ e, 0 ≤ β e) (h : V → ℝ) (x y : V) :
    (∑ σ : V → Bool, isingFieldWeight u v β h σ * spinVal (σ x)) *
      (∑ σ : V → Bool, isingFieldWeight u v β h σ * spinVal (σ y)) ≤
    (∑ σ : V → Bool, isingFieldWeight u v β h σ) *
      (∑ σ : V → Bool, isingFieldWeight u v β h σ * spinVal (σ x) * spinVal (σ y)) := by
  have hfkg := sec4_ising_external_field_fkg u v β hβ h
  have hspin_mono : ∀ z : V, Monotone (fun σ : V → Bool => spinVal (σ z)) := fun z σ₁ σ₂ hle => by
    have hz : σ₁ z ≤ σ₂ z := hle z
    dsimp only
    cases h1 : σ₁ z <;> cases h2 : σ₂ z
    · simp [spinVal]
    · simp [spinVal]
    · rw [h1, h2] at hz; exact absurd (hz rfl) Bool.false_ne_true
    · simp [spinVal]
  exact sec4_fkg_finite_bool (isingFieldWeight u v β h)
    (fun σ => spinVal (σ x)) (fun σ => spinVal (σ y))
    hfkg.1 hfkg.2 (hspin_mono x) (hspin_mono y)

/-! #### Part 3: Auxiliary-Spin Bond Splitting & Finite-Box Reflection-Plane Monotonicity -/

/-- Auxiliary half-bond coupling `K(β) = (1/2) log(e^{2β} + √(e^{4β} - 1))` solving
`cosh(2 K(β)) = e^{2β}` for `β ≥ 0` (Lemma 4.1). -/
def auxBondCoupling (β : ℝ) : ℝ :=
  Real.log (Real.exp (2 * β) + Real.sqrt (Real.exp (2 * β) ^ 2 - 1)) / 2

theorem sec4_auxiliary_spin_bond_identity {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ auxBondCoupling β ∧
    ∀ s₁ s₂ : Bool,
      ∑ τ : Bool, Real.exp (auxBondCoupling β * (spinVal τ * spinVal s₁) +
          auxBondCoupling β * (spinVal τ * spinVal s₂)) =
        (2 * Real.exp β) * Real.exp (β * (spinVal s₁ * spinVal s₂)) := by
  set y := Real.exp (2 * β)
  have hy1 : 1 ≤ y := Real.one_le_exp (by linarith)
  have hrad_nn : 0 ≤ y ^ 2 - 1 := by nlinarith
  set z := y + Real.sqrt (y ^ 2 - 1)
  have hz1 : 1 ≤ z := by
    have := Real.sqrt_nonneg (y ^ 2 - 1)
    linarith
  have hz_pos : 0 < z := by linarith
  have hK_nn : 0 ≤ auxBondCoupling β :=
    div_nonneg (Real.log_nonneg hz1) (by norm_num)
  have hprod_one : z * (y - Real.sqrt (y ^ 2 - 1)) = 1 := by
    have hsq : Real.sqrt (y ^ 2 - 1) ^ 2 = y ^ 2 - 1 := Real.sq_sqrt hrad_nn
    dsimp only [z]
    nlinarith
  have hz_inv : z⁻¹ = y - Real.sqrt (y ^ 2 - 1) := by
    apply inv_eq_of_mul_eq_one_right hprod_one
  have hsum_z : z + z⁻¹ = 2 * y := by rw [hz_inv]; dsimp only [z]; ring
  have hexp2K : Real.exp (2 * auxBondCoupling β) = z := by
    unfold auxBondCoupling
    rw [show 2 * (Real.log z / 2) = Real.log z by ring, Real.exp_log hz_pos]
  have hexpNeg2K : Real.exp (-(2 * auxBondCoupling β)) = z⁻¹ := by
    rw [Real.exp_neg, hexp2K]
  refine ⟨hK_nn, fun s₁ s₂ => ?_⟩
  rw [Fintype.sum_bool]
  cases s₁ <;> cases s₂ <;> simp only [spinVal, ↓reduceIte, Bool.false_eq_true]
  · -- false, false
    have h1 : auxBondCoupling β * (1 * -1) + auxBondCoupling β * (1 * -1) = -(2 * auxBondCoupling β) := by ring
    have h2 : auxBondCoupling β * (-1 * -1) + auxBondCoupling β * (-1 * -1) = 2 * auxBondCoupling β := by ring
    rw [h1, h2, hexp2K, hexpNeg2K, add_comm, hsum_z]
    dsimp only [y]
    rw [show β * (-1 * -1) = β by ring, mul_assoc, ← Real.exp_add, show β + β = 2 * β by ring]
  · -- false, true
    have h1 : auxBondCoupling β * (1 * -1) + auxBondCoupling β * (1 * 1) = 0 := by ring
    have h2 : auxBondCoupling β * (-1 * -1) + auxBondCoupling β * (-1 * 1) = 0 := by ring
    rw [h1, h2, Real.exp_zero]
    rw [show β * (-1 * 1) = -β by ring, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    ring
  · -- true, false
    have h1 : auxBondCoupling β * (1 * 1) + auxBondCoupling β * (1 * -1) = 0 := by ring
    have h2 : auxBondCoupling β * (-1 * 1) + auxBondCoupling β * (-1 * -1) = 0 := by ring
    rw [h1, h2, Real.exp_zero]
    rw [show β * (1 * -1) = -β by ring, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    ring
  · -- true, true
    have h1 : auxBondCoupling β * (1 * 1) + auxBondCoupling β * (1 * 1) = 2 * auxBondCoupling β := by ring
    have h2 : auxBondCoupling β * (-1 * 1) + auxBondCoupling β * (-1 * 1) = -(2 * auxBondCoupling β) := by ring
    rw [h1, h2, hexp2K, hexpNeg2K, hsum_z]
    dsimp only [y]
    rw [show β * (1 * 1) = β by ring, mul_assoc, ← Real.exp_add, show β + β = 2 * β by ring]

/-- Boltzmann weight of a finite reflection-symmetric ferromagnetic Ising box `L ⊕ L` with
internal edges `(u_int, v_int, β_int)` on each half and crossing bonds `(w_cross, β_cross)`
connecting `Sum.inl (w_cross c)` to `Sum.inr (w_cross c)`. -/
private def sumBoolEquiv (L : Type*) : ((L ⊕ L) → Bool) ≃ (L → Bool) × (L → Bool) where
  toFun σ := (fun x => σ (Sum.inl x), fun x => σ (Sum.inr x))
  invFun p := Sum.elim p.1 p.2
  left_inv σ := by funext z; cases z <;> rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

/-- Unconditional finite-box reflection-plane monotonicity (Lemma 4.1):
on any reflection-symmetric ferromagnetic Ising box `L ⊕ L`, the across-plane correlation
`⟨σ_{inl x} σ_{inr y}⟩` is bounded above by the same-side correlation `⟨σ_{inl x} σ_{inl y}⟩`. -/
theorem sec4_reflection_plane_monotonicity {L E_int E_cross : Type*}
    [Fintype L] [DecidableEq L] [Fintype E_int] [Fintype E_cross] [DecidableEq E_cross]
    (u_int v_int : E_int → L) (β_int : E_int → ℝ) (hβ_int : ∀ e, 0 ≤ β_int e)
    (w_cross : E_cross → L) (β_cross : E_cross → ℝ) (hβ_cross : ∀ c, 0 ≤ β_cross c)
    (x y : L) :
    let W := reflectionBoxWeight u_int v_int β_int w_cross β_cross
    (∑ σ : (L ⊕ L) → Bool, W σ * spinVal (σ (Sum.inl x)) * spinVal (σ (Sum.inr y))) ≤
      (∑ σ : (L ⊕ L) → Bool, W σ * spinVal (σ (Sum.inl x)) * spinVal (σ (Sum.inl y))) ∧
    (∑ σ : (L ⊕ L) → Bool, W σ * spinVal (σ (Sum.inl x)) * spinVal (σ (Sum.inr y))) /
        (∑ σ : (L ⊕ L) → Bool, W σ) ≤
      (∑ σ : (L ⊕ L) → Bool, W σ * spinVal (σ (Sum.inl x)) * spinVal (σ (Sum.inl y))) /
        (∑ σ : (L ⊕ L) → Bool, W σ) := by
  intro W
  set C_aux : ℝ := ∏ c : E_cross, (2 * Real.exp (β_cross c))
  have hC_pos : 0 < C_aux := Finset.prod_pos fun c _ => by positivity
  let h_aux : (E_cross → Bool) → L → ℝ := fun τ z =>
    ∑ c : E_cross, if w_cross c = z then auxBondCoupling (β_cross c) * spinVal (τ c) else 0
  have haux_exp : ∀ (τ : E_cross → Bool) (σ_half : L → Bool),
      ∏ c : E_cross, Real.exp (auxBondCoupling (β_cross c) * (spinVal (τ c) * spinVal (σ_half (w_cross c)))) =
        Real.exp (∑ z : L, h_aux τ z * spinVal (σ_half z)) := by
    intro τ σ_half
    rw [← Real.exp_sum]
    congr 1
    have hsum_inner : ∀ z : L,
        h_aux τ z * spinVal (σ_half z) =
          ∑ c : E_cross, if w_cross c = z then
            auxBondCoupling (β_cross c) * (spinVal (τ c) * spinVal (σ_half (w_cross c))) else 0 := by
      intro z
      dsimp only [h_aux]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs with hcz
      · rw [hcz]; ring
      · simp
    simp_rw [hsum_inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (w_cross c)]
    simp
  have hW_expand : ∀ σ_L σ_R : L → Bool,
      C_aux * W (Sum.elim σ_L σ_R) =
        ∑ τ : E_cross → Bool,
          isingFieldWeight u_int v_int β_int (h_aux τ) σ_L *
            isingFieldWeight u_int v_int β_int (h_aux τ) σ_R := by
    intro σ_L σ_R
    have hcross_prod :
        C_aux * ∏ c : E_cross, Real.exp (β_cross c * (spinVal (σ_L (w_cross c)) * spinVal (σ_R (w_cross c)))) =
        ∑ τ : E_cross → Bool,
          (∏ c : E_cross, Real.exp (auxBondCoupling (β_cross c) * (spinVal (τ c) * spinVal (σ_L (w_cross c))))) *
          (∏ c : E_cross, Real.exp (auxBondCoupling (β_cross c) * (spinVal (τ c) * spinVal (σ_R (w_cross c))))) := by
      dsimp only [C_aux]
      rw [← Finset.prod_mul_distrib]
      have hterm : ∀ c : E_cross,
          (2 * Real.exp (β_cross c)) *
            Real.exp (β_cross c * (spinVal (σ_L (w_cross c)) * spinVal (σ_R (w_cross c)))) =
          ∑ b : Bool,
            Real.exp (auxBondCoupling (β_cross c) * (spinVal b * spinVal (σ_L (w_cross c)))) *
            Real.exp (auxBondCoupling (β_cross c) * (spinVal b * spinVal (σ_R (w_cross c)))) := by
        intro c
        rw [← (sec4_auxiliary_spin_bond_identity (hβ_cross c)).2
          (σ_L (w_cross c)) (σ_R (w_cross c))]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Real.exp_add]
      simp_rw [hterm]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.prod_mul_distrib]
    have hW_eval : W (Sum.elim σ_L σ_R) =
        isingWeight u_int v_int β_int σ_L * isingWeight u_int v_int β_int σ_R *
          ∏ c : E_cross, Real.exp (β_cross c * (spinVal (σ_L (w_cross c)) * spinVal (σ_R (w_cross c)))) := by
      rfl
    rw [hW_eval]
    calc
      C_aux * (isingWeight u_int v_int β_int σ_L * isingWeight u_int v_int β_int σ_R *
          ∏ c : E_cross, Real.exp (β_cross c * (spinVal (σ_L (w_cross c)) * spinVal (σ_R (w_cross c)))))
          = isingWeight u_int v_int β_int σ_L * isingWeight u_int v_int β_int σ_R *
            (C_aux * ∏ c : E_cross, Real.exp (β_cross c * (spinVal (σ_L (w_cross c)) * spinVal (σ_R (w_cross c))))) := by
        ring
      _ = isingWeight u_int v_int β_int σ_L * isingWeight u_int v_int β_int σ_R *
            ∑ τ : E_cross → Bool,
              (∏ c : E_cross, Real.exp (auxBondCoupling (β_cross c) * (spinVal (τ c) * spinVal (σ_L (w_cross c))))) *
              (∏ c : E_cross, Real.exp (auxBondCoupling (β_cross c) * (spinVal (τ c) * spinVal (σ_R (w_cross c))))) := by
        rw [hcross_prod]
      _ = ∑ τ : E_cross → Bool,
            isingFieldWeight u_int v_int β_int (h_aux τ) σ_L *
              isingFieldWeight u_int v_int β_int (h_aux τ) σ_R := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [haux_exp τ σ_L, haux_exp τ σ_R]
        unfold isingFieldWeight
        ring
  have hscaled_le :
      C_aux * (∑ σ : (L ⊕ L) → Bool, W σ * spinVal (σ (Sum.inl x)) * spinVal (σ (Sum.inr y))) ≤
      C_aux * (∑ σ : (L ⊕ L) → Bool, W σ * spinVal (σ (Sum.inl x)) * spinVal (σ (Sum.inl y))) := by
    have hlhs :
        C_aux * (∑ σ : (L ⊕ L) → Bool, W σ * spinVal (σ (Sum.inl x)) * spinVal (σ (Sum.inr y))) =
        ∑ τ : E_cross → Bool,
          (∑ σ_L : L → Bool, isingFieldWeight u_int v_int β_int (h_aux τ) σ_L * spinVal (σ_L x)) *
          (∑ σ_R : L → Bool, isingFieldWeight u_int v_int β_int (h_aux τ) σ_R * spinVal (σ_R y)) := by
      rw [Fintype.sum_equiv (sumBoolEquiv L) _
          (fun p => W (Sum.elim p.1 p.2) * spinVal (p.1 x) * spinVal (p.2 y))
          (fun σ => by
            simp only [sumBoolEquiv, Equiv.coe_fn_mk]
            have hσ : Sum.elim (fun z => σ (Sum.inl z)) (fun z => σ (Sum.inr z)) = σ := by
              funext z; cases z <;> rfl
            rw [hσ]),
        Fintype.sum_prod_type, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      have hrew : ∀ σ_L σ_R : L → Bool,
          C_aux * (W (Sum.elim σ_L σ_R) * spinVal (σ_L x) * spinVal (σ_R y)) =
          ∑ τ : E_cross → Bool,
            (isingFieldWeight u_int v_int β_int (h_aux τ) σ_L * spinVal (σ_L x)) *
            (isingFieldWeight u_int v_int β_int (h_aux τ) σ_R * spinVal (σ_R y)) := by
        intro σ_L σ_R
        calc
          C_aux * (W (Sum.elim σ_L σ_R) * spinVal (σ_L x) * spinVal (σ_R y))
              = (C_aux * W (Sum.elim σ_L σ_R)) * (spinVal (σ_L x) * spinVal (σ_R y)) := by ring
          _ = (∑ τ : E_cross → Bool, isingFieldWeight u_int v_int β_int (h_aux τ) σ_L *
                isingFieldWeight u_int v_int β_int (h_aux τ) σ_R) *
                (spinVal (σ_L x) * spinVal (σ_R y)) := by rw [hW_expand]
          _ = _ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun τ _ => by ring
      simp_rw [hrew]
      trans (∑ τ : E_cross → Bool, ∑ σ_L : L → Bool, ∑ σ_R : L → Bool,
          (isingFieldWeight u_int v_int β_int (h_aux τ) σ_L * spinVal (σ_L x)) *
          (isingFieldWeight u_int v_int β_int (h_aux τ) σ_R * spinVal (σ_R y)))
      · trans (∑ σ_L : L → Bool, ∑ τ : E_cross → Bool, ∑ σ_R : L → Bool,
            (isingFieldWeight u_int v_int β_int (h_aux τ) σ_L * spinVal (σ_L x)) *
            (isingFieldWeight u_int v_int β_int (h_aux τ) σ_R * spinVal (σ_R y)))
        · exact Finset.sum_congr rfl fun σ_L _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun τ _ => ?_
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
    have hrhs :
        C_aux * (∑ σ : (L ⊕ L) → Bool, W σ * spinVal (σ (Sum.inl x)) * spinVal (σ (Sum.inl y))) =
        ∑ τ : E_cross → Bool,
          (∑ σ_R : L → Bool, isingFieldWeight u_int v_int β_int (h_aux τ) σ_R) *
          (∑ σ_L : L → Bool, isingFieldWeight u_int v_int β_int (h_aux τ) σ_L *
            spinVal (σ_L x) * spinVal (σ_L y)) := by
      rw [Fintype.sum_equiv (sumBoolEquiv L) _
          (fun p => W (Sum.elim p.1 p.2) * spinVal (p.1 x) * spinVal (p.1 y))
          (fun σ => by
            simp only [sumBoolEquiv, Equiv.coe_fn_mk]
            have hσ : Sum.elim (fun z => σ (Sum.inl z)) (fun z => σ (Sum.inr z)) = σ := by
              funext z; cases z <;> rfl
            rw [hσ]),
        Fintype.sum_prod_type, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      have hrew : ∀ σ_L σ_R : L → Bool,
          C_aux * (W (Sum.elim σ_L σ_R) * spinVal (σ_L x) * spinVal (σ_L y)) =
          ∑ τ : E_cross → Bool,
            isingFieldWeight u_int v_int β_int (h_aux τ) σ_R *
            (isingFieldWeight u_int v_int β_int (h_aux τ) σ_L * spinVal (σ_L x) * spinVal (σ_L y)) := by
        intro σ_L σ_R
        calc
          C_aux * (W (Sum.elim σ_L σ_R) * spinVal (σ_L x) * spinVal (σ_L y))
              = (C_aux * W (Sum.elim σ_L σ_R)) * (spinVal (σ_L x) * spinVal (σ_L y)) := by ring
          _ = (∑ τ : E_cross → Bool, isingFieldWeight u_int v_int β_int (h_aux τ) σ_L *
                isingFieldWeight u_int v_int β_int (h_aux τ) σ_R) *
                (spinVal (σ_L x) * spinVal (σ_L y)) := by rw [hW_expand]
          _ = _ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun τ _ => by ring
      simp_rw [hrew]
      trans (∑ τ : E_cross → Bool, ∑ σ_L : L → Bool, ∑ σ_R : L → Bool,
          isingFieldWeight u_int v_int β_int (h_aux τ) σ_R *
          (isingFieldWeight u_int v_int β_int (h_aux τ) σ_L * spinVal (σ_L x) * spinVal (σ_L y)))
      · trans (∑ σ_L : L → Bool, ∑ τ : E_cross → Bool, ∑ σ_R : L → Bool,
            isingFieldWeight u_int v_int β_int (h_aux τ) σ_R *
            (isingFieldWeight u_int v_int β_int (h_aux τ) σ_L * spinVal (σ_L x) * spinVal (σ_L y)))
        · exact Finset.sum_congr rfl fun σ_L _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun τ _ => ?_
        simp_rw [← Finset.sum_mul]
    rw [hlhs, hrhs]
    refine Finset.sum_le_sum fun τ _ => ?_
    exact sec4_ising_external_field_cov_nonneg u_int v_int β_int hβ_int (h_aux τ) x y
  have hnum_le :
      (∑ σ : (L ⊕ L) → Bool, W σ * spinVal (σ (Sum.inl x)) * spinVal (σ (Sum.inr y))) ≤
      (∑ σ : (L ⊕ L) → Bool, W σ * spinVal (σ (Sum.inl x)) * spinVal (σ (Sum.inl y))) :=
    le_of_mul_le_mul_left hscaled_le hC_pos
  have hZ_pos : 0 < ∑ σ : (L ⊕ L) → Bool, W σ := by
    refine Finset.sum_pos (fun σ _ => ?_) Finset.univ_nonempty
    unfold W reflectionBoxWeight isingWeight
    exact mul_pos (mul_pos (Finset.prod_pos fun _ _ => Real.exp_pos _)
      (Finset.prod_pos fun _ _ => Real.exp_pos _))
      (Finset.prod_pos fun _ _ => Real.exp_pos _)
  exact ⟨hnum_le, div_le_div_of_nonneg_right hnum_le hZ_pos.le⟩

/-! #### Part 4: Octant Box-Squeeze, `p_+ < 3/2` Local `L²` Majorant, and Strong Local `L²` Convergence -/

/-- Coordinatewise nonincreasing symmetry in absolute coordinates (`|u_i| ≤ |v_i|` for `i = 1,2,3`
implies `F v ≤ F u`, Lemma 4.1). -/
def CoordNonincreasing (F : Vec3 → ℝ) : Prop :=
  ∀ u v : Vec3, |u.1| ≤ |v.1| → |u.2.1| ≤ |v.2.1| → |u.2.2| ≤ |v.2.2| → F v ≤ F u

/-- Small 1D interval of length `δ` on the inner (closer to `0`) side of `a ≠ 0`. -/
def innerIcc (a δ : ℝ) : Set ℝ := if 0 < a then Icc (a - δ) a else Icc a (a + δ)

/-- Small 1D interval of length `δ` on the outer (farther from `0`) side of `a ≠ 0`. -/
def outerIcc (a δ : ℝ) : Set ℝ := if 0 < a then Icc a (a + δ) else Icc (a - δ) a

/-- Inner 3D comparison box `Q_in(u, δ)` (every point is closer to `0` in each coordinate). -/
def innerBox (u : Vec3) (δ : ℝ) : Set Vec3 :=
  innerIcc u.1 δ ×ˢ (innerIcc u.2.1 δ ×ˢ innerIcc u.2.2 δ)

/-- Outer 3D comparison box `Q_out(u, δ)` (every point is farther from `0` in each coordinate). -/
def outerBox (u : Vec3) (δ : ℝ) : Set Vec3 :=
  outerIcc u.1 δ ×ˢ (outerIcc u.2.1 δ ×ˢ outerIcc u.2.2 δ)

private lemma innerIcc_abs_le {a δ t : ℝ} (ha : a ≠ 0) (hδa : δ < |a|) (ht : t ∈ innerIcc a δ) :
    |t| ≤ |a| := by
  unfold innerIcc at ht
  by_cases hpos : 0 < a
  · rw [ite_eq_left_iff.mpr (fun h => absurd hpos h)] at ht
    rw [abs_of_pos hpos] at hδa ⊢
    rw [abs_of_nonneg (by linarith [ht.1])]
    exact ht.2
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hpos)] at ht
    have hneg : a < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha
    rw [abs_of_neg hneg] at hδa ⊢
    rw [abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.1]

private lemma outerIcc_abs_ge {a δ t : ℝ} (ha : a ≠ 0) (ht : t ∈ outerIcc a δ) :
    |a| ≤ |t| := by
  unfold outerIcc at ht
  by_cases hpos : 0 < a
  · rw [ite_eq_left_iff.mpr (fun h => absurd hpos h)] at ht
    rw [abs_of_pos hpos, abs_of_pos (by linarith [ht.1])]
    exact ht.1
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hpos)] at ht
    have hneg : a < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha
    rw [abs_of_neg hneg, abs_of_neg (by linarith [ht.2])]
    linarith [ht.2]

private lemma volume_innerIcc (a δ : ℝ) :
    volume (innerIcc a δ) = ENNReal.ofReal δ := by
  unfold innerIcc
  split_ifs <;> simp [Real.volume_Icc]

private lemma volume_outerIcc (a δ : ℝ) :
    volume (outerIcc a δ) = ENNReal.ofReal δ := by
  unfold outerIcc
  split_ifs <;> simp [Real.volume_Icc]

private lemma measurableSet_innerIcc (a δ : ℝ) : MeasurableSet (innerIcc a δ) := by
  unfold innerIcc; split_ifs <;> exact measurableSet_Icc

private lemma measurableSet_outerIcc (a δ : ℝ) : MeasurableSet (outerIcc a δ) := by
  unfold outerIcc; split_ifs <;> exact measurableSet_Icc

private lemma volume_innerBox (u : Vec3) {δ : ℝ} (hδ : 0 < δ) :
    volume (innerBox u δ) = ENNReal.ofReal (δ ^ 3) := by
  unfold innerBox
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    volume_innerIcc, volume_innerIcc, volume_innerIcc,
    ← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_mul hδ.le]
  congr 1; ring

private lemma volume_outerBox (u : Vec3) {δ : ℝ} (hδ : 0 < δ) :
    volume (outerBox u δ) = ENNReal.ofReal (δ ^ 3) := by
  unfold outerBox
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    volume_outerIcc, volume_outerIcc, volume_outerIcc,
    ← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_mul hδ.le]
  congr 1; ring

/-- Octant box-squeeze inequality for coordinate-nonincreasing kernels (Lemma 4.1):
at any point `u` in an open octant and `0 < δ < min |u₁| (min |u₂| |u₃|)`,
`δ⁻³ ∫_{Q_out} F ≤ F u ≤ δ⁻³ ∫_{Q_in} F`. -/
theorem sec4_octant_box_squeeze {F : Vec3 → ℝ} (hF_mono : CoordNonincreasing F)
    {u : Vec3} (hu1 : u.1 ≠ 0) (hu2 : u.2.1 ≠ 0) (hu3 : u.2.2 ≠ 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < |u.1|) (hδ2 : δ < |u.2.1|) (hδ3 : δ < |u.2.2|)
    (hF_in : IntegrableOn F (innerBox u δ) volume)
    (hF_out : IntegrableOn F (outerBox u δ) volume) :
    δ⁻¹ ^ 3 * (∫ v in outerBox u δ, F v) ≤ F u ∧
      F u ≤ δ⁻¹ ^ 3 * (∫ v in innerBox u δ, F v) := by
  have hm_in : MeasurableSet (innerBox u δ) :=
    (measurableSet_innerIcc _ _).prod ((measurableSet_innerIcc _ _).prod (measurableSet_innerIcc _ _))
  have hm_out : MeasurableSet (outerBox u δ) :=
    (measurableSet_outerIcc _ _).prod ((measurableSet_outerIcc _ _).prod (measurableSet_outerIcc _ _))
  have hvol_in : volume (innerBox u δ) = ENNReal.ofReal (δ ^ 3) := volume_innerBox u hδ0
  have hvol_out : volume (outerBox u δ) = ENNReal.ofReal (δ ^ 3) := volume_outerBox u hδ0
  have hconst_in : IntegrableOn (fun _ : Vec3 => F u) (innerBox u δ) volume :=
    integrableOn_const (by rw [hvol_in]; exact ENNReal.ofReal_lt_top.ne)
  have hconst_out : IntegrableOn (fun _ : Vec3 => F u) (outerBox u δ) volume :=
    integrableOn_const (by rw [hvol_out]; exact ENNReal.ofReal_lt_top.ne)
  have hle_out : ∫ v in outerBox u δ, F v ≤ δ ^ 3 * F u := by
    have h1 := setIntegral_mono_on hF_out hconst_out hm_out fun v hv =>
      hF_mono u v (outerIcc_abs_ge hu1 hv.1) (outerIcc_abs_ge hu2 hv.2.1) (outerIcc_abs_ge hu3 hv.2.2)
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_out,
      ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  have hle_in : δ ^ 3 * F u ≤ ∫ v in innerBox u δ, F v := by
    have h1 := setIntegral_mono_on hconst_in hF_in hm_in fun v hv =>
      hF_mono v u (innerIcc_abs_le hu1 hδ1 hv.1) (innerIcc_abs_le hu2 hδ2 hv.2.1)
        (innerIcc_abs_le hu3 hδ3 hv.2.2)
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_in,
      ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  have hinv_eq : δ⁻¹ ^ 3 * δ ^ 3 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hδ0), one_pow]
  constructor
  · calc
      δ⁻¹ ^ 3 * (∫ v in outerBox u δ, F v) ≤ δ⁻¹ ^ 3 * (δ ^ 3 * F u) :=
        mul_le_mul_of_nonneg_left hle_out (by positivity)
      _ = (δ⁻¹ ^ 3 * δ ^ 3) * F u := by ring
      _ = F u := by rw [hinv_eq, one_mul]
  · calc
      F u = (δ⁻¹ ^ 3 * δ ^ 3) * F u := by rw [hinv_eq, one_mul]
      _ = δ⁻¹ ^ 3 * (δ ^ 3 * F u) := by ring
      _ ≤ δ⁻¹ ^ 3 * (∫ v in innerBox u δ, F v) :=
        mul_le_mul_of_nonneg_left hle_in (by positivity)

/-- Pointwise convergence at every open-octant box-differentiation point from convergence of
box averages for coordinate-nonincreasing kernels (Lemma 4.1). -/
theorem sec4_octant_squeeze_tendsto (G_n : ℕ → Vec3 → ℝ) (G : Vec3 → ℝ)
    (hmono : ∀ n, CoordNonincreasing (G_n n))
    {u : Vec3} (hu1 : u.1 ≠ 0) (hu2 : u.2.1 ≠ 0) (hu3 : u.2.2 ≠ 0)
    (hint_in : ∀ n δ, 0 < δ → δ < |u.1| → δ < |u.2.1| → δ < |u.2.2| →
      IntegrableOn (G_n n) (innerBox u δ) volume)
    (hint_out : ∀ n δ, 0 < δ → δ < |u.1| → δ < |u.2.1| → δ < |u.2.2| →
      IntegrableOn (G_n n) (outerBox u δ) volume)
    (havg_in : ∀ δ, 0 < δ → δ < |u.1| → δ < |u.2.1| → δ < |u.2.2| →
      Tendsto (fun n => ∫ v in innerBox u δ, G_n n v) atTop (nhds (∫ v in innerBox u δ, G v)))
    (havg_out : ∀ δ, 0 < δ → δ < |u.1| → δ < |u.2.1| → δ < |u.2.2| →
      Tendsto (fun n => ∫ v in outerBox u δ, G_n n v) atTop (nhds (∫ v in outerBox u δ, G v)))
    (hleb_in : Tendsto (fun δ => δ⁻¹ ^ 3 * ∫ v in innerBox u δ, G v)
      (nhdsWithin 0 (Ioi 0)) (nhds (G u)))
    (hleb_out : Tendsto (fun δ => δ⁻¹ ^ 3 * ∫ v in outerBox u δ, G v)
      (nhdsWithin 0 (Ioi 0)) (nhds (G u))) :
    Tendsto (fun n => G_n n u) atTop (nhds (G u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  have h1 := Metric.tendsto_nhdsWithin_nhds.mp hleb_in (ε / 2) hε2
  have h2 := Metric.tendsto_nhdsWithin_nhds.mp hleb_out (ε / 2) hε2
  rcases h1 with ⟨δ_in, hδ_in_pos, hδ_in⟩
  rcases h2 with ⟨δ_out, hδ_out_pos, hδ_out⟩
  have hm1 : 0 < |u.1| := abs_pos.mpr hu1
  have hm2 : 0 < |u.2.1| := abs_pos.mpr hu2
  have hm3 : 0 < |u.2.2| := abs_pos.mpr hu3
  set δ := min (min (min δ_in δ_out) (min |u.1| (min |u.2.1| |u.2.2|))) 1 / 2
  have hδ_pos : 0 < δ := by
    have hmin_pos : 0 < min (min (min δ_in δ_out) (min |u.1| (min |u.2.1| |u.2.2|))) 1 :=
      lt_min (lt_min (lt_min hδ_in_pos hδ_out_pos) (lt_min hm1 (lt_min hm2 hm3))) zero_lt_one
    dsimp only [δ]; linarith
  have hδ_lt_in : δ < δ_in := by
    have hle : min (min (min δ_in δ_out) (min |u.1| (min |u.2.1| |u.2.2|))) 1 ≤ δ_in :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    dsimp only [δ]; linarith
  have hδ_lt_out : δ < δ_out := by
    have hle : min (min (min δ_in δ_out) (min |u.1| (min |u.2.1| |u.2.2|))) 1 ≤ δ_out :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    dsimp only [δ]; linarith
  have hδ_lt1 : δ < |u.1| := by
    have hle : min (min (min δ_in δ_out) (min |u.1| (min |u.2.1| |u.2.2|))) 1 ≤ |u.1| :=
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    dsimp only [δ]; linarith
  have hδ_lt2 : δ < |u.2.1| := by
    have hle : min (min (min δ_in δ_out) (min |u.1| (min |u.2.1| |u.2.2|))) 1 ≤ |u.2.1| :=
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    dsimp only [δ]; linarith
  have hδ_lt3 : δ < |u.2.2| := by
    have hle : min (min (min δ_in δ_out) (min |u.1| (min |u.2.1| |u.2.2|))) 1 ≤ |u.2.2| :=
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    dsimp only [δ]; linarith
  have hG_in : |(δ⁻¹ ^ 3 * ∫ v in innerBox u δ, G v) - G u| < ε / 2 := by
    have hdist := hδ_in (show δ ∈ Ioi (0 : ℝ) from hδ_pos)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt_in)
    rwa [Real.dist_eq] at hdist
  have hG_out : |(δ⁻¹ ^ 3 * ∫ v in outerBox u δ, G v) - G u| < ε / 2 := by
    have hdist := hδ_out (show δ ∈ Ioi (0 : ℝ) from hδ_pos)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt_out)
    rwa [Real.dist_eq] at hdist
  have hlim_in : Tendsto (fun n => δ⁻¹ ^ 3 * ∫ v in innerBox u δ, G_n n v) atTop
      (nhds (δ⁻¹ ^ 3 * ∫ v in innerBox u δ, G v)) :=
    (havg_in δ hδ_pos hδ_lt1 hδ_lt2 hδ_lt3).const_mul (δ⁻¹ ^ 3)
  have hlim_out : Tendsto (fun n => δ⁻¹ ^ 3 * ∫ v in outerBox u δ, G_n n v) atTop
      (nhds (δ⁻¹ ^ 3 * ∫ v in outerBox u δ, G v)) :=
    (havg_out δ hδ_pos hδ_lt1 hδ_lt2 hδ_lt3).const_mul (δ⁻¹ ^ 3)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim_in (ε / 2) hε2
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim_out (ε / 2) hε2
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hsq := sec4_octant_box_squeeze (hmono n) hu1 hu2 hu3 hδ_pos hδ_lt1 hδ_lt2 hδ_lt3
    (hint_in n δ hδ_pos hδ_lt1 hδ_lt2 hδ_lt3) (hint_out n δ hδ_pos hδ_lt1 hδ_lt2 hδ_lt3)
  have hn1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have hn2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq] at hn1 hn2 ⊢
  rw [abs_lt] at hG_in hG_out hn1 hn2 ⊢
  constructor <;> linarith

/-- The union of the three coordinate planes (octant boundaries) has 3D Lebesgue measure zero. -/
theorem sec4_octant_boundary_measure_zero :
    volume { u : Vec3 | u.1 = 0 ∨ u.2.1 = 0 ∨ u.2.2 = 0 } = 0 := by
  have hsub : { u : Vec3 | u.1 = 0 ∨ u.2.1 = 0 ∨ u.2.2 = 0 } =
      (({(0 : ℝ)} ×ˢ (Set.univ : Set (ℝ × ℝ))) ∪
        ((Set.univ : Set ℝ) ×ˢ ({(0 : ℝ)} ×ˢ (Set.univ : Set ℝ)))) ∪
        ((Set.univ : Set ℝ) ×ˢ ((Set.univ : Set ℝ) ×ˢ {(0 : ℝ)})) := by
    ext ⟨a, b, c⟩; simp [or_assoc]
  rw [hsub]
  have h1 : volume ({(0 : ℝ)} ×ˢ (Set.univ : Set (ℝ × ℝ))) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have h2 : volume ((Set.univ : Set ℝ) ×ˢ ({(0 : ℝ)} ×ˢ (Set.univ : Set ℝ))) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_singleton, zero_mul, mul_zero]
  have h3 : volume ((Set.univ : Set ℝ) ×ˢ ((Set.univ : Set ℝ) ×ˢ {(0 : ℝ)})) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_singleton, mul_zero, mul_zero]
  have hu12 : volume (({(0 : ℝ)} ×ˢ (Set.univ : Set (ℝ × ℝ))) ∪
      ((Set.univ : Set ℝ) ×ˢ ({(0 : ℝ)} ×ˢ (Set.univ : Set ℝ)))) = 0 :=
    le_antisymm (le_trans (measure_union_le _ _) (by rw [h1, h2, add_zero])) bot_le
  exact le_antisymm (le_trans (measure_union_le _ _) (by rw [hu12, h3, add_zero])) bot_le

/-- Local `L¹` integrability of `|u|^{-2p}` (equivalently local `L²` integrability of the
3D power-law majorant `|u|^{-p}`) on `cube3 R` for every `0 ≤ p < 3 / 2` (Lemma 4.1). -/
theorem sec4_integrableOn_norm3_rpow_cube3 {p R : ℝ} (hp0 : 0 ≤ p) (hp : p < 3 / 2) (hR : 0 < R) :
    IntegrableOn (fun u : Vec3 => (norm3 u) ^ (-2 * p)) (cube3 R) volume := by
  set q := 2 * p / 3
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have h1d_pos : IntegrableOn (fun x : ℝ => |x| ^ (-q)) (Icc 0 R) volume := by
    have hint := intervalIntegral.intervalIntegrable_rpow' (r := -q) (by linarith) (a := (0 : ℝ)) (b := R)
    have hIoc : IntegrableOn (fun x : ℝ => x ^ (-q)) (Ioc 0 R) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hint
    have hIoc_abs : IntegrableOn (fun x : ℝ => |x| ^ (-q)) (Ioc 0 R) volume :=
      hIoc.congr_fun (fun x hx => by rw [abs_of_pos hx.1]) measurableSet_Ioc
    exact hIoc_abs.congr_set_ae Ioc_ae_eq_Icc.symm
  have h1d_neg : IntegrableOn (fun x : ℝ => |x| ^ (-q)) (Icc (-R) 0) volume := by
    have hcomp := h1d_pos.comp_neg
    have hset : -Icc (0 : ℝ) R = Icc (-R) 0 := by ext x; simp
    rw [hset] at hcomp
    exact hcomp.congr_fun (fun x _ => by simp [abs_neg]) measurableSet_Icc
  have h1d : IntegrableOn (fun x : ℝ => |x| ^ (-q)) (Icc (-R) R) volume := by
    have hunion : Icc (-R) 0 ∪ Icc 0 R = Icc (-R) R :=
      Icc_union_Icc_eq_Icc (by linarith) hR.le
    rw [← hunion]
    exact h1d_neg.union h1d_pos
  have h3d : IntegrableOn (fun u : Vec3 => |u.1| ^ (-q) * (|u.2.1| ^ (-q) * |u.2.2| ^ (-q)))
      (cube3 R) volume := by
    unfold cube3 IntegrableOn
    have h2d : Integrable (fun v : ℝ × ℝ => |v.1| ^ (-q) * |v.2| ^ (-q))
        (volume.restrict (Icc (-R) R ×ˢ Icc (-R) R)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact h1d.mul_prod h1d
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact h1d.mul_prod h2d
  have hmeas : AEStronglyMeasurable (fun u : Vec3 => (norm3 u) ^ (-2 * p))
      (volume.restrict (cube3 R)) := by
    have hcont_norm : Continuous (fun u : Vec3 => norm3 u) := by
      unfold norm3 normSq3 dot3; fun_prop
    exact (hcont_norm.measurable.pow_const (-2 * p)).aestronglyMeasurable
  have hae_open : ∀ᵐ u : Vec3 ∂(volume.restrict (cube3 R)), u.1 ≠ 0 ∧ u.2.1 ≠ 0 ∧ u.2.2 ≠ 0 := by
    have hnull : volume.restrict (cube3 R) { u : Vec3 | u.1 = 0 ∨ u.2.1 = 0 ∨ u.2.2 = 0 } = 0 :=
      le_antisymm (le_trans (Measure.restrict_le_self _)
        (le_of_eq sec4_octant_boundary_measure_zero)) bot_le
    have hcompl := ae_iff.mpr (by
      have hset : { u : Vec3 | ¬ (u.1 ≠ 0 ∧ u.2.1 ≠ 0 ∧ u.2.2 ≠ 0) } =
          { u : Vec3 | u.1 = 0 ∨ u.2.1 = 0 ∨ u.2.2 = 0 } := by
        ext u; simp only [Set.mem_ofPred_eq]; tauto
      rw [hset]; exact hnull)
    exact hcompl
  refine h3d.mono' hmeas ?_
  filter_upwards [hae_open] with u ⟨hu1, hu2, hu3⟩
  have hnorm_nn : 0 ≤ norm3 u := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnorm_nn _)]
  have hle1 : |u.1| ≤ norm3 u := by
    unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hle2 : |u.2.1| ≤ norm3 u := by
    unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hle3 : |u.2.2| ≤ norm3 u := by
    unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hprod_pos : 0 < |u.1| * (|u.2.1| * |u.2.2|) :=
    mul_pos (abs_pos.mpr hu1) (mul_pos (abs_pos.mpr hu2) (abs_pos.mpr hu3))
  have hprod_le : |u.1| * (|u.2.1| * |u.2.2|) ≤ (norm3 u) ^ 3 := by
    have h23 := mul_le_mul hle2 hle3 (abs_nonneg _) hnorm_nn
    have h123 := mul_le_mul hle1 h23 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hnorm_nn
    linarith [show norm3 u * (norm3 u * norm3 u) = (norm3 u) ^ 3 by ring]
  have hrpow := Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le (show -q ≤ 0 by linarith)
  have hlhs : ((norm3 u) ^ 3) ^ (-q) = (norm3 u) ^ (-2 * p) := by
    rw [← Real.rpow_natCast (norm3 u) 3, ← Real.rpow_mul hnorm_nn]
    congr 1; dsimp only [q]; push_cast; ring
  have hrhs : (|u.1| * (|u.2.1| * |u.2.2|)) ^ (-q) =
      |u.1| ^ (-q) * (|u.2.1| ^ (-q) * |u.2.2| ^ (-q)) := by
    rw [Real.mul_rpow (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rwa [hlhs, hrhs] at hrpow

/-- Strong local `L²` convergence of `G_n → G` and strong local `L¹` convergence of `G_n² → G²`
on `cube3 R` via Lebesgue Dominated Convergence from octant box-squeeze pointwise convergence
and the `p_+ < 3/2` power majorant (Lemma 4.1). -/
theorem sec4_monotone_local_L2_and_sq_L1_convergence
    (G_n : ℕ → Vec3 → ℝ) (G : Vec3 → ℝ) {C p R : ℝ}
    (_hC : 0 ≤ C) (hp0 : 0 ≤ p) (hp : p < 3 / 2) (hR : 0 < R)
    (hGn_meas : ∀ n, AEStronglyMeasurable (G_n n) (volume.restrict (cube3 R)))
    (hG_meas : AEStronglyMeasurable G (volume.restrict (cube3 R)))
    (hGn_bound : ∀ n, ∀ᵐ u ∂(volume.restrict (cube3 R)), |G_n n u| ≤ C * (norm3 u) ^ (-p))
    (hG_bound : ∀ᵐ u ∂(volume.restrict (cube3 R)), |G u| ≤ C * (norm3 u) ^ (-p))
    (hae_tendsto : ∀ᵐ u ∂(volume.restrict (cube3 R)), Tendsto (fun n => G_n n u) atTop (nhds (G u))) :
    Tendsto (fun n => ∫ u in cube3 R, (G_n n u - G u) ^ 2) atTop (nhds 0) ∧
    Tendsto (fun n => ∫ u in cube3 R, |(G_n n u) ^ 2 - (G u) ^ 2|) atTop (nhds 0) := by
  have hpow_int : IntegrableOn (fun u : Vec3 => (norm3 u) ^ (-2 * p)) (cube3 R) volume :=
    sec4_integrableOn_norm3_rpow_cube3 hp0 hp hR
  have hsq_rpow : ∀ u : Vec3, ((norm3 u) ^ (-p)) ^ 2 = (norm3 u) ^ (-2 * p) := fun u => by
    have hnn : 0 ≤ norm3 u := Real.sqrt_nonneg _
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
    congr 1; push_cast; ring
  constructor
  · have hbound_int : Integrable (fun u : Vec3 => (4 * C ^ 2) * (norm3 u) ^ (-2 * p))
        (volume.restrict (cube3 R)) := hpow_int.const_mul (4 * C ^ 2)
    have hlim := tendsto_integral_of_dominated_convergence
      (F := fun n u => (G_n n u - G u) ^ 2)
      (f := fun _ => (0 : ℝ))
      (fun u : Vec3 => (4 * C ^ 2) * (norm3 u) ^ (-2 * p))
      (fun n => ((hGn_meas n).sub hG_meas).pow 2)
      hbound_int
      (fun n => by
        filter_upwards [hGn_bound n, hG_bound] with u h1 h2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : |G_n n u - G u| ≤ 2 * C * (norm3 u) ^ (-p) := by
          have := abs_sub (G_n n u) (G u); linarith
        calc
          (G_n n u - G u) ^ 2 = |G_n n u - G u| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * C * (norm3 u) ^ (-p)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htri 2
          _ = (4 * C ^ 2) * ((norm3 u) ^ (-p)) ^ 2 := by ring
          _ = (4 * C ^ 2) * (norm3 u) ^ (-2 * p) := by rw [hsq_rpow])
      (by
        filter_upwards [hae_tendsto] with u hu
        have hsub : Tendsto (fun n => (G_n n u - G u) ^ 2) atTop (nhds ((G u - G u) ^ 2)) :=
          (hu.sub (tendsto_const_nhds (x := G u))).pow 2
        simpa [sub_self] using hsub)
    simpa [integral_zero] using hlim
  · have hbound_int : Integrable (fun u : Vec3 => (2 * C ^ 2) * (norm3 u) ^ (-2 * p))
        (volume.restrict (cube3 R)) := hpow_int.const_mul (2 * C ^ 2)
    have hlim := tendsto_integral_of_dominated_convergence
      (F := fun n u => |(G_n n u) ^ 2 - (G u) ^ 2|)
      (f := fun _ => (0 : ℝ))
      (fun u : Vec3 => (2 * C ^ 2) * (norm3 u) ^ (-2 * p))
      (fun n => continuous_abs.comp_aestronglyMeasurable (((hGn_meas n).pow 2).sub (hG_meas.pow 2)))
      hbound_int
      (fun n => by
        filter_upwards [hGn_bound n, hG_bound] with u h1 h2
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        have hsq1 : (G_n n u) ^ 2 ≤ C ^ 2 * (norm3 u) ^ (-2 * p) := by
          rw [← sq_abs (G_n n u), ← hsq_rpow]
          calc |G_n n u| ^ 2 ≤ (C * (norm3 u) ^ (-p)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = C ^ 2 * ((norm3 u) ^ (-p)) ^ 2 := by ring
        have hsq2 : (G u) ^ 2 ≤ C ^ 2 * (norm3 u) ^ (-2 * p) := by
          rw [← sq_abs (G u), ← hsq_rpow]
          calc |G u| ^ 2 ≤ (C * (norm3 u) ^ (-p)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
            _ = C ^ 2 * ((norm3 u) ^ (-p)) ^ 2 := by ring
        have htri := abs_sub ((G_n n u) ^ 2) ((G u) ^ 2)
        rw [abs_of_nonneg (sq_nonneg (G_n n u)), abs_of_nonneg (sq_nonneg (G u))] at htri
        linarith)
      (by
        filter_upwards [hae_tendsto] with u hu
        have hsub : Tendsto (fun n => |(G_n n u) ^ 2 - (G u) ^ 2|) atTop (nhds |(G u) ^ 2 - (G u) ^ 2|) :=
          ((hu.pow 2).sub (tendsto_const_nhds (x := (G u) ^ 2))).abs
        simpa [sub_self] using hsub)
    simpa [integral_zero] using hlim

end

end IsingNontrivialScattering.Proofs
