-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec2OddSpectrum
import IsingNontrivialScattering.Proofs.Sec2OriginalAxisFlipTrace
import IsingNontrivialScattering.Proofs.Sec3PairCoordsChange
import IsingNontrivialScattering.Proofs.Sec3SourceDecay
import IsingNontrivialScattering.Proofs.Sec4FourCurrent
import IsingNontrivialScattering.Proofs.Sec5FixedDisk
import IsingNontrivialScattering.Proofs.Sec6ComplexBoost
import IsingNontrivialScattering.Proofs.Sec6DoubleIntegral
import IsingNontrivialScattering.Proofs.Sec6KernelIntegral
import IsingNontrivialScattering.Proofs.Sec6LSZFromFixedDisk
import IsingNontrivialScattering.Proofs.Sec6Oscillatory
import IsingNontrivialScattering.Proofs.Sec6Scattering
import IsingNontrivialScattering.Proofs.Sec6SlitAndSubthreshold
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators ContDiff Classical
open Filter Topology MeasureTheory Set

/-! ### Non-Vacuity Witnesses: `OddSpectrumSystem`, `FixedDiskSystem`
and `LSZDoubleSystem` -/

/-! #### 1. `OddSpectrumSystem`: vacuum + two-particle masses in `[2, ∞)` + three-particle masses in `[3, ∞)`, no one-particle part, + high-temperature 3D torus witness -/

private lemma spinVal_mul_le_one (a b : Bool) : spinVal a * spinVal b ≤ 1 ∧ -1 ≤ spinVal a * spinVal b := by
  cases a <;> cases b <;> norm_num [spinVal]

private lemma torusIsingZ_high_temp_bounds (nx ny nz : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (hnz : 1 ≤ nz)
    (β : ℝ) (hβ : 0 < β) :
    ((2 : ℝ) ^ (nx * ny) * Real.exp (-(3 * (nx * ny : ℝ) * β))) ^ nz ≤ torusIsingZ nx ny nz false β ∧
    torusIsingZ nx ny nz false β ≤ ((2 : ℝ) ^ (nx * ny) * Real.exp (3 * (nx * ny : ℝ) * β)) ^ nz := by
  unfold torusIsingZ
  simp only [hnx, hny, hnz, and_self, ↓reduceDIte, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul]
  have hcard : (Fintype.card ((Fin nx × Fin ny × Fin nz) → Bool) : ℝ) = ((2 : ℝ) ^ (nx * ny)) ^ nz := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [← pow_mul, mul_assoc]
  have hprod_bounds : ∀ (f : Fin nx → Fin ny → Fin nz → Bool) (g : Fin nx → Fin ny → Fin nz → Bool),
      Real.exp (-((nx * ny * nz : ℝ) * β)) ≤
        (∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz, Real.exp (β * (spinVal (f a b c) * spinVal (g a b c)))) ∧
      (∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz, Real.exp (β * (spinVal (f a b c) * spinVal (g a b c)))) ≤
        Real.exp ((nx * ny * nz : ℝ) * β) := by
    intro f g
    have hlow : ∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz, Real.exp (-β) ≤
        ∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz, Real.exp (β * (spinVal (f a b c) * spinVal (g a b c))) := by
      simp_rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        Finset.sum_le_sum fun c _ => by nlinarith [(spinVal_mul_le_one (f a b c) (g a b c)).2])
    have hhi : ∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz, Real.exp (β * (spinVal (f a b c) * spinVal (g a b c))) ≤
        ∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz, Real.exp β := by
      simp_rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        Finset.sum_le_sum fun c _ => by nlinarith [(spinVal_mul_le_one (f a b c) (g a b c)).1])
    have hconst : ∀ r : ℝ,
        (∏ _a : Fin nx, ∏ _b : Fin ny, ∏ _c : Fin nz, Real.exp r) = Real.exp ((nx * ny * nz : ℝ) * r) := by
      intro r
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      congr 1; ring
    rw [hconst (-β)] at hlow
    rw [hconst β] at hhi
    exact ⟨by simpa [mul_neg] using hlow, hhi⟩
  have hterm_low : ∀ σ : (Fin nx × Fin ny × Fin nz) → Bool,
      Real.exp (-(3 * (nx * ny : ℝ) * β)) ^ nz ≤
        (∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz,
          Real.exp (β * (spinVal (σ (a, b, c)) * spinVal (σ (⟨(a.1 + 1) % nx, Nat.mod_lt _ (by omega)⟩, b, c))))) *
        (∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz,
          Real.exp (β * (spinVal (σ (a, b, c)) * spinVal (σ (a, ⟨(b.1 + 1) % ny, Nat.mod_lt _ (by omega)⟩, c))))) *
        (∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz,
          Real.exp (β * (spinVal (σ (a, b, c)) * spinVal (σ (a, b, ⟨(c.1 + 1) % nz, Nat.mod_lt _ (by omega)⟩))))) := by
    intro σ
    have hb1 := (hprod_bounds (fun a b c => σ (a, b, c)) (fun a b c => σ (⟨(a.1 + 1) % nx, Nat.mod_lt _ (by omega)⟩, b, c))).1
    have hb2 := (hprod_bounds (fun a b c => σ (a, b, c)) (fun a b c => σ (a, ⟨(b.1 + 1) % ny, Nat.mod_lt _ (by omega)⟩, c))).1
    have hb3 := (hprod_bounds (fun a b c => σ (a, b, c)) (fun a b c => σ (a, b, ⟨(c.1 + 1) % nz, Nat.mod_lt _ (by omega)⟩))).1
    have hmul := mul_le_mul (mul_le_mul hb1 hb2 (Real.exp_pos _).le (by positivity)) hb3
      (Real.exp_pos _).le (by positivity)
    rw [← Real.exp_nat_mul]
    calc Real.exp ((nz : ℝ) * -(3 * (nx * ny : ℝ) * β))
        = Real.exp (-((nx * ny * nz : ℝ) * β)) * Real.exp (-((nx * ny * nz : ℝ) * β)) *
            Real.exp (-((nx * ny * nz : ℝ) * β)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := hmul
  have hterm_hi : ∀ σ : (Fin nx × Fin ny × Fin nz) → Bool,
      (∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz,
        Real.exp (β * (spinVal (σ (a, b, c)) * spinVal (σ (⟨(a.1 + 1) % nx, Nat.mod_lt _ (by omega)⟩, b, c))))) *
      (∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz,
        Real.exp (β * (spinVal (σ (a, b, c)) * spinVal (σ (a, ⟨(b.1 + 1) % ny, Nat.mod_lt _ (by omega)⟩, c))))) *
      (∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz,
        Real.exp (β * (spinVal (σ (a, b, c)) * spinVal (σ (a, b, ⟨(c.1 + 1) % nz, Nat.mod_lt _ (by omega)⟩))))) ≤
      Real.exp (3 * (nx * ny : ℝ) * β) ^ nz := by
    intro σ
    have hb1 := (hprod_bounds (fun a b c => σ (a, b, c)) (fun a b c => σ (⟨(a.1 + 1) % nx, Nat.mod_lt _ (by omega)⟩, b, c))).2
    have hb2 := (hprod_bounds (fun a b c => σ (a, b, c)) (fun a b c => σ (a, ⟨(b.1 + 1) % ny, Nat.mod_lt _ (by omega)⟩, c))).2
    have hb3 := (hprod_bounds (fun a b c => σ (a, b, c)) (fun a b c => σ (a, b, ⟨(c.1 + 1) % nz, Nat.mod_lt _ (by omega)⟩))).2
    have hmul := mul_le_mul (mul_le_mul hb1 hb2 (by positivity) (Real.exp_pos _).le) hb3
      (by positivity) (by positivity)
    rw [← Real.exp_nat_mul]
    calc _ ≤ Real.exp ((nx * ny * nz : ℝ) * β) * Real.exp ((nx * ny * nz : ℝ) * β) *
            Real.exp ((nx * ny * nz : ℝ) * β) := hmul
      _ = Real.exp ((nz : ℝ) * (3 * (nx * ny : ℝ) * β)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  constructor
  · calc ((2 : ℝ) ^ (nx * ny) * Real.exp (-(3 * (nx * ny : ℝ) * β))) ^ nz
        = ((2 : ℝ) ^ (nx * ny)) ^ nz * Real.exp (-(3 * (nx * ny : ℝ) * β)) ^ nz := mul_pow _ _ _
      _ = ∑ _σ : (Fin nx × Fin ny × Fin nz) → Bool, Real.exp (-(3 * (nx * ny : ℝ) * β)) ^ nz := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ ≤ _ := Finset.sum_le_sum fun σ _ => hterm_low σ
  · calc _ ≤ ∑ _σ : (Fin nx × Fin ny × Fin nz) → Bool, Real.exp (3 * (nx * ny : ℝ) * β) ^ nz :=
          Finset.sum_le_sum fun σ _ => hterm_hi σ
      _ = ((2 : ℝ) ^ (nx * ny)) ^ nz * Real.exp (3 * (nx * ny : ℝ) * β) ^ nz := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ = ((2 : ℝ) ^ (nx * ny) * Real.exp (3 * (nx * ny : ℝ) * β)) ^ nz := (mul_pow _ _ _).symm

private lemma torusIsingZ_high_temp_traceR0_le
    (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (β : ℝ) (hβ : 0 < β)
    (lam_top : ℝ) (κ : Type) [Fintype κ] [DecidableEq κ] (energy : κ → ℝ) (i₀ : κ)
    (hlam : 0 < lam_top) (hi₀ : energy i₀ = 0) (hen : ∀ i, 0 ≤ energy i)
    (hZ0 : ∀ s : ℕ, 1 ≤ s → torusIsingZ nx ny s false β = lam_top ^ s * traceR0 energy s) :
    ∑ i ∈ Finset.univ.erase i₀, Real.exp (-energy i) ≤ Real.exp (6 * (nx * ny : ℝ) * β) - 1 := by
  set a : ℝ := (2 : ℝ) ^ (nx * ny) * Real.exp (-(3 * (nx * ny : ℝ) * β))
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ lam_top := by
    by_contra hgt
    push Not at hgt
    have hq : 1 < a / lam_top := (one_lt_div hlam).mpr hgt
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hq) ((Fintype.card κ : ℝ) + 1))
    set s := max N 1
    have hs : 1 ≤ s := le_max_right N 1
    have hlow := (torusIsingZ_high_temp_bounds nx ny s hnx hny hs β hβ).1
    have htr_le : traceR0 energy s ≤ (Fintype.card κ : ℝ) := by
      unfold traceR0
      calc ∑ i : κ, Real.exp (-(s : ℝ) * energy i)
          ≤ ∑ _i : κ, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg s)) (hen i))
        _ = (Fintype.card κ : ℝ) := by simp
    have hle_s : a ^ s ≤ (Fintype.card κ : ℝ) * lam_top ^ s := by
      have h1 := hZ0 s hs
      have hpow_pos : 0 < lam_top ^ s := pow_pos hlam s
      nlinarith
    have hpow : (Fintype.card κ : ℝ) + 1 ≤ (a / lam_top) ^ s := hN s (le_max_left N 1)
    rw [div_pow, le_div_iff₀ (pow_pos hlam s)] at hpow
    have hpow_pos : 0 < lam_top ^ s := pow_pos hlam s
    nlinarith
  have h1 := hZ0 1 le_rfl
  have hhi := (torusIsingZ_high_temp_bounds nx ny 1 hnx hny le_rfl β hβ).2
  simp only [pow_one] at h1 hhi
  have htr1 : traceR0 energy 1 ≤ Real.exp (6 * (nx * ny : ℝ) * β) := by
    have hdiv : lam_top * traceR0 energy 1 ≤ (2 : ℝ) ^ (nx * ny) * Real.exp (3 * (nx * ny : ℝ) * β) := by linarith
    have hprod : (2 : ℝ) ^ (nx * ny) * Real.exp (3 * (nx * ny : ℝ) * β) =
        a * Real.exp (6 * (nx * ny : ℝ) * β) := by
      dsimp only [a]
      rw [mul_assoc ((2 : ℝ) ^ (nx * ny)), ← Real.exp_add]
      congr 2; ring
    have h2 : a * Real.exp (6 * (nx * ny : ℝ) * β) ≤ lam_top * Real.exp (6 * (nx * ny : ℝ) * β) :=
      mul_le_mul_of_nonneg_right ha_le (Real.exp_pos _).le
    nlinarith
  have hsplit : traceR0 energy 1 = 1 + ∑ i ∈ Finset.univ.erase i₀, Real.exp (-energy i) := by
    unfold traceR0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp [hi₀]
  linarith

private lemma sum_pow_le_pow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (k : ℕ) (hk : 1 ≤ k) : ∑ i ∈ s, (f i) ^ k ≤ (∑ i ∈ s, f i) ^ k := by
  have hS : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  calc ∑ i ∈ s, (f i) ^ (m + 1)
      = ∑ i ∈ s, f i * (f i) ^ m := Finset.sum_congr rfl fun i _ => pow_succ' _ _
    _ ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) ^ m := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hf i hi) (Finset.single_le_sum hf hi) m) (hf i hi)
    _ = (∑ i ∈ s, f i) * (∑ j ∈ s, f j) ^ m := (Finset.sum_mul _ _ _).symm
    _ = (∑ i ∈ s, f i) ^ (m + 1) := (pow_succ' _ _).symm

private noncomputable def witnessBeta (R : ℝ) : ℝ :=
  1 / (600 * ((max 1 (Nat.floor R) : ℕ) : ℝ) ^ 4)

private lemma witnessBeta_pos (R : ℝ) : 0 < witnessBeta R := by
  unfold witnessBeta
  have h1 : (1 : ℝ) ≤ (max 1 (Nat.floor R) : ℕ) := by exact_mod_cast le_max_left 1 (Nat.floor R)
  positivity

private lemma exp_small_bound (x : ℝ) (hx : x ≤ 1 / 100) :
    Real.exp x - 1 ≤ Real.exp (-2) := by
  have he1 : Real.exp x ≤ 1 / (1 - x) := by
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    rw [Real.exp_neg] at h1
    have hpos : 0 < 1 - x := by linarith
    rw [le_div_iff₀ hpos]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
    rwa [mul_inv_cancel₀ (Real.exp_pos x).ne'] at hmul
  have h100 : 1 / (1 - x) - 1 ≤ 1 / 50 := by
    have hpos : 0 < 1 - x := by linarith
    rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    nlinarith
  have he2 : (1 / 50 : ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, ← one_div]
    have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [Real.exp_neg] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 2 : ℝ)).le
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
      linarith
    have h2 : Real.exp 2 ≤ 16 := by
      have hpow : Real.exp 2 = (Real.exp (1 / 2 : ℝ)) ^ 4 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [hpow]
      calc (Real.exp (1 / 2 : ℝ)) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le hhalf 4
        _ = 16 := by norm_num
    exact one_div_le_one_div_of_le (Real.exp_pos 2) (by linarith)
  linarith

private abbrev WitnessL2Two : Type := Lp ℝ 2 (volume : Measure (Vec2 × Vec2))
private abbrev WitnessL2Three : Type := Lp ℝ 2 (volume : Measure (Vec2 × Vec2 × Vec2))
private abbrev WitnessFockH : Type := WithLp 2 (ℝ × WithLp 2 (WitnessL2Two × WitnessL2Three))

private noncomputable def witnessMkH (a : ℝ) (u : WitnessL2Two) (w : WitnessL2Three) : WitnessFockH :=
  WithLp.toLp 2 (a, WithLp.toLp 2 (u, w))

private noncomputable def witnessFlipJ (v : WitnessFockH) : WitnessFockH :=
  witnessMkH v.ofLp.1 v.ofLp.2.ofLp.1 (-v.ofLp.2.ofLp.2)

private noncomputable def witnessMassWeight (v : WitnessFockH) (I : Set ℝ) : ℝ :=
  (if 0 ∈ I then v.ofLp.1 ^ 2 else 0) +
  (∫ p in { p : Vec2 × Vec2 | twoParticleInvMass 1 p.1 p.2 ∈ I }, (v.ofLp.2.ofLp.1 p) ^ 2) +
  (∫ p in { p : Vec2 × Vec2 × Vec2 | threeParticleInvMass 1 p.1 p.2.1 p.2.2 ∈ I }, (v.ofLp.2.ofLp.2 p) ^ 2)

private lemma witnessFock_cont_memLp {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f : X → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) : MemLp f 2 μ :=
  hf.memLp_of_hasCompactSupport hfc

private noncomputable def witnessToL2Two (f : Vec2 × Vec2 → ℝ) : WitnessL2Two :=
  if h : MemLp f 2 (volume : Measure (Vec2 × Vec2)) then h.toLp f else 0

private noncomputable def witnessToL2Three (g : Vec2 × Vec2 × Vec2 → ℝ) : WitnessL2Three :=
  if h : MemLp g 2 (volume : Measure (Vec2 × Vec2 × Vec2)) then h.toLp g else 0

private noncomputable def witnessUnitBox2 : Set (Vec2 × Vec2) :=
  (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1)

private noncomputable def witnessUnitBox3 : Set (Vec2 × Vec2 × Vec2) :=
  (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ×ˢ ((Set.Icc 0 1 ×ˢ Set.Icc 0 1) ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1))

private lemma witnessUnitBox2_meas : MeasurableSet witnessUnitBox2 :=
  (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc)

private lemma witnessUnitBox3_meas : MeasurableSet witnessUnitBox3 :=
  (measurableSet_Icc.prod measurableSet_Icc).prod
    ((measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc))

private lemma witnessUnitBox2_vol : (volume : Measure (Vec2 × Vec2)) witnessUnitBox2 = 1 := by
  have h1 : (volume : Measure Vec2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
  rw [witnessUnitBox2, Measure.volume_eq_prod, Measure.prod_prod, h1, mul_one]

private lemma witnessUnitBox3_vol : (volume : Measure (Vec2 × Vec2 × Vec2)) witnessUnitBox3 = 1 := by
  have h1 : (volume : Measure Vec2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
  have h2 : (volume : Measure (Vec2 × Vec2))
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, h1, mul_one]
  rw [witnessUnitBox3, Measure.volume_eq_prod, Measure.prod_prod, h1, h2, mul_one]

private lemma witnessF0_memLp : MemLp (witnessUnitBox2.indicator (fun _ => (1 : ℝ))) 2 volume :=
  memLp_indicator_const 2 witnessUnitBox2_meas.nullMeasurableSet (1 : ℝ)
    (Or.inr (by rw [witnessUnitBox2_vol]; exact ENNReal.one_ne_top))

private lemma witnessG0_memLp : MemLp (witnessUnitBox3.indicator (fun _ => (1 : ℝ))) 2 volume :=
  memLp_indicator_const 2 witnessUnitBox3_meas.nullMeasurableSet (1 : ℝ)
    (Or.inr (by rw [witnessUnitBox3_vol]; exact ENNReal.one_ne_top))

private noncomputable def witnessF0 : WitnessL2Two := witnessF0_memLp.toLp _

private noncomputable def witnessG0 : WitnessL2Three := witnessG0_memLp.toLp _

private lemma witnessF0_inner_self : inner ℝ witnessF0 witnessF0 = 1 := by
  rw [L2.inner_def]
  have hcongr : (fun p => inner ℝ (witnessF0 p) (witnessF0 p)) =ᵐ[volume]
      witnessUnitBox2.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [witnessF0_memLp.coeFn_toLp] with p hp
    change witnessF0_memLp.toLp _ p * witnessF0_memLp.toLp _ p = _
    rw [hp]
    by_cases h : p ∈ witnessUnitBox2 <;> simp [h]
  rw [integral_congr_ae hcongr, integral_indicator witnessUnitBox2_meas, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real_def, witnessUnitBox2_vol, ENNReal.toReal_one]

private lemma witnessG0_inner_self : inner ℝ witnessG0 witnessG0 = 1 := by
  rw [L2.inner_def]
  have hcongr : (fun p => inner ℝ (witnessG0 p) (witnessG0 p)) =ᵐ[volume]
      witnessUnitBox3.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [witnessG0_memLp.coeFn_toLp] with p hp
    change witnessG0_memLp.toLp _ p * witnessG0_memLp.toLp _ p = _
    rw [hp]
    by_cases h : p ∈ witnessUnitBox3 <;> simp [h]
  rw [integral_congr_ae hcongr, integral_indicator witnessUnitBox3_meas, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real_def, witnessUnitBox3_vol, ENNReal.toReal_one]

private lemma witnessF0_norm_sq : ‖witnessF0‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq]; exact witnessF0_inner_self

private lemma witnessG0_norm_sq : ‖witnessG0‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq]; exact witnessG0_inner_self

private lemma witnessFlipJ_eq_self_iff (v : WitnessFockH) :
    witnessFlipJ v = v ↔ v.ofLp.2.ofLp.2 = 0 := by
  constructor
  · intro h
    have h2 : -v.ofLp.2.ofLp.2 = v.ofLp.2.ofLp.2 := congrArg (fun x : WitnessFockH => x.ofLp.2.ofLp.2) h
    have hadd : (2 : ℝ) • v.ofLp.2.ofLp.2 = 0 := by
      rw [two_smul]; calc v.ofLp.2.ofLp.2 + v.ofLp.2.ofLp.2 = -v.ofLp.2.ofLp.2 + v.ofLp.2.ofLp.2 := by rw [h2]
        _ = 0 := neg_add_cancel _
    exact (smul_eq_zero.mp hadd).resolve_left two_ne_zero
  · intro h
    apply WithLp.ofLp_injective 2
    ext1
    · rfl
    · apply WithLp.ofLp_injective 2
      ext1
      · rfl
      · change -v.ofLp.2.ofLp.2 = v.ofLp.2.ofLp.2
        rw [h, neg_zero]

private lemma witnessFlipJ_eq_neg_iff (v : WitnessFockH) :
    witnessFlipJ v = -v ↔ v.ofLp.1 = 0 ∧ v.ofLp.2.ofLp.1 = 0 := by
  constructor
  · intro h
    have h1 : v.ofLp.1 = -v.ofLp.1 := congrArg (fun x : WitnessFockH => x.ofLp.1) h
    have h2 : v.ofLp.2.ofLp.1 = -v.ofLp.2.ofLp.1 := congrArg (fun x : WitnessFockH => x.ofLp.2.ofLp.1) h
    refine ⟨by linarith, ?_⟩
    have hadd : (2 : ℝ) • v.ofLp.2.ofLp.1 = 0 := by
      rw [two_smul]; calc v.ofLp.2.ofLp.1 + v.ofLp.2.ofLp.1 = -v.ofLp.2.ofLp.1 + v.ofLp.2.ofLp.1 := by rw [← h2]
        _ = 0 := neg_add_cancel _
    exact (smul_eq_zero.mp hadd).resolve_left two_ne_zero
  · rintro ⟨h1, h2⟩
    apply WithLp.ofLp_injective 2
    ext1
    · change v.ofLp.1 = -v.ofLp.1; rw [h1, neg_zero]
    · apply WithLp.ofLp_injective 2
      ext1
      · change v.ofLp.2.ofLp.1 = -v.ofLp.2.ofLp.1; rw [h2, neg_zero]
      · rfl

private lemma witness_evenSector_subset (μ : ℝ)
    (hμ : μ ∈ evenSectorSpec witnessFlipJ (witnessMkH 1 0 0) witnessMassWeight) : 2 ≤ μ := by
  by_contra hlt
  have hlt2 : μ < 2 := not_le.mp hlt
  obtain ⟨v, hJv, hvac, hpos⟩ := hμ (2 - μ) (by linarith)
  have hv3 : v.ofLp.2.ofLp.2 = 0 := (witnessFlipJ_eq_self_iff v).mp hJv
  have hv1 : v.ofLp.1 = 0 := by
    have hin : inner ℝ v (witnessMkH 1 0 0) = v.ofLp.1 := by
      simp [witnessMkH, WithLp.prod_inner_apply]
    linarith
  have hempty : { p : Vec2 × Vec2 | twoParticleInvMass 1 p.1 p.2 ∈ Set.Ioo (μ - (2 - μ)) (μ + (2 - μ)) } = ∅ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
    intro _; linarith [(sec2_multiparticle_kinematics 1 zero_lt_one).1 p.1 p.2]
  have hz3 : (∫ p in { p : Vec2 × Vec2 × Vec2 |
      threeParticleInvMass 1 p.1 p.2.1 p.2.2 ∈ Set.Ioo (μ - (2 - μ)) (μ + (2 - μ)) },
      (v.ofLp.2.ofLp.2 p) ^ 2) = 0 := by
    rw [hv3]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Vec2 × Vec2 × Vec2))] with p hp _
    rw [sq_eq_zero_iff]; exact hp
  dsimp only [witnessMassWeight] at hpos
  rw [hv1, hempty, setIntegral_empty, hz3] at hpos
  simp at hpos

private lemma witness_oddSector_subset (μ : ℝ)
    (hμ : μ ∈ oddSectorSpec witnessFlipJ witnessMassWeight) : 3 ≤ μ := by
  by_contra hlt
  have hlt3 : μ < 3 := not_le.mp hlt
  obtain ⟨v, hJv, hpos⟩ := hμ (3 - μ) (by linarith)
  obtain ⟨hv1, hv2⟩ := (witnessFlipJ_eq_neg_iff v).mp hJv
  have hempty : { p : Vec2 × Vec2 × Vec2 |
      threeParticleInvMass 1 p.1 p.2.1 p.2.2 ∈ Set.Ioo (μ - (3 - μ)) (μ + (3 - μ)) } = ∅ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
    intro _; linarith [(sec2_multiparticle_kinematics 1 zero_lt_one).2.2.1 p.1 p.2.1 p.2.2]
  have hz2 : (∫ p in { p : Vec2 × Vec2 |
      twoParticleInvMass 1 p.1 p.2 ∈ Set.Ioo (μ - (3 - μ)) (μ + (3 - μ)) },
      (v.ofLp.2.ofLp.1 p) ^ 2) = 0 := by
    rw [hv2]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Vec2 × Vec2))] with p hp _
    rw [sq_eq_zero_iff]; exact hp
  dsimp only [witnessMassWeight] at hpos
  rw [hv1, hz2, hempty, setIntegral_empty] at hpos
  simp at hpos

private lemma witnessFlipJ_add (x y : WitnessFockH) :
    witnessFlipJ (x + y) = witnessFlipJ x + witnessFlipJ y := by
  apply WithLp.ofLp_injective 2
  ext1
  · rfl
  · apply WithLp.ofLp_injective 2
    ext1
    · rfl
    · change -(x.ofLp.2.ofLp.2 + y.ofLp.2.ofLp.2) = -x.ofLp.2.ofLp.2 + -y.ofLp.2.ofLp.2
      rw [neg_add]

private lemma witnessFlipJ_smul (r : ℝ) (x : WitnessFockH) :
    witnessFlipJ (r • x) = r • witnessFlipJ x := by
  apply WithLp.ofLp_injective 2
  ext1
  · rfl
  · apply WithLp.ofLp_injective 2
    ext1
    · rfl
    · change -(r • x.ofLp.2.ofLp.2) = r • (-x.ofLp.2.ofLp.2)
      rw [smul_neg]

private lemma witnessFlipJ_continuous : Continuous witnessFlipJ := by
  let L : WitnessFockH →ₗ[ℝ] WitnessFockH :=
    { toFun := witnessFlipJ, map_add' := witnessFlipJ_add, map_smul' := witnessFlipJ_smul }
  have hbd : ∀ x : WitnessFockH, ‖L x‖ ≤ 1 * ‖x‖ := fun x => by
    rw [one_mul]
    have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      change inner ℝ (witnessFlipJ x) (witnessFlipJ x) = inner ℝ x x
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      change inner ℝ x.ofLp.1 x.ofLp.1 +
          inner ℝ (WithLp.toLp 2 (x.ofLp.2.ofLp.1, -x.ofLp.2.ofLp.2))
            (WithLp.toLp 2 (x.ofLp.2.ofLp.1, -x.ofLp.2.ofLp.2)) =
          inner ℝ x.ofLp.1 x.ofLp.1 + inner ℝ x.ofLp.2 x.ofLp.2
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp
    nlinarith [norm_nonneg (L x), norm_nonneg x]
  exact (L.mkContinuous 1 hbd).continuous

private noncomputable def witnessOddSpectrum : OddSpectrumSystem where
  m := 1
  hm_pos := zero_lt_one
  H := WitnessFockH
  instNormed := inferInstance
  instInner := inferInstance
  Ω_vac := witnessMkH 1 0 0
  J := witnessFlipJ
  hJ_add := witnessFlipJ_add
  hJ_smul := witnessFlipJ_smul
  hJ_cont := witnessFlipJ_continuous
  hJ_vac := by
    apply WithLp.ofLp_injective 2
    ext1
    · rfl
    · apply WithLp.ofLp_injective 2
      ext1
      · rfl
      · simp [witnessFlipJ, witnessMkH]
  massWeight := witnessMassWeight
  oddMult := fun _ => 1
  hodd_lower_gap := fun μ hμ => by linarith [witness_oddSector_subset μ hμ]
  β := witnessBeta
  hβ_pos := witnessBeta_pos
  L := fun j => j + 1
  hL_pos := fun j => Nat.succ_le_succ (Nat.zero_le j)
  hL_lin := ⟨1, fun j => by omega⟩
  hL_tendsto := tendsto_add_atTop_nat 1
  c_seam := 1
  hc_seam := zero_lt_one
  hspec_gap := fun γ _ hγ => ⟨0, fun j _ => ⟨max 2 (2 * (2 ^ j : ℝ) + 1),
    by linarith [le_max_left (2 : ℝ) (2 * (2 ^ j : ℝ) + 1)], fun R hR => by
      have hR2 : 2 ≤ R := le_trans (le_max_left _ _) hR
      have hRw : 2 * (2 ^ j : ℝ) + 1 ≤ R := le_trans (le_max_right _ _) hR
      set R_nat := Nat.floor R
      set w := 2 ^ j
      have hRn1 : 1 ≤ R_nat := Nat.le_floor (by norm_num; linarith)
      have hRn_eq : max 1 R_nat = R_nat := Nat.max_eq_right hRn1
      have hRn_ge : 2 * w ≤ R_nat := Nat.le_floor (by dsimp only [w]; push_cast; linarith)
      obtain ⟨hlam_pos, ⟨i₀, hi₀_ev, hi₀_en⟩, hen_nn, huniv⟩ :=
        sec2_torusIsingZ_concrete_parity_spectrum (R_nat * w) (R_nat * w)
          (Nat.mul_pos hRn1 Nat.one_le_two_pow) (Nat.mul_pos hRn1 Nat.one_le_two_pow)
          (witnessBeta R) (witnessBeta_pos R)
      have hsum_le := torusIsingZ_high_temp_traceR0_le (R_nat * w) (R_nat * w)
        (Nat.mul_pos hRn1 Nat.one_le_two_pow) (Nat.mul_pos hRn1 Nat.one_le_two_pow)
        (witnessBeta R) (witnessBeta_pos R)
        (torusLamTop (R_nat * w) (R_nat * w) (witnessBeta R))
        (TorusSpecIdx (R_nat * w) (R_nat * w) (witnessBeta R))
        (torusSpecEnergy 1 (R_nat * w) (R_nat * w) (witnessBeta R)) i₀
        hlam_pos (hi₀_en 1) (hen_nn 1) fun s hs => by simpa using (huniv 1 s le_rfl hs).1
      have harg_le : 6 * (((R_nat * w : ℕ) : ℝ) * ((R_nat * w : ℕ) : ℝ)) * witnessBeta R ≤ 1 / 100 := by
        unfold witnessBeta; rw [hRn_eq]
        have hRn_pos : (0 : ℝ) < (R_nat : ℝ) := by exact_mod_cast hRn1
        have hw_le : (w : ℝ) ≤ (R_nat : ℝ) := by exact_mod_cast (show w ≤ R_nat by omega)
        have hnum : ((R_nat * w : ℕ) : ℝ) * ((R_nat * w : ℕ) : ℝ) ≤ (R_nat : ℝ) ^ 4 := by
          have h1 : (R_nat : ℝ) * w ≤ (R_nat : ℝ) * R_nat := mul_le_mul_of_nonneg_left hw_le hRn_pos.le
          calc ((R_nat * w : ℕ) : ℝ) * ((R_nat * w : ℕ) : ℝ)
              = ((R_nat : ℝ) * w) * ((R_nat : ℝ) * w) := by push_cast; ring
            _ ≤ ((R_nat : ℝ) * R_nat) * ((R_nat : ℝ) * R_nat) :=
                mul_le_mul h1 h1 (mul_nonneg hRn_pos.le (Nat.cast_nonneg w)) (mul_nonneg hRn_pos.le hRn_pos.le)
            _ = (R_nat : ℝ) ^ 4 := by ring
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith
      have hsmall : ∑ i ∈ Finset.univ.erase i₀,
          Real.exp (-torusSpecEnergy 1 (R_nat * w) (R_nat * w) (witnessBeta R) i) ≤ Real.exp (-2) :=
        le_trans hsum_le (exp_small_bound _ harg_le)
      have hscale : ∀ i, torusSpecEnergy R_nat (R_nat * w) (R_nat * w) (witnessBeta R) i =
          (R_nat : ℝ) * torusSpecEnergy 1 (R_nat * w) (R_nat * w) (witnessBeta R) i := fun i => by
        rcases i with i | i <;> simp [torusSpecEnergy]
      have hge2_scaled : ∀ i, i ≠ i₀ → 2 ≤ torusSpecEnergy R_nat (R_nat * w) (R_nat * w) (witnessBeta R) i := by
        intro i hi
        have hmem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        have hterm : Real.exp (-torusSpecEnergy 1 (R_nat * w) (R_nat * w) (witnessBeta R) i) ≤ Real.exp (-2) :=
          le_trans (Finset.single_le_sum
            (f := fun k => Real.exp (-torusSpecEnergy 1 (R_nat * w) (R_nat * w) (witnessBeta R) k))
            (fun k _ => (Real.exp_pos _).le) hmem) hsmall
        have h2 : 2 ≤ torusSpecEnergy 1 (R_nat * w) (R_nat * w) (witnessBeta R) i := by
          have := Real.exp_le_exp.mp hterm; linarith
        rw [hscale i]
        have h1 : (1 : ℝ) ≤ R_nat := by exact_mod_cast hRn1
        nlinarith
      refine ⟨i₀, hi₀_ev, hi₀_en R_nat, fun i hne => by linarith [hge2_scaled i hne]⟩⟩⟩
  hseam_short_clock := ⟨0, fun j _ => ⟨max 2 (2 * (2 ^ j : ℝ) + 1),
    by linarith [le_max_left (2 : ℝ) (2 * (2 ^ j : ℝ) + 1)], fun R hR u v s hu1 hu2 hv1 hv2 hs1 hs2 => by
      set w := 2 ^ j
      set R_nat := Nat.floor R
      have hR2 : 2 ≤ R := le_trans (le_max_left _ _) hR
      have hRw : 2 * (2 ^ j : ℝ) + 1 ≤ R := le_trans (le_max_right _ _) hR
      have hRn1 : 1 ≤ R_nat := Nat.le_floor (by norm_num; linarith)
      have hRn_eq : max 1 R_nat = R_nat := Nat.max_eq_right hRn1
      have hRn_ge : 2 * w ≤ R_nat := Nat.le_floor (by dsimp only [w]; push_cast; linarith)
      have hu : 1 ≤ u := by omega
      have hv : 1 ≤ v := by omega
      have hs : 1 ≤ s := by omega
      obtain ⟨hlt_pos, ⟨i₀, -, hi₀_en⟩, hen_nn, huniv⟩ :=
        sec2_torusIsingZ_concrete_parity_spectrum (R_nat * u) (R_nat * v)
          (Nat.mul_pos hRn1 hu) (Nat.mul_pos hRn1 hv) (witnessBeta R) (witnessBeta_pos R)
      obtain ⟨hZ0s, -, -, -⟩ := huniv R_nat s hRn1 hs
      have hden_ne : (torusLamTop (R_nat * u) (R_nat * v) (witnessBeta R)) ^ (R_nat * s) ≠ 0 :=
        (pow_pos hlt_pos _).ne'
      rw [hZ0s, ← pow_mul, mul_div_cancel_left₀ _ hden_ne]
      have hsum_le := torusIsingZ_high_temp_traceR0_le (R_nat * u) (R_nat * v)
        (Nat.mul_pos hRn1 hu) (Nat.mul_pos hRn1 hv) (witnessBeta R) (witnessBeta_pos R)
        (torusLamTop (R_nat * u) (R_nat * v) (witnessBeta R))
        (TorusSpecIdx (R_nat * u) (R_nat * v) (witnessBeta R))
        (torusSpecEnergy 1 (R_nat * u) (R_nat * v) (witnessBeta R)) i₀
        hlt_pos (hi₀_en 1) (hen_nn 1) fun s' hs' => by simpa using (huniv 1 s' le_rfl hs').1
      have harg_le : 6 * (((R_nat * u : ℕ) : ℝ) * ((R_nat * v : ℕ) : ℝ)) * witnessBeta R ≤ 1 / 100 := by
        unfold witnessBeta; rw [hRn_eq]
        have hRn_pos : (0 : ℝ) < (R_nat : ℝ) := by exact_mod_cast hRn1
        have hu_le : (u : ℝ) ≤ (R_nat : ℝ) := by exact_mod_cast le_trans hu2 hRn_ge
        have hv_le : (v : ℝ) ≤ (R_nat : ℝ) := by exact_mod_cast le_trans hv2 hRn_ge
        have hnum : ((R_nat * u : ℕ) : ℝ) * ((R_nat * v : ℕ) : ℝ) ≤ (R_nat : ℝ) ^ 4 := by
          have h1 : (R_nat : ℝ) * u ≤ (R_nat : ℝ) * R_nat := mul_le_mul_of_nonneg_left hu_le hRn_pos.le
          have h2 : (R_nat : ℝ) * v ≤ (R_nat : ℝ) * R_nat := mul_le_mul_of_nonneg_left hv_le hRn_pos.le
          calc ((R_nat * u : ℕ) : ℝ) * ((R_nat * v : ℕ) : ℝ)
              = ((R_nat : ℝ) * u) * ((R_nat : ℝ) * v) := by push_cast; ring
            _ ≤ ((R_nat : ℝ) * R_nat) * ((R_nat : ℝ) * R_nat) :=
                mul_le_mul h1 h2 (mul_nonneg hRn_pos.le (Nat.cast_nonneg v)) (mul_nonneg hRn_pos.le hRn_pos.le)
            _ = (R_nat : ℝ) ^ 4 := by ring
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith
      have hsmall : ∑ i ∈ Finset.univ.erase i₀,
          Real.exp (-torusSpecEnergy 1 (R_nat * u) (R_nat * v) (witnessBeta R) i) ≤ Real.exp (-1) :=
        le_trans (le_trans hsum_le (exp_small_bound _ harg_le)) (Real.exp_le_exp.mpr (by norm_num))
      have hscale : ∀ i, torusSpecEnergy R_nat (R_nat * u) (R_nat * v) (witnessBeta R) i =
          (R_nat : ℝ) * torusSpecEnergy 1 (R_nat * u) (R_nat * v) (witnessBeta R) i := fun i => by
        rcases i with i | i <;> simp [torusSpecEnergy]
      have htr_split : traceR0 (torusSpecEnergy R_nat (R_nat * u) (R_nat * v) (witnessBeta R)) s - 1 =
          ∑ i ∈ Finset.univ.erase i₀,
            (Real.exp (-torusSpecEnergy 1 (R_nat * u) (R_nat * v) (witnessBeta R) i)) ^ (R_nat * s) := by
        unfold traceR0
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        simp only [hi₀_en R_nat, mul_zero, Real.exp_zero, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hscale i, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      rw [htr_split]
      have hpow_le := sum_pow_le_pow_sum (Finset.univ.erase i₀)
        (fun i => Real.exp (-torusSpecEnergy 1 (R_nat * u) (R_nat * v) (witnessBeta R) i))
        (fun i _ => (Real.exp_pos _).le) (R_nat * s) (Nat.mul_pos hRn1 hs)
      have hbase_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀,
          Real.exp (-torusSpecEnergy 1 (R_nat * u) (R_nat * v) (witnessBeta R) i) :=
        Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
      have hstep1 : (∑ i ∈ Finset.univ.erase i₀,
          Real.exp (-torusSpecEnergy 1 (R_nat * u) (R_nat * v) (witnessBeta R) i)) ^ (R_nat * s) ≤
          (Real.exp (-1)) ^ (R_nat * s) := pow_le_pow_left₀ hbase_nn hsmall (R_nat * s)
      have hstep2 : (Real.exp (-1)) ^ (R_nat * s) ≤ Real.exp (-1 * (s : ℝ)) := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hle_s : (s : ℝ) ≤ (R_nat * s : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left s hRn1
        linarith
      exact le_trans hpow_le (le_trans hstep1 hstep2)⟩⟩
  W₂ := fun h₁ h₂ => witnessMkH 0 (witnessToL2Two (fun p => h₁ p.1 * h₂ p.2)) 0
  W₃ := fun h₁ h₂ h₃ => witnessMkH 0 0 (witnessToL2Three (fun p => h₁ p.1 * h₂ p.2.1 * h₃ p.2.2))
  hW₂_haag := fun h₁ h₂ hh₁_sm hh₂_sm hh₁_supp hh₂_supp _ => by
    let f : Vec2 × Vec2 → ℝ := fun p => h₁ p.1 * h₂ p.2
    have hf_cont : Continuous f :=
      (hh₁_sm.continuous.comp continuous_fst).mul (hh₂_sm.continuous.comp continuous_snd)
    have hf_supp : HasCompactSupport f :=
      HasCompactSupport.intro (hh₁_supp.isCompact.prod hh₂_supp.isCompact) fun p hp => by
        by_cases h1 : p.1 ∈ tsupport h₁
        · have h2 : p.2 ∉ tsupport h₂ := fun h2 => hp ⟨h1, h2⟩
          simp [f, image_eq_zero_of_notMem_tsupport h2]
        · simp [f, image_eq_zero_of_notMem_tsupport h1]
    have hmem : MemLp f 2 (volume : Measure (Vec2 × Vec2)) := witnessFock_cont_memLp hf_cont hf_supp
    have hneg_mkH : ∀ a u w, -witnessMkH a u w = witnessMkH (-a) (-u) (-w) := fun a u w => rfl
    refine ⟨⟨fun _ => witnessMkH 0 (witnessToL2Two f) 0, fun _ => ?_, tendsto_const_nhds⟩, ?_, ?_⟩
    · refine ⟨fun v => witnessMkH 0 ((inner ℝ v.ofLp.2.ofLp.2 witnessG0) • witnessToL2Two f) 0,
        fun v => witnessMkH 0 0 (v.ofLp.1 • witnessG0), ?_, ?_, ?_⟩
      · intro v
        constructor
        · rw [hneg_mkH]
          apply WithLp.ofLp_injective 2; ext1; · simp [witnessMkH]
          apply WithLp.ofLp_injective 2; ext1
          · change (inner ℝ (-v.ofLp.2.ofLp.2) witnessG0) • witnessToL2Two f =
              -(inner ℝ v.ofLp.2.ofLp.2 witnessG0 • witnessToL2Two f)
            rw [inner_neg_left, neg_smul]
          · simp [witnessMkH]
        · rw [hneg_mkH]
          apply WithLp.ofLp_injective 2; ext1; · simp [witnessFlipJ, witnessMkH]
          apply WithLp.ofLp_injective 2; ext1
          · change (inner ℝ v.ofLp.2.ofLp.2 witnessG0) • witnessToL2Two f =
              -((inner ℝ (-v.ofLp.2.ofLp.2) witnessG0) • witnessToL2Two f)
            rw [inner_neg_left, neg_smul, neg_neg]
          · simp [witnessFlipJ, witnessMkH]
      · intro v
        constructor
        · rw [hneg_mkH]
          apply WithLp.ofLp_injective 2; ext1; · simp [witnessMkH]
          apply WithLp.ofLp_injective 2; ext1; · simp [witnessMkH]
          · change (-v.ofLp.1) • witnessG0 = -(v.ofLp.1 • witnessG0); rw [neg_smul]
        · rw [hneg_mkH]
          apply WithLp.ofLp_injective 2; ext1; · simp [witnessFlipJ, witnessMkH]
          apply WithLp.ofLp_injective 2; ext1; · simp [witnessFlipJ, witnessMkH]
          · rfl
      · simp [witnessMkH, witnessG0_norm_sq]
    · simp [witnessMkH, WithLp.prod_inner_apply]
    · intro a b
      dsimp only [witnessMassWeight, witnessMkH]
      have hz3 : (∫ p in { p : Vec2 × Vec2 × Vec2 |
          threeParticleInvMass 1 p.1 p.2.1 p.2.2 ∈ Set.Ioo a b }, ((0 : WitnessL2Three) p) ^ 2) = 0 := by
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Vec2 × Vec2 × Vec2))] with p hp _
        rw [sq_eq_zero_iff]; exact hp
      have h2eq : (∫ p in { p : Vec2 × Vec2 | twoParticleInvMass 1 p.1 p.2 ∈ Set.Ioo a b },
          (witnessToL2Two f p) ^ 2) =
          ∫ p in { p : Vec2 × Vec2 | twoParticleInvMass 1 p.1 p.2 ∈ Set.Ioo a b }, (f p) ^ 2 := by
        have hcoe : witnessToL2Two f =ᵐ[volume] f := by
          unfold witnessToL2Two; rw [dite_eq_left hmem]; exact hmem.coeFn_toLp
        refine setIntegral_congr_ae (isOpen_Ioo.preimage (by unfold twoParticleInvMass omega normSq2 dot2 add2; fun_prop)).measurableSet ?_
        filter_upwards [hcoe] with p hp _
        rw [hp]
      rw [hz3, h2eq]
      simp [f]
  hW₃_haag := fun h₁ h₂ h₃ hh₁_sm hh₂_sm hh₃_sm hh₁_supp hh₂_supp hh₃_supp _ _ _ => by
    let g : Vec2 × Vec2 × Vec2 → ℝ := fun p => h₁ p.1 * h₂ p.2.1 * h₃ p.2.2
    have hg_cont : Continuous g :=
      ((hh₁_sm.continuous.comp continuous_fst).mul
        (hh₂_sm.continuous.comp (continuous_fst.comp continuous_snd))).mul
        (hh₃_sm.continuous.comp (continuous_snd.comp continuous_snd))
    have hg_supp : HasCompactSupport g :=
      HasCompactSupport.intro (hh₁_supp.isCompact.prod (hh₂_supp.isCompact.prod hh₃_supp.isCompact)) fun p hp => by
        by_cases h1 : p.1 ∈ tsupport h₁
        · by_cases h2 : p.2.1 ∈ tsupport h₂
          · have h3 : p.2.2 ∉ tsupport h₃ := fun h3 => hp ⟨h1, h2, h3⟩
            simp [g, image_eq_zero_of_notMem_tsupport h3]
          · simp [g, image_eq_zero_of_notMem_tsupport h2]
        · simp [g, image_eq_zero_of_notMem_tsupport h1]
    have hmem : MemLp g 2 (volume : Measure (Vec2 × Vec2 × Vec2)) := witnessFock_cont_memLp hg_cont hg_supp
    have hneg_mkH : ∀ a u w, -witnessMkH a u w = witnessMkH (-a) (-u) (-w) := fun a u w => rfl
    refine ⟨⟨fun _ => witnessMkH 0 0 (witnessToL2Three g), fun _ => ?_, tendsto_const_nhds⟩, ?_⟩
    · refine ⟨fun v => witnessMkH 0 0 ((inner ℝ v.ofLp.2.ofLp.1 witnessF0) • witnessToL2Three g),
        fun v => witnessMkH 0 ((inner ℝ v.ofLp.2.ofLp.2 witnessG0) • witnessF0) 0,
        fun v => witnessMkH 0 0 (v.ofLp.1 • witnessG0), ?_, ?_, ?_, ?_⟩
      · intro v
        constructor
        · rw [hneg_mkH]
          apply WithLp.ofLp_injective 2; ext1; · simp [witnessMkH]
          apply WithLp.ofLp_injective 2; ext1; · simp [witnessMkH]
          · change (inner ℝ (-v.ofLp.2.ofLp.1) witnessF0) • witnessToL2Three g =
              -(inner ℝ v.ofLp.2.ofLp.1 witnessF0 • witnessToL2Three g)
            rw [inner_neg_left, neg_smul]
        · rw [hneg_mkH]
          apply WithLp.ofLp_injective 2; ext1; · simp [witnessFlipJ, witnessMkH]
          apply WithLp.ofLp_injective 2; ext1; · simp [witnessFlipJ, witnessMkH]
          · rfl
      · intro v
        constructor
        · rw [hneg_mkH]
          apply WithLp.ofLp_injective 2; ext1; · simp [witnessMkH]
          apply WithLp.ofLp_injective 2; ext1
          · change (inner ℝ (-v.ofLp.2.ofLp.2) witnessG0) • witnessF0 =
              -(inner ℝ v.ofLp.2.ofLp.2 witnessG0 • witnessF0)
            rw [inner_neg_left, neg_smul]
          · simp [witnessMkH]
        · rw [hneg_mkH]
          apply WithLp.ofLp_injective 2; ext1; · simp [witnessFlipJ, witnessMkH]
          apply WithLp.ofLp_injective 2; ext1
          · change (inner ℝ v.ofLp.2.ofLp.2 witnessG0) • witnessF0 =
              -((inner ℝ (-v.ofLp.2.ofLp.2) witnessG0) • witnessF0)
            rw [inner_neg_left, neg_smul, neg_neg]
          · simp [witnessFlipJ, witnessMkH]
      · intro v
        constructor
        · rw [hneg_mkH]
          apply WithLp.ofLp_injective 2; ext1; · simp [witnessMkH]
          apply WithLp.ofLp_injective 2; ext1; · simp [witnessMkH]
          · change (-v.ofLp.1) • witnessG0 = -(v.ofLp.1 • witnessG0); rw [neg_smul]
        · rw [hneg_mkH]
          apply WithLp.ofLp_injective 2; ext1; · simp [witnessFlipJ, witnessMkH]
          apply WithLp.ofLp_injective 2; ext1; · simp [witnessFlipJ, witnessMkH]
          · rfl
      · simp [witnessMkH, witnessG0_norm_sq, witnessF0_norm_sq]
    · intro a b
      dsimp only [witnessMassWeight, witnessMkH]
      have hz2 : (∫ p in { p : Vec2 × Vec2 |
          twoParticleInvMass 1 p.1 p.2 ∈ Set.Ioo a b }, ((0 : WitnessL2Two) p) ^ 2) = 0 := by
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Vec2 × Vec2))] with p hp _
        rw [sq_eq_zero_iff]; exact hp
      have h3eq : (∫ p in { p : Vec2 × Vec2 × Vec2 | threeParticleInvMass 1 p.1 p.2.1 p.2.2 ∈ Set.Ioo a b },
          (witnessToL2Three g p) ^ 2) =
          ∫ p in { p : Vec2 × Vec2 × Vec2 | threeParticleInvMass 1 p.1 p.2.1 p.2.2 ∈ Set.Ioo a b }, (g p) ^ 2 := by
        have hcoe : witnessToL2Three g =ᵐ[volume] g := by
          unfold witnessToL2Three; rw [dite_eq_left hmem]; exact hmem.coeFn_toLp
        refine setIntegral_congr_ae (isOpen_Ioo.preimage (by unfold threeParticleInvMass omega normSq2 dot2 add2; fun_prop)).measurableSet ?_
        filter_upwards [hcoe] with p hp _
        rw [hp]
      rw [hz2, h3eq]
      simp [g]

/-! #### 4. `FixedDiskSystem`: measure-valued witness sharing `fc` (`μ_R = volume.restrict (ball2 (1 / 16))`, `μ_S = 0`) -/

private lemma witnessBall2_sub_box : ball2 (1 / 16) ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  intro P hP
  have h1 : norm2 P < 1 := lt_trans hP (by norm_num)
  have hsq : P.1 * P.1 + P.2 * P.2 < 1 := by
    unfold norm2 normSq2 dot2 at h1
    have hnn : 0 ≤ P.1 * P.1 + P.2 * P.2 := by nlinarith
    have hrt : 0 ≤ Real.sqrt (P.1 * P.1 + P.2 * P.2) := Real.sqrt_nonneg _
    nlinarith [Real.sq_sqrt hnn]
  constructor
  · constructor <;> nlinarith
  · constructor <;> nlinarith

private lemma witnessBall2_isFinite : IsFiniteMeasure (volume.restrict (ball2 (1 / 16))) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have hle : volume (ball2 (1 / 16)) ≤ volume (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    measure_mono witnessBall2_sub_box
  have hbox : volume (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  exact lt_of_le_of_lt hle hbox

private lemma witnessBall2_vol_le : (volume (ball2 (1 / 16))).toReal ≤ 4 := by
  have hle : volume (ball2 (1 / 16)) ≤ volume (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    measure_mono witnessBall2_sub_box
  have hbox : volume (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = ENNReal.ofReal 4 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hle4 : volume (ball2 (1 / 16)) ≤ ENNReal.ofReal 4 := hle.trans hbox.le
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle4
  simpa using hto

private lemma witness_fourDiam_pairCoordsDiff (T s s' : ℝ) (X y y' : Vec2) :
    fourDiam (fourVec0 (pairCoordsDiffFun ((T, s, s'), (X, y, y')))) =
      fourDiam (pairCoords T s s' X y y') := by
  have hdist_sub : ∀ a b c : Vec3, dist3 (sub3 a c) (sub3 b c) = dist3 a b := by
    intro a b c
    unfold dist3 norm3 normSq3 dot3 sub3
    congr 1; ring
  have hdist_zero : ∀ a c : Vec3, dist3 (sub3 a c) (0, 0, 0) = dist3 a c := by
    intro a c
    unfold dist3 norm3 normSq3 dot3 sub3
    congr 1; ring
  unfold fourDiam fourVec0 pairCoordsDiffFun
  dsimp only
  rw [hdist_sub, hdist_sub, hdist_zero, hdist_sub, hdist_zero, hdist_zero]

private lemma witness_integrable_exp_neg_quarter_norm2 :
    Integrable (fun X : Vec2 => Real.exp (-(1 / 4 : ℝ) * norm2 X)) volume := by
  have h1 : Integrable (fun t : ℝ => Real.exp (-(1 / 8 : ℝ) * |t|)) volume := by
    have hIoi : IntegrableOn (fun t : ℝ => Real.exp (-(1 / 8 : ℝ) * |t|)) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 8 : ℝ) < 0) 0).congr_fun
        (fun t ht => by dsimp only; rw [abs_of_pos ht]) measurableSet_Ioi
    have hIio : IntegrableOn (fun t : ℝ => Real.exp (-(1 / 8 : ℝ) * |t|)) (Iio (0 : ℝ)) := by
      have hneg := hIoi.comp_neg
      rw [show -Ioi (0 : ℝ) = Iio (0 : ℝ) by ext x; simp] at hneg
      exact hneg.congr_fun (fun t _ => by simp [abs_neg]) measurableSet_Iio
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact (hIio.congr_set_ae Iio_ae_eq_Iic.symm).union hIoi
  refine (h1.mul_prod h1).mono'
    (Continuous.aestronglyMeasurable (by unfold norm2 normSq2 dot2; fun_prop)) ?_
  filter_upwards with X
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1x : |X.1| ≤ norm2 X := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have h2x : |X.2| ≤ norm2 X := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  nlinarith

private lemma witness_cT_norm_le (fc : FourCurrentSystem) (C_U : ℝ) (hCU : 0 < C_U)
    (hdec : ∀ u : Vec3 × Vec3 × Vec3, |fc.Uj_dens u| ≤ C_U * Real.exp (-3 * fourDiam (fourVec0 u)))
    (T s s' : ℝ) (P y y' : Vec2) :
    ‖fixedDiskCT fc.Uj_dens T P s y s' y'‖ ≤
      C_U * (∫ X : Vec2, Real.exp (-(1 / 4 : ℝ) * norm2 X)) *
        Real.exp (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) := by
  unfold fixedDiskCT
  have hpt : ∀ X : Vec2,
      ‖Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) *
          (fc.Uj_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y'))) : ℂ)‖ ≤
        C_U * Real.exp (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) *
          Real.exp (-(1 / 4 : ℝ) * norm2 X) := by
    intro X
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : (-Complex.I * ((dot2 P X : ℝ) : ℂ)).re = 0 := by simp [Complex.mul_re]
    rw [hre, Real.exp_zero, one_mul]
    have h1 := hdec (pairCoordsDiffFun ((T, s, s'), (X, y, y')))
    rw [witness_fourDiam_pairCoordsDiff] at h1
    have hgeom := sec3_pair_coords_geometry.1 T s s' X y y'
    have hmax1 : max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2) ≤ fourDiam (pairCoords T s s' X y y') :=
      max_le hgeom.1 (le_trans (le_max_right _ _) hgeom.2)
    have hX_le : norm2 X ≤ fourDiam (pairCoords T s s' X y y') := le_trans (le_max_left _ _) hgeom.2
    have hexp : -3 * fourDiam (pairCoords T s s' X y y') ≤
        -(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2) + -(1 / 4 : ℝ) * norm2 X := by
      linarith
    calc |fc.Uj_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y')))|
        ≤ C_U * Real.exp (-3 * fourDiam (pairCoords T s s' X y y')) := h1
      _ ≤ C_U * Real.exp (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2) +
            -(1 / 4 : ℝ) * norm2 X) := by gcongr
      _ = _ := by rw [Real.exp_add]; ring
  calc ‖∫ X : Vec2, Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) *
          (fc.Uj_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y'))) : ℂ)‖
      ≤ ∫ X : Vec2, ‖Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) *
          (fc.Uj_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y'))) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ X : Vec2, C_U * Real.exp (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) *
          Real.exp (-(1 / 4 : ℝ) * norm2 X) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (witness_integrable_exp_neg_quarter_norm2.const_mul _) (Eventually.of_forall hpt)
    _ = C_U * (∫ X : Vec2, Real.exp (-(1 / 4 : ℝ) * norm2 X)) *
          Real.exp (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) := by
        rw [integral_const_mul]; ring

private noncomputable def witnessFixedDiskOf (fc : FourCurrentSystem)
    (hfc_m : fc.m = 1) (hfc_M : fc.source.M = 5 / 2)
    (hfc_Uj_diam : ∃ C_U : ℝ, 0 < C_U ∧ ∀ u : Vec3 × Vec3 × Vec3,
      |fc.Uj_dens u| ≤ C_U * Real.exp (-3 * fourDiam (fourVec0 u))) : FixedDiskSystem where
  m := 1
  B := 9 / 4
  M := 5 / 2
  rP := 1 / 16
  hm_pos := zero_lt_one
  hB_lower := by norm_num
  hB_upper := by norm_num
  hrP_pos := by norm_num
  fourCurrent := fc
  hfc_m := hfc_m
  hfc_M := hfc_M
  μ_R := volume.restrict (ball2 (1 / 16))
  instFinR := witnessBall2_isFinite
  hμR_supp := by
    have hm : MeasurableSet (ball2 (1 / 16)) :=
      (isOpen_lt (by unfold norm2 normSq2 dot2; fun_prop) continuous_const).measurableSet
    rw [Measure.restrict_apply hm.compl, compl_inter_self, measure_empty]
  μ_S := 0
  instFinS := inferInstance
  hμS_supp := rfl
  ρ_S := fun _ _ _ _ _ => 0
  d_T := fixedDiskCT fc.Uj_dens
  hρ_meas := measurable_const
  hd_meas := fixedDiskCT_measurable fc
  hρ_int := fun _ _ _ _ => integrableOn_zero
  hd_int := fun T s s' y y' => by
    obtain ⟨C_U, hCU, hdec⟩ := hfc_Uj_diam
    have : IsFiniteMeasure (volume.restrict (ball2 (1 / 16))) := witnessBall2_isFinite
    refine (integrable_const (C_U * (∫ X : Vec2, Real.exp (-(1 / 4 : ℝ) * norm2 X)) *
      Real.exp (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)))).mono'
      (fixedDiskCT_measurable_P fc T s s' y y').aestronglyMeasurable
      (Eventually.of_forall fun P => witness_cT_norm_le fc C_U hCU hdec T s s' P y y')
  hsub_id := fun T _ _ _ _ _ _ _ _ => by split_ifs <;> simp

private lemma witnessFixedDiskOf_isRadius (fc : FourCurrentSystem)
    (hfc_m : fc.m = 1) (hfc_M : fc.source.M = 5 / 2)
    (hfc_Uj_diam : ∃ C_U : ℝ, 0 < C_U ∧ ∀ u : Vec3 × Vec3 × Vec3,
      |fc.Uj_dens u| ≤ C_U * Real.exp (-3 * fourDiam (fourVec0 u))) :
    let F := witnessFixedDiskOf fc hfc_m hfc_M hfc_Uj_diam
    ∃ r C c : ℝ, 0 < r ∧ r ≤ F.rP ∧ 0 < C ∧ 0 < c ∧ F.IsRadius r C c := by
  intro F
  refine prop_fixedisk_of_decay F (fun s y => Real.exp (-2 * (|s| + norm2 y)))
    (fun _ _ => (Real.exp_pos _).le)
    (fun T s s' y y' => by
      obtain ⟨C_U, hCU, hdec⟩ := hfc_Uj_diam
      have : IsFiniteMeasure (volume.restrict (ball2 F.rP)) := witnessBall2_isFinite
      refine (integrable_const (C_U * (∫ X : Vec2, Real.exp (-(1 / 4 : ℝ) * norm2 X)) *
        Real.exp (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)))).mono'
        (fixedDiskCT_measurable_P fc T s s' y y').aestronglyMeasurable
        (Eventually.of_forall fun P => witness_cT_norm_le fc C_U hCU hdec T s s' P y y'))
    ⟨1, zero_lt_one, fun s y a ha => by
      have hy : 0 ≤ norm2 y := Real.sqrt_nonneg _
      have hs : 0 ≤ |s| := abs_nonneg s
      have hsq : Real.exp (-2 * (|s| + norm2 y)) ^ 2 = Real.exp (-4 * (|s| + norm2 y)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hsq]
      have hexp : -4 * (|s| + norm2 y) ≤ 2 * (9 / 4) * a - 2 * (5 / 2) * |s| - 2 * 1 * (2 * a - |s|) := by
        linarith
      have hpoly : (1 : ℝ) ≤ (1 + a + norm2 y) ^ 2 := by nlinarith
      calc Real.exp (-4 * (|s| + norm2 y))
          = 1 * Real.exp (-4 * (|s| + norm2 y)) := (one_mul _).symm
        _ ≤ (1 + a + norm2 y) ^ 2 *
            Real.exp (2 * (9 / 4) * a - 2 * (5 / 2) * |s| - 2 * 1 * (2 * a - |s|)) :=
            mul_le_mul hpoly (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity)
        _ = 1 * (1 + a + norm2 y) ^ 2 *
            Real.exp (2 * (9 / 4) * a - 2 * (5 / 2) * |s| - 2 * 1 * (2 * a - |s|)) := by ring⟩
    ⟨1, zero_lt_one, fun s y a ha _ => by
      have hy : 0 ≤ norm2 y := Real.sqrt_nonneg _
      have hs : 0 ≤ |s| := abs_nonneg s
      have hsq : Real.exp (-2 * (|s| + norm2 y)) ^ 2 = Real.exp (-4 * (|s| + norm2 y)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hsq]
      have hexp : -4 * (|s| + norm2 y) ≤ 2 * (9 / 4) * a - 2 * 1 * norm2 y := by linarith
      have hpoly : (1 : ℝ) ≤ (1 + a + norm2 y) ^ 2 := by nlinarith
      calc Real.exp (-4 * (|s| + norm2 y))
          = 1 * Real.exp (-4 * (|s| + norm2 y)) := (one_mul _).symm
        _ ≤ (1 + a + norm2 y) ^ 2 * Real.exp (2 * (9 / 4) * a - 2 * 1 * norm2 y) :=
            mul_le_mul hpoly (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity)
        _ = 1 * (1 + a + norm2 y) ^ 2 * Real.exp (2 * (9 / 4) * a - 2 * 1 * norm2 y) := by ring⟩
    ⟨1, zero_lt_one, fun s s' y y' => by simp [F, witnessFixedDiskOf]; positivity⟩
    (fun ρ hρ0 hρ1 => by
      obtain ⟨C_U, hCU, hdec⟩ := hfc_Uj_diam
      let K : ℝ := 4 * (C_U * (∫ X : Vec2, Real.exp (-(1 / 4 : ℝ) * norm2 X))) + 1
      have hI_nn : 0 ≤ ∫ X : Vec2, Real.exp (-(1 / 4 : ℝ) * norm2 X) :=
        integral_nonneg fun _ => (Real.exp_pos _).le
      have hK_pos : 0 < K := by dsimp [K]; positivity
      refine ⟨K, hK_pos, fun T s s' y y' hT => ?_⟩
      have : IsFiniteMeasure (volume.restrict (ball2 (1 / 16))) := witnessBall2_isFinite
      have hconst_bd : (∫ P : Vec2, ‖fixedDiskCT fc.Uj_dens T P s y s' y'‖ ∂(volume.restrict (ball2 (1 / 16)))) ≤
          K * Real.exp (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) := by
        let B0 : ℝ := C_U * (∫ X : Vec2, Real.exp (-(1 / 4 : ℝ) * norm2 X)) *
          Real.exp (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2))
        have hB0_nn : 0 ≤ B0 := by dsimp [B0]; positivity
        calc ∫ P : Vec2, ‖fixedDiskCT fc.Uj_dens T P s y s' y'‖ ∂(volume.restrict (ball2 (1 / 16)))
            ≤ ∫ _ : Vec2, B0 ∂(volume.restrict (ball2 (1 / 16))) :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const B0)
                (Eventually.of_forall fun P => witness_cT_norm_le fc C_U hCU hdec T s s' P y y')
          _ = (volume (ball2 (1 / 16))).toReal * B0 := by simp [Measure.real]
          _ ≤ 4 * B0 := mul_le_mul_of_nonneg_right witnessBall2_vol_le hB0_nn
          _ ≤ K * Real.exp (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) := by
              dsimp [B0, K]; nlinarith [Real.exp_pos (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2))]
      have hmax_nn : 0 ≤ max (T + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2) :=
        le_trans (by linarith [abs_nonneg s, abs_nonneg s']) (le_max_left _ _)
      rw [abs_of_nonneg hT] at hconst_bd
      have hexp : -(11 / 4 : ℝ) * max (T + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2) ≤
          -(2 * 1 - ρ) * max (T + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2) := by nlinarith
      have hpos_extra : 0 ≤ K * Real.exp (-2 * (|s| + norm2 y)) * Real.exp (-2 * (|s'| + norm2 y')) *
          Real.exp (-2 * 1 * T) := by positivity
      calc _ ≤ K * Real.exp (-(11 / 4 : ℝ) * max (T + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) := hconst_bd
        _ ≤ K * Real.exp (-(2 * 1 - ρ) * max (T + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) := by gcongr
        _ ≤ _ := le_add_of_nonneg_right hpos_extra)
    (by
      obtain ⟨C_U, hCU, hdec⟩ := hfc_Uj_diam
      let K : ℝ := 4 * (C_U * (∫ X : Vec2, Real.exp (-(1 / 4 : ℝ) * norm2 X))) + 1
      have hI_nn : 0 ≤ ∫ X : Vec2, Real.exp (-(1 / 4 : ℝ) * norm2 X) :=
        integral_nonneg fun _ => (Real.exp_pos _).le
      have hK_pos : 0 < K := by dsimp [K]; positivity
      refine ⟨K, hK_pos, fun T s s' y y' hT => ?_⟩
      have : IsFiniteMeasure (volume.restrict (ball2 (1 / 16))) := witnessBall2_isFinite
      let B0 : ℝ := C_U * (∫ X : Vec2, Real.exp (-(1 / 4 : ℝ) * norm2 X)) *
        Real.exp (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2))
      have hB0_nn : 0 ≤ B0 := by dsimp [B0]; positivity
      have hconst_bd : (∫ P : Vec2, ‖fixedDiskCT fc.Uj_dens T P s y s' y'‖ ∂(volume.restrict (ball2 (1 / 16)))) ≤
          K * Real.exp (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) := by
        calc ∫ P : Vec2, ‖fixedDiskCT fc.Uj_dens T P s y s' y'‖ ∂(volume.restrict (ball2 (1 / 16)))
            ≤ ∫ _ : Vec2, B0 ∂(volume.restrict (ball2 (1 / 16))) :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const B0)
                (Eventually.of_forall fun P => witness_cT_norm_le fc C_U hCU hdec T s s' P y y')
          _ = (volume (ball2 (1 / 16))).toReal * B0 := by simp [Measure.real]
          _ ≤ 4 * B0 := mul_le_mul_of_nonneg_right witnessBall2_vol_le hB0_nn
          _ ≤ K * Real.exp (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) := by
              dsimp [B0, K]; nlinarith [Real.exp_pos (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2))]
      rw [abs_of_nonneg hT] at hconst_bd
      have hle_max : T + (|s| + |s'|) / 2 ≤ max (T + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2) :=
        le_max_left _ _
      have hexp : -(11 / 4 : ℝ) * max (T + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2) ≤
          -(9 / 4 : ℝ) * (T - (|s| + |s'|) / 2) := by
        linarith [hT, abs_nonneg s, abs_nonneg s', hle_max]
      exact hconst_bd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hK_pos.le))
    (by
      obtain ⟨C_U, hCU, hdec⟩ := hfc_Uj_diam
      let K : ℝ := 4 * (C_U * (∫ X : Vec2, Real.exp (-(1 / 4 : ℝ) * norm2 X))) + 1
      have hI_nn : 0 ≤ ∫ X : Vec2, Real.exp (-(1 / 4 : ℝ) * norm2 X) :=
        integral_nonneg fun _ => (Real.exp_pos _).le
      have hK_pos : 0 < K := by dsimp [K]; positivity
      refine ⟨K, 1 / 2, hK_pos, by norm_num, by show (1 / 2 : ℝ) < 1; norm_num, fun T s s' y y' hT => ?_⟩
      have : IsFiniteMeasure (volume.restrict (ball2 (1 / 16))) := witnessBall2_isFinite
      let B0 : ℝ := C_U * (∫ X : Vec2, Real.exp (-(1 / 4 : ℝ) * norm2 X)) *
        Real.exp (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2))
      have hB0_nn : 0 ≤ B0 := by dsimp [B0]; positivity
      have hconst_bd : (∫ P : Vec2, ‖fixedDiskCT fc.Uj_dens T P s y s' y'‖ ∂(volume.restrict (ball2 (1 / 16)))) ≤
          K * Real.exp (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) := by
        calc ∫ P : Vec2, ‖fixedDiskCT fc.Uj_dens T P s y s' y'‖ ∂(volume.restrict (ball2 (1 / 16)))
            ≤ ∫ _ : Vec2, B0 ∂(volume.restrict (ball2 (1 / 16))) :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const B0)
                (Eventually.of_forall fun P => witness_cT_norm_le fc C_U hCU hdec T s s' P y y')
          _ = (volume (ball2 (1 / 16))).toReal * B0 := by simp [Measure.real]
          _ ≤ 4 * B0 := mul_le_mul_of_nonneg_right witnessBall2_vol_le hB0_nn
          _ ≤ K * Real.exp (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2)) := by
              dsimp [B0, K]; nlinarith [Real.exp_pos (-(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2))]
      have hy1 : 0 ≤ norm2 y := Real.sqrt_nonneg _
      have hy2 : 0 ≤ norm2 y' := Real.sqrt_nonneg _
      have hm1 : |T| + (|s| + |s'|) / 2 ≤ max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2) := le_max_left _ _
      have hm2 : (norm2 y + norm2 y') / 2 ≤ max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2) := le_max_right _ _
      have habs : |T| = -T := abs_of_neg hT
      have hexp : -(11 / 4 : ℝ) * max (|T| + (|s| + |s'|) / 2) ((norm2 y + norm2 y') / 2) ≤
          1 * T - (1 / 2 : ℝ) * (|s| + |s'| + norm2 y + norm2 y') := by
        linarith [habs, hm1, hm2, abs_nonneg s, abs_nonneg s', hy1, hy2, hT]
      exact hconst_bd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hK_pos.le))

/-! #### 5. `LSZDoubleSystem`: built from `witnessFixedDiskOf` with the radius data of `witnessFixedDiskOf_isRadius` -/

private lemma witness_integrable_exp_neg_div (α : ℝ) (hα : 0 < α) :
    Integrable (fun t : ℝ => Real.exp (-α * |t|)) volume := by
  have hIoi : IntegrableOn (fun t : ℝ => Real.exp (-α * |t|)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).congr_fun
      (fun t ht => by dsimp only; rw [abs_of_pos ht]) measurableSet_Ioi
  have hIio : IntegrableOn (fun t : ℝ => Real.exp (-α * |t|)) (Iio (0 : ℝ)) := by
    have hneg := hIoi.comp_neg
    rw [show -Ioi (0 : ℝ) = Iio (0 : ℝ) by ext x; simp] at hneg
    exact hneg.congr_fun (fun t _ => by simp [abs_neg]) measurableSet_Iio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact (hIio.congr_set_ae Iio_ae_eq_Iic.symm).union hIoi

private lemma witness_integrable_exp_neg_norm2 (α : ℝ) (hα : 0 < α) :
    Integrable (fun y : Vec2 => Real.exp (-α * norm2 y)) volume := by
  have h1 := witness_integrable_exp_neg_div (α / 2) (half_pos hα)
  refine (h1.mul_prod h1).mono'
    (Continuous.aestronglyMeasurable (by unfold norm2 normSq2 dot2; fun_prop)) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1y : |y.1| ≤ norm2 y := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have h2y : |y.2| ≤ norm2 y := by
    unfold norm2 normSq2 dot2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  nlinarith

private lemma witness_goodR_all (fc : FourCurrentSystem)
    (hfc_m : fc.m = 1) (hfc_M : fc.source.M = 5 / 2)
    (hfc_Uj_diam : ∃ C_U : ℝ, 0 < C_U ∧ ∀ u : Vec3 × Vec3 × Vec3,
      |fc.Uj_dens u| ≤ C_U * Real.exp (-3 * fourDiam (fourVec0 u)))
    {r : ℝ} (hr_le : r ≤ 1 / 16) (P : Vec2) (u v : ℝ) :
    let F := witnessFixedDiskOf fc hfc_m hfc_M hfc_Uj_diam
    (∫⁻ p : ℝ × Vec2 × Vec2,
      ENNReal.ofReal (fixedDiskWeightR F.m r p * ‖F.d_T p.1 P u p.2.1 v p.2.2‖)) ≠ ⊤ := by
  intro F
  obtain ⟨C_U, hCU, hdec⟩ := hfc_Uj_diam
  let K : ℝ := C_U * ∫ X : Vec2, Real.exp (-(1 / 4 : ℝ) * norm2 X)
  have hK_nn : 0 ≤ K := mul_nonneg hCU.le (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hdom_int : Integrable (fun p : ℝ × Vec2 × Vec2 =>
      (K * 25) * (Real.exp (-(1 / 16 : ℝ) * |p.1|) *
        (Real.exp (-(1 / 16 : ℝ) * norm2 p.2.1) * Real.exp (-(1 / 16 : ℝ) * norm2 p.2.2)))) volume :=
    ((witness_integrable_exp_neg_div (1 / 16) (by norm_num)).mul_prod
      ((witness_integrable_exp_neg_norm2 (1 / 16) (by norm_num)).mul_prod
        (witness_integrable_exp_neg_norm2 (1 / 16) (by norm_num)))).const_mul (K * 25)
  have hpt : ∀ p : ℝ × Vec2 × Vec2,
      fixedDiskWeightR F.m r p * ‖F.d_T p.1 P u p.2.1 v p.2.2‖ ≤
        (K * 25) * (Real.exp (-(1 / 16 : ℝ) * |p.1|) *
          (Real.exp (-(1 / 16 : ℝ) * norm2 p.2.1) * Real.exp (-(1 / 16 : ℝ) * norm2 p.2.2))) := by
    intro ⟨T, y, y'⟩
    have hy1 : 0 ≤ norm2 y := Real.sqrt_nonneg _
    have hy2 : 0 ≤ norm2 y' := Real.sqrt_nonneg _
    have hT_abs : 0 ≤ |T| := abs_nonneg T
    have hcT := witness_cT_norm_le fc C_U hCU hdec T u v P y y'
    have hm1 : |T| ≤ max (|T| + (|u| + |v|) / 2) ((norm2 y + norm2 y') / 2) :=
      le_trans (by linarith [abs_nonneg u, abs_nonneg v]) (le_max_left _ _)
    have hm2 : (norm2 y + norm2 y') / 2 ≤ max (|T| + (|u| + |v|) / 2) ((norm2 y + norm2 y') / 2) :=
      le_max_right _ _
    have hpre : 1 + |T| + 2 * norm2 y + 2 * norm2 y' ≤
        25 * Real.exp ((1 / 12 : ℝ) * |T| + (1 / 12 : ℝ) * (norm2 y + norm2 y')) := by
      have h1 : 1 + (1 / 12 : ℝ) * |T| + (1 / 12 : ℝ) * (norm2 y + norm2 y') ≤
          Real.exp ((1 / 12 : ℝ) * |T| + (1 / 12 : ℝ) * (norm2 y + norm2 y')) := by
        linarith [Real.add_one_le_exp ((1 / 12 : ℝ) * |T| + (1 / 12 : ℝ) * (norm2 y + norm2 y'))]
      nlinarith
    have hT_term : (2 * (1 : ℝ) + r) * max T 0 + (2 * 1 - r) * min T 0 ≤ (33 / 16 : ℝ) * |T| := by
      by_cases hT : 0 ≤ T
      · rw [max_eq_left hT, min_eq_right hT, abs_of_nonneg hT]; nlinarith
      · push Not at hT
        rw [max_eq_right hT.le, min_eq_left hT.le, abs_of_neg hT]; nlinarith
    have hexp_le : (1 / 12 : ℝ) * |T| + (1 / 12 : ℝ) * (norm2 y + norm2 y') +
        ((2 * (1 : ℝ) + r) * max T 0 + (2 * 1 - r) * min T 0 + r * (norm2 y + norm2 y')) +
        (-(11 / 4 : ℝ) * max (|T| + (|u| + |v|) / 2) ((norm2 y + norm2 y') / 2)) ≤
        -(1 / 16 : ℝ) * |T| + (-(1 / 16 : ℝ) * norm2 y + -(1 / 16 : ℝ) * norm2 y') := by
      nlinarith [hm1, hm2, hT_term, hr_le, hy1, hy2, hT_abs]
    have hmul_exp :
        Real.exp ((1 / 12 : ℝ) * |T| + (1 / 12 : ℝ) * (norm2 y + norm2 y')) *
          Real.exp ((2 * (1 : ℝ) + r) * max T 0 + (2 * 1 - r) * min T 0 + r * (norm2 y + norm2 y')) *
          Real.exp (-(11 / 4 : ℝ) * max (|T| + (|u| + |v|) / 2) ((norm2 y + norm2 y') / 2)) =
        Real.exp ((1 / 12 : ℝ) * |T| + (1 / 12 : ℝ) * (norm2 y + norm2 y') +
          ((2 * (1 : ℝ) + r) * max T 0 + (2 * 1 - r) * min T 0 + r * (norm2 y + norm2 y')) +
          (-(11 / 4 : ℝ) * max (|T| + (|u| + |v|) / 2) ((norm2 y + norm2 y') / 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]
    have hrhs_exp :
        Real.exp (-(1 / 16 : ℝ) * |T| + (-(1 / 16 : ℝ) * norm2 y + -(1 / 16 : ℝ) * norm2 y')) =
        Real.exp (-(1 / 16 : ℝ) * |T|) * (Real.exp (-(1 / 16 : ℝ) * norm2 y) * Real.exp (-(1 / 16 : ℝ) * norm2 y')) := by
      rw [Real.exp_add, Real.exp_add]
    dsimp only [F, witnessFixedDiskOf, fixedDiskWeightR]
    calc (1 + |T| + 2 * norm2 y + 2 * norm2 y') *
          Real.exp ((2 * 1 + r) * max T 0 + (2 * 1 - r) * min T 0 + r * (norm2 y + norm2 y')) *
          ‖fixedDiskCT fc.Uj_dens T P u y v y'‖
        ≤ (25 * Real.exp ((1 / 12 : ℝ) * |T| + (1 / 12 : ℝ) * (norm2 y + norm2 y'))) *
          Real.exp ((2 * 1 + r) * max T 0 + (2 * 1 - r) * min T 0 + r * (norm2 y + norm2 y')) *
          (K * Real.exp (-(11 / 4 : ℝ) * max (|T| + (|u| + |v|) / 2) ((norm2 y + norm2 y') / 2))) := by
          have : 0 ≤ 1 + |T| + 2 * norm2 y + 2 * norm2 y' := by linarith
          gcongr
      _ = (K * 25) * (Real.exp ((1 / 12 : ℝ) * |T| + (1 / 12 : ℝ) * (norm2 y + norm2 y')) *
          Real.exp ((2 * 1 + r) * max T 0 + (2 * 1 - r) * min T 0 + r * (norm2 y + norm2 y')) *
          Real.exp (-(11 / 4 : ℝ) * max (|T| + (|u| + |v|) / 2) ((norm2 y + norm2 y') / 2))) := by ring
      _ = (K * 25) * Real.exp ((1 / 12 : ℝ) * |T| + (1 / 12 : ℝ) * (norm2 y + norm2 y') +
          ((2 * 1 + r) * max T 0 + (2 * 1 - r) * min T 0 + r * (norm2 y + norm2 y')) +
          (-(11 / 4 : ℝ) * max (|T| + (|u| + |v|) / 2) ((norm2 y + norm2 y') / 2))) := by rw [hmul_exp]
      _ ≤ (K * 25) * Real.exp (-(1 / 16 : ℝ) * |T| + (-(1 / 16 : ℝ) * norm2 y + -(1 / 16 : ℝ) * norm2 y')) := by gcongr
      _ = _ := by rw [hrhs_exp]
  have hlt : (∫⁻ p : ℝ × Vec2 × Vec2,
      ENNReal.ofReal (fixedDiskWeightR F.m r p * ‖F.d_T p.1 P u p.2.1 v p.2.2‖)) < ⊤ := by
    calc _ ≤ ∫⁻ p : ℝ × Vec2 × Vec2,
            ENNReal.ofReal ((K * 25) * (Real.exp (-(1 / 16 : ℝ) * |p.1|) *
              (Real.exp (-(1 / 16 : ℝ) * norm2 p.2.1) * Real.exp (-(1 / 16 : ℝ) * norm2 p.2.2)))) :=
          lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hpt p)
      _ < ⊤ := by
          rw [← hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => by positivity)]
          exact hdom_int.hasFiniteIntegral
  exact hlt.ne

private noncomputable def witnessLSZDoubleOf (fc : FourCurrentSystem)
    (hfc_m : fc.m = 1) (hfc_M : fc.source.M = 5 / 2)
    (hfc_Uj_diam : ∃ C_U : ℝ, 0 < C_U ∧ ∀ u : Vec3 × Vec3 × Vec3,
      |fc.Uj_dens u| ≤ C_U * Real.exp (-3 * fourDiam (fourVec0 u))) : LSZDoubleSystem :=
  let h := witnessFixedDiskOf_isRadius fc hfc_m hfc_M hfc_Uj_diam
  LSZDoubleSystem.mk (witnessFixedDiskOf fc hfc_m hfc_M hfc_Uj_diam)
    h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose 3 3
    h.choose_spec.choose_spec.choose_spec.1 h.choose_spec.choose_spec.choose_spec.2.1
    h.choose_spec.choose_spec.choose_spec.2.2.1 h.choose_spec.choose_spec.choose_spec.2.2.2.1
    (by norm_num) (by norm_num) h.choose_spec.choose_spec.choose_spec.2.2.2.2

private lemma witnessLSZDoubleOf_spec (fc : FourCurrentSystem)
    (hfc_m : fc.m = 1) (hfc_M : fc.source.M = 5 / 2)
    (hfc_Uj_diam : ∃ C_U : ℝ, 0 < C_U ∧ ∀ u : Vec3 × Vec3 × Vec3,
      |fc.Uj_dens u| ≤ C_U * Real.exp (-3 * fourDiam (fourVec0 u))) :
    (witnessLSZDoubleOf fc hfc_m hfc_M hfc_Uj_diam).fixedDisk = witnessFixedDiskOf fc hfc_m hfc_M hfc_Uj_diam ∧
    (witnessLSZDoubleOf fc hfc_m hfc_M hfc_Uj_diam).s = 3 ∧
    (witnessLSZDoubleOf fc hfc_m hfc_M hfc_Uj_diam).s' = 3 :=
  ⟨rfl, rfl, rfl⟩

private lemma witness_JVal_eq_JSliceEuclidean (fc : FourCurrentSystem)
    (C_U : ℝ) (hCU : 0 < C_U)
    (hdec : ∀ u : Vec3 × Vec3 × Vec3, |fc.Uj_dens u| ≤ C_U * Real.exp (-3 * fourDiam (fourVec0 u)))
    (z : ℝ) (hz0 : 0 < z) (hz2 : z < 2) (P : Vec2) (k k' : CVec2)
    (hk : imNorm2 k < 1 / 16) (hk' : imNorm2 k' < 1 / 16) (u v : ℝ) :
    (∫ p : ℝ × Vec2 × Vec2,
      Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 p.2.2)) *
      fixedDiskCT fc.Uj_dens p.1 P u p.2.1 v p.2.2) =
    JSliceEuclidean z P k k' fc.Uj_dens u v := by
  let G : (ℝ × Vec2 × Vec2) × Vec2 → ℂ := fun x =>
    Complex.exp ((z : ℂ) * (x.1.1 : ℂ) - Complex.I * ((dot2 P x.2 : ℝ) : ℂ) +
      Complex.I * cdot2 k (ofRealVec2 x.1.2.1) - Complex.I * cdot2 k' (ofRealVec2 x.1.2.2)) *
    (fc.Uj_dens (pairCoordsDiffFun ((x.1.1, u, v), (x.2, x.1.2.1, x.1.2.2))) : ℂ)
  have hG_meas : Measurable G := by
    have hph : Measurable (fun x : (ℝ × Vec2 × Vec2) × Vec2 =>
        Complex.exp ((z : ℂ) * (x.1.1 : ℂ) - Complex.I * ((dot2 P x.2 : ℝ) : ℂ) +
          Complex.I * cdot2 k (ofRealVec2 x.1.2.1) - Complex.I * cdot2 k' (ofRealVec2 x.1.2.2))) := by
      unfold dot2 cdot2 ofRealVec2; fun_prop
    have hpair : Measurable (fun x : (ℝ × Vec2 × Vec2) × Vec2 =>
        pairCoordsDiffFun ((x.1.1, u, v), (x.2, x.1.2.1, x.1.2.2))) := by
      unfold pairCoordsDiffFun pairCoords sub3; dsimp only; fun_prop
    exact hph.mul (Complex.continuous_ofReal.measurable.comp ((fourCurrent_Uj_measurable fc).comp hpair))
  have hG_dom : Integrable (fun x : (ℝ × Vec2 × Vec2) × Vec2 =>
      C_U * ((Real.exp (-(1 / 4 : ℝ) * |x.1.1|) *
        (Real.exp (-(1 / 8 : ℝ) * norm2 x.1.2.1) * Real.exp (-(1 / 8 : ℝ) * norm2 x.1.2.2))) *
        Real.exp (-(3 / 8 : ℝ) * norm2 x.2))) volume :=
    (((witness_integrable_exp_neg_div (1 / 4) (by norm_num)).mul_prod
      ((witness_integrable_exp_neg_norm2 (1 / 8) (by norm_num)).mul_prod
        (witness_integrable_exp_neg_norm2 (1 / 8) (by norm_num)))).mul_prod
      (witness_integrable_exp_neg_norm2 (3 / 8) (by norm_num))).const_mul C_U
  have hG_int : Integrable G volume := by
    refine hG_dom.mono' hG_meas.aestronglyMeasurable ?_
    filter_upwards with ⟨⟨T, y, y'⟩, X⟩
    dsimp only [G]
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : ((z : ℂ) * (T : ℂ) - Complex.I * ((dot2 P X : ℝ) : ℂ) +
        Complex.I * cdot2 k (ofRealVec2 y) - Complex.I * cdot2 k' (ofRealVec2 y')).re =
        z * T - (k.1.im * y.1 + k.2.im * y.2) + (k'.1.im * y'.1 + k'.2.im * y'.2) := by
      unfold dot2 cdot2 ofRealVec2; simp [Complex.mul_re, Complex.add_re, Complex.sub_re]; ring
    rw [hre]
    have hcs1 : -(k.1.im * y.1 + k.2.im * y.2) ≤ imNorm2 k * norm2 y := by
      have hsq : (-(k.1.im * y.1 + k.2.im * y.2)) ^ 2 ≤ normSq2 (k.1.im, k.2.im) * normSq2 y := by
        unfold normSq2 dot2; nlinarith [sq_nonneg (k.1.im * y.2 - k.2.im * y.1)]
      unfold imNorm2 norm2
      rw [← Real.sqrt_mul (by unfold normSq2 dot2; nlinarith)]
      exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
    have hcs2 : k'.1.im * y'.1 + k'.2.im * y'.2 ≤ imNorm2 k' * norm2 y' := by
      have hsq : (k'.1.im * y'.1 + k'.2.im * y'.2) ^ 2 ≤ normSq2 (k'.1.im, k'.2.im) * normSq2 y' := by
        unfold normSq2 dot2; nlinarith [sq_nonneg (k'.1.im * y'.2 - k'.2.im * y'.1)]
      unfold imNorm2 norm2
      rw [← Real.sqrt_mul (by unfold normSq2 dot2; nlinarith)]
      exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
    have hU := hdec (pairCoordsDiffFun ((T, u, v), (X, y, y')))
    rw [witness_fourDiam_pairCoordsDiff] at hU
    have hgeom := sec3_pair_coords_geometry.1 T u v X y y'
    have hT_le : |T| ≤ fourDiam (pairCoords T u v X y y') :=
      le_trans (by linarith [abs_nonneg u, abs_nonneg v]) hgeom.1
    have hX_le : norm2 X ≤ fourDiam (pairCoords T u v X y y') := le_trans (le_max_left _ _) hgeom.2
    have hY_le : (norm2 y + norm2 y') / 2 ≤ fourDiam (pairCoords T u v X y y') :=
      le_trans (le_max_right _ _) hgeom.2
    have hy1 : 0 ≤ norm2 y := Real.sqrt_nonneg _
    have hy2 : 0 ≤ norm2 y' := Real.sqrt_nonneg _
    have hzT : z * T ≤ 2 * |T| := by
      calc z * T ≤ z * |T| := mul_le_mul_of_nonneg_left (le_abs_self T) hz0.le
        _ ≤ 2 * |T| := mul_le_mul_of_nonneg_right hz2.le (abs_nonneg T)
    have hexp_le : (z * T - (k.1.im * y.1 + k.2.im * y.2) + (k'.1.im * y'.1 + k'.2.im * y'.2)) +
        (-3 * fourDiam (pairCoords T u v X y y')) ≤
        -(1 / 4 : ℝ) * |T| + (-(1 / 8 : ℝ) * norm2 y + -(1 / 8 : ℝ) * norm2 y') + -(3 / 8 : ℝ) * norm2 X := by
      nlinarith [hcs1, hcs2, hk, hk', hzT, hT_le, hX_le, hY_le, hy1, hy2]
    have hmul_e : Real.exp (z * T - (k.1.im * y.1 + k.2.im * y.2) + (k'.1.im * y'.1 + k'.2.im * y'.2)) *
        Real.exp (-3 * fourDiam (pairCoords T u v X y y')) =
        Real.exp ((z * T - (k.1.im * y.1 + k.2.im * y.2) + (k'.1.im * y'.1 + k'.2.im * y'.2)) +
          (-3 * fourDiam (pairCoords T u v X y y'))) := (Real.exp_add _ _).symm
    have hrhs_e : Real.exp (-(1 / 4 : ℝ) * |T| + (-(1 / 8 : ℝ) * norm2 y + -(1 / 8 : ℝ) * norm2 y') +
        -(3 / 8 : ℝ) * norm2 X) =
        (Real.exp (-(1 / 4 : ℝ) * |T|) * (Real.exp (-(1 / 8 : ℝ) * norm2 y) * Real.exp (-(1 / 8 : ℝ) * norm2 y'))) *
          Real.exp (-(3 / 8 : ℝ) * norm2 X) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add]
    calc _ ≤ Real.exp (z * T - (k.1.im * y.1 + k.2.im * y.2) + (k'.1.im * y'.1 + k'.2.im * y'.2)) *
            (C_U * Real.exp (-3 * fourDiam (pairCoords T u v X y y'))) := by gcongr
      _ = C_U * (Real.exp (z * T - (k.1.im * y.1 + k.2.im * y.2) + (k'.1.im * y'.1 + k'.2.im * y'.2)) *
            Real.exp (-3 * fourDiam (pairCoords T u v X y y'))) := by ring
      _ = C_U * Real.exp ((z * T - (k.1.im * y.1 + k.2.im * y.2) + (k'.1.im * y'.1 + k'.2.im * y'.2)) +
            (-3 * fourDiam (pairCoords T u v X y y'))) := by rw [hmul_e]
      _ ≤ C_U * Real.exp (-(1 / 4 : ℝ) * |T| + (-(1 / 8 : ℝ) * norm2 y + -(1 / 8 : ℝ) * norm2 y') +
            -(3 / 8 : ℝ) * norm2 X) := by gcongr
      _ = _ := by rw [hrhs_e]
  have hLHS : (∫ p : ℝ × Vec2 × Vec2,
      Complex.exp ((z : ℂ) * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) -
        Complex.I * cdot2 k' (ofRealVec2 p.2.2)) * fixedDiskCT fc.Uj_dens p.1 P u p.2.1 v p.2.2) =
      ∫ x : (ℝ × Vec2 × Vec2) × Vec2, G x := by
    symm
    rw [Measure.volume_eq_prod, integral_prod _ hG_int]
    symm
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only [fixedDiskCT]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    dsimp only [G]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  let G2 : ℝ × Vec2 × Vec2 × Vec2 → ℂ := fun b =>
    Complex.exp ((z : ℂ) * (b.1 : ℂ) - Complex.I * ((dot2 P b.2.1 : ℝ) : ℂ) +
      Complex.I * cdot2 k (ofRealVec2 b.2.2.1) - Complex.I * cdot2 k' (ofRealVec2 b.2.2.2)) *
    (fc.Uj_dens (pairCoordsDiffFun ((b.1, u, v), (b.2.1, b.2.2.1, b.2.2.2))) : ℂ)
  have hG2_int : Integrable G2 volume := by
    have hcomp : Integrable (G2 ∘ lszInnerSwapEquiv) volume := hG_int
    exact (measurePreserving_lszInnerSwapEquiv.integrable_comp_emb lszInnerSwapEquiv.measurableEmbedding).mp hcomp
  rw [hLHS, show (∫ x, G x) = ∫ b, G2 b from
    measurePreserving_lszInnerSwapEquiv.integral_comp lszInnerSwapEquiv.measurableEmbedding G2]
  unfold JSliceEuclidean
  rw [Measure.volume_eq_prod, integral_prod _ hG2_int]
  refine integral_congr_ae (hG2_int.prod_right_ae.mono fun T hT => ?_)
  dsimp only
  rw [Measure.volume_eq_prod, integral_prod _ hT]
  refine integral_congr_ae (hT.prod_right_ae.mono fun X hX => ?_)
  dsimp only
  rw [Measure.volume_eq_prod, integral_prod _ hX]

private lemma witness_projGaps_sum_le_fourDiam (e : Vec3) (he : normSq3 e = 1) (x : Fin 4 → Vec3) :
    let g := projGaps e x
    g.1 + g.2.1 + g.2.2 ≤ fourDiam x := by
  have hcs : ∀ a b : Vec3, dot3 e a - dot3 e b ≤ dist3 a b := by
    intro a b
    have hsub : dot3 e a - dot3 e b = dot3 e (sub3 a b) := by unfold dot3 sub3; ring
    rw [hsub]
    have hsq : (dot3 e (sub3 a b)) ^ 2 ≤ normSq3 e * normSq3 (sub3 a b) := by
      unfold normSq3 dot3
      nlinarith [sq_nonneg (e.1 * (sub3 a b).2.1 - e.2.1 * (sub3 a b).1),
        sq_nonneg (e.1 * (sub3 a b).2.2 - e.2.2 * (sub3 a b).1),
        sq_nonneg (e.2.1 * (sub3 a b).2.2 - e.2.2 * (sub3 a b).2.1)]
    rw [he, one_mul] at hsq
    unfold dist3 norm3
    exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
  have hd : ∀ i j : Fin 4, dist3 (x i) (x j) ≤ fourDiam x := by
    intro i j
    have hsym : ∀ a b : Vec3, dist3 a b = dist3 b a := fun a b => by
      unfold dist3 norm3 normSq3 dot3 sub3; congr 1; ring
    have hself : ∀ a : Vec3, dist3 a a = 0 := fun a => by
      unfold dist3 norm3 normSq3 dot3 sub3; simp
    have hd_nn : 0 ≤ fourDiam x := by
      unfold fourDiam
      exact le_trans (Real.sqrt_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hself, hd_nn] <;>
      unfold fourDiam <;>
      first
      | exact le_trans (le_max_left _ _) (le_max_left _ _)
      | exact le_trans (le_max_right _ _) (le_max_left _ _)
      | exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      | exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      | exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      | exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      | (rw [hsym]; exact le_trans (le_max_left _ _) (le_max_left _ _))
      | (rw [hsym]; exact le_trans (le_max_right _ _) (le_max_left _ _))
      | (rw [hsym]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      | (rw [hsym]; exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      | (rw [hsym]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      | (rw [hsym]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  dsimp only [projGaps, sort4]
  have hsum :
      (min (max (min (dot3 e (x 0)) (dot3 e (x 1))) (min (dot3 e (x 2)) (dot3 e (x 3))))
           (min (max (dot3 e (x 0)) (dot3 e (x 1))) (max (dot3 e (x 2)) (dot3 e (x 3)))) -
       min (min (dot3 e (x 0)) (dot3 e (x 1))) (min (dot3 e (x 2)) (dot3 e (x 3)))) +
      (max (max (min (dot3 e (x 0)) (dot3 e (x 1))) (min (dot3 e (x 2)) (dot3 e (x 3))))
           (min (max (dot3 e (x 0)) (dot3 e (x 1))) (max (dot3 e (x 2)) (dot3 e (x 3)))) -
       min (max (min (dot3 e (x 0)) (dot3 e (x 1))) (min (dot3 e (x 2)) (dot3 e (x 3))))
           (min (max (dot3 e (x 0)) (dot3 e (x 1))) (max (dot3 e (x 2)) (dot3 e (x 3))))) +
      (max (max (dot3 e (x 0)) (dot3 e (x 1))) (max (dot3 e (x 2)) (dot3 e (x 3))) -
       max (max (min (dot3 e (x 0)) (dot3 e (x 1))) (min (dot3 e (x 2)) (dot3 e (x 3))))
           (min (max (dot3 e (x 0)) (dot3 e (x 1))) (max (dot3 e (x 2)) (dot3 e (x 3))))) =
      max (max (dot3 e (x 0)) (dot3 e (x 1))) (max (dot3 e (x 2)) (dot3 e (x 3))) -
      min (min (dot3 e (x 0)) (dot3 e (x 1))) (min (dot3 e (x 2)) (dot3 e (x 3))) := by ring
  rw [hsum]
  have hbound : ∀ i j : Fin 4, dot3 e (x i) - dot3 e (x j) ≤ fourDiam x := fun i j =>
    le_trans (hcs (x i) (x j)) (hd i j)
  have h01 := hbound 0 1; have h02 := hbound 0 2; have h03 := hbound 0 3
  have h10 := hbound 1 0; have h12 := hbound 1 2; have h13 := hbound 1 3
  have h20 := hbound 2 0; have h21 := hbound 2 1; have h23 := hbound 2 3
  have h30 := hbound 3 0; have h31 := hbound 3 1; have h32 := hbound 3 2
  have h00 := hbound 0 0; have h11 := hbound 1 1; have h22 := hbound 2 2; have h33 := hbound 3 3
  rw [sub_le_comm]
  simp only [le_min_iff, sub_le_iff_le_add, max_le_iff]
  refine ⟨⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
           ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩,
          ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
           ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩⟩

private lemma witness_projGaps_nonneg (e : Vec3) (x : Fin 4 → Vec3) :
    let g := projGaps e x
    0 ≤ g.1 ∧ 0 ≤ g.2.1 ∧ 0 ≤ g.2.2 := by
  dsimp only [projGaps, sort4]
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_nonneg]; exact le_min (le_trans (min_le_left _ _) (le_max_left _ _))
      (le_min (le_trans (min_le_left _ _) (min_le_max)) (le_trans (min_le_right _ _) (min_le_max)))
  · rw [sub_nonneg]; exact min_le_max
  · rw [sub_nonneg]; exact max_le
      (max_le (le_trans min_le_max (le_max_left _ _)) (le_trans min_le_max (le_max_right _ _)))
      (le_trans (min_le_left _ _) (le_max_left _ _))

private noncomputable def witnessDelta8 : ℝ :=
  (sec6_lsz_kernel_holo_and_bound.2 1 (1 / 8) zero_lt_one (by norm_num)).choose

private noncomputable def witnessCL8 : ℝ :=
  (sec6_lsz_kernel_holo_and_bound.2 1 (1 / 8) zero_lt_one (by norm_num)).choose_spec.choose

private lemma witnessDelta8_spec :
    0 < witnessDelta8 ∧ 0 < witnessCL8 ∧
      ∀ (z ω₁ ω₂ : ℂ) (r : ℝ),
        ‖z - (2 * (1 : ℝ) : ℂ)‖ < witnessDelta8 →
        ‖ω₁ - (1 : ℂ)‖ < witnessDelta8 → ‖ω₂ - (1 : ℂ)‖ < witnessDelta8 →
        ‖lszKernelL z ω₁ ω₂ r‖ ≤ witnessCL8 * (1 + |r|) * Real.exp ((1 / 8 : ℝ) * |r|) :=
  (sec6_lsz_kernel_holo_and_bound.2 1 (1 / 8) zero_lt_one (by norm_num)).choose_spec.choose_spec

private noncomputable def witnessROmega8 : ℝ :=
  (sec6_comega_near_rest zero_lt_one witnessDelta8_spec.1).choose

private lemma witnessROmega8_spec :
    0 < witnessROmega8 ∧
      ∀ (P : Vec2) (k : CVec2), norm2 P < witnessROmega8 → cnorm2 k < witnessROmega8 →
        ‖comegaPlus 1 P k - (1 : ℂ)‖ < witnessDelta8 ∧ ‖comegaMinus 1 P k - (1 : ℂ)‖ < witnessDelta8 ∧
        comegaPlus 1 P k ≠ 0 ∧ comegaMinus 1 P k ≠ 0 :=
  (sec6_comega_near_rest zero_lt_one witnessDelta8_spec.1).choose_spec

theorem nonvacuity_parts_B (fc : FourCurrentSystem) (hfc_m : fc.m = 1)
    (hfc_M : fc.source.M = 5 / 2)
    (hfc_Uj_diam : ∃ C_U : ℝ, 0 < C_U ∧ ∀ u : Vec3 × Vec3 × Vec3,
      |fc.Uj_dens u| ≤ C_U * Real.exp (-3 * fourDiam (fourVec0 u)))
    (_hfc_intJ : ∀ z e, 0 < z → z < 2 → onUnitCircle e → fc.intJ z e = -2)
    (_hfc_Uj_int : ∀ z e, 0 < z → z < 2 → onUnitCircle e →
      let q := subthresholdMomenta fc.m z e
      Integrable (fun u : Vec3 × Vec3 × Vec3 =>
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * fc.Uj_dens u) volume) :
    Nonempty OddSpectrumSystem ∧ Nonempty FixedDiskSystem ∧ Nonempty LSZDoubleSystem :=
  ⟨⟨witnessOddSpectrum⟩, ⟨witnessFixedDiskOf fc hfc_m hfc_M hfc_Uj_diam⟩,
   ⟨witnessLSZDoubleOf fc hfc_m hfc_M hfc_Uj_diam⟩⟩

end IsingNontrivialScattering.Proofs
