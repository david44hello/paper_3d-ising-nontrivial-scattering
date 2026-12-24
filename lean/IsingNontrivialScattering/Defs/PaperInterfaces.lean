-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import IsingNontrivialScattering.Defs.Main
public import IsingNontrivialScattering.Defs.Core
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Order.Filter.AtTopBot.Basic
@[expose] public section
namespace IsingNontrivialScattering
open scoped BigOperators ContDiff Classical Matrix
open Filter Topology MeasureTheory
def torusFlipSlice {nx ny : ℕ} (σ : TorusSlice nx ny) : TorusSlice nx ny := fun p => !σ p
def rowChainSub {nx ny n : ℕ} (start len : ℕ) (h : start + len ≤ n) (σ : Fin (n + 1) → TorusSlice nx ny) : Fin (len + 1) → TorusSlice nx ny := fun i => σ ⟨start + i.1, by omega⟩
def rowChainRev {nx ny m : ℕ} (σ : Fin (m + 1) → TorusSlice nx ny) : Fin (m + 1) → TorusSlice nx ny := fun i => σ i.rev
noncomputable def rowChainReflectedLeft (nx ny : ℕ) (β : ℝ) (ψ₀ : TorusSlice nx ny → ℝ) (m k : ℕ) (f : (Fin (m + 1) → TorusSlice nx ny) → ℝ) : ℝ := rowChainExpect nx ny β ψ₀ (m + k + m) fun σ => f (rowChainSub 0 m (by omega) σ) * f (rowChainRev (rowChainSub (m + k) m (by omega) σ))
noncomputable def rowChainReflectedRight (nx ny : ℕ) (β : ℝ) (ψ₀ : TorusSlice nx ny → ℝ) (m k : ℕ) (f : (Fin (m + 1) → TorusSlice nx ny) → ℝ) : ℝ := rowChainExpect nx ny β ψ₀ (m + k + m) fun σ => f (rowChainRev (rowChainSub 0 m (by omega) σ)) * f (rowChainSub (m + k) m (by omega) σ)
abbrev OddSpectrumSystem.ι (S : OddSpectrumSystem) (R : ℝ) (j : ℕ) : Type := TorusSpecIdx (Nat.floor R * 2 ^ j) (Nat.floor R * 2 ^ j) (S.β R)
noncomputable def OddSpectrumSystem.parity (S : OddSpectrumSystem) (R : ℝ) (j : ℕ) : S.ι R j → SpinParity := torusSpecParity
noncomputable def OddSpectrumSystem.energy (S : OddSpectrumSystem) (R : ℝ) (j : ℕ) : S.ι R j → ℝ := torusSpecEnergy (Nat.floor R) (Nat.floor R * 2 ^ j) (Nat.floor R * 2 ^ j) (S.β R)
noncomputable def OddSpectrumSystem.oddCount (S : OddSpectrumSystem) (R : ℝ) (j : ℕ) (z : ℝ) : ℝ := (oddCountFin (S.parity R j) (S.energy R j) z : ℝ)
noncomputable def PairSpectralLimit.WNorm {S : FixedDiskSystem} {SL : SourceSlabLimit S.fourCurrent.source} (PS : PairSpectralLimit S SL) (s : ℝ) (y : Vec2) : ℝ :=
  let a := |s| / 2 + 2
  Real.sqrt (∫ q in Set.Icc (2 * S.m) S.B ×ˢ ball2 S.rP, Real.exp (2 * a * q.1) ∂(PS.ν a s y))
noncomputable def FixedDiskSystem.DT_TV (S : FixedDiskSystem) (T s : ℝ) (y : Vec2) (s' : ℝ) (y' : Vec2) : ℝ := ∫ P : Vec2, ‖S.d_T T P s y s' y'‖ ∂S.μ_R
lemma LSZDoubleSystem.hm_eq (S : LSZDoubleSystem) : S.fourCurrent.m = S.m := S.fixedDisk.hfc_m
lemma LSZDoubleSystem.hB_gt (S : LSZDoubleSystem) : 2 * S.m < S.B := S.fixedDisk.hB_lower
end IsingNontrivialScattering
