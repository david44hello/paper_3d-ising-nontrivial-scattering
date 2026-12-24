-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import IsingNontrivialScattering.Defs.Main
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Basic
@[expose] public section
namespace IsingNontrivialScattering
noncomputable section
open scoped BigOperators
open MeasureTheory
def fourVec0 (u : Vec3 × Vec3 × Vec3) : Fin 4 → Vec3
  | ⟨0, _⟩ => u.1 | ⟨1, _⟩ => u.2.1 | ⟨2, _⟩ => u.2.2 | ⟨3, _⟩ => (0, 0, 0)
def antipodalClosure (U : Set UnitCircle) : Set UnitCircle := U ∪ antipodal '' U
def spinMonomial {V : Type*} (A : Finset V) (σ : V → Bool) : ℝ := ∏ x ∈ A, spinVal (σ x)
def isingZ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (u v : E → V) (β : E → ℝ) (A : Finset V) : ℝ := ∑ σ : V → Bool, spinMonomial A σ * isingWeight u v β σ
def isingExpect {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (u v : E → V) (β : E → ℝ) (A : Finset V) : ℝ := isingZ u v β A / isingZ u v β ∅
def isingCov {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (u v : E → V) (β : E → ℝ) (A B : Finset V) : ℝ := isingExpect u v β (A ∪ B) - isingExpect u v β A * isingExpect u v β B
def parityAdd : SpinParity → SpinParity → SpinParity
  | .even, p => p | .odd, .even => .odd | .odd, .odd => .even
def quadParity (p₁ p₂ p₃ p₄ : SpinParity) : SpinParity := parityAdd (parityAdd p₁ p₂) (parityAdd p₃ p₄)
def binomFilter (D j0 : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.Icc j0 D, (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j)
def traceR0 {ι : Type*} [Fintype ι] (energy : ι → ℝ) (t : ℕ) : ℝ := ∑ i : ι, Real.exp (-(t : ℝ) * energy i)
def traceR1 {ι : Type*} [Fintype ι] (parity : ι → SpinParity) (energy : ι → ℝ) (t : ℕ) : ℝ := ∑ i : ι, (if parity i = .even then (1 : ℝ) else -1) * Real.exp (-(t : ℝ) * energy i)
def oddCountFin {ι : Type*} [Fintype ι] (parity : ι → SpinParity) (energy : ι → ℝ) (z : ℝ) : ℕ := (Finset.univ.filter fun i : ι => parity i = .odd ∧ energy i ≤ z).card
/-! ### Section 3: Filter Polynomial, Pair Coordinates, Jacobian, Diameter, and Ordered Gaps -/
def filterPoly (m : ℝ) (D : Finset ℝ) (r : ℝ) : ℝ := ∏ l ∈ D, (r + l ^ 2) / (l ^ 2 - m ^ 2)
def pairCoordsTimeDiffMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![-1, -1 / 2, 1 / 2; -1, 1 / 2, 1 / 2; 0, 0, 1]
def pairCoordsSpaceDiffMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 1 / 2, 1 / 2; -1, -1 / 2, 1 / 2; 0, 0, 1]
def pairCoordsDiffMatrix9 : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun i j => if hi : i.1 < 3 then if hj : j.1 < 3 then pairCoordsTimeDiffMatrix ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else if hi2 : i.1 < 6 then if hj2 : 3 ≤ j.1 ∧ j.1 < 6 then pairCoordsSpaceDiffMatrix ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩ else 0 else if hj3 : 6 ≤ j.1 then pairCoordsSpaceDiffMatrix ⟨i.1 - 6, by omega⟩ ⟨j.1 - 6, by omega⟩ else 0
def transformExponent (z : ℂ) (P : Vec2) (k k' : CVec2) (T : ℝ) (X y y' : Vec2) : ℂ := z * (T : ℂ) - Complex.I * ((dot2 P X : ℝ) : ℂ) + Complex.I * cdot2 k (ofRealVec2 y) - Complex.I * cdot2 k' (ofRealVec2 y')
def ampConv4 (K : Vec3 → ℝ) (D_dens : Vec3 × Vec3 × Vec3 → ℝ) (u : Vec3 × Vec3 × Vec3) : ℝ := ∫ y : Vec3 × Vec3 × Vec3 × Vec3, K y.1 * K y.2.1 * K y.2.2.1 * K y.2.2.2 * D_dens (sub3 u.1 (sub3 y.1 y.2.2.2), sub3 u.2.1 (sub3 y.2.1 y.2.2.2), sub3 u.2.2 (sub3 y.2.2.1 y.2.2.2))
def oddClip (D r : ℝ) : ℝ := max (-D) (min D r)
def activeCut (g : ℝ) : ℝ := if 4 < g then g - 4 else 0
def interiorCount (g₁ g₂ g₃ : ℝ) : ℕ := (if 4 < g₁ ∧ (4 < g₂ ∨ 4 < g₃) then 1 else 0) + (if (4 < g₁ ∨ 4 < g₂) ∧ 4 < g₃ then 1 else 0)
def interiorClip {Ω : Type*} (D g₁ g₂ g₃ : ℝ) (a : Fin 4 → Ω → ℝ) : Fin 4 → Ω → ℝ
  | ⟨0, _⟩ => a 0 | ⟨3, _⟩ => a 3
  | ⟨1, _⟩ => if 4 < g₁ ∧ (4 < g₂ ∨ 4 < g₃) then fun ω => oddClip D (a 1 ω) else a 1
  | ⟨2, _⟩ => if (4 < g₁ ∨ 4 < g₂) ∧ 4 < g₃ then fun ω => oddClip D (a 2 ω) else a 2
def cubeLaplace (G : Vec3 → ℝ) (r : ℝ) (a : Vec3) : ℝ := ∫ x in cube3 r, Real.exp (dot3 a x) * G x
def cubeConv (G : Vec3 → ℝ) (N : ℝ) (a : Vec3) (u : Vec3) : ℝ := ∫ x in cube3 N, G (sub3 u x) * Real.exp (dot3 a x)
def cubeH (G : Vec3 → ℝ) (q : Fin 4 → Vec3) (N : ℝ) (i j : Fin 4) (u v : Vec3) : ℝ := cubeConv G N (q i) u * cubeConv G N (q j) v + cubeConv G N (q i) v * cubeConv G N (q j) u
def cubePairingH (G : Vec3 → ℝ) (q : Fin 4 → Vec3) (N : ℝ) (u v : Vec3) : Pairing4 → ℝ
  | .p12_34 => cubeH G q N 0 1 u v * cubeH G q N 2 3 u v
  | .p13_24 => cubeH G q N 0 2 u v * cubeH G q N 1 3 u v
  | .p14_23 => cubeH G q N 0 3 u v * cubeH G q N 1 2 u v
def cubeDN (D_dens : Vec3 × Vec3 × Vec3 → ℝ) (q : Fin 4 → Vec3) (N : ℝ) : ℝ := ∫ x4 in cube3 N, ∫ u in cube3 N ×ˢ (cube3 N ×ˢ cube3 N), D_dens (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4) * Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2 + dot3 (q 3) x4)
def cubeRN (pairings : Finset Pairing4) (G : Vec3 → ℝ) (q : Fin 4 → Vec3) (N : ℝ) : ℝ := ∑ π ∈ pairings, ∫ u in cube3 N, ∫ v in cube3 N, (G (sub3 u v)) ^ 2 * cubePairingH G q N u v π
def intJConcrete (m z : ℝ) (e : Vec2) (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ) : ℝ := ∫ p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2), Real.exp (z * p.1.1 - subthresholdKappa m z * dot2 e p.2.2.1 + subthresholdKappa m z * dot2 e p.2.2.2) * Uj_dens (pairCoordsDiffFun p)
def latConv {Λ : Type*} [Fintype Λ] (G : Λ → Λ → ℝ) (f : Λ → ℝ) (u : Λ) : ℝ := ∑ x : Λ, G u x * f x
def latH {Λ : Type*} [Fintype Λ] (G : Λ → Λ → ℝ) (f : Fin 4 → Λ → ℝ) (i j : Fin 4) (u v : Λ) : ℝ := latConv G (f i) u * latConv G (f j) v + latConv G (f i) v * latConv G (f j) u
def latPairingH {Λ : Type*} [Fintype Λ] (G : Λ → Λ → ℝ) (f : Fin 4 → Λ → ℝ) (u v : Λ) : Pairing4 → ℝ
  | .p12_34 => latH G f 0 1 u v * latH G f 2 3 u v
  | .p13_24 => latH G f 0 2 u v * latH G f 1 3 u v
  | .p14_23 => latH G f 0 3 u v * latH G f 1 2 u v
def laplaceRemainder {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (D_T : ℝ → ℝ → Vec2 → ℝ → Vec2 → V) (z : ℂ) (s : ℝ) (k : CVec2) (s' : ℝ) (k' : CVec2) : V := ∫ p : ℝ × Vec2 × Vec2, Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) - Complex.I * cdot2 k' (ofRealVec2 p.2.2)) • D_T p.1 s p.2.1 s' p.2.2
def fourierSpectral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (mu : ℝ → ℝ → Vec2 → ℝ → Vec2 → V) (E : ℝ) (s : ℝ) (k : CVec2) (s' : ℝ) (k' : CVec2) : V := ∫ p : Vec2 × Vec2, Complex.exp (Complex.I * cdot2 k (ofRealVec2 p.1) - Complex.I * cdot2 k' (ofRealVec2 p.2)) • mu E s p.1 s' p.2
def cauchySpectral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (m B : ℝ) (μ_E : Measure ℝ) (mu : ℝ → ℝ → Vec2 → ℝ → Vec2 → V) (z : ℂ) (s : ℝ) (k : CVec2) (s' : ℝ) (k' : CVec2) : V := ∫ E in Set.Icc (2 * m) B, ((E : ℂ) - z)⁻¹ • fourierSpectral mu E s k s' k' ∂μ_E
/-! ### Section 6: External-Derivative Kernel `L_z(r)`, Oscillatory Transform, Boost, Strip, Slit Disk -/
def oscFourier (a : ℝ → ℂ) (ξ : ℝ) : ℂ := ∫ r : ℝ, Complex.exp (-(Complex.I * (r : ℂ) * (ξ : ℂ))) * a r
def poleMinus1D (a : ℝ → ℂ) (τ : ℝ) : ℂ := Complex.I * ∫ ξ in Set.Ioi (-τ), oscFourier a ξ
def polePlus1D (a : ℝ → ℂ) (τ : ℝ) : ℂ := -Complex.I * ∫ ξ in Set.Ioi τ, oscFourier a (-ξ)
def poleMinus2D (b : ℝ × ℝ → ℂ) (τ : ℝ) : ℂ := poleMinus1D (fun r => poleMinus1D (fun r' => b (r, r')) τ) τ
def polePlus2D (b : ℝ × ℝ → ℂ) (τ : ℝ) : ℂ := polePlus1D (fun r => polePlus1D (fun r' => b (r, r')) τ) τ
def complexStrip (δ : ℝ) : Set ℂ := { w : ℂ | |w.im| < δ }
def boostK (m u : ℝ) (P n : Vec2) : Vec2 :=
  let w := boostW u P; let rad := Real.sqrt (w ^ 2 / 4 - m ^ 2)
  let coeff := dot2 P n / (w * (u + w)); (rad * (n.1 + coeff * P.1), rad * (n.2 + coeff * P.2))
def boostKSub (m z : ℝ) (P e : Vec2) : CVec2 :=
  let w := Real.sqrt (z ^ 2 - normSq2 P); let κ := Real.sqrt (m ^ 2 - w ^ 2 / 4); let c := dot2 P e / (w * (z + w))
  (Complex.I * (κ : ℂ) * ((e.1 + c * P.1 : ℝ) : ℂ), Complex.I * (κ : ℂ) * ((e.2 + c * P.2 : ℝ) : ℂ))
def JSliceEuclidean (z : ℝ) (P : Vec2) (k k' : CVec2) (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ) (s s' : ℝ) : ℂ := ∫ T : ℝ, ∫ X : Vec2, ∫ y : Vec2, ∫ y' : Vec2, Complex.exp ((z : ℂ) * (T : ℂ) - Complex.I * ((dot2 P X : ℝ) : ℂ) + Complex.I * cdot2 k (ofRealVec2 y) - Complex.I * cdot2 k' (ofRealVec2 y')) * (Uj_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y'))) : ℂ)
def cauchySub4 {Q : Type*} [MeasurableSpace Q] (μ : Measure Q) (R : ℝ) (ρ : Q → CVec2 → CVec2 → ℂ) (φ : Q → ℂ) (k k' : Q → CVec2) : ℂ := ((2 * Real.pi * Complex.I) ^ 4)⁻¹ * ∮ ζ₁ in C(0, R), ∮ ζ₂ in C(0, R), ∮ ζ₃ in C(0, R), ∮ ζ₄ in C(0, R), ∫ q : Q, φ q * ρ q (ζ₁, ζ₂) (ζ₃, ζ₄) / ((ζ₁ - (k q).1) * (ζ₂ - (k q).2) * (ζ₃ - (k' q).1) * (ζ₄ - (k' q).2)) ∂μ
def SeparateHolo4 (r₀ : ℝ) (f : CVec2 → CVec2 → ℂ) : Prop := (∀ k2 k1' k2' : ℂ, DifferentiableOn ℂ (fun ζ => f (ζ, k2) (k1', k2')) {ζ : ℂ | cnorm2 (ζ, k2) < r₀ ∧ cnorm2 (k1', k2') < r₀}) ∧ (∀ k1 k1' k2' : ℂ, DifferentiableOn ℂ (fun ζ => f (k1, ζ) (k1', k2')) {ζ : ℂ | cnorm2 (k1, ζ) < r₀ ∧ cnorm2 (k1', k2') < r₀}) ∧ (∀ k1 k2 k2' : ℂ, DifferentiableOn ℂ (fun ζ => f (k1, k2) (ζ, k2')) {ζ : ℂ | cnorm2 (k1, k2) < r₀ ∧ cnorm2 (ζ, k2') < r₀}) ∧ (∀ k1 k2 k1' : ℂ, DifferentiableOn ℂ (fun ζ => f (k1, k2) (k1', ζ)) {ζ : ℂ | cnorm2 (k1, k2) < r₀ ∧ cnorm2 (k1', ζ) < r₀})
end
end IsingNontrivialScattering
