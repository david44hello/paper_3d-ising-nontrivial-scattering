-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section

/-!
# Two-particle scattering in 3D Ising field theory: the twelve main theorems

Definitions used in the statements, followed by the statements. Only Mathlib is imported. `section Core` and
`section Lattice` hold concrete definitions. `section Inputs` holds the input structures: each field is an assumed
property of the 3D Ising scaling limit, with its source in the comments and in WHAT_TO_READ.md, Section 3.

The theorems are about every system with the listed properties. That the scaling limit of the 3D Ising model has them
is the content of two earlier preprints by the same author (Zenodo 25438018, 25438636), of Huang (Hexagon 2612.02399v2), of the
literature on reconstruction and of the steps of the paper that the guide lists. Lean does not construct this limit here. Two inputs are
assumed starting points of main results, `hsub_id` and `hW_product_limit`. `LSZDoubleSystem` is not an input: the theorems construct it.
-/

namespace IsingNontrivialScattering

section Core
noncomputable section
open scoped BigOperators
open MeasureTheory
/-! ### Euclidean and Complex Spatial Vectors (Sections 1, 3–6) -/
abbrev Vec2 := ℝ × ℝ
abbrev Vec3 := ℝ × ℝ × ℝ
abbrev CVec2 := ℂ × ℂ
def dot2 (x y : Vec2) : ℝ := x.1 * y.1 + x.2 * y.2
def normSq2 (x : Vec2) : ℝ := dot2 x x
def norm2 (x : Vec2) : ℝ := Real.sqrt (normSq2 x)
def add2 (x y : Vec2) : Vec2 := (x.1 + y.1, x.2 + y.2)
def sub2 (x y : Vec2) : Vec2 := (x.1 - y.1, x.2 - y.2)
def neg2 (x : Vec2) : Vec2 := (-x.1, -x.2)
def smul2 (r : ℝ) (x : Vec2) : Vec2 := (r * x.1, r * x.2)
def dot3 (x y : Vec3) : ℝ := x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2
def normSq3 (x : Vec3) : ℝ := dot3 x x
def norm3 (x : Vec3) : ℝ := Real.sqrt (normSq3 x)
def add3 (x y : Vec3) : Vec3 := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
def sub3 (x y : Vec3) : Vec3 := (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)
def neg3 (x : Vec3) : Vec3 := (-x.1, -x.2.1, -x.2.2)
def smul3 (r : ℝ) (x : Vec3) : Vec3 := (r * x.1, r * x.2.1, r * x.2.2)
def dist3 (x y : Vec3) : ℝ := norm3 (sub3 x y)
def cdot2 (x y : CVec2) : ℂ := x.1 * y.1 + x.2 * y.2
def ofRealVec2 (x : Vec2) : CVec2 := ((x.1 : ℂ), (x.2 : ℂ))
def imNorm2 (k : CVec2) : ℝ := norm2 (k.1.im, k.2.im)
def cnorm2 (k : CVec2) : ℝ := Real.sqrt (Complex.normSq k.1 + Complex.normSq k.2)
def ball2 (r : ℝ) : Set Vec2 := { P : Vec2 | norm2 P < r }
def onUnitCircle (n : Vec2) : Prop := normSq2 n = 1
abbrev UnitCircle := { n : Vec2 // onUnitCircle n }
def antipodal (n : UnitCircle) : UnitCircle := ⟨neg2 n.1, by change (-n.1.1) * (-n.1.1) + (-n.1.2) * (-n.1.2) = 1; rw [neg_mul_neg, neg_mul_neg]; exact n.2⟩
def DisjointModAntipodal (U V : Set UnitCircle) : Prop := ∀ n ∈ U, n ∉ V ∧ antipodal n ∉ V
def thetaToUnit (θ : ℝ) : UnitCircle := ⟨(Real.cos θ, Real.sin θ), by change Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1; rw [← sq, ← sq]; exact Real.cos_sq_add_sin_sq θ⟩
/-! ### Section 2: Finite-Graph Ising, Spin-Flip Parity, Continuum Kinematics & Pushforwards -/
def spinVal (b : Bool) : ℝ := if b then 1 else -1
def isingWeight {V E : Type*} [Fintype E] (u v : E → V) (β : E → ℝ) (σ : V → Bool) : ℝ := ∏ e : E, Real.exp (β e * (spinVal (σ (u e)) * spinVal (σ (v e))))
def torusIsingZ (nx ny nz : ℕ) (seam : Bool) (β : ℝ) : ℝ := if h : 1 ≤ nx ∧ 1 ≤ ny ∧ 1 ≤ nz then ∑ σ : (Fin nx × Fin ny × Fin nz) → Bool,
    (∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz, Real.exp (β * (spinVal (σ (a, b, c)) * spinVal (σ (⟨(a.1 + 1) % nx,
    Nat.mod_lt _ h.1⟩, b, c))))) * (∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz, Real.exp (β * (spinVal (σ (a, b, c)) *
    spinVal (σ (a, ⟨(b.1 + 1) % ny, Nat.mod_lt _ h.2.1⟩, c))))) * (∏ a : Fin nx, ∏ b : Fin ny, ∏ c : Fin nz,
    Real.exp ((if seam && (c.1 + 1 = nz) then -1 else 1) * β * (spinVal (σ (a, b, c)) * spinVal (σ (a, b, ⟨(c.1 + 1) % nz,
    Nat.mod_lt _ h.2.2⟩))))) else 0
inductive SpinParity | even | odd deriving DecidableEq
def FiniteIsolatedShells (spec : Set ℝ) (mult : ℝ → ℕ∞) (b : ℝ) : Prop := Set.Finite (spec ∩ Set.Iic b) ∧ ∀ μ ∈ spec ∩ Set.Iic b, (∃ δ : ℝ, 0 < δ ∧ ∀ μ' ∈ spec, |μ' - μ| < δ → μ' = μ) ∧ mult μ < ⊤
def omega (m : ℝ) (p : Vec2) : ℝ := Real.sqrt (m ^ 2 + normSq2 p)
def twoParticleInvMass (m : ℝ) (p₁ p₂ : Vec2) : ℝ := Real.sqrt ((omega m p₁ + omega m p₂) ^ 2 - normSq2 (add2 p₁ p₂))
def threeParticleInvMass (m : ℝ) (p₁ p₂ p₃ : Vec2) : ℝ := Real.sqrt ((omega m p₁ + omega m p₂ + omega m p₃) ^ 2 - normSq2 (add2 (add2 p₁ p₂) p₃))
def gaussDensity2 (p : Vec2 × Vec2) : ℝ := Real.exp (-normSq2 p.1 - normSq2 p.2)
def gaussMeasure2 : Measure (Vec2 × Vec2) := volume.withDensity fun p => ENNReal.ofReal (gaussDensity2 p)
def gaussDensity3 (p : Vec2 × Vec2 × Vec2) : ℝ := Real.exp (-normSq2 p.1 - normSq2 p.2.1 - normSq2 p.2.2)
def gaussMeasure3 : Measure (Vec2 × Vec2 × Vec2) := volume.withDensity fun p => ENNReal.ofReal (gaussDensity3 p)
def evenPushforwardMeasure (m : ℝ) : Measure ℝ := Measure.map (fun p : Vec2 × Vec2 => twoParticleInvMass m p.1 p.2) gaussMeasure2
def oddPushforwardMeasure (m : ℝ) : Measure ℝ := Measure.map (fun p : Vec2 × Vec2 × Vec2 => threeParticleInvMass m p.1 p.2.1 p.2.2) gaussMeasure3
def pairCoords (T s s' : ℝ) (X y y' : Vec2) : Fin 4 → Vec3
  | ⟨0, _⟩ => (-T / 2 - s / 2, -X.1 / 2 + y.1 / 2, -X.2 / 2 + y.2 / 2)
  | ⟨1, _⟩ => (-T / 2 + s / 2, -X.1 / 2 - y.1 / 2, -X.2 / 2 - y.2 / 2)
  | ⟨2, _⟩ => (T / 2 + s' / 2, X.1 / 2 + y'.1 / 2, X.2 / 2 + y'.2 / 2)
  | ⟨3, _⟩ => (T / 2 - s' / 2, X.1 / 2 - y'.1 / 2, X.2 / 2 - y'.2 / 2)
def fourDiam (x : Fin 4 → Vec3) : ℝ := max (max (dist3 (x 0) (x 1)) (dist3 (x 0) (x 2))) (max (max (dist3 (x 0) (x 3)) (dist3 (x 1) (x 2))) (max (dist3 (x 1) (x 3)) (dist3 (x 2) (x 3))))
def sort4 (a b c d : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let a1 := min a b; let b1 := max a b; let c1 := min c d; let d1 := max c d
  let t1 := min a1 c1; let m1 := max a1 c1; let m2 := min b1 d1; let t4 := max b1 d1
  (t1, min m1 m2, max m1 m2, t4)
def projGaps (e : Vec3) (x : Fin 4 → Vec3) : ℝ × ℝ × ℝ :=
  let s := sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))
  (s.2.1 - s.1, s.2.2.1 - s.2.1, s.2.2.2 - s.2.2.1)
def pairCoordsDiffFun (p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2)) : Vec3 × Vec3 × Vec3 :=
  let x := pairCoords p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2
  (sub3 (x 0) (x 3), sub3 (x 1) (x 3), sub3 (x 2) (x 3))
def partial3_1 (f : Vec3 → ℝ) (x : Vec3) : ℝ := deriv (fun s => f (s, x.2.1, x.2.2)) x.1
def partial3_2 (f : Vec3 → ℝ) (x : Vec3) : ℝ := deriv (fun s => f (x.1, s, x.2.2)) x.2.1
def partial3_3 (f : Vec3 → ℝ) (x : Vec3) : ℝ := deriv (fun s => f (x.1, x.2.1, s)) x.2.2
def lap3 (f : Vec3 → ℝ) (x : Vec3) : ℝ := partial3_1 (partial3_1 f) x + partial3_2 (partial3_2 f) x + partial3_3 (partial3_3 f) x
def filterStepOp (m l : ℝ) (f : Vec3 → ℝ) (x : Vec3) : ℝ := (-lap3 f x + l ^ 2 * f x) / (l ^ 2 - m ^ 2)
def filterOpList (m : ℝ) : List ℝ → (Vec3 → ℝ) → (Vec3 → ℝ)
  | [], f => f | l :: ls, f => filterStepOp m l (filterOpList m ls f)
def ampKernel (m : ℝ) (ls : List ℝ) (b : Vec3 → ℝ) (x : Vec3) : ℝ := m ^ 2 * filterOpList m ls b x - lap3 (filterOpList m ls b) x
def smearedUrsell4 (K : Vec3 → ℝ) (D_dens : Vec3 × Vec3 × Vec3 → ℝ) (u : Vec3 × Vec3 × Vec3) : ℝ := ∫ y : Vec3 × Vec3 × Vec3 × Vec3, K y.1 * K y.2.1 * K y.2.2.1 * K y.2.2.2 * (-2 * D_dens (sub3 (sub3 u.1 y.1) (neg3 y.2.2.2), sub3 (sub3 u.2.1 y.2.1) (neg3 y.2.2.2), sub3 (sub3 u.2.2 y.2.2.1) (neg3 y.2.2.2)))
/-- The fourth moment minus the three products of second moments. For fields of mean zero this is the connected four-point function. No theorem asks for mean zero. -/
def ursell4 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a : Fin 4 → Ω → ℝ) : ℝ := (∫ ω, a 0 ω * a 1 ω * a 2 ω * a 3 ω ∂P) - (∫ ω, a 0 ω * a 1 ω ∂P) * (∫ ω, a 2 ω * a 3 ω ∂P) - (∫ ω, a 0 ω * a 2 ω ∂P) * (∫ ω, a 1 ω * a 3 ω ∂P) - (∫ ω, a 0 ω * a 3 ω ∂P) * (∫ ω, a 1 ω * a 2 ω ∂P)
/-! ### Section 4: Pairings, Yukawa Kernel, Cube-Cutoff Convolutions, Bubble Sum, Subthreshold Momenta -/
def yukawaKernel (m : ℝ) (x : Vec3) : ℝ := Real.exp (-m * norm3 x) / (4 * Real.pi * norm3 x)
inductive Pairing4 | p12_34 | p13_24 | p14_23 deriving DecidableEq
def pairingBubbleSum (B : Vec3 → ℝ) (q : Fin 4 → Vec3) : Pairing4 → ℝ
  | .p12_34 => B (add3 (q 0) (q 2)) + B (add3 (q 0) (q 3)) + B (add3 (q 1) (q 2)) + B (add3 (q 1) (q 3))
  | .p13_24 => B (add3 (q 0) (q 1)) + B (add3 (q 0) (q 3)) + B (add3 (q 2) (q 1)) + B (add3 (q 2) (q 3))
  | .p14_23 => B (add3 (q 0) (q 1)) + B (add3 (q 0) (q 2)) + B (add3 (q 3) (q 1)) + B (add3 (q 3) (q 2))
def BScript (Pset : Finset Pairing4) (B : Vec3 → ℝ) (q : Fin 4 → Vec3) : ℝ := ∑ π ∈ Pset, pairingBubbleSum B q π
def cube3 (R : ℝ) : Set Vec3 := Set.Icc (-R) R ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
def subthresholdKappa (m z : ℝ) : ℝ := Real.sqrt (m ^ 2 - z ^ 2 / 4)
def subthresholdMomenta (m z : ℝ) (e : Vec2) : Fin 4 → Vec3
  | ⟨0, _⟩ => (-z / 2, -(subthresholdKappa m z) * e.1, -(subthresholdKappa m z) * e.2)
  | ⟨1, _⟩ => (-z / 2, (subthresholdKappa m z) * e.1, (subthresholdKappa m z) * e.2)
  | ⟨2, _⟩ => (z / 2, (subthresholdKappa m z) * e.1, (subthresholdKappa m z) * e.2)
  | ⟨3, _⟩ => (z / 2, -(subthresholdKappa m z) * e.1, -(subthresholdKappa m z) * e.2)
def JSliceSubthreshold (m z : ℝ) (e : Vec2) (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ) (s s' : ℝ) : ℝ := ∫ T : ℝ, ∫ X : Vec2, ∫ y : Vec2, ∫ y' : Vec2, Real.exp (z * T - subthresholdKappa m z * dot2 e y + subthresholdKappa m z * dot2 e y') * Uj_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y')))
def latSiteH {Λ : Type*} (G : Λ → Λ → ℝ) (x : Fin 4 → Λ) (i j : Fin 4) (u v : Λ) : ℝ := G u (x i) * G v (x j) + G v (x i) * G u (x j)
def latSitePairingH {Λ : Type*} (G : Λ → Λ → ℝ) (x : Fin 4 → Λ) (u v : Λ) : Pairing4 → ℝ
  | .p12_34 => latSiteH G x 0 1 u v * latSiteH G x 2 3 u v
  | .p13_24 => latSiteH G x 0 2 u v * latSiteH G x 1 3 u v
  | .p14_23 => latSiteH G x 0 3 u v * latSiteH G x 1 2 u v
/-! ### Section 5: Banach-Valued Laplace–Fourier Remainder, Reflected Pair Coords, Measure-Valued Weights, and Spectral Cauchy Integral -/
def reflectedPairCoords (a s : ℝ) (y : Vec2) : Fin 4 → Vec3 := pairCoords (2 * a) s s (0, 0) y y
def fixedDiskCT (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ) (T : ℝ) (P : Vec2) (s : ℝ) (y : Vec2) (s' : ℝ) (y' : Vec2) : ℂ := ∫ X : Vec2, Complex.exp (-Complex.I * ((dot2 P X : ℝ) : ℂ)) * (Uj_dens (pairCoordsDiffFun ((T, s, s'), (X, y, y'))) : ℂ)
def fixedDiskWeightR (m r : ℝ) (p : ℝ × Vec2 × Vec2) : ℝ := (1 + |p.1| + 2 * norm2 p.2.1 + 2 * norm2 p.2.2) * Real.exp ((2 * m + r) * max p.1 0 + (2 * m - r) * min p.1 0 + r * (norm2 p.2.1 + norm2 p.2.2))
def fixedDiskWeightS (r : ℝ) (p : Vec2 × Vec2) : ℝ := (1 + 2 * norm2 p.1 + 2 * norm2 p.2) * Real.exp (r * (norm2 p.1 + norm2 p.2))
def comegaPlus (m : ℝ) (P : Vec2) (k : CVec2) : ℂ :=
  let p : CVec2 := (((P.1 / 2 : ℝ) : ℂ) + k.1, ((P.2 / 2 : ℝ) : ℂ) + k.2); (((m ^ 2 : ℝ) : ℂ) + cdot2 p p) ^ ((1 / 2 : ℝ) : ℂ)
def comegaMinus (m : ℝ) (P : Vec2) (k : CVec2) : ℂ :=
  let p : CVec2 := (((P.1 / 2 : ℝ) : ℂ) - k.1, ((P.2 / 2 : ℝ) : ℂ) - k.2); (((m ^ 2 : ℝ) : ℂ) + cdot2 p p) ^ ((1 / 2 : ℝ) : ℂ)
def slitDisk (c r : ℝ) : Set ℂ := Metric.ball (c : ℂ) r \ { z : ℂ | z.im = 0 ∧ c ≤ z.re }
def boostW (u : ℝ) (P : Vec2) : ℝ := Real.sqrt (u ^ 2 - normSq2 P)
def boostKSubthreshold (m z : ℝ) (e : Vec2) : CVec2 := (Complex.I * (subthresholdKappa m z : ℂ) * (e.1 : ℂ), Complex.I * (subthresholdKappa m z : ℂ) * (e.2 : ℂ))
def lszMiddleIntegral (z ω₁ ω₂ : ℂ) (r : ℝ) : ℂ := if 0 ≤ r then
    let α := ω₁ - ω₂ - z
    if α = 0 then (r : ℂ) * Complex.exp ((z / 2 - ω₁) * (r : ℂ)) else Complex.exp ((z / 2 - ω₁) * (r : ℂ)) * (Complex.exp (α * (r : ℂ)) - 1) / α else
    let β := ω₂ - ω₁ - z
    if β = 0 then (-(r : ℂ)) * Complex.exp ((z / 2 + ω₁) * (r : ℂ)) else Complex.exp ((z / 2 + ω₁) * (r : ℂ)) * (1 - Complex.exp (β * (r : ℂ))) / β
def lszKernelK (z ω₁ ω₂ : ℂ) (r : ℝ) : ℂ :=
  let Ω := ω₁ + ω₂; let rMin : ℂ := ((min (0 : ℝ) r : ℝ) : ℂ); let rMax : ℂ := ((max (0 : ℝ) r : ℝ) : ℂ)
  (1 / (4 * ω₁ * ω₂)) * (Complex.exp ((z / 2 - ω₁) * (r : ℂ) + (Ω - z) * rMin) / (Ω - z) + lszMiddleIntegral z ω₁ ω₂ r + Complex.exp ((z / 2 + ω₁) * (r : ℂ) - (Ω + z) * rMax) / (Ω + z))
def lszKernelL (z ω₁ ω₂ : ℂ) (r : ℝ) : ℂ :=
  let Ω := ω₁ + ω₂; let rMin : ℂ := ((min (0 : ℝ) r : ℝ) : ℂ); let rMax : ℂ := ((max (0 : ℝ) r : ℝ) : ℂ)
  (1 / (4 * ω₁ * ω₂)) * (Complex.exp ((z / 2 - ω₁) * (r : ℂ) + (Ω - z) * rMin) + (Ω - z) * lszMiddleIntegral z ω₁ ω₂ r + (Ω - z) / (Ω + z) * Complex.exp ((z / 2 + ω₁) * (r : ℂ) - (Ω + z) * rMax))
def lszDoubleATest (m B s s' : ℝ) (μ_R : Measure Vec2) (μ_S : Measure (ℝ × Vec2)) (R_J : ℂ → Vec2 → ℝ → ℝ → CVec2 → CVec2 →
    ℂ) (ν_J : (ℝ × Vec2) → ℝ → ℝ → CVec2 → CVec2 → ℂ) (z : ℂ) (φ : Vec2 → ℂ) (k k' : CVec2) : ℂ := (∫ uv : ℝ × ℝ, ∫ P : Vec2, φ P *
    lszKernelL z (comegaPlus m P k) (comegaMinus m P k) (s - uv.1) * lszKernelL z (comegaPlus m P k') (comegaMinus m P k') (s' - uv.2) *
    R_J z P uv.1 uv.2 k k' ∂μ_R) + (∫ uv : ℝ × ℝ, ∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2), φ q.2 *
    lszKernelL z (comegaPlus m q.2 k) (comegaMinus m q.2 k) (s - uv.1) *
    lszKernelL z (comegaPlus m q.2 k') (comegaMinus m q.2 k') (s' - uv.2) * ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z) ∂μ_S)
def lszDoubleFTest (m B s s' : ℝ) (μ_R : Measure Vec2) (μ_S : Measure (ℝ × Vec2)) (R_J : ℂ → Vec2 → ℝ → ℝ → CVec2 → CVec2 →
    ℂ) (ν_J : (ℝ × Vec2) → ℝ → ℝ → CVec2 → CVec2 → ℂ) (z : ℂ) (φ : Vec2 → ℂ) (k k' : CVec2) : ℂ := (∫ uv : ℝ × ℝ, ∫ P : Vec2, φ P *
    lszKernelK z (comegaPlus m P k) (comegaMinus m P k) (s - uv.1) * lszKernelK z (comegaPlus m P k') (comegaMinus m P k') (s' - uv.2) *
    R_J z P uv.1 uv.2 k k' ∂μ_R) + (∫ uv : ℝ × ℝ, ∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2), φ q.2 *
    lszKernelK z (comegaPlus m q.2 k) (comegaMinus m q.2 k) (s - uv.1) *
    lszKernelK z (comegaPlus m q.2 k') (comegaMinus m q.2 k') (s' - uv.2) * ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z) ∂μ_S)
def lszDoubleADensity (m s s' : ℝ) (JDens : ℂ → Vec2 → ℝ → ℝ → CVec2 → CVec2 → ℂ) (z : ℂ) (P : Vec2) (k k' : CVec2) : ℂ := ∫ uv : ℝ × ℝ, lszKernelL z (comegaPlus m P k) (comegaMinus m P k) (s - uv.1) * lszKernelL z (comegaPlus m P k') (comegaMinus m P k') (s' - uv.2) * JDens z P uv.1 uv.2 k k'
def complexBoostW (z : ℂ) (P : Vec2) : ℂ := (z ^ 2 - ((normSq2 P : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)
def complexBoostK (m : ℝ) (z : ℂ) (P : Vec2) (w : ℂ) : CVec2 :=
  let ww := complexBoostW z P
  let rad := Complex.I * (((m ^ 2 : ℝ) : ℂ) - (z ^ 2 - ((normSq2 P : ℝ) : ℂ)) / 4) ^ ((1 / 2 : ℝ) : ℂ)
  let e1 : ℂ := Complex.cos w; let e2 : ℂ := Complex.sin w
  let coeff := (((P.1 : ℝ) : ℂ) * e1 + ((P.2 : ℝ) : ℂ) * e2) / (ww * (z + ww))
  (rad * (e1 + coeff * (P.1 : ℂ)), rad * (e2 + coeff * (P.2 : ℂ)))
def lszDoubleATestBoosted (m B s s' : ℝ) (μ_R : Measure Vec2) (μ_S : Measure (ℝ × Vec2)) (R_J : ℂ → Vec2 → ℝ → ℝ → CVec2 → CVec2 → ℂ) (ν_J : (ℝ × Vec2) → ℝ → ℝ → CVec2 → CVec2 → ℂ) (χ : Vec2 → ℝ) (z w₁ w₂ : ℂ) : ℂ := (∫ uv : ℝ × ℝ, ∫ P : Vec2, let k := complexBoostK m z P w₁; let k' := complexBoostK m z P w₂
    (χ P : ℂ) * lszKernelL z (comegaPlus m P k) (comegaMinus m P k) (s - uv.1) * lszKernelL z (comegaPlus m P k') (comegaMinus m P k') (s' - uv.2) * R_J z P uv.1 uv.2 k k' ∂μ_R) + (∫ uv : ℝ × ℝ, ∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2),
    let k := complexBoostK m z q.2 w₁; let k' := complexBoostK m z q.2 w₂
    (χ q.2 : ℂ) * lszKernelL z (comegaPlus m q.2 k) (comegaMinus m q.2 k) (s - uv.1) * lszKernelL z (comegaPlus m q.2 k') (comegaMinus m q.2 k') (s' - uv.2) * ν_J q uv.1 uv.2 k k' / ((q.1 : ℂ) - z) ∂μ_S)
def invBoostRel (m : ℝ) (P k : Vec2) : Vec2 :=
  let u := omega m (add2 (smul2 (1 / 2) P) k) + omega m (sub2 (smul2 (1 / 2) P) k)
  let w := boostW u P; let coeff := dot2 P k / (u * (u + w)); (k.1 - coeff * P.1, k.2 - coeff * P.2)
def invBoostDir (m : ℝ) (P k : Vec2) : Vec2 := let q := invBoostRel m P k; smul2 (norm2 q)⁻¹ q
def freePair (m Z : ℝ) (g f : Vec2 × Vec2 → ℂ) : ℂ := ∫ p : Vec2 × Vec2, starRingEnd ℂ (g p) * (f p + f (p.2, p.1)) * (((Z ^ 2 / ((2 * Real.pi) ^ 4 * 4 * omega m p.1 * omega m p.2) : ℝ) : ℂ))
def theta3 (x : Vec3) : Vec3 := (-x.1, x.2.1, x.2.2)
def DisjointVelocities (m : ℝ) (K₁ K₂ : Set Vec2) : Prop := ∀ p₁ ∈ K₁, ∀ p₂ ∈ K₂, smul2 (omega m p₁)⁻¹ p₁ ≠ smul2 (omega m p₂)⁻¹ p₂
end
end Core

section Lattice
noncomputable section
open scoped BigOperators
open Filter Topology
/-! ### Section 4 Pure Lattice Definitions (shared by `PaperInterfaces` and `Sec4*` proofs) -/
/-- Componentwise subtraction on `ℤ³`. -/
def subZ3 (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
/-- 3D floor lattice index at step `h`. -/
def floorIdx3 (h : ℝ) (x : Vec3) : ℤ × ℤ × ℤ :=
  (⌊x.1 / h⌋, ⌊x.2.1 / h⌋, ⌊x.2.2 / h⌋)
/-- Two-site floor-difference interpolation `g (⌊x/h⌋ - ⌊y/h⌋)`. -/
def floorDiffInterp (h : ℝ) (g : (ℤ × ℤ × ℤ) → ℝ) (x y : Vec3) : ℝ :=
  g (subZ3 (floorIdx3 h x) (floorIdx3 h y))
/-- Four-point lattice-floor density on `Vec3 × Vec3 × Vec3 × Vec3`, a function of differences of floor indices. It is
invariant under common translations by lattice vectors of step `h`. -/
def floorD4Cont (h : ℝ) (D_diff : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → ℝ)
    (x : Vec3 × Vec3 × Vec3 × Vec3) : ℝ :=
  D_diff (subZ3 (floorIdx3 h x.1) (floorIdx3 h x.2.2.2),
          subZ3 (floorIdx3 h x.2.1) (floorIdx3 h x.2.2.2),
          subZ3 (floorIdx3 h x.2.2.1) (floorIdx3 h x.2.2.2))
/-- Odd nearest-integer index map: `symMeshIdx t = ⌊t + 1/2⌋` for `t ≥ 0` and `-⌊-t + 1/2⌋` for `t < 0`. -/
def symMeshIdx (t : ℝ) : ℤ :=
  if 0 ≤ t then ⌊t + 1 / 2⌋ else -⌊-t + 1 / 2⌋
/-- Centered symmetric piecewise-constant interpolation of `g : ℤ³ → ℝ` at mesh step `h = N / M`. -/
def centeredMeshInterp1 (N : ℝ) (M : ℕ) (g : (ℤ × ℤ × ℤ) → ℝ) (z : Vec3) : ℝ :=
  let h : ℝ := N / (M : ℝ)
  g (symMeshIdx (z.1 / h), symMeshIdx (z.2.1 / h), symMeshIdx (z.2.2 / h))
/-- Index set `Λ_M = {0, …, 2M - 1}³` for the `(2M)³` cubic mesh cells of `[-N, N]³`. -/
abbrev MeshCell (M : ℕ) := Fin (2 * M) × Fin (2 * M) × Fin (2 * M)
/-- Lower corner of mesh cell `j : MeshCell M` inside `[-N, N)³`. -/
def meshCellOrigin (N : ℝ) (M : ℕ) (j : MeshCell M) : Vec3 :=
  let h : ℝ := N / (M : ℝ)
  (-N + (j.1.1 : ℝ) * h, -N + (j.2.1.1 : ℝ) * h, -N + (j.2.2.1 : ℝ) * h)
/-- Convert a finite-mesh cell index `MeshCell M` to its integer coordinate triple in `ℤ³`. -/
def meshCellToZ3 {M : ℕ} (j : MeshCell M) : ℤ × ℤ × ℤ :=
  ((j.1.1 : ℤ), (j.2.1.1 : ℤ), (j.2.2.1 : ℤ))
/-- Four-point lattice array on `MeshCell M`: the function `D_diff : (ℤ³)³ → ℝ` of the index differences. -/
def meshD4OfDiff {M : ℕ} (D_diff : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → ℝ)
    (x : Fin 4 → MeshCell M) : ℝ :=
  D_diff (subZ3 (meshCellToZ3 (x 0)) (meshCellToZ3 (x 3)),
          subZ3 (meshCellToZ3 (x 1)) (meshCellToZ3 (x 3)),
          subZ3 (meshCellToZ3 (x 2)) (meshCellToZ3 (x 3)))
/-- Ising Gibbs weight on a finite reflection-symmetric box `L ⊕ L` with internal couplings `(u_int, v_int, β_int)` on each
half and crossing couplings `(w_cross, β_cross)`, for any real couplings. `IsReflectionBoxLimitPair` asks for nonnegative ones. -/
noncomputable def reflectionBoxWeight {L E_int E_cross : Type*} [Fintype E_int] [Fintype E_cross]
    (u_int v_int : E_int → L) (β_int : E_int → ℝ)
    (w_cross : E_cross → L) (β_cross : E_cross → ℝ) (σ : (L ⊕ L) → Bool) : ℝ :=
  isingWeight u_int v_int β_int (fun x => σ (Sum.inl x)) *
    isingWeight u_int v_int β_int (fun x => σ (Sum.inr x)) *
    ∏ c : E_cross, Real.exp (β_cross c *
      (spinVal (σ (Sum.inl (w_cross c))) * spinVal (σ (Sum.inr (w_cross c)))))
/-- Normalized two-point correlation on a finite reflection-symmetric Ising box `L ⊕ L`, for any
real couplings. `IsReflectionBoxLimitPair` asks for nonnegative ones. -/
noncomputable def reflectionBoxTwoPt {L E_int E_cross : Type*} [Fintype L] [DecidableEq L]
    [Fintype E_int] [Fintype E_cross]
    (u_int v_int : E_int → L) (β_int : E_int → ℝ)
    (w_cross : E_cross → L) (β_cross : E_cross → ℝ) (a b : L ⊕ L) : ℝ :=
  let W := reflectionBoxWeight u_int v_int β_int w_cross β_cross
  (∑ σ : (L ⊕ L) → Bool, W σ * spinVal (σ a) * spinVal (σ b)) / (∑ σ : (L ⊕ L) → Bool, W σ)
/-- Finite reflection-box exhaustion predicate for an adjacent pair `(k_far, k_near)` on `ℤ³`:
`(g k_far, g k_near)` is the limit of nonnegatively rescaled across-plane and same-side correlations
on finite reflection-symmetric ferromagnetic Ising boxes `L ⊕ L`. -/
def IsReflectionBoxLimitPair (g : (ℤ × ℤ × ℤ) → ℝ) (k_far k_near : ℤ × ℤ × ℤ) : Prop :=
  ∃ (L E_int E_cross : ℕ → Type)
    (_ : ∀ m, Fintype (L m)) (_ : ∀ m, DecidableEq (L m))
    (_ : ∀ m, Fintype (E_int m)) (_ : ∀ m, Fintype (E_cross m)) (_ : ∀ m, DecidableEq (E_cross m))
    (u_int v_int : ∀ m, E_int m → L m) (β_int : ∀ m, E_int m → ℝ)
    (w_cross : ∀ m, E_cross m → L m) (β_cross : ∀ m, E_cross m → ℝ)
    (x y : ∀ m, L m) (c : ℕ → ℝ),
    (∀ m e, 0 ≤ β_int m e) ∧ (∀ m e, 0 ≤ β_cross m e) ∧ (∀ m, 0 ≤ c m) ∧
    Tendsto (fun m => c m * reflectionBoxTwoPt (u_int m) (v_int m) (β_int m) (w_cross m) (β_cross m)
      (Sum.inl (x m)) (Sum.inr (y m))) atTop (nhds (g k_far)) ∧
    Tendsto (fun m => c m * reflectionBoxTwoPt (u_int m) (v_int m) (β_int m) (w_cross m) (β_cross m)
      (Sum.inl (x m)) (Sum.inl (y m))) atTop (nhds (g k_near))
end
end Lattice

section Inputs
open scoped BigOperators ContDiff Classical Matrix
open Filter Topology MeasureTheory
/-! ### Concrete 3D Torus Transfer Matrix & Parity Spectrum (Section 2.2) -/
noncomputable def torusSliceIntra (nx ny : ℕ) (β : ℝ) (σ : (Fin nx × Fin ny) → Bool) : ℝ := (∑ a : Fin nx, ∑ b : Fin ny, β * (spinVal (σ (a, b)) * spinVal (σ (⟨(a.1 + 1) % nx, Nat.mod_lt _ a.pos⟩, b)))) + (∑ a : Fin nx, ∑ b : Fin ny, β * (spinVal (σ (a, b)) * spinVal (σ (a, ⟨(b.1 + 1) % ny, Nat.mod_lt _ b.pos⟩))))
noncomputable def torusZTransfer (nx ny : ℕ) (β : ℝ) : Matrix ((Fin nx × Fin ny) → Bool) ((Fin nx × Fin ny) → Bool) ℝ := Matrix.of fun σ τ => Real.exp (torusSliceIntra nx ny β σ / 2) * (∏ p : Fin nx × Fin ny, Real.exp (β * (spinVal (σ p) * spinVal (τ p)))) * Real.exp (torusSliceIntra nx ny β τ / 2)
def torusSliceFlip (nx ny : ℕ) : Matrix ((Fin nx × Fin ny) → Bool) ((Fin nx × Fin ny) → Bool) ℝ := Matrix.of fun σ τ => if τ = (fun p => !σ p) then 1 else 0
noncomputable def torusParityBlock (nx ny : ℕ) (β ε : ℝ) : Matrix ((Fin nx × Fin ny) → Bool) ((Fin nx × Fin ny) → Bool) ℝ := torusZTransfer nx ny β * ((1 / 2 : ℝ) • (1 + ε • torusSliceFlip nx ny))
lemma torusParityBlock_isHermitian (nx ny : ℕ) (β ε : ℝ) : (torusParityBlock nx ny β ε).IsHermitian := by
  have hflip_inv : ∀ σ : (Fin nx × Fin ny) → Bool, (fun p => !(!σ p)) = σ := fun σ => by funext p; simp
  have hflip_intra : ∀ σ, torusSliceIntra nx ny β (fun p => !σ p) = torusSliceIntra nx ny β σ := fun σ => by
    have hsn : ∀ b : Bool, spinVal (!b) = -spinVal b := fun b => by cases b <;> simp [spinVal]
    simp only [torusSliceIntra, hsn, neg_mul_neg]
  have hT : (torusZTransfer nx ny β)ᴴ = torusZTransfer nx ny β := by
    ext σ τ; simp only [Matrix.conjTranspose_apply, star_trivial, torusZTransfer, Matrix.of_apply]
    have hp : (∏ p : Fin nx × Fin ny, Real.exp (β * (spinVal (τ p) * spinVal (σ p)))) =
        ∏ p : Fin nx × Fin ny, Real.exp (β * (spinVal (σ p) * spinVal (τ p))) :=
      Finset.prod_congr rfl fun p _ => by rw [mul_comm (spinVal (τ p))]
    rw [hp]; ring
  have hJ : (torusSliceFlip nx ny)ᴴ = torusSliceFlip nx ny := by
    ext σ τ; simp only [Matrix.conjTranspose_apply, star_trivial, torusSliceFlip, Matrix.of_apply]
    congr 1; exact propext ⟨fun h => by rw [h, hflip_inv], fun h => by rw [h, hflip_inv]⟩
  have hJT : torusSliceFlip nx ny * torusZTransfer nx ny β = torusZTransfer nx ny β * torusSliceFlip nx ny := by
    ext σ τ
    have hL : (torusSliceFlip nx ny * torusZTransfer nx ny β) σ τ = torusZTransfer nx ny β (fun p => !σ p) τ := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (fun p => !σ p)]
      · simp [torusSliceFlip]
      · intro ρ _ hρ; simp [torusSliceFlip, hρ]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (torusZTransfer nx ny β * torusSliceFlip nx ny) σ τ = torusZTransfer nx ny β σ (fun p => !τ p) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (fun p => !τ p)]
      · simp [torusSliceFlip]
      · intro ρ _ hρ
        have hne : τ ≠ (fun p => !ρ p) := fun h => hρ (by rw [h, hflip_inv])
        simp [torusSliceFlip, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR]
    simp only [torusZTransfer, Matrix.of_apply, hflip_intra]
    have hsn : ∀ b : Bool, spinVal (!b) = -spinVal b := fun b => by cases b <;> simp [spinVal]
    congr 2; exact Finset.prod_congr rfl fun p _ => by simp only [hsn, neg_mul, mul_neg]
  rw [Matrix.IsHermitian, torusParityBlock, Matrix.conjTranspose_mul, hT, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hJ, star_trivial,
    star_trivial, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, hJT]
noncomputable def torusEvenEig (nx ny : ℕ) (β : ℝ) : ((Fin nx × Fin ny) → Bool) → ℝ := (torusParityBlock_isHermitian nx ny β 1).eigenvalues
noncomputable def torusOddEig (nx ny : ℕ) (β : ℝ) : ((Fin nx × Fin ny) → Bool) → ℝ := (torusParityBlock_isHermitian nx ny β (-1)).eigenvalues
noncomputable def torusLamTop (nx ny : ℕ) (β : ℝ) : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty (torusEvenEig nx ny β)
abbrev TorusSpecIdx (nx ny : ℕ) (β : ℝ) : Type := {i // torusEvenEig nx ny β i ≠ 0} ⊕ {i // torusOddEig nx ny β i ≠ 0}
noncomputable def torusSpecParity {nx ny : ℕ} {β : ℝ} : TorusSpecIdx nx ny β → SpinParity := Sum.elim (fun _ => .even) (fun _ => .odd)
noncomputable def torusSpecEnergy (R_nat nx ny : ℕ) (β : ℝ) : TorusSpecIdx nx ny β → ℝ := Sum.elim (fun i => -(R_nat : ℝ) * Real.log (torusEvenEig nx ny β i.1 / torusLamTop nx ny β)) (fun i => -(R_nat : ℝ) * Real.log (torusOddEig nx ny β i.1 / torusLamTop nx ny β))
noncomputable def torusReflectedCorr (nx ny k : ℕ) (β : ℝ) (F : ((Fin nx × Fin ny) → Bool) → ℝ) : ℝ := F ⬝ᵥ (((torusLamTop nx ny β)⁻¹ • torusZTransfer nx ny β) ^ k *ᵥ F)
noncomputable def torusVacInnerSq (nx ny : ℕ) (β : ℝ) (F : ((Fin nx × Fin ny) → Bool) → ℝ) : ℝ := ∑ i ∈ Finset.univ.filter (fun i => torusEvenEig nx ny β i = torusLamTop nx ny β), ((fun σ => (torusParityBlock_isHermitian nx ny β 1).eigenvectorBasis i σ) ⬝ᵥ F) ^ 2
abbrev TorusSlice (nx ny : ℕ) : Type := (Fin nx × Fin ny) → Bool
noncomputable def torusNormTransfer (nx ny : ℕ) (β : ℝ) : Matrix (TorusSlice nx ny) (TorusSlice nx ny) ℝ := (torusLamTop nx ny β)⁻¹ • torusZTransfer nx ny β
noncomputable def rowChainWeight (nx ny : ℕ) (β : ℝ) (ψ₀ : TorusSlice nx ny → ℝ) (n : ℕ) (σ : Fin (n + 1) → TorusSlice nx ny) : ℝ := ψ₀ (σ 0) * (∏ k : Fin n, torusNormTransfer nx ny β (σ k.castSucc) (σ k.succ)) * ψ₀ (σ (Fin.last n))
noncomputable def rowChainExpect (nx ny : ℕ) (β : ℝ) (ψ₀ : TorusSlice nx ny → ℝ) (n : ℕ) (Φ : (Fin (n + 1) → TorusSlice nx ny) → ℝ) : ℝ := ∑ σ : Fin (n + 1) → TorusSlice nx ny, rowChainWeight nx ny β ψ₀ n σ * Φ σ
def rowChainSubClamp {nx ny n : ℕ} (start len : ℕ) (σ : Fin (n + 1) → TorusSlice nx ny) : Fin (len + 1) → TorusSlice nx ny := fun i => σ ⟨min (start + i.1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩
def reflectAxis (e : Vec3) (t₀ : ℝ) (y : Vec3) : Vec3 := sub3 y (smul3 (2 * (dot3 e y - t₀)) e)
def reflectTest (e : Vec3) (t₀ : ℝ) (g : Vec3 → ℝ) (y : Vec3) : ℝ := g (reflectAxis e t₀ y)
noncomputable def halfspaceExp (w_E : ℝ) (p : Vec2) (x : Vec3) : ℂ := Complex.exp (-((w_E * x.1 : ℝ) : ℂ) + Complex.I * ((p.1 * x.2.1 + p.2 * x.2.2 : ℝ) : ℂ))
def IsOrthoFrame (e : Vec3) (Fr : Vec3 → Vec3) : Prop := (∀ u v, Fr (add3 u v) = add3 (Fr u) (Fr v)) ∧ (∀ c u, Fr (smul3 c u) = smul3 c (Fr u)) ∧ Fr (1, 0, 0) = e ∧ ∀ u v, dot3 (Fr u) (Fr v) = dot3 u v
/-- Centred grid: the transverse coordinates run from `-nx/(2R)` to `(nx/2 - 1)/R`, so points on both sides of the planes where a transverse coordinate is 0 are sampled (`Proofs/LatticeSampling.lean`). -/
noncomputable def latSmear (zR : ℝ) (Fr : Vec3 → Vec3) (c : ℝ) (g : Vec3 → ℝ) (R : ℝ) {nx ny : ℕ} (m : ℕ) (τ : Fin (m + 1) → TorusSlice nx ny) : ℝ := zR * ∑ i : Fin (m + 1), ∑ p : Fin nx × Fin ny, g (Fr (c + ((i.1 : ℝ) - (m : ℝ) / 2) / R, ((p.1.1 : ℝ) - (nx : ℝ) / 2) / R, ((p.2.1 : ℝ) - (ny : ℝ) / 2) / R)) * spinVal (τ i p)
def evenSectorSpec {H : Type} [Inner ℝ H] (J : H → H) (Ω_vac : H) (massWeight : H → Set ℝ → ℝ) : Set ℝ := { μ : ℝ | ∀ ε > 0, ∃ v : H, J v = v ∧ inner ℝ v Ω_vac = 0 ∧ 0 < massWeight v (Set.Ioo (μ - ε) (μ + ε)) }
def oddSectorSpec {H : Type} [Neg H] (J : H → H) (massWeight : H → Set ℝ → ℝ) : Set ℝ := { μ : ℝ | ∀ ε > 0, ∃ v : H, J v = -v ∧ 0 < massWeight v (Set.Ioo (μ - ε) (μ + ε)) }
/-! ### Explicit Paper Interfaces (Sections 1–6) -/
/-- Interface for Proposition 2.1(a)–(b) and Section 2.3 continuum thresholds. Sources (Zenodo 25438636): Theorem 2.1 and Section 5.2 for the Hilbert space, the spin flip and `hodd_lower_gap`; Lemma 4.4 for `hspec_gap`; Lemma 4.3 for `hseam_short_clock`; Proposition 5.4 for `hW₂_haag` and `hW₃_haag`. `H` is a real inner-product space; completeness is not asked for. In the intended instance the complex physical space is read as a real one, and `massWeight` leaves out the vacuum part; the structure does not ask for this. `massWeight v I` is a real number for each vector and set: the structure asks for no measure laws, and nothing identifies it with spectral projections. In the intended instance it is the squared norm of the spectral projection of the mass operator to `I`, applied to `v` without its vacuum part, and then `evenSpec` and `oddSpec` are the mass spectra of the two sectors. `hW₂_haag` and `hW₃_haag` ask for norm limits of products of maps that anticommute with `J`, and for the mass weights of these limits. The maps may be chosen anew at every time, and nothing ties them to time translations of a field or to the momentum tests; the Haag–Ruelle construction is the input for the intended instance. -/
structure OddSpectrumSystem where
  m : ℝ
  c_seam : ℝ
  hm_pos : 0 < m
  hc_seam : 0 < c_seam
  H : Type
  instNormed : NormedAddCommGroup H
  instInner : @InnerProductSpace ℝ H _ instNormed.toSeminormedAddCommGroup
  Ω_vac : H
  J : H → H
  hJ_add : ∀ x y : H, let _ := instNormed; J (x + y) = J x + J y
  hJ_smul : ∀ (r : ℝ) (x : H), let _ := instInner; J (r • x) = r • J x
  hJ_cont : let _ := instNormed; Continuous J
  hJ_vac : J Ω_vac = Ω_vac
  massWeight : H → Set ℝ → ℝ
  oddMult : ℝ → ℕ∞
  hodd_lower_gap : ∀ μ ∈ @oddSectorSpec H instNormed.toNeg J massWeight, m ≤ μ
  β : ℝ → ℝ
  hβ_pos : ∀ R, 0 < β R
  L : ℕ → ℕ
  hL_pos : ∀ j, 1 ≤ L j
  hL_lin : ∃ K : ℕ, ∀ j, L j ≤ K * j + K
  hL_tendsto : Tendsto L atTop atTop
  hspec_gap : ∀ γ : ℝ, 0 < γ → γ < m → ∃ J_g : ℕ, ∀ j ≥ J_g, ∃ R_g : ℝ, 1 ≤ R_g ∧ ∀ R ≥ R_g,
    let R_nat := Nat.floor R; let w := 2 ^ j
    ∃ i₀ : TorusSpecIdx (R_nat * w) (R_nat * w) (β R), torusSpecParity i₀ = .even ∧ torusSpecEnergy R_nat (R_nat * w) (R_nat * w) (β R) i₀ = 0 ∧ ∀ i, i ≠ i₀ → γ ≤ torusSpecEnergy R_nat (R_nat * w) (R_nat * w) (β R) i
  hseam_short_clock : ∃ J₀ : ℕ, ∀ j ≥ J₀, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, let w := 2 ^ j; let R_nat := Nat.floor R
    ∀ u v s, L j ≤ u → u ≤ 2 * w → L j ≤ v → v ≤ 2 * w → L j ≤ s → s ≤ 2 * w → torusIsingZ (R_nat * u) (R_nat * v) (R_nat * s) false (β R) / (torusLamTop (R_nat * u) (R_nat * v) (β R)) ^ (R_nat * s) - 1 ≤ Real.exp (-c_seam * (s : ℝ))
  W₂ : (Vec2 → ℝ) → (Vec2 → ℝ) → H
  W₃ : (Vec2 → ℝ) → (Vec2 → ℝ) → (Vec2 → ℝ) → H
  hW₂_haag : ∀ h₁ h₂ : Vec2 → ℝ, ContDiff ℝ ∞ h₁ → ContDiff ℝ ∞ h₂ → HasCompactSupport h₁ → HasCompactSupport h₂ → Disjoint (tsupport h₁) (tsupport h₂) →
    let _ := instNormed; let _ := instInner
    (∃ u : ℝ → H, (∀ τ : ℝ, ∃ A₁ A₂ : H → H, (∀ v, A₁ (-v) = -A₁ v ∧ J (A₁ v) = -A₁ (J v)) ∧ (∀ v, A₂ (-v) = -A₂ v ∧ J (A₂ v) = -A₂ (J v)) ∧ u τ = A₁ (A₂ Ω_vac)) ∧ Tendsto u atTop (nhds (W₂ h₁ h₂))) ∧ inner ℝ (W₂ h₁ h₂) Ω_vac = 0 ∧ ∀ a b : ℝ, massWeight (W₂ h₁ h₂) (Set.Ioo a b) = ∫ p in { p : Vec2 × Vec2 | twoParticleInvMass m p.1 p.2 ∈ Set.Ioo a b }, (h₁ p.1 * h₂ p.2) ^ 2
  hW₃_haag : ∀ h₁ h₂ h₃ : Vec2 → ℝ, ContDiff ℝ ∞ h₁ → ContDiff ℝ ∞ h₂ → ContDiff ℝ ∞ h₃ → HasCompactSupport h₁ → HasCompactSupport h₂ → HasCompactSupport h₃ → Disjoint (tsupport h₁) (tsupport h₂) → Disjoint (tsupport h₁) (tsupport h₃) → Disjoint (tsupport h₂) (tsupport h₃) →
    let _ := instNormed
    (∃ u : ℝ → H, (∀ τ : ℝ, ∃ A₁ A₂ A₃ : H → H, (∀ v, A₁ (-v) = -A₁ v ∧ J (A₁ v) = -A₁ (J v)) ∧ (∀ v, A₂ (-v) = -A₂ v ∧ J (A₂ v) = -A₂ (J v)) ∧ (∀ v, A₃ (-v) = -A₃ v ∧ J (A₃ v) = -A₃ (J v)) ∧ u τ = A₁ (A₂ (A₃ Ω_vac))) ∧ Tendsto u atTop (nhds (W₃ h₁ h₂ h₃))) ∧ ∀ a b : ℝ, massWeight (W₃ h₁ h₂ h₃) (Set.Ioo a b) = ∫ p in { p : Vec2 × Vec2 × Vec2 | threeParticleInvMass m p.1 p.2.1 p.2.2 ∈ Set.Ioo a b }, (h₁ p.1 * h₂ p.2.1 * h₃ p.2.2) ^ 2
instance (S : OddSpectrumSystem) : NormedAddCommGroup S.H := S.instNormed
instance (S : OddSpectrumSystem) : InnerProductSpace ℝ S.H := S.instInner
abbrev OddSpectrumSystem.evenSpec (S : OddSpectrumSystem) : Set ℝ := @evenSectorSpec S.H S.instInner.toInner S.J S.Ω_vac S.massWeight
abbrev OddSpectrumSystem.oddSpec (S : OddSpectrumSystem) : Set ℝ := @oddSectorSpec S.H S.instNormed.toNeg S.J S.massWeight
/-- Scaling-limit continuum reflection input for Proposition 2.1(a): no synthetic witness is proved; the intended instance is the 3D Ising scaling limit of the earlier paper by the same author, Zenodo 25438636, Theorem 2.1, with row vectors from Lemma 4.2 and the proof of Proposition 5.3 there. By field: `hrow_conv` and `hrow_norm` are Lemma 4.2 and the proof of Proposition 5.3, with times rounded to lattice rows; `evenJointSpec`, the boosts and `hspec_witness` are Section 5.2 and the spectral theorem; `hrow_even` and `hD_dense` are short steps of the paper. -/
structure EvenRowLimit (S : OddSpectrumSystem) where
  D : Set S.H
  hD_even0 : ∀ v ∈ D, S.J v = v ∧ inner ℝ v S.Ω_vac = 0
  hD_dense : ∀ v : S.H, S.J v = v → inner ℝ v S.Ω_vac = 0 → v ∈ closure D
  semigroupForm : ℝ → S.H → ℝ
  hform_cont : ∀ t ≥ 0, Continuous (semigroupForm t)
  rowVec : S.H → ∀ (j : ℕ) (R : ℝ), ((Fin (Nat.floor R * 2 ^ j) × Fin (Nat.floor R * 2 ^ j)) → Bool) → ℝ
  hrow_even : ∀ v ∈ D, ∀ j R σ, rowVec v j R (fun p => !σ p) = rowVec v j R σ
  hrow_conv : ∀ v ∈ D, ∀ t ≥ 0, ∀ ε > 0, ∃ J₀ : ℕ, ∀ j ≥ J₀, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀,
    let R_nat := Nat.floor R; let w := 2 ^ j
    |torusReflectedCorr (R_nat * w) (R_nat * w) (Nat.floor (R * t)) (S.β R) (rowVec v j R) - torusVacInnerSq (R_nat * w) (R_nat * w) (S.β R) (rowVec v j R) - semigroupForm t v| < ε
  hrow_norm : ∀ v ∈ D, ∀ ε > 0, ∃ J₀ : ℕ, ∀ j ≥ J₀, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, rowVec v j R ⬝ᵥ rowVec v j R ≤ ‖v‖ ^ 2 + ε
  evenJointSpec : Set (ℝ × Vec2)
  heven_mass_sub : ∀ μ ∈ S.evenSpec, ∃ q ∈ evenJointSpec, μ = Real.sqrt (q.1 ^ 2 - normSq2 q.2)
  heven_cone : ∀ q ∈ evenJointSpec, 0 ≤ q.1 ∧ normSq2 q.2 ≤ q.1 ^ 2
  hboost_timelike : ∀ q ∈ evenJointSpec, 0 < q.1 → normSq2 q.2 < q.1 ^ 2 → (Real.sqrt (q.1 ^ 2 - normSq2 q.2), ((0 : ℝ), (0 : ℝ))) ∈ evenJointSpec
  hboost_lightlike : ∀ q ∈ evenJointSpec, normSq2 q.2 = q.1 ^ 2 → ∀ η : ℝ, 0 < η → (Real.exp (-η) * q.1, smul2 (Real.exp (-η)) q.2) ∈ evenJointSpec
  hspec_witness : ∀ q ∈ evenJointSpec, ∃ (v : S.H) (ν : Measure ℝ), S.J v = v ∧ inner ℝ v S.Ω_vac = 0 ∧ IsFiniteMeasure ν ∧ ν (Set.Iio 0) = 0 ∧ (∀ ε > 0, 0 < ν (Set.Ioo (q.1 - ε) (q.1 + ε))) ∧ (∀ t ≥ 0, semigroupForm t v = ∫ x : ℝ, Real.exp (-t * x) ∂ν)
/-- Scaling-limit odd-sector representation and lattice sampling input for Proposition 2.1(b): no synthetic witness is proved; the intended instance is the earlier paper by the same author, Zenodo 25438636, Theorem 2.1, Lemma 4.2, Lemma 5.2, and Proposition 5.3. `S.oddMult μ` may be any number such that for every finite `k` up to it there are `k` orthonormal vectors in `K_re ∩ massSub {μ}` (`hmassSub_mult`). The intended choice is the true multiplicity, and then the theorem says that it is finite. By field: `massSub`, `embed`, `U` and `heatOp` are Lemma 5.2, printed below `2m`; `hmassSub_support` and `hmassSub_mult` ask for the mass decomposition at every odd mass, and the proof uses it only below `3m`. From `2m` on this is an additional assumption that Lean does not prove; the argument is in Section 2.3 of the paper: the spectral measure argument of Lemma 5.2 applies on any compact interval of positive masses, because the odd subspace is Lorentz invariant; `hlattice_comp` is the proof of Proposition 5.3, with rounded times; `hD_approx`, `hD_odd` and `hrow_odd` are short steps of the paper. -/
structure OddRowLimit (S : OddSpectrumSystem) where
  H_C : Type
  instNormedC : NormedAddCommGroup H_C
  instInnerC : @InnerProductSpace ℂ H_C _ instNormedC.toSeminormedAddCommGroup
  K : Type
  instNormedK : NormedAddCommGroup K
  instInnerK : @InnerProductSpace ℂ K _ instNormedK.toSeminormedAddCommGroup
  K_re : Set K
  J_C : H_C → H_C
  hJC_add : let _ := instNormedC; ∀ x y : H_C, J_C (x + y) = J_C x + J_C y
  hJC_smul : let _ := instInnerC; ∀ (c : ℂ) (x : H_C), J_C (c • x) = c • J_C x
  hJC_invol : ∀ x : H_C, J_C (J_C x) = x
  hJC_norm : let _ := instNormedC; ∀ x : H_C, ‖J_C x‖ = ‖x‖
  massSub : Set ℝ → Set K
  hmassSub_mono : ∀ {I₁ I₂ : Set ℝ}, I₁ ⊆ I₂ → massSub I₁ ⊆ massSub I₂
  hmassSub_orth : let _ := instInnerK; ∀ {I₁ I₂ : Set ℝ}, Disjoint I₁ I₂ → ∀ u ∈ massSub I₁, ∀ v ∈ massSub I₂, inner ℂ u v = 0
  hmassSub_support : let _ := instNormedK; ∀ μ ∈ S.oddSpec, ∀ δ > 0, ∃ κ ∈ K_re, κ ∈ massSub (Set.Ioo (μ - δ) (μ + δ)) ∧ ‖κ‖ = 1
  hmassSub_mult : let _ := instInnerK; ∀ μ ∈ S.oddSpec, ∀ k : ℕ, (k : ℕ∞) ≤ S.oddMult μ → ∃ e : Fin k → K, (∀ r, e r ∈ K_re ∧ e r ∈ massSub {μ}) ∧ (∀ r₁ r₂, inner ℂ (e r₁) (e r₂) = if r₁ = r₂ then 1 else 0)
  U : Vec2 → H_C → H_C
  hU_sub : let _ := instNormedC; ∀ x u v, U x (u - v) = U x u - U x v
  hU_norm : let _ := instNormedC; ∀ x v, ‖U x v‖ = ‖v‖
  hU_J : ∀ x v, U x (J_C v) = J_C (U x v)
  heatOp : ℝ → H_C → H_C
  hheatOp_zero : ∀ v, heatOp 0 v = v
  hheatOp_sub : let _ := instNormedC; ∀ t u v, heatOp t (u - v) = heatOp t u - heatOp t v
  hheatOp_norm : let _ := instNormedC; ∀ t ≥ 0, ∀ v, ‖heatOp t v‖ ≤ ‖v‖
  embed : ∀ (a : ℝ), 0 < a → K → H_C
  hembed_odd : let _ := instNormedC; ∀ a ha κ, J_C (embed a ha κ) = -(embed a ha κ)
  hembed_inner : let _ := instInnerC; let _ := instInnerK
    ∀ a ha (x₁ x₂ : Vec2) (κ₁ κ₂ : K), inner ℂ (U x₁ (embed a ha κ₁)) (U x₂ (embed a ha κ₂)) = inner ℂ κ₁ κ₂ * ((∫ p in Set.Icc (-a) a ×ˢ Set.Icc (-a) a, Complex.exp (-Complex.I * ((dot2 x₁ p : ℝ) : ℂ)) * Complex.exp (Complex.I * ((dot2 x₂ p : ℝ) : ℂ))) / ((4 * a ^ 2 : ℝ) : ℂ))
  hembed_heat : let _ := instInnerC; let _ := instNormedK
    ∀ a ha (b' : ℝ) (κ : K), κ ∈ massSub (Set.Iic b') → ‖κ‖ = 1 → ∀ x t, 0 ≤ t → (∫ p in Set.Icc (-a) a ×ˢ Set.Icc (-a) a, Real.exp (-t * Real.sqrt (b' ^ 2 + normSq2 p))) / (4 * a ^ 2) ≤ (inner ℂ (U x (embed a ha κ)) (heatOp t (U x (embed a ha κ)))).re
  D_cyl : Set H_C
  hD_approx : let _ := instNormedC; ∀ a ha κ, κ ∈ K_re → embed a ha κ ∈ closure D_cyl
  hD_odd : let _ := instInnerC; ∀ v ∈ D_cyl, ((1 / 2 : ℂ) • (v - J_C v)) ∈ D_cyl
  rowVec : H_C → Vec2 → ∀ (j : ℕ) (R : ℝ), ((Fin (Nat.floor R * 2 ^ j) × Fin (Nat.floor R * 2 ^ j)) → Bool) → ℝ
  hrow_odd : let _ := instNormedC; ∀ v ∈ D_cyl, J_C v = -v → ∀ x j R σ, rowVec v x j R (fun p => !σ p) = -rowVec v x j R σ
  hlattice_comp : let _ := instInnerC; let _ := instNormedC
    ∀ v v' : H_C, v ∈ D_cyl → v' ∈ D_cyl → J_C v = -v → J_C v' = -v' → ∀ t : ℝ, 0 ≤ t → ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∃ J₀ : ℕ, ∀ j ≥ J₀, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀,
        let w : ℕ := 2 ^ j; let R_nat : ℕ := Nat.floor R; let k_t : ℕ := Nat.floor (R * t)
        ∀ x x' : Vec2, |x.1| ≤ (w : ℝ) / 8 → |x.2| ≤ (w : ℝ) / 8 →
          |x'.1| ≤ (w : ℝ) / 8 → |x'.2| ≤ (w : ℝ) / 8 → ‖((rowVec v x j R ⬝ᵥ (((torusLamTop (R_nat * w) (R_nat * w) (S.β R))⁻¹ • torusZTransfer (R_nat * w) (R_nat * w) (S.β R)) ^ k_t *ᵥ rowVec v' x' j R) : ℝ) : ℂ) - inner ℂ (U x v) (heatOp t (U x' v'))‖ ≤ C * Real.exp (-c * (w : ℝ))
instance (S : OddSpectrumSystem) (O : OddRowLimit S) : NormedAddCommGroup O.H_C := O.instNormedC
instance (S : OddSpectrumSystem) (O : OddRowLimit S) : InnerProductSpace ℂ O.H_C := O.instInnerC
instance (S : OddSpectrumSystem) (O : OddRowLimit S) : NormedAddCommGroup O.K := O.instNormedK
instance (S : OddSpectrumSystem) (O : OddRowLimit S) : InnerProductSpace ℂ O.K := O.instInnerK
/-- Interface for Lemma 3.1 (deriving covariance decay, clipped slab bounds, and the axis gap bound from sub-Gaussian `L^{2q}` moments together with `SourceSlabLimit`). `ha_mom` is Eq. (5.1) of Zenodo 25438636. `M` is any number between `2m` and `3m`. -/
structure SourceDecaySystem where
  m : ℝ
  M : ℝ
  hm_pos : 0 < m
  hM_lower : 2 * m < M
  hM_upper : M < 3 * m
  oddMasses : Finset ℝ
  hoddMasses : ∀ l ∈ oddMasses, m < l ∧ l ≤ M
  Ω : Type
  instMeas : MeasurableSpace Ω
  P : @Measure Ω instMeas
  instFinP : @IsFiniteMeasure Ω instMeas P
  a : ℕ → (Fin 4 → Vec3) → Fin 4 → Ω → ℝ
  C₀ : ℕ → ℝ
  hC₀ : ∀ k, 0 < C₀ k
  ha_meas : ∀ k x i, let _ : MeasurableSpace Ω := instMeas; AEStronglyMeasurable (a k x i) P
  ha_int : ∀ k x i, ∀ q : ℕ, 1 ≤ q → let _ : MeasurableSpace Ω := instMeas; Integrable (fun w => |a k x i w| ^ (2 * q)) P
  ha_mom : ∀ k x i, ∀ q : ℕ, 1 ≤ q → let _ : MeasurableSpace Ω := instMeas; (∫ w : Ω, |a k x i w| ^ (2 * q) ∂P) ≤ (C₀ k * Real.sqrt (2 * (q : ℝ))) ^ (2 * q)
instance (S : SourceDecaySystem) : MeasurableSpace S.Ω := S.instMeas
instance (S : SourceDecaySystem) : IsFiniteMeasure S.P := S.instFinP
noncomputable def SourceDecaySystem.UjDerivAbs (S : SourceDecaySystem) (k : ℕ) (x : Fin 4 → Vec3) : ℝ :=
  |@ursell4 S.Ω S.instMeas S.P (S.a k x)|
noncomputable def SourceDecaySystem.pairCov (S : SourceDecaySystem) (x : Fin 4 → Vec3) : ℝ :=
  (∫ w, S.a 0 x 0 w * S.a 0 x 1 w * S.a 0 x 2 w * S.a 0 x 3 w ∂S.P) -
    (∫ w, S.a 0 x 0 w * S.a 0 x 1 w ∂S.P) * (∫ w, S.a 0 x 2 w * S.a 0 x 3 w ∂S.P)
/-- Scaling-limit reflection invariance, unfiltered single-field odd spectral representation, and stationary torus row-chain convergence input for Lemma 3.1: no synthetic witness is proved; the intended instance is the 3D Ising scaling limit of the earlier paper by the same author, Zenodo 25438636, Theorem 2.1, Lemma 4.2, and Section 5.3. Note that `prop_oddspectrum_odd_discrete oddSys oddRow S.M` proves `oddSys.oddSpec ∩ Ioc S.m S.M` is finite, so such a finite set exists, and `hoddMasses_eq` says that `S.oddMasses` is this set. In `hlat_conv`, rounding of slab widths and inter-slab gaps to whole lattice rows (within 2 rows) is part of the scaling-limit convergence hypothesis. By field: `hrefl_law` is Theorem 2.1, `hspec_single` is Section 5.3, `hlat_conv` is Lemma 4.2 and Theorem 2.1. -/
structure SourceSlabLimit (S : SourceDecaySystem) where
  oddSys : OddSpectrumSystem
  oddRow : OddRowLimit oddSys
  hodd_m : oddSys.m = S.m
  hoddMasses_eq : ∀ l : ℝ, l ∈ S.oddMasses ↔ l ∈ oddSys.oddSpec ∧ S.m < l ∧ l ≤ S.M
  φ : (Vec3 → ℝ) → S.Ω → ℝ
  hφ_meas : ∀ f : Vec3 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → AEStronglyMeasurable (φ f) S.P
  test : ℕ → Fin 4 → Vec3 → (Vec3 → ℝ)
  htest_sm : ∀ k i x₀, ContDiff ℝ ∞ (test k i x₀)
  htest_supp : ∀ k i x₀, HasCompactSupport (test k i x₀) ∧ tsupport (test k i x₀) ⊆ { y : Vec3 | dist3 y x₀ < 2 }
  ha_eq : ∀ k x i, S.a k x i = φ (ampKernel S.m S.oddMasses.toList (test k i (x i)))
  hrefl_law : ∀ e : Vec3, normSq3 e = 1 → ∀ (t₀ : ℝ) (f : Vec3 → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f → S.P.map (φ (reflectTest e t₀ f)) = S.P.map (φ f)
  hspec_single : ∀ (e : Vec3) (Fr : Vec3 → Vec3), normSq3 e = 1 → IsOrthoFrame e Fr → ∀ (g : Vec3 → ℝ), ContDiff ℝ ∞ g →
      HasCompactSupport g → tsupport g ⊆ { y : Vec3 | 0 < y.1 } → ∃ μ_odd : Measure (ℝ × Vec2),
      μ_odd { q : ℝ × Vec2 | q.1 ∉ oddSys.oddSpec } = 0 ∧ Integrable (fun q : ℝ × Vec2 => ‖∫ y : Vec3, halfspaceExp (Real.sqrt (q.1 ^ 2 +
      normSq2 q.2)) q.2 y * (g y : ℂ)‖ ^ 2) μ_odd ∧ ∀ (t₀ d : ℝ), 0 ≤ d → ∀ f : Vec3 → ℝ, (∀ y, f (add3 (Fr y) (smul3 (t₀ +
      d) e)) = g y) → (∫ (w : S.Ω), φ f w * φ (reflectTest e t₀ f) w ∂S.P) = ∫ q : ℝ × Vec2, Real.exp (-2 * d * Real.sqrt (q.1 ^ 2 +
      normSq2 q.2)) * ‖∫ y : Vec3, halfspaceExp (Real.sqrt (q.1 ^ 2 + normSq2 q.2)) q.2 y * (g y : ℂ)‖ ^ 2 ∂μ_odd
  zR : ℝ → ℝ
  hlat_conv : ∀ (e : Vec3) (Fr : Vec3 → Vec3), normSq3 e = 1 → IsOrthoFrame e Fr → ∀ (s : ℕ) (a b : Fin (s + 1) → ℝ), (∀ q, a q ≤ b q) → (∀ q : Fin s, b q.castSucc ≤ a q.succ) → ∀ (r : ℕ) (idx : Fin r → Fin (s + 1)) (g : Fin r → (Vec3 → ℝ)), (∀ p, ContDiff ℝ ∞ (g p) ∧ HasCompactSupport (g p) ∧ tsupport (g p) ⊆ { y : Vec3 | a (idx p) ≤ dot3 e y ∧ dot3 e y ≤ b (idx p) }) → ∀ (Ψ : (Fin r → ℝ) → ℝ), Continuous Ψ → (∃ M_Ψ, ∀ v, |Ψ v| ≤ M_Ψ) → ∀ ε > 0, ∃ J₀ : ℕ, ∀ j ≥ J₀, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀,
      let R_nat := Nat.floor R; let w := 2 ^ j
      ∀ ψ₀ : TorusSlice (R_nat * w) (R_nat * w) → ℝ, (∀ σ, 0 < ψ₀ σ) → ψ₀ ⬝ᵥ ψ₀ = 1 → torusNormTransfer (R_nat * w) (R_nat * w) (oddSys.β R) *ᵥ ψ₀ = ψ₀ → ∀ l_gap : Fin s → ℕ, (∀ q, R * (a q.succ - b q.castSucc) - 2 ≤ (l_gap q : ℝ) ∧ (l_gap q : ℝ) ≤ R * (a q.succ - b q.castSucc)) →
          let m_bl : Fin (s + 1) → ℕ := fun q => Nat.floor (R * (b q - a q))
          let off : Fin (s + 1) → ℕ := fun q =>
            (∑ u ∈ Finset.univ.filter (fun u : Fin (s + 1) => u.1 < q.1), m_bl u) + (∑ u ∈ Finset.univ.filter (fun u : Fin s => u.1 < q.1), l_gap u)
          let N_tot : ℕ := (∑ q : Fin (s + 1), m_bl q) + (∑ q : Fin s, l_gap q)
          |rowChainExpect (R_nat * w) (R_nat * w) (oddSys.β R) ψ₀ N_tot (fun σ => Ψ (fun p => latSmear (zR R) Fr ((a (idx p) + b (idx p)) / 2) (g p) R (m_bl (idx p)) (rowChainSubClamp (off (idx p)) (m_bl (idx p)) σ))) - (∫ x : S.Ω, Ψ (fun p => φ (g p) x) ∂S.P)| < ε
/-- Interface for Lemma 4.1 and Proposition 4.2. The two-point function `G` with its Yukawa tail and the four-current measure `μ_D` are from Zenodo 25438636, Theorems 1.1 and 2.1. -/
structure FourCurrentSystem where
  m : ℝ
  Z : ℝ
  hm_pos : 0 < m
  hZ_pos : 0 < Z
  source : SourceDecaySystem
  hsource_m : source.m = m
  oddMasses : Finset ℝ
  hsource_odd : source.oddMasses = oddMasses
  pairings : Finset Pairing4
  hpairings_card : pairings.card = 2
  G : Vec3 → ℝ
  hG_meas : AEStronglyMeasurable G volume
  hG_nonneg : ∀ x : Vec3, 0 ≤ G x
  hG_even : ∀ x : Vec3, G (neg3 x) = G x
  hG_loc : LocallyIntegrable G volume
  hG_yukawa : ∃ R₀ ε C_G : ℝ, 0 < R₀ ∧ 0 < ε ∧ 0 ≤ C_G ∧ ∀ x : Vec3, R₀ < norm3 x → |G x - Z * yukawaKernel m x| ≤ C_G * Real.exp (-(m + ε) * norm3 x) / norm3 x
  μ_D : Measure (Vec3 × Vec3 × Vec3)
  instLocFinD : IsLocallyFiniteMeasure μ_D
  b : Vec3 → ℝ
  hb_sm : ContDiff ℝ ∞ b
  hb_supp : HasCompactSupport b
  hb_ball : tsupport b ⊆ { y : Vec3 | norm3 y < 1 }
  hb_radial : ∃ g_rad : ℝ → ℝ, ∀ y : Vec3, b y = g_rad (norm3 y)
  hb_norm_e1 : ∫ y : Vec3, Real.exp (m * y.1) * b y = 1
instance (S : FourCurrentSystem) : IsLocallyFiniteMeasure S.μ_D := S.instLocFinD
noncomputable def FourCurrentSystem.D_dens (S : FourCurrentSystem) (u : Vec3 × Vec3 × Vec3) : ℝ := (S.μ_D.rnDeriv volume u).toReal
noncomputable def FourCurrentSystem.psiKernel (S : FourCurrentSystem) : Vec3 → ℝ := filterOpList S.m S.oddMasses.toList S.b
noncomputable def FourCurrentSystem.Upsi_dens (S : FourCurrentSystem) (u : Vec3 × Vec3 × Vec3) : ℝ := smearedUrsell4 S.psiKernel S.D_dens u
noncomputable def FourCurrentSystem.Uj_dens (S : FourCurrentSystem) (u : Vec3 × Vec3 × Vec3) : ℝ := smearedUrsell4 (ampKernel S.m S.oddMasses.toList S.b) S.D_dens u
/-- Scaling-limit lattice four-current input for Lemma 4.1 and Proposition 4.2: no synthetic witness is proved; the intended instance is the 3D Ising scaling limit of the earlier paper by the same author, Zenodo 25438636, Theorem 2.1, together with the lattice two-current and four-current inequalities of Huang, Hexagon `2612.02399v2` (2026), Eq. (2.5) and Proposition 2.2, Eq. (2.13). By field: `hhuang25_1` and `hhuang25_2` are Eq. (2.5) and `hhuang213` is Eq. (2.13) of Huang, after rescaling the spins; `hcent_maj` is Section 2.1 of Zenodo 25438636 with ferromagnetic monotonicity; `hG2_weak` and `hD4_weak` are the convergence of moments in Theorem 2.1; `hg_step1` to `hg_step3` are the exhaustion by boxes. -/
structure FourCurrentLatticeLimit (S : FourCurrentSystem) where
  M : ℕ → ℕ
  hM_pos : ∀ n, 0 < M n
  hM_top : Tendsto M atTop atTop
  g : ℕ → (ℤ × ℤ × ℤ) → ℝ
  hg_nn : ∀ n k, 0 ≤ g n k
  hg_sym1 : ∀ (n : ℕ) (a b c : ℤ), g n (-a, b, c) = g n (a, b, c)
  hg_sym2 : ∀ (n : ℕ) (a b c : ℤ), g n (a, -b, c) = g n (a, b, c)
  hg_sym3 : ∀ (n : ℕ) (a b c : ℤ), g n (a, b, -c) = g n (a, b, c)
  hg_step1 : ∀ (n : ℕ) (a b c : ℤ), 0 ≤ a → IsReflectionBoxLimitPair (g n) (a + 1, b, c) (a, b, c)
  hg_step2 : ∀ (n : ℕ) (a b c : ℤ), 0 ≤ b → IsReflectionBoxLimitPair (g n) (a, b + 1, c) (a, b, c)
  hg_step3 : ∀ (n : ℕ) (a b c : ℤ), 0 ≤ c → IsReflectionBoxLimitPair (g n) (a, b, c + 1) (a, b, c)
  C_p : ℝ
  p : ℝ
  hCp : 0 ≤ C_p
  hp0 : 0 ≤ p
  hp : p < 3 / 2
  hcent_maj : ∀ n, ∀ᵐ u : Vec3 ∂volume, |centeredMeshInterp1 1 (M n) (g n) u| ≤ C_p * (norm3 u) ^ (-p)
  hG2_weak : ∀ Φ : Vec3 × Vec3 → ℝ, Continuous Φ → HasCompactSupport Φ → (∀ q, 0 ≤ Φ q) → Tendsto (fun n => ∫ q : Vec3 × Vec3, Φ q * floorDiffInterp (1 / (M n : ℝ)) (g n) q.1 q.2 ∂volume) atTop (nhds (∫ q : Vec3 × Vec3, Φ q * S.G (sub3 q.1 q.2) ∂volume))
  D_diff : ℕ → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → ℝ
  hDn_nn : ∀ n x, 0 ≤ D_diff n x
  hhuang25_1 : ∀ n a b c, D_diff n (a, b, c) ≤ g n (subZ3 a c) * g n b
  hhuang25_2 : ∀ n a b c, D_diff n (a, b, c) ≤ g n (subZ3 a b) * g n c
  hhuang213 : ∀ (N : ℕ), 0 < N → ∀ (w : Vec3 → ℝ), Continuous w → (∀ u, 0 ≤ w u) → (∀ u, u ∉ cube3 (N : ℝ) → w u = 0) → ∀ n (x : Fin 4 → MeshCell (N * M n)),
      let G_lat : MeshCell (N * M n) → MeshCell (N * M n) → ℝ := fun a b =>
        g n (subZ3 (meshCellToZ3 b) (meshCellToZ3 a))
      let w_lat : MeshCell (N * M n) → ℝ := fun j => w (meshCellOrigin (N : ℝ) (N * M n) j)
      (∑ u : MeshCell (N * M n), w_lat u * G_lat u (x 0) * G_lat u (x 1) * G_lat u (x 2) * G_lat u (x 3)) ^ 2 ≤ meshD4OfDiff (D_diff n) x * ∑ π ∈ S.pairings, ∑ u : MeshCell (N * M n), ∑ v : MeshCell (N * M n), w_lat u * w_lat v * G_lat u v ^ 2 * latSitePairingH G_lat x u v π
  hD4_weak : ∀ Φ : Vec3 × Vec3 × Vec3 × Vec3 → ℝ, Continuous Φ → HasCompactSupport Φ → (∀ x, 0 ≤ Φ x) → Tendsto (fun n => ∫ x, Φ x * floorD4Cont (1 / (M n : ℝ)) (D_diff n) x ∂volume) atTop (nhds (∫ x4 : Vec3, ∫ u : Vec3 × Vec3 × Vec3, Φ (add3 u.1 x4, add3 u.2.1 x4, add3 u.2.2 x4, x4) ∂S.μ_D))
/-- Scaling-limit tested-field realization linking `S.μ_D` to `ursell4` of the tested fields, among them the amputated source field `S.source.a 0`. Mean zero is not asked for. In the intended instance it holds by the spin flip, and `ursell4` is the connected four-point function there: no synthetic witness is proved; the intended instance is the 3D Ising scaling limit of the earlier paper by the same author, Zenodo 25438636, Theorem 2.1, with the moment bounds of Eq. (5.1) there (`hφ_mem`). -/
structure FourCurrentTestedField (S : FourCurrentSystem) where
  φ : (Vec3 → ℝ) → S.source.Ω → ℝ
  hφ_mem : ∀ f : Vec3 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → MemLp (φ f) 4 S.source.P
  hsource_a0 : ∀ (x : Fin 4 → Vec3) (i : Fin 4) (w : S.source.Ω), S.source.a 0 x i w = φ (fun z => ampKernel S.m S.oddMasses.toList S.b (sub3 (x i) z)) w
  hD_def_mu : ∀ f : Fin 4 → Vec3 → ℝ, (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) → @ursell4 S.source.Ω S.source.instMeas S.source.P (fun i w => φ (f i) w) = -(2 : ℝ) * ∫ x4 : Vec3, ∫ u : Vec3 × Vec3 × Vec3, f 0 (add3 u.1 x4) * f 1 (add3 u.2.1 x4) * f 2 (add3 u.2.2 x4) * f 3 x4 ∂S.μ_D
noncomputable def FourCurrentSystem.L (S : FourCurrentSystem) (a : Vec3) : ℝ := ∫ x : Vec3, Real.exp (dot3 a x) * S.G x
noncomputable def FourCurrentSystem.B (S : FourCurrentSystem) (a : Vec3) : ℝ := ∫ x : Vec3, Real.exp (dot3 a x) * (S.G x) ^ 2
noncomputable def FourCurrentSystem.LqD (S : FourCurrentSystem) (q : Fin 4 → Vec3) : ℝ := ∫ u : Vec3 × Vec3 × Vec3, Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * S.D_dens u
noncomputable def FourCurrentSystem.LqUj (S : FourCurrentSystem) (q : Fin 4 → Vec3) : ℝ := ∫ u : Vec3 × Vec3 × Vec3, Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * S.Uj_dens u
noncomputable def FourCurrentSystem.intJ (S : FourCurrentSystem) (z : ℝ) (e : Vec2) : ℝ := ∫ s : ℝ, ∫ s' : ℝ, JSliceSubthreshold S.m z e S.Uj_dens s s'
/-- Interface for Proposition 5.1 (decomposition on a fixed neighborhood of the threshold, written with densities `(d_T, ρ_S)` against finite measures `(μ_R, μ_S)` supported on the momentum ball `ball2 rP`, with `c_T` defined directly as the spatial `X`-Fourier transform of `fourCurrent.Uj_dens`). The scalar decay estimates are derived from `PairSpectralLimit` and Lemma 3.1. `hsub_id` is an assumed subtraction in the time domain: tested against bounded `φ`, the remainder `d_T` is `c_T` minus the low-energy term with density `ρ_S` for `T ≥ 0`. In the paper this defines the remainder `D_T`. Proposition 5.1 derives the holomorphic part and the Cauchy integral from it. -/
structure FixedDiskSystem where
  m : ℝ
  B : ℝ
  M : ℝ
  rP : ℝ
  hm_pos : 0 < m
  hB_lower : 2 * m < B
  hB_upper : B < M
  hrP_pos : 0 < rP
  fourCurrent : FourCurrentSystem
  hfc_m : fourCurrent.m = m
  hfc_M : fourCurrent.source.M = M
  μ_R : Measure Vec2
  instFinR : IsFiniteMeasure μ_R
  hμR_supp : μ_R (ball2 rP)ᶜ = 0
  μ_S : Measure (ℝ × Vec2)
  instFinS : IsFiniteMeasure μ_S
  hμS_supp : μ_S { q : ℝ × Vec2 | q.2 ∉ ball2 rP } = 0
  ρ_S : (ℝ × Vec2) → ℝ → Vec2 → ℝ → Vec2 → ℂ
  d_T : ℝ → Vec2 → ℝ → Vec2 → ℝ → Vec2 → ℂ
  hρ_meas : Measurable (fun q : (ℝ × Vec2) × ℝ × Vec2 × ℝ × Vec2 => ρ_S q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
  hd_meas : Measurable (fun q : ℝ × Vec2 × ℝ × Vec2 × ℝ × Vec2 => d_T q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
  hρ_int : ∀ s s' : ℝ, ∀ y y' : Vec2, IntegrableOn (fun q : ℝ × Vec2 => ρ_S q s y s' y') (Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2)) μ_S
  hd_int : ∀ T s s' : ℝ, ∀ y y' : Vec2, Integrable (fun P : Vec2 => d_T T P s y s' y') μ_R
  hsub_id : ∀ (T s s' : ℝ) (y y' : Vec2) (φ : Vec2 → ℂ), Measurable φ → (∃ M_φ : ℝ, ∀ P : Vec2, ‖φ P‖ ≤ M_φ) → (∀ P : Vec2, ¬ norm2 P < rP → φ P = 0) → (∫ P : Vec2, φ P * d_T T P s y s' y' ∂μ_R) = (∫ P in ball2 rP, φ P * fixedDiskCT fourCurrent.Uj_dens T P s y s' y') - if 0 ≤ T then ∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2), φ q.2 * ((Real.exp (-T * q.1) : ℝ) : ℂ) * ρ_S q s y s' y' ∂μ_S else 0
instance (S : FixedDiskSystem) : IsFiniteMeasure S.μ_R := S.instFinR
instance (S : FixedDiskSystem) : IsFiniteMeasure S.μ_S := S.instFinS
/-- Scaling-limit joint spectral representation of separated pair correlations for Proposition 5.1: no synthetic witness is proved; the intended instance is the 3D Ising scaling limit of the earlier paper by the same author, Zenodo 25438636, Theorem 2.1 and Section 5.1 (joint energy–momentum spectral theorem and Euclidean pair matrix elements). -/
structure PairSpectralLimit (S : FixedDiskSystem) (SL : SourceSlabLimit S.fourCurrent.source) where
  evenRow : EvenRowLimit SL.oddSys
  σ : Measure (ℝ × Vec2)
  instFinσ : IsFiniteMeasure σ
  hμS_eq : S.μ_S = σ.restrict (Set.Icc (2 * S.m) S.B ×ˢ ball2 S.rP)
  ν : ℝ → ℝ → Vec2 → Measure (ℝ × Vec2)
  instFinν : ∀ a s y, |s| / 2 + 2 ≤ a → IsFiniteMeasure (ν a s y)
  hν_mass : ∀ a s y, |s| / 2 + 2 ≤ a →
    (ν a s y Set.univ).toReal = S.fourCurrent.source.pairCov (reflectedPairCoords a s y)
  hν_shift : ∀ a h s y, |s| / 2 + 2 ≤ a → 0 ≤ h →
    ν (a + h) s y = (ν a s y).withDensity (fun q => ENNReal.ofReal (Real.exp (-2 * h * q.1)))
  hν_supp : ∀ a s y, |s| / 2 + 2 ≤ a →
    ν a s y { q : ℝ × Vec2 | ¬ (0 ≤ q.1 ∧ normSq2 q.2 ≤ q.1 ^ 2 ∧
      Real.sqrt (q.1 ^ 2 - normSq2 q.2) ∈ SL.oddSys.evenSpec) } = 0
  κ : ℝ → ℝ → Vec2 → ℝ → ℝ → Vec2 → ℝ × Vec2 → ℂ
  hκ_int : ∀ a s y a' s' y', |s| / 2 + 2 ≤ a → |s'| / 2 + 2 ≤ a' →
    Integrable (κ a s y a' s' y') σ
  hκ_cs : ∀ a s y a' s' y', |s| / 2 + 2 ≤ a → |s'| / 2 + 2 ≤ a' →
    ∀ f g : ℝ × Vec2 → ℝ, Measurable f → Measurable g → (∀ q, 0 ≤ f q) → (∀ q, 0 ≤ g q) →
      Integrable (fun q => (f q) ^ 2) (ν a s y) →
      Integrable (fun q => (g q) ^ 2) (ν a' s' y') →
      Integrable (fun q => f q * g q * ‖κ a s y a' s' y' q‖) σ ∧
      (∫ q, f q * g q * ‖κ a s y a' s' y' q‖ ∂σ) ≤
        Real.sqrt (∫ q, (f q) ^ 2 ∂ν a s y) * Real.sqrt (∫ q, (g q) ^ 2 ∂ν a' s' y')
  hpairCov_eq : ∀ a s y a' s' y' T X, |s| / 2 + 2 ≤ a → |s'| / 2 + 2 ≤ a' → a + a' ≤ T →
    (S.fourCurrent.source.pairCov (pairCoords T s s' X y y') : ℂ) =
      ∫ q : ℝ × Vec2, Complex.exp (-(((T - a - a') * q.1 : ℝ) : ℂ) +
        Complex.I * ((dot2 q.2 X : ℝ) : ℂ)) * κ a s y a' s' y' q ∂σ
  hρS_eq : ∀ s s' y y',
    let a := |s| / 2 + 2; let a' := |s'| / 2 + 2
    ∀ᵐ q : ℝ × Vec2 ∂S.μ_S,
      S.ρ_S q s y s' y' = ((2 * Real.pi : ℂ) ^ 2) *
        Complex.exp ((((a + a') * q.1 : ℝ) : ℂ)) * κ a s y a' s' y' q
instance (S : FixedDiskSystem) (SL : SourceSlabLimit S.fourCurrent.source) (PS : PairSpectralLimit S SL) : IsFiniteMeasure PS.σ := PS.instFinσ
noncomputable def FixedDiskSystem.c_T (S : FixedDiskSystem) (T : ℝ) (P : Vec2) (s : ℝ) (y : Vec2) (s' : ℝ) (y' : Vec2) : ℂ := fixedDiskCT S.fourCurrent.Uj_dens T P s y s' y'
noncomputable def FixedDiskSystem.JVal (S : FixedDiskSystem) (z : ℂ) (P : Vec2) (s : ℝ) (k : CVec2) (s' : ℝ) (k' : CVec2) : ℂ := ∫ p : ℝ × Vec2 × Vec2, Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) - Complex.I * cdot2 k' (ofRealVec2 p.2.2)) * S.c_T p.1 P s p.2.1 s' p.2.2
noncomputable def FixedDiskSystem.FVal (S : FixedDiskSystem) (z : ℂ) (P : Vec2) (s : ℝ) (k : CVec2) (s' : ℝ) (k' : CVec2) : ℂ := ∫ p : ℝ × Vec2 × Vec2, Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) - Complex.I * cdot2 k' (ofRealVec2 p.2.2)) * fixedDiskCT S.fourCurrent.Upsi_dens p.1 P s p.2.1 s' p.2.2
noncomputable def FixedDiskSystem.RDens (S : FixedDiskSystem) (r : ℝ) (z : ℂ) (P : Vec2) (s s' : ℝ) (k k' : CVec2) : ℂ := if (∫⁻ p : ℝ × Vec2 × Vec2, ENNReal.ofReal (fixedDiskWeightR S.m r p * ‖S.d_T p.1 P s p.2.1 s' p.2.2‖)) ≠ ⊤ then ∫ p : ℝ × Vec2 × Vec2, Complex.exp (z * (p.1 : ℂ) + Complex.I * cdot2 k (ofRealVec2 p.2.1) - Complex.I * cdot2 k' (ofRealVec2 p.2.2)) * S.d_T p.1 P s p.2.1 s' p.2.2 else 0
noncomputable def FixedDiskSystem.nuDens (S : FixedDiskSystem) (r : ℝ) (q : ℝ × Vec2) (s s' : ℝ) (k k' : CVec2) : ℂ := if (∫⁻ p : Vec2 × Vec2, ENNReal.ofReal (fixedDiskWeightS r p * ‖S.ρ_S q s p.1 s' p.2‖)) ≠ ⊤ then ∫ p : Vec2 × Vec2, Complex.exp (Complex.I * cdot2 k (ofRealVec2 p.1) - Complex.I * cdot2 k' (ofRealVec2 p.2)) * S.ρ_S q s p.1 s' p.2 else 0
/-- Conclusion predicate of Proposition 5.1 at radius `r` and exponential decay constants `(C, c)`. -/
def FixedDiskSystem.IsRadius (S : FixedDiskSystem) (r C c : ℝ) : Prop :=
    Measurable (fun q : ℂ × Vec2 × ℝ × ℝ × CVec2 × CVec2 => S.RDens r q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) ∧
    Measurable (fun q : (ℝ × Vec2) × ℝ × ℝ × CVec2 × CVec2 => S.nuDens r q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ∧
    (∀ (P : Vec2) (s s' : ℝ), DifferentiableOn ℂ (fun w : ℂ × CVec2 × CVec2 => S.RDens r w.1 P s s' w.2.1 w.2.2) { w : ℂ × CVec2 × CVec2
    | ‖w.1 - (2 * S.m : ℂ)‖ < r ∧ imNorm2 w.2.1 < r ∧ imNorm2 w.2.2 < r }) ∧ (∀ (q : ℝ × Vec2) (s s' : ℝ),
    DifferentiableOn ℂ (fun w : CVec2 × CVec2 => S.nuDens r q s s' w.1 w.2) { w : CVec2 × CVec2 | imNorm2 w.1 < r ∧ imNorm2 w.2 < r }) ∧
    (∀ (s s' : ℝ) (φ : Vec2 → ℂ), Measurable φ → (∃ M_φ : ℝ, ∀ P : Vec2, ‖φ P‖ ≤ M_φ) →
    DifferentiableOn ℂ (fun w : ℂ × CVec2 × CVec2 => ∫ P : Vec2, φ P *
    S.RDens r w.1 P s s' w.2.1 w.2.2 ∂S.μ_R) { w : ℂ × CVec2 × CVec2 | ‖w.1 - (2 * S.m : ℂ)‖ < r ∧ imNorm2 w.2.1 < r ∧
    imNorm2 w.2.2 < r } ∧ DifferentiableOn ℂ (fun w : ℂ × CVec2 × CVec2 => ∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), φ q.2 *
    S.nuDens r q s s' w.2.1 w.2.2 / ((q.1 : ℂ) - w.1) ∂S.μ_S) { w : ℂ × CVec2 × CVec2 | w.1 ∉ (Complex.ofReal '' Set.Icc (2 * S.m) S.B) ∧
    imNorm2 w.2.1 < r ∧ imNorm2 w.2.2 < r }) ∧ (∀ (z : ℂ) (s s' : ℝ) (k k' : CVec2), ‖z - (2 * S.m : ℂ)‖ < r → imNorm2 k < r →
    imNorm2 k' < r → Integrable (fun P : Vec2 => S.RDens r z P s s' k k') S.μ_R ∧
    IntegrableOn (fun q : ℝ × Vec2 => S.nuDens r q s s' k k') (Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2)) S.μ_S ∧ (∫ P : Vec2,
    ‖S.RDens r z P s s' k k'‖ ∂S.μ_R) + (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), ‖S.nuDens r q s s' k k'‖ ∂S.μ_S) ≤ C *
    Real.exp (-c * (|s| + |s'|))) ∧ (∀ (z : ℂ) (s s' : ℝ) (k k' : CVec2), ‖z - (2 * S.m : ℂ)‖ < r → z.re < 2 * S.m → imNorm2 k < r →
    imNorm2 k' < r → Integrable (fun p : Vec2 × (ℝ × Vec2 × Vec2) => Complex.exp (z * (p.2.1 : ℂ) + Complex.I *
    cdot2 k (ofRealVec2 p.2.2.1) - Complex.I * cdot2 k' (ofRealVec2 p.2.2.2)) *
    S.c_T p.2.1 p.1 s p.2.2.1 s' p.2.2.2) ((volume.restrict (ball2 S.rP)).prod volume) ∧ ∀ (φ : Vec2 → ℂ), Measurable φ → (∃ M_φ : ℝ,
    ∀ P : Vec2, ‖φ P‖ ≤ M_φ) → (∀ P : Vec2, ¬ norm2 P < S.rP → φ P = 0) → (∫ P in ball2 S.rP, φ P * S.JVal z P s k s' k') = (∫ P : Vec2,
    φ P * S.RDens r z P s s' k k' ∂S.μ_R) + (∫ q in Set.Icc (2 * S.m) S.B ×ˢ (Set.univ : Set Vec2), φ q.2 *
    S.nuDens r q s s' k k' / ((q.1 : ℂ) - z) ∂S.μ_S))
/-- Interface for Lemma 6.1 and Proposition 6.3, carrying a `FixedDiskSystem` together with its
decomposition from Proposition 5.1 (`FixedDiskSystem.IsRadius`). In `Statements.lean`,
both `lem_lszdouble` and `prop_lszphysical` construct `S : LSZDoubleSystem` in their conclusion via
`prop_fixedisk`. -/
structure LSZDoubleSystem where
  fixedDisk : FixedDiskSystem
  r₀ : ℝ
  C_J : ℝ
  c_J : ℝ
  s : ℝ
  s' : ℝ
  hr₀ : 0 < r₀
  hr₀_le : r₀ ≤ fixedDisk.rP
  hCJ : 0 < C_J
  hcJ : 0 < c_J
  hs_gt : 2 < s
  hs'_gt : 2 < s'
  hradius : fixedDisk.IsRadius r₀ C_J c_J
abbrev LSZDoubleSystem.m (S : LSZDoubleSystem) : ℝ := S.fixedDisk.m
lemma LSZDoubleSystem.hm_pos (S : LSZDoubleSystem) : 0 < S.m := S.fixedDisk.hm_pos
abbrev LSZDoubleSystem.fourCurrent (S : LSZDoubleSystem) : FourCurrentSystem := S.fixedDisk.fourCurrent
abbrev LSZDoubleSystem.B (S : LSZDoubleSystem) : ℝ := S.fixedDisk.B
abbrev LSZDoubleSystem.μ_R (S : LSZDoubleSystem) : Measure Vec2 := S.fixedDisk.μ_R
abbrev LSZDoubleSystem.μ_S (S : LSZDoubleSystem) : Measure (ℝ × Vec2) := S.fixedDisk.μ_S
instance (S : LSZDoubleSystem) : IsFiniteMeasure S.μ_R := S.fixedDisk.instFinR
instance (S : LSZDoubleSystem) : IsFiniteMeasure S.μ_S := S.fixedDisk.instFinS
noncomputable def LSZDoubleSystem.R_J (S : LSZDoubleSystem) : ℂ → Vec2 → ℝ → ℝ → CVec2 → CVec2 → ℂ := S.fixedDisk.RDens S.r₀
noncomputable def LSZDoubleSystem.ν_J (S : LSZDoubleSystem) : (ℝ × Vec2) → ℝ → ℝ → CVec2 → CVec2 → ℂ := S.fixedDisk.nuDens S.r₀
noncomputable def LSZDoubleSystem.JDens (S : LSZDoubleSystem) (z : ℂ) (P : Vec2) (u v : ℝ) (k k' : CVec2) : ℂ := S.fixedDisk.JVal z P u k v k'
noncomputable def LSZDoubleSystem.ATest (S : LSZDoubleSystem) (z : ℂ) (φ : Vec2 → ℂ) (k k' : CVec2) : ℂ := lszDoubleATest S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J z φ k k'
noncomputable def LSZDoubleSystem.FTest (S : LSZDoubleSystem) (z : ℂ) (φ : Vec2 → ℂ) (k k' : CVec2) : ℂ := lszDoubleFTest S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J z φ k k'
noncomputable def LSZDoubleSystem.ADensity (S : LSZDoubleSystem) (z : ℂ) (P : Vec2) (k k' : CVec2) : ℂ := lszDoubleADensity S.m S.s S.s' S.JDens z P k k'
def LSZDoubleSystem.upperBoundaryZeroAt (S : LSZDoubleSystem) (I₀ : Set ℝ) (rP₀ : ℝ) (n₁ n₂ : UnitCircle) : Prop := ∀ χ : Vec2 → ℝ,
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP₀ → ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I₀ →
    ∀ θ₁ θ₂ : ℝ, thetaToUnit θ₁ = n₁ → thetaToUnit θ₂ = n₂ → (∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), Integrable (fun x : ℝ => (φ x : ℂ) *
    lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J χ ((x : ℂ) + (ε : ℂ) * Complex.I) (θ₁ : ℂ) (θ₂ : ℂ))) ∧
    Tendsto (fun ε : ℝ => ∫ x : ℝ, (φ x : ℂ) * lszDoubleATestBoosted S.m S.B S.s S.s' S.μ_R S.μ_S S.R_J S.ν_J χ ((x : ℂ) + (ε : ℂ) *
    Complex.I) (θ₁ : ℂ) (θ₂ : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
def IsPhysicalPatch (m eps0 : ℝ) (I₀ : Set ℝ) (rP₀ : ℝ) : Prop := IsOpen I₀ ∧ I₀.Nonempty ∧ I₀ ⊆ Set.Ioo (2 * m) (2 * m + eps0) ∧ 0 < rP₀ ∧ ∀ E ∈ I₀, ∀ P ∈ ball2 rP₀, 4 * m ^ 2 < E ^ 2 - normSq2 P
/-! ### Scaling-Limit Spin-Pair Field Reconstruction & Haag–Ruelle Packets (Sections 6.2–6.3) -/
noncomputable def minkowskiInvFT2 (M : SchwartzMap (Vec3 × Vec3) ℂ) (x₁ x₂ : Vec3) : ℂ := ((2 * Real.pi : ℂ) ^ 6)⁻¹ * ∫ k : Vec3 × Vec3, Complex.exp (Complex.I * (((-k.1.1 * x₁.1 + dot2 k.1.2 x₁.2 - k.2.1 * x₂.1 + dot2 k.2.2 x₂.2 : ℝ) : ℂ))) * M k
noncomputable def minkowskiFT (g : Vec3 → ℂ) (k : Vec3) : ℂ := ∫ x : Vec3, g x * Complex.exp (Complex.I * ((k.1 * x.1 - dot2 k.2 x.2 : ℝ) : ℂ))
def IsOrderedEuclSupp (h : SchwartzMap (Vec3 × Vec3) ℂ) : Prop := ∃ α β : ℝ, 0 < α ∧ ∀ p : Vec3 × Vec3, h p ≠ 0 → α ≤ p.2.1 ∧ p.2.1 + α ≤ p.1.1 ∧ p.1.1 ≤ β
def IsSmoothCompactProfile (f : Vec2 × Vec2 → ℂ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f
def PacketIn (m : ℝ) (I : Set ℝ) (rP : ℝ) (U : Set UnitCircle) (f : Vec2 × Vec2 → ℂ) : Prop := IsSmoothCompactProfile f ∧ ∀ p ∈ tsupport f, omega m p.1 + omega m p.2 ∈ I ∧ add2 p.1 p.2 ∈ ball2 rP ∧ ∃ n ∈ U, invBoostDir m (add2 p.1 p.2) (smul2 (1 / 2) (sub2 p.1 p.2)) = n.1
noncomputable def FourCurrentSystem.S4_pair (S : FourCurrentSystem) (y₁ y₂ x₁ x₂ : Vec3) : ℝ := -2 * S.D_dens (sub3 y₁ x₂, sub3 y₂ x₂, sub3 x₁ x₂) + S.G (sub3 y₁ y₂) * S.G (sub3 x₁ x₂) + S.G (sub3 y₁ x₁) * S.G (sub3 y₂ x₂) + S.G (sub3 y₁ x₂) * S.G (sub3 y₂ x₁)
/-- Scaling-limit Osterwalder–Schrader reconstruction, joint Schwartz field smearing, one-spin mass-shell spectral measure, ordered Euclidean pair states, and product-profile Haag–Ruelle packets for Sections 6.2–6.3: no synthetic witness is proved; the intended instance is the 3D Ising scaling limit of the earlier paper by the same author, Zenodo 25438636, Sections 5.1, 5.3, and Proposition 5.4. The identification `hpairE_eq_field2` is stated for compactly supported tests (Kravchuk, Qiao and Rychkov, JHEP 08 (2021) 094, Section 6.7.1, print the scalar products of two pairs of fields (6.92), of two Euclidean pairs (6.95) and the mixed one (6.97); with them the difference of the two vectors has norm 0), with the bound `hpairE_bound` from the remark on joint Schwartz tests in Section 5.1 of the earlier paper; `hW_product_limit`, the assumed norm limits from which Lemma 6.2 is derived, is stated for fields with compactly supported smears `g₁`, `g₂`. The library proves both for wider classes: `SpinPairFieldLimit.pairE_eq_field2` for tests that are Schwartz in space, and `W_product_limit` for compactly supported Schwartz cutoffs of positive energy in the mass window with disjoint velocities. By field: `σ` and `hG_spec` are Section 5.3, `hpairE_inner` and `hpairE_vac` Section 5.1, `Wout` and `Win` Proposition 5.4. -/
structure SpinPairFieldLimit (S : FourCurrentSystem) (SL : SourceSlabLimit S.source) where
  X : Type
  instMeasX : MeasurableSpace X
  ν : @Measure X instMeasX
  hν_sf : @SigmaFinite X instMeasX ν
  en : X → ℝ
  hen_meas : @Measurable X ℝ instMeasX _ en
  hen_nn : ∀ x, 0 ≤ en x
  mom : X → Vec2
  hmom_meas : @Measurable X Vec2 instMeasX _ mom
  vac : let _ := instMeasX; Lp ℂ 2 ν
  hvac_norm : let _ := instMeasX; ‖vac‖ = 1
  hvac_supp : let _ := instMeasX; ∀ᵐ x ∂ν, (en x ≠ 0 ∨ mom x ≠ (0, 0)) → (vac : X → ℂ) x = 0
  hvac_unique : let _ := instMeasX; ∀ v : Lp ℂ 2 ν, (∀ᵐ x ∂ν, (en x ≠ 0 ∨ mom x ≠ (0, 0)) → (v : X → ℂ) x = 0) → ∃ c : ℂ, v = c • vac
  σ : Measure ℝ
  ε₁ : ℝ
  hε₁_pos : 0 < ε₁
  hσ_atom : σ {S.m} = ENNReal.ofReal S.Z
  hσ_gap_low : σ (Set.Iio S.m) = 0
  hσ_gap_hi : σ (Set.Ioo S.m (S.m + ε₁)) = 0
  hσ_poly : ∃ (C_σ : ℝ) (N_σ : ℕ), 0 ≤ C_σ ∧ ∀ R : ℝ, 0 ≤ R → σ (Set.Iic R) ≤ ENNReal.ofReal (C_σ * (1 + R) ^ N_σ)
  hG_spec : ∀ (t : ℝ) (x : Vec2), 0 < t → (S.G (t, x) : ℂ) = ∫ lam : ℝ, (∫ p : Vec2, Complex.exp (-((t * Real.sqrt (lam ^ 2 + normSq2 p) : ℝ) : ℂ) + Complex.I * ((dot2 p x : ℝ) : ℂ)) / (((2 * Real.pi) ^ 2 * 2 * Real.sqrt (lam ^ 2 + normSq2 p) : ℝ) : ℂ)) ∂σ
  field1 : let _ := instMeasX; SchwartzMap Vec3 ℂ →L[ℂ] Lp ℂ 2 ν
  field2 : let _ := instMeasX; SchwartzMap (Vec3 × Vec3) ℂ →L[ℂ] Lp ℂ 2 ν
  hfield1_inner : let _ := instMeasX; ∀ f g : SchwartzMap Vec3 ℂ, inner ℂ (field1 f) (field1 g) = ∫ lam : ℝ, (∫ p : Vec2, starRingEnd ℂ (f (Real.sqrt (lam ^ 2 + normSq2 p), p)) * g (Real.sqrt (lam ^ 2 + normSq2 p), p) / (((2 * Real.pi) ^ 2 * 2 * Real.sqrt (lam ^ 2 + normSq2 p) : ℝ) : ℂ)) ∂σ
  hfield2_zero_of_field1 : let _ := instMeasX; ∀ (f g : SchwartzMap Vec3 ℂ) (M : SchwartzMap (Vec3 × Vec3) ℂ), (∀ k₁ k₂, M (k₁, k₂) = f k₁ * g k₂) → field1 f = 0 → field2 M = 0
  hfield2_specMul : let _ := instMeasX; ∀ (F : Vec3 → ℂ), F.HasTemperateGrowth → ∀ M M' : SchwartzMap (Vec3 × Vec3) ℂ, (∀ k₁ k₂, M' (k₁, k₂) = F (add3 k₁ k₂) * M (k₁, k₂)) → ∀ᵐ x ∂ν, F (en x, mom x) * (field2 M : X → ℂ) x = (field2 M' : X → ℂ) x
  hfield2_local : let _ := instMeasX; ∀ M M' : SchwartzMap (Vec3 × Vec3) ℂ, (∀ k₁ k₂, M' (k₁, k₂) = M (k₂, k₁)) → (∀ x₁ x₂ : Vec3, minkowskiInvFT2 M x₁ x₂ ≠ 0 → |x₁.1 - x₂.1| < norm2 (sub2 x₁.2 x₂.2)) → field2 M = field2 M'
  pairE : let _ := instMeasX; SchwartzMap (Vec3 × Vec3) ℂ → Lp ℂ 2 ν
  hpairE_inner : let _ := instMeasX; ∀ g h : SchwartzMap (Vec3 × Vec3) ℂ, IsOrderedEuclSupp g → IsOrderedEuclSupp h → ∀ t : ℝ, 0 ≤ t → (∫ x : X, starRingEnd ℂ ((pairE g : X → ℂ) x) * Complex.exp (-((t * en x : ℝ) : ℂ)) * (pairE h : X → ℂ) x ∂ν) = ∫ p : (Vec3 × Vec3) × (Vec3 × Vec3), starRingEnd ℂ (g p.1) * h p.2 * (S.S4_pair (theta3 p.1.1) (theta3 p.1.2) (add3 p.2.1 (t, 0, 0)) (add3 p.2.2 (t, 0, 0)) : ℂ)
  hpairE_vac : let _ := instMeasX; ∀ h : SchwartzMap (Vec3 × Vec3) ℂ, IsOrderedEuclSupp h → inner ℂ vac (pairE h) = ∫ p : Vec3 × Vec3, h p * (S.G (sub3 p.1 p.2) : ℂ)
  hpairE_add : let _ := instMeasX; ∀ h₁ h₂ : SchwartzMap (Vec3 × Vec3) ℂ, IsOrderedEuclSupp h₁ → IsOrderedEuclSupp h₂ → pairE (h₁ + h₂) = pairE h₁ + pairE h₂
  hpairE_bound : let _ := instMeasX; ∃ C : ℝ, 0 ≤ C ∧ ∀ h : SchwartzMap (Vec3 × Vec3) ℂ, IsOrderedEuclSupp h → ∀ B : ℝ, (∀ x₁ x₂ : Vec3, ‖h (x₁, x₂)‖ * (1 + normSq3 x₁) ^ 3 * (1 + normSq3 x₂) ^ 3 ≤ B) → ‖pairE h‖ ≤ C * B
  hpairE_eq_field2 : let _ := instMeasX; ∀ h M : SchwartzMap (Vec3 × Vec3) ℂ, HasCompactSupport (h : Vec3 × Vec3 → ℂ) → IsOrderedEuclSupp h → (∀ k₁ k₂ : Vec3, 0 ≤ k₁.1 → 0 ≤ k₁.1 + k₂.1 → M (k₁, k₂) = ∫ p : Vec3 × Vec3, h p * Complex.exp (-((p.2.1 * (k₁.1 + k₂.1) + (p.1.1 - p.2.1) * k₁.1 : ℝ) : ℂ) - Complex.I * ((dot2 k₁.2 p.1.2 + dot2 k₂.2 p.2.2 : ℝ) : ℂ))) → pairE h = field2 M
  Wout : let _ := instMeasX; (Vec2 × Vec2 → ℂ) → Lp ℂ 2 ν
  Win : let _ := instMeasX; (Vec2 × Vec2 → ℂ) → Lp ℂ 2 ν
  hWout_add : let _ := instMeasX; ∀ f g, IsSmoothCompactProfile f → IsSmoothCompactProfile g → Wout (fun p => f p + g p) = Wout f + Wout g
  hWout_smul : let _ := instMeasX; ∀ (c : ℂ) f, IsSmoothCompactProfile f → Wout (fun p => c * f p) = c • Wout f
  hWin_add : let _ := instMeasX; ∀ f g, IsSmoothCompactProfile f → IsSmoothCompactProfile g → Win (fun p => f p + g p) = Win f + Win g
  hWin_smul : let _ := instMeasX; ∀ (c : ℂ) f, IsSmoothCompactProfile f → Win (fun p => c * f p) = c • Win f
  hWout_inner : let _ := instMeasX; ∀ g f, IsSmoothCompactProfile g → IsSmoothCompactProfile f → inner ℂ (Wout g) (Wout f) = freePair S.m S.Z g f
  hWin_inner : let _ := instMeasX; ∀ g f, IsSmoothCompactProfile g → IsSmoothCompactProfile f → inner ℂ (Win g) (Win f) = freePair S.m S.Z g f
  hWout_specMul : let _ := instMeasX; ∀ (F : Vec3 → ℂ), ContDiff ℝ ∞ F → ∀ f, IsSmoothCompactProfile f → ∀ᵐ x ∂ν, F (en x, mom x) * (Wout f : X → ℂ) x = (Wout (fun p => F (omega S.m p.1 + omega S.m p.2, add2 p.1 p.2) * f p) : X → ℂ) x
  hWin_specMul : let _ := instMeasX; ∀ (F : Vec3 → ℂ), ContDiff ℝ ∞ F → ∀ f, IsSmoothCompactProfile f → ∀ᵐ x ∂ν, F (en x, mom x) * (Win f : X → ℂ) x = (Win (fun p => F (omega S.m p.1 + omega S.m p.2, add2 p.1 p.2) * f p) : X → ℂ) x
  hW_product_limit : let _ := instMeasX; ∀ a b : ℝ, 0 < a → a < S.m → S.m < b → b ≤ S.m + ε₁ → b - a < S.m →
      ∀ g₁ g₂ : SchwartzMap Vec3 ℂ, HasCompactSupport (g₁ : Vec3 → ℂ) → HasCompactSupport (g₂ : Vec3 → ℂ) → ∀ m₁ m₂ : SchwartzMap Vec3 ℂ,
      HasCompactSupport (m₁ : Vec3 → ℂ) → HasCompactSupport (m₂ : Vec3 → ℂ) → (∀ k ∈ tsupport (m₁ : Vec3 → ℂ), 0 < k.1 ∧
      a ^ 2 < k.1 ^ 2 - normSq2 k.2 ∧ k.1 ^ 2 - normSq2 k.2 < b ^ 2) → (∀ k ∈ tsupport (m₂ : Vec3 → ℂ), 0 < k.1 ∧
      a ^ 2 < k.1 ^ 2 - normSq2 k.2 ∧ k.1 ^ 2 - normSq2 k.2 < b ^ 2) → DisjointVelocities S.m (Prod.snd '' tsupport (m₁ : Vec3 →
      ℂ)) (Prod.snd '' tsupport (m₂ : Vec3 → ℂ)) → ∀ Mτ : ℝ → SchwartzMap (Vec3 × Vec3) ℂ, (∀ τ k₁ k₂, Mτ τ (k₁, k₂) = m₁ k₁ *
      minkowskiFT g₁ k₁ * Complex.exp (Complex.I * (τ : ℂ) * ((k₁.1 - omega S.m k₁.2 : ℝ) : ℂ)) * (m₂ k₂ * minkowskiFT g₂ k₂ *
      Complex.exp (Complex.I * (τ : ℂ) * ((k₂.1 - omega S.m k₂.2 : ℝ) : ℂ)))) →
      Tendsto (fun τ : ℝ => field2 (Mτ τ)) atTop (nhds (Wout (fun p => m₁ (omega S.m p.1, p.1) * minkowskiFT g₁ (omega S.m p.1, p.1) *
      (m₂ (omega S.m p.2, p.2) * minkowskiFT g₂ (omega S.m p.2, p.2))))) ∧
      Tendsto (fun τ : ℝ => field2 (Mτ τ)) atBot (nhds (Win (fun p => m₁ (omega S.m p.1, p.1) * minkowskiFT g₁ (omega S.m p.1, p.1) *
      (m₂ (omega S.m p.2, p.2) * minkowskiFT g₂ (omega S.m p.2, p.2)))))
  evenRow : EvenRowLimit SL.oddSys
  heven_spec : let _ := instMeasX; ∀ h : SchwartzMap (Vec3 × Vec3) ℂ, IsOrderedEuclSupp h → ∀ᵐ x ∂ν, ((pairE h - inner ℂ vac (pairE h) • vac : Lp ℂ 2 ν) : X → ℂ) x ≠ 0 → normSq2 (mom x) ≤ (en x) ^ 2 ∧ Real.sqrt ((en x) ^ 2 - normSq2 (mom x)) ∈ SL.oddSys.evenSpec
instance (S : FourCurrentSystem) (SL : SourceSlabLimit S.source) (SP : SpinPairFieldLimit S SL) : MeasurableSpace SP.X := SP.instMeasX
instance (S : FourCurrentSystem) (SL : SourceSlabLimit S.source) (SP : SpinPairFieldLimit S SL) : SigmaFinite SP.ν := SP.hν_sf
noncomputable def SpinPairFieldLimit.connectedAmp {S : FourCurrentSystem} {SL : SourceSlabLimit S.source} (SP : SpinPairFieldLimit S SL) (g f : Vec2 × Vec2 → ℂ) : ℂ := inner ℂ (SP.Wout g) (SP.Win f) - freePair S.m S.Z g f
noncomputable def orderedPairProfileFT (f : Vec2 × Vec2 → ℂ) (y₁ y₂ : Vec2) : ℂ := ((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ q : Vec2 × Vec2, f q * Complex.exp (Complex.I * ((dot2 (add2 (smul2 (1 / 2) q.1) q.2) y₁ + dot2 (sub2 (smul2 (1 / 2) q.1) q.2) y₂ : ℝ) : ℂ))
noncomputable def orderedPairTestFun (S : FourCurrentSystem) (s c : ℝ) (f : Vec2 × Vec2 → ℂ) (x₁ x₂ : Vec3) : ℂ := ∫ y : Vec2 × Vec2, ((S.psiKernel (sub3 x₁ (c + s / 2, y.1)) * S.psiKernel (sub3 x₂ (c - s / 2, y.2)) : ℝ) : ℂ) * orderedPairProfileFT f y.1 y.2
noncomputable def specMul {S : FourCurrentSystem} {SL : SourceSlabLimit S.source} (SP : SpinPairFieldLimit S SL) (F : ℝ × Vec2 → ℂ) (v : Lp ℂ 2 SP.ν) : Lp ℂ 2 SP.ν := if h : MemLp (fun x : SP.X => F (SP.en x, SP.mom x) * (v : SP.X → ℂ) x) 2 SP.ν then h.toLp _ else 0
noncomputable def orderedPairY {S : FourCurrentSystem} {SL : SourceSlabLimit S.source} (SP : SpinPairFieldLimit S SL) (s c : ℝ) (f : Vec2 × Vec2 → ℂ) : Lp ℂ 2 SP.ν := if h : ∃ h_f : SchwartzMap (Vec3 × Vec3) ℂ, (∀ x₁ x₂ : Vec3, h_f (x₁, x₂) = orderedPairTestFun S s c f x₁ x₂) ∧ IsOrderedEuclSupp h_f then SP.pairE h.choose - inner ℂ SP.vac (SP.pairE h.choose) • SP.vac else 0
noncomputable def evolvedOrderedPair {S : FourCurrentSystem} {SL : SourceSlabLimit S.source} (SP : SpinPairFieldLimit S SL) (s c : ℝ) (η : ℝ → ℂ) (τ : ℝ) (f : Vec2 × Vec2 → ℂ) : Lp ℂ 2 SP.ν := let Om : Vec2 → Vec2 → ℝ := fun P k => omega S.m (add2 (smul2 (1 / 2) P) k) + omega S.m (sub2 (smul2 (1 / 2) P) k); specMul SP (fun q => Complex.exp (Complex.I * ((τ * q.1 : ℝ) : ℂ)) * η q.1) (orderedPairY SP s c (fun q => Complex.exp (-(Complex.I * ((τ * Om q.1 q.2 : ℝ) : ℂ))) * f q))
noncomputable def weightedAsymptoticProfile (m s c : ℝ) (η : ℝ → ℂ) (f : Vec2 × Vec2 → ℂ) (p : Vec2 × Vec2) : ℂ := let ω₁ := omega m p.1; let ω₂ := omega m p.2; let Ω := ω₁ + ω₂; let δ := (ω₁ - ω₂) / 2; η Ω * Complex.exp (-(((c * Ω + δ * s : ℝ) : ℂ))) * f (add2 p.1 p.2, smul2 (1 / 2) (sub2 p.1 p.2))
end Inputs

section Theorems
open scoped BigOperators ContDiff
open Filter Topology MeasureTheory
/-- Theorem 1.1: Nontrivial two-to-two scattering of the lightest spin particles. The theorem is about every system
with the listed properties. That the scaling limit of the 3D Ising model has them is the content of two earlier papers
by the same author, of the work of Huang, of the literature on reconstruction, and of the steps named at the structures. Lean does not construct this limit here. -/
theorem thm_main_scattering
    (F : FixedDiskSystem) (E : FourCurrentLatticeLimit F.fourCurrent)
    (T : FourCurrentTestedField F.fourCurrent) (SL : SourceSlabLimit F.fourCurrent.source)
    (PS : PairSpectralLimit F SL) (SP : SpinPairFieldLimit F.fourCurrent SL) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (I : Set ℝ) (rP : ℝ) (U V : Set UnitCircle),
        IsOpen I → I.Nonempty → I ⊆ Set.Ioo (2 * F.fourCurrent.m) (2 * F.fourCurrent.m + ε₀) →
        0 < rP → IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ f g : Vec2 × Vec2 → ℂ,
          PacketIn F.fourCurrent.m I rP U f ∧
          PacketIn F.fourCurrent.m I rP V g ∧
          SP.connectedAmp g f ≠ 0 ∧
          (DisjointModAntipodal U V →
            freePair F.fourCurrent.m F.fourCurrent.Z g f = 0 ∧
            inner ℂ (SP.Wout g) (SP.Win f) ≠ 0)) ∧
    ∃ f : Vec2 × Vec2 → ℂ, IsSmoothCompactProfile f ∧ SP.Wout f ≠ SP.Win f := by
  sorry
/-- Proposition 2.1(a): Every `μ` in the even set `S.evenSpec` (interval weight `massWeight` of even vectors orthogonal to the vacuum) is at least `2m`. -/
theorem prop_oddspectrum_even_gap (S : OddSpectrumSystem) (E : EvenRowLimit S) :
    ∀ μ ∈ S.evenSpec, 2 * S.m ≤ μ := by
  sorry
/-- Proposition 2.1(b): For each `b < 3m`, the odd set `S.oddSpec` has only finitely many points at or below `b`, each isolated and with
finite `S.oddMult`. This is a parameter: `OddRowLimit.hmassSub_mult` asks for `k` orthonormal vectors of that mass for every finite `k` up to it. -/
theorem prop_oddspectrum_odd_discrete (S : OddSpectrumSystem) (O : OddRowLimit S)
    (b : ℝ) (hb : b < 3 * S.m) :
    FiniteIsolatedShells S.oddSpec S.oddMult b := by
  sorry
/-- Section 2.3 (continuum thresholds): `S.evenSpec` contains `[2m, ∞)` and `S.oddSpec` contains `[3m, ∞)`, from the assumed properties of `W₂` and `W₃`;
and the two Gaussian pushforward measures are absolutely continuous and charge every open interval above their threshold. -/
theorem sec2_continuum_thresholds (S : OddSpectrumSystem) :
    (∀ M : ℝ, 2 * S.m ≤ M → M ∈ S.evenSpec) ∧
    (∀ M : ℝ, 3 * S.m ≤ M → M ∈ S.oddSpec) ∧
    evenPushforwardMeasure S.m ≪ volume ∧
    oddPushforwardMeasure S.m ≪ volume ∧
    (∀ a b : ℝ, 2 * S.m ≤ a → a < b → 0 < evenPushforwardMeasure S.m (Set.Ioo a b)) ∧
    (∀ a b : ℝ, 3 * S.m ≤ a → a < b → 0 < oddPushforwardMeasure S.m (Set.Ioo a b)) := by
  sorry
/-- Lemma 3.1: Four-point decay along any unit axis and diameter, for the fields `S.a k`: amputated fields with smooth
tests supported within distance 2 of the centers and moment bounds uniform in the centers. The two structures do not say
which family is which. The intended choice for `k = 0` gives `U_j` (`FourCurrentTestedField.hsource_a0` states this for
the later sections); a fixed derivative of `U_j` is another choice of tests. -/
theorem lem_productgap (S : SourceDecaySystem) (SL : SourceSlabLimit S) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (x : Fin 4 → Vec3) (e : Vec3), normSq3 e = 1 →
        let g := projGaps e x
        S.UjDerivAbs k x ≤ C * (1 + fourDiam x) ^ 2 *
          Real.exp (-S.M * (g.1 + g.2.2) - 2 * S.m * g.2.1)) ∧
      (∀ x : Fin 4 → Vec3,
        S.UjDerivAbs k x ≤ C * (1 + fourDiam x) ^ 2 * Real.exp (-2 * S.m * fourDiam x)) := by
  sorry
/-- Lemma 4.1: For `q₁ = -q₃`, `q₂ = -q₄`, and `max_i |q_i| < m`,
`0 < (∏_i L(q_i)) / B(q) ≤ L_q D` with genuine `Integrable` convergence of `L_q D`. -/
theorem lem_fourrows (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (q : Fin 4 → Vec3)
    (hq13 : q 0 = neg3 (q 2)) (hq24 : q 1 = neg3 (q 3))
    (hq_lt : ∀ i : Fin 4, norm3 (q i) < S.m) :
    0 < (∏ i : Fin 4, S.L (q i)) / BScript S.pairings S.B q ∧
    (∏ i : Fin 4, S.L (q i)) / BScript S.pairings S.B q ≤ S.LqD q ∧
    Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * S.D_dens u) volume := by
  sorry
/-- Proposition 4.2: Strict negative upper bound on `∫_{ℝ²} J(z, 0; s, iκe; s', iκe) ds ds' = L_q U_j` at the forward momenta for `0 < z < 2m` and a unit vector `e`. -/
theorem prop_strict (S : FourCurrentSystem) (E : FourCurrentLatticeLimit S)
    (T : FourCurrentTestedField S) (SL : SourceSlabLimit S.source)
    (z : ℝ) (e : Vec2) (hz0 : 0 < z) (hz2m : z < 2 * S.m) (he : onUnitCircle e) :
    let q := subthresholdMomenta S.m z e
    S.intJ z e = S.LqUj q ∧
    S.LqUj q ≤ -(2 * S.Z ^ 4) / BScript S.pairings S.B q ∧
    -(2 * S.Z ^ 4) / BScript S.pairings S.B q < 0 := by
  sorry
/-- Proposition 5.1: on the neighborhood `|z - 2m| < r`, `|Im k|, |Im k'| < r` (`r ≤ S.rP`), `S.JVal` with `z.re < 2m`
is the sum of `S.RDens r`, holomorphic on the whole neighborhood, and a Cauchy integral of `S.nuDens r` over the spectrum
`[2m, B]`, holomorphic off this real interval. The identity is tested with bounded measurable functions of `P` that vanish outside `ball2 S.rP`. Holomorphy is stated
at each point and for bounded tests, with measurability and uniform exponential `L¹(μ_R) + L¹(μ_S)` bounds; it is not
stated as differentiability with values in a space of measures. -/
theorem prop_fixedisk (S : FixedDiskSystem) (E : FourCurrentLatticeLimit S.fourCurrent)
    (T : FourCurrentTestedField S.fourCurrent) (SL : SourceSlabLimit S.fourCurrent.source)
    (PS : PairSpectralLimit S SL) :
    ∃ r C c : ℝ, 0 < r ∧ r ≤ S.rP ∧ 0 < C ∧ 0 < c ∧ S.IsRadius r C c := by
  sorry
/-- Lemma 6.1, for `s, s' > 2`: Every clause with a test function `φ`, also those on `FTest` and `ATest`, is for bounded measurable `φ`
that vanish outside `ball2 r_k` and for `k, k'` of length below `r_k`. Complete double-kernel Cauchy splitting with joint `(z, k, k')` holomorphy, identity of `Upsi_dens`
with `ursell4` of the `ψ`-smeared fields (the connected four-point function of `ψ` if these fields have mean zero); for real `k, k'`, pointwise Eq. (6.2) for `0 < z < 2m`, tested `FVal = FTest`
for `0 < z < 2m` with `2m - z < min r_k r'`, and slit-disk holomorphy of `FTest`; `ATest = ∫ φ * ADensity` for `0 < z < 2m` with `2m - z < min r_k r'`;
cleared inversion for `|z - 2m| < min r_k r'` off the cut where `z ≠ Ω` and `z ≠ Ω'` for all `|P| < r₀`; on-shell Eq. (6.3); and, for
a unit vector `e` and real `z` close enough below `2m`, the forward `P = 0` evaluation linked to `intJ`, constructing `S : LSZDoubleSystem` from `F : FixedDiskSystem` via Proposition 5.1.
Eq. (6.3) is stated as in the paper near zero momentum and below threshold: for `P, k, k'` of length below `r_k` and `z` with `z.re < 2m`
and `|z - 2m| < min r_k r'` the four energies are not zero and the integral converges absolutely, and for on-shell `z` the equation holds. -/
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
        (∀ (z : ℂ) (P : Vec2) (k k' : CVec2), ‖z - (2 * S.m : ℂ)‖ < min r_k r' → z.re < 2 * S.m →
          norm2 P < r_k → cnorm2 k < r_k → cnorm2 k' < r_k →
          let ω₁ := comegaPlus S.m P k; let ω₂ := comegaMinus S.m P k
          let ω₁' := comegaPlus S.m P k'; let ω₂' := comegaMinus S.m P k'
          let δ := (ω₁ - ω₂) / 2; let δ' := (ω₁' - ω₂') / 2
          ω₁ * ω₂ * ω₁' * ω₂' ≠ 0 ∧ Integrable (fun uv : ℝ × ℝ => Complex.exp (δ * (uv.1 : ℂ) + δ' * (uv.2 : ℂ)) * S.JDens z P uv.1 uv.2 k k') volume ∧
          (z = ω₁ + ω₂ → z = ω₁' + ω₂' → S.ADensity z P k k' =
            (Complex.exp (-δ * (S.s : ℂ) - δ' * (S.s' : ℂ)) / (16 * ω₁ * ω₂ * ω₁' * ω₂')) *
              ∫ uv : ℝ × ℝ, Complex.exp (δ * (uv.1 : ℂ) + δ' * (uv.2 : ℂ)) * S.JDens z P uv.1 uv.2 k k')) ∧
        (∀ (z : ℝ) (e : Vec2), 0 < z → z < 2 * S.m → 2 * S.m - z < min r_k (r_k ^ 2 / (2 * S.m)) →
          onUnitCircle e →
          let k := boostKSubthreshold S.m z e
          cnorm2 k < r_k ∧ comegaPlus S.m (0, 0) k = ((z / 2 : ℝ) : ℂ) ∧
          comegaMinus S.m (0, 0) k = ((z / 2 : ℝ) : ℂ) ∧
          S.ADensity (z : ℂ) (0, 0) k k =
            (1 / (16 * ((z / 2 : ℝ) : ℂ) ^ 4)) * (S.fourCurrent.intJ z e : ℂ)) := by
  sorry
/-- Lemma 6.2: For fixed `s > 2`, `c > s / 2 + 1`, there is `h₀ > 0` such that for every smooth
compactly supported cutoff `η` supported in `|E - 2m| < h₀` and every smooth compactly supported
`(P, k)` profile `f` whose two particles have disjoint velocities, the evolved ordered pair
`evolvedOrderedPair SP s c η τ f` converges in norm as `τ → +∞` to `SP.Wout f₀` and as `τ → -∞`
to `SP.Win f₀`, where `f₀ = weightedAsymptoticProfile S.m s c η f`. -/
theorem lem_lszsource
    (S : FourCurrentSystem) (SL : SourceSlabLimit S.source) (SP : SpinPairFieldLimit S SL)
    (s c : ℝ) (hs : 2 < s) (hc : s / 2 + 1 < c) :
    ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (η : ℝ → ℂ), ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioo (2 * S.m - h₀) (2 * S.m + h₀) →
      ∀ (f : Vec2 × Vec2 → ℂ), IsSmoothCompactProfile f →
        DisjointVelocities S.m
          ((fun q : Vec2 × Vec2 => add2 (smul2 (1 / 2) q.1) q.2) '' tsupport f)
          ((fun q : Vec2 × Vec2 => sub2 (smul2 (1 / 2) q.1) q.2) '' tsupport f) →
        Tendsto (fun τ : ℝ => evolvedOrderedPair SP s c η τ f) atTop
          (nhds (SP.Wout (weightedAsymptoticProfile S.m s c η f))) ∧
        Tendsto (fun τ : ℝ => evolvedOrderedPair SP s c η τ f) atBot
          (nhds (SP.Win (weightedAsymptoticProfile S.m s c η f))) := by
  sorry
/-- Proposition 6.3, for `s, s' > 2`: There is `ε₀ > 0` such that for every patch `I₀ × ball2 rP₀` with `I₀` open, not empty and inside `(2m, 2m + ε₀)`,
`rP₀ > 0` and `E² - |P|² > 4m²` on the patch (`IsPhysicalPatch`): if the connected two-to-two amplitude vanishes for all packets on it, the tested
upper boundary of `A` vanishes on it for every `(n, n') ∈ S¹ × S¹`, constructing `S : LSZDoubleSystem` from `F : FixedDiskSystem` via Proposition 5.1. -/
theorem prop_lszphysical
    (F : FixedDiskSystem) (E : FourCurrentLatticeLimit F.fourCurrent)
    (T : FourCurrentTestedField F.fourCurrent) (SL : SourceSlabLimit F.fourCurrent.source)
    (PS : PairSpectralLimit F SL) (SP : SpinPairFieldLimit F.fourCurrent SL)
    (s s' : ℝ) (hs : 2 < s) (hs' : 2 < s') :
    ∃ S : LSZDoubleSystem, S.fixedDisk = F ∧ S.s = s ∧ S.s' = s' ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (I₀ : Set ℝ) (rP₀ : ℝ), IsPhysicalPatch F.fourCurrent.m ε₀ I₀ rP₀ →
          (∀ f g : Vec2 × Vec2 → ℂ,
            PacketIn F.fourCurrent.m I₀ rP₀ Set.univ f →
            PacketIn F.fourCurrent.m I₀ rP₀ Set.univ g →
            SP.connectedAmp g f = 0) →
          ∀ n n' : UnitCircle, S.upperBoundaryZeroAt I₀ rP₀ n n' := by
  sorry
/-- Corollary 6.4: For every nonempty open energy interval close enough above `2m`, ball of positive radius about zero total spatial momentum and pair of nonempty
open rest-frame arcs `U, V`, some packets have nonzero connected amplitude; if `DisjointModAntipodal U V`, also `freePair = 0` and `⟨W₊ g, W₋ f⟩ ≠ 0`. -/
theorem cor_lszangles
    (F : FixedDiskSystem) (E : FourCurrentLatticeLimit F.fourCurrent)
    (T : FourCurrentTestedField F.fourCurrent) (SL : SourceSlabLimit F.fourCurrent.source)
    (PS : PairSpectralLimit F SL) (SP : SpinPairFieldLimit F.fourCurrent SL) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (I : Set ℝ) (rP : ℝ) (U V : Set UnitCircle),
        IsOpen I → I.Nonempty → I ⊆ Set.Ioo (2 * F.fourCurrent.m) (2 * F.fourCurrent.m + ε₀) →
        0 < rP → IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ f g : Vec2 × Vec2 → ℂ,
          PacketIn F.fourCurrent.m I rP U f ∧
          PacketIn F.fourCurrent.m I rP V g ∧
          SP.connectedAmp g f ≠ 0 ∧
          (DisjointModAntipodal U V →
            freePair F.fourCurrent.m F.fourCurrent.Z g f = 0 ∧
            inner ℂ (SP.Wout g) (SP.Win f) ≠ 0) := by
  sorry

end Theorems

end IsingNontrivialScattering
