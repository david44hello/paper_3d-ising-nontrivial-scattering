-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace IsingNontrivialScattering

noncomputable section

open scoped BigOperators

/-! ### Euclidean and Complex Spatial Vectors (Sections 1, 3–6) -/

/-- Two-dimensional spatial momentum or position vector in `ℝ²`. -/
abbrev Vec2 := ℝ × ℝ

/-- Three-dimensional Euclidean space-time vector `(t, x₁, x₂) ∈ ℝ × ℝ²`. -/
abbrev Vec3 := ℝ × ℝ × ℝ

/-- Complexified two-dimensional spatial momentum vector in `ℂ²`. -/
abbrev CVec2 := ℂ × ℂ

/-- Real Euclidean inner product on `ℝ²`. -/
def dot2 (x y : Vec2) : ℝ := x.1 * y.1 + x.2 * y.2

/-- Squared Euclidean norm on `ℝ²`. -/
def normSq2 (x : Vec2) : ℝ := dot2 x x

/-- Euclidean norm on `ℝ²`. -/
def norm2 (x : Vec2) : ℝ := Real.sqrt (normSq2 x)

/-- Addition on `ℝ²`. -/
def add2 (x y : Vec2) : Vec2 := (x.1 + y.1, x.2 + y.2)

/-- Subtraction on `ℝ²`. -/
def sub2 (x y : Vec2) : Vec2 := (x.1 - y.1, x.2 - y.2)

/-- Negation on `ℝ²`. -/
def neg2 (x : Vec2) : Vec2 := (-x.1, -x.2)

/-- Scalar multiplication on `ℝ²`. -/
def smul2 (r : ℝ) (x : Vec2) : Vec2 := (r * x.1, r * x.2)

/-- Real Euclidean inner product on `ℝ³`. -/
def dot3 (x y : Vec3) : ℝ := x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

/-- Squared Euclidean norm on `ℝ³`. -/
def normSq3 (x : Vec3) : ℝ := dot3 x x

/-- Euclidean norm on `ℝ³`. -/
def norm3 (x : Vec3) : ℝ := Real.sqrt (normSq3 x)

/-- Addition on `ℝ³`. -/
def add3 (x y : Vec3) : Vec3 := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

/-- Subtraction on `ℝ³`. -/
def sub3 (x y : Vec3) : Vec3 := (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)

/-- Negation on `ℝ³`. -/
def neg3 (x : Vec3) : Vec3 := (-x.1, -x.2.1, -x.2.2)

/-- Scalar multiplication on `ℝ³`. -/
def smul3 (r : ℝ) (x : Vec3) : Vec3 := (r * x.1, r * x.2.1, r * x.2.2)

/-- Euclidean distance on `ℝ³`. -/
def dist3 (x y : Vec3) : ℝ := norm3 (sub3 x y)

/-- Bilinear complex dot product on `ℂ²` (Section 6.1). -/
def cdot2 (x y : CVec2) : ℂ := x.1 * y.1 + x.2 * y.2

/-- Embedding of `ℝ²` into `ℂ²`. -/
def ofRealVec2 (x : Vec2) : CVec2 := ((x.1 : ℂ), (x.2 : ℂ))

/-- Imaginary-part Euclidean norm `|Im k|` on `ℂ²` (Proposition 5.1). -/
def imNorm2 (k : CVec2) : ℝ := norm2 (k.1.im, k.2.im)

/-- Full complex Euclidean norm `|k| = √(|k₁|² + |k₂|²)` on `ℂ²` (Lemma 6.1). -/
def cnorm2 (k : CVec2) : ℝ := Real.sqrt (Complex.normSq k.1 + Complex.normSq k.2)

/-- Open ball of radius `r` around the origin in `ℝ²` with respect to `norm2`. -/
def ball2 (r : ℝ) : Set Vec2 := { P : Vec2 | norm2 P < r }

/-! ### Unit Circle and Rest-Frame Angular Arcs (Theorem 1.1 & Corollary 6.4) -/

/-- Predicate for a unit vector on `S¹ ⊂ ℝ²`. -/
def onUnitCircle (n : Vec2) : Prop := normSq2 n = 1

/-- The unit circle `S¹ ⊂ ℝ²` of center-of-mass relative-momentum directions. -/
abbrev UnitCircle := { n : Vec2 // onUnitCircle n }

/-- Antipodal map `n ↦ -n` on `S¹` corresponding to exchange of two identical particles. -/
def antipodal (n : UnitCircle) : UnitCircle :=
  ⟨neg2 n.1, by
    change (-n.1.1) * (-n.1.1) + (-n.1.2) * (-n.1.2) = 1
    rw [neg_mul_neg, neg_mul_neg]
    exact n.2⟩

/-- Symmetrization of an angular set modulo particle exchange (`U ∪ (-U)`). -/
def antipodalClosure (U : Set UnitCircle) : Set UnitCircle :=
  U ∪ antipodal '' U

/-- Disjointness of two angular sets even modulo particle exchange (antipodal map). -/
def DisjointModAntipodal (U V : Set UnitCircle) : Prop :=
  ∀ n ∈ U, n ∉ V ∧ antipodal n ∉ V

/-- Parametrization `θ ↦ (cos θ, sin θ)` of `S¹`. -/
def thetaToUnit (θ : ℝ) : UnitCircle :=
  ⟨(Real.cos θ, Real.sin θ), by
    change Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1
    rw [← sq, ← sq]
    exact Real.cos_sq_add_sin_sq θ⟩

/-! ### Section 2: Spin-Flip Parity, Odd-Spectrum Discreteness, and Continuum Kinematics -/

/-- Spin-reversal parity eigenspace grading (`even` = `+1`, `odd` = `-1`). -/
inductive SpinParity
  | even
  | odd
  deriving DecidableEq

/-- Parity composition under tensor products of spin states. -/
def parityAdd : SpinParity → SpinParity → SpinParity
  | .even, p => p
  | .odd, .even => .odd
  | .odd, .odd => .even

/-- Total parity of an ordered quadruple of states (Section 2.3). -/
def quadParity (p₁ p₂ p₃ p₄ : SpinParity) : SpinParity :=
  parityAdd (parityAdd p₁ p₂) (parityAdd p₃ p₄)

/-- Binomial upper-tail polynomial filter of Section 2.3 (Goel211 Theorem 4.1). -/
def binomFilter (D j0 : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc j0 D, (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j)

/-- Finitely many isolated mass shells of finite multiplicity up to `b`, with isolation
understood within the given sector spectrum `spec`. -/
def FiniteIsolatedShells (spec : Set ℝ) (mult : ℝ → ℕ∞) (b : ℝ) : Prop :=
  Set.Finite (spec ∩ Set.Iic b) ∧
    ∀ μ ∈ spec ∩ Set.Iic b,
      (∃ δ : ℝ, 0 < δ ∧ ∀ μ' ∈ spec, |μ' - μ| < δ → μ' = μ) ∧ mult μ < ⊤

/-- One-particle relativistic dispersion `ω(p) = √(m² + |p|²)` in `(1, 2)` Minkowski space. -/
def omega (m : ℝ) (p : Vec2) : ℝ := Real.sqrt (m ^ 2 + normSq2 p)

/-- Two-particle total invariant mass `√((ω(p₁) + ω(p₂))² - |p₁ + p₂|²)`. -/
def twoParticleInvMass (m : ℝ) (p₁ p₂ : Vec2) : ℝ :=
  Real.sqrt ((omega m p₁ + omega m p₂) ^ 2 - normSq2 (add2 p₁ p₂))

/-- Three-particle total invariant mass `√((ω(p₁) + ω(p₂) + ω(p₃))² - |p₁ + p₂ + p₃|²)`. -/
def threeParticleInvMass (m : ℝ) (p₁ p₂ p₃ : Vec2) : ℝ :=
  Real.sqrt ((omega m p₁ + omega m p₂ + omega m p₃) ^ 2 - normSq2 (add2 (add2 p₁ p₂) p₃))

/-! ### Section 3: Filter Polynomial, Pair Coordinates, Diameter, and Ordered Gaps -/

/-- Mass-shell filter polynomial `Q(r) = ∏_{λ ∈ D} (r + λ²) / (λ² - m²)` (Section 3).
For `D = ∅` the empty product evaluates to `1`. -/
def filterPoly (m : ℝ) (D : Finset ℝ) (r : ℝ) : ℝ :=
  ∏ l ∈ D, (r + l ^ 2) / (l ^ 2 - m ^ 2)

/-- Pair coordinates of Eq. (3.2) for four Euclidean centers `(x₁, x₂, x₃, x₄)`. -/
def pairCoords (T s s' : ℝ) (X y y' : Vec2) : Fin 4 → Vec3
  | ⟨0, _⟩ => (-T / 2 - s / 2, -X.1 / 2 + y.1 / 2, -X.2 / 2 + y.2 / 2)
  | ⟨1, _⟩ => (-T / 2 + s / 2, -X.1 / 2 - y.1 / 2, -X.2 / 2 - y.2 / 2)
  | ⟨2, _⟩ => (T / 2 + s' / 2, X.1 / 2 + y'.1 / 2, X.2 / 2 + y'.2 / 2)
  | ⟨3, _⟩ => (T / 2 - s' / 2, X.1 / 2 - y'.1 / 2, X.2 / 2 - y'.2 / 2)

/-- Euclidean diameter `max_{i, j} |x_i - x_j|` of four centers in `ℝ³`. -/
def fourDiam (x : Fin 4 → Vec3) : ℝ :=
  max (max (dist3 (x 0) (x 1)) (dist3 (x 0) (x 2)))
    (max (max (dist3 (x 0) (x 3)) (dist3 (x 1) (x 2)))
      (max (dist3 (x 1) (x 3)) (dist3 (x 2) (x 3))))

/-- Four-element sorting network returning `(t₁, t₂, t₃, t₄)` in nondecreasing order. -/
def sort4 (a b c d : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let a1 := min a b
  let b1 := max a b
  let c1 := min c d
  let d1 := max c d
  let t1 := min a1 c1
  let m1 := max a1 c1
  let m2 := min b1 d1
  let t4 := max b1 d1
  (t1, min m1 m2, max m1 m2, t4)

/-- Successive gaps `(g₁, g₂, g₃)` of the sorted projections of four centers onto `e`. -/
def projGaps (e : Vec3) (x : Fin 4 → Vec3) : ℝ × ℝ × ℝ :=
  let s := sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))
  (s.2.1 - s.1, s.2.2.1 - s.2.1, s.2.2.2 - s.2.2.1)

/-- Transform exponent `z T - i P · X + i k · y - i k' · y'` of Eq. (3.2), retaining the
positive incoming relative Fourier sign `+i k · y` and conjugated outgoing sign `-i k' · y'`. -/
def transformExponent (z : ℂ) (P : Vec2) (k k' : CVec2) (T : ℝ) (X y y' : Vec2) : ℂ :=
  z * (T : ℂ) - Complex.I * ((dot2 P X : ℝ) : ℂ) +
    Complex.I * cdot2 k (ofRealVec2 y) - Complex.I * cdot2 k' (ofRealVec2 y')

/-! ### Section 4: Four-Label Pairings, Bubble Sum `B(q)`, and Subthreshold Forward Momenta -/

/-- The three pairings `ij|kl` of four labels `{0, 1, 2, 3}`. -/
inductive Pairing4
  | p12_34
  | p13_24
  | p14_23
  deriving DecidableEq

/-- Sum of `B(∑_{i ∈ S} q_i)` over the four transversals `S ⋔ π` of a pairing `π`. -/
def pairingBubbleSum (B : Vec3 → ℝ) (q : Fin 4 → Vec3) : Pairing4 → ℝ
  | .p12_34 =>
      B (add3 (q 0) (q 2)) + B (add3 (q 0) (q 3)) +
      B (add3 (q 1) (q 2)) + B (add3 (q 1) (q 3))
  | .p13_24 =>
      B (add3 (q 0) (q 1)) + B (add3 (q 0) (q 3)) +
      B (add3 (q 2) (q 1)) + B (add3 (q 2) (q 3))
  | .p14_23 =>
      B (add3 (q 0) (q 1)) + B (add3 (q 0) (q 2)) +
      B (add3 (q 3) (q 1)) + B (add3 (q 3) (q 2))

/-- Total bubble denominator `B(q) = ∑_{π ∈ P} ∑_{S ⋔ π} B(∑_{i ∈ S} q_i)` of Section 4. -/
def BScript (Pset : Finset Pairing4) (B : Vec3 → ℝ) (q : Fin 4 → Vec3) : ℝ :=
  ∑ π ∈ Pset, pairingBubbleSum B q π

/-- Subthreshold transverse magnitude `κ = √(m² - z²/4)` for `0 < z < 2m` (Proposition 4.2). -/
def subthresholdKappa (m z : ℝ) : ℝ := Real.sqrt (m ^ 2 - z ^ 2 / 4)

/-- Subthreshold forward Euclidean momenta of Proposition 4.2:
`q₁ = (-z/2, -κ e)`, `q₂ = (-z/2, κ e)`, `q₃ = -q₁`, `q₄ = -q₂`. -/
def subthresholdMomenta (m z : ℝ) (e : Vec2) : Fin 4 → Vec3
  | ⟨0, _⟩ => (-z / 2, -(subthresholdKappa m z) * e.1, -(subthresholdKappa m z) * e.2)
  | ⟨1, _⟩ => (-z / 2, (subthresholdKappa m z) * e.1, (subthresholdKappa m z) * e.2)
  | ⟨2, _⟩ => (z / 2, (subthresholdKappa m z) * e.1, (subthresholdKappa m z) * e.2)
  | ⟨3, _⟩ => (z / 2, -(subthresholdKappa m z) * e.1, -(subthresholdKappa m z) * e.2)

/-! ### Section 6: External-Derivative Kernel `L_z(r)` and Lorentz Boost `K(u, P, n)` -/

/-- Center-of-mass invariant energy `w(u, P) = √(u² - |P|²)` of Eq. (6.4). -/
def boostW (u : ℝ) (P : Vec2) : ℝ := Real.sqrt (u ^ 2 - normSq2 P)

/-- Boosted relative spatial momentum `K(u, P, n)` of Eq. (6.4):
`K(u, P, n) = (I + (P Pᵀ) / (w(u, P) (u + w(u, P)))) √(w(u, P)² / 4 - m²) n`. -/
def boostK (m u : ℝ) (P n : Vec2) : Vec2 :=
  let w := boostW u P
  let rad := Real.sqrt (w ^ 2 / 4 - m ^ 2)
  let coeff := dot2 P n / (w * (u + w))
  (rad * (n.1 + coeff * P.1), rad * (n.2 + coeff * P.2))

/-- Analytically continued boosted momentum at `P = 0` below threshold (`0 < z < 2m`):
`K(z, 0, e) = i √(m² - z²/4) e`. -/
def boostKSubthreshold (m z : ℝ) (e : Vec2) : CVec2 :=
  (Complex.I * (subthresholdKappa m z : ℂ) * (e.1 : ℂ),
   Complex.I * (subthresholdKappa m z : ℂ) * (e.2 : ℂ))

/-- Middle-interval elementary contribution to `K_z(r)` in Lemma 6.1, parametrized by `r ∈ ℝ`
so that `L_z(r) = (Ω - z) K_z(r)` is explicitly holomorphic at `z = Ω`. -/
noncomputable def lszMiddleIntegral (z ω₁ ω₂ : ℂ) (r : ℝ) : ℂ :=
  if 0 ≤ r then
    let α := ω₁ - ω₂ - z
    if α = 0 then
      (r : ℂ) * Complex.exp ((z / 2 - ω₁) * (r : ℂ))
    else
      Complex.exp ((z / 2 - ω₁) * (r : ℂ)) * (Complex.exp (α * (r : ℂ)) - 1) / α
  else
    let β := ω₂ - ω₁ - z
    if β = 0 then
      (-(r : ℂ)) * Complex.exp ((z / 2 + ω₁) * (r : ℂ))
    else
      Complex.exp ((z / 2 + ω₁) * (r : ℂ)) * (1 - Complex.exp (β * (r : ℂ))) / β

/-- Explicit closed-form inverse-derivative kernel `K_z(r)` of Lemma 6.1 for `z ≠ ±Ω`. -/
noncomputable def lszKernelK (z ω₁ ω₂ : ℂ) (r : ℝ) : ℂ :=
  let Ω := ω₁ + ω₂
  let rMin : ℂ := ((min (0 : ℝ) r : ℝ) : ℂ)
  let rMax : ℂ := ((max (0 : ℝ) r : ℝ) : ℂ)
  (1 / (4 * ω₁ * ω₂)) *
    (Complex.exp ((z / 2 - ω₁) * (r : ℂ) + (Ω - z) * rMin) / (Ω - z) +
     lszMiddleIntegral z ω₁ ω₂ r +
     Complex.exp ((z / 2 + ω₁) * (r : ℂ) - (Ω + z) * rMax) / (Ω + z))

/-- Pole-removed kernel `L_z(r) = (Ω - z) K_z(r)` of Lemma 6.1, well-defined through `z = Ω`. -/
noncomputable def lszKernelL (z ω₁ ω₂ : ℂ) (r : ℝ) : ℂ :=
  let Ω := ω₁ + ω₂
  let rMin : ℂ := ((min (0 : ℝ) r : ℝ) : ℂ)
  let rMax : ℂ := ((max (0 : ℝ) r : ℝ) : ℂ)
  (1 / (4 * ω₁ * ω₂)) *
    (Complex.exp ((z / 2 - ω₁) * (r : ℂ) + (Ω - z) * rMin) +
     (Ω - z) * lszMiddleIntegral z ω₁ ω₂ r +
     (Ω - z) / (Ω + z) * Complex.exp ((z / 2 + ω₁) * (r : ℂ) - (Ω + z) * rMax))

end

end IsingNontrivialScattering
