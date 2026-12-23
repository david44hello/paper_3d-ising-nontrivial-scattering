-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.Analysis.InnerProductSpace.Basic
import IsingNontrivialScattering.Proofs.Sec3ClippedSlabProp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

/-! ### Section 3: Iterated Filter IBP (`H ≥ M`) & Actual Hilbert-Space Clipped Slab Propagation -/

/-- Coordinate partials of smooth compactly supported functions are smooth and compactly
supported. -/
private lemma partial3_smooth_compact (g : Vec3 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgs : HasCompactSupport g) :
    (ContDiff ℝ ∞ (partial3_1 g) ∧ HasCompactSupport (partial3_1 g)) ∧
    (ContDiff ℝ ∞ (partial3_2 g) ∧ HasCompactSupport (partial3_2 g)) ∧
    (ContDiff ℝ ∞ (partial3_3 g) ∧ HasCompactSupport (partial3_3 g)) := by
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hdir : ∀ v : Vec3, ContDiff ℝ ∞ (fun x => fderiv ℝ g x v) ∧
      HasCompactSupport (fun x => fderiv ℝ g x v) := fun v =>
    ⟨(hg.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const,
      hgs.fderiv_apply ℝ v⟩
  have h1 : partial3_1 g = fun x => fderiv ℝ g x (1, 0, 0) := funext fun x => by
    have hline : HasDerivAt (fun s : ℝ => (s, x.2.1, x.2.2)) (1, 0, 0) x.1 :=
      (hasDerivAt_id x.1).prodMk ((hasDerivAt_const x.1 x.2.1).prodMk (hasDerivAt_const x.1 x.2.2))
    exact ((hgd x).hasFDerivAt.comp_hasDerivAt x.1 hline).deriv
  have h2 : partial3_2 g = fun x => fderiv ℝ g x (0, 1, 0) := funext fun x => by
    have hline : HasDerivAt (fun s : ℝ => (x.1, s, x.2.2)) (0, 1, 0) x.2.1 :=
      (hasDerivAt_const x.2.1 x.1).prodMk
        ((hasDerivAt_id x.2.1).prodMk (hasDerivAt_const x.2.1 x.2.2))
    exact ((hgd x).hasFDerivAt.comp_hasDerivAt x.2.1 hline).deriv
  have h3 : partial3_3 g = fun x => fderiv ℝ g x (0, 0, 1) := funext fun x => by
    have hline : HasDerivAt (fun s : ℝ => (x.1, x.2.1, s)) (0, 0, 1) x.2.2 :=
      (hasDerivAt_const x.2.2 x.1).prodMk
        ((hasDerivAt_const x.2.2 x.2.1).prodMk (hasDerivAt_id x.2.2))
    exact ((hgd x).hasFDerivAt.comp_hasDerivAt x.2.2 hline).deriv
  rw [h1, h2, h3]
  exact ⟨hdir _, hdir _, hdir _⟩

/-- The Laplacian preserves smooth compactly supported functions. -/
private lemma lap3_smooth_compact (g : Vec3 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgs : HasCompactSupport g) : ContDiff ℝ ∞ (lap3 g) ∧ HasCompactSupport (lap3 g) := by
  obtain ⟨h1, h2, h3⟩ := partial3_smooth_compact g hg hgs
  have h11 := (partial3_smooth_compact _ h1.1 h1.2).1
  have h22 := (partial3_smooth_compact _ h2.1 h2.2).2.1
  have h33 := (partial3_smooth_compact _ h3.1 h3.2).2.2
  exact ⟨(h11.1.add h22.1).add h33.1, (h11.2.add h22.2).add h33.2⟩

/-- The Laplacian commutes with translations in the first coordinate. -/
private lemma lap3_shift (a : ℝ) (g : Vec3 → ℝ) (x : Vec3) :
    lap3 (fun y => g (y.1 - a, y.2)) x = lap3 g (x.1 - a, x.2) := by
  have hpartial : ∀ f : Vec3 → ℝ, partial3_1 (fun y => f (y.1 - a, y.2)) =
      fun y => partial3_1 f (y.1 - a, y.2) := fun f => funext fun y =>
    deriv_comp_sub_const (f := fun s => f (s, y.2)) a y.1
  unfold lap3
  rw [hpartial, hpartial]
  rfl

/-- Translating the integrand in the first coordinate rescales the half-space exponential test. -/
private lemma integral_halfspaceExp_shift (w_E a : ℝ) (p : Vec2) (F : Vec3 → ℂ) :
    (∫ x : Vec3, halfspaceExp w_E p x * F (x.1 - a, x.2)) =
      Complex.exp (-((w_E * a : ℝ) : ℂ)) * ∫ x : Vec3, halfspaceExp w_E p x * F x := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure Vec3).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [← integral_const_mul, ← integral_sub_right_eq_self
    (fun x : Vec3 => Complex.exp (-((w_E * a : ℝ) : ℂ)) * (halfspaceExp w_E p x * F x))
    ((a, 0, 0) : Vec3)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hx : x - ((a, 0, 0) : Vec3) = (x.1 - a, x.2) := by ext <;> simp
  simp only [hx, ← mul_assoc]
  congr 1
  unfold halfspaceExp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Klein–Gordon integration by parts with an arbitrary mass parameter `l` and no condition on the
location of the support: translate the support into the half-space and apply
`sec3_klein_gordon_ibp_halfspace`. -/
private lemma klein_gordon_ibp (l w_E lam : ℝ) (p : Vec2) (hdisp : w_E ^ 2 - normSq2 p = lam ^ 2)
    (g : Vec3 → ℝ) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) :
    (∫ x : Vec3, halfspaceExp w_E p x * ((-lap3 g x + l ^ 2 * g x : ℝ) : ℂ)) =
      ((l ^ 2 - lam ^ 2 : ℝ) : ℂ) * ∫ x : Vec3, halfspaceExp w_E p x * (g x : ℂ) := by
  obtain ⟨b, hb⟩ := hgs.isCompact.bddBelow_image (f := Prod.fst) continuous_fst.continuousOn
  set a : ℝ := 1 - b with ha
  have hcont : Continuous fun y : Vec3 => ((y.1 - a, y.2) : Vec3) := by fun_prop
  have hsm : ContDiff ℝ ∞ fun y : Vec3 => g (y.1 - a, y.2) :=
    hg.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have hsupp : HasCompactSupport fun y : Vec3 => g (y.1 - a, y.2) :=
    hgs.comp_homeomorph ((Homeomorph.subRight a).prodCongr (Homeomorph.refl (ℝ × ℝ)))
  have hpos : ∀ x ∈ tsupport (fun y : Vec3 => g (y.1 - a, y.2)), 0 < x.1 := fun x hx => by
    have hmem : ((x.1 - a, x.2) : Vec3) ∈ tsupport g := tsupport_comp_subset_preimage g hcont hx
    have hle : b ≤ x.1 - a := hb ⟨_, hmem, rfl⟩
    linarith
  have hibp := sec3_klein_gordon_ibp_halfspace l w_E lam p hdisp _ hsm hsupp hpos
  simp only [lap3_shift] at hibp
  have hleft := integral_halfspaceExp_shift w_E a p
    (fun x => ((-lap3 g x + l ^ 2 * g x : ℝ) : ℂ))
  have hright := integral_halfspaceExp_shift w_E a p (fun x => (g x : ℂ))
  refine mul_left_cancel₀ (Complex.exp_ne_zero (-((w_E * a : ℝ) : ℂ))) ?_
  rw [← hleft, mul_left_comm, ← hright]
  exact hibp

/-- The iterated filter preserves smooth compactly supported functions and multiplies the
half-space exponential integral by `∏ (l² - lam²) / (l² - m²)`. -/
private lemma filterOpList_ibp (m w_E lam : ℝ) (p : Vec2) (hdisp : w_E ^ 2 - normSq2 p = lam ^ 2)
    (ψ : Vec3 → ℝ) (hψ_sm : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) (ls : List ℝ) :
    ContDiff ℝ ∞ (filterOpList m ls ψ) ∧ HasCompactSupport (filterOpList m ls ψ) ∧
    (∫ x : Vec3, halfspaceExp w_E p x * (filterOpList m ls ψ x : ℂ)) =
      (((ls.map (fun l => (l ^ 2 - lam ^ 2) / (l ^ 2 - m ^ 2))).prod : ℝ) : ℂ) *
        ∫ x : Vec3, halfspaceExp w_E p x * (ψ x : ℂ) := by
  induction ls with
  | nil => exact ⟨hψ_sm, hψ_supp, by simp [filterOpList]⟩
  | cons l tl ih =>
    obtain ⟨hsm, hsupp, hint⟩ := ih
    have hlap := lap3_smooth_compact _ hsm hsupp
    have hstep : filterOpList m (l :: tl) ψ = fun x =>
        (l ^ 2 - m ^ 2)⁻¹ * (-lap3 (filterOpList m tl ψ) x + l ^ 2 * filterOpList m tl ψ x) :=
      funext fun x => div_eq_inv_mul _ _
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep]
      exact contDiff_const.mul (hlap.1.neg.add (contDiff_const.mul hsm))
    · rw [hstep]
      exact (hlap.2.neg.add hsupp.mul_left).mul_left
    · simp only [hstep, Complex.ofReal_mul (l ^ 2 - m ^ 2)⁻¹, mul_left_comm (halfspaceExp w_E p _)]
      rw [integral_const_mul, klein_gordon_ibp l w_E lam p hdisp _ hsm hsupp, hint,
        List.map_cons, List.prod_cons, div_eq_inv_mul]
      push_cast
      ring

/-- Iterated integration by parts over `filterOpList m ls` followed by `(-Δ + m²)` (`ampKernel`):
for any smooth compactly supported `ψ : Vec3 → ℝ`, any `w_E, lam : ℝ` and `p : Vec2` with
`w_E ^ 2 - normSq2 p = lam ^ 2`, and any list of odd masses `ls : List ℝ` with
`∀ l ∈ ls, m < l`,
  `∫ x : Vec3, halfspaceExp w_E p x * (ampKernel m ls ψ x : ℂ) = ((m ^ 2 - lam ^ 2) * ∏ l ∈ ls, (l ^ 2 - lam ^ 2) / (l ^ 2 - m ^ 2)) * ∫ x, halfspaceExp w_E p x * (ψ x : ℂ)`
(the product runs over the list `ls` with multiplicity, so `Nodup` is not needed).
In particular, whenever `lam = m` or `lam ∈ ls`, the integral vanishes identically, so the
filtered source `j` has zero spectral weight at every odd mass `lam ∈ {m} ∪ ls`. -/
theorem sec3_ampKernel_halfspace_ibp_iterated
    (m w_E lam : ℝ) (p : Vec2) (hdisp : w_E ^ 2 - normSq2 p = lam ^ 2)
    (hm : 0 < m) (ls : List ℝ) (hls : ∀ l ∈ ls, m < l)
    (ψ : Vec3 → ℝ) (hψ_sm : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) :
    let factor : ℝ := (m ^ 2 - lam ^ 2) * (ls.map (fun l => (l ^ 2 - lam ^ 2) / (l ^ 2 - m ^ 2))).prod
    (∫ x : Vec3, halfspaceExp w_E p x * (ampKernel m ls ψ x : ℂ)) =
      (factor : ℂ) * (∫ x : Vec3, halfspaceExp w_E p x * (ψ x : ℂ)) ∧
    ((lam = m ∨ lam ∈ ls) → ∫ x : Vec3, halfspaceExp w_E p x * (ampKernel m ls ψ x : ℂ) = 0) := by
  intro factor
  -- The identity holds for every list, so the mass-ordering conditions are not needed.
  have _ := And.intro hm hls
  obtain ⟨hsm, hsupp, hint⟩ := filterOpList_ibp m w_E lam p hdisp ψ hψ_sm hψ_supp ls
  have hmain : (∫ x : Vec3, halfspaceExp w_E p x * (ampKernel m ls ψ x : ℂ)) =
      (factor : ℂ) * ∫ x : Vec3, halfspaceExp w_E p x * (ψ x : ℂ) := by
    have hamp : ∀ x, ampKernel m ls ψ x =
        -lap3 (filterOpList m ls ψ) x + m ^ 2 * filterOpList m ls ψ x := fun x => by
      unfold ampKernel; ring
    simp only [hamp]
    rw [klein_gordon_ibp m w_E lam p hdisp _ hsm hsupp, hint, ← mul_assoc, ← Complex.ofReal_mul]
  refine ⟨hmain, fun hlam => ?_⟩
  have hfactor : factor = 0 := by
    rcases hlam with rfl | hmem
    · exact mul_eq_zero_of_left (sub_self _) _
    · refine mul_eq_zero_of_right _ (List.prod_eq_zero (List.mem_map.mpr ⟨lam, hmem, ?_⟩))
      rw [sub_self, zero_div]
  rw [hmain, hfactor, Complex.ofReal_zero, zero_mul]

/-- Hilbert-space operator-norm clipped slab propagation:
let `H` be a real Hilbert space, `u, v : H`, and let `S₁, S₂, S₃ : H →L[ℝ] H` be bounded linear
contraction/slab propagators with `‖S₁‖ ≤ exp (-M * d₁)`, `‖S₂‖ ≤ exp (-2 * γ * d₂)`,
`‖S₃‖ ≤ exp (-M * d₃)`, and let `B₁, B₂ : H →L[ℝ] H` be clipped multiplication operators with
`‖B₁‖ ≤ 1 + D` (or `B₁ = id` when unclipped) and `‖B₂‖ ≤ 1 + D` (or `B₂ = id` when unclipped).
Then, by Cauchy–Schwarz and submultiplicativity of operator norms,
  `|⟪u, S₁ (B₁ (S₂ (B₂ (S₃ v))))⟫_ℝ| ≤ ‖u‖ * ‖v‖ * (1 + D) ^ (c₁ + c₂) * exp (-M * (d₁ + d₃) - 2 * γ * d₂)`
where `c_j ∈ {0, 1}` records whether `B_j` is clipped (`‖B_j‖ ≤ 1 + D`) or identity (`‖B_j‖ ≤ 1`). -/
theorem sec3_hilbert_clipped_slab_propagation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M γ D d₁ d₂ d₃ : ℝ) (hD : 0 ≤ D)
    (u v : H) (S₁ S₂ S₃ B₁ B₂ : H →L[ℝ] H)
    (hS₁ : ‖S₁‖ ≤ Real.exp (-M * d₁))
    (hS₂ : ‖S₂‖ ≤ Real.exp (-2 * γ * d₂))
    (hS₃ : ‖S₃‖ ≤ Real.exp (-M * d₃))
    (c₁ c₂ : ℕ)
    (hB₁ : ‖B₁‖ ≤ (1 + D) ^ c₁)
    (hB₂ : ‖B₂‖ ≤ (1 + D) ^ c₂) :
    |@inner ℝ H _ u (S₁ (B₁ (S₂ (B₂ (S₃ v)))))| ≤
      ‖u‖ * ‖v‖ * (1 + D) ^ (c₁ + c₂) * Real.exp (-M * (d₁ + d₃) - 2 * γ * d₂) := by
  have hbase : 0 ≤ 1 + D := by linarith
  have hexp : Real.exp (-M * (d₁ + d₃) - 2 * γ * d₂) =
      Real.exp (-M * d₁) * Real.exp (-2 * γ * d₂) * Real.exp (-M * d₃) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hnorm : ‖S₁ (B₁ (S₂ (B₂ (S₃ v))))‖ ≤ Real.exp (-M * d₁) * ((1 + D) ^ c₁ *
      (Real.exp (-2 * γ * d₂) * ((1 + D) ^ c₂ * (Real.exp (-M * d₃) * ‖v‖)))) :=
    S₁.le_of_opNorm_le_of_le hS₁ <| B₁.le_of_opNorm_le_of_le hB₁ <|
      S₂.le_of_opNorm_le_of_le hS₂ <| B₂.le_of_opNorm_le_of_le hB₂ <| S₃.le_of_opNorm_le hS₃ v
  calc |@inner ℝ H _ u (S₁ (B₁ (S₂ (B₂ (S₃ v)))))|
      ≤ ‖u‖ * ‖S₁ (B₁ (S₂ (B₂ (S₃ v))))‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (Real.exp (-M * d₁) * ((1 + D) ^ c₁ *
          (Real.exp (-2 * γ * d₂) * ((1 + D) ^ c₂ * (Real.exp (-M * d₃) * ‖v‖))))) :=
        mul_le_mul_of_nonneg_left hnorm (norm_nonneg u)
    _ = ‖u‖ * ‖v‖ * (1 + D) ^ (c₁ + c₂) * Real.exp (-M * (d₁ + d₃) - 2 * γ * d₂) := by
        rw [hexp, pow_add]
        ring

end
end IsingNontrivialScattering
