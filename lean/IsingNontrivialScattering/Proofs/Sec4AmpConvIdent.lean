-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Sections 3 & 4: Multilinearity of Fourth Cumulant Under Smearing & Radial Bump Normalization -/

/-- Regrouping `(y₀, y₁, y₂, y₃) ↦ ((y₀, y₁), (y₂, y₃))` preserves Lebesgue measure. -/
private lemma measurePreserving_group01_23 :
    MeasurePreserving (fun y : Vec3 × Vec3 × Vec3 × Vec3 => ((y.1, y.2.1), (y.2.2.1, y.2.2.2)))
      volume volume :=
  (measurePreserving_prodAssoc (volume : Measure Vec3) (volume : Measure Vec3)
    (volume : Measure (Vec3 × Vec3))).symm MeasurableEquiv.prodAssoc

/-- Exchanging the two middle legs `(y₀, y₁, y₂, y₃) ↦ (y₀, y₂, y₁, y₃)` preserves Lebesgue
measure. -/
private lemma measurePreserving_swap12 :
    MeasurePreserving (fun y : Vec3 × Vec3 × Vec3 × Vec3 => (y.1, y.2.2.1, y.2.1, y.2.2.2))
      volume volume := by
  have hassoc := measurePreserving_prodAssoc (volume : Measure Vec3) (volume : Measure Vec3)
    (volume : Measure Vec3)
  have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure Vec3))
    (ν := (volume : Measure Vec3))).prod (MeasurePreserving.id (volume : Measure Vec3))
  have htriple := hassoc.comp (hswap.comp (hassoc.symm MeasurableEquiv.prodAssoc))
  exact (MeasurePreserving.id (volume : Measure Vec3)).prod htriple

/-- Cycling the last three legs `(y₀, y₁, y₂, y₃) ↦ (y₀, y₃, y₁, y₂)` preserves Lebesgue
measure. -/
private lemma measurePreserving_cycle123 :
    MeasurePreserving (fun y : Vec3 × Vec3 × Vec3 × Vec3 => (y.1, y.2.2.2, y.2.1, y.2.2.1))
      volume volume := by
  have hassoc := measurePreserving_prodAssoc (volume : Measure Vec3) (volume : Measure Vec3)
    (volume : Measure Vec3)
  have hswap := Measure.measurePreserving_swap (μ := (volume : Measure (Vec3 × Vec3)))
    (ν := (volume : Measure Vec3))
  exact (MeasurePreserving.id (volume : Measure Vec3)).prod
    (hswap.comp (hassoc.symm MeasurableEquiv.prodAssoc))

/-- Fubini for a product of two integrable pair functions pulled back to four legs along a
measure-preserving regrouping. -/
private lemma integral_pair_mul_pair {F G : Vec3 × Vec3 → ℝ}
    (hF : Integrable F volume) (hG : Integrable G volume)
    {T : Vec3 × Vec3 × Vec3 × Vec3 → (Vec3 × Vec3) × (Vec3 × Vec3)}
    (hT : MeasurePreserving T volume volume) :
    Integrable (fun y => F (T y).1 * G (T y).2) volume ∧
      ∫ y, F (T y).1 * G (T y).2 = (∫ p, F p) * ∫ p, G p := by
  have hprod : Integrable (fun q : (Vec3 × Vec3) × (Vec3 × Vec3) => F q.1 * G q.2) volume :=
    hF.mul_prod hG
  refine ⟨hT.integrable_comp_of_integrable hprod, ?_⟩
  have hmap := integral_map (μ := (volume : Measure (Vec3 × Vec3 × Vec3 × Vec3)))
    hT.measurable.aemeasurable
    (f := fun q : (Vec3 × Vec3) × (Vec3 × Vec3) => F q.1 * G q.2)
    (by rw [hT.map_eq]; exact hprod.aestronglyMeasurable)
  rw [hT.map_eq] at hmap
  rw [← hmap]
  exact integral_prod_mul F G

/-- Linearity of the integral for the four terms of a fourth cumulant. -/
private lemma integral_sub_sub_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B C D : α → ℝ} (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ)
    (hD : Integrable D μ) :
    (∫ y, A y ∂μ) - (∫ y, B y ∂μ) - (∫ y, C y ∂μ) - (∫ y, D y ∂μ) =
      ∫ y, (A y - B y - C y - D y) ∂μ := by
  have hAB : Integrable (fun y => A y - B y) μ := hA.sub hB
  have hABC : Integrable (fun y => A y - B y - C y) μ := hAB.sub hC
  rw [integral_sub hABC hD, integral_sub hAB hC, integral_sub hA hB]

/-- Smearing a two-point function: the covariance of two smeared fields is the two-fold
`K`-convolution of the covariance, with integrable integrand. -/
private lemma smear_pair {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Vec3 → ℝ) (f g : Vec3 → Ω → ℝ)
    (hint : Integrable (fun p : Ω × (Vec3 × Vec3) =>
      K p.2.1 * K p.2.2 * (f p.2.1 p.1 * g p.2.2 p.1)) (P.prod volume)) :
    Integrable (fun y : Vec3 × Vec3 => K y.1 * K y.2 * ∫ ω, f y.1 ω * g y.2 ω ∂P) volume ∧
      ∫ ω, (∫ y, K y * f y ω) * (∫ y, K y * g y ω) ∂P =
        ∫ y : Vec3 × Vec3, K y.1 * K y.2 * ∫ ω, f y.1 ω * g y.2 ω ∂P := by
  have hright := hint.integral_prod_right
  simp only [integral_const_mul] at hright
  refine ⟨hright, ?_⟩
  have hpoint : ∀ ω, (∫ y, K y * f y ω) * (∫ y, K y * g y ω) =
      ∫ y : Vec3 × Vec3, K y.1 * K y.2 * (f y.1 ω * g y.2 ω) := by
    intro ω
    rw [← integral_prod_mul (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  simp only [hpoint]
  rw [integral_integral_swap hint]
  simp only [integral_const_mul]

/-- Smearing a four-point function: the fourth moment of four smeared fields is the four-fold
`K`-convolution of the fourth moment, with integrable integrand. -/
private lemma smear_quad {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Vec3 → ℝ) (f₀ f₁ f₂ f₃ : Vec3 → Ω → ℝ)
    (hint : Integrable (fun p : Ω × (Vec3 × Vec3 × Vec3 × Vec3) =>
      K p.2.1 * K p.2.2.1 * K p.2.2.2.1 * K p.2.2.2.2 *
        (f₀ p.2.1 p.1 * f₁ p.2.2.1 p.1 * f₂ p.2.2.2.1 p.1 * f₃ p.2.2.2.2 p.1))
      (P.prod volume)) :
    Integrable (fun y : Vec3 × Vec3 × Vec3 × Vec3 => K y.1 * K y.2.1 * K y.2.2.1 * K y.2.2.2 *
        ∫ ω, f₀ y.1 ω * f₁ y.2.1 ω * f₂ y.2.2.1 ω * f₃ y.2.2.2 ω ∂P) volume ∧
      ∫ ω, (∫ y, K y * f₀ y ω) * (∫ y, K y * f₁ y ω) * (∫ y, K y * f₂ y ω) *
          (∫ y, K y * f₃ y ω) ∂P =
        ∫ y : Vec3 × Vec3 × Vec3 × Vec3, K y.1 * K y.2.1 * K y.2.2.1 * K y.2.2.2 *
          ∫ ω, f₀ y.1 ω * f₁ y.2.1 ω * f₂ y.2.2.1 ω * f₃ y.2.2.2 ω ∂P := by
  have hright := hint.integral_prod_right
  simp only [integral_const_mul] at hright
  refine ⟨hright, ?_⟩
  have hpoint : ∀ ω, (∫ y, K y * f₀ y ω) * (∫ y, K y * f₁ y ω) * (∫ y, K y * f₂ y ω) *
      (∫ y, K y * f₃ y ω) =
      ∫ y : Vec3 × Vec3 × Vec3 × Vec3, K y.1 * K y.2.1 * K y.2.2.1 * K y.2.2.2 *
        (f₀ y.1 ω * f₁ y.2.1 ω * f₂ y.2.2.1 ω * f₃ y.2.2.2 ω) := by
    intro ω
    rw [mul_assoc, mul_assoc,
      ← integral_prod_mul (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3)),
      ← integral_prod_mul (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3).prod volume),
      ← integral_prod_mul (μ := (volume : Measure Vec3))
        (ν := (volume : Measure Vec3).prod ((volume : Measure Vec3).prod volume))]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  simp only [hpoint]
  rw [integral_integral_swap hint]
  simp only [integral_const_mul]

/-- Multilinearity of `ursell4` under linear spatial smearing `a i x ω = ∫ y, K y * φ (sub3 x y) ω`
for a regular/approximant random field on a probability space `(Ω, P)` (distributional extension
to random distributions is separate). Assuming joint integrability of the 4-fold and 2-fold
products on `Ω × Vec3^k`, the fourth cumulant of the smeared fields equals the 4-fold convolution
of `K` with the fourth cumulant of `φ`. -/
theorem sec4_ursell4_multilinear_smear
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Vec3 → ℝ) (φ : Vec3 → Ω → ℝ) (x : Fin 4 → Vec3)
    (hK_int4 : Integrable (fun p : Ω × (Vec3 × Vec3 × Vec3 × Vec3) =>
      K p.2.1 * K p.2.2.1 * K p.2.2.2.1 * K p.2.2.2.2 *
        (φ (sub3 (x 0) p.2.1) p.1 * φ (sub3 (x 1) p.2.2.1) p.1 *
         φ (sub3 (x 2) p.2.2.2.1) p.1 * φ (sub3 (x 3) p.2.2.2.2) p.1)) (P.prod volume))
    (hK_int2 : ∀ i j : Fin 4, Integrable (fun p : Ω × (Vec3 × Vec3) =>
      K p.2.1 * K p.2.2 * (φ (sub3 (x i) p.2.1) p.1 * φ (sub3 (x j) p.2.2) p.1)) (P.prod volume))
    (h_smear_int : ∀ i : Fin 4, ∀ ω : Ω, Integrable (fun y : Vec3 => K y * φ (sub3 (x i) y) ω) volume) :
    let a : Fin 4 → Ω → ℝ := fun i ω => ∫ y : Vec3, K y * φ (sub3 (x i) y) ω
    ursell4 P a =
      ∫ y : Vec3 × Vec3 × Vec3 × Vec3,
        K y.1 * K y.2.1 * K y.2.2.1 * K y.2.2.2 *
          ursell4 P (fun i => match i with
            | ⟨0, _⟩ => φ (sub3 (x 0) y.1)
            | ⟨1, _⟩ => φ (sub3 (x 1) y.2.1)
            | ⟨2, _⟩ => φ (sub3 (x 2) y.2.2.1)
            | ⟨3, _⟩ => φ (sub3 (x 3) y.2.2.2)) := by
  intro a
  have _ := h_smear_int
  obtain ⟨hI4, hE4⟩ := smear_quad P K (fun y => φ (sub3 (x 0) y)) (fun y => φ (sub3 (x 1) y))
    (fun y => φ (sub3 (x 2) y)) (fun y => φ (sub3 (x 3) y)) hK_int4
  have hpair := fun i j : Fin 4 =>
    smear_pair P K (fun y => φ (sub3 (x i) y)) (fun y => φ (sub3 (x j) y)) (hK_int2 i j)
  obtain ⟨hIA, hEA⟩ := integral_pair_mul_pair (hpair 0 1).1 (hpair 2 3).1
    measurePreserving_group01_23
  obtain ⟨hIB, hEB⟩ := integral_pair_mul_pair (hpair 0 2).1 (hpair 1 3).1
    (measurePreserving_group01_23.comp measurePreserving_swap12)
  obtain ⟨hIC, hEC⟩ := integral_pair_mul_pair (hpair 0 3).1 (hpair 1 2).1
    (measurePreserving_group01_23.comp measurePreserving_cycle123)
  rw [← (hpair 0 1).2, ← (hpair 2 3).2] at hEA
  rw [← (hpair 0 2).2, ← (hpair 1 3).2] at hEB
  rw [← (hpair 0 3).2, ← (hpair 1 2).2] at hEC
  simp only [a, ursell4]
  rw [hE4, ← hEA, ← hEB, ← hEC]
  refine (integral_sub_sub_sub hI4 hIA hIB hIC).trans (integral_congr_ae (ae_of_all _ fun y => ?_))
  simp only [Function.comp_apply]
  ring

/-- Householder reflection of `Vec3` in the plane orthogonal to `u`, as a linear map. -/
private def reflect3 (u : Vec3) : Vec3 →ₗ[ℝ] Vec3 where
  toFun v := sub3 v (smul3 (2 * dot3 v u / normSq3 u) u)
  map_add' v w := by
    ext <;> simp only [sub3, smul3, dot3, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c v := by
    ext <;> simp only [sub3, smul3, dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      RingHom.id_apply] <;> ring

private lemma reflect3_apply (u v : Vec3) :
    reflect3 u v = sub3 v (smul3 (2 * dot3 v u / normSq3 u) u) := rfl

private lemma dot3_reflect3 (u v w : Vec3) :
    dot3 w (reflect3 u v) = dot3 w v - 2 * dot3 v u / normSq3 u * dot3 w u := by
  simp only [reflect3_apply, dot3, sub3, smul3]
  ring

/-- The Householder reflection is an involution. -/
private lemma reflect3_reflect3 {u : Vec3} (hu : normSq3 u ≠ 0) (v : Vec3) :
    reflect3 u (reflect3 u v) = v := by
  have hdot : dot3 (reflect3 u v) u = -dot3 v u := by
    have hcomm : dot3 (reflect3 u v) u = dot3 u (reflect3 u v) := by simp only [dot3]; ring
    have hcomm' : dot3 u v = dot3 v u := by simp only [dot3]; ring
    rw [hcomm, dot3_reflect3, hcomm', show dot3 u u = normSq3 u from rfl,
      div_mul_cancel₀ _ hu]
    ring
  rw [reflect3_apply u (reflect3 u v), hdot, reflect3_apply]
  ext <;> simp only [sub3, smul3] <;> ring

/-- The Householder reflection preserves the Euclidean norm. -/
private lemma norm3_reflect3 {u : Vec3} (hu : normSq3 u ≠ 0) (v : Vec3) :
    norm3 (reflect3 u v) = norm3 v := by
  have hsq : normSq3 (reflect3 u v) =
      normSq3 v - 4 * dot3 v u * (dot3 v u / normSq3 u) +
        4 * (dot3 v u / normSq3 u) * (dot3 v u / normSq3 u * normSq3 u) := by
    simp only [reflect3_apply, normSq3, dot3, sub3, smul3]
    ring
  rw [div_mul_cancel₀ _ hu] at hsq
  rw [norm3, norm3, hsq]
  congr 1
  ring

/-- The Householder reflection preserves Lebesgue measure, since its determinant squares to one. -/
private lemma measurePreserving_reflect3 {u : Vec3} (hu : normSq3 u ≠ 0) :
    MeasurePreserving (reflect3 u) volume volume := by
  have hdet : LinearMap.det (reflect3 u) * LinearMap.det (reflect3 u) = 1 := by
    rw [← LinearMap.det_comp,
      show reflect3 u ∘ₗ reflect3 u = LinearMap.id from LinearMap.ext (reflect3_reflect3 hu),
      LinearMap.det_id]
  have habs : |(LinearMap.det (reflect3 u))⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.mp hdet with hone | hneg
    · rw [hone, inv_one, abs_one]
    · rw [hneg, inv_neg, inv_one, abs_neg, abs_one]
  have : (volume : Measure Vec3).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod
      ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure
  refine ⟨(reflect3 u).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (left_ne_zero_of_mul_eq_one hdet),
    habs, ENNReal.ofReal_one, one_smul]

/-- Rotation invariance of the Laplace transform of a radial compactly supported bump `b`:
if `b (x) = g (norm3 x)` is integrable with exponential weight, then for any two unit vectors
`e₁, e₂ : Vec3` and any `r : ℝ`, `∫ y, exp (r * dot3 e₁ y) * b y = ∫ y, exp (r * dot3 e₂ y) * b y`. -/
theorem sec4_radial_bump_quadric_const
    (b : Vec3 → ℝ) (g : ℝ → ℝ)
    (hradial : ∀ y : Vec3, b y = g (norm3 y))
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b)
    (r : ℝ) (e₁ e₂ : Vec3) (he₁ : normSq3 e₁ = 1) (he₂ : normSq3 e₂ = 1) :
    ∫ y : Vec3, Real.exp (r * dot3 e₁ y) * b y =
    ∫ y : Vec3, Real.exp (r * dot3 e₂ y) * b y := by
  have _ := hb_supp
  by_cases hu : normSq3 (sub3 e₁ e₂) = 0
  · have heq : e₁ = e₂ := by
      simp only [normSq3, dot3, sub3] at hu
      ext <;> nlinarith [mul_self_nonneg (e₁.1 - e₂.1), mul_self_nonneg (e₁.2.1 - e₂.2.1),
        mul_self_nonneg (e₁.2.2 - e₂.2.2)]
    rw [heq]
  · have hhalf : 2 * dot3 e₁ (sub3 e₁ e₂) = normSq3 (sub3 e₁ e₂) := by
      simp only [normSq3, dot3, sub3] at he₁ he₂ ⊢
      linear_combination he₁ - he₂
    have hdot : ∀ y : Vec3, dot3 e₁ (reflect3 (sub3 e₁ e₂) y) = dot3 e₂ y := by
      intro y
      have hcancel : 2 * dot3 y (sub3 e₁ e₂) / normSq3 (sub3 e₁ e₂) * dot3 e₁ (sub3 e₁ e₂) =
          dot3 y (sub3 e₁ e₂) := by
        rw [div_mul_eq_mul_div, div_eq_iff hu, ← hhalf]
        ring
      rw [dot3_reflect3, hcancel]
      simp only [dot3, sub3]
      ring
    have hmp := measurePreserving_reflect3 hu
    have hcont : Continuous fun y : Vec3 => Real.exp (r * dot3 e₁ y) * b y := by
      unfold dot3
      fun_prop
    have hmap := integral_map (μ := (volume : Measure Vec3)) hmp.measurable.aemeasurable
      (f := fun y : Vec3 => Real.exp (r * dot3 e₁ y) * b y) hcont.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    rw [hmap]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hdot, hradial, norm3_reflect3 hu]

/-- The amputated-convolution formula for `U_j` from translation-invariant `ursell4`:
when the fourth cumulant of the spin field is `U_φ(x) = -2 * D_dens(x₀ - x₃, x₁ - x₃, x₂ - x₃)`
and `U_j` is the 4-fold `K`-convolution of `U_φ`, we have `(-(1/2)) * U_j u = ampConv4 K D_dens u`. -/
theorem sec4_ampConv4_from_translation_invariant_ursell
    (K : Vec3 → ℝ) (D_dens : Vec3 × Vec3 × Vec3 → ℝ) (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hUj : ∀ u : Vec3 × Vec3 × Vec3,
      Uj_dens u = ∫ y : Vec3 × Vec3 × Vec3 × Vec3,
        K y.1 * K y.2.1 * K y.2.2.1 * K y.2.2.2 *
          (-2 * D_dens (sub3 (sub3 u.1 y.1) (neg3 y.2.2.2),
                        sub3 (sub3 u.2.1 y.2.1) (neg3 y.2.2.2),
                        sub3 (sub3 u.2.2 y.2.2.1) (neg3 y.2.2.2)))) :
    ∀ u : Vec3 × Vec3 × Vec3, (-(1 / 2 : ℝ)) * Uj_dens u = ampConv4 K D_dens u := by
  intro u
  have hsub : ∀ v y w : Vec3, sub3 (sub3 v y) (neg3 w) = sub3 v (sub3 y w) := by
    intro v y w
    ext <;> simp only [sub3, neg3] <;> ring
  rw [hUj, ampConv4, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hsub]
  ring

end
end IsingNontrivialScattering
