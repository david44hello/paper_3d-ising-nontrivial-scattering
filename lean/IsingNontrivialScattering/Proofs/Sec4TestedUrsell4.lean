-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec4AmputationAndLattice
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open MeasureTheory

/-- Smoothness order `C^∞`, the same term as the `ContDiff` scoped notation. That scope is not
opened here because it also reserves `ω`, which names a sample point in this module. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Section 4.3: Tested-Field Four-Point Ursell Identity -/

/-- Each point reflection `z ↦ a - z` preserves Lebesgue measure on `ℝ³`. -/
private lemma measurePreserving_sub3 (a : Vec3) :
    MeasurePreserving (sub3 a) (volume : Measure Vec3) volume :=
  have hreal : ∀ c : ℝ, MeasurePreserving (fun t : ℝ => c - t) volume volume :=
    fun c => Measure.measurePreserving_sub_left volume c
  (hreal a.1).prod ((hreal a.2.1).prod (hreal a.2.2))

/-- Each point reflection `z ↦ a - z` is a measurable embedding of `ℝ³`. -/
private lemma measurableEmbedding_sub3 (a : Vec3) : MeasurableEmbedding (sub3 a) :=
  (Homeomorph.subLeft a).measurableEmbedding

/-- The reflection `y ↦ A - y` with `A = (u₁, u₂, u₃, 0)` rewrites the tested four-fold integral
as the difference-variable convolution `ampConv4`. No integrability is needed. -/
private lemma tested_integral_eq_ampConv4 (K : Vec3 → ℝ) (D_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (u : Vec3 × Vec3 × Vec3) :
    (∫ z : Vec3 × Vec3 × Vec3 × Vec3,
      K (sub3 u.1 z.1) * K (sub3 u.2.1 z.2.1) * K (sub3 u.2.2 z.2.2.1) *
        K (sub3 (0, 0, 0) z.2.2.2) *
          D_dens (sub3 z.1 z.2.2.2, sub3 z.2.1 z.2.2.2, sub3 z.2.2.1 z.2.2.2)) =
      ampConv4 K D_dens u := by
  have hinv : ∀ a y : Vec3, sub3 a (sub3 a y) = y := fun a y => by simp [sub3]
  have hdiff : ∀ a y w : Vec3, sub3 (sub3 a y) (sub3 (0, 0, 0) w) = sub3 a (sub3 y w) :=
    fun a y w => by ext <;> simp only [sub3] <;> ring
  have hpres := (measurePreserving_sub3 u.1).prod ((measurePreserving_sub3 u.2.1).prod
    ((measurePreserving_sub3 u.2.2).prod (measurePreserving_sub3 (0, 0, 0))))
  have hemb := (measurableEmbedding_sub3 u.1).prodMap ((measurableEmbedding_sub3 u.2.1).prodMap
    ((measurableEmbedding_sub3 u.2.2).prodMap (measurableEmbedding_sub3 (0, 0, 0))))
  refine (hpres.integral_comp hemb _).symm.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change K (sub3 u.1 (sub3 u.1 y.1)) * K (sub3 u.2.1 (sub3 u.2.1 y.2.1)) *
      K (sub3 u.2.2 (sub3 u.2.2 y.2.2.1)) * K (sub3 (0, 0, 0) (sub3 (0, 0, 0) y.2.2.2)) *
      D_dens (sub3 (sub3 u.1 y.1) (sub3 (0, 0, 0) y.2.2.2),
        sub3 (sub3 u.2.1 y.2.1) (sub3 (0, 0, 0) y.2.2.2),
        sub3 (sub3 u.2.2 y.2.2.1) (sub3 (0, 0, 0) y.2.2.2)) = _
  simp only [hinv, hdiff]

/-- Reflected translates `z ↦ K (x₀ - z)` of a smooth compactly supported kernel are again smooth
and compactly supported. -/
private lemma reflected_translate_smooth_compact (K : Vec3 → ℝ) (hK_sm : ContDiff ℝ ∞ K)
    (hK_supp : HasCompactSupport K) (x₀ : Vec3) :
    ContDiff ℝ ∞ (fun z => K (sub3 x₀ z)) ∧ HasCompactSupport (fun z => K (sub3 x₀ z)) :=
  ⟨hK_sm.comp (contDiff_const.sub contDiff_id),
    hK_supp.comp_homeomorph (Homeomorph.subLeft x₀)⟩

/-- Tested-field amputation identity:
for a random linear functional `φ : (Vec3 → ℝ) → Ω → ℝ` defined on `C^∞_c(ℝ³)` test functions
whose four-point Ursell cumulant equals `-2` times the translation-invariant integral against
`D_dens`, evaluating at the four shifted amputation kernels `f_i z := K (x_i - z)` where
`K = ampKernel m oddMasses.toList b` (`b ∈ C^∞_c(ℝ³)`) yields:
1. `(-(1 / 2 : ℝ)) * Uj_dens u = ampConv4 K D_dens u`,
2. `Uj_dens u = ursell4 P (a₀ (fourVec0 u))`, and
3. `|Uj_dens u| ≤ |ursell4 P (a₀ (fourVec0 u))|`
with `a₀ x i ω := φ (fun z => K (sub3 (x i) z)) ω` and `Uj_dens u := -(2 : ℝ) * ampConv4 K D_dens u`. -/
theorem sec4_tested_ursell4_ampConv
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m : ℝ) (oddMasses : Finset ℝ) (b : Vec3 → ℝ)
    (hb_sm : ContDiff ℝ ∞ b) (hb_supp : HasCompactSupport b)
    (D_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (φ : (Vec3 → ℝ) → Ω → ℝ)
    (hD_def : ∀ f : Fin 4 → Vec3 → ℝ,
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) →
      ursell4 P (fun i ω => φ (f i) ω) =
        -(2 : ℝ) * ∫ z : Vec3 × Vec3 × Vec3 × Vec3,
          f 0 z.1 * f 1 z.2.1 * f 2 z.2.2.1 * f 3 z.2.2.2 *
            D_dens (sub3 z.1 z.2.2.2, sub3 z.2.1 z.2.2.2, sub3 z.2.2.1 z.2.2.2)) :
    let K : Vec3 → ℝ := ampKernel m oddMasses.toList b
    let a₀ : (Fin 4 → Vec3) → Fin 4 → Ω → ℝ := fun x i ω => φ (fun z => K (sub3 (x i) z)) ω
    let Uj_dens : Vec3 × Vec3 × Vec3 → ℝ := fun u => -(2 : ℝ) * ampConv4 K D_dens u
    (∀ u : Vec3 × Vec3 × Vec3, (-(1 / 2 : ℝ)) * Uj_dens u = ampConv4 K D_dens u) ∧
    (∀ u : Vec3 × Vec3 × Vec3, Uj_dens u = ursell4 P (a₀ (fourVec0 u))) ∧
    (∀ u : Vec3 × Vec3 × Vec3, |Uj_dens u| ≤ |ursell4 P (a₀ (fourVec0 u))|) := by
  intro K a₀ Uj_dens
  obtain ⟨hK_sm, hK_supp, -⟩ := Proofs.sec4_laplace_ampKernel m oddMasses b hb_sm hb_supp
  have hU : ∀ u : Vec3 × Vec3 × Vec3, Uj_dens u = ursell4 P (a₀ (fourVec0 u)) := fun u =>
    ((hD_def (fun i z => K (sub3 (fourVec0 u i) z)) fun i =>
      reflected_translate_smooth_compact K hK_sm hK_supp (fourVec0 u i)).trans
        (congrArg (-(2 : ℝ) * ·) (tested_integral_eq_ampConv4 K D_dens u))).symm
  exact ⟨fun u => by simp only [Uj_dens]; ring, hU, fun u => (congrArg abs (hU u)).le⟩

end
end IsingNontrivialScattering
