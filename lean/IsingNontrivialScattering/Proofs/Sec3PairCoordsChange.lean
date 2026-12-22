-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Proofs.Sec3Margin
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators
open MeasureTheory

/-! ### Section 3.2: 9D Lebesgue Change of Variables for Pair Coordinates

Using our proved `|pairCoordsDiffMatrix9.det| = 1` (`sec3_paircoords_jacobian`) and Mathlib's
`Real.map_matrix_volume_pi_eq_smul_volume_pi`, we prove that the 9-dimensional linear map
`(T, s, s', X, y, y') ↦ (x₀ - x₃, x₁ - x₃, x₂ - x₃)` of Eq. (3.2) is `MeasurePreserving` for
Lebesgue measure on `(ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) → Vec3 × Vec3 × Vec3`, and directly deduce
both the 9D integral equality (`sec3_intJ_eq_LqUj`) and the iterated Fubini passage to
`∫ s, ∫ s', J(z, 0; s, iκe; s', iκe)` (`sec3_iterated_intJ_eq_LqUj`). -/

/-- Equivalence `(ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) ≃ᵐ (Fin 9 → ℝ)` listing
`![T, s, s', X.1, y.1, y'.1, X.2, y.2, y'.2]`. -/
def pairInputToFin9 : ((ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2)) ≃ᵐ (Fin 9 → ℝ) where
  toFun p := ![p.1.1, p.1.2.1, p.1.2.2, p.2.1.1, p.2.2.1.1, p.2.2.2.1, p.2.1.2, p.2.2.1.2, p.2.2.2.2]
  invFun v := ((v 0, v 1, v 2), ((v 3, v 6), (v 4, v 7), (v 5, v 8)))
  left_inv p := by rcases p with ⟨⟨T, s, s'⟩, ⟨⟨X1, X2⟩, ⟨y1, y2⟩, ⟨yp1, yp2⟩⟩⟩; rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact measurable_fst.fst
    · exact measurable_fst.snd.fst
    · exact measurable_fst.snd.snd
    · exact measurable_snd.fst.fst
    · exact measurable_snd.snd.fst.fst
    · exact measurable_snd.snd.snd.fst
    · exact measurable_snd.fst.snd
    · exact measurable_snd.snd.fst.snd
    · exact measurable_snd.snd.snd.snd
  measurable_invFun := by
    have hev : ∀ k : Fin 9, Measurable (fun v : Fin 9 → ℝ => v k) := fun k => measurable_pi_apply k
    exact ((hev 0).prodMk ((hev 1).prodMk (hev 2))).prodMk
      (((hev 3).prodMk (hev 6)).prodMk (((hev 4).prodMk (hev 7)).prodMk ((hev 5).prodMk (hev 8))))

/-- Equivalence `(Fin 9 → ℝ) ≃ᵐ Vec3 × Vec3 × Vec3` packing `(t₀, t₁, t₂, x₀, x₁, x₂, y₀, y₁, y₂)`
into `((t₀, x₀, y₀), (t₁, x₁, y₁), (t₂, x₂, y₂))`. -/
def fin9ToVec9 : (Fin 9 → ℝ) ≃ᵐ (Vec3 × Vec3 × Vec3) where
  toFun w := ((w 0, w 3, w 6), (w 1, w 4, w 7), (w 2, w 5, w 8))
  invFun u := ![u.1.1, u.2.1.1, u.2.2.1, u.1.2.1, u.2.1.2.1, u.2.2.2.1, u.1.2.2, u.2.1.2.2, u.2.2.2.2]
  left_inv w := by ext i; fin_cases i <;> rfl
  right_inv u := by rcases u with ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩⟩; rfl
  measurable_toFun := by
    have hev : ∀ k : Fin 9, Measurable (fun w : Fin 9 → ℝ => w k) := fun k => measurable_pi_apply k
    exact ((hev 0).prodMk ((hev 3).prodMk (hev 6))).prodMk
      (((hev 1).prodMk ((hev 4).prodMk (hev 7))).prodMk ((hev 2).prodMk ((hev 5).prodMk (hev 8))))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact measurable_fst.fst
    · exact measurable_snd.fst.fst
    · exact measurable_snd.snd.fst
    · exact measurable_fst.snd.fst
    · exact measurable_snd.fst.snd.fst
    · exact measurable_snd.snd.snd.fst
    · exact measurable_fst.snd.snd
    · exact measurable_snd.fst.snd.snd
    · exact measurable_snd.snd.snd.snd

private lemma prod_fin9 {M : Type*} [CommMonoid M] (f : Fin 9 → M) :
    (∏ i : Fin 9, f i) =
      f 0 * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * (f 7 * f 8))))))) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]; rfl

private lemma measurePreserving_fin9ToVec9 :
    MeasurePreserving fin9ToVec9 volume volume := by
  refine ⟨fin9ToVec9.measurable, ?_⟩
  have hsymm : Measure.map fin9ToVec9.symm volume = (volume : Measure (Fin 9 → ℝ)) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply fin9ToVec9.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : fin9ToVec9.symm ⁻¹' (Set.univ.pi s) =
        (s 0 ×ˢ (s 3 ×ˢ s 6)) ×ˢ ((s 1 ×ˢ (s 4 ×ˢ s 7)) ×ˢ (s 2 ×ˢ (s 5 ×ˢ s 8))) := by
      ext ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        fin9ToVec9, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk]
      constructor
      · intro h
        exact ⟨⟨h 0, h 3, h 6⟩, ⟨h 1, h 4, h 7⟩, ⟨h 2, h 5, h 8⟩⟩
      · rintro ⟨⟨h0, h3, h6⟩, ⟨h1, h4, h7⟩, ⟨h2, h5, h8⟩⟩ i
        fin_cases i <;> assumption
    rw [hpre, prod_fin9]
    simp only [Measure.volume_eq_prod, Measure.prod_prod]
    ac_rfl
  calc Measure.map fin9ToVec9 volume
      = Measure.map fin9ToVec9 (Measure.map fin9ToVec9.symm volume) := by rw [hsymm]
    _ = Measure.map (fin9ToVec9 ∘ fin9ToVec9.symm) volume :=
        Measure.map_map fin9ToVec9.measurable fin9ToVec9.symm.measurable
    _ = volume := by
        have hcomp : (fin9ToVec9 ∘ fin9ToVec9.symm : Vec3 × Vec3 × Vec3 → Vec3 × Vec3 × Vec3) = id :=
          funext fun u => fin9ToVec9.apply_symm_apply u
        rw [hcomp, Measure.map_id]

private lemma measurePreserving_pairInputToFin9 :
    MeasurePreserving pairInputToFin9 volume volume := by
  refine ⟨pairInputToFin9.measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply pairInputToFin9.measurable (MeasurableSet.univ_pi hs)]
  have hpre : pairInputToFin9 ⁻¹' (Set.univ.pi s) =
      (s 0 ×ˢ (s 1 ×ˢ s 2)) ×ˢ ((s 3 ×ˢ s 6) ×ˢ ((s 4 ×ˢ s 7) ×ˢ (s 5 ×ˢ s 8))) := by
    ext ⟨⟨T, s1, s2⟩, ⟨⟨X1, X2⟩, ⟨y1, y2⟩, ⟨yp1, yp2⟩⟩⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      pairInputToFin9, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · intro h
      exact ⟨⟨h 0, h 1, h 2⟩, ⟨h 3, h 6⟩, ⟨h 4, h 7⟩, ⟨h 5, h 8⟩⟩
    · rintro ⟨⟨h0, h1, h2⟩, ⟨h3, h6⟩, ⟨h4, h7⟩, ⟨h5, h8⟩⟩ i
      fin_cases i <;> assumption
  rw [hpre, prod_fin9]
  simp only [Measure.volume_eq_prod, Measure.prod_prod]
  ac_rfl

private lemma measurePreserving_pairCoordsDiffMatrix9 :
    MeasurePreserving (fun v : Fin 9 → ℝ => pairCoordsDiffMatrix9.mulVec v) volume volume := by
  have hdet_abs : |pairCoordsDiffMatrix9.det| = 1 := sec3_paircoords_jacobian.2.2
  have hdet_ne : pairCoordsDiffMatrix9.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet_abs; norm_num at hdet_abs
  have hmeas : Measurable (fun v : Fin 9 → ℝ => pairCoordsDiffMatrix9.mulVec v) :=
    (Matrix.toLin' pairCoordsDiffMatrix9).continuous_of_finiteDimensional.measurable
  refine ⟨hmeas, ?_⟩
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne
  change Measure.map (Matrix.toLin' pairCoordsDiffMatrix9) volume = volume
  rw [hmap, abs_inv, hdet_abs]
  simp

lemma pairCoordsDiffMatrix9_isUnit : IsUnit pairCoordsDiffMatrix9.det := by
  have hdet_abs : |pairCoordsDiffMatrix9.det| = 1 := sec3_paircoords_jacobian.2.2
  exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, abs_zero] at hdet_abs; norm_num at hdet_abs

/-- Linear measurable equivalence `v ↦ pairCoordsDiffMatrix9.mulVec v` on `Fin 9 → ℝ`. -/
def pairCoordsLinEquiv : (Fin 9 → ℝ) ≃ᵐ (Fin 9 → ℝ) where
  toFun v := pairCoordsDiffMatrix9.mulVec v
  invFun w := pairCoordsDiffMatrix9⁻¹.mulVec w
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ pairCoordsDiffMatrix9_isUnit, Matrix.one_mulVec]
  right_inv w := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ pairCoordsDiffMatrix9_isUnit, Matrix.one_mulVec]
  measurable_toFun := (Matrix.toLin' pairCoordsDiffMatrix9).continuous_of_finiteDimensional.measurable
  measurable_invFun := (Matrix.toLin' pairCoordsDiffMatrix9⁻¹).continuous_of_finiteDimensional.measurable

/-- Equivalence `(ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) ≃ᵐ Vec3 × Vec3 × Vec3` induced by `pairCoordsDiffFun`. -/
def pairCoordsDiffEquiv : ((ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2)) ≃ᵐ (Vec3 × Vec3 × Vec3) :=
  (pairInputToFin9.trans pairCoordsLinEquiv).trans fin9ToVec9

private lemma pairCoordsDiffEquiv_raw (p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2)) :
    pairCoordsDiffEquiv p = fin9ToVec9 (pairCoordsDiffMatrix9.mulVec (pairInputToFin9 p)) := by
  simp only [pairCoordsDiffEquiv, MeasurableEquiv.trans_apply]
  change fin9ToVec9 (pairCoordsLinEquiv.toEquiv (pairInputToFin9 p)) = _
  rfl

lemma pairCoordsDiffEquiv_apply (p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2)) :
    pairCoordsDiffEquiv p = pairCoordsDiffFun p := by
  rcases p with ⟨⟨T, s, s'⟩, ⟨X, y, y'⟩⟩
  have hlin := sec3_paircoords_diff_linear T s s' X y y'
  dsimp only at hlin
  rcases hlin with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [pairCoordsDiffEquiv_raw]
  dsimp only [fin9ToVec9, pairInputToFin9, pairCoordsDiffFun, sub3,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  ext <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]

/-- **Section 3.2 (9D Measure-Preserving Pair-Coordinate Change of Variables):**
The Eq. (3.2) difference map `pairCoordsDiffFun` preserves 9-dimensional Lebesgue measure. -/
theorem sec3_pairCoordsDiff_measurePreserving :
    MeasurePreserving pairCoordsDiffEquiv volume volume := by
  have hcomp :
      (pairCoordsDiffEquiv : ((ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2)) → Vec3 × Vec3 × Vec3) =
      (fun w => fin9ToVec9 w) ∘ (fun v => pairCoordsDiffMatrix9.mulVec v) ∘ (fun p => pairInputToFin9 p) :=
    funext fun p => pairCoordsDiffEquiv_raw p
  rw [hcomp]
  exact measurePreserving_fin9ToVec9.comp
    (measurePreserving_pairCoordsDiffMatrix9.comp measurePreserving_pairInputToFin9)

/-- Exact algebraic match of the subthreshold transform exponent `z T - κ e · y + κ e · y'`
with `q₀ · (x₀ - x₃) + q₁ · (x₁ - x₃) + q₂ · (x₂ - x₃)` for `q = subthresholdMomenta m z e`. -/
theorem sec3_subthreshold_exponent_match
    (m z : ℝ) (e : Vec2) (p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2)) :
    let q := subthresholdMomenta m z e
    let u := pairCoordsDiffFun p
    z * p.1.1 - subthresholdKappa m z * dot2 e p.2.2.1 +
      subthresholdKappa m z * dot2 e p.2.2.2 =
    dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2 := by
  rcases p with ⟨⟨T, s, s'⟩, ⟨⟨X1, X2⟩, ⟨y1, y2⟩, ⟨yp1, yp2⟩⟩⟩
  simp only [subthresholdMomenta, pairCoordsDiffFun, pairCoords, sub3, dot3, dot2]
  ring

/-- **Section 3.2 / Prop. 4.2 (9D Integral Identification):**
By the 9-dimensional unit-Jacobian change of variables `pairCoordsDiffEquiv`, the 9D subthreshold
transform `intJConcrete m z e Uj_dens` equals `L_q U_j` identically. -/
theorem sec3_intJ_eq_LqUj
    (m z : ℝ) (e : Vec2) (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ) :
    let q := subthresholdMomenta m z e
    intJConcrete m z e Uj_dens =
      ∫ u : Vec3 × Vec3 × Vec3,
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Uj_dens u := by
  intro q
  unfold intJConcrete
  let g : Vec3 × Vec3 × Vec3 → ℝ := fun u =>
    Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Uj_dens u
  have hcongr :
      (fun p : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) =>
        Real.exp (z * p.1.1 - subthresholdKappa m z * dot2 e p.2.2.1 +
          subthresholdKappa m z * dot2 e p.2.2.2) * Uj_dens (pairCoordsDiffFun p)) =
      fun p => g (pairCoordsDiffEquiv p) := by
    ext p
    dsimp only [g]
    rw [pairCoordsDiffEquiv_apply p, sec3_subthreshold_exponent_match m z e p]
  rw [hcongr]
  exact sec3_pairCoordsDiff_measurePreserving.integral_comp pairCoordsDiffEquiv.measurableEmbedding g

/-- Measure-preserving reordering `((s, s'), (T, X, y, y')) ≃ᵐ ((T, s, s'), (X, y, y'))`. -/
def pairReorderEquiv :
    ((ℝ × ℝ) × (ℝ × Vec2 × Vec2 × Vec2)) ≃ᵐ ((ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2)) where
  toFun a := ((a.2.1, a.1.1, a.1.2), a.2.2)
  invFun p := ((p.1.2.1, p.1.2.2), (p.1.1, p.2))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl
  measurable_toFun :=
    (measurable_snd.fst.prodMk (measurable_fst.fst.prodMk measurable_fst.snd)).prodMk
      measurable_snd.snd
  measurable_invFun :=
    (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd).prodMk
      (measurable_fst.fst.prodMk measurable_snd)

lemma measurePreserving_pairReorderEquiv :
    MeasurePreserving pairReorderEquiv volume volume := by
  refine ⟨pairReorderEquiv.measurable, ?_⟩
  have hcomp_mp : MeasurePreserving (pairReorderEquiv.trans pairInputToFin9) volume volume := by
    refine ⟨(pairReorderEquiv.trans pairInputToFin9).measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (pairReorderEquiv.trans pairInputToFin9).measurable (MeasurableSet.univ_pi hs)]
    have hpre : (pairReorderEquiv.trans pairInputToFin9) ⁻¹' (Set.univ.pi s) =
        (s 1 ×ˢ s 2) ×ˢ (s 0 ×ˢ ((s 3 ×ˢ s 6) ×ˢ ((s 4 ×ˢ s 7) ×ˢ (s 5 ×ˢ s 8)))) := by
      ext ⟨⟨s1, s2⟩, ⟨T, ⟨X1, X2⟩, ⟨y1, y2⟩, ⟨yp1, yp2⟩⟩⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        pairInputToFin9, pairReorderEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk]
      constructor
      · intro h; exact ⟨⟨h 1, h 2⟩, ⟨h 0, ⟨h 3, h 6⟩, ⟨h 4, h 7⟩, ⟨h 5, h 8⟩⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h0, ⟨h3, h6⟩, ⟨h4, h7⟩, ⟨h5, h8⟩⟩⟩ i; fin_cases i <;> assumption
    rw [hpre, prod_fin9]
    simp only [Measure.volume_eq_prod, Measure.prod_prod]
    ac_rfl
  have hinv_mp : MeasurePreserving pairInputToFin9.symm volume volume :=
    measurePreserving_pairInputToFin9.symm pairInputToFin9
  have heq : (pairReorderEquiv :
      ((ℝ × ℝ) × (ℝ × Vec2 × Vec2 × Vec2)) → (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2)) =
      pairInputToFin9.symm ∘ (pairReorderEquiv.trans pairInputToFin9) :=
    funext fun a => (pairInputToFin9.symm_apply_apply (pairReorderEquiv a)).symm
  rw [heq]
  exact (hinv_mp.comp hcomp_mp).map_eq

private lemma sec3_JSliceSubthreshold_inner_ae
    (m z : ℝ) (e : Vec2) (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hInt : let q := subthresholdMomenta m z e
      Integrable (fun u : Vec3 × Vec3 × Vec3 =>
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Uj_dens u) volume) :
    let F : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) → ℝ := fun p =>
      Real.exp (z * p.1.1 - subthresholdKappa m z * dot2 e p.2.2.1 +
        subthresholdKappa m z * dot2 e p.2.2.2) * Uj_dens (pairCoordsDiffFun p)
    Integrable (fun a : (ℝ × ℝ) × (ℝ × Vec2 × Vec2 × Vec2) => F (pairReorderEquiv a)) volume ∧
    (fun ss : ℝ × ℝ => ∫ b : ℝ × Vec2 × Vec2 × Vec2, F (pairReorderEquiv (ss, b))) =ᵐ[volume]
      fun ss : ℝ × ℝ => JSliceSubthreshold m z e Uj_dens ss.1 ss.2 := by
  intro F
  let q := subthresholdMomenta m z e
  have hF_int : Integrable F volume := by
    have hcongr : F = fun p =>
        (fun u : Vec3 × Vec3 × Vec3 =>
          Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Uj_dens u)
          (pairCoordsDiffEquiv p) := by
      ext p; dsimp only [F]
      rw [pairCoordsDiffEquiv_apply p, sec3_subthreshold_exponent_match m z e p]
    rw [hcongr]
    exact sec3_pairCoordsDiff_measurePreserving.integrable_comp_of_integrable hInt
  have hG_int : Integrable (fun a : (ℝ × ℝ) × (ℝ × Vec2 × Vec2 × Vec2) => F (pairReorderEquiv a)) volume :=
    measurePreserving_pairReorderEquiv.integrable_comp_of_integrable hF_int
  refine ⟨hG_int, ?_⟩
  have hae_ss : ∀ᵐ ss : ℝ × ℝ ∂volume,
      Integrable (fun b : ℝ × Vec2 × Vec2 × Vec2 => F (pairReorderEquiv (ss, b))) volume :=
    hG_int.prod_right_ae
  refine hae_ss.mono fun ss hb => ?_
  dsimp only
  unfold JSliceSubthreshold
  rw [Measure.volume_eq_prod, integral_prod _ hb]
  have hae_T : ∀ᵐ T : ℝ ∂volume,
      Integrable (fun c : Vec2 × Vec2 × Vec2 => F (pairReorderEquiv (ss, (T, c)))) volume :=
    hb.prod_right_ae
  refine integral_congr_ae (hae_T.mono fun T hT => ?_)
  dsimp only
  rw [Measure.volume_eq_prod, integral_prod _ hT]
  have hae_X : ∀ᵐ X : Vec2 ∂volume,
      Integrable (fun d : Vec2 × Vec2 => F (pairReorderEquiv (ss, (T, X, d)))) volume :=
    hT.prod_right_ae
  refine integral_congr_ae (hae_X.mono fun X hX => ?_)
  dsimp only
  rw [Measure.volume_eq_prod, integral_prod _ hX]
  rfl

/-- **Section 3.2 / Prop. 4.2 (Joint Product Integrability of `JSliceSubthreshold`):**
Under absolute integrability of `L_q U_j`, the 2D slice function `(s, s') ↦ J(z, 0; s, iκe; s', iκe)`
is jointly integrable on `ℝ × ℝ` with respect to product Lebesgue measure. -/
theorem sec3_JSliceSubthreshold_integrable
    (m z : ℝ) (e : Vec2) (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hInt : let q := subthresholdMomenta m z e
      Integrable (fun u : Vec3 × Vec3 × Vec3 =>
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Uj_dens u) volume) :
    Integrable (fun uv : ℝ × ℝ => JSliceSubthreshold m z e Uj_dens uv.1 uv.2) volume := by
  obtain ⟨hG_int, hae⟩ := sec3_JSliceSubthreshold_inner_ae m z e Uj_dens hInt
  exact hG_int.integral_prod_left.congr hae

/-- **Section 3.2 / Prop. 4.2 (Product `∫ uv : ℝ × ℝ, J(z, 0; uv.1, iκe; uv.2, iκe)` Identification):**
Under absolute integrability of `L_q U_j`, the 2D product integral of `JSliceSubthreshold` on `ℝ × ℝ`
equals `L_q U_j`. -/
theorem sec3_prod_intJ_eq_LqUj
    (m z : ℝ) (e : Vec2) (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hInt : let q := subthresholdMomenta m z e
      Integrable (fun u : Vec3 × Vec3 × Vec3 =>
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Uj_dens u) volume) :
    let q := subthresholdMomenta m z e
    (∫ uv : ℝ × ℝ, JSliceSubthreshold m z e Uj_dens uv.1 uv.2) =
      ∫ u : Vec3 × Vec3 × Vec3,
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Uj_dens u := by
  intro q
  rw [← sec3_intJ_eq_LqUj m z e Uj_dens]
  obtain ⟨hG_int, hae⟩ := sec3_JSliceSubthreshold_inner_ae m z e Uj_dens hInt
  unfold intJConcrete
  let F : (ℝ × ℝ × ℝ) × (Vec2 × Vec2 × Vec2) → ℝ := fun p =>
    Real.exp (z * p.1.1 - subthresholdKappa m z * dot2 e p.2.2.1 +
      subthresholdKappa m z * dot2 e p.2.2.2) * Uj_dens (pairCoordsDiffFun p)
  have hstep0 : (∫ p, F p) = ∫ a : (ℝ × ℝ) × (ℝ × Vec2 × Vec2 × Vec2), F (pairReorderEquiv a) :=
    (measurePreserving_pairReorderEquiv.integral_comp pairReorderEquiv.measurableEmbedding F).symm
  change (∫ uv : ℝ × ℝ, JSliceSubthreshold m z e Uj_dens uv.1 uv.2) = ∫ p, F p
  rw [hstep0]
  symm
  rw [Measure.volume_eq_prod, integral_prod _ hG_int]
  exact integral_congr_ae hae

/-- **Section 3.2 / Prop. 4.2 (Complex Product Identification for Section 6.1 `sec6_lsz_subthreshold_p0`):**
The complex-valued 2D slice `(s, s') ↦ (JSliceSubthreshold m z e Uj_dens s s' : ℂ)` is jointly
integrable on `ℝ × ℝ`, and its complex product integral equals `(L_q U_j : ℂ)`. -/
theorem sec3_prod_intJ_complex_eq_LqUj
    (m z : ℝ) (e : Vec2) (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hInt : let q := subthresholdMomenta m z e
      Integrable (fun u : Vec3 × Vec3 × Vec3 =>
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Uj_dens u) volume) :
    let q := subthresholdMomenta m z e
    Integrable (fun uv : ℝ × ℝ => (JSliceSubthreshold m z e Uj_dens uv.1 uv.2 : ℂ)) volume ∧
    (∫ uv : ℝ × ℝ, (JSliceSubthreshold m z e Uj_dens uv.1 uv.2 : ℂ)) =
      ((∫ u : Vec3 × Vec3 × Vec3,
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Uj_dens u : ℝ) : ℂ) := by
  intro q
  have hintR := sec3_JSliceSubthreshold_integrable m z e Uj_dens hInt
  refine ⟨Complex.ofRealCLM.integrable_comp hintR, ?_⟩
  rw [← sec3_prod_intJ_eq_LqUj m z e Uj_dens hInt]
  exact Complex.ofRealCLM.integral_comp_comm hintR

/-- **Section 3.2 / Prop. 4.2 (Iterated `∫ s, ∫ s', J(z, 0; s, iκe; s', iκe)` Identification):**
Under absolute integrability of `L_q U_j`, Fubini passes from `intJConcrete` to the iterated
double integral `∫ s, ∫ s', JSliceSubthreshold m z e Uj_dens s s' = L_q U_j`. -/
theorem sec3_iterated_intJ_eq_LqUj
    (m z : ℝ) (e : Vec2) (Uj_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hInt : let q := subthresholdMomenta m z e
      Integrable (fun u : Vec3 × Vec3 × Vec3 =>
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Uj_dens u) volume) :
    let q := subthresholdMomenta m z e
    (∫ s : ℝ, ∫ s' : ℝ, JSliceSubthreshold m z e Uj_dens s s') =
      ∫ u : Vec3 × Vec3 × Vec3,
        Real.exp (dot3 (q 0) u.1 + dot3 (q 1) u.2.1 + dot3 (q 2) u.2.2) * Uj_dens u := by
  intro q
  rw [← sec3_prod_intJ_eq_LqUj m z e Uj_dens hInt, Measure.volume_eq_prod]
  exact (integral_prod _ (sec3_JSliceSubthreshold_integrable m z e Uj_dens hInt)).symm

end

end IsingNontrivialScattering.Proofs
