-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec2OddSpectrum
public import IsingNontrivialScattering.Proofs.Sec3EndpointClipAndSlabClosure
public import IsingNontrivialScattering.Proofs.Sec3RowChainMarkov

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators Matrix Classical ContDiff
open Filter Topology MeasureTheory

/-! ### Section 3: Orthogonal Frames, Laplacian Isometry Invariance, and Derivation of Covariance & Slab Bounds -/

/-! #### Orthogonal frames and the Laplacian -/

/-- Three orthonormal vectors span an orthogonal frame. -/
private lemma isOrthoFrame_of_orthonormal {e v w : Vec3} (hee : dot3 e e = 1) (hvv : dot3 v v = 1)
    (hww : dot3 w w = 1) (hev : dot3 e v = 0) (hew : dot3 e w = 0) (hvw : dot3 v w = 0) :
    IsOrthoFrame e fun z => add3 (smul3 z.1 e) (add3 (smul3 z.2.1 v) (smul3 z.2.2 w)) := by
  simp only [dot3] at hee hvv hww hev hew hvw
  refine ⟨fun a b => ?_, fun c a => ?_, ?_, fun a b => ?_⟩
  · simp only [add3, smul3, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · simp only [add3, smul3, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · simp [add3, smul3]
  · simp only [add3, smul3, dot3]
    linear_combination (a.1 * b.1) * hee + (a.2.1 * b.2.1) * hvv + (a.2.2 * b.2.2) * hww +
      (a.1 * b.2.1 + a.2.1 * b.1) * hev + (a.1 * b.2.2 + a.2.2 * b.1) * hew +
      (a.2.1 * b.2.2 + a.2.2 * b.2.1) * hvw

/-- Every unit vector `e ∈ ℝ³` extends to a right-handed orthonormal frame `Fr : Vec3 → Vec3`
satisfying `IsOrthoFrame e Fr`. -/
theorem sec3_exists_orthoFrame (e : Vec3) (he : normSq3 e = 1) :
    ∃ Fr : Vec3 → Vec3, IsOrthoFrame e Fr := by
  obtain ⟨e₁, e₂, e₃⟩ := e
  have he' : e₁ * e₁ + e₂ * e₂ + e₃ * e₃ = 1 := he
  rcases (add_nonneg (sq_nonneg e₂) (sq_nonneg e₃)).eq_or_lt with h0 | h0
  · have h2 : e₂ = 0 := by nlinarith [sq_nonneg e₂, sq_nonneg e₃]
    have h3 : e₃ = 0 := by nlinarith [sq_nonneg e₂, sq_nonneg e₃]
    subst h2 h3
    refine ⟨_, isOrthoFrame_of_orthonormal (v := (0, 1, 0)) (w := (0, 0, e₁)) he ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [dot3] <;> linarith
  · set r := Real.sqrt (e₂ ^ 2 + e₃ ^ 2) with hr
    have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
    have hrr : r ^ 2 = e₂ ^ 2 + e₃ ^ 2 := Real.sq_sqrt h0.le
    refine ⟨_, isOrthoFrame_of_orthonormal (v := (0, -e₃ / r, e₂ / r))
      (w := (r, -e₁ * e₂ / r, -e₁ * e₃ / r)) he ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [dot3] <;> field_simp
    · linear_combination -hrr
    · linear_combination (r ^ 2 - 1 + e₂ ^ 2 + e₃ ^ 2) * hrr + (e₂ ^ 2 + e₃ ^ 2) * he'
    · ring
    · linear_combination e₁ * hrr
    · ring

/-- The rows of a real `3 × 3` matrix with orthonormal columns are orthonormal. -/
private lemma rows_orthonormal {a b c : Vec3} (haa : dot3 a a = 1) (hbb : dot3 b b = 1)
    (hcc : dot3 c c = 1) (hab : dot3 a b = 0) (hac : dot3 a c = 0) (hbc : dot3 b c = 0) :
    a.1 * a.1 + b.1 * b.1 + c.1 * c.1 = 1 ∧
    a.2.1 * a.2.1 + b.2.1 * b.2.1 + c.2.1 * c.2.1 = 1 ∧
    a.2.2 * a.2.2 + b.2.2 * b.2.2 + c.2.2 * c.2.2 = 1 ∧
    a.1 * a.2.1 + b.1 * b.2.1 + c.1 * c.2.1 = 0 ∧
    a.1 * a.2.2 + b.1 * b.2.2 + c.1 * c.2.2 = 0 ∧
    a.2.1 * a.2.2 + b.2.1 * b.2.2 + c.2.1 * c.2.2 = 0 := by
  simp only [dot3] at haa hbb hcc hab hac hbc
  let Q : Matrix (Fin 3) (Fin 3) ℝ :=
    !![a.1, b.1, c.1; a.2.1, b.2.1, c.2.1; a.2.2, b.2.2, c.2.2]
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have h := fun i j => congrFun (congrFun hQ' i) j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Q, Matrix.mul_apply, Fin.sum_univ_three] using h 0 0
  · simpa [Q, Matrix.mul_apply, Fin.sum_univ_three] using h 1 1
  · simpa [Q, Matrix.mul_apply, Fin.sum_univ_three] using h 2 2
  · simpa [Q, Matrix.mul_apply, Fin.sum_univ_three] using h 0 1
  · simpa [Q, Matrix.mul_apply, Fin.sum_univ_three] using h 0 2
  · simpa [Q, Matrix.mul_apply, Fin.sum_univ_three] using h 1 2

/-- The coordinate partials are the Fréchet derivative along the coordinate directions. -/
private lemma partial3_eq_fderiv_apply {f : Vec3 → ℝ} (hf : Differentiable ℝ f) :
    partial3_1 f = (fun x => fderiv ℝ f x (1, 0, 0)) ∧
    partial3_2 f = (fun x => fderiv ℝ f x (0, 1, 0)) ∧
    partial3_3 f = (fun x => fderiv ℝ f x (0, 0, 1)) := by
  refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩
  · have hline : HasDerivAt (fun s : ℝ => (s, x.2.1, x.2.2)) (1, 0, 0) x.1 :=
      (hasDerivAt_id x.1).prodMk ((hasDerivAt_const x.1 x.2.1).prodMk (hasDerivAt_const x.1 x.2.2))
    exact ((hf x).hasFDerivAt.comp_hasDerivAt x.1 hline).deriv
  · have hline : HasDerivAt (fun s : ℝ => (x.1, s, x.2.2)) (0, 1, 0) x.2.1 :=
      (hasDerivAt_const x.2.1 x.1).prodMk
        ((hasDerivAt_id x.2.1).prodMk (hasDerivAt_const x.2.1 x.2.2))
    exact ((hf x).hasFDerivAt.comp_hasDerivAt x.2.1 hline).deriv
  · have hline : HasDerivAt (fun s : ℝ => (x.1, x.2.1, s)) (0, 0, 1) x.2.2 :=
      (hasDerivAt_const x.2.2 x.1).prodMk
        ((hasDerivAt_const x.2.2 x.2.1).prodMk (hasDerivAt_id x.2.2))
    exact ((hf x).hasFDerivAt.comp_hasDerivAt x.2.2 hline).deriv

private lemma contDiff_fderiv_dir {f : Vec3 → ℝ} (hf : ContDiff ℝ ∞ f) (v : Vec3) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const

/-- The Laplacian is the sum of the pure second directional derivatives along the axes. -/
private lemma lap3_eq_fderiv {f : Vec3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    lap3 f = fun x =>
      fderiv ℝ (fun y => fderiv ℝ f y (1, 0, 0)) x (1, 0, 0) +
      fderiv ℝ (fun y => fderiv ℝ f y (0, 1, 0)) x (0, 1, 0) +
      fderiv ℝ (fun y => fderiv ℝ f y (0, 0, 1)) x (0, 0, 1) := by
  have hd := fun v => (contDiff_fderiv_dir hf v).differentiable (by simp)
  obtain ⟨h1, h2, h3⟩ := partial3_eq_fderiv_apply (hf.differentiable (by simp))
  funext x
  rw [lap3, h1, h2, h3, (partial3_eq_fderiv_apply (hd _)).1, (partial3_eq_fderiv_apply (hd _)).2.1,
    (partial3_eq_fderiv_apply (hd _)).2.2]

/-- The Laplacian preserves smoothness and does not enlarge supports. -/
private lemma lap3_smooth_tsupport {f : Vec3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (lap3 f) ∧ tsupport (lap3 f) ⊆ tsupport f := by
  have hsupp : ∀ v : Vec3, tsupport (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x v) ⊆
      tsupport f := fun v =>
    (tsupport_fderiv_apply_subset ℝ v).trans (tsupport_fderiv_apply_subset ℝ v)
  have hsm := fun v => contDiff_fderiv_dir (contDiff_fderiv_dir hf v) v
  rw [lap3_eq_fderiv hf]
  refine ⟨((hsm _).add (hsm _)).add (hsm _), ?_⟩
  exact (tsupport_add _ _).trans (Set.union_subset
    ((tsupport_add _ _).trans (Set.union_subset (hsupp _) (hsupp _))) (hsupp _))

/-- The Laplacian commutes with orthogonal frames and translations. -/
private lemma lap3_comp_isometry {e : Vec3} {Fr : Vec3 → Vec3} (hFr : IsOrthoFrame e Fr) (v₀ : Vec3)
    {f : Vec3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z => f (add3 (Fr z) v₀)) ∧
    lap3 (fun z => f (add3 (Fr z) v₀)) = fun z => lap3 f (add3 (Fr z) v₀) := by
  obtain ⟨hadd, hsmul, -, hdot⟩ := hFr
  let A : Vec3 →L[ℝ] Vec3 := LinearMap.toContinuousLinearMap
    { toFun := Fr, map_add' := fun u v => hadd u v, map_smul' := fun c u => hsmul c u }
  have hΦ : ∀ z, add3 (Fr z) v₀ = A z + v₀ := fun _ => rfl
  simp only [hΦ]
  have hsm : ∀ {g : Vec3 → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun z => g (A z + v₀) := fun hg =>
    hg.comp (A.contDiff.add contDiff_const)
  have hchain : ∀ {g : Vec3 → ℝ}, ContDiff ℝ ∞ g → ∀ y v,
      fderiv ℝ (fun z => g (A z + v₀)) y v = fderiv ℝ g (A y + v₀) (A v) := fun {g} hg y v => by
    have h : HasFDerivAt (fun z => g (A z + v₀)) ((fderiv ℝ g (A y + v₀)).comp A) y :=
      (hg.differentiable (by simp) _).hasFDerivAt.comp y (A.hasFDerivAt.add_const v₀)
    rw [h.fderiv]
    rfl
  refine ⟨hsm hf, ?_⟩
  rw [lap3_eq_fderiv (hsm hf), lap3_eq_fderiv hf]
  funext y
  simp only [hchain hf]
  rw [hchain (contDiff_fderiv_dir hf _), hchain (contDiff_fderiv_dir hf _),
    hchain (contDiff_fderiv_dir hf _)]
  set z := A y + v₀
  let D := fderiv ℝ (fderiv ℝ f) z
  have hD : ∀ u v : Vec3, fderiv ℝ (fun y => fderiv ℝ f y v) z u = D u v := fun u v => by
    have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).differentiable (by simp) z
    have h := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    rw [h.fderiv]
    simp [D]
  simp only [hD]
  have hexp : ∀ u : Vec3, D u u =
      u.1 * u.1 * D (1, 0, 0) (1, 0, 0) + u.2.1 * u.2.1 * D (0, 1, 0) (0, 1, 0) +
      u.2.2 * u.2.2 * D (0, 0, 1) (0, 0, 1) +
      u.1 * u.2.1 * (D (1, 0, 0) (0, 1, 0) + D (0, 1, 0) (1, 0, 0)) +
      u.1 * u.2.2 * (D (1, 0, 0) (0, 0, 1) + D (0, 0, 1) (1, 0, 0)) +
      u.2.1 * u.2.2 * (D (0, 1, 0) (0, 0, 1) + D (0, 0, 1) (0, 1, 0)) := fun u => by
    have hu : u = u.1 • ((1, 0, 0) : Vec3) + u.2.1 • ((0, 1, 0) : Vec3) +
        u.2.2 • ((0, 0, 1) : Vec3) := by
      ext <;> simp
    conv_lhs => rw [hu]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul]
    ring
  have hcol : ∀ u v : Vec3, dot3 (A u) (A v) = dot3 u v := hdot
  obtain ⟨h11, h22, h33, h12, h13, h23⟩ := rows_orthonormal
    (a := A (1, 0, 0)) (b := A (0, 1, 0)) (c := A (0, 0, 1))
    (by rw [hcol]; simp [dot3]) (by rw [hcol]; simp [dot3]) (by rw [hcol]; simp [dot3])
    (by rw [hcol]; simp [dot3]) (by rw [hcol]; simp [dot3]) (by rw [hcol]; simp [dot3])
  rw [hexp (A (1, 0, 0)), hexp (A (0, 1, 0)), hexp (A (0, 0, 1))]
  linear_combination D (1, 0, 0) (1, 0, 0) * h11 + D (0, 1, 0) (0, 1, 0) * h22 +
    D (0, 0, 1) (0, 0, 1) * h33 + (D (1, 0, 0) (0, 1, 0) + D (0, 1, 0) (1, 0, 0)) * h12 +
    (D (1, 0, 0) (0, 0, 1) + D (0, 0, 1) (1, 0, 0)) * h13 +
    (D (0, 1, 0) (0, 0, 1) + D (0, 0, 1) (0, 1, 0)) * h23

/-- The iterated filter preserves smoothness and does not enlarge supports. -/
private lemma filterOpList_smooth_tsupport (m : ℝ) (ls : List ℝ) {f : Vec3 → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (filterOpList m ls f) ∧ tsupport (filterOpList m ls f) ⊆ tsupport f := by
  induction ls with
  | nil => exact ⟨hf, subset_rfl⟩
  | cons l tl ih =>
    obtain ⟨hsm, hsupp⟩ := ih
    obtain ⟨hlap, hlaps⟩ := lap3_smooth_tsupport hsm
    have hstep : filterOpList m (l :: tl) f = fun x =>
        -(l ^ 2 - m ^ 2)⁻¹ * lap3 (filterOpList m tl f) x +
          (l ^ 2 / (l ^ 2 - m ^ 2)) * filterOpList m tl f x := funext fun x => by
      change (-lap3 (filterOpList m tl f) x + l ^ 2 * filterOpList m tl f x) / (l ^ 2 - m ^ 2) = _
      ring
    rw [hstep]
    refine ⟨(contDiff_const.mul hlap).add (contDiff_const.mul hsm), ?_⟩
    exact (tsupport_add _ _).trans (Set.union_subset
      ((tsupport_mul_subset_right.trans hlaps).trans hsupp) (tsupport_mul_subset_right.trans hsupp))

/-- The amputated filter preserves smoothness and does not enlarge supports. -/
private lemma ampKernel_smooth_tsupport (m : ℝ) (ls : List ℝ) {f : Vec3 → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (ampKernel m ls f) ∧ tsupport (ampKernel m ls f) ⊆ tsupport f := by
  obtain ⟨hsm, hsupp⟩ := filterOpList_smooth_tsupport m ls hf
  obtain ⟨hlap, hlaps⟩ := lap3_smooth_tsupport hsm
  have hstep : ampKernel m ls f = fun x =>
      m ^ 2 * filterOpList m ls f x + (-1) * lap3 (filterOpList m ls f) x := funext fun x => by
    rw [ampKernel]; ring
  rw [hstep]
  refine ⟨(contDiff_const.mul hsm).add (contDiff_const.mul hlap), ?_⟩
  exact (tsupport_add _ _).trans (Set.union_subset (tsupport_mul_subset_right.trans hsupp)
    ((tsupport_mul_subset_right.trans hlaps).trans hsupp))

/-- Euclidean-isometry invariance of the iterated Klein–Gordon filter kernel `ampKernel`:
composing a smooth test `b` with `z ↦ Fr z + v₀` commutes with `ampKernel m ls`. -/
theorem sec3_ampKernel_comp_isometry
    (e : Vec3) (Fr : Vec3 → Vec3) (he : normSq3 e = 1) (hFr : IsOrthoFrame e Fr)
    (v₀ : Vec3) (m : ℝ) (ls : List ℝ) (b : Vec3 → ℝ) (hb : ContDiff ℝ ∞ b) (y : Vec3) :
    ampKernel m ls (fun z => b (add3 (Fr z) v₀)) y = ampKernel m ls b (add3 (Fr y) v₀) := by
  -- the unit length of `e` is already part of `hFr`
  have _ := he
  have hlist : filterOpList m ls (fun z => b (add3 (Fr z) v₀)) =
      fun z => filterOpList m ls b (add3 (Fr z) v₀) := by
    induction ls with
    | nil => rfl
    | cons l tl ih =>
      funext x
      simp only [filterOpList, filterStepOp, ih]
      rw [(lap3_comp_isometry hFr v₀ (filterOpList_smooth_tsupport m tl hb).1).2]
  rw [ampKernel, hlist, (lap3_comp_isometry hFr v₀ (filterOpList_smooth_tsupport m ls hb).1).2]
  rfl

/-! #### Reflections in planes orthogonal to a unit axis -/

private lemma dot3_reflectAxis {e : Vec3} (he : normSq3 e = 1) (t₀ : ℝ) (y : Vec3) :
    dot3 e (reflectAxis e t₀ y) = 2 * t₀ - dot3 e y := by
  simp only [normSq3, dot3, reflectAxis, sub3, smul3] at he ⊢
  linear_combination (-2 * (e.1 * y.1 + e.2.1 * y.2.1 + e.2.2 * y.2.2 - t₀)) * he

private lemma reflectAxis_reflectAxis {e : Vec3} (he : normSq3 e = 1) (t₀ : ℝ) (y : Vec3) :
    reflectAxis e t₀ (reflectAxis e t₀ y) = y := by
  have h := dot3_reflectAxis he t₀ y
  rw [reflectAxis, h]
  simp only [reflectAxis, sub3, smul3]
  ext <;> simp only <;> ring

private lemma continuous_dot3 (e : Vec3) : Continuous (dot3 e) := by
  unfold dot3; fun_prop

private lemma contDiff_reflectAxis (e : Vec3) (t₀ : ℝ) : ContDiff ℝ ∞ (reflectAxis e t₀) := by
  unfold reflectAxis sub3 smul3 dot3; fun_prop

/-- Reflected tests are smooth, compactly supported, and supported in the reflected set. -/
private lemma reflectTest_good {e : Vec3} (he : normSq3 e = 1) (t₀ : ℝ) {f : Vec3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f) :
    ContDiff ℝ ∞ (reflectTest e t₀ f) ∧ HasCompactSupport (reflectTest e t₀ f) ∧
      ∀ y ∈ tsupport (reflectTest e t₀ f), reflectAxis e t₀ y ∈ tsupport f := by
  have hcont := (contDiff_reflectAxis e t₀).continuous
  refine ⟨hf.comp (contDiff_reflectAxis e t₀), ?_, fun y hy => ?_⟩
  · exact hfs.comp_homeomorph
      { toFun := reflectAxis e t₀, invFun := reflectAxis e t₀,
        left_inv := reflectAxis_reflectAxis he t₀, right_inv := reflectAxis_reflectAxis he t₀,
        continuous_toFun := hcont, continuous_invFun := hcont }
  · exact tsupport_comp_subset_preimage f hcont hy

/-- Reflecting a frame point flips its axial coordinate. -/
private lemma reflectAxis_frame {e : Vec3} {Fr : Vec3 → Vec3} (hFr : IsOrthoFrame e Fr)
    (t₀ s : ℝ) (v : ℝ × ℝ) : reflectAxis e t₀ (Fr (s, v)) = Fr (2 * t₀ - s, v) := by
  obtain ⟨hadd, hsmul, h1, hdot⟩ := hFr
  have hs : dot3 e (Fr (s, v)) = s := by
    rw [← h1, hdot]; simp [dot3]
  rw [reflectAxis, hs, ← h1, ← hsmul]
  have hsplit : ((2 * t₀ - s, v) : Vec3) =
      add3 (s, v) (smul3 (-1) (smul3 (2 * (s - t₀)) (1, 0, 0))) := by
    simp only [add3, smul3]
    ext <;> simp only <;> ring
  rw [hsplit, hadd, hsmul (-1)]
  simp only [sub3, add3, smul3]
  ext <;> simp only <;> ring

/-- Reversing the axis direction and the sign of the plane position gives the same reflection. -/
private lemma reflectTest_neg (e : Vec3) (t₀ : ℝ) (f : Vec3 → ℝ) :
    reflectTest (neg3 e) (-t₀) f = reflectTest e t₀ f := by
  funext y
  rw [reflectTest, reflectTest]
  congr 1
  simp only [reflectAxis, sub3, smul3, neg3, dot3]
  ext <;> simp only <;> ring

/-- Projection onto a unit axis does not increase distances. -/
private lemma abs_dot3_sub_le {e : Vec3} (he : normSq3 e = 1) (u v : Vec3) :
    |dot3 e u - dot3 e v| ≤ dist3 u v := by
  refine Real.abs_le_sqrt ?_
  simp only [normSq3, dot3, sub3] at he ⊢
  nlinarith [sq_nonneg (e.1 * (u.2.1 - v.2.1) - e.2.1 * (u.1 - v.1)),
    sq_nonneg (e.1 * (u.2.2 - v.2.2) - e.2.2 * (u.1 - v.1)),
    sq_nonneg (e.2.1 * (u.2.2 - v.2.2) - e.2.2 * (u.2.1 - v.2.1))]

/-! #### Slab observables of clipped smears -/

/-- Product of clipped lattice smears of the listed tests on one slab; each entry is a test function
together with its clip height. -/
private noncomputable def slabObs (z : ℝ) (Fr : Vec3 → Vec3) (c R : ℝ) {nx ny : ℕ}
    (L : List ((Vec3 → ℝ) × ℝ)) (m : ℕ) (τ : Fin (m + 1) → TorusSlice nx ny) : ℝ :=
  (L.map fun p => clipVal p.2 (latSmear z Fr c p.1 R m τ)).prod

/-- Product of clipped continuum smears of the listed tests. -/
private noncomputable def contObs {Ω : Type*} (φ : (Vec3 → ℝ) → Ω → ℝ)
    (L : List ((Vec3 → ℝ) × ℝ)) (w : Ω) : ℝ :=
  (L.map fun p => clipVal p.2 (φ p.1 w)).prod

/-- The listed tests are smooth and supported in the slab `a ≤ e · y ≤ b`, with nonnegative clip
heights. -/
private def SlabIns (e : Vec3) (a b : ℝ) (L : List ((Vec3 → ℝ) × ℝ)) : Prop :=
  ∀ p ∈ L, 0 ≤ p.2 ∧ ContDiff ℝ ∞ p.1 ∧ HasCompactSupport p.1 ∧
    tsupport p.1 ⊆ { y : Vec3 | a ≤ dot3 e y ∧ dot3 e y ≤ b }

/-- Reflection of every listed test in the plane `e · y = t₀`. -/
private def reflIns (e : Vec3) (t₀ : ℝ) (L : List ((Vec3 → ℝ) × ℝ)) : List ((Vec3 → ℝ) × ℝ) :=
  L.map fun p => (reflectTest e t₀ p.1, p.2)

private lemma continuous_clipVal (H : ℝ) : Continuous (clipVal H) := by
  unfold clipVal; fun_prop

private lemma clipVal_neg {H : ℝ} (hH : 0 ≤ H) (t : ℝ) : clipVal H (-t) = -clipVal H t := by
  unfold clipVal
  rcases le_total H t with h | h <;> rcases le_total (-H) t with h' | h' <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

private lemma slabIns_reflIns {e : Vec3} (he : normSq3 e = 1) {a b : ℝ} (t₀ : ℝ)
    {L : List ((Vec3 → ℝ) × ℝ)} (hL : SlabIns e a b L) :
    SlabIns e (2 * t₀ - b) (2 * t₀ - a) (reflIns e t₀ L) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨h0, hsm, hs, hsupp⟩ := hL q hq
  obtain ⟨h1, h2, h3⟩ := reflectTest_good he t₀ hsm hs
  refine ⟨h0, h1, h2, fun y hy => ?_⟩
  have h := hsupp (h3 y hy)
  simp only [Set.mem_ofPred_eq, dot3_reflectAxis he] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- A slab observable only depends on the block length and on the slices it reads. -/
private lemma slabObs_congr {z : ℝ} {Fr : Vec3 → Vec3} {c c' R : ℝ} {nx ny : ℕ}
    {L : List ((Vec3 → ℝ) × ℝ)} (hc : c = c') {m m' : ℕ} (hm : m = m')
    {τ : Fin (m + 1) → TorusSlice nx ny} {τ' : Fin (m' + 1) → TorusSlice nx ny}
    (hτ : ∀ (i : ℕ) (h : i < m + 1) (h' : i < m' + 1), τ ⟨i, h⟩ = τ' ⟨i, h'⟩) :
    slabObs z Fr c R L m τ = slabObs z Fr c' R L m' τ' := by
  subst hc hm
  exact congrArg _ (funext fun i => hτ i.1 i.2 i.2)

/-- Clip heights bound the slab observable. -/
private lemma abs_slabObs_le {e : Vec3} {a b : ℝ} (z : ℝ) (Fr : Vec3 → Vec3) (c R : ℝ) {nx ny : ℕ}
    {L : List ((Vec3 → ℝ) × ℝ)} (hL : SlabIns e a b L) (m : ℕ)
    (τ : Fin (m + 1) → TorusSlice nx ny) :
    |slabObs z Fr c R L m τ| ≤ (L.map Prod.snd).prod := by
  induction L with
  | nil => simp [slabObs]
  | cons p tl ih =>
    have hp := hL p List.mem_cons_self
    have ht := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    simp only [slabObs, List.map_cons, List.prod_cons, abs_mul] at ht ⊢
    exact mul_le_mul ((sec3_clipVal_basic 0 p.2 _).1 hp.1) ht (abs_nonneg _) hp.1

/-- A global spin flip multiplies the slab observable by one sign per smear. -/
private lemma slabObs_flip {e : Vec3} {a b : ℝ} (z : ℝ) (Fr : Vec3 → Vec3) (c R : ℝ) {nx ny : ℕ}
    {L : List ((Vec3 → ℝ) × ℝ)} (hL : SlabIns e a b L) (m : ℕ)
    (τ : Fin (m + 1) → TorusSlice nx ny) :
    slabObs z Fr c R L m (fun i => torusFlipSlice (τ i)) =
      (-1) ^ L.length * slabObs z Fr c R L m τ := by
  have hflip : ∀ g : Vec3 → ℝ, latSmear z Fr c g R m (fun i => torusFlipSlice (τ i)) =
      -latSmear z Fr c g R m τ := fun g => by
    have hs : ∀ b : Bool, spinVal (!b) = -spinVal b := fun b => by cases b <;> simp [spinVal]
    simp only [latSmear, torusFlipSlice, hs, mul_neg, Finset.sum_neg_distrib]
  induction L with
  | nil => simp [slabObs]
  | cons p tl ih =>
    have ht := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    simp only [slabObs, List.map_cons, List.prod_cons, List.length_cons] at ht ⊢
    rw [ht, hflip, clipVal_neg (hL p List.mem_cons_self).1]
    ring

/-- Smears of reflected tests on the reflected slab read the slices in reversed order. -/
private lemma slabObs_reflIns {e : Vec3} {Fr : Vec3 → Vec3} (hFr : IsOrthoFrame e Fr)
    (z c t₀ R : ℝ) {nx ny : ℕ} (L : List ((Vec3 → ℝ) × ℝ)) (m : ℕ)
    (τ : Fin (m + 1) → TorusSlice nx ny) :
    slabObs z Fr (2 * t₀ - c) R (reflIns e t₀ L) m τ = slabObs z Fr c R L m (rowChainRev τ) := by
  have hrefl : ∀ g : Vec3 → ℝ, latSmear z Fr (2 * t₀ - c) (reflectTest e t₀ g) R m τ =
      latSmear z Fr c g R m (rowChainRev τ) := fun g => by
    simp only [latSmear, reflectTest, reflectAxis_frame hFr]
    congr 1
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => Finset.sum_congr rfl fun p _ => ?_
    have hi : ((i.rev : ℕ) : ℝ) = m - i.1 := by
      rw [Fin.val_rev, Nat.cast_sub (by omega)]
      push_cast
      ring
    simp only [Fin.revPerm_apply, rowChainRev, Fin.rev_rev, hi]
    congr 4
    ring
  simp only [slabObs, reflIns, List.map_map, Function.comp_def, hrefl]

/-! #### Iterated lattice limits -/

/-- First `R → ∞`, then `j → ∞`. -/
private abbrev latF : Filter (ℕ × ℝ) := (atTop : Filter ℕ).curry (atTop : Filter ℝ)

/-- Transverse side length of the torus at scale `(j, R)`. -/
private noncomputable abbrev latN (p : ℕ × ℝ) : ℕ := Nat.floor p.2 * 2 ^ p.1

/-- `ψ` is a positive normalized ground state of the slice transfer matrix at scale `p`. -/
private def IsGround (β : ℝ → ℝ) (p : ℕ × ℝ) (ψ : TorusSlice (latN p) (latN p) → ℝ) : Prop :=
  (∀ σ, 0 < ψ σ) ∧ ψ ⬝ᵥ ψ = 1 ∧ torusNormTransfer (latN p) (latN p) (β p.2) *ᵥ ψ = ψ

private instance latF_neBot : latF.NeBot := ⟨fun h => by
  have h' : ∀ᶠ _p : ℕ × ℝ in latF, False := by rw [h]; exact eventually_bot
  obtain ⟨_, hR⟩ := (eventually_curry_iff.mp h').exists
  exact hR.exists.elim fun _ hf => hf⟩

private lemma tendsto_snd_latF : Tendsto Prod.snd latF atTop :=
  tendsto_snd.mono_left curry_le_prod

private lemma eventually_latF {P : ℕ → ℝ → Prop}
    (h : ∃ J₀ : ℕ, ∀ j ≥ J₀, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, P j R) :
    ∀ᶠ p : ℕ × ℝ in latF, P p.1 p.2 := by
  obtain ⟨J₀, hJ⟩ := h
  refine eventually_curry_iff.mpr (eventually_atTop.mpr ⟨J₀, fun j hj => ?_⟩)
  obtain ⟨R₀, -, hR⟩ := hJ j hj
  exact eventually_atTop.mpr ⟨R₀, hR⟩

/-- Two row-chain expectations agree when the chain lengths and the observables agree on all
sequences of slices. -/
private lemma rowChainExpect_congr {nx ny : ℕ} (β : ℝ) (ψ : TorusSlice nx ny → ℝ) {n n' : ℕ}
    (hn : n = n') {Φ : (Fin (n + 1) → TorusSlice nx ny) → ℝ}
    {Φ' : (Fin (n' + 1) → TorusSlice nx ny) → ℝ}
    (h : ∀ σ : ℕ → TorusSlice nx ny, Φ (fun i => σ i.1) = Φ' (fun i => σ i.1)) :
    rowChainExpect nx ny β ψ n Φ = rowChainExpect nx ny β ψ n' Φ' := by
  subst hn
  refine congrArg _ (funext fun σ => ?_)
  have hσ : σ = fun i : Fin (n + 1) => (fun k : ℕ => σ ⟨min k n, by omega⟩) i.1 :=
    funext fun i => congrArg σ (Fin.ext (by simp only; omega))
  rw [hσ]
  exact h fun k : ℕ => σ ⟨min k n, by omega⟩

/-- Regrouping a product over all insertions by slabs. -/
private lemma prod_slab_insertions {s : ℕ} (L : Fin s → List ((Vec3 → ℝ) × ℝ))
    (F : Fin s → (Vec3 → ℝ) × ℝ → ℝ) :
    ∏ p : Fin (∑ q, (L q).length), F (finSigmaFinEquiv.symm p).1
        ((L (finSigmaFinEquiv.symm p).1)[(finSigmaFinEquiv.symm p).2.1]) =
      ∏ q, ((L q).map (F q)).prod := by
  refine ((finSigmaFinEquiv (n := fun q => (L q).length)).symm.prod_comp
    fun x => F x.1 ((L x.1)[x.2.1])).trans ?_
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun q _ => Fin.prod_univ_fun_getElem (L q) (F q)

section Limits

variable {S : SourceDecaySystem} (SL : SourceSlabLimit S) {e : Vec3} {Fr : Vec3 → Vec3}

/-- Lattice-to-continuum convergence for any chain of ordered slabs of clipped smears. -/
private lemma tendsto_rowChainExpect (he : normSq3 e = 1) (hFr : IsOrthoFrame e Fr) {s : ℕ}
    (a b : Fin (s + 1) → ℝ) (hab : ∀ q, a q ≤ b q) (hba : ∀ q : Fin s, b q.castSucc ≤ a q.succ)
    (L : Fin (s + 1) → List ((Vec3 → ℝ) × ℝ)) (hL : ∀ q, SlabIns e (a q) (b q) (L q))
    (ψ : ∀ p : ℕ × ℝ, TorusSlice (latN p) (latN p) → ℝ)
    (hψ : ∀ᶠ p in latF, IsGround SL.oddSys.β p (ψ p)) (l : ℕ × ℝ → Fin s → ℕ)
    (hl : ∀ᶠ p in latF, ∀ q : Fin s, p.2 * (a q.succ - b q.castSucc) - 2 ≤ (l p q : ℝ) ∧
      (l p q : ℝ) ≤ p.2 * (a q.succ - b q.castSucc)) :
    Tendsto (fun p : ℕ × ℝ =>
      rowChainExpect (latN p) (latN p) (SL.oddSys.β p.2) (ψ p)
        ((∑ q : Fin (s + 1), Nat.floor (p.2 * (b q - a q))) + ∑ q : Fin s, l p q) fun σ =>
          ∏ q : Fin (s + 1), slabObs (SL.zR p.2) Fr ((a q + b q) / 2) p.2 (L q)
            (Nat.floor (p.2 * (b q - a q)))
            (rowChainSubClamp
              ((∑ u ∈ Finset.univ.filter (fun u : Fin (s + 1) => u.1 < q.1),
                  Nat.floor (p.2 * (b u - a u))) +
                ∑ u ∈ Finset.univ.filter (fun u : Fin s => u.1 < q.1), l p u)
              (Nat.floor (p.2 * (b q - a q))) σ))
      latF (𝓝 (∫ w : S.Ω, ∏ q : Fin (s + 1), contObs SL.φ (L q) w ∂S.P)) := by
  let idx : Fin (∑ q, (L q).length) → Fin (s + 1) := fun p => (finSigmaFinEquiv.symm p).1
  let item : Fin (∑ q, (L q).length) → (Vec3 → ℝ) × ℝ := fun p =>
    (L (finSigmaFinEquiv.symm p).1)[(finSigmaFinEquiv.symm p).2.1]
  have hitem : ∀ p, item p ∈ L (idx p) := fun p => List.getElem_mem _
  let Ψ : (Fin (∑ q, (L q).length) → ℝ) → ℝ := fun v => ∏ p, clipVal (item p).2 (v p)
  have hΨc : Continuous Ψ := continuous_finsetProd _ fun p _ =>
    (continuous_clipVal _).comp (continuous_apply p)
  have hΨb : ∃ M_Ψ, ∀ v, |Ψ v| ≤ M_Ψ := ⟨∏ p, (item p).2, fun v => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun p _ => abs_nonneg _) fun p _ =>
      (sec3_clipVal_basic 0 _ _).1 (hL _ _ (hitem p)).1⟩
  have hconv := SL.hlat_conv e Fr he hFr s a b hab hba _ idx (fun p => (item p).1)
    (fun p => (hL _ _ (hitem p)).2) Ψ hΨc hΨb
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_latF (hconv ε hε), hψ, hl] with p hp hψp hlp
  have h := hp (ψ p) hψp.1 hψp.2.1 hψp.2.2 (l p) hlp
  rw [Real.dist_eq]
  have hcont : (fun w : S.Ω => ∏ q : Fin (s + 1), contObs SL.φ (L q) w) =
      fun w => Ψ fun i => SL.φ (item i).1 w := funext fun w =>
    (prod_slab_insertions L fun _ x => clipVal x.2 (SL.φ x.1 w)).symm
  rw [hcont]
  refine lt_of_eq_of_lt (congrArg (fun x => |x - _|) (congrArg _ (funext fun σ => ?_))) h
  exact (prod_slab_insertions L fun q x => clipVal x.2 (latSmear (SL.zR p.2) Fr
    ((a q + b q) / 2) x.1 p.2 (Nat.floor (p.2 * (b q - a q))) (rowChainSubClamp _ _ σ))).symm

/-- One slab. -/
private lemma tendsto_one_slab (ψ : ∀ p : ℕ × ℝ, TorusSlice (latN p) (latN p) → ℝ)
    (he : normSq3 e = 1) (hFr : IsOrthoFrame e Fr)
    (hψ : ∀ᶠ p in latF, IsGround SL.oddSys.β p (ψ p)) {a b : ℝ} (hab : a ≤ b)
    {L : List ((Vec3 → ℝ) × ℝ)} (hL : SlabIns e a b L) :
    Tendsto (fun p : ℕ × ℝ => rowChainExpect (latN p) (latN p) (SL.oddSys.β p.2) (ψ p)
        (Nat.floor (p.2 * (b - a)))
        (slabObs (SL.zR p.2) Fr ((a + b) / 2) p.2 L (Nat.floor (p.2 * (b - a)))))
      latF (𝓝 (∫ w : S.Ω, contObs SL.φ L w ∂S.P)) := by
  have h := tendsto_rowChainExpect SL he hFr (s := 0) ![a] ![b] (by simpa using hab) (by simp)
    ![L] (by simpa using hL) ψ hψ (fun _ => ![]) (by simp)
  have hlim : (∫ w : S.Ω, ∏ q : Fin 1, contObs SL.φ (![L] q) w ∂S.P) =
      ∫ w : S.Ω, contObs SL.φ L w ∂S.P := by simp
  rw [hlim] at h
  refine h.congr fun p => rowChainExpect_congr _ _ (by simp) fun σ => ?_
  rw [Fin.prod_univ_one]
  exact slabObs_congr (by rfl) (by rfl) fun i _ h' => congrArg σ (by simp; omega)

/-- Two slabs. -/
private lemma tendsto_two_slab (ψ : ∀ p : ℕ × ℝ, TorusSlice (latN p) (latN p) → ℝ)
    (he : normSq3 e = 1) (hFr : IsOrthoFrame e Fr)
    (hψ : ∀ᶠ p in latF, IsGround SL.oddSys.β p (ψ p)) {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀)
    (h₁ : a₁ ≤ b₁) (h₀₁ : b₀ ≤ a₁) {L₀ L₁ : List ((Vec3 → ℝ) × ℝ)} (hL₀ : SlabIns e a₀ b₀ L₀)
    (hL₁ : SlabIns e a₁ b₁ L₁) (l : ℕ × ℝ → ℕ)
    (hl : ∀ᶠ p in latF, p.2 * (a₁ - b₀) - 2 ≤ (l p : ℝ) ∧ (l p : ℝ) ≤ p.2 * (a₁ - b₀)) :
    Tendsto (fun p : ℕ × ℝ => rowChainExpect (latN p) (latN p) (SL.oddSys.β p.2) (ψ p)
        (Nat.floor (p.2 * (b₀ - a₀)) + l p + Nat.floor (p.2 * (b₁ - a₁))) fun σ =>
          slabObs (SL.zR p.2) Fr ((a₀ + b₀) / 2) p.2 L₀ (Nat.floor (p.2 * (b₀ - a₀)))
            (rowChainSub 0 (Nat.floor (p.2 * (b₀ - a₀))) (by omega) σ) *
          slabObs (SL.zR p.2) Fr ((a₁ + b₁) / 2) p.2 L₁ (Nat.floor (p.2 * (b₁ - a₁)))
            (rowChainSub (Nat.floor (p.2 * (b₀ - a₀)) + l p) (Nat.floor (p.2 * (b₁ - a₁)))
              (by omega) σ))
      latF (𝓝 (∫ w : S.Ω, contObs SL.φ L₀ w * contObs SL.φ L₁ w ∂S.P)) := by
  have h := tendsto_rowChainExpect SL he hFr (s := 1) ![a₀, a₁] ![b₀, b₁]
    (by simp [Fin.forall_fin_succ, h₀, h₁]) (by simp [Fin.forall_fin_succ, h₀₁])
    ![L₀, L₁] (by simp [Fin.forall_fin_succ, hL₀, hL₁]) ψ hψ (fun p => ![l p])
    (hl.mono fun p hp => by simpa [Fin.forall_fin_succ] using hp)
  have hlim : (∫ w : S.Ω, ∏ q : Fin 2, contObs SL.φ (![L₀, L₁] q) w ∂S.P) =
      ∫ w : S.Ω, contObs SL.φ L₀ w * contObs SL.φ L₁ w ∂S.P := by simp [Fin.prod_univ_two]
  rw [hlim] at h
  refine h.congr fun p => rowChainExpect_congr _ _ ?_ fun σ => ?_
  · simp [Fin.sum_univ_succ]; omega
  rw [Fin.prod_univ_two]
  refine congrArg₂ (· * ·) (slabObs_congr (by rfl) (by rfl) fun i _ h' => congrArg σ ?_)
    (slabObs_congr (by rfl) (by rfl) fun i _ h' => congrArg σ ?_) <;>
  · simp [Finset.sum_filter, Fin.sum_univ_succ]; omega

/-- Three slabs. -/
private lemma tendsto_three_slab (ψ : ∀ p : ℕ × ℝ, TorusSlice (latN p) (latN p) → ℝ)
    (he : normSq3 e = 1) (hFr : IsOrthoFrame e Fr)
    (hψ : ∀ᶠ p in latF, IsGround SL.oddSys.β p (ψ p)) {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} (h₀ : a₀ ≤ b₀)
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₀₁ : b₀ ≤ a₁) (h₁₂ : b₁ ≤ a₂)
    {L₀ L₁ L₂ : List ((Vec3 → ℝ) × ℝ)} (hL₀ : SlabIns e a₀ b₀ L₀) (hL₁ : SlabIns e a₁ b₁ L₁)
    (hL₂ : SlabIns e a₂ b₂ L₂) (l l' : ℕ × ℝ → ℕ)
    (hl : ∀ᶠ p in latF, p.2 * (a₁ - b₀) - 2 ≤ (l p : ℝ) ∧ (l p : ℝ) ≤ p.2 * (a₁ - b₀))
    (hl' : ∀ᶠ p in latF, p.2 * (a₂ - b₁) - 2 ≤ (l' p : ℝ) ∧ (l' p : ℝ) ≤ p.2 * (a₂ - b₁)) :
    Tendsto (fun p : ℕ × ℝ => rowChainExpect (latN p) (latN p) (SL.oddSys.β p.2) (ψ p)
        (Nat.floor (p.2 * (b₀ - a₀)) + l p + Nat.floor (p.2 * (b₁ - a₁)) + l' p +
          Nat.floor (p.2 * (b₂ - a₂))) fun σ =>
          slabObs (SL.zR p.2) Fr ((a₀ + b₀) / 2) p.2 L₀ (Nat.floor (p.2 * (b₀ - a₀)))
            (rowChainSub 0 (Nat.floor (p.2 * (b₀ - a₀))) (by omega) σ) *
          slabObs (SL.zR p.2) Fr ((a₁ + b₁) / 2) p.2 L₁ (Nat.floor (p.2 * (b₁ - a₁)))
            (rowChainSub (Nat.floor (p.2 * (b₀ - a₀)) + l p) (Nat.floor (p.2 * (b₁ - a₁)))
              (by omega) σ) *
          slabObs (SL.zR p.2) Fr ((a₂ + b₂) / 2) p.2 L₂ (Nat.floor (p.2 * (b₂ - a₂)))
            (rowChainSub (Nat.floor (p.2 * (b₀ - a₀)) + l p + Nat.floor (p.2 * (b₁ - a₁)) + l' p)
              (Nat.floor (p.2 * (b₂ - a₂))) (by omega) σ))
      latF (𝓝 (∫ w : S.Ω, contObs SL.φ L₀ w * contObs SL.φ L₁ w * contObs SL.φ L₂ w ∂S.P)) := by
  have h := tendsto_rowChainExpect SL he hFr (s := 2) ![a₀, a₁, a₂] ![b₀, b₁, b₂]
    (by simp [Fin.forall_fin_succ, h₀, h₁, h₂]) (by simp [Fin.forall_fin_succ, h₀₁, h₁₂])
    ![L₀, L₁, L₂] (by simp [Fin.forall_fin_succ, hL₀, hL₁, hL₂]) ψ hψ (fun p => ![l p, l' p])
    ((hl.and hl').mono fun p hp => by simpa [Fin.forall_fin_succ] using hp)
  have hlim : (∫ w : S.Ω, ∏ q : Fin 3, contObs SL.φ (![L₀, L₁, L₂] q) w ∂S.P) =
      ∫ w : S.Ω, contObs SL.φ L₀ w * contObs SL.φ L₁ w * contObs SL.φ L₂ w ∂S.P := by
    simp [Fin.prod_univ_three]
  rw [hlim] at h
  refine h.congr fun p => rowChainExpect_congr _ _ ?_ fun σ => ?_
  · simp [Fin.sum_univ_succ]; omega
  rw [Fin.prod_univ_three]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (slabObs_congr (by rfl) (by rfl) fun i _ h' => congrArg σ ?_)
    (slabObs_congr (by rfl) (by rfl) fun i _ h' => congrArg σ ?_))
    (slabObs_congr (by rfl) (by rfl) fun i _ h' => congrArg σ ?_) <;>
  · simp [Finset.sum_filter, Fin.sum_univ_succ]; omega

/-- Four slabs. -/
private lemma tendsto_four_slab (ψ : ∀ p : ℕ × ℝ, TorusSlice (latN p) (latN p) → ℝ)
    (he : normSq3 e = 1) (hFr : IsOrthoFrame e Fr)
    (hψ : ∀ᶠ p in latF, IsGround SL.oddSys.β p (ψ p)) {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (h₀₁ : b₀ ≤ a₁) (h₁₂ : b₁ ≤ a₂)
    (h₂₃ : b₂ ≤ a₃) {L₀ L₁ L₂ L₃ : List ((Vec3 → ℝ) × ℝ)} (hL₀ : SlabIns e a₀ b₀ L₀)
    (hL₁ : SlabIns e a₁ b₁ L₁) (hL₂ : SlabIns e a₂ b₂ L₂) (hL₃ : SlabIns e a₃ b₃ L₃)
    (l l' l'' : ℕ × ℝ → ℕ)
    (hl : ∀ᶠ p in latF, p.2 * (a₁ - b₀) - 2 ≤ (l p : ℝ) ∧ (l p : ℝ) ≤ p.2 * (a₁ - b₀))
    (hl' : ∀ᶠ p in latF, p.2 * (a₂ - b₁) - 2 ≤ (l' p : ℝ) ∧ (l' p : ℝ) ≤ p.2 * (a₂ - b₁))
    (hl'' : ∀ᶠ p in latF, p.2 * (a₃ - b₂) - 2 ≤ (l'' p : ℝ) ∧ (l'' p : ℝ) ≤ p.2 * (a₃ - b₂)) :
    Tendsto (fun p : ℕ × ℝ => rowChainExpect (latN p) (latN p) (SL.oddSys.β p.2) (ψ p)
        (Nat.floor (p.2 * (b₀ - a₀)) + l p + Nat.floor (p.2 * (b₁ - a₁)) + l' p +
          Nat.floor (p.2 * (b₂ - a₂)) + l'' p + Nat.floor (p.2 * (b₃ - a₃))) fun σ =>
          slabObs (SL.zR p.2) Fr ((a₀ + b₀) / 2) p.2 L₀ (Nat.floor (p.2 * (b₀ - a₀)))
            (rowChainSub 0 (Nat.floor (p.2 * (b₀ - a₀))) (by omega) σ) *
          slabObs (SL.zR p.2) Fr ((a₁ + b₁) / 2) p.2 L₁ (Nat.floor (p.2 * (b₁ - a₁)))
            (rowChainSub (Nat.floor (p.2 * (b₀ - a₀)) + l p) (Nat.floor (p.2 * (b₁ - a₁)))
              (by omega) σ) *
          slabObs (SL.zR p.2) Fr ((a₂ + b₂) / 2) p.2 L₂ (Nat.floor (p.2 * (b₂ - a₂)))
            (rowChainSub (Nat.floor (p.2 * (b₀ - a₀)) + l p + Nat.floor (p.2 * (b₁ - a₁)) + l' p)
              (Nat.floor (p.2 * (b₂ - a₂))) (by omega) σ) *
          slabObs (SL.zR p.2) Fr ((a₃ + b₃) / 2) p.2 L₃ (Nat.floor (p.2 * (b₃ - a₃)))
            (rowChainSub (Nat.floor (p.2 * (b₀ - a₀)) + l p + Nat.floor (p.2 * (b₁ - a₁)) + l' p +
              Nat.floor (p.2 * (b₂ - a₂)) + l'' p) (Nat.floor (p.2 * (b₃ - a₃))) (by omega) σ))
      latF (𝓝 (∫ w : S.Ω, contObs SL.φ L₀ w * contObs SL.φ L₁ w * contObs SL.φ L₂ w *
        contObs SL.φ L₃ w ∂S.P)) := by
  have h := tendsto_rowChainExpect SL he hFr (s := 3) ![a₀, a₁, a₂, a₃] ![b₀, b₁, b₂, b₃]
    (by simp [Fin.forall_fin_succ, h₀, h₁, h₂, h₃])
    (by simp [Fin.forall_fin_succ, h₀₁, h₁₂, h₂₃])
    ![L₀, L₁, L₂, L₃] (by simp [Fin.forall_fin_succ, hL₀, hL₁, hL₂, hL₃]) ψ hψ
    (fun p => ![l p, l' p, l'' p])
    ((hl.and (hl'.and hl'')).mono fun p hp => by simpa [Fin.forall_fin_succ] using hp)
  have hlim : (∫ w : S.Ω, ∏ q : Fin 4, contObs SL.φ (![L₀, L₁, L₂, L₃] q) w ∂S.P) =
      ∫ w : S.Ω, contObs SL.φ L₀ w * contObs SL.φ L₁ w * contObs SL.φ L₂ w *
        contObs SL.φ L₃ w ∂S.P := by
    simp [Fin.prod_univ_four]
  rw [hlim] at h
  refine h.congr fun p => rowChainExpect_congr _ _ ?_ fun σ => ?_
  · simp [Fin.sum_univ_succ]; omega
  rw [Fin.prod_univ_four]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (slabObs_congr (by rfl) (by rfl) fun i _ h' => congrArg σ ?_)
    (slabObs_congr (by rfl) (by rfl) fun i _ h' => congrArg σ ?_))
    (slabObs_congr (by rfl) (by rfl) fun i _ h' => congrArg σ ?_))
    (slabObs_congr (by rfl) (by rfl) fun i _ h' => congrArg σ ?_) <;>
  · simp [Finset.sum_filter, Fin.sum_univ_succ]; omega

/-- Continuum correlation of a slab observable with its reflection in the plane `e · y = t₀`. -/
private noncomputable def reflCorr (e : Vec3) (t₀ : ℝ) (L : List ((Vec3 → ℝ) × ℝ)) : ℝ :=
  ∫ w : S.Ω, contObs SL.φ L w * contObs SL.φ (reflIns e t₀ L) w ∂S.P

/-- Reflection to the right of a slab. -/
private lemma tendsto_reflectedLeft (ψ : ∀ p : ℕ × ℝ, TorusSlice (latN p) (latN p) → ℝ)
    (he : normSq3 e = 1) (hFr : IsOrthoFrame e Fr)
    (hψ : ∀ᶠ p in latF, IsGround SL.oddSys.β p (ψ p)) {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    {L : List ((Vec3 → ℝ) × ℝ)} (hL : SlabIns e a b L) (k : ℕ × ℝ → ℕ)
    (hk : ∀ᶠ p in latF, p.2 * (2 * d) - 2 ≤ (k p : ℝ) ∧ (k p : ℝ) ≤ p.2 * (2 * d)) :
    Tendsto (fun p : ℕ × ℝ => rowChainReflectedLeft (latN p) (latN p) (SL.oddSys.β p.2) (ψ p)
        (Nat.floor (p.2 * (b - a))) (k p)
        (slabObs (SL.zR p.2) Fr ((a + b) / 2) p.2 L (Nat.floor (p.2 * (b - a)))))
      latF (𝓝 (reflCorr SL e (b + d) L)) := by
  have h := tendsto_two_slab SL ψ he hFr hψ (a₀ := a) (b₀ := b) (a₁ := 2 * (b + d) - b)
    (b₁ := 2 * (b + d) - a) hab (by linarith) (by linarith) hL (slabIns_reflIns he (b + d) hL) k
    (hk.mono fun p hp => by
      rwa [show 2 * (b + d) - b - b = 2 * d by ring])
  refine h.congr fun p => ?_
  have hm : Nat.floor (p.2 * (2 * (b + d) - a - (2 * (b + d) - b))) = Nat.floor (p.2 * (b - a)) :=
    congrArg Nat.floor (by ring)
  refine rowChainExpect_congr _ _ (by rw [hm]) fun σ => congrArg₂ (· * ·) rfl ?_
  rw [← slabObs_reflIns hFr _ _ (b + d)]
  exact slabObs_congr (by ring) hm fun i _ _ => rfl

/-- Reflection to the left of a slab. -/
private lemma tendsto_reflectedRight (ψ : ∀ p : ℕ × ℝ, TorusSlice (latN p) (latN p) → ℝ)
    (he : normSq3 e = 1) (hFr : IsOrthoFrame e Fr)
    (hψ : ∀ᶠ p in latF, IsGround SL.oddSys.β p (ψ p)) {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    {L : List ((Vec3 → ℝ) × ℝ)} (hL : SlabIns e a b L) (k : ℕ × ℝ → ℕ)
    (hk : ∀ᶠ p in latF, p.2 * (2 * d) - 2 ≤ (k p : ℝ) ∧ (k p : ℝ) ≤ p.2 * (2 * d)) :
    Tendsto (fun p : ℕ × ℝ => rowChainReflectedRight (latN p) (latN p) (SL.oddSys.β p.2) (ψ p)
        (Nat.floor (p.2 * (b - a))) (k p)
        (slabObs (SL.zR p.2) Fr ((a + b) / 2) p.2 L (Nat.floor (p.2 * (b - a)))))
      latF (𝓝 (reflCorr SL e (a - d) L)) := by
  have h := tendsto_two_slab SL ψ he hFr hψ (a₀ := 2 * (a - d) - b) (b₀ := 2 * (a - d) - a)
    (a₁ := a) (b₁ := b) (by linarith) hab (by linarith) (slabIns_reflIns he (a - d) hL) hL k
    (hk.mono fun p hp => by
      rwa [show a - (2 * (a - d) - a) = 2 * d by ring])
  rw [reflCorr]
  simp only [mul_comm (contObs SL.φ L _)]
  refine h.congr fun p => ?_
  have hm : Nat.floor (p.2 * (2 * (a - d) - a - (2 * (a - d) - b))) = Nat.floor (p.2 * (b - a)) :=
    congrArg Nat.floor (by ring)
  refine rowChainExpect_congr _ _ (by rw [hm]) fun σ => congrArg₂ (· * ·) ?_ ?_
  · rw [← slabObs_reflIns hFr _ _ (a - d)]
    exact slabObs_congr (by ring) hm fun i _ _ => rfl
  · exact slabObs_congr (by rfl) (by rfl) fun i _ _ => congrArg σ (by simp only [hm])

end Limits

/-- Whole-row gaps `⌊R d⌋` and doubled gaps `2 ⌊R d⌋` satisfy the rounding constraints. -/
private lemma eventually_floor_gap {d : ℝ} (hd : 0 ≤ d) :
    (∀ᶠ p in latF, p.2 * d - 2 ≤ ((Nat.floor (p.2 * d) : ℕ) : ℝ) ∧
      ((Nat.floor (p.2 * d) : ℕ) : ℝ) ≤ p.2 * d) ∧
    ∀ᶠ p in latF, p.2 * (2 * d) - 2 ≤ ((2 * Nat.floor (p.2 * d) : ℕ) : ℝ) ∧
      ((2 * Nat.floor (p.2 * d) : ℕ) : ℝ) ≤ p.2 * (2 * d) := by
  have hp0 := tendsto_snd_latF.eventually_ge_atTop 0
  refine ⟨hp0.mono fun p hp => ?_, hp0.mono fun p hp => ?_⟩
  · have h := Nat.lt_floor_add_one (p.2 * d)
    exact ⟨by linarith, Nat.floor_le (mul_nonneg hp hd)⟩
  · have h := Nat.lt_floor_add_one (p.2 * d)
    have h' := Nat.floor_le (mul_nonneg hp hd)
    push_cast
    constructor <;> linarith

private lemma eventually_zero_gap :
    ∀ᶠ p : ℕ × ℝ in latF, p.2 * (2 * 0) - 2 ≤ ((0 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ p.2 * (2 * 0) :=
  Eventually.of_forall fun p => by simp

/-- The lattice propagation factor over `⌊R d⌋` rows converges to the continuum factor. -/
private lemma tendsto_gap_factor (γ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun p : ℕ × ℝ =>
        Real.exp (-2 * γ * (((Nat.floor (p.2 * d) : ℕ) : ℝ) / ((Nat.floor p.2 : ℕ) : ℝ))))
      latF (𝓝 (Real.exp (-2 * γ * d))) := by
  have h : Tendsto (fun x : ℝ => ((Nat.floor (x * d) : ℕ) : ℝ) / ((Nat.floor x : ℕ) : ℝ)) atTop
      (𝓝 d) := by
    have h1 := (tendsto_nat_floor_mul_div_atTop hd).div (tendsto_nat_floor_div_atTop (R := ℝ))
      one_ne_zero
    rw [div_one] at h1
    refine h1.congr' ((eventually_gt_atTop 0).mono fun x hx => ?_)
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hx.ne', mul_comm d]
  exact ((Real.continuous_exp.tendsto _).comp (h.const_mul (-2 * γ))).comp tendsto_snd_latF

/-- Below the one-particle threshold every nonvacuum torus energy is at least `γ`, eventually. -/
private lemma eventually_gap {S : SourceDecaySystem} (SL : SourceSlabLimit S) {γ : ℝ} (h0 : 0 < γ)
    (hm : γ < S.m) :
    ∀ᶠ p : ℕ × ℝ in latF, (1 ≤ Nat.floor p.2 ∧ 1 ≤ latN p) ∧
      ∃ i₀ : TorusSpecIdx (latN p) (latN p) (SL.oddSys.β p.2), torusSpecParity i₀ = .even ∧
        torusSpecEnergy (Nat.floor p.2) (latN p) (latN p) (SL.oddSys.β p.2) i₀ = 0 ∧
        ∀ i, i ≠ i₀ →
          γ ≤ torusSpecEnergy (Nat.floor p.2) (latN p) (latN p) (SL.oddSys.β p.2) i := by
  filter_upwards [eventually_latF (SL.oddSys.hspec_gap γ h0 (by rwa [SL.hodd_m])),
    tendsto_snd_latF.eventually_ge_atTop 1] with p hp h1
  have hR : 1 ≤ Nat.floor p.2 := Nat.le_floor (by simpa using h1)
  exact ⟨⟨hR, Nat.mul_pos hR (by positivity)⟩, hp⟩

section Slabs

variable {S : SourceDecaySystem} (SL : SourceSlabLimit S) {e : Vec3} {γ : ℝ}

/-- Continuum two-slab bounds for clipped smears separated by a gap `d`. -/
private lemma two_slab_bounds (h0 : 0 < γ) (hm : γ < S.m) (he : normSq3 e = 1)
    {a₀ b₀ a₁ b₁ d : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) (hd : 0 ≤ d) (hd₁ : a₁ - b₀ = d)
    {L₀ L₁ : List ((Vec3 → ℝ) × ℝ)} (hL₀ : SlabIns e a₀ b₀ L₀) (hL₁ : SlabIns e a₁ b₁ L₁) :
    |∫ w : S.Ω, contObs SL.φ L₀ w * contObs SL.φ L₁ w ∂S.P| ≤
        Real.sqrt (reflCorr SL e (b₀ + d) L₀) * Real.sqrt (reflCorr SL e (a₁ - 0) L₁) ∧
    |∫ w : S.Ω, contObs SL.φ L₀ w * contObs SL.φ L₁ w ∂S.P| ≤
        Real.sqrt (reflCorr SL e (b₀ + 0) L₀) * Real.sqrt (reflCorr SL e (a₁ - d) L₁) ∧
    (Even L₀.length → Even L₁.length →
      |(∫ w : S.Ω, contObs SL.φ L₀ w * contObs SL.φ L₁ w ∂S.P) -
          (∫ w : S.Ω, contObs SL.φ L₀ w ∂S.P) * ∫ w : S.Ω, contObs SL.φ L₁ w ∂S.P| ≤
        Real.sqrt (reflCorr SL e (b₀ + 0) L₀) * Real.sqrt (reflCorr SL e (a₁ - 0) L₁) *
          Real.exp (-2 * γ * d)) := by
  obtain ⟨Fr, hFr⟩ := sec3_exists_orthoFrame e he
  obtain ⟨ψ, hψ⟩ := Filter.skolem.mp ((eventually_gap SL h0 hm).mono fun p hp =>
    sec3_torus_row_chain_markov_slab_bounds (latN p) (latN p) (Nat.floor p.2) hp.1.2 hp.1.2 hp.1.1
      (SL.oddSys.β p.2) γ (SL.oddSys.hβ_pos _) h0 hp.2.choose hp.2.choose_spec.1
      hp.2.choose_spec.2.1 hp.2.choose_spec.2.2)
  have hG : ∀ᶠ p in latF, IsGround SL.oddSys.β p (ψ p) :=
    hψ.mono fun p hp => ⟨hp.1, hp.2.2.1, hp.2.2.2.1⟩
  have hT := tendsto_two_slab SL ψ he hFr hG h₀ h₁ (by linarith) hL₀ hL₁
    (fun p => Nat.floor (p.2 * d)) (by rw [hd₁]; exact (eventually_floor_gap hd).1)
  have hU := tendsto_reflectedLeft SL ψ he hFr hG h₀ hd hL₀ _ (eventually_floor_gap hd).2
  have hV := tendsto_reflectedRight SL ψ he hFr hG h₁ hd hL₁ _ (eventually_floor_gap hd).2
  have hU0 := tendsto_reflectedLeft SL ψ he hFr hG h₀ le_rfl hL₀ _ eventually_zero_gap
  have hV0 := tendsto_reflectedRight SL ψ he hFr hG h₁ le_rfl hL₁ _ eventually_zero_gap
  refine ⟨le_of_tendsto_of_tendsto hT.abs (hU.sqrt.mul hV0.sqrt) (hψ.mono fun p hp => ?_),
    le_of_tendsto_of_tendsto hT.abs (hU0.sqrt.mul hV.sqrt) (hψ.mono fun p hp => ?_),
    fun hev₀ hev₁ => le_of_tendsto_of_tendsto
      (hT.sub ((tendsto_one_slab SL ψ he hFr hG h₀ hL₀).mul
        (tendsto_one_slab SL ψ he hFr hG h₁ hL₁))).abs
      ((hU0.sqrt.mul hV0.sqrt).mul (tendsto_gap_factor γ hd)) (hψ.mono fun p hp => ?_)⟩
  · obtain ⟨-, -, -, -, -, h, -⟩ := hp
    exact (h _ _ _ _ _).1
  · obtain ⟨-, -, -, -, -, h, -⟩ := hp
    exact (h _ _ _ _ _).2
  · obtain ⟨-, -, -, -, -, -, h, -⟩ := hp
    exact h _ _ _ _ _ (fun τ => by rw [slabObs_flip _ _ _ _ hL₀, hev₀.neg_one_pow, one_mul])
      (fun τ => by rw [slabObs_flip _ _ _ _ hL₁, hev₁.neg_one_pow, one_mul])

/-- Continuum three-slab bounds for clipped smears separated by gaps `d₁` and `d₂`. -/
private lemma three_slab_bounds (h0 : 0 < γ) (hm : γ < S.m) (he : normSq3 e = 1)
    {a₀ b₀ a₁ b₁ a₂ b₂ d₁ d₂ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (hd₁ : 0 ≤ d₁)
    (hd₂ : 0 ≤ d₂) (hg₁ : a₁ - b₀ = d₁) (hg₂ : a₂ - b₁ = d₂) {L₀ L₁ L₂ : List ((Vec3 → ℝ) × ℝ)}
    (hL₀ : SlabIns e a₀ b₀ L₀) (hL₁ : SlabIns e a₁ b₁ L₁) (hL₂ : SlabIns e a₂ b₂ L₂) :
    |∫ w : S.Ω, contObs SL.φ L₀ w * contObs SL.φ L₁ w * contObs SL.φ L₂ w ∂S.P| ≤
        (L₁.map Prod.snd).prod * Real.sqrt (reflCorr SL e (b₀ + d₁) L₀) *
          Real.sqrt (reflCorr SL e (a₂ - d₂) L₂) ∧
    (Odd L₀.length → Odd L₁.length → Even L₂.length →
      |(∫ w : S.Ω, contObs SL.φ L₀ w * contObs SL.φ L₁ w * contObs SL.φ L₂ w ∂S.P) -
          (∫ w : S.Ω, contObs SL.φ L₀ w * contObs SL.φ L₁ w ∂S.P) *
            ∫ w : S.Ω, contObs SL.φ L₂ w ∂S.P| ≤
        (L₁.map Prod.snd).prod * Real.sqrt (reflCorr SL e (b₀ + d₁) L₀) *
          Real.sqrt (reflCorr SL e (a₂ - 0) L₂) * Real.exp (-2 * γ * d₂)) ∧
    (Even L₀.length → Odd L₁.length → Odd L₂.length →
      |(∫ w : S.Ω, contObs SL.φ L₀ w * contObs SL.φ L₁ w * contObs SL.φ L₂ w ∂S.P) -
          (∫ w : S.Ω, contObs SL.φ L₀ w ∂S.P) *
            ∫ w : S.Ω, contObs SL.φ L₁ w * contObs SL.φ L₂ w ∂S.P| ≤
        (L₁.map Prod.snd).prod * Real.sqrt (reflCorr SL e (b₀ + 0) L₀) *
          Real.sqrt (reflCorr SL e (a₂ - d₂) L₂) * Real.exp (-2 * γ * d₁)) := by
  obtain ⟨Fr, hFr⟩ := sec3_exists_orthoFrame e he
  obtain ⟨ψ, hψ⟩ := Filter.skolem.mp ((eventually_gap SL h0 hm).mono fun p hp =>
    sec3_torus_row_chain_markov_slab_bounds (latN p) (latN p) (Nat.floor p.2) hp.1.2 hp.1.2 hp.1.1
      (SL.oddSys.β p.2) γ (SL.oddSys.hβ_pos _) h0 hp.2.choose hp.2.choose_spec.1
      hp.2.choose_spec.2.1 hp.2.choose_spec.2.2)
  have hG : ∀ᶠ p in latF, IsGround SL.oddSys.β p (ψ p) :=
    hψ.mono fun p hp => ⟨hp.1, hp.2.2.1, hp.2.2.2.1⟩
  have hl₁ : ∀ᶠ p in latF, p.2 * (a₁ - b₀) - 2 ≤ ((Nat.floor (p.2 * d₁) : ℕ) : ℝ) ∧
      ((Nat.floor (p.2 * d₁) : ℕ) : ℝ) ≤ p.2 * (a₁ - b₀) := by
    rw [hg₁]; exact (eventually_floor_gap hd₁).1
  have hl₂ : ∀ᶠ p in latF, p.2 * (a₂ - b₁) - 2 ≤ ((Nat.floor (p.2 * d₂) : ℕ) : ℝ) ∧
      ((Nat.floor (p.2 * d₂) : ℕ) : ℝ) ≤ p.2 * (a₂ - b₁) := by
    rw [hg₂]; exact (eventually_floor_gap hd₂).1
  have hT := tendsto_three_slab SL ψ he hFr hG h₀ h₁ h₂ (by linarith) (by linarith) hL₀ hL₁ hL₂
    _ _ hl₁ hl₂
  have hU := tendsto_reflectedLeft SL ψ he hFr hG h₀ hd₁ hL₀ _ (eventually_floor_gap hd₁).2
  have hV := tendsto_reflectedRight SL ψ he hFr hG h₂ hd₂ hL₂ _ (eventually_floor_gap hd₂).2
  have hU0 := tendsto_reflectedLeft SL ψ he hFr hG h₀ le_rfl hL₀ _ eventually_zero_gap
  have hV0 := tendsto_reflectedRight SL ψ he hFr hG h₂ le_rfl hL₂ _ eventually_zero_gap
  have hM : 0 ≤ (L₁.map Prod.snd).prod := (abs_nonneg _).trans
    (abs_slabObs_le (nx := 0) (ny := 0) 0 Fr 0 0 hL₁ 0 fun _ _ => true)
  have hbd := fun (p : ℕ × ℝ) => abs_slabObs_le (nx := latN p) (ny := latN p) (SL.zR p.2) Fr
    ((a₁ + b₁) / 2) p.2 hL₁ (Nat.floor (p.2 * (b₁ - a₁)))
  refine ⟨le_of_tendsto_of_tendsto hT.abs ((hU.sqrt.const_mul _).mul hV.sqrt)
      (hψ.mono fun p hp => ?_),
    fun ho₀ ho₁ hev₂ => le_of_tendsto_of_tendsto
      (hT.sub ((tendsto_two_slab SL ψ he hFr hG h₀ h₁ (by linarith) hL₀ hL₁ _ hl₁).mul
        (tendsto_one_slab SL ψ he hFr hG h₂ hL₂))).abs
      (((hU.sqrt.const_mul _).mul hV0.sqrt).mul (tendsto_gap_factor γ hd₂))
      (hψ.mono fun p hp => ?_),
    fun hev₀ ho₁ ho₂ => le_of_tendsto_of_tendsto
      (hT.sub ((tendsto_one_slab SL ψ he hFr hG h₀ hL₀).mul
        (tendsto_two_slab SL ψ he hFr hG h₁ h₂ (by linarith) hL₁ hL₂ _ hl₂))).abs
      (((hU0.sqrt.const_mul _).mul hV.sqrt).mul (tendsto_gap_factor γ hd₁))
      (hψ.mono fun p hp => ?_)⟩
  · obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hp
    exact h _ _ _ _ _ _ _ _ _ hM (hbd p)
  · obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hp
    exact h _ _ _ _ _ _ _ _ _ hM (hbd p)
      (fun τ => by rw [slabObs_flip _ _ _ _ hL₀, ho₀.neg_one_pow, neg_one_mul])
      (fun τ => by rw [slabObs_flip _ _ _ _ hL₁, ho₁.neg_one_pow, neg_one_mul])
      (fun τ => by rw [slabObs_flip _ _ _ _ hL₂, hev₂.neg_one_pow, one_mul])
  · obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := hp
    exact h _ _ _ _ _ _ _ _ _ hM (hbd p)
      (fun τ => by rw [slabObs_flip _ _ _ _ hL₀, hev₀.neg_one_pow, one_mul])
      (fun τ => by rw [slabObs_flip _ _ _ _ hL₁, ho₁.neg_one_pow, neg_one_mul])
      (fun τ => by rw [slabObs_flip _ _ _ _ hL₂, ho₂.neg_one_pow, neg_one_mul])

/-- Continuum four-slab bound for clipped smears separated by gaps `d₁`, `d₂`, and `d₃`. -/
private lemma four_slab_bound (h0 : 0 < γ) (hm : γ < S.m) (he : normSq3 e = 1)
    {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ d₁ d₂ d₃ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (h₃ : a₃ ≤ b₃) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hd₃ : 0 ≤ d₃) (hg₁ : a₁ - b₀ = d₁)
    (hg₂ : a₂ - b₁ = d₂) (hg₃ : a₃ - b₂ = d₃) {L₀ L₁ L₂ L₃ : List ((Vec3 → ℝ) × ℝ)}
    (hL₀ : SlabIns e a₀ b₀ L₀) (hL₁ : SlabIns e a₁ b₁ L₁) (hL₂ : SlabIns e a₂ b₂ L₂)
    (hL₃ : SlabIns e a₃ b₃ L₃) (ho₀ : Odd L₀.length) (ho₁ : Odd L₁.length) (ho₂ : Odd L₂.length)
    (ho₃ : Odd L₃.length) :
    |(∫ w : S.Ω, contObs SL.φ L₀ w * contObs SL.φ L₁ w * contObs SL.φ L₂ w *
          contObs SL.φ L₃ w ∂S.P) -
        (∫ w : S.Ω, contObs SL.φ L₀ w * contObs SL.φ L₁ w ∂S.P) *
          ∫ w : S.Ω, contObs SL.φ L₂ w * contObs SL.φ L₃ w ∂S.P| ≤
      (L₁.map Prod.snd).prod * (L₂.map Prod.snd).prod *
        Real.sqrt (reflCorr SL e (b₀ + d₁) L₀) * Real.sqrt (reflCorr SL e (a₃ - d₃) L₃) *
        Real.exp (-2 * γ * d₂) := by
  obtain ⟨Fr, hFr⟩ := sec3_exists_orthoFrame e he
  obtain ⟨ψ, hψ⟩ := Filter.skolem.mp ((eventually_gap SL h0 hm).mono fun p hp =>
    sec3_torus_row_chain_markov_slab_bounds (latN p) (latN p) (Nat.floor p.2) hp.1.2 hp.1.2 hp.1.1
      (SL.oddSys.β p.2) γ (SL.oddSys.hβ_pos _) h0 hp.2.choose hp.2.choose_spec.1
      hp.2.choose_spec.2.1 hp.2.choose_spec.2.2)
  have hG : ∀ᶠ p in latF, IsGround SL.oddSys.β p (ψ p) :=
    hψ.mono fun p hp => ⟨hp.1, hp.2.2.1, hp.2.2.2.1⟩
  have hl : ∀ {x d : ℝ}, 0 ≤ d → x = d →
      ∀ᶠ p in latF, p.2 * x - 2 ≤ ((Nat.floor (p.2 * d) : ℕ) : ℝ) ∧
        ((Nat.floor (p.2 * d) : ℕ) : ℝ) ≤ p.2 * x := fun hd hx => by
    rw [hx]; exact (eventually_floor_gap hd).1
  have hM : ∀ {a b : ℝ} {L : List ((Vec3 → ℝ) × ℝ)}, SlabIns e a b L →
      0 ≤ (L.map Prod.snd).prod := fun hL => (abs_nonneg _).trans
    (abs_slabObs_le (nx := 0) (ny := 0) 0 Fr 0 0 hL 0 fun _ _ => true)
  have hT := tendsto_four_slab SL ψ he hFr hG h₀ h₁ h₂ h₃ (by linarith) (by linarith) (by linarith)
    hL₀ hL₁ hL₂ hL₃ _ _ _ (hl hd₁ hg₁) (hl hd₂ hg₂) (hl hd₃ hg₃)
  have hU := tendsto_reflectedLeft SL ψ he hFr hG h₀ hd₁ hL₀ _ (eventually_floor_gap hd₁).2
  have hV := tendsto_reflectedRight SL ψ he hFr hG h₃ hd₃ hL₃ _ (eventually_floor_gap hd₃).2
  refine le_of_tendsto_of_tendsto
    (hT.sub ((tendsto_two_slab SL ψ he hFr hG h₀ h₁ (by linarith) hL₀ hL₁ _ (hl hd₁ hg₁)).mul
      (tendsto_two_slab SL ψ he hFr hG h₂ h₃ (by linarith) hL₂ hL₃ _ (hl hd₃ hg₃)))).abs
    (((hU.sqrt.const_mul _).mul hV.sqrt).mul (tendsto_gap_factor γ hd₂)) (hψ.mono fun p hp => ?_)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h⟩ := hp
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ (hM hL₁) (hM hL₂) (fun τ => abs_slabObs_le _ _ _ _ hL₁ _ τ)
    (fun τ => abs_slabObs_le _ _ _ _ hL₂ _ τ)
    (fun τ => by rw [slabObs_flip _ _ _ _ hL₀, ho₀.neg_one_pow, neg_one_mul])
    (fun τ => by rw [slabObs_flip _ _ _ _ hL₁, ho₁.neg_one_pow, neg_one_mul])
    (fun τ => by rw [slabObs_flip _ _ _ _ hL₂, ho₂.neg_one_pow, neg_one_mul])
    (fun τ => by rw [slabObs_flip _ _ _ _ hL₃, ho₃.neg_one_pow, neg_one_mul])

end Slabs

/-! #### Moments of the filtered sources and of their reflections -/

section Sources

variable {S : SourceDecaySystem} (SL : SourceSlabLimit S)

/-- The fully filtered test function of the `i`-th source centred at `x₀`. -/
private noncomputable def srcTest (k : ℕ) (i : Fin 4) (x₀ : Vec3) : Vec3 → ℝ :=
  ampKernel S.m S.oddMasses.toList (SL.test k i x₀)

private lemma srcTest_good (k : ℕ) (i : Fin 4) (x₀ : Vec3) :
    ContDiff ℝ ∞ (srcTest SL k i x₀) ∧ HasCompactSupport (srcTest SL k i x₀) ∧
      tsupport (srcTest SL k i x₀) ⊆ { y : Vec3 | dist3 y x₀ < 2 } := by
  obtain ⟨hsm, hsupp⟩ := ampKernel_smooth_tsupport S.m S.oddMasses.toList (SL.htest_sm k i x₀)
  obtain ⟨hc, ht⟩ := SL.htest_supp k i x₀
  exact ⟨hsm, IsCompact.of_isClosed_subset hc (isClosed_tsupport _) hsupp, hsupp.trans ht⟩

/-- Moment bounds shared by the filtered sources and their reflections. -/
private def HasMoments (k : ℕ) (g : Vec3 → ℝ) : Prop :=
  AEStronglyMeasurable (SL.φ g) S.P ∧ ∀ q : ℕ, 1 ≤ q →
    Integrable (fun w => |SL.φ g w| ^ (2 * q)) S.P ∧
      ∫ w : S.Ω, |SL.φ g w| ^ (2 * q) ∂S.P ≤ (S.C₀ k * Real.sqrt (2 * (q : ℝ))) ^ (2 * q)

/-- Uniform bound for a product of `2 n` sources. -/
private noncomputable def momC (S : SourceDecaySystem) (k n : ℕ) : ℝ :=
  2 * (n : ℝ) * (S.C₀ k * Real.sqrt (2 * (n : ℝ))) ^ (2 * n)

private lemma momC_nonneg (k n : ℕ) : 0 ≤ momC S k n :=
  mul_nonneg (by positivity) (Even.pow_nonneg (even_two_mul n) _)

private lemma hasMoments_srcTest (k : ℕ) (i : Fin 4) (x₀ : Vec3) : HasMoments SL k (srcTest SL k i x₀) := by
  have h : SL.φ (srcTest SL k i x₀) = S.a k (fun _ => x₀) i := (SL.ha_eq k (fun _ => x₀) i).symm
  rw [HasMoments, h]
  exact ⟨S.ha_meas k _ i, fun q hq => ⟨S.ha_int k _ i q hq, S.ha_mom k _ i q hq⟩⟩

private lemma hasMoments_reflectTest {e : Vec3} (he : normSq3 e = 1) (t₀ : ℝ) {k : ℕ} {i : Fin 4} {x₀ : Vec3} :
    HasMoments SL k (reflectTest e t₀ (srcTest SL k i x₀)) := by
  obtain ⟨hsm, hs, -⟩ := srcTest_good SL k i x₀
  obtain ⟨hrsm, hrs, -⟩ := reflectTest_good he t₀ hsm hs
  obtain ⟨hmeas, hmom⟩ := hasMoments_srcTest SL k i x₀
  have hrmeas := SL.hφ_meas _ hrsm hrs
  have hlaw := SL.hrefl_law e he t₀ _ hsm hs
  refine ⟨hrmeas, fun q hq => ?_⟩
  have hpow : ∀ ν : Measure ℝ, AEStronglyMeasurable (fun t : ℝ => |t| ^ (2 * q)) ν := fun ν =>
    (by fun_prop : Continuous fun t : ℝ => |t| ^ (2 * q)).aestronglyMeasurable
  obtain ⟨hint, hle⟩ := hmom q hq
  constructor
  · have h := (integrable_map_measure (hpow _) hmeas.aemeasurable).mpr hint
    rw [← hlaw] at h
    exact (integrable_map_measure (hpow _) hrmeas.aemeasurable).mp h
  · have h1 := integral_map hmeas.aemeasurable (hpow (S.P.map (SL.φ (srcTest SL k i x₀))))
    have h2 := integral_map hrmeas.aemeasurable
      (hpow (S.P.map (SL.φ (reflectTest e t₀ (srcTest SL k i x₀)))))
    rw [hlaw, h1] at h2
    exact h2 ▸ hle

/-- A product of `N` nonnegative numbers is at most the sum of their `N`-th powers. -/
private lemma list_prod_le_sum_pow {l : List ℝ} (hl : ∀ x ∈ l, 0 ≤ x) (hne : l ≠ []) :
    l.prod ≤ (l.map (· ^ l.length)).sum := by
  obtain ⟨M, hM, hmax⟩ := l.toFinset.exists_max_image id (List.toFinset_nonempty_iff l |>.mpr hne)
  have hM' : M ∈ l := List.mem_toFinset.mp hM
  have hpow : ∀ l' : List ℝ, (∀ x ∈ l', 0 ≤ x ∧ x ≤ M) → l'.prod ≤ M ^ l'.length := by
    intro l'
    induction l' with
    | nil => simp
    | cons x tl ih =>
      intro h
      have hx := h x List.mem_cons_self
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact mul_le_mul hx.2 (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
        (List.prod_nonneg fun y hy => (h y (List.mem_cons_of_mem _ hy)).1) (hx.1.trans hx.2)
  refine (hpow l fun x hx => ⟨hl x hx, hmax x (List.mem_toFinset.mpr hx)⟩).trans ?_
  refine List.single_le_sum (fun y hy => ?_) _ (List.mem_map_of_mem (f := (· ^ l.length)) hM')
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact pow_nonneg (hl x hx) _

/-- Clipping at a nonnegative height does not increase the absolute value. -/
private lemma abs_clipVal_le_self {H : ℝ} (hH : 0 ≤ H) (t : ℝ) : |clipVal H t| ≤ |t| := by
  unfold clipVal
  rcases abs_cases t with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1, abs_le] <;> constructor <;>
    rcases max_cases (-H) (min H t) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases min_cases H t with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith

/-- Clipped products of `2 n` sources are bounded uniformly in the clip heights. -/
private lemma abs_integral_contObs_le {k n : ℕ} (hn : 1 ≤ n) {L : List ((Vec3 → ℝ) × ℝ)}
    (hlen : L.length = 2 * n) (h0 : ∀ p ∈ L, 0 ≤ p.2) (hm : ∀ p ∈ L, HasMoments SL k p.1) :
    |∫ w : S.Ω, contObs SL.φ L w ∂S.P| ≤ momC S k n := by
  have habs : ∀ (L' : List ((Vec3 → ℝ) × ℝ)) (w : S.Ω), (∀ p ∈ L', 0 ≤ p.2) →
      |contObs SL.φ L' w| ≤ (L'.map fun p => |SL.φ p.1 w|).prod := by
    intro L' w
    induction L' with
    | nil => simp [contObs]
    | cons p tl ih =>
      intro h
      have ht := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
      simp only [contObs, List.map_cons, List.prod_cons, abs_mul] at ht ⊢
      exact mul_le_mul (abs_clipVal_le_self (h p List.mem_cons_self) _) ht (abs_nonneg _)
        (abs_nonneg _)
  have hsum : ∀ L' : List ((Vec3 → ℝ) × ℝ), (∀ p ∈ L', HasMoments SL k p.1) →
      Integrable (fun w => (L'.map fun p => |SL.φ p.1 w| ^ (2 * n)).sum) S.P ∧
        ∫ w : S.Ω, (L'.map fun p => |SL.φ p.1 w| ^ (2 * n)).sum ∂S.P ≤
          (L'.length : ℝ) * (S.C₀ k * Real.sqrt (2 * (n : ℝ))) ^ (2 * n) := by
    intro L'
    induction L' with
    | nil => simp
    | cons p tl ih =>
      intro h
      obtain ⟨hi, hle⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
      obtain ⟨hpi, hple⟩ := (h p List.mem_cons_self).2 n hn
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      refine ⟨hpi.add hi, ?_⟩
      rw [integral_add hpi hi]
      push_cast
      linarith
  obtain ⟨hint, hle⟩ := hsum L hm
  have hne : L ≠ [] := fun h => by rw [h, List.length_nil] at hlen; omega
  have hnorm : ‖∫ w : S.Ω, contObs SL.φ L w ∂S.P‖ ≤
      ∫ w : S.Ω, (L.map fun p => |SL.φ p.1 w| ^ (2 * n)).sum ∂S.P := by
    refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun w => ?_)
    refine (habs L w h0).trans ?_
    have h := list_prod_le_sum_pow (l := L.map fun p => |SL.φ p.1 w|)
      (fun x hx => by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
      (by simpa using hne)
    rw [List.map_map, List.length_map, hlen] at h
    exact h
  refine hnorm.trans (hle.trans_eq ?_)
  rw [hlen]
  unfold momC
  push_cast
  ring

/-- Unclipped two-source correlations are bounded uniformly. -/
private lemma abs_integral_mul_le {k : ℕ} {f g : Vec3 → ℝ} (hf : HasMoments SL k f)
    (hg : HasMoments SL k g) : |∫ w : S.Ω, SL.φ f w * SL.φ g w ∂S.P| ≤ momC S k 1 := by
  obtain ⟨hfi, hfle⟩ := hf.2 1 le_rfl
  obtain ⟨hgi, hgle⟩ := hg.2 1 le_rfl
  have h : ‖∫ w : S.Ω, SL.φ f w * SL.φ g w ∂S.P‖ ≤
      ∫ w : S.Ω, (|SL.φ f w| ^ (2 * 1) + |SL.φ g w| ^ (2 * 1)) ∂S.P := by
    refine norm_integral_le_of_norm_le (hfi.add hgi) (Eventually.of_forall fun w => ?_)
    simp only [Real.norm_eq_abs, abs_mul, mul_one]
    nlinarith [sq_nonneg (|SL.φ f w| - |SL.φ g w|), sq_nonneg (|SL.φ f w|),
      sq_nonneg (|SL.φ g w|)]
  rw [integral_add hfi hgi] at h
  refine h.trans ((add_le_add hfle hgle).trans_eq ?_)
  unfold momC
  push_cast
  ring

/-- Reflected correlations of `n` clipped sources are bounded uniformly in the reflection plane and
the clip heights. -/
private lemma abs_reflCorr_le {e : Vec3} (he : normSq3 e = 1) (t₀ : ℝ) {k n : ℕ} (hn : 1 ≤ n)
    {L : List ((Vec3 → ℝ) × ℝ)} (hlen : L.length = n)
    (hL : ∀ p ∈ L, 0 ≤ p.2 ∧ ∃ i x₀, p.1 = srcTest SL k i x₀) :
    |reflCorr SL e t₀ L| ≤ momC S k n := by
  have happ : ∀ w, contObs SL.φ L w * contObs SL.φ (reflIns e t₀ L) w =
      contObs SL.φ (L ++ reflIns e t₀ L) w := fun w => by
    rw [contObs, contObs, contObs, List.map_append, List.prod_append]
  rw [reflCorr, funext happ]
  refine abs_integral_contObs_le SL hn (by simp [reflIns, hlen, two_mul]) (fun p hp => ?_)
    fun p hp => ?_
  · rcases List.mem_append.mp hp with hp | hp
    · exact (hL p hp).1
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (hL q hq).1
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨i, x₀, hx⟩ := (hL p hp).2
      rw [hx]
      exact hasMoments_srcTest SL k i x₀
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨i, x₀, hx⟩ := (hL q hq).2
      simp only [hx]
      exact hasMoments_reflectTest SL he t₀

/-! #### Exponential decay of one reflected source -/

/-- Composition with an affine orthogonal frame preserves compact support. -/
private lemma hasCompactSupport_comp_frame {e : Vec3} {Fr : Vec3 → Vec3} (hFr : IsOrthoFrame e Fr)
    (v₀ : Vec3) {f : Vec3 → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport fun z => f (add3 (Fr z) v₀) := by
  obtain ⟨hadd, hsmul, -, hdot⟩ := hFr
  let A : Vec3 →ₗ[ℝ] Vec3 :=
    { toFun := Fr, map_add' := fun u v => hadd u v, map_smul' := fun c u => hsmul c u }
  have hinj : Function.Injective A := fun u v huv => by
    have huv' : Fr u = Fr v := huv
    have h1 : dot3 u u = dot3 u v := by rw [← hdot, ← hdot u v, huv']
    have h2 : dot3 v v = dot3 u v := by rw [← hdot, ← hdot u v, huv']
    simp only [dot3] at h1 h2
    have h3 : (u.1 - v.1) ^ 2 + (u.2.1 - v.2.1) ^ 2 + (u.2.2 - v.2.2) ^ 2 = 0 := by
      linear_combination h1 + h2
    have e1 := sq_nonneg (u.1 - v.1)
    have e2 := sq_nonneg (u.2.1 - v.2.1)
    have e3 := sq_nonneg (u.2.2 - v.2.2)
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      refine sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ?_) <;> linarith
  exact hf.comp_isClosedEmbedding ((Homeomorph.addRight v₀).isClosedEmbedding.comp
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)))

/-- One filtered source and its reflection at distance `d` to the left of the slab of radius two
around its centre: the odd shells below `M` are filtered out, leaving decay `exp (-2 M d)`. -/
private lemma source_decay_right {e : Vec3} (he : normSq3 e = 1) (k : ℕ) (i : Fin 4) (x₀ : Vec3)
    {d : ℝ} (hd : 0 ≤ d) :
    ∫ w : S.Ω, SL.φ (srcTest SL k i x₀) w *
        SL.φ (reflectTest e (dot3 e x₀ - 2 - d) (srcTest SL k i x₀)) w ∂S.P ≤
      Real.exp (-2 * S.M * d) * momC S k 1 := by
  obtain ⟨Fr, hFr⟩ := sec3_exists_orthoFrame e he
  set c : ℝ := dot3 e x₀ - 2 with hc
  let g₀ : Vec3 → ℝ := fun z => SL.test k i x₀ (add3 (Fr z) (smul3 c e))
  have hg₀ : ContDiff ℝ ∞ g₀ := (lap3_comp_isometry hFr _ (SL.htest_sm k i x₀)).1
  have hg₀s : HasCompactSupport g₀ := hasCompactSupport_comp_frame hFr _ (SL.htest_supp k i x₀).1
  have haxis : ∀ y : Vec3, dot3 e (add3 (Fr y) (smul3 c e)) = y.1 + c := fun y => by
    have h1 : dot3 e (Fr y) = y.1 := by
      have h := hFr.2.2.2 (1, 0, 0) y
      rw [hFr.2.2.1] at h
      rw [h]; simp [dot3]
    simp only [normSq3, dot3, add3, smul3] at he h1 ⊢
    linear_combination h1 + c * he
  have hg₀p : tsupport g₀ ⊆ { y : Vec3 | 0 < y.1 } := fun y hy => by
    have hcont : Continuous fun z : Vec3 => add3 (Fr z) (smul3 c e) := by
      let A : Vec3 →ₗ[ℝ] Vec3 :=
        { toFun := Fr, map_add' := fun u v => hFr.1 u v, map_smul' := fun c u => hFr.2.1 c u }
      exact A.continuous_of_finiteDimensional.add continuous_const
    have h1 : dist3 (add3 (Fr y) (smul3 c e)) x₀ < 2 :=
      (SL.htest_supp k i x₀).2 (tsupport_comp_subset_preimage (SL.test k i x₀) hcont hy)
    have h2 := (abs_le.mp (abs_dot3_sub_le he (add3 (Fr y) (smul3 c e)) x₀)).1
    rw [haxis] at h2
    change 0 < y.1
    linarith
  obtain ⟨hgsm, hgsupp⟩ := ampKernel_smooth_tsupport S.m S.oddMasses.toList hg₀
  obtain ⟨μ, hμ, hint, hrep⟩ := SL.hspec_single e Fr he hFr
    (ampKernel S.m S.oddMasses.toList g₀) hgsm
    (IsCompact.of_isClosed_subset hg₀s (isClosed_tsupport _) hgsupp) (hgsupp.trans hg₀p)
  have hframe : ∀ y, srcTest SL k i x₀ (add3 (Fr y) (smul3 c e)) =
      ampKernel S.m S.oddMasses.toList g₀ y := fun y =>
    (sec3_ampKernel_comp_isometry e Fr he hFr _ _ _ _ (SL.htest_sm k i x₀) y).symm
  obtain ⟨oddM, hoddM, hgap⟩ := sec3_single_field_spectral_gap_from_odd_discrete S.m S.M S.hm_pos
    (by linarith [S.hM_lower, S.hm_pos]) SL.oddSys.oddSpec SL.oddSys.oddMult
    (fun lam h => by rw [← SL.hodd_m]; exact SL.oddSys.hodd_lower_gap lam h)
    (prop_oddspectrum_odd_discrete SL.oddSys SL.oddRow S.M (by rw [SL.hodd_m]; exact S.hM_upper))
  obtain rfl : oddM = S.oddMasses := Finset.ext fun l =>
    (hoddM l).trans (SL.hoddMasses_eq l).symm
  have hdecay := hgap g₀ hg₀ hg₀s μ hμ hint d hd
  rw [← hrep (c - d) d hd (srcTest SL k i x₀) fun y => by rw [sub_add_cancel, hframe]] at hdecay
  have hzero := hrep c 0 le_rfl (srcTest SL k i x₀) fun y => by rw [add_zero, hframe]
  simp only [mul_zero, zero_mul, Real.exp_zero, one_mul] at hzero
  rw [← hzero] at hdecay
  refine hdecay.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  exact (le_abs_self _).trans (abs_integral_mul_le SL (hasMoments_srcTest SL k i x₀)
    (hasMoments_reflectTest SL he c))

/-- The mirror image of `source_decay_right`: reflection to the right of the source. -/
private lemma source_decay_left {e : Vec3} (he : normSq3 e = 1) (k : ℕ) (i : Fin 4) (x₀ : Vec3)
    {d : ℝ} (hd : 0 ≤ d) :
    ∫ w : S.Ω, SL.φ (srcTest SL k i x₀) w *
        SL.φ (reflectTest e (dot3 e x₀ + 2 + d) (srcTest SL k i x₀)) w ∂S.P ≤
      Real.exp (-2 * S.M * d) * momC S k 1 := by
  have he' : normSq3 (neg3 e) = 1 := by
    simp only [normSq3, dot3, neg3] at he ⊢
    linarith
  have h := source_decay_right SL he' k i x₀ hd
  have ht : dot3 (neg3 e) x₀ - 2 - d = -(dot3 e x₀ + 2 + d) := by
    simp only [dot3, neg3]; ring
  rwa [ht, reflectTest_neg] at h

end Sources

/-! #### Removal of the endpoint clips and assembly of the cut patterns -/

section Assembly

variable {S : SourceDecaySystem} (SL : SourceSlabLimit S)

/-- The end factor `U H` of a slab bound at clip height `H` is asymptotically at most
`√A · exp (-M d)`. -/
private def EndBound (U : ℝ → ℝ) (A M d : ℝ) : Prop :=
  (∀ H, 0 ≤ U H) ∧ ∃ (U' : ℝ → ℝ) (u : ℝ), (∀ᶠ H in atTop, U H ≤ U' H) ∧
    Tendsto U' atTop (𝓝 u) ∧ u ≤ Real.sqrt A * Real.exp (-M * d)

/-- Removal of the clip height from a slab bound with two end factors. -/
private lemma abs_le_of_endBounds {Q U V : ℝ → ℝ} {q A A' B M d d' Λ ε : ℝ}
    (hQ : Tendsto Q atTop (𝓝 q)) (hU : EndBound U A M d) (hV : EndBound V A' M d') (hΛ : 0 ≤ Λ)
    (hε : 0 ≤ ε) (hAB : Real.sqrt A * Real.sqrt A' ≤ B)
    (hineq : ∀ᶠ H in atTop, |Q H| ≤ Λ * U H * V H * ε) :
    |q| ≤ B * Λ * (Real.exp (-M * (d + d')) * ε) := by
  obtain ⟨hU0, U', u, hUU, hU', hu⟩ := hU
  obtain ⟨hV0, V', v, hVV, hV', hv⟩ := hV
  have hu0 : 0 ≤ u := ge_of_tendsto hU' (hUU.mono fun H h => (hU0 H).trans h)
  have hv0 : 0 ≤ v := ge_of_tendsto hV' (hVV.mono fun H h => (hV0 H).trans h)
  have hlim : |q| ≤ Λ * u * v * ε :=
    le_of_tendsto_of_tendsto hQ.abs (((hU'.const_mul Λ).mul hV').mul_const ε) (by
      filter_upwards [hineq, hUU, hVV] with H h h1 h2
      have h3 := hU0 H
      have h4 := hV0 H
      have h5 : 0 ≤ Λ * U' H := mul_nonneg hΛ (h3.trans h1)
      exact h.trans (by gcongr))
  have hexp : Real.exp (-M * (d + d')) = Real.exp (-M * d) * Real.exp (-M * d') := by
    rw [← Real.exp_add]; congr 1; ring
  calc |q| ≤ Λ * u * v * ε := hlim
    _ ≤ Λ * (Real.sqrt A * Real.exp (-M * d)) * (Real.sqrt A' * Real.exp (-M * d')) * ε := by
        gcongr
    _ = (Real.sqrt A * Real.sqrt A') * (Λ * (Real.exp (-M * (d + d')) * ε)) := by rw [hexp]; ring
    _ ≤ B * (Λ * (Real.exp (-M * (d + d')) * ε)) := by gcongr
    _ = B * Λ * (Real.exp (-M * (d + d')) * ε) := by ring

/-- Reflected correlations of several sources give an end factor without decay. -/
private lemma endBound_multi {e : Vec3} (he : normSq3 e = 1) (t₀ : ℝ) {k n : ℕ} (hn : 1 ≤ n)
    (L : ℝ → List ((Vec3 → ℝ) × ℝ)) (hlen : ∀ H, (L H).length = n)
    (hL : ∀ H, 0 ≤ H → ∀ p ∈ L H, 0 ≤ p.2 ∧ ∃ i x₀, p.1 = srcTest SL k i x₀) :
    EndBound (fun H => Real.sqrt (reflCorr SL e t₀ (L H))) (momC S k n) S.M 0 := by
  refine ⟨fun H => Real.sqrt_nonneg _, fun _ => Real.sqrt (momC S k n), _, ?_,
    tendsto_const_nhds, by simp⟩
  filter_upwards [eventually_ge_atTop 0] with H hH
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans (abs_reflCorr_le SL he t₀ hn (hlen H) (hL H hH)))

/-- Clip removal for the reflected correlation of one source. -/
private lemma endBound_single {e : Vec3} (he : normSq3 e = 1) (t₀ : ℝ) {k : ℕ} {i : Fin 4} {x₀ : Vec3} {d : ℝ}
    (hdec : ∫ w : S.Ω, SL.φ (srcTest SL k i x₀) w * SL.φ (reflectTest e t₀ (srcTest SL k i x₀)) w ∂S.P ≤
      Real.exp (-2 * S.M * d) * momC S k 1) :
    EndBound (fun H => Real.sqrt (reflCorr SL e t₀ [(srcTest SL k i x₀, H)])) (momC S k 1) S.M d := by
  obtain ⟨hm, hi⟩ := hasMoments_srcTest SL k i x₀
  obtain ⟨hm', hi'⟩ := hasMoments_reflectTest SL he t₀ (k := k) (i := i) (x₀ := x₀)
  have h4 := (hi 2 (by norm_num)).1
  have h4' := (hi' 2 (by norm_num)).1
  have hlim := (sec3_all_four_clip_removal_L4 S.P _ _ _ _ _ _ _ _ hm hm' hm hm' h4 h4' h4 h4'
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) fun _ => le_rfl).2.1
  refine ⟨fun H => Real.sqrt_nonneg _, _, _, Eventually.of_forall fun H => le_rfl,
    (hlim.congr fun H => ?_).sqrt, ?_⟩
  · simp [reflCorr, contObs, reflIns]
  · refine (Real.sqrt_le_sqrt hdec).trans_eq ?_
    have hexp : Real.exp (-2 * S.M * d) = Real.exp (-S.M * d) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le, mul_comm]

/-- Clip heights: an interior insertion keeps the height `D`, every other one is clipped at `H`. -/
private noncomputable def clipHt (D : ℝ) (c : Bool) (H : ℝ) : ℝ := if c then D else H

/-- An interior insertion is clipped at `D`, every other one is not clipped. -/
private noncomputable def intClip (D : ℝ) (c : Bool) (t : ℝ) : ℝ := if c then oddClip D t else t

/-- Removal of the auxiliary clip height from the four-point and pair expectations. -/
private lemma tendsto_clipHt {k : ℕ} {D : ℝ} (hD : 0 ≤ D) (f₀ f₁ f₂ f₃ : Vec3 → ℝ)
    (h₀ : HasMoments SL k f₀) (h₁ : HasMoments SL k f₁) (h₂ : HasMoments SL k f₂)
    (h₃ : HasMoments SL k f₃) (c₁ c₂ : Bool) :
    Tendsto (fun H : ℝ => ∫ w : S.Ω, clipVal H (SL.φ f₀ w) * clipVal (clipHt D c₁ H) (SL.φ f₁ w) *
        clipVal (clipHt D c₂ H) (SL.φ f₂ w) * clipVal H (SL.φ f₃ w) ∂S.P) atTop
      (𝓝 (∫ w : S.Ω, SL.φ f₀ w * intClip D c₁ (SL.φ f₁ w) * intClip D c₂ (SL.φ f₂ w) *
        SL.φ f₃ w ∂S.P)) ∧
    Tendsto (fun H : ℝ => ∫ w : S.Ω, clipVal H (SL.φ f₀ w) *
        clipVal (clipHt D c₁ H) (SL.φ f₁ w) ∂S.P) atTop
      (𝓝 (∫ w : S.Ω, SL.φ f₀ w * intClip D c₁ (SL.φ f₁ w) ∂S.P)) ∧
    Tendsto (fun H : ℝ => ∫ w : S.Ω, clipVal (clipHt D c₂ H) (SL.φ f₂ w) *
        clipVal H (SL.φ f₃ w) ∂S.P) atTop
      (𝓝 (∫ w : S.Ω, intClip D c₂ (SL.φ f₂ w) * SL.φ f₃ w ∂S.P)) := by
  have hint : ∀ {f : Vec3 → ℝ}, HasMoments SL k f → Integrable (fun w => |SL.φ f w| ^ 4) S.P :=
    fun h => (h.2 2 (by norm_num)).1
  have hcont : ∀ c : Bool, Continuous (intClip D c) := fun c => by
    cases c
    · exact continuous_id
    · exact continuous_clipVal D
  have hle : ∀ (c : Bool) (t : ℝ), |intClip D c t| ≤ |t| := fun c t => by
    cases c
    · exact le_rfl
    · exact abs_clipVal_le_self hD t
  have hcomp : ∀ (c : Bool) {H : ℝ}, D ≤ H → ∀ t,
      clipVal H (intClip D c t) = clipVal (clipHt D c H) t := fun c H hH t => by
    cases c
    · rfl
    · exact (sec3_clipVal_basic D H t).2.1 hD hH
  obtain ⟨h4, h01, h23⟩ := sec3_all_four_clip_removal_L4 S.P (SL.φ f₀) (SL.φ f₁) (SL.φ f₂) (SL.φ f₃)
    (SL.φ f₀) (fun w => intClip D c₁ (SL.φ f₁ w)) (fun w => intClip D c₂ (SL.φ f₂ w)) (SL.φ f₃)
    h₀.1 ((hcont c₁).comp_aestronglyMeasurable h₁.1) ((hcont c₂).comp_aestronglyMeasurable h₂.1)
    h₃.1 (hint h₀) (hint h₁) (hint h₂) (hint h₃) (fun _ => le_rfl) (fun _ => hle _ _)
    (fun _ => hle _ _) fun _ => le_rfl
  refine ⟨h4.congr' ?_, h01.congr' ?_, h23.congr' ?_⟩ <;>
    filter_upwards [eventually_ge_atTop D] with H hH <;>
    simp only [hcomp _ hH]

/-- One source test fits into every slab containing its radius-two slab. -/
private lemma slabIns_cons_src {e : Vec3} (he : normSq3 e = 1) {k : ℕ} {i : Fin 4} {x₀ : Vec3}
    {lo hi h : ℝ} (hlo : lo ≤ dot3 e x₀ - 2) (hhi : dot3 e x₀ + 2 ≤ hi) (hh : 0 ≤ h)
    {L : List ((Vec3 → ℝ) × ℝ)} (hL : SlabIns e lo hi L) :
    SlabIns e lo hi ((srcTest SL k i x₀, h) :: L) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · obtain ⟨hsm, hs, ht⟩ := srcTest_good SL k i x₀
    refine ⟨hh, hsm, hs, fun y hy => ?_⟩
    have h1 : dist3 y x₀ < 2 := ht hy
    have h2 := abs_le.mp (abs_dot3_sub_le he y x₀)
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  · exact hL p hp

private lemma slabIns_nil (e : Vec3) (lo hi : ℝ) : SlabIns e lo hi [] := fun p hp => by
  simp at hp

/-- The common constant of the slab bounds: sums of the one-, two-, and three-source constants. -/
private noncomputable def slabC (S : SourceDecaySystem) (k : ℕ) : ℝ :=
  momC S k 1 + momC S k 2 + momC S k 3

private lemma sqrt_momC_mul_le {k i j : ℕ} (hi : momC S k i ≤ slabC S k)
    (hj : momC S k j ≤ slabC S k) :
    Real.sqrt (momC S k i) * Real.sqrt (momC S k j) ≤ slabC S k := by
  have h0 : 0 ≤ slabC S k := (momC_nonneg k i).trans hi
  calc Real.sqrt (momC S k i) * Real.sqrt (momC S k j)
      ≤ Real.sqrt (slabC S k) * Real.sqrt (slabC S k) := by gcongr
    _ = slabC S k := Real.mul_self_sqrt h0

private lemma momC_le_slabC (k : ℕ) :
    momC S k 1 ≤ slabC S k ∧ momC S k 2 ≤ slabC S k ∧ momC S k 3 ≤ slabC S k := by
  have h1 := momC_nonneg (S := S) k 1
  have h2 := momC_nonneg (S := S) k 2
  have h3 := momC_nonneg (S := S) k 3
  unfold slabC
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Covariance decay of two sources at distance more than four. -/
private lemma pair_decay {k : ℕ} {e : Vec3} (he : normSq3 e = 1) {i₀ i₁ : Fin 4} {y₀ y₁ : Vec3}
    (h : 4 < dot3 e y₁ - dot3 e y₀) :
    |∫ w : S.Ω, SL.φ (srcTest SL k i₀ y₀) w * SL.φ (srcTest SL k i₁ y₁) w ∂S.P| ≤
      momC S k 1 * Real.exp (-S.M * (dot3 e y₁ - dot3 e y₀ - 4)) := by
  have hγ : 0 < S.m / 2 := by linarith [S.hm_pos]
  have hγm : S.m / 2 < S.m := by linarith [S.hm_pos]
  set d := dot3 e y₁ - dot3 e y₀ - 4 with hd
  have hd0 : 0 ≤ d := by linarith
  have hmom := hasMoments_srcTest SL k
  have hQ := (tendsto_clipHt SL le_rfl _ _ _ _ (hmom i₀ y₀) (hmom i₁ y₁) (hmom i₀ y₀) (hmom i₁ y₁) false
    false).2.1
  have key := abs_le_of_endBounds (Λ := 1) (ε := 1) hQ
    (endBound_single SL he _ (source_decay_left SL he k i₀ y₀ hd0))
    (endBound_multi SL he (dot3 e y₁ - 2 - 0) le_rfl (fun H => [(srcTest SL k i₁ y₁, H)])
      (fun _ => rfl) (fun H hH p hp => by
        obtain rfl := List.mem_singleton.mp hp
        exact ⟨hH, _, _, rfl⟩)) zero_le_one zero_le_one
    (Real.mul_self_sqrt (momC_nonneg k 1)).le ?_
  · simpa [intClip] using key
  · filter_upwards [eventually_ge_atTop 0] with H hH
    have hb := (two_slab_bounds SL hγ hγm he (a₀ := dot3 e y₀ - 2) (b₀ := dot3 e y₀ + 2)
      (a₁ := dot3 e y₁ - 2) (b₁ := dot3 e y₁ + 2) (d := d) (by linarith) (by linarith) hd0
      (by rw [hd]; ring)
      (slabIns_cons_src SL he (k := k) (i := i₀) (h := H) le_rfl le_rfl hH (slabIns_nil _ _ _))
      (slabIns_cons_src SL he (k := k) (i := i₁) (h := H) le_rfl le_rfl hH (slabIns_nil _ _ _))).1
    simpa [contObs, clipHt] using hb

private lemma src_heights {k : ℕ} {H : ℝ} (hH : 0 ≤ H) (Y : List (Fin 4 × Vec3)) :
    ∀ p ∈ Y.map (fun q => (srcTest SL k q.1 q.2, H)), 0 ≤ p.2 ∧ ∃ i x₀, p.1 = srcTest SL k i x₀ :=
  fun p hp => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨hH, q.1, q.2, rfl⟩

private lemma interiorClip_eq {Ω : Type*} (D g₁ g₂ g₃ : ℝ) (a : Fin 4 → Ω → ℝ) :
    interiorClip D g₁ g₂ g₃ a 0 = a 0 ∧
    interiorClip D g₁ g₂ g₃ a 1 =
      (fun w => intClip D (decide (4 < g₁ ∧ (4 < g₂ ∨ 4 < g₃))) (a 1 w)) ∧
    interiorClip D g₁ g₂ g₃ a 2 =
      (fun w => intClip D (decide ((4 < g₁ ∨ 4 < g₂) ∧ 4 < g₃)) (a 2 w)) ∧
    interiorClip D g₁ g₂ g₃ a 3 = a 3 := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · by_cases h : 4 < g₁ ∧ (4 < g₂ ∨ 4 < g₃) <;> simp only [interiorClip, intClip, h] <;> simp
  · by_cases h : (4 < g₁ ∨ 4 < g₂) ∧ 4 < g₃ <;> simp only [interiorClip, intClip, h] <;> simp

/-- The three cut patterns without a middle cut. -/
private lemma no_middle_cut_bound {k : ℕ} {e : Vec3} (he : normSq3 e = 1) {D : ℝ} (hD : 0 ≤ D)
    (idx : Fin 4 → Fin 4) (y : Fin 4 → Vec3) {g₁ g₂ g₃ : ℝ} (hg₁ : dot3 e (y 1) - dot3 e (y 0) = g₁)
    (hg₂ : dot3 e (y 2) - dot3 e (y 1) = g₂) (hg₃ : dot3 e (y 3) - dot3 e (y 2) = g₃)
    (h₁0 : 0 ≤ g₁) (h₂0 : 0 ≤ g₂) (h₃0 : 0 ≤ g₃) (h₂ : g₂ ≤ 4) (hcut : 4 < g₁ ∨ 4 < g₃) :
    let b := interiorClip D g₁ g₂ g₃ fun i => SL.φ (srcTest SL k (idx i) (y i))
    |∫ w : S.Ω, b 0 w * b 1 w * b 2 w * b 3 w ∂S.P| ≤
      slabC S k * D ^ interiorCount g₁ g₂ g₃ *
        Real.exp (-S.M * (activeCut g₁ + activeCut g₃)) := by
  intro b
  obtain ⟨hb0, hb1, hb2, hb3⟩ := interiorClip_eq D g₁ g₂ g₃ fun i => SL.φ (srcTest SL k (idx i) (y i))
  simp only [b, hb0, hb1, hb2, hb3]
  have hγ : 0 < S.m / 2 := by linarith [S.hm_pos]
  have hγm : S.m / 2 < S.m := by linarith [S.hm_pos]
  have hmom := fun i => hasMoments_srcTest SL k (idx i) (y i)
  have h2n : ¬ 4 < g₂ := not_lt.mpr h₂
  obtain ⟨hC1, -, hC3⟩ := momC_le_slabC (S := S) k
  have hcons := fun {i : Fin 4} {lo hi h : ℝ} (hlo : lo ≤ dot3 e (y i) - 2)
    (hhi : dot3 e (y i) + 2 ≤ hi) (hh : 0 ≤ h) {L : List ((Vec3 → ℝ) × ℝ)}
    (hL : SlabIns e lo hi L) => slabIns_cons_src SL he (k := k) (i := idx i) hlo hhi hh hL
  by_cases h1 : 4 < g₁
  · by_cases h3 : 4 < g₃
    · -- both outer cuts
      have key := abs_le_of_endBounds (Λ := D * D) (ε := 1)
        (tendsto_clipHt SL hD _ _ _ _ (hmom 0) (hmom 1) (hmom 2) (hmom 3) true true).1
        (endBound_single SL he _ (source_decay_left SL he k (idx 0) (y 0) (d := g₁ - 4) (by linarith)))
        (endBound_single SL he _ (source_decay_right SL he k (idx 3) (y 3) (d := g₃ - 4) (by linarith)))
        (mul_nonneg hD hD) zero_le_one (sqrt_momC_mul_le hC1 hC1) (by
          filter_upwards [eventually_ge_atTop 0] with H hH
          have hb := (three_slab_bounds SL hγ hγm he (a₀ := dot3 e (y 0) - 2)
            (b₀ := dot3 e (y 0) + 2) (a₁ := dot3 e (y 1) - 2) (b₁ := dot3 e (y 2) + 2)
            (a₂ := dot3 e (y 3) - 2) (b₂ := dot3 e (y 3) + 2) (d₁ := g₁ - 4) (d₂ := g₃ - 4)
            (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) (hcons (i := 0) (h := H) le_rfl le_rfl hH (slabIns_nil _ _ _))
            (hcons (i := 1) (h := D) le_rfl (by linarith) hD
              (hcons (i := 2) (h := D) (by linarith) le_rfl hD (slabIns_nil _ _ _)))
            (hcons (i := 3) (h := H) le_rfl le_rfl hH (slabIns_nil _ _ _))).1
          simpa [contObs, clipHt, mul_assoc] using hb)
      have hcnt : interiorCount g₁ g₂ g₃ = 2 := by simp [interiorCount, h1, h3]
      rw [hcnt, activeCut, activeCut, ite_eq_left h1, ite_eq_left h3]
      simp only [h1, h3, or_true, true_or, and_self, decide_true]
      exact key.trans_eq (by ring)
    · -- left cut only
      have key := abs_le_of_endBounds (Λ := 1) (ε := 1)
        (tendsto_clipHt SL hD _ _ _ _ (hmom 0) (hmom 1) (hmom 2) (hmom 3) false false).1
        (endBound_single SL he _ (source_decay_left SL he k (idx 0) (y 0) (d := g₁ - 4) (by linarith)))
        (endBound_multi SL he (dot3 e (y 1) - 2 - 0) (by norm_num) _ (fun _ => by simp)
          fun H hH => src_heights SL (k := k) hH [(idx 1, y 1), (idx 2, y 2), (idx 3, y 3)])
        zero_le_one zero_le_one (sqrt_momC_mul_le hC1 hC3) (by
          filter_upwards [eventually_ge_atTop 0] with H hH
          have hb := (two_slab_bounds SL hγ hγm he (a₀ := dot3 e (y 0) - 2)
            (b₀ := dot3 e (y 0) + 2) (a₁ := dot3 e (y 1) - 2) (b₁ := dot3 e (y 3) + 2)
            (d := g₁ - 4) (by linarith) (by linarith) (by linarith) (by linarith)
            (hcons (i := 0) (h := H) le_rfl le_rfl hH (slabIns_nil _ _ _))
            (hcons (i := 1) (h := H) le_rfl (by linarith) hH
              (hcons (i := 2) (h := H) (by linarith) (by linarith) hH
                (hcons (i := 3) (h := H) (by linarith) le_rfl hH (slabIns_nil _ _ _))))).1
          simpa [contObs, clipHt, mul_assoc] using hb)
      have hcnt : interiorCount g₁ g₂ g₃ = 0 := by simp [interiorCount, h2n, h3]
      rw [hcnt, activeCut, activeCut, ite_eq_left h1, ite_eq_right h3]
      simp only [h2n, h3, or_false, and_false, decide_false]
      exact key.trans_eq (by ring)
  · -- right cut only
    have h3 : 4 < g₃ := hcut.resolve_left h1
    have key := abs_le_of_endBounds (Λ := 1) (ε := 1)
      (tendsto_clipHt SL hD _ _ _ _ (hmom 0) (hmom 1) (hmom 2) (hmom 3) false false).1
      (endBound_multi SL he (dot3 e (y 2) + 2 + 0) (by norm_num) _ (fun _ => by simp)
        fun H hH => src_heights SL (k := k) hH [(idx 0, y 0), (idx 1, y 1), (idx 2, y 2)])
      (endBound_single SL he _ (source_decay_right SL he k (idx 3) (y 3) (d := g₃ - 4) (by linarith)))
      zero_le_one zero_le_one (sqrt_momC_mul_le hC3 hC1) (by
        filter_upwards [eventually_ge_atTop 0] with H hH
        have hb := (two_slab_bounds SL hγ hγm he (a₀ := dot3 e (y 0) - 2)
          (b₀ := dot3 e (y 2) + 2) (a₁ := dot3 e (y 3) - 2) (b₁ := dot3 e (y 3) + 2)
          (d := g₃ - 4) (by linarith) (by linarith) (by linarith) (by linarith)
          (hcons (i := 0) (h := H) le_rfl (by linarith) hH
            (hcons (i := 1) (h := H) (by linarith) (by linarith) hH
              (hcons (i := 2) (h := H) (by linarith) le_rfl hH (slabIns_nil _ _ _))))
          (hcons (i := 3) (h := H) le_rfl le_rfl hH (slabIns_nil _ _ _))).2.1
        simpa [contObs, clipHt, mul_assoc] using hb)
    have hcnt : interiorCount g₁ g₂ g₃ = 0 := by simp [interiorCount, h2n, h1]
    rw [hcnt, activeCut, activeCut, ite_eq_right h1, ite_eq_left h3]
    simp only [h1, h2n, or_false, false_and, decide_false]
    exact key.trans_eq (by ring)

/-- The four cut patterns with a middle cut. -/
private lemma middle_cut_bound {k : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγm : γ < S.m) {e : Vec3}
    (he : normSq3 e = 1) {D : ℝ} (hD : 0 ≤ D) (idx : Fin 4 → Fin 4) (y : Fin 4 → Vec3) {g₁ g₂ g₃ : ℝ}
    (hg₁ : dot3 e (y 1) - dot3 e (y 0) = g₁) (hg₂ : dot3 e (y 2) - dot3 e (y 1) = g₂)
    (hg₃ : dot3 e (y 3) - dot3 e (y 2) = g₃) (h₁0 : 0 ≤ g₁) (h₃0 : 0 ≤ g₃) (h2 : 4 < g₂) :
    let b := interiorClip D g₁ g₂ g₃ fun i => SL.φ (srcTest SL k (idx i) (y i))
    |(∫ w : S.Ω, b 0 w * b 1 w * b 2 w * b 3 w ∂S.P) -
        (∫ w : S.Ω, b 0 w * b 1 w ∂S.P) * ∫ w : S.Ω, b 2 w * b 3 w ∂S.P| ≤
      slabC S k * D ^ interiorCount g₁ g₂ g₃ *
        Real.exp (-S.M * (activeCut g₁ + activeCut g₃) - 2 * γ * activeCut g₂) := by
  intro b
  obtain ⟨hb0, hb1, hb2, hb3⟩ := interiorClip_eq D g₁ g₂ g₃ fun i => SL.φ (srcTest SL k (idx i) (y i))
  simp only [b, hb0, hb1, hb2, hb3]
  have hmom := fun i => hasMoments_srcTest SL k (idx i) (y i)
  obtain ⟨hC1, hC2, -⟩ := momC_le_slabC (S := S) k
  have hcons := fun {i : Fin 4} {lo hi h : ℝ} (hlo : lo ≤ dot3 e (y i) - 2)
    (hhi : dot3 e (y i) + 2 ≤ hi) (hh : 0 ≤ h) {L : List ((Vec3 → ℝ) × ℝ)}
    (hL : SlabIns e lo hi L) => slabIns_cons_src SL he (k := k) (i := idx i) hlo hhi hh hL
  have hQ := fun c₁ c₂ : Bool => by
    obtain ⟨h4, h01, h23⟩ :=
      tendsto_clipHt SL hD _ _ _ _ (hmom 0) (hmom 1) (hmom 2) (hmom 3) c₁ c₂
    exact h4.sub (h01.mul h23)
  have hexp : ∀ E : ℝ, Real.exp (E - 2 * γ * (g₂ - 4)) =
      Real.exp E * Real.exp (-2 * γ * (g₂ - 4)) := fun E => by
    rw [← Real.exp_add]; congr 1; ring
  have hε := (Real.exp_pos (-2 * γ * (g₂ - 4))).le
  rw [show activeCut g₂ = g₂ - 4 from ite_eq_left h2, hexp]
  by_cases h1 : 4 < g₁ <;> by_cases h3 : 4 < g₃
  · -- all three cuts
    have key := abs_le_of_endBounds (Λ := D * D) (hQ true true)
      (endBound_single SL he _ (source_decay_left SL he k (idx 0) (y 0) (d := g₁ - 4) (by linarith)))
      (endBound_single SL he _ (source_decay_right SL he k (idx 3) (y 3) (d := g₃ - 4) (by linarith)))
      (mul_nonneg hD hD) hε (sqrt_momC_mul_le hC1 hC1) (by
        filter_upwards [eventually_ge_atTop 0] with H hH
        have hb := four_slab_bound SL hγ hγm he (a₀ := dot3 e (y 0) - 2)
          (b₀ := dot3 e (y 0) + 2) (a₁ := dot3 e (y 1) - 2) (b₁ := dot3 e (y 1) + 2)
          (a₂ := dot3 e (y 2) - 2) (b₂ := dot3 e (y 2) + 2) (a₃ := dot3 e (y 3) - 2)
          (b₃ := dot3 e (y 3) + 2) (d₁ := g₁ - 4) (d₂ := g₂ - 4) (d₃ := g₃ - 4)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith)
          (hcons (i := 0) (h := H) le_rfl le_rfl hH (slabIns_nil _ _ _))
          (hcons (i := 1) (h := D) le_rfl le_rfl hD (slabIns_nil _ _ _))
          (hcons (i := 2) (h := D) le_rfl le_rfl hD (slabIns_nil _ _ _))
          (hcons (i := 3) (h := H) le_rfl le_rfl hH (slabIns_nil _ _ _))
          (by simp) (by simp) (by simp) (by simp)
        simpa [contObs, clipHt, mul_assoc] using hb)
    have hcnt : interiorCount g₁ g₂ g₃ = 2 := by simp [interiorCount, h1, h2, h3]
    rw [hcnt, activeCut, activeCut, ite_eq_left h1, ite_eq_left h3]
    simp only [h1, h2, h3, or_self, and_self, decide_true]
    exact key.trans_eq (by ring)
  · -- left and middle cuts
    have key := abs_le_of_endBounds (Λ := D) (hQ true false)
      (endBound_single SL he _ (source_decay_left SL he k (idx 0) (y 0) (d := g₁ - 4) (by linarith)))
      (endBound_multi SL he (dot3 e (y 2) - 2 - 0) (by norm_num) _ (fun _ => by simp)
        fun H hH => src_heights SL (k := k) hH [(idx 2, y 2), (idx 3, y 3)])
      hD hε (sqrt_momC_mul_le hC1 hC2) (by
        filter_upwards [eventually_ge_atTop 0] with H hH
        have hb := (three_slab_bounds SL hγ hγm he (a₀ := dot3 e (y 0) - 2)
          (b₀ := dot3 e (y 0) + 2) (a₁ := dot3 e (y 1) - 2) (b₁ := dot3 e (y 1) + 2)
          (a₂ := dot3 e (y 2) - 2) (b₂ := dot3 e (y 3) + 2) (d₁ := g₁ - 4) (d₂ := g₂ - 4)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (hcons (i := 0) (h := H) le_rfl le_rfl hH (slabIns_nil _ _ _))
          (hcons (i := 1) (h := D) le_rfl le_rfl hD (slabIns_nil _ _ _))
          (hcons (i := 2) (h := H) le_rfl (by linarith) hH
            (hcons (i := 3) (h := H) (by linarith) le_rfl hH (slabIns_nil _ _ _)))).2.1
          (by simp) (by simp) (by simp)
        simpa [contObs, clipHt, mul_assoc] using hb)
    have hcnt : interiorCount g₁ g₂ g₃ = 1 := by simp [interiorCount, h1, h2, h3]
    rw [hcnt, activeCut, activeCut, ite_eq_left h1, ite_eq_right h3]
    simp only [h1, h2, h3, or_self, or_false, and_self, and_false, decide_true, decide_false]
    exact key.trans_eq (by ring)
  · -- middle and right cuts
    have key := abs_le_of_endBounds (Λ := D) (hQ false true)
      (endBound_multi SL he (dot3 e (y 1) + 2 + 0) (by norm_num) _ (fun _ => by simp)
        fun H hH => src_heights SL (k := k) hH [(idx 0, y 0), (idx 1, y 1)])
      (endBound_single SL he _ (source_decay_right SL he k (idx 3) (y 3) (d := g₃ - 4) (by linarith)))
      hD hε (sqrt_momC_mul_le hC2 hC1) (by
        filter_upwards [eventually_ge_atTop 0] with H hH
        have hb := (three_slab_bounds SL hγ hγm he (a₀ := dot3 e (y 0) - 2)
          (b₀ := dot3 e (y 1) + 2) (a₁ := dot3 e (y 2) - 2) (b₁ := dot3 e (y 2) + 2)
          (a₂ := dot3 e (y 3) - 2) (b₂ := dot3 e (y 3) + 2) (d₁ := g₂ - 4) (d₂ := g₃ - 4)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (hcons (i := 0) (h := H) le_rfl (by linarith) hH
            (hcons (i := 1) (h := H) (by linarith) le_rfl hH (slabIns_nil _ _ _)))
          (hcons (i := 2) (h := D) le_rfl le_rfl hD (slabIns_nil _ _ _))
          (hcons (i := 3) (h := H) le_rfl le_rfl hH (slabIns_nil _ _ _))).2.2
          (by simp) (by simp) (by simp)
        simpa [contObs, clipHt, mul_assoc] using hb)
    have hcnt : interiorCount g₁ g₂ g₃ = 1 := by simp [interiorCount, h1, h2, h3]
    rw [hcnt, activeCut, activeCut, ite_eq_right h1, ite_eq_left h3]
    simp only [h1, h2, h3, or_true, false_and, and_self, decide_true, decide_false]
    exact key.trans_eq (by ring)
  · -- middle cut only
    have key := abs_le_of_endBounds (Λ := 1) (hQ false false)
      (endBound_multi SL he (dot3 e (y 1) + 2 + 0) (by norm_num) _ (fun _ => by simp)
        fun H hH => src_heights SL (k := k) hH [(idx 0, y 0), (idx 1, y 1)])
      (endBound_multi SL he (dot3 e (y 2) - 2 - 0) (by norm_num) _ (fun _ => by simp)
        fun H hH => src_heights SL (k := k) hH [(idx 2, y 2), (idx 3, y 3)])
      zero_le_one hε (sqrt_momC_mul_le hC2 hC2) (by
        filter_upwards [eventually_ge_atTop 0] with H hH
        have hb := (two_slab_bounds SL hγ hγm he (a₀ := dot3 e (y 0) - 2)
          (b₀ := dot3 e (y 1) + 2) (a₁ := dot3 e (y 2) - 2) (b₁ := dot3 e (y 3) + 2)
          (d := g₂ - 4) (by linarith) (by linarith) (by linarith) (by linarith)
          (hcons (i := 0) (h := H) le_rfl (by linarith) hH
            (hcons (i := 1) (h := H) (by linarith) le_rfl hH (slabIns_nil _ _ _)))
          (hcons (i := 2) (h := H) le_rfl (by linarith) hH
            (hcons (i := 3) (h := H) (by linarith) le_rfl hH (slabIns_nil _ _ _)))).2.2
          (by simp) (by simp)
        simpa [contObs, clipHt, mul_assoc] using hb)
    have hcnt : interiorCount g₁ g₂ g₃ = 0 := by simp [interiorCount, h1, h3]
    rw [hcnt, activeCut, activeCut, ite_eq_right h1, ite_eq_right h3]
    simp only [h1, h3, false_and, and_false, decide_false]
    exact key.trans_eq (by ring)

/-- Covariance decay of two sources at arbitrary centres. -/
private lemma covariance_decay (k : ℕ) (i₀ i₁ : Fin 4) (y₀ y₁ : Vec3) :
    |∫ w : S.Ω, SL.φ (srcTest SL k i₀ y₀) w * SL.φ (srcTest SL k i₁ y₁) w ∂S.P| ≤
      momC S k 1 * Real.exp (4 * S.M) * Real.exp (-S.M * dist3 y₀ y₁) := by
  have hexp : Real.exp (4 * S.M) * Real.exp (-S.M * dist3 y₀ y₁) =
      Real.exp (-S.M * (dist3 y₀ y₁ - 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_assoc, hexp]
  rcases le_or_gt (dist3 y₀ y₁) 4 with h | h
  · refine (abs_integral_mul_le SL (hasMoments_srcTest SL k i₀ y₀) (hasMoments_srcTest SL k i₁ y₁)).trans
      (le_mul_of_one_le_right (momC_nonneg k 1) (Real.one_le_exp ?_))
    nlinarith [S.hM_lower, S.hm_pos]
  · set r := dist3 y₀ y₁ with hr
    have hr0 : r ≠ 0 := by linarith
    have hrr : r ^ 2 = normSq3 (sub3 y₀ y₁) :=
      Real.sq_sqrt (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
        (mul_self_nonneg _))
    simp only [normSq3, dot3, sub3] at hrr
    have he : normSq3 (smul3 r⁻¹ (sub3 y₁ y₀)) = 1 := by
      simp only [normSq3, dot3, sub3, smul3]
      field_simp
      linarith
    have hgap : dot3 (smul3 r⁻¹ (sub3 y₁ y₀)) y₁ - dot3 (smul3 r⁻¹ (sub3 y₁ y₀)) y₀ = r := by
      simp only [dot3, sub3, smul3]
      field_simp
      linarith
    have hdec := pair_decay SL (k := k) he (i₀ := i₀) (i₁ := i₁) (y₀ := y₀) (y₁ := y₁) (by rw [hgap]; exact h)
    rwa [hgap] at hdec

end Assembly

private lemma sort4_monotone (a b c d : ℝ) :
    (sort4 a b c d).1 ≤ (sort4 a b c d).2.1 ∧ (sort4 a b c d).2.1 ≤ (sort4 a b c d).2.2.1 ∧
      (sort4 a b c d).2.2.1 ≤ (sort4 a b c d).2.2.2 := by
  refine ⟨le_min min_le_max (le_min ?_ ?_), min_le_max,
    max_le (max_le_max min_le_max min_le_max) min_le_max⟩
  · exact (min_le_left _ _).trans min_le_max
  · exact (min_le_right _ _).trans min_le_max

private lemma fourDiam_nonneg (x : Fin 4 → Vec3) : 0 ≤ fourDiam x :=
  (Real.sqrt_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- Derivation of exponential covariance decay (`hcov`) and both clipped-slab bounds
(`hslab_no_mid` and `hslab_mid`, covering all seven non-empty cut patterns of `interiorClip`)
directly from `SourceDecaySystem` moments and `SourceSlabLimit` via `prop_oddspectrum_odd_discrete`,
`sec3_single_field_spectral_gap_from_odd_discrete`, `sec3_all_four_clip_removal_L4`, moment bounds
uniform in the clip height, and `sec3_torus_row_chain_markov_slab_bounds`. -/
theorem sec3_derive_hcov_and_slab_bounds (S : SourceDecaySystem) (SL : SourceSlabLimit S) :
    ∃ (C₂ B_slab : ℕ → ℝ),
      (∀ k, 0 ≤ C₂ k) ∧
      (∀ k, 0 ≤ B_slab k) ∧
      (∀ k x i j, i ≠ j →
        |∫ w : S.Ω, S.a k x i w * S.a k x j w ∂S.P| ≤ C₂ k * Real.exp (-S.M * dist3 (x i) (x j))) ∧
      (∀ (k : ℕ) (x : Fin 4 → Vec3) (e : Vec3), normSq3 e = 1 →
        ∀ σ : Fin 4 → Fin 4, Function.Injective σ →
        dot3 e (x (σ 0)) = (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).1 →
        dot3 e (x (σ 1)) = (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.1 →
        dot3 e (x (σ 2)) = (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.2.1 →
        dot3 e (x (σ 3)) = (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.2.2 →
        let g := projGaps e x
        let b := interiorClip (1 + fourDiam x) g.1 g.2.1 g.2.2 (fun i => S.a k x (σ i))
        g.2.1 ≤ 4 → (4 < g.1 ∨ 4 < g.2.2) →
        |∫ w : S.Ω, b 0 w * b 1 w * b 2 w * b 3 w ∂S.P| ≤
          B_slab k * (1 + fourDiam x) ^ (interiorCount g.1 g.2.1 g.2.2) *
            Real.exp (-S.M * (activeCut g.1 + activeCut g.2.2))) ∧
      (∀ (k : ℕ) (γ : ℝ), 0 < γ → γ < S.m → ∀ (x : Fin 4 → Vec3) (e : Vec3), normSq3 e = 1 →
        ∀ σ : Fin 4 → Fin 4, Function.Injective σ →
        dot3 e (x (σ 0)) = (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).1 →
        dot3 e (x (σ 1)) = (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.1 →
        dot3 e (x (σ 2)) = (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.2.1 →
        dot3 e (x (σ 3)) = (sort4 (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2)) (dot3 e (x 3))).2.2.2 →
        let g := projGaps e x
        let b := interiorClip (1 + fourDiam x) g.1 g.2.1 g.2.2 (fun i => S.a k x (σ i))
        4 < g.2.1 →
        |(∫ w : S.Ω, b 0 w * b 1 w * b 2 w * b 3 w ∂S.P) -
          (∫ w : S.Ω, b 0 w * b 1 w ∂S.P) * (∫ w : S.Ω, b 2 w * b 3 w ∂S.P)| ≤
          B_slab k * (1 + fourDiam x) ^ (interiorCount g.1 g.2.1 g.2.2) *
            Real.exp (-S.M * (activeCut g.1 + activeCut g.2.2) - 2 * γ * activeCut g.2.1)) := by
  refine ⟨fun k => momC S k 1 * Real.exp (4 * S.M), fun k => slabC S k,
    fun k => mul_nonneg (momC_nonneg k 1) (Real.exp_pos _).le,
    fun k => (momC_nonneg k 1).trans (momC_le_slabC k).1, fun k x i j _ => ?_, ?_, ?_⟩
  · rw [SL.ha_eq k x i, SL.ha_eq k x j]
    exact covariance_decay SL k i j (x i) (x j)
  · intro k x e he σ _ h0 h1 h2 h3 g b hg₂ hcut
    obtain ⟨hs1, hs2, hs3⟩ := sort4_monotone (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2))
      (dot3 e (x 3))
    have ha : (fun i => S.a k x (σ i)) = fun i => SL.φ (srcTest SL k (σ i) (x (σ i))) :=
      funext fun i => SL.ha_eq k x (σ i)
    have h := no_middle_cut_bound SL (k := k) he (D := 1 + fourDiam x)
      (by linarith [fourDiam_nonneg x]) σ (fun i => x (σ i)) (g₁ := g.1) (g₂ := g.2.1) (g₃ := g.2.2)
      (by simp only [h0, h1]; rfl) (by simp only [h1, h2]; rfl) (by simp only [h2, h3]; rfl)
      (sub_nonneg.mpr hs1) (sub_nonneg.mpr hs2) (sub_nonneg.mpr hs3) hg₂ hcut
    rw [← ha] at h
    exact h
  · intro k γ hγ hγm x e he σ _ h0 h1 h2 h3 g b hg₂
    obtain ⟨hs1, -, hs3⟩ := sort4_monotone (dot3 e (x 0)) (dot3 e (x 1)) (dot3 e (x 2))
      (dot3 e (x 3))
    have ha : (fun i => S.a k x (σ i)) = fun i => SL.φ (srcTest SL k (σ i) (x (σ i))) :=
      funext fun i => SL.ha_eq k x (σ i)
    have h := middle_cut_bound SL (k := k) hγ hγm he (D := 1 + fourDiam x)
      (by linarith [fourDiam_nonneg x]) σ (fun i => x (σ i)) (g₁ := g.1) (g₂ := g.2.1) (g₃ := g.2.2)
      (by simp only [h0, h1]; rfl) (by simp only [h1, h2]; rfl) (by simp only [h2, h3]; rfl)
      (sub_nonneg.mpr hs1) (sub_nonneg.mpr hs3) hg₂
    rw [← ha] at h
    exact h

end IsingNontrivialScattering.Proofs
