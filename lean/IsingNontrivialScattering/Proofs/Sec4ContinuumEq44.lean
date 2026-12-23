-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.Main
public import IsingNontrivialScattering.Proofs.Sec4AmputationAndLattice
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology Set

/-! ### Section 4.1: Continuum Passage from Finite-Lattice Eq. (4.4) to the Continuum Eq. (4.4)

Formalizes the continuum-limit bridge in the second half of the proof of Lemma 4.1 (`lem:fourrows`,
Section 4), connecting finite-lattice Huang weighted Eq. (4.4) (`sec4_lattice_weighted_eq44`) and
1-variable strong local `L²` / `G²`-`L¹` convergence (`Sec4CoordMonotoneAndL2.lean`) to the
continuum cube-cutoff weighted inequality Eq. (4.4):

1. **Exact cubic mesh partition & piecewise-constant Eq. (4.4) (`sec4_integral_cube3_eq_mesh_sum`,
   `sec4_piecewise_const_mesh_eq44`):** Partitions `cube3 N = [-N, N]³` (`N > 0`) into `(2M)³`
   congruent half-open cells of side `h = N / M` and volume `h³`. Every finite-lattice sum
   weighted by cell volume `h³` equals the exact Lebesgue integral of its piecewise-constant
   interpolant, transferring `sec4_lattice_weighted_eq44` with zero discretization error.
2. **Translation-invariant uniform convolution convergence & two-variable `L¹` convergence of `G²`
   (`sec4_L1_tendsto_of_L2_tendsto`, `sec4_L1_translation_uniform_small`,
   `sec4_mesh_conv_uniform_tendsto`, `sec4_mesh_sq_L1_tendsto`):** For translation-invariant lattice
   pair kernels `G_lat M j k = g_M(k - j)` whose 1-variable piecewise-constant interpolant
   `meshInterp1 N M g_M` converges in `L²(cube3 (2N))` (hence in `L¹` and `G_M² → G²` in `L¹`),
   we prove BOTH:
   - **Uniform convergence** of the piecewise-constant mesh convolutions `F_{M,i}(u) → (G * f_i)(u)`
     on `cube3 N` for continuous compactly supported tests `f_i` (essential: without translation
     invariance and uniform convolution control, rank-one non-translation-invariant spike kernels
     can satisfy `L²`/`G²`-`L¹` convergence and the site inequality while failing termwise
     convergence of the smeared left side);
   - **Two-variable `L¹(cube3 N × cube3 N)` convergence** `G_pw M u v ^ 2 → G(u - v) ^ 2` deduced
     from 1-variable `L¹` convergence plus `L¹` translation continuity.
3. **Continuum Eq. (4.4) for continuous compactly supported tests
   (`sec4_continuum_eq44_continuous_tests`):** Passes `M → ∞` from finite-lattice Huang site
   inequalities + 1-variable `L²` & `G²`-`L¹` convergence + weak 4-point moment convergence on
   continuous product tests `∏ f_i` to continuum Eq. (4.4) for all nonnegative continuous `w, f_i`
   vanishing outside `cube3 N`.
4. **Cube-cutoff approximation to the continuum Eq. (4.4)
   (`sec4_cubeDN_integrable_of_pair_bound`, `sec4_continuum_eq44_cube_cutoff`,
   `sec4_derive_hhuang_weighted_eq44`):** Approximates `1_{cube3 N}` monotonically from inside by
   continuous compactly supported ramp cutoffs `χ_k` and passes `k → ∞` via Dominated Convergence
   using the pair majorant Eq. (4.3) (`hD_pair_bound`), yielding the exact
   continuum Eq. (4.4) for all `N : ℕ` (including `N = 0`). -/

/-! #### Shared Measure-Theory Helpers on `Vec3` and `cube3` -/

private lemma cube3_measurableSet (R : ℝ) : MeasurableSet (cube3 R) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

private lemma cube3_isCompact (R : ℝ) : IsCompact (cube3 R) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private lemma cube3_volume {R : ℝ} (hR : 0 ≤ R) :
    volume (cube3 R) = ENNReal.ofReal ((2 * R) ^ 3) := by
  unfold cube3
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

private lemma cube3_volume_ne_top {R : ℝ} (hR : 0 ≤ R) : volume (cube3 R) ≠ ⊤ := by
  rw [cube3_volume hR]; exact ENNReal.ofReal_ne_top

private lemma ae_eq_set_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {s₁ s₂ : Set α} {t₁ t₂ : Set β} (hs : s₁ =ᵐ[μ] s₂) (ht : t₁ =ᵐ[ν] t₂) :
    s₁ ×ˢ t₁ =ᵐ[μ.prod ν] s₂ ×ˢ t₂ := by
  have h1 : ∀ᵐ p : α × β ∂(μ.prod ν), (p.1 ∈ s₁) = (p.1 ∈ s₂) := Measure.quasiMeasurePreserving_fst.ae hs
  have h2 : ∀ᵐ p : α × β ∂(μ.prod ν), (p.2 ∈ t₁) = (p.2 ∈ t₂) := Measure.quasiMeasurePreserving_snd.ae ht
  filter_upwards [h1, h2] with p hp1 hp2
  change (p.1 ∈ s₁ ∧ p.2 ∈ t₁) = (p.1 ∈ s₂ ∧ p.2 ∈ t₂)
  rw [hp1, hp2]

private lemma map_restrict_preimage_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α → β} (he : MeasurePreserving e μ ν)
    {S : Set β} (hS : MeasurableSet S) :
    Measure.map e (μ.restrict (e ⁻¹' S)) = ν.restrict S := by
  ext t ht
  rw [Measure.map_apply he.measurable ht, Measure.restrict_apply (he.measurable ht),
    Measure.restrict_apply ht, ← Set.preimage_inter, he.measure_preimage (ht.inter hS).nullMeasurableSet]

private lemma measurePreserving_sub_right_vec3 (y : Vec3) :
    MeasurePreserving (fun x : Vec3 => sub3 x y) volume volume := by
  have h1 := measurePreserving_sub_right (volume : Measure ℝ) y.1
  have h2 := measurePreserving_sub_right (volume : Measure ℝ) y.2.1
  have h3 := measurePreserving_sub_right (volume : Measure ℝ) y.2.2
  have h123 := h1.prod (h2.prod h3)
  have heq : (fun x : Vec3 => sub3 x y) =
      Prod.map (fun a : ℝ => a - y.1) (Prod.map (fun b : ℝ => b - y.2.1) (fun c : ℝ => c - y.2.2)) := by
    funext ⟨a, b, c⟩; rfl
  rw [heq]
  simpa only [Measure.volume_eq_prod] using h123

private lemma measurePreserving_add_right_vec3 (t : Vec3) :
    MeasurePreserving (fun z : Vec3 => add3 z t) volume volume := by
  have h1 := measurePreserving_add_right (volume : Measure ℝ) t.1
  have h2 := measurePreserving_add_right (volume : Measure ℝ) t.2.1
  have h3 := measurePreserving_add_right (volume : Measure ℝ) t.2.2
  have h123 := h1.prod (h2.prod h3)
  have heq : (fun z : Vec3 => add3 z t) =
      Prod.map (fun a : ℝ => a + t.1) (Prod.map (fun b : ℝ => b + t.2.1) (fun c : ℝ => c + t.2.2)) := by
    funext ⟨a, b, c⟩; rfl
  rw [heq]
  simpa only [Measure.volume_eq_prod] using h123

private def subRightEquivVec3 (y : Vec3) : Vec3 ≃ᵐ Vec3 where
  toFun x := sub3 x y
  invFun x := add3 x y
  left_inv x := by unfold add3 sub3; ext <;> dsimp only <;> ring
  right_inv x := by unfold add3 sub3; ext <;> dsimp only <;> ring
  measurable_toFun := by
    change Measurable (fun x : Vec3 => (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)); fun_prop
  measurable_invFun := by
    change Measurable (fun x : Vec3 => (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)); fun_prop

private def addRightEquivVec3 (t : Vec3) : Vec3 ≃ᵐ Vec3 where
  toFun x := add3 x t
  invFun x := sub3 x t
  left_inv x := by unfold add3 sub3; ext <;> dsimp only <;> ring
  right_inv x := by unfold add3 sub3; ext <;> dsimp only <;> ring
  measurable_toFun := by
    change Measurable (fun x : Vec3 => (x.1 + t.1, x.2.1 + t.2.1, x.2.2 + t.2.2)); fun_prop
  measurable_invFun := by
    change Measurable (fun x : Vec3 => (x.1 - t.1, x.2.1 - t.2.1, x.2.2 - t.2.2)); fun_prop

private def shearEquivVec3 : Vec3 × Vec3 ≃ᵐ Vec3 × Vec3 where
  toFun p := (sub3 p.1 p.2, p.2)
  invFun p := (add3 p.1 p.2, p.2)
  left_inv := fun ⟨a, b⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
  right_inv := fun ⟨a, b⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
  measurable_toFun := by
    change Measurable (fun p : Vec3 × Vec3 => ((p.1.1 - p.2.1, p.1.2.1 - p.2.2.1, p.1.2.2 - p.2.2.2), p.2)); fun_prop
  measurable_invFun := by
    change Measurable (fun p : Vec3 × Vec3 => ((p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 + p.2.2.2), p.2)); fun_prop

private lemma measurePreserving_shear_vec3 :
    MeasurePreserving shearEquivVec3 (volume.prod volume) (volume.prod volume) := by
  refine ⟨shearEquivVec3.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply shearEquivVec3.measurable hs,
    Measure.prod_apply_symm (shearEquivVec3.measurable hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun y => ?_
  have hpre : (fun x : Vec3 => (x, y)) ⁻¹' (shearEquivVec3 ⁻¹' s) =
      (fun x : Vec3 => sub3 x y) ⁻¹' ((fun x : Vec3 => (x, y)) ⁻¹' s) := by
    ext x; rfl
  rw [hpre]
  exact (measurePreserving_sub_right_vec3 y).measure_preimage
    (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet

private lemma sub3_mem_cube3_twoN {N : ℝ} {x y : Vec3} (hx : x ∈ cube3 N) (hy : y ∈ cube3 N) :
    sub3 x y ∈ cube3 (2 * N) := by
  simp only [sub3, cube3, Set.mem_prod, Set.mem_Icc] at hx hy ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma add3_mem_cube3_plus1 {N : ℝ} {z t : Vec3} (hz : z ∈ cube3 (2 * N))
    (ht1 : |t.1| < 1) (ht2 : |t.2.1| < 1) (ht3 : |t.2.2| < 1) :
    add3 z t ∈ cube3 (2 * N + 1) := by
  simp only [add3, cube3, Set.mem_prod, Set.mem_Icc] at hz ⊢
  have ha1 := abs_lt.mp ht1; have ha2 := abs_lt.mp ht2; have ha3 := abs_lt.mp ht3
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma setIntegral_eq_of_subset_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S T : Set α} (hS : MeasurableSet S) (hT : MeasurableSet T) (hsub : S ⊆ T)
    {f : α → ℝ} (hzero : ∀ z ∈ T, z ∉ S → f z = 0) :
    (∫ z in S, f z ∂μ) = ∫ z in T, f z ∂μ := by
  rw [← integral_indicator hS, ← integral_indicator hT]
  congr 1; ext z
  by_cases hzS : z ∈ S
  · simp [hzS, hsub hzS]
  · by_cases hzT : z ∈ T
    · simp [hzS, hzT, hzero z hzT hzS]
    · simp [hzS, hzT]

private lemma integrable_sub3_prod_cube3 {N : ℝ} (hN : 0 ≤ N) {K : Vec3 → ℝ}
    (hK : IntegrableOn K (cube3 (2 * N)) volume) :
    Integrable (fun p : Vec3 × Vec3 => K (sub3 p.1 p.2))
      ((volume.restrict (cube3 N)).prod (volume.restrict (cube3 N))) := by
  have hprod_int : Integrable (fun q : Vec3 × Vec3 => K q.1)
      ((volume.restrict (cube3 (2 * N))).prod (volume.restrict (cube3 N))) := by
    have h1 := hK.mul_prod (integrableOn_const (C := (1 : ℝ)) (hs := cube3_volume_ne_top hN))
    simpa only [mul_one] using h1
  have hsub_c : cube3 N ×ˢ cube3 N ⊆ shearEquivVec3 ⁻¹' (cube3 (2 * N) ×ˢ cube3 N) := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩; exact ⟨sub3_mem_cube3_twoN ha hb, hb⟩
  have hmap : Measure.map shearEquivVec3
      ((volume.prod volume).restrict (shearEquivVec3 ⁻¹' (cube3 (2 * N) ×ˢ cube3 N))) =
      (volume.restrict (cube3 (2 * N))).prod (volume.restrict (cube3 N)) := by
    rw [Measure.prod_restrict]
    exact map_restrict_preimage_eq measurePreserving_shear_vec3
      ((cube3_measurableSet (2 * N)).prod (cube3_measurableSet N))
  have hcomp_int : Integrable (fun q : Vec3 × Vec3 => K (shearEquivVec3 q).1)
      ((volume.prod volume).restrict (shearEquivVec3 ⁻¹' (cube3 (2 * N) ×ˢ cube3 N))) :=
    (integrable_map_measure (g := fun q : Vec3 × Vec3 => K q.1)
      (by rw [hmap]; exact hprod_int.aestronglyMeasurable)
      shearEquivVec3.measurable.aemeasurable).mp (by rwa [hmap])
  rw [Measure.prod_restrict]
  exact hcomp_int.mono_measure (Measure.restrict_mono hsub_c le_rfl)

private lemma shift_sub3_integrable_and_le {N : ℝ} {K : Vec3 → ℝ} {y : Vec3}
    (hy : y ∈ cube3 N) (hK : IntegrableOn K (cube3 (2 * N)) volume) :
    IntegrableOn (fun x => K (sub3 x y)) (cube3 N) volume ∧
    (∫ x in cube3 N, |K (sub3 x y)|) ≤ ∫ z in cube3 (2 * N), |K z| := by
  have hmp := measurePreserving_sub_right_vec3 y
  have hemb := (subRightEquivVec3 y).measurableEmbedding
  have hinj : Function.Injective (fun x : Vec3 => sub3 x y) := (subRightEquivVec3 y).injective
  have him_eq : (fun x : Vec3 => sub3 x y) ⁻¹' ((fun x : Vec3 => sub3 x y) '' cube3 N) = cube3 N :=
    Set.preimage_image_eq _ hinj
  have hsub_im : (fun x : Vec3 => sub3 x y) '' cube3 N ⊆ cube3 (2 * N) := by
    rintro _ ⟨x, hx, rfl⟩; exact sub3_mem_cube3_twoN hx hy
  have hK_comp : IntegrableOn (fun x => K (sub3 x y)) (cube3 N) volume := by
    have h1 := (hmp.integrableOn_comp_preimage hemb).mpr (hK.mono_set hsub_im)
    rwa [him_eq] at h1
  refine ⟨hK_comp, ?_⟩
  have heq := hmp.setIntegral_preimage_emb hemb (fun z => |K z|) ((fun x : Vec3 => sub3 x y) '' cube3 N)
  rw [him_eq] at heq
  change (∫ x in cube3 N, |K (sub3 x y)|) ≤ _
  rw [show (∫ x in cube3 N, |K (sub3 x y)|) = ∫ z in (fun x : Vec3 => sub3 x y) '' cube3 N, |K z| from heq]
  exact setIntegral_mono_set hK.abs (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ h => hsub_im h)

/-! #### Part 1: General Continuum Pairing Factors & Exact Cubic Mesh Partition -/

/-- General continuum pairing factor `H_{ij}(u, v)` built from four arbitrary convolutions `F i`. -/
def contH (F : Fin 4 → Vec3 → ℝ) (i j : Fin 4) (u v : Vec3) : ℝ :=
  F i u * F j v + F i v * F j u

/-- General continuum pairing product `H_{ij} H_{kl}` for `π : Pairing4`. -/
def contPairingH (F : Fin 4 → Vec3 → ℝ) (u v : Vec3) : Pairing4 → ℝ
  | .p12_34 => contH F 0 1 u v * contH F 2 3 u v
  | .p13_24 => contH F 0 2 u v * contH F 1 3 u v
  | .p14_23 => contH F 0 3 u v * contH F 1 2 u v

/-- 1D half-open mesh interval `[-N + k h, -N + (k + 1) h)` with `h = N / M`. -/
def meshIco1 (N : ℝ) (M : ℕ) (k : Fin (2 * M)) : Set ℝ :=
  let h : ℝ := N / (M : ℝ)
  Set.Ico (-N + (k.1 : ℝ) * h) (-N + ((k.1 + 1 : ℕ) : ℝ) * h)

/-- 3D half-open mesh cell `Q_j ⊆ [-N, N)³`. -/
def meshCell3 (N : ℝ) (M : ℕ) (j : MeshCell M) : Set Vec3 :=
  meshIco1 N M j.1 ×ˢ (meshIco1 N M j.2.1 ×ˢ meshIco1 N M j.2.2)

/-- 1D cell index map `ℝ → Fin (2M)` for `M ≥ 1`. -/
def meshIdx1 (N : ℝ) (M : ℕ) (hM : 0 < M) (t : ℝ) : Fin (2 * M) :=
  let h : ℝ := N / (M : ℝ)
  ⟨min (2 * M - 1) (Int.toNat ⌊(t + N) / h⌋), by omega⟩

/-- 3D cell index map `Vec3 → MeshCell M` for `M ≥ 1`. -/
def meshCellIdx (N : ℝ) (M : ℕ) (hM : 0 < M) (x : Vec3) : MeshCell M :=
  (meshIdx1 N M hM x.1, meshIdx1 N M hM x.2.1, meshIdx1 N M hM x.2.2)

/-- 1-variable piecewise-constant interpolation of a lattice kernel `g : ℤ³ → ℝ` at step `h = N / M`. -/
def meshInterp1 (N : ℝ) (M : ℕ) (g : (ℤ × ℤ × ℤ) → ℝ) (z : Vec3) : ℝ :=
  let h : ℝ := N / (M : ℝ)
  g (⌊z.1 / h⌋, ⌊z.2.1 / h⌋, ⌊z.2.2 / h⌋)

private lemma measurable_meshCellIdx (N : ℝ) (M : ℕ) (hM : 0 < M) :
    Measurable (meshCellIdx N M hM) := by
  have hm1 : Measurable (meshIdx1 N M hM) := by
    unfold meshIdx1
    have hfl : Measurable (fun t : ℝ => ⌊(t + N) / (N / (M : ℝ))⌋) :=
      Int.floor_mono.measurable.comp ((measurable_id.add measurable_const).div_const _)
    exact (measurable_of_countable (f := fun z : ℤ => (⟨min (2 * M - 1) (Int.toNat z), by omega⟩ : Fin (2 * M)))).comp hfl
  exact (hm1.comp measurable_fst).prodMk
    ((hm1.comp (measurable_fst.comp measurable_snd)).prodMk
      (hm1.comp (measurable_snd.comp measurable_snd)))

private lemma meshIco1_measurable (N : ℝ) (M : ℕ) (k : Fin (2 * M)) :
    MeasurableSet (meshIco1 N M k) := measurableSet_Ico

private lemma meshCell3_measurable (N : ℝ) (M : ℕ) (j : MeshCell M) :
    MeasurableSet (meshCell3 N M j) :=
  (meshIco1_measurable N M j.1).prod ((meshIco1_measurable N M j.2.1).prod (meshIco1_measurable N M j.2.2))

private lemma meshIco1_volume {N : ℝ} {M : ℕ} (_hN : 0 < N) (_hM : 0 < M) (k : Fin (2 * M)) :
    volume (meshIco1 N M k) = ENNReal.ofReal (N / (M : ℝ)) := by
  unfold meshIco1
  rw [Real.volume_Ico]
  congr 1; push_cast; ring

private lemma meshCell3_volume {N : ℝ} {M : ℕ} (hN : 0 < N) (hM : 0 < M) (j : MeshCell M) :
    volume (meshCell3 N M j) = ENNReal.ofReal ((N / (M : ℝ)) ^ 3) := by
  have hh : 0 ≤ N / (M : ℝ) := div_nonneg hN.le (Nat.cast_nonneg M)
  unfold meshCell3
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    meshIco1_volume hN hM, meshIco1_volume hN hM, meshIco1_volume hN hM,
    ← ENNReal.ofReal_mul hh, ← ENNReal.ofReal_mul hh]
  congr 1; ring

private lemma meshIco1_pairwiseDisjoint {N : ℝ} {M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    Pairwise (Function.onFun Disjoint (meshIco1 N M)) := by
  have hh : 0 < N / (M : ℝ) := div_pos hN (Nat.cast_pos.mpr hM)
  intro i j hij
  change Disjoint (meshIco1 N M i) (meshIco1 N M j)
  rw [Set.disjoint_left]
  intro t hi hj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hmul : ((i.1 + 1 : ℕ) : ℝ) * (N / (M : ℝ)) ≤ (j.1 : ℝ) * (N / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hle hh.le
    linarith [hi.2, hj.1]
  · have hle : ((j.1 + 1 : ℕ) : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hmul : ((j.1 + 1 : ℕ) : ℝ) * (N / (M : ℝ)) ≤ (i.1 : ℝ) * (N / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hle hh.le
    linarith [hj.2, hi.1]

private lemma meshCell3_pairwiseDisjoint {N : ℝ} {M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    Pairwise (Function.onFun Disjoint (meshCell3 N M)) := by
  intro i j hij
  change Disjoint (meshCell3 N M i) (meshCell3 N M j)
  rw [Set.disjoint_left]
  intro x hi hj
  apply hij
  have h1 : i.1 = j.1 := by
    by_contra hne; exact Set.disjoint_left.mp (meshIco1_pairwiseDisjoint hN hM hne) hi.1 hj.1
  have h2 : i.2.1 = j.2.1 := by
    by_contra hne; exact Set.disjoint_left.mp (meshIco1_pairwiseDisjoint hN hM hne) hi.2.1 hj.2.1
  have h3 : i.2.2 = j.2.2 := by
    by_contra hne; exact Set.disjoint_left.mp (meshIco1_pairwiseDisjoint hN hM hne) hi.2.2 hj.2.2
  exact Prod.ext h1 (Prod.ext h2 h3)

private lemma meshIco1_iUnion {N : ℝ} {M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    (⋃ k : Fin (2 * M), meshIco1 N M k) = Set.Ico (-N) N := by
  have hh : 0 < N / (M : ℝ) := div_pos hN (Nat.cast_pos.mpr hM)
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  ext t
  simp only [Set.mem_iUnion, meshIco1, Set.mem_Ico]
  constructor
  · rintro ⟨k, hk1, hk2⟩
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) * (N / (M : ℝ)) := mul_nonneg (Nat.cast_nonneg _) hh.le
    have hkle : ((k.1 + 1 : ℕ) : ℝ) ≤ (2 * M : ℕ) := by exact_mod_cast k.2
    have htop : -N + ((k.1 + 1 : ℕ) : ℝ) * (N / (M : ℝ)) ≤ N := by
      have hmul := mul_le_mul_of_nonneg_right hkle hh.le
      have h2M : ((2 * M : ℕ) : ℝ) * (N / (M : ℝ)) = 2 * N := by push_cast; field_simp [hMne]
      linarith
    exact ⟨by linarith, lt_of_lt_of_le hk2 htop⟩
  · rintro ⟨ht1, ht2⟩
    set n : ℤ := ⌊(t + N) / (N / (M : ℝ))⌋
    have hn0 : 0 ≤ n := Int.floor_nonneg.mpr (div_nonneg (by linarith) hh.le)
    have hlt2M : (t + N) / (N / (M : ℝ)) < (2 * M : ℝ) := by
      rw [div_lt_iff₀ hh]
      have h2M : (2 * (M : ℝ)) * (N / (M : ℝ)) = 2 * N := by field_simp [hMne]
      linarith
    have hn_lt : n < (2 * M : ℤ) := by
      have h1 : (n : ℝ) ≤ (t + N) / (N / (M : ℝ)) := Int.floor_le _
      have h2 : (n : ℝ) < ((2 * M : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    refine ⟨⟨n.toNat, by omega⟩, ?_, ?_⟩
    · have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
      rw [hcast]
      have hmul : (n : ℝ) * (N / (M : ℝ)) ≤ t + N := (le_div_iff₀ hh).mp (Int.floor_le _)
      linarith
    · have hcast : (((n.toNat + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by
        push_cast; rw [show (n.toNat : ℝ) = (n : ℝ) by exact_mod_cast Int.toNat_of_nonneg hn0]
      rw [hcast]
      have hmul : t + N < ((n : ℝ) + 1) * (N / (M : ℝ)) := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
      linarith

private lemma meshCell3_iUnion_ae_eq_cube3 {N : ℝ} {M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    (⋃ j : MeshCell M, meshCell3 N M j) =ᵐ[volume] cube3 N := by
  have hU : (⋃ j : MeshCell M, meshCell3 N M j) =
      Set.Ico (-N) N ×ˢ (Set.Ico (-N) N ×ˢ Set.Ico (-N) N) := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_iUnion, meshCell3, Set.mem_prod]
    constructor
    · rintro ⟨⟨i, j, k⟩, hx, hy, hz⟩
      rw [← meshIco1_iUnion hN hM]
      exact ⟨Set.mem_iUnion.mpr ⟨i, hx⟩, Set.mem_iUnion.mpr ⟨j, hy⟩, Set.mem_iUnion.mpr ⟨k, hz⟩⟩
    · rintro ⟨hx, hy, hz⟩
      rw [← meshIco1_iUnion hN hM] at hx hy hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
      exact ⟨(i, j, k), hi, hj, hk⟩
  rw [hU]
  unfold cube3
  have h1 : (Set.Ico (-N) N : Set ℝ) =ᵐ[volume] Set.Icc (-N) N := Ico_ae_eq_Icc
  have h2 : (Set.Ico (-N) N ×ˢ Set.Ico (-N) N : Set (ℝ × ℝ)) =ᵐ[volume]
      Set.Icc (-N) N ×ˢ Set.Icc (-N) N := by
    rw [Measure.volume_eq_prod]; exact ae_eq_set_prod h1 h1
  rw [Measure.volume_eq_prod]; exact ae_eq_set_prod h1 h2

private lemma meshIdx1_of_mem {N : ℝ} {M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {k : Fin (2 * M)} {t : ℝ} (ht : t ∈ meshIco1 N M k) :
    meshIdx1 N M hM t = k := by
  have hh : 0 < N / (M : ℝ) := div_pos hN (Nat.cast_pos.mpr hM)
  have hfl : ⌊(t + N) / (N / (M : ℝ))⌋ = (k.1 : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hh]; push_cast; linarith [ht.1]
    · rw [div_lt_iff₀ hh]
      have ht2 : t < -N + ((k.1 : ℝ) + 1) * (N / (M : ℝ)) := by
        simpa only [Nat.cast_add, Nat.cast_one] using ht.2
      push_cast; linarith
  ext
  simp only [meshIdx1, hfl, Int.toNat_natCast]
  exact min_eq_right (Nat.le_sub_one_of_lt k.2)

private lemma meshCellIdx_of_mem {N : ℝ} {M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {j : MeshCell M} {x : Vec3} (hx : x ∈ meshCell3 N M j) :
    meshCellIdx N M hM x = j :=
  Prod.ext (meshIdx1_of_mem hN hM hx.1)
    (Prod.ext (meshIdx1_of_mem hN hM hx.2.1) (meshIdx1_of_mem hN hM hx.2.2))

private lemma meshCellIdx_origin {N : ℝ} {M : ℕ} (hN : 0 < N) (hM : 0 < M) (j : MeshCell M) :
    meshCellIdx N M hM (meshCellOrigin N M j) = j := by
  have hh : 0 < N / (M : ℝ) := div_pos hN (Nat.cast_pos.mpr hM)
  have h1d : ∀ k : Fin (2 * M), meshIdx1 N M hM (-N + (k.1 : ℝ) * (N / (M : ℝ))) = k := fun k =>
    meshIdx1_of_mem hN hM ⟨le_rfl, by push_cast; nlinarith⟩
  exact Prod.ext (h1d j.1) (Prod.ext (h1d j.2.1) (h1d j.2.2))

private lemma meshCellOrigin_mem_cube3 {N : ℝ} {M : ℕ} (hN : 0 < N) (hM : 0 < M) (j : MeshCell M) :
    meshCellOrigin N M j ∈ cube3 N := by
  have hh : 0 < N / (M : ℝ) := div_pos hN (Nat.cast_pos.mpr hM)
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  have h1d : ∀ k : Fin (2 * M), -N + (k.1 : ℝ) * (N / (M : ℝ)) ∈ Set.Icc (-N) N := fun k => by
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) * (N / (M : ℝ)) := mul_nonneg (Nat.cast_nonneg _) hh.le
    have hkle : (k.1 : ℝ) ≤ (2 * M : ℕ) := by exact_mod_cast k.2.le
    have hmul := mul_le_mul_of_nonneg_right hkle hh.le
    have h2M : ((2 * M : ℕ) : ℝ) * (N / (M : ℝ)) = 2 * N := by push_cast; field_simp [hMne]
    exact ⟨by linarith, by linarith⟩
  exact ⟨h1d j.1, h1d j.2.1, h1d j.2.2⟩

private lemma dist_meshCellOrigin_le {N : ℝ} {M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {u : Vec3} (hu : u ∈ cube3 N) :
    dist (meshCellOrigin N M (meshCellIdx N M hM u)) u ≤ N / (M : ℝ) := by
  have hh : 0 < N / (M : ℝ) := div_pos hN (Nat.cast_pos.mpr hM)
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  have h1d : ∀ (t : ℝ), t ∈ Set.Icc (-N) N →
      |(-N + ((meshIdx1 N M hM t).1 : ℝ) * (N / (M : ℝ))) - t| ≤ N / (M : ℝ) := by
    intro t ht
    by_cases ht_lt : t < N
    · have ht_mem : t ∈ ⋃ k : Fin (2 * M), meshIco1 N M k := by
        rw [meshIco1_iUnion hN hM]; exact ⟨ht.1, ht_lt⟩
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ht_mem
      rw [meshIdx1_of_mem hN hM hk]
      have hlo : 0 ≤ t - (-N + (k.1 : ℝ) * (N / (M : ℝ))) := by linarith [hk.1]
      have hhi : t - (-N + (k.1 : ℝ) * (N / (M : ℝ))) ≤ N / (M : ℝ) := by
        have hk2 : t < -N + ((k.1 : ℝ) + 1) * (N / (M : ℝ)) := by
          simpa only [Nat.cast_add, Nat.cast_one] using hk.2
        linarith
      rw [abs_sub_comm, abs_of_nonneg hlo]; exact hhi
    · have ht_eq : t = N := le_antisymm ht.2 (not_lt.mp ht_lt)
      rw [ht_eq]
      have hfl : ⌊(N + N) / (N / (M : ℝ))⌋ = (2 * M : ℤ) := by
        have h2M : (N + N) / (N / (M : ℝ)) = ((2 * M : ℤ) : ℝ) := by
          push_cast; field_simp [hMne, ne_of_gt hN]; ring
        rw [h2M, Int.floor_intCast]
      have hidx_val : (meshIdx1 N M hM N).1 = 2 * M - 1 := by
        simp only [meshIdx1, hfl]
        have : (2 * M : ℤ).toNat = 2 * M := by omega
        rw [this]; omega
      rw [hidx_val]
      have hcast : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
        have hge : 1 ≤ 2 * M := by omega
        rw [Nat.cast_sub hge]; push_cast; ring
      rw [hcast]
      have hval : -N + (2 * (M : ℝ) - 1) * (N / (M : ℝ)) - N = -(N / (M : ℝ)) := by
        field_simp [hMne]; ring
      rw [hval, abs_neg, abs_of_pos hh]
  rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff]
  exact ⟨by rw [Real.dist_eq]; exact h1d u.1 hu.1,
         by rw [Real.dist_eq]; exact h1d u.2.1 hu.2.1,
         by rw [Real.dist_eq]; exact h1d u.2.2 hu.2.2⟩

private lemma norm3_sub_meshCellOrigin_le {N : ℝ} {M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {j : MeshCell M} {x : Vec3} (hx : x ∈ meshCell3 N M j) :
    norm3 (sub3 x (meshCellOrigin N M j)) ≤ Real.sqrt 3 * (N / (M : ℝ)) := by
  have hh : 0 < N / (M : ℝ) := div_pos hN (Nat.cast_pos.mpr hM)
  have h1d : ∀ (k : Fin (2 * M)) (t : ℝ), t ∈ meshIco1 N M k →
      (t - (-N + (k.1 : ℝ) * (N / (M : ℝ)))) ^ 2 ≤ (N / (M : ℝ)) ^ 2 := by
    intro k t ht
    have hlo : 0 ≤ t - (-N + (k.1 : ℝ) * (N / (M : ℝ))) := by linarith [ht.1]
    have hhi : t - (-N + (k.1 : ℝ) * (N / (M : ℝ))) ≤ N / (M : ℝ) := by
      have ht2 : t < -N + ((k.1 : ℝ) + 1) * (N / (M : ℝ)) := by
        simpa only [Nat.cast_add, Nat.cast_one] using ht.2
      linarith
    exact pow_le_pow_left₀ hlo hhi 2
  have h1 := h1d j.1 x.1 hx.1
  have h2 := h1d j.2.1 x.2.1 hx.2.1
  have h3 := h1d j.2.2 x.2.2 hx.2.2
  unfold norm3 normSq3 dot3 sub3 meshCellOrigin
  dsimp only
  calc Real.sqrt ((x.1 - (-N + ↑j.1.val * (N / ↑M))) * (x.1 - (-N + ↑j.1.val * (N / ↑M))) +
        (x.2.1 - (-N + ↑j.2.1.val * (N / ↑M))) * (x.2.1 - (-N + ↑j.2.1.val * (N / ↑M))) +
        (x.2.2 - (-N + ↑j.2.2.val * (N / ↑M))) * (x.2.2 - (-N + ↑j.2.2.val * (N / ↑M))))
      ≤ Real.sqrt (3 * (N / (M : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [h1, h2, h3])
    _ = Real.sqrt 3 * (N / (M : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hh.le]

/-- **Exact cell-partition integration identity:** for any `F : MeshCell M → ℝ`, integrating the
piecewise-constant function `x ↦ F (meshCellIdx N M hM x)` over `cube3 N` equals
`(N / M)³ * ∑ j : MeshCell M, F j`. -/
theorem sec4_integral_cube3_eq_mesh_sum {N : ℝ} {M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (F : MeshCell M → ℝ) :
    (∫ x in cube3 N, F (meshCellIdx N M hM x)) = (N / (M : ℝ)) ^ 3 * ∑ j : MeshCell M, F j := by
  have hh : 0 ≤ (N / (M : ℝ)) ^ 3 := pow_nonneg (div_nonneg hN.le (Nat.cast_nonneg M)) 3
  rw [← setIntegral_congr_set (meshCell3_iUnion_ae_eq_cube3 hN hM)]
  have hU_eq : (⋃ j : MeshCell M, meshCell3 N M j) =
      ⋃ j ∈ (Finset.univ : Finset (MeshCell M)), meshCell3 N M j := by simp
  rw [hU_eq, integral_biUnion_finset Finset.univ
    (fun j _ => meshCell3_measurable N M j)
    (fun i _ j _ hij => meshCell3_pairwiseDisjoint hN hM hij)
    (fun j _ => by
      have hcongr : Set.EqOn (fun x => F (meshCellIdx N M hM x)) (fun _ => F j) (meshCell3 N M j) :=
        fun x hx => congrArg F (meshCellIdx_of_mem hN hM hx)
      rw [integrableOn_congr_fun hcongr (meshCell3_measurable N M j)]
      exact integrableOn_const (hs := by rw [meshCell3_volume hN hM]; exact ENNReal.ofReal_ne_top))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcongr : Set.EqOn (fun x => F (meshCellIdx N M hM x)) (fun _ => F j) (meshCell3 N M j) :=
    fun x hx => congrArg F (meshCellIdx_of_mem hN hM hx)
  rw [setIntegral_congr_fun (meshCell3_measurable N M j) hcongr, setIntegral_const,
    Measure.real, meshCell3_volume hN hM, ENNReal.toReal_ofReal hh, smul_eq_mul]

/-- **Exact piecewise-constant continuum Eq. (4.4) at every finite mesh size `M ≥ 1`:**
Transfers `sec4_lattice_weighted_eq44` (with `sec4_lattice_eq44_homogeneity` for cell volume
`v = (N / M)³`) directly into continuum Lebesgue integrals of the piecewise-constant interpolants
on `cube3 N` with ZERO discretization error. -/
theorem sec4_piecewise_const_mesh_eq44
    {N : ℝ} {M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (pairings : Finset Pairing4)
    (G_lat : MeshCell M → MeshCell M → ℝ) (hG_nn : ∀ u v, 0 ≤ G_lat u v)
    (D_lat : (Fin 4 → MeshCell M) → ℝ) (hD_nn : ∀ x, 0 ≤ D_lat x)
    (w_lat : MeshCell M → ℝ) (hw_nn : ∀ u, 0 ≤ w_lat u)
    (f_lat : Fin 4 → MeshCell M → ℝ) (hf_nn : ∀ i x, 0 ≤ f_lat i x)
    (hhuang_site : ∀ x : Fin 4 → MeshCell M,
      (∑ u : MeshCell M, w_lat u * G_lat u (x 0) * G_lat u (x 1) * G_lat u (x 2) * G_lat u (x 3)) ^ 2 ≤
        D_lat x * ∑ π ∈ pairings, ∑ u : MeshCell M, ∑ v : MeshCell M,
          w_lat u * w_lat v * G_lat u v ^ 2 * latSitePairingH G_lat x u v π) :
    let idx := meshCellIdx N M hM
    let G_pw : Vec3 → Vec3 → ℝ := fun u v => G_lat (idx u) (idx v)
    let D_pw : Vec3 → Vec3 → Vec3 → Vec3 → ℝ := fun x1 x2 x3 x4 =>
      D_lat ![idx x1, idx x2, idx x3, idx x4]
    let w_pw : Vec3 → ℝ := fun u => w_lat (idx u)
    let f_pw : Fin 4 → Vec3 → ℝ := fun i x => f_lat i (idx x)
    let F_pw : Fin 4 → Vec3 → ℝ := fun i u => ∫ x in cube3 N, G_pw u x * f_pw i x
    (∫ u in cube3 N, w_pw u * ∏ i : Fin 4, F_pw i u) ^ 2 ≤
      (∫ x4 in cube3 N, ∫ u in cube3 N ×ˢ (cube3 N ×ˢ cube3 N),
        D_pw u.1 u.2.1 u.2.2 x4 * (f_pw 0 u.1 * f_pw 1 u.2.1 * f_pw 2 u.2.2 * f_pw 3 x4)) *
      (∑ π ∈ pairings, ∫ u in cube3 N, ∫ v in cube3 N,
        w_pw u * w_pw v * (G_pw u v) ^ 2 * contPairingH F_pw u v π) := by
  intro idx G_pw D_pw w_pw f_pw F_pw
  set v : ℝ := (N / (M : ℝ)) ^ 3
  have hv : 0 < v := pow_pos (div_pos hN (Nat.cast_pos.mpr hM)) 3
  have hlat := sec4_lattice_weighted_eq44 pairings G_lat hG_nn D_lat hD_nn w_lat hw_nn f_lat hf_nn hhuang_site
  have hhom := sec4_lattice_eq44_homogeneity pairings G_lat D_lat w_lat f_lat 1 v one_pos hv hlat
  dsimp only at hhom
  have hF_eq : ∀ (i : Fin 4) (u : Vec3), F_pw i u = v * latConv G_lat (f_lat i) (idx u) := fun i u => by
    dsimp only [F_pw, G_pw, f_pw]
    exact sec4_integral_cube3_eq_mesh_sum hN hM (fun k => G_lat (idx u) k * f_lat i k)
  have hlhs_eq : (∫ u in cube3 N, w_pw u * ∏ i : Fin 4, F_pw i u) =
      ∑ j : MeshCell M, (v * w_lat j) *
        latConv (fun a b => (1 : ℝ) ^ 2 * G_lat a b) (fun x => v * f_lat 0 x) j *
        latConv (fun a b => (1 : ℝ) ^ 2 * G_lat a b) (fun x => v * f_lat 1 x) j *
        latConv (fun a b => (1 : ℝ) ^ 2 * G_lat a b) (fun x => v * f_lat 2 x) j *
        latConv (fun a b => (1 : ℝ) ^ 2 * G_lat a b) (fun x => v * f_lat 3 x) j := by
    have hcongr : (fun u : Vec3 => w_pw u * ∏ i : Fin 4, F_pw i u) =
        fun u => w_lat (idx u) * (v * latConv G_lat (f_lat 0) (idx u)) *
          (v * latConv G_lat (f_lat 1) (idx u)) * (v * latConv G_lat (f_lat 2) (idx u)) *
          (v * latConv G_lat (f_lat 3) (idx u)) := by
      ext u; rw [Fin.prod_univ_four, hF_eq, hF_eq, hF_eq, hF_eq]; dsimp only [w_pw]; ring
    rw [hcongr, sec4_integral_cube3_eq_mesh_sum hN hM
      (fun j => w_lat j * (v * latConv G_lat (f_lat 0) j) * (v * latConv G_lat (f_lat 1) j) *
        (v * latConv G_lat (f_lat 2) j) * (v * latConv G_lat (f_lat 3) j)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlc : ∀ i, latConv (fun a b => (1 : ℝ) ^ 2 * G_lat a b) (fun x => v * f_lat i x) j =
        v * latConv G_lat (f_lat i) j := fun i => by
      unfold latConv; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hlc 0, hlc 1, hlc 2, hlc 3]; ring
  have hD_eq : (∫ x4 in cube3 N, ∫ u in cube3 N ×ˢ (cube3 N ×ˢ cube3 N),
        D_pw u.1 u.2.1 u.2.2 x4 * (f_pw 0 u.1 * f_pw 1 u.2.1 * f_pw 2 u.2.2 * f_pw 3 x4)) =
      ∑ x : Fin 4 → MeshCell M, ((1 : ℝ) ^ 4 * D_lat x) * ∏ i : Fin 4, (v * f_lat i (x i)) := by
    have hmeas_idx : Measurable idx := measurable_meshCellIdx N M hM
    have : IsFiniteMeasure (volume.restrict (cube3 N)) := ⟨by simp [cube3_volume hN.le]⟩
    have hinner : ∀ x4 : Vec3,
        (∫ u in cube3 N ×ˢ (cube3 N ×ˢ cube3 N),
          D_pw u.1 u.2.1 u.2.2 x4 * (f_pw 0 u.1 * f_pw 1 u.2.1 * f_pw 2 u.2.2 * f_pw 3 x4)) =
        v ^ 3 * ∑ j1 : MeshCell M, ∑ j2 : MeshCell M, ∑ j3 : MeshCell M,
          D_lat ![j1, j2, j3, idx x4] * (f_lat 0 j1 * f_lat 1 j2 * f_lat 2 j3 * f_lat 3 (idx x4)) := by
      intro x4
      have hint3 : Integrable (fun u : Vec3 × (Vec3 × Vec3) =>
          D_pw u.1 u.2.1 u.2.2 x4 * (f_pw 0 u.1 * f_pw 1 u.2.1 * f_pw 2 u.2.2 * f_pw 3 x4))
          ((volume.restrict (cube3 N)).prod ((volume.restrict (cube3 N)).prod (volume.restrict (cube3 N)))) := by
        let Φ3 : MeshCell M × (MeshCell M × MeshCell M) → ℝ := fun q =>
          D_lat ![q.1, q.2.1, q.2.2, idx x4] * (f_lat 0 q.1 * f_lat 1 q.2.1 * f_lat 2 q.2.2 * f_lat 3 (idx x4))
        have hcomp : Measurable (fun u : Vec3 × (Vec3 × Vec3) => Φ3 (idx u.1, idx u.2.1, idx u.2.2)) :=
          (measurable_of_countable (f := Φ3)).comp ((hmeas_idx.comp measurable_fst).prodMk
            ((hmeas_idx.comp (measurable_fst.comp measurable_snd)).prodMk
              (hmeas_idx.comp (measurable_snd.comp measurable_snd))))
        obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ q : MeshCell M × (MeshCell M × MeshCell M), ‖Φ3 q‖ ≤ B :=
          ⟨∑ q : MeshCell M × (MeshCell M × MeshCell M), ‖Φ3 q‖,
            fun q => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ q)⟩
        exact (integrable_const B).mono' hcomp.aestronglyMeasurable
          (Eventually.of_forall fun u => hB (idx u.1, idx u.2.1, idx u.2.2))
      have hprod_rest : volume.restrict (cube3 N ×ˢ (cube3 N ×ˢ cube3 N)) =
          (volume.restrict (cube3 N)).prod ((volume.restrict (cube3 N)).prod (volume.restrict (cube3 N))) := by
        rw [Measure.prod_restrict, Measure.prod_restrict]; rfl
      rw [hprod_rest, integral_prod _ hint3]
      have hstep1 : ∀ u1 : Vec3,
          (∫ u23 : Vec3 × Vec3,
            D_pw u1 u23.1 u23.2 x4 * (f_pw 0 u1 * f_pw 1 u23.1 * f_pw 2 u23.2 * f_pw 3 x4)
            ∂((volume.restrict (cube3 N)).prod (volume.restrict (cube3 N)))) =
          v ^ 2 * ∑ j2 : MeshCell M, ∑ j3 : MeshCell M,
            D_lat ![idx u1, j2, j3, idx x4] * (f_lat 0 (idx u1) * f_lat 1 j2 * f_lat 2 j3 * f_lat 3 (idx x4)) := by
        intro u1
        have hint2 : Integrable (fun u23 : Vec3 × Vec3 =>
            D_pw u1 u23.1 u23.2 x4 * (f_pw 0 u1 * f_pw 1 u23.1 * f_pw 2 u23.2 * f_pw 3 x4))
            ((volume.restrict (cube3 N)).prod (volume.restrict (cube3 N))) := by
          let Φ2 : MeshCell M × MeshCell M → ℝ := fun q =>
            D_lat ![idx u1, q.1, q.2, idx x4] * (f_lat 0 (idx u1) * f_lat 1 q.1 * f_lat 2 q.2 * f_lat 3 (idx x4))
          have hm2 : Measurable (fun u23 : Vec3 × Vec3 => Φ2 (idx u23.1, idx u23.2)) :=
            (measurable_of_countable (f := Φ2)).comp ((hmeas_idx.comp measurable_fst).prodMk (hmeas_idx.comp measurable_snd))
          obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ q : MeshCell M × MeshCell M, ‖Φ2 q‖ ≤ B :=
            ⟨∑ q : MeshCell M × MeshCell M, ‖Φ2 q‖,
              fun q => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ q)⟩
          exact (integrable_const B).mono' hm2.aestronglyMeasurable
            (Eventually.of_forall fun u23 => hB (idx u23.1, idx u23.2))
        rw [integral_prod _ hint2]
        have hinner3 : ∀ u2 : Vec3,
            (∫ u3 in cube3 N, D_pw u1 u2 u3 x4 * (f_pw 0 u1 * f_pw 1 u2 * f_pw 2 u3 * f_pw 3 x4)) =
            v * ∑ j3 : MeshCell M,
              D_lat ![idx u1, idx u2, j3, idx x4] * (f_lat 0 (idx u1) * f_lat 1 (idx u2) * f_lat 2 j3 * f_lat 3 (idx x4)) :=
          fun u2 => sec4_integral_cube3_eq_mesh_sum hN hM
            (fun j3 => D_lat ![idx u1, idx u2, j3, idx x4] * (f_lat 0 (idx u1) * f_lat 1 (idx u2) * f_lat 2 j3 * f_lat 3 (idx x4)))
        simp_rw [hinner3, integral_const_mul]
        rw [sec4_integral_cube3_eq_mesh_sum hN hM
          (fun j2 => ∑ j3 : MeshCell M,
            D_lat ![idx u1, j2, j3, idx x4] * (f_lat 0 (idx u1) * f_lat 1 j2 * f_lat 2 j3 * f_lat 3 (idx x4)))]
        ring
      simp_rw [hstep1, integral_const_mul]
      rw [sec4_integral_cube3_eq_mesh_sum hN hM
        (fun j1 => ∑ j2 : MeshCell M, ∑ j3 : MeshCell M,
          D_lat ![j1, j2, j3, idx x4] * (f_lat 0 j1 * f_lat 1 j2 * f_lat 2 j3 * f_lat 3 (idx x4)))]
      ring
    simp_rw [hinner, integral_const_mul]
    rw [sec4_integral_cube3_eq_mesh_sum hN hM
      (fun j4 => ∑ j1 : MeshCell M, ∑ j2 : MeshCell M, ∑ j3 : MeshCell M,
        D_lat ![j1, j2, j3, j4] * (f_lat 0 j1 * f_lat 1 j2 * f_lat 2 j3 * f_lat 3 j4))]
    let e4 : (Fin 4 → MeshCell M) ≃ MeshCell M × (MeshCell M × (MeshCell M × MeshCell M)) :=
      { toFun := fun x => (x 3, (x 0, (x 1, x 2)))
        invFun := fun q => ![q.2.1, q.2.2.1, q.2.2.2, q.1]
        left_inv := fun x => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [Fintype.sum_equiv e4 _ (fun q => ((1 : ℝ) ^ 4 * D_lat ![q.2.1, q.2.2.1, q.2.2.2, q.1]) *
        ((v * f_lat 0 q.2.1) * (v * f_lat 1 q.2.2.1) * (v * f_lat 2 q.2.2.2) * (v * f_lat 3 q.1)))
      (fun x => by
        change ((1 : ℝ) ^ 4 * D_lat x) * ∏ i : Fin 4, (v * f_lat i (x i)) =
          ((1 : ℝ) ^ 4 * D_lat ![x 0, x 1, x 2, x 3]) *
            ((v * f_lat 0 (x 0)) * (v * f_lat 1 (x 1)) * (v * f_lat 2 (x 2)) * (v * f_lat 3 (x 3)))
        rw [Fin.prod_univ_four]
        have hx : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
        rw [hx])]
    have hsum_unroll :
        (∑ q : MeshCell M × (MeshCell M × (MeshCell M × MeshCell M)),
          ((1 : ℝ) ^ 4 * D_lat ![q.2.1, q.2.2.1, q.2.2.2, q.1]) *
            ((v * f_lat 0 q.2.1) * (v * f_lat 1 q.2.2.1) * (v * f_lat 2 q.2.2.2) * (v * f_lat 3 q.1))) =
        ∑ j4 : MeshCell M, ∑ j1 : MeshCell M, ∑ j2 : MeshCell M, ∑ j3 : MeshCell M,
          ((1 : ℝ) ^ 4 * D_lat ![j1, j2, j3, j4]) *
            ((v * f_lat 0 j1) * (v * f_lat 1 j2) * (v * f_lat 2 j3) * (v * f_lat 3 j4)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j4 _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j1 _ => Fintype.sum_prod_type _
    rw [hsum_unroll, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j4 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j2 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j3 _ => ?_
    ring
  have hR_eq : (∑ π ∈ pairings, ∫ u in cube3 N, ∫ v' in cube3 N,
        w_pw u * w_pw v' * (G_pw u v') ^ 2 * contPairingH F_pw u v' π) =
      ∑ π ∈ pairings, ∑ j : MeshCell M, ∑ k : MeshCell M,
        (v * w_lat j) * (v * w_lat k) * ((1 : ℝ) ^ 2 * G_lat j k) ^ 2 *
          latPairingH (fun a b => (1 : ℝ) ^ 2 * G_lat a b) (fun i x => v * f_lat i x) j k π := by
    refine Finset.sum_congr rfl fun π _ => ?_
    have hH_eq : ∀ u v' : Vec3,
        contPairingH F_pw u v' π =
          latPairingH (fun a b => (1 : ℝ) ^ 2 * G_lat a b) (fun i x => v * f_lat i x) (idx u) (idx v') π := by
      intro u v'
      have hlc : ∀ i x, v * latConv G_lat (f_lat i) x =
          latConv (fun a b => (1 : ℝ) ^ 2 * G_lat a b) (fun y => v * f_lat i y) x := fun i x => by
        unfold latConv; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      cases π <;> simp only [contPairingH, contH, latPairingH, latH, hF_eq, hlc]
    have hinner : ∀ u : Vec3,
        (∫ v' in cube3 N, w_pw u * w_pw v' * (G_pw u v') ^ 2 * contPairingH F_pw u v' π) =
        v * ∑ k : MeshCell M, w_lat (idx u) * w_lat k * (G_lat (idx u) k) ^ 2 *
          latPairingH (fun a b => (1 : ℝ) ^ 2 * G_lat a b) (fun i x => v * f_lat i x) (idx u) k π := by
      intro u
      have hcongr : (fun v' => w_pw u * w_pw v' * (G_pw u v') ^ 2 * contPairingH F_pw u v' π) =
          fun v' => w_lat (idx u) * w_lat (idx v') * (G_lat (idx u) (idx v')) ^ 2 *
            latPairingH (fun a b => (1 : ℝ) ^ 2 * G_lat a b) (fun i x => v * f_lat i x) (idx u) (idx v') π := by
        ext v'; rw [hH_eq]
      rw [hcongr]
      exact sec4_integral_cube3_eq_mesh_sum hN hM
        (fun k => w_lat (idx u) * w_lat k * (G_lat (idx u) k) ^ 2 *
          latPairingH (fun a b => (1 : ℝ) ^ 2 * G_lat a b) (fun i x => v * f_lat i x) (idx u) k π)
    simp_rw [hinner, integral_const_mul]
    rw [sec4_integral_cube3_eq_mesh_sum hN hM
      (fun j => ∑ k : MeshCell M, w_lat j * w_lat k * (G_lat j k) ^ 2 *
        latPairingH (fun a b => (1 : ℝ) ^ 2 * G_lat a b) (fun i x => v * f_lat i x) j k π)]
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hlhs_eq, hD_eq, hR_eq]
  exact hhom

/-! #### Part 2: Translation-Invariant Mesh Convergence (Uniform Convolutions & Two-Variable `L¹`) -/

/-- On a finite-volume cube `cube3 R`, strong `L²` convergence implies strong `L¹` convergence
by Cauchy–Schwarz (`|a| ≤ (a² + δ²) / (2δ)`). -/
theorem sec4_L1_tendsto_of_L2_tendsto {R : ℝ} (hR : 0 < R)
    (G_n : ℕ → Vec3 → ℝ) (G : Vec3 → ℝ)
    (hGn_int : ∀ n, IntegrableOn (fun u => (G_n n u - G u) ^ 2) (cube3 R) volume)
    (hGn_meas : ∀ n, AEStronglyMeasurable (G_n n) (volume.restrict (cube3 R)))
    (hG_meas : AEStronglyMeasurable G (volume.restrict (cube3 R)))
    (hL2 : Tendsto (fun n => ∫ u in cube3 R, (G_n n u - G u) ^ 2) atTop (nhds 0)) :
    Tendsto (fun n => ∫ u in cube3 R, |G_n n u - G u|) atTop (nhds 0) := by
  have hvol_pos : 0 < (2 * R) ^ 3 := by positivity
  have hvol_eq : volume (cube3 R) = ENNReal.ofReal ((2 * R) ^ 3) := cube3_volume hR.le
  have hvol_ne : volume (cube3 R) ≠ ⊤ := cube3_volume_ne_top hR.le
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (2 * (2 * R) ^ 3)
  have hδ : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hL2) (δ * ε / 2) (by positivity)
  refine ⟨N₀, fun n hn => ?_⟩
  have hL2n : ∫ u in cube3 R, (G_n n u - G u) ^ 2 < δ * ε / 2 := by
    have h1 := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
    exact h1
  have hpt_le : ∀ u : Vec3, |G_n n u - G u| ≤ (1 / (2 * δ)) * ((G_n n u - G u) ^ 2 + δ ^ 2) := by
    intro u
    have hle : 2 * δ * |G_n n u - G u| ≤ (G_n n u - G u) ^ 2 + δ ^ 2 := by
      nlinarith [sq_nonneg (|G_n n u - G u| - δ), sq_abs (G_n n u - G u)]
    have hdiv := div_le_div_of_nonneg_right hle (show 0 ≤ 2 * δ by positivity)
    have hcancel : 2 * δ * |G_n n u - G u| / (2 * δ) = |G_n n u - G u| := by field_simp [ne_of_gt hδ]
    linarith [show 1 / (2 * δ) * ((G_n n u - G u) ^ 2 + δ ^ 2) =
      ((G_n n u - G u) ^ 2 + δ ^ 2) / (2 * δ) by ring]
  have hsum_int : IntegrableOn (fun u => (G_n n u - G u) ^ 2 + δ ^ 2) (cube3 R) volume :=
    (hGn_int n).add (integrableOn_const (C := δ ^ 2) (hs := hvol_ne))
  have hint_abs : IntegrableOn (fun u => |G_n n u - G u|) (cube3 R) volume :=
    (hsum_int.const_mul (1 / (2 * δ))).mono'
      (continuous_abs.comp_aestronglyMeasurable ((hGn_meas n).sub hG_meas))
      (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt_le u)
  have hbound : ∫ u in cube3 R, |G_n n u - G u| ≤
      (1 / (2 * δ)) * ((∫ u in cube3 R, (G_n n u - G u) ^ 2) + δ ^ 2 * (2 * R) ^ 3) := by
    have hmono := setIntegral_mono_on hint_abs (hsum_int.const_mul (1 / (2 * δ)))
      (cube3_measurableSet R) (fun u _ => hpt_le u)
    rw [integral_const_mul, integral_add (hGn_int n) (integrableOn_const (hs := hvol_ne)),
      setIntegral_const, Measure.real, hvol_eq, ENNReal.toReal_ofReal hvol_pos.le, smul_eq_mul] at hmono
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have h1 : (1 / (2 * δ)) * (∫ u in cube3 R, (G_n n u - G u) ^ 2) < ε / 4 := by
    have hm := mul_lt_mul_of_pos_left hL2n (show 0 < 1 / (2 * δ) by positivity)
    have hsimp : 1 / (2 * δ) * (δ * ε / 2) = ε / 4 := by field_simp [ne_of_gt hδ]; norm_num
    linarith
  have h2 : (1 / (2 * δ)) * (δ ^ 2 * (2 * R) ^ 3) = ε / 4 := by
    have h1 : (1 / (2 * δ)) * (δ ^ 2 * (2 * R) ^ 3) = (δ * (2 * R) ^ 3) / 2 := by
      field_simp [ne_of_gt hδ]
    rw [h1]; dsimp only [δ]; field_simp [ne_of_gt hvol_pos]; norm_num
  linarith

/-- **`L¹` translation continuity on `cube3 (2 * N)`:** if `H` is integrable on `cube3 (2 * N + 1)`,
then `sup_{norm3 t < δ} ∫_{cube3 (2 * N)} |H (z + t) - H z| dz → 0` as `δ → 0`. -/
theorem sec4_L1_translation_uniform_small {N : ℝ} (hN : 0 < N)
    (H : Vec3 → ℝ) (hH : IntegrableOn H (cube3 (2 * N + 1)) volume) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ t : Vec3, norm3 t < δ →
        (∫ z in cube3 (2 * N), |H (add3 z t) - H z|) < ε := by
  intro ε hε
  let H₀ : Vec3 → ℝ := Set.indicator (cube3 (2 * N + 1)) H
  have hH₀_int : Integrable H₀ volume := (integrable_indicator_iff (cube3_measurableSet (2 * N + 1))).mpr hH
  obtain ⟨g, hg_supp, hg_L1, hg_cont, hg_int⟩ :=
    hH₀_int.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 4 by positivity)
  have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  have hvol_2N : volume (cube3 (2 * N)) = ENNReal.ofReal ((4 * N) ^ 3) := by
    rw [cube3_volume (by linarith)]; congr 1; ring
  have hvol_2N_ne : volume (cube3 (2 * N)) ≠ ⊤ := cube3_volume_ne_top (by linarith)
  set η : ℝ := ε / (4 * ((4 * N) ^ 3 + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp hg_uc η hη
  refine ⟨min δ₀ 1, lt_min hδ₀_pos one_pos, min_le_right _ _, fun t ht => ?_⟩
  have ht_δ₀ : norm3 t < δ₀ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_1 : norm3 t < 1 := lt_of_lt_of_le ht (min_le_right _ _)
  have hcoord : |t.1| ≤ norm3 t ∧ |t.2.1| ≤ norm3 t ∧ |t.2.2| ≤ norm3 t := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))
  have hshift_in : ∀ z ∈ cube3 (2 * N), add3 z t ∈ cube3 (2 * N + 1) := fun z hz =>
    add3_mem_cube3_plus1 hz (lt_of_le_of_lt hcoord.1 ht_1) (lt_of_le_of_lt hcoord.2.1 ht_1)
      (lt_of_le_of_lt hcoord.2.2 ht_1)
  have hsub_in : cube3 (2 * N) ⊆ cube3 (2 * N + 1) := fun z hz => by
    simp only [cube3, Set.mem_prod, Set.mem_Icc] at hz ⊢
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hcongr_H : Set.EqOn (fun z => |H (add3 z t) - H z|) (fun z => |H₀ (add3 z t) - H₀ z|) (cube3 (2 * N)) := by
    intro z hz
    simp only [H₀, Set.indicator_of_mem (hshift_in z hz), Set.indicator_of_mem (hsub_in hz)]
  rw [setIntegral_congr_fun (cube3_measurableSet (2 * N)) hcongr_H]
  have hg_close : ∀ z : Vec3, |g (add3 z t) - g z| < η := by
    intro z
    have hdist : dist (add3 z t) z < δ₀ := by
      rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_, ?_⟩
      · simpa [add3, Real.dist_eq] using lt_of_le_of_lt hcoord.1 ht_δ₀
      · simpa [add3, Real.dist_eq] using lt_of_le_of_lt hcoord.2.1 ht_δ₀
      · simpa [add3, Real.dist_eq] using lt_of_le_of_lt hcoord.2.2 ht_δ₀
    simpa [Real.dist_eq] using hδ₀ hdist
  have hmp := measurePreserving_add_right_vec3 t
  have hemb := (addRightEquivVec3 t).measurableEmbedding
  have hbase_int : Integrable (fun z : Vec3 => |H₀ z - g z|) volume := (hH₀_int.sub hg_int).abs
  have hshift_int : Integrable (fun z : Vec3 => |H₀ (add3 z t) - g (add3 z t)|) volume :=
    (hmp.integrable_comp_emb hemb).mpr hbase_int
  have hshift_eq : (∫ z : Vec3, |H₀ (add3 z t) - g (add3 z t)|) = ∫ z : Vec3, |H₀ z - g z| :=
    hmp.integral_comp hemb (fun z => |H₀ z - g z|)
  have hH₀_shift : Integrable (fun z : Vec3 => H₀ (add3 z t)) volume :=
    (hmp.integrable_comp_emb hemb).mpr hH₀_int
  have htri : ∀ z ∈ cube3 (2 * N),
      |H₀ (add3 z t) - H₀ z| ≤ |H₀ (add3 z t) - g (add3 z t)| + η + |H₀ z - g z| := fun z _ => by
    have ha := abs_sub_le (H₀ (add3 z t)) (g (add3 z t)) (H₀ z)
    have hb := abs_sub_le (g (add3 z t)) (g z) (H₀ z)
    rw [abs_sub_comm (g z) (H₀ z)] at hb
    linarith [hg_close z]
  have hint_lhs : IntegrableOn (fun z : Vec3 => |H₀ (add3 z t) - H₀ z|) (cube3 (2 * N)) volume :=
    (hH₀_shift.sub hH₀_int).abs.integrableOn
  have hint_mid : IntegrableOn (fun z : Vec3 => |H₀ (add3 z t) - g (add3 z t)| + η) (cube3 (2 * N)) volume :=
    hshift_int.integrableOn.add (integrableOn_const (hs := hvol_2N_ne))
  have hint_rhs : IntegrableOn (fun z : Vec3 => |H₀ (add3 z t) - g (add3 z t)| + η + |H₀ z - g z|)
      (cube3 (2 * N)) volume :=
    hint_mid.add hbase_int.integrableOn
  have hmono := setIntegral_mono_on hint_lhs hint_rhs (cube3_measurableSet (2 * N)) htri
  rw [integral_add hint_mid hbase_int.integrableOn,
    integral_add hshift_int.integrableOn (integrableOn_const (hs := hvol_2N_ne)),
    setIntegral_const, Measure.real, hvol_2N, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hmono
  have hpart1 : (∫ z in cube3 (2 * N), |H₀ (add3 z t) - g (add3 z t)|) ≤ ε / 4 := by
    calc _ ≤ ∫ z : Vec3, |H₀ (add3 z t) - g (add3 z t)| :=
          setIntegral_le_integral hshift_int (Eventually.of_forall fun _ => abs_nonneg _)
      _ = ∫ z : Vec3, |H₀ z - g z| := hshift_eq
      _ ≤ ε / 4 := by simpa [Real.norm_eq_abs] using hg_L1
  have hpart3 : (∫ z in cube3 (2 * N), |H₀ z - g z|) ≤ ε / 4 := by
    calc _ ≤ ∫ z : Vec3, |H₀ z - g z| :=
          setIntegral_le_integral hbase_int (Eventually.of_forall fun _ => abs_nonneg _)
      _ ≤ ε / 4 := by simpa [Real.norm_eq_abs] using hg_L1
  have hpart2 : (4 * N) ^ 3 * η < ε / 4 := by
    dsimp only [η]
    rw [show (4 * N) ^ 3 * (ε / (4 * ((4 * N) ^ 3 + 1))) =
        ε * (4 * N) ^ 3 / (4 * ((4 * N) ^ 3 + 1)) by ring, div_lt_iff₀ (by positivity)]
    nlinarith [hε]
  linarith

/-- Exact shift identity linking the translation-invariant two-cell kernel `g (k - j)` to the
1-variable piecewise-constant interpolant `meshInterp1 N M g (x - meshCellOrigin N M j)`. -/
private lemma mesh_diff_eq_meshInterp1 {N : ℝ} {M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (g : (ℤ × ℤ × ℤ) → ℝ) {j k : MeshCell M} {x : Vec3} (hx : x ∈ meshCell3 N M k) :
    g ((k.1.1 : ℤ) - (j.1.1 : ℤ), (k.2.1.1 : ℤ) - (j.2.1.1 : ℤ), (k.2.2.1 : ℤ) - (j.2.2.1 : ℤ)) =
      meshInterp1 N M g (sub3 x (meshCellOrigin N M j)) := by
  have hh : 0 < N / (M : ℝ) := div_pos hN (Nat.cast_pos.mpr hM)
  have h1d : ∀ (a b : Fin (2 * M)) (t : ℝ), t ∈ meshIco1 N M b →
      ⌊(t - (-N + (a.1 : ℝ) * (N / (M : ℝ)))) / (N / (M : ℝ))⌋ = (b.1 : ℤ) - (a.1 : ℤ) := by
    intro a b t ht
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hh]; push_cast; linarith [ht.1]
    · rw [div_lt_iff₀ hh]
      have ht2 : t < -N + ((b.1 : ℝ) + 1) * (N / (M : ℝ)) := by
        simpa only [Nat.cast_add, Nat.cast_one] using ht.2
      push_cast; linarith
  unfold meshInterp1 sub3 meshCellOrigin
  dsimp only
  rw [h1d j.1 k.1 x.1 hx.1, h1d j.2.1 k.2.1 x.2.1 hx.2.1, h1d j.2.2 k.2.2 x.2.2 hx.2.2]

/-- **Uniform convergence of piecewise-constant mesh convolutions on `cube3 N`:**
For translation-invariant lattice kernels `g_n : ℤ³ → ℝ` at mesh sizes `M_n → ∞` whose 1-variable
interpolants `G_1var_n := meshInterp1 N (M_n) (g_n)` converge to an even kernel `G` in
`L¹(cube3 (2 * N))`, and any continuous test `f` vanishing outside `cube3 N`, the piecewise-constant
mesh convolutions `F_n(u)` converge **UNIFORMLY on `cube3 N`** to `F(u) = ∫_{cube3 N} G(u - x) f(x) dx`. -/
theorem sec4_mesh_conv_uniform_tendsto {N : ℝ} (hN : 0 < N)
    (M : ℕ → ℕ) (hM_pos : ∀ n, 0 < M n) (hM_top : Tendsto M atTop atTop)
    (g : ℕ → (ℤ × ℤ × ℤ) → ℝ)
    (G : Vec3 → ℝ) (hG_even : ∀ x, G (neg3 x) = G x)
    (hG_int : IntegrableOn G (cube3 (2 * N)) volume)
    (hG1_int : ∀ n, IntegrableOn (meshInterp1 N (M n) (g n)) (cube3 (2 * N)) volume)
    (hG1_L1 : Tendsto (fun n => ∫ z in cube3 (2 * N), |meshInterp1 N (M n) (g n) z - G z|) atTop (nhds 0))
    (f : Vec3 → ℝ) (hf_cont : Continuous f) (hf_supp : ∀ x : Vec3, x ∉ cube3 N → f x = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ u ∈ cube3 N,
      let idx := meshCellIdx N (M n) (hM_pos n)
      let G_pw : Vec3 → Vec3 → ℝ := fun a b =>
        g n (((idx b).1.1 : ℤ) - ((idx a).1.1 : ℤ),
             ((idx b).2.1.1 : ℤ) - ((idx a).2.1.1 : ℤ),
             ((idx b).2.2.1 : ℤ) - ((idx a).2.2.1 : ℤ))
      let f_pw : Vec3 → ℝ := fun x => f (meshCellOrigin N (M n) (idx x))
      |(∫ x in cube3 N, G_pw u x * f_pw x) - (∫ x in cube3 N, G (sub3 u x) * f x)| < ε := by
  intro ε hε
  have hcube_compact : IsCompact (cube3 N) := cube3_isCompact N
  have hf_cs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hcube_compact (fun x hx => by
      by_contra hnot; exact hx (hf_supp x hnot))
  have hf_uc : UniformContinuous f := hf_cs.uniformContinuous_of_continuous hf_cont
  obtain ⟨Mf, hMf⟩ := hcube_compact.exists_bound_of_continuousOn hf_cont.continuousOn
  set Mf' : ℝ := max Mf 1
  have hMf'_pos : 0 < Mf' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hf_bd : ∀ x : Vec3, |f x| ≤ Mf' := fun x => by
    by_cases hx : x ∈ cube3 N
    · exact le_trans (by simpa [Real.norm_eq_abs] using hMf x hx) (le_max_left _ _)
    · rw [hf_supp x hx, abs_zero]; exact hMf'_pos.le
  set IG : ℝ := ∫ z in cube3 (2 * N), |G z|
  have hIG_nn : 0 ≤ IG := integral_nonneg fun _ => abs_nonneg _
  set η : ℝ := ε / (3 * (IG + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hf_uc η hη_pos
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hG1_L1) (ε / (3 * Mf')) (by positivity)
  have ht_step : Tendsto (fun n => N / (M n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hM_top)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp ht_step) δ hδ_pos
  refine ⟨max N₁ N₂, fun n hn u hu => ?_⟩
  dsimp only
  set idx := meshCellIdx N (M n) (hM_pos n)
  set u₀ : Vec3 := meshCellOrigin N (M n) (idx u)
  have hu₀_mem : u₀ ∈ cube3 N := meshCellOrigin_mem_cube3 hN (hM_pos n) (idx u)
  have hG1_n : ∫ z in cube3 (2 * N), |meshInterp1 N (M n) (g n) z - G z| < ε / (3 * Mf') := by
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1
  have hh_lt : N / (M n : ℝ) < δ := by
    have h1 := hN₂ n (le_trans (le_max_right _ _) hn)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (div_pos hN (Nat.cast_pos.mpr (hM_pos n)))] at h1
  have hu_dist : dist u₀ u < δ := lt_of_le_of_lt (dist_meshCellOrigin_le hN (hM_pos n) hu) hh_lt
  have hfu_diff : ∀ z : Vec3, |f (add3 z u₀) - f (add3 z u)| < η := fun z => by
    have hd : dist (add3 z u₀) (add3 z u) < δ := by
      simpa [add3, Prod.dist_eq, Real.dist_eq] using hu_dist
    simpa [Real.dist_eq] using hδ hd
  -- Step A: rewrite `G_pw u x = meshInterp1 N (M n) (g n) (sub3 x u₀)` a.e. on `cube3 N`
  have hGpw_ae : (fun x : Vec3 =>
        g n (((idx x).1.1 : ℤ) - ((idx u).1.1 : ℤ),
             ((idx x).2.1.1 : ℤ) - ((idx u).2.1.1 : ℤ),
             ((idx x).2.2.1 : ℤ) - ((idx u).2.2.1 : ℤ)) * f (meshCellOrigin N (M n) (idx x))) =ᵐ[volume.restrict (cube3 N)]
      fun x : Vec3 => meshInterp1 N (M n) (g n) (sub3 x u₀) * f (meshCellOrigin N (M n) (idx x)) := by
    have hmem : ∀ᵐ x ∂(volume.restrict (cube3 N)), x ∈ ⋃ k : MeshCell (M n), meshCell3 N (M n) k := by
      have h1 : ∀ᵐ x ∂(volume.restrict (⋃ k : MeshCell (M n), meshCell3 N (M n) k)),
          x ∈ ⋃ k : MeshCell (M n), meshCell3 N (M n) k :=
        ae_restrict_mem (MeasurableSet.iUnion fun k => meshCell3_measurable N (M n) k)
      rwa [Measure.restrict_congr_set (meshCell3_iUnion_ae_eq_cube3 hN (hM_pos n))] at h1
    filter_upwards [hmem] with x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    have hidx_x : idx x = k := meshCellIdx_of_mem hN (hM_pos n) hk
    rw [hidx_x]; congr 1
    exact mesh_diff_eq_meshInterp1 hN (hM_pos n) (g n) hk
  have hstepA : (∫ x in cube3 N,
        g n (((idx x).1.1 : ℤ) - ((idx u).1.1 : ℤ),
             ((idx x).2.1.1 : ℤ) - ((idx u).2.1.1 : ℤ),
             ((idx x).2.2.1 : ℤ) - ((idx u).2.2.1 : ℤ)) * f (meshCellOrigin N (M n) (idx x))) =
      ∫ x in cube3 N, meshInterp1 N (M n) (g n) (sub3 x u₀) * f (meshCellOrigin N (M n) (idx x)) :=
    integral_congr_ae hGpw_ae
  have hstepB : (∫ x in cube3 N, G (sub3 u x) * f x) = ∫ x in cube3 N, G (sub3 x u) * f x := by
    refine setIntegral_congr_fun (cube3_measurableSet N) (fun x _ => ?_)
    have hneg : neg3 (sub3 x u) = sub3 u x := by unfold neg3 sub3; ext <;> dsimp only <;> ring
    rw [← hG_even (sub3 x u), hneg]
  rw [hstepA, hstepB]
  have hI1_int := shift_sub3_integrable_and_le hu₀_mem ((hG1_int n).sub hG_int)
  have hI2_int := shift_sub3_integrable_and_le hu₀_mem hG_int
  have hfpw_meas : AEStronglyMeasurable (fun x : Vec3 => f (meshCellOrigin N (M n) (idx x)))
      (volume.restrict (cube3 N)) :=
    ((measurable_of_countable (f := fun j : MeshCell (M n) => f (meshCellOrigin N (M n) j))).comp
      (measurable_meshCellIdx N (M n) (hM_pos n))).aestronglyMeasurable
  have hT1_int : IntegrableOn (fun x => meshInterp1 N (M n) (g n) (sub3 x u₀) * f (meshCellOrigin N (M n) (idx x)))
      (cube3 N) volume := by
    have h1 := (shift_sub3_integrable_and_le hu₀_mem (hG1_int n)).1
    exact (h1.norm.const_mul Mf').mono' (h1.aestronglyMeasurable.mul hfpw_meas)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Mf']
        exact mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg _))
  have hT2_int : IntegrableOn (fun x => G (sub3 x u₀) * f (meshCellOrigin N (M n) (idx x))) (cube3 N) volume :=
    (hI2_int.1.norm.const_mul Mf').mono' (hI2_int.1.aestronglyMeasurable.mul hfpw_meas)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Mf']
        exact mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg _))
  have hT3_int : IntegrableOn (fun x => G (sub3 x u₀) * f x) (cube3 N) volume :=
    (hI2_int.1.norm.const_mul Mf').mono' (hI2_int.1.aestronglyMeasurable.mul hf_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Mf']
        exact mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg _))
  -- Term 1 bound: `< ε / 3`
  have hTerm1 : |(∫ x in cube3 N, meshInterp1 N (M n) (g n) (sub3 x u₀) * f (meshCellOrigin N (M n) (idx x))) -
      (∫ x in cube3 N, G (sub3 x u₀) * f (meshCellOrigin N (M n) (idx x)))| < ε / 3 := by
    rw [← integral_sub hT1_int hT2_int]
    have hsub_eq : (fun x => meshInterp1 N (M n) (g n) (sub3 x u₀) * f (meshCellOrigin N (M n) (idx x)) -
        G (sub3 x u₀) * f (meshCellOrigin N (M n) (idx x))) =
        fun x => (meshInterp1 N (M n) (g n) (sub3 x u₀) - G (sub3 x u₀)) * f (meshCellOrigin N (M n) (idx x)) := by
      ext x; ring
    rw [hsub_eq]
    calc |∫ x in cube3 N, (meshInterp1 N (M n) (g n) (sub3 x u₀) - G (sub3 x u₀)) * f (meshCellOrigin N (M n) (idx x))|
        ≤ ∫ x in cube3 N, |(meshInterp1 N (M n) (g n) (sub3 x u₀) - G (sub3 x u₀)) * f (meshCellOrigin N (M n) (idx x))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in cube3 N, Mf' * |meshInterp1 N (M n) (g n) (sub3 x u₀) - G (sub3 x u₀)| := by
          refine setIntegral_mono_on ((hT1_int.sub hT2_int).abs.congr (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; congr 1; ring))
            (hI1_int.1.abs.const_mul Mf') (cube3_measurableSet N) (fun x _ => ?_)
          rw [abs_mul, mul_comm Mf']; exact mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg _)
      _ = Mf' * ∫ x in cube3 N, |meshInterp1 N (M n) (g n) (sub3 x u₀) - G (sub3 x u₀)| := integral_const_mul _ _
      _ ≤ Mf' * ∫ z in cube3 (2 * N), |meshInterp1 N (M n) (g n) z - G z| :=
          mul_le_mul_of_nonneg_left hI1_int.2 hMf'_pos.le
      _ < Mf' * (ε / (3 * Mf')) := mul_lt_mul_of_pos_left hG1_n hMf'_pos
      _ = ε / 3 := by field_simp [ne_of_gt hMf'_pos]
  -- Term 2 bound: `< ε / 3`
  have hTerm2 : |(∫ x in cube3 N, G (sub3 x u₀) * f (meshCellOrigin N (M n) (idx x))) -
      (∫ x in cube3 N, G (sub3 x u₀) * f x)| < ε / 3 := by
    rw [← integral_sub hT2_int hT3_int]
    have hfpw_close : ∀ x ∈ cube3 N, |f (meshCellOrigin N (M n) (idx x)) - f x| < η := fun x hx => by
      simpa [Real.dist_eq] using hδ (lt_of_le_of_lt (dist_meshCellOrigin_le hN (hM_pos n) hx) hh_lt)
    have hsub_eq : (fun x => G (sub3 x u₀) * f (meshCellOrigin N (M n) (idx x)) - G (sub3 x u₀) * f x) =
        fun x => G (sub3 x u₀) * (f (meshCellOrigin N (M n) (idx x)) - f x) := by ext x; ring
    rw [hsub_eq]
    calc |∫ x in cube3 N, G (sub3 x u₀) * (f (meshCellOrigin N (M n) (idx x)) - f x)|
        ≤ ∫ x in cube3 N, |G (sub3 x u₀) * (f (meshCellOrigin N (M n) (idx x)) - f x)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in cube3 N, η * |G (sub3 x u₀)| := by
          refine setIntegral_mono_on ((hT2_int.sub hT3_int).abs.congr (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; congr 1; ring))
            (hI2_int.1.abs.const_mul η) (cube3_measurableSet N) (fun x hx => ?_)
          rw [abs_mul, mul_comm η]; exact mul_le_mul_of_nonneg_left (hfpw_close x hx).le (abs_nonneg _)
      _ = η * ∫ x in cube3 N, |G (sub3 x u₀)| := integral_const_mul _ _
      _ ≤ η * IG := mul_le_mul_of_nonneg_left hI2_int.2 hη_pos.le
      _ < ε / 3 := by
          dsimp only [η]
          rw [show ε / (3 * (IG + 1)) * IG = ε * IG / (3 * (IG + 1)) by ring,
            div_lt_iff₀ (by positivity)]
          nlinarith [hε]
  -- Term 3 bound: `< ε / 3` using change of variables `z = x - y` and `hf_supp`
  have hcov_eq : ∀ y ∈ cube3 N,
      (∫ x in cube3 N, G (sub3 x y) * f x) = ∫ z in cube3 (2 * N), G z * f (add3 z y) := by
    intro y hy
    have hmp := measurePreserving_sub_right_vec3 y
    have hemb := (subRightEquivVec3 y).measurableEmbedding
    have hpre : (fun x : Vec3 => sub3 x y) ⁻¹' ((fun x : Vec3 => sub3 x y) '' cube3 N) = cube3 N :=
      Set.preimage_image_eq _ (subRightEquivVec3 y).injective
    have h1 := hmp.setIntegral_preimage_emb hemb (fun z : Vec3 => G z * f (add3 z y))
      ((fun x : Vec3 => sub3 x y) '' cube3 N)
    rw [hpre] at h1
    have harg : (fun x : Vec3 => G (sub3 x y) * f (add3 (sub3 x y) y)) = fun x => G (sub3 x y) * f x := by
      ext x; congr 2; unfold add3 sub3; ext <;> dsimp only <;> ring
    rw [harg] at h1; rw [h1]
    have hsub : (fun x : Vec3 => sub3 x y) '' cube3 N ⊆ cube3 (2 * N) := by
      rintro _ ⟨x, hx, rfl⟩; exact sub3_mem_cube3_twoN hx hy
    have hzero : ∀ z ∈ cube3 (2 * N), z ∉ (fun x : Vec3 => sub3 x y) '' cube3 N → G z * f (add3 z y) = 0 := by
      intro z _ hnot
      have hnot_cN : add3 z y ∉ cube3 N := by
        intro hmem; apply hnot; refine ⟨add3 z y, hmem, ?_⟩
        unfold add3 sub3; ext <;> dsimp only <;> ring
      rw [hf_supp (add3 z y) hnot_cN, mul_zero]
    exact setIntegral_eq_of_subset_zero
      ((subRightEquivVec3 y).measurableEmbedding.measurableSet_image.mpr (cube3_measurableSet N))
      (cube3_measurableSet (2 * N)) hsub hzero
  have hTerm3 : |(∫ x in cube3 N, G (sub3 x u₀) * f x) - (∫ x in cube3 N, G (sub3 x u) * f x)| < ε / 3 := by
    rw [hcov_eq u₀ hu₀_mem, hcov_eq u hu]
    have hadd_cont : ∀ y : Vec3, Continuous (fun z : Vec3 => add3 z y) := fun y => by unfold add3; fun_prop
    have hG_fu0 : IntegrableOn (fun z => G z * f (add3 z u₀)) (cube3 (2 * N)) volume :=
      (hG_int.norm.const_mul Mf').mono'
        (hG_int.aestronglyMeasurable.mul (hf_cont.comp (hadd_cont u₀)).aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Mf']
          exact mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg _))
    have hG_fu : IntegrableOn (fun z => G z * f (add3 z u)) (cube3 (2 * N)) volume :=
      (hG_int.norm.const_mul Mf').mono'
        (hG_int.aestronglyMeasurable.mul (hf_cont.comp (hadd_cont u)).aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Mf']
          exact mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg _))
    rw [← integral_sub hG_fu0 hG_fu]
    have hsub_eq : (fun z => G z * f (add3 z u₀) - G z * f (add3 z u)) =
        fun z => G z * (f (add3 z u₀) - f (add3 z u)) := by ext z; ring
    rw [hsub_eq]
    calc |∫ z in cube3 (2 * N), G z * (f (add3 z u₀) - f (add3 z u))|
        ≤ ∫ z in cube3 (2 * N), |G z * (f (add3 z u₀) - f (add3 z u))| := abs_integral_le_integral_abs
      _ ≤ ∫ z in cube3 (2 * N), η * |G z| := by
          refine setIntegral_mono_on ((hG_fu0.sub hG_fu).abs.congr (Eventually.of_forall fun z => by simp only [Pi.sub_apply]; congr 1; ring))
            (hG_int.abs.const_mul η) (cube3_measurableSet (2 * N)) (fun z _ => ?_)
          rw [abs_mul, mul_comm η]; exact mul_le_mul_of_nonneg_left (hfu_diff z).le (abs_nonneg _)
      _ = η * IG := integral_const_mul _ _
      _ < ε / 3 := by
          dsimp only [η]
          rw [show ε / (3 * (IG + 1)) * IG = ε * IG / (3 * (IG + 1)) by ring,
            div_lt_iff₀ (by positivity)]
          nlinarith [hε]
  have htot := abs_sub_le
    (∫ x in cube3 N, meshInterp1 N (M n) (g n) (sub3 x u₀) * f (meshCellOrigin N (M n) (idx x)))
    (∫ x in cube3 N, G (sub3 x u₀) * f (meshCellOrigin N (M n) (idx x)))
    (∫ x in cube3 N, G (sub3 x u) * f x)
  have htot2 := abs_sub_le
    (∫ x in cube3 N, G (sub3 x u₀) * f (meshCellOrigin N (M n) (idx x)))
    (∫ x in cube3 N, G (sub3 x u₀) * f x)
    (∫ x in cube3 N, G (sub3 x u) * f x)
  linarith

/-- **Two-variable `L¹(cube3 N × cube3 N)` convergence of the piecewise-constant squared pair:**
From 1-variable `L¹(cube3 (2 * N))` convergence `G_1var_n² → G²` and `G² ∈ L¹(cube3 (2 * N + 1))`,
deduces `∫_{cube3 N} ∫_{cube3 N} |G_pw_n(u, v)² - G(u - v)²| dv du → 0` via `L¹` translation
continuity (`sec4_L1_translation_uniform_small`). -/
theorem sec4_mesh_sq_L1_tendsto {N : ℝ} (hN : 0 < N)
    (M : ℕ → ℕ) (hM_pos : ∀ n, 0 < M n) (hM_top : Tendsto M atTop atTop)
    (g : ℕ → (ℤ × ℤ × ℤ) → ℝ)
    (G : Vec3 → ℝ) (hG_even : ∀ x, G (neg3 x) = G x)
    (hG2_int : IntegrableOn (fun z => (G z) ^ 2) (cube3 (2 * N + 1)) volume)
    (hG12_int : ∀ n, IntegrableOn (fun z => (meshInterp1 N (M n) (g n) z) ^ 2) (cube3 (2 * N)) volume)
    (hG12_L1 : Tendsto (fun n => ∫ z in cube3 (2 * N), |(meshInterp1 N (M n) (g n) z) ^ 2 - (G z) ^ 2|) atTop (nhds 0)) :
    Tendsto (fun n =>
      let idx := meshCellIdx N (M n) (hM_pos n)
      let G_pw : Vec3 → Vec3 → ℝ := fun a b =>
        g n (((idx b).1.1 : ℤ) - ((idx a).1.1 : ℤ),
             ((idx b).2.1.1 : ℤ) - ((idx a).2.1.1 : ℤ),
             ((idx b).2.2.1 : ℤ) - ((idx a).2.2.1 : ℤ))
      ∫ u in cube3 N, ∫ v in cube3 N, |(G_pw u v) ^ 2 - (G (sub3 u v)) ^ 2|) atTop (nhds 0) := by
  have hvol_N : volume (cube3 N) = ENNReal.ofReal ((2 * N) ^ 3) := cube3_volume hN.le
  have hvol_N_pos : 0 < (2 * N) ^ 3 := by positivity
  have hvol_N_ne : volume (cube3 N) ≠ ⊤ := cube3_volume_ne_top hN.le
  have hG2_2N : IntegrableOn (fun z => (G z) ^ 2) (cube3 (2 * N)) volume :=
    hG2_int.mono_set (fun z hz => by
      simp only [cube3, Set.mem_prod, Set.mem_Icc] at hz ⊢
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / (3 * (2 * N) ^ 3)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ_le1, htrans⟩ := sec4_L1_translation_uniform_small hN (fun z => (G z) ^ 2) hG2_int η hη
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hG12_L1) η hη
  have ht_step : Tendsto (fun n => Real.sqrt 3 * (N / (M n : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hM_top)).const_mul (Real.sqrt 3)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp ht_step) δ hδ_pos
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  dsimp only
  set idx := meshCellIdx N (M n) (hM_pos n)
  have hL1_n : ∫ z in cube3 (2 * N), |(meshInterp1 N (M n) (g n) z) ^ 2 - (G z) ^ 2| < η := by
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1
  have hstep : Real.sqrt 3 * (N / (M n : ℝ)) < δ := by
    have h1 := hN₂ n (le_trans (le_max_right _ _) hn)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num))
      (div_pos hN (Nat.cast_pos.mpr (hM_pos n))))] at h1
  have hinner_bd : ∀ j : MeshCell (M n), ∀ u ∈ meshCell3 N (M n) j,
      (∫ v in cube3 N,
        |(g n (((idx v).1.1 : ℤ) - ((idx u).1.1 : ℤ),
               ((idx v).2.1.1 : ℤ) - ((idx u).2.1.1 : ℤ),
               ((idx v).2.2.1 : ℤ) - ((idx u).2.2.1 : ℤ))) ^ 2 - (G (sub3 u v)) ^ 2|) ≤ 2 * η := by
    intro j u hu_cell
    have hidx_u : idx u = j := meshCellIdx_of_mem hN (hM_pos n) hu_cell
    set u₀ : Vec3 := meshCellOrigin N (M n) j
    have hu₀_mem : u₀ ∈ cube3 N := meshCellOrigin_mem_cube3 hN (hM_pos n) j
    have hu_mem : u ∈ cube3 N := by
      have h1d : ∀ (k : Fin (2 * M n)) (t : ℝ), t ∈ meshIco1 N (M n) k → t ∈ Set.Icc (-N) N := fun k t ht => by
        have hmem : t ∈ Set.Ico (-N) N := by rw [← meshIco1_iUnion hN (hM_pos n)]; exact Set.mem_iUnion.mpr ⟨k, ht⟩
        exact ⟨hmem.1, hmem.2.le⟩
      exact ⟨h1d j.1 u.1 hu_cell.1, h1d j.2.1 u.2.1 hu_cell.2.1, h1d j.2.2 u.2.2 hu_cell.2.2⟩
    have hnorm_diff : norm3 (sub3 u u₀) < δ :=
      lt_of_le_of_lt (norm3_sub_meshCellOrigin_le hN (hM_pos n) hu_cell) hstep
    have hcongr_v : (fun v : Vec3 =>
          |(g n (((idx v).1.1 : ℤ) - ((idx u).1.1 : ℤ),
                 ((idx v).2.1.1 : ℤ) - ((idx u).2.1.1 : ℤ),
                 ((idx v).2.2.1 : ℤ) - ((idx u).2.2.1 : ℤ))) ^ 2 - (G (sub3 u v)) ^ 2|) =ᵐ[volume.restrict (cube3 N)]
        fun v : Vec3 => |(meshInterp1 N (M n) (g n) (sub3 v u₀)) ^ 2 - (G (sub3 v u)) ^ 2| := by
      have hmem : ∀ᵐ v ∂(volume.restrict (cube3 N)), v ∈ ⋃ k : MeshCell (M n), meshCell3 N (M n) k := by
        have h1 : ∀ᵐ v ∂(volume.restrict (⋃ k : MeshCell (M n), meshCell3 N (M n) k)),
            v ∈ ⋃ k : MeshCell (M n), meshCell3 N (M n) k :=
          ae_restrict_mem (MeasurableSet.iUnion fun k => meshCell3_measurable N (M n) k)
        rwa [Measure.restrict_congr_set (meshCell3_iUnion_ae_eq_cube3 hN (hM_pos n))] at h1
      filter_upwards [hmem] with v hv
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
      have hidx_v : idx v = k := meshCellIdx_of_mem hN (hM_pos n) hk
      rw [hidx_u, hidx_v, mesh_diff_eq_meshInterp1 hN (hM_pos n) (g n) hk]
      have hneg : neg3 (sub3 v u) = sub3 u v := by unfold neg3 sub3; ext <;> dsimp only <;> ring
      rw [← hG_even (sub3 v u), hneg]
    rw [integral_congr_ae hcongr_v]
    have hA := shift_sub3_integrable_and_le hu₀_mem ((hG12_int n).sub hG2_2N)
    have hB1 := (shift_sub3_integrable_and_le hu₀_mem hG2_2N).1
    have hB2 := (shift_sub3_integrable_and_le hu_mem hG2_2N).1
    have hG12_v := (shift_sub3_integrable_and_le hu₀_mem (hG12_int n)).1
    have hA_abs : IntegrableOn (fun v => |(meshInterp1 N (M n) (g n) (sub3 v u₀)) ^ 2 - (G (sub3 v u₀)) ^ 2|)
        (cube3 N) volume := hA.1.abs
    have hB_abs : IntegrableOn (fun v => |(G (sub3 v u₀)) ^ 2 - (G (sub3 v u)) ^ 2|) (cube3 N) volume :=
      (hB1.sub hB2).abs
    have hL_abs : IntegrableOn (fun v => |(meshInterp1 N (M n) (g n) (sub3 v u₀)) ^ 2 - (G (sub3 v u)) ^ 2|)
        (cube3 N) volume := (hG12_v.sub hB2).abs
    have hAB_abs : IntegrableOn (fun v =>
        |(meshInterp1 N (M n) (g n) (sub3 v u₀)) ^ 2 - (G (sub3 v u₀)) ^ 2| +
        |(G (sub3 v u₀)) ^ 2 - (G (sub3 v u)) ^ 2|) (cube3 N) volume := hA_abs.add hB_abs
    have hmono := setIntegral_mono_on hL_abs hAB_abs
      (cube3_measurableSet N) (fun v _ => abs_sub_le _ _ _)
    rw [integral_add hA_abs hB_abs] at hmono
    have hpart1 : (∫ v in cube3 N, |(meshInterp1 N (M n) (g n) (sub3 v u₀)) ^ 2 - (G (sub3 v u₀)) ^ 2|) ≤ η :=
      le_trans hA.2 hL1_n.le
    have hpart2 : (∫ v in cube3 N, |(G (sub3 v u₀)) ^ 2 - (G (sub3 v u)) ^ 2|) ≤ η := by
      have hmp := measurePreserving_sub_right_vec3 u
      have hemb := (subRightEquivVec3 u).measurableEmbedding
      have him_eq : (fun v : Vec3 => sub3 v u) ⁻¹' ((fun v : Vec3 => sub3 v u) '' cube3 N) = cube3 N :=
        Set.preimage_image_eq _ (subRightEquivVec3 u).injective
      have hsub_im : (fun v : Vec3 => sub3 v u) '' cube3 N ⊆ cube3 (2 * N) := by
        rintro _ ⟨v, hv, rfl⟩; exact sub3_mem_cube3_twoN hv hu_mem
      have hheq := hmp.setIntegral_preimage_emb hemb
        (fun z => |(G (add3 z (sub3 u u₀))) ^ 2 - (G z) ^ 2|) ((fun v : Vec3 => sub3 v u) '' cube3 N)
      rw [him_eq] at hheq
      have harg_v : ∀ v : Vec3, add3 (sub3 v u) (sub3 u u₀) = sub3 v u₀ := fun v => by
        unfold add3 sub3; ext <;> dsimp only <;> ring
      have harg : (fun v : Vec3 => |(G (add3 (sub3 v u) (sub3 u u₀))) ^ 2 - (G (sub3 v u)) ^ 2|) =
          fun v => |(G (sub3 v u₀)) ^ 2 - (G (sub3 v u)) ^ 2| := funext fun v => by rw [harg_v v]
      rw [harg] at hheq; rw [hheq]
      have hshift_G2 : IntegrableOn (fun z => (G (add3 z (sub3 u u₀))) ^ 2) (cube3 (2 * N)) volume := by
        have hmp2 := measurePreserving_add_right_vec3 (sub3 u u₀)
        have hemb2 := (addRightEquivVec3 (sub3 u u₀)).measurableEmbedding
        have hpre2 : (fun z : Vec3 => add3 z (sub3 u u₀)) ⁻¹'
            ((fun z : Vec3 => add3 z (sub3 u u₀)) '' cube3 (2 * N)) = cube3 (2 * N) :=
          Set.preimage_image_eq _ (addRightEquivVec3 (sub3 u u₀)).injective
        have hcoord : |(sub3 u u₀).1| < 1 ∧ |(sub3 u u₀).2.1| < 1 ∧ |(sub3 u u₀).2.2| < 1 := by
          have hc : |(sub3 u u₀).1| ≤ norm3 (sub3 u u₀) ∧ |(sub3 u u₀).2.1| ≤ norm3 (sub3 u u₀) ∧
              |(sub3 u u₀).2.2| ≤ norm3 (sub3 u u₀) := by
            refine ⟨?_, ?_, ?_⟩ <;>
              (unfold norm3 normSq3 dot3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))
          exact ⟨by linarith [hc.1], by linarith [hc.2.1], by linarith [hc.2.2]⟩
        have him2 : (fun z : Vec3 => add3 z (sub3 u u₀)) '' cube3 (2 * N) ⊆ cube3 (2 * N + 1) := by
          rintro _ ⟨z, hz, rfl⟩; exact add3_mem_cube3_plus1 hz hcoord.1 hcoord.2.1 hcoord.2.2
        have h1 := (hmp2.integrableOn_comp_preimage hemb2).mpr (hG2_int.mono_set him2)
        rwa [hpre2] at h1
      have hsub_G2_abs : IntegrableOn (fun z => |(G (add3 z (sub3 u u₀))) ^ 2 - (G z) ^ 2|)
          (cube3 (2 * N)) volume := (hshift_G2.sub hG2_2N).abs
      calc (∫ z in (fun v : Vec3 => sub3 v u) '' cube3 N, |(G (add3 z (sub3 u u₀))) ^ 2 - (G z) ^ 2|)
          ≤ ∫ z in cube3 (2 * N), |(G (add3 z (sub3 u u₀))) ^ 2 - (G z) ^ 2| :=
            setIntegral_mono_set hsub_G2_abs
              (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ h => hsub_im h)
        _ ≤ η := (htrans (sub3 u u₀) hnorm_diff).le
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _)]
  have houter_le : (∫ u in cube3 N, ∫ v in cube3 N,
        |(g n (((idx v).1.1 : ℤ) - ((idx u).1.1 : ℤ),
               ((idx v).2.1.1 : ℤ) - ((idx u).2.1.1 : ℤ),
               ((idx v).2.2.1 : ℤ) - ((idx u).2.2.1 : ℤ))) ^ 2 - (G (sub3 u v)) ^ 2|) ≤
      ∫ u in cube3 N, (2 * η : ℝ) := by
    rw [← setIntegral_congr_set (meshCell3_iUnion_ae_eq_cube3 hN (hM_pos n)),
      ← setIntegral_congr_set (meshCell3_iUnion_ae_eq_cube3 hN (hM_pos n))]
    have hm_idx := measurable_meshCellIdx N (M n) (hM_pos n)
    have hm_pw : AEStronglyMeasurable (fun p : Vec3 × Vec3 =>
        (g n (((idx p.2).1.1 : ℤ) - ((idx p.1).1.1 : ℤ),
              ((idx p.2).2.1.1 : ℤ) - ((idx p.1).2.1.1 : ℤ),
              ((idx p.2).2.2.1 : ℤ) - ((idx p.1).2.2.1 : ℤ))) ^ 2)
        ((volume.restrict (cube3 N)).prod (volume.restrict (cube3 N))) :=
      ((measurable_of_countable (f := fun q : MeshCell (M n) × MeshCell (M n) =>
        (g n ((q.2.1.1 : ℤ) - (q.1.1.1 : ℤ), (q.2.2.1.1 : ℤ) - (q.1.2.1.1 : ℤ),
              (q.2.2.2.1 : ℤ) - (q.1.2.2.1 : ℤ))) ^ 2)).comp
        ((hm_idx.comp measurable_fst).prodMk (hm_idx.comp measurable_snd))).aestronglyMeasurable
    have hm_G2 : AEStronglyMeasurable (fun p : Vec3 × Vec3 => (G (sub3 p.1 p.2)) ^ 2)
        ((volume.restrict (cube3 N)).prod (volume.restrict (cube3 N))) :=
      (integrable_sub3_prod_cube3 hN.le hG2_2N).aestronglyMeasurable
    have hmeas_outer : AEStronglyMeasurable (fun u : Vec3 => ∫ v in cube3 N,
        |(g n (((idx v).1.1 : ℤ) - ((idx u).1.1 : ℤ),
               ((idx v).2.1.1 : ℤ) - ((idx u).2.1.1 : ℤ),
               ((idx v).2.2.1 : ℤ) - ((idx u).2.2.1 : ℤ))) ^ 2 - (G (sub3 u v)) ^ 2|)
        (volume.restrict (⋃ j : MeshCell (M n), meshCell3 N (M n) j)) := by
      have hmeas_c := (continuous_abs.comp_aestronglyMeasurable (hm_pw.sub hm_G2)).integral_prod_right'
      exact hmeas_c.mono_measure (le_of_eq (Measure.restrict_congr_set (meshCell3_iUnion_ae_eq_cube3 hN (hM_pos n))))
    have hvol_U : volume (⋃ j : MeshCell (M n), meshCell3 N (M n) j) ≠ ⊤ := by
      rw [measure_congr (meshCell3_iUnion_ae_eq_cube3 hN (hM_pos n))]; exact hvol_N_ne
    have hint_outer : IntegrableOn (fun u : Vec3 => ∫ v in cube3 N,
        |(g n (((idx v).1.1 : ℤ) - ((idx u).1.1 : ℤ),
               ((idx v).2.1.1 : ℤ) - ((idx u).2.1.1 : ℤ),
               ((idx v).2.2.1 : ℤ) - ((idx u).2.2.1 : ℤ))) ^ 2 - (G (sub3 u v)) ^ 2|)
        (⋃ j : MeshCell (M n), meshCell3 N (M n) j) volume := by
      refine (integrableOn_const (C := 2 * η) (hs := hvol_U)).mono' hmeas_outer ?_
      filter_upwards [ae_restrict_mem (MeasurableSet.iUnion fun j => meshCell3_measurable N (M n) j)] with u hu
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hu
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      exact hinner_bd j u hj
    refine setIntegral_mono_on hint_outer (integrableOn_const (C := 2 * η) (hs := hvol_U))
      (MeasurableSet.iUnion fun j => meshCell3_measurable N (M n) j) (fun u hu => ?_)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hu
    exact hinner_bd j u hj
  rw [setIntegral_const, Measure.real, hvol_N, ENNReal.toReal_ofReal hvol_N_pos.le, smul_eq_mul] at houter_le
  have hval : (2 * N) ^ 3 * (2 * η) = 2 * ε / 3 := by dsimp only [η]; field_simp [ne_of_gt hvol_N_pos]
  linarith

/-! #### Part 3: Continuum Eq. (4.4) for Continuous Compactly Supported Tests -/

/-- **Continuum Eq. (4.4) for nonnegative continuous tests `w, f_0, …, f_3` vanishing outside `cube3 N`:**
Passes `n → ∞` from finite-lattice Huang weighted Eq. (4.4) (`sec4_piecewise_const_mesh_eq44`)
using translation-invariant `L²` + `G²`-`L¹` convergence (`Sec4CoordMonotoneAndL2.lean`) and weak
convergence of the rescaled 4-point spin correlation against `∏ f_i`. -/
theorem sec4_continuum_eq44_continuous_tests
    {N : ℝ} (hN : 0 < N)
    (pairings : Finset Pairing4)
    (G : Vec3 → ℝ) (_hG_nn : ∀ x, 0 ≤ G x) (hG_even : ∀ x, G (neg3 x) = G x)
    (hG_int : IntegrableOn G (cube3 (2 * N)) volume)
    (hG2_int : IntegrableOn (fun z => (G z) ^ 2) (cube3 (2 * N + 1)) volume)
    (D_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (M : ℕ → ℕ) (hM_pos : ∀ n, 0 < M n) (hM_top : Tendsto M atTop atTop)
    (g : ℕ → (ℤ × ℤ × ℤ) → ℝ) (hg_nn : ∀ n z, 0 ≤ g n z)
    (D_lat : ∀ n, (Fin 4 → MeshCell (M n)) → ℝ) (hD_lat_nn : ∀ n x, 0 ≤ D_lat n x)
    (hG1_int : ∀ n, IntegrableOn (meshInterp1 N (M n) (g n)) (cube3 (2 * N)) volume)
    (hG12_int : ∀ n, IntegrableOn (fun z => (meshInterp1 N (M n) (g n) z) ^ 2) (cube3 (2 * N)) volume)
    (hG1_L1 : Tendsto (fun n => ∫ z in cube3 (2 * N), |meshInterp1 N (M n) (g n) z - G z|) atTop (nhds 0))
    (hG12_L1 : Tendsto (fun n => ∫ z in cube3 (2 * N), |(meshInterp1 N (M n) (g n) z) ^ 2 - (G z) ^ 2|) atTop (nhds 0))
    (w : Vec3 → ℝ) (hw_cont : Continuous w) (hw_nn : ∀ u, 0 ≤ w u) (hw_supp : ∀ u, u ∉ cube3 N → w u = 0)
    (f : Fin 4 → Vec3 → ℝ) (hf_cont : ∀ i, Continuous (f i))
    (hf_nn : ∀ i x, 0 ≤ f i x) (hf_supp : ∀ i x, x ∉ cube3 N → f i x = 0)
    (hhuang_site : ∀ n (x : Fin 4 → MeshCell (M n)),
      let G_lat : MeshCell (M n) → MeshCell (M n) → ℝ := fun a b =>
        g n ((b.1.1 : ℤ) - (a.1.1 : ℤ), (b.2.1.1 : ℤ) - (a.2.1.1 : ℤ), (b.2.2.1 : ℤ) - (a.2.2.1 : ℤ))
      let w_lat : MeshCell (M n) → ℝ := fun j => w (meshCellOrigin N (M n) j)
      (∑ u : MeshCell (M n), w_lat u * G_lat u (x 0) * G_lat u (x 1) * G_lat u (x 2) * G_lat u (x 3)) ^ 2 ≤
        D_lat n x * ∑ π ∈ pairings, ∑ u : MeshCell (M n), ∑ v : MeshCell (M n),
          w_lat u * w_lat v * G_lat u v ^ 2 * latSitePairingH G_lat x u v π)
    (hD_tendsto : Tendsto (fun n =>
      let idx := meshCellIdx N (M n) (hM_pos n)
      ∫ x4 in cube3 N, ∫ u in cube3 N ×ˢ (cube3 N ×ˢ cube3 N),
        D_lat n ![idx u.1, idx u.2.1, idx u.2.2, idx x4] *
          (f 0 (meshCellOrigin N (M n) (idx u.1)) * f 1 (meshCellOrigin N (M n) (idx u.2.1)) *
           f 2 (meshCellOrigin N (M n) (idx u.2.2)) * f 3 (meshCellOrigin N (M n) (idx x4))))
      atTop (nhds (∫ x4 in cube3 N, ∫ u in cube3 N ×ˢ (cube3 N ×ˢ cube3 N),
        D_dens (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4) *
          (f 0 u.1 * f 1 u.2.1 * f 2 u.2.2 * f 3 x4)))) :
    let F : Fin 4 → Vec3 → ℝ := fun i u => ∫ x in cube3 N, G (sub3 u x) * f i x
    (∫ u in cube3 N, w u * ∏ i : Fin 4, F i u) ^ 2 ≤
      (∫ x4 in cube3 N, ∫ u in cube3 N ×ˢ (cube3 N ×ˢ cube3 N),
        D_dens (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4) *
          (f 0 u.1 * f 1 u.2.1 * f 2 u.2.2 * f 3 x4)) *
      (∑ π ∈ pairings, ∫ u in cube3 N, ∫ v in cube3 N,
        w u * w v * (G (sub3 u v)) ^ 2 * contPairingH F u v π) := by
  intro F
  have hvol_N : volume (cube3 N) = ENNReal.ofReal ((2 * N) ^ 3) := cube3_volume hN.le
  have hvol_N_ne : volume (cube3 N) ≠ ⊤ := cube3_volume_ne_top hN.le
  have hcube_compact : IsCompact (cube3 N) := cube3_isCompact N
  have hmesh_ineq : ∀ n : ℕ,
      let idx := meshCellIdx N (M n) (hM_pos n)
      let G_pw : Vec3 → Vec3 → ℝ := fun a b =>
        g n (((idx b).1.1 : ℤ) - ((idx a).1.1 : ℤ),
             ((idx b).2.1.1 : ℤ) - ((idx a).2.1.1 : ℤ),
             ((idx b).2.2.1 : ℤ) - ((idx a).2.2.1 : ℤ))
      let w_pw : Vec3 → ℝ := fun u => w (meshCellOrigin N (M n) (idx u))
      let f_pw : Fin 4 → Vec3 → ℝ := fun i x => f i (meshCellOrigin N (M n) (idx x))
      let F_pw : Fin 4 → Vec3 → ℝ := fun i u => ∫ x in cube3 N, G_pw u x * f_pw i x
      (∫ u in cube3 N, w_pw u * ∏ i : Fin 4, F_pw i u) ^ 2 ≤
        (∫ x4 in cube3 N, ∫ u in cube3 N ×ˢ (cube3 N ×ˢ cube3 N),
          D_lat n ![idx u.1, idx u.2.1, idx u.2.2, idx x4] *
            (f_pw 0 u.1 * f_pw 1 u.2.1 * f_pw 2 u.2.2 * f_pw 3 x4)) *
        (∑ π ∈ pairings, ∫ u in cube3 N, ∫ v in cube3 N,
          w_pw u * w_pw v * (G_pw u v) ^ 2 * contPairingH F_pw u v π) := fun n =>
    sec4_piecewise_const_mesh_eq44 hN (hM_pos n) pairings
      (fun a b => g n ((b.1.1 : ℤ) - (a.1.1 : ℤ), (b.2.1.1 : ℤ) - (a.2.1.1 : ℤ), (b.2.2.1 : ℤ) - (a.2.2.1 : ℤ)))
      (fun _ _ => hg_nn n _) (D_lat n) (hD_lat_nn n)
      (fun j => w (meshCellOrigin N (M n) j)) (fun _ => hw_nn _)
      (fun i j => f i (meshCellOrigin N (M n) j)) (fun i _ => hf_nn i _) (hhuang_site n)
  have hw_uc : UniformContinuous w :=
    (HasCompactSupport.of_support_subset_isCompact hcube_compact (fun u hu => by
      by_contra hnot; exact hu (hw_supp u hnot))).uniformContinuous_of_continuous hw_cont
  have hw_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ u ∈ cube3 N,
      |w (meshCellOrigin N (M n) (meshCellIdx N (M n) (hM_pos n) u)) - w u| < ε := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hw_uc ε hε
    have ht : Tendsto (fun n => N / (M n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hM_top)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp ht) δ hδ_pos
    refine ⟨N₀, fun n hn u hu => ?_⟩
    have hh_lt : N / (M n : ℝ) < δ := by
      have h1 := hN₀ n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos (div_pos hN (Nat.cast_pos.mpr (hM_pos n)))] at h1
    simpa [Real.dist_eq] using hδ (lt_of_le_of_lt (dist_meshCellOrigin_le hN (hM_pos n) hu) hh_lt)
  have hF_unif : ∀ i : Fin 4, ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ u ∈ cube3 N,
      let idx := meshCellIdx N (M n) (hM_pos n)
      let G_pw : Vec3 → Vec3 → ℝ := fun a b =>
        g n (((idx b).1.1 : ℤ) - ((idx a).1.1 : ℤ),
             ((idx b).2.1.1 : ℤ) - ((idx a).2.1.1 : ℤ),
             ((idx b).2.2.1 : ℤ) - ((idx a).2.2.1 : ℤ))
      |(∫ x in cube3 N, G_pw u x * f i (meshCellOrigin N (M n) (idx x))) - F i u| < ε := fun i =>
    sec4_mesh_conv_uniform_tendsto hN M hM_pos hM_top g G hG_even hG_int hG1_int hG1_L1 (f i) (hf_cont i) (hf_supp i)
  obtain ⟨Mw0, hMw0⟩ := hcube_compact.exists_bound_of_continuousOn hw_cont.continuousOn
  set Mw : ℝ := max Mw0 1
  have hw_bd : ∀ u ∈ cube3 N, |w u| ≤ Mw := fun u hu =>
    le_trans (by simpa [Real.norm_eq_abs] using hMw0 u hu) (le_max_left _ _)
  have hF_cont : ∀ i : Fin 4, ContinuousOn (F i) (cube3 N) := by
    intro i
    have hcov : ∀ u ∈ cube3 N, F i u = ∫ z in cube3 (2 * N), G z * f i (add3 z u) := by
      intro u hu
      have hB : F i u = ∫ x in cube3 N, G (sub3 x u) * f i x := by
        refine setIntegral_congr_fun (cube3_measurableSet N) (fun x _ => ?_)
        have hneg : neg3 (sub3 x u) = sub3 u x := by unfold neg3 sub3; ext <;> dsimp only <;> ring
        rw [← hG_even (sub3 x u), hneg]
      rw [hB]
      have hmp := measurePreserving_sub_right_vec3 u
      have hemb := (subRightEquivVec3 u).measurableEmbedding
      have hpre : (fun x : Vec3 => sub3 x u) ⁻¹' ((fun x : Vec3 => sub3 x u) '' cube3 N) = cube3 N :=
        Set.preimage_image_eq _ (subRightEquivVec3 u).injective
      have h1 := hmp.setIntegral_preimage_emb hemb (fun z : Vec3 => G z * f i (add3 z u))
        ((fun x : Vec3 => sub3 x u) '' cube3 N)
      rw [hpre] at h1
      have harg : (fun x : Vec3 => G (sub3 x u) * f i (add3 (sub3 x u) u)) = fun x => G (sub3 x u) * f i x := by
        ext x; congr 2; unfold add3 sub3; ext <;> dsimp only <;> ring
      rw [harg] at h1; rw [h1]
      have hsub : (fun x : Vec3 => sub3 x u) '' cube3 N ⊆ cube3 (2 * N) := by
        rintro _ ⟨x, hx, rfl⟩; exact sub3_mem_cube3_twoN hx hu
      exact setIntegral_eq_of_subset_zero
        ((subRightEquivVec3 u).measurableEmbedding.measurableSet_image.mpr (cube3_measurableSet N))
        (cube3_measurableSet (2 * N)) hsub (fun z _ hnot => by
          have hnc : add3 z u ∉ cube3 N := by
            intro hm; apply hnot; refine ⟨add3 z u, hm, ?_⟩
            change sub3 (add3 z u) u = z; unfold add3 sub3; ext <;> dsimp only <;> ring
          rw [hf_supp i (add3 z u) hnc, mul_zero])
    obtain ⟨Mfi0, hMfi0⟩ := hcube_compact.exists_bound_of_continuousOn (hf_cont i).continuousOn
    set Mfi : ℝ := max Mfi0 1
    have hMfi_bd : ∀ x : Vec3, |f i x| ≤ Mfi := fun x => by
      by_cases hx : x ∈ cube3 N
      · exact le_trans (by simpa [Real.norm_eq_abs] using hMfi0 x hx) (le_max_left _ _)
      · rw [hf_supp i x hx, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
    have hcont_cov : Continuous (fun u : Vec3 => ∫ z in cube3 (2 * N), G z * f i (add3 z u)) := by
      refine continuous_of_dominated (bound := fun z => Mfi * |G z|) ?_ ?_ (hG_int.abs.const_mul Mfi) ?_
      · intro u
        have hadd : Continuous (fun z : Vec3 => add3 z u) := by unfold add3; fun_prop
        exact hG_int.aestronglyMeasurable.mul ((hf_cont i).comp hadd).aestronglyMeasurable
      · intro u; filter_upwards with z
        rw [Real.norm_eq_abs, abs_mul, mul_comm Mfi]
        exact mul_le_mul_of_nonneg_left (hMfi_bd _) (abs_nonneg _)
      · filter_upwards with z
        have hadd : Continuous (fun u : Vec3 => add3 z u) := by unfold add3; fun_prop
        exact continuous_const.mul ((hf_cont i).comp hadd)
    exact hcont_cov.continuousOn.congr (fun u hu => hcov u hu)
  obtain ⟨MF, hMF_pos, hF_bd⟩ : ∃ MF : ℝ, 0 < MF ∧ ∀ i : Fin 4, ∀ u ∈ cube3 N, |F i u| ≤ MF := by
    have hex : ∀ i : Fin 4, ∃ M : ℝ, ∀ u ∈ cube3 N, ‖F i u‖ ≤ M := fun i =>
      hcube_compact.exists_bound_of_continuousOn (hF_cont i)
    choose Mf_b hMf_b using hex
    refine ⟨max 1 (∑ i : Fin 4, max (Mf_b i) 0), lt_of_lt_of_le one_pos (le_max_left _ _), fun i u hu => ?_⟩
    calc |F i u| = ‖F i u‖ := (Real.norm_eq_abs _).symm
      _ ≤ Mf_b i := hMf_b i u hu
      _ ≤ max (Mf_b i) 0 := le_max_left _ _
      _ ≤ ∑ j : Fin 4, max (Mf_b j) 0 := Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
      _ ≤ max 1 (∑ j : Fin 4, max (Mf_b j) 0) := le_max_right _ _
  -- LHS convergence
  have hlhs_tendsto : Tendsto (fun n =>
      let idx := meshCellIdx N (M n) (hM_pos n)
      let G_pw : Vec3 → Vec3 → ℝ := fun a b =>
        g n (((idx b).1.1 : ℤ) - ((idx a).1.1 : ℤ),
             ((idx b).2.1.1 : ℤ) - ((idx a).2.1.1 : ℤ),
             ((idx b).2.2.1 : ℤ) - ((idx a).2.2.1 : ℤ))
      let w_pw : Vec3 → ℝ := fun u => w (meshCellOrigin N (M n) (idx u))
      let f_pw : Fin 4 → Vec3 → ℝ := fun i x => f i (meshCellOrigin N (M n) (idx x))
      let F_pw : Fin 4 → Vec3 → ℝ := fun i u => ∫ x in cube3 N, G_pw u x * f_pw i x
      ∫ u in cube3 N, w_pw u * ∏ i : Fin 4, F_pw i u)
      atTop (nhds (∫ u in cube3 N, w u * ∏ i : Fin 4, F i u)) := by
    have hprod_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ u ∈ cube3 N,
        let idx := meshCellIdx N (M n) (hM_pos n)
        let G_pw : Vec3 → Vec3 → ℝ := fun a b =>
          g n (((idx b).1.1 : ℤ) - ((idx a).1.1 : ℤ),
               ((idx b).2.1.1 : ℤ) - ((idx a).2.1.1 : ℤ),
               ((idx b).2.2.1 : ℤ) - ((idx a).2.2.1 : ℤ))
        let w_pw : Vec3 → ℝ := fun u => w (meshCellOrigin N (M n) (idx u))
        let F_pw : Fin 4 → Vec3 → ℝ := fun i u => ∫ x in cube3 N, G_pw u x * f i (meshCellOrigin N (M n) (idx x))
        |w_pw u * ∏ i : Fin 4, F_pw i u - w u * ∏ i : Fin 4, F i u| < ε := by
      intro ε hε
      set B : ℝ := max (Mw + 1) (MF + 1)
      have hB_pos : 1 ≤ B := le_trans (by linarith [le_max_right Mw0 (1 : ℝ)]) (le_max_left _ _)
      set δ : ℝ := min 1 (ε / (5 * B ^ 4))
      have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
      obtain ⟨Nw, hNw⟩ := hw_unif δ hδ_pos
      obtain ⟨N0, hN0⟩ := hF_unif 0 δ hδ_pos
      obtain ⟨N1, hN1⟩ := hF_unif 1 δ hδ_pos
      obtain ⟨N2, hN2⟩ := hF_unif 2 δ hδ_pos
      obtain ⟨N3, hN3⟩ := hF_unif 3 δ hδ_pos
      refine ⟨max Nw (max (max N0 N1) (max N2 N3)), fun n hn u hu => ?_⟩
      dsimp only
      have hdw := hNw n (le_trans (le_max_left _ _) hn) u hu
      have hd0 := hN0 n (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn) u hu
      have hd1 := hN1 n (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn) u hu
      have hd2 := hN2 n (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn) u hu
      have hd3 := hN3 n (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn) u hu
      rw [Fin.prod_univ_four, Fin.prod_univ_four]
      have h5 : ∀ a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℝ,
          |a₀| ≤ B → |a₁| ≤ B → |a₂| ≤ B → |a₃| ≤ B → |b₁| ≤ B → |b₂| ≤ B → |b₃| ≤ B → |b₄| ≤ B →
          |a₀ - b₀| < δ → |a₁ - b₁| < δ → |a₂ - b₂| < δ → |a₃ - b₃| < δ → |a₄ - b₄| < δ →
          |a₀ * (a₁ * a₂ * a₃ * a₄) - b₀ * (b₁ * b₂ * b₃ * b₄)| < 5 * B ^ 4 * δ := by
        intro a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ ha0 ha1 ha2 ha3 hb1 hb2 hb3 hb4 h0 h1 h2 h3 h4
        have hdecomp : a₀ * (a₁ * a₂ * a₃ * a₄) - b₀ * (b₁ * b₂ * b₃ * b₄) =
            (a₀ - b₀) * b₁ * b₂ * b₃ * b₄ + a₀ * (a₁ - b₁) * b₂ * b₃ * b₄ +
            a₀ * a₁ * (a₂ - b₂) * b₃ * b₄ + a₀ * a₁ * a₂ * (a₃ - b₃) * b₄ +
            a₀ * a₁ * a₂ * a₃ * (a₄ - b₄) := by ring
        rw [hdecomp]
        have hBnn : 0 ≤ B := by linarith
        have h4le : ∀ p q r s : ℝ, |p| ≤ B → |q| ≤ B → |r| ≤ B → |s| ≤ B →
            |p| * |q| * |r| * |s| ≤ B ^ 4 := fun p q r s hp hq hr hs => by
          have m1 := mul_le_mul hp hq (abs_nonneg _) hBnn
          have m2 := mul_le_mul m1 hr (abs_nonneg _) (mul_nonneg hBnn hBnn)
          have m3 := mul_le_mul m2 hs (abs_nonneg _) (mul_nonneg (mul_nonneg hBnn hBnn) hBnn)
          linarith [show B * B * B * B = B ^ 4 by ring]
        have ht1 : |(a₀ - b₀) * b₁ * b₂ * b₃ * b₄| < B ^ 4 * δ := by
          simp only [abs_mul]
          calc |a₀ - b₀| * |b₁| * |b₂| * |b₃| * |b₄| = (|b₁| * |b₂| * |b₃| * |b₄|) * |a₀ - b₀| := by ring
            _ ≤ B ^ 4 * |a₀ - b₀| := mul_le_mul_of_nonneg_right (h4le _ _ _ _ hb1 hb2 hb3 hb4) (abs_nonneg _)
            _ < B ^ 4 * δ := mul_lt_mul_of_pos_left h0 (by positivity)
        have ht2 : |a₀ * (a₁ - b₁) * b₂ * b₃ * b₄| < B ^ 4 * δ := by
          simp only [abs_mul]
          calc |a₀| * |a₁ - b₁| * |b₂| * |b₃| * |b₄| = (|a₀| * |b₂| * |b₃| * |b₄|) * |a₁ - b₁| := by ring
            _ ≤ B ^ 4 * |a₁ - b₁| := mul_le_mul_of_nonneg_right (h4le _ _ _ _ ha0 hb2 hb3 hb4) (abs_nonneg _)
            _ < B ^ 4 * δ := mul_lt_mul_of_pos_left h1 (by positivity)
        have ht3 : |a₀ * a₁ * (a₂ - b₂) * b₃ * b₄| < B ^ 4 * δ := by
          simp only [abs_mul]
          calc |a₀| * |a₁| * |a₂ - b₂| * |b₃| * |b₄| = (|a₀| * |a₁| * |b₃| * |b₄|) * |a₂ - b₂| := by ring
            _ ≤ B ^ 4 * |a₂ - b₂| := mul_le_mul_of_nonneg_right (h4le _ _ _ _ ha0 ha1 hb3 hb4) (abs_nonneg _)
            _ < B ^ 4 * δ := mul_lt_mul_of_pos_left h2 (by positivity)
        have ht4 : |a₀ * a₁ * a₂ * (a₃ - b₃) * b₄| < B ^ 4 * δ := by
          simp only [abs_mul]
          calc |a₀| * |a₁| * |a₂| * |a₃ - b₃| * |b₄| = (|a₀| * |a₁| * |a₂| * |b₄|) * |a₃ - b₃| := by ring
            _ ≤ B ^ 4 * |a₃ - b₃| := mul_le_mul_of_nonneg_right (h4le _ _ _ _ ha0 ha1 ha2 hb4) (abs_nonneg _)
            _ < B ^ 4 * δ := mul_lt_mul_of_pos_left h3 (by positivity)
        have ht5 : |a₀ * a₁ * a₂ * a₃ * (a₄ - b₄)| < B ^ 4 * δ := by
          simp only [abs_mul]
          calc |a₀| * |a₁| * |a₂| * |a₃| * |a₄ - b₄| = (|a₀| * |a₁| * |a₂| * |a₃|) * |a₄ - b₄| := by ring
            _ ≤ B ^ 4 * |a₄ - b₄| := mul_le_mul_of_nonneg_right (h4le _ _ _ _ ha0 ha1 ha2 ha3) (abs_nonneg _)
            _ < B ^ 4 * δ := mul_lt_mul_of_pos_left h4 (by positivity)
        have htri := abs_add_le
          ((a₀ - b₀) * b₁ * b₂ * b₃ * b₄ + a₀ * (a₁ - b₁) * b₂ * b₃ * b₄ +
           a₀ * a₁ * (a₂ - b₂) * b₃ * b₄ + a₀ * a₁ * a₂ * (a₃ - b₃) * b₄)
          (a₀ * a₁ * a₂ * a₃ * (a₄ - b₄))
        have htri2 := abs_add_le
          ((a₀ - b₀) * b₁ * b₂ * b₃ * b₄ + a₀ * (a₁ - b₁) * b₂ * b₃ * b₄ +
           a₀ * a₁ * (a₂ - b₂) * b₃ * b₄)
          (a₀ * a₁ * a₂ * (a₃ - b₃) * b₄)
        have htri3 := abs_add_le
          ((a₀ - b₀) * b₁ * b₂ * b₃ * b₄ + a₀ * (a₁ - b₁) * b₂ * b₃ * b₄)
          (a₀ * a₁ * (a₂ - b₂) * b₃ * b₄)
        have htri4 := abs_add_le ((a₀ - b₀) * b₁ * b₂ * b₃ * b₄) (a₀ * (a₁ - b₁) * b₂ * b₃ * b₄)
        linarith
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδ_e : 5 * B ^ 4 * δ ≤ ε := by
        have h1 : δ ≤ ε / (5 * B ^ 4) := min_le_right _ _
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 5 * B ^ 4 by positivity)
        have h3 : 5 * B ^ 4 * (ε / (5 * B ^ 4)) = ε := by field_simp [show (5 * B ^ 4 : ℝ) ≠ 0 by positivity]
        linarith
      have hbd_a0 : |w (meshCellOrigin N (M n) (meshCellIdx N (M n) (hM_pos n) u))| ≤ B := by
        have h1 := abs_sub_abs_le_abs_sub (w (meshCellOrigin N (M n) (meshCellIdx N (M n) (hM_pos n) u))) (w u)
        have := hw_bd u hu; have : Mw + 1 ≤ B := le_max_left _ _; linarith
      have hbd_a : ∀ (x y : ℝ), |x - y| < δ → |y| ≤ MF → |x| ≤ B := fun x y hxy hy => by
        have h1 := abs_sub_abs_le_abs_sub x y; have : MF + 1 ≤ B := le_max_right _ _; linarith
      have hMF_B : MF ≤ B := le_trans (by linarith) (le_max_right _ _)
      exact lt_of_lt_of_le (h5 _ _ _ _ _ _ _ _ _ _ hbd_a0
        (hbd_a _ _ hd0 (hF_bd 0 u hu)) (hbd_a _ _ hd1 (hF_bd 1 u hu)) (hbd_a _ _ hd2 (hF_bd 2 u hu))
        (le_trans (hF_bd 0 u hu) hMF_B) (le_trans (hF_bd 1 u hu) hMF_B)
        (le_trans (hF_bd 2 u hu) hMF_B) (le_trans (hF_bd 3 u hu) hMF_B)
        hdw hd0 hd1 hd2 hd3) hδ_e
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hprod_unif (ε / ((2 * N) ^ 3 + 1)) (by positivity)
    refine ⟨N₀, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hcont_lim : IntegrableOn (fun u => w u * ∏ i : Fin 4, F i u) (cube3 N) volume :=
      ContinuousOn.integrableOn_compact hcube_compact
        (hw_cont.continuousOn.mul (continuousOn_finsetProd _ fun i _ => hF_cont i))
    have hpw_int : IntegrableOn (fun u =>
        let idx := meshCellIdx N (M n) (hM_pos n)
        let G_pw : Vec3 → Vec3 → ℝ := fun a b =>
          g n (((idx b).1.1 : ℤ) - ((idx a).1.1 : ℤ),
               ((idx b).2.1.1 : ℤ) - ((idx a).2.1.1 : ℤ),
               ((idx b).2.2.1 : ℤ) - ((idx a).2.2.1 : ℤ))
        w (meshCellOrigin N (M n) (idx u)) * ∏ i : Fin 4, ∫ x in cube3 N, G_pw u x * f i (meshCellOrigin N (M n) (idx x)))
        (cube3 N) volume := by
      let Φ : MeshCell (M n) → ℝ := fun j =>
        w (meshCellOrigin N (M n) j) * ∏ i : Fin 4,
          ((N / (M n : ℝ)) ^ 3 * ∑ k : MeshCell (M n),
            g n ((k.1.1 : ℤ) - (j.1.1 : ℤ), (k.2.1.1 : ℤ) - (j.2.1.1 : ℤ), (k.2.2.1 : ℤ) - (j.2.2.1 : ℤ)) *
            f i (meshCellOrigin N (M n) k))
      have heq_Φ : (fun u =>
          let idx := meshCellIdx N (M n) (hM_pos n)
          let G_pw : Vec3 → Vec3 → ℝ := fun a b =>
            g n (((idx b).1.1 : ℤ) - ((idx a).1.1 : ℤ),
                 ((idx b).2.1.1 : ℤ) - ((idx a).2.1.1 : ℤ),
                 ((idx b).2.2.1 : ℤ) - ((idx a).2.2.1 : ℤ))
          w (meshCellOrigin N (M n) (idx u)) * ∏ i : Fin 4, ∫ x in cube3 N, G_pw u x * f i (meshCellOrigin N (M n) (idx x))) =
          fun u => Φ (meshCellIdx N (M n) (hM_pos n) u) := by
        ext u; dsimp only [Φ]; congr 1; refine Finset.prod_congr rfl fun i _ => ?_
        exact sec4_integral_cube3_eq_mesh_sum hN (hM_pos n)
          (fun k => g n ((k.1.1 : ℤ) - ((meshCellIdx N (M n) (hM_pos n) u).1.1 : ℤ),
            (k.2.1.1 : ℤ) - ((meshCellIdx N (M n) (hM_pos n) u).2.1.1 : ℤ),
            (k.2.2.1 : ℤ) - ((meshCellIdx N (M n) (hM_pos n) u).2.2.1 : ℤ)) * f i (meshCellOrigin N (M n) k))
      rw [heq_Φ]
      obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ j : MeshCell (M n), ‖Φ j‖ ≤ B :=
        ⟨∑ j : MeshCell (M n), ‖Φ j‖, fun j => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)⟩
      exact (integrableOn_const (C := B) (hs := hvol_N_ne)).mono'
        ((measurable_of_countable (f := Φ)).comp (measurable_meshCellIdx N (M n) (hM_pos n))).aestronglyMeasurable
        (Eventually.of_forall fun u => hB _)
    rw [← integral_sub hpw_int hcont_lim]
    calc |∫ u in cube3 N, _|
        ≤ ∫ u in cube3 N, |_| := abs_integral_le_integral_abs
      _ ≤ ∫ u in cube3 N, (ε / ((2 * N) ^ 3 + 1)) :=
          setIntegral_mono_on (hpw_int.sub hcont_lim).abs (integrableOn_const (hs := hvol_N_ne))
            (cube3_measurableSet N) (fun u hu => (hN₀ n hn u hu).le)
      _ = (2 * N) ^ 3 * (ε / ((2 * N) ^ 3 + 1)) := by
          rw [setIntegral_const, Measure.real, hvol_N, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      _ < ε := by
          rw [show (2 * N) ^ 3 * (ε / ((2 * N) ^ 3 + 1)) = ε * (2 * N) ^ 3 / ((2 * N) ^ 3 + 1) by ring,
            div_lt_iff₀ (by positivity)]
          nlinarith [hε]
  -- RHS double integral convergence
  have hrhs_tendsto : Tendsto (fun n =>
      let idx := meshCellIdx N (M n) (hM_pos n)
      let G_pw : Vec3 → Vec3 → ℝ := fun a b =>
        g n (((idx b).1.1 : ℤ) - ((idx a).1.1 : ℤ),
             ((idx b).2.1.1 : ℤ) - ((idx a).2.1.1 : ℤ),
             ((idx b).2.2.1 : ℤ) - ((idx a).2.2.1 : ℤ))
      let w_pw : Vec3 → ℝ := fun u => w (meshCellOrigin N (M n) (idx u))
      let F_pw : Fin 4 → Vec3 → ℝ := fun i u => ∫ x in cube3 N, G_pw u x * f i (meshCellOrigin N (M n) (idx x))
      ∑ π ∈ pairings, ∫ u in cube3 N, ∫ v in cube3 N,
        w_pw u * w_pw v * (G_pw u v) ^ 2 * contPairingH F_pw u v π)
      atTop (nhds (∑ π ∈ pairings, ∫ u in cube3 N, ∫ v in cube3 N,
        w u * w v * (G (sub3 u v)) ^ 2 * contPairingH F u v π)) := by
    refine tendsto_finsetSum pairings fun π _ => ?_
    have hsq_L1 := sec4_mesh_sq_L1_tendsto hN M hM_pos hM_top g G hG_even hG2_int hG12_int hG12_L1
    set B : ℝ := max (Mw + 1) (MF + 1)
    have hB_ge1 : 1 ≤ B := le_trans (by linarith [le_max_right Mw0 (1 : ℝ)]) (le_max_left _ _)
    have hK_bd : ∀ u ∈ cube3 N, ∀ v ∈ cube3 N, |w u * w v * contPairingH F u v π| ≤ 4 * B ^ 6 := by
      intro u hu v hv
      have hwu : |w u| ≤ B := le_trans (hw_bd u hu) (le_trans (by linarith) (le_max_left _ _))
      have hwv : |w v| ≤ B := le_trans (hw_bd v hv) (le_trans (by linarith) (le_max_left _ _))
      have hF' : ∀ i, ∀ a ∈ cube3 N, |F i a| ≤ B := fun i a ha =>
        le_trans (hF_bd i a ha) (le_trans (by linarith) (le_max_right _ _))
      have hH_bd : ∀ i j, |contH F i j u v| ≤ 2 * B ^ 2 := fun i j => by
        unfold contH
        have h1 : |F i u * F j v| ≤ B ^ 2 := by
          rw [abs_mul, sq]; exact mul_le_mul (hF' i u hu) (hF' j v hv) (abs_nonneg _) (by linarith)
        have h2 : |F i v * F j u| ≤ B ^ 2 := by
          rw [abs_mul, sq]; exact mul_le_mul (hF' i v hv) (hF' j u hu) (abs_nonneg _) (by linarith)
        linarith [abs_add_le (F i u * F j v) (F i v * F j u)]
      have hP_bd : |contPairingH F u v π| ≤ 4 * B ^ 4 := by
        cases π
        · simp only [contPairingH, abs_mul]; have hm := mul_le_mul (hH_bd 0 1) (hH_bd 2 3) (abs_nonneg _) (by positivity); linarith
        · simp only [contPairingH, abs_mul]; have hm := mul_le_mul (hH_bd 0 2) (hH_bd 1 3) (abs_nonneg _) (by positivity); linarith
        · simp only [contPairingH, abs_mul]; have hm := mul_le_mul (hH_bd 0 3) (hH_bd 1 2) (abs_nonneg _) (by positivity); linarith
      rw [abs_mul, abs_mul]
      have hm1 := mul_le_mul hwu hwv (abs_nonneg _) (by linarith)
      have hm2 := mul_le_mul hm1 hP_bd (abs_nonneg _) (by positivity)
      linarith [show B * B * (4 * B ^ 4) = 4 * B ^ 6 by ring]
    have hK_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ u ∈ cube3 N, ∀ v ∈ cube3 N,
        let idx := meshCellIdx N (M n) (hM_pos n)
        let G_pw : Vec3 → Vec3 → ℝ := fun a b =>
          g n (((idx b).1.1 : ℤ) - ((idx a).1.1 : ℤ),
               ((idx b).2.1.1 : ℤ) - ((idx a).2.1.1 : ℤ),
               ((idx b).2.2.1 : ℤ) - ((idx a).2.2.1 : ℤ))
        let w_pw : Vec3 → ℝ := fun a => w (meshCellOrigin N (M n) (idx a))
        let F_pw : Fin 4 → Vec3 → ℝ := fun i a => ∫ x in cube3 N, G_pw a x * f i (meshCellOrigin N (M n) (idx x))
        |w_pw u * w_pw v * contPairingH F_pw u v π - w u * w v * contPairingH F u v π| < ε := by
      intro ε hε
      set δ : ℝ := min 1 (ε / (24 * B ^ 5))
      have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
      obtain ⟨Nw, hNw⟩ := hw_unif δ hδ_pos
      obtain ⟨N0, hN0⟩ := hF_unif 0 δ hδ_pos
      obtain ⟨N1, hN1⟩ := hF_unif 1 δ hδ_pos
      obtain ⟨N2, hN2⟩ := hF_unif 2 δ hδ_pos
      obtain ⟨N3, hN3⟩ := hF_unif 3 δ hδ_pos
      refine ⟨max Nw (max (max N0 N1) (max N2 N3)), fun n hn u hu v hv => ?_⟩
      dsimp only
      set idx := meshCellIdx N (M n) (hM_pos n)
      set G_pw : Vec3 → Vec3 → ℝ := fun a b =>
        g n (((idx b).1.1 : ℤ) - ((idx a).1.1 : ℤ),
             ((idx b).2.1.1 : ℤ) - ((idx a).2.1.1 : ℤ),
             ((idx b).2.2.1 : ℤ) - ((idx a).2.2.1 : ℤ))
      set w_pw : Vec3 → ℝ := fun a => w (meshCellOrigin N (M n) (idx a))
      set F_pw : Fin 4 → Vec3 → ℝ := fun i a => ∫ x in cube3 N, G_pw a x * f i (meshCellOrigin N (M n) (idx x))
      have hdw : ∀ a ∈ cube3 N, |w_pw a - w a| < δ := fun a ha => hNw n (le_trans (le_max_left _ _) hn) a ha
      have hdF : ∀ i : Fin 4, ∀ a ∈ cube3 N, |F_pw i a - F i a| < δ := fun i a ha => by
        fin_cases i
        · exact hN0 n (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn) a ha
        · exact hN1 n (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn) a ha
        · exact hN2 n (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn) a ha
        · exact hN3 n (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn) a ha
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hBnn : 0 ≤ B := by linarith
      have hwb : ∀ a ∈ cube3 N, |w a| ≤ B ∧ |w_pw a| ≤ B := fun a ha => by
        have h1 : |w a| ≤ Mw := hw_bd a ha
        have h2 := abs_sub_abs_le_abs_sub (w_pw a) (w a)
        have h3 := hdw a ha
        have h4 : Mw + 1 ≤ B := le_max_left _ _
        exact ⟨by linarith, by linarith⟩
      have hFb : ∀ i : Fin 4, ∀ a ∈ cube3 N, |F i a| ≤ B ∧ |F_pw i a| ≤ B := fun i a ha => by
        have h1 : |F i a| ≤ MF := hF_bd i a ha
        have h2 := abs_sub_abs_le_abs_sub (F_pw i a) (F i a)
        have h3 := hdF i a ha
        have h4 : MF + 1 ≤ B := le_max_right _ _
        exact ⟨by linarith, by linarith⟩
      have hprod2 : ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁| ≤ B → |b₂| ≤ B → |a₁ - b₁| < δ → |a₂ - b₂| < δ →
          |a₁ * a₂ - b₁ * b₂| < 2 * B * δ := by
        intro a₁ a₂ b₁ b₂ ha1 hb2 h1 h2
        have hd : a₁ * a₂ - b₁ * b₂ = a₁ * (a₂ - b₂) + (a₁ - b₁) * b₂ := by ring
        rw [hd]
        have ht1 : |a₁ * (a₂ - b₂)| < B * δ := by
          rw [abs_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha1 (abs_nonneg _))
            (mul_lt_mul_of_pos_left h2 (by positivity))
        have ht2 : |(a₁ - b₁) * b₂| < B * δ := by
          rw [abs_mul, mul_comm]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb2 (abs_nonneg _))
            (mul_lt_mul_of_pos_left h1 (by positivity))
        linarith [abs_add_le (a₁ * (a₂ - b₂)) ((a₁ - b₁) * b₂)]
      have hH_diff : ∀ i j, |contH F_pw i j u v - contH F i j u v| < 4 * B * δ ∧
          |contH F_pw i j u v| ≤ 2 * B ^ 2 ∧ |contH F i j u v| ≤ 2 * B ^ 2 := by
        intro i j
        refine ⟨?_, ?_, ?_⟩
        · unfold contH
          have hd : F_pw i u * F_pw j v + F_pw i v * F_pw j u - (F i u * F j v + F i v * F j u) =
              (F_pw i u * F_pw j v - F i u * F j v) + (F_pw i v * F_pw j u - F i v * F j u) := by ring
          rw [hd]
          have h1 := hprod2 _ _ _ _ (hFb i u hu).2 (hFb j v hv).1 (hdF i u hu) (hdF j v hv)
          have h2 := hprod2 _ _ _ _ (hFb i v hv).2 (hFb j u hu).1 (hdF i v hv) (hdF j u hu)
          linarith [abs_add_le (F_pw i u * F_pw j v - F i u * F j v) (F_pw i v * F_pw j u - F i v * F j u)]
        · unfold contH
          have h1 : |F_pw i u * F_pw j v| ≤ B ^ 2 := by
            rw [abs_mul, sq]; exact mul_le_mul (hFb i u hu).2 (hFb j v hv).2 (abs_nonneg _) hBnn
          have h2 : |F_pw i v * F_pw j u| ≤ B ^ 2 := by
            rw [abs_mul, sq]; exact mul_le_mul (hFb i v hv).2 (hFb j u hu).2 (abs_nonneg _) hBnn
          linarith [abs_add_le (F_pw i u * F_pw j v) (F_pw i v * F_pw j u)]
        · unfold contH
          have h1 : |F i u * F j v| ≤ B ^ 2 := by
            rw [abs_mul, sq]; exact mul_le_mul (hFb i u hu).1 (hFb j v hv).1 (abs_nonneg _) hBnn
          have h2 : |F i v * F j u| ≤ B ^ 2 := by
            rw [abs_mul, sq]; exact mul_le_mul (hFb i v hv).1 (hFb j u hu).1 (abs_nonneg _) hBnn
          linarith [abs_add_le (F i u * F j v) (F i v * F j u)]
      have hP_diff : |contPairingH F_pw u v π - contPairingH F u v π| < 16 * B ^ 3 * δ ∧
          |contPairingH F_pw u v π| ≤ 4 * B ^ 4 ∧ |contPairingH F u v π| ≤ 4 * B ^ 4 := by
        have hstep : ∀ A₁ A₂ C₁ C₂ : ℝ, |A₁ - C₁| < 4 * B * δ → |A₂ - C₂| < 4 * B * δ →
            |A₁| ≤ 2 * B ^ 2 → |C₂| ≤ 2 * B ^ 2 → |A₂| ≤ 2 * B ^ 2 → |C₁| ≤ 2 * B ^ 2 →
            |A₁ * A₂ - C₁ * C₂| < 16 * B ^ 3 * δ ∧ |A₁ * A₂| ≤ 4 * B ^ 4 ∧ |C₁ * C₂| ≤ 4 * B ^ 4 := by
          intro A₁ A₂ C₁ C₂ h1 h2 hA1 hC2 hA2 hC1
          refine ⟨?_, ?_, ?_⟩
          · have hd : A₁ * A₂ - C₁ * C₂ = A₁ * (A₂ - C₂) + (A₁ - C₁) * C₂ := by ring
            rw [hd]
            have ht1 : |A₁ * (A₂ - C₂)| < 8 * B ^ 3 * δ := by
              rw [abs_mul]
              calc |A₁| * |A₂ - C₂| ≤ (2 * B ^ 2) * |A₂ - C₂| := mul_le_mul_of_nonneg_right hA1 (abs_nonneg _)
                _ < (2 * B ^ 2) * (4 * B * δ) := mul_lt_mul_of_pos_left h2 (by positivity)
                _ = 8 * B ^ 3 * δ := by ring
            have ht2 : |(A₁ - C₁) * C₂| < 8 * B ^ 3 * δ := by
              rw [abs_mul, mul_comm]
              calc |C₂| * |A₁ - C₁| ≤ (2 * B ^ 2) * |A₁ - C₁| := mul_le_mul_of_nonneg_right hC2 (abs_nonneg _)
                _ < (2 * B ^ 2) * (4 * B * δ) := mul_lt_mul_of_pos_left h1 (by positivity)
                _ = 8 * B ^ 3 * δ := by ring
            linarith [abs_add_le (A₁ * (A₂ - C₂)) ((A₁ - C₁) * C₂)]
          · rw [abs_mul]; have hm := mul_le_mul hA1 hA2 (abs_nonneg _) (by positivity); linarith
          · rw [abs_mul]; have hm := mul_le_mul hC1 hC2 (abs_nonneg _) (by positivity); linarith
        cases π <;> simp only [contPairingH]
        · exact hstep _ _ _ _ (hH_diff 0 1).1 (hH_diff 2 3).1 (hH_diff 0 1).2.1 (hH_diff 2 3).2.2
            (hH_diff 2 3).2.1 (hH_diff 0 1).2.2
        · exact hstep _ _ _ _ (hH_diff 0 2).1 (hH_diff 1 3).1 (hH_diff 0 2).2.1 (hH_diff 1 3).2.2
            (hH_diff 1 3).2.1 (hH_diff 0 2).2.2
        · exact hstep _ _ _ _ (hH_diff 0 3).1 (hH_diff 1 2).1 (hH_diff 0 3).2.1 (hH_diff 1 2).2.2
            (hH_diff 1 2).2.1 (hH_diff 0 3).2.2
      have hww_diff : |w_pw u * w_pw v - w u * w v| < 2 * B * δ :=
        hprod2 _ _ _ _ (hwb u hu).2 (hwb v hv).1 (hdw u hu) (hdw v hv)
      have hww_bd : |w_pw u * w_pw v| ≤ B ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul (hwb u hu).2 (hwb v hv).2 (abs_nonneg _) hBnn
      have hdecomp : w_pw u * w_pw v * contPairingH F_pw u v π - w u * w v * contPairingH F u v π =
          (w_pw u * w_pw v) * (contPairingH F_pw u v π - contPairingH F u v π) +
          (w_pw u * w_pw v - w u * w v) * contPairingH F u v π := by ring
      rw [hdecomp]
      have ht1 : |(w_pw u * w_pw v) * (contPairingH F_pw u v π - contPairingH F u v π)| < 16 * B ^ 5 * δ := by
        rw [abs_mul]
        calc _ ≤ B ^ 2 * |contPairingH F_pw u v π - contPairingH F u v π| :=
              mul_le_mul_of_nonneg_right hww_bd (abs_nonneg _)
          _ < B ^ 2 * (16 * B ^ 3 * δ) := mul_lt_mul_of_pos_left hP_diff.1 (by positivity)
          _ = 16 * B ^ 5 * δ := by ring
      have ht2 : |(w_pw u * w_pw v - w u * w v) * contPairingH F u v π| < 8 * B ^ 5 * δ := by
        rw [abs_mul, mul_comm]
        calc _ ≤ (4 * B ^ 4) * |w_pw u * w_pw v - w u * w v| :=
              mul_le_mul_of_nonneg_right hP_diff.2.2 (abs_nonneg _)
          _ < (4 * B ^ 4) * (2 * B * δ) := mul_lt_mul_of_pos_left hww_diff (by positivity)
          _ = 8 * B ^ 5 * δ := by ring
      have hδ_e : 24 * B ^ 5 * δ ≤ ε := by
        have h1 : δ ≤ ε / (24 * B ^ 5) := min_le_right _ _
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 24 * B ^ 5 by positivity)
        have h3 : 24 * B ^ 5 * (ε / (24 * B ^ 5)) = ε := by field_simp [show (24 * B ^ 5 : ℝ) ≠ 0 by positivity]
        linarith
      linarith [abs_add_le ((w_pw u * w_pw v) * (contPairingH F_pw u v π - contPairingH F u v π))
        ((w_pw u * w_pw v - w u * w v) * contPairingH F u v π)]
    set IG2 : ℝ := (2 * N) ^ 3 * (∫ z in cube3 (2 * N), (G z) ^ 2)
    have hIG2_nn : 0 ≤ IG2 := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    have hG2_2N : IntegrableOn (fun z => (G z) ^ 2) (cube3 (2 * N)) volume :=
      hG2_int.mono_set (fun z hz => by
        simp only [cube3, Set.mem_prod, Set.mem_Icc] at hz ⊢
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    rw [Metric.tendsto_atTop]
    intro ε hε
    set η_K : ℝ := min 1 (ε / (2 * (IG2 + 1)))
    have hηK : 0 < η_K := lt_min one_pos (by positivity)
    set C_K : ℝ := 4 * B ^ 6 + 1
    have hCK_pos : 0 < C_K := by positivity
    obtain ⟨N₁, hN₁⟩ := hK_unif η_K hηK
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hsq_L1) (ε / (2 * C_K)) (by positivity)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    dsimp only
    rw [Real.dist_eq]
    set idx := meshCellIdx N (M n) (hM_pos n)
    set G_pw : Vec3 → Vec3 → ℝ := fun a b =>
      g n (((idx b).1.1 : ℤ) - ((idx a).1.1 : ℤ),
           ((idx b).2.1.1 : ℤ) - ((idx a).2.1.1 : ℤ),
           ((idx b).2.2.1 : ℤ) - ((idx a).2.2.1 : ℤ))
    set w_pw : Vec3 → ℝ := fun a => w (meshCellOrigin N (M n) (idx a))
    set F_pw : Fin 4 → Vec3 → ℝ := fun i a => ∫ x in cube3 N, G_pw a x * f i (meshCellOrigin N (M n) (idx x))
    have hm_idx := measurable_meshCellIdx N (M n) (hM_pos n)
    have hK_n : ∀ u ∈ cube3 N, ∀ v ∈ cube3 N,
        |w_pw u * w_pw v * contPairingH F_pw u v π - w u * w v * contPairingH F u v π| < η_K :=
      hN₁ n (le_trans (le_max_left _ _) hn)
    have hK_pw_bd : ∀ u ∈ cube3 N, ∀ v ∈ cube3 N, |w_pw u * w_pw v * contPairingH F_pw u v π| ≤ C_K :=
      fun u hu v hv => by
        have h1 := abs_sub_abs_le_abs_sub (w_pw u * w_pw v * contPairingH F_pw u v π)
          (w u * w v * contPairingH F u v π)
        have h2 := hK_n u hu v hv
        have h3 := hK_bd u hu v hv
        have h4 : η_K ≤ 1 := min_le_left _ _
        linarith
    have hsq_n : (∫ u in cube3 N, ∫ v in cube3 N, |(G_pw u v) ^ 2 - (G (sub3 u v)) ^ 2|) < ε / (2 * C_K) := by
      have h1 := hN₂ n (le_trans (le_max_right _ _) hn)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _)] at h1
    have hG2_v : ∀ u ∈ cube3 N,
        IntegrableOn (fun v => (G (sub3 u v)) ^ 2) (cube3 N) volume ∧
        (∫ v in cube3 N, (G (sub3 u v)) ^ 2) ≤ ∫ z in cube3 (2 * N), (G z) ^ 2 := by
      intro u hu
      have hcongr : Set.EqOn (fun v => (G (sub3 u v)) ^ 2) (fun v => (G (sub3 v u)) ^ 2) (cube3 N) := by
        intro v _; dsimp only; have hneg : neg3 (sub3 v u) = sub3 u v := by unfold neg3 sub3; ext <;> dsimp only <;> ring
        rw [← hG_even (sub3 v u), hneg]
      have hsh := shift_sub3_integrable_and_le hu hG2_2N
      refine ⟨hsh.1.congr_fun hcongr.symm (cube3_measurableSet N), ?_⟩
      rw [setIntegral_congr_fun (cube3_measurableSet N) hcongr]
      have h1 : (∫ v in cube3 N, |(G (sub3 v u)) ^ 2|) = ∫ v in cube3 N, (G (sub3 v u)) ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun _ => abs_of_nonneg (sq_nonneg _))
      have h2 : (∫ z in cube3 (2 * N), |(G z) ^ 2|) = ∫ z in cube3 (2 * N), (G z) ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun _ => abs_of_nonneg (sq_nonneg _))
      linarith [hsh.2]
    have hF_cell : ∀ i a, F_pw i a = (N / (M n : ℝ)) ^ 3 * ∑ l : MeshCell (M n),
        g n ((l.1.1 : ℤ) - ((idx a).1.1 : ℤ), (l.2.1.1 : ℤ) - ((idx a).2.1.1 : ℤ),
             (l.2.2.1 : ℤ) - ((idx a).2.2.1 : ℤ)) * f i (meshCellOrigin N (M n) l) :=
      fun i a => sec4_integral_cube3_eq_mesh_sum hN (hM_pos n)
        (fun l => g n ((l.1.1 : ℤ) - ((idx a).1.1 : ℤ), (l.2.1.1 : ℤ) - ((idx a).2.1.1 : ℤ),
             (l.2.2.1 : ℤ) - ((idx a).2.2.1 : ℤ)) * f i (meshCellOrigin N (M n) l))
    have hpw_inner_int : ∀ u ∈ cube3 N, IntegrableOn (fun v =>
        w_pw u * w_pw v * (G_pw u v) ^ 2 * contPairingH F_pw u v π) (cube3 N) volume := by
      intro u _
      let Ψ : MeshCell (M n) → ℝ := fun k =>
        w_pw u * w (meshCellOrigin N (M n) k) *
          (g n ((k.1.1 : ℤ) - ((idx u).1.1 : ℤ), (k.2.1.1 : ℤ) - ((idx u).2.1.1 : ℤ),
                (k.2.2.1 : ℤ) - ((idx u).2.2.1 : ℤ))) ^ 2 *
          contPairingH (fun i a => (N / (M n : ℝ)) ^ 3 * ∑ l : MeshCell (M n),
            g n ((l.1.1 : ℤ) - ((idx a).1.1 : ℤ), (l.2.1.1 : ℤ) - ((idx a).2.1.1 : ℤ),
                 (l.2.2.1 : ℤ) - ((idx a).2.2.1 : ℤ)) * f i (meshCellOrigin N (M n) l))
            u (meshCellOrigin N (M n) k) π
      have hidx_o : ∀ j : MeshCell (M n), idx (meshCellOrigin N (M n) j) = j :=
        meshCellIdx_origin hN (hM_pos n)
      have heq_v : (fun v => w_pw u * w_pw v * (G_pw u v) ^ 2 * contPairingH F_pw u v π) =
          fun v => Ψ (idx v) := by
        ext v; dsimp only [Ψ, w_pw, G_pw]; congr 1
        cases π <;> simp only [contPairingH, contH, hF_cell, hidx_o]
      rw [heq_v]
      obtain ⟨MΨ, hMΨ⟩ : ∃ MΨ : ℝ, ∀ k : MeshCell (M n), ‖Ψ k‖ ≤ MΨ :=
        ⟨∑ k : MeshCell (M n), ‖Ψ k‖, fun k => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ k)⟩
      exact (integrableOn_const (C := MΨ) (hs := hvol_N_ne)).mono'
        ((measurable_of_countable (f := Ψ)).comp hm_idx).aestronglyMeasurable (Eventually.of_forall fun v => hMΨ (idx v))
    have hlim_inner_int : ∀ u ∈ cube3 N, IntegrableOn (fun v =>
        w u * w v * (G (sub3 u v)) ^ 2 * contPairingH F u v π) (cube3 N) volume := by
      intro u hu
      have hmeas_v : AEStronglyMeasurable (fun v => w u * w v * contPairingH F u v π)
          (volume.restrict (cube3 N)) := by
        have hcont_P : ContinuousOn (fun v => contPairingH F u v π) (cube3 N) := by
          have hH : ∀ i j, ContinuousOn (fun v => contH F i j u v) (cube3 N) := fun i j =>
            (continuousOn_const.mul (hF_cont j)).add ((hF_cont i).mul continuousOn_const)
          cases π <;> exact (hH _ _).mul (hH _ _)
        exact ((continuousOn_const.mul hw_cont.continuousOn).mul hcont_P).aestronglyMeasurable
          (cube3_measurableSet N)
      have hrew : (fun v => w u * w v * (G (sub3 u v)) ^ 2 * contPairingH F u v π) =
          fun v => (w u * w v * contPairingH F u v π) * (G (sub3 u v)) ^ 2 := by ext v; ring
      rw [hrew]
      refine ((hG2_v u hu).1.const_mul (4 * B ^ 6)).mono' (hmeas_v.mul (hG2_v u hu).1.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (cube3_measurableSet N)] with v hv
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (G (sub3 u v)))]
      exact mul_le_mul_of_nonneg_right (hK_bd u hu v hv) (sq_nonneg _)
    have hpw_outer_int : IntegrableOn (fun u => ∫ v in cube3 N,
        w_pw u * w_pw v * (G_pw u v) ^ 2 * contPairingH F_pw u v π) (cube3 N) volume := by
      let Ω : MeshCell (M n) → ℝ := fun j =>
        (N / (M n : ℝ)) ^ 3 * ∑ k : MeshCell (M n),
          w (meshCellOrigin N (M n) j) * w (meshCellOrigin N (M n) k) *
            (g n ((k.1.1 : ℤ) - (j.1.1 : ℤ), (k.2.1.1 : ℤ) - (j.2.1.1 : ℤ), (k.2.2.1 : ℤ) - (j.2.2.1 : ℤ))) ^ 2 *
            contPairingH (fun i a => (N / (M n : ℝ)) ^ 3 * ∑ l : MeshCell (M n),
              g n ((l.1.1 : ℤ) - ((idx a).1.1 : ℤ), (l.2.1.1 : ℤ) - ((idx a).2.1.1 : ℤ),
                   (l.2.2.1 : ℤ) - ((idx a).2.2.1 : ℤ)) * f i (meshCellOrigin N (M n) l))
              (meshCellOrigin N (M n) j) (meshCellOrigin N (M n) k) π
      have hidx_o : ∀ j : MeshCell (M n), idx (meshCellOrigin N (M n) j) = j :=
        meshCellIdx_origin hN (hM_pos n)
      have heq_Ω : (fun u => ∫ v in cube3 N, w_pw u * w_pw v * (G_pw u v) ^ 2 * contPairingH F_pw u v π) =
          fun u => Ω (idx u) := by
        ext u; dsimp only [Ω]
        let innerΩ : MeshCell (M n) → ℝ := fun k =>
          w (meshCellOrigin N (M n) (idx u)) * w (meshCellOrigin N (M n) k) *
            (g n ((k.1.1 : ℤ) - ((idx u).1.1 : ℤ), (k.2.1.1 : ℤ) - ((idx u).2.1.1 : ℤ),
                  (k.2.2.1 : ℤ) - ((idx u).2.2.1 : ℤ))) ^ 2 *
            contPairingH (fun i a => (N / (M n : ℝ)) ^ 3 * ∑ l : MeshCell (M n),
              g n ((l.1.1 : ℤ) - ((idx a).1.1 : ℤ), (l.2.1.1 : ℤ) - ((idx a).2.1.1 : ℤ),
                   (l.2.2.1 : ℤ) - ((idx a).2.2.1 : ℤ)) * f i (meshCellOrigin N (M n) l))
              (meshCellOrigin N (M n) (idx u)) (meshCellOrigin N (M n) k) π
        have hcongr : (fun v => w_pw u * w_pw v * (G_pw u v) ^ 2 * contPairingH F_pw u v π) =
            fun v => innerΩ (idx v) := by
          ext v; dsimp only [innerΩ, w_pw, G_pw]; congr 1
          cases π <;> simp only [contPairingH, contH, hF_cell, hidx_o]
        rw [hcongr]; exact sec4_integral_cube3_eq_mesh_sum hN (hM_pos n) innerΩ
      rw [heq_Ω]
      obtain ⟨MΩ, hMΩ⟩ : ∃ MΩ : ℝ, ∀ j : MeshCell (M n), ‖Ω j‖ ≤ MΩ :=
        ⟨∑ j : MeshCell (M n), ‖Ω j‖, fun j => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)⟩
      exact (integrableOn_const (C := MΩ) (hs := hvol_N_ne)).mono'
        ((measurable_of_countable (f := Ω)).comp hm_idx).aestronglyMeasurable (Eventually.of_forall fun u => hMΩ _)
    have hG2_joint : AEStronglyMeasurable (fun p : Vec3 × Vec3 => (G (sub3 p.1 p.2)) ^ 2)
        ((volume.restrict (cube3 N)).prod (volume.restrict (cube3 N))) :=
      (integrable_sub3_prod_cube3 hN.le hG2_2N).aestronglyMeasurable
    have hlim_outer_int : IntegrableOn (fun u => ∫ v in cube3 N,
        w u * w v * (G (sub3 u v)) ^ 2 * contPairingH F u v π) (cube3 N) volume := by
      have hK_joint : AEStronglyMeasurable (fun p : Vec3 × Vec3 => w p.1 * w p.2 * contPairingH F p.1 p.2 π)
          ((volume.restrict (cube3 N)).prod (volume.restrict (cube3 N))) := by
        have hH : ∀ i j, ContinuousOn (fun p : Vec3 × Vec3 => contH F i j p.1 p.2) (cube3 N ×ˢ cube3 N) := fun i j =>
          ((hF_cont i).comp continuousOn_fst (fun p hp => hp.1) |>.mul
            ((hF_cont j).comp continuousOn_snd (fun p hp => hp.2))).add
          ((hF_cont i).comp continuousOn_snd (fun p hp => hp.2) |>.mul
            ((hF_cont j).comp continuousOn_fst (fun p hp => hp.1)))
        have hP : ContinuousOn (fun p : Vec3 × Vec3 => contPairingH F p.1 p.2 π) (cube3 N ×ˢ cube3 N) := by
          cases π <;> exact (hH _ _).mul (hH _ _)
        have hcont_all : ContinuousOn (fun p : Vec3 × Vec3 => w p.1 * w p.2 * contPairingH F p.1 p.2 π)
            (cube3 N ×ˢ cube3 N) :=
          (((hw_cont.comp continuous_fst).mul (hw_cont.comp continuous_snd)).continuousOn).mul hP
        rw [Measure.prod_restrict]
        exact hcont_all.aestronglyMeasurable ((cube3_measurableSet N).prod (cube3_measurableSet N))
      have hmul_joint : AEStronglyMeasurable
          (fun p : Vec3 × Vec3 => w p.1 * w p.2 * (G (sub3 p.1 p.2)) ^ 2 * contPairingH F p.1 p.2 π)
          ((volume.restrict (cube3 N)).prod (volume.restrict (cube3 N))) :=
        (hK_joint.mul hG2_joint).congr (Eventually.of_forall fun p => by simp only [Pi.mul_apply]; ring)
      have hmeas_out : AEStronglyMeasurable (fun u => ∫ v in cube3 N,
          w u * w v * (G (sub3 u v)) ^ 2 * contPairingH F u v π) (volume.restrict (cube3 N)) :=
        hmul_joint.integral_prod_right'
      refine (integrableOn_const (C := 4 * B ^ 6 * ∫ z in cube3 (2 * N), (G z) ^ 2) (hs := hvol_N_ne)).mono'
        hmeas_out ?_
      filter_upwards [ae_restrict_mem (cube3_measurableSet N)] with u hu
      rw [Real.norm_eq_abs]
      calc |∫ v in cube3 N, w u * w v * (G (sub3 u v)) ^ 2 * contPairingH F u v π|
          ≤ ∫ v in cube3 N, |w u * w v * (G (sub3 u v)) ^ 2 * contPairingH F u v π| := abs_integral_le_integral_abs
        _ ≤ ∫ v in cube3 N, (4 * B ^ 6) * (G (sub3 u v)) ^ 2 := by
            refine setIntegral_mono_on (hlim_inner_int u hu).abs ((hG2_v u hu).1.const_mul _)
              (cube3_measurableSet N) (fun v hv => ?_)
            have hrew : w u * w v * (G (sub3 u v)) ^ 2 * contPairingH F u v π =
                (w u * w v * contPairingH F u v π) * (G (sub3 u v)) ^ 2 := by ring
            rw [hrew, abs_mul, abs_of_nonneg (sq_nonneg (G (sub3 u v)))]
            exact mul_le_mul_of_nonneg_right (hK_bd u hu v hv) (sq_nonneg _)
        _ = 4 * B ^ 6 * ∫ v in cube3 N, (G (sub3 u v)) ^ 2 := integral_const_mul _ _
        _ ≤ 4 * B ^ 6 * ∫ z in cube3 (2 * N), (G z) ^ 2 := mul_le_mul_of_nonneg_left (hG2_v u hu).2 (by positivity)
    rw [← integral_sub hpw_outer_int hlim_outer_int]
    have hpt_u : ∀ u ∈ cube3 N,
        |(∫ v in cube3 N, w_pw u * w_pw v * (G_pw u v) ^ 2 * contPairingH F_pw u v π) -
         (∫ v in cube3 N, w u * w v * (G (sub3 u v)) ^ 2 * contPairingH F u v π)| ≤
        C_K * (∫ v in cube3 N, |(G_pw u v) ^ 2 - (G (sub3 u v)) ^ 2|) +
        η_K * (∫ z in cube3 (2 * N), (G z) ^ 2) := by
      intro u hu
      rw [← integral_sub (hpw_inner_int u hu) (hlim_inner_int u hu)]
      have hGpw2_v : IntegrableOn (fun v => (G_pw u v) ^ 2) (cube3 N) volume := by
        let Φ : MeshCell (M n) → ℝ := fun k =>
          (g n ((k.1.1 : ℤ) - ((idx u).1.1 : ℤ), (k.2.1.1 : ℤ) - ((idx u).2.1.1 : ℤ),
                (k.2.2.1 : ℤ) - ((idx u).2.2.1 : ℤ))) ^ 2
        obtain ⟨MΦ, hMΦ⟩ : ∃ MΦ : ℝ, ∀ k : MeshCell (M n), ‖Φ k‖ ≤ MΦ :=
          ⟨∑ k : MeshCell (M n), ‖Φ k‖, fun k => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ k)⟩
        exact (integrableOn_const (C := MΦ) (hs := hvol_N_ne)).mono'
          ((measurable_of_countable (f := Φ)).comp hm_idx).aestronglyMeasurable (Eventually.of_forall fun v => hMΦ (idx v))
      have hint_diff : IntegrableOn (fun v => |(G_pw u v) ^ 2 - (G (sub3 u v)) ^ 2|) (cube3 N) volume :=
        (hGpw2_v.sub (hG2_v u hu).1).abs
      calc |∫ v in cube3 N, (w_pw u * w_pw v * (G_pw u v) ^ 2 * contPairingH F_pw u v π -
              w u * w v * (G (sub3 u v)) ^ 2 * contPairingH F u v π)|
          ≤ ∫ v in cube3 N, |w_pw u * w_pw v * (G_pw u v) ^ 2 * contPairingH F_pw u v π -
              w u * w v * (G (sub3 u v)) ^ 2 * contPairingH F u v π| := abs_integral_le_integral_abs
        _ ≤ ∫ v in cube3 N, (C_K * |(G_pw u v) ^ 2 - (G (sub3 u v)) ^ 2| + η_K * (G (sub3 u v)) ^ 2) := by
            refine setIntegral_mono_on ((hpw_inner_int u hu).sub (hlim_inner_int u hu)).abs
              ((hint_diff.const_mul C_K).add ((hG2_v u hu).1.const_mul η_K))
              (cube3_measurableSet N) (fun v hv => ?_)
            have hd : w_pw u * w_pw v * (G_pw u v) ^ 2 * contPairingH F_pw u v π -
                w u * w v * (G (sub3 u v)) ^ 2 * contPairingH F u v π =
                (w_pw u * w_pw v * contPairingH F_pw u v π) * ((G_pw u v) ^ 2 - (G (sub3 u v)) ^ 2) +
                (w_pw u * w_pw v * contPairingH F_pw u v π - w u * w v * contPairingH F u v π) * (G (sub3 u v)) ^ 2 := by
              ring
            rw [hd]
            have h1 : |(w_pw u * w_pw v * contPairingH F_pw u v π) * ((G_pw u v) ^ 2 - (G (sub3 u v)) ^ 2)| ≤
                C_K * |(G_pw u v) ^ 2 - (G (sub3 u v)) ^ 2| := by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hK_pw_bd u hu v hv) (abs_nonneg _)
            have h2 : |(w_pw u * w_pw v * contPairingH F_pw u v π - w u * w v * contPairingH F u v π) *
                (G (sub3 u v)) ^ 2| ≤ η_K * (G (sub3 u v)) ^ 2 := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg (G (sub3 u v)))]
              exact mul_le_mul_of_nonneg_right (hK_n u hu v hv).le (sq_nonneg _)
            linarith [abs_add_le
              ((w_pw u * w_pw v * contPairingH F_pw u v π) * ((G_pw u v) ^ 2 - (G (sub3 u v)) ^ 2))
              ((w_pw u * w_pw v * contPairingH F_pw u v π - w u * w v * contPairingH F u v π) * (G (sub3 u v)) ^ 2)]
        _ = C_K * (∫ v in cube3 N, |(G_pw u v) ^ 2 - (G (sub3 u v)) ^ 2|) +
            η_K * (∫ v in cube3 N, (G (sub3 u v)) ^ 2) := by
            rw [integral_add (hint_diff.const_mul C_K) ((hG2_v u hu).1.const_mul η_K),
              integral_const_mul, integral_const_mul]
        _ ≤ C_K * (∫ v in cube3 N, |(G_pw u v) ^ 2 - (G (sub3 u v)) ^ 2|) +
            η_K * (∫ z in cube3 (2 * N), (G z) ^ 2) := by
            linarith [mul_le_mul_of_nonneg_left (hG2_v u hu).2 hηK.le]
    have hdiff_outer_int : IntegrableOn (fun u => ∫ v in cube3 N, |(G_pw u v) ^ 2 - (G (sub3 u v)) ^ 2|)
        (cube3 N) volume := by
      have hm_pw : AEStronglyMeasurable (fun p : Vec3 × Vec3 => (G_pw p.1 p.2) ^ 2)
          ((volume.restrict (cube3 N)).prod (volume.restrict (cube3 N))) :=
        ((measurable_of_countable (f := fun q : MeshCell (M n) × MeshCell (M n) =>
          (g n ((q.2.1.1 : ℤ) - (q.1.1.1 : ℤ), (q.2.2.1.1 : ℤ) - (q.1.2.1.1 : ℤ),
                (q.2.2.2.1 : ℤ) - (q.1.2.2.1 : ℤ))) ^ 2)).comp
          ((hm_idx.comp measurable_fst).prodMk (hm_idx.comp measurable_snd))).aestronglyMeasurable
      have hmeas_out := (continuous_abs.comp_aestronglyMeasurable (hm_pw.sub hG2_joint)).integral_prod_right'
      obtain ⟨MG, hMG⟩ : ∃ MG : ℝ, ∀ j k : MeshCell (M n),
          (g n ((k.1.1 : ℤ) - (j.1.1 : ℤ), (k.2.1.1 : ℤ) - (j.2.1.1 : ℤ), (k.2.2.1 : ℤ) - (j.2.2.1 : ℤ))) ^ 2 ≤ MG := by
        let fsq : MeshCell (M n) × MeshCell (M n) → ℝ := fun p =>
          (g n ((p.2.1.1 : ℤ) - (p.1.1.1 : ℤ), (p.2.2.1.1 : ℤ) - (p.1.2.1.1 : ℤ),
                (p.2.2.2.1 : ℤ) - (p.1.2.2.1 : ℤ))) ^ 2
        exact ⟨∑ p : MeshCell (M n) × MeshCell (M n), fsq p,
          fun j k => Finset.single_le_sum (f := fsq) (fun _ _ => sq_nonneg _) (Finset.mem_univ (j, k))⟩
      refine (integrableOn_const (C := MG * (2 * N) ^ 3 + ∫ z in cube3 (2 * N), (G z) ^ 2) (hs := hvol_N_ne)).mono'
        hmeas_out ?_
      filter_upwards [ae_restrict_mem (cube3_measurableSet N)] with u hu
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      have hGpw2_v : IntegrableOn (fun v => (G_pw u v) ^ 2) (cube3 N) volume :=
        (integrableOn_const (C := MG) (hs := hvol_N_ne)).mono'
          ((measurable_of_countable (f := fun k : MeshCell (M n) =>
            (g n ((k.1.1 : ℤ) - ((idx u).1.1 : ℤ), (k.2.1.1 : ℤ) - ((idx u).2.1.1 : ℤ),
                  (k.2.2.1 : ℤ) - ((idx u).2.2.1 : ℤ))) ^ 2)).comp hm_idx).aestronglyMeasurable
          (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hMG _ _)
      calc ∫ v in cube3 N, |(G_pw u v) ^ 2 - (G (sub3 u v)) ^ 2|
          ≤ ∫ v in cube3 N, (MG + (G (sub3 u v)) ^ 2) := by
            refine setIntegral_mono_on (hGpw2_v.sub (hG2_v u hu).1).abs
              ((integrableOn_const (hs := hvol_N_ne)).add (hG2_v u hu).1)
              (cube3_measurableSet N) (fun v _ => ?_)
            have h1 := abs_sub ((G_pw u v) ^ 2) ((G (sub3 u v)) ^ 2)
            rw [abs_of_nonneg (sq_nonneg (G_pw u v)), abs_of_nonneg (sq_nonneg (G (sub3 u v)))] at h1
            linarith [hMG (idx u) (idx v)]
        _ = MG * (2 * N) ^ 3 + ∫ v in cube3 N, (G (sub3 u v)) ^ 2 := by
            rw [integral_add (integrableOn_const (hs := hvol_N_ne)) (hG2_v u hu).1,
              setIntegral_const, Measure.real, hvol_N, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
        _ ≤ MG * (2 * N) ^ 3 + ∫ z in cube3 (2 * N), (G z) ^ 2 := by linarith [(hG2_v u hu).2]
    calc |∫ u in cube3 N, _|
        ≤ ∫ u in cube3 N, |_| := abs_integral_le_integral_abs
      _ ≤ ∫ u in cube3 N, (C_K * (∫ v in cube3 N, |(G_pw u v) ^ 2 - (G (sub3 u v)) ^ 2|) +
            η_K * (∫ z in cube3 (2 * N), (G z) ^ 2)) :=
          setIntegral_mono_on (hpw_outer_int.sub hlim_outer_int).abs
            ((hdiff_outer_int.const_mul C_K).add
              (integrableOn_const (C := η_K * ∫ z in cube3 (2 * N), (G z) ^ 2) (hs := hvol_N_ne)))
            (cube3_measurableSet N) hpt_u
      _ = C_K * (∫ u in cube3 N, ∫ v in cube3 N, |(G_pw u v) ^ 2 - (G (sub3 u v)) ^ 2|) + η_K * IG2 := by
          rw [integral_add (hdiff_outer_int.const_mul C_K)
            (integrableOn_const (C := η_K * ∫ z in cube3 (2 * N), (G z) ^ 2) (hs := hvol_N_ne)),
            integral_const_mul, setIntegral_const, Measure.real, hvol_N, ENNReal.toReal_ofReal (by positivity),
            smul_eq_mul]
          dsimp only [IG2]; ring
      _ < C_K * (ε / (2 * C_K)) + ε / 2 := by
          have h1 := mul_lt_mul_of_pos_left hsq_n hCK_pos
          have h2 : η_K * IG2 < ε / 2 := by
            have hle : η_K ≤ ε / (2 * (IG2 + 1)) := min_le_right _ _
            calc η_K * IG2 ≤ (ε / (2 * (IG2 + 1))) * IG2 := mul_le_mul_of_nonneg_right hle hIG2_nn
              _ = ε * IG2 / (2 * (IG2 + 1)) := by ring
              _ < ε / 2 := by
                  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
                  nlinarith [hε]
          linarith
      _ = ε := by field_simp [ne_of_gt hCK_pos]; ring
  exact le_of_tendsto_of_tendsto (hlhs_tendsto.pow 2) (hD_tendsto.mul hrhs_tendsto)
    (Eventually.of_forall hmesh_ineq)

/-! #### Part 4: Cube-Cutoff Exponential Approximation → the Exact Continuum Eq. (4.4) -/

/-- Integrability of `D_dens (u₁ - x₄, u₂ - x₄, u₃ - x₄)` on `(cube3 N)⁴` deduced directly from
the pair majorant Eq. (4.3) (`hD_pair_bound`) and `G ∈ L¹(cube3 (2 * N))`. -/
theorem sec4_cubeDN_integrable_of_pair_bound
    {N : ℝ} (hN : 0 < N)
    (G : Vec3 → ℝ) (hG_nn : ∀ x, 0 ≤ G x)
    (hG_int : IntegrableOn G (cube3 (2 * N)) volume)
    (D_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hD_meas : AEStronglyMeasurable D_dens volume)
    (hD_nn : ∀ u, 0 ≤ D_dens u)
    (hD_pair_bound : ∃ C_D : ℝ, 0 ≤ C_D ∧ ∀ᵐ u : Vec3 × Vec3 × Vec3 ∂volume,
      D_dens u ≤ C_D * (1 + norm3 (sub3 u.1 u.2.2) + norm3 u.2.1) ^ 2 * (G (sub3 u.1 u.2.2) * G u.2.1)) :
    Integrable (fun p : Vec3 × (Vec3 × Vec3 × Vec3) =>
      D_dens (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1))
      ((volume.restrict (cube3 N)).prod
        ((volume.restrict (cube3 N)).prod ((volume.restrict (cube3 N)).prod (volume.restrict (cube3 N))))) := by
  obtain ⟨C_D, hCD_nn, hbound_ae⟩ := hD_pair_bound
  have hmeas_cN := cube3_measurableSet N
  have hvol_N := cube3_volume hN.le
  -- Measure-preserving shear `(x4, (u1, (u2, u3))) ↦ (x4, (u1 - x4, (u2 - x4, u3 - x4)))`
  let φ : Vec3 × (Vec3 × Vec3 × Vec3) ≃ᵐ Vec3 × (Vec3 × Vec3 × Vec3) :=
    { toFun := fun p => (p.1, (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1))
      invFun := fun p => (p.1, (add3 p.2.1 p.1, add3 p.2.2.1 p.1, add3 p.2.2.2 p.1))
      left_inv := fun ⟨x4, u1, u2, u3⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
      right_inv := fun ⟨x4, u1, u2, u3⟩ => by unfold add3 sub3; ext <;> dsimp only <;> ring
      measurable_toFun := by
        change Measurable (fun p : Vec3 × (Vec3 × Vec3 × Vec3) =>
          (p.1, ((p.2.1.1 - p.1.1, p.2.1.2.1 - p.1.2.1, p.2.1.2.2 - p.1.2.2),
                 (p.2.2.1.1 - p.1.1, p.2.2.1.2.1 - p.1.2.1, p.2.2.1.2.2 - p.1.2.2),
                 (p.2.2.2.1 - p.1.1, p.2.2.2.2.1 - p.1.2.1, p.2.2.2.2.2 - p.1.2.2)))); fun_prop
      measurable_invFun := by
        change Measurable (fun p : Vec3 × (Vec3 × Vec3 × Vec3) =>
          (p.1, ((p.2.1.1 + p.1.1, p.2.1.2.1 + p.1.2.1, p.2.1.2.2 + p.1.2.2),
                 (p.2.2.1.1 + p.1.1, p.2.2.1.2.1 + p.1.2.1, p.2.2.1.2.2 + p.1.2.2),
                 (p.2.2.2.1 + p.1.1, p.2.2.2.2.1 + p.1.2.1, p.2.2.2.2.2 + p.1.2.2)))); fun_prop }
  have hmp_φ : MeasurePreserving φ (volume.prod volume) (volume.prod volume) := by
    refine ⟨φ.measurable, ?_⟩
    ext s hs; rw [Measure.map_apply φ.measurable hs, Measure.prod_apply (φ.measurable hs), Measure.prod_apply hs]
    refine lintegral_congr fun x4 => ?_
    have hpre : (fun u : Vec3 × Vec3 × Vec3 => (x4, u)) ⁻¹' (φ ⁻¹' s) =
        (fun u : Vec3 × Vec3 × Vec3 => (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4)) ⁻¹'
          ((fun u : Vec3 × Vec3 × Vec3 => (x4, u)) ⁻¹' s) := by ext ⟨u1, u2, u3⟩; rfl
    rw [hpre]
    have hmp3 : MeasurePreserving
        (fun u : Vec3 × Vec3 × Vec3 => (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4)) volume volume := by
      have h1 := measurePreserving_sub_right_vec3 x4
      have h123 := h1.prod (h1.prod h1)
      have heq : (fun u : Vec3 × Vec3 × Vec3 => (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4)) =
          Prod.map (fun a => sub3 a x4) (Prod.map (fun b => sub3 b x4) (fun c => sub3 c x4)) := by
        funext ⟨u1, u2, u3⟩; rfl
      rw [heq]; simpa only [Measure.volume_eq_prod] using h123
    exact hmp3.measure_preimage (hs.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet
  set μN := volume.restrict (cube3 N)
  have hmu_le : μN.prod (μN.prod (μN.prod μN)) ≤ volume.prod volume := by
    dsimp only [μN]
    rw [Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]
    exact Measure.restrict_le_self
  have hD_prod_meas : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3 × Vec3) =>
      D_dens (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1))
      (μN.prod (μN.prod (μN.prod μN))) := by
    have h1 : AEStronglyMeasurable (fun q : Vec3 × (Vec3 × Vec3 × Vec3) => D_dens q.2) (volume.prod volume) :=
      hD_meas.comp_snd
    have h2 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3 × Vec3) => D_dens (φ p).2) (volume.prod volume) :=
      h1.comp_quasiMeasurePreserving hmp_φ.quasiMeasurePreserving
    exact h2.mono_measure hmu_le
  have hbound_prod : ∀ᵐ p : Vec3 × (Vec3 × Vec3 × Vec3) ∂(μN.prod (μN.prod (μN.prod μN))),
      D_dens (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1) ≤
        C_D * (1 + 4 * Real.sqrt 3 * N) ^ 2 * (G (sub3 p.2.1 p.2.2.2) * G (sub3 p.2.2.1 p.1)) := by
    have h1 : ∀ᵐ q : Vec3 × (Vec3 × Vec3 × Vec3) ∂(volume.prod volume),
        D_dens q.2 ≤ C_D * (1 + norm3 (sub3 q.2.1 q.2.2.2) + norm3 q.2.2.1) ^ 2 *
          (G (sub3 q.2.1 q.2.2.2) * G q.2.2.1) :=
      Measure.quasiMeasurePreserving_snd.ae hbound_ae
    have h2 := (hmp_φ.quasiMeasurePreserving.ae h1).filter_mono (MeasureTheory.ae_mono hmu_le)
    have h3 : ∀ᵐ p ∂(μN.prod (μN.prod (μN.prod μN))),
        p ∈ cube3 N ×ˢ (cube3 N ×ˢ (cube3 N ×ˢ cube3 N)) := by
      dsimp only [μN]; rw [Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]
      exact ae_restrict_mem (hmeas_cN.prod (hmeas_cN.prod (hmeas_cN.prod hmeas_cN)))
    filter_upwards [h2, h3] with p hp hmem
    have hsub_eq : sub3 (sub3 p.2.1 p.1) (sub3 p.2.2.2 p.1) = sub3 p.2.1 p.2.2.2 := by
      unfold sub3; ext <;> dsimp only <;> ring
    have hnorm_le : ∀ a b : Vec3, a ∈ cube3 N → b ∈ cube3 N → norm3 (sub3 a b) ≤ 2 * Real.sqrt 3 * N := by
      intro a b ha hb
      simp only [cube3, Set.mem_prod, Set.mem_Icc] at ha hb
      have h1 : |a.1 - b.1| ≤ 2 * N := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |a.2.1 - b.2.1| ≤ 2 * N := abs_le.mpr ⟨by linarith, by linarith⟩
      have h3 : |a.2.2 - b.2.2| ≤ 2 * N := abs_le.mpr ⟨by linarith, by linarith⟩
      have hs1 : (a.1 - b.1) ^ 2 ≤ (2 * N) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hs2 : (a.2.1 - b.2.1) ^ 2 ≤ (2 * N) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hs3 : (a.2.2 - b.2.2) ^ 2 ≤ (2 * N) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      unfold norm3 normSq3 dot3 sub3; dsimp only
      calc Real.sqrt ((a.1 - b.1) * (a.1 - b.1) + (a.2.1 - b.2.1) * (a.2.1 - b.2.1) + (a.2.2 - b.2.2) * (a.2.2 - b.2.2))
          ≤ Real.sqrt (3 * (2 * N) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * Real.sqrt 3 * N := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]; ring
    have hn1 := hnorm_le p.2.1 p.2.2.2 hmem.2.1 hmem.2.2.2
    have hn2 := hnorm_le p.2.2.1 p.1 hmem.2.2.1 hmem.1
    change D_dens (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1) ≤
      C_D * (1 + norm3 (sub3 (sub3 p.2.1 p.1) (sub3 p.2.2.2 p.1)) + norm3 (sub3 p.2.2.1 p.1)) ^ 2 *
      (G (sub3 (sub3 p.2.1 p.1) (sub3 p.2.2.2 p.1)) * G (sub3 p.2.2.1 p.1)) at hp
    rw [hsub_eq] at hp
    have hpoly : (1 + norm3 (sub3 p.2.1 p.2.2.2) + norm3 (sub3 p.2.2.1 p.1)) ^ 2 ≤
        (1 + 4 * Real.sqrt 3 * N) ^ 2 := by
      have hnn_sum : 0 ≤ 1 + norm3 (sub3 p.2.1 p.2.2.2) + norm3 (sub3 p.2.2.1 p.1) :=
        add_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      exact pow_le_pow_left₀ hnn_sum (by linarith [hn1, hn2]) 2
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpoly hCD_nn) (mul_nonneg (hG_nn (sub3 p.2.1 p.2.2.2)) (hG_nn (sub3 p.2.2.1 p.1)))
    linarith
  have hG_pair_int : Integrable (fun q : Vec3 × Vec3 => G (sub3 q.1 q.2)) (μN.prod μN) :=
    integrable_sub3_prod_cube3 hN.le hG_int
  let π : Vec3 × (Vec3 × Vec3 × Vec3) ≃ᵐ (Vec3 × Vec3) × (Vec3 × Vec3) :=
    { toFun := fun p => ((p.2.1, p.2.2.2), (p.2.2.1, p.1))
      invFun := fun q => (q.2.2, (q.1.1, q.2.1, q.1.2))
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      measurable_toFun := ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk measurable_fst)
      measurable_invFun := (measurable_snd.comp measurable_snd).prodMk
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))) }
  have hmp_π : MeasurePreserving π (μN.prod (μN.prod (μN.prod μN))) ((μN.prod μN).prod (μN.prod μN)) := by
    have : IsFiniteMeasure μN := ⟨by simp [μN, hvol_N]⟩
    have h1 : MeasurePreserving (fun p : Vec3 × (Vec3 × (Vec3 × Vec3)) => (p.1, (p.2.1, (p.2.2.2, p.2.2.1))))
        (μN.prod (μN.prod (μN.prod μN))) (μN.prod (μN.prod (μN.prod μN))) :=
      (MeasurePreserving.id μN).prod ((MeasurePreserving.id μN).prod Measure.measurePreserving_swap)
    have h2 : MeasurePreserving (fun p : Vec3 × (Vec3 × (Vec3 × Vec3)) => (p.1, ((p.2.1, p.2.2.1), p.2.2.2)))
        (μN.prod (μN.prod (μN.prod μN))) (μN.prod ((μN.prod μN).prod μN)) :=
      (MeasurePreserving.id μN).prod (measurePreserving_prodAssoc μN μN μN).symm
    have h3 : MeasurePreserving (fun p : Vec3 × ((Vec3 × Vec3) × Vec3) => (((p.2.1), p.2.2), p.1))
        (μN.prod ((μN.prod μN).prod μN)) (((μN.prod μN).prod μN).prod μN) :=
      Measure.measurePreserving_swap
    have h4 : MeasurePreserving (fun p : ((Vec3 × Vec3) × Vec3) × Vec3 => (p.1.1, (p.1.2, p.2)))
        (((μN.prod μN).prod μN).prod μN) ((μN.prod μN).prod (μN.prod μN)) :=
      measurePreserving_prodAssoc (μN.prod μN) μN μN
    exact ((h4.comp h3).comp h2).comp h1
  have hmaj_int : Integrable (fun p : Vec3 × (Vec3 × Vec3 × Vec3) =>
      C_D * (1 + 4 * Real.sqrt 3 * N) ^ 2 * (G (sub3 p.2.1 p.2.2.2) * G (sub3 p.2.2.1 p.1)))
      (μN.prod (μN.prod (μN.prod μN))) := by
    have hprod2 := hG_pair_int.mul_prod hG_pair_int
    have hcomp := (hmp_π.integrable_comp_emb π.measurableEmbedding).mpr hprod2
    exact hcomp.const_mul (C_D * (1 + 4 * Real.sqrt 3 * N) ^ 2)
  refine hmaj_int.mono' hD_prod_meas ?_
  filter_upwards [hbound_prod] with p hp
  rw [Real.norm_of_nonneg (hD_nn _)]
  exact hp

/-- **Cube-cutoff approximation (`sec4_continuum_eq44_cube_cutoff`):**
If continuum Eq. (4.4) holds for all nonnegative continuous tests `w, f_0, …, f_3` vanishing
outside `cube3 N` (`N > 0`), and `G ∈ L¹(cube3 (2N))`, `G² ∈ L¹(cube3 (2N))`, and `D_dens`
is integrable on `(cube3 N)⁴` (proved from the pair majorant Eq. (4.3) above), then for EVERY
`q : Fin 4 → Vec3`,
`(∫ u in cube3 N, ∏ i : Fin 4, cubeConv G N (q i) u) ^ 2 ≤ cubeDN D_dens q N * cubeRN pairings G q N`. -/
theorem sec4_continuum_eq44_cube_cutoff
    {N : ℝ} (hN : 0 < N)
    (pairings : Finset Pairing4)
    (G : Vec3 → ℝ) (hG_nn : ∀ x, 0 ≤ G x) (hG_even : ∀ x, G (neg3 x) = G x)
    (hG_int : IntegrableOn G (cube3 (2 * N)) volume)
    (hG2_int : IntegrableOn (fun z => (G z) ^ 2) (cube3 (2 * N)) volume)
    (D_dens : Vec3 × Vec3 × Vec3 → ℝ) (hD_nn : ∀ u, 0 ≤ D_dens u)
    (hD_int : Integrable (fun p : Vec3 × (Vec3 × Vec3 × Vec3) =>
      D_dens (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1))
      ((volume.restrict (cube3 N)).prod
        ((volume.restrict (cube3 N)).prod ((volume.restrict (cube3 N)).prod (volume.restrict (cube3 N))))))
    (hcont_eq44 : ∀ (w : Vec3 → ℝ) (f : Fin 4 → Vec3 → ℝ),
      Continuous w → (∀ u, 0 ≤ w u) → (∀ u, u ∉ cube3 N → w u = 0) →
      (∀ i, Continuous (f i)) → (∀ i x, 0 ≤ f i x) → (∀ i x, x ∉ cube3 N → f i x = 0) →
      let F : Fin 4 → Vec3 → ℝ := fun i u => ∫ x in cube3 N, G (sub3 u x) * f i x
      (∫ u in cube3 N, w u * ∏ i : Fin 4, F i u) ^ 2 ≤
        (∫ x4 in cube3 N, ∫ u in cube3 N ×ˢ (cube3 N ×ˢ cube3 N),
          D_dens (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4) *
            (f 0 u.1 * f 1 u.2.1 * f 2 u.2.2 * f 3 x4)) *
        (∑ π ∈ pairings, ∫ u in cube3 N, ∫ v in cube3 N,
          w u * w v * (G (sub3 u v)) ^ 2 * contPairingH F u v π))
    (q : Fin 4 → Vec3) :
    (∫ u in cube3 N, ∏ i : Fin 4, cubeConv G N (q i) u) ^ 2 ≤
      cubeDN D_dens q N * cubeRN pairings G q N := by
  let ramp : ℕ → ℝ → ℝ := fun k t => max 0 (min 1 (((k : ℝ) + 1) * (N - |t|)))
  let χ : ℕ → Vec3 → ℝ := fun k x => ramp k x.1 * ramp k x.2.1 * ramp k x.2.2
  have hramp_cont : ∀ k, Continuous (ramp k) := fun k => by unfold ramp; fun_prop
  have hχ_cont : ∀ k, Continuous (χ k) := fun k =>
    (((hramp_cont k).comp continuous_fst).mul ((hramp_cont k).comp (continuous_fst.comp continuous_snd))).mul
      ((hramp_cont k).comp (continuous_snd.comp continuous_snd))
  have hramp_nn : ∀ k t, 0 ≤ ramp k t := fun _ _ => le_max_left _ _
  have hramp_le1 : ∀ k t, ramp k t ≤ 1 := fun _ _ => max_le zero_le_one (min_le_left _ _)
  have hχ_nn : ∀ k x, 0 ≤ χ k x := fun k x =>
    mul_nonneg (mul_nonneg (hramp_nn k x.1) (hramp_nn k x.2.1)) (hramp_nn k x.2.2)
  have hχ_le1 : ∀ k x, χ k x ≤ 1 := fun k x => by
    have h1 : ramp k x.1 * ramp k x.2.1 ≤ 1 := by
      have := mul_le_mul (hramp_le1 k x.1) (hramp_le1 k x.2.1) (hramp_nn k x.2.1) zero_le_one; linarith
    have h2 := mul_le_mul h1 (hramp_le1 k x.2.2) (hramp_nn k x.2.2) zero_le_one
    linarith
  have hχ_supp : ∀ k x, x ∉ cube3 N → χ k x = 0 := fun k x hx => by
    have hr0 : ∀ t : ℝ, ¬ t ∈ Set.Icc (-N) N → ramp k t = 0 := fun t ht => by
      have hge : N ≤ |t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hnp : ((k : ℝ) + 1) * (N - |t|) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      unfold ramp; rw [min_eq_right (by linarith), max_eq_left hnp]
    have hnot : ¬ x.1 ∈ Set.Icc (-N) N ∨ ¬ x.2.1 ∈ Set.Icc (-N) N ∨ ¬ x.2.2 ∈ Set.Icc (-N) N := by
      by_contra hall; push Not at hall; exact hx ⟨hall.1, hall.2.1, hall.2.2⟩
    rcases hnot with h1 | h2 | h3
    · simp [χ, hr0 x.1 h1]
    · simp [χ, hr0 x.2.1 h2]
    · simp [χ, hr0 x.2.2 h3]
  have hramp_tendsto : ∀ t : ℝ, |t| < N → Tendsto (fun k => ramp k t) atTop (nhds 1) := by
    intro t ht
    have hpos : 0 < N - |t| := by linarith
    have hev : ∀ᶠ k : ℕ in atTop, ramp k t = 1 := by
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / (N - |t|))
      rw [Filter.eventually_atTop]
      refine ⟨K, fun k hk => ?_⟩
      have h1 : 1 ≤ ((k : ℝ) + 1) * (N - |t|) := by
        have hkK : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hgt : 1 / (N - |t|) < (k : ℝ) + 1 := by linarith
        have hm := mul_lt_mul_of_pos_right hgt hpos
        rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hm
        exact hm.le
      unfold ramp; rw [min_eq_left h1, max_eq_right zero_le_one]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hχ_tendsto_ae : ∀ᵐ x : Vec3 ∂(volume.restrict (cube3 N)), Tendsto (fun k => χ k x) atTop (nhds 1) := by
    have hae_open : (Set.Ioo (-N) N ×ˢ (Set.Ioo (-N) N ×ˢ Set.Ioo (-N) N) : Set Vec3) =ᵐ[volume] cube3 N := by
      unfold cube3
      have h1 : (Set.Ioo (-N) N : Set ℝ) =ᵐ[volume] Set.Icc (-N) N := Ioo_ae_eq_Icc
      have h2 : (Set.Ioo (-N) N ×ˢ Set.Ioo (-N) N : Set (ℝ × ℝ)) =ᵐ[volume]
          Set.Icc (-N) N ×ˢ Set.Icc (-N) N := by rw [Measure.volume_eq_prod]; exact ae_eq_set_prod h1 h1
      rw [Measure.volume_eq_prod]; exact ae_eq_set_prod h1 h2
    have hmem : ∀ᵐ x ∂(volume.restrict (cube3 N)), x ∈ Set.Ioo (-N) N ×ˢ (Set.Ioo (-N) N ×ˢ Set.Ioo (-N) N) := by
      have h1 := ae_restrict_mem (μ := volume) (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo) :
        MeasurableSet (Set.Ioo (-N) N ×ˢ (Set.Ioo (-N) N ×ˢ Set.Ioo (-N) N)))
      rwa [Measure.restrict_congr_set hae_open] at h1
    filter_upwards [hmem] with x hx
    have h1 := hramp_tendsto x.1 (abs_lt.mpr hx.1)
    have h2 := hramp_tendsto x.2.1 (abs_lt.mpr hx.2.1)
    have h3 := hramp_tendsto x.2.2 (abs_lt.mpr hx.2.2)
    simpa [χ] using (h1.mul h2).mul h3
  let fseq : ℕ → Fin 4 → Vec3 → ℝ := fun k i x => χ k x * Real.exp (dot3 (q i) x)
  let Fseq : ℕ → Fin 4 → Vec3 → ℝ := fun k i u => ∫ x in cube3 N, G (sub3 u x) * fseq k i x
  have hineq_k : ∀ k : ℕ,
      (∫ u in cube3 N, χ k u * ∏ i : Fin 4, Fseq k i u) ^ 2 ≤
        (∫ x4 in cube3 N, ∫ u in cube3 N ×ˢ (cube3 N ×ˢ cube3 N),
          D_dens (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4) *
            (fseq k 0 u.1 * fseq k 1 u.2.1 * fseq k 2 u.2.2 * fseq k 3 x4)) *
        (∑ π ∈ pairings, ∫ u in cube3 N, ∫ v in cube3 N,
          χ k u * χ k v * (G (sub3 u v)) ^ 2 * contPairingH (Fseq k) u v π) := fun k =>
    hcont_eq44 (χ k) (fseq k) (hχ_cont k) (hχ_nn k) (hχ_supp k)
      (fun i => (hχ_cont k).mul (Real.continuous_exp.comp (by unfold dot3; fun_prop)))
      (fun i x => mul_nonneg (hχ_nn k x) (Real.exp_pos _).le)
      (fun i x hx => by simp [fseq, hχ_supp k x hx])
  have hcube_compact : IsCompact (cube3 N) := cube3_isCompact N
  obtain ⟨Mexp, hMexp_pos, hexp_bd⟩ : ∃ Mexp : ℝ, 0 < Mexp ∧ ∀ i : Fin 4, ∀ x ∈ cube3 N,
      Real.exp (dot3 (q i) x) ≤ Mexp := by
    have hex : ∀ i : Fin 4, ∃ M : ℝ, ∀ x ∈ cube3 N, ‖Real.exp (dot3 (q i) x)‖ ≤ M := fun i =>
      hcube_compact.exists_bound_of_continuousOn
        (Real.continuous_exp.comp (by unfold dot3; fun_prop)).continuousOn
    choose Mq hMq using hex
    refine ⟨max 1 (∑ i : Fin 4, max (Mq i) 0), lt_of_lt_of_le one_pos (le_max_left _ _), fun i x hx => ?_⟩
    calc Real.exp (dot3 (q i) x) = ‖Real.exp (dot3 (q i) x)‖ := (Real.norm_of_nonneg (Real.exp_pos _).le).symm
      _ ≤ Mq i := hMq i x hx
      _ ≤ max (Mq i) 0 := le_max_left _ _
      _ ≤ ∑ j : Fin 4, max (Mq j) 0 := Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
      _ ≤ max 1 (∑ j : Fin 4, max (Mq j) 0) := le_max_right _ _
  have hvol_N_ne : volume (cube3 N) ≠ ⊤ := cube3_volume_ne_top hN.le
  have hG_shift : ∀ u ∈ cube3 N,
      IntegrableOn (fun x => G (sub3 u x)) (cube3 N) volume ∧
      (∫ x in cube3 N, G (sub3 u x)) ≤ ∫ z in cube3 (2 * N), G z := by
    intro u hu
    have hcongr : Set.EqOn (fun x => G (sub3 u x)) (fun x => G (sub3 x u)) (cube3 N) := by
      intro x _; dsimp only; have hneg : neg3 (sub3 x u) = sub3 u x := by unfold neg3 sub3; ext <;> dsimp only <;> ring
      rw [← hG_even (sub3 x u), hneg]
    have hsh := shift_sub3_integrable_and_le hu hG_int
    refine ⟨hsh.1.congr_fun hcongr.symm (cube3_measurableSet N), ?_⟩
    rw [setIntegral_congr_fun (cube3_measurableSet N) hcongr]
    have h1 : (∫ x in cube3 N, |G (sub3 x u)|) = ∫ x in cube3 N, G (sub3 x u) :=
      integral_congr_ae (Eventually.of_forall fun _ => abs_of_nonneg (hG_nn _))
    have h2 : (∫ z in cube3 (2 * N), |G z|) = ∫ z in cube3 (2 * N), G z :=
      integral_congr_ae (Eventually.of_forall fun _ => abs_of_nonneg (hG_nn _))
    linarith [hsh.2]
  set IG : ℝ := ∫ z in cube3 (2 * N), G z
  have hIG_nn : 0 ≤ IG := integral_nonneg hG_nn
  set MF : ℝ := Mexp * IG
  have hMF_nn : 0 ≤ MF := mul_nonneg hMexp_pos.le hIG_nn
  have hFseq_bd : ∀ k i, ∀ u ∈ cube3 N, 0 ≤ Fseq k i u ∧ Fseq k i u ≤ MF := by
    intro k i u hu
    refine ⟨integral_nonneg fun x => mul_nonneg (hG_nn _) (mul_nonneg (hχ_nn k x) (Real.exp_pos _).le), ?_⟩
    have hint_f : IntegrableOn (fun x => G (sub3 u x) * fseq k i x) (cube3 N) volume := by
      refine ((hG_shift u hu).1.const_mul Mexp).mono'
        ((hG_shift u hu).1.aestronglyMeasurable.mul
          ((hχ_cont k).mul (Real.continuous_exp.comp (by unfold dot3; fun_prop))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (cube3_measurableSet N)] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (hG_nn _) (mul_nonneg (hχ_nn k x) (Real.exp_pos _).le)), mul_comm Mexp]
      exact mul_le_mul_of_nonneg_left
        (le_trans (mul_le_of_le_one_left (Real.exp_pos _).le (hχ_le1 k x)) (hexp_bd i x hx)) (hG_nn _)
    calc Fseq k i u ≤ ∫ x in cube3 N, Mexp * G (sub3 u x) := by
          refine setIntegral_mono_on hint_f ((hG_shift u hu).1.const_mul Mexp)
            (cube3_measurableSet N) (fun x hx => ?_)
          rw [mul_comm Mexp]
          exact mul_le_mul_of_nonneg_left
            (le_trans (mul_le_of_le_one_left (Real.exp_pos _).le (hχ_le1 k x)) (hexp_bd i x hx)) (hG_nn _)
      _ = Mexp * ∫ x in cube3 N, G (sub3 u x) := integral_const_mul _ _
      _ ≤ Mexp * IG := mul_le_mul_of_nonneg_left (hG_shift u hu).2 hMexp_pos.le
  have hFseq_tendsto : ∀ i, ∀ u ∈ cube3 N, Tendsto (fun k => Fseq k i u) atTop (nhds (cubeConv G N (q i) u)) := by
    intro i u hu
    refine tendsto_integral_of_dominated_convergence (fun x => Mexp * G (sub3 u x))
      (fun k => (hG_shift u hu).1.aestronglyMeasurable.mul
        ((hχ_cont k).mul (Real.continuous_exp.comp (by unfold dot3; fun_prop))).aestronglyMeasurable)
      ((hG_shift u hu).1.const_mul Mexp)
      (fun k => by
        filter_upwards [ae_restrict_mem (cube3_measurableSet N)] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (hG_nn _) (mul_nonneg (hχ_nn k x) (Real.exp_pos _).le)), mul_comm Mexp]
        exact mul_le_mul_of_nonneg_left
          (le_trans (mul_le_of_le_one_left (Real.exp_pos _).le (hχ_le1 k x)) (hexp_bd i x hx)) (hG_nn _))
      (by
        filter_upwards [hχ_tendsto_ae] with x hx
        simpa [fseq] using tendsto_const_nhds.mul (hx.mul tendsto_const_nhds))
  have hG_joint_meas : AEStronglyMeasurable (fun p : Vec3 × Vec3 => G (sub3 p.1 p.2))
      ((volume.restrict (cube3 N)).prod (volume.restrict (cube3 N))) :=
    (integrable_sub3_prod_cube3 hN.le hG_int).aestronglyMeasurable
  have hFseq_meas : ∀ k i, AEStronglyMeasurable (Fseq k i) (volume.restrict (cube3 N)) := fun k i =>
    (hG_joint_meas.mul (((hχ_cont k).mul (Real.continuous_exp.comp (by unfold dot3; fun_prop))).comp
      continuous_snd).aestronglyMeasurable).integral_prod_right'
  -- (1) LHS convergence
  have hlhs_tendsto : Tendsto (fun k => ∫ u in cube3 N, χ k u * ∏ i : Fin 4, Fseq k i u)
      atTop (nhds (∫ u in cube3 N, ∏ i : Fin 4, cubeConv G N (q i) u)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => MF ^ 4)
      (fun k => by
        have hp : AEStronglyMeasurable (fun u => ∏ i : Fin 4, Fseq k i u) (volume.restrict (cube3 N)) := by
          have hrew : (fun u => ∏ i : Fin 4, Fseq k i u) = fun u => Fseq k 0 u * Fseq k 1 u * Fseq k 2 u * Fseq k 3 u := by
            ext u; exact Fin.prod_univ_four _
          rw [hrew]
          exact (((hFseq_meas k 0).mul (hFseq_meas k 1)).mul (hFseq_meas k 2)).mul (hFseq_meas k 3)
        exact (hχ_cont k).aestronglyMeasurable.mul hp)
      (integrableOn_const (C := MF ^ 4) (hs := hvol_N_ne))
      (fun k => by
        filter_upwards [ae_restrict_mem (cube3_measurableSet N)] with u hu
        rw [Real.norm_of_nonneg (mul_nonneg (hχ_nn k u) (Finset.prod_nonneg fun i _ => (hFseq_bd k i u hu).1))]
        have hp : (∏ i : Fin 4, Fseq k i u) ≤ MF ^ 4 := by
          rw [Fin.prod_univ_four]
          have h0 := hFseq_bd k 0 u hu; have h1 := hFseq_bd k 1 u hu
          have h2 := hFseq_bd k 2 u hu; have h3 := hFseq_bd k 3 u hu
          have hm1 := mul_le_mul h0.2 h1.2 h1.1 hMF_nn
          have hm2 := mul_le_mul hm1 h2.2 h2.1 (mul_nonneg hMF_nn hMF_nn)
          have hm3 := mul_le_mul hm2 h3.2 h3.1 (mul_nonneg (mul_nonneg hMF_nn hMF_nn) hMF_nn)
          linarith [show MF * MF * MF * MF = MF ^ 4 by ring]
        exact le_trans (mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => (hFseq_bd k i u hu).1) (hχ_le1 k u)) hp)
      (by
        filter_upwards [hχ_tendsto_ae, ae_restrict_mem (cube3_measurableSet N)] with u hu_lim hu
        have hp : Tendsto (fun k => ∏ i : Fin 4, Fseq k i u) atTop (nhds (∏ i : Fin 4, cubeConv G N (q i) u)) :=
          tendsto_finsetProd _ fun i _ => hFseq_tendsto i u hu
        simpa using hu_lim.mul hp)
  -- (2) `cubeDN` convergence
  have hD_tendsto : Tendsto (fun k =>
      ∫ x4 in cube3 N, ∫ u in cube3 N ×ˢ (cube3 N ×ˢ cube3 N),
        D_dens (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4) *
          (fseq k 0 u.1 * fseq k 1 u.2.1 * fseq k 2 u.2.2 * fseq k 3 x4))
      atTop (nhds (cubeDN D_dens q N)) := by
    set μN := volume.restrict (cube3 N)
    set μ4 := μN.prod (μN.prod (μN.prod μN))
    have hprod_rest : volume.restrict (cube3 N ×ˢ (cube3 N ×ˢ cube3 N)) = μN.prod (μN.prod μN) := by
      dsimp only [μN]; rw [Measure.prod_restrict, Measure.prod_restrict]; rfl
    have hexp_prod_cont : Continuous (fun p : Vec3 × (Vec3 × Vec3 × Vec3) =>
        Real.exp (dot3 (q 0) p.2.1 + dot3 (q 1) p.2.2.1 + dot3 (q 2) p.2.2.2 + dot3 (q 3) p.1)) :=
      Real.continuous_exp.comp (by unfold dot3; fun_prop)
    have hD_exp_int : Integrable (fun p : Vec3 × (Vec3 × Vec3 × Vec3) =>
        D_dens (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1) *
          Real.exp (dot3 (q 0) p.2.1 + dot3 (q 1) p.2.2.1 + dot3 (q 2) p.2.2.2 + dot3 (q 3) p.1)) μ4 := by
      refine (hD_int.const_mul (Mexp ^ 4)).mono' (hD_int.aestronglyMeasurable.mul hexp_prod_cont.aestronglyMeasurable) ?_
      have hmem4 : ∀ᵐ p ∂μ4, p ∈ cube3 N ×ˢ (cube3 N ×ˢ (cube3 N ×ˢ cube3 N)) := by
        dsimp only [μ4, μN]; rw [Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]
        exact ae_restrict_mem ((cube3_measurableSet N).prod ((cube3_measurableSet N).prod
          ((cube3_measurableSet N).prod (cube3_measurableSet N))))
      filter_upwards [hmem4] with p hp
      rw [Real.norm_of_nonneg (mul_nonneg (hD_nn _) (Real.exp_pos _).le), mul_comm (Mexp ^ 4)]
      have he : Real.exp (dot3 (q 0) p.2.1 + dot3 (q 1) p.2.2.1 + dot3 (q 2) p.2.2.2 + dot3 (q 3) p.1) ≤ Mexp ^ 4 := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
        have h0 := hexp_bd 0 p.2.1 hp.2.1; have h1 := hexp_bd 1 p.2.2.1 hp.2.2.1
        have h2 := hexp_bd 2 p.2.2.2 hp.2.2.2; have h3 := hexp_bd 3 p.1 hp.1
        have hm1 := mul_le_mul h0 h1 (Real.exp_pos _).le hMexp_pos.le
        have hm2 := mul_le_mul hm1 h2 (Real.exp_pos _).le (mul_nonneg hMexp_pos.le hMexp_pos.le)
        have hm3 := mul_le_mul hm2 h3 (Real.exp_pos _).le (mul_nonneg (mul_nonneg hMexp_pos.le hMexp_pos.le) hMexp_pos.le)
        linarith [show Mexp * Mexp * Mexp * Mexp = Mexp ^ 4 by ring]
      exact mul_le_mul_of_nonneg_left he (hD_nn _)
    have hχ4_le1 : ∀ k (p : Vec3 × (Vec3 × Vec3 × Vec3)),
        0 ≤ χ k p.2.1 * χ k p.2.2.1 * χ k p.2.2.2 * χ k p.1 ∧
        χ k p.2.1 * χ k p.2.2.1 * χ k p.2.2.2 * χ k p.1 ≤ 1 := fun k p => by
      refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (hχ_nn k _) (hχ_nn k _)) (hχ_nn k _)) (hχ_nn k _), ?_⟩
      have h1 : χ k p.2.1 * χ k p.2.2.1 ≤ 1 := by
        have := mul_le_mul (hχ_le1 k p.2.1) (hχ_le1 k p.2.2.1) (hχ_nn k _) zero_le_one; linarith
      have h2 : χ k p.2.1 * χ k p.2.2.1 * χ k p.2.2.2 ≤ 1 := by
        have := mul_le_mul h1 (hχ_le1 k p.2.2.2) (hχ_nn k _) zero_le_one; linarith
      have h3 := mul_le_mul h2 (hχ_le1 k p.1) (hχ_nn k _) zero_le_one
      linarith
    have hrew_k : ∀ k : ℕ,
        (∫ x4 in cube3 N, ∫ u in cube3 N ×ˢ (cube3 N ×ˢ cube3 N),
          D_dens (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4) *
            (fseq k 0 u.1 * fseq k 1 u.2.1 * fseq k 2 u.2.2 * fseq k 3 x4)) =
        ∫ p : Vec3 × (Vec3 × Vec3 × Vec3),
          D_dens (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1) *
            (χ k p.2.1 * χ k p.2.2.1 * χ k p.2.2.2 * χ k p.1) *
            Real.exp (dot3 (q 0) p.2.1 + dot3 (q 1) p.2.2.1 + dot3 (q 2) p.2.2.2 + dot3 (q 3) p.1) ∂μ4 := by
      intro k
      have hint_k : Integrable (fun p : Vec3 × (Vec3 × Vec3 × Vec3) =>
          D_dens (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1) *
            (χ k p.2.1 * χ k p.2.2.1 * χ k p.2.2.2 * χ k p.1) *
            Real.exp (dot3 (q 0) p.2.1 + dot3 (q 1) p.2.2.1 + dot3 (q 2) p.2.2.2 + dot3 (q 3) p.1)) μ4 := by
        have hχ4_cont : Continuous (fun p : Vec3 × (Vec3 × Vec3 × Vec3) =>
            χ k p.2.1 * χ k p.2.2.1 * χ k p.2.2.2 * χ k p.1) :=
          (((hχ_cont k).comp (continuous_fst.comp continuous_snd)).mul
            ((hχ_cont k).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).mul
            ((hχ_cont k).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))) |>.mul
            ((hχ_cont k).comp continuous_fst)
        refine hD_exp_int.mono'
          ((hD_int.aestronglyMeasurable.mul hχ4_cont.aestronglyMeasurable).mul hexp_prod_cont.aestronglyMeasurable)
          (Eventually.of_forall fun p => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hD_nn _) (hχ4_le1 k p).1) (Real.exp_pos _).le)]
        calc _ ≤ D_dens (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1) * 1 *
              Real.exp (dot3 (q 0) p.2.1 + dot3 (q 1) p.2.2.1 + dot3 (q 2) p.2.2.2 + dot3 (q 3) p.1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hχ4_le1 k p).2 (hD_nn _)) (Real.exp_pos _).le
          _ = _ := by rw [mul_one]
      rw [integral_prod _ hint_k]
      simp_rw [hprod_rest]
      refine integral_congr_ae (Eventually.of_forall fun x4 => integral_congr_ae (Eventually.of_forall fun u => ?_))
      dsimp only [fseq]; rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
    have hrew_lim : cubeDN D_dens q N = ∫ p : Vec3 × (Vec3 × Vec3 × Vec3),
        D_dens (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1) *
          Real.exp (dot3 (q 0) p.2.1 + dot3 (q 1) p.2.2.1 + dot3 (q 2) p.2.2.2 + dot3 (q 3) p.1) ∂μ4 := by
      unfold cubeDN; rw [integral_prod _ hD_exp_int]; simp_rw [hprod_rest]; rfl
    have hrew_k' : (fun k => ∫ x4 in cube3 N, ∫ u in cube3 N ×ˢ (cube3 N ×ˢ cube3 N),
        D_dens (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4) *
          (fseq k 0 u.1 * fseq k 1 u.2.1 * fseq k 2 u.2.2 * fseq k 3 x4)) =
        fun k => ∫ p : Vec3 × (Vec3 × Vec3 × Vec3),
          D_dens (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1) *
            (χ k p.2.1 * χ k p.2.2.1 * χ k p.2.2.2 * χ k p.1) *
            Real.exp (dot3 (q 0) p.2.1 + dot3 (q 1) p.2.2.1 + dot3 (q 2) p.2.2.2 + dot3 (q 3) p.1) ∂μ4 :=
      funext hrew_k
    rw [hrew_k', hrew_lim]
    refine tendsto_integral_of_dominated_convergence
      (fun p => D_dens (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1) *
        Real.exp (dot3 (q 0) p.2.1 + dot3 (q 1) p.2.2.1 + dot3 (q 2) p.2.2.2 + dot3 (q 3) p.1))
      (fun k => by
        have hχ4_cont : Continuous (fun p : Vec3 × (Vec3 × Vec3 × Vec3) =>
            χ k p.2.1 * χ k p.2.2.1 * χ k p.2.2.2 * χ k p.1) :=
          (((hχ_cont k).comp (continuous_fst.comp continuous_snd)).mul
            ((hχ_cont k).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).mul
            ((hχ_cont k).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))) |>.mul
            ((hχ_cont k).comp continuous_fst)
        exact (hD_int.aestronglyMeasurable.mul hχ4_cont.aestronglyMeasurable).mul hexp_prod_cont.aestronglyMeasurable)
      hD_exp_int
      (fun k => Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hD_nn _) (hχ4_le1 k p).1) (Real.exp_pos _).le)]
        calc _ ≤ D_dens (sub3 p.2.1 p.1, sub3 p.2.2.1 p.1, sub3 p.2.2.2 p.1) * 1 *
              Real.exp (dot3 (q 0) p.2.1 + dot3 (q 1) p.2.2.1 + dot3 (q 2) p.2.2.2 + dot3 (q 3) p.1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hχ4_le1 k p).2 (hD_nn _)) (Real.exp_pos _).le
          _ = _ := by rw [mul_one])
      (by
        have h1 : ∀ᵐ p ∂μ4, Tendsto (fun k => χ k p.1) atTop (nhds 1) := Measure.quasiMeasurePreserving_fst.ae hχ_tendsto_ae
        have h2 : ∀ᵐ p ∂μ4, Tendsto (fun k => χ k p.2.1) atTop (nhds 1) :=
          Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hχ_tendsto_ae)
        have h3 : ∀ᵐ p ∂μ4, Tendsto (fun k => χ k p.2.2.1) atTop (nhds 1) :=
          Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
            (Measure.quasiMeasurePreserving_fst.ae hχ_tendsto_ae))
        have h4 : ∀ᵐ p ∂μ4, Tendsto (fun k => χ k p.2.2.2) atTop (nhds 1) :=
          Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
            (Measure.quasiMeasurePreserving_snd.ae hχ_tendsto_ae))
        filter_upwards [h1, h2, h3, h4] with p ht1 ht2 ht3 ht4
        simpa using (tendsto_const_nhds.mul (((ht2.mul ht3).mul ht4).mul ht1)).mul tendsto_const_nhds)
  -- (3) `cubeRN` convergence
  have hR_tendsto : Tendsto (fun k =>
      ∑ π ∈ pairings, ∫ u in cube3 N, ∫ v in cube3 N,
        χ k u * χ k v * (G (sub3 u v)) ^ 2 * contPairingH (Fseq k) u v π)
      atTop (nhds (cubeRN pairings G q N)) := by
    unfold cubeRN
    refine tendsto_finsetSum pairings fun π _ => ?_
    set μN := volume.restrict (cube3 N)
    have hG2_joint : Integrable (fun p : Vec3 × Vec3 => (G (sub3 p.1 p.2)) ^ 2) (μN.prod μN) :=
      integrable_sub3_prod_cube3 hN.le hG2_int
    have hH_bd : ∀ k (u v : Vec3), u ∈ cube3 N → v ∈ cube3 N →
        0 ≤ contPairingH (Fseq k) u v π ∧ contPairingH (Fseq k) u v π ≤ 4 * MF ^ 4 := by
      intro k u v hu hv
      have h1 : ∀ i j, 0 ≤ contH (Fseq k) i j u v ∧ contH (Fseq k) i j u v ≤ 2 * MF ^ 2 := fun i j => by
        unfold contH
        have hi_u := hFseq_bd k i u hu; have hj_v := hFseq_bd k j v hv
        have hi_v := hFseq_bd k i v hv; have hj_u := hFseq_bd k j u hu
        refine ⟨add_nonneg (mul_nonneg hi_u.1 hj_v.1) (mul_nonneg hi_v.1 hj_u.1), ?_⟩
        have hm1 := mul_le_mul hi_u.2 hj_v.2 hj_v.1 hMF_nn
        have hm2 := mul_le_mul hi_v.2 hj_u.2 hj_u.1 hMF_nn
        linarith [show MF * MF = MF ^ 2 by ring]
      cases π <;> simp only [contPairingH]
      · refine ⟨mul_nonneg (h1 0 1).1 (h1 2 3).1, ?_⟩
        have hm := mul_le_mul (h1 0 1).2 (h1 2 3).2 (h1 2 3).1 (by positivity); linarith
      · refine ⟨mul_nonneg (h1 0 2).1 (h1 1 3).1, ?_⟩
        have hm := mul_le_mul (h1 0 2).2 (h1 1 3).2 (h1 1 3).1 (by positivity); linarith
      · refine ⟨mul_nonneg (h1 0 3).1 (h1 1 2).1, ?_⟩
        have hm := mul_le_mul (h1 0 3).2 (h1 1 2).2 (h1 1 2).1 (by positivity); linarith
    have hP_meas : ∀ k, AEStronglyMeasurable (fun p : Vec3 × Vec3 => contPairingH (Fseq k) p.1 p.2 π) (μN.prod μN) := by
      intro k
      have hH_m : ∀ i j, AEStronglyMeasurable (fun p : Vec3 × Vec3 => contH (Fseq k) i j p.1 p.2) (μN.prod μN) :=
        fun i j => ((hFseq_meas k i).comp_fst.mul (hFseq_meas k j).comp_snd).add
          ((hFseq_meas k i).comp_snd.mul (hFseq_meas k j).comp_fst)
      cases π <;> exact (hH_m _ _).mul (hH_m _ _)
    have hP_lim_meas : AEStronglyMeasurable (fun p : Vec3 × Vec3 => cubePairingH G q N p.1 p.2 π) (μN.prod μN) := by
      have hF_m : ∀ i, AEStronglyMeasurable (cubeConv G N (q i)) μN := fun i =>
        (hG_joint_meas.mul ((Real.continuous_exp.comp (by unfold dot3; fun_prop)).comp
          continuous_snd).aestronglyMeasurable).integral_prod_right'
      have hH_m : ∀ i j, AEStronglyMeasurable (fun p : Vec3 × Vec3 => cubeH G q N i j p.1 p.2) (μN.prod μN) :=
        fun i j => ((hF_m i).comp_fst.mul (hF_m j).comp_snd).add ((hF_m i).comp_snd.mul (hF_m j).comp_fst)
      cases π <;> exact (hH_m _ _).mul (hH_m _ _)
    have hrew_k : ∀ k : ℕ,
        (∫ u in cube3 N, ∫ v in cube3 N, χ k u * χ k v * (G (sub3 u v)) ^ 2 * contPairingH (Fseq k) u v π) =
        ∫ p : Vec3 × Vec3, χ k p.1 * χ k p.2 * (G (sub3 p.1 p.2)) ^ 2 * contPairingH (Fseq k) p.1 p.2 π ∂(μN.prod μN) := by
      intro k
      have hint_k : Integrable (fun p : Vec3 × Vec3 =>
          χ k p.1 * χ k p.2 * (G (sub3 p.1 p.2)) ^ 2 * contPairingH (Fseq k) p.1 p.2 π) (μN.prod μN) := by
        refine (hG2_joint.const_mul (4 * MF ^ 4)).mono'
          (((((hχ_cont k).comp continuous_fst).mul ((hχ_cont k).comp continuous_snd)).aestronglyMeasurable.mul
            hG2_joint.aestronglyMeasurable).mul (hP_meas k)) ?_
        have hmem2 : ∀ᵐ p ∂(μN.prod μN), p ∈ cube3 N ×ˢ cube3 N := by
          dsimp only [μN]; rw [Measure.prod_restrict]
          exact ae_restrict_mem ((cube3_measurableSet N).prod (cube3_measurableSet N))
        filter_upwards [hmem2] with p hp
        have hHb := hH_bd k p.1 p.2 hp.1 hp.2
        have hχ2_nn : 0 ≤ χ k p.1 * χ k p.2 := mul_nonneg (hχ_nn k _) (hχ_nn k _)
        have hχ2_le1 : χ k p.1 * χ k p.2 ≤ 1 := by
          have := mul_le_mul (hχ_le1 k p.1) (hχ_le1 k p.2) (hχ_nn k _) zero_le_one; linarith
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hχ2_nn (sq_nonneg _)) hHb.1)]
        have h1 : χ k p.1 * χ k p.2 * (G (sub3 p.1 p.2)) ^ 2 * contPairingH (Fseq k) p.1 p.2 π ≤
            1 * (G (sub3 p.1 p.2)) ^ 2 * (4 * MF ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hχ2_le1 (sq_nonneg _)) hHb.2 hHb.1 (by positivity)
        linarith
      exact (integral_prod _ hint_k).symm
    have hrew_lim : (∫ u in cube3 N, ∫ v in cube3 N, (G (sub3 u v)) ^ 2 * cubePairingH G q N u v π) =
        ∫ p : Vec3 × Vec3, (G (sub3 p.1 p.2)) ^ 2 * cubePairingH G q N p.1 p.2 π ∂(μN.prod μN) := by
      have hint_l : Integrable (fun p : Vec3 × Vec3 =>
          (G (sub3 p.1 p.2)) ^ 2 * cubePairingH G q N p.1 p.2 π) (μN.prod μN) := by
        refine (hG2_joint.const_mul (4 * MF ^ 4)).mono' (hG2_joint.aestronglyMeasurable.mul hP_lim_meas) ?_
        have hmem2 : ∀ᵐ p ∂(μN.prod μN), p ∈ cube3 N ×ˢ cube3 N := by
          dsimp only [μN]; rw [Measure.prod_restrict]
          exact ae_restrict_mem ((cube3_measurableSet N).prod (cube3_measurableSet N))
        filter_upwards [hmem2] with p hp
        have hFlim_bd : ∀ i, ∀ u ∈ cube3 N, 0 ≤ cubeConv G N (q i) u ∧ cubeConv G N (q i) u ≤ MF := fun i u hu =>
          ⟨ge_of_tendsto (hFseq_tendsto i u hu) (Eventually.of_forall fun k => (hFseq_bd k i u hu).1),
           le_of_tendsto (hFseq_tendsto i u hu) (Eventually.of_forall fun k => (hFseq_bd k i u hu).2)⟩
        have h1 : ∀ i j, 0 ≤ cubeH G q N i j p.1 p.2 ∧ cubeH G q N i j p.1 p.2 ≤ 2 * MF ^ 2 := fun i j => by
          unfold cubeH
          have hi1 := hFlim_bd i p.1 hp.1; have hj2 := hFlim_bd j p.2 hp.2
          have hi2 := hFlim_bd i p.2 hp.2; have hj1 := hFlim_bd j p.1 hp.1
          refine ⟨add_nonneg (mul_nonneg hi1.1 hj2.1) (mul_nonneg hi2.1 hj1.1), ?_⟩
          have hm1 := mul_le_mul hi1.2 hj2.2 hj2.1 hMF_nn
          have hm2 := mul_le_mul hi2.2 hj1.2 hj1.1 hMF_nn
          linarith [show MF * MF = MF ^ 2 by ring]
        have hPb : 0 ≤ cubePairingH G q N p.1 p.2 π ∧ cubePairingH G q N p.1 p.2 π ≤ 4 * MF ^ 4 := by
          cases π <;> simp only [cubePairingH]
          · exact ⟨mul_nonneg (h1 0 1).1 (h1 2 3).1, by have := mul_le_mul (h1 0 1).2 (h1 2 3).2 (h1 2 3).1 (by positivity); linarith⟩
          · exact ⟨mul_nonneg (h1 0 2).1 (h1 1 3).1, by have := mul_le_mul (h1 0 2).2 (h1 1 3).2 (h1 1 3).1 (by positivity); linarith⟩
          · exact ⟨mul_nonneg (h1 0 3).1 (h1 1 2).1, by have := mul_le_mul (h1 0 3).2 (h1 1 2).2 (h1 1 2).1 (by positivity); linarith⟩
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hPb.1), mul_comm (4 * MF ^ 4)]
        exact mul_le_mul_of_nonneg_left hPb.2 (sq_nonneg _)
      exact (integral_prod _ hint_l).symm
    have hrew_k' : (fun k => ∫ u in cube3 N, ∫ v in cube3 N, χ k u * χ k v * (G (sub3 u v)) ^ 2 * contPairingH (Fseq k) u v π) =
        fun k => ∫ p : Vec3 × Vec3, χ k p.1 * χ k p.2 * (G (sub3 p.1 p.2)) ^ 2 * contPairingH (Fseq k) p.1 p.2 π ∂(μN.prod μN) :=
      funext hrew_k
    rw [hrew_k', hrew_lim]
    refine tendsto_integral_of_dominated_convergence (fun p => (4 * MF ^ 4) * (G (sub3 p.1 p.2)) ^ 2)
      (fun k => ((((hχ_cont k).comp continuous_fst).mul ((hχ_cont k).comp continuous_snd)).aestronglyMeasurable.mul
        hG2_joint.aestronglyMeasurable).mul (hP_meas k))
      (hG2_joint.const_mul (4 * MF ^ 4))
      (fun k => by
        have hmem2 : ∀ᵐ p ∂(μN.prod μN), p ∈ cube3 N ×ˢ cube3 N := by
          dsimp only [μN]; rw [Measure.prod_restrict]
          exact ae_restrict_mem ((cube3_measurableSet N).prod (cube3_measurableSet N))
        filter_upwards [hmem2] with p hp
        have hHb := hH_bd k p.1 p.2 hp.1 hp.2
        have hχ2_nn : 0 ≤ χ k p.1 * χ k p.2 := mul_nonneg (hχ_nn k _) (hχ_nn k _)
        have hχ2_le1 : χ k p.1 * χ k p.2 ≤ 1 := by
          have := mul_le_mul (hχ_le1 k p.1) (hχ_le1 k p.2) (hχ_nn k _) zero_le_one; linarith
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hχ2_nn (sq_nonneg _)) hHb.1)]
        have h1 : χ k p.1 * χ k p.2 * (G (sub3 p.1 p.2)) ^ 2 * contPairingH (Fseq k) p.1 p.2 π ≤
            1 * (G (sub3 p.1 p.2)) ^ 2 * (4 * MF ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hχ2_le1 (sq_nonneg (G (sub3 p.1 p.2)))) hHb.2 hHb.1
            (mul_nonneg zero_le_one (sq_nonneg (G (sub3 p.1 p.2))))
        linarith)
      (by
        have h1 : ∀ᵐ p ∂(μN.prod μN), Tendsto (fun k => χ k p.1) atTop (nhds 1) :=
          Measure.quasiMeasurePreserving_fst.ae hχ_tendsto_ae
        have h2 : ∀ᵐ p ∂(μN.prod μN), Tendsto (fun k => χ k p.2) atTop (nhds 1) :=
          Measure.quasiMeasurePreserving_snd.ae hχ_tendsto_ae
        have hmem2 : ∀ᵐ p ∂(μN.prod μN), p ∈ cube3 N ×ˢ cube3 N := by
          dsimp only [μN]; rw [Measure.prod_restrict]
          exact ae_restrict_mem ((cube3_measurableSet N).prod (cube3_measurableSet N))
        filter_upwards [h1, h2, hmem2] with p ht1 ht2 hp
        have hH_t : ∀ i j, Tendsto (fun k => contH (Fseq k) i j p.1 p.2) atTop (nhds (cubeH G q N i j p.1 p.2)) :=
          fun i j => ((hFseq_tendsto i p.1 hp.1).mul (hFseq_tendsto j p.2 hp.2)).add
            ((hFseq_tendsto i p.2 hp.2).mul (hFseq_tendsto j p.1 hp.1))
        have hP_t : Tendsto (fun k => contPairingH (Fseq k) p.1 p.2 π) atTop (nhds (cubePairingH G q N p.1 p.2 π)) := by
          cases π <;> exact (hH_t _ _).mul (hH_t _ _)
        simpa using ((ht1.mul ht2).mul tendsto_const_nhds).mul hP_t)
  exact le_of_tendsto_of_tendsto (hlhs_tendsto.pow 2) (hD_tendsto.mul hR_tendsto)
    (Eventually.of_forall hineq_k)

/-- **Full Derivation of the Continuum Eq. (4.4) for ALL `N : ℕ` (including `N = 0`):**
Combines `sec4_continuum_eq44_continuous_tests`, `sec4_cubeDN_integrable_of_pair_bound`, and
`sec4_continuum_eq44_cube_cutoff` (with `N = 0` handled directly via `volume (cube3 0) = 0`),
proving the exact continuum Eq. (4.4) from finite-lattice
Huang 4-site inequalities (`sec4_lattice_weighted_eq44`) + translation-invariant `L²`/`G²`-`L¹`
convergence (`Sec4CoordMonotoneAndL2.lean`) + weak 4-point spin-moment convergence + Eq. (4.3). -/
theorem sec4_derive_hhuang_weighted_eq44
    (pairings : Finset Pairing4)
    (G : Vec3 → ℝ) (hG_nn : ∀ x, 0 ≤ G x) (hG_even : ∀ x, G (neg3 x) = G x)
    (hG_loc_int : ∀ R : ℝ, 0 < R → IntegrableOn G (cube3 R) volume)
    (hG2_loc_int : ∀ R : ℝ, 0 < R → IntegrableOn (fun z => (G z) ^ 2) (cube3 R) volume)
    (D_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hD_meas : AEStronglyMeasurable D_dens volume)
    (hD_nn : ∀ u, 0 ≤ D_dens u)
    (hD_pair_bound : ∃ C_D : ℝ, 0 ≤ C_D ∧ ∀ᵐ u : Vec3 × Vec3 × Vec3 ∂volume,
      D_dens u ≤ C_D * (1 + norm3 (sub3 u.1 u.2.2) + norm3 u.2.1) ^ 2 * (G (sub3 u.1 u.2.2) * G u.2.1))
    (hlattice_seq : ∀ N : ℕ, 0 < N →
      ∃ (M : ℕ → ℕ) (hM_pos : ∀ n, 0 < M n) (_ : Tendsto M atTop atTop)
        (g : ℕ → (ℤ × ℤ × ℤ) → ℝ) (_ : ∀ n z, 0 ≤ g n z)
        (D_lat : ∀ n, (Fin 4 → MeshCell (M n)) → ℝ) (_ : ∀ n x, 0 ≤ D_lat n x),
        (∀ n, IntegrableOn (meshInterp1 (N : ℝ) (M n) (g n)) (cube3 (2 * (N : ℝ))) volume) ∧
        (∀ n, IntegrableOn (fun z => (meshInterp1 (N : ℝ) (M n) (g n) z) ^ 2) (cube3 (2 * (N : ℝ))) volume) ∧
        Tendsto (fun n => ∫ z in cube3 (2 * (N : ℝ)), |meshInterp1 (N : ℝ) (M n) (g n) z - G z|) atTop (nhds 0) ∧
        Tendsto (fun n => ∫ z in cube3 (2 * (N : ℝ)), |(meshInterp1 (N : ℝ) (M n) (g n) z) ^ 2 - (G z) ^ 2|) atTop (nhds 0) ∧
        (∀ (w : Vec3 → ℝ), Continuous w → (∀ u, 0 ≤ w u) → (∀ u, u ∉ cube3 (N : ℝ) → w u = 0) →
          ∀ n (x : Fin 4 → MeshCell (M n)),
            let G_lat : MeshCell (M n) → MeshCell (M n) → ℝ := fun a b =>
              g n ((b.1.1 : ℤ) - (a.1.1 : ℤ), (b.2.1.1 : ℤ) - (a.2.1.1 : ℤ), (b.2.2.1 : ℤ) - (a.2.2.1 : ℤ))
            let w_lat : MeshCell (M n) → ℝ := fun j => w (meshCellOrigin (N : ℝ) (M n) j)
            (∑ u : MeshCell (M n), w_lat u * G_lat u (x 0) * G_lat u (x 1) * G_lat u (x 2) * G_lat u (x 3)) ^ 2 ≤
              D_lat n x * ∑ π ∈ pairings, ∑ u : MeshCell (M n), ∑ v : MeshCell (M n),
                w_lat u * w_lat v * G_lat u v ^ 2 * latSitePairingH G_lat x u v π) ∧
        (∀ (f : Fin 4 → Vec3 → ℝ), (∀ i, Continuous (f i)) → (∀ i x, 0 ≤ f i x) →
          (∀ i x, x ∉ cube3 (N : ℝ) → f i x = 0) →
          Tendsto (fun n =>
            let idx := meshCellIdx (N : ℝ) (M n) (hM_pos n)
            ∫ x4 in cube3 (N : ℝ), ∫ u in cube3 (N : ℝ) ×ˢ (cube3 (N : ℝ) ×ˢ cube3 (N : ℝ)),
              D_lat n ![idx u.1, idx u.2.1, idx u.2.2, idx x4] *
                (f 0 (meshCellOrigin (N : ℝ) (M n) (idx u.1)) * f 1 (meshCellOrigin (N : ℝ) (M n) (idx u.2.1)) *
                 f 2 (meshCellOrigin (N : ℝ) (M n) (idx u.2.2)) * f 3 (meshCellOrigin (N : ℝ) (M n) (idx x4))))
            atTop (nhds (∫ x4 in cube3 (N : ℝ), ∫ u in cube3 (N : ℝ) ×ˢ (cube3 (N : ℝ) ×ˢ cube3 (N : ℝ)),
              D_dens (sub3 u.1 x4, sub3 u.2.1 x4, sub3 u.2.2 x4) *
                (f 0 u.1 * f 1 u.2.1 * f 2 u.2.2 * f 3 x4))))) :
    ∀ (q : Fin 4 → Vec3) (N : ℕ),
      (∫ u in cube3 (N : ℝ), ∏ i : Fin 4, cubeConv G (N : ℝ) (q i) u) ^ 2 ≤
        cubeDN D_dens q (N : ℝ) * cubeRN pairings G q (N : ℝ) := by
  intro q N
  by_cases hN0 : N = 0
  · subst hN0
    have hvol0 : volume (cube3 (0 : ℝ)) = 0 := by rw [cube3_volume le_rfl]; simp
    simp only [Nat.cast_zero, cubeDN, cubeRN, Measure.restrict_eq_zero.mpr hvol0,
      integral_zero_measure, Finset.sum_const_zero, mul_zero, sq, le_refl]
  · have hN_nat : 0 < N := Nat.pos_of_ne_zero hN0
    have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_nat
    obtain ⟨M, hM_pos, hM_top, g, hg_nn, D_lat, hD_lat_nn, hG1_int, hG12_int, hG1_L1, hG12_L1,
      hhuang, hD_lim⟩ := hlattice_seq N hN_nat
    have hD_int := sec4_cubeDN_integrable_of_pair_bound hN G hG_nn (hG_loc_int (2 * (N : ℝ)) (by positivity))
      D_dens hD_meas hD_nn hD_pair_bound
    exact sec4_continuum_eq44_cube_cutoff hN pairings G hG_nn hG_even
      (hG_loc_int (2 * (N : ℝ)) (by positivity))
      (hG2_loc_int (2 * (N : ℝ)) (by positivity))
      D_dens hD_nn hD_int
      (fun w f hw_c hw_nn hw_s hf_c hf_nn hf_s =>
        sec4_continuum_eq44_continuous_tests hN pairings G hG_nn hG_even
          (hG_loc_int (2 * (N : ℝ)) (by positivity))
          (hG2_loc_int (2 * (N : ℝ) + 1) (by positivity))
          D_dens M hM_pos hM_top g hg_nn D_lat hD_lat_nn hG1_int hG12_int hG1_L1 hG12_L1
          w hw_c hw_nn hw_s f hf_c hf_nn hf_s (hhuang w hw_c hw_nn hw_s) (hD_lim f hf_c hf_nn hf_s))
      q

end

end IsingNontrivialScattering.Proofs
