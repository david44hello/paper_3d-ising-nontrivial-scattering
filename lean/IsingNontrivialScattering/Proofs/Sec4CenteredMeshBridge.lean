-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.Main
public import IsingNontrivialScattering.Proofs.Sec4CoordMonotoneAndL2
public import IsingNontrivialScattering.Proofs.Sec4ContinuumEq44
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology Set

/-! ### Centered Symmetric Interpolation vs. Floor Mesh Interpolation Bridge (Section 4.1)

Connects the reflection-positive lattice coordinate monotonicity of `Sec4CoordMonotoneAndL2.lean`
(`CoordNonincreasing` in `(|z₁|, |z₂|, |z₃|)`) to the half-open floor mesh interpolation
`meshInterp1` used in `Sec4ContinuumEq44.lean`:

1. `symMeshIdx t` is an odd nearest-integer rounding map with `|symMeshIdx t| = ⌊|t| + 1/2⌋`,
   so `centeredMeshInterp1 N M g` inherits `CoordNonincreasing` everywhere from lattice
   coordinate monotonicity `LatCoordNonincreasing g` (without null-set exceptions).
2. Off the measure-zero integer grid `zᵢ / h ∈ ℤ`, `meshInterp1 N M g z` equals the exact
   half-cell translation `centeredMeshInterp1 N M g (add3 z (-h/2, -h/2, -h/2))`.
3. By `L¹` translation continuity (`sec4_L1_translation_uniform_small`), strong local `L¹`
   convergence of `centeredMeshInterp1` (and of its square) on `cube3 (2N + 1)` transfers
   directly to strong local `L¹` convergence of `meshInterp1` (and of its square) on
   `cube3 (2N)` as `h = N / M → 0`, closing the convention bridge between 7A and 7B. -/

/-- Lattice coordinate-nonincreasing monotonicity in `(|k₁|, |k₂|, |k₃|)` on `ℤ³`. -/
def LatCoordNonincreasing (g : (ℤ × ℤ × ℤ) → ℝ) : Prop :=
  ∀ a b : ℤ × ℤ × ℤ, |a.1| ≤ |b.1| → |a.2.1| ≤ |b.2.1| → |a.2.2| ≤ |b.2.2| → g b ≤ g a

/-- Exact absolute-value formula `|symMeshIdx t| = ⌊|t| + 1/2⌋`. -/
lemma symMeshIdx_abs (t : ℝ) : |symMeshIdx t| = ⌊|t| + 1 / 2⌋ := by
  unfold symMeshIdx
  split_ifs with ht
  · have hnn : 0 ≤ ⌊t + 1 / 2⌋ := Int.floor_nonneg.mpr (by linarith)
    rw [abs_of_nonneg hnn, abs_of_nonneg ht]
  · push Not at ht
    have hnn : 0 ≤ ⌊-t + 1 / 2⌋ := Int.floor_nonneg.mpr (by linarith)
    rw [abs_neg, abs_of_nonneg hnn, abs_of_neg ht]

/-- `symMeshIdx` is monotone in absolute value everywhere on `ℝ`. -/
lemma symMeshIdx_abs_mono {s t : ℝ} (h : |s| ≤ |t|) : |symMeshIdx s| ≤ |symMeshIdx t| := by
  rw [symMeshIdx_abs, symMeshIdx_abs]
  exact Int.floor_mono (by linarith)

/-- Off the integers `ℤ`, `symMeshIdx (u - 1/2)` equals `⌊u⌋` identically. -/
lemma symMeshIdx_sub_half_eq_floor {u : ℝ} (hu : ∀ k : ℤ, u ≠ (k : ℝ)) :
    symMeshIdx (u - 1 / 2) = ⌊u⌋ := by
  unfold symMeshIdx
  split_ifs with h
  · congr 1; ring
  · have h1 : (⌊u⌋ : ℝ) < u := lt_of_le_of_ne (Int.floor_le u) (Ne.symm (hu ⌊u⌋))
    have h2 : u < (⌊u⌋ : ℝ) + 1 := Int.lt_floor_add_one u
    have hfl : ⌊-(u - 1 / 2) + 1 / 2⌋ = -⌊u⌋ := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hfl, neg_neg]

/-- `centeredMeshInterp1` preserves `CoordNonincreasing` everywhere from `LatCoordNonincreasing`. -/
theorem sec4_centeredMeshInterp1_coordNonincreasing {N : ℝ} {M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (g : (ℤ × ℤ × ℤ) → ℝ) (hg : LatCoordNonincreasing g) :
    CoordNonincreasing (centeredMeshInterp1 N M g) := by
  have hh : 0 < N / (M : ℝ) := div_pos hN (Nat.cast_pos.mpr hM)
  intro x y h1 h2 h3
  unfold centeredMeshInterp1
  apply hg
  · exact symMeshIdx_abs_mono (by rw [abs_div, abs_of_pos hh, abs_div, abs_of_pos hh]; exact div_le_div_of_nonneg_right h1 hh.le)
  · exact symMeshIdx_abs_mono (by rw [abs_div, abs_of_pos hh, abs_div, abs_of_pos hh]; exact div_le_div_of_nonneg_right h2 hh.le)
  · exact symMeshIdx_abs_mono (by rw [abs_div, abs_of_pos hh, abs_div, abs_of_pos hh]; exact div_le_div_of_nonneg_right h3 hh.le)

private lemma ae_div_ne_int {h : ℝ} (hh : 0 < h) :
    ∀ᵐ t : ℝ ∂volume, ∀ k : ℤ, t / h ≠ (k : ℝ) := by
  have hS : volume (Set.range (fun k : ℤ => (k : ℝ) * h)) = 0 :=
    (Set.countable_range _).measure_zero volume
  have hae : ∀ᵐ t : ℝ ∂volume, t ∉ Set.range (fun k : ℤ => (k : ℝ) * h) := by
    rw [ae_iff]
    convert hS using 2
    ext t; simp [Set.mem_range]
  filter_upwards [hae] with t ht k hEq
  apply ht
  refine ⟨k, ?_⟩
  have hne : h ≠ 0 := hh.ne'
  exact (eq_div_iff hne).mp hEq.symm

/-- Exact a.e. half-cell shift identity: `meshInterp1 N M g z = centeredMeshInterp1 N M g (z - (h/2, h/2, h/2))`
for Lebesgue-a.e. `z ∈ ℝ³`. -/
theorem sec4_meshInterp1_ae_eq_centered_shift {N : ℝ} {M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (g : (ℤ × ℤ × ℤ) → ℝ) :
    let h : ℝ := N / (M : ℝ)
    ∀ᵐ z : Vec3 ∂volume,
      meshInterp1 N M g z = centeredMeshInterp1 N M g (add3 z (-(h / 2), -(h / 2), -(h / 2))) := by
  have hh : 0 < N / (M : ℝ) := div_pos hN (Nat.cast_pos.mpr hM)
  have hne : N / (M : ℝ) ≠ 0 := hh.ne'
  have h1 : ∀ᵐ z : Vec3 ∂volume, ∀ k : ℤ, z.1 / (N / (M : ℝ)) ≠ (k : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_div_ne_int hh)
  have h2 : ∀ᵐ z : Vec3 ∂volume, ∀ k : ℤ, z.2.1 / (N / (M : ℝ)) ≠ (k : ℝ) :=
    (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae (ae_div_ne_int hh)
  have h3 : ∀ᵐ z : Vec3 ∂volume, ∀ k : ℤ, z.2.2 / (N / (M : ℝ)) ≠ (k : ℝ) :=
    (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae (ae_div_ne_int hh)
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  unfold meshInterp1 centeredMeshInterp1 add3
  dsimp only
  have hdiv : ∀ a : ℝ, (a + -(N / (M : ℝ) / 2)) / (N / (M : ℝ)) = a / (N / (M : ℝ)) - 1 / 2 := fun a => by
    field_simp [hne]; ring
  rw [hdiv, hdiv, hdiv,
    symMeshIdx_sub_half_eq_floor hz1,
    symMeshIdx_sub_half_eq_floor hz2,
    symMeshIdx_sub_half_eq_floor hz3]

private lemma measurePreserving_add_right_vec3' (t : Vec3) :
    MeasurePreserving (fun x : Vec3 => add3 x t) volume volume := by
  have h1 : MeasurePreserving (fun a : ℝ => a + t.1) volume volume := measurePreserving_add_right volume t.1
  have h2 : MeasurePreserving (fun a : ℝ => a + t.2.1) volume volume := measurePreserving_add_right volume t.2.1
  have h3 : MeasurePreserving (fun a : ℝ => a + t.2.2) volume volume := measurePreserving_add_right volume t.2.2
  have hprod : MeasurePreserving (Prod.map (fun a : ℝ => a + t.1) (Prod.map (fun a : ℝ => a + t.2.1) (fun a : ℝ => a + t.2.2)))
      volume volume := by
    simpa only [Measure.volume_eq_prod] using h1.prod (h2.prod h3)
  have heq : (fun x : Vec3 => add3 x t) =
      Prod.map (fun a : ℝ => a + t.1) (Prod.map (fun a : ℝ => a + t.2.1) (fun a : ℝ => a + t.2.2)) := by
    ext ⟨x1, x2, x3⟩ <;> rfl
  rw [heq]
  exact hprod

private def addRightEquivVec3' (t : Vec3) : Vec3 ≃ᵐ Vec3 where
  toFun x := add3 x t
  invFun x := sub3 x t
  left_inv x := by unfold add3 sub3; ext <;> dsimp only <;> ring
  right_inv x := by unfold add3 sub3; ext <;> dsimp only <;> ring
  measurable_toFun := by
    unfold add3
    exact (measurable_fst.add measurable_const).prodMk
      (((measurable_fst.comp measurable_snd).add measurable_const).prodMk
        ((measurable_snd.comp measurable_snd).add measurable_const))
  measurable_invFun := by
    unfold sub3
    exact (measurable_fst.sub measurable_const).prodMk
      (((measurable_fst.comp measurable_snd).sub measurable_const).prodMk
        ((measurable_snd.comp measurable_snd).sub measurable_const))

private lemma cube3_measurableSet' (R : ℝ) : MeasurableSet (cube3 R) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

/-- Single-step half-cell `L¹` comparison: if `h / 2 ≤ 1` (`h = N / M`), then `meshInterp1` inherits
integrability on `cube3 (2N)` from `centeredMeshInterp1` on `cube3 (2N + 1)` and satisfies the
explicit triangle bound against any `H` integrable on `cube3 (2N + 1)`. -/
theorem sec4_meshInterp1_L1_le_centered_add_shift {N : ℝ} {M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hh_le : N / (M : ℝ) / 2 ≤ 1)
    (g : (ℤ × ℤ × ℤ) → ℝ) (H : Vec3 → ℝ)
    (hcent_int : IntegrableOn (centeredMeshInterp1 N M g) (cube3 (2 * N + 1)) volume)
    (hH_int : IntegrableOn H (cube3 (2 * N + 1)) volume) :
    let h : ℝ := N / (M : ℝ)
    let t : Vec3 := (-(h / 2), -(h / 2), -(h / 2))
    IntegrableOn (meshInterp1 N M g) (cube3 (2 * N)) volume ∧
    (∫ z in cube3 (2 * N), |meshInterp1 N M g z - H z|) ≤
      (∫ w in cube3 (2 * N + 1), |centeredMeshInterp1 N M g w - H w|) +
      (∫ z in cube3 (2 * N), |H (add3 z t) - H z|) := by
  have hh : 0 < N / (M : ℝ) := div_pos hN (Nat.cast_pos.mpr hM)
  set h : ℝ := N / (M : ℝ)
  set t : Vec3 := (-(h / 2), -(h / 2), -(h / 2))
  have hmp := measurePreserving_add_right_vec3' t
  have hemb := (addRightEquivVec3' t).measurableEmbedding
  have hinj : Function.Injective (fun z : Vec3 => add3 z t) := (addRightEquivVec3' t).injective
  have him_sub : (fun z : Vec3 => add3 z t) '' cube3 (2 * N) ⊆ cube3 (2 * N + 1) := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [cube3, add3, t, Set.mem_prod, Set.mem_Icc] at hz ⊢
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub_cube : cube3 (2 * N) ⊆ cube3 (2 * N + 1) := fun z hz => by
    simp only [cube3, Set.mem_prod, Set.mem_Icc] at hz ⊢
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have him_pre : (fun z : Vec3 => add3 z t) ⁻¹' ((fun z : Vec3 => add3 z t) '' cube3 (2 * N)) = cube3 (2 * N) :=
    Set.preimage_image_eq (cube3 (2 * N)) hinj
  have hshift_int : ∀ F : Vec3 → ℝ, IntegrableOn F (cube3 (2 * N + 1)) volume →
      IntegrableOn (fun z => F (add3 z t)) (cube3 (2 * N)) volume := fun F hF => by
    have h1 : IntegrableOn F ((fun z : Vec3 => add3 z t) '' cube3 (2 * N)) volume := hF.mono_set him_sub
    have h2 := (hmp.integrableOn_comp_preimage hemb (f := F) (s := (fun z : Vec3 => add3 z t) '' cube3 (2 * N))).mpr h1
    rw [him_pre] at h2
    exact h2
  have hcent_shift_int : IntegrableOn (fun z => centeredMeshInterp1 N M g (add3 z t)) (cube3 (2 * N)) volume :=
    hshift_int _ hcent_int
  have hH_shift_int : IntegrableOn (fun z => H (add3 z t)) (cube3 (2 * N)) volume :=
    hshift_int _ hH_int
  have hH_2N_int : IntegrableOn H (cube3 (2 * N)) volume := hH_int.mono_set hsub_cube
  have hae : ∀ᵐ z : Vec3 ∂(volume.restrict (cube3 (2 * N))),
      meshInterp1 N M g z = centeredMeshInterp1 N M g (add3 z t) :=
    ae_restrict_of_ae (sec4_meshInterp1_ae_eq_centered_shift hN hM g)
  have hmesh_int : IntegrableOn (meshInterp1 N M g) (cube3 (2 * N)) volume :=
    hcent_shift_int.congr_fun_ae (hae.mono fun _ hz => hz.symm)
  refine ⟨hmesh_int, ?_⟩
  have hcongr_abs : (∫ z in cube3 (2 * N), |meshInterp1 N M g z - H z|) =
      ∫ z in cube3 (2 * N), |centeredMeshInterp1 N M g (add3 z t) - H z| :=
    integral_congr_ae (hae.mono fun z hz => by dsimp only; rw [hz])
  rw [hcongr_abs]
  have hdiff1_int : IntegrableOn (fun z => |centeredMeshInterp1 N M g (add3 z t) - H (add3 z t)|)
      (cube3 (2 * N)) volume := (hcent_shift_int.sub hH_shift_int).abs
  have hdiff2_int : IntegrableOn (fun z => |H (add3 z t) - H z|) (cube3 (2 * N)) volume :=
    (hH_shift_int.sub hH_2N_int).abs
  have htri_le : (∫ z in cube3 (2 * N), |centeredMeshInterp1 N M g (add3 z t) - H z|) ≤
      ∫ z in cube3 (2 * N), (|centeredMeshInterp1 N M g (add3 z t) - H (add3 z t)| + |H (add3 z t) - H z|) := by
    refine setIntegral_mono_on ((hcent_shift_int.sub hH_2N_int).abs) (hdiff1_int.add hdiff2_int)
      (cube3_measurableSet' (2 * N)) (fun z _ => abs_sub_le _ _ _)
  rw [integral_add hdiff1_int hdiff2_int] at htri_le
  have hterm1 : (∫ z in cube3 (2 * N), |centeredMeshInterp1 N M g (add3 z t) - H (add3 z t)|) ≤
      ∫ w in cube3 (2 * N + 1), |centeredMeshInterp1 N M g w - H w| := by
    have heq := hmp.setIntegral_preimage_emb hemb
      (fun w => |centeredMeshInterp1 N M g w - H w|) ((fun z : Vec3 => add3 z t) '' cube3 (2 * N))
    rw [him_pre] at heq
    rw [heq]
    exact setIntegral_mono_set ((hcent_int.sub hH_int).abs)
      (Eventually.of_forall fun _ => abs_nonneg _) him_sub.eventuallyLE
  linarith

/-- **Asymptotic Half-Cell `L¹` Convergence Transfer (`centeredMeshInterp1 → meshInterp1`):**
If `centeredMeshInterp1 N (M n) (g n) → G` in `L¹(cube3 (2N + 1))` with `M n → ∞`, then
`meshInterp1 N (M n) (g n) → G` in `L¹(cube3 (2N))`. -/
theorem sec4_meshInterp1_L1_tendsto_of_centered {N : ℝ} (hN : 0 < N)
    (M : ℕ → ℕ) (hM_pos : ∀ n, 0 < M n) (hM_top : Tendsto M atTop atTop)
    (g : ℕ → (ℤ × ℤ × ℤ) → ℝ) (G : Vec3 → ℝ)
    (hG_int : IntegrableOn G (cube3 (2 * N + 1)) volume)
    (hcent_int : ∀ n, IntegrableOn (centeredMeshInterp1 N (M n) (g n)) (cube3 (2 * N + 1)) volume)
    (hcent_L1 : Tendsto (fun n => ∫ w in cube3 (2 * N + 1), |centeredMeshInterp1 N (M n) (g n) w - G w|) atTop (nhds 0)) :
    Tendsto (fun n => ∫ z in cube3 (2 * N), |meshInterp1 N (M n) (g n) z - G z|) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_shift⟩ := sec4_L1_translation_uniform_small hN G hG_int (ε / 2) (by positivity)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hcent_L1 (ε / 2) (by positivity)
  have hM_real : Tendsto (fun n => (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM_top
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp hM_real (max (N / 2) (Real.sqrt 3 * N / (2 * δ)) + 1))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hM_gt : max (N / 2) (Real.sqrt 3 * N / (2 * δ)) < (M n : ℝ) := by
    have := hN₂ n (le_trans (le_max_right _ _) hn); linarith
  have hM_pos_r : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (hM_pos n)
  have hh_le : N / (M n : ℝ) / 2 ≤ 1 := by
    have h1 : N / 2 < (M n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
    rw [div_le_one zero_lt_two, div_le_iff₀ hM_pos_r]; linarith
  have hstep := (sec4_meshInterp1_L1_le_centered_add_shift hN (hM_pos n) hh_le (g n) G (hcent_int n) hG_int).2
  set h : ℝ := N / (M n : ℝ)
  set t : Vec3 := (-(h / 2), -(h / 2), -(h / 2))
  have ht_norm : norm3 t < δ := by
    have h2 : Real.sqrt 3 * N / (2 * δ) < (M n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
    have ht_eq : norm3 t = Real.sqrt 3 * (h / 2) := by
      unfold norm3 normSq3 dot3 t
      dsimp only
      have hpos : 0 ≤ h / 2 := by dsimp [h]; positivity
      have hsq : -(h / 2) * -(h / 2) + -(h / 2) * -(h / 2) + -(h / 2) * -(h / 2) = 3 * (h / 2) ^ 2 := by ring
      rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hpos]
    rw [ht_eq]
    dsimp [h]
    have h2' : Real.sqrt 3 * N < (M n : ℝ) * (2 * δ) := (div_lt_iff₀ (by positivity)).mp h2
    have h3 : Real.sqrt 3 * (N / (M n : ℝ) / 2) = Real.sqrt 3 * N / (2 * (M n : ℝ)) := by ring
    rw [h3, div_lt_iff₀ (by positivity)]
    linarith
  have hpart2 : (∫ z in cube3 (2 * N), |G (add3 z t) - G z|) < ε / 2 := hδ_shift t ht_norm
  have hpart1 : (∫ w in cube3 (2 * N + 1), |centeredMeshInterp1 N (M n) (g n) w - G w|) < ε / 2 := by
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1
    exact h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith

/-- **Asymptotic Half-Cell `G²`-`L¹` Convergence Transfer (`(centeredMeshInterp1)² → (meshInterp1)²`):**
Applying `sec4_meshInterp1_L1_tendsto_of_centered` to the pointwise-squared lattice kernel `z ↦ (g n z)²`
yields strong `L¹(cube3 (2N))` convergence of `(meshInterp1)² → G²` from `(centeredMeshInterp1)² → G²`. -/
theorem sec4_meshInterp1_sq_L1_tendsto_of_centered {N : ℝ} (hN : 0 < N)
    (M : ℕ → ℕ) (hM_pos : ∀ n, 0 < M n) (hM_top : Tendsto M atTop atTop)
    (g : ℕ → (ℤ × ℤ × ℤ) → ℝ) (G : Vec3 → ℝ)
    (hG2_int : IntegrableOn (fun z => (G z) ^ 2) (cube3 (2 * N + 1)) volume)
    (hcent2_int : ∀ n, IntegrableOn (fun w => (centeredMeshInterp1 N (M n) (g n) w) ^ 2) (cube3 (2 * N + 1)) volume)
    (hcent2_L1 : Tendsto (fun n => ∫ w in cube3 (2 * N + 1),
      |(centeredMeshInterp1 N (M n) (g n) w) ^ 2 - (G w) ^ 2|) atTop (nhds 0)) :
    Tendsto (fun n => ∫ z in cube3 (2 * N),
      |(meshInterp1 N (M n) (g n) z) ^ 2 - (G z) ^ 2|) atTop (nhds 0) :=
  sec4_meshInterp1_L1_tendsto_of_centered hN M hM_pos hM_top
    (fun n k => (g n k) ^ 2) (fun z => (G z) ^ 2) hG2_int hcent2_int hcent2_L1

end

end IsingNontrivialScattering.Proofs
