-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

namespace IsingNontrivialScattering.Proofs

open scoped BigOperators ContDiff SchwartzMap FourierTransform LineDeriv NNReal
open Filter Topology MeasureTheory

/-! ### Section 6.2: Disjoint-Velocity Commutator Decay from Spacelike Locality

Proves the uniform Schwartz-seminorm commutator decay bound
`‖SP.field2 M_τ - SP.field2 M_τ_swap‖ ≤ C * (seminorm of M) / (1 + |τ|)²`
for arbitrary Schwartz tests `M` whose spatial momenta lie in two compact sets `K₁, K₂` with
disjoint relativistic velocities (`DisjointVelocities S.m K₁ K₂`) and unrestricted energies.

The proof transports the test to six-dimensional Euclidean momentum space, where
`minkowskiInvFT2` is the Fourier transform up to a constant and a linear change of variables.
One smooth cutoff of temperate growth, homogeneous at infinity and independent of `τ`, splits
position space into the spacelike region and a thin conic neighbourhood of its complement.
1. On the spacelike region `SP.hfield2_local` makes the commutator vanish exactly.
2. On the complement the phase of `M_τ` has no stationary point, because the velocity gap forces
   its classical trajectories to be spacelike separated. Repeated integration by parts, written as
   operator identities on Schwartz space, gains any power of `|x| + |τ|` with bounds uniform in the
   parameters and linear in one Schwartz seminorm of `M`. -/

section UniformFamilies

variable {D D' D'' : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup D'] [NormedSpace ℝ D'] [NormedAddCommGroup D''] [NormedSpace ℝ D'']

/-- The Schwartz norm of order `m`: the supremum of all Schwartz seminorms of index `≤ m`. -/
private noncomputable def schwartzNorm (m : ℕ × ℕ) (f : 𝓢(D, ℂ)) : ℝ :=
  (Finset.Iic m).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) f

private lemma schwartzNorm_nonneg (m : ℕ × ℕ) (f : 𝓢(D, ℂ)) : 0 ≤ schwartzNorm m f :=
  apply_nonneg _ _

private lemma schwartzNorm_mono {m m' : ℕ × ℕ} (h : m ≤ m') (f : 𝓢(D, ℂ)) :
    schwartzNorm m f ≤ schwartzNorm m' f :=
  Seminorm.le_def.1 (Finset.sup_mono (Finset.Iic_subset_Iic.2 h)) f

private lemma one_add_pow_mul_le_schwartzNorm (k n : ℕ) (f : 𝓢(D, ℂ)) (x : D) {n' : ℕ}
    (hn : n' ≤ n) :
    (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n' f x‖ ≤ 2 ^ k * schwartzNorm (k, n) f :=
  SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, n)) le_rfl hn f x

/-- A family of maps between Schwartz spaces obeying Schwartz-norm bounds uniform in the index. -/
private def UniformlyBounded {ι : Type*} (A : ι → 𝓢(D, ℂ) → 𝓢(D', ℂ)) : Prop :=
  ∀ m : ℕ × ℕ, ∃ (m' : ℕ × ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ i f, schwartzNorm m (A i f) ≤ C * schwartzNorm m' f

private lemma UniformlyBounded.of_pointwise {ι : Type*} {A : ι → 𝓢(D, ℂ) → 𝓢(D', ℂ)}
    (h : ∀ k n : ℕ, ∃ (m' : ℕ × ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i f x,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (A i f) x‖ ≤ C * schwartzNorm m' f) :
    UniformlyBounded A := by
  choose m' C hC hbd using h
  intro m
  refine ⟨(Finset.Iic m).sup fun p => m' p.1 p.2, ∑ p ∈ Finset.Iic m, C p.1 p.2,
    Finset.sum_nonneg fun p _ => hC _ _, fun i f => ?_⟩
  have hR : 0 ≤ (∑ p ∈ Finset.Iic m, C p.1 p.2) *
      schwartzNorm ((Finset.Iic m).sup fun p => m' p.1 p.2) f :=
    mul_nonneg (Finset.sum_nonneg fun p _ => hC _ _) (schwartzNorm_nonneg _ _)
  refine Seminorm.finset_sup_apply_le hR fun p hp => ?_
  refine SchwartzMap.seminorm_le_bound ℝ _ _ _ hR fun x => (hbd p.1 p.2 i f x).trans ?_
  exact mul_le_mul (Finset.single_le_sum (f := fun p : ℕ × ℕ => C p.1 p.2) (fun q _ => hC _ _) hp)
    (schwartzNorm_mono (Finset.le_sup (f := fun p : ℕ × ℕ => m' p.1 p.2) hp) f)
    (schwartzNorm_nonneg _ _) (Finset.sum_nonneg fun p _ => hC _ _)

private lemma UniformlyBounded.comp {ι : Type*} {A : ι → 𝓢(D', ℂ) → 𝓢(D'', ℂ)}
    {B : ι → 𝓢(D, ℂ) → 𝓢(D', ℂ)} (hA : UniformlyBounded A) (hB : UniformlyBounded B) :
    UniformlyBounded fun i f => A i (B i f) := by
  intro m
  obtain ⟨m₁, C₁, hC₁, h₁⟩ := hA m
  obtain ⟨m₂, C₂, hC₂, h₂⟩ := hB m₁
  refine ⟨m₂, C₁ * C₂, mul_nonneg hC₁ hC₂, fun i f => (h₁ i _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₂ i f) hC₁

private lemma UniformlyBounded.sum {ι J : Type*} [Fintype J] {A : J → ι → 𝓢(D, ℂ) → 𝓢(D', ℂ)}
    (hA : ∀ j, UniformlyBounded (A j)) : UniformlyBounded fun i f => ∑ j, A j i f := by
  intro m
  choose m' C hC h using fun j => hA j m
  refine ⟨Finset.univ.sup m', ∑ j, C j, Finset.sum_nonneg fun j _ => hC j, fun i f => ?_⟩
  refine (Finset.map_sum_le_sum ((Finset.Iic m).sup fun p => SchwartzMap.seminorm ℝ p.1 p.2)
    Finset.univ fun j => A j i f).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => (h j i f).trans
    (mul_le_mul_of_nonneg_left (schwartzNorm_mono (Finset.le_sup (Finset.mem_univ j)) f) (hC j))

/-- A continuous seminorm on Schwartz space is dominated by a single Schwartz norm. -/
private lemma exists_schwartzNorm_bound (q : Seminorm ℝ 𝓢(D, ℂ)) (hq : Continuous q) :
    ∃ (m : ℕ × ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f, q f ≤ C * schwartzNorm m f := by
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ D ℂ) q hq
  refine ⟨s.sup id, C, C.coe_nonneg, fun f => (hC f).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ C.coe_nonneg
  exact Seminorm.le_def.1 (Finset.sup_mono fun p hp =>
    Finset.mem_Iic.2 (Finset.le_sup (f := id) hp)) f

private lemma UniformlyBounded.of_clm {ι : Type*} (T : 𝓢(D, ℂ) →L[ℝ] 𝓢(D', ℂ)) :
    UniformlyBounded fun (_ : ι) f => T f := by
  refine .of_pointwise fun k n => ?_
  have hcont : Continuous ((schwartzSeminormFamily ℝ D' ℂ (k, n)).comp T.toLinearMap) :=
    ((schwartz_withSeminorms ℝ D' ℂ).continuous_seminorm (k, n)).comp T.continuous
  obtain ⟨m', C, hC, h⟩ := exists_schwartzNorm_bound _ hcont
  exact ⟨m', C, hC, fun _ f x => (SchwartzMap.le_seminorm ℝ k n (T f) x).trans (h f)⟩

/-- A continuous linear map from Schwartz space to a normed space is controlled by one Schwartz
norm. -/
private lemma exists_norm_clm_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : 𝓢(D, ℂ) →L[ℝ] G) :
    ∃ (m : ℕ × ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f, ‖T f‖ ≤ C * schwartzNorm m f :=
  exists_schwartzNorm_bound ((normSeminorm ℝ G).comp T.toLinearMap) (T.continuous.norm)

/-- Multiplication by functions of uniformly temperate growth is uniformly bounded. -/
private lemma uniformlyBounded_smulLeftCLM {ι : Type*} {g : ι → D → ℂ}
    (hg : ∀ i, (g i).HasTemperateGrowth)
    (hbd : ∀ n : ℕ, ∃ (l : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i, ∀ n' ≤ n, ∀ x,
      ‖iteratedFDeriv ℝ n' (g i) x‖ ≤ C * (1 + ‖x‖) ^ l) :
    UniformlyBounded fun i f => SchwartzMap.smulLeftCLM ℂ (g i) f := by
  refine .of_pointwise fun k n => ?_
  obtain ⟨l, C, hC, hgl⟩ := hbd n
  refine ⟨(k + l, n), ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (C * 2 ^ (k + l)),
    Finset.sum_nonneg fun j _ => by positivity, fun i f x => ?_⟩
  have hcoe : ⇑(SchwartzMap.smulLeftCLM ℂ (g i) f) = fun y => g i y * f y := by
    rw [SchwartzMap.smulLeftCLM_apply (hg i)]
    rfl
  rw [hcoe]
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (hg i).1 (f.smooth ⊤) x (n := n)
    (mod_cast le_top)
  have hx : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := by
    gcongr
    linarith
  refine (mul_le_mul hx hleib (norm_nonneg _) (by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hfj := one_add_pow_mul_le_schwartzNorm (k + l) n f x (Nat.sub_le n j)
  calc (1 + ‖x‖) ^ k * ((n.choose j : ℝ) * ‖iteratedFDeriv ℝ j (g i) x‖ *
        ‖iteratedFDeriv ℝ (n - j) f x‖)
      ≤ (1 + ‖x‖) ^ k * ((n.choose j : ℝ) * (C * (1 + ‖x‖) ^ l) *
        ‖iteratedFDeriv ℝ (n - j) f x‖) := by
        gcongr
        exact hgl i j hj' x
    _ = (n.choose j : ℝ) * C * ((1 + ‖x‖) ^ (k + l) * ‖iteratedFDeriv ℝ (n - j) f x‖) := by
        rw [pow_add]
        ring
    _ ≤ (n.choose j : ℝ) * C * (2 ^ (k + l) * schwartzNorm (k + l, n) f) := by gcongr
    _ = _ := by ring

/-- Slices `F (y i, ·)` of one jointly temperate function at bounded parameters `y i` are uniformly
bounded multipliers. -/
private lemma uniformlyBounded_slice {ι : Type*} {F : D' × D → ℂ} (hF : F.HasTemperateGrowth)
    (y : ι → D') (hy : ∀ i, ‖y i‖ ≤ 1) :
    (∀ i, (fun x => F (y i, x)).HasTemperateGrowth) ∧
      UniformlyBounded fun i f => SchwartzMap.smulLeftCLM ℂ (fun x => F (y i, x)) f := by
  have hslice : ∀ i, (fun x => F (y i, x)) =
      (fun p => F ((y i, 0) + p)) ∘ ContinuousLinearMap.inr ℝ D' D := fun i => by
    ext x
    simp
  have hshift : ∀ i, ContDiff ℝ ∞ (fun p => F ((y i, 0) + p)) := fun i =>
    hF.1.comp (contDiff_const.add contDiff_id)
  have hbd : ∀ n : ℕ, ∃ (l : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i, ∀ n' ≤ n, ∀ x,
      ‖iteratedFDeriv ℝ n' (fun x => F (y i, x)) x‖ ≤ C * (1 + ‖x‖) ^ l := by
    intro n
    obtain ⟨l, C, hC, h⟩ := hF.norm_iteratedFDeriv_le_uniform n
    refine ⟨l, C * 2 ^ l, by positivity, fun i n' hn' x => ?_⟩
    rw [hslice i, ContinuousLinearMap.iteratedFDeriv_comp_right _ (hshift i) x (mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _j : Fin n', ‖ContinuousLinearMap.inr ℝ D' D‖ ≤ 1 := by
      rw [Finset.prod_const]
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ D' D)
    refine (mul_le_of_le_one_right (norm_nonneg _) hprod).trans ?_
    rw [iteratedFDeriv_comp_add_left]
    refine (h n' hn' _).trans ?_
    have hnorm : ‖(y i, (0 : D)) + ContinuousLinearMap.inr ℝ D' D x‖ ≤ 1 + ‖x‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · simpa using hy i
      · simp
    calc C * (1 + ‖(y i, (0 : D)) + ContinuousLinearMap.inr ℝ D' D x‖) ^ l
        ≤ C * (2 * (1 + ‖x‖)) ^ l := by
          gcongr
          linarith [norm_nonneg x]
      _ = C * 2 ^ l * (1 + ‖x‖) ^ l := by rw [mul_pow]; ring
  have htemp : ∀ i, (fun x => F (y i, x)).HasTemperateGrowth := fun i => by
    refine ⟨hslice i ▸ (hshift i).comp (ContinuousLinearMap.inr ℝ D' D).contDiff, fun n => ?_⟩
    obtain ⟨l, C, -, h⟩ := hbd n
    exact ⟨l, C, h i n le_rfl⟩
  exact ⟨htemp, uniformlyBounded_smulLeftCLM htemp hbd⟩

end UniformFamilies

section Bumps

/-- A smooth compactly supported function on `ℝ` equal to `1` on `[a, b]` and supported in
`[a - r, b + r]`. -/
private lemma exists_plateau {a b r : ℝ} (hab : a < b) (hr : 0 < r) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ s, a ≤ s → s ≤ b → χ s = 1) ∧
      ∀ s, χ s ≠ 0 → a - r < s ∧ s < b + r := by
  let χ : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 2, (b - a) / 2 + r, by linarith, by linarith⟩
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, fun s h₁ h₂ => ?_, fun s hs => ?_⟩
  · refine χ.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> simp only [χ] <;> linarith
  · have hball : s ∈ Metric.ball ((a + b) / 2) χ.rOut := χ.support_eq ▸ hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
    simp only [χ] at hball
    constructor <;> linarith [hball.1, hball.2]

/-- A temperate function on `ℝ` agreeing with `s ↦ s⁻¹` on `[a, b] ⊂ (0, ∞)`. -/
private lemma exists_temperate_inv {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ ψ : ℝ → ℝ, ψ.HasTemperateGrowth ∧ ∀ s, a ≤ s → s ≤ b → s * ψ s = 1 := by
  obtain ⟨χ, hχ, hχc, hχ1, hχ0⟩ := exists_plateau hab (half_pos ha)
  refine ⟨fun s => χ s * s⁻¹, ?_, fun s h₁ h₂ => ?_⟩
  · refine HasCompactSupport.hasTemperateGrowth hχc.mul_right
      (contDiff_iff_contDiffAt.2 fun s => ?_)
    rcases lt_or_ge s (a / 2) with hs | hs
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs] with t ht
      by_contra hne
      have := (hχ0 t (left_ne_zero_of_mul hne)).1
      rw [Set.mem_Iio] at ht
      linarith
    · exact hχ.contDiffAt.mul (contDiffAt_id.inv (by simp only [id]; linarith))
  · change s * (χ s * s⁻¹) = 1
    rw [hχ1 s h₁ h₂, one_mul, mul_inv_cancel₀ (by linarith)]

end Bumps

section Nonstationary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma hasTemperateGrowth_fderiv_apply {φ : V → ℝ} (hφ : φ.HasTemperateGrowth) (v : V) :
    (fun k => fderiv ℝ φ k v).HasTemperateGrowth := by
  have hfd : (fderiv ℝ φ).HasTemperateGrowth := by
    refine ⟨(contDiff_infty_iff_fderiv.1 hφ.1).2, fun n => ?_⟩
    obtain ⟨l, C, h⟩ := hφ.2 (n + 1)
    exact ⟨l, C, fun x => by simpa only [norm_iteratedFDeriv_fderiv] using h x⟩
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasTemperateGrowth.comp hfd

private lemma hasTemperateGrowth_phase {φ : V → ℝ} (hφ : φ.HasTemperateGrowth) (τ : ℝ) :
    (fun k => Complex.exp (((τ * φ k : ℝ) : ℂ) * Complex.I)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_exp_mul_I.comp
    ((Function.HasTemperateGrowth.const τ).mul hφ)

/-- Multiplication by the unimodular phase `exp(i τ φ)` on Schwartz space. -/
private noncomputable def modulate (φ : V → ℝ) (τ : ℝ) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ fun k => Complex.exp (((τ * φ k : ℝ) : ℂ) * Complex.I)

private lemma modulate_apply {φ : V → ℝ} (hφ : φ.HasTemperateGrowth) (τ : ℝ) (f : 𝓢(V, ℂ))
    (k : V) : modulate φ τ f k = Complex.exp (((τ * φ k : ℝ) : ℂ) * Complex.I) * f k :=
  SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_phase hφ τ) f k

private lemma lineDeriv_modulate {φ : V → ℝ} (hφ : φ.HasTemperateGrowth) (τ : ℝ) (v : V)
    (f : 𝓢(V, ℂ)) (k : V) :
    (∂_{v} (modulate φ τ f)) k = modulate φ τ (∂_{v} f) k +
      ((τ * fderiv ℝ φ k v : ℝ) : ℂ) * Complex.I * modulate φ τ f k := by
  have hφk : HasFDerivAt φ (fderiv ℝ φ k) k := (hφ.1.differentiable (by simp) k).hasFDerivAt
  have hexp := ((Complex.ofRealCLM.hasFDerivAt.comp k (hφk.const_mul τ)).mul_const Complex.I).cexp
  have hprod : HasFDerivAt (fun k => Complex.exp (((τ * φ k : ℝ) : ℂ) * Complex.I) * f k) _ k :=
    hexp.mul (f.hasFDerivAt k)
  have hfun : ⇑(modulate φ τ f) =
      fun k => Complex.exp (((τ * φ k : ℝ) : ℂ) * Complex.I) * f k :=
    funext (modulate_apply hφ τ f)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, modulate_apply hφ, modulate_apply hφ,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun, hprod.fderiv]
  simp
  ring

/-- The transposed vector field `f ↦ i ∑ⱼ ∂ⱼ (gⱼ f)` of the nonstationary phase method. -/
private noncomputable def phaseTranspose {J : Type*} [Fintype J] (b : J → V) (g : J → V → ℂ)
    (f : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  ∑ j, Complex.I • ∂_{b j} (SchwartzMap.smulLeftCLM ℂ (g j) f)

private lemma tsupport_phaseTranspose_subset {J : Type*} [Fintype J] (b : J → V)
    (g : J → V → ℂ) (f : 𝓢(V, ℂ)) : tsupport (phaseTranspose b g f) ⊆ tsupport f := by
  have hterm : ∀ j, tsupport ⇑(Complex.I • ∂_{b j} (SchwartzMap.smulLeftCLM ℂ (g j) f)) ⊆
      tsupport f := fun j =>
    (tsupport_smul_subset_right (fun _ => Complex.I) _).trans
      ((SchwartzMap.tsupport_lineDerivOp_subset _ _).trans
        ((SchwartzMap.tsupport_smulLeftCLM_subset _ _).trans Set.inter_subset_left))
  refine closure_minimal (fun k hk => ?_) (isClosed_tsupport _)
  by_contra hkf
  refine hk ?_
  rw [phaseTranspose, sum_apply]
  exact Finset.sum_eq_zero fun j _ => image_eq_zero_of_notMem_tsupport fun h => hkf (hterm j h)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- One integration by parts on the Fourier side, in the direction `v`. -/
private lemma fourier_modulate_lineDeriv {φ : V → ℝ} (hφ : φ.HasTemperateGrowth) (τ : ℝ) (x v : V)
    (f : 𝓢(V, ℂ)) :
    𝓕 (modulate φ τ (SchwartzMap.smulLeftCLM ℂ (fun k =>
      ((τ * fderiv ℝ φ k v - 2 * Real.pi * inner ℝ x v : ℝ) : ℂ)) f)) x =
      Complex.I * 𝓕 (modulate φ τ (∂_{v} f)) x := by
  have hdv := hasTemperateGrowth_fderiv_apply hφ v
  have hw : (fun k => ((τ * fderiv ℝ φ k v - 2 * Real.pi * inner ℝ x v : ℝ) : ℂ)).HasTemperateGrowth
      := Complex.hasTemperateGrowth_ofReal.comp
        (((Function.HasTemperateGrowth.const τ).mul hdv).sub (.const _))
  have hsplit : Complex.I • modulate φ τ (SchwartzMap.smulLeftCLM ℂ (fun k =>
      ((τ * fderiv ℝ φ k v - 2 * Real.pi * inner ℝ x v : ℝ) : ℂ)) f) =
      ∂_{v} (modulate φ τ f) - modulate φ τ (∂_{v} f) -
        (2 * Real.pi * Complex.I * (inner ℝ x v : ℝ)) • modulate φ τ f := by
    ext k
    simp only [smul_apply, sub_apply, lineDeriv_modulate hφ, modulate_apply hφ,
      SchwartzMap.smulLeftCLM_apply_apply hw, smul_eq_mul]
    push_cast
    ring
  have hfour := congrArg (fun h : 𝓢(V, ℂ) => 𝓕 h x) hsplit
  have hline : 𝓕 (∂_{v} (modulate φ τ f)) x =
      2 * Real.pi * Complex.I * (inner ℝ x v : ℝ) * 𝓕 (modulate φ τ f) x := by
    have hinner : (inner ℝ · v : V → ℝ).HasTemperateGrowth := by fun_prop
    rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply hinner]
    simp only [smul_eq_mul, Complex.real_smul]
    ring
  simp only [sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_smul,
    FourierTransform.fourier_neg, add_apply, neg_apply, smul_apply, hline, smul_eq_mul] at hfour
  linear_combination (-Complex.I) * hfour + (𝓕 (modulate φ τ (SchwartzMap.smulLeftCLM ℂ (fun k =>
      ((τ * fderiv ℝ φ k v + -(2 * Real.pi * inner ℝ x v) : ℝ) : ℂ)) f)) x) * Complex.I_sq

private lemma mul_fourier_modulate_eq {J : Type*} [Fintype J] (b : J → V) {φ : V → ℝ}
    (hφ : φ.HasTemperateGrowth) (τ lam : ℝ) (x : V) {g : J → V → ℂ}
    (hg : ∀ j, (g j).HasTemperateGrowth) (f : 𝓢(V, ℂ))
    (hid : ∀ k ∈ tsupport f, ∑ j,
      ((τ * fderiv ℝ φ k (b j) - 2 * Real.pi * inner ℝ x (b j) : ℝ) : ℂ) * g j k = lam) :
    (lam : ℂ) * 𝓕 (modulate φ τ f) x = 𝓕 (modulate φ τ (phaseTranspose b g f)) x := by
  have hw : ∀ j, (fun k => ((τ * fderiv ℝ φ k (b j) - 2 * Real.pi * inner ℝ x (b j) : ℝ) :
      ℂ)).HasTemperateGrowth := fun j => Complex.hasTemperateGrowth_ofReal.comp
        (((Function.HasTemperateGrowth.const τ).mul (hasTemperateGrowth_fderiv_apply hφ (b j))).sub
          (.const _))
  have hdecomp : (lam : ℂ) • f = ∑ j, SchwartzMap.smulLeftCLM ℂ (fun k =>
      ((τ * fderiv ℝ φ k (b j) - 2 * Real.pi * inner ℝ x (b j) : ℝ) : ℂ))
        (SchwartzMap.smulLeftCLM ℂ (g j) f) := by
    ext k
    simp only [smul_apply, sum_apply, SchwartzMap.smulLeftCLM_apply_apply (hw _),
      SchwartzMap.smulLeftCLM_apply_apply (hg _), smul_eq_mul]
    by_cases hk : k ∈ tsupport f
    · rw [← hid k hk, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp [image_eq_zero_of_notMem_tsupport hk]
  have hleft : (lam : ℂ) * 𝓕 (modulate φ τ f) x = 𝓕 (modulate φ τ ((lam : ℂ) • f)) x := by
    rw [map_smul, FourierTransform.fourier_smul, smul_apply, smul_eq_mul]
  rw [hleft, hdecomp, phaseTranspose, map_sum, map_sum, FourierTransform.fourier_sum,
    FourierTransform.fourier_sum, sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fourier_modulate_lineDeriv hφ, map_smul, FourierTransform.fourier_smul, smul_apply,
    smul_eq_mul]

private lemma norm_fourier_modulate_le {φ : V → ℝ} (hφ : φ.HasTemperateGrowth) :
    ∃ (m : ℕ × ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (τ : ℝ) (x : V) (f : 𝓢(V, ℂ)),
      ‖𝓕 (modulate φ τ f) x‖ ≤ C * schwartzNorm m f := by
  obtain ⟨k, C, hC, h⟩ := SchwartzMap.norm_toLp_le_seminorm ℝ ℂ (E := V) 1
  refine ⟨(k, 0), C, hC, fun τ x f => ?_⟩
  refine (SchwartzMap.norm_fourier_apply_le_toLp_one _ _).trans ?_
  refine Eq.trans_le ?_ (h f)
  rw [SchwartzMap.norm_toLp_one, SchwartzMap.norm_toLp_one]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only [modulate_apply hφ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Uniform nonstationary phase: every power of the frequency `lam i` is gained, uniformly over the
family of phases, at the cost of one fixed Schwartz norm of the amplitude. -/
private lemma pow_mul_fourier_modulate_le {J ι : Type*} [Fintype J] (b : J → V) {φ : V → ℝ}
    (hφ : φ.HasTemperateGrowth) (S : Set V) (x : ι → V) (τ lam : ι → ℝ) (g : ι → J → V → ℂ)
    (hg : ∀ i j, (g i j).HasTemperateGrowth)
    (hgb : ∀ j, UniformlyBounded fun i f => SchwartzMap.smulLeftCLM ℂ (g i j) f)
    (hid : ∀ i, ∀ k ∈ S, ∑ j,
      ((τ i * fderiv ℝ φ k (b j) - 2 * Real.pi * inner ℝ (x i) (b j) : ℝ) : ℂ) * g i j k = lam i)
    (N : ℕ) :
    ∃ (m : ℕ × ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i (f : 𝓢(V, ℂ)), tsupport f ⊆ S →
      |lam i| ^ N * ‖𝓕 (modulate φ (τ i) f) (x i)‖ ≤ C * schwartzNorm m f := by
  have htrans : UniformlyBounded fun i f => phaseTranspose b (g i) f :=
    UniformlyBounded.sum fun j =>
      (UniformlyBounded.of_clm (Complex.I • LineDeriv.lineDerivOpCLM ℝ 𝓢(V, ℂ) (b j))).comp (hgb j)
  induction N with
  | zero =>
    obtain ⟨m, C, hC, h⟩ := norm_fourier_modulate_le hφ
    exact ⟨m, C, hC, fun i f _ => by simpa using h (τ i) (x i) f⟩
  | succ N ih =>
    obtain ⟨m, C, hC, h⟩ := ih
    obtain ⟨m', C', hC', h'⟩ := htrans m
    refine ⟨m', C * C', mul_nonneg hC hC', fun i f hf => ?_⟩
    have hstep := mul_fourier_modulate_eq b hφ (τ i) (lam i) (x i) (hg i) f
      fun k hk => hid i k (hf hk)
    have hnorm : |lam i| * ‖𝓕 (modulate φ (τ i) f) (x i)‖ =
        ‖𝓕 (modulate φ (τ i) (phaseTranspose b (g i) f)) (x i)‖ := by
      rw [← hstep, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [pow_succ, mul_assoc, hnorm]
    refine (h i _ ((tsupport_phaseTranspose_subset b (g i) f).trans hf)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h' i f) hC

/-- Multiplication by the momentum function dual to one derivative on the Fourier side. -/
private noncomputable def momentumMul (v : V) (f : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun k => -(2 * Real.pi * Complex.I) * ((inner ℝ k v : ℝ) : ℂ)) f

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma hasTemperateGrowth_momentum :
    (fun p : V × V =>
      -(2 * Real.pi * Complex.I) * ((inner ℝ p.2 p.1 : ℝ) : ℂ)).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const _).mul (Complex.hasTemperateGrowth_ofReal.comp
    ((innerSL ℝ).bilinear_hasTemperateGrowth (ContinuousLinearMap.snd ℝ V V).hasTemperateGrowth
      (ContinuousLinearMap.fst ℝ V V).hasTemperateGrowth))

private lemma lineDeriv_fourier_modulate {φ : V → ℝ} (hφ : φ.HasTemperateGrowth) (τ : ℝ) (v : V)
    (f : 𝓢(V, ℂ)) :
    ∂_{v} (𝓕 (modulate φ τ f)) = 𝓕 (modulate φ τ (momentumMul v f)) := by
  have hinner : (inner ℝ · v : V → ℝ).HasTemperateGrowth := by fun_prop
  have hmom : (fun k => -(2 * Real.pi * Complex.I) *
      ((inner ℝ k v : ℝ) : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).mul (Complex.hasTemperateGrowth_ofReal.comp hinner)
  rw [SchwartzMap.lineDerivOp_fourier_eq]
  congr 1
  ext k
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hinner, modulate_apply hφ,
    momentumMul, SchwartzMap.smulLeftCLM_apply_apply hmom, smul_eq_mul, Complex.real_smul]
  ring

private lemma iteratedLineDeriv_fourier_modulate {φ : V → ℝ} (hφ : φ.HasTemperateGrowth)
    (n : ℕ) (m : ℕ × ℕ) :
    ∃ (m' : ℕ × ℕ) (C : ℝ), 0 ≤ C ∧ ∀ v : Fin n → V, (∀ j, ‖v j‖ ≤ 1) → ∀ f : 𝓢(V, ℂ),
      ∃ f' : 𝓢(V, ℂ), tsupport f' ⊆ tsupport f ∧ schwartzNorm m f' ≤ C * schwartzNorm m' f ∧
        ∀ τ, ∂^{v} (𝓕 (modulate φ τ f)) = 𝓕 (modulate φ τ f') := by
  induction n with
  | zero => exact ⟨m, 1, zero_le_one, fun v _ f => ⟨f, subset_rfl, by rw [one_mul], fun τ => rfl⟩⟩
  | succ n ih =>
    obtain ⟨m₁, C₁, hC₁, h₁⟩ := ih
    obtain ⟨m₂, C₂, hC₂, h₂⟩ := (uniformlyBounded_slice (D := V) (D' := V)
      (ι := {v : V // ‖v‖ ≤ 1}) hasTemperateGrowth_momentum (fun v => v.1) (fun v => v.2)).2 m₁
    refine ⟨m₂, C₁ * C₂, mul_nonneg hC₁ hC₂, fun v hv f => ?_⟩
    obtain ⟨f', hsupp, hnorm, heq⟩ :=
      h₁ (Fin.init v) (fun j => hv _) (momentumMul (v (Fin.last n)) f)
    refine ⟨f', hsupp.trans ((SchwartzMap.tsupport_smulLeftCLM_subset _ _).trans
      Set.inter_subset_left), hnorm.trans ?_, fun τ => ?_⟩
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h₂ ⟨v (Fin.last n), hv _⟩ f) hC₁
    · rw [LineDeriv.iteratedLineDerivOp_succ_right, lineDeriv_fourier_modulate hφ, heq τ]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma norm_multilinear_le_of_unit [NormedSpace ℝ V] {n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : Fin n → V, (∀ j, ‖v j‖ ≤ 1) → ‖T v‖ ≤ C) : ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hC fun v => ?_
  by_cases hv : ∃ j, v j = 0
  · obtain ⟨j, hj⟩ := hv
    rw [T.map_coord_zero j hj, norm_zero]
    positivity
  · push Not at hv
    have hscale : T v = (∏ j, ‖v j‖) • T fun j => ‖v j‖⁻¹ • v j := by
      rw [← T.map_smul_univ]
      congr 1
      ext j
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hv j)), one_smul]
    rw [hscale, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right (h _ fun j => ?_) (by positivity)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv j))]

/-- Pointwise decay of the Fourier transform upgrades to all derivatives up to a given order. -/
private lemma pow_mul_iteratedFDeriv_fourier_modulate_le {ι : Type*} {φ : V → ℝ}
    (hφ : φ.HasTemperateGrowth) (S : Set V) (x : ι → V) (τ lam : ι → ℝ) (N : ℕ)
    (hdecay : ∃ (m : ℕ × ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i (f : 𝓢(V, ℂ)), tsupport f ⊆ S →
      |lam i| ^ N * ‖𝓕 (modulate φ (τ i) f) (x i)‖ ≤ C * schwartzNorm m f) (n₀ : ℕ) :
    ∃ (m : ℕ × ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n ≤ n₀, ∀ i (f : 𝓢(V, ℂ)), tsupport f ⊆ S →
      |lam i| ^ N * ‖iteratedFDeriv ℝ n (𝓕 (modulate φ (τ i) f) : 𝓢(V, ℂ)) (x i)‖ ≤
        C * schwartzNorm m f := by
  obtain ⟨m₁, C₁, hC₁, h₁⟩ := hdecay
  choose m₂ C₂ hC₂ h₂ using fun n => iteratedLineDeriv_fourier_modulate hφ n m₁
  refine ⟨(Finset.range (n₀ + 1)).sup m₂, C₁ * ∑ n ∈ Finset.range (n₀ + 1), C₂ n,
    mul_nonneg hC₁ (Finset.sum_nonneg fun n _ => hC₂ n), fun n hn i f hf => ?_⟩
  have hmem : n ∈ Finset.range (n₀ + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hn)
  have hR : C₁ * (C₂ n * schwartzNorm (m₂ n) f) ≤ C₁ * (∑ n ∈ Finset.range (n₀ + 1), C₂ n) *
      schwartzNorm ((Finset.range (n₀ + 1)).sup m₂) f := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul
      (Finset.single_le_sum (fun n _ => hC₂ n) hmem) (schwartzNorm_mono (Finset.le_sup hmem) f)
      (schwartzNorm_nonneg _ _) (Finset.sum_nonneg fun n _ => hC₂ n)) hC₁
  refine le_trans ?_ hR
  have hsmul : |lam i| ^ N * ‖iteratedFDeriv ℝ n (𝓕 (modulate φ (τ i) f) : 𝓢(V, ℂ)) (x i)‖ =
      ‖(|lam i| ^ N) • iteratedFDeriv ℝ n (𝓕 (modulate φ (τ i) f) : 𝓢(V, ℂ)) (x i)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hsmul]
  refine norm_multilinear_le_of_unit _
    (mul_nonneg hC₁ (mul_nonneg (hC₂ n) (schwartzNorm_nonneg _ _))) fun v hv => ?_
  obtain ⟨f', hsupp, hnorm, heq⟩ := h₂ n v hv f
  rw [smul_apply, ← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, heq, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact (h₁ i f' (hsupp.trans hf)).trans (mul_le_mul_of_nonneg_left hnorm hC₁)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Schwartz norms of `β G` only see weighted derivatives of `G` on the support of `β`. -/
private lemma schwartzNorm_cutoff_le [NormedSpace ℝ V] {β : V → ℂ} (hβ : β.HasTemperateGrowth)
    (m : ℕ × ℕ) :
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (G : 𝓢(V, ℂ)) (R : ℝ), 0 ≤ R →
      (∀ x ∈ tsupport β, ∀ n ≤ m.2, (1 + ‖x‖) ^ K * ‖iteratedFDeriv ℝ n G x‖ ≤ R) →
      schwartzNorm m (SchwartzMap.smulLeftCLM ℂ β G) ≤ C * R := by
  obtain ⟨l, C, hC, hβl⟩ := hβ.norm_iteratedFDeriv_le_uniform m.2
  refine ⟨m.1 + l, 2 ^ m.2 * C, by positivity, fun G R hR hG => ?_⟩
  refine Seminorm.finset_sup_apply_le (by positivity) fun p hp => ?_
  obtain ⟨hp₁, hp₂⟩ := Prod.mk_le_mk.1 (Finset.mem_Iic.1 hp)
  refine SchwartzMap.seminorm_le_bound ℝ _ _ _ (by positivity) fun x => ?_
  have hcoe : ⇑(SchwartzMap.smulLeftCLM ℂ β G) = fun y => β y * G y := by
    rw [SchwartzMap.smulLeftCLM_apply hβ]
    rfl
  by_cases hx : x ∈ tsupport β
  · rw [hcoe]
    have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hβ.1 (G.smooth ⊤) x (n := p.2)
      (mod_cast le_top)
    have hxk : ‖x‖ ^ p.1 ≤ (1 + ‖x‖) ^ m.1 :=
      (pow_le_pow_left₀ (norm_nonneg x) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg x]) hp₁)
    refine (mul_le_mul hxk hleib (norm_nonneg _) (by positivity)).trans ?_
    have hterm : ∀ j ∈ Finset.range (p.2 + 1), (1 + ‖x‖) ^ m.1 * ((p.2.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j β x‖ * ‖iteratedFDeriv ℝ (p.2 - j) G x‖) ≤
          (p.2.choose j : ℝ) * (C * R) := fun j hj => by
      have hj' : j ≤ p.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      calc (1 + ‖x‖) ^ m.1 * ((p.2.choose j : ℝ) *
            ‖iteratedFDeriv ℝ j β x‖ * ‖iteratedFDeriv ℝ (p.2 - j) G x‖)
          ≤ (1 + ‖x‖) ^ m.1 * ((p.2.choose j : ℝ) * (C * (1 + ‖x‖) ^ l) *
            ‖iteratedFDeriv ℝ (p.2 - j) G x‖) := by
            gcongr
            exact hβl j (hj'.trans hp₂) x
        _ = (p.2.choose j : ℝ) * (C * ((1 + ‖x‖) ^ (m.1 + l) *
            ‖iteratedFDeriv ℝ (p.2 - j) G x‖)) := by
            rw [pow_add]
            ring
        _ ≤ (p.2.choose j : ℝ) * (C * R) := by
            gcongr
            exact hG x hx _ ((Nat.sub_le _ _).trans hp₂)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    rw [mul_assoc]
    gcongr
    exact one_le_two
  · have hzero : iteratedFDeriv ℝ p.2 (SchwartzMap.smulLeftCLM ℂ β G) x = 0 := by
      by_contra hne
      exact hx (((SchwartzMap.tsupport_smulLeftCLM_subset β G).trans Set.inter_subset_right)
        (support_iteratedFDeriv_subset p.2 hne))
    rw [hzero, norm_zero, mul_zero]
    positivity

/-- Decay of a cut-off Fourier transform along a family of phases without stationary points on the
support of the cutoff: `τ⁻²` in every Schwartz norm, uniformly over amplitudes supported in `S`. -/
private lemma schwartzNorm_cutoff_fourier_modulate_le {J : Type*} [Fintype J] {b : J → V}
    (hb : ∀ j, ‖b j‖ ≤ 1) {φ : V → ℝ} (hφ : φ.HasTemperateGrowth)
    (hgrad : ∀ k j, |fderiv ℝ φ k (b j)| ≤ 1) (S : Set V) {β : V → ℂ} (hβ : β.HasTemperateGrowth)
    {ε : ℝ} (hε : 0 < ε)
    (hlow : ∀ τ : ℝ, 1 ≤ |τ| → ∀ x ∈ tsupport β, ∀ k ∈ S, ε * (‖x‖ + |τ|) ^ 2 ≤
      ∑ j, (τ * fderiv ℝ φ k (b j) - 2 * Real.pi * inner ℝ x (b j)) ^ 2) (m : ℕ × ℕ) :
    ∃ (m' : ℕ × ℕ) (C : ℝ), 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ |τ| → ∀ f : 𝓢(V, ℂ), tsupport f ⊆ S →
      schwartzNorm m (SchwartzMap.smulLeftCLM ℂ β (𝓕 (modulate φ τ f))) ≤
        C * schwartzNorm m' f / (1 + |τ|) ^ 2 := by
  let ι := {p : V × ℝ // 1 ≤ |p.2| ∧ p.1 ∈ tsupport β}
  let lam : ι → ℝ := fun i => ‖i.1.1‖ + |i.1.2|
  have hlam : ∀ i, 1 ≤ lam i := fun i => i.2.1.trans (le_add_of_nonneg_left (norm_nonneg _))
  have hlam0 : ∀ i, 0 < lam i := fun i => one_pos.trans_le (hlam i)
  -- the normalized phase gradient, as a function of the normalized parameters and the momentum
  let grad : J → (V × ℝ) × V → ℝ := fun j p =>
    p.1.2 * fderiv ℝ φ p.2 (b j) - 2 * Real.pi * inner ℝ p.1.1 (b j)
  have hgradT : ∀ j, (grad j).HasTemperateGrowth := fun j => by
    have hparam : (fun p : (V × ℝ) × V => p.1.2).HasTemperateGrowth :=
      ((ContinuousLinearMap.snd ℝ V ℝ).comp
        (ContinuousLinearMap.fst ℝ (V × ℝ) V)).hasTemperateGrowth
    have hder : (fun p : (V × ℝ) × V => fderiv ℝ φ p.2 (b j)).HasTemperateGrowth :=
      (hasTemperateGrowth_fderiv_apply hφ (b j)).comp
        (ContinuousLinearMap.snd ℝ (V × ℝ) V).hasTemperateGrowth
    have hinner : (fun p : (V × ℝ) × V => inner ℝ p.1.1 (b j)).HasTemperateGrowth :=
      (Function.hasTemperateGrowth_inner_left (b j)).comp
        ((ContinuousLinearMap.fst ℝ V ℝ).comp
          (ContinuousLinearMap.fst ℝ (V × ℝ) V)).hasTemperateGrowth
    exact (hparam.mul hder).sub ((Function.HasTemperateGrowth.const _).mul hinner)
  have hεR : ε < ε + Fintype.card J * (1 + 2 * Real.pi) ^ 2 + 1 := by
    linarith [show 0 ≤ Fintype.card J * (1 + 2 * Real.pi) ^ 2 by positivity]
  obtain ⟨ψ, hψ, hψ1⟩ := exists_temperate_inv hε hεR
  let F : J → (V × ℝ) × V → ℂ := fun j p => ((ψ (∑ l, grad l p ^ 2) * grad j p : ℝ) : ℂ)
  have hF : ∀ j, (F j).HasTemperateGrowth := fun j =>
    Complex.hasTemperateGrowth_ofReal.comp
      ((hψ.comp (Function.HasTemperateGrowth.sum fun l _ => (hgradT l).pow 2)).mul (hgradT j))
  let y : ι → V × ℝ := fun i => ((lam i)⁻¹ • i.1.1, (lam i)⁻¹ * i.1.2)
  have hy : ∀ i, ‖y i‖ ≤ 1 := fun i => by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg (hlam0 i).le, inv_mul_le_iff₀ (hlam0 i), mul_one]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [norm_mul, norm_inv, Real.norm_of_nonneg (hlam0 i).le, inv_mul_le_iff₀ (hlam0 i), mul_one]
      exact le_add_of_nonneg_left (norm_nonneg _)
  have hscale : ∀ i k j, i.1.2 * fderiv ℝ φ k (b j) - 2 * Real.pi * inner ℝ i.1.1 (b j) =
      lam i * grad j (y i, k) := fun i k j => by
    have hne := (hlam0 i).ne'
    simp only [grad, y, real_inner_smul_left]
    field_simp
  have hupper : ∀ i k, ∑ l, grad l (y i, k) ^ 2 ≤ Fintype.card J * (1 + 2 * Real.pi) ^ 2 :=
    fun i k => by
      rw [← nsmul_eq_mul, ← Finset.card_univ]
      refine Finset.sum_le_card_nsmul _ _ _ fun l _ => ?_
      refine sq_le_sq' ?_ ?_
      all_goals
        have h₁ : |(y i).2 * fderiv ℝ φ k (b l)| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_mul ((norm_snd_le (y i)).trans (hy i)) (hgrad k l) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul 1)
        have h₂ : |inner ℝ (y i).1 (b l)| ≤ 1 := (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul ((norm_fst_le (y i)).trans (hy i)) (hb l) (norm_nonneg _)
            zero_le_one).trans_eq (one_mul 1))
        have h₃ : |2 * Real.pi * inner ℝ (y i).1 (b l)| ≤ 2 * Real.pi := by
          rw [abs_mul, abs_of_pos Real.two_pi_pos]
          exact mul_le_of_le_one_right Real.two_pi_pos.le h₂
        have h₄ := abs_le.1 h₁
        have h₅ := abs_le.1 h₃
        simp only [grad]
        linarith [h₄.1, h₄.2, h₅.1, h₅.2]
  have hid : ∀ i : ι, ∀ k ∈ S, ∑ j, ((i.1.2 * fderiv ℝ φ k (b j) -
      2 * Real.pi * inner ℝ i.1.1 (b j) : ℝ) : ℂ) * F j (y i, k) = lam i := fun i k hk => by
    have hsum : lam i ^ 2 * ∑ l, grad l (y i, k) ^ 2 = ∑ j, (i.1.2 * fderiv ℝ φ k (b j) -
        2 * Real.pi * inner ℝ i.1.1 (b j)) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [hscale, mul_pow]
    have hlower : ε ≤ ∑ l, grad l (y i, k) ^ 2 := by
      have h := hlow i.1.2 i.2.1 i.1.1 i.2.2 k hk
      rw [← hsum, mul_comm ε] at h
      exact le_of_mul_le_mul_left h (pow_pos (hlam0 i) 2)
    have hone := hψ1 _ hlower (by linarith [hupper i k])
    refine Eq.trans (b := ((∑ j, (i.1.2 * fderiv ℝ φ k (b j) -
      2 * Real.pi * inner ℝ i.1.1 (b j)) * (ψ (∑ l, grad l (y i, k) ^ 2) * grad j (y i, k)) :
        ℝ) : ℂ)) ?_ (congrArg _ ?_)
    · rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ => (Complex.ofReal_mul _ _).symm
    calc ∑ j, (i.1.2 * fderiv ℝ φ k (b j) - 2 * Real.pi * inner ℝ i.1.1 (b j)) *
          (ψ (∑ l, grad l (y i, k) ^ 2) * grad j (y i, k))
        = lam i * ((∑ l, grad l (y i, k) ^ 2) * ψ (∑ l, grad l (y i, k) ^ 2)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [hscale]; ring
      _ = lam i := by rw [hone, mul_one]
  obtain ⟨K, C₀, hC₀, hcut⟩ := schwartzNorm_cutoff_le hβ m
  obtain ⟨m', C, hC, hdecay⟩ := pow_mul_iteratedFDeriv_fourier_modulate_le hφ S
    (fun i : ι => i.1.1) (fun i => i.1.2) lam (K + 2)
    (pow_mul_fourier_modulate_le b hφ S (fun i : ι => i.1.1) (fun i => i.1.2) lam
      (fun i j k => F j (y i, k)) (fun i j => (uniformlyBounded_slice (hF j) y hy).1 i)
      (fun j => (uniformlyBounded_slice (hF j) y hy).2) hid (K + 2)) m.2
  refine ⟨m', C₀ * (4 * C), by positivity, fun τ hτ f hf => ?_⟩
  have hnn := schwartzNorm_nonneg m' f
  refine (hcut _ (4 * C * schwartzNorm m' f / (1 + |τ|) ^ 2) (by positivity)
    fun x hx n hn => ?_).trans_eq (by ring)
  have h := hdecay n hn ⟨(x, τ), hτ, hx⟩ f hf
  have hl : |lam ⟨(x, τ), hτ, hx⟩| = ‖x‖ + |τ| := abs_of_pos (hlam0 _)
  rw [hl, pow_add] at h
  rw [le_div_iff₀ (by positivity)]
  have hτ2 : (1 + |τ|) ^ 2 ≤ 4 * (‖x‖ + |τ|) ^ 2 := by
    have : 1 + |τ| ≤ 2 * (‖x‖ + |τ|) := by linarith [norm_nonneg x]
    calc (1 + |τ|) ^ 2 ≤ (2 * (‖x‖ + |τ|)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = 4 * (‖x‖ + |τ|) ^ 2 := by ring
  have hxK : (1 + ‖x‖) ^ K ≤ (‖x‖ + |τ|) ^ K :=
    pow_le_pow_left₀ (by positivity) (by linarith) K
  calc (1 + ‖x‖) ^ K * ‖iteratedFDeriv ℝ n (𝓕 (modulate φ τ f) : 𝓢(V, ℂ)) x‖ * (1 + |τ|) ^ 2
      ≤ (‖x‖ + |τ|) ^ K * ‖iteratedFDeriv ℝ n (𝓕 (modulate φ τ f) : 𝓢(V, ℂ)) x‖ *
        (4 * (‖x‖ + |τ|) ^ 2) := by gcongr
    _ = 4 * ((‖x‖ + |τ|) ^ K * (‖x‖ + |τ|) ^ 2 *
        ‖iteratedFDeriv ℝ n (𝓕 (modulate φ τ f) : 𝓢(V, ℂ)) x‖) := by ring
    _ ≤ 4 * (C * schwartzNorm m' f) := by gcongr
    _ = 4 * C * schwartzNorm m' f := by ring

end Nonstationary

section Geometry

/-- Disjoint compact velocity sets have a positive velocity gap. -/
private lemma exists_velocity_gap {m : ℝ} (hm : 0 < m) {K₁ K₂ : Set Vec2} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (hdisj : DisjointVelocities m K₁ K₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p₁ ∈ K₁, ∀ p₂ ∈ K₂,
      δ ≤ normSq2 (sub2 (smul2 (omega m p₁)⁻¹ p₁) (smul2 (omega m p₂)⁻¹ p₂)) := by
  have hω : ∀ p : Vec2, 0 < omega m p := fun p =>
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (by positivity)
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))
  have hωc : Continuous (omega m) := by
    unfold omega normSq2 dot2
    fun_prop
  have hgapc : Continuous fun p : Vec2 × Vec2 =>
      normSq2 (sub2 (smul2 (omega m p.1)⁻¹ p.1) (smul2 (omega m p.2)⁻¹ p.2)) := by
    have h₁ : Continuous fun p : Vec2 × Vec2 => (omega m p.1)⁻¹ :=
      (hωc.comp continuous_fst).inv₀ fun p => (hω _).ne'
    have h₂ : Continuous fun p : Vec2 × Vec2 => (omega m p.2)⁻¹ :=
      (hωc.comp continuous_snd).inv₀ fun p => (hω _).ne'
    unfold normSq2 dot2 sub2 smul2
    fun_prop
  rcases (K₁ ×ˢ K₂).eq_empty_or_nonempty with hempty | hne
  · exact ⟨1, one_pos, fun p₁ h₁ p₂ h₂ =>
      absurd (Set.mk_mem_prod h₁ h₂) (hempty ▸ Set.notMem_empty _)⟩
  obtain ⟨p, hp, hmin⟩ := (hK₁.prod hK₂).exists_isMinOn hne hgapc.continuousOn
  refine ⟨_, ?_, fun p₁ h₁ p₂ h₂ => hmin (Set.mk_mem_prod h₁ h₂)⟩
  have hvel := hdisj p.1 hp.1 p.2 hp.2
  simp only [normSq2, dot2, sub2]
  by_contra hle
  have hsq₁ := mul_self_nonneg ((smul2 (omega m p.1)⁻¹ p.1).1 - (smul2 (omega m p.2)⁻¹ p.2).1)
  have hsq₂ := mul_self_nonneg ((smul2 (omega m p.1)⁻¹ p.1).2 - (smul2 (omega m p.2)⁻¹ p.2).2)
  refine hvel (Prod.ext ?_ ?_)
  · exact sub_eq_zero.1 (mul_self_eq_zero.1 (by linarith))
  · exact sub_eq_zero.1 (mul_self_eq_zero.1 (by linarith))

private lemma sub_sq_le_two (a d : ℝ) : (a - d) ^ 2 ≤ 2 * a ^ 2 + 2 * d ^ 2 := by
  nlinarith [sq_nonneg (a + d)]

private lemma sub_sq_le_shifted (a b d e : ℝ) :
    (a - b) ^ 2 ≤ 2 * (-a - d - (-b - e)) ^ 2 + 4 * (d ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b + 2 * (d - e)), sq_nonneg (d + e)]

/-- Quantitative transversality: outside the spacelike cone of size `c`, the phase gradient
`(τ, -τ v₁, τ, -τ v₂) - u` is bounded below by `|u| + |τ|`. Here `c` only depends on the velocity
gap `δ`. -/
private lemma phase_gradient_lower_bound {δ c τ X : ℝ} (hδ : 0 < δ)
    (hc : 0 < c) (hcδ : 36 * c ≤ δ) (hτ : 1 ≤ |τ|)
    (u₀ u₁ u₂ u₃ u₄ u₅ v₁ v₂ w₁ w₂ : ℝ) (hv : v₁ ^ 2 + v₂ ^ 2 ≤ 1) (hw : w₁ ^ 2 + w₂ ^ 2 ≤ 1)
    (hgap : δ ≤ (v₁ - w₁) ^ 2 + (v₂ - w₂) ^ 2) 
    (hXu : X ^ 2 ≤ u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₄ ^ 2 + u₅ ^ 2)
    (hcone : (u₁ - u₄) ^ 2 + (u₂ - u₅) ^ 2 - (u₀ - u₃) ^ 2 ≤
      c * (1 + (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₄ ^ 2 + u₅ ^ 2))) :
    δ / 1000 * (X + |τ|) ^ 2 ≤ (τ - u₀) ^ 2 + (-(τ * v₁) - u₁) ^ 2 + (-(τ * v₂) - u₂) ^ 2 +
      (τ - u₃) ^ 2 + (-(τ * w₁) - u₄) ^ 2 + (-(τ * w₂) - u₅) ^ 2 := by
  have hτ2 : 1 ≤ τ ^ 2 := by nlinarith [sq_abs τ]
  have hδ4 : δ ≤ 4 := by nlinarith [sq_nonneg (v₁ + w₁), sq_nonneg (v₂ + w₂)]
  have hgapτ : δ * τ ^ 2 ≤ (τ * v₁ - τ * w₁) ^ 2 + (τ * v₂ - τ * w₂) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hgap (sq_nonneg τ)]
  have hvτ : (τ * v₁) ^ 2 + (τ * v₂) ^ 2 ≤ τ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg τ)]
  have hwτ : (τ * w₁) ^ 2 + (τ * w₂) ^ 2 ≤ τ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg τ)]
  have hXτ : (X + |τ|) ^ 2 ≤ 2 * X ^ 2 + 2 * τ ^ 2 := by
    nlinarith [sq_nonneg (X - |τ|), sq_abs τ]
  generalize τ * v₁ = a₁ at *
  generalize τ * v₂ = a₂ at *
  generalize τ * w₁ = b₁ at *
  generalize τ * w₂ = b₂ at *
  obtain ⟨d₀, rfl⟩ : ∃ d, u₀ = τ - d := ⟨τ - u₀, by ring⟩
  obtain ⟨d₁, rfl⟩ : ∃ d, u₁ = -a₁ - d := ⟨-a₁ - u₁, by ring⟩
  obtain ⟨d₂, rfl⟩ : ∃ d, u₂ = -a₂ - d := ⟨-a₂ - u₂, by ring⟩
  obtain ⟨d₃, rfl⟩ : ∃ d, u₃ = τ - d := ⟨τ - u₃, by ring⟩
  obtain ⟨d₄, rfl⟩ : ∃ d, u₄ = -b₁ - d := ⟨-b₁ - u₄, by ring⟩
  obtain ⟨d₅, rfl⟩ : ∃ d, u₅ = -b₂ - d := ⟨-b₂ - u₅, by ring⟩
  set dd := d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 + d₄ ^ 2 + d₅ ^ 2 with hdd
  set uu := (τ - d₀) ^ 2 + (-a₁ - d₁) ^ 2 + (-a₂ - d₂) ^ 2 + (τ - d₃) ^ 2 + (-b₁ - d₄) ^ 2 +
    (-b₂ - d₅) ^ 2 with huu
  have hdd0 : 0 ≤ dd := by positivity
  have huu_le : uu ≤ 8 * τ ^ 2 + 2 * dd := by
    rw [huu, hdd]
    linarith [sub_sq_le_two τ d₀, sub_sq_le_two (-a₁) d₁, sub_sq_le_two (-a₂) d₂,
      sub_sq_le_two τ d₃, sub_sq_le_two (-b₁) d₄, sub_sq_le_two (-b₂) d₅, neg_sq a₁, neg_sq a₂,
      neg_sq b₁, neg_sq b₂]
  have hspace₁ := sub_sq_le_shifted a₁ b₁ d₁ d₄
  have hspace₂ := sub_sq_le_shifted a₂ b₂ d₂ d₅
  have htime : (τ - d₀ - (τ - d₃)) ^ 2 ≤ 2 * (d₀ ^ 2 + d₃ ^ 2) := by
    rw [sub_sub_sub_cancel_left]
    linarith [sub_sq_le_two d₃ d₀]
  have hmain : δ * τ ^ 2 ≤ 2 * (c * (1 + uu)) + 4 * dd := by
    rw [hdd]
    linarith
  have hcuu : c * (1 + uu) ≤ c * (9 * τ ^ 2 + 2 * dd) := by
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    linarith
  have hcτ : c * (18 * τ ^ 2) ≤ δ / 2 * τ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hcδ (sq_nonneg τ)]
  have hc1 : c ≤ 1 / 9 := by linarith
  have hcdd : c * dd ≤ 1 / 9 * dd := mul_le_mul_of_nonneg_right hc1 hdd0
  have hτdd : δ * τ ^ 2 ≤ 10 * dd := by linarith
  have hδdd : δ * dd ≤ 4 * dd := mul_le_mul_of_nonneg_right hδ4 hdd0
  have hfinal : δ * (X + |τ|) ^ 2 ≤ 1000 * dd := by
    have h1 : (X + |τ|) ^ 2 ≤ 18 * τ ^ 2 + 4 * dd := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
    linarith
  have hgoal : (τ - (τ - d₀)) ^ 2 + (-a₁ - (-a₁ - d₁)) ^ 2 + (-a₂ - (-a₂ - d₂)) ^ 2 +
      (τ - (τ - d₃)) ^ 2 + (-b₁ - (-b₁ - d₄)) ^ 2 + (-b₂ - (-b₂ - d₅)) ^ 2 = dd := by
    rw [hdd]
    ring
  rw [hgoal]
  linarith

end Geometry

section Coordinates

/-- Six-dimensional Euclidean momentum space, with coordinates `(e₁, p₁, e₂, p₂)`. -/
private abbrev Mom := EuclideanSpace ℝ (Fin 6)

/-- The coordinate isomorphism from Euclidean momentum space to `Vec3 × Vec3`. -/
private noncomputable def momEquiv : Mom ≃L[ℝ] (Vec3 × Vec3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun k => ((k 0, k 1, k 2), (k 3, k 4, k 5))
      invFun := fun p => !₂[p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2]
      map_add' := fun k l => rfl
      map_smul' := fun c k => rfl
      left_inv := fun k => by ext j; fin_cases j <;> rfl
      right_inv := fun p => rfl }

private lemma momEquiv_apply (k : Mom) : momEquiv k = ((k 0, k 1, k 2), (k 3, k 4, k 5)) := rfl

/-- The Fourier variable matching the Minkowski phase of `minkowskiInvFT2` at `(x₁, x₂)`. -/
private noncomputable def minkowskiDual (x₁ x₂ : Vec3) : Mom :=
  (2 * Real.pi)⁻¹ • !₂[x₁.1, -x₁.2.1, -x₁.2.2, x₂.1, -x₂.2.1, -x₂.2.2]

/-- `minkowskiInvFT2` is, up to a constant and a linear change of variables, the Fourier
transform on Euclidean momentum space. -/
private lemma exists_minkowskiInvFT2_eq :
    ∃ c : ℂ, ∀ (H : 𝓢(Vec3 × Vec3, ℂ)) (x₁ x₂ : Vec3), minkowskiInvFT2 H x₁ x₂ =
      c * 𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ momEquiv H) (minkowskiDual x₁ x₂) := by
  have hplane : (volume : Measure Vec2).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  have hspace : (volume : Measure Vec3).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure Vec2)).IsAddHaarMeasure
  have hpair : (volume : Measure (Vec3 × Vec3)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (G := Vec3) (H := Vec3) volume volume
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (volume : Measure (Vec3 × Vec3)) =
      c • (volume : Measure Mom).map momEquiv :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨((2 * Real.pi : ℂ) ^ 6)⁻¹ * (c : ℝ), fun H x₁ x₂ => ?_⟩
  have hmap : ∀ F : Vec3 × Vec3 → ℂ, ∫ k, F k = (c : ℝ) * ∫ k : Mom, F (momEquiv k) := fun F => by
    have hint : ∫ k, F k ∂(volume : Measure Mom).map momEquiv = ∫ k : Mom, F (momEquiv k) :=
      momEquiv.toHomeomorph.measurableEmbedding.integral_map F
    rw [hc, integral_smul_nnreal_measure, hint, NNReal.smul_def, Complex.real_smul]
  rw [minkowskiInvFT2, hmap, mul_assoc, SchwartzMap.fourier_coe, Real.fourier_eq']
  congr 2
  refine integral_congr_ae (.of_forall fun k => ?_)
  have hphase : ((-(momEquiv k).1.1 * x₁.1 + dot2 (momEquiv k).1.2 x₁.2 -
      (momEquiv k).2.1 * x₂.1 + dot2 (momEquiv k).2.2 x₂.2 : ℝ)) =
      -2 * Real.pi * inner ℝ k (minkowskiDual x₁ x₂) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    simp only [momEquiv_apply, minkowskiDual, dot2, inner_smul_right, PiLp.inner_apply,
      Fin.sum_univ_six]
    simp
    field_simp
    ring
  simp only [hphase, smul_eq_mul, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply]
  rw [mul_comm Complex.I]

end Coordinates

section TwoParticlePhase

/-- The two-particle phase `(e₁ - ω(p₁)) + (e₂ - ω(p₂))` on Euclidean momentum space. -/
private noncomputable def pairPhase (m : ℝ) (k : Mom) : ℝ :=
  k 0 - omega m (k 1, k 2) + (k 3 - omega m (k 4, k 5))

private lemma omega_pos {m : ℝ} (hm : 0 < m) (p : Vec2) : 0 < omega m p :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (by positivity)
    (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))

private lemma omega_sq (m : ℝ) (p : Vec2) : omega m p ^ 2 = m ^ 2 + (p.1 ^ 2 + p.2 ^ 2) := by
  have hnn : 0 ≤ m ^ 2 + normSq2 p :=
    add_nonneg (sq_nonneg _) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  rw [omega, Real.sq_sqrt hnn, normSq2, dot2]
  ring

private lemma hasTemperateGrowth_coord (i : Fin 6) : (fun k : Mom => k i).HasTemperateGrowth :=
  (EuclideanSpace.proj i : Mom →L[ℝ] ℝ).hasTemperateGrowth

private lemma hasTemperateGrowth_omega {m : ℝ} (hm : 0 < m) (i j : Fin 6) :
    (fun k : Mom => omega m (k i, k j)).HasTemperateGrowth := by
  let L : Mom →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∘L
      ContinuousLinearMap.pi ![m⁻¹ • EuclideanSpace.proj i, m⁻¹ • EuclideanSpace.proj j]
  have hL : ∀ k, ‖L k‖ ^ 2 = (m⁻¹ * k i) ^ 2 + (m⁻¹ * k j) ^ 2 := fun k => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [L, mul_pow]
  have hform : (fun k : Mom => omega m (k i, k j)) =
      fun k => m * (1 + ‖L k‖ ^ 2) ^ (1 / 2 : ℝ) := by
    ext k
    rw [hL, ← Real.sqrt_eq_rpow, omega, normSq2, dot2]
    nth_rw 2 [← Real.sqrt_sq hm.le]
    rw [← Real.sqrt_mul (sq_nonneg m)]
    congr 1
    field_simp
  rw [hform]
  exact (Function.HasTemperateGrowth.const m).mul
    ((Function.hasTemperateGrowth_one_add_norm_sq_rpow _ _).comp L.hasTemperateGrowth)

private lemma hasTemperateGrowth_pairPhase {m : ℝ} (hm : 0 < m) :
    (pairPhase m).HasTemperateGrowth :=
  ((hasTemperateGrowth_coord 0).sub (hasTemperateGrowth_omega hm 1 2)).add
    ((hasTemperateGrowth_coord 3).sub (hasTemperateGrowth_omega hm 4 5))

private lemma hasFDerivAt_omega {m : ℝ} (hm : 0 < m) (i j : Fin 6) (k : Mom) :
    HasFDerivAt (fun k : Mom => omega m (k i, k j))
      ((omega m (k i, k j))⁻¹ • (k i • (EuclideanSpace.proj i : Mom →L[ℝ] ℝ) +
        k j • (EuclideanSpace.proj j : Mom →L[ℝ] ℝ))) k := by
  have hi : HasFDerivAt (fun k : Mom => k i) (EuclideanSpace.proj i : Mom →L[ℝ] ℝ) k :=
    (EuclideanSpace.proj i : Mom →L[ℝ] ℝ).hasFDerivAt
  have hj : HasFDerivAt (fun k : Mom => k j) (EuclideanSpace.proj j : Mom →L[ℝ] ℝ) k :=
    (EuclideanSpace.proj j : Mom →L[ℝ] ℝ).hasFDerivAt
  have hne : m ^ 2 + (k i * k i + k j * k j) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (by positivity)
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).ne'
  have hsq : HasFDerivAt (fun k : Mom => m ^ 2 + (k i * k i + k j * k j)) _ k :=
    ((hi.mul hi).add (hj.mul hj)).const_add (m ^ 2)
  refine (hsq.sqrt hne).congr_fderiv ?_
  have hω : √(m ^ 2 + (k i * k i + k j * k j)) = omega m (k i, k j) := rfl
  have hω0 := (omega_pos hm (k i, k j)).ne'
  ext v
  simp only [hω, smul_apply, add_apply, smul_eq_mul]
  field_simp
  ring

/-- The momentum gradient of the two-particle phase: unit energies and minus the velocities. -/
private lemma fderiv_pairPhase_single {m : ℝ} (hm : 0 < m) (k : Mom) (j : Fin 6) :
    fderiv ℝ (pairPhase m) k (EuclideanSpace.single j 1) =
      ![1, -((omega m (k 1, k 2))⁻¹ * k 1), -((omega m (k 1, k 2))⁻¹ * k 2),
        1, -((omega m (k 4, k 5))⁻¹ * k 4), -((omega m (k 4, k 5))⁻¹ * k 5)] j := by
  have hcoord : ∀ i : Fin 6,
      HasFDerivAt (fun k : Mom => k i) (EuclideanSpace.proj i : Mom →L[ℝ] ℝ) k := fun i =>
    (EuclideanSpace.proj i : Mom →L[ℝ] ℝ).hasFDerivAt
  have hphase : HasFDerivAt (pairPhase m) _ k :=
    ((hcoord 0).sub (hasFDerivAt_omega hm 1 2 k)).add
      ((hcoord 3).sub (hasFDerivAt_omega hm 4 5 k))
  rw [hphase.fderiv]
  fin_cases j <;> simp

/-- Relativistic velocities have length at most one. -/
private lemma velocity_sq_le {m : ℝ} (hm : 0 < m) (p : Vec2) :
    ((omega m p)⁻¹ * p.1) ^ 2 + ((omega m p)⁻¹ * p.2) ^ 2 ≤ 1 := by
  have hω := omega_pos hm p
  have hsq := omega_sq m p
  rw [mul_pow, mul_pow, ← mul_add, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one, hsq]
  linarith [sq_nonneg m]

private lemma abs_fderiv_pairPhase_le {m : ℝ} (hm : 0 < m) (k : Mom) (j : Fin 6) :
    |fderiv ℝ (pairPhase m) k (EuclideanSpace.single j 1)| ≤ 1 := by
  have h₁ := velocity_sq_le hm (k 1, k 2)
  have h₂ := velocity_sq_le hm (k 4, k 5)
  have hcomp : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → |a| ≤ 1 ∧ |b| ≤ 1 := fun a b hab =>
    ⟨(sq_le_one_iff_abs_le_one a).1 (by linarith [sq_nonneg b]),
      (sq_le_one_iff_abs_le_one b).1 (by linarith [sq_nonneg a])⟩
  rw [fderiv_pairPhase_single hm]
  fin_cases j
  exacts [abs_one.le, (abs_neg _).trans_le (hcomp _ _ h₁).1, (abs_neg _).trans_le (hcomp _ _ h₁).2,
    abs_one.le, (abs_neg _).trans_le (hcomp _ _ h₂).1, (abs_neg _).trans_le (hcomp _ _ h₂).2]

end TwoParticlePhase

section SpacelikeCutoff

/-- The quadratic form deciding whether the two points dual to `x` are spacelike separated. -/
private noncomputable def spacelikeForm (x : Mom) : ℝ :=
  (x 1 - x 4) ^ 2 + (x 2 - x 5) ^ 2 - (x 0 - x 3) ^ 2

private lemma norm_sq_mom (x : Mom) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]
  simp only [Real.norm_eq_abs, sq_abs]

/-- A cutoff of temperate growth which equals `1` off the spacelike region and is supported in a
thin homogeneous neighbourhood of its complement. -/
private lemma exists_spacelike_cutoff {c : ℝ} (hc : 0 < c) :
    ∃ β : Mom → ℂ, β.HasTemperateGrowth ∧ (∀ x, spacelikeForm x ≤ 0 → β x = 1) ∧
      ∀ x ∈ tsupport β, spacelikeForm x ≤ c * (1 + ‖x‖ ^ 2) := by
  obtain ⟨χ, hχ, hχc, hχ1, hχ0⟩ := exists_plateau (show (-2 : ℝ) < 0 by norm_num) hc
  have hform : spacelikeForm.HasTemperateGrowth :=
    ((((hasTemperateGrowth_coord 1).sub (hasTemperateGrowth_coord 4)).pow 2).add
      (((hasTemperateGrowth_coord 2).sub (hasTemperateGrowth_coord 5)).pow 2)).sub
        (((hasTemperateGrowth_coord 0).sub (hasTemperateGrowth_coord 3)).pow 2)
  have hratio : (fun x : Mom => spacelikeForm x * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth :=
    hform.mul (Function.hasTemperateGrowth_one_add_norm_sq_rpow Mom (-1))
  have hpos : ∀ x : Mom, 0 < 1 + ‖x‖ ^ 2 := fun x => by positivity
  refine ⟨fun x => ((χ (spacelikeForm x * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) : ℝ) : ℂ),
    Complex.hasTemperateGrowth_ofReal.comp ((hχc.hasTemperateGrowth hχ).comp hratio),
    fun x hx => ?_, fun x hx => ?_⟩
  · have hlower : -2 * (1 + ‖x‖ ^ 2) ≤ spacelikeForm x := by
      rw [norm_sq_mom, spacelikeForm]
      nlinarith [sq_nonneg (x 0 + x 3), sq_nonneg (x 1 - x 4), sq_nonneg (x 2 - x 5),
        sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 4), sq_nonneg (x 5)]
    beta_reduce
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, hχ1 _ ((le_div_iff₀ (hpos x)).2 hlower)
      (div_nonpos_of_nonpos_of_nonneg hx (hpos x).le), Complex.ofReal_one]
  · have hclosed : IsClosed {x : Mom | spacelikeForm x ≤ c * (1 + ‖x‖ ^ 2)} :=
      isClosed_le hform.1.continuous (by fun_prop)
    refine closure_minimal (fun z hz => ?_) hclosed hx
    have hz' := (hχ0 _ (Complex.ofReal_ne_zero.1 hz)).2
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, zero_add, div_lt_iff₀ (hpos z)] at hz'
    exact hz'.le

/-- The momentum support condition of a two-particle test, on Euclidean momentum space. -/
private def pairSupport (K₁ K₂ : Set Vec2) : Set Mom :=
  {k | (k 1, k 2) ∈ K₁ ∧ (k 4, k 5) ∈ K₂}

private lemma isClosed_pairSupport {K₁ K₂ : Set Vec2} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    IsClosed (pairSupport K₁ K₂) :=
  (hK₁.isClosed.preimage (f := fun k : Mom => ((k 1, k 2) : Vec2)) (by fun_prop)).inter
    (hK₂.isClosed.preimage (f := fun k : Mom => ((k 4, k 5) : Vec2)) (by fun_prop))

/-- The spacelike cutoff and the nonstationary phase estimate combined: away from the spacelike
region, disjoint-velocity amplitudes decay like `τ⁻²` in every Schwartz norm. -/
private lemma exists_cutoff_with_decay {m : ℝ} (hm : 0 < m) {K₁ K₂ : Set Vec2}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : DisjointVelocities m K₁ K₂) :
    ∃ β : Mom → ℂ, β.HasTemperateGrowth ∧ (∀ x, spacelikeForm x ≤ 0 → β x = 1) ∧
      ∀ n : ℕ × ℕ, ∃ (n' : ℕ × ℕ) (C : ℝ), 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ |τ| → ∀ f : 𝓢(Mom, ℂ),
        tsupport f ⊆ pairSupport K₁ K₂ →
          schwartzNorm n (SchwartzMap.smulLeftCLM ℂ β (𝓕 (modulate (pairPhase m) τ f))) ≤
            C * schwartzNorm n' f / (1 + |τ|) ^ 2 := by
  obtain ⟨δ, hδ, hgap⟩ := exists_velocity_gap hm hK₁ hK₂ hdisj
  have hπ : 0 < (2 * Real.pi) ^ 2 := by positivity
  have hπ1 : 1 ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.two_le_pi])
  obtain ⟨β, hβ, hβ1, hβ0⟩ := exists_spacelike_cutoff
    (show 0 < δ / 36 / (2 * Real.pi) ^ 2 by positivity)
  refine ⟨β, hβ, hβ1, schwartzNorm_cutoff_fourier_modulate_le
    (b := fun j : Fin 6 => EuclideanSpace.single j (1 : ℝ)) (fun j => by simp)
    (hasTemperateGrowth_pairPhase hm) (abs_fderiv_pairPhase_le hm) (pairSupport K₁ K₂) hβ
    (show 0 < δ / 1000 by positivity) fun τ hτ x hx k hk => ?_⟩
  have hcone := hβ0 x hx
  have hv := velocity_sq_le hm (k 1, k 2)
  have hw := velocity_sq_le hm (k 4, k 5)
  have hvw := hgap _ hk.1 _ hk.2
  have hnorm := norm_sq_mom x
  simp only [normSq2, dot2, sub2, smul2, ← sq] at hvw
  have hmain := phase_gradient_lower_bound (c := δ / 36) (X := ‖x‖) hδ (by positivity)
    (by linarith) hτ (2 * Real.pi * x 0) (2 * Real.pi * x 1) (2 * Real.pi * x 2)
    (2 * Real.pi * x 3) (2 * Real.pi * x 4) (2 * Real.pi * x 5) _ _ _ _ hv hw hvw
    (by
      have := mul_le_mul_of_nonneg_right hπ1 (sq_nonneg ‖x‖)
      rw [one_mul] at this
      refine this.trans_eq ?_
      rw [hnorm]
      ring)
    (by
      have hscaled := mul_le_mul_of_nonneg_left hcone hπ.le
      have hcancel : (2 * Real.pi) ^ 2 * (δ / 36 / (2 * Real.pi) ^ 2 * (1 + ‖x‖ ^ 2)) =
          δ / 36 * (1 + ‖x‖ ^ 2) := by field_simp
      rw [hcancel] at hscaled
      have hlarge : δ / 36 * (1 + ‖x‖ ^ 2) ≤ δ / 36 * (1 + (2 * Real.pi) ^ 2 * ‖x‖ ^ 2) := by
        gcongr
        exact le_mul_of_one_le_left (sq_nonneg _) hπ1
      refine le_trans (le_of_eq ?_) ((hscaled.trans hlarge).trans_eq ?_)
      · rw [spacelikeForm]
        ring
      · rw [hnorm]
        ring)
  refine hmain.trans_eq ?_
  simp only [Fin.sum_univ_six, fderiv_pairPhase_single hm, EuclideanSpace.inner_single_right]
  simp

end SpacelikeCutoff

section Commutator

variable {S : FourCurrentSystem} {SL : SourceSlabLimit S.source} (SP : SpinPairFieldLimit S SL)

/-- The exchange commutator `H ↦ field2 H - field2 (H ∘ swap)` on Euclidean momentum space. -/
private noncomputable def commutatorCLM : 𝓢(Mom, ℂ) →L[ℂ] Lp ℂ 2 SP.ν :=
  (SP.field2 - SP.field2 ∘L SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.prodComm ℝ Vec3 Vec3)) ∘L
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ momEquiv.symm

/-- Locality: the commutator vanishes on amplitudes whose Fourier transform is supported in the
spacelike region. -/
private lemma commutatorCLM_eq_zero (H : 𝓢(Mom, ℂ)) (hH : ∀ x, 𝓕 H x ≠ 0 → 0 < spacelikeForm x) :
    commutatorCLM SP H = 0 := by
  obtain ⟨c, hc⟩ := exists_minkowskiInvFT2_eq
  have hback : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ momEquiv
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ momEquiv.symm H) = H := by
    ext k
    simp
  set M : 𝓢(Vec3 × Vec3, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ momEquiv.symm H
  have hlocal : SP.field2 M = SP.field2 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.prodComm ℝ Vec3 Vec3) M) := by
    refine SP.hfield2_local _ _ (fun k₁ k₂ => rfl) fun x₁ x₂ hne => ?_
    rw [hc, hback] at hne
    have hpos := hH _ (right_ne_zero_of_mul hne)
    have hform : spacelikeForm (minkowskiDual x₁ x₂) =
        ((2 * Real.pi)⁻¹) ^ 2 * (normSq2 (sub2 x₁.2 x₂.2) - (x₁.1 - x₂.1) ^ 2) := by
      simp only [spacelikeForm, minkowskiDual, normSq2, dot2, sub2]
      simp
      ring
    rw [hform] at hpos
    have hlt := (mul_pos_iff_of_pos_left (show 0 < ((2 * Real.pi)⁻¹) ^ 2 by positivity)).1 hpos
    rw [norm2, Real.lt_sqrt (abs_nonneg _), sq_abs]
    linarith
  exact sub_eq_zero.2 hlocal

/-- The commutator bound on Euclidean momentum space. -/
private lemma norm_commutatorCLM_modulate_le {K₁ K₂ : Set Vec2} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (hdisj : DisjointVelocities S.m K₁ K₂) :
    ∃ (n : ℕ × ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (τ : ℝ) (f : 𝓢(Mom, ℂ)), tsupport f ⊆ pairSupport K₁ K₂ →
      ‖commutatorCLM SP (modulate (pairPhase S.m) τ f)‖ ≤
        C * schwartzNorm n f / (1 + |τ|) ^ 2 := by
  have hφ := hasTemperateGrowth_pairPhase S.hm_pos
  obtain ⟨β, hβ, hβ1, hdecay⟩ := exists_cutoff_with_decay S.hm_pos hK₁ hK₂ hdisj
  -- large times: only the part cut off away from the spacelike region contributes
  obtain ⟨n₁, C₁, hC₁, h₁⟩ := exists_norm_clm_le
    ((commutatorCLM SP ∘L FourierTransform.fourierInvCLM ℂ 𝓢(Mom, ℂ)).restrictScalars ℝ)
  obtain ⟨n₂, C₂, hC₂, h₂⟩ := hdecay n₁
  -- bounded times: the phases are uniformly bounded multipliers
  obtain ⟨n₃, C₃, hC₃, h₃⟩ := exists_norm_clm_le ((commutatorCLM SP).restrictScalars ℝ)
  have hjoint : (fun p : ℝ × Mom =>
      Complex.exp (((p.1 * pairPhase S.m p.2 : ℝ) : ℂ) * Complex.I)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_exp_mul_I.comp
      ((ContinuousLinearMap.fst ℝ ℝ Mom).hasTemperateGrowth.mul
        (hφ.comp (ContinuousLinearMap.snd ℝ ℝ Mom).hasTemperateGrowth))
  obtain ⟨n₄, C₄, hC₄, h₄⟩ := (uniformlyBounded_slice (ι := {τ : ℝ // |τ| ≤ 1}) hjoint
    (fun τ => τ.1) fun τ => τ.2).2 n₃
  refine ⟨n₂ ⊔ n₄, C₁ * C₂ + 4 * (C₃ * C₄), by positivity, fun τ f hf => ?_⟩
  have hP₂ := schwartzNorm_mono (le_sup_left : n₂ ≤ n₂ ⊔ n₄) f
  have hP₄ := schwartzNorm_mono (le_sup_right : n₄ ≤ n₂ ⊔ n₄) f
  have hP := schwartzNorm_nonneg (n₂ ⊔ n₄) f
  rcases le_total |τ| 1 with hτ | hτ
  · have hτ4 : (1 + |τ|) ^ 2 ≤ 4 := by nlinarith [abs_nonneg τ]
    have hsmall : ‖commutatorCLM SP (modulate (pairPhase S.m) τ f)‖ ≤
        C₃ * C₄ * schwartzNorm (n₂ ⊔ n₄) f := by
      refine (h₃ _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((h₄ ⟨τ, hτ⟩ f).trans (mul_le_mul_of_nonneg_left hP₄ hC₄)) hC₃
    rw [le_div_iff₀ (by positivity)]
    calc ‖commutatorCLM SP (modulate (pairPhase S.m) τ f)‖ * (1 + |τ|) ^ 2
        ≤ C₃ * C₄ * schwartzNorm (n₂ ⊔ n₄) f * 4 := by gcongr
      _ ≤ (C₁ * C₂ + 4 * (C₃ * C₄)) * schwartzNorm (n₂ ⊔ n₄) f := by
        have : 0 ≤ C₁ * C₂ * schwartzNorm (n₂ ⊔ n₄) f := by positivity
        linarith
  · set H := modulate (pairPhase S.m) τ f with hHdef
    have hβ' : (fun x => 1 - β x).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const 1).sub hβ
    have hin : commutatorCLM SP (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun x => 1 - β x) (𝓕 H))) = 0 := by
      refine commutatorCLM_eq_zero SP _ fun x hx => ?_
      rw [FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply hβ'] at hx
      by_contra hle
      exact hx (by rw [hβ1 x (not_lt.1 hle), sub_self, zero_smul])
    have hsplit : H = 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun x => 1 - β x) (𝓕 H)) +
        𝓕⁻ (SchwartzMap.smulLeftCLM ℂ β (𝓕 H)) := by
      rw [← FourierTransform.fourierInv_add]
      have hsum : SchwartzMap.smulLeftCLM ℂ (fun x => 1 - β x) (𝓕 H) +
          SchwartzMap.smulLeftCLM ℂ β (𝓕 H) = 𝓕 H := by
        ext x
        simp only [add_apply, SchwartzMap.smulLeftCLM_apply_apply hβ',
          SchwartzMap.smulLeftCLM_apply_apply hβ, smul_eq_mul]
        ring
      rw [hsum, FourierTransform.fourierInv_fourier_eq]
    have hout : commutatorCLM SP H =
        commutatorCLM SP (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ β (𝓕 H))) := by
      conv_lhs => rw [hsplit, map_add, hin, zero_add]
    rw [hout]
    refine (h₁ _).trans ((mul_le_mul_of_nonneg_left (h₂ τ hτ f hf) hC₁).trans ?_)
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc C₁ * (C₂ * schwartzNorm n₂ f) ≤ C₁ * (C₂ * schwartzNorm (n₂ ⊔ n₄) f) := by gcongr
      _ ≤ (C₁ * C₂ + 4 * (C₃ * C₄)) * schwartzNorm (n₂ ⊔ n₄) f := by
        have : 0 ≤ C₃ * C₄ * schwartzNorm (n₂ ⊔ n₄) f := by positivity
        linarith

end Commutator

/-- Uniform Schwartz-seminorm `O((1 + |τ|)^{-2})` commutator decay for disjoint-velocity
momentum-space two-field tests `M_τ(k₁, k₂) = M(k₁, k₂) exp(iτ(e₁ - ω₁) + iτ(e₂ - ω₂))`. -/
theorem sec6_disjoint_velocity_commutator_decay
    (S : FourCurrentSystem) (SL : SourceSlabLimit S.source) (SP : SpinPairFieldLimit S SL)
    (K₁ K₂ : Set Vec2) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hdisj : DisjointVelocities S.m K₁ K₂) :
    ∃ (N_k N_n : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (M : SchwartzMap (Vec3 × Vec3) ℂ),
        (∀ k₁ k₂ : Vec3, M (k₁, k₂) ≠ 0 → k₁.2 ∈ K₁ ∧ k₂.2 ∈ K₂) →
      ∀ (τ : ℝ) (Mτ Mτ_swap : SchwartzMap (Vec3 × Vec3) ℂ),
        (∀ k₁ k₂ : Vec3, Mτ (k₁, k₂) = M (k₁, k₂) *
          Complex.exp (Complex.I * (τ : ℂ) * ((k₁.1 - omega S.m k₁.2 + k₂.1 - omega S.m k₂.2 : ℝ) : ℂ))) →
        (∀ k₁ k₂ : Vec3, Mτ_swap (k₁, k₂) = Mτ (k₂, k₁)) →
        ‖SP.field2 Mτ - SP.field2 Mτ_swap‖ ≤
          C * ((Finset.Iic (N_k, N_n)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) M) /
            (1 + |τ|) ^ 2 := by
  obtain ⟨n₁, C₁, hC₁, h₁⟩ := norm_commutatorCLM_modulate_le SP hK₁ hK₂ hdisj
  obtain ⟨n₂, C₂, hC₂, h₂⟩ := UniformlyBounded.of_clm (ι := Unit)
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ momEquiv :
      𝓢(Vec3 × Vec3, ℂ) →L[ℂ] 𝓢(Mom, ℂ)).restrictScalars ℝ) n₁
  refine ⟨n₂.1, n₂.2, C₁ * C₂, mul_nonneg hC₁ hC₂, fun M hM τ Mτ Mτ_swap hMτ hswap => ?_⟩
  let f : 𝓢(Mom, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ momEquiv M
  have hf : tsupport f ⊆ pairSupport K₁ K₂ :=
    closure_minimal (fun k hk => hM _ _ hk) (isClosed_pairSupport hK₁ hK₂)
  have hMτ' : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ momEquiv.symm
      (modulate (pairPhase S.m) τ f) = Mτ := by
    ext ⟨k₁, k₂⟩
    obtain ⟨k, hk⟩ := momEquiv.surjective (k₁, k₂)
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, ← hk,
      ContinuousLinearEquiv.symm_apply_apply,
      modulate_apply (hasTemperateGrowth_pairPhase S.hm_pos), hk, hMτ, ← hk]
    have hphase : pairPhase S.m k = k₁.1 - omega S.m k₁.2 + k₂.1 - omega S.m k₂.2 := by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      simp only [pairPhase]
      ring
    have harg : ((τ * (k₁.1 - omega S.m k₁.2 + k₂.1 - omega S.m k₂.2) : ℝ) : ℂ) * Complex.I =
        Complex.I * (τ : ℂ) * ((k₁.1 - omega S.m k₁.2 + k₂.1 - omega S.m k₂.2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hphase, harg, mul_comm]
    rfl
  have hcomm : SP.field2 Mτ - SP.field2 Mτ_swap =
      commutatorCLM SP (modulate (pairPhase S.m) τ f) := by
    have hMswap : Mτ_swap = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.prodComm ℝ Vec3 Vec3) Mτ := by
      ext ⟨k₁, k₂⟩
      exact hswap k₁ k₂
    rw [hMswap, ← hMτ']
    rfl
  rw [hcomm]
  refine (h₁ τ f hf).trans ?_
  rw [mul_assoc]
  gcongr
  exact h₂ () M

end IsingNontrivialScattering.Proofs
