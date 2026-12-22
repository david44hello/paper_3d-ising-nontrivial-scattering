-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic
import Mathlib.Topology.UrysohnsLemma

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ENNReal
open Filter Topology MeasureTheory

/-! ### Sections 3 & 4: Weak `C_c` + `L¹_loc` Radon Domination & Radial Bump Complex Quadric Constancy -/

/-- Domination on compact sets extends to measurable sets by inner regularity. -/
private lemma sec4_measure_le_of_compact_le {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [SigmaCompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ ν : Measure X) [SigmaFinite μ]
    (hcompact : ∀ K : Set X, IsCompact K → μ K ≤ ν K) {s : Set X} (hs : MeasurableSet s) :
    μ s ≤ ν s := by
  rw [hs.measure_eq_iSup_isCompact μ]
  exact iSup₂_le fun K hKs => iSup_le fun hK => (hcompact K hK).trans (measure_mono hKs)

/-- A nonnegative locally integrable density defines a locally finite measure. -/
lemma sec4_withDensity_locallyFinite
    (F : Vec3 × Vec3 × Vec3 → ℝ) (hF_locInt : LocallyIntegrable F volume) :
    IsLocallyFiniteMeasure
      ((volume : Measure (Vec3 × Vec3 × Vec3)).withDensity (fun u => ENNReal.ofReal (F u))) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨s, hs, hsF⟩ := hF_locInt x
  obtain ⟨t, hts, ht_open, hxt⟩ := mem_nhds_iff.1 hs
  refine ⟨t, ht_open.mem_nhds hxt, ?_⟩
  rw [withDensity_apply _ ht_open.measurableSet]
  exact lt_of_le_of_lt (lintegral_ofReal_le_lintegral_enorm F) (hsF.mono_set hts).2

/-- Compact-in-open comparison from the `C_c` test inequality via a Urysohn bump. -/
private lemma sec4_compact_le_open
    (μ_D : Measure (Vec3 × Vec3 × Vec3)) [IsLocallyFiniteMeasure μ_D]
    (F : Vec3 × Vec3 × Vec3 → ℝ)
    (hF_nonneg : ∀ u, 0 ≤ F u)
    (hF_locInt : LocallyIntegrable F volume)
    (hCc_dom : ∀ φ : Vec3 × Vec3 × Vec3 → ℝ,
      Continuous φ → HasCompactSupport φ → (∀ u, 0 ≤ φ u) →
      ∫ u, φ u ∂μ_D ≤ ∫ u, φ u * F u ∂volume)
    {K U : Set (Vec3 × Vec3 × Vec3)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    μ_D K ≤ ∫⁻ u in U, ENNReal.ofReal (F u) ∂volume := by
  obtain ⟨φ, hφK, hφU, hφ_supp, hφ01⟩ := exists_continuous_one_zero_of_isCompact hK
    hU.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 hKU)
  have hφ_nonneg : ∀ u, 0 ≤ φ u := fun u => (hφ01 u).1
  have hφ_int : Integrable (fun u => φ u) μ_D :=
    φ.continuous.integrable_of_hasCompactSupport hφ_supp
  have hφF_int : Integrable (fun u => φ u * F u) volume := by
    simpa only [smul_eq_mul] using
      hF_locInt.integrable_smul_left_of_hasCompactSupport φ.continuous hφ_supp
  calc μ_D K = ∫⁻ u, K.indicator 1 u ∂μ_D := (lintegral_indicator_one hK.measurableSet).symm
    _ ≤ ∫⁻ u, ENNReal.ofReal (φ u) ∂μ_D := by
        refine lintegral_mono fun u => ?_
        by_cases hu : u ∈ K
        · simp [hu, hφK hu]
        · simp [hu]
    _ = ENNReal.ofReal (∫ u, φ u ∂μ_D) :=
        (ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ hφ_nonneg)).symm
    _ ≤ ENNReal.ofReal (∫ u, φ u * F u ∂volume) :=
        ENNReal.ofReal_le_ofReal (hCc_dom φ φ.continuous hφ_supp hφ_nonneg)
    _ = ∫⁻ u, ENNReal.ofReal (φ u * F u) ∂volume :=
        ofReal_integral_eq_lintegral_ofReal hφF_int
          (ae_of_all _ fun u => mul_nonneg (hφ_nonneg u) (hF_nonneg u))
    _ ≤ ∫⁻ u, U.indicator (fun v => ENNReal.ofReal (F v)) u ∂volume := by
        refine lintegral_mono fun u => ?_
        by_cases hu : u ∈ U
        · simp only [hu, Set.indicator_of_mem]
          exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hF_nonneg u) (hφ01 u).2)
        · have hzero : φ u = 0 := hφU hu
          simp [hzero]
    _ = ∫⁻ u in U, ENNReal.ofReal (F u) ∂volume := lintegral_indicator hU.measurableSet _

/-- Section 4 weak-convergence domination upgrade (addressing the setwise-limit caveat):
if `μ_D` is a locally finite Borel measure on `Vec3 × Vec3 × Vec3` and `F : Vec3 × Vec3 × Vec3 → ℝ`
is nonnegative and locally integrable such that for every nonnegative continuous compactly supported
test `φ`, `∫ u, φ u ∂μ_D ≤ ∫ u, φ u * F u ∂volume`, then for EVERY measurable set `s`,
`μ_D s ≤ ∫⁻ u in s, ENNReal.ofReal (F u) ∂volume`. -/
theorem sec4_weak_Cc_domination_to_measure_bound
    (μ_D : Measure (Vec3 × Vec3 × Vec3)) [IsLocallyFiniteMeasure μ_D]
    (F : Vec3 × Vec3 × Vec3 → ℝ)
    (hF_nonneg : ∀ u, 0 ≤ F u)
    (hF_locInt : LocallyIntegrable F volume)
    (hCc_dom : ∀ φ : Vec3 × Vec3 × Vec3 → ℝ,
      Continuous φ → HasCompactSupport φ → (∀ u, 0 ≤ φ u) →
      ∫ u, φ u ∂μ_D ≤ ∫ u, φ u * F u ∂volume) :
    ∀ s : Set (Vec3 × Vec3 × Vec3), MeasurableSet s →
      μ_D s ≤ ∫⁻ u in s, ENNReal.ofReal (F u) ∂volume := by
  intro s hs
  have hfin := sec4_withDensity_locallyFinite F hF_locInt
  set ν : Measure (Vec3 × Vec3 × Vec3) :=
    volume.withDensity (fun u => ENNReal.ofReal (F u)) with hν
  have hcompact : ∀ K : Set (Vec3 × Vec3 × Vec3), IsCompact K → μ_D K ≤ ν K := by
    intro K hK
    refine le_of_forall_gt fun r hr => ?_
    obtain ⟨U, hKU, hU, hUr⟩ := K.exists_isOpen_lt_of_lt r hr
    refine lt_of_le_of_lt ?_ hUr
    rw [hν, withDensity_apply _ hU.measurableSet]
    exact sec4_compact_le_open μ_D F hF_nonneg hF_locInt hCc_dom hK hU hKU
  rw [← withDensity_apply _ hs, ← hν]
  exact sec4_measure_le_of_compact_le μ_D ν hcompact hs

/-- Upgrading compact-support `C_c` weak convergence of `D_n` and local `L¹` convergence of `F_n → F`
on compact sets (`0 ≤ D_n ≤ F_n`) to the `hCc_dom` hypothesis of
`sec4_weak_Cc_domination_to_measure_bound`. -/
theorem sec4_Cc_domination_from_weak_and_L1loc
    (μ_D : Measure (Vec3 × Vec3 × Vec3)) [IsLocallyFiniteMeasure μ_D]
    (D_n F_n : ℕ → Vec3 × Vec3 × Vec3 → ℝ) (F : Vec3 × Vec3 × Vec3 → ℝ)
    (hDn_nonneg : ∀ n u, 0 ≤ D_n n u)
    (hDn_le : ∀ n u, D_n n u ≤ F_n n u)
    (hDn_locInt : ∀ n, LocallyIntegrable (D_n n) volume)
    (hFn_locInt : ∀ n, LocallyIntegrable (F_n n) volume)
    (hF_locInt : LocallyIntegrable F volume)
    (hD_weak : ∀ φ : Vec3 × Vec3 × Vec3 → ℝ,
      Continuous φ → HasCompactSupport φ → (∀ u, 0 ≤ φ u) →
      Tendsto (fun n => ∫ u, φ u * D_n n u ∂volume) atTop (nhds (∫ u, φ u ∂μ_D)))
    (hF_L1loc : ∀ K : Set (Vec3 × Vec3 × Vec3), IsCompact K →
      Tendsto (fun n => ∫ u in K, |F_n n u - F u| ∂volume) atTop (nhds 0)) :
    ∀ φ : Vec3 × Vec3 × Vec3 → ℝ,
      Continuous φ → HasCompactSupport φ → (∀ u, 0 ≤ φ u) →
      ∫ u, φ u ∂μ_D ≤ ∫ u, φ u * F u ∂volume := by
  intro φ hφ hφ_supp hφ_nonneg
  -- Nonnegativity of `D_n` is part of the setting; the upper bound alone needs only `D_n ≤ F_n`.
  have _ := hDn_nonneg
  have hint : ∀ f : Vec3 × Vec3 × Vec3 → ℝ, LocallyIntegrable f volume →
      Integrable (fun u => φ u * f u) volume := fun f hf => by
    simpa only [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport hφ hφ_supp
  obtain ⟨bound, hbound⟩ := hφ_supp.exists_bound_of_continuous hφ
  have hK : IsCompact (tsupport φ) := hφ_supp
  have hdiff_int : ∀ n, IntegrableOn (fun u => |F_n n u - F u|) (tsupport φ) volume := fun n =>
    (((hFn_locInt n).integrableOn_isCompact hK).sub (hF_locInt.integrableOn_isCompact hK)).abs
  have hstep : ∀ n, ∫ u, φ u * D_n n u ∂volume ≤
      ∫ u, φ u * F u ∂volume + bound * ∫ u in tsupport φ, |F_n n u - F u| ∂volume := by
    intro n
    have hind : Integrable
        ((tsupport φ).indicator (fun u => bound * |F_n n u - F u|)) volume :=
      (integrable_indicator_iff hK.measurableSet).2 ((hdiff_int n).const_mul bound)
    rw [← integral_const_mul, ← integral_indicator hK.measurableSet,
      ← integral_add (hint F hF_locInt) hind]
    refine integral_mono (hint _ (hDn_locInt n)) ((hint F hF_locInt).add hind) fun u => ?_
    by_cases hu : u ∈ tsupport φ
    · have hφb : φ u ≤ bound := (le_abs_self _).trans (hbound u)
      have h1 : φ u * D_n n u ≤ φ u * F_n n u :=
        mul_le_mul_of_nonneg_left (hDn_le n u) (hφ_nonneg u)
      have h2 : φ u * (F_n n u - F u) ≤ φ u * |F_n n u - F u| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (hφ_nonneg u)
      have h3 : φ u * |F_n n u - F u| ≤ bound * |F_n n u - F u| :=
        mul_le_mul_of_nonneg_right hφb (abs_nonneg _)
      simp only [hu, Set.indicator_of_mem]
      linarith
    · simp [hu, image_eq_zero_of_notMem_tsupport hu]
  have hlim : Tendsto (fun n => ∫ u, φ u * F u ∂volume +
      bound * ∫ u in tsupport φ, |F_n n u - F u| ∂volume) atTop
      (nhds (∫ u, φ u * F u ∂volume)) := by
    simpa using ((hF_L1loc _ hK).const_mul bound).const_add (∫ u, φ u * F u ∂volume)
  exact le_of_tendsto_of_tendsto' (hD_weak φ hφ hφ_supp hφ_nonneg) hlim hstep

/-- Complex Fourier–Laplace transform of a compactly supported bump `b : Vec3 → ℝ`. -/
def bumpFourierComplex (b : Vec3 → ℝ) (p : ℂ × ℂ × ℂ) : ℂ :=
  ∫ y : Vec3, Complex.exp (-(Complex.I * (p.1 * (y.1 : ℂ) + p.2.1 * (y.2.1 : ℂ) + p.2.2 * (y.2.2 : ℂ)))) * (b y : ℂ)

/-- The complex-bilinear pairing `p · y` of a complex momentum with a real position. -/
private def cpair (p : ℂ × ℂ × ℂ) (y : Vec3) : ℂ :=
  p.1 * (y.1 : ℂ) + p.2.1 * (y.2.1 : ℂ) + p.2.2 * (y.2.2 : ℂ)

private lemma continuous_cpair (p : ℂ × ℂ × ℂ) : Continuous (cpair p) := by
  unfold cpair
  fun_prop

/-- Moments `∫ (p · y)^k w(y) dy` are polynomials in `p`. -/
private lemma moment_eq_eval (k : ℕ) :
    ∀ w : Vec3 → ℂ, Continuous w → HasCompactSupport w →
      ∃ P : MvPolynomial (Fin 3) ℂ, ∀ p : ℂ × ℂ × ℂ,
        ∫ y : Vec3, cpair p y ^ k * w y = MvPolynomial.eval ![p.1, p.2.1, p.2.2] P := by
  induction k with
  | zero =>
    intro w _ _
    exact ⟨MvPolynomial.C (∫ y : Vec3, w y), fun p => by simp⟩
  | succ k ih =>
    intro w hw hw_supp
    have hc1 : Continuous fun y : Vec3 => (y.1 : ℂ) := by fun_prop
    have hc2 : Continuous fun y : Vec3 => (y.2.1 : ℂ) := by fun_prop
    have hc3 : Continuous fun y : Vec3 => (y.2.2 : ℂ) := by fun_prop
    obtain ⟨P1, hP1⟩ := ih (fun y => (y.1 : ℂ) * w y) (hc1.mul hw) hw_supp.mul_left
    obtain ⟨P2, hP2⟩ := ih (fun y => (y.2.1 : ℂ) * w y) (hc2.mul hw) hw_supp.mul_left
    obtain ⟨P3, hP3⟩ := ih (fun y => (y.2.2 : ℂ) * w y) (hc3.mul hw) hw_supp.mul_left
    refine ⟨MvPolynomial.X 0 * P1 + MvPolynomial.X 1 * P2 + MvPolynomial.X 2 * P3, fun p => ?_⟩
    have hint : ∀ c : Vec3 → ℂ, Continuous c → ∀ a : ℂ,
        Integrable (fun y : Vec3 => a * (cpair p y ^ k * (c y * w y))) volume := fun c hc a =>
      (((((continuous_cpair p).pow k).mul (hc.mul hw)).integrable_of_hasCompactSupport
        hw_supp.mul_left.mul_left)).const_mul a
    have hsplit : ∀ y : Vec3, cpair p y ^ (k + 1) * w y =
        p.1 * (cpair p y ^ k * ((y.1 : ℂ) * w y)) +
          p.2.1 * (cpair p y ^ k * ((y.2.1 : ℂ) * w y)) +
          p.2.2 * (cpair p y ^ k * ((y.2.2 : ℂ) * w y)) := fun y => by
      rw [pow_succ]
      nth_rewrite 2 [cpair]
      ring
    have h12 := integral_add (hint _ hc1 p.1) (hint _ hc2 p.2.1)
    have h123 := integral_add ((hint _ hc1 p.1).add (hint _ hc2 p.2.1)) (hint _ hc3 p.2.2)
    simp only [Pi.add_apply] at h123
    simp_rw [hsplit]
    rw [h123, h12, integral_const_mul, integral_const_mul, integral_const_mul, hP1, hP2, hP3]
    simp

/-- The Householder reflection `v ↦ v - 2 (v·u)/(u·u) u` (the identity when `u = 0`). -/
private def householder (u : Vec3) : Vec3 →ₗ[ℝ] Vec3 where
  toFun v := (v.1 - 2 * dot3 v u / normSq3 u * u.1, v.2.1 - 2 * dot3 v u / normSq3 u * u.2.1,
    v.2.2 - 2 * dot3 v u / normSq3 u * u.2.2)
  map_add' v w := by
    ext <;> simp only [dot3, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r v := by
    ext <;> simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

private lemma householder_apply (u v : Vec3) : householder u v =
    (v.1 - 2 * dot3 v u / normSq3 u * u.1, v.2.1 - 2 * dot3 v u / normSq3 u * u.2.1,
      v.2.2 - 2 * dot3 v u / normSq3 u * u.2.2) := rfl

/-- The reflection coefficient clears its denominator, also in the degenerate case `u = 0`. -/
private lemma householder_coeff (u v : Vec3) :
    2 * dot3 v u / normSq3 u * normSq3 u = 2 * dot3 v u := by
  by_cases hu : normSq3 u = 0
  · have hu' : u.1 * u.1 + u.2.1 * u.2.1 + u.2.2 * u.2.2 = 0 := hu
    have h1 : u.1 = 0 := by
      nlinarith [mul_self_nonneg u.1, mul_self_nonneg u.2.1, mul_self_nonneg u.2.2]
    have h2 : u.2.1 = 0 := by
      nlinarith [mul_self_nonneg u.1, mul_self_nonneg u.2.1, mul_self_nonneg u.2.2]
    have h3 : u.2.2 = 0 := by
      nlinarith [mul_self_nonneg u.1, mul_self_nonneg u.2.1, mul_self_nonneg u.2.2]
    simp [hu, dot3, h1, h2, h3]
  · exact div_mul_cancel₀ _ hu

private lemma dot3_householder_self (u v : Vec3) : dot3 (householder u v) u = -dot3 v u := by
  have ht := householder_coeff u v
  rw [householder_apply]
  set t := 2 * dot3 v u / normSq3 u
  simp only [dot3, normSq3] at ht ⊢
  linear_combination -ht

private lemma householder_involutive (u v : Vec3) : householder u (householder u v) = v := by
  rw [householder_apply u (householder u v), dot3_householder_self, householder_apply]
  ext <;> dsimp only <;> ring

private lemma normSq3_householder (u v : Vec3) : normSq3 (householder u v) = normSq3 v := by
  have ht := householder_coeff u v
  rw [householder_apply]
  set t := 2 * dot3 v u / normSq3 u
  simp only [dot3, normSq3] at ht ⊢
  linear_combination t * ht

private lemma volume_vec3_isAddHaar : (volume : Measure Vec3).IsAddHaarMeasure :=
  inferInstanceAs
    ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure

private lemma norm3_sq (p : Vec3) :
    norm3 p ^ 2 = p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2 :=
  Real.sq_sqrt (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    (mul_self_nonneg _))

private lemma measurePreserving_householder (u : Vec3) :
    MeasurePreserving (householder u) (volume : Measure Vec3) volume := by
  have := volume_vec3_isAddHaar
  have hcomp : householder u ∘ₗ householder u = LinearMap.id :=
    LinearMap.ext (householder_involutive u)
  have hdet : LinearMap.det (householder u) * LinearMap.det (householder u) = 1 := by
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have hne : LinearMap.det (householder u) ≠ 0 := fun h0 => by simp [h0] at hdet
  have habs : |(LinearMap.det (householder u))⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.1 hdet with h1 | h1 <;> simp [h1]
  refine ⟨(householder u).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hne, habs]
  simp

/-- The reflection exchanging `p` and `(|p|, 0, 0)` turns the pairing with `p` into
`|p|` times the first coordinate. -/
private lemma dot3_householder (p y : Vec3) :
    dot3 p (householder (p.1 - norm3 p, p.2.1, p.2.2) y) = norm3 p * y.1 := by
  have hr := norm3_sq p
  have ht := householder_coeff (p.1 - norm3 p, p.2.1, p.2.2) y
  rw [householder_apply]
  set t := 2 * dot3 y (p.1 - norm3 p, p.2.1, p.2.2) / normSq3 (p.1 - norm3 p, p.2.1, p.2.2)
  simp only [dot3, normSq3] at ht ⊢
  linear_combination (-1 / 2 : ℝ) * ht + t / 2 * hr

/-- For real momenta the moments of a radial bump reduce to moments along the first axis. -/
private lemma moment_real
    (b : Vec3 → ℝ) (g : ℝ → ℝ) (hradial : ∀ y : Vec3, b y = g (norm3 y))
    (hb_cont : Continuous b) (k : ℕ) (p : Vec3) :
    ∫ y : Vec3, cpair ((p.1 : ℂ), (p.2.1 : ℂ), (p.2.2 : ℂ)) y ^ k * (b y : ℂ) =
      (norm3 p : ℂ) ^ k * ∫ y : Vec3, (y.1 : ℂ) ^ k * (b y : ℂ) := by
  set refl := householder (p.1 - norm3 p, p.2.1, p.2.2)
  have hmp : MeasurePreserving refl (volume : Measure Vec3) volume :=
    measurePreserving_householder _
  have hcont : Continuous fun y : Vec3 =>
      cpair ((p.1 : ℂ), (p.2.1 : ℂ), (p.2.2 : ℂ)) y ^ k * (b y : ℂ) :=
    ((continuous_cpair _).pow k).mul (Complex.continuous_ofReal.comp hb_cont)
  have hpair : ∀ y, cpair ((p.1 : ℂ), (p.2.1 : ℂ), (p.2.2 : ℂ)) y = ((dot3 p y : ℝ) : ℂ) :=
    fun y => by simp [cpair, dot3]
  have hb : ∀ y, b (refl y) = b y := fun y => by
    rw [hradial, hradial, norm3, norm3, normSq3_householder]
  rw [← integral_const_mul]
  nth_rewrite 1 [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hpair, hb]
  rw [dot3_householder]
  push_cast
  ring

/-- Even moments of a radial bump are powers of the complex quadratic form, for all complex `p`. -/
private lemma moment_even
    (b : Vec3 → ℝ) (g : ℝ → ℝ) (hradial : ∀ y : Vec3, b y = g (norm3 y))
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b) (n : ℕ) (p : ℂ × ℂ × ℂ) :
    ∫ y : Vec3, cpair p y ^ (2 * n) * (b y : ℂ) =
      (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) ^ n * ∫ y : Vec3, (y.1 : ℂ) ^ (2 * n) * (b y : ℂ) := by
  obtain ⟨P, hP⟩ := moment_eq_eval (2 * n) (fun y => (b y : ℂ))
    (Complex.continuous_ofReal.comp hb_cont)
    (hb_supp.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero)
  set c : ℂ := ∫ y : Vec3, (y.1 : ℂ) ^ (2 * n) * (b y : ℂ)
  set Q : MvPolynomial (Fin 3) ℂ :=
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2) ^ n * MvPolynomial.C c
    with hQ
  have hPQ : P = Q := by
    refine MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℝ → ℂ))
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) fun x hx => ?_
    obtain ⟨a0, h0⟩ := hx 0 trivial
    obtain ⟨a1, h1⟩ := hx 1 trivial
    obtain ⟨a2, h2⟩ := hx 2 trivial
    have hxv : x = ![(a0 : ℂ), (a1 : ℂ), (a2 : ℂ)] := by
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    have hnorm : (norm3 (a0, a1, a2) : ℂ) ^ 2 = (a0 : ℂ) ^ 2 + (a1 : ℂ) ^ 2 + (a2 : ℂ) ^ 2 := by
      have hreal : norm3 (a0, a1, a2) ^ 2 = a0 ^ 2 + a1 ^ 2 + a2 ^ 2 := by
        rw [norm3_sq]
        ring
      exact_mod_cast hreal
    rw [hxv, ← hP ((a0 : ℂ), (a1 : ℂ), (a2 : ℂ)),
      moment_real b g hradial hb_cont (2 * n) (a0, a1, a2), pow_mul, hnorm]
    simp [hQ, c]
  rw [hP p, hPQ]
  simp [hQ]

/-- Odd moments of a radial bump vanish. -/
private lemma moment_odd
    (b : Vec3 → ℝ) (g : ℝ → ℝ) (hradial : ∀ y : Vec3, b y = g (norm3 y))
    (n : ℕ) (p : ℂ × ℂ × ℂ) :
    ∫ y : Vec3, cpair p y ^ (2 * n + 1) * (b y : ℂ) = 0 := by
  have := volume_vec3_isAddHaar
  have hneg : ∫ y : Vec3, cpair p (-y) ^ (2 * n + 1) * (b (-y) : ℂ) =
      ∫ y : Vec3, cpair p y ^ (2 * n + 1) * (b y : ℂ) :=
    integral_neg_eq_self (fun y : Vec3 => cpair p y ^ (2 * n + 1) * (b y : ℂ)) volume
  have hb : ∀ y : Vec3, b (-y) = b y := fun y => by
    rw [hradial, hradial]
    simp [norm3, normSq3, dot3]
  have hpair : ∀ y : Vec3, cpair p (-y) = -cpair p y := fun y => by
    simp only [cpair, Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg]
    ring
  simp only [hb, hpair, (odd_two_mul_add_one n).neg_pow, neg_mul, integral_neg] at hneg
  exact self_eq_neg.1 hneg.symm

/-- Termwise expansion of the Fourier--Laplace transform in moments. -/
private lemma bumpFourierComplex_eq_tsum
    (b : Vec3 → ℝ) (hb_cont : Continuous b) (hb_supp : HasCompactSupport b) (p : ℂ × ℂ × ℂ) :
    bumpFourierComplex b p =
      ∑' k : ℕ, (-Complex.I) ^ k / (k.factorial : ℂ) *
        ∫ y : Vec3, cpair p y ^ k * (b y : ℂ) := by
  have hbC_cont : Continuous fun y : Vec3 => (b y : ℂ) := Complex.continuous_ofReal.comp hb_cont
  have hbC_supp : HasCompactSupport fun y : Vec3 => (b y : ℂ) :=
    hb_supp.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  obtain ⟨bound, hbound⟩ := hb_supp.isCompact.exists_bound_of_continuousOn
    (continuous_cpair p).continuousOn
  set term : ℕ → Vec3 → ℂ := fun k y =>
    (-Complex.I) ^ k / (k.factorial : ℂ) * (cpair p y ^ k * (b y : ℂ)) with hterm
  have hterm_int : ∀ k, Integrable (term k) volume := fun k =>
    ((((continuous_cpair p).pow k).mul hbC_cont).integrable_of_hasCompactSupport
      hbC_supp.mul_left).const_mul _
  have hnorm_int : Integrable (fun y : Vec3 => ‖(b y : ℂ)‖) volume :=
    (hbC_cont.integrable_of_hasCompactSupport hbC_supp).norm
  have hterm_le : ∀ k y, ‖term k y‖ ≤ |bound| ^ k / (k.factorial : ℝ) * ‖(b y : ℂ)‖ := by
    intro k y
    by_cases hy : y ∈ tsupport b
    · have hpow : ‖cpair p y‖ ^ k ≤ |bound| ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) ((hbound y hy).trans (le_abs_self _)) k
      have heq : ‖term k y‖ = ‖cpair p y‖ ^ k / (k.factorial : ℝ) * ‖(b y : ℂ)‖ := by
        simp only [hterm, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_I, one_pow,
          Complex.norm_natCast]
        ring
      rw [heq]
      gcongr
    · simp [hterm, image_eq_zero_of_notMem_tsupport hy]
  have hsum : Summable fun k => ∫ y, ‖term k y‖ ∂volume := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun y => norm_nonneg _) (fun k => ?_)
      ((Real.summable_pow_div_factorial |bound|).mul_right (∫ y : Vec3, ‖(b y : ℂ)‖))
    rw [← integral_const_mul]
    exact integral_mono (hterm_int k).norm (hnorm_int.const_mul _) (hterm_le k)
  have hpoint : ∀ y : Vec3, ∑' k, term k y =
      Complex.exp (-(Complex.I * (p.1 * (y.1 : ℂ) + p.2.1 * (y.2.1 : ℂ) + p.2.2 * (y.2.2 : ℂ)))) *
        (b y : ℂ) := by
    intro y
    change _ = Complex.exp (-(Complex.I * cpair p y)) * (b y : ℂ)
    have hexp : HasSum (fun k : ℕ => (-(Complex.I * cpair p y)) ^ k / (k.factorial : ℂ))
        (Complex.exp (-(Complex.I * cpair p y))) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    rw [← (hexp.mul_right (b y : ℂ)).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [hterm]
    rw [← neg_mul, mul_pow]
    ring
  have hswap := (hasSum_integral_of_summable_integral_norm hterm_int hsum).tsum_eq
  simp only [hpoint] at hswap
  rw [bumpFourierComplex, ← hswap]
  exact tsum_congr fun k => integral_const_mul _ _

/-- Section 4 complex quadric constancy (`Section 3`):
if `b : Vec3 → ℝ` is continuous, compactly supported, and radial (`b y = g (norm3 y)`), then
its complex Fourier–Laplace transform `bumpFourierComplex b p` depends ONLY on
`p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2` for ALL complex `p : ℂ × ℂ × ℂ`.
In particular, if `bumpFourierComplex b (Complex.I * m, 0, 0) = 1`, then `bumpFourierComplex b p = 1`
on the entire complex mass-shell quadric `p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = -(m : ℂ) ^ 2`. -/
theorem sec4_radial_bump_complex_quadric
    (b : Vec3 → ℝ) (g : ℝ → ℝ)
    (hradial : ∀ y : Vec3, b y = g (norm3 y))
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b) :
    (∀ p q : ℂ × ℂ × ℂ,
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 →
      bumpFourierComplex b p = bumpFourierComplex b q) ∧
    (∀ m : ℝ, bumpFourierComplex b (Complex.I * (m : ℂ), 0, 0) = 1 →
      ∀ p : ℂ × ℂ × ℂ, p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = -((m : ℂ) ^ 2) →
        bumpFourierComplex b p = 1) := by
  have hquad : ∀ p q : ℂ × ℂ × ℂ,
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 →
      bumpFourierComplex b p = bumpFourierComplex b q := by
    intro p q hpq
    rw [bumpFourierComplex_eq_tsum b hb_cont hb_supp p,
      bumpFourierComplex_eq_tsum b hb_cont hb_supp q]
    refine tsum_congr fun k => ?_
    obtain ⟨n, rfl | rfl⟩ := k.even_or_odd'
    · rw [moment_even b g hradial hb_cont hb_supp n p,
        moment_even b g hradial hb_cont hb_supp n q, hpq]
    · rw [moment_odd b g hradial n p, moment_odd b g hradial n q]
  refine ⟨hquad, fun m hm p hp => ?_⟩
  rw [← hm]
  refine hquad _ _ ?_
  rw [hp]
  simp [mul_pow]

end
end IsingNontrivialScattering
