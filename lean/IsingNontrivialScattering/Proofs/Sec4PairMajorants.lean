-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import IsingNontrivialScattering.Proofs.Sec4Integrals
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Tactic

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ENNReal
open Filter Topology MeasureTheory

/-! ### Section 4: Continuum Density `D_dens`, Pair Majorants, and Geometric-Mean Integrability -/

/-! #### Helper lemmas: domination of the Radon-Nikodym derivative, `norm3`, and the pairing swap -/

/-- Setwise domination of `μ` by a nonnegative density bounds the Radon-Nikodym derivative a.e. -/
lemma rnDeriv_toReal_le_of_setwise {α : Type*} [MeasurableSpace α]
    (ν μ : Measure α) [SigmaFinite ν] (F : α → ℝ) (hF : ∀ u, 0 ≤ F u)
    (hdom : ∀ s : Set α, MeasurableSet s → μ s ≤ ∫⁻ u in s, ENNReal.ofReal (F u) ∂ν) :
    ∀ᵐ u ∂ν, (μ.rnDeriv ν u).toReal ≤ F u := by
  have hle : μ.rnDeriv ν ≤ᵐ[ν] fun u => ENNReal.ofReal (F u) :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv μ ν)
      fun s hs _ => (Measure.setLIntegral_rnDeriv_le s).trans (hdom s hs)
  filter_upwards [hle] with u hu
  exact ENNReal.toReal_le_of_le_ofReal (hF u) hu

/-- The Euclidean norm is nonnegative. -/
private lemma norm3_nonneg_aux (a : Vec3) : 0 ≤ norm3 a := Real.sqrt_nonneg _

/-- Triangle inequality for `norm3` and `add3`. -/
private lemma norm3_add3_le (a b : Vec3) : norm3 (add3 a b) ≤ norm3 a + norm3 b := by
  have hnn : ∀ x : Vec3, 0 ≤ normSq3 x := fun x => by
    unfold normSq3 dot3
    nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2]
  have hsq : ∀ x : Vec3, norm3 x ^ 2 = normSq3 x := fun x => Real.sq_sqrt (hnn x)
  have hmul : 0 ≤ norm3 a * norm3 b := mul_nonneg (norm3_nonneg_aux a) (norm3_nonneg_aux b)
  have hcs : dot3 a b ≤ norm3 a * norm3 b := by
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ hmul)
    rw [mul_pow, hsq, hsq]
    unfold normSq3 dot3
    nlinarith [sq_nonneg (a.1 * b.2.1 - a.2.1 * b.1), sq_nonneg (a.1 * b.2.2 - a.2.2 * b.1),
      sq_nonneg (a.2.1 * b.2.2 - a.2.2 * b.2.1)]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (norm3_nonneg_aux a) (norm3_nonneg_aux b), ?_⟩
  have hexp : normSq3 (add3 a b) = normSq3 a + normSq3 b + 2 * dot3 a b := by
    unfold normSq3 dot3 add3; ring
  rw [hexp, add_sq, hsq, hsq]
  linarith

/-- Homogeneity of `norm3` under nonnegative scalars. -/
private lemma norm3_smul3 {t : ℝ} (ht : 0 ≤ t) (a : Vec3) : norm3 (smul3 t a) = t * norm3 a := by
  have h : normSq3 (smul3 t a) = t ^ 2 * normSq3 a := by unfold normSq3 dot3 smul3; ring
  rw [norm3, h, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht, norm3]

/-- `norm3` is even. -/
private lemma norm3_neg3 (a : Vec3) : norm3 (neg3 a) = norm3 a := by
  unfold norm3 normSq3 dot3 neg3
  congr 1; ring

/-- A point within `dist3 < δ` of `q` has norm below `norm3 q + δ`. -/
private lemma norm3_lt_of_dist3_lt {p q : Vec3} {δ : ℝ} (h : dist3 p q < δ) :
    norm3 p < norm3 q + δ := by
  have hp : p = add3 q (sub3 p q) := by unfold add3 sub3; ext <;> simp
  have h1 := norm3_add3_le q (sub3 p q)
  rw [← hp] at h1
  have h2 : norm3 (sub3 p q) < δ := h
  linarith

/-- Exchange of the second and third points preserves Lebesgue measure. -/
private lemma measurePreserving_swap23 :
    MeasurePreserving (fun u : Vec3 × Vec3 × Vec3 => (u.1, u.2.2, u.2.1)) volume volume :=
  (MeasurePreserving.id (volume : Measure Vec3)).prod
    (Measure.measurePreserving_swap (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3)))

/-- Weighted AM-GM for exponentials. -/
private lemma exp_convex_comb_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (A B : ℝ) :
    Real.exp ((1 - θ) * A + θ * B) ≤ (1 - θ) * Real.exp A + θ * Real.exp B :=
  convexOn_exp.2 (Set.mem_univ A) (Set.mem_univ B) (by linarith) h0 (by ring)

/-- Splitting of a general linear weight into one weight adapted to the pairing `13|24` and one
adapted to the pairing `12|34`. -/
private lemma dot3_pairing_split {θ : ℝ} (h0 : θ ≠ 0) (h1 : 1 - θ ≠ 0)
    (p₀ p₁ p₂ x y z : Vec3) :
    dot3 p₀ x + dot3 p₁ y + dot3 p₂ z =
      (1 - θ) * (dot3 (smul3 (1 - θ)⁻¹ p₀) x + dot3 (smul3 (1 - θ)⁻¹ p₁) y +
        dot3 (neg3 (smul3 (1 - θ)⁻¹ p₀)) z) + θ * dot3 (smul3 θ⁻¹ (add3 p₀ p₂)) z := by
  unfold dot3 smul3 neg3 add3
  field_simp
  ring

/-- Continuity of the exponential weight. -/
private lemma continuous_exp_weight (p₀ p₁ p₂ : Vec3) :
    Continuous (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 p₀ u.1 + dot3 p₁ u.2.1 + dot3 p₂ u.2.2)) := by
  unfold dot3
  fun_prop

-- `G` is finite everywhere, so the dominating measure is already sigma-finite: the proof needs
-- neither `hG_meas` nor `hG_locInt`, which are kept to match the setting of Section 4.
set_option linter.unusedVariables false in
/-- From a nonnegative Borel measure `μ_D` on `Vec3 × Vec3 × Vec3` dominated by both pair-product
measures `G(u₁ - u₃) G(u₂) du` and `G(u₁ - u₂) G(u₃) du` (limiting form of the two-current
pair-connectivity inequality), obtain absolute continuity `μ_D ≪ volume` and a measurable
nonnegative density `D_dens` satisfying `FourCurrentSystem.hD_pair_bound` with `C_D = 1`. -/
theorem sec4_density_and_pair_majorant_from_measure
    (G : Vec3 → ℝ)
    (hG_meas : Measurable G)
    (hG_nonneg : ∀ x : Vec3, 0 ≤ G x)
    (hG_locInt : LocallyIntegrable G volume)
    (μ_D : Measure (Vec3 × Vec3 × Vec3))
    (hdom1 : ∀ s : Set (Vec3 × Vec3 × Vec3), MeasurableSet s →
      μ_D s ≤ ∫⁻ u in s, ENNReal.ofReal (G (sub3 u.1 u.2.2) * G u.2.1))
    (hdom2 : ∀ s : Set (Vec3 × Vec3 × Vec3), MeasurableSet s →
      μ_D s ≤ ∫⁻ u in s, ENNReal.ofReal (G (sub3 u.1 u.2.1) * G u.2.2)) :
    ∃ D_dens : Vec3 × Vec3 × Vec3 → ℝ,
      Measurable D_dens ∧
      (∀ u, 0 ≤ D_dens u) ∧
      μ_D = volume.withDensity (fun u => ENNReal.ofReal (D_dens u)) ∧
      (∀ᵐ u : Vec3 × Vec3 × Vec3 ∂volume,
        D_dens u ≤ G (sub3 u.1 u.2.2) * G u.2.1 ∧
        D_dens u ≤ G (sub3 u.1 u.2.1) * G u.2.2) := by
  have hF1 : ∀ u : Vec3 × Vec3 × Vec3, 0 ≤ G (sub3 u.1 u.2.2) * G u.2.1 :=
    fun u => mul_nonneg (hG_nonneg _) (hG_nonneg _)
  have hF2 : ∀ u : Vec3 × Vec3 × Vec3, 0 ≤ G (sub3 u.1 u.2.1) * G u.2.2 :=
    fun u => mul_nonneg (hG_nonneg _) (hG_nonneg _)
  have hle : μ_D ≤ volume.withDensity
      (fun u : Vec3 × Vec3 × Vec3 => ENNReal.ofReal (G (sub3 u.1 u.2.2) * G u.2.1)) :=
    Measure.le_iff.mpr fun s hs => by
      rw [withDensity_apply _ hs]
      exact hdom1 s hs
  have hσ : SigmaFinite μ_D := Measure.sigmaFinite_of_le _ hle
  have hac : μ_D ≪ volume :=
    (Measure.absolutelyContinuous_of_le hle).trans (withDensity_absolutelyContinuous _ _)
  refine ⟨fun u => (μ_D.rnDeriv volume u).toReal, (Measure.measurable_rnDeriv _ _).ennreal_toReal,
    fun u => ENNReal.toReal_nonneg, ?_, ?_⟩
  · have hcongr : (fun u => ENNReal.ofReal (μ_D.rnDeriv volume u).toReal) =ᵐ[volume]
        μ_D.rnDeriv volume := by
      filter_upwards [Measure.rnDeriv_lt_top μ_D volume] with u hu
      exact ENNReal.ofReal_toReal hu.ne
    rw [withDensity_congr_ae hcongr, Measure.withDensity_rnDeriv_eq μ_D volume hac]
  · filter_upwards [rnDeriv_toReal_le_of_setwise volume μ_D _ hF1 hdom1,
      rnDeriv_toReal_le_of_setwise volume μ_D _ hF2 hdom2] with u h1 h2
    exact ⟨h1, h2⟩

-- Only the pointwise bounds and the setwise limits enter the proof; the measurability and sign
-- hypotheses are kept to match the setting of Section 4.
set_option linter.unusedVariables false in
/-- From a sequence of nonnegative approximating densities `D_n` obeying the two-current pair
majorant against `G_n`, deduce both pair majorants for the limiting measure `μ_D` on every
measurable set. The convergence of the pair products and of `D_n` is assumed setwise
(`hpair1_lim`, `hpair2_lim`, `hD_lim`). -/
theorem sec4_pair_majorant_from_moment_limit
    (G : Vec3 → ℝ) (G_n : ℕ → Vec3 → ℝ)
    (D_n : ℕ → Vec3 × Vec3 × Vec3 → ℝ)
    (μ_D : Measure (Vec3 × Vec3 × Vec3))
    (hG_meas : Measurable G) (hG_nonneg : ∀ x, 0 ≤ G x)
    (hGn_meas : ∀ n, Measurable (G_n n)) (hGn_nonneg : ∀ n x, 0 ≤ G_n n x)
    (hDn_meas : ∀ n, Measurable (D_n n)) (hDn_nonneg : ∀ n u, 0 ≤ D_n n u)
    (hDn_bound1 : ∀ n u, D_n n u ≤ G_n n (sub3 u.1 u.2.2) * G_n n u.2.1)
    (hDn_bound2 : ∀ n u, D_n n u ≤ G_n n (sub3 u.1 u.2.1) * G_n n u.2.2)
    (hpair1_lim : ∀ s : Set (Vec3 × Vec3 × Vec3), MeasurableSet s →
      Tendsto (fun n => ∫⁻ u in s, ENNReal.ofReal (G_n n (sub3 u.1 u.2.2) * G_n n u.2.1))
        atTop (nhds (∫⁻ u in s, ENNReal.ofReal (G (sub3 u.1 u.2.2) * G u.2.1))))
    (hpair2_lim : ∀ s : Set (Vec3 × Vec3 × Vec3), MeasurableSet s →
      Tendsto (fun n => ∫⁻ u in s, ENNReal.ofReal (G_n n (sub3 u.1 u.2.1) * G_n n u.2.2))
        atTop (nhds (∫⁻ u in s, ENNReal.ofReal (G (sub3 u.1 u.2.1) * G u.2.2))))
    (hD_lim : ∀ s : Set (Vec3 × Vec3 × Vec3), MeasurableSet s →
      Tendsto (fun n => ∫⁻ u in s, ENNReal.ofReal (D_n n u)) atTop (nhds (μ_D s))) :
    (∀ s : Set (Vec3 × Vec3 × Vec3), MeasurableSet s →
      μ_D s ≤ ∫⁻ u in s, ENNReal.ofReal (G (sub3 u.1 u.2.2) * G u.2.1)) ∧
    (∀ s : Set (Vec3 × Vec3 × Vec3), MeasurableSet s →
      μ_D s ≤ ∫⁻ u in s, ENNReal.ofReal (G (sub3 u.1 u.2.1) * G u.2.2)) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · exact le_of_tendsto_of_tendsto' (hD_lim s hs) (hpair1_lim s hs) fun n =>
      lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hDn_bound1 n u)
  · exact le_of_tendsto_of_tendsto' (hD_lim s hs) (hpair2_lim s hs) fun n =>
      lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hDn_bound2 n u)

/-- Geometric-mean Hölder bound from the two pair majorants (`13|24` and `12|34`) and the Yukawa
tail + local `L²` bound on `G`: for opposite momentum pairs `q₀ = -q₂`, `q₁ = -q₃` with
`‖q_i‖ < m`, and in fact on an open neighborhood of such `(q₀, q₁, q₂)`, the weighted density
`exp(q₀·u₁ + q₁·u₂ + q₂·u₃) * D_dens u` is globally `Integrable` on `Vec3 × Vec3 × Vec3`. -/
theorem sec4_geom_mean_holder_integrable
    (m Z : ℝ) (hm : 0 < m) (hZ : 0 < Z)
    (G : Vec3 → ℝ) (hG_meas : AEStronglyMeasurable G volume)
    (hG_nonneg : ∀ x, 0 ≤ G x)
    (hG_yukawa : ∃ R₀ ε C_G : ℝ, 0 < R₀ ∧ 0 < ε ∧ 0 ≤ C_G ∧
      IntegrableOn G { x : Vec3 | norm3 x ≤ R₀ } volume ∧
      IntegrableOn (fun x : Vec3 => (G x) ^ 2) { x : Vec3 | norm3 x ≤ R₀ } volume ∧
      ∀ x : Vec3, R₀ < norm3 x → |G x - Z * yukawaKernel m x| ≤ C_G * Real.exp (-(m + ε) * norm3 x) / norm3 x)
    (D_dens : Vec3 × Vec3 × Vec3 → ℝ)
    (hD_meas : AEStronglyMeasurable D_dens volume)
    (hD_nonneg : ∀ u, 0 ≤ D_dens u)
    (hD_pair_bound : ∃ C_D : ℝ, 0 ≤ C_D ∧ ∀ᵐ u : Vec3 × Vec3 × Vec3 ∂volume,
      D_dens u ≤ C_D * (1 + norm3 (sub3 u.1 u.2.2) + norm3 u.2.1) ^ 2 * (G (sub3 u.1 u.2.2) * G u.2.1) ∧
      D_dens u ≤ C_D * (1 + norm3 (sub3 u.1 u.2.1) + norm3 u.2.2) ^ 2 * (G (sub3 u.1 u.2.1) * G u.2.2))
    (q₀ q₁ : Vec3) (hq₀ : norm3 q₀ < m) (hq₁ : norm3 q₁ < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p₀ p₁ p₂ : Vec3,
      dist3 p₀ q₀ < δ → dist3 p₁ q₁ < δ → dist3 p₂ (neg3 q₀) < δ →
      Integrable (fun u : Vec3 × Vec3 × Vec3 =>
        Real.exp (dot3 p₀ u.1 + dot3 p₁ u.2.1 + dot3 p₂ u.2.2) * D_dens u) volume := by
  obtain ⟨R₀, ε, C_G, hR₀, hε, hC_G, hG_loc, -, hG_tail⟩ := hG_yukawa
  obtain ⟨C_D, hC_D, hD_pair⟩ := hD_pair_bound
  -- Integrability for exactly opposite momentum pairs, for `D_dens` and either labelling of points
  have hopp : ∀ a b : Vec3, norm3 a < m → norm3 b < m → ∀ D : Vec3 × Vec3 × Vec3 → ℝ,
      AEStronglyMeasurable D volume → (∀ u, 0 ≤ D u) →
      (∀ᵐ u : Vec3 × Vec3 × Vec3 ∂volume,
        D u ≤ C_D * (1 + norm3 (sub3 u.1 u.2.2) + norm3 u.2.1) ^ 2 *
          (G (sub3 u.1 u.2.2) * G u.2.1) ∧
        D u ≤ C_D * (1 + norm3 (sub3 u.1 u.2.1) + norm3 u.2.2) ^ 2 *
          (G (sub3 u.1 u.2.1) * G u.2.2)) →
      Integrable (fun u : Vec3 × Vec3 × Vec3 =>
        Real.exp (dot3 a u.1 + dot3 b u.2.1 + dot3 (neg3 a) u.2.2) * D u) volume := by
    intro a b ha hb D hDm hDn hDp
    have hnn : ∀ v : Vec3, neg3 (neg3 v) = v := fun v => by unfold neg3; ext <;> simp
    refine Proofs.sec4_D_dens_integrable_from_poly_pair_bounds m Z R₀ ε C_G C_D hm hZ hR₀.le hε
      hC_G hC_D G hG_meas hG_nonneg hG_loc hG_tail D hDm hDn hDp ![a, b, neg3 a, neg3 b]
      (hnn a).symm (hnn b).symm fun i => ?_
    fin_cases i
    · exact ha
    · exact hb
    · exact (norm3_neg3 a).trans_lt ha
    · exact (norm3_neg3 b).trans_lt hb
  -- The weight `exp (d · u₃)` is adapted to the pairing `12|34`: swap the second and third points
  have hswap : ∀ d : Vec3, norm3 d < m → Integrable (fun u : Vec3 × Vec3 × Vec3 =>
      Real.exp (dot3 d u.2.2) * D_dens u) volume := by
    intro d hd
    have hz : norm3 ((0, 0, 0) : Vec3) < m := by simpa [norm3, normSq3, dot3] using hm
    have hbase := hopp (0, 0, 0) d hz hd (fun u => D_dens (u.1, u.2.2, u.2.1))
      (hD_meas.comp_measurePreserving measurePreserving_swap23) (fun u => hD_nonneg _)
      ((measurePreserving_swap23.quasiMeasurePreserving.ae hD_pair).mono fun u hu => hu.symm)
    refine (measurePreserving_swap23.integrable_comp_of_integrable hbase).congr
      (ae_of_all _ fun u => ?_)
    simp [dot3, neg3]
  -- Room below the mass: `θ` is the share given to the pairing `12|34`
  set r : ℝ := max (norm3 q₀) (norm3 q₁) with hr
  have hr_lt : r < m := max_lt hq₀ hq₁
  have hr_nn : 0 ≤ r := (norm3_nonneg_aux q₀).trans (le_max_left _ _)
  obtain ⟨θ, hθm⟩ : ∃ θ : ℝ, θ * m = (m - r) / 2 :=
    ⟨(m - r) / 2 / m, div_mul_cancel₀ _ hm.ne'⟩
  have hθ0 : 0 < θ := pos_of_mul_pos_left (by rw [hθm]; linarith) hm.le
  have hθ1 : θ < 1 := lt_of_mul_lt_mul_right (by rw [hθm]; linarith) hm.le
  have h1θ : 0 < 1 - θ := by linarith
  refine ⟨(m - r) / 8, by linarith, fun p₀ p₁ p₂ hp₀ hp₁ hp₂ => ?_⟩
  have hscale : ∀ p : Vec3, norm3 p < r + (m - r) / 8 → norm3 (smul3 (1 - θ)⁻¹ p) < m := by
    intro p hp
    rw [norm3_smul3 (inv_nonneg.mpr h1θ.le), inv_mul_lt_iff₀ h1θ]
    linarith
  have ha : norm3 (smul3 (1 - θ)⁻¹ p₀) < m := hscale p₀ (by
    linarith [norm3_lt_of_dist3_lt hp₀, le_max_left (norm3 q₀) (norm3 q₁)])
  have hb : norm3 (smul3 (1 - θ)⁻¹ p₁) < m := hscale p₁ (by
    linarith [norm3_lt_of_dist3_lt hp₁, le_max_right (norm3 q₀) (norm3 q₁)])
  have hd : norm3 (smul3 θ⁻¹ (add3 p₀ p₂)) < m := by
    have hsum : add3 p₀ p₂ = add3 (sub3 p₀ q₀) (sub3 p₂ (neg3 q₀)) := by
      unfold add3 sub3 neg3; ext <;> simp
    have h1 := norm3_add3_le (sub3 p₀ q₀) (sub3 p₂ (neg3 q₀))
    have h2 : norm3 (sub3 p₀ q₀) < (m - r) / 8 := hp₀
    have h3 : norm3 (sub3 p₂ (neg3 q₀)) < (m - r) / 8 := hp₂
    rw [norm3_smul3 (inv_nonneg.mpr hθ0.le), inv_mul_lt_iff₀ hθ0, hsum]
    linarith
  refine (((hopp _ _ ha hb D_dens hD_meas hD_nonneg hD_pair).const_mul (1 - θ)).add
    ((hswap _ hd).const_mul θ)).mono'
    ((continuous_exp_weight p₀ p₁ p₂).aestronglyMeasurable.mul hD_meas) (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hD_nonneg u)),
    dot3_pairing_split hθ0.ne' h1θ.ne' p₀ p₁ p₂ u.1 u.2.1 u.2.2]
  refine (mul_le_mul_of_nonneg_right (exp_convex_comb_le hθ0.le hθ1.le _ _)
    (hD_nonneg u)).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  ring

end
end IsingNontrivialScattering
