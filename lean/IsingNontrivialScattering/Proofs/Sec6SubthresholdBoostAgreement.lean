-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Proofs.Sec6BoundaryCauchyHolo
public import IsingNontrivialScattering.Proofs.Sec6ComplexBoost
public import IsingNontrivialScattering.Proofs.Sec6PolydiskCoeffsFromLSZ

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators ContDiff
open Filter Topology MeasureTheory

private lemma abs_components_le_norm2 (P : Vec2) : |P.1| ≤ norm2 P ∧ |P.2| ≤ norm2 P := by
  unfold norm2 normSq2 dot2
  exact ⟨Real.abs_le_sqrt (by nlinarith [mul_self_nonneg P.2]),
    Real.abs_le_sqrt (by nlinarith [mul_self_nonneg P.1])⟩

private lemma measurableSet_ball2_boost (r : ℝ) : MeasurableSet (ball2 r) := by
  unfold ball2 norm2 normSq2 dot2
  exact measurableSet_lt (by fun_prop) measurable_const

private lemma volume_ball2_lt_top (r : ℝ) : volume (ball2 r) < ⊤ := by
  refine (measure_mono (t := Set.Icc (-r) r ×ˢ Set.Icc (-r) r) fun P hP => ?_).trans_lt
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hP' : norm2 P < r := hP
  have h := abs_components_le_norm2 P
  exact ⟨abs_le.mp (h.1.trans hP'.le), abs_le.mp (h.2.trans hP'.le)⟩

private lemma norm_components_le_cnorm2 (k : CVec2) : ‖k.1‖ ≤ cnorm2 k ∧ ‖k.2‖ ≤ cnorm2 k := by
  unfold cnorm2
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖k.2‖]),
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖k.1‖])⟩

/-- An integral over `T` whose integrand vanishes off `S ⊆ T` and is dominated by `M * ‖f‖` on `S`
is bounded by `M` times an `L¹` bound for `f` on `S`. -/
private lemma norm_setIntegral_le_of_dominated {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S T : Set X} (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : S ⊆ T) {g f : X → ℂ}
    {M D : ℝ} (hM : 0 ≤ M) (hf : IntegrableOn f S μ) (hD : ∫ x in S, ‖f x‖ ∂μ ≤ D)
    (hin : ∀ x ∈ S, ‖g x‖ ≤ M * ‖f x‖) (hout : ∀ x ∈ T, x ∉ S → g x = 0) :
    ‖∫ x in T, g x ∂μ‖ ≤ M * D := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST fun x hx => hout x hx.1 hx.2]
  calc ‖∫ x in S, g x ∂μ‖ ≤ ∫ x in S, M * ‖f x‖ ∂μ :=
        norm_integral_le_of_norm_le (hf.norm.const_mul M)
          ((ae_restrict_iff' hS).2 (Eventually.of_forall hin))
    _ = M * ∫ x in S, ‖f x‖ ∂μ := integral_const_mul _ _
    _ ≤ M * D := by gcongr

/-- Bound for one tested Taylor coefficient of the resolvent representation at a real point `z`
below the threshold: regular part, regular spectral remainder and boundary spectral part. -/
private lemma norm_tested_coeff_le {m B B₁ z rP M E : ℝ} (hz : z < 2 * m) (hM : 0 ≤ M)
    {μ_R : Measure Vec2} {μ_S : Measure (ℝ × Vec2)} {φ f : Vec2 → ℂ} {g h : ℝ × Vec2 → ℂ}
    (hφ : ∀ P, ‖φ P‖ ≤ M) (hφ_out : ∀ P, ¬ norm2 P < rP → φ P = 0)
    (hf : IntegrableOn f (ball2 rP) μ_R ∧ ∫ P in ball2 rP, ‖f P‖ ∂μ_R ≤ E)
    (hg : IntegrableOn g (Set.Icc (2 * m) B ×ˢ ball2 rP) μ_S ∧
      ∫ q in Set.Icc (2 * m) B ×ˢ ball2 rP, ‖g q‖ ∂μ_S ≤ E)
    (hh : IntegrableOn h (Set.Icc (2 * m) B₁ ×ˢ ball2 rP) μ_S ∧
      ∫ q in Set.Icc (2 * m) B₁ ×ˢ ball2 rP, ‖h q‖ ∂μ_S ≤ E) :
    ‖(∫ P : Vec2, φ P * f P ∂μ_R) +
      (∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2), φ q.2 * g q ∂μ_S) +
      (∫ q in Set.Icc (2 * m) B₁ ×ˢ (Set.univ : Set Vec2), φ q.2 * h q / ((q.1 : ℂ) - z) ∂μ_S)‖ ≤
      (M + M + M / (2 * m - z)) * E := by
  have hgap : 0 < 2 * m - z := sub_pos.mpr hz
  have hball := measurableSet_ball2_boost rP
  have hmul : ∀ P (w : ℂ), ‖φ P * w‖ ≤ M * ‖w‖ := fun P w => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hφ P) (norm_nonneg _)
  have hsub : ∀ b₀ : ℝ, Set.Icc (2 * m) b₀ ×ˢ ball2 rP ⊆
      Set.Icc (2 * m) b₀ ×ˢ (Set.univ : Set Vec2) := fun _ =>
    Set.prod_mono subset_rfl (Set.subset_univ _)
  have h1 := norm_setIntegral_le_of_dominated (g := fun P => φ P * f P) hball MeasurableSet.univ
    (Set.subset_univ _) hM hf.1 hf.2 (fun P _ => hmul P _) fun P _ hP => by
      rw [hφ_out P hP, zero_mul]
  rw [setIntegral_univ] at h1
  have h2 := norm_setIntegral_le_of_dominated (g := fun q : ℝ × Vec2 => φ q.2 * g q)
    (measurableSet_Icc.prod hball) (measurableSet_Icc.prod MeasurableSet.univ) (hsub B) hM hg.1 hg.2
    (fun q _ => hmul q.2 _) fun q hq hq' => by rw [hφ_out q.2 fun h => hq' ⟨hq.1, h⟩, zero_mul]
  have h3 := norm_setIntegral_le_of_dominated (g := fun q : ℝ × Vec2 => φ q.2 * h q / ((q.1 : ℂ) - z))
    (measurableSet_Icc.prod hball) (measurableSet_Icc.prod MeasurableSet.univ) (hsub B₁)
    (div_nonneg hM hgap.le) hh.1 hh.2
    (fun q hq => by
      have hge : 2 * m - z ≤ ‖(q.1 : ℂ) - z‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real]
        exact (sub_le_sub_right hq.1.1 z).trans (le_abs_self _)
      rw [norm_div, div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) (hmul q.2 _) hgap hge)
    fun q hq hq' => by rw [hφ_out q.2 fun h => hq' ⟨hq.1, h⟩, zero_mul, zero_div]
  refine (norm_add₃_le.trans (add_le_add (add_le_add h1 h2) h3)).trans_eq ?_
  ring

/-- Coefficient agreement: if the resolvent-side and momentum-space Taylor series tested against the
same `φ` agree on a common polydisk, then all their tested coefficients agree. -/
private lemma tested_coeff_eq {m B B₁ z r_c₁ r_c₂ rP₁ rP₂ C₁ C₂ M : ℝ} (hz : z < 2 * m)
    (hrc₁ : 0 < r_c₁) (hrc₂ : 0 < r_c₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hM : 0 ≤ M)
    {μ_R μ_P : Measure Vec2} {μ_S : Measure (ℝ × Vec2)}
    {R J : (ℕ × ℕ × ℕ × ℕ) → Vec2 → ℂ} {G N : (ℕ × ℕ × ℕ × ℕ) → ℝ × Vec2 → ℂ} {φ : Vec2 → ℂ}
    (hφ : ∀ P, ‖φ P‖ ≤ M) (hφ₁ : ∀ P, ¬ norm2 P < rP₁ → φ P = 0)
    (hφ₂ : ∀ P, ¬ norm2 P < rP₂ → φ P = 0)
    (hR : ∀ α, IntegrableOn (R α) (ball2 rP₁) μ_R ∧ ∫ P in ball2 rP₁, ‖R α P‖ ∂μ_R ≤
      C₁ * r_c₁ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ)))
    (hG : ∀ α, IntegrableOn (G α) (Set.Icc (2 * m) B ×ˢ ball2 rP₁) μ_S ∧
      ∫ q in Set.Icc (2 * m) B ×ˢ ball2 rP₁, ‖G α q‖ ∂μ_S ≤
        C₁ * r_c₁ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ)))
    (hN : ∀ α, IntegrableOn (N α) (Set.Icc (2 * m) B₁ ×ˢ ball2 rP₁) μ_S ∧
      ∫ q in Set.Icc (2 * m) B₁ ×ˢ ball2 rP₁, ‖N α q‖ ∂μ_S ≤
        C₁ * r_c₁ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ)))
    (hJ : ∀ α, IntegrableOn (J α) (ball2 rP₂) μ_P ∧ ∫ P in ball2 rP₂, ‖J α P‖ ∂μ_P ≤
      C₂ * r_c₂ ^ (-((α.1 + α.2.1 + α.2.2.1 + α.2.2.2 : ℕ) : ℝ)))
    (heq : ∀ k k' : CVec2, cnorm2 k < min r_c₁ r_c₂ / 2 → cnorm2 k' < min r_c₁ r_c₂ / 2 →
      (∑' α : ℕ × ℕ × ℕ × ℕ, k.1 ^ α.1 * k.2 ^ α.2.1 * k'.1 ^ α.2.2.1 * k'.2 ^ α.2.2.2 *
        ((∫ P : Vec2, φ P * R α P ∂μ_R) +
          (∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2), φ q.2 * G α q ∂μ_S) +
          (∫ q in Set.Icc (2 * m) B₁ ×ˢ (Set.univ : Set Vec2),
            φ q.2 * N α q / ((q.1 : ℂ) - z) ∂μ_S))) =
      ∑' α : ℕ × ℕ × ℕ × ℕ, k.1 ^ α.1 * k.2 ^ α.2.1 * k'.1 ^ α.2.2.1 * k'.2 ^ α.2.2.2 *
        ∫ P : Vec2, φ P * J α P ∂μ_P) (α : ℕ × ℕ × ℕ × ℕ) :
    (∫ P : Vec2, φ P * R α P ∂μ_R) +
      (∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2), φ q.2 * G α q ∂μ_S) +
      (∫ q in Set.Icc (2 * m) B₁ ×ˢ (Set.univ : Set Vec2), φ q.2 * N α q / ((q.1 : ℂ) - z) ∂μ_S) =
      ∫ P : Vec2, φ P * J α P ∂μ_P := by
  have hrc : 0 < min r_c₁ r_c₂ := lt_min hrc₁ hrc₂
  have hA : 0 ≤ M + M + M / (2 * m - z) :=
    add_nonneg (add_nonneg hM hM) (div_nonneg hM (sub_pos.mpr hz).le)
  have hradius : ∀ (r : ℝ) (n : ℕ), min r_c₁ r_c₂ ≤ r →
      r ^ (-(n : ℝ)) ≤ min r_c₁ r_c₂ ^ (-(n : ℝ)) := fun r n hr =>
    Real.rpow_le_rpow_of_nonpos hrc hr (neg_nonpos.mpr n.cast_nonneg)
  refine sec6_power_series4_coeff_unique (min r_c₁ r_c₂) (min r_c₁ r_c₂ / 2)
    ((M + M + M / (2 * m - z)) * C₁ + M * C₂) (half_pos hrc) (half_lt_self hrc)
    (add_nonneg (mul_nonneg hA hC₁) (mul_nonneg hM hC₂)) _ _ (fun α => ?_) (fun α => ?_) heq α
  · refine (norm_tested_coeff_le hz hM hφ hφ₁ (hR α) (hG α) (hN α)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right (mul_nonneg hM hC₂)) (hradius _ _ (min_le_left _ _))
      (Real.rpow_nonneg hrc₁.le _) (add_nonneg (mul_nonneg hA hC₁) (mul_nonneg hM hC₂))
  · have h1 := norm_setIntegral_le_of_dominated (g := fun P => φ P * J α P)
      (measurableSet_ball2_boost rP₂) MeasurableSet.univ (Set.subset_univ _) hM (hJ α).1 (hJ α).2
      (fun P _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hφ P) (norm_nonneg _))
      fun P _ hP => by rw [hφ₂ P hP, zero_mul]
    rw [setIntegral_univ, ← mul_assoc] at h1
    exact h1.trans (mul_le_mul (le_add_of_nonneg_left (mul_nonneg hA hC₁))
      (hradius _ _ (min_le_right _ _)) (Real.rpow_nonneg hrc₂.le _)
      (add_nonneg (mul_nonneg hA hC₁) (mul_nonneg hM hC₂)))

/-- Measurability and uniform bound of a cut-off monomial in measurable momenta `K P`. -/
private lemma cutoff_monomial_measurable_and_bound {K : Vec2 → CVec2} (hK : Measurable K)
    {χ : Vec2 → ℝ} (hχ : Measurable χ) {M ρ rP : ℝ} (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hχ_bd : ∀ P, ‖(χ P : ℂ)‖ ≤ M) (hχ_out : ∀ P, ¬ norm2 P < rP → χ P = 0)
    (hK_bd : ∀ P, norm2 P < rP → cnorm2 (K P) ≤ ρ) (α : ℕ × ℕ × ℕ × ℕ) :
    Measurable (fun P => (χ P : ℂ) *
      ((K P).1 ^ α.1 * (K P).2 ^ α.2.1 * (K P).1 ^ α.2.2.1 * (K P).2 ^ α.2.2.2)) ∧
    ∀ P, ‖(χ P : ℂ) * ((K P).1 ^ α.1 * (K P).2 ^ α.2.1 * (K P).1 ^ α.2.2.1 * (K P).2 ^ α.2.2.2)‖ ≤
      M * (ρ ^ α.1 * ρ ^ α.2.1 * ρ ^ α.2.2.1 * ρ ^ α.2.2.2) := by
  have hK₁ : Measurable fun P => (K P).1 := hK.fst
  have hK₂ : Measurable fun P => (K P).2 := hK.snd
  refine ⟨(Complex.continuous_ofReal.measurable.comp hχ).mul
    ((((hK₁.pow_const _).mul (hK₂.pow_const _)).mul (hK₁.pow_const _)).mul (hK₂.pow_const _)),
    fun P => ?_⟩
  by_cases hP : norm2 P < rP
  · have h1 := (norm_components_le_cnorm2 (K P)).1.trans (hK_bd P hP)
    have h2 := (norm_components_le_cnorm2 (K P)).2.trans (hK_bd P hP)
    simp only [norm_mul, norm_pow]
    gcongr
    simpa only [Complex.norm_real] using hχ_bd P
  · rw [hχ_out P hP, Complex.ofReal_zero, zero_mul, norm_zero]
    positivity

/-- Subthreshold agreement of the `P`-dependent boosted tested amplitude `lszDoubleATestBoosted`
with the momentum-space integral of `lszDoubleADensity` evaluated at the boosted subthreshold
relative momentum `boostKSub m z P (thetaToUnit θ).1`, derived from constant-momentum agreement
`hJ_sub_same` via polydisk Taylor coefficient uniqueness (`sec6_power_series4_coeff_unique`) and
the variable-momentum series expansions (`sec6_polydisk_taylor_from_lsz_double`,
`sec6_polydisk_taylor_fixed_z_single`). -/
theorem sec6_subthreshold_boost_agreement
    (m B r₀ r₁ rP C_J c_J s s' : ℝ)
    (hm : 0 < m) (hB : 2 * m < B) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₁_le : r₁ ≤ r₀)
    (hrP : 0 < rP) (hr₁_le_rP : r₁ ≤ rP) (hCJ : 0 < C_J) (hcJ : 0 < c_J)
    (hs : 2 < s) (hs' : 2 < s')
    (μ_R : Measure Vec2) [IsFiniteMeasure μ_R]
    (μ_S : Measure (ℝ × Vec2)) [IsFiniteMeasure μ_S]
    (R_J : ℂ → Vec2 → ℝ → ℝ → CVec2 → CVec2 → ℂ)
    (ν_J : (ℝ × Vec2) → ℝ → ℝ → CVec2 → CVec2 → ℂ)
    (JDens : ℂ → Vec2 → ℝ → ℝ → CVec2 → CVec2 → ℂ)
    (hR_meas : Measurable (fun q : ℂ × Vec2 × ℝ × ℝ × CVec2 × CVec2 =>
      R_J q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2))
    (hR_holo_z : ∀ k k' : CVec2, cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ (P : Vec2) (u v : ℝ),
        DifferentiableOn ℂ (fun z => R_J z P u v k k') (Metric.ball ((2 * m : ℝ) : ℂ) r₀))
    (hR_holo_k : ∀ z ∈ Metric.ball ((2 * m : ℝ) : ℂ) r₀, ∀ (P : Vec2) (u v : ℝ),
      SeparateHolo4 r₀ (fun k k' => R_J z P u v k k'))
    (hR_bd : ∀ k k' : CVec2, cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ z ∈ Metric.ball ((2 * m : ℝ) : ℂ) r₀, ∀ u v : ℝ,
        Integrable (fun P : Vec2 => R_J z P u v k k') μ_R ∧
        ∫ P : Vec2, ‖R_J z P u v k k'‖ ∂μ_R ≤ C_J * Real.exp (-c_J * (|u| + |v|)))
    (hν_meas : Measurable (fun q : (ℝ × Vec2) × ℝ × ℝ × CVec2 × CVec2 =>
      ν_J q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (hν_holo_k : ∀ (q : ℝ × Vec2) (u v : ℝ),
      SeparateHolo4 r₀ (fun k k' => ν_J q u v k k'))
    (hν_bd : ∀ k k' : CVec2, cnorm2 k < r₀ → cnorm2 k' < r₀ →
      ∀ u v : ℝ,
        IntegrableOn (fun q : ℝ × Vec2 => ν_J q u v k k')
          (Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2)) μ_S ∧
        ∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2), ‖ν_J q u v k k'‖ ∂μ_S ≤
          C_J * Real.exp (-c_J * (|u| + |v|)))
    (hJ_meas : ∀ z : ℝ, 0 < z → z < 2 * m → 2 * m - z < r₁ →
      Measurable (fun q : Vec2 × ℝ × ℝ × CVec2 × CVec2 =>
        JDens (z : ℂ) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (hJ_holo_k : ∀ z : ℝ, 0 < z → z < 2 * m → 2 * m - z < r₁ →
      ∀ (P : Vec2) (u v : ℝ), SeparateHolo4 r₁ (fun k k' => JDens (z : ℂ) P u v k k'))
    (hJ_bd : ∀ z : ℝ, 0 < z → z < 2 * m → 2 * m - z < r₁ →
      ∃ C_z : ℝ, 0 < C_z ∧ ∀ k k' : CVec2, cnorm2 k < r₁ → cnorm2 k' < r₁ → ∀ u v : ℝ,
        IntegrableOn (fun P : Vec2 => JDens (z : ℂ) P u v k k') (ball2 rP) volume ∧
        ∫ P in ball2 rP, ‖JDens (z : ℂ) P u v k k'‖ ≤ C_z * Real.exp (-c_J * (|u| + |v|)))
    (hJ_sub_same : ∀ z : ℝ, 0 < z → z < 2 * m → 2 * m - z < r₁ →
      ∀ k k' : CVec2, cnorm2 k < r₁ → cnorm2 k' < r₁ →
      ∀ (φ : Vec2 → ℂ) (M_φ : ℝ), 0 ≤ M_φ → Measurable φ →
        (∀ P, ‖φ P‖ ≤ M_φ) → (∀ P, ¬ norm2 P < r₁ → φ P = 0) →
        lszDoubleATest m B s s' μ_R μ_S R_J ν_J (z : ℂ) φ k k' =
          ∫ P : Vec2, φ P * lszDoubleADensity m s s' JDens (z : ℂ) P k k') :
    ∃ (r_z rP_sub : ℝ), 0 < r_z ∧ r_z ≤ r₁ ∧ 0 < rP_sub ∧ rP_sub ≤ r₁ ∧
      ∀ (z : ℝ), 0 < z → z < 2 * m → 2 * m - z < r_z →
      ∀ (θ : ℝ) (χ : Vec2 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ ball2 rP_sub →
        lszDoubleATestBoosted m B s s' μ_R μ_S R_J ν_J χ (z : ℂ) (θ : ℂ) (θ : ℂ) =
          ∫ P : Vec2, (χ P : ℂ) *
            lszDoubleADensity m s s' JDens (z : ℂ) P
              (boostKSub m z P (thetaToUnit θ).1) (boostKSub m z P (thetaToUnit θ).1) := by
  have _ := And.intro hr₁_le hrP
  obtain ⟨r_c₁, r_s₁, rP₁, B₁, C₁, R_α, R_Sα, ν_α, hrc₁, -, hrs₁, -, hrP₁, -, hB₁, -, hC₁,
      -, -, hR_L1, -, -, hS_L1, -, hν_L1, hconst₁, hboost₁⟩ :=
    sec6_polydisk_taylor_from_lsz_double m B r₀ C_J c_J s s' hm hB hr₀ hCJ hcJ hs hs' μ_R μ_S R_J ν_J
      hR_meas hR_holo_z hR_holo_k hR_bd hν_meas hν_holo_k hν_bd
  obtain ⟨r_c₂, r_s₂, rP₂, hrc₂, hrc₂r₁, hrs₂, -, hrP₂, -, hJ_expand⟩ :=
    sec6_polydisk_taylor_fixed_z_single m r₁ c_J s s' hm hr₁ hcJ hs hs'
  let r_c : ℝ := min r_c₁ r_c₂
  have hrc : 0 < r_c := lt_min hrc₁ hrc₂
  have hrc_le₁ : r_c ≤ r_c₁ := min_le_left _ _
  have hrc_le₂ : r_c ≤ r_c₂ := min_le_right _ _
  have hhalf : r_c / 2 < r_c := half_lt_self hrc
  obtain ⟨ε, hε, -, hK_meas, -, hK_slit, -⟩ :=
    sec6_complexBoost_slit_and_upper_branch m (r_c / 2) 1 hm (half_pos hrc) one_pos
  let r_z : ℝ := min (min r_s₁ r_s₂) (min ε (min r₁ m))
  let rQ : ℝ := min (min rP₁ rP₂) (min r₁ (min (Real.sqrt (ε * (4 * m + ε))) (m / 2)))
  have hrQ₁ : rQ ≤ rP₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrQ₂ : rQ ≤ rP₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hrQr₁ : rQ ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hrQε : rQ ≤ Real.sqrt (ε * (4 * m + ε)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrQm : rQ ≤ m / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrQ : 0 < rQ := lt_min (lt_min hrP₁ hrP₂)
    (lt_min hr₁ (lt_min (Real.sqrt_pos.mpr (by positivity)) (half_pos hm)))
  have hrz : 0 < r_z := lt_min (lt_min hrs₁ hrs₂) (lt_min hε (lt_min hr₁ hm))
  have hrz_r₁ : r_z ≤ r₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨r_z, rQ, hrz, hrz_r₁, hrQ, hrQr₁, ?_⟩
  intro z hz0 hz2m hzr θ χ hχ_smooth hχ_cpt hχ_supp
  have hz_s₁ : 2 * m - z < r_s₁ := hzr.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hz_s₂ : 2 * m - z < r_s₂ := hzr.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hz_ε : 2 * m - z < ε := hzr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hz_r₁ : 2 * m - z < r₁ := hzr.trans_le hrz_r₁
  have hz_m : 2 * m - z < m :=
    hzr.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hball : ∀ r : ℝ, 2 * m - z < r → (z : ℂ) ∈ Metric.ball ((2 * m : ℝ) : ℂ) r := fun r hr => by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm, abs_of_pos (sub_pos.mpr hz2m)]
    exact hr
  have hslit : ∀ r : ℝ, 2 * m - z < r → (z : ℂ) ∈ slitDisk (2 * m) r := fun r hr =>
    ⟨hball r hr, fun h => absurd h.2 (by rw [Complex.ofReal_re]; exact not_le.mpr hz2m)⟩
  -- The momentum-space density on the finite measure `volume.restrict (ball2 rP)`
  let μ_P : Measure Vec2 := volume.restrict (ball2 rP)
  have : IsFiniteMeasure μ_P := ⟨by
    rw [Measure.restrict_apply_univ]; exact volume_ball2_lt_top rP⟩
  obtain ⟨C_z, hC_z, hJ_bdz⟩ := hJ_bd z hz0 hz2m hz_r₁
  obtain ⟨C₂, J_α, hC₂, -, hJ_L1, hconst₂, hboost₂⟩ :=
    hJ_expand μ_P C_z hC_z (z : ℂ) (hball r_s₂ hz_s₂) (JDens (z : ℂ)) (hJ_meas z hz0 hz2m hz_r₁)
      (hJ_holo_k z hz0 hz2m hz_r₁) hJ_bdz
  have hrestrict : ∀ g : Vec2 → ℂ, (∀ P, ¬ norm2 P < rQ → g P = 0) →
      ∫ P, g P ∂μ_P = ∫ P : Vec2, g P := fun g hg =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun P hP =>
      hg P fun h => hP (h.trans_le (hrQr₁.trans hr₁_le_rP))
  -- The two families of tested Taylor coefficients agree
  let a : (Vec2 → ℂ) → (ℕ × ℕ × ℕ × ℕ) → ℂ := fun φ α =>
    (∫ P : Vec2, φ P * R_α α z P ∂μ_R) +
      (∫ q in Set.Icc (2 * m) B ×ˢ (Set.univ : Set Vec2), φ q.2 * R_Sα α z q ∂μ_S) +
      (∫ q in Set.Icc (2 * m) B₁ ×ˢ (Set.univ : Set Vec2), φ q.2 * ν_α α q / ((q.1 : ℂ) - z) ∂μ_S)
  let b : (Vec2 → ℂ) → (ℕ × ℕ × ℕ × ℕ) → ℂ := fun φ α => ∫ P : Vec2, φ P * J_α α P ∂μ_P
  have hlt₁ := hhalf.trans_le hrc_le₁
  have hlt₂ := hhalf.trans_le hrc_le₂
  have hcoef : ∀ (φ : Vec2 → ℂ) (M : ℝ), 0 ≤ M → Measurable φ → (∀ P, ‖φ P‖ ≤ M) →
      (∀ P, ¬ norm2 P < rQ → φ P = 0) → ∀ α, a φ α = b φ α := by
    intro φ M hM hφ_meas hφ_bd hφ_supp
    have hφ_out : ∀ r, rQ ≤ r → ∀ P, ¬ norm2 P < r → φ P = 0 := fun r hr P hP =>
      hφ_supp P fun h => hP (h.trans_le hr)
    refine tested_coeff_eq hz2m hrc₁ hrc₂ hC₁ hC₂ hM hφ_bd (hφ_out _ hrQ₁) (hφ_out _ hrQ₂)
      (fun α => hR_L1 α z (hball r_s₁ hz_s₁)) (fun α => hS_L1 α z (hball r_s₁ hz_s₁)) hν_L1 hJ_L1 ?_
    intro k k' hk hk'
    have h1 := hconst₁ z (hslit r_s₁ hz_s₁) k k' (hk.trans hlt₁) (hk'.trans hlt₁) φ M hM hφ_meas
      hφ_bd (hφ_out _ hrQ₁)
    have h2 := hconst₂ k k' (hk.trans hlt₂) (hk'.trans hlt₂) φ M hM hφ_meas hφ_bd (hφ_out _ hrQ₂)
    have h3 := hJ_sub_same z hz0 hz2m hz_r₁ k k' (hk.trans (hlt₂.trans hrc₂r₁))
      (hk'.trans (hlt₂.trans hrc₂r₁)) φ M hM hφ_meas hφ_bd (hφ_out _ hrQr₁)
    refine h1.symm.trans (h3.trans (Eq.trans ?_ h2))
    exact (hrestrict _ fun P hP => by rw [hφ_supp P hP, zero_mul]).symm
  -- The boosted momenta and the cutoff
  have hstrip : (θ : ℂ) ∈ complexStrip 1 := by
    change |((θ : ℝ) : ℂ).im| < 1
    rw [Complex.ofReal_im, abs_zero]; exact one_pos
  have hboost_bd : ∀ P : Vec2, norm2 P < rQ → cnorm2 (complexBoostK m z P θ) ≤ r_c / 2 := fun P hP =>
    (hK_slit P (hP.trans_le hrQε) θ hstrip).2.2 z (hslit ε hz_ε)
  have hboost_eq : ∀ P : Vec2, norm2 P < rQ →
      complexBoostK m z P θ = boostKSub m z P (thetaToUnit θ).1 := fun P hP =>
    sec6_complexBoostK_subthreshold_eq m z P θ hm hz0 hz2m (by linarith)
  have hχ_out : ∀ P, ¬ norm2 P < rQ → χ P = 0 := fun P hP =>
    image_eq_zero_of_notMem_tsupport fun h => hP (hχ_supp h)
  obtain ⟨M_χ, hM_χ⟩ := hχ_cpt.exists_bound_of_continuous hχ_smooth.continuous
  have hMχ : 0 ≤ M_χ := (norm_nonneg _).trans (hM_χ 0)
  have hχ_bd : ∀ P, ‖(χ P : ℂ)‖ ≤ M_χ := fun P => by rw [Complex.norm_real]; exact hM_χ P
  have hχ_meas : Measurable χ := hχ_smooth.continuous.measurable
  have hpair : Measurable (fun P : Vec2 => ((z : ℂ), P)) := measurable_const.prodMk measurable_id
  have hk_comp := (hK_meas (θ : ℂ)).comp hpair
  have hk_meas : Measurable (fun P : Vec2 => complexBoostK m z P θ) := hk_comp
  let Mon : (ℕ × ℕ × ℕ × ℕ) → Vec2 → ℂ := fun α P =>
    (complexBoostK m z P θ).1 ^ α.1 * (complexBoostK m z P θ).2 ^ α.2.1 *
      (complexBoostK m z P θ).1 ^ α.2.2.1 * (complexBoostK m z P θ).2 ^ α.2.2.2
  have hcoef_boost : ∀ α, a (fun P => (χ P : ℂ) * Mon α P) α = b (fun P => (χ P : ℂ) * Mon α P) α := by
    intro α
    obtain ⟨hΦ_meas, hΦ_bd⟩ := cutoff_monomial_measurable_and_bound hk_meas hχ_meas hMχ
      (half_pos hrc).le hχ_bd hχ_out hboost_bd α
    exact hcoef (fun P => (χ P : ℂ) * Mon α P) _ (by positivity) hΦ_meas hΦ_bd
      (fun P hP => by rw [hχ_out P hP, Complex.ofReal_zero, zero_mul]) α
  -- Resum both boosted expansions with the common coefficients
  have h1 : lszDoubleATestBoosted m B s s' μ_R μ_S R_J ν_J χ (z : ℂ) (θ : ℂ) (θ : ℂ) =
      ∑' α, a (fun P => (χ P : ℂ) * Mon α P) α := hboost₁ z (hslit r_s₁ hz_s₁) rQ (r_c / 2) hrQ hrQ₁ (half_pos hrc).le
    (hhalf.trans_le hrc_le₁) θ θ (fun P hP => ⟨hboost_bd P hP, hboost_bd P hP⟩) χ M_χ hMχ hχ_meas
    hχ_bd hχ_out
  have h2 : (∫ P : Vec2, (χ P : ℂ) * lszDoubleADensity m s s' (fun _ => JDens (z : ℂ)) (z : ℂ) P
      (complexBoostK m z P θ) (complexBoostK m z P θ) ∂μ_P) =
      ∑' α, b (fun P => (χ P : ℂ) * Mon α P) α := hboost₂ rQ (r_c / 2) hrQ hrQ₂ (half_pos hrc).le (hhalf.trans_le hrc_le₂) θ θ
    (fun P hP => ⟨hboost_bd P hP, hboost_bd P hP⟩) χ M_χ hMχ hχ_meas hχ_bd hχ_out
  rw [h1, tsum_congr hcoef_boost, ← h2]
  rw [hrestrict _ fun P hP => by rw [hχ_out P hP, Complex.ofReal_zero, zero_mul]]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  dsimp only
  by_cases hP : norm2 P < rQ
  · rw [hboost_eq P hP]; rfl
  · rw [hχ_out P hP, Complex.ofReal_zero, zero_mul, zero_mul]

end
end IsingNontrivialScattering
