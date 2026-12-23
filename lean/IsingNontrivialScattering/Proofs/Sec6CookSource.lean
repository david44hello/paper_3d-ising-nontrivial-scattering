-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

namespace IsingNontrivialScattering.Proofs

noncomputable section

open Filter Topology MeasureTheory Set

/-! ### Section 6.2: Ordered Depth Exponent, Energy-Window Containment, and Cook's Method Convergence

Formalizes the Mathlib-executable analytic core of Lemma 6.2 (`lem_lszsource`,
Section 6.2):
1. Exact ordered Euclidean depth exponent (`sec6_ordered_depth_exponent` and complex version):
   with `a₁ = c + s / 2`, `a₂ = c - s / 2`, `Ω = ω₁ + ω₂`, `δ = (ω₁ - ω₂) / 2`,
   `-a₂ * (ω₁ + ω₂) - (a₁ - a₂) * ω₁ = -c * Ω - δ * s`, with strict positivity `1 < a₂ < a₁`
   and `2 < a₁ - a₂` under `2 < s` and `s / 2 + 1 < c`;
2. Energy-window containment (`sec6_energy_window_containment`): on `|e₁ + e₂ - 2 m| < h`,
   `m - h ≤ e₁`, `m ≤ e₂`, both energies lie in `[m - h, m + 2 h] ⊆ (m - 2 h, m + 3 h)`;
3. Cook's method norm-convergence theorem (`sec6_cook_norm_convergence`): in any complete real
   normed space `E`, any differentiable curve `u : ℝ → E` with `IntervalIntegrable` derivative
   satisfying `‖u' τ‖ ≤ C / (1 + |τ|) ^ 2` converges in norm as `τ → ±∞` with explicit
   `O((1 + |τ|)^{-1})` tail bounds;
4. Combined commutator + Cook convergence (`sec6_lszsource_from_cook_and_commutator`), proving
   existence of both outgoing/incoming norm limits `u_out, u_in` (distinct from identifying them
   with the weighted Haag–Ruelle packets `W_± I(η(Ω) e^{-c Ω - δ s} f)`). -/

/-- **Step 1(a) (Ordered Euclidean Depth Exponent — Real):**
For depths `a₁ = c + s / 2`, `a₂ = c - s / 2`, total energy `Ω = ω₁ + ω₂`, and half-difference
`δ = (ω₁ - ω₂) / 2`, the ordered Laplace exponent `-a₂ (ω₁ + ω₂) - (a₁ - a₂) ω₁` equals
`-c Ω - δ s` identically, with strict depth separation when `2 < s` and `s / 2 + 1 < c`. -/
theorem sec6_ordered_depth_exponent (c s ω₁ ω₂ : ℝ) (hs : 2 < s) (hc : s / 2 + 1 < c) :
    let a₁ : ℝ := c + s / 2
    let a₂ : ℝ := c - s / 2
    let Ω : ℝ := ω₁ + ω₂
    let δ : ℝ := (ω₁ - ω₂) / 2
    1 < a₂ ∧ a₂ < a₁ ∧ 2 < a₁ - a₂ ∧
    -a₂ * (ω₁ + ω₂) - (a₁ - a₂) * ω₁ = -c * Ω - δ * s := by
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  ring

/-- **Step 1(b) (Ordered Euclidean Depth Exponent — Complex):**
Identical algebraic identity for complex on-shell energies `ω₁, ω₂ : ℂ`. -/
theorem sec6_ordered_depth_exponent_complex (c s : ℝ) (ω₁ ω₂ : ℂ) :
    let a₁ : ℂ := ((c + s / 2 : ℝ) : ℂ)
    let a₂ : ℂ := ((c - s / 2 : ℝ) : ℂ)
    let Ω : ℂ := ω₁ + ω₂
    let δ : ℂ := (ω₁ - ω₂) / 2
    (-a₂) * (ω₁ + ω₂) - (a₁ - a₂) * ω₁ = -(c : ℂ) * Ω - δ * (s : ℂ) := by
  dsimp only
  push_cast
  ring

/-- **Step 2 (Section 6.2 Energy-Window Containment):**
On the retained transfer region `|e₁ + e₂ - 2 m| < h` (`h > 0`) with odd one-spin gap
`m - h ≤ e₁` and `m ≤ e₂`, both energies satisfy `e₁, e₂ ∈ [m - h, m + 2 h] ⊆ (m - 2 h, m + 3 h)`. -/
theorem sec6_energy_window_containment (m h e₁ e₂ : ℝ) (hh : 0 < h)
    (hsum : |e₁ + e₂ - 2 * m| < h) (he₁ : m - h ≤ e₁) (he₂ : m ≤ e₂) :
    e₁ ∈ Set.Icc (m - h) (m + 2 * h) ∧
    e₂ ∈ Set.Icc (m - h) (m + 2 * h) ∧
    e₁ ∈ Set.Ioo (m - 2 * h) (m + 3 * h) ∧
    e₂ ∈ Set.Ioo (m - 2 * h) (m + 3 * h) := by
  have hsum_hi : e₁ + e₂ < 2 * m + h := by linarith [(abs_lt.mp hsum).2]
  exact ⟨⟨he₁, by linarith⟩, ⟨by linarith, by linarith⟩,
         ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Helper: Cook's method forward (`τ → +∞`) convergence and explicit `C / (1 + τ)` tail bound
on `[0, ∞)` in a complete real normed space. -/
private lemma cook_forward_convergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (u u' : ℝ → E) (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀ τ : ℝ, HasDerivAt u (u' τ) τ)
    (hint : ∀ a b : ℝ, IntervalIntegrable u' volume a b)
    (hbound : ∀ τ : ℝ, 0 ≤ τ → ‖u' τ‖ ≤ C / (1 + τ) ^ 2) :
    ∃ u_out : E,
      Tendsto u atTop (nhds u_out) ∧
      ∀ τ : ℝ, 0 ≤ τ → ‖u τ - u_out‖ ≤ C / (1 + τ) := by
  -- Antiderivative of `C / (1 + τ)^2` on `[a, b]` (`0 ≤ a ≤ b`) is `-C / (1 + τ)`
  have hdiff_bound : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ‖u b - u a‖ ≤ C / (1 + a) - C / (1 + b) := by
    intro a b ha hab
    have hftc : (∫ τ in a..b, u' τ) = u b - u a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hderiv τ) (hint a b)
    have hanti : ∀ τ ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ => -C / (1 + s)) (C / (1 + τ) ^ 2) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le hab] at hτ
      have h1τ : 0 < 1 + τ := by linarith [hτ.1]
      have hden : HasDerivAt (fun s : ℝ => 1 + s) 1 τ := by
        simpa using (hasDerivAt_id τ).const_add (1 : ℝ)
      have hq := (hasDerivAt_const τ (-C)).div hden h1τ.ne'
      convert hq using 1
      field_simp [h1τ.ne']; ring
    have hcont_rhs : ContinuousOn (fun τ : ℝ => C / (1 + τ) ^ 2) (Set.uIcc a b) := by
      refine continuousOn_const.div (by fun_prop) fun τ hτ => ?_
      rw [Set.uIcc_of_le hab] at hτ
      exact pow_ne_zero 2 (by linarith [hτ.1])
    have hint_rhs : IntervalIntegrable (fun τ : ℝ => C / (1 + τ) ^ 2) volume a b :=
      hcont_rhs.intervalIntegrable
    have hrhs_val : (∫ τ in a..b, C / (1 + τ) ^ 2) = C / (1 + a) - C / (1 + b) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hint_rhs]
      ring
    rw [← hftc, ← hrhs_val]
    exact intervalIntegral.norm_integral_le_of_norm_le hab
      (ae_of_all _ fun τ hτ => hbound τ (le_trans ha (le_of_lt hτ.1))) hint_rhs
  have hdiff_le : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ‖u b - u a‖ ≤ C / (1 + a) := fun a b ha hab => by
    have h1 := hdiff_bound a b ha hab
    have hb_nn : 0 ≤ C / (1 + b) := div_nonneg hC (by linarith)
    linarith
  -- Show `u` is Cauchy along `atTop`
  have hcauchy : Cauchy (Filter.map u atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    let T : ℝ := max 0 (C / ε)
    have hT_nn : 0 ≤ T := le_max_left 0 (C / ε)
    refine ⟨u '' Set.Ici T, Filter.image_mem_map (Ici_mem_atTop T), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [dist_eq_norm]
    have hCT : C / (1 + T) < ε := by
      have h1T : 0 < 1 + T := by linarith
      rw [div_lt_iff₀ h1T]
      have hC_le : C ≤ ε * T := by
        have h1 : C / ε ≤ T := le_max_right 0 (C / ε)
        have h2 := (div_le_iff₀ hε).mp h1
        linarith
      linarith
    rcases le_total a b with hab | hba
    · calc ‖u a - u b‖ = ‖u b - u a‖ := norm_sub_rev _ _
        _ ≤ C / (1 + a) := hdiff_le a b (le_trans hT_nn ha) hab
        _ ≤ C / (1 + T) := div_le_div_of_nonneg_left hC (by linarith) (by linarith [Set.mem_Ici.mp ha])
        _ < ε := hCT
    · calc ‖u a - u b‖ ≤ C / (1 + b) := hdiff_le b a (le_trans hT_nn hb) hba
        _ ≤ C / (1 + T) := div_le_div_of_nonneg_left hC (by linarith) (by linarith [Set.mem_Ici.mp hb])
        _ < ε := hCT
  obtain ⟨u_out, hu_lim⟩ := CompleteSpace.complete hcauchy
  have hu_lim' : Tendsto u atTop (nhds u_out) := hu_lim
  refine ⟨u_out, hu_lim', fun τ hτ => ?_⟩
  have hlim_norm : Tendsto (fun b : ℝ => ‖u b - u τ‖) atTop (nhds ‖u_out - u τ‖) :=
    (hu_lim'.sub tendsto_const_nhds).norm
  have hle : ‖u_out - u τ‖ ≤ C / (1 + τ) :=
    le_of_tendsto hlim_norm ((eventually_ge_atTop τ).mono fun b hb => hdiff_le τ b hτ hb)
  rwa [norm_sub_rev]

/-- **Step 3 (Cook's Method Two-Sided Norm Convergence in a Complete Normed Space):**
If `u : ℝ → E` is differentiable with `IntervalIntegrable` derivative satisfying
`‖u' τ‖ ≤ C / (1 + |τ|) ^ 2` for all `τ : ℝ` (`0 ≤ C`), then both outgoing (`τ → +∞`) and
incoming (`τ → -∞`) limits `u_out, u_in : E` exist in norm with explicit `C / (1 + |τ|)` tails. -/
theorem sec6_cook_norm_convergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (u u' : ℝ → E) (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀ τ : ℝ, HasDerivAt u (u' τ) τ)
    (hint : ∀ a b : ℝ, IntervalIntegrable u' volume a b)
    (hbound : ∀ τ : ℝ, ‖u' τ‖ ≤ C / (1 + |τ|) ^ 2) :
    ∃ u_out u_in : E,
      Tendsto u atTop (nhds u_out) ∧
      Tendsto u atBot (nhds u_in) ∧
      (∀ τ : ℝ, 0 ≤ τ → ‖u τ - u_out‖ ≤ C / (1 + τ)) ∧
      (∀ τ : ℝ, 0 ≤ τ → ‖u (-τ) - u_in‖ ≤ C / (1 + τ)) := by
  obtain ⟨u_out, hout_lim, hout_tail⟩ := cook_forward_convergence u u' C hC hderiv hint
    (fun τ hτ => by simpa [abs_of_nonneg hτ] using hbound τ)
  -- Apply forward Cook convergence to `v(τ) = u(-τ)` with `v'(τ) = -u'(-τ)`
  have hv_deriv : ∀ τ : ℝ, HasDerivAt (fun s => u (-s)) (-u' (-τ)) τ := fun τ => by
    have h1 : HasDerivAt (fun s => u (-s)) ((-1 : ℝ) • u' (-τ)) τ :=
      (hderiv (-τ)).scomp τ (hasDerivAt_id τ).neg
    rwa [neg_one_smul] at h1
  have hv_int : ∀ a b : ℝ, IntervalIntegrable (fun s => -u' (-s)) volume a b := by
    have hneg_Ioo : ∀ x y : ℝ, IntegrableOn u' (Set.Ioo (-y) (-x)) volume →
        IntegrableOn (fun s => u' (-s)) (Set.Ioo x y) volume := by
      intro x y hxy
      have hpre : (fun s : ℝ => -s) ⁻¹' Set.Ioo (-y) (-x) = Set.Ioo x y := by
        ext s; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
        (s := Set.Ioo (-y) (-x)) measurableSet_Ioo
      rw [hpre] at hmp
      exact hmp.integrable_comp_of_integrable hxy
    intro a b
    have hpos : IntervalIntegrable (fun s => u' (-s)) volume a b := by
      rcases le_total a b with hab | hba
      · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
        exact hneg_Ioo a b ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp (hint (-b) (-a)))
      · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hba).mpr
          (hneg_Ioo b a ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp (hint (-a) (-b))))).symm
    exact hpos.neg
  have hv_bound : ∀ τ : ℝ, 0 ≤ τ → ‖-u' (-τ)‖ ≤ C / (1 + τ) ^ 2 := fun τ hτ => by
    rw [norm_neg]
    simpa [abs_neg, abs_of_nonneg hτ] using hbound (-τ)
  obtain ⟨u_in, hin_lim_v, hin_tail⟩ := cook_forward_convergence (fun s => u (-s))
    (fun s => -u' (-s)) C hC hv_deriv hv_int hv_bound
  have hin_lim : Tendsto u atBot (nhds u_in) := by
    have hcomp := hin_lim_v.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using hcomp
  exact ⟨u_out, u_in, hout_lim, hin_lim, hout_tail, hin_tail⟩

/-- **Step 4 (Combined Commutator + Cook Convergence for Section 6.2 `lem_lszsource`):**
If `evolved τ - retained τ → 0` in norm as `τ → ±∞` (e.g. from the commutator bound
`O_N((1 + |τ|)^{-N})`) and `retained` satisfies Cook's derivative bound `‖retained' τ‖ ≤ C / (1 + |τ|) ^ 2`,
then `evolved` converges in norm to the exact same outgoing/incoming limits `u_out, u_in` as `retained`. -/
theorem sec6_lszsource_from_cook_and_commutator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (evolved retained retained' : ℝ → E) (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀ τ : ℝ, HasDerivAt retained (retained' τ) τ)
    (hint : ∀ a b : ℝ, IntervalIntegrable retained' volume a b)
    (hbound : ∀ τ : ℝ, ‖retained' τ‖ ≤ C / (1 + |τ|) ^ 2)
    (hcomm_top : Tendsto (fun τ : ℝ => ‖evolved τ - retained τ‖) atTop (nhds 0))
    (hcomm_bot : Tendsto (fun τ : ℝ => ‖evolved τ - retained τ‖) atBot (nhds 0)) :
    ∃ u_out u_in : E,
      Tendsto (fun τ : ℝ => ‖retained τ - u_out‖) atTop (nhds 0) ∧
      Tendsto (fun τ : ℝ => ‖retained τ - u_in‖) atBot (nhds 0) ∧
      Tendsto (fun τ : ℝ => ‖evolved τ - u_out‖) atTop (nhds 0) ∧
      Tendsto (fun τ : ℝ => ‖evolved τ - u_in‖) atBot (nhds 0) := by
  obtain ⟨u_out, u_in, hout_lim, hin_lim, _, _⟩ :=
    sec6_cook_norm_convergence retained retained' C hC hderiv hint hbound
  have hret_top : Tendsto (fun τ : ℝ => ‖retained τ - u_out‖) atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hout_lim
  have hret_bot : Tendsto (fun τ : ℝ => ‖retained τ - u_in‖) atBot (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hin_lim
  refine ⟨u_out, u_in, hret_top, hret_bot, ?_, ?_⟩
  · refine squeeze_zero (fun _ => norm_nonneg _) (fun τ => ?_)
      (by simpa using hcomm_top.add hret_top)
    have hsplit : evolved τ - u_out = (evolved τ - retained τ) + (retained τ - u_out) := by abel
    rw [hsplit]
    exact norm_add_le _ _
  · refine squeeze_zero (fun _ => norm_nonneg _) (fun τ => ?_)
      (by simpa using hcomm_bot.add hret_bot)
    have hsplit : evolved τ - u_in = (evolved τ - retained τ) + (retained τ - u_in) := by abel
    rw [hsplit]
    exact norm_add_le _ _

end

end IsingNontrivialScattering.Proofs
