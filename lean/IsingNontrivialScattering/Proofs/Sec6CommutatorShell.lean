-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
public import IsingNontrivialScattering.Proofs.Sec6CookSource

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Section 6.2: Ordered Energy Window, Commutator/Shell-Replacement Decay & Joint Cook Continuity -/

/-- Ordered cutoff energy-window isolation: for `0 < h < m / 4`, whenever `e₁ ≥ m - h`,
`e₁ + e₂ ≤ 2m + h`, and `e₂ ≥ m`, BOTH individual energies lie in `[m - h, m + 2h] ⊂ (m - 2h, m + 3h)`. -/
theorem sec6_ordered_window_shell_isolation
    (m h e₁ e₂ : ℝ) (hh : 0 < h)
    (he₁ : m - h ≤ e₁) (hsum : e₁ + e₂ ≤ 2 * m + h) (he₂ : m ≤ e₂) :
    e₁ ∈ Set.Icc (m - h) (m + 2 * h) ∧
    e₂ ∈ Set.Icc (m - h) (m + 2 * h) ∧
    e₁ ∈ Set.Ioo (m - 2 * h) (m + 3 * h) ∧
    e₂ ∈ Set.Ioo (m - 2 * h) (m + 3 * h) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- A curve bounded by `C / (1 + |τ|) ^ 2` tends to `0` in norm along any filter on which
`|τ| → ∞`. -/
private lemma norm_tendsto_zero_of_cook_bound {State : Type*} [NormedAddCommGroup State]
    {l : Filter ℝ} (hl : Tendsto (fun τ : ℝ => |τ|) l atTop)
    (v : ℝ → State) (C : ℝ) (hC : 0 ≤ C) (hv : ∀ τ : ℝ, ‖v τ‖ ≤ C / (1 + |τ|) ^ 2) :
    Tendsto (fun τ : ℝ => ‖v τ‖) l (nhds 0) := by
  have hlim : Tendsto (fun τ : ℝ => C / (1 + |τ|)) l (nhds 0) :=
    (tendsto_atTop_add_const_left l 1 hl).const_div_atTop C
  refine squeeze_zero (fun _ => norm_nonneg _) (fun τ => (hv τ).trans ?_) hlim
  have hone : 1 ≤ 1 + |τ| := by linarith [abs_nonneg τ]
  exact div_le_div_of_nonneg_left hC (by linarith) (le_self_pow₀ hone two_ne_zero)

/-- Commutator and second shell-replacement decay for Section 6.2:
if the difference between the evolved ordered pair and its cut-off state decomposes into a commutator error and a shell-replacement
error each bounded by `C / (1 + |τ|) ^ 2`, then its norm tends to `0` as `τ → +∞` and `τ → -∞`. -/
theorem sec6_commutator_and_shell_replacement_tendsto
    {State : Type*} [NormedAddCommGroup State]
    (evolved retained commErr shellErr : ℝ → State)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hsplit : ∀ τ : ℝ, evolved τ - retained τ = commErr τ + shellErr τ)
    (hcomm : ∀ τ : ℝ, ‖commErr τ‖ ≤ C₁ / (1 + |τ|) ^ 2)
    (hshell : ∀ τ : ℝ, ‖shellErr τ‖ ≤ C₂ / (1 + |τ|) ^ 2) :
    Tendsto (fun τ : ℝ => ‖evolved τ - retained τ‖) atTop (nhds 0) ∧
    Tendsto (fun τ : ℝ => ‖evolved τ - retained τ‖) atBot (nhds 0) := by
  have hbound : ∀ τ : ℝ, ‖evolved τ - retained τ‖ ≤ (C₁ + C₂) / (1 + |τ|) ^ 2 := fun τ => by
    rw [hsplit τ, add_div]
    exact (norm_add_le _ _).trans (add_le_add (hcomm τ) (hshell τ))
  exact ⟨norm_tendsto_zero_of_cook_bound tendsto_abs_atTop_atTop _ _ (add_nonneg hC₁ hC₂) hbound,
    norm_tendsto_zero_of_cook_bound tendsto_abs_atBot_atTop _ _ (add_nonneg hC₁ hC₂) hbound⟩

/-- Uniform-in-time bound from Cook's method: the `C / (1 + |τ|)` tails at `τ` and at `0` give
`‖u τ‖ ≤ ‖u 0‖ + 2 * C` for every `τ`. -/
private lemma norm_le_of_cook_bound {State : Type*} [NormedAddCommGroup State] [NormedSpace ℝ State]
    [CompleteSpace State] (u u' : ℝ → State) (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀ τ : ℝ, HasDerivAt u (u' τ) τ)
    (hint : ∀ a b : ℝ, IntervalIntegrable u' volume a b)
    (hbound : ∀ τ : ℝ, ‖u' τ‖ ≤ C / (1 + |τ|) ^ 2) (τ : ℝ) :
    ‖u τ‖ ≤ ‖u 0‖ + 2 * C := by
  obtain ⟨u_out, u_in, -, -, hout, hin⟩ :=
    Proofs.sec6_cook_norm_convergence u u' C hC hderiv hint hbound
  have htail : ∀ σ : ℝ, 0 ≤ σ → C / (1 + σ) ≤ C := fun σ hσ =>
    div_le_self hC (by linarith)
  have hcombine : ∀ w : State, ‖u τ - w‖ ≤ C → ‖u 0 - w‖ ≤ C → ‖u τ‖ ≤ ‖u 0‖ + 2 * C := by
    intro w hτw h0w
    have hsplit : u τ = u 0 + (u τ - w) - (u 0 - w) := by abel
    have h1 := norm_sub_le (u 0 + (u τ - w)) (u 0 - w)
    have h2 := norm_add_le (u 0) (u τ - w)
    rw [← hsplit] at h1
    linarith
  rcases le_total 0 τ with hτ | hτ
  · exact hcombine u_out ((hout τ hτ).trans (htail τ hτ)) ((hout 0 le_rfl).trans (htail 0 le_rfl))
  · have hneg : 0 ≤ -τ := by linarith
    refine hcombine u_in ?_ ?_
    · simpa using (hin (-τ) hneg).trans (htail (-τ) hneg)
    · simpa using (hin 0 le_rfl).trans (htail 0 le_rfl)

/-- Density step: if `U τ` and `W` are subtractive and bounded by a common multiple of the seminorm
`p`, uniformly in `τ`, then convergence `U τ g → W g` on a `p`-dense set extends to all profiles. -/
private lemma tendsto_of_dense_of_uniform_bound {Profile State : Type*}
    [AddCommGroup Profile] [NormedAddCommGroup State] {l : Filter ℝ}
    (p : Profile → ℝ) (U : ℝ → Profile → State) (W : Profile → State)
    (hU_sub : ∀ τ f g, U τ (f - g) = U τ f - U τ g)
    (hW_sub : ∀ f g, W (f - g) = W f - W g)
    (K C_W : ℝ) (hK : 0 ≤ K) (hCW : 0 ≤ C_W)
    (hU_bd : ∀ τ f, ‖U τ f‖ ≤ K * p f) (hW_bd : ∀ f, ‖W f‖ ≤ C_W * p f)
    (D : Set Profile) (hD_dense : ∀ f : Profile, ∀ ε > 0, ∃ g ∈ D, p (f - g) < ε)
    (hD : ∀ g ∈ D, Tendsto (fun τ => U τ g) l (nhds (W g))) (f : Profile) :
    Tendsto (fun τ => U τ f) l (nhds (W f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hM : 0 < K + C_W + 1 := by linarith
  obtain ⟨g, hgD, hg⟩ := hD_dense f (ε / 2 / (K + C_W + 1)) (by positivity)
  have hsmall : (K + C_W) * p (f - g) ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hg.le (add_nonneg hK hCW)
    have h2 : (K + C_W) * (ε / 2 / (K + C_W + 1)) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hM]
      nlinarith
    exact h1.trans h2
  filter_upwards [Metric.tendsto_nhds.mp (hD g hgD) (ε / 2) (by positivity)] with τ hτ
  rw [dist_eq_norm] at hτ ⊢
  have hsplit : U τ f - W f = U τ (f - g) + (U τ g - W g) - W (f - g) := by
    rw [hU_sub, hW_sub]
    abel
  have h1 := norm_sub_le (U τ (f - g) + (U τ g - W g)) (W (f - g))
  have h2 := norm_add_le (U τ (f - g)) (U τ g - W g)
  rw [← hsplit] at h1
  linarith [hU_bd τ (f - g), hW_bd (f - g)]

/-- Continuous extension of two-sided Cook limits from a dense tensor-product subspace `D` to
all joint profiles under a uniform seminorm-controlled Cook derivative bound `C * p f / (1 + |τ|)²`:
every joint profile has two-sided Cook limits `u_out f, u_in f`, and if the limit agrees with a
`p`-continuous linear map `W_out` (resp. `W_in`) on `D`, it agrees with `W_out` (resp. `W_in`)
on ALL joint profiles. -/
theorem sec6_joint_cook_continuous_extension
    {Profile State : Type*}
    [AddCommGroup Profile] [Module ℝ Profile]
    [NormedAddCommGroup State] [NormedSpace ℝ State] [CompleteSpace State]
    (p : Profile → ℝ) (hp_nonneg : ∀ f, 0 ≤ p f)
    (U dU : ℝ → Profile → State)
    (hU_sub : ∀ τ f g, U τ (f - g) = U τ f - U τ g)
    (hdU_deriv : ∀ f τ, HasDerivAt (fun t => U t f) (dU τ f) τ)
    (hdU_int : ∀ f a b, IntervalIntegrable (fun t => dU t f) volume a b)
    (C₀ C₁ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hU0_bd : ∀ f, ‖U 0 f‖ ≤ C₀ * p f)
    (hdU_bd : ∀ f τ, ‖dU τ f‖ ≤ C₁ * p f / (1 + |τ|) ^ 2)
    (W_out W_in : Profile → State)
    (hW_out_sub : ∀ f g, W_out (f - g) = W_out f - W_out g)
    (hW_in_sub : ∀ f g, W_in (f - g) = W_in f - W_in g)
    (C_W : ℝ) (hCW : 0 ≤ C_W)
    (hW_out_bd : ∀ f, ‖W_out f‖ ≤ C_W * p f)
    (hW_in_bd : ∀ f, ‖W_in f‖ ≤ C_W * p f)
    (D : Set Profile)
    (hD_dense : ∀ f : Profile, ∀ ε > 0, ∃ g ∈ D, p (f - g) < ε)
    (hD_out : ∀ g ∈ D, Tendsto (fun τ => U τ g) atTop (nhds (W_out g)))
    (hD_in : ∀ g ∈ D, Tendsto (fun τ => U τ g) atBot (nhds (W_in g))) :
    ∀ f : Profile,
      Tendsto (fun τ => U τ f) atTop (nhds (W_out f)) ∧
      Tendsto (fun τ => U τ f) atBot (nhds (W_in f)) := by
  have hU_bd : ∀ τ f, ‖U τ f‖ ≤ (C₀ + 2 * C₁) * p f := fun τ f => by
    have h := norm_le_of_cook_bound (fun t => U t f) (fun t => dU t f) (C₁ * p f)
      (mul_nonneg hC₁ (hp_nonneg f)) (hdU_deriv f) (hdU_int f) (hdU_bd f) τ
    linarith [hU0_bd f]
  have hK : 0 ≤ C₀ + 2 * C₁ := by linarith
  exact fun f =>
    ⟨tendsto_of_dense_of_uniform_bound p U W_out hU_sub hW_out_sub _ C_W hK hCW hU_bd hW_out_bd
      D hD_dense hD_out f,
    tendsto_of_dense_of_uniform_bound p U W_in hU_sub hW_in_sub _ C_W hK hCW hU_bd hW_in_bd
      D hD_dense hD_in f⟩

end
end IsingNontrivialScattering
