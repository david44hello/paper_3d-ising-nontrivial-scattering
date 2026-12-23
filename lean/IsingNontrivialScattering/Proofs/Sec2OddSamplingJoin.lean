-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingNontrivialScattering.Defs.Core
public import IsingNontrivialScattering.Defs.PaperInterfaces
import IsingNontrivialScattering.Proofs.Sec2OddSampling
import IsingNontrivialScattering.Proofs.Sec2OddPacketApprox
import IsingNontrivialScattering.Proofs.Sec2OddSamplingComplete
import IsingNontrivialScattering.Proofs.Sec2TorusOddBlockGram
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace IsingNontrivialScattering
noncomputable section

open scoped BigOperators Matrix
open Filter Topology MeasureTheory

/-! ### Section 2.2: Derivation of the Odd Sampling Bound from `OddRowLimit` -/

private lemma isolated_of_finite_below_aux (spec : Set ℝ) (y₀ μ : ℝ) (hμ : μ < y₀)
    (hfin : (spec ∩ Set.Iio y₀).Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ' ∈ spec, |μ' - μ| < δ → μ' = μ := by
  have hopen : IsOpen ((spec ∩ Set.Iio y₀) \ {μ})ᶜ :=
    (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen μ (fun hmem => hmem.2 rfl)
  refine ⟨min ε (y₀ - μ), lt_min hε (sub_pos.mpr hμ), fun μ' hμ' hdist => ?_⟩
  by_contra hne
  have hbelow : μ' < y₀ := by
    have hgap := (le_abs_self (μ' - μ)).trans_lt (hdist.trans_le (min_le_right _ _))
    linarith
  have hnear : μ' ∈ Metric.ball μ ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hdist.trans_le (min_le_left _ _)
  exact hball hnear ⟨⟨hμ', hbelow⟩, hne⟩

private lemma infinite_below_or_infinite_mult_aux (spec : Set ℝ) (mult : ℝ → ℕ∞) (b b' : ℝ)
    (hbb' : b < b') (hnot_fin : ¬ FiniteIsolatedShells spec mult b) :
    (spec ∩ Set.Iio b').Infinite ∨ ∃ μ ∈ spec, μ ≤ b ∧ mult μ = ⊤ := by
  by_contra hcon
  rw [not_or, Set.not_infinite] at hcon
  obtain ⟨hfin, hmult⟩ := hcon
  refine hnot_fin ⟨hfin.subset fun μ hμ => ⟨hμ.1, lt_of_le_of_lt hμ.2 hbb'⟩, fun μ hμ => ⟨?_, ?_⟩⟩
  · exact isolated_of_finite_below_aux spec b' μ (lt_of_le_of_lt hμ.2 hbb') hfin
  · exact lt_top_iff_ne_top.mpr fun htop => hmult ⟨μ, hμ.1, hμ.2, htop⟩

/-- Extract `m_pack` orthonormal vectors in `O.K_re ∩ O.massSub (Set.Iic b')` whenever
`¬ FiniteIsolatedShells S.oddSpec S.oddMult b` and `b < b'`. -/
private lemma extract_orthonormal_mass_vectors (S : OddSpectrumSystem) (O : OddRowLimit S)
    (b b' : ℝ) (hbb' : b < b') (hnot : ¬ FiniteIsolatedShells S.oddSpec S.oddMult b)
    (m_pack : ℕ) :
    ∃ κ : Fin m_pack → O.K,
      (∀ r, κ r ∈ O.K_re ∧ κ r ∈ O.massSub (Set.Iic b')) ∧
      (∀ r₁ r₂, inner ℂ (κ r₁) (κ r₂) = if r₁ = r₂ then 1 else 0) := by
  classical
  rcases infinite_below_or_infinite_mult_aux S.oddSpec S.oddMult b b' hbb' hnot with
    hinf | ⟨μ, hμ, hμb, htop⟩
  · obtain ⟨T, hT_sub, hT_card⟩ := hinf.exists_subset_card_eq m_pack
    let eT : Fin m_pack ≃ T := (T.equivFinOfCardEq hT_card).symm
    let μ_of : Fin m_pack → ℝ := fun r => (eT r).1
    have hμ_mem : ∀ r, μ_of r ∈ S.oddSpec ∧ μ_of r < b' := fun r => hT_sub (eT r).2
    have hμ_inj : Function.Injective μ_of := fun r₁ r₂ h => eT.injective (Subtype.ext h)
    have hδ_exists : ∀ r : Fin m_pack, ∃ δ : ℝ, 0 < δ ∧ μ_of r + δ ≤ b' ∧
        ∀ r', r' ≠ r → 2 * δ ≤ |μ_of r' - μ_of r| := by
      intro r
      let diffs : Finset ℝ :=
        (Finset.univ.erase r).image (fun r' => |μ_of r' - μ_of r| / 2)
      let δ_sep : ℝ := if hne : diffs.Nonempty then diffs.min' hne else 1
      have hδ_sep_pos : 0 < δ_sep := by
        dsimp only [δ_sep]
        split_ifs with hne
        · rw [Finset.lt_min'_iff]
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨r', hr', rfl⟩
          have hne' : μ_of r' ≠ μ_of r := fun h => (Finset.ne_of_mem_erase hr') (hμ_inj h)
          have hpos : 0 < |μ_of r' - μ_of r| := abs_pos.mpr (sub_ne_zero.mpr hne')
          linarith
        · exact zero_lt_one
      refine ⟨min (b' - μ_of r) δ_sep, lt_min (by linarith [(hμ_mem r).2]) hδ_sep_pos,
        by linarith [min_le_left (b' - μ_of r) δ_sep], fun r' hr' => ?_⟩
      have hmem : |μ_of r' - μ_of r| / 2 ∈ diffs :=
        Finset.mem_image.mpr ⟨r', Finset.mem_erase.mpr ⟨hr', Finset.mem_univ r'⟩, rfl⟩
      have hne : diffs.Nonempty := ⟨_, hmem⟩
      have hle : δ_sep ≤ |μ_of r' - μ_of r| / 2 := by
        dsimp only [δ_sep]; rw [dite_eq_left hne]; exact Finset.min'_le diffs _ hmem
      linarith [min_le_right (b' - μ_of r) δ_sep]
    choose δ hδ_pos hδ_top hδ_sep using hδ_exists
    have hκ_ex : ∀ r : Fin m_pack,
        ∃ κ ∈ O.K_re, κ ∈ O.massSub (Set.Ioo (μ_of r - δ r) (μ_of r + δ r)) ∧ ‖κ‖ = 1 :=
      fun r => O.hmassSub_support (μ_of r) (hμ_mem r).1 (δ r) (hδ_pos r)
    choose κ hκ_re hκ_sub hκ_norm using hκ_ex
    refine ⟨κ, fun r => ⟨hκ_re r, O.hmassSub_mono (fun x hx => le_trans hx.2.le (hδ_top r)) (hκ_sub r)⟩,
      fun r₁ r₂ => ?_⟩
    by_cases h : r₁ = r₂
    · subst h
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, hκ_norm r₁]
      simp
    · rw [ite_eq_right h]
      have hdisj : Disjoint (Set.Ioo (μ_of r₁ - δ r₁) (μ_of r₁ + δ r₁))
          (Set.Ioo (μ_of r₂ - δ r₂) (μ_of r₂ + δ r₂)) := by
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        have h1 := hδ_sep r₁ r₂ (Ne.symm h)
        have h2 := hδ_sep r₂ r₁ h
        rw [abs_sub_comm] at h2
        rcases le_or_gt (μ_of r₁) (μ_of r₂) with hle | hgt
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h1 h2
          linarith [hx₁.2, hx₂.1]
        · rw [abs_of_neg (sub_neg.mpr hgt), neg_sub] at h1 h2
          linarith [hx₁.1, hx₂.2]
      exact O.hmassSub_orth hdisj (κ r₁) (hκ_sub r₁) (κ r₂) (hκ_sub r₂)
  · obtain ⟨e, he_mem, he_orth⟩ := O.hmassSub_mult μ hμ m_pack (htop ▸ le_top)
    refine ⟨e, fun r => ⟨(he_mem r).1,
      O.hmassSub_mono ((Set.singleton_subset_iff (s := Set.Iic b')).mpr (le_trans hμb hbb'.le)) (he_mem r).2⟩, he_orth⟩

private lemma sum_abs_eig_congr {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    ∑ i : Fin N, |hA.eigenvalues i| = ∑ i : Fin N, |hB.eigenvalues i| := by
  subst h; rfl

private lemma odd_sampling_step_at_R (S : OddSpectrumSystem) (O : OddRowLimit S)
    {y y₀ b' a α β_g ε c C_lat c_lat : ℝ} {n j m_pack : ℕ}
    (ha : 0 < a) (hb'_pos : 0 < b') (hy₀_pos : 0 < y₀) (hab'_eq : b' ^ 2 + 2 * a ^ 2 ≤ y₀ ^ 2)
    (hα_def : α = Real.exp (-y₀)) (hβ_def : β_g = Real.exp (-y))
    (hε_pos : 0 < ε) (hε_le_half : ε ≤ 1 / 2)
    (hc_le : c ≤ α - β_g - 4 * ε - (1 + β_g) * (4 * ε))
    (hClat_nn : 0 ≤ C_lat) (hn : 1 ≤ n)
    (κ : Fin m_pack → O.K)
    (hκ_sub : ∀ r, κ r ∈ O.massSub (Set.Iic b'))
    (hκ_orth : ∀ r₁ r₂, inner ℂ (κ r₁) (κ r₂) = if r₁ = r₂ then 1 else 0)
    (v : Fin m_pack → O.H_C)
    (hvD : ∀ r, v r ∈ O.D_cyl) (hv_odd : ∀ r, O.J_C (v r) = -(v r))
    (hv_dist : ∀ r, ‖v r - O.embed a ha (κ r)‖ ≤ ε)
    (R : ℝ) (hR_ge1 : 1 ≤ R)
    (hdec_le : Real.sqrt ((n * 4 ^ j : ℕ) : ℝ) * (C_lat * Real.exp (-c_lat * ((2 ^ j : ℕ) : ℝ))) ≤ ε)
    (hR0 : ∀ (r₁ r₂ : Fin m_pack) (x x' : Vec2),
      |x.1| ≤ ((2 ^ j : ℕ) : ℝ) / 8 → |x.2| ≤ ((2 ^ j : ℕ) : ℝ) / 8 →
      |x'.1| ≤ ((2 ^ j : ℕ) : ℝ) / 8 → |x'.2| ≤ ((2 ^ j : ℕ) : ℝ) / 8 →
      ‖((O.rowVec (v r₁) x j R ⬝ᵥ O.rowVec (v r₂) x' j R : ℝ) : ℂ) -
        inner ℂ (O.U x (v r₁)) (O.U x' (v r₂))‖ ≤ C_lat * Real.exp (-c_lat * ((2 ^ j : ℕ) : ℝ)))
    (hR1 : ∀ (r : Fin m_pack) (x : Vec2),
      |x.1| ≤ ((2 ^ j : ℕ) : ℝ) / 8 → |x.2| ≤ ((2 ^ j : ℕ) : ℝ) / 8 →
      ‖((torusReflectedCorr (Nat.floor R * 2 ^ j) (Nat.floor R * 2 ^ j) (Nat.floor R) (S.β R) (O.rowVec (v r) x j R) : ℝ) : ℂ) -
        inner ℂ (O.U x (v r)) (O.heatOp 1 (O.U x (v r)))‖ ≤ C_lat * Real.exp (-c_lat * ((2 ^ j : ℕ) : ℝ)))
    (K_w : ℕ)
    (hbox : ∀ m : Fin (2 * K_w + 1) × Fin (2 * K_w + 1),
      |(Real.pi / a) * (((m.1 : ℕ) : ℝ) - (K_w : ℝ))| ≤ ((2 ^ j : ℕ) : ℝ) / 8 ∧
      |(Real.pi / a) * (((m.2 : ℕ) : ℝ) - (K_w : ℝ))| ≤ ((2 ^ j : ℕ) : ℝ) / 8)
    (colEmb : Fin (n * 4 ^ j) ↪ Fin m_pack × (Fin (2 * K_w + 1) × Fin (2 * K_w + 1))) :
    let R_nat := Nat.floor R; let w := 2 ^ j
    ∃ (M : ℕ) (A : Matrix (Fin M) (Fin (n * 4 ^ j)) ℂ) (L : Finset (Fin M)) (μ : Fin M → ℝ) (β : ℝ),
      (∀ k, 0 ≤ μ k) ∧ (∀ k, μ k ≤ 1) ∧ (∀ k, k ∉ L → μ k ≤ β) ∧ 0 ≤ β ∧
      (L.card : ℝ) ≤ (oddCountFin (@torusSpecParity (R_nat * w) (R_nat * w) (S.β R))
        (torusSpecEnergy R_nat (R_nat * w) (R_nat * w) (S.β R)) y : ℝ) ∧
      let G := A.conjTranspose * A; let D := A.conjTranspose * Matrix.diagonal (fun k => (μ k : ℂ)) * A
      have hHerm : (G - 1).IsHermitian := (Matrix.isHermitian_conjTranspose_mul_self A).sub Matrix.isHermitian_one
      c * ((n * 4 ^ j : ℕ) : ℝ) ≤ (D.trace).re - β * (G.trace).re - ∑ i : Fin (n * 4 ^ j), |hHerm.eigenvalues i| := by
  classical
  set R_nat : ℕ := Nat.floor R
  set w : ℕ := 2 ^ j
  set N : ℕ := n * 4 ^ j
  have hRn : 1 ≤ R_nat := Nat.le_floor (by simpa using hR_ge1)
  have hβ_pos : 0 < β_g := hβ_def ▸ Real.exp_pos _
  let siteOf : Fin (2 * K_w + 1) × Fin (2 * K_w + 1) → ℤ × ℤ :=
    fun m => (((m.1 : ℕ) : ℤ) - (K_w : ℤ), ((m.2 : ℕ) : ℤ) - (K_w : ℤ))
  have hsite_inj : Function.Injective siteOf := by
    intro m₁ m₂ h
    have h1 : ((m₁.1 : ℕ) : ℤ) = ((m₂.1 : ℕ) : ℤ) := by
      have := congrArg Prod.fst h; dsimp only [siteOf] at this; linarith
    have h2 : ((m₁.2 : ℕ) : ℤ) = ((m₂.2 : ℕ) : ℤ) := by
      have := congrArg Prod.snd h; dsimp only [siteOf] at this; linarith
    exact Prod.ext (Fin.ext (Int.ofNat.inj h1)) (Fin.ext (Int.ofNat.inj h2))
  let posOf : Fin (2 * K_w + 1) × Fin (2 * K_w + 1) → Vec2 :=
    fun m => (Real.pi / a * ((siteOf m).1 : ℝ), Real.pi / a * ((siteOf m).2 : ℝ))
  have hpos_box : ∀ m, |(posOf m).1| ≤ (w : ℝ) / 8 ∧ |(posOf m).2| ≤ (w : ℝ) / 8 := fun m => by
    have hb := hbox m; dsimp only [posOf, siteOf]
    simpa only [Int.cast_sub, Int.cast_natCast] using hb
  let rOf : Fin N → Fin m_pack := fun l => (colEmb l).1
  let mOf : Fin N → Fin (2 * K_w + 1) × Fin (2 * K_w + 1) := fun l => (colEmb l).2
  let xOf : Fin N → Vec2 := fun l => posOf (mOf l)
  let U_col : Fin N → O.H_C := fun l => O.U (xOf l) (O.embed a ha (κ (rOf l)))
  let V_col : Fin N → O.H_C := fun l => O.U (xOf l) (v (rOf l))
  let F_col : Fin N → ((Fin (R_nat * w) × Fin (R_nat * w)) → Bool) → ℝ :=
    fun l => O.rowVec (v (rOf l)) (xOf l) j R
  have hF_odd : ∀ l σ, F_col l (fun p => !σ p) = -F_col l σ := fun l σ =>
    O.hrow_odd (v (rOf l)) (hvD (rOf l)) (hv_odd (rOf l)) (xOf l) j R σ
  have hU_orth : ∀ l₁ l₂ : Fin N, inner ℂ (U_col l₁) (U_col l₂) = if l₁ = l₂ then 1 else 0 := by
    intro l₁ l₂
    dsimp only [U_col]
    rw [O.hembed_inner a ha (xOf l₁) (xOf l₂) (κ (rOf l₁)) (κ (rOf l₂)),
      hκ_orth (rOf l₁) (rOf l₂)]
    have hfour := (sec2_fourier_box_orthonormal_translates a ha).1 (siteOf (mOf l₁)) (siteOf (mOf l₂))
    dsimp only [xOf, posOf]
    rw [hfour]
    by_cases h : l₁ = l₂
    · subst h; simp
    · rw [ite_eq_right h]
      by_cases hr : rOf l₁ = rOf l₂
      · have hm : mOf l₁ ≠ mOf l₂ := fun hm => h (colEmb.injective (Prod.ext hr hm))
        have hs : siteOf (mOf l₁) ≠ siteOf (mOf l₂) := fun hs => hm (hsite_inj hs)
        simp [hs]
      · simp [hr]
  have hU_norm : ∀ l : Fin N, ‖U_col l‖ = 1 := fun l => by
    have h1 := hU_orth l l
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at h1
    have hsq : ‖U_col l‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1)
    nlinarith [norm_nonneg (U_col l)]
  have hVU_dist : ∀ l : Fin N, ‖V_col l - U_col l‖ ≤ ε := fun l => by
    dsimp only [V_col, U_col]
    rw [← O.hU_sub, O.hU_norm]
    exact hv_dist (rOf l)
  obtain ⟨M, emb, A, hE_nn, hA_gram, hA_heat, -⟩ :=
    sec2_torus_odd_block_gram_and_heat (R_nat * w) (R_nat * w) R_nat N
      (Nat.mul_pos hRn Nat.one_le_two_pow) (Nat.mul_pos hRn Nat.one_le_two_pow) hRn
      (S.β R) (S.hβ_pos R) F_col hF_odd
  let μ : Fin M → ℝ := fun k => Real.exp (-torusSpecEnergy R_nat (R_nat * w) (R_nat * w) (S.β R) (emb k).1)
  let L : Finset (Fin M) := Finset.univ.filter fun k : Fin M =>
    torusSpecEnergy R_nat (R_nat * w) (R_nat * w) (S.β R) (emb k).1 ≤ y
  have hL_card : (L.card : ℝ) ≤ (oddCountFin (@torusSpecParity (R_nat * w) (R_nat * w) (S.β R))
      (torusSpecEnergy R_nat (R_nat * w) (R_nat * w) (S.β R)) y : ℝ) := by
    exact_mod_cast (Finset.card_le_card_of_injOn (fun k => (emb k).1)
      (fun k hk => by
        have hlow : torusSpecEnergy R_nat (R_nat * w) (R_nat * w) (S.β R) (emb k).1 ≤ y := by simpa [L] using hk
        simpa [oddCountFin] using And.intro (emb k).2 hlow)
      (fun k _ l _ hkl => emb.injective (Subtype.ext hkl)))
  let G_lat : Matrix (Fin N) (Fin N) ℂ := A.conjTranspose * A
  let G_V : Matrix (Fin N) (Fin N) ℂ := fun l₁ l₂ => inner ℂ (V_col l₁) (V_col l₂)
  obtain ⟨hGV_herm, hGV_tr⟩ := sec2_trace_norm_triangle_and_gram_perturbation.2 U_col V_col ε hε_pos.le hU_orth hVU_dist
  have hGlat_herm : G_lat.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hdiff_herm : (G_lat - G_V).IsHermitian := hGlat_herm.sub hGV_herm
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := Nat.mul_pos hn (Nat.pos_of_ne_zero (by positivity))
    exact_mod_cast this
  have hlat_entry : ∀ l₁ l₂ : Fin N, ‖(G_lat - G_V) l₁ l₂‖ ≤ C_lat * Real.exp (-c_lat * (w : ℝ)) := by
    intro l₁ l₂
    change ‖G_lat l₁ l₂ - G_V l₁ l₂‖ ≤ C_lat * Real.exp (-c_lat * (w : ℝ))
    dsimp only [G_lat, G_V]
    rw [hA_gram l₁ l₂]
    exact hR0 (rOf l₁) (rOf l₂) (xOf l₁) (xOf l₂)
      (hpos_box (mOf l₁)).1 (hpos_box (mOf l₁)).2 (hpos_box (mOf l₂)).1 (hpos_box (mOf l₂)).2
  have hdiff_tr : ∑ i : Fin N, |hdiff_herm.eigenvalues i| ≤ ε * (N : ℝ) := by
    refine sec2_gram_trace_norm_le_frobenius (G_lat - G_V) hdiff_herm ε hε_pos.le ?_
    calc ∑ i : Fin N, ∑ k : Fin N, ‖(G_lat - G_V) i k‖ ^ 2
        ≤ ∑ _i : Fin N, ∑ _k : Fin N, (C_lat * Real.exp (-c_lat * (w : ℝ))) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hlat_entry i k) 2
      _ = (Real.sqrt (N : ℝ) * (C_lat * Real.exp (-c_lat * (w : ℝ)))) ^ 2 * (N : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [mul_pow (Real.sqrt (N : ℝ)), Real.sq_sqrt (Nat.cast_nonneg N)]; ring
      _ ≤ ε ^ 2 * (N : ℝ) := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hClat_nn (Real.exp_pos _).le)) hdec_le 2)
          (Nat.cast_nonneg N)
  have hGlat_tr : ∑ i : Fin N, |((hGlat_herm.sub Matrix.isHermitian_one).eigenvalues i)| ≤ (4 * ε) * (N : ℝ) := by
    have hsplit : G_lat - 1 = (G_lat - G_V) + (G_V - 1) := by abel
    have htri := sec2_trace_norm_triangle_and_gram_perturbation.{0}.1 (G_lat - G_V) (G_V - 1)
      hdiff_herm (hGV_herm.sub Matrix.isHermitian_one)
    have hcongr := sum_abs_eig_congr (hGlat_herm.sub Matrix.isHermitian_one)
      (hdiff_herm.add (hGV_herm.sub Matrix.isHermitian_one)) hsplit
    rw [hcongr]
    have hsum1 : (2 + ε) * ε + ε ≤ 4 * ε := by nlinarith [hε_le_half, hε_pos]
    have hsum : (2 + ε) * ε * (N : ℝ) + ε * (N : ℝ) ≤ (4 * ε) * (N : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hsum1 (Nat.cast_nonneg (α := ℝ) N)
      linarith
    linarith
  have hheat_eq : ((A.conjTranspose * Matrix.diagonal (fun k => (μ k : ℂ)) * A).trace).re =
      ∑ l : Fin N, torusReflectedCorr (R_nat * w) (R_nat * w) R_nat (S.β R) (F_col l) := by
    have h := hA_heat R_nat
    have hdiv : ((R_nat : ℝ) / (R_nat : ℝ)) = 1 := div_self (Nat.cast_ne_zero.mpr (by omega))
    simpa only [hdiv, neg_one_mul, μ] using h
  have hClat_le_eps : C_lat * Real.exp (-c_lat * (w : ℝ)) ≤ ε := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN_ge1
    have hnn : 0 ≤ C_lat * Real.exp (-c_lat * (w : ℝ)) := mul_nonneg hClat_nn (Real.exp_pos _).le
    nlinarith
  have hheat_col : ∀ l : Fin N, α - 4 * ε ≤
      torusReflectedCorr (R_nat * w) (R_nat * w) R_nat (S.β R) (F_col l) := by
    intro l
    have hlat_l := hR1 (rOf l) (xOf l) (hpos_box (mOf l)).1 (hpos_box (mOf l)).2
    have hlat_re : |(torusReflectedCorr (R_nat * w) (R_nat * w) R_nat (S.β R) (F_col l)) -
        (inner ℂ (V_col l) (O.heatOp 1 (V_col l))).re| ≤ C_lat * Real.exp (-c_lat * (w : ℝ)) := by
      have h1 : |(((torusReflectedCorr (R_nat * w) (R_nat * w) R_nat (S.β R) (F_col l) : ℝ) : ℂ) -
          inner ℂ (V_col l) (O.heatOp 1 (V_col l))).re| ≤
          ‖((torusReflectedCorr (R_nat * w) (R_nat * w) R_nat (S.β R) (F_col l) : ℝ) : ℂ) -
            inner ℂ (V_col l) (O.heatOp 1 (V_col l))‖ := Complex.abs_re_le_norm _
      have h2 := h1.trans hlat_l
      simpa only [Complex.sub_re, Complex.ofReal_re] using h2
    have hpert : |(inner ℂ (V_col l) (O.heatOp 1 (V_col l))).re -
        (inner ℂ (U_col l) (O.heatOp 1 (U_col l))).re| ≤ (2 + ε) * ε := by
      have hdiff_in : inner ℂ (V_col l) (O.heatOp 1 (V_col l)) - inner ℂ (U_col l) (O.heatOp 1 (U_col l)) =
          inner ℂ (V_col l - U_col l) (O.heatOp 1 (V_col l)) +
          inner ℂ (U_col l) (O.heatOp 1 (V_col l - U_col l)) := by
        rw [inner_sub_left, O.hheatOp_sub, inner_sub_right]; ring
      have h1 : |(inner ℂ (V_col l) (O.heatOp 1 (V_col l))).re -
          (inner ℂ (U_col l) (O.heatOp 1 (U_col l))).re| ≤
          ‖inner ℂ (V_col l) (O.heatOp 1 (V_col l)) - inner ℂ (U_col l) (O.heatOp 1 (U_col l))‖ := by
        rw [← Complex.sub_re]
        exact Complex.abs_re_le_norm _
      have hV_norm : ‖V_col l‖ ≤ 1 + ε := by
        calc ‖V_col l‖ = ‖U_col l + (V_col l - U_col l)‖ := by abel_nf
          _ ≤ ‖U_col l‖ + ‖V_col l - U_col l‖ := norm_add_le _ _
          _ ≤ 1 + ε := by linarith [hU_norm l, hVU_dist l]
      have h2 : ‖inner ℂ (V_col l - U_col l) (O.heatOp 1 (V_col l))‖ ≤ ε * (1 + ε) :=
        (norm_inner_le_norm _ _).trans
          (mul_le_mul (hVU_dist l) ((O.hheatOp_norm 1 zero_le_one _).trans hV_norm) (norm_nonneg _) hε_pos.le)
      have h3 : ‖inner ℂ (U_col l) (O.heatOp 1 (V_col l - U_col l))‖ ≤ 1 * ε :=
        (norm_inner_le_norm _ _).trans
          (mul_le_mul (hU_norm l).le ((O.hheatOp_norm 1 zero_le_one _).trans (hVU_dist l)) (norm_nonneg _) zero_le_one)
      have h4 : |(inner ℂ (V_col l) (O.heatOp 1 (V_col l))).re -
          (inner ℂ (U_col l) (O.heatOp 1 (U_col l))).re| ≤ ε * (1 + ε) + 1 * ε := by
        refine h1.trans ?_
        rw [hdiff_in]
        exact (norm_add_le _ _).trans (add_le_add h2 h3)
      nlinarith
    have hκ_norm1 : ‖κ (rOf l)‖ = 1 := by
      have h1 := hκ_orth (rOf l) (rOf l)
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at h1
      have hsq : ‖κ (rOf l)‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1)
      nlinarith [norm_nonneg (κ (rOf l))]
    have hU_heat : α ≤ (inner ℂ (U_col l) (O.heatOp 1 (U_col l))).re := by
      have h1 := O.hembed_heat a ha b' (κ (rOf l)) (hκ_sub (rOf l)) hκ_norm1 (xOf l) 1 zero_le_one
      have h2 := (sec2_fourier_box_orthonormal_translates a ha).2 b' y₀ 1 b' hb'_pos.le hy₀_pos.le
        hab'_eq zero_le_one hb'_pos.le le_rfl
      have hα_eq : Real.exp (-(1 : ℝ) * y₀) = α := by rw [hα_def]; simp
      rw [hα_eq] at h2
      exact h2.trans h1
    have hlat_lb := (abs_le.mp hlat_re).1
    have hpert_lb := (abs_le.mp hpert).1
    nlinarith [hε_le_half, hε_pos]
  have hheat_lb : (α - 4 * ε) * (N : ℝ) ≤
      ((A.conjTranspose * Matrix.diagonal (fun k => (μ k : ℂ)) * A).trace).re := by
    rw [hheat_eq]
    calc (α - 4 * ε) * (N : ℝ) = ∑ _l : Fin N, (α - 4 * ε) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ l : Fin N, torusReflectedCorr (R_nat * w) (R_nat * w) R_nat (S.β R) (F_col l) :=
          Finset.sum_le_sum fun l _ => hheat_col l
  refine ⟨M, A, L, μ, β_g, fun k => Real.exp_nonneg _,
    fun k => Real.exp_le_one_iff.mpr (by linarith [hE_nn k]),
    fun k hk => hβ_def ▸ Real.exp_le_exp.mpr (by
      have hgt : y < torusSpecEnergy R_nat (R_nat * w) (R_nat * w) (S.β R) (emb k).1 := by
        simpa [L] using hk
      linarith),
    hβ_pos.le, hL_card, ?_⟩
  exact sec2_gram_heat_trace_comparison A μ α β_g (4 * ε) (4 * ε) c hβ_pos.le (by positivity)
    (by positivity) hc_le hheat_lb hGlat_tr

/-- Finite-dimensional `C_lat * exp(-c_lat * w)` decay beats `√n * w`. -/
private lemma sqrt_mul_exp_tendsto_zero (n : ℕ) (C c : ℝ) (hc : 0 < c) :
    Tendsto (fun j : ℕ => Real.sqrt ((n * 4 ^ j : ℕ) : ℝ) * (C * Real.exp (-c * ((2 ^ j : ℕ) : ℝ))))
      atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => x * Real.exp (-c * x)) atTop (nhds 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) c hc)
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_one]
  have h2j : Tendsto (fun j : ℕ => ((2 ^ j : ℕ) : ℝ)) atTop atTop := by
    simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hcomp := (h1.comp h2j).const_mul (Real.sqrt (n : ℝ) * C)
  rw [mul_zero] at hcomp
  refine hcomp.congr fun j => ?_
  have hsq : Real.sqrt ((n * 4 ^ j : ℕ) : ℝ) = Real.sqrt (n : ℝ) * ((2 ^ j : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg n)]
    congr 1
    have h4 : ((4 ^ j : ℕ) : ℝ) = (((2 ^ j : ℕ) : ℝ)) ^ 2 := by
      push_cast; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [h4, Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hsq]
  simp only [Function.comp_apply]
  ring

/-- Complete Section 2.2 derivation of the odd sampling bound directly from `OddRowLimit S` using
`Sec2OddSamplingComplete`, `Sec2TorusOddBlockGram`, `Sec2OddPacketApprox`, and
`Sec2OddSampling`. -/
theorem sec2_odd_sampling_from_row_limit (S : OddSpectrumSystem) (O : OddRowLimit S) :
    ∀ b y : ℝ, S.m ≤ b → b < y → y < 3 * S.m →
      ¬ FiniteIsolatedShells S.oddSpec S.oddMult b →
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∃ J : ℕ, ∀ j ≥ J, ∃ R₁ : ℝ, ∀ R ≥ R₁,
        let R_nat := Nat.floor R; let w := 2 ^ j
        ∃ (M : ℕ) (A : Matrix (Fin M) (Fin (n * 4 ^ j)) ℂ) (L : Finset (Fin M)) (μ : Fin M → ℝ) (β_g : ℝ),
          (∀ k, 0 ≤ μ k) ∧ (∀ k, μ k ≤ 1) ∧ (∀ k, k ∉ L → μ k ≤ β_g) ∧ 0 ≤ β_g ∧
          (L.card : ℝ) ≤ (oddCountFin (@torusSpecParity (R_nat * w) (R_nat * w) (S.β R))
            (torusSpecEnergy R_nat (R_nat * w) (R_nat * w) (S.β R)) y : ℝ) ∧
          let G := A.conjTranspose * A; let D := A.conjTranspose * Matrix.diagonal (fun k => (μ k : ℂ)) * A
          have hHerm : (G - 1).IsHermitian := (Matrix.isHermitian_conjTranspose_mul_self A).sub Matrix.isHermitian_one
          c * ((n * 4 ^ j : ℕ) : ℝ) ≤ (D.trace).re - β_g * (G.trace).re - ∑ i : Fin (n * 4 ^ j), |hHerm.eigenvalues i| := by
  classical
  intro b y hmb hby hy3m hnot
  let y₀ : ℝ := (b + y) / 2
  let b' : ℝ := (b + y₀) / 2
  have hby₀ : b < y₀ := by dsimp [y₀]; linarith
  have hy₀y : y₀ < y := by dsimp [y₀]; linarith
  have hbb' : b < b' := by dsimp [b']; linarith
  have hb'y₀ : b' < y₀ := by dsimp [b']; linarith
  have hb'_pos : 0 < b' := lt_of_lt_of_le S.hm_pos (le_trans hmb hbb'.le)
  have hy₀_pos : 0 < y₀ := lt_trans hb'_pos hb'y₀
  let a : ℝ := Real.sqrt ((y₀ ^ 2 - b' ^ 2) / 2)
  have ha_sq_pos : 0 < (y₀ ^ 2 - b' ^ 2) / 2 := by nlinarith
  have ha : 0 < a := Real.sqrt_pos.mpr ha_sq_pos
  have hab'_eq : b' ^ 2 + 2 * a ^ 2 ≤ y₀ ^ 2 := by
    have : a ^ 2 = (y₀ ^ 2 - b' ^ 2) / 2 := Real.sq_sqrt ha_sq_pos.le
    linarith
  let α : ℝ := Real.exp (-y₀)
  let β_g : ℝ := Real.exp (-y)
  have hβ_pos : 0 < β_g := Real.exp_pos _
  have hβα : β_g < α := Real.exp_lt_exp.mpr (by linarith)
  let ε : ℝ := min (1 / 2) ((α - β_g) / (16 * (2 + β_g)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_small : 4 * ε * (2 + β_g) ≤ (α - β_g) / 4 := by
    have hle : ε ≤ (α - β_g) / (16 * (2 + β_g)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ 4 * (2 + β_g) by positivity)
    have hsimp : (α - β_g) / (16 * (2 + β_g)) * (4 * (2 + β_g)) = (α - β_g) / 4 := by
      field_simp [show (2 + β_g) ≠ 0 by positivity]; ring
    linarith
  let c : ℝ := (α - β_g) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  obtain ⟨k_mult, W₀, hk_mult, hcol_count⟩ := sec2_odd_sampling_lattice_column_count a ha
  refine ⟨c, hc_pos, fun n hn => ?_⟩
  let m_pack : ℕ := k_mult * n
  obtain ⟨κ, hκ_mem, hκ_orth⟩ := extract_orthonormal_mass_vectors S O b b' hbb' hnot m_pack
  let ξ : Fin m_pack → O.H_C := fun r => O.embed a ha (κ r)
  have hv_ex : ∀ r : Fin m_pack, ∃ v : O.H_C, v ∈ O.D_cyl ∧ O.J_C v = -v ∧ ‖v - ξ r‖ ≤ ε := by
    intro r
    have hcl := O.hD_approx a ha (κ r) (hκ_mem r).1
    obtain ⟨u, huD, hu_dist⟩ := Metric.mem_closure_iff.mp hcl ε hε_pos
    let v : O.H_C := (1 / 2 : ℂ) • (u - O.J_C u)
    have hv_odd : O.J_C v = -v := by
      dsimp only [v]
      have hsub : O.J_C (u - O.J_C u) = O.J_C u - u := by
        have hneg : O.J_C (-O.J_C u) = -O.J_C (O.J_C u) := by
          have := O.hJC_smul (-1 : ℂ) (O.J_C u); simpa using this
        rw [sub_eq_add_neg, O.hJC_add, hneg, O.hJC_invol, ← sub_eq_add_neg]
      rw [O.hJC_smul, hsub]
      rw [← smul_neg, neg_sub]
    have hv_dist : ‖v - ξ r‖ ≤ ε := by
      have hξ_odd : O.J_C (ξ r) = -(ξ r) := O.hembed_odd a ha (κ r)
      have hsplit : v - ξ r = (1 / 2 : ℂ) • ((u - ξ r) - O.J_C (u - ξ r)) := by
        have hJdiff : O.J_C (u - ξ r) = O.J_C u + ξ r := by
          have hneg : O.J_C (-(ξ r)) = -O.J_C (ξ r) := by
            have := O.hJC_smul (-1 : ℂ) (ξ r); simpa using this
          rw [sub_eq_add_neg, O.hJC_add, hneg, hξ_odd, neg_neg]
        dsimp only [v]
        rw [hJdiff]
        module
      rw [hsplit, norm_smul]
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      have htri : ‖(u - ξ r) - O.J_C (u - ξ r)‖ ≤ ‖u - ξ r‖ + ‖O.J_C (u - ξ r)‖ := norm_sub_le _ _
      rw [O.hJC_norm] at htri
      rw [dist_comm, dist_eq_norm] at hu_dist
      linarith
    exact ⟨v, O.hD_odd u huD, hv_odd, hv_dist⟩
  choose v hvD hv_odd hv_dist using hv_ex
  -- Uniform lattice comparison constants over all pairs `(r₁, r₂) ∈ Fin m_pack × Fin m_pack` at `t = 0` and `t = 1`.
  have hlat0 := fun (r₁ r₂ : Fin m_pack) =>
    O.hlattice_comp (v r₁) (v r₂) (hvD r₁) (hvD r₂) (hv_odd r₁) (hv_odd r₂) 0 le_rfl
  have hlat1 := fun (r : Fin m_pack) =>
    O.hlattice_comp (v r) (v r) (hvD r) (hvD r) (hv_odd r) (hv_odd r) 1 zero_le_one
  choose C0 c0 hC0 hc0 J0 hJ0 using hlat0
  choose C1 c1 hC1 hc1 J1 hJ1 using hlat1
  let pairs : Finset (Fin m_pack × Fin m_pack) := Finset.univ
  have hpairs_ne : pairs.Nonempty := ⟨(⟨0, by positivity⟩, ⟨0, by positivity⟩), Finset.mem_univ _⟩
  have hfin_ne : (Finset.univ : Finset (Fin m_pack)).Nonempty := ⟨⟨0, by positivity⟩, Finset.mem_univ _⟩
  let C_lat : ℝ := max (pairs.sup' hpairs_ne fun p => C0 p.1 p.2) (Finset.univ.sup' hfin_ne C1)
  let c_lat : ℝ := min (pairs.inf' hpairs_ne fun p => c0 p.1 p.2) (Finset.univ.inf' hfin_ne c1)
  let J_lat : ℕ := max (pairs.sup' hpairs_ne fun p => J0 p.1 p.2) (Finset.univ.sup' hfin_ne J1)
  have hClat_nn : 0 ≤ C_lat := le_trans (hC1 ⟨0, by positivity⟩)
    ((Finset.le_sup' C1 (Finset.mem_univ _)).trans (le_max_right _ _))
  have hclat_pos : 0 < c_lat := lt_min
    ((Finset.lt_inf'_iff hpairs_ne).mpr fun p _ => hc0 p.1 p.2)
    ((Finset.lt_inf'_iff hfin_ne).mpr fun r _ => hc1 r)
  -- Choose `J ≥ J_lat` so `W₀ ≤ 2 ^ J` and `√(n * 4^j) * C_lat * exp(-c_lat * 2^j) ≤ ε`.
  obtain ⟨J_dec, hJ_dec⟩ := eventually_atTop.mp
    ((sqrt_mul_exp_tendsto_zero n C_lat c_lat hclat_pos).eventually (gt_mem_nhds hε_pos))
  let J : ℕ := max (max J_lat J_dec) W₀
  refine ⟨J, fun j hj => ?_⟩
  have hj_lat : J_lat ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj
  have hj_dec : J_dec ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj
  have hj_W₀ : W₀ ≤ 2 ^ j := le_trans (le_trans (le_max_right _ _) hj) (Nat.le_of_lt (Nat.lt_two_pow_self))
  have hR0_ex : ∀ p : Fin m_pack × Fin m_pack, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀,
      let w : ℕ := 2 ^ j; let R_nat : ℕ := Nat.floor R
      ∀ x x' : Vec2, |x.1| ≤ (w : ℝ) / 8 → |x.2| ≤ (w : ℝ) / 8 →
        |x'.1| ≤ (w : ℝ) / 8 → |x'.2| ≤ (w : ℝ) / 8 →
        ‖((O.rowVec (v p.1) x j R ⬝ᵥ O.rowVec (v p.2) x' j R : ℝ) : ℂ) -
          inner ℂ (O.U x (v p.1)) (O.U x' (v p.2))‖ ≤ C_lat * Real.exp (-c_lat * (w : ℝ)) := by
    intro p
    have hjp : J0 p.1 p.2 ≤ j := le_trans ((Finset.le_sup' (fun q : Fin m_pack × Fin m_pack => J0 q.1 q.2)
      (Finset.mem_univ p)).trans (le_max_left _ _)) hj_lat
    obtain ⟨R₀, hR₀_ge, hR₀⟩ := hJ0 p.1 p.2 j hjp
    refine ⟨R₀, hR₀_ge, fun R hR x x' hx1 hx2 hx1' hx2' => ?_⟩
    have hbase := hR₀ R hR x x' hx1 hx2 hx1' hx2'
    simp only [mul_zero, Nat.floor_zero, pow_zero, Matrix.one_mulVec, O.hheatOp_zero] at hbase
    refine hbase.trans ?_
    have hCle : C0 p.1 p.2 ≤ C_lat :=
      (Finset.le_sup' (fun q : Fin m_pack × Fin m_pack => C0 q.1 q.2) (Finset.mem_univ p)).trans (le_max_left _ _)
    have hcle : c_lat ≤ c0 p.1 p.2 :=
      (min_le_left _ _).trans (Finset.inf'_le (fun q : Fin m_pack × Fin m_pack => c0 q.1 q.2) (Finset.mem_univ p))
    exact mul_le_mul hCle (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (2 ^ j)]))
      (Real.exp_pos _).le hClat_nn
  have hR1_ex : ∀ r : Fin m_pack, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀,
      let w : ℕ := 2 ^ j; let R_nat : ℕ := Nat.floor R
      ∀ x : Vec2, |x.1| ≤ (w : ℝ) / 8 → |x.2| ≤ (w : ℝ) / 8 →
        ‖((torusReflectedCorr (R_nat * w) (R_nat * w) R_nat (S.β R) (O.rowVec (v r) x j R) : ℝ) : ℂ) -
          inner ℂ (O.U x (v r)) (O.heatOp 1 (O.U x (v r)))‖ ≤ C_lat * Real.exp (-c_lat * (w : ℝ)) := by
    intro r
    have hjr : J1 r ≤ j := le_trans ((Finset.le_sup' J1 (Finset.mem_univ r)).trans (le_max_right _ _)) hj_lat
    obtain ⟨R₀, hR₀_ge, hR₀⟩ := hJ1 r j hjr
    refine ⟨R₀, hR₀_ge, fun R hR x hx1 hx2 => ?_⟩
    have hbase := hR₀ R hR x x hx1 hx2 hx1 hx2
    simp only [mul_one] at hbase
    refine hbase.trans ?_
    have hCle : C1 r ≤ C_lat := (Finset.le_sup' C1 (Finset.mem_univ r)).trans (le_max_right _ _)
    have hcle : c_lat ≤ c1 r := (min_le_right _ _).trans (Finset.inf'_le c1 (Finset.mem_univ r))
    exact mul_le_mul hCle (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (2 ^ j)]))
      (Real.exp_pos _).le hClat_nn
  choose R0 hR0_ge hR0 using hR0_ex
  choose R1 hR1_ge hR1 using hR1_ex
  let R_tot : ℝ := max (pairs.sup' hpairs_ne R0) (Finset.univ.sup' hfin_ne R1)
  refine ⟨max R_tot 1, fun R hR => ?_⟩
  have hR_ge1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  have hR_p : ∀ p : Fin m_pack × Fin m_pack, R0 p ≤ R := fun p =>
    ((Finset.le_sup' R0 (Finset.mem_univ p)).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hR)
  have hR_r : ∀ r : Fin m_pack, R1 r ≤ R := fun r =>
    ((Finset.le_sup' R1 (Finset.mem_univ r)).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hR)
  obtain ⟨_, hbox, ⟨colEmb⟩⟩ := hcol_count n j hn hj_W₀
  exact odd_sampling_step_at_R S O ha hb'_pos hy₀_pos hab'_eq rfl rfl hε_pos hε_le_half
    (by dsimp [c]; linarith [hε_small]) hClat_nn hn κ (fun r => (hκ_mem r).2) hκ_orth
    v hvD hv_odd hv_dist R hR_ge1 (hJ_dec j hj_dec).le
    (fun r₁ r₂ x x' h1 h2 h3 h4 => hR0 (r₁, r₂) R (hR_p _) x x' h1 h2 h3 h4)
    (fun r x h1 h2 => hR1 r R (hR_r _) x h1 h2)
    (Nat.floor (a * ((2 ^ j : ℕ) : ℝ) / (8 * Real.pi))) hbox colEmb

end
end IsingNontrivialScattering
