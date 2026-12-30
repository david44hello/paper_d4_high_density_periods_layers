-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanarProj.LatticeClassification

/-!
# Sections 6 & 7.3: Passage to Energy Statements (Theorems 1, 2, and 3)

Applies `GapReduction` together with `O4_compact_subseq`, `Config.Vague.displaced`,
`vague_compact_counting_2d`, `lattice2_compactness`, and `hyperplane_exclusion` to prove
Theorems 1, 2, and 3 from the classification theorems `section3_case1_rigid`,
`section3_case2_rigid`, and `rigid_of_lattice_transverse`.
-/

@[expose] public section
noncomputable section

namespace PlanarProj

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace SchwartzMap Topology Classical

/-- **Section 7.3 hyperplane exclusion:**
a translation-bounded `UnitGap` configuration in `ℝ⁴` cannot be contained in any affine hyperplane. -/
theorem hyperplane_exclusion {X : Config}
    (_hb : X.TranslationBounded) (hg : X.UnitGap)
    (u : E4) (hu : ‖u‖ = 1) (c : ℝ) :
    ¬ (∀ i : X.Site, ⟪u, X.pos i⟫_ℝ = c) := by
  intro hall
  let X' : Config := X.translate (-(c • u))
  have hg' : X'.UnitGap := hg.translate (-(c • u))
  have horth (i : X'.Site) : ⟪u, X'.pos i⟫_ℝ = 0 := by
    change ⟪u, X.pos i + -(c • u)⟫_ℝ = 0
    rw [inner_add_right, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hu, one_pow, mul_one, hall i, add_neg_cancel]
  obtain ⟨φ, hφc, hφs, hφ0, _, _⟩ := positive_probe_4d (r := (1 / 4 : ℝ)) (by norm_num)
  let shift : E4 → E4 := fun x => x - (1 / 2 : ℝ) • u
  have hshift_tg : shift.HasTemperateGrowth :=
    (ContinuousLinearMap.id ℝ E4).hasTemperateGrowth.sub (Function.HasTemperateGrowth.const _)
  have hshift_anti : AntilipschitzWith 1 shift := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    simp [shift, dist_eq_norm]
  let ψ : 𝓢(E4, ℂ) := SchwartzMap.compCLMOfAntilipschitz (𝕜 := ℝ) hshift_tg hshift_anti φ
  have hψ_supp : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (3 / 4)) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    push Not at hx
    have hnorm : (1 / 4 : ℝ) ≤ ‖shift x‖ := by
      have h1 : ‖x‖ ≤ ‖shift x‖ + ‖(1 / 2 : ℝ) • u‖ := by
        have : x = shift x + (1 / 2 : ℝ) • u := by simp [shift]
        (conv_lhs => rw [this])
        exact norm_add_le _ _
      have h2 : ‖(1 / 2 : ℝ) • u‖ = 1 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu, mul_one]
      linarith
    have h0 : φ (shift x) = 0 := by
      by_contra hne
      have hm := hφs (subset_tsupport _ hne)
      rw [Metric.mem_ball, dist_zero_right] at hm; linarith
    simpa [ψ] using h0
  have hψ_tsupp : tsupport ψ ⊆ Metric.ball (0 : E4) 1 := by
    have hclosed : IsClosed ((fun v => v + (1 / 2 : ℝ) • u) '' tsupport φ) :=
      (hφc.isCompact.image (continuous_id.add continuous_const)).isClosed
    have hsub1 : Function.support ψ ⊆ (fun v => v + (1 / 2 : ℝ) • u) '' tsupport φ := by
      intro x hx
      have hne : φ (shift x) ≠ 0 := by simpa [ψ] using hx
      exact ⟨shift x, subset_tsupport _ hne, by simp [shift]⟩
    refine (closure_minimal hsub1 hclosed).trans ?_
    rintro _ ⟨v, hv, rfl⟩
    have hm := hφs hv
    rw [Metric.mem_ball, dist_zero_right] at hm ⊢
    have h2 : ‖(1 / 2 : ℝ) • u‖ = 1 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu, mul_one]
    calc ‖v + (1 / 2 : ℝ) • u‖ ≤ ‖v‖ + ‖(1 / 2 : ℝ) • u‖ := norm_add_le _ _
      _ < 1 := by linarith
  have hφ_tsupp1 : tsupport φ ⊆ Metric.ball (0 : E4) 1 :=
    hφs.trans (Metric.ball_subset_ball (by norm_num))
  have hψ0 : ψ 0 = 0 := by
    change φ (0 - (1 / 2 : ℝ) • u) = 0
    by_contra hne
    have hm := hφs (subset_tsupport _ hne)
    rw [Metric.mem_ball, dist_zero_right, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg (by norm_num), hu, mul_one] at hm
    linarith
  have hF_eq (y : E4) (hy : ⟪u, y⟫_ℝ = 0) : (𝓕 ψ) y = (𝓕 φ) y := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun x : E4 => Real.fourierChar (-⟪x, y⟫_ℝ) • ψ x) ((1 / 2 : ℝ) • u)]
    congr 1; funext v
    have hsh : ψ (v + (1 / 2 : ℝ) • u) = φ v := by
      change φ (v + (1 / 2 : ℝ) • u - (1 / 2 : ℝ) • u) = φ v
      rw [add_sub_cancel_right]
    have hin : ⟪v + (1 / 2 : ℝ) • u, y⟫_ℝ = ⟪v, y⟫_ℝ := by
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hy, mul_zero, add_zero]
    rw [hsh, hin]
  have hsum1 : HasSum (fun i : X'.Site => (𝓕 φ) (X'.pos i)) ((1 / 2 : ℂ) * φ 0) :=
    hg' φ hφc hφ_tsupp1
  have hsum2 : HasSum (fun i : X'.Site => (𝓕 ψ) (X'.pos i)) ((1 / 2 : ℂ) * ψ 0) :=
    hg' ψ hψ_supp hψ_tsupp
  have hfn_eq : (fun i : X'.Site => (𝓕 ψ) (X'.pos i)) = fun i : X'.Site => (𝓕 φ) (X'.pos i) :=
    funext fun i => hF_eq (X'.pos i) (horth i)
  rw [hfn_eq] at hsum2
  have heq : (1 / 2 : ℂ) * φ 0 = (1 / 2 : ℂ) * ψ 0 := hsum1.unique hsum2
  rw [hφ0, hψ0, mul_one, mul_zero] at heq
  norm_num at heq

/-! ### Shared Vague-Limit Helpers for Sections 6 & 7.3 -/

/-- If `O k → O_lim` strongly in `O(4)` and `X k → Y` vaguely, then `(X k).rotate (O k) → Y.rotate O_lim` vaguely. -/
private theorem vague_rotate_limit {X : ℕ → Config} {Y : Config}
    {O : ℕ → (E4 ≃ₗᵢ[ℝ] E4)} {O_lim : E4 ≃ₗᵢ[ℝ] E4}
    (hv : Config.Vague X Y)
    (hO : ∀ x : E4, Tendsto (fun k => O k x) atTop (𝓝 (O_lim x))) :
    Config.Vague (fun k => (X k).rotate (O k)) (Y.rotate O_lim) := by
  intro f hc hfc
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_ball (0 : E4)
  have hR_pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let R' : ℝ := max R 1
  have hf_zero (x : E4) (hx : R' ≤ ‖x‖) : f x = 0 := by
    by_contra hne
    have hm := hR (subset_tsupport _ hne)
    rw [Metric.mem_ball, dist_zero_right] at hm
    have : R ≤ R' := le_max_left R 1
    linarith
  -- Uniform convergence `sup_{‖x‖ ≤ R'} ‖O k x - O_lim x‖ → 0`.
  let e_vec (j : Fin 4) : E4 := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hO_unif : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      ∀ x : E4, ‖x‖ ≤ R' → dist (O k x) (O_lim x) < δ := by
    intro δ hδ
    have hbasis (j : Fin 4) : ∀ᶠ k in atTop, dist (O k (e_vec j)) (O_lim (e_vec j)) < δ / (4 * R') := by
      have ht := (hO (e_vec j)).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < δ / (4 * R')))
      exact ht.mono fun k hk => by simpa [Metric.mem_ball] using hk
    have hall : ∀ᶠ k in atTop, ∀ j : Fin 4, dist (O k (e_vec j)) (O_lim (e_vec j)) < δ / (4 * R') :=
      Filter.eventually_all.mpr hbasis
    refine hall.mono fun k hk x hx => ?_
    have hdecomp : x = ∑ j : Fin 4, x j • e_vec j := by
      ext m; simp [e_vec, Pi.single_apply]
    have hdiff : O k x - O_lim x = ∑ j : Fin 4, x j • (O k (e_vec j) - O_lim (e_vec j)) := by
      conv_lhs => rw [hdecomp, map_sum, map_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, smul_sub]
    rw [dist_eq_norm, hdiff]
    calc ‖∑ j : Fin 4, x j • (O k (e_vec j) - O_lim (e_vec j))‖
        ≤ ∑ j : Fin 4, ‖x j • (O k (e_vec j) - O_lim (e_vec j))‖ := norm_sum_le _ _
      _ < ∑ _j : Fin 4, R' * (δ / (4 * R')) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hxj : |x j| ≤ R' := by
            have := PiLp.norm_apply_le x j
            rw [Real.norm_eq_abs] at this; exact this.trans hx
          have hdj : ‖O k (e_vec j) - O_lim (e_vec j)‖ < δ / (4 * R') := by
            simpa [dist_eq_norm] using hk j
          calc |x j| * ‖O k (e_vec j) - O_lim (e_vec j)‖
              ≤ R' * ‖O k (e_vec j) - O_lim (e_vec j)‖ := mul_le_mul_of_nonneg_right hxj (norm_nonneg _)
            _ < R' * (δ / (4 * R')) := mul_lt_mul_of_pos_left hdj hR_pos
      _ = δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; field_simp [hR_pos.ne']; exact div_self hR_pos.ne'
  -- `f ∘ O_lim` is continuous with compact support.
  have hg_cont : Continuous (fun x => f (O_lim x)) := hc.comp O_lim.continuous
  have hg_supp : HasCompactSupport (fun x => f (O_lim x)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) R') fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    push Not at hx
    exact hf_zero (O_lim x) (by rw [O_lim.norm_map]; exact hx.le)
  have hlim_fixed : Tendsto (fun k => ∑' i : (X k).Site, f (O_lim ((X k).pos i))) atTop
      (𝓝 (∑' i : (Y.rotate O_lim).Site, f ((Y.rotate O_lim).pos i))) :=
    hv (fun x => f (O_lim x)) hg_cont hg_supp
  obtain ⟨C, hC_pos, hC_ev⟩ := vague_window_bound hv R'
  have huc : UniformContinuous f := hfc.uniformContinuous_of_continuous hc
  -- Show difference tends to `0`.
  have hdiff_zero : Tendsto (fun k =>
      (∑' i : ((X k).rotate (O k)).Site, f (((X k).rotate (O k)).pos i)) -
      (∑' i : (X k).Site, f (O_lim ((X k).pos i)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / C) (by positivity)
    have hev := (hC_ev.and (hO_unif δ hδ_pos))
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
    refine ⟨K, fun k hk => ?_⟩
    rcases hK k hk with ⟨hcard, hO_k⟩
    have hsum1 : (∑' i : ((X k).rotate (O k)).Site, f (((X k).rotate (O k)).pos i)) =
        ∑ i ∈ (X k).window R', f (O k ((X k).pos i)) :=
      tsum_eq_sum fun i hi => hf_zero (O k ((X k).pos i))
        (by rw [(O k).norm_map]; exact le_of_not_gt fun hlt => hi (Config.mem_window.mpr hlt))
    have hsum2 : (∑' i : (X k).Site, f (O_lim ((X k).pos i))) =
        ∑ i ∈ (X k).window R', f (O_lim ((X k).pos i)) :=
      tsum_eq_sum fun i hi => hf_zero (O_lim ((X k).pos i))
        (by rw [O_lim.norm_map]; exact le_of_not_gt fun hlt => hi (Config.mem_window.mpr hlt))
    rw [hsum1, hsum2, Real.dist_eq, sub_zero, ← Finset.sum_sub_distrib]
    calc |∑ i ∈ (X k).window R', (f (O k ((X k).pos i)) - f (O_lim ((X k).pos i)))|
        ≤ ∑ i ∈ (X k).window R', |f (O k ((X k).pos i)) - f (O_lim ((X k).pos i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ (X k).window R', (ε / C) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiR : ‖(X k).pos i‖ ≤ R' := (Config.mem_window.mp hi).le
          exact le_of_lt (by simpa [Real.dist_eq] using hδ (hO_k ((X k).pos i) hiR))
      _ = (((X k).window R').card : ℝ) * (ε / C) := by simp
      _ < C * (ε / C) := mul_lt_mul_of_pos_right hcard (by positivity)
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  have hadd := hdiff_zero.add hlim_fixed
  simpa using hadd

/-- Two locally finite configurations in `ℝ⁴` with equal sums against all continuous compactly
supported functions are isomorphic via a position-preserving bijection of sites. -/
private theorem config_equiv_of_same_sum {X Y : Config}
    (hsame : ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
      (∑' i : X.Site, f (X.pos i)) = ∑' j : Y.Site, f (Y.pos j)) :
    ∃ e : X.Site ≃ Y.Site, ∀ i, X.pos i = Y.pos (e i) := by
  let FX (x : E4) : Finset X.Site := (X.window (‖x‖ + 1)).filter fun i => X.pos i = x
  let FY (x : E4) : Finset Y.Site := (Y.window (‖x‖ + 1)).filter fun j => Y.pos j = x
  have hFX_mem (x : E4) (i : X.Site) : i ∈ FX x ↔ X.pos i = x := by
    simp only [FX, Finset.mem_filter, Config.mem_window, and_iff_right_iff_imp]
    intro h; rw [h]; linarith
  have hFY_mem (x : E4) (j : Y.Site) : j ∈ FY x ↔ Y.pos j = x := by
    simp only [FY, Finset.mem_filter, Config.mem_window, and_iff_right_iff_imp]
    intro h; rw [h]; linarith
  have hcard_eq (x : E4) : (FX x).card = (FY x).card := by
    -- Pick `δ ∈ (0, 1)` smaller than all positive distances from `x` to sites in `B(0, ‖x‖ + 1)`.
    let nearX : Finset E4 := (X.window (‖x‖ + 1)).image X.pos |>.filter (· ≠ x)
    let nearY : Finset E4 := (Y.window (‖x‖ + 1)).image Y.pos |>.filter (· ≠ x)
    let near : Finset E4 := nearX ∪ nearY
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ p ∈ near, δ ≤ dist p x := by
      by_cases hne : near.Nonempty
      · obtain ⟨p₀, hp₀, hmin⟩ := near.exists_min_image (fun p => dist p x) hne
        have hp₀_ne : p₀ ≠ x := by
          rcases Finset.mem_union.mp hp₀ with h | h <;> exact (Finset.mem_filter.mp h).2
        have hpos : 0 < dist p₀ x := dist_pos.mpr hp₀_ne
        refine ⟨min (1 / 2) (dist p₀ x), lt_min (by norm_num) hpos,
          (min_le_left _ _).trans_lt (by norm_num), fun p hp => (min_le_right _ _).trans (hmin p hp)⟩
      · exact ⟨1 / 2, by norm_num, by norm_num, fun p hp => (hne ⟨p, hp⟩).elim⟩
    obtain ⟨δ, hδ_pos, hδ_lt1, hδ_le⟩ := hδ_ex
    let f : E4 → ℝ := fun p => max 0 (1 - dist p x / δ)
    have hf_cont : Continuous f :=
      continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const δ))
    have hf_supp : HasCompactSupport f := by
      refine HasCompactSupport.intro (isCompact_closedBall x δ) fun p hp => ?_
      rw [Metric.mem_closedBall] at hp; push Not at hp
      have h1 : 1 ≤ dist p x / δ := (one_le_div hδ_pos).mpr hp.le
      exact max_eq_left (by linarith)
    have hsumX : (∑' i : X.Site, f (X.pos i)) = ((FX x).card : ℝ) := by
      have hfin : (∑' i : X.Site, f (X.pos i)) = ∑ i ∈ FX x, f (X.pos i) := by
        refine tsum_eq_sum fun i hi => ?_
        have hne : X.pos i ≠ x := fun heq => hi ((hFX_mem x i).mpr heq)
        by_cases hwin : i ∈ X.window (‖x‖ + 1)
        · have hmem : X.pos i ∈ near :=
            Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hwin, hne⟩)
          have hge := hδ_le (X.pos i) hmem
          exact max_eq_left (by linarith [(one_le_div hδ_pos).mpr hge])
        · have hge : ‖x‖ + 1 ≤ ‖X.pos i‖ := le_of_not_gt fun hlt => hwin (Config.mem_window.mpr hlt)
          have hdist : δ ≤ dist (X.pos i) x := by
            have ht := dist_triangle (X.pos i) x (0 : E4)
            simp only [dist_zero_right] at ht; linarith
          exact max_eq_left (by linarith [(one_le_div hδ_pos).mpr hdist])
      rw [hfin]
      calc (∑ i ∈ FX x, f (X.pos i)) = ∑ _i ∈ FX x, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi => by
              rw [(hFX_mem x i).mp hi]; simp [f]
        _ = ((FX x).card : ℝ) := by simp
    have hsumY : (∑' j : Y.Site, f (Y.pos j)) = ((FY x).card : ℝ) := by
      have hfin : (∑' j : Y.Site, f (Y.pos j)) = ∑ j ∈ FY x, f (Y.pos j) := by
        refine tsum_eq_sum fun j hj => ?_
        have hne : Y.pos j ≠ x := fun heq => hj ((hFY_mem x j).mpr heq)
        by_cases hwin : j ∈ Y.window (‖x‖ + 1)
        · have hmem : Y.pos j ∈ near :=
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hwin, hne⟩)
          have hge := hδ_le (Y.pos j) hmem
          exact max_eq_left (by linarith [(one_le_div hδ_pos).mpr hge])
        · have hge : ‖x‖ + 1 ≤ ‖Y.pos j‖ := le_of_not_gt fun hlt => hwin (Config.mem_window.mpr hlt)
          have hdist : δ ≤ dist (Y.pos j) x := by
            have ht := dist_triangle (Y.pos j) x (0 : E4)
            simp only [dist_zero_right] at ht; linarith
          exact max_eq_left (by linarith [(one_le_div hδ_pos).mpr hdist])
      rw [hfin]
      calc (∑ j ∈ FY x, f (Y.pos j)) = ∑ _j ∈ FY x, (1 : ℝ) :=
            Finset.sum_congr rfl fun j hj => by
              rw [(hFY_mem x j).mp hj]; simp [f]
        _ = ((FY x).card : ℝ) := by simp
    have heq := hsame f hf_cont hf_supp
    rw [hsumX, hsumY] at heq
    exact_mod_cast heq
  let ex (x : E4) : ↥(FX x) ≃ ↥(FY x) :=
    Fintype.equivOfCardEq (by simp [hcard_eq x])
  let toY : X.Site → Y.Site := fun i => (ex (X.pos i) ⟨i, (hFX_mem _ i).mpr rfl⟩).val
  let toX : Y.Site → X.Site := fun j => ((ex (Y.pos j)).symm ⟨j, (hFY_mem _ j).mpr rfl⟩).val
  have hpos_toY (i : X.Site) : Y.pos (toY i) = X.pos i :=
    (hFY_mem (X.pos i) (toY i)).mp (ex (X.pos i) ⟨i, (hFX_mem _ i).mpr rfl⟩).property
  have hpos_toX (j : Y.Site) : X.pos (toX j) = Y.pos j :=
    (hFX_mem (Y.pos j) (toX j)).mp ((ex (Y.pos j)).symm ⟨j, (hFY_mem _ j).mpr rfl⟩).property
  have hleft : Function.LeftInverse toX toY := by
    intro i
    dsimp only [toX, toY]
    have hp : Y.pos (ex (X.pos i) ⟨i, (hFX_mem _ i).mpr rfl⟩).val = X.pos i := hpos_toY i
    have : ∀ (y : E4) (hy : y = X.pos i) (w : ↥(FY y)),
        (w.val = (ex (X.pos i) ⟨i, (hFX_mem _ i).mpr rfl⟩).val) →
        ((ex y).symm w).val = i := by
      rintro _ rfl w hw
      have hw' : w = ex (X.pos i) ⟨i, (hFX_mem _ i).mpr rfl⟩ := Subtype.ext hw
      rw [hw', Equiv.symm_apply_apply]
    exact this _ hp _ rfl
  have hright : Function.RightInverse toX toY := by
    intro j
    dsimp only [toX, toY]
    have hp : X.pos ((ex (Y.pos j)).symm ⟨j, (hFY_mem _ j).mpr rfl⟩).val = Y.pos j := hpos_toX j
    have : ∀ (y : E4) (hy : y = Y.pos j) (w : ↥(FX y)),
        (w.val = ((ex (Y.pos j)).symm ⟨j, (hFY_mem _ j).mpr rfl⟩).val) →
        (ex y w).val = j := by
      rintro _ rfl w hw
      have hw' : w = (ex (Y.pos j)).symm ⟨j, (hFY_mem _ j).mpr rfl⟩ := Subtype.ext hw
      rw [hw', Equiv.apply_symm_apply]
    exact this _ hp _ rfl
  exact ⟨⟨toY, toX, hleft, hright⟩, fun i => (hpos_toY i).symm⟩

/-- Promote a finite subset `Y : Finset E2` to a `Config2`. -/
private def finsetConfig2 (Y : Finset E2) : Config2 where
  Site := ↥Y
  pos p := p.val
  finite _ := Set.toFinite _

/-- Uniform integer-coordinate box bound for a Lagrange–Gauss reduced planar basis. -/
private theorem reduced_basis_coord_bound {r0 r1 qv : E2} {c R : ℝ} (hc : 0 < c)
    (h0 : c ≤ ‖r0‖) (hle : ‖r0‖ ≤ ‖r1‖) (hin0 : 0 ≤ ⟪r0, r1⟫_ℝ) (hinhalf : ⟪r0, r1⟫_ℝ ≤ ‖r0‖ ^ 2 / 2)
    (hq : ‖qv‖ ≤ R) (n : Fin 2 → ℤ) (hn : ‖qv + shift2 ![r0, r1] n‖ < R) :
    |n 0| ≤ Nat.ceil (4 * R / c) + 1 ∧ |n 1| ≤ Nat.ceil (4 * R / c) + 1 := by
  have hsh_le : ‖shift2 ![r0, r1] n‖ ≤ 2 * R := by
    calc ‖shift2 ![r0, r1] n‖ = ‖(qv + shift2 ![r0, r1] n) - qv‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖qv + shift2 ![r0, r1] n‖ + ‖qv‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith
  have hnsq : ‖shift2 ![r0, r1] n‖ ^ 2 =
      (n 0 : ℝ) ^ 2 * ‖r0‖ ^ 2 + 2 * (n 0 : ℝ) * (n 1 : ℝ) * ⟪r0, r1⟫_ℝ + (n 1 : ℝ) ^ 2 * ‖r1‖ ^ 2 := by
    unfold shift2; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hquad_lb : (1 / 2 : ℝ) * ((n 0 : ℝ) ^ 2 * ‖r0‖ ^ 2 + (n 1 : ℝ) ^ 2 * ‖r1‖ ^ 2) ≤
      ‖shift2 ![r0, r1] n‖ ^ 2 := by
    have hcross : |2 * (n 0 : ℝ) * (n 1 : ℝ) * ⟪r0, r1⟫_ℝ| ≤
        (1 / 2 : ℝ) * ((n 0 : ℝ) ^ 2 * ‖r0‖ ^ 2 + (n 1 : ℝ) ^ 2 * ‖r1‖ ^ 2) := by
      have h1 : |⟪r0, r1⟫_ℝ| ≤ ‖r0‖ * ‖r1‖ / 2 := by
        rw [abs_of_nonneg hin0]; nlinarith [norm_nonneg r0, norm_nonneg r1]
      have h2 : |2 * (n 0 : ℝ) * (n 1 : ℝ) * ⟪r0, r1⟫_ℝ| =
          2 * |(n 0 : ℝ)| * |(n 1 : ℝ)| * |⟪r0, r1⟫_ℝ| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h2]
      have h3 : 2 * |(n 0 : ℝ)| * |(n 1 : ℝ)| * |⟪r0, r1⟫_ℝ| ≤
          |(n 0 : ℝ)| * ‖r0‖ * (|(n 1 : ℝ)| * ‖r1‖) := by
        calc 2 * |(n 0 : ℝ)| * |(n 1 : ℝ)| * |⟪r0, r1⟫_ℝ|
            ≤ 2 * |(n 0 : ℝ)| * |(n 1 : ℝ)| * (‖r0‖ * ‖r1‖ / 2) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = |(n 0 : ℝ)| * ‖r0‖ * (|(n 1 : ℝ)| * ‖r1‖) := by ring
      have h4 : |(n 0 : ℝ)| * ‖r0‖ * (|(n 1 : ℝ)| * ‖r1‖) ≤
          (1 / 2 : ℝ) * ((|(n 0 : ℝ)| * ‖r0‖) ^ 2 + (|(n 1 : ℝ)| * ‖r1‖) ^ 2) := by
        nlinarith [sq_nonneg (|(n 0 : ℝ)| * ‖r0‖ - |(n 1 : ℝ)| * ‖r1‖)]
      have h5 : (|(n 0 : ℝ)| * ‖r0‖) ^ 2 = (n 0 : ℝ) ^ 2 * ‖r0‖ ^ 2 := by rw [mul_pow, sq_abs]
      have h6 : (|(n 1 : ℝ)| * ‖r1‖) ^ 2 = (n 1 : ℝ) ^ 2 * ‖r1‖ ^ 2 := by rw [mul_pow, sq_abs]
      linarith
    linarith [(abs_le.mp hcross).1]
  have hR_nn : 0 ≤ R := (norm_nonneg qv).trans hq
  have h0_bound : |(n 0 : ℝ)| ≤ 4 * R / c := by
    have hsq : (1 / 2 : ℝ) * (n 0 : ℝ) ^ 2 * c ^ 2 ≤ (2 * R) ^ 2 := by
      have hc2 : c ^ 2 ≤ ‖r0‖ ^ 2 := by nlinarith
      have hle2 : ‖shift2 ![r0, r1] n‖ ^ 2 ≤ (2 * R) ^ 2 := by nlinarith [norm_nonneg (shift2 ![r0, r1] n)]
      nlinarith [sq_nonneg (n 0 : ℝ), sq_nonneg (n 1 : ℝ), sq_nonneg ‖r1‖]
    have habs : |(n 0 : ℝ)| * c ≤ 4 * R := by nlinarith [sq_abs (n 0 : ℝ), abs_nonneg (n 0 : ℝ)]
    exact (le_div_iff₀ hc).mpr habs
  have h1_bound : |(n 1 : ℝ)| ≤ 4 * R / c := by
    have hc1 : c ≤ ‖r1‖ := h0.trans hle
    have hsq : (1 / 2 : ℝ) * (n 1 : ℝ) ^ 2 * c ^ 2 ≤ (2 * R) ^ 2 := by
      have hc2 : c ^ 2 ≤ ‖r1‖ ^ 2 := by nlinarith
      have hle2 : ‖shift2 ![r0, r1] n‖ ^ 2 ≤ (2 * R) ^ 2 := by nlinarith [norm_nonneg (shift2 ![r0, r1] n)]
      nlinarith [sq_nonneg (n 0 : ℝ), sq_nonneg (n 1 : ℝ), sq_nonneg ‖r0‖]
    have habs : |(n 1 : ℝ)| * c ≤ 4 * R := by nlinarith [sq_abs (n 1 : ℝ), abs_nonneg (n 1 : ℝ)]
    exact (le_div_iff₀ hc).mpr habs
  constructor
  · have : |(n 0 : ℝ)| ≤ ((Nat.ceil (4 * R / c) + 1 : ℕ) : ℝ) :=
      h0_bound.trans (by push_cast; linarith [Nat.le_ceil (4 * R / c)])
    exact_mod_cast (by simpa [Int.cast_abs] using this : ((|n 0| : ℤ) : ℝ) ≤ ((Nat.ceil (4 * R / c) + 1 : ℕ) : ℝ))
  · have : |(n 1 : ℝ)| ≤ ((Nat.ceil (4 * R / c) + 1 : ℕ) : ℝ) :=
      h1_bound.trans (by push_cast; linarith [Nat.le_ceil (4 * R / c)])
    exact_mod_cast (by simpa [Int.cast_abs] using this : ((|n 1| : ℤ) : ℝ) ≤ ((Nat.ceil (4 * R / c) + 1 : ℕ) : ℝ))

/-! ### Theorem 1: Local Sparse Planar Projections -/

theorem theorem1_proof
    (hPack : PlanarPackingCert)
    (hGap : GapReduction)
    (hBall : OneBallRigidity)
    (h : ℝ → ℝ)
    (_h_nonneg : ∀ r : ℝ, 1 ≤ r → 0 ≤ h r)
    (h_littleO : Tendsto (fun r : ℝ => h r / r ^ 2) atTop (𝓝 0)) :
    ∃ (R : ℕ) (ε a₀ : ℝ), 1 < R ∧ 0 < ε ∧ 0 < a₀ ∧
      ∀ X : Config, X.HalfDensity → LocalSparsePlanarProj X R ε h →
        ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a := by
  let C : ℕ → Set Config := fun n =>
    {X : Config | X.HalfDensity ∧ LocalSparsePlanarProj X (n + 2) (1 / ((n : ℝ) + 1)) h}
  have hHalf : ∀ n, ∀ X ∈ C n, X.HalfDensity := fun _ _ hX => hX.1
  have hLim : GapLimits C := by
    intro n X t Y hn hX hv hbY hgY
    -- For each `j`, apply `LocalSparsePlanarProj` at `z = -(t j)`.
    have hloc (j : ℕ) := (hX j).2 (-(t j))
    choose O Yfin hdist_Y hcard_Y using hloc
    let ε (j : ℕ) : ℝ := 1 / ((n j : ℝ) + 1)
    let Yshift (j : ℕ) : Finset E2 := (Yfin j).image (fun p => p + projY (O j (t j)))
    let Nk (j : ℕ) : Config2 := finsetConfig2 (Yshift j)
    -- Subsequence `s₁` where `O (n' k) → O_lim`.
    obtain ⟨s₁, O_lim, hs₁, hO_lim⟩ := O4_compact_subseq O
    -- Uniform counting bounds on integer balls for `Nk ∘ s₁` (after shifting away finite initial terms).
    have hcount_bd : ∀ r : ℕ, ∃ M : ℕ, ∀ k : ℕ, ((Nk (s₁ k)).window (r : ℝ)).card ≤ M := by
      intro r
      let r1 : ℕ := max r 1
      have hr1_ge1 : 1 ≤ r1 := le_max_right r 1
      have hev : ∀ᶠ k in atTop, r1 ≤ n (s₁ k) + 2 := by
        have ht : Tendsto (fun k => n (s₁ k)) atTop atTop := hn.comp hs₁.tendsto_atTop
        exact (ht.eventually_ge_atTop r1).mono fun k hk => by omega
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
      let M_tail : ℕ := Nat.ceil ((alpha + 1) * Real.pi * (r1 : ℝ) ^ 2 + h (r1 : ℝ))
      let M_init : ℕ := (Finset.range K).sup fun k => ((Nk (s₁ k)).window (r : ℝ)).card
      refine ⟨max M_init M_tail, fun k => ?_⟩
      by_cases hk : k < K
      · exact (Finset.le_sup (f := fun k => ((Nk (s₁ k)).window (r : ℝ)).card)
          (Finset.mem_range.mpr hk)).trans (le_max_left _ _)
      · push Not at hk
        have hle_n : r1 ≤ n (s₁ k) + 2 := hK k hk
        -- Every site in `(Nk (s₁ k)).window r` maps into `(Yfin (s₁ k)).filter (dist · (-projY (O (s₁ k) (t (s₁ k)))) < r1)`.
        have hcard_le : ((Nk (s₁ k)).window (r : ℝ)).card ≤
            ((Yfin (s₁ k)).filter fun p => dist p (-projY (O (s₁ k) (t (s₁ k)))) < (r1 : ℝ)).card := by
          let f : (Nk (s₁ k)).Site → E2 := fun q => q.val - projY (O (s₁ k) (t (s₁ k)))
          have hinj : Set.InjOn f (((Nk (s₁ k)).window (r : ℝ)) : Set (Nk (s₁ k)).Site) := by
            intro a _ b _ hab
            apply Subtype.ext
            dsimp only [f] at hab; exact sub_left_inj.mp hab
          rw [← Finset.card_image_of_injOn hinj]
          refine Finset.card_le_card fun p hp => ?_
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨p₀, hp₀, hqeq⟩ := Finset.mem_image.mp q.property
          have hpeq : f q = p₀ := by dsimp only [f]; rw [← hqeq]; abel
          refine Finset.mem_filter.mpr ⟨by rwa [hpeq], ?_⟩
          have hqn0 := Config2.mem_window.mp hq
          have hqn : ‖q.val‖ < (r : ℝ) := hqn0
          have hr_le : (r : ℝ) ≤ (r1 : ℝ) := by exact_mod_cast le_max_left r 1
          rw [dist_eq_norm]
          have : f q - -projY (O (s₁ k) (t (s₁ k))) = q.val := by dsimp only [f]; abel
          rw [this]; linarith
        have hbound := hcard_Y (s₁ k) (-projY (O (s₁ k) (t (s₁ k)))) r1 hr1_ge1 hle_n
        have hε_le1 : ε (s₁ k) ≤ 1 := by
          dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
        have hle_real : (((Nk (s₁ k)).window (r : ℝ)).card : ℝ) ≤ (M_tail : ℝ) := by
          have hc1 : (((Nk (s₁ k)).window (r : ℝ)).card : ℝ) ≤
              (((Yfin (s₁ k)).filter fun p => dist p (-projY (O (s₁ k) (t (s₁ k)))) < (r1 : ℝ)).card : ℝ) := by
            exact_mod_cast hcard_le
          have h1 : (alpha + 1 / ((n (s₁ k) : ℝ) + 1)) * Real.pi * (r1 : ℝ) ^ 2 ≤
              (alpha + 1) * Real.pi * (r1 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by dsimp only [ε] at hε_le1; linarith) Real.pi_pos.le)
              (sq_nonneg _)
          have h2 : (alpha + 1 / ((n (s₁ k) : ℝ) + 1)) * Real.pi * (r1 : ℝ) ^ 2 + h (r1 : ℝ) ≤
              (alpha + 1) * Real.pi * (r1 : ℝ) ^ 2 + h (r1 : ℝ) := by linarith
          exact (hc1.trans hbound).trans (h2.trans (Nat.le_ceil _))
        have hle_nat : ((Nk (s₁ k)).window (r : ℝ)).card ≤ M_tail := by exact_mod_cast hle_real
        exact hle_nat.trans (le_max_right _ _)
    obtain ⟨s₂, N, hs₂, hvN⟩ := vague_compact_counting_2d hcount_bd
    let s : ℕ → ℕ := s₁ ∘ s₂
    have hs : StrictMono s := hs₁.comp hs₂
    have hn_s : Tendsto (fun k => n (s k)) atTop atTop := hn.comp hs.tendsto_atTop
    have hv_sub : Config.Vague (fun k => (X (s k)).translate (t (s k))) Y := fun f hc hfc =>
      (hv f hc hfc).comp hs.tendsto_atTop
    have hv_rot : Config.Vague (fun k => ((X (s k)).translate (t (s k))).rotate (O (s k))) (Y.rotate O_lim) :=
      vague_rotate_limit hv_sub (fun x => (hO_lim x).comp hs₂.tendsto_atTop)
    -- Helper: upper bound on `N` in any ball `B(y, r)` via vague limit against a tent bump.
    have hN_ball_real (y : E2) (r : ℕ) (hr1 : 1 ≤ r) :
        (((N.translate (-y)).window (r : ℝ)).card : ℝ) ≤
          alpha * Real.pi * ((r + 1 : ℕ) : ℝ) ^ 2 + h ((r + 1 : ℕ) : ℝ) := by
      let g : E2 → ℝ := fun p => max 0 (min 1 ((r : ℝ) + 1 - dist p y))
      have hg_cont : Continuous g :=
        continuous_const.max (continuous_const.min (continuous_const.sub (continuous_id.dist continuous_const)))
      have hg_supp : HasCompactSupport g := by
        refine HasCompactSupport.intro (isCompact_closedBall y ((r : ℝ) + 1)) fun p hp => ?_
        rw [Metric.mem_closedBall] at hp; push Not at hp
        exact max_eq_left ((min_le_right _ _).trans (by linarith))
      have hge_N : (((N.translate (-y)).window (r : ℝ)).card : ℝ) ≤ ∑' j : N.Site, g (N.pos j) := by
        have hsub : (N.translate (-y)).window (r : ℝ) ⊆ (N.translate (-y)).window ((r : ℝ) + 1) := by
          intro j hj
          refine Config2.mem_window.mpr ?_
          have hlt0 := Config2.mem_window.mp hj
          linarith
        have hts : (∑' j : N.Site, g (N.pos j)) =
            ∑ j ∈ (N.translate (-y)).window ((r : ℝ) + 1), g (N.pos j) :=
          tsum_eq_sum fun j hj => by
            have hge' : (r : ℝ) + 1 ≤ ‖N.pos j + -y‖ := le_of_not_gt fun h => hj (Config2.mem_window.mpr h)
            have hd : (r : ℝ) + 1 ≤ dist (N.pos j) y := by simpa [dist_eq_norm, sub_eq_add_neg] using hge'
            exact max_eq_left ((min_le_right _ _).trans (by linarith))
        calc (((N.translate (-y)).window (r : ℝ)).card : ℝ)
            = ∑ _j ∈ (N.translate (-y)).window (r : ℝ), (1 : ℝ) := by simp
          _ = ∑ j ∈ (N.translate (-y)).window (r : ℝ), g (N.pos j) :=
              Finset.sum_congr rfl fun j hj => by
                have hlt0 := Config2.mem_window.mp hj
                have hlt : ‖N.pos j + -y‖ < (r : ℝ) := hlt0
                have hd : dist (N.pos j) y < (r : ℝ) := by simpa [dist_eq_norm, sub_eq_add_neg] using hlt
                dsimp only [g]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
          _ ≤ ∑ j ∈ (N.translate (-y)).window ((r : ℝ) + 1), g (N.pos j) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_left 0 _
          _ = ∑' j : N.Site, g (N.pos j) := hts.symm
      have hle_k (k : ℕ) (hk : r + 1 ≤ n (s k) + 2) :
          (∑' j : (Nk (s k)).Site, g ((Nk (s k)).pos j)) ≤
            (alpha + ε (s k)) * Real.pi * ((r + 1 : ℕ) : ℝ) ^ 2 + h ((r + 1 : ℕ) : ℝ) := by
        let Fk : Finset (Nk (s k)).Site := ((Nk (s k)).translate (-y)).window ((r : ℝ) + 1)
        have hsum_k : (∑' j : (Nk (s k)).Site, g ((Nk (s k)).pos j)) ≤ (Fk.card : ℝ) := by
          rw [tsum_eq_sum (s := Fk) fun j hj => by
            have hge' : (r : ℝ) + 1 ≤ ‖(Nk (s k)).pos j + -y‖ := le_of_not_gt fun h => hj (Config2.mem_window.mpr h)
            have hd : (r : ℝ) + 1 ≤ dist ((Nk (s k)).pos j) y := by simpa [dist_eq_norm, sub_eq_add_neg] using hge'
            exact max_eq_left ((min_le_right _ _).trans (by linarith))]
          calc (∑ j ∈ Fk, g ((Nk (s k)).pos j)) ≤ ∑ _j ∈ Fk, (1 : ℝ) :=
                Finset.sum_le_sum fun j _ => max_le zero_le_one (min_le_left _ _)
            _ = (Fk.card : ℝ) := by simp
        have hcard_le : Fk.card ≤
            ((Yfin (s k)).filter fun p => dist p (y - projY (O (s k) (t (s k)))) < ((r + 1 : ℕ) : ℝ)).card := by
          let f : (Nk (s k)).Site → E2 := fun q => q.val - projY (O (s k) (t (s k)))
          have hinj : Set.InjOn f (Fk : Set (Nk (s k)).Site) := by
            intro a _ b _ hab; apply Subtype.ext; dsimp only [f] at hab; exact sub_left_inj.mp hab
          rw [← Finset.card_image_of_injOn hinj]
          refine Finset.card_le_card fun p hp => ?_
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨p₀, hp₀, hqeq⟩ := Finset.mem_image.mp q.property
          have hpeq : f q = p₀ := by dsimp only [f]; rw [← hqeq]; abel
          refine Finset.mem_filter.mpr ⟨by rwa [hpeq], ?_⟩
          have hqn0 := Config2.mem_window.mp hq
          have hqn : ‖q.val + -y‖ < (r : ℝ) + 1 := hqn0
          rw [dist_eq_norm]
          have : f q - (y - projY (O (s k) (t (s k)))) = q.val + -y := by dsimp only [f]; abel
          rw [this]; simpa using hqn
        have hcard_le_r : (Fk.card : ℝ) ≤
            (((Yfin (s k)).filter fun p => dist p (y - projY (O (s k) (t (s k)))) < ((r + 1 : ℕ) : ℝ)).card : ℝ) := by
          exact_mod_cast hcard_le
        exact (hsum_k.trans hcard_le_r).trans
          (hcard_Y (s k) (y - projY (O (s k) (t (s k)))) (r + 1) (by omega) hk)
      have hlim_rhs : Tendsto (fun k =>
          (alpha + ε (s k)) * Real.pi * ((r + 1 : ℕ) : ℝ) ^ 2 + h ((r + 1 : ℕ) : ℝ))
          atTop (𝓝 (alpha * Real.pi * ((r + 1 : ℕ) : ℝ) ^ 2 + h ((r + 1 : ℕ) : ℝ))) := by
        have hε0 : Tendsto (fun k => ε (s k)) atTop (𝓝 0) := by
          have hnat : Tendsto (fun k => ((n (s k) : ℝ) + 1)) atTop atTop :=
            (tendsto_natCast_atTop_atTop.comp hn_s).atTop_add tendsto_const_nhds
          have heq : (fun k => ε (s k)) = (fun r : ℝ => r⁻¹) ∘ (fun k => ((n (s k) : ℝ) + 1)) := by
            funext k; simp [ε, one_div]
          rw [heq]; exact tendsto_inv_atTop_zero.comp hnat
        have h1 : Tendsto (fun k => alpha + ε (s k)) atTop (𝓝 alpha) := by
          simpa using tendsto_const_nhds.add hε0
        exact ((h1.mul_const Real.pi).mul_const (((r + 1 : ℕ) : ℝ) ^ 2)).add tendsto_const_nhds
      have hlim_lhs : Tendsto (fun k => ∑' j : (Nk (s k)).Site, g ((Nk (s k)).pos j))
          atTop (𝓝 (∑' j : N.Site, g (N.pos j))) := hvN g hg_cont hg_supp
      have hle_lim : (∑' j : N.Site, g (N.pos j)) ≤
          alpha * Real.pi * ((r + 1 : ℕ) : ℝ) ^ 2 + h ((r + 1 : ℕ) : ℝ) :=
        le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
          ((hn_s.eventually_ge_atTop (r + 1)).mono fun k hk => hle_k k (by omega))
      exact hge_N.trans hle_lim
    -- (a) `N.TranslationBounded`
    have hN_tb : N.TranslationBounded := by
      refine ⟨Nat.ceil (alpha * Real.pi * ((2 : ℕ) : ℝ) ^ 2 + h ((2 : ℕ) : ℝ)), fun y => ?_⟩
      have h1 := hN_ball_real (-y) 1 le_rfl
      have hneg : -(-y) = y := neg_neg y
      rw [hneg] at h1
      have h1' : (((N.translate y).window 1).card : ℝ) ≤
          alpha * Real.pi * ((2 : ℕ) : ℝ) ^ 2 + h ((2 : ℕ) : ℝ) := by simpa using h1
      have hle : (((N.translate y).window 1).card : ℝ) ≤
          (Nat.ceil (alpha * Real.pi * ((2 : ℕ) : ℝ) ^ 2 + h ((2 : ℕ) : ℝ)) : ℝ) :=
        h1'.trans (Nat.le_ceil _)
      exact_mod_cast hle
    -- (b) Upper centered-disk density of `N` is `≤ α`.
    have hN_dens : ∀ δ : ℝ, 0 < δ → ∀ᶠ R : ℝ in atTop,
        ((N.window R).card : ℝ) / (Real.pi * R ^ 2) ≤ alpha + δ := by
      intro δ hδ
      have hratio : Tendsto (fun R : ℝ => (((Nat.ceil R + 1 : ℕ) : ℝ) / R)) atTop (𝓝 1) := by
        have hlo : ∀ᶠ R : ℝ in atTop, (1 : ℝ) ≤ ((Nat.ceil R + 1 : ℕ) : ℝ) / R := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          rw [le_div_iff₀ hR, one_mul]; push_cast; linarith [Nat.le_ceil R]
        have hhi : ∀ᶠ R : ℝ in atTop, ((Nat.ceil R + 1 : ℕ) : ℝ) / R ≤ 1 + 2 * R⁻¹ := by
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
          rw [div_le_iff₀ (by linarith)]
          have hlt : (Nat.ceil R : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
          have hrew : (1 + 2 * R⁻¹) * R = R + 2 := by field_simp [(by linarith : R ≠ 0)]
          rw [hrew]; push_cast; linarith
        have ht_hi : Tendsto (fun R : ℝ => (1 : ℝ) + 2 * R⁻¹) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul 2)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_hi hlo hhi
      have hceil_atTop : Tendsto (fun R : ℝ => ((Nat.ceil R + 1 : ℕ) : ℝ)) atTop atTop := by
        refine tendsto_atTop_mono (fun R => ?_) tendsto_id
        dsimp only [id]; push_cast; linarith [Nat.le_ceil R]
      have hterm1 : Tendsto (fun R : ℝ => alpha * (((Nat.ceil R + 1 : ℕ) : ℝ) / R) ^ 2) atTop (𝓝 alpha) := by
        simpa using (hratio.pow 2).const_mul alpha
      have hterm2 : Tendsto (fun R : ℝ =>
          (h ((Nat.ceil R + 1 : ℕ) : ℝ) / ((Nat.ceil R + 1 : ℕ) : ℝ) ^ 2) *
            (((Nat.ceil R + 1 : ℕ) : ℝ) / R) ^ 2 / Real.pi) atTop (𝓝 0) := by
        have hlo := h_littleO.comp hceil_atTop
        simpa using ((hlo.mul (hratio.pow 2)).div_const Real.pi)
      have hsum_t : Tendsto (fun R : ℝ =>
          alpha * (((Nat.ceil R + 1 : ℕ) : ℝ) / R) ^ 2 +
          (h ((Nat.ceil R + 1 : ℕ) : ℝ) / ((Nat.ceil R + 1 : ℕ) : ℝ) ^ 2) *
            (((Nat.ceil R + 1 : ℕ) : ℝ) / R) ^ 2 / Real.pi) atTop (𝓝 alpha) := by
        simpa using hterm1.add hterm2
      have hev := (hsum_t.eventually (gt_mem_nhds (by linarith : alpha < alpha + δ))).and
        (eventually_ge_atTop (1 : ℝ))
      refine hev.mono fun R ⟨hR_lt, hR1⟩ => ?_
      let r : ℕ := Nat.ceil R
      have hr1 : 1 ≤ r := by
        have : (1 : ℝ) ≤ (r : ℝ) := hR1.trans (Nat.le_ceil R)
        exact_mod_cast this
      have hsub : N.window R ⊆ (N.translate (-0)).window (r : ℝ) := by
        intro i hi
        refine Config2.mem_window.mpr ?_
        have hni : ‖N.pos i‖ < R := Config2.mem_window.mp hi
        simpa [Config2.translate] using hni.trans_le (Nat.le_ceil R)
      have hcard_le : ((N.window R).card : ℝ) ≤
          alpha * Real.pi * ((r + 1 : ℕ) : ℝ) ^ 2 + h ((r + 1 : ℕ) : ℝ) :=
        (by exact_mod_cast Finset.card_le_card hsub : ((N.window R).card : ℝ) ≤
          (((N.translate (-0)).window (r : ℝ)).card : ℝ)).trans (hN_ball_real 0 r hr1)
      have hR_pos : 0 < R := by linarith
      have hrp_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hdiv_eq : (alpha * Real.pi * ((r + 1 : ℕ) : ℝ) ^ 2 + h ((r + 1 : ℕ) : ℝ)) / (Real.pi * R ^ 2) =
          alpha * (((r + 1 : ℕ) : ℝ) / R) ^ 2 +
          (h ((r + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2) *
            (((r + 1 : ℕ) : ℝ) / R) ^ 2 / Real.pi := by
        field_simp [Real.pi_pos.ne', hR_pos.ne', hrp_ne]
      exact ((div_le_div_of_nonneg_right hcard_le (by positivity)).trans_eq hdiv_eq).trans hR_lt.le
    -- (c) Every transverse projection of `Y.rotate O_lim` lies in `N`.
    have hproj : ∀ i : (Y.rotate O_lim).Site, ∃ j : N.Site, projY ((Y.rotate O_lim).pos i) = N.pos j := by
      intro i
      by_contra hnot
      push Not at hnot
      let p : E2 := projY ((Y.rotate O_lim).pos i)
      let near : Finset E2 := (N.window (‖p‖ + 1)).image N.pos
      have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ j : N.Site, 2 * δ ≤ dist (N.pos j) p := by
        by_cases hne : near.Nonempty
        · obtain ⟨q₀, hq₀, hmin⟩ := near.exists_min_image (fun q => dist q p) hne
          obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hq₀
          have hpos : 0 < dist (N.pos j₀) p := dist_pos.mpr (Ne.symm (hnot j₀))
          refine ⟨min (1 / 4) (dist (N.pos j₀) p / 2), lt_min (by norm_num) (by linarith),
            (min_le_left _ _).trans_lt (by norm_num), fun j => ?_⟩
          by_cases hwin : j ∈ N.window (‖p‖ + 1)
          · have hle := hmin (N.pos j) (Finset.mem_image_of_mem _ hwin)
            have h1 : min (1 / 4) (dist (N.pos j₀) p / 2) ≤ dist (N.pos j₀) p / 2 := min_le_right _ _
            linarith
          · have hge : ‖p‖ + 1 ≤ ‖N.pos j‖ := le_of_not_gt fun hlt => hwin (Config2.mem_window.mpr hlt)
            have ht := dist_triangle (N.pos j) p (0 : E2)
            simp only [dist_zero_right] at ht
            have h1 : min (1 / 4) (dist (N.pos j₀) p / 2) ≤ 1 / 4 := min_le_left _ _
            linarith
        · refine ⟨1 / 4, by norm_num, by norm_num, fun j => ?_⟩
          have hwin : j ∉ N.window (‖p‖ + 1) := fun h => hne ⟨N.pos j, Finset.mem_image_of_mem _ h⟩
          have hge : ‖p‖ + 1 ≤ ‖N.pos j‖ := le_of_not_gt fun hlt => hwin (Config2.mem_window.mpr hlt)
          have ht := dist_triangle (N.pos j) p (0 : E2)
          simp only [dist_zero_right] at ht; linarith
      obtain ⟨δ, hδ_pos, _, hδ_far⟩ := hδ_ex
      -- Bump around `(Y.rotate O_lim).pos i` shows `W_k` has a point within `δ / 2` eventually.
      let x₀ : E4 := (Y.rotate O_lim).pos i
      let φ : E4 → ℝ := fun x => max 0 (1 - dist x x₀ / (δ / 2))
      have hφ_cont : Continuous φ :=
        continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const (δ / 2)))
      have hφ_supp : HasCompactSupport φ := by
        refine HasCompactSupport.intro (isCompact_closedBall x₀ (δ / 2)) fun x hx => ?_
        rw [Metric.mem_closedBall] at hx; push Not at hx
        exact max_eq_left (by linarith [(one_le_div (by positivity : 0 < δ / 2)).mpr hx.le])
      have hφ_ge1 : (1 : ℝ) ≤ ∑' l : (Y.rotate O_lim).Site, φ ((Y.rotate O_lim).pos l) := by
        have hfin : (Function.support fun l : (Y.rotate O_lim).Site => φ ((Y.rotate O_lim).pos l)).Finite := by
          refine ((Y.rotate O_lim).finite (‖x₀‖ + δ / 2 + 1)).subset fun l hl => ?_
          change φ ((Y.rotate O_lim).pos l) ≠ 0 at hl
          change ‖(Y.rotate O_lim).pos l‖ < ‖x₀‖ + δ / 2 + 1
          have hlt : dist ((Y.rotate O_lim).pos l) x₀ < δ / 2 := by
            by_contra hge; push Not at hge
            exact hl (max_eq_left (by linarith [(one_le_div (by positivity : 0 < δ / 2)).mpr hge]))
          have ht := dist_triangle ((Y.rotate O_lim).pos l) x₀ (0 : E4)
          simp only [dist_zero_right] at ht; linarith
        have hsum : Summable (fun l : (Y.rotate O_lim).Site => φ ((Y.rotate O_lim).pos l)) :=
          summable_of_ne_finset_zero (s := hfin.toFinset) fun l hl => by
            by_contra hne; exact hl (hfin.mem_toFinset.mpr hne)
        have hle := hsum.le_tsum i fun l _ => le_max_left 0 _
        simpa [φ, x₀] using hle
      have hev_W : ∀ᶠ k in atTop,
          ∃ l : (X (s k)).Site, dist (O (s k) ((X (s k)).pos l + t (s k))) x₀ < δ / 2 := by
        have ht := (hv_rot φ hφ_cont hφ_supp).eventually (lt_mem_nhds (by linarith : (0 : ℝ) < ∑' l : (Y.rotate O_lim).Site, φ ((Y.rotate O_lim).pos l)))
        refine ht.mono fun k hk => ?_
        by_contra hall; push Not at hall
        have h0 : (∑' l : (((X (s k)).translate (t (s k))).rotate (O (s k))).Site,
            φ ((((X (s k)).translate (t (s k))).rotate (O (s k))).pos l)) = 0 := by
          have hzero : ∀ l : (((X (s k)).translate (t (s k))).rotate (O (s k))).Site,
              φ ((((X (s k)).translate (t (s k))).rotate (O (s k))).pos l) = 0 := by
            intro l
            change max 0 (1 - dist (O (s k) ((X (s k)).pos l + t (s k))) x₀ / (δ / 2)) = 0
            exact max_eq_left (by linarith [(one_le_div (by positivity : 0 < δ / 2)).mpr (hall l)])
          simp only [hzero, tsum_zero]
        linarith
      -- Test `hvN` against bump `ψ` centered at `p` of radius `2 * δ`!
      let ψ : E2 → ℝ := fun q => max 0 (1 - dist q p / (2 * δ))
      have hψ_cont : Continuous ψ :=
        continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const (2 * δ)))
      have hψ_supp : HasCompactSupport ψ := by
        refine HasCompactSupport.intro (isCompact_closedBall p (2 * δ)) fun q hq => ?_
        rw [Metric.mem_closedBall] at hq; push Not at hq
        exact max_eq_left (by linarith [(one_le_div (by positivity : 0 < 2 * δ)).mpr hq.le])
      have hψ_N : (∑' j : N.Site, ψ (N.pos j)) = 0 := by
        simp only [show ∀ j : N.Site, ψ (N.pos j) = 0 from fun j =>
            max_eq_left (by linarith [(one_le_div (by positivity : 0 < 2 * δ)).mpr (hδ_far j)]),
          tsum_zero]
      have hε_small : ∀ᶠ k in atTop, ε (s k) < δ / 2 := by
        have hε0 : Tendsto (fun k => ε (s k)) atTop (𝓝 0) := by
          have hnat : Tendsto (fun k => ((n (s k) : ℝ) + 1)) atTop atTop :=
            (tendsto_natCast_atTop_atTop.comp hn_s).atTop_add tendsto_const_nhds
          have heq : (fun k => ε (s k)) = (fun r : ℝ => r⁻¹) ∘ (fun k => ((n (s k) : ℝ) + 1)) := by
            funext k; simp [ε, one_div]
          rw [heq]; exact tendsto_inv_atTop_zero.comp hnat
        exact hε0.eventually (gt_mem_nhds (by positivity))
      have hn_big : ∀ᶠ k in atTop, ‖x₀‖ + δ / 2 < ((n (s k) + 2 : ℕ) : ℝ) := by
        obtain ⟨M, hM⟩ := exists_nat_gt (‖x₀‖ + δ / 2)
        exact (hn_s.eventually_ge_atTop M).mono fun k hk => by
          have : (M : ℝ) ≤ ((n (s k) + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ n (s k) + 2)
          linarith
      have hge_half : ∀ᶠ k in atTop, (1 / 2 : ℝ) ≤ ∑' j : (Nk (s k)).Site, ψ ((Nk (s k)).pos j) := by
        refine (hev_W.and (hε_small.and hn_big)).mono fun k ⟨⟨l, hl⟩, hεk, hnk⟩ => ?_
        have hdist_z : dist ((X (s k)).pos l) (-(t (s k))) < ((n (s k) + 2 : ℕ) : ℝ) := by
          rw [dist_eq_norm, sub_neg_eq_add, ← (O (s k)).norm_map]
          have ht := dist_triangle (O (s k) ((X (s k)).pos l + t (s k))) x₀ (0 : E4)
          simp only [dist_zero_right] at ht; linarith
        obtain ⟨y₀, hy₀, hdy₀⟩ := hdist_Y (s k) l hdist_z
        let q : E2 := y₀ + projY (O (s k) (t (s k)))
        have hq_mem : q ∈ Yshift (s k) := Finset.mem_image_of_mem _ hy₀
        have hproj_dist : dist (projY (O (s k) ((X (s k)).pos l + t (s k)))) p < δ / 2 := by
          have hdiff : projY (O (s k) ((X (s k)).pos l + t (s k))) - p =
              projY (O (s k) ((X (s k)).pos l + t (s k)) - x₀) := by
            ext j; fin_cases j <;> simp [projY, p, x₀]
          rw [dist_eq_norm, hdiff]
          have hproj_le : ∀ v : E4, ‖projY v‖ ≤ ‖v‖ := fun v => by
            have hsq : ‖projY v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              simp only [Fin.sum_univ_two, Fin.sum_univ_four, projY, Matrix.cons_val_zero,
                Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
              nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
            nlinarith [norm_nonneg (projY v), norm_nonneg v]
          exact (hproj_le _).trans_lt (by simpa [dist_eq_norm] using hl)
        have hq_dist_p : dist q p < δ := by
          have hlin : projY (O (s k) ((X (s k)).pos l + t (s k))) - q =
              projY (O (s k) ((X (s k)).pos l)) - y₀ := by
            rw [map_add]; ext j; fin_cases j <;> simp [projY, q]
          have h1 : dist (projY (O (s k) ((X (s k)).pos l + t (s k)))) q ≤ ε (s k) := by
            dsimp only [ε]; rw [dist_eq_norm, hlin]; simpa [dist_eq_norm] using hdy₀
          have ht := dist_triangle q (projY (O (s k) ((X (s k)).pos l + t (s k)))) p
          rw [dist_comm q (projY (O (s k) ((X (s k)).pos l + t (s k))))] at ht; linarith
        have hψq : (1 / 2 : ℝ) ≤ ψ q := by
          have hdiv : dist q p / (2 * δ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          exact (by linarith : (1 / 2 : ℝ) ≤ 1 - dist q p / (2 * δ)).trans (le_max_right _ _)
        have hsum : Summable (fun j : (Nk (s k)).Site => ψ ((Nk (s k)).pos j)) :=
          summable_of_ne_finset_zero (s := ((Yshift (s k)).attach : Finset (Nk (s k)).Site))
            fun j hj => absurd (Finset.mem_attach (Yshift (s k)) j) hj
        exact hψq.trans (hsum.le_tsum ⟨q, hq_mem⟩ fun _ _ => le_max_left 0 _)
      have hlim_ψ := hvN ψ hψ_cont hψ_supp
      rw [hψ_N] at hlim_ψ
      have hge0 : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto hlim_ψ hge_half
      linarith
    have hrig_rot : (Y.rotate O_lim).Rigid :=
      section3_case1_rigid hPack hBall (hbY.rotate O_lim) (hgY.rotate O_lim) hN_tb hproj hN_dens
    exact (Config.Rigid.rotate_iff O_lim Y).mp hrig_rot
  obtain ⟨n₀, a₀, ha₀, hcomp⟩ := hGap C hHalf hLim
  exact ⟨n₀ + 2, 1 / ((n₀ : ℝ) + 1), a₀, by omega, by positivity, ha₀,
    fun X hXd hXloc a ha1 ha2 => hcomp n₀ le_rfl X ⟨hXd, hXloc⟩ a ha1 ha2⟩

/-! ### Theorem 2: Perturbed Parallel Planar Bravais Layers -/

private theorem nonempty_of_unitGap {Y : Config} (hg : Y.UnitGap) : Nonempty Y.Site := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨φ, hφc, hφs, hφ0, _, _⟩ := positive_probe_4d (r := 1) zero_lt_one
  have h1 := hg φ hφc hφs
  have h0 : HasSum (fun i : Y.Site => (𝓕 φ) (Y.pos i)) 0 := by
    have : (fun i : Y.Site => (𝓕 φ) (Y.pos i)) = 0 := funext fun i => h.elim i
    rw [this]; exact hasSum_zero
  have heq := h1.unique h0
  rw [hφ0, mul_one] at heq; norm_num at heq

/-- Diagonal compactness for `PlanarBravaisLayers` under vague convergence to a translation-bounded
configuration: a vague limit of `PlanarBravaisLayers` with covolumes `≤ √3 + ε_k` (`ε_k → 0`)
and `O = id` still has `PlanarBravaisLayers` with covolume `≤ √3` and `O = id`. -/
private theorem bravais_layers_of_vague {W : ℕ → Config} {Y : Config} {ε : ℕ → ℝ}
    (hv : Config.Vague W Y)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (_hε_nn : ∀ k, 0 ≤ ε k)
    (hlay : ∀ k, ∃ (I : Type) (y p : I → E2) (b : I → Fin 2 → E2)
      (e : I × (Fin 2 → ℤ) ≃ (W k).Site),
      (∀ i, LinearIndependent ℝ (b i) ∧ covol2 (b i) ≤ Real.sqrt 3 + ε k) ∧
      ∀ i n, (W k).pos (e (i, n)) = combine2 (p i + shift2 (b i) n) (y i)) :
    ∃ (I : Type) (y p : I → E2) (b : I → Fin 2 → E2)
      (e : I × (Fin 2 → ℤ) ≃ Y.Site),
      (∀ i, LinearIndependent ℝ (b i) ∧ covol2 (b i) ≤ Real.sqrt 3) ∧
      ∀ i n, Y.pos (e (i, n)) = combine2 (p i + shift2 (b i) n) (y i) := by
  -- Step 1: Uniform window bounds `((W k).window (j + 2)).card ≤ N j` for all `j, k`.
  have hwin_bd (j : ℕ) : ∃ N : ℕ, ∀ k : ℕ, ((W k).window ((j + 2 : ℕ) : ℝ)).card ≤ N := by
    obtain ⟨C, _, hC⟩ := vague_window_bound hv ((j + 2 : ℕ) : ℝ)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hC
    let M_init : ℕ := (Finset.range K).sup fun k => ((W k).window ((j + 2 : ℕ) : ℝ)).card
    let M_tail : ℕ := Nat.ceil C
    refine ⟨max M_init M_tail, fun k => ?_⟩
    by_cases hk : k < K
    · exact (Finset.le_sup (f := fun k => ((W k).window ((j + 2 : ℕ) : ℝ)).card)
        (Finset.mem_range.mpr hk)).trans (le_max_left _ _)
    · push Not at hk
      have hlt := hK k hk
      have hle : (((W k).window ((j + 2 : ℕ) : ℝ)).card : ℝ) ≤ (M_tail : ℝ) :=
        hlt.le.trans (Nat.le_ceil C)
      exact (by exact_mod_cast hle : ((W k).window ((j + 2 : ℕ) : ℝ)).card ≤ M_tail).trans
        (le_max_right _ _)
  choose N hN using hwin_bd
  obtain ⟨Emax, hEmax⟩ : ∃ E : ℝ, 0 ≤ E ∧ ∀ k, ε k ≤ E := by
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hε0.eventually (gt_mem_nhds zero_lt_one))
    by_cases hK0 : K = 0
    · exact ⟨1, zero_le_one, fun k => (hK k (by omega)).le⟩
    · refine ⟨(Finset.range K).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun k => max 1 (ε k)), ?_, fun k => ?_⟩
      · exact zero_le_one.trans ((le_max_left 1 (ε 0)).trans
          (Finset.le_sup' (f := fun k => max 1 (ε k)) (Finset.mem_range.mpr (by omega))))
      · by_cases hk : k < K
        · exact (le_max_right 1 (ε k)).trans
            (Finset.le_sup' (f := fun k => max 1 (ε k)) (Finset.mem_range.mpr hk))
        · exact (hK k (by omega)).le.trans ((le_max_left 1 (ε 0)).trans
            (Finset.le_sup' (f := fun k => max 1 (ε k)) (Finset.mem_range.mpr (by omega))))
  let Cmax : ℝ := Real.sqrt 3 + Emax
  have hCmax_pos : 0 < Cmax := by
    dsimp only [Cmax]
    have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
    linarith [hEmax.1]
  -- Shortest vector lower bound `c_j = 1 / (N j + 1)` and basis norm upper bound `M_j = 2 * Cmax / c_j`.
  let cB (j : ℕ) : ℝ := 1 / ((N j : ℝ) + 1)
  let MB (j : ℕ) : ℝ := 2 * Cmax / cB j
  have hcB_pos (j : ℕ) : 0 < cB j := by dsimp only [cB]; positivity
  have hMB_pos (j : ℕ) : 0 < MB j := by dsimp only [MB]; positivity
  -- Helper: norm² of `combine2 x y` is `‖x‖² + ‖y‖²`.
  have hcomb_sq (x y : E2) : ‖combine2 x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, combine2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    ring
  have hcomb_le (x y : E2) : ‖x‖ ≤ ‖combine2 x y‖ ∧ ‖y‖ ≤ ‖combine2 x y‖ := by
    have hsq := hcomb_sq x y
    constructor <;> nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (combine2 x y)]
  -- Encode layers of each `W k` into `FamilyL = (ℕ × ℕ) → Bool × E2 × E2 × E2 × E2`.
  let IndexL := ℕ × ℕ
  let EntryL := Bool × E2 × E2 × E2 × E2
  let FamilyL := IndexL → EntryL
  let InBoundsL (F : FamilyL) : Prop :=
    ∀ a : IndexL,
      ‖(F a).2.1‖ ≤ (a.1 : ℝ) ∧ ‖(F a).2.2.1‖ ≤ (a.1 : ℝ) ∧
      ‖(F a).2.2.2.1‖ ≤ MB a.1 ∧ ‖(F a).2.2.2.2‖ ≤ MB a.1
  -- For each `k`, normalize every layer to a reduced basis `r i` and closest point `q i`, and encode into `F k`.
  have hencode (k : ℕ) : ∃ F : FamilyL,
      InBoundsL F ∧
      (∀ a : IndexL, (F a).1 = true → a.2 < N a.1 ∧
        cB a.1 ≤ ‖(F a).2.2.2.1‖ ∧
        ‖(F a).2.2.2.1‖ ≤ ‖(F a).2.2.2.2‖ ∧
        0 ≤ ⟪(F a).2.2.2.1, (F a).2.2.2.2⟫_ℝ ∧
        ⟪(F a).2.2.2.1, (F a).2.2.2.2⟫_ℝ ≤ ‖(F a).2.2.2.1‖ ^ 2 / 2 ∧
        covol2 ![(F a).2.2.2.1, (F a).2.2.2.2] ≤ Real.sqrt 3 + ε k ∧
        (∀ n : Fin 2 → ℤ, (a.1 : ℝ) ≤ ‖combine2 ((F a).2.2.1 + shift2 ![(F a).2.2.2.1, (F a).2.2.2.2] n) (F a).2.1‖ + 1)) ∧
      ∃ eL : {a : IndexL // (F a).1 = true} × (Fin 2 → ℤ) ≃ (W k).Site,
        ∀ a n, (W k).pos (eL (a, n)) =
          combine2 ((F a.val).2.2.1 + shift2 ![(F a.val).2.2.2.1, (F a.val).2.2.2.2] n) (F a.val).2.1 := by
    obtain ⟨I, y, p, b, e, hb, hpos⟩ := hlay k
    -- Step A: Replace each `b i` with its reduced basis `r i` and reindex `ℤ²`.
    have hred (i : I) := exists_reduced_basis2 (hb i).1
    choose r hr_lin hr_range hr_cov hr_le hr_in0 hr_inhalf hr_min using hred
    have hsh_inj {b₀ : Fin 2 → E2} (hb₀ : LinearIndependent ℝ b₀) : Function.Injective (shift2 b₀) := by
      intro n m hnm
      have h0 : ∑ j : Fin 2, ((n - m) j : ℝ) • b₀ j = 0 := by
        rw [Fin.sum_univ_two]; change shift2 b₀ (n - m) = 0
        have : shift2 b₀ (n - m) = shift2 b₀ n - shift2 b₀ m := by simp [shift2]; module
        rw [this, hnm, sub_self]
      have hlin := Fintype.linearIndependent_iff.mp hb₀ _ h0
      funext j; have : ((n j - m j : ℤ) : ℝ) = 0 := by simpa using hlin j
      have : n j - m j = 0 := Int.cast_eq_zero.mp this; omega
    have hex_reind (i : I) (n : Fin 2 → ℤ) : ∃ m : Fin 2 → ℤ, shift2 (r i) n = shift2 (b i) m := by
      have : shift2 (r i) n ∈ Set.range (shift2 (b i)) := by rw [← hr_range i]; exact ⟨n, rfl⟩
      obtain ⟨m, hm⟩ := this; exact ⟨m, hm.symm⟩
    choose reind hreind using hex_reind
    have hreind_bij (i : I) : Function.Bijective (reind i) := by
      constructor
      · intro n₁ n₂ h; exact hsh_inj (hr_lin i) (by rw [hreind i n₁, hreind i n₂, h])
      · intro m
        have : shift2 (b i) m ∈ Set.range (shift2 (r i)) := by rw [hr_range i]; exact ⟨m, rfl⟩
        obtain ⟨n, hn⟩ := this; exact ⟨n, hsh_inj (hb i).1 (by rw [← hreind i n, hn])⟩
    let eR (i : I) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) := Equiv.ofBijective (reind i) (hreind_bij i)
    -- Step B: For each layer `i : I`, pick a closest point `q i = p i + shift2 (r i) (n₀ i)` to the origin!
    have hex_min_pt (i : I) : ∃ n₀ : Fin 2 → ℤ,
        ∀ n : Fin 2 → ℤ,
          ‖combine2 (p i + shift2 (r i) n₀) (y i)‖ ≤ ‖combine2 (p i + shift2 (r i) n) (y i)‖ := by
      let R₀ : ℝ := ‖p i‖ + 1
      let Sfin : Finset (Fin 2 → ℤ) :=
        (shift2_finite_ball (hr_lin i) (2 * R₀)).toFinset
      have h0mem : (0 : Fin 2 → ℤ) ∈ Sfin := by
        refine (shift2_finite_ball (hr_lin i) (2 * R₀)).mem_toFinset.mpr ?_
        change ‖shift2 (r i) 0‖ ≤ 2 * R₀
        have : shift2 (r i) 0 = 0 := by simp [shift2]
        rw [this, norm_zero]; dsimp only [R₀]; linarith [norm_nonneg (p i)]
      obtain ⟨n₀, hn₀, hmin⟩ := Sfin.exists_min_image (fun n => ‖p i + shift2 (r i) n‖) ⟨0, h0mem⟩
      refine ⟨n₀, fun n => ?_⟩
      have hle_px : ‖p i + shift2 (r i) n₀‖ ≤ ‖p i + shift2 (r i) n‖ := by
        by_cases hmem : n ∈ Sfin
        · exact hmin n hmem
        · have hgt : 2 * R₀ < ‖shift2 (r i) n‖ := by
            by_contra hle'; push Not at hle'
            exact hmem ((shift2_finite_ball (hr_lin i) (2 * R₀)).mem_toFinset.mpr hle')
          have h0le : ‖p i + shift2 (r i) n₀‖ ≤ ‖p i‖ := by
            have := hmin 0 h0mem; simpa [shift2] using this
          have htri : ‖shift2 (r i) n‖ ≤ ‖p i + shift2 (r i) n‖ + ‖p i‖ := by
            calc ‖shift2 (r i) n‖ = ‖(p i + shift2 (r i) n) - p i‖ := by rw [add_sub_cancel_left]
              _ ≤ ‖p i + shift2 (r i) n‖ + ‖p i‖ := norm_sub_le _ _
          dsimp only [R₀] at hgt; linarith
      have hsq1 := hcomb_sq (p i + shift2 (r i) n₀) (y i)
      have hsq2 := hcomb_sq (p i + shift2 (r i) n) (y i)
      nlinarith [norm_nonneg (p i + shift2 (r i) n₀), norm_nonneg (p i + shift2 (r i) n),
        norm_nonneg (combine2 (p i + shift2 (r i) n₀) (y i)),
        norm_nonneg (combine2 (p i + shift2 (r i) n) (y i))]
    choose n₀ hn₀ using hex_min_pt
    let q (i : I) : E2 := p i + shift2 (r i) (n₀ i)
    let dMin (i : I) : ℝ := ‖combine2 (q i) (y i)‖
    -- Integer radius shell `rad i = Nat.find (exists_nat_gt (dMin i))`.
    let rad (i : I) : ℕ := Nat.find (exists_nat_gt (dMin i))
    have hrad_gt (i : I) : dMin i < (rad i : ℝ) := Nat.find_spec (exists_nat_gt (dMin i))
    have hrad_le (i : I) : (rad i : ℝ) ≤ dMin i + 1 := by
      cases heq : rad i with
      | zero => rw [Nat.cast_zero]; exact add_nonneg (norm_nonneg _) zero_le_one
      | succ m =>
        have hm : (m : ℝ) ≤ dMin i := by
          by_contra hlt; push Not at hlt
          have hmin : rad i ≤ m := Nat.find_min' (exists_nat_gt (dMin i)) hlt
          omega
        rw [Nat.cast_succ]; linarith
    -- For each shell `j : ℕ`, `{i : I | rad i = j}` injects into `(W k).window (j + 2)`!
    let shell_map (i : I) : (W k).Site := e (i, eR i (n₀ i))
    have hshell_pos (i : I) : (W k).pos (shell_map i) = combine2 (q i) (y i) := by
      dsimp only [shell_map, q, eR, Equiv.ofBijective_apply]; rw [hpos i (reind i (n₀ i)), ← hreind i (n₀ i)]
    have hshell_inj : Function.Injective shell_map := fun i₁ i₂ h =>
      congrArg Prod.fst (e.injective h)
    have hshell_fin (j : ℕ) : {i : I | rad i = j}.Finite := by
      refine (((W k).finite ((j + 2 : ℕ) : ℝ)).preimage hshell_inj.injOn).subset fun i hi => ?_
      change ‖(W k).pos (shell_map i)‖ < ((j + 2 : ℕ) : ℝ)
      rw [hshell_pos i]
      have h1 : dMin i < (j : ℝ) := by rw [← hi]; exact hrad_gt i
      push_cast; linarith
    let WinL (j : ℕ) : Finset I := (hshell_fin j).toFinset
    have hWinL_card (j : ℕ) : (WinL j).card ≤ N j := by
      have hsub : (WinL j).image shell_map ⊆ (W k).window ((j + 2 : ℕ) : ℝ) := by
        intro s hs
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
        refine Config.mem_window.mpr ?_
        rw [hshell_pos i]
        have h1 : rad i = j := (hshell_fin j).mem_toFinset.mp hi
        have h2 : dMin i < (j : ℝ) := by rw [← h1]; exact hrad_gt i
        push_cast; linarith
      rw [← Finset.card_image_of_injective _ hshell_inj]
      exact (Finset.card_le_card hsub).trans (hN j k)
    -- Shortest vector bound `cB (rad i) ≤ ‖r i 0‖` and upper bound `‖r i 1‖ ≤ MB (rad i)`.
    have hr0_ge (i : I) : cB (rad i) ≤ ‖r i 0‖ := by
      by_contra hlt; push Not at hlt
      let j := rad i
      -- The `N j + 1` points `q i + m • r i 0` (`m = 0..N j`) all lie inside `(W k).window (j + 2)`!
      let pts : Fin (N j + 1) → (W k).Site := fun m => e (i, eR i (n₀ i + ![(m.val : ℤ), 0]))
      have hpts_inj : Function.Injective pts := by
        intro m₁ m₂ h
        have h1 := (eR i).injective (congrArg Prod.snd (e.injective h))
        have h0 := congrFun h1 0
        simp only [Pi.add_apply, Matrix.cons_val_zero] at h0
        apply Fin.ext; omega
      have hpts_in (m : Fin (N j + 1)) : pts m ∈ (W k).window ((j + 2 : ℕ) : ℝ) := by
        refine Config.mem_window.mpr ?_
        dsimp only [pts, eR, Equiv.ofBijective_apply]; rw [hpos i _, ← hreind i _]
        have hsh : p i + shift2 (r i) (n₀ i + ![(m.val : ℤ), 0]) = q i + (m.val : ℝ) • r i 0 := by
          dsimp only [q]; unfold shift2; simp; module
        rw [hsh]
        have hcomb_add : combine2 (q i + (m.val : ℝ) • r i 0) (y i) =
            combine2 (q i) (y i) + combine2 ((m.val : ℝ) • r i 0) 0 := by
          ext l; fin_cases l <;> simp [combine2]
        rw [hcomb_add]
        have hnorm_m : ‖combine2 ((m.val : ℝ) • r i 0) 0‖ = (m.val : ℝ) * ‖r i 0‖ := by
          have hsq := hcomb_sq ((m.val : ℝ) • r i 0) 0
          rw [norm_zero, zero_pow (by norm_num), add_zero, norm_smul,
            Real.norm_of_nonneg (Nat.cast_nonneg _)] at hsq
          nlinarith [norm_nonneg (combine2 ((m.val : ℝ) • r i 0) 0),
            mul_nonneg (Nat.cast_nonneg (α := ℝ) m.val) (norm_nonneg (r i 0))]
        have hmul_lt : (m.val : ℝ) * ‖r i 0‖ < 1 := by
          by_cases hNj : N j = 0
          · have hm0 : m.val = 0 := by omega
            simp [hm0]
          · have hm_le : (m.val : ℝ) ≤ (N j : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp m.isLt
            have h1 : (m.val : ℝ) * ‖r i 0‖ ≤ (N j : ℝ) * ‖r i 0‖ :=
              mul_le_mul_of_nonneg_right hm_le (norm_nonneg _)
            have h2 : (N j : ℝ) * ‖r i 0‖ < (N j : ℝ) * cB j :=
              mul_lt_mul_of_pos_left hlt (by exact_mod_cast Nat.pos_of_ne_zero hNj)
            have h3 : (N j : ℝ) * cB j ≤ 1 := by
              dsimp only [cB]; rw [mul_one_div, div_le_one (by positivity)]; linarith
            linarith
        have h1 : ‖combine2 (q i) (y i)‖ < (j : ℝ) := hrad_gt i
        calc ‖combine2 (q i) (y i) + combine2 ((m.val : ℝ) • r i 0) 0‖
            ≤ ‖combine2 (q i) (y i)‖ + ‖combine2 ((m.val : ℝ) • r i 0) 0‖ := norm_add_le _ _
          _ < ((j + 2 : ℕ) : ℝ) := by rw [hnorm_m]; push_cast; linarith
      have hcard_big : N j + 1 ≤ ((W k).window ((j + 2 : ℕ) : ℝ)).card := by
        have hsub : Finset.univ.image pts ⊆ (W k).window ((j + 2 : ℕ) : ℝ) := by
          intro s hs; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hs; exact hpts_in m
        calc N j + 1 = (Finset.univ : Finset (Fin (N j + 1))).card := by simp
          _ = (Finset.univ.image pts).card := (Finset.card_image_of_injective _ hpts_inj).symm
          _ ≤ ((W k).window ((j + 2 : ℕ) : ℝ)).card := Finset.card_le_card hsub
      have hle_N := hN j k
      omega
    have hr1_le (i : I) : ‖r i 1‖ ≤ MB (rad i) := by
      have hdet := det2_sq_eq (r i)
      rw [← sq_abs, ← covol2_eq_abs_det2, hr_cov i] at hdet
      have hcov_le : covol2 (b i) ≤ Cmax := (hb i).2.trans (by dsimp only [Cmax]; linarith [hEmax.2 k])
      have h1 : ⟪r i 0, r i 1⟫_ℝ ^ 2 ≤ ‖r i 0‖ ^ 2 * ‖r i 1‖ ^ 2 / 4 := by
        have : ⟪r i 0, r i 1⟫_ℝ ≤ ‖r i 0‖ * ‖r i 1‖ / 2 := by
          nlinarith [hr_le i, hr_inhalf i, norm_nonneg (r i 0), norm_nonneg (r i 1)]
        nlinarith [hr_in0 i]
      have h2 : (3 / 4 : ℝ) * ‖r i 0‖ ^ 2 * ‖r i 1‖ ^ 2 ≤ Cmax ^ 2 := by
        nlinarith [covol2_pos_of_linIndep (hb i).1]
      have h3 : (1 / 4 : ℝ) * cB (rad i) ^ 2 * ‖r i 1‖ ^ 2 ≤ Cmax ^ 2 := by
        have h0sq : cB (rad i) ^ 2 ≤ ‖r i 0‖ ^ 2 := by nlinarith [hr0_ge i, hcB_pos (rad i)]
        nlinarith [sq_nonneg ‖r i 1‖]
      have h4 : cB (rad i) * ‖r i 1‖ ≤ 2 * Cmax := by nlinarith [norm_nonneg (r i 1), hCmax_pos]
      exact (le_div_iff₀ (hcB_pos (rad i))).mpr (by linarith)
    -- Number each shell `WinL j` to obtain an embedding `label : I ↪ IndexL`.
    let number (j : ℕ) : ↥(WinL j) ≃ Fin (WinL j).card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe (WinL j))
    let label (i : I) : IndexL :=
      (rad i, (number (rad i) ⟨i, (hshell_fin (rad i)).mem_toFinset.mpr rfl⟩).val)
    have hlabel_inj : Function.Injective label := by
      intro i₁ i₂ h
      have h1 : rad i₁ = rad i₂ := congrArg Prod.fst h
      have h2 : (number (rad i₁) ⟨i₁, (hshell_fin (rad i₁)).mem_toFinset.mpr rfl⟩).val =
          (number (rad i₂) ⟨i₂, (hshell_fin (rad i₂)).mem_toFinset.mpr rfl⟩).val := congrArg Prod.snd h
      have hsub : ∀ (j₁ j₂ : ℕ) (hj : j₁ = j₂) (x : ↥(WinL j₁)) (y : ↥(WinL j₂)),
          (number j₁ x).val = (number j₂ y).val → x.val = y.val := by
        rintro j _ rfl x y hxy
        exact congrArg Subtype.val ((number j).injective (Fin.ext hxy))
      exact hsub _ _ h1 _ _ h2
    let F : FamilyL := fun a =>
      if h : ∃ i : I, label i = a then
        (true, y h.choose, q h.choose, r h.choose 0, r h.choose 1)
      else (false, 0, 0, 0, 0)
    have hFon (i : I) : F (label i) = (true, y i, q i, r i 0, r i 1) := by
      have h : ∃ j : I, label j = label i := ⟨i, rfl⟩
      dsimp only [F]; rw [dite_eq_left h, hlabel_inj h.choose_spec]
    have hFo (a : IndexL) (ha : (F a).1 = true) : ∃ i : I, label i = a := by
      by_contra h; simp [F, h] at ha
    refine ⟨F, ?_, ?_, ?_⟩
    · intro a
      by_cases h : ∃ i : I, label i = a
      · obtain ⟨i, rfl⟩ := h; rw [hFon i]
        have hlt := hrad_gt i
        exact ⟨(hcomb_le (q i) (y i)).2.trans hlt.le,
          (hcomb_le (q i) (y i)).1.trans hlt.le,
          (hr_le i).trans (hr1_le i), hr1_le i⟩
      · simp [F, h, (hMB_pos a.1).le]
    · intro a ha
      obtain ⟨i, rfl⟩ := hFo a ha
      rw [hFon i]
      refine ⟨(number (rad i) ⟨i, _⟩).isLt.trans_le (hWinL_card (rad i)),
        hr0_ge i, hr_le i, hr_in0 i, hr_inhalf i, ?_, ?_⟩
      · have heq_r : ![r i 0, r i 1] = r i := by funext j; fin_cases j <;> rfl
        rw [heq_r, hr_cov i]; exact (hb i).2
      · intro n
        have heq_r : ![r i 0, r i 1] = r i := by funext j; fin_cases j <;> rfl
        rw [heq_r]
        have h1 : q i + shift2 (r i) n = p i + shift2 (r i) (n₀ i + n) := by
          dsimp only [q]; unfold shift2; simp; module
        rw [h1]
        exact (hrad_le i).trans (by linarith [hn₀ i (n₀ i + n)])
    · let g : I → {a : IndexL // (F a).1 = true} := fun i => ⟨label i, by rw [hFon i]⟩
      have hg_bij : Function.Bijective g :=
        ⟨fun i₁ i₂ h => hlabel_inj (congrArg Subtype.val h),
         fun a => by obtain ⟨i, hi⟩ := hFo a.val a.property; exact ⟨i, Subtype.ext hi⟩⟩
      let eI : {a : IndexL // (F a).1 = true} ≃ I := (Equiv.ofBijective g hg_bij).symm
      let eTrans (i : I) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
        (Equiv.addLeft (n₀ i)).trans (eR i)
      let eL : {a : IndexL // (F a).1 = true} × (Fin 2 → ℤ) ≃ (W k).Site :=
        (Equiv.sigmaEquivProd _ _).symm.trans
          ((Equiv.sigmaCongr eI fun a => eTrans (eI a)).trans
            ((Equiv.sigmaEquivProd _ _).trans e))
      refine ⟨eL, fun a n => ?_⟩
      obtain ⟨i, hi⟩ := hFo a.val a.property
      have heIa : eI a = i := by
        apply (Equiv.ofBijective g hg_bij).injective
        rw [Equiv.apply_symm_apply]; exact Subtype.ext hi.symm
      have heq_r : ![r i 0, r i 1] = r i := by funext j; fin_cases j <;> rfl
      have hFa : F a.val = (true, y i, q i, r i 0, r i 1) := by rw [← hi, hFon i]
      change (W k).pos (e (eI a, eTrans (eI a) n)) = _
      rw [heIa, hpos i (eTrans i n), hFa, heq_r]
      dsimp only [eTrans, eR, Equiv.trans_apply, Equiv.coe_addLeft, Equiv.ofBijective_apply]
      rw [← hreind i (n₀ i + n)]
      congr 1; dsimp only [q]; unfold shift2; simp; module
  choose F hFb hFvalid eL heL using hencode
  -- Step 2: Compactness in `FamilyL` yields a convergent subsequence `F ∘ s → G`.
  have hcomp : IsCompact {F : FamilyL | InBoundsL F} := by
    let K (a : IndexL) : Set EntryL :=
      Set.univ ×ˢ (Metric.closedBall (0 : E2) (a.1 : ℝ) ×ˢ
        (Metric.closedBall (0 : E2) (a.1 : ℝ) ×ˢ
          (Metric.closedBall (0 : E2) (MB a.1) ×ˢ Metric.closedBall (0 : E2) (MB a.1))))
    have heq : {F : FamilyL | InBoundsL F} = Set.univ.pi K := by
      ext F
      constructor
      · intro hF a _
        rcases hF a with ⟨h1, h2, h3, h4⟩
        exact ⟨trivial, by simpa [Metric.mem_closedBall, dist_zero_right] using h1,
          by simpa [Metric.mem_closedBall, dist_zero_right] using h2,
          by simpa [Metric.mem_closedBall, dist_zero_right] using h3,
          by simpa [Metric.mem_closedBall, dist_zero_right] using h4⟩
      · intro hF a
        rcases hF a trivial with ⟨_, h1, h2, h3, h4⟩
        exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using h1,
          by simpa [Metric.mem_closedBall, dist_zero_right] using h2,
          by simpa [Metric.mem_closedBall, dist_zero_right] using h3,
          by simpa [Metric.mem_closedBall, dist_zero_right] using h4⟩
    rw [heq]
    exact isCompact_univ_pi fun a =>
      isCompact_univ.prod ((isCompact_closedBall _ _).prod
        ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))))
  obtain ⟨G, hGb, s, hs, ht⟩ := hcomp.tendsto_subseq hFb
  -- Extract coordinate limits on each index `a : IndexL`.
  have hl_ev (a : IndexL) : ∀ᶠ k in atTop, (F (s k) a).1 = (G a).1 :=
    ((continuous_fst.tendsto _).comp (tendsto_pi_nhds.mp ht a)).eventually
      ((isOpen_discrete {(G a).1}).eventually_mem (Set.mem_singleton _))
  have hy_lim (a : IndexL) : Tendsto (fun k => (F (s k) a).2.1) atTop (𝓝 (G a).2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp (tendsto_pi_nhds.mp ht a)
  have hq_lim (a : IndexL) : Tendsto (fun k => (F (s k) a).2.2.1) atTop (𝓝 (G a).2.2.1) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp (tendsto_pi_nhds.mp ht a)
  have hb0_lim (a : IndexL) : Tendsto (fun k => (F (s k) a).2.2.2.1) atTop (𝓝 (G a).2.2.2.1) :=
    ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto _).comp
      (tendsto_pi_nhds.mp ht a)
  have hb1_lim (a : IndexL) : Tendsto (fun k => (F (s k) a).2.2.2.2) atTop (𝓝 (G a).2.2.2.2) :=
    ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto _).comp
      (tendsto_pi_nhds.mp ht a)
  -- Active layers of `G` form a `PlanarBravaisLayers` with `O = id` and covolume `≤ √3`!
  let Ilim := {a : IndexL // (G a).1 = true}
  let ylim (a : Ilim) : E2 := (G a.val).2.1
  let qlim (a : Ilim) : E2 := (G a.val).2.2.1
  let blim (a : Ilim) : Fin 2 → E2 := ![(G a.val).2.2.2.1, (G a.val).2.2.2.2]
  have hG_rank (a : IndexL) (ha : (G a).1 = true) : a.2 < N a.1 := by
    obtain ⟨k, hk⟩ := (hl_ev a).exists
    exact (hFvalid (s k) a (hk.trans ha)).1
  have hG_far (a : IndexL) (ha : (G a).1 = true) (n : Fin 2 → ℤ) :
      (a.1 : ℝ) ≤ ‖combine2 ((G a).2.2.1 + shift2 ![(G a).2.2.2.1, (G a).2.2.2.2] n) (G a).2.1‖ + 1 := by
    have ht_pt : Tendsto (fun k =>
        ‖combine2 ((F (s k) a).2.2.1 + shift2 ![(F (s k) a).2.2.2.1, (F (s k) a).2.2.2.2] n)
          (F (s k) a).2.1‖ + 1) atTop
        (𝓝 (‖combine2 ((G a).2.2.1 + shift2 ![(G a).2.2.2.1, (G a).2.2.2.2] n) (G a).2.1‖ + 1)) := by
      have hsh : Tendsto (fun k => shift2 ![(F (s k) a).2.2.2.1, (F (s k) a).2.2.2.2] n) atTop
          (𝓝 (shift2 ![(G a).2.2.2.1, (G a).2.2.2.2] n)) :=
        (((hb0_lim a).const_smul (n 0 : ℝ)).add ((hb1_lim a).const_smul (n 1 : ℝ)))
      have hcomb_cont : Continuous (fun p : E2 × E2 => combine2 p.1 p.2) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
          fin_cases j
          · exact (PiLp.continuous_apply 2 _ 0).comp continuous_fst
          · exact (PiLp.continuous_apply 2 _ 1).comp continuous_fst
          · exact (PiLp.continuous_apply 2 _ 0).comp continuous_snd
          · exact (PiLp.continuous_apply 2 _ 1).comp continuous_snd)
      exact ((hcomb_cont.tendsto _).comp (((hq_lim a).add hsh).prodMk_nhds (hy_lim a))).norm.add_const 1
    exact ge_of_tendsto ht_pt ((hl_ev a).mono fun k hk =>
      (hFvalid (s k) a (by rw [hk, ha])).2.2.2.2.2.2 n)
  have hG_basis (a : Ilim) : LinearIndependent ℝ (blim a) ∧ covol2 (blim a) ≤ Real.sqrt 3 := by
    have hcov_t : Tendsto (fun k => covol2 ![(F (s k) a.val).2.2.2.1, (F (s k) a.val).2.2.2.2])
        atTop (𝓝 (covol2 (blim a))) := by
      have hc00 : Tendsto (fun k => (F (s k) a.val).2.2.2.1 0) atTop (𝓝 ((G a.val).2.2.2.1 0)) :=
        ((PiLp.continuous_apply 2 _ 0).tendsto _).comp (hb0_lim a.val)
      have hc01 : Tendsto (fun k => (F (s k) a.val).2.2.2.1 1) atTop (𝓝 ((G a.val).2.2.2.1 1)) :=
        ((PiLp.continuous_apply 2 _ 1).tendsto _).comp (hb0_lim a.val)
      have hc10 : Tendsto (fun k => (F (s k) a.val).2.2.2.2 0) atTop (𝓝 ((G a.val).2.2.2.2 0)) :=
        ((PiLp.continuous_apply 2 _ 0).tendsto _).comp (hb1_lim a.val)
      have hc11 : Tendsto (fun k => (F (s k) a.val).2.2.2.2 1) atTop (𝓝 ((G a.val).2.2.2.2 1)) :=
        ((PiLp.continuous_apply 2 _ 1).tendsto _).comp (hb1_lim a.val)
      unfold covol2 blim
      exact ((hc00.mul hc11).sub (hc01.mul hc10)).abs
    have hcov_le : covol2 (blim a) ≤ Real.sqrt 3 := by
      have hrhs : Tendsto (fun k => Real.sqrt 3 + ε (s k)) atTop (𝓝 (Real.sqrt 3)) := by
        simpa using tendsto_const_nhds.add (hε0.comp hs.tendsto_atTop)
      exact le_of_tendsto_of_tendsto hcov_t hrhs
        ((hl_ev a.val).mono fun k hk => (hFvalid (s k) a.val (by rw [hk, a.property])).2.2.2.2.2.1)
    have hcov_ge : (Real.sqrt 3 / 2) * cB a.val.1 ^ 2 ≤ covol2 (blim a) := by
      refine ge_of_tendsto hcov_t ((hl_ev a.val).mono fun k hk => ?_)
      have hv' := hFvalid (s k) a.val (by rw [hk, a.property])
      let r0 := (F (s k) a.val).2.2.2.1
      let r1 := (F (s k) a.val).2.2.2.2
      have hdet := det2_sq_eq ![r0, r1]
      rw [← sq_abs, ← covol2_eq_abs_det2] at hdet
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
      have h1 : ⟪r0, r1⟫_ℝ ^ 2 ≤ ‖r0‖ ^ 4 / 4 := by nlinarith [hv'.2.2.2.1, hv'.2.2.2.2.1]
      have h2 : ‖r0‖ ^ 2 ≤ ‖r1‖ ^ 2 := by nlinarith [hv'.2.2.1, norm_nonneg r0, norm_nonneg r1]
      have h3 : (3 / 4 : ℝ) * cB a.val.1 ^ 4 ≤ covol2 ![r0, r1] ^ 2 := by
        have h0sq : cB a.val.1 ^ 2 ≤ ‖r0‖ ^ 2 := by nlinarith [hv'.2.1, hcB_pos a.val.1]
        nlinarith
      have h4 : ((Real.sqrt 3 / 2) * cB a.val.1 ^ 2) ^ 2 = (3 / 4 : ℝ) * cB a.val.1 ^ 4 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
      nlinarith [abs_nonneg (det2 ![r0, r1]), covol2_eq_abs_det2 ![r0, r1],
        show (0 : ℝ) < (Real.sqrt 3 / 2) * cB a.val.1 ^ 2 by positivity]
    refine ⟨linIndep_of_det2_ne_zero fun h0 => ?_, hcov_le⟩
    have : covol2 (blim a) = 0 := by rw [covol2_eq_abs_det2, h0, abs_zero]
    linarith [show (0 : ℝ) < (Real.sqrt 3 / 2) * cB a.val.1 ^ 2 by positivity]
  -- Build the limiting configuration `Wlim` on `Ilim × (Fin 2 → ℤ)`.
  let frontL (M : ℕ) : Finset IndexL :=
    (Finset.range M).biUnion fun j => (Finset.range (N j)).image fun m => (j, m)
  -- Uniform integer-coordinate box bound for a reduced basis with `‖r 0‖ ≥ c` and `‖q‖ ≤ R`:
  have hcoord_bound {r0 r1 qv : E2} {c R : ℝ} (hc : 0 < c)
      (h0 : c ≤ ‖r0‖) (hle : ‖r0‖ ≤ ‖r1‖) (hin0 : 0 ≤ ⟪r0, r1⟫_ℝ) (hinhalf : ⟪r0, r1⟫_ℝ ≤ ‖r0‖ ^ 2 / 2)
      (hq : ‖qv‖ ≤ R) (n : Fin 2 → ℤ) (hn : ‖qv + shift2 ![r0, r1] n‖ < R) :
      |n 0| ≤ Nat.ceil (4 * R / c) + 1 ∧ |n 1| ≤ Nat.ceil (4 * R / c) + 1 :=
    reduced_basis_coord_bound hc h0 hle hin0 hinhalf hq n hn
  -- Prove `Wlim` is locally finite (`Config`) and agrees with `Y` on all `f ∈ C_c(E4)`.
  have hG_red (a : IndexL) (ha : (G a).1 = true) :
      cB a.1 ≤ ‖(G a).2.2.2.1‖ ∧ ‖(G a).2.2.2.1‖ ≤ ‖(G a).2.2.2.2‖ ∧
      0 ≤ ⟪(G a).2.2.2.1, (G a).2.2.2.2⟫_ℝ ∧
      ⟪(G a).2.2.2.1, (G a).2.2.2.2⟫_ℝ ≤ ‖(G a).2.2.2.1‖ ^ 2 / 2 := by
    refine ⟨ge_of_tendsto (hb0_lim a).norm ((hl_ev a).mono fun k hk => (hFvalid (s k) a (by rw [hk, ha])).2.1),
      le_of_tendsto_of_tendsto (hb0_lim a).norm (hb1_lim a).norm
        ((hl_ev a).mono fun k hk => (hFvalid (s k) a (by rw [hk, ha])).2.2.1),
      ge_of_tendsto ((hb0_lim a).inner (hb1_lim a))
        ((hl_ev a).mono fun k hk => (hFvalid (s k) a (by rw [hk, ha])).2.2.2.1),
      le_of_tendsto_of_tendsto ((hb0_lim a).inner (hb1_lim a))
        (((hb0_lim a).norm.pow 2).div_const 2)
        ((hl_ev a).mono fun k hk => (hFvalid (s k) a (by rw [hk, ha])).2.2.2.2.1)⟩
  let Wlim : Config :=
    { Site := Ilim × (Fin 2 → ℤ)
      pos := fun p => combine2 (qlim p.1 + shift2 (blim p.1) p.2) (ylim p.1)
      finite := fun R => by
        obtain ⟨M, hM⟩ := exists_nat_gt (max R 0 + 1)
        let cmin : ℝ := (Finset.range M).inf' ⟨0, Finset.mem_range.mpr (by
          have : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt (by linarith [le_max_right R 0]) hM
          exact_mod_cast this)⟩ cB
        have hcmin_pos : 0 < cmin :=
          (Finset.lt_inf'_iff _).mpr fun j _ => hcB_pos j
        let B : ℕ := Nat.ceil (4 * (M : ℝ) / cmin) + 1
        let Box : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(B : ℤ)) (B : ℤ)
        have hinj : Function.Injective (fun p : Ilim × (Fin 2 → ℤ) => (p.1.val, p.2)) := by
          intro p₁ p₂ h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext (Subtype.ext h1) h2
        refine (((frontL M).product Box).finite_toSet.preimage hinj.injOn).subset ?_
        rintro ⟨a, n⟩ hlt
        change ‖combine2 (qlim a + shift2 (blim a) n) (ylim a)‖ < R at hlt
        have ha1 : a.val.1 < M := by
          have hfar := hG_far a.val a.property n
          have : (a.val.1 : ℝ) < (M : ℝ) := by linarith [le_max_left R 0]
          exact_mod_cast this
        have ha_mem : a.val ∈ frontL M :=
          Finset.mem_biUnion.mpr ⟨a.val.1, Finset.mem_range.mpr ha1,
            Finset.mem_image.mpr ⟨a.val.2, Finset.mem_range.mpr (hG_rank a.val a.property), rfl⟩⟩
        have hredG := hG_red a.val a.property
        have hc_le : cmin ≤ ‖(G a.val).2.2.2.1‖ :=
          (Finset.inf'_le cB (Finset.mem_range.mpr ha1)).trans hredG.1
        have hq_le : ‖qlim a‖ ≤ (M : ℝ) :=
          (hGb a.val).2.1.trans (by exact_mod_cast ha1.le)
        have hlt_M : ‖qlim a + shift2 (blim a) n‖ < (M : ℝ) :=
          (hcomb_le _ _).1.trans_lt (hlt.trans (by linarith [le_max_left R 0]))
        obtain ⟨hn0, hn1⟩ := hcoord_bound hcmin_pos hc_le hredG.2.1 hredG.2.2.1 hredG.2.2.2 hq_le n hlt_M
        refine Finset.mem_product.mpr ⟨ha_mem, Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_⟩
        fin_cases j
        · exact abs_le.mp hn0
        · exact abs_le.mp hn1 }
  -- Show `Wlim` and `Y` have equal sums on every `f ∈ C_c(E4)`.
  have hsame : ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
      (∑' p : Wlim.Site, f (Wlim.pos p)) = ∑' j : Y.Site, f (Y.pos j) := by
    intro f hc hfc
    obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_ball (0 : E4)
    obtain ⟨M, hM⟩ := exists_nat_gt (max R 0 + 1)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt (by linarith [le_max_right R 0]) hM
      exact_mod_cast this
    let cmin : ℝ := (Finset.range M).inf' ⟨0, Finset.mem_range.mpr hM_pos⟩ cB
    have hcmin_pos : 0 < cmin := (Finset.lt_inf'_iff _).mpr fun j _ => hcB_pos j
    let B : ℕ := Nat.ceil (4 * (M : ℝ) / cmin) + 1
    let Box : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(B : ℤ)) (B : ℤ)
    let Dom : Finset (IndexL × (Fin 2 → ℤ)) := (frontL M).product Box
    have hf_zero (x : E4) (hx : (M : ℝ) ≤ ‖x‖ + 1) : f x = 0 := by
      by_contra hne
      have hm := hR (subset_tsupport _ hne)
      rw [Metric.mem_ball, dist_zero_right] at hm
      linarith [le_max_left R 0]
    let term (F' : FamilyL) (p : IndexL × (Fin 2 → ℤ)) : ℝ :=
      if (F' p.1).1 = true then
        f (combine2 ((F' p.1).2.2.1 + shift2 ![(F' p.1).2.2.2.1, (F' p.1).2.2.2.2] p.2) (F' p.1).2.1)
      else 0
    have hsum_gen (F' : FamilyL) (W' : Config)
        (hF'b : InBoundsL F')
        (hF'rank : ∀ a : IndexL, (F' a).1 = true → a.2 < N a.1)
        (hF'red : ∀ a : IndexL, (F' a).1 = true →
          cB a.1 ≤ ‖(F' a).2.2.2.1‖ ∧ ‖(F' a).2.2.2.1‖ ≤ ‖(F' a).2.2.2.2‖ ∧
          0 ≤ ⟪(F' a).2.2.2.1, (F' a).2.2.2.2⟫_ℝ ∧
          ⟪(F' a).2.2.2.1, (F' a).2.2.2.2⟫_ℝ ≤ ‖(F' a).2.2.2.1‖ ^ 2 / 2)
        (hF'far : ∀ a : IndexL, (F' a).1 = true → ∀ n : Fin 2 → ℤ,
          (a.1 : ℝ) ≤ ‖combine2 ((F' a).2.2.1 + shift2 ![(F' a).2.2.2.1, (F' a).2.2.2.2] n) (F' a).2.1‖ + 1)
        (e' : {a : IndexL // (F' a).1 = true} × (Fin 2 → ℤ) ≃ W'.Site)
        (he' : ∀ a n, W'.pos (e' (a, n)) =
          combine2 ((F' a.val).2.2.1 + shift2 ![(F' a.val).2.2.2.1, (F' a.val).2.2.2.2] n) (F' a.val).2.1) :
        (∑' i : W'.Site, f (W'.pos i)) = ∑ p ∈ Dom, term F' p := by
      rw [← e'.tsum_eq (fun i => f (W'.pos i))]
      let DomF : Finset (IndexL × (Fin 2 → ℤ)) := Dom.filter fun p => (F' p.1).1 = true
      have hemb_inj : Function.Injective
          (fun q : ↥DomF => ((⟨q.val.1, (Finset.mem_filter.mp q.property).2⟩ : {a : IndexL // (F' a).1 = true}), q.val.2)) :=
        fun _ _ h => Subtype.ext (Prod.ext (congrArg Subtype.val (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      let emb : ↥DomF ↪ {a : IndexL // (F' a).1 = true} × (Fin 2 → ℤ) := ⟨_, hemb_inj⟩
      let DomAct : Finset ({a : IndexL // (F' a).1 = true} × (Fin 2 → ℤ)) := DomF.attach.map emb
      have hts : (∑' q : {a : IndexL // (F' a).1 = true} × (Fin 2 → ℤ), f (W'.pos (e' q))) =
          ∑ q ∈ DomAct, f (W'.pos (e' q)) := by
        apply tsum_eq_sum
        rintro ⟨a, n⟩ hnot
        rw [he' a n]
        by_contra hne
        have hlt_M : ‖combine2 ((F' a.val).2.2.1 + shift2 ![(F' a.val).2.2.2.1, (F' a.val).2.2.2.2] n) (F' a.val).2.1‖ + 1 < (M : ℝ) := by
          by_contra hge; push Not at hge; exact hne (hf_zero _ hge)
        have ha1 : a.val.1 < M := by
          have := (hF'far a.val a.property n).trans_lt hlt_M
          exact_mod_cast this
        have ha_mem : a.val ∈ frontL M :=
          Finset.mem_biUnion.mpr ⟨a.val.1, Finset.mem_range.mpr ha1,
            Finset.mem_image.mpr ⟨a.val.2, Finset.mem_range.mpr (hF'rank a.val a.property), rfl⟩⟩
        have hred' := hF'red a.val a.property
        have hc_le : cmin ≤ ‖(F' a.val).2.2.2.1‖ :=
          (Finset.inf'_le cB (Finset.mem_range.mpr ha1)).trans hred'.1
        have hq_le : ‖(F' a.val).2.2.1‖ ≤ (M : ℝ) :=
          (hF'b a.val).2.1.trans (by exact_mod_cast ha1.le)
        have hlt_M' : ‖(F' a.val).2.2.1 + shift2 ![(F' a.val).2.2.2.1, (F' a.val).2.2.2.2] n‖ < (M : ℝ) :=
          (hcomb_le _ _).1.trans_lt (by linarith)
        obtain ⟨hn0, hn1⟩ := hcoord_bound hcmin_pos hc_le hred'.2.1 hred'.2.2.1 hred'.2.2.2 hq_le n hlt_M'
        have hbox : n ∈ Box := Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr (by
          fin_cases j <;> [exact abs_le.mp hn0; exact abs_le.mp hn1])
        have hdomF : (a.val, n) ∈ DomF :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha_mem, hbox⟩, a.property⟩
        exact hnot (Finset.mem_map.mpr ⟨⟨(a.val, n), hdomF⟩, Finset.mem_attach _ _, rfl⟩)
      rw [hts, Finset.sum_map]
      have hsum_attach : (∑ q ∈ DomF.attach, f (W'.pos (e' (emb q)))) =
          ∑ p ∈ DomF, term F' p := by
        calc (∑ q ∈ DomF.attach, f (W'.pos (e' (emb q))))
            = ∑ q ∈ DomF.attach, term F' q.val := by
                refine Finset.sum_congr rfl fun q _ => ?_
                have hact : (F' q.val.1).1 = true := (Finset.mem_filter.mp q.property).2
                change f (W'.pos (e' (⟨q.val.1, hact⟩, q.val.2))) = term F' q.val
                dsimp only [term]
                rw [he' ⟨q.val.1, hact⟩ q.val.2, ite_eq_left hact]
          _ = ∑ p ∈ DomF, term F' p := Finset.sum_attach DomF (term F')
      rw [hsum_attach]
      dsimp only [DomF]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : (F' p.1).1 = true
      · simp [hp]
      · simp [term, hp]
    have hsum_Wk (k : ℕ) : (∑' i : (W (s k)).Site, f ((W (s k)).pos i)) =
        ∑ p ∈ Dom, term (F (s k)) p :=
      hsum_gen (F (s k)) (W (s k)) (hFb (s k))
        (fun a ha => (hFvalid (s k) a ha).1)
        (fun a ha => ⟨(hFvalid (s k) a ha).2.1, (hFvalid (s k) a ha).2.2.1,
          (hFvalid (s k) a ha).2.2.2.1, (hFvalid (s k) a ha).2.2.2.2.1⟩)
        (fun a ha => (hFvalid (s k) a ha).2.2.2.2.2.2)
        (eL (s k)) (heL (s k))
    have hsum_Wlim : (∑' p : Wlim.Site, f (Wlim.pos p)) = ∑ p ∈ Dom, term G p :=
      hsum_gen G Wlim hGb hG_rank hG_red hG_far (Equiv.refl _) (fun _ _ => rfl)
    have hterm_lim (p : IndexL × (Fin 2 → ℤ)) :
        Tendsto (fun k => term (F (s k)) p) atTop (𝓝 (term G p)) := by
      have hcomb_cont : Continuous (fun q : E2 × E2 => combine2 q.1 q.2) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
          fin_cases j
          · exact (PiLp.continuous_apply 2 _ 0).comp continuous_fst
          · exact (PiLp.continuous_apply 2 _ 1).comp continuous_fst
          · exact (PiLp.continuous_apply 2 _ 0).comp continuous_snd
          · exact (PiLp.continuous_apply 2 _ 1).comp continuous_snd)
      by_cases hp : (G p.1).1 = true
      · dsimp only [term]; rw [ite_eq_left hp]
        have hsh : Tendsto (fun k => shift2 ![(F (s k) p.1).2.2.2.1, (F (s k) p.1).2.2.2.2] p.2) atTop
            (𝓝 (shift2 ![(G p.1).2.2.2.1, (G p.1).2.2.2.2] p.2)) :=
          ((hb0_lim p.1).const_smul (p.2 0 : ℝ)).add ((hb1_lim p.1).const_smul (p.2 1 : ℝ))
        have hpt : Tendsto (fun k => f (combine2 ((F (s k) p.1).2.2.1 +
            shift2 ![(F (s k) p.1).2.2.2.1, (F (s k) p.1).2.2.2.2] p.2) (F (s k) p.1).2.1))
            atTop (𝓝 (f (combine2 ((G p.1).2.2.1 +
              shift2 ![(G p.1).2.2.2.1, (G p.1).2.2.2.2] p.2) (G p.1).2.1))) :=
          (hc.tendsto _).comp ((hcomb_cont.tendsto _).comp (((hq_lim p.1).add hsh).prodMk_nhds (hy_lim p.1)))
        refine hpt.congr' ((hl_ev p.1).mono fun k hk => ?_)
        simp only [hk, hp, ↓reduceIte]
      · dsimp only [term]; rw [ite_eq_right hp]
        refine tendsto_const_nhds.congr' ((hl_ev p.1).mono fun k hk => ?_)
        simp only [hk, ite_eq_right hp]
    have ht1 : Tendsto (fun k => ∑' i : (W (s k)).Site, f ((W (s k)).pos i)) atTop
        (𝓝 (∑' p : Wlim.Site, f (Wlim.pos p))) := by
      rw [hsum_Wlim]
      exact (tendsto_finsetSum Dom fun p _ => hterm_lim p).congr fun k => (hsum_Wk k).symm
    have ht2 : Tendsto (fun k => ∑' i : (W (s k)).Site, f ((W (s k)).pos i)) atTop
        (𝓝 (∑' j : Y.Site, f (Y.pos j))) :=
      (hv f hc hfc).comp hs.tendsto_atTop
    exact tendsto_nhds_unique ht1 ht2
  obtain ⟨eY, heY⟩ := config_equiv_of_same_sum hsame
  exact ⟨Ilim, ylim, qlim, blim, eY, hG_basis, fun a n => (heY (a, n)).symm⟩

theorem theorem2_proof
    (hPack : PlanarPackingCert)
    (hGap : GapReduction)
    (hBall : OneBallRigidity) :
    ∃ ε a₀ : ℝ, 0 < ε ∧ 0 < a₀ ∧
      ∀ X₀ X : Config, X.HalfDensity →
        PlanarBravaisLayers X₀ (Real.sqrt 3 + ε) →
        X.Displaced X₀ ε →
        ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a := by
  let C : ℕ → Set Config := fun n =>
    {X : Config | X.HalfDensity ∧ ∃ X₀ : Config,
      PlanarBravaisLayers X₀ (Real.sqrt 3 + 1 / ((n : ℝ) + 1)) ∧
      X.Displaced X₀ (1 / ((n : ℝ) + 1))}
  have hHalf : ∀ n, ∀ X ∈ C n, X.HalfDensity := fun _ _ hX => hX.1
  have hLim : GapLimits C := by
    intro n X t Y hn hX hv hbY hgY
    have hex0 (j : ℕ) := (hX j).2
    choose X₀ hPBL hdisp using hex0
    let ε (j : ℕ) : ℝ := 1 / ((n j : ℝ) + 1)
    have hε0 : Tendsto ε atTop (𝓝 0) := by
      have hnat : Tendsto (fun j => ((n j : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hn).atTop_add tendsto_const_nhds
      have heq : ε = (fun r : ℝ => r⁻¹) ∘ (fun j => ((n j : ℝ) + 1)) := by
        funext j; simp [ε, one_div]
      rw [heq]; exact tendsto_inv_atTop_zero.comp hnat
    have hv0 : Config.Vague (fun j => (X₀ j).translate (t j)) Y :=
      hv.displaced hε0 (fun j => (hdisp j).symm.translate (t j))
    have hO_ex (j : ℕ) := hPBL j
    choose O hlay0 using hO_ex
    obtain ⟨s, O_lim, hs, hO_lim⟩ := O4_compact_subseq O
    have hv_sub : Config.Vague (fun k => (X₀ (s k)).translate (t (s k))) Y := fun f hc hfc =>
      (hv0 f hc hfc).comp hs.tendsto_atTop
    have hv_rot : Config.Vague (fun k => ((X₀ (s k)).translate (t (s k))).rotate (O (s k))) (Y.rotate O_lim) :=
      vague_rotate_limit hv_sub hO_lim
    have hlay_rot (k : ℕ) : ∃ (I : Type) (y p : I → E2) (b : I → Fin 2 → E2)
        (e : I × (Fin 2 → ℤ) ≃ (((X₀ (s k)).translate (t (s k))).rotate (O (s k))).Site),
        (∀ i, LinearIndependent ℝ (b i) ∧ covol2 (b i) ≤ Real.sqrt 3 + ε (s k)) ∧
        ∀ i m, (((X₀ (s k)).translate (t (s k))).rotate (O (s k))).pos (e (i, m)) =
          combine2 (p i + shift2 (b i) m) (y i) := by
      obtain ⟨I, y, p, b, e, hb, hpos⟩ := hlay0 (s k)
      refine ⟨I, fun i => y i + projY (O (s k) (t (s k))),
        fun i => p i + projX (O (s k) (t (s k))), b, e, hb, fun i m => ?_⟩
      change O (s k) ((X₀ (s k)).pos (e (i, m)) + t (s k)) = _
      rw [map_add, hpos i m]
      ext j; fin_cases j <;> simp [combine2, projX, projY] <;> ring
    obtain ⟨I, y, p, b, e, hb, hpos⟩ :=
      bravais_layers_of_vague hv_rot (hε0.comp hs.tendsto_atTop)
        (fun k => by change 0 ≤ 1 / ((n (s k) : ℝ) + 1); positivity) hlay_rot
    have hrig_rot : (Y.rotate O_lim).Rigid :=
      section3_case2_rigid hPack hBall (hbY.rotate O_lim) (hgY.rotate O_lim) I y p b e hb hpos
    exact (Config.Rigid.rotate_iff O_lim Y).mp hrig_rot
  obtain ⟨n₀, a₀, ha₀, hcomp⟩ := hGap C hHalf hLim
  exact ⟨1 / ((n₀ : ℝ) + 1), a₀, by positivity, ha₀,
    fun X₀ X hXd hPBL hdisp a ha1 ha2 => hcomp n₀ le_rfl X ⟨hXd, X₀, hPBL, hdisp⟩ a ha1 ha2⟩

/-! ### Theorem 3: Perturbed Lattice-Indexed Planes up to Density `δ_*` -/

theorem theorem3_proof
    (hPack : PlanarPackingCert)
    (hGap : GapReduction)
    (hBall : OneBallRigidity) :
    ∃ ε σ a₀ : ℝ, 0 < ε ∧ 0 < σ ∧ 0 < a₀ ∧
      ∀ X₀ X : Config, X₀.HalfDensity →
        LatticeIndexedPlanes X₀ (deltaStar + σ) →
        X.Displaced X₀ ε →
        ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a := by
  let C : ℕ → Set Config := fun n =>
    {X : Config | ∃ X₀ : Config, X₀.HalfDensity ∧
      LatticeIndexedPlanes X₀ (deltaStar + 1 / ((n : ℝ) + 1)) ∧
      X.Displaced X₀ (1 / ((n : ℝ) + 1))}
  have hHalf : ∀ n, ∀ X ∈ C n, X.HalfDensity := by
    rintro n X ⟨X₀, hX₀, _, hdisp⟩
    exact hdisp.symm.halfDensity hX₀
  have hLim : GapLimits C := by
    intro n X t Y hn hX hv hbY hgY
    choose X₀ hX₀_half hLIP hdisp using hX
    let ε (j : ℕ) : ℝ := 1 / ((n j : ℝ) + 1)
    have hε0 : Tendsto ε atTop (𝓝 0) := by
      have hnat : Tendsto (fun j => ((n j : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hn).atTop_add tendsto_const_nhds
      have heq : ε = (fun r : ℝ => r⁻¹) ∘ (fun j => ((n j : ℝ) + 1)) := by
        funext j; simp [ε, one_div]
      rw [heq]; exact tendsto_inv_atTop_zero.comp hnat
    have hv0 : Config.Vague (fun j => (X₀ j).translate (t j)) Y :=
      hv.displaced hε0 (fun j => (hdisp j).symm.translate (t j))
    choose O b t₀ hb hdens hproj using hLIP
    obtain ⟨s₁, O_lim, hs₁, hO_lim⟩ := O4_compact_subseq O
    let Yrot : Config := Y.rotate O_lim
    let W (k : ℕ) : Config := ((X₀ (s₁ k)).translate (t (s₁ k))).rotate (O (s₁ k))
    have hvW : Config.Vague W Yrot :=
      vague_rotate_limit (fun f hc hfc => (hv0 f hc hfc).comp hs₁.tendsto_atTop) hO_lim
    have hbYrot : Yrot.TranslationBounded := hbY.rotate O_lim
    have hgYrot : Yrot.UnitGap := hgY.rotate O_lim
    -- Reduce each lattice `b (s₁ k)` to a Lagrange–Gauss reduced basis `r k` and shift `t' k`.
    have hred (k : ℕ) := exists_reduced_basis2 (hb (s₁ k))
    choose r hr_lin hr_range hr_cov hr_le hr_in0 hr_inhalf hr_min using hred
    let t' (k : ℕ) : E2 := t₀ (s₁ k) + projY (O (s₁ k) (t (s₁ k)))
    have hW_proj (k : ℕ) (i : (W k).Site) : ∃ m : Fin 2 → ℤ, projY ((W k).pos i) = t' k + shift2 (r k) m := by
      obtain ⟨m, hm⟩ := hproj (s₁ k) i
      have hmem : shift2 (b (s₁ k)) m ∈ Set.range (shift2 (r k)) := by
        rw [hr_range k]; exact ⟨m, rfl⟩
      obtain ⟨m', hm'⟩ := hmem
      refine ⟨m', ?_⟩
      change projY (O (s₁ k) ((X₀ (s₁ k)).pos i + t (s₁ k))) = _
      rw [map_add]
      have hadd : projY (O (s₁ k) ((X₀ (s₁ k)).pos i) + O (s₁ k) (t (s₁ k))) =
          projY (O (s₁ k) ((X₀ (s₁ k)).pos i)) + projY (O (s₁ k) (t (s₁ k))) := by
        ext j; fin_cases j <;> simp [projY]
      rw [hadd, hm, ← hm']; dsimp only [t']; abel
    have hcov_lb (k : ℕ) : (deltaStar + ε (s₁ k))⁻¹ ≤ covol2 (r k) := by
      rw [hr_cov k]
      have hpos1 : 0 < (covol2 (b (s₁ k)))⁻¹ := inv_pos.mpr (covol2_pos_of_linIndep (hb (s₁ k)))
      have hle := inv_anti₀ hpos1 (hdens (s₁ k))
      rwa [inv_inv] at hle
    have hδ_pos : 0 < deltaStar := by unfold deltaStar; positivity
    -- Helper: any site `i : Yrot.Site` is approximated arbitrarily closely by sites of `W k`.
    have happrox (i : Yrot.Site) (δ : ℝ) (hδ : 0 < δ) :
        ∀ᶠ k in atTop, ∃ l : (W k).Site, dist ((W k).pos l) (Yrot.pos i) < δ := by
      let φ : E4 → ℝ := fun x => max 0 (1 - dist x (Yrot.pos i) / δ)
      have hφc : Continuous φ :=
        continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const δ))
      have hφs : HasCompactSupport φ := by
        refine HasCompactSupport.intro (isCompact_closedBall (Yrot.pos i) δ) fun x hx => ?_
        rw [Metric.mem_closedBall] at hx; push Not at hx
        exact max_eq_left (by linarith [(one_le_div hδ).mpr hx.le])
      have hge1 : (1 : ℝ) ≤ ∑' j : Yrot.Site, φ (Yrot.pos j) := by
        have hfin : (Function.support fun j : Yrot.Site => φ (Yrot.pos j)).Finite := by
          refine (Yrot.finite (‖Yrot.pos i‖ + δ + 1)).subset fun j hj => ?_
          change φ (Yrot.pos j) ≠ 0 at hj; change ‖Yrot.pos j‖ < ‖Yrot.pos i‖ + δ + 1
          have hlt : dist (Yrot.pos j) (Yrot.pos i) < δ := by
            by_contra hge; push Not at hge
            exact hj (max_eq_left (by linarith [(one_le_div hδ).mpr hge]))
          have ht := dist_triangle (Yrot.pos j) (Yrot.pos i) (0 : E4)
          simp only [dist_zero_right] at ht; linarith
        have hsum : Summable (fun j : Yrot.Site => φ (Yrot.pos j)) :=
          summable_of_ne_finset_zero (s := hfin.toFinset) fun j hj => by
            by_contra hne; exact hj (hfin.mem_toFinset.mpr hne)
        simpa [φ] using hsum.le_tsum i fun _ _ => le_max_left 0 _
      have ht := (hvW φ hφc hφs).eventually (lt_mem_nhds (by linarith : (0 : ℝ) < ∑' j : Yrot.Site, φ (Yrot.pos j)))
      refine ht.mono fun k hk => ?_
      by_contra hall; push Not at hall
      have h0 : (∑' l : (W k).Site, φ ((W k).pos l)) = 0 := by
        simp only [show ∀ l : (W k).Site, φ ((W k).pos l) = 0 from fun l =>
            max_eq_left (by linarith [(one_le_div hδ).mpr (hall l)]),
          tsum_zero]
      linarith
    -- Dichotomy on `‖r k 1‖`: bounded vs unbounded!
    by_cases hbd1 : ∃ M : ℝ, ∀ k : ℕ, ‖r k 1‖ ≤ M
    · -- Bounded case: uniform covolume upper bound AND uniform shortest vector lower bound → `lattice2_compactness`!
      obtain ⟨M, hM⟩ := hbd1
      have hM_pos : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr (by
        intro h0; have := det2_ne_zero_of_linIndep (hr_lin 0); simp [det2, h0] at this)) (hM 0)
      have hcov_ub (k : ℕ) : covol2 (r k) ≤ M ^ 2 := by
        have hdet := det2_sq_eq (r k)
        rw [← sq_abs, ← covol2_eq_abs_det2] at hdet
        have hsq : covol2 (r k) ^ 2 ≤ (M ^ 2) ^ 2 := by
          have h0le : ‖r k 0‖ ≤ M := (hr_le k).trans (hM k)
          have h0sq : ‖r k 0‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (r k 0)]
          have h1sq : ‖r k 1‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (r k 1), hM k]
          nlinarith [sq_nonneg ⟪r k 0, r k 1⟫_ℝ, sq_nonneg ‖r k 0‖, sq_nonneg ‖r k 1‖]
        nlinarith [abs_nonneg (det2 (r k)), covol2_eq_abs_det2 (r k)]
      let c₀ : ℝ := (deltaStar + 1)⁻¹ / M
      have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
      have hmin_lb (k : ℕ) (m : Fin 2 → ℤ) (hm : m ≠ 0) : c₀ ≤ ‖shift2 (r k) m‖ := by
        have hε_le1 : ε (s₁ k) ≤ 1 := by
          dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
        have hcov_ge : (deltaStar + 1)⁻¹ ≤ covol2 (r k) :=
          (inv_anti₀ (by positivity) (by linarith)).trans (hcov_lb k)
        have hdet := det2_sq_eq (r k)
        rw [← sq_abs, ← covol2_eq_abs_det2] at hdet
        have hprod : covol2 (r k) ≤ ‖r k 0‖ * ‖r k 1‖ := by
          have hsq : covol2 (r k) ^ 2 ≤ (‖r k 0‖ * ‖r k 1‖) ^ 2 := by
            rw [mul_pow]; nlinarith [sq_nonneg ⟪r k 0, r k 1⟫_ℝ]
          nlinarith [abs_nonneg (det2 (r k)), covol2_eq_abs_det2 (r k),
            mul_nonneg (norm_nonneg (r k 0)) (norm_nonneg (r k 1))]
        have h0_ge : c₀ ≤ ‖r k 0‖ := by
          dsimp only [c₀]; rw [div_le_iff₀ hM_pos]
          have : ‖r k 0‖ * ‖r k 1‖ ≤ ‖r k 0‖ * M := mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _)
          linarith
        exact h0_ge.trans (hr_min k m hm)
      obtain ⟨s₂, b', b_lim, hs₂, hb_lim, _, hrange_b', hb_tendsto⟩ :=
        lattice2_compactness hc₀_pos hr_lin hcov_ub hmin_lb
      -- Reduce `t' (s₂ k)` modulo `b' k` into its fundamental parallelogram (uniformly bounded!).
      let t'' (k : ℕ) : E2 :=
        let α0 := ⟪t' (s₂ k), dualBasis2 (b' k) 0⟫_ℝ
        let α1 := ⟪t' (s₂ k), dualBasis2 (b' k) 1⟫_ℝ
        t' (s₂ k) - shift2 (b' k) ![⌊α0⌋, ⌊α1⌋]
      have hb'_lin (k : ℕ) : LinearIndependent ℝ (b' k) := by
        apply linIndep_of_det2_ne_zero; intro h0
        have hcov0 : covol2 (b' k) = 0 := by rw [covol2_eq_abs_det2, h0, abs_zero]
        -- Since `range (shift2 (b' k)) = range (shift2 (r (s₂ k)))` and `r (s₂ k)` is full-rank, `b' k` is linearly independent!
        have hspan : ∀ j : Fin 2, r (s₂ k) j ∈ Set.range (shift2 (b' k)) := fun j => by
          rw [hrange_b' k]
          fin_cases j
          · exact ⟨![1, 0], by simp [shift2]⟩
          · exact ⟨![0, 1], by simp [shift2]⟩
        obtain ⟨n0, hn0⟩ := hspan 0; obtain ⟨n1, hn1⟩ := hspan 1
        have hd : det2 (r (s₂ k)) = ((n0 0 * n1 1 - n0 1 * n1 0 : ℤ) : ℝ) * det2 (b' k) := by
          unfold det2; rw [← hn0, ← hn1]; simp [shift2]; ring
        rw [h0, mul_zero] at hd
        exact det2_ne_zero_of_linIndep (hr_lin (s₂ k)) hd
      have ht''_bd : ∃ R₀ : ℝ, ∀ k : ℕ, ‖t'' k‖ ≤ R₀ := by
        have hb0_bd : ∃ B0 : ℝ, ∀ k, ‖b' k 0‖ ≤ B0 := by
          obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((hb_tendsto 0).norm.eventually (gt_mem_nhds (by linarith : ‖b_lim 0‖ < ‖b_lim 0‖ + 1)))
          by_cases hK0 : K = 0
          · exact ⟨‖b_lim 0‖ + 1, fun k => (hK k (by omega)).le⟩
          · let M0 := (Finset.range K).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun k => max (‖b_lim 0‖ + 1) ‖b' k 0‖)
            refine ⟨M0, fun k => ?_⟩
            by_cases hk : k < K
            · exact (le_max_right _ _).trans (Finset.le_sup' (f := fun k => max (‖b_lim 0‖ + 1) ‖b' k 0‖) (Finset.mem_range.mpr hk))
            · exact (hK k (by omega)).le.trans ((le_max_left _ _).trans
                (Finset.le_sup' (f := fun k => max (‖b_lim 0‖ + 1) ‖b' k 0‖) (b := 0) (Finset.mem_range.mpr (by omega))))
        have hb1_bd : ∃ B1 : ℝ, ∀ k, ‖b' k 1‖ ≤ B1 := by
          obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((hb_tendsto 1).norm.eventually (gt_mem_nhds (by linarith : ‖b_lim 1‖ < ‖b_lim 1‖ + 1)))
          by_cases hK0 : K = 0
          · exact ⟨‖b_lim 1‖ + 1, fun k => (hK k (by omega)).le⟩
          · let M1 := (Finset.range K).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun k => max (‖b_lim 1‖ + 1) ‖b' k 1‖)
            refine ⟨M1, fun k => ?_⟩
            by_cases hk : k < K
            · exact (le_max_right _ _).trans (Finset.le_sup' (f := fun k => max (‖b_lim 1‖ + 1) ‖b' k 1‖) (Finset.mem_range.mpr hk))
            · exact (hK k (by omega)).le.trans ((le_max_left _ _).trans
                (Finset.le_sup' (f := fun k => max (‖b_lim 1‖ + 1) ‖b' k 1‖) (b := 0) (Finset.mem_range.mpr (by omega))))
        obtain ⟨B0, hB0⟩ := hb0_bd; obtain ⟨B1, hB1⟩ := hb1_bd
        refine ⟨B0 + B1, fun k => ?_⟩
        -- Decompose `t' (s₂ k)` in `b' k`.
        let α0 := ⟪t' (s₂ k), dualBasis2 (b' k) 0⟫_ℝ
        let α1 := ⟪t' (s₂ k), dualBasis2 (b' k) 1⟫_ℝ
        have ht_dec : t' (s₂ k) = α0 • b' k 0 + α1 • b' k 1 := by
          have hd := det2_ne_zero_of_linIndep (dualBasis2_linIndep (hb'_lin k))
          let w := t' (s₂ k) - (α0 • b' k 0 + α1 • b' k 1)
          have hw0 : ⟪w, dualBasis2 (b' k) 0⟫_ℝ = 0 := by
            simp only [w, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
              dualBasis2_inner (hb'_lin k)]; norm_num; linarith
          have hw1 : ⟪w, dualBasis2 (b' k) 1⟫_ℝ = 0 := by
            simp only [w, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
              dualBasis2_inner (hb'_lin k)]; norm_num; linarith
          have h0' : w 0 * det2 (dualBasis2 (b' k)) = 0 := by
            have e0 : w 0 * dualBasis2 (b' k) 0 0 + w 1 * dualBasis2 (b' k) 0 1 = 0 := by simpa [inner_e2] using hw0
            have e1 : w 0 * dualBasis2 (b' k) 1 0 + w 1 * dualBasis2 (b' k) 1 1 = 0 := by simpa [inner_e2] using hw1
            unfold det2; linear_combination dualBasis2 (b' k) 1 1 * e0 - dualBasis2 (b' k) 0 1 * e1
          have h1' : w 1 * det2 (dualBasis2 (b' k)) = 0 := by
            have e0 : w 0 * dualBasis2 (b' k) 0 0 + w 1 * dualBasis2 (b' k) 0 1 = 0 := by simpa [inner_e2] using hw0
            have e1 : w 0 * dualBasis2 (b' k) 1 0 + w 1 * dualBasis2 (b' k) 1 1 = 0 := by simpa [inner_e2] using hw1
            unfold det2; linear_combination -dualBasis2 (b' k) 1 0 * e0 + dualBasis2 (b' k) 0 0 * e1
          exact sub_eq_zero.mp (by ext j; fin_cases j <;> exact (mul_eq_zero.mp (by assumption)).resolve_right hd)
        have ht''_eq : t'' k = (α0 - (⌊α0⌋ : ℝ)) • b' k 0 + (α1 - (⌊α1⌋ : ℝ)) • b' k 1 := by
          change t' (s₂ k) - shift2 (b' k) ![⌊α0⌋, ⌊α1⌋] = _
          conv_lhs => rw [ht_dec]
          simp only [shift2, Matrix.cons_val_zero, Matrix.cons_val_one]; module
        rw [ht''_eq]
        have hf0 : 0 ≤ α0 - (⌊α0⌋ : ℝ) ∧ α0 - (⌊α0⌋ : ℝ) < 1 := ⟨Int.fract_nonneg α0, Int.fract_lt_one α0⟩
        have hf1 : 0 ≤ α1 - (⌊α1⌋ : ℝ) ∧ α1 - (⌊α1⌋ : ℝ) < 1 := ⟨Int.fract_nonneg α1, Int.fract_lt_one α1⟩
        calc ‖(α0 - (⌊α0⌋ : ℝ)) • b' k 0 + (α1 - (⌊α1⌋ : ℝ)) • b' k 1‖
            ≤ ‖(α0 - (⌊α0⌋ : ℝ)) • b' k 0‖ + ‖(α1 - (⌊α1⌋ : ℝ)) • b' k 1‖ := norm_add_le _ _
          _ = (α0 - (⌊α0⌋ : ℝ)) * ‖b' k 0‖ + (α1 - (⌊α1⌋ : ℝ)) * ‖b' k 1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hf0.1, Real.norm_of_nonneg hf1.1]
          _ ≤ 1 * B0 + 1 * B1 := by nlinarith [hB0 k, hB1 k, norm_nonneg (b' k 0), norm_nonneg (b' k 1)]
          _ = B0 + B1 := by ring
      obtain ⟨R₀, hR₀⟩ := ht''_bd
      obtain ⟨t_lim, _, s₃, hs₃, ht_lim⟩ := (isCompact_closedBall (0 : E2) R₀).tendsto_subseq
        (fun k => by rw [Metric.mem_closedBall, dist_zero_right]; exact hR₀ k)
      -- `covol2 b_lim ≥ deltaStar⁻¹`, so `(covol2 b_lim)⁻¹ ≤ deltaStar`.
      have hcov_b'_eq (k : ℕ) : covol2 (b' k) = covol2 (r (s₂ k)) := by
        -- Both bases generate the same 2D lattice, so the transition matrix is in `GL(2, ℤ)` with `|det| = 1`.
        have h1 (j : Fin 2) : b' k j ∈ Set.range (shift2 (r (s₂ k))) := by
          rw [← hrange_b' k]; fin_cases j <;> [exact ⟨![1, 0], by simp [shift2]⟩; exact ⟨![0, 1], by simp [shift2]⟩]
        have h2 (j : Fin 2) : r (s₂ k) j ∈ Set.range (shift2 (b' k)) := by
          rw [hrange_b' k]; fin_cases j <;> [exact ⟨![1, 0], by simp [shift2]⟩; exact ⟨![0, 1], by simp [shift2]⟩]
        obtain ⟨n0, hn0⟩ := h1 0; obtain ⟨n1, hn1⟩ := h1 1
        obtain ⟨m0, hm0⟩ := h2 0; obtain ⟨m1, hm1⟩ := h2 1
        have hd1 : det2 (b' k) = ((n0 0 * n1 1 - n0 1 * n1 0 : ℤ) : ℝ) * det2 (r (s₂ k)) := by
          unfold det2; rw [← hn0, ← hn1]; simp [shift2]; ring
        have hd2 : det2 (r (s₂ k)) = ((m0 0 * m1 1 - m0 1 * m1 0 : ℤ) : ℝ) * det2 (b' k) := by
          unfold det2; rw [← hm0, ← hm1]; simp [shift2]; ring
        have hprod1 : ((n0 0 * n1 1 - n0 1 * n1 0 : ℤ) : ℝ) * ((m0 0 * m1 1 - m0 1 * m1 0 : ℤ) : ℝ) = 1 := by
          have hne := det2_ne_zero_of_linIndep (hr_lin (s₂ k))
          have hmul : det2 (r (s₂ k)) = (((m0 0 * m1 1 - m0 1 * m1 0 : ℤ) : ℝ) *
              ((n0 0 * n1 1 - n0 1 * n1 0 : ℤ) : ℝ)) * det2 (r (s₂ k)) := by
            conv_lhs => rw [hd2, hd1]
            ring
          have := mul_right_cancel₀ hne (by linarith : (((m0 0 * m1 1 - m0 1 * m1 0 : ℤ) : ℝ) *
              ((n0 0 * n1 1 - n0 1 * n1 0 : ℤ) : ℝ)) * det2 (r (s₂ k)) = 1 * det2 (r (s₂ k)))
          linarith
        have habs1 : |(n0 0 * n1 1 - n0 1 * n1 0 : ℤ)| = 1 := by
          have hint : (n0 0 * n1 1 - n0 1 * n1 0 : ℤ) * (m0 0 * m1 1 - m0 1 * m1 0 : ℤ) = 1 := by
            exact_mod_cast hprod1
          have habs_mul : |(n0 0 * n1 1 - n0 1 * n1 0 : ℤ)| * |(m0 0 * m1 1 - m0 1 * m1 0 : ℤ)| = 1 := by
            rw [← abs_mul, hint]; norm_num
          have hge1 : 1 ≤ |(n0 0 * n1 1 - n0 1 * n1 0 : ℤ)| := by
            by_contra hlt
            have hnn := abs_nonneg (n0 0 * n1 1 - n0 1 * n1 0 : ℤ)
            have h0 : |(n0 0 * n1 1 - n0 1 * n1 0 : ℤ)| = 0 := by omega
            rw [h0, zero_mul] at habs_mul; norm_num at habs_mul
          have hge2 : 1 ≤ |(m0 0 * m1 1 - m0 1 * m1 0 : ℤ)| := by
            by_contra hlt
            have hnn := abs_nonneg (m0 0 * m1 1 - m0 1 * m1 0 : ℤ)
            have h0 : |(m0 0 * m1 1 - m0 1 * m1 0 : ℤ)| = 0 := by omega
            rw [h0, mul_zero] at habs_mul; norm_num at habs_mul
          nlinarith
        rw [covol2_eq_abs_det2, covol2_eq_abs_det2, hd1, abs_mul]
        have : |((n0 0 * n1 1 - n0 1 * n1 0 : ℤ) : ℝ)| = 1 := by
          rw [← Int.cast_abs, habs1, Int.cast_one]
        rw [this, one_mul]
      have hcov_lim_t : Tendsto (fun k => covol2 (b' (s₃ k))) atTop (𝓝 (covol2 b_lim)) := by
        have hc (i j : Fin 2) : Tendsto (fun k => (b' (s₃ k) i) j) atTop (𝓝 ((b_lim i) j)) :=
          (((PiLp.continuous_apply 2 _ j).tendsto _).comp (hb_tendsto i)).comp hs₃.tendsto_atTop
        unfold covol2; exact (((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))).abs
      have hcov_lim_ge : deltaStar⁻¹ ≤ covol2 b_lim := by
        have hrhs : Tendsto (fun k => (deltaStar + ε (s₁ (s₂ (s₃ k))))⁻¹) atTop (𝓝 deltaStar⁻¹) := by
          have h1 : Tendsto (fun k => deltaStar + ε (s₁ (s₂ (s₃ k)))) atTop (𝓝 deltaStar) := by
            simpa using tendsto_const_nhds.add
              (hε0.comp (hs₁.comp (hs₂.comp hs₃)).tendsto_atTop)
          exact h1.inv₀ hδ_pos.ne'
        exact le_of_tendsto_of_tendsto hrhs hcov_lim_t
          (Eventually.of_forall fun k => by dsimp only; rw [hcov_b'_eq]; exact hcov_lb (s₂ (s₃ k)))
      have hdens_lim : (covol2 b_lim)⁻¹ ≤ deltaStar := by
        have := inv_anti₀ (inv_pos.mpr hδ_pos) hcov_lim_ge
        rwa [inv_inv] at this
      -- Every site `i : Yrot.Site` projects into `t_lim + shift2 b_lim (ℤ²)`.
      have hproj_lim : ∀ i : Yrot.Site, ∃ m : Fin 2 → ℤ, projY (Yrot.pos i) = t_lim + shift2 b_lim m := by
        intro i
        -- For each `q : ℕ`, pick `k q` large so `W (s₂ (s₃ (k q)))` has a site within `1/(q+1)` of `Yrot.pos i`.
        have hseq (q : ℕ) : ∃ k : ℕ, q ≤ k ∧
            ∃ l : (W (s₂ (s₃ k))).Site, dist ((W (s₂ (s₃ k))).pos l) (Yrot.pos i) < 1 / ((q : ℝ) + 1) := by
          have hev := ((hs₂.comp hs₃).tendsto_atTop).eventually
            (happrox i (1 / ((q : ℝ) + 1)) (by positivity))
          obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
          exact ⟨max K q, le_max_right K q, hK (max K q) (le_max_left K q)⟩
        choose kq hkq_ge lq hlq using hseq
        -- For each `q`, `projY ((W (s₂ (s₃ (kq q)))).pos (lq q)) = t'' (s₃ (kq q)) + shift2 (b' (s₃ (kq q))) (mq q)`.
        have hmq_ex (q : ℕ) : ∃ m : Fin 2 → ℤ,
            projY ((W (s₂ (s₃ (kq q)))).pos (lq q)) = t'' (s₃ (kq q)) + shift2 (b' (s₃ (kq q))) m := by
          obtain ⟨m1, hm1⟩ := hW_proj (s₂ (s₃ (kq q))) (lq q)
          have hmem : shift2 (r (s₂ (s₃ (kq q)))) m1 ∈ Set.range (shift2 (b' (s₃ (kq q)))) := by
            rw [hrange_b' (s₃ (kq q))]; exact ⟨m1, rfl⟩
          obtain ⟨m2, hm2⟩ := hmem
          let α0 := ⟪t' (s₂ (s₃ (kq q))), dualBasis2 (b' (s₃ (kq q))) 0⟫_ℝ
          let α1 := ⟪t' (s₂ (s₃ (kq q))), dualBasis2 (b' (s₃ (kq q))) 1⟫_ℝ
          refine ⟨m2 + ![⌊α0⌋, ⌊α1⌋], ?_⟩
          rw [hm1, ← hm2]; dsimp only [t'']
          have hsh : shift2 (b' (s₃ (kq q))) (m2 + ![⌊α0⌋, ⌊α1⌋]) =
              shift2 (b' (s₃ (kq q))) m2 + shift2 (b' (s₃ (kq q))) ![⌊α0⌋, ⌊α1⌋] := by
            simp [shift2]; module
          rw [hsh]; abel
        choose mq hmq using hmq_ex
        -- Show `mq q` is bounded in `ℤ²` using `dualBasis2 (b' (s₃ (kq q))) → dualBasis2 b_lim`!
        have hkq_atTop : Tendsto kq atTop atTop :=
          tendsto_atTop_mono hkq_ge tendsto_id
        have hb_sub (j : Fin 2) : Tendsto (fun q => b' (s₃ (kq q)) j) atTop (𝓝 (b_lim j)) :=
          ((hb_tendsto j).comp hs₃.tendsto_atTop).comp hkq_atTop
        have ht_sub : Tendsto (fun q => t'' (s₃ (kq q))) atTop (𝓝 t_lim) :=
          ht_lim.comp hkq_atTop
        have hdet_sub : Tendsto (fun q => det2 (b' (s₃ (kq q)))) atTop (𝓝 (det2 b_lim)) := by
          have hc (a b : Fin 2) := ((PiLp.continuous_apply 2 _ b).tendsto _).comp (hb_sub a)
          unfold det2; exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
        have hd_sub (j : Fin 2) : Tendsto (fun q => dualBasis2 (b' (s₃ (kq q))) j) atTop
            (𝓝 (dualBasis2 b_lim j)) := by
          have hinv := hdet_sub.inv₀ (det2_ne_zero_of_linIndep hb_lim)
          fin_cases j
          · refine hinv.smul ((PiLp.continuous_toLp 2 _).tendsto _ |>.comp
              (tendsto_pi_nhds.mpr fun l => by
                fin_cases l
                · exact ((PiLp.continuous_apply 2 _ 1).tendsto _).comp (hb_sub 1)
                · exact (((PiLp.continuous_apply 2 _ 0).tendsto _).comp (hb_sub 1)).neg))
          · refine hinv.smul ((PiLp.continuous_toLp 2 _).tendsto _ |>.comp
              (tendsto_pi_nhds.mpr fun l => by
                fin_cases l
                · exact (((PiLp.continuous_apply 2 _ 1).tendsto _).comp (hb_sub 0)).neg
                · exact ((PiLp.continuous_apply 2 _ 0).tendsto _).comp (hb_sub 0)))
        have hproj_sub : Tendsto (fun q => projY ((W (s₂ (s₃ (kq q)))).pos (lq q))) atTop
            (𝓝 (projY (Yrot.pos i))) := by
          rw [Metric.tendsto_atTop]
          intro δ hδ
          obtain ⟨Q, hQ⟩ := exists_nat_gt (1 / δ)
          refine ⟨Q, fun q hq => ?_⟩
          have hdiff : projY ((W (s₂ (s₃ (kq q)))).pos (lq q)) - projY (Yrot.pos i) =
              projY ((W (s₂ (s₃ (kq q)))).pos (lq q) - Yrot.pos i) := by
            ext j; fin_cases j <;> simp [projY]
          rw [dist_eq_norm, hdiff]
          have hproj_le : ∀ v : E4, ‖projY v‖ ≤ ‖v‖ := fun v => by
            have hsq : ‖projY v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              simp only [Fin.sum_univ_two, Fin.sum_univ_four, projY, Matrix.cons_val_zero,
                Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
              nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
            nlinarith [norm_nonneg (projY v), norm_nonneg v]
          have h1 : 1 / ((q : ℝ) + 1) < δ := by
            rw [div_lt_iff₀ (by positivity)]
            have h1' := (div_lt_iff₀ hδ).mp hQ
            have hq' : (Q : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
            nlinarith
          have hdist_q : ‖(W (s₂ (s₃ (kq q)))).pos (lq q) - Yrot.pos i‖ < 1 / ((q : ℝ) + 1) := by
            simpa [dist_eq_norm] using hlq q
          exact (hproj_le _).trans_lt (hdist_q.trans h1)
        -- `mq q j = ⟪projY(...) - t''(...), dualBasis2 (b' ...) j⟫ → ⟪projY(Yrot.pos i) - t_lim, dualBasis2 b_lim j⟫`!
        have hm_lim (j : Fin 2) : Tendsto (fun q => ((mq q j : ℤ) : ℝ)) atTop
            (𝓝 ⟪projY (Yrot.pos i) - t_lim, dualBasis2 b_lim j⟫_ℝ) := by
          have heq (q : ℕ) : ((mq q j : ℤ) : ℝ) =
              ⟪projY ((W (s₂ (s₃ (kq q)))).pos (lq q)) - t'' (s₃ (kq q)),
                dualBasis2 (b' (s₃ (kq q))) j⟫_ℝ := by
            rw [hmq q, add_sub_cancel_left]
            unfold shift2; rw [inner_add_left, inner_smul_left, inner_smul_left]
            simp only [RCLike.conj_to_real, dualBasis2_inner (hb'_lin (s₃ (kq q)))]
            fin_cases j <;> norm_num
          simp_rw [heq]
          exact (hproj_sub.sub ht_sub).inner (hd_sub j)
        -- A convergent sequence of integers is eventually constant!
        have hm_const (j : Fin 2) : ∃ m : ℤ, ∀ᶠ q in atTop, mq q j = m := by
          let L := ⟪projY (Yrot.pos i) - t_lim, dualBasis2 b_lim j⟫_ℝ
          have hev := (hm_lim j).eventually (Metric.ball_mem_nhds L (by norm_num : (0 : ℝ) < 1 / 4))
          obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.mp hev
          refine ⟨mq Q j, Filter.eventually_atTop.mpr ⟨Q, fun q hq => ?_⟩⟩
          have h1 := hQ Q le_rfl; have h2 := hQ q hq
          rw [Real.dist_eq] at h1 h2
          have hlt : |((mq q j - mq Q j : ℤ) : ℝ)| < 1 := by
            push_cast; rw [abs_lt]; rcases abs_lt.mp h1 with ⟨_, _⟩; rcases abs_lt.mp h2 with ⟨_, _⟩
            constructor <;> linarith
          have hlt' : |(mq q j - mq Q j : ℤ)| < 1 := by exact_mod_cast hlt
          rcases abs_lt.mp hlt' with ⟨hA, hB⟩; omega
        obtain ⟨m0, hm0⟩ := hm_const 0; obtain ⟨m1, hm1⟩ := hm_const 1
        refine ⟨![m0, m1], ?_⟩
        have ht_rhs : Tendsto (fun q => t'' (s₃ (kq q)) + shift2 (b' (s₃ (kq q))) (mq q)) atTop
            (𝓝 (t_lim + shift2 b_lim ![m0, m1])) := by
          have hconst_t : Tendsto (fun q => t'' (s₃ (kq q)) + shift2 (b' (s₃ (kq q))) ![m0, m1])
              atTop (𝓝 (t_lim + shift2 b_lim ![m0, m1])) :=
            ht_sub.add (((hb_sub 0).const_smul (m0 : ℝ)).add ((hb_sub 1).const_smul (m1 : ℝ)))
          refine hconst_t.congr' ((hm0.and hm1).mono fun q ⟨h0, h1⟩ => ?_)
          have heqm : ![m0, m1] = mq q := by funext j; fin_cases j <;> [exact h0.symm; exact h1.symm]
          rw [heqm]
        have hproj_eq : (fun q => projY ((W (s₂ (s₃ (kq q)))).pos (lq q))) =
            fun q => t'' (s₃ (kq q)) + shift2 (b' (s₃ (kq q))) (mq q) := funext hmq
        rw [hproj_eq] at hproj_sub
        exact tendsto_nhds_unique hproj_sub ht_rhs
      have hrig_rot : Yrot.Rigid :=
        rigid_of_lattice_transverse hPack hBall hbYrot hgYrot hb_lim hdens_lim hproj_lim
      exact (Config.Rigid.rotate_iff O_lim Y).mp hrig_rot
    · -- Unbounded case: `‖r k 1‖` is unbounded → `Yrot` lies in an affine hyperplane → contradicts `hyperplane_exclusion`!
      exfalso
      push Not at hbd1
      -- Extract subsequence `s₂` with `‖r (s₂ k) 1‖ > k`.
      have hex_sub : ∃ s₂ : ℕ → ℕ, StrictMono s₂ ∧ ∀ k : ℕ, (k : ℝ) < ‖r (s₂ k) 1‖ := by
        have hstep (m : ℕ) (M : ℝ) : ∃ k : ℕ, m < k ∧ M < ‖r k 1‖ := by
          let Mprev : ℝ := (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
            (fun j => max M ‖r j 1‖)
          obtain ⟨k, hk⟩ := hbd1 Mprev
          refine ⟨k, ?_, ?_⟩
          · by_contra hle; push Not at hle
            have hle1 : ‖r k 1‖ ≤ Mprev := (le_max_right M _).trans
              (Finset.le_sup' (f := fun j => max M ‖r j 1‖) (Finset.mem_range.mpr (by omega)))
            linarith
          · have hle2 : M ≤ Mprev := (le_max_left M _).trans
              (Finset.le_sup' (f := fun j => max M ‖r j 1‖) (b := 0) (Finset.mem_range.mpr (by omega)))
            linarith
        let build : ℕ → ℕ :=
          Nat.rec (hbd1 0).choose (fun k prev => (hstep prev ((k + 1 : ℕ) : ℝ)).choose)
        have hstrict : StrictMono build := strictMono_nat_of_lt_succ fun k =>
          (hstep (build k) ((k + 1 : ℕ) : ℝ)).choose_spec.1
        refine ⟨build, hstrict, fun k => ?_⟩
        cases k with
        | zero => rw [Nat.cast_zero]; exact (hbd1 0).choose_spec
        | succ m => exact (hstep (build m) ((m + 1 : ℕ) : ℝ)).choose_spec.2
      obtain ⟨s₂, hs₂, hr1_big⟩ := hex_sub
      -- Unit vector `u k : E2` perpendicular to `r (s₂ k) 0`.
      let u (k : ℕ) : E2 :=
        ‖r (s₂ k) 0‖⁻¹ • WithLp.toLp 2 ![-(r (s₂ k) 0 1), r (s₂ k) 0 0]
      have hr0_ne (k : ℕ) : ‖r (s₂ k) 0‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 => by
        have := det2_ne_zero_of_linIndep (hr_lin (s₂ k)); simp [det2, h0] at this
      have hu_norm (k : ℕ) : ‖u k‖ = 1 := by
        have hsq : ‖WithLp.toLp 2 ![-(r (s₂ k) 0 1), r (s₂ k) 0 0]‖ ^ 2 = ‖r (s₂ k) 0‖ ^ 2 := by
          rw [norm_sq_e2, norm_sq_e2]; simp; ring
        have hne : ‖WithLp.toLp 2 ![-(r (s₂ k) 0 1), r (s₂ k) 0 0]‖ = ‖r (s₂ k) 0‖ := by
          nlinarith [norm_nonneg (WithLp.toLp 2 ![-(r (s₂ k) 0 1), r (s₂ k) 0 0]), norm_nonneg (r (s₂ k) 0)]
        dsimp only [u]; rw [norm_smul, hne, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (hr0_ne k)]
      have hu_orth (k : ℕ) : ⟪u k, r (s₂ k) 0⟫_ℝ = 0 := by
        dsimp only [u]; rw [inner_smul_left]
        simp only [inner_e2, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.conj_to_real]; ring
      have hu_gap (k : ℕ) : (Real.sqrt 3 / 2) * ‖r (s₂ k) 1‖ ≤ |⟪u k, r (s₂ k) 1⟫_ℝ| := by
        have hin : ⟪u k, r (s₂ k) 1⟫_ℝ = ‖r (s₂ k) 0‖⁻¹ * det2 (r (s₂ k)) := by
          dsimp only [u]; rw [inner_smul_left]
          simp only [inner_e2, det2, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.conj_to_real]; ring
        rw [hin, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), ← covol2_eq_abs_det2]
        have hdet := det2_sq_eq (r (s₂ k))
        rw [← sq_abs, ← covol2_eq_abs_det2] at hdet
        have h1 : ⟪r (s₂ k) 0, r (s₂ k) 1⟫_ℝ ^ 2 ≤ ‖r (s₂ k) 0‖ ^ 2 * ‖r (s₂ k) 1‖ ^ 2 / 4 := by
          have : ⟪r (s₂ k) 0, r (s₂ k) 1⟫_ℝ ≤ ‖r (s₂ k) 0‖ * ‖r (s₂ k) 1‖ / 2 := by
            nlinarith [hr_le (s₂ k), hr_inhalf (s₂ k), norm_nonneg (r (s₂ k) 0), norm_nonneg (r (s₂ k) 1)]
          nlinarith [hr_in0 (s₂ k)]
        have h2 : (3 / 4 : ℝ) * ‖r (s₂ k) 0‖ ^ 2 * ‖r (s₂ k) 1‖ ^ 2 ≤ covol2 (r (s₂ k)) ^ 2 := by linarith
        have h3 : (Real.sqrt 3 / 2) * ‖r (s₂ k) 0‖ * ‖r (s₂ k) 1‖ ≤ covol2 (r (s₂ k)) := by
          have hsq : ((Real.sqrt 3 / 2) * ‖r (s₂ k) 0‖ * ‖r (s₂ k) 1‖) ^ 2 =
              (3 / 4 : ℝ) * ‖r (s₂ k) 0‖ ^ 2 * ‖r (s₂ k) 1‖ ^ 2 := by
            rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
          nlinarith [abs_nonneg (det2 (r (s₂ k))), covol2_eq_abs_det2 (r (s₂ k)),
            norm_nonneg (r (s₂ k) 0), norm_nonneg (r (s₂ k) 1), show (0 : ℝ) ≤ Real.sqrt 3 / 2 by positivity]
        have hpos0 : 0 < ‖r (s₂ k) 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hr0_ne k))
        have := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hpos0.le)
        have hrew : ‖r (s₂ k) 0‖⁻¹ * (Real.sqrt 3 / 2 * ‖r (s₂ k) 0‖ * ‖r (s₂ k) 1‖) =
            Real.sqrt 3 / 2 * ‖r (s₂ k) 1‖ := by field_simp [hr0_ne k]
        linarith
      -- Pass to a subsequence `s₃` where `u (s₃ k) → u_lim` (`‖u_lim‖ = 1`).
      obtain ⟨u_lim, _, s₃, hs₃, hu_lim⟩ := (isCompact_closedBall (0 : E2) 1).tendsto_subseq
        (fun k => by rw [Metric.mem_closedBall, dist_zero_right, hu_norm k])
      have hu_lim_norm : ‖u_lim‖ = 1 :=
        tendsto_nhds_unique (hu_lim.norm) (by simp [hu_norm])
      -- Pick a base site `i₀ : Yrot.Site`; show every site `i : Yrot.Site` satisfies `⟪combine2 0 u_lim, Yrot.pos i⟫ = ⟪combine2 0 u_lim, Yrot.pos i₀⟫`!
      obtain ⟨i₀⟩ := nonempty_of_unitGap hgYrot
      let U : E4 := combine2 0 u_lim
      have hU_norm : ‖U‖ = 1 := by
        have hsq : ‖U‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]; simp only [U, combine2, Fin.sum_univ_four,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.zero_apply,
            Real.norm_eq_abs, sq_abs]
          have h2 : u_lim 0 ^ 2 + u_lim 1 ^ 2 = 1 := by
            have := norm_sq_e2 u_lim; rw [hu_lim_norm, one_pow] at this; linarith
          linarith
        nlinarith [norm_nonneg U]
      have hall_hyp : ∀ i : Yrot.Site, ⟪U, Yrot.pos i⟫_ℝ = ⟪U, Yrot.pos i₀⟫_ℝ := by
        intro i
        suffices hdiff0 : |⟪u_lim, projY (Yrot.pos i) - projY (Yrot.pos i₀)⟫_ℝ| = 0 by
          have h0 : ⟪u_lim, projY (Yrot.pos i) - projY (Yrot.pos i₀)⟫_ℝ = 0 := abs_eq_zero.mp hdiff0
          have hin_eq (x : E4) : ⟪U, x⟫_ℝ = ⟪u_lim, projY x⟫_ℝ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, inner_e2]
            simp [U, combine2, projY, dotProduct, Fin.sum_univ_four]; ring
          rw [hin_eq, hin_eq]; rw [inner_sub_right] at h0; linarith
        refine le_antisymm ?_ (abs_nonneg _)
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        rw [zero_add]
        -- For large `k`, `W (s₂ (s₃ k))` has sites `a_k` within `δ/4` of `Yrot.pos i₀` and `b_k` within `δ/4` of `Yrot.pos i`.
        have ha_ev := ((hs₂.comp hs₃).tendsto_atTop).eventually (happrox i₀ (δ / 4) (by positivity))
        have hb_ev := ((hs₂.comp hs₃).tendsto_atTop).eventually (happrox i (δ / 4) (by positivity))
        have hgap_ev : ∀ᶠ k in atTop,
            ‖projY (Yrot.pos i) - projY (Yrot.pos i₀)‖ + δ < |⟪u (s₃ k), r (s₂ (s₃ k)) 1⟫_ℝ| := by
          obtain ⟨K, hK⟩ := exists_nat_gt ((‖projY (Yrot.pos i) - projY (Yrot.pos i₀)‖ + δ) / (Real.sqrt 3 / 2))
          refine Filter.eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
          have h1 : (K : ℝ) ≤ (s₃ k : ℝ) := by exact_mod_cast hk.trans (hs₃.id_le k)
          have h2 : (s₃ k : ℝ) < ‖r (s₂ (s₃ k)) 1‖ := hr1_big (s₃ k)
          have h3 := (div_lt_iff₀ (show (0 : ℝ) < Real.sqrt 3 / 2 by positivity)).mp hK
          have h4 := hu_gap (s₃ k)
          nlinarith [show (0 : ℝ) < Real.sqrt 3 / 2 by positivity]
        have hlim_in : Tendsto (fun k => |⟪u (s₃ k), projY (Yrot.pos i) - projY (Yrot.pos i₀)⟫_ℝ|)
            atTop (𝓝 |⟪u_lim, projY (Yrot.pos i) - projY (Yrot.pos i₀)⟫_ℝ|) :=
          (hu_lim.inner tendsto_const_nhds).abs
        refine le_of_tendsto hlim_in ((ha_ev.and (hb_ev.and hgap_ev)).mono fun k ⟨⟨a, ha⟩, ⟨b, hb⟩, hgap⟩ => ?_)
        obtain ⟨ma, hma⟩ := hW_proj (s₂ (s₃ k)) a
        obtain ⟨mb, hmb⟩ := hW_proj (s₂ (s₃ k)) b
        have hproj_le : ∀ v : E4, ‖projY v‖ ≤ ‖v‖ := fun v => by
          have hsq : ‖projY v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            simp only [Fin.sum_univ_two, Fin.sum_univ_four, projY, Matrix.cons_val_zero,
              Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
          nlinarith [norm_nonneg (projY v), norm_nonneg v]
        have hda : ‖projY ((W (s₂ (s₃ k))).pos a) - projY (Yrot.pos i₀)‖ < δ / 4 := by
          have : projY ((W (s₂ (s₃ k))).pos a) - projY (Yrot.pos i₀) =
              projY ((W (s₂ (s₃ k))).pos a - Yrot.pos i₀) := by ext j; fin_cases j <;> simp [projY]
          rw [this]; exact (hproj_le _).trans_lt (by simpa [dist_eq_norm] using ha)
        have hdb : ‖projY ((W (s₂ (s₃ k))).pos b) - projY (Yrot.pos i)‖ < δ / 4 := by
          have : projY ((W (s₂ (s₃ k))).pos b) - projY (Yrot.pos i) =
              projY ((W (s₂ (s₃ k))).pos b - Yrot.pos i) := by ext j; fin_cases j <;> simp [projY]
          rw [this]; exact (hproj_le _).trans_lt (by simpa [dist_eq_norm] using hb)
        -- `⟪u (s₃ k), projY (pos b) - projY (pos a)⟫ = (mb 1 - ma 1) * ⟪u (s₃ k), r (s₂ (s₃ k)) 1⟫`!
        have hmult : ⟪u (s₃ k), projY ((W (s₂ (s₃ k))).pos b) - projY ((W (s₂ (s₃ k))).pos a)⟫_ℝ =
            ((mb 1 - ma 1 : ℤ) : ℝ) * ⟪u (s₃ k), r (s₂ (s₃ k)) 1⟫_ℝ := by
          rw [hmb, hma]
          have hdiff : (t' (s₂ (s₃ k)) + shift2 (r (s₂ (s₃ k))) mb) -
              (t' (s₂ (s₃ k)) + shift2 (r (s₂ (s₃ k))) ma) =
              ((mb 0 - ma 0 : ℤ) : ℝ) • r (s₂ (s₃ k)) 0 +
              ((mb 1 - ma 1 : ℤ) : ℝ) • r (s₂ (s₃ k)) 1 := by
            simp [shift2]; module
          rw [hdiff, inner_add_right, inner_smul_right, inner_smul_right, hu_orth (s₃ k), mul_zero, zero_add]
        -- Since `|⟪u, projY(b) - projY(a)⟫| < |⟪u, r 1⟫|`, we MUST have `mb 1 = ma 1`!
        have hba_le : |⟪u (s₃ k), projY ((W (s₂ (s₃ k))).pos b) - projY ((W (s₂ (s₃ k))).pos a)⟫_ℝ| <
            |⟪u (s₃ k), r (s₂ (s₃ k)) 1⟫_ℝ| := by
          have h1 : |⟪u (s₃ k), projY ((W (s₂ (s₃ k))).pos b) - projY ((W (s₂ (s₃ k))).pos a)⟫_ℝ| ≤
              ‖projY ((W (s₂ (s₃ k))).pos b) - projY ((W (s₂ (s₃ k))).pos a)‖ := by
            calc |⟪u (s₃ k), _⟫_ℝ| ≤ ‖u (s₃ k)‖ * ‖_‖ := abs_real_inner_le_norm _ _
              _ = ‖_‖ := by rw [hu_norm (s₃ k), one_mul]
          have h2 : ‖projY ((W (s₂ (s₃ k))).pos b) - projY ((W (s₂ (s₃ k))).pos a)‖ ≤
              ‖projY (Yrot.pos i) - projY (Yrot.pos i₀)‖ + δ / 2 := by
            have heq : projY ((W (s₂ (s₃ k))).pos b) - projY ((W (s₂ (s₃ k))).pos a) =
                (projY ((W (s₂ (s₃ k))).pos b) - projY (Yrot.pos i)) +
                ((projY (Yrot.pos i) - projY (Yrot.pos i₀)) -
                  (projY ((W (s₂ (s₃ k))).pos a) - projY (Yrot.pos i₀))) := by abel
            rw [heq]
            linarith [norm_add_le (projY ((W (s₂ (s₃ k))).pos b) - projY (Yrot.pos i))
              ((projY (Yrot.pos i) - projY (Yrot.pos i₀)) -
                (projY ((W (s₂ (s₃ k))).pos a) - projY (Yrot.pos i₀))),
              norm_sub_le (projY (Yrot.pos i) - projY (Yrot.pos i₀))
                (projY ((W (s₂ (s₃ k))).pos a) - projY (Yrot.pos i₀))]
          linarith
        have hm1_eq : mb 1 = ma 1 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |((mb 1 - ma 1 : ℤ) : ℝ)| := by
            have h1z : (1 : ℤ) ≤ |mb 1 - ma 1| := by
              rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
              · rw [abs_of_neg hlt]; omega
              · rw [abs_of_pos hgt]; omega
            exact_mod_cast (by simpa [Int.cast_abs] using h1z : (1 : ℤ) ≤ |mb 1 - ma 1|)
          rw [hmult, abs_mul] at hba_le
          have hpos : 0 < |⟪u (s₃ k), r (s₂ (s₃ k)) 1⟫_ℝ| := by linarith [norm_nonneg (projY (Yrot.pos i) - projY (Yrot.pos i₀))]
          nlinarith
        have hzero_ba : ⟪u (s₃ k), projY ((W (s₂ (s₃ k))).pos b) - projY ((W (s₂ (s₃ k))).pos a)⟫_ℝ = 0 := by
          rw [hmult, hm1_eq, sub_self, Int.cast_zero, zero_mul]
        have hsplit : projY (Yrot.pos i) - projY (Yrot.pos i₀) =
            (projY ((W (s₂ (s₃ k))).pos b) - projY ((W (s₂ (s₃ k))).pos a)) -
            (projY ((W (s₂ (s₃ k))).pos b) - projY (Yrot.pos i)) +
            (projY ((W (s₂ (s₃ k))).pos a) - projY (Yrot.pos i₀)) := by abel
        rw [hsplit, inner_add_right, inner_sub_right, hzero_ba, zero_sub]
        have h1 : |⟪u (s₃ k), projY ((W (s₂ (s₃ k))).pos b) - projY (Yrot.pos i)⟫_ℝ| ≤ δ / 4 := by
          calc |⟪u (s₃ k), _⟫_ℝ| ≤ ‖u (s₃ k)‖ * ‖_‖ := abs_real_inner_le_norm _ _
            _ = ‖_‖ := by rw [hu_norm (s₃ k), one_mul]
            _ ≤ δ / 4 := hdb.le
        have h2 : |⟪u (s₃ k), projY ((W (s₂ (s₃ k))).pos a) - projY (Yrot.pos i₀)⟫_ℝ| ≤ δ / 4 := by
          calc |⟪u (s₃ k), _⟫_ℝ| ≤ ‖u (s₃ k)‖ * ‖_‖ := abs_real_inner_le_norm _ _
            _ = ‖_‖ := by rw [hu_norm (s₃ k), one_mul]
            _ ≤ δ / 4 := hda.le
        have htri := abs_add_le (-⟪u (s₃ k), projY ((W (s₂ (s₃ k))).pos b) - projY (Yrot.pos i)⟫_ℝ)
          (⟪u (s₃ k), projY ((W (s₂ (s₃ k))).pos a) - projY (Yrot.pos i₀)⟫_ℝ)
        rw [abs_neg] at htri; linarith
      exact hyperplane_exclusion hbYrot hgYrot U hU_norm ⟪U, Yrot.pos i₀⟫_ℝ hall_hyp
  obtain ⟨n₀, a₀, ha₀, hcomp⟩ := hGap C hHalf hLim
  exact ⟨1 / ((n₀ : ℝ) + 1), 1 / ((n₀ : ℝ) + 1), a₀, by positivity, by positivity, ha₀,
    fun X₀ X hX₀ hLIP hdisp a ha1 ha2 => hcomp n₀ le_rfl X ⟨X₀, hX₀, hLIP, hdisp⟩ a ha1 ha2⟩

end PlanarProj
