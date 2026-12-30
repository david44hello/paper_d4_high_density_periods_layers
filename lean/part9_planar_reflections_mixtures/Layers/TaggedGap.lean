-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Density
public import Layers.ImportedZ.Poisson2D
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section
noncomputable section

namespace Layers.TaggedGap
open D4GaussianOptimality FourierGaps Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

-- Rotations.VagueCompact
/-- Uniform translation-boundedness with explicit bound `N` passes to vague limits. -/
theorem vague_translationBounded_le {Z : ℕ → Config} {Y : Config} {N : ℕ}
    (hN : ∀ k (t : E4), (((Z k).translate t).window 1).card ≤ N)
    (hV : Config.Vague Z Y) :
    ∀ t : E4, ((Y.translate t).window 1).card ≤ N := by
  intro t
  have hle_r : ∀ r : ℝ, 0 < r → r < 1 → ((Y.translate t).window r).card ≤ N := by
    intro r _ hr1
    let g : E4 → ℝ := fun x => max 0 (min 1 ((1 - ‖x + t‖) / (1 - r)))
    have hg : Continuous g := by
      unfold g
      exact continuous_const.max (continuous_const.min
        ((continuous_const.sub (continuous_norm.comp (continuous_id.add continuous_const))).div_const (1 - r)))
    have hg0 : ∀ x : E4, 1 ≤ ‖x + t‖ → g x = 0 := fun x hx => by
      dsimp [g]; exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
    have hg1 : ∀ x : E4, ‖x + t‖ < r → g x = 1 := fun x hx => by
      dsimp [g]
      have hge1 : 1 ≤ (1 - ‖x + t‖) / (1 - r) := (one_le_div (by linarith)).mpr (by linarith)
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    have hgn : ∀ x : E4, 0 ≤ g x := fun x => le_max_left _ _
    have hgle1 : ∀ x : E4, g x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
    have hgc : HasCompactSupport g := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (1 + ‖t‖)) fun x hx => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hx; push Not at hx
      exact hg0 x (by have := norm_sub_le (x + t) t; simp only [add_sub_cancel_right] at this; linarith)
    have hZ_le : ∀ k, (∑' i : (Z k).Site, g ((Z k).pos i)) ≤ (N : ℝ) := fun k => by
      let Wk : Finset (Z k).Site := ((Z k).translate t).window 1
      have hts : (∑' i : (Z k).Site, g ((Z k).pos i)) = ∑ i ∈ Wk, g ((Z k).pos i) :=
        tsum_eq_sum fun i hi => hg0 _ (le_of_not_gt fun h => hi ((Set.Finite.mem_toFinset _).mpr h))
      rw [hts]
      calc ∑ i ∈ Wk, g ((Z k).pos i)
          ≤ ∑ _i ∈ Wk, (1 : ℝ) := Finset.sum_le_sum fun i _ => hgle1 _
        _ = (Wk.card : ℝ) := by simp
        _ ≤ (N : ℝ) := by exact_mod_cast hN k t
    have hY_ge : (((Y.translate t).window r).card : ℝ) ≤ ∑' i : Y.Site, g (Y.pos i) := by
      let Wy1 : Finset Y.Site := (Y.translate t).window 1
      let Wyr : Finset Y.Site := (Y.translate t).window r
      have hts : (∑' i : Y.Site, g (Y.pos i)) = ∑ i ∈ Wy1, g (Y.pos i) :=
        tsum_eq_sum fun i hi => hg0 _ (le_of_not_gt fun h => hi ((Set.Finite.mem_toFinset _).mpr h))
      rw [hts]
      have hsub : Wyr ⊆ Wy1 := fun i hi =>
        (Set.Finite.mem_toFinset _).mpr (lt_trans ((Set.Finite.mem_toFinset _).mp hi) hr1)
      calc (Wyr.card : ℝ)
          = ∑ _i ∈ Wyr, (1 : ℝ) := by simp
        _ = ∑ i ∈ Wyr, g (Y.pos i) :=
            Finset.sum_congr rfl fun i hi => (hg1 _ ((Set.Finite.mem_toFinset _).mp hi)).symm
        _ ≤ ∑ i ∈ Wy1, g (Y.pos i) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hgn _
    have hlim_le : (∑' i : Y.Site, g (Y.pos i)) ≤ (N : ℝ) :=
      le_of_tendsto (hV g hg hgc) (Filter.Eventually.of_forall hZ_le)
    exact_mod_cast (le_trans hY_ge hlim_le)
  let Yt := Y.translate t
  by_cases hemp : (Yt.window 1).Nonempty
  · let M := (Yt.window 1).image (fun i => ‖Yt.pos i‖)
    have hM_ne : M.Nonempty := hemp.image _
    have hlt1 : M.max' hM_ne < 1 := by
      rw [Finset.max'_lt_iff]
      rintro y hy; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact Config.mem_window.mp hi
    set r := (M.max' hM_ne + 1) / 2 with hr_def
    have hr_pos : 0 < r := by
      obtain ⟨i, hi⟩ := hemp
      have h0 : 0 ≤ M.max' hM_ne :=
        le_trans (norm_nonneg _) (Finset.le_max' M _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
      rw [hr_def]; linarith
    have hsub : Yt.window 1 ⊆ Yt.window r := fun i hi => by
      rw [Config.mem_window]
      have hle : ‖Yt.pos i‖ ≤ M.max' hM_ne :=
        Finset.le_max' M _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      rw [hr_def]; linarith
    exact le_trans (Finset.card_le_card hsub) (hle_r r hr_pos (by rw [hr_def]; linarith))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; exact Nat.zero_le N

/-- Uniform translation-boundedness passes to vague limits. -/
theorem vague_translationBounded {Z : ℕ → Config} {Y : Config} {N : ℕ}
    (hN : ∀ k (t : E4), (((Z k).translate t).window 1).card ≤ N)
    (hV : Config.Vague Z Y) :
    Y.TranslationBounded :=
  ⟨N, vague_translationBounded_le hN hV⟩

/-- Uniform translation-boundedness + `UnitGap` passes to vague limits. -/
theorem vague_unitGap {Z : ℕ → Config} {Y : Config} {N : ℕ}
    (hN : ∀ k (t : E4), (((Z k).translate t).window 1).card ≤ N)
    (hG : ∀ k, (Z k).UnitGap)
    (hV : Config.Vague Z Y) :
    Y.UnitGap := by
  have hYN : ∀ t : E4, ((Y.translate t).window 1).card ≤ N := vague_translationBounded_le hN hV
  intro f hf_supp hf_ball
  -- Uniform 4D tail bound for ANY `W : Config` with `∀ t, ((W.translate t).window 1).card ≤ N`!
  have hdec := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (8, 0)) le_rfl le_rfl (𝓕 f)
  set B : ℝ := 2 ^ 8 * ((Finset.Iic (8, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) (𝓕 f)
  have hB : 0 ≤ B := by positivity
  have hle_B : ∀ x : E4, ‖(𝓕 f) x‖ ≤ B * (1 + ‖x‖) ^ (-8 : ℝ) := fun x => by
    have hx := hdec x; simp only [norm_iteratedFDeriv_zero] at hx
    have hinv : (1 + ‖x‖) ^ (-8 : ℝ) = ((1 + ‖x‖) ^ 8)⁻¹ := by
      rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
    rw [hinv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
  have hsum_z4 : Summable fun z : Fin 4 → ℤ => ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) := by
    have h2 := ImportedZ.Poisson2D.summable_int2_prod_rpow
    have h4 := h2.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)
    let e4 : (Fin 4 → ℤ) ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
      { toFun := fun z => (![z 0, z 1], ![z 2, z 3])
        invFun := fun p => ![p.1 0, p.1 1, p.2 0, p.2 1]
        left_inv := fun z => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨a, b⟩ => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) }
    refine (e4.summable_iff.mpr h4).congr fun z => ?_
    simp [e4, Fin.prod_univ_four, Fin.prod_univ_two]; ring
  -- Uniform summability + tail estimate for any `W` with `hWN : ∀ t, ((W.translate t).window 1).card ≤ N`
  have htail : ∀ (W : Config) (_hWN : ∀ t, ((W.translate t).window 1).card ≤ N),
      Summable (fun i : W.Site => ‖(𝓕 f) (W.pos i)‖) ∧
      ∀ R : ℝ, 2 ≤ R →
        (∑' i : W.Site, if R ≤ ‖W.pos i‖ then ‖(𝓕 f) (W.pos i)‖ else 0) ≤
          (N : ℝ) * (B * 6 ^ 8 * ∑' z : Fin 4 → ℤ,
            if R ≤ ‖intVec z‖ then ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) else 0) := by
    intro W hWN
    let cell : W.Site → (Fin 4 → ℤ) := fun i j => ⌊2 * (W.pos i) j⌋
    have hcell_dist : ∀ i : W.Site, ‖(2 : ℝ) • W.pos i - intVec (cell i)‖ ≤ 2 := fun i => by
      have hsq : ‖(2 : ℝ) • W.pos i - intVec (cell i)‖ ^ 2 ≤ 4 := by
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, intVec, Real.norm_eq_abs, sq_abs]
        have hc : ∀ j : Fin 4, (2 * (W.pos i) j - (cell i j : ℝ)) ^ 2 ≤ 1 := fun j => by
          have h1 : (cell i j : ℝ) ≤ 2 * (W.pos i) j := Int.floor_le _
          have h2 : 2 * (W.pos i) j < (cell i j : ℝ) + 1 := Int.lt_floor_add_one _
          nlinarith
        linarith [hc 0, hc 1, hc 2, hc 3]
      nlinarith [hsq, norm_nonneg ((2 : ℝ) • W.pos i - intVec (cell i))]
    have hcell_card : ∀ z : Fin 4 → ℤ,
        ({i : W.Site | cell i = z}).Finite ∧ ({i : W.Site | cell i = z}).ncard ≤ N := by
      intro z
      let c : E4 := WithLp.toLp 2 (fun j : Fin 4 => ((z j : ℝ) + 1 / 2) / 2)
      let Wc : Finset W.Site := (W.translate (-c)).window 1
      have hsub : {i : W.Site | cell i = z} ⊆ (Wc : Set W.Site) := by
        intro i hi; rw [Finset.mem_coe]; exact Config.mem_window.mpr (by
          change ‖W.pos i + (-c)‖ < 1
          have hsq : ‖W.pos i + (-c)‖ ^ 2 ≤ 1 / 4 := by
            simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, PiLp.add_apply, PiLp.neg_apply,
              c, Real.norm_eq_abs, sq_abs]
            have hc : ∀ j : Fin 4, ((W.pos i) j + -(((z j : ℝ) + 1 / 2) / 2)) ^ 2 ≤ 1 / 16 := fun j => by
              have h1 : (z j : ℝ) ≤ 2 * (W.pos i) j := by rw [← hi]; exact Int.floor_le _
              have h2 : 2 * (W.pos i) j < (z j : ℝ) + 1 := by rw [← hi]; exact Int.lt_floor_add_one _
              nlinarith
            linarith [hc 0, hc 1, hc 2, hc 3]
          nlinarith [hsq, norm_nonneg (W.pos i + (-c))])
      refine ⟨Wc.finite_toSet.subset hsub, ?_⟩
      calc ({i : W.Site | cell i = z}).ncard
          ≤ (Wc : Set W.Site).ncard := Set.ncard_le_ncard hsub Wc.finite_toSet
        _ = Wc.card := Set.ncard_coe_finset _
        _ ≤ N := hWN (-c)
    have hterm_le : ∀ (z : Fin 4 → ℤ) (i : {i : W.Site // cell i = z}),
        ‖(𝓕 f) (W.pos i.1)‖ ≤ B * 6 ^ 8 * ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) := by
      intro z i
      refine le_trans (hle_B (W.pos i.1)) ?_
      have htri : ‖intVec z‖ ≤ 2 * ‖W.pos i.1‖ + 2 := by
        have h1 := norm_sub_le ((2 : ℝ) • W.pos i.1) ((2 : ℝ) • W.pos i.1 - intVec z)
        simp only [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
        have h2 := hcell_dist i.1; rw [i.2] at h2; linarith
      have hmul : 1 + ‖intVec z‖ ≤ 6 * (1 + ‖W.pos i.1‖) := by linarith [norm_nonneg (W.pos i.1)]
      have hj : ∀ j : Fin 4, |(z j : ℝ)| ≤ ‖intVec z‖ := fun j => by
        have := PiLp.norm_apply_le (intVec z) j; simpa [intVec, Real.norm_eq_abs] using this
      have hprod : ∏ j : Fin 4, (1 + |(z j : ℝ)|) ≤ (1 + ‖intVec z‖) ^ 4 := by
        rw [Fin.prod_univ_four]
        have ha : (1 + |(z 0 : ℝ)|) * (1 + |(z 1 : ℝ)|) ≤ (1 + ‖intVec z‖) ^ 2 := by
          nlinarith [hj 0, hj 1, abs_nonneg (z 0 : ℝ), abs_nonneg (z 1 : ℝ), norm_nonneg (intVec z)]
        have hb : (1 + |(z 2 : ℝ)|) * (1 + |(z 3 : ℝ)|) ≤ (1 + ‖intVec z‖) ^ 2 := by
          nlinarith [hj 2, hj 3, abs_nonneg (z 2 : ℝ), abs_nonneg (z 3 : ℝ), norm_nonneg (intVec z)]
        nlinarith [ha, hb, show (0 : ℝ) ≤ (1 + |(z 0 : ℝ)|) * (1 + |(z 1 : ℝ)|) by positivity,
          show (0 : ℝ) ≤ (1 + |(z 2 : ℝ)|) * (1 + |(z 3 : ℝ)|) by positivity]
      have hpow : (∏ j : Fin 4, (1 + |(z j : ℝ)|)) ^ 2 ≤ (6 * (1 + ‖W.pos i.1‖)) ^ 8 := by
        calc (∏ j : Fin 4, (1 + |(z j : ℝ)|)) ^ 2
            ≤ ((1 + ‖intVec z‖) ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) hprod 2
          _ = (1 + ‖intVec z‖) ^ 8 := by ring
          _ ≤ (6 * (1 + ‖W.pos i.1‖)) ^ 8 := pow_le_pow_left₀ (by positivity) hmul 8
      have hstep : (1 + ‖W.pos i.1‖) ^ (-8 : ℝ) ≤ 6 ^ 8 * ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) := by
        have hp8 : (1 + ‖W.pos i.1‖) ^ (-8 : ℝ) = ((1 + ‖W.pos i.1‖) ^ 8)⁻¹ := by
          rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
        have hp2 : ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) = ((∏ j : Fin 4, (1 + |(z j : ℝ)|)) ^ 2)⁻¹ := by
          have hterm : ∀ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) = ((1 + |(z j : ℝ)|) ^ 2)⁻¹ := fun j => by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
          simp_rw [hterm]
          rw [Finset.prod_inv_distrib, Finset.prod_pow]
        rw [hp8, hp2, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        rw [mul_pow] at hpow; linarith
      have := mul_le_mul_of_nonneg_left hstep hB; linarith
    have hcard_le : ∀ z : Fin 4 → ℤ, ∀ (_ : Fintype {i : W.Site // cell i = z}),
        Fintype.card {i : W.Site // cell i = z} ≤ N := fun z _ => by
      have h1 : Fintype.card {i : W.Site // cell i = z} = ({i : W.Site | cell i = z}).ncard := by
        rw [Set.ncard_eq_toFinset_card ({i : W.Site | cell i = z}) (hcell_card z).1]
        exact (Set.Finite.card_toFinset (hcell_card z).1).symm
      rw [h1]; exact (hcell_card z).2
    let es : (Σ z : Fin 4 → ℤ, {i : W.Site // cell i = z}) ≃ W.Site := Equiv.sigmaFiberEquiv cell
    have hfib_sum : Summable fun z : Fin 4 → ℤ => ∑' i : {i : W.Site // cell i = z}, ‖(𝓕 f) (W.pos i.1)‖ := by
      refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun z => ?_)
        ((hsum_z4.mul_left (B * 6 ^ 8)).mul_left (N : ℝ))
      let : Fintype {i : W.Site // cell i = z} := (hcell_card z).1.fintype
      rw [tsum_fintype]
      calc ∑ i : {i : W.Site // cell i = z}, ‖(𝓕 f) (W.pos i.1)‖
          ≤ ∑ _i : {i : W.Site // cell i = z}, (B * 6 ^ 8 * ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ)) :=
            Finset.sum_le_sum fun i _ => hterm_le z i
        _ = (Fintype.card {i : W.Site // cell i = z} : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (N : ℝ) * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le z _) (by positivity)
    have hW_sum : Summable fun i : W.Site => ‖(𝓕 f) (W.pos i)‖ := by
      rw [← es.summable_iff]
      refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun z => ?_, hfib_sum⟩
      let : Fintype {i : W.Site // cell i = z} := (hcell_card z).1.fintype
      exact (hasSum_fintype _).summable
    refine ⟨hW_sum, fun R hR => ?_⟩
    have htail_sum : Summable fun i : W.Site => if R ≤ ‖W.pos i‖ then ‖(𝓕 f) (W.pos i)‖ else 0 :=
      Summable.of_nonneg_of_le (fun i => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
        (fun i => by split_ifs <;> [exact le_rfl; exact norm_nonneg _]) hW_sum
    have hdom_sum : Summable fun z : Fin 4 → ℤ =>
        if R ≤ ‖intVec z‖ then ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) else 0 :=
      Summable.of_nonneg_of_le (fun z => by split_ifs <;> positivity)
        (fun z => by split_ifs <;> [exact le_rfl; positivity]) hsum_z4
    rw [← es.tsum_eq]
    have hsig_s : Summable fun p : (Σ z : Fin 4 → ℤ, {i : W.Site // cell i = z}) =>
        if R ≤ ‖W.pos p.2.1‖ then ‖(𝓕 f) (W.pos p.2.1)‖ else 0 :=
      es.summable_iff.mpr htail_sum
    have hrew_es : (fun c : (Σ z : Fin 4 → ℤ, {i : W.Site // cell i = z}) =>
        if R ≤ ‖W.pos (es c)‖ then ‖(𝓕 f) (W.pos (es c))‖ else 0) =
        fun p => if R ≤ ‖W.pos p.2.1‖ then ‖(𝓕 f) (W.pos p.2.1)‖ else 0 := rfl
    rw [hrew_es, hsig_s.tsum_sigma' (fun z => by
      let : Fintype {i : W.Site // cell i = z} := (hcell_card z).1.fintype
      exact (hasSum_fintype _).summable)]
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun z => ?_)
      (Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
        (fun z => Summable.tsum_le_tsum (fun i => by split_ifs <;> [exact le_rfl; exact norm_nonneg _])
          (by have : Fintype {i : W.Site // cell i = z} := (hcell_card z).1.fintype; exact (hasSum_fintype _).summable)
          (by have : Fintype {i : W.Site // cell i = z} := (hcell_card z).1.fintype; exact (hasSum_fintype _).summable))
        hfib_sum)
      ((hdom_sum.mul_left (B * 6 ^ 8)).mul_left (N : ℝ))
    have : Fintype {i : W.Site // cell i = z} := (hcell_card z).1.fintype
    rw [tsum_fintype]
    by_cases hzR : R ≤ ‖intVec z‖
    · rw [ite_eq_left hzR]
      calc ∑ i : {i : W.Site // cell i = z}, (if R ≤ ‖W.pos i.1‖ then ‖(𝓕 f) (W.pos i.1)‖ else 0)
          ≤ ∑ _i : {i : W.Site // cell i = z}, (B * 6 ^ 8 * ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ)) :=
            Finset.sum_le_sum fun i _ => by split_ifs; exact hterm_le z i; positivity
        _ = (Fintype.card {i : W.Site // cell i = z} : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (B * 6 ^ 8 * ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le z _) (by positivity)
    · rw [ite_eq_right hzR, mul_zero, mul_zero]
      push Not at hzR
      refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
      rw [ite_eq_right]
      intro hge
      have htri : 2 * ‖W.pos i.1‖ ≤ ‖intVec z‖ + 2 := by
        have h1 := norm_add_le ((2 : ℝ) • W.pos i.1 - intVec z) (intVec z)
        simp only [sub_add_cancel, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
        have h2 := hcell_dist i.1; rw [i.2] at h2; linarith
      linarith
  -- Now compare `∑' i, (𝓕 f) (Y.pos i)` with `(1/2) * f 0` up to any `ε > 0`!
  have hY_sum : Summable fun i : Y.Site => (𝓕 f) (Y.pos i) := Summable.of_norm (htail Y hYN).1
  suffices hts : (∑' i : Y.Site, (𝓕 f) (Y.pos i)) = (1 / 2 : ℂ) * f 0 by
    rw [← hts]; exact hY_sum.hasSum
  apply eq_of_forall_dist_le
  intro ε hε
  -- Choose `R ≥ 2` so that the uniform tail bound is `< ε / 3`!
  have hR_ex : ∃ R : ℝ, 2 ≤ R ∧
      (N : ℝ) * (B * 6 ^ 8 * ∑' z : Fin 4 → ℤ,
        if R ≤ ‖intVec z‖ then ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) else 0) < ε / 3 := by
    have h0 : Tendsto (fun n : ℕ => ∑' z : Fin 4 → ℤ,
        if (n : ℝ) ≤ ‖intVec z‖ then ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) else 0)
        atTop (𝓝 0) := by
      have h := tendsto_tsum_of_dominated_convergence hsum_z4
        (f := fun (n : ℕ) (z : Fin 4 → ℤ) => if (n : ℝ) ≤ ‖intVec z‖ then ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) else 0)
        (g := fun _ => (0 : ℝ))
        (fun z => tendsto_const_nhds.congr' (by
          filter_upwards [eventually_gt_atTop (Nat.ceil ‖intVec z‖ + 1)] with n hn
          rw [ite_eq_right]; push Not
          have : ‖intVec z‖ ≤ (Nat.ceil ‖intVec z‖ : ℝ) := Nat.le_ceil _
          have : ((Nat.ceil ‖intVec z‖ + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hn
          push_cast at this; linarith))
        (Filter.Eventually.of_forall fun n z => by
          rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
          split_ifs <;> [exact le_rfl; positivity])
      simpa using h
    have hmul := (h0.const_mul (B * 6 ^ 8)).const_mul (N : ℝ)
    simp only [mul_zero] at hmul
    obtain ⟨n, hn⟩ := (hmul.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).exists_forall_of_atTop
    exact ⟨max 2 (n : ℝ), le_max_left _ _, by
      have hle := hn (max 2 n) (le_max_right 2 n)
      simpa [Nat.cast_max] using hle⟩
  obtain ⟨R, hR2, hR_tail⟩ := hR_ex
  let χ : E4 → ℝ := fun x => max 0 (min 1 (R + 1 - ‖x‖))
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hχ_supp : HasCompactSupport χ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E4) (R + 1)) fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right] at hx; push Not at hx
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hχ1 : ∀ x : E4, ‖x‖ < R → χ x = 1 := fun x hx => by
    dsimp [χ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχ_bd : ∀ x : E4, |1 - χ x| ≤ 1 := fun x => by
    have h0 : 0 ≤ χ x := le_max_left _ _
    have h1 : χ x ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [abs_le]; constructor <;> linarith
  -- Vague convergence for the compactly supported complex test `x ↦ χ x * (𝓕 f) x` (via real + imag parts!)
  have hV_c : Tendsto (fun k => ∑' i : (Z k).Site, ((χ ((Z k).pos i) : ℝ) : ℂ) * (𝓕 f) ((Z k).pos i))
      atTop (𝓝 (∑' i : Y.Site, ((χ (Y.pos i) : ℝ) : ℂ) * (𝓕 f) (Y.pos i))) := by
    let fre : E4 → ℝ := fun x => χ x * ((𝓕 f) x).re
    let fim : E4 → ℝ := fun x => χ x * ((𝓕 f) x).im
    have hre := hV fre (hχ_cont.mul (Complex.continuous_re.comp (𝓕 f).continuous)) hχ_supp.mul_right
    have him := hV fim (hχ_cont.mul (Complex.continuous_im.comp (𝓕 f).continuous)) hχ_supp.mul_right
    have hcomb := (Complex.continuous_ofReal.tendsto _ |>.comp hre).add
      ((Complex.continuous_ofReal.tendsto _ |>.comp him).mul_const Complex.I)
    have hsplit : ∀ (W : Config),
        (∑' i : W.Site, ((χ (W.pos i) : ℝ) : ℂ) * (𝓕 f) (W.pos i)) =
          ((∑' i : W.Site, fre (W.pos i) : ℝ) : ℂ) +
          ((∑' i : W.Site, fim (W.pos i) : ℝ) : ℂ) * Complex.I := fun W => by
      have hfin : ∀ (g : E4 → ℂ), (∀ x, R + 1 ≤ ‖x‖ → g x = 0) →
          (∑' i : W.Site, g (W.pos i)) = ∑ i ∈ W.window (R + 1), g (W.pos i) := fun g hg =>
        tsum_eq_sum fun i hi => hg _ (le_of_not_gt fun h => hi (Config.mem_window.mpr h))
      have hfin_r : ∀ (g : E4 → ℝ), (∀ x, R + 1 ≤ ‖x‖ → g x = 0) →
          (∑' i : W.Site, g (W.pos i)) = ∑ i ∈ W.window (R + 1), g (W.pos i) := fun g hg =>
        tsum_eq_sum fun i hi => hg _ (le_of_not_gt fun h => hi (Config.mem_window.mpr h))
      have hχ0 : ∀ x, R + 1 ≤ ‖x‖ → χ x = 0 := fun x hx =>
        max_eq_left ((min_le_right _ _).trans (by linarith))
      have hts_c : (∑' i : W.Site, ((χ (W.pos i) : ℝ) : ℂ) * (𝓕 f) (W.pos i)) =
          ∑ i ∈ W.window (R + 1), ((χ (W.pos i) : ℝ) : ℂ) * (𝓕 f) (W.pos i) :=
        tsum_eq_sum fun i hi => by simp [hχ0 _ (le_of_not_gt fun h => hi (Config.mem_window.mpr h))]
      rw [hts_c,
        hfin_r fre (fun x hx => by simp [fre, hχ0 x hx]),
        hfin_r fim (fun x hx => by simp [fim, hχ0 x hx])]
      push_cast; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [fre, fim]
      have := Complex.re_add_im ((𝓕 f) (W.pos i))
      calc ((χ (W.pos i) : ℝ) : ℂ) * (𝓕 f) (W.pos i)
          = ((χ (W.pos i) : ℝ) : ℂ) * (((((𝓕 f) (W.pos i)).re : ℝ) : ℂ) + (((((𝓕 f) (W.pos i)).im : ℝ) : ℂ)) * Complex.I) := by
            rw [this]
        _ = _ := by push_cast; ring
    rw [hsplit Y]
    refine hcomb.congr fun k => (hsplit (Z k)).symm
  -- Bound the tail error for both `Y` and `Z k` by `ε / 3`!
  have herr_W : ∀ (W : Config) (hWN : ∀ t, ((W.translate t).window 1).card ≤ N),
      dist (∑' i : W.Site, (𝓕 f) (W.pos i))
        (∑' i : W.Site, ((χ (W.pos i) : ℝ) : ℂ) * (𝓕 f) (W.pos i)) < ε / 3 := by
    intro W hWN
    have hWs := (htail W hWN).1
    have hWs1 : Summable fun i : W.Site => (𝓕 f) (W.pos i) := Summable.of_norm hWs
    have hWs2 : Summable fun i : W.Site => ((χ (W.pos i) : ℝ) : ℂ) * (𝓕 f) (W.pos i) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hWs)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (min_le_left _ _))
    rw [dist_eq_norm, ← hWs1.tsum_sub hWs2]
    have hsub_s : Summable fun i : W.Site => (𝓕 f) (W.pos i) - ((χ (W.pos i) : ℝ) : ℂ) * (𝓕 f) (W.pos i) :=
      hWs1.sub hWs2
    have htail_s : Summable fun i : W.Site => if R ≤ ‖W.pos i‖ then ‖(𝓕 f) (W.pos i)‖ else 0 :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
        (fun _ => by split_ifs <;> [exact le_rfl; exact norm_nonneg _]) hWs
    calc ‖∑' i : W.Site, ((𝓕 f) (W.pos i) - ((χ (W.pos i) : ℝ) : ℂ) * (𝓕 f) (W.pos i))‖
        ≤ ∑' i : W.Site, ‖(𝓕 f) (W.pos i) - ((χ (W.pos i) : ℝ) : ℂ) * (𝓕 f) (W.pos i)‖ :=
          norm_tsum_le_tsum_norm hsub_s.norm
      _ ≤ ∑' i : W.Site, if R ≤ ‖W.pos i‖ then ‖(𝓕 f) (W.pos i)‖ else 0 := by
          refine Summable.tsum_le_tsum (fun i => ?_) hsub_s.norm htail_s
          by_cases hi : R ≤ ‖W.pos i‖
          · rw [ite_eq_left hi]
            have hfac : (𝓕 f) (W.pos i) - ((χ (W.pos i) : ℝ) : ℂ) * (𝓕 f) (W.pos i) =
                (((1 - χ (W.pos i) : ℝ) : ℂ)) * (𝓕 f) (W.pos i) := by push_cast; ring
            rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bd _)
          · rw [ite_eq_right hi]; push Not at hi
            rw [hχ1 _ hi, Complex.ofReal_one, one_mul, sub_self, norm_zero]
      _ < ε / 3 := lt_of_le_of_lt ((htail W hWN).2 R hR2) hR_tail
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hV_c (ε / 3) (by linarith)).exists
  have hZk_val : (∑' i : (Z k).Site, (𝓕 f) ((Z k).pos i)) = (1 / 2 : ℂ) * f 0 :=
    (hG k f hf_supp hf_ball).tsum_eq
  have h1 := herr_W Y hYN
  have h2 := herr_W (Z k) (hN k)
  rw [hZk_val] at h2
  have htri1 := dist_triangle (∑' i : Y.Site, (𝓕 f) (Y.pos i))
    (∑' i : Y.Site, ((χ (Y.pos i) : ℝ) : ℂ) * (𝓕 f) (Y.pos i)) ((1 / 2 : ℂ) * f 0)
  have htri2 := dist_triangle (∑' i : Y.Site, ((χ (Y.pos i) : ℝ) : ℂ) * (𝓕 f) (Y.pos i))
    (∑' i : (Z k).Site, ((χ ((Z k).pos i) : ℝ) : ℂ) * (𝓕 f) ((Z k).pos i)) ((1 / 2 : ℂ) * f 0)
  rw [dist_comm (∑' i : Y.Site, _) (∑' i : (Z k).Site, _)] at htri2
  rw [dist_comm (∑' i : (Z k).Site, _) ((1 / 2 : ℂ) * f 0)] at htri2
  linarith

/-- Modulation preserves the test support and its value at zero (Rotations.PartV_Slots). -/
theorem translate_unitGap {X0 : Config} (hX0_ug : X0.UnitGap) (τ : E4) :
    (X0.translate τ).UnitGap := by
  intro f hf_supp hf_ball
  have hlin : ContDiff ℝ ∞ (fun ξ : E4 => -2 * Real.pi * ⟪ξ, τ⟫_ℝ) := by
    have heq : (fun ξ : E4 => -2 * Real.pi * ⟪ξ, τ⟫_ℝ) = fun ξ => (-2 * Real.pi) * (innerSL ℝ τ) ξ :=
      funext fun ξ => by simp [innerSL_apply_apply, real_inner_comm]
    rw [heq]; exact contDiff_const.mul (innerSL ℝ τ).contDiff
  have hsm_exp : ContDiff ℝ ∞ (fun ξ : E4 =>
      Complex.exp (((-2 * Real.pi * ⟪ξ, τ⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
    ContDiff.cexp ((Complex.ofRealCLM.contDiff.comp hlin).mul contDiff_const)
  have hf'_supp_fn : HasCompactSupport (fun ξ : E4 =>
      f ξ * Complex.exp (((-2 * Real.pi * ⟪ξ, τ⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
    hf_supp.mul_right
  let f' : 𝓢(E4, ℂ) := hf'_supp_fn.toSchwartzMap (f.smooth'.mul hsm_exp)
  have hf'_supp : HasCompactSupport f' := hf'_supp_fn
  have hf'_ball : tsupport f' ⊆ Metric.ball (0 : E4) 1 := fun ξ hξ =>
    hf_ball (tsupport_mul_subset_left hξ)
  have hf'0 : f' 0 = f 0 := by
    change f 0 * Complex.exp (((-2 * Real.pi * ⟪(0 : E4), τ⟫_ℝ : ℝ) : ℂ) * Complex.I) = f 0
    simp
  have hsum := hX0_ug f' hf'_supp hf'_ball
  rw [hf'0] at hsum
  refine hsum.congr_fun fun i => ?_
  symm
  change (𝓕 f') (X0.pos i) = (𝓕 f) (X0.pos i + τ)
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  change Complex.exp (((-2 * Real.pi * ⟪ξ, X0.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I) •
      (f ξ * Complex.exp (((-2 * Real.pi * ⟪ξ, τ⟫_ℝ : ℝ) : ℂ) * Complex.I)) =
    Complex.exp (((-2 * Real.pi * ⟪ξ, X0.pos i + τ⟫_ℝ : ℝ) : ℂ) * Complex.I) • f ξ
  rw [smul_eq_mul, smul_eq_mul, inner_add_right]
  have hexp : ((-2 * Real.pi * (⟪ξ, X0.pos i⟫_ℝ + ⟪ξ, τ⟫_ℝ) : ℝ) : ℂ) * Complex.I =
      ((-2 * Real.pi * ⟪ξ, X0.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I +
      ((-2 * Real.pi * ⟪ξ, τ⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_add]; ring

end Layers.TaggedGap
