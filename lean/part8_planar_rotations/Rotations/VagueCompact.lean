-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rotations.Defs
public import Rotations.Poisson2D
public import Rotations.PartIII_Geometry
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Vague convergence, displacement stability, and 4D planar-layer compactness
Version 1.00. Shared compactness and vague-limit toolkit for `PartVI_Transfer`,
`PartII_Recovery`, and `PartV_Slots` (`partIII_acyclic_rigid`).
-/

@[expose] public section
noncomputable section

namespace RotationsPlanar.VagueCompact

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap Topology ENNReal Classical

/-! ## 1. Window bounds, displacement stability, and HalfDensity preservation -/

lemma mem_window {X : Config} {r : ℝ} {i : X.Site} :
    i ∈ X.window r ↔ ‖X.pos i‖ < r := by
  simp [Config.window]

/-- A continuous radial cutoff bounds the number of sites in a fixed window under vague convergence. -/
theorem vague_window_bound {Y : ℕ → Config} {Z : Config}
    (h : Config.Vague Y Z) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (((Y n).window r).card : ℝ) < C := by
  let g : E4 → ℝ := fun x => max 0 (min 1 (r + 1 - ‖x‖))
  have hg : Continuous g := by
    unfold g
    exact continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hg0 (x : E4) (hx : r + 1 ≤ ‖x‖) : g x = 0 := by
    unfold g
    exact max_eq_left ((min_le_right (1 : ℝ) (r + 1 - ‖x‖)).trans (sub_nonpos.mpr hx))
  have hg1 (x : E4) (hx : ‖x‖ < r) : g x = 1 := by
    have h1 : (1 : ℝ) ≤ r + 1 - ‖x‖ := by linarith only [hx]
    unfold g
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hgn (x : E4) : 0 ≤ g x := le_max_left 0 (min 1 (r + 1 - ‖x‖))
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (r + 1)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact hg0 x (lt_of_not_ge hx).le
  have hcard (W : Config) :
      ((W.window r).card : ℝ) ≤ ∑' i : W.Site, g (W.pos i) := by
    have hsub : W.window r ⊆ W.window (r + 1) := fun i hi =>
      mem_window.mpr (lt_add_of_lt_of_nonneg (mem_window.mp hi) zero_le_one)
    calc ((W.window r).card : ℝ)
        = ∑ _i ∈ W.window r, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ i ∈ W.window r, g (W.pos i) :=
          Finset.sum_congr rfl fun i hi => (hg1 (W.pos i) (mem_window.mp hi)).symm
      _ ≤ ∑ i ∈ W.window (r + 1), g (W.pos i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hgn (W.pos i)
      _ = ∑' i : W.Site, g (W.pos i) := by
          symm; refine tsum_eq_sum fun i hi =>
            hg0 (W.pos i) (le_of_not_gt fun hi' => hi (mem_window.mpr hi'))
  let L : ℝ := ∑' i : Z.Site, g (Z.pos i)
  have hL : L < |L| + 1 := lt_add_of_le_of_pos (le_abs_self L) zero_lt_one
  have hbound : ∀ᶠ n in atTop, (∑' i : (Y n).Site, g ((Y n).pos i)) < |L| + 1 :=
    (h g hg hgc).eventually_lt tendsto_const_nhds hL
  refine ⟨|L| + 1, add_pos_of_nonneg_of_pos (abs_nonneg L) zero_lt_one, ?_⟩
  filter_upwards [hbound] with n hn
  exact (hcard (Y n)).trans_lt hn

private theorem displaced_test_sum_le (V W : Config) {f : E4 → ℝ}
    {r ε a : ℝ} (hr : ∀ x : E4, r ≤ ‖x‖ → f x = 0)
    (hVW : V.Displaced W ε) (hε : ε < 1)
    (hu : ∀ x y : E4, dist x y ≤ ε → dist (f x) (f y) ≤ a) :
    dist (∑' i : V.Site, f (V.pos i)) (∑' j : W.Site, f (W.pos j)) ≤
      ((W.window (r + 1)).card : ℝ) * a := by
  obtain ⟨e, he⟩ := hVW
  let p : W.Site → E4 := fun j => V.pos (e.symm j)
  have hd (j : W.Site) : dist (p j) (W.pos j) ≤ ε := by
    have hj := he (e.symm j)
    rw [Equiv.apply_symm_apply] at hj; exact hj
  have hout (j : W.Site) (hj : j ∉ W.window (r + 1)) : f (p j) = 0 ∧ f (W.pos j) = 0 := by
    have hw : r + 1 ≤ ‖W.pos j‖ := le_of_not_gt fun hj' => hj (mem_window.mpr hj')
    have ht := dist_triangle (W.pos j) (p j) (0 : E4)
    rw [dist_comm (W.pos j) (p j)] at ht
    simp only [dist_zero_right] at ht
    exact ⟨hr (p j) (by linarith only [hw, ht, hd j, hε]), hr (W.pos j) (by linarith only [hw])⟩
  have hV : (∑' i : V.Site, f (V.pos i)) = ∑ j ∈ W.window (r + 1), f (p j) := by
    calc (∑' i : V.Site, f (V.pos i))
        = ∑' j : W.Site, f (p j) := (e.symm.tsum_eq (fun i : V.Site => f (V.pos i))).symm
      _ = ∑ j ∈ W.window (r + 1), f (p j) := tsum_eq_sum fun j hj => (hout j hj).1
  have hW : (∑' j : W.Site, f (W.pos j)) = ∑ j ∈ W.window (r + 1), f (W.pos j) :=
    tsum_eq_sum fun j hj => (hout j hj).2
  rw [hV, hW]
  calc dist (∑ j ∈ W.window (r + 1), f (p j)) (∑ j ∈ W.window (r + 1), f (W.pos j))
      ≤ ∑ _j ∈ W.window (r + 1), a :=
        dist_sum_sum_le_of_le (W.window (r + 1)) fun j _ => hu (p j) (W.pos j) (hd j)
    _ = ((W.window (r + 1)).card : ℝ) * a := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Vanishing displacements preserve vague convergence. -/
theorem vague_displaced {X Y : ℕ → Config} {Z : Config} {ε : ℕ → ℝ}
    (h : Config.Vague Y Z) (hε : Tendsto ε atTop (𝓝 0))
    (hxy : ∀ n, (X n).Displaced (Y n) (ε n)) :
    Config.Vague X Z := by
  intro f hf hfc
  obtain ⟨r, hr⟩ := hfc.isCompact.isBounded.subset_ball (0 : E4)
  have hz (x : E4) (hx : r ≤ ‖x‖) : f x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hxs
    have hlt := Metric.mem_ball.mp (hr hxs)
    rw [dist_zero_right] at hlt
    exact (not_lt_of_ge hx) hlt
  obtain ⟨C, hC, hcount⟩ := vague_window_bound h (r + 1)
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have hhalf : 0 < η / 2 := half_pos hη
  let a : ℝ := (η / 2) / C
  have ha : 0 < a := div_pos hhalf hC
  obtain ⟨δ, hδ, hu⟩ :=
    Metric.uniformContinuous_iff.mp (hfc.uniformContinuous_of_continuous hf) a ha
  have hsmall : ∀ᶠ n in atTop, ε n < min 1 δ :=
    hε.eventually_lt tendsto_const_nhds (lt_min zero_lt_one hδ)
  have htest := Metric.tendsto_nhds.mp (h f hf hfc) (η / 2) hhalf
  filter_upwards [hcount, hsmall, htest] with n hn hεn hfn
  have h1 : ε n < 1 := lt_of_lt_of_le hεn (min_le_left 1 δ)
  have hδn : ε n < δ := lt_of_lt_of_le hεn (min_le_right 1 δ)
  have hpair (x y : E4) (hd : dist x y ≤ ε n) : dist (f x) (f y) ≤ a :=
    (hu (lt_of_le_of_lt hd hδn)).le
  have herr := displaced_test_sum_le (X n) (Y n) hz (hxy n) h1 hpair
  have hprod : (((Y n).window (r + 1)).card : ℝ) * a < η / 2 := by
    calc (((Y n).window (r + 1)).card : ℝ) * a < C * a := mul_lt_mul_of_pos_right hn ha
      _ = η / 2 := by rw [mul_comm C a]; exact div_mul_cancel₀ (η / 2) hC.ne'
  refine lt_of_le_of_lt (dist_triangle _ (∑' i : (Y n).Site, f ((Y n).pos i)) _) ?_
  linarith

/-- Translating both configurations preserves bounded displacement. -/
theorem displaced_translate {X Y : Config} {ε : ℝ} (h : X.Displaced Y ε) (t : E4) :
    (X.translate t).Displaced (Y.translate t) ε := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun i => ?_⟩
  change dist (X.pos i + t) (Y.pos (e i) + t) ≤ ε
  simpa [dist_add_right] using he i

/-- Bounded displacement preserves `HalfDensity`. -/
theorem halfDensity_of_displaced {X₀ X : Config} {ε : ℝ}
    (h0 : X₀.HalfDensity) (hdisp : X₀.Displaced X ε) (hε : 0 ≤ ε) :
    X.HalfDensity := by
  obtain ⟨e, he⟩ := hdisp
  have hvol_ball : ∀ r : ℝ, 0 ≤ r →
      volume.real (Metric.ball (0 : E4) r) = (Real.pi ^ 2 / 2) * r ^ 4 := fun r hr => by
    rw [Measure.real_def, EuclideanSpace.volume_ball, Fintype.card_fin]
    have hG3 : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
      rw [show (4 : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num, hG3,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
      ENNReal.toReal_ofReal (by positivity)]
    have hsqrt : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
      have := Real.sq_sqrt Real.pi_pos.le
      calc Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
        _ = Real.pi ^ 2 := by rw [this]
    rw [hsqrt]; ring
  have hlo : ∀ r : ℝ, ε < r → ((X₀.window (r - ε)).card : ℝ) ≤ ((X.window r).card : ℝ) := by
    intro r _
    exact_mod_cast Finset.card_le_card_of_injOn e (fun i hi => by
      rw [Finset.mem_coe, mem_window] at hi ⊢
      have hd := he i; rw [dist_eq_norm] at hd
      have htri := norm_add_le (X.pos (e i) - X₀.pos i) (X₀.pos i)
      simp only [sub_add_cancel] at htri
      rw [norm_sub_rev] at htri; linarith) e.injective.injOn
  have hhi : ∀ r : ℝ, 0 < r → ((X.window r).card : ℝ) ≤ ((X₀.window (r + ε)).card : ℝ) := by
    intro r _
    exact_mod_cast Finset.card_le_card_of_injOn e.symm (fun j hj => by
      rw [Finset.mem_coe, mem_window] at hj ⊢
      have hd := he (e.symm j); rw [Equiv.apply_symm_apply, dist_eq_norm] at hd
      have htri := norm_add_le (X₀.pos (e.symm j) - X.pos j) (X.pos j)
      simp only [sub_add_cancel] at htri; linarith) e.symm.injective.injOn
  have hratio_sub : Tendsto (fun r : ℝ => ((r - ε) / r) ^ 4) atTop (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ => 1 - ε / r) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at h1
    have h2 := h1.pow 4
    rw [one_pow] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [sub_div, div_self hr.ne']
  have hratio_add : Tendsto (fun r : ℝ => ((r + ε) / r) ^ 4) atTop (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ => 1 + ε / r) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h1
    have h2 := h1.pow 4
    rw [one_pow] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [add_div, div_self hr.ne']
  have hsub_lim : Tendsto (fun r : ℝ =>
      ((X₀.window (r - ε)).card : ℝ) / volume.real (Metric.ball (0 : E4) r)) atTop (𝓝 (1 / 2)) := by
    have h1 := h0.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -ε)))
    have hmul := h1.mul hratio_sub
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (ε + 1)] with r hr
    have hr0 : 0 < r := by linarith
    have hrε : 0 < r - ε := by linarith
    dsimp only [Function.comp_apply, id_eq]
    rw [show r + -ε = r - ε by ring, hvol_ball (r - ε) hrε.le, hvol_ball r hr0.le]
    have hpi : Real.pi ^ 2 / 2 ≠ 0 := by positivity
    field_simp [hr0.ne', hrε.ne', hpi]
  have hadd_lim : Tendsto (fun r : ℝ =>
      ((X₀.window (r + ε)).card : ℝ) / volume.real (Metric.ball (0 : E4) r)) atTop (𝓝 (1 / 2)) := by
    have h1 := h0.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := ε)))
    have hmul := h1.mul hratio_add
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := by linarith
    have hrε : 0 < r + ε := by linarith
    dsimp only [Function.comp_apply, id_eq]
    rw [hvol_ball (r + ε) hrε.le, hvol_ball r hr0.le]
    have hpi : Real.pi ^ 2 / 2 ≠ 0 := by positivity
    field_simp [hr0.ne', hrε.ne', hpi]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub_lim hadd_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop (ε + 1)] with r hr
    exact div_le_div_of_nonneg_right (hlo r (by linarith)) ENNReal.toReal_nonneg
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    exact div_le_div_of_nonneg_right (hhi r (by linarith)) ENNReal.toReal_nonneg

/-! ## 2. Uniqueness of vague limits, isometry action, and persistence of `UnitGap` -/

/-- A unit-gap configuration is necessarily nonempty. -/
theorem nonempty_of_unit_gap {Y : Config} (hg : Y.UnitGap) : Nonempty Y.Site := by
  by_contra hemp
  haveI : IsEmpty Y.Site := not_nonempty_iff.mp hemp
  let B : ContDiffBump (0 : E4) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : 𝓢(E4, ℂ) :=
    (B.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp B.contDiff)
  have hf_coe : (f : E4 → ℂ) = Complex.ofReal ∘ (B : E4 → ℝ) := rfl
  have hf_supp : HasCompactSupport f := by
    rw [HasCompactSupport, hf_coe]; exact B.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf_ball : tsupport f ⊆ Metric.ball (0 : E4) 1 := by
    intro x hx; rw [hf_coe] at hx
    have h1 := tsupport_comp_subset (g := (Complex.ofReal : ℝ → ℂ)) Complex.ofReal_zero (B : E4 → ℝ) hx
    rw [B.tsupport_eq] at h1
    have hnorm : ‖x‖ ≤ 1 / 2 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using h1
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hf0 : f 0 = 1 := by
    change ((B 0 : ℝ) : ℂ) = 1
    rw [B.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [B]; norm_num))]; simp
  have h1 := hg f hf_supp hf_ball
  have h0 : HasSum (fun i : Y.Site => (𝓕 f) (Y.pos i)) 0 := by
    convert hasSum_zero (α := ℂ) (β := Y.Site)
  have heq := h1.unique h0
  rw [hf0, mul_one] at heq; norm_num at heq

/-- Two vague limits of the same sequence of configurations have the same sites and multiplicities. -/
theorem vague_unique_equiv {Z : ℕ → Config} {Y₁ Y₂ : Config}
    (h1 : Config.Vague Z Y₁) (h2 : Config.Vague Z Y₂) :
    ∃ e : Y₁.Site ≃ Y₂.Site, ∀ i, Y₁.pos i = Y₂.pos (e i) := by
  have hmult : ∀ x : E4, ({i : Y₁.Site | Y₁.pos i = x}).ncard = ({j : Y₂.Site | Y₂.pos j = x}).ncard := by
    intro x
    let S₁ := (Y₁.window (‖x‖ + 1)).filter (fun i => Y₁.pos i ≠ x)
    let S₂ := (Y₂.window (‖x‖ + 1)).filter (fun j => Y₂.pos j ≠ x)
    -- Find `r ∈ (0, 1)` isolating `x` from all points in `S₁ ∪ S₂`
    have hr_ex : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
        (∀ i ∈ S₁, r ≤ ‖Y₁.pos i - x‖) ∧ (∀ j ∈ S₂, r ≤ ‖Y₂.pos j - x‖) := by
      let D : Finset ℝ := ({1} : Finset ℝ) ∪ (S₁.image fun i => ‖Y₁.pos i - x‖) ∪
        (S₂.image fun j => ‖Y₂.pos j - x‖)
      have hD_ne : D.Nonempty := ⟨1, by simp [D]⟩
      refine ⟨D.min' hD_ne, ?_, ?_, ?_, ?_⟩
      · rw [Finset.lt_min'_iff]
        intro d hd
        simp only [D, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hd
        rcases hd with (rfl | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩
        · exact zero_lt_one
        · exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hi).2)
        · exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hj).2)
      · exact Finset.min'_le D 1 (by simp [D])
      · intro i hi
        refine Finset.min'_le D _ ?_
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
      · intro j hj
        refine Finset.min'_le D _ ?_
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    obtain ⟨r, hr_pos, hr_le1, hS1, hS2⟩ := hr_ex
    let f : E4 → ℝ := fun y => max 0 (1 - ‖y - x‖ / r)
    have hf_cont : Continuous f :=
      continuous_const.max (continuous_const.sub ((continuous_norm.comp (continuous_id.sub continuous_const)).div_const r))
    have hf_supp : HasCompactSupport f := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (‖x‖ + 1)) fun y hy => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hy; push Not at hy
      have hge : r ≤ ‖y - x‖ := by
        have := norm_add_le (y - x) x; simp only [sub_add_cancel] at this; linarith
      have : 1 ≤ ‖y - x‖ / r := (one_le_div hr_pos).mpr hge
      exact max_eq_left (by linarith)
    have heval : ∀ (W : Config) (hW : ∀ i ∈ (W.window (‖x‖ + 1)).filter (fun i => W.pos i ≠ x),
        r ≤ ‖W.pos i - x‖),
        (∑' i : W.Site, f (W.pos i)) = (({i : W.Site | W.pos i = x}).ncard : ℝ) := by
      intro W hW
      have hsub_fin : {i : W.Site | W.pos i = x}.Finite :=
        (W.finite (‖x‖ + 1)).subset fun i hi => by change ‖W.pos i‖ < ‖x‖ + 1; rw [hi]; linarith
      rw [tsum_eq_sum (s := hsub_fin.toFinset)]
      · have hsum1 : ∑ i ∈ hsub_fin.toFinset, f (W.pos i) = ∑ _i ∈ hsub_fin.toFinset, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi => by
            have hix : W.pos i = x := (Set.Finite.mem_toFinset hsub_fin).mp hi
            simp [f, hix]
        rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hsub_fin]
      · intro i hi
        have hne : W.pos i ≠ x := fun h => hi ((Set.Finite.mem_toFinset hsub_fin).mpr h)
        by_cases hwin : i ∈ W.window (‖x‖ + 1)
        · have hge := hW i (Finset.mem_filter.mpr ⟨hwin, hne⟩)
          have : 1 ≤ ‖W.pos i - x‖ / r := (one_le_div hr_pos).mpr hge
          exact max_eq_left (by linarith)
        · have hge1 : ‖x‖ + 1 ≤ ‖W.pos i‖ := le_of_not_gt fun h => hwin (mem_window.mpr h)
          have hge : r ≤ ‖W.pos i - x‖ := by
            have := norm_add_le (W.pos i - x) x; simp only [sub_add_cancel] at this; linarith
          have : 1 ≤ ‖W.pos i - x‖ / r := (one_le_div hr_pos).mpr hge
          exact max_eq_left (by linarith)
    have hlim_eq : (∑' i : Y₁.Site, f (Y₁.pos i)) = ∑' j : Y₂.Site, f (Y₂.pos j) :=
      tendsto_nhds_unique (h1 f hf_cont hf_supp) (h2 f hf_cont hf_supp)
    rw [heval Y₁ hS1, heval Y₂ hS2] at hlim_eq
    exact_mod_cast hlim_eq
  -- Build fiberwise bijections and glue along `Equiv.sigmaFiberEquiv`!
  have hfib : ∀ x : E4, Nonempty ({i : Y₁.Site // Y₁.pos i = x} ≃ {j : Y₂.Site // Y₂.pos j = x}) := by
    intro x
    have hf1 : {i : Y₁.Site | Y₁.pos i = x}.Finite :=
      (Y₁.finite (‖x‖ + 1)).subset fun i hi => by change ‖Y₁.pos i‖ < ‖x‖ + 1; rw [hi]; linarith
    have hf2 : {j : Y₂.Site | Y₂.pos j = x}.Finite :=
      (Y₂.finite (‖x‖ + 1)).subset fun j hj => by change ‖Y₂.pos j‖ < ‖x‖ + 1; rw [hj]; linarith
    letI : Fintype {i : Y₁.Site // Y₁.pos i = x} := hf1.fintype
    letI : Fintype {j : Y₂.Site // Y₂.pos j = x} := hf2.fintype
    have hc1 : Fintype.card {i : Y₁.Site // Y₁.pos i = x} = ({i : Y₁.Site | Y₁.pos i = x}).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hf1]
      exact (Set.Finite.card_toFinset hf1).symm
    have hc2 : Fintype.card {j : Y₂.Site // Y₂.pos j = x} = ({j : Y₂.Site | Y₂.pos j = x}).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hf2]
      exact (Set.Finite.card_toFinset hf2).symm
    exact ⟨Fintype.equivOfCardEq (by rw [hc1, hc2, hmult x])⟩
  let eFib : ∀ x : E4, {i : Y₁.Site // Y₁.pos i = x} ≃ {j : Y₂.Site // Y₂.pos j = x} :=
    fun x => Classical.choice (hfib x)
  let e : Y₁.Site ≃ Y₂.Site :=
    (Equiv.sigmaFiberEquiv Y₁.pos).symm.trans
      ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv Y₂.pos))
  refine ⟨e, fun i => ?_⟩
  change Y₁.pos i = Y₂.pos (eFib (Y₁.pos i) ⟨i, rfl⟩).1
  exact (eFib (Y₁.pos i) ⟨i, rfl⟩).2.symm

/-- Pushforward of a `Config` by a linear isometry equivalence `O : E4 ≃ₗᵢ[ℝ] E4`. -/
def mapIsom (X : Config) (O : E4 ≃ₗᵢ[ℝ] E4) : Config where
  Site := X.Site
  pos i := O (X.pos i)
  finite r := by
    convert X.finite r using 1
    ext i; simp [O.norm_map]

theorem mapIsom_rigid_iff (X : Config) (O : E4 ≃ₗᵢ[ℝ] E4) :
    (mapIsom X O).Rigid ↔ X.Rigid := by
  constructor
  · rintro ⟨g, e, he⟩
    refine ⟨g.trans O.symm.toIsometryEquiv, e, fun i => ?_⟩
    have h := congrArg O.symm (he i)
    change O.symm (O (X.pos i)) = O.symm (g (e i : E4)) at h
    rw [O.symm_apply_apply] at h; exact h
  · rintro ⟨g, e, he⟩
    refine ⟨g.trans O.toIsometryEquiv, e, fun i => ?_⟩
    exact congrArg O (he i)

theorem mapIsom_translationBounded (X : Config) (O : E4 ≃ₗᵢ[ℝ] E4) (hb : X.TranslationBounded) :
    (mapIsom X O).TranslationBounded := by
  obtain ⟨N, hN⟩ := hb
  refine ⟨N, fun t => ?_⟩
  let A : Finset X.Site := ((mapIsom X O).translate t).window 1
  let B : Finset X.Site := (X.translate (O.symm t)).window 1
  have hAB : A = B := by
    ext i
    have hA : i ∈ A ↔ ‖O (X.pos i) + t‖ < 1 := Set.Finite.mem_toFinset _
    have hB : i ∈ B ↔ ‖X.pos i + O.symm t‖ < 1 := Set.Finite.mem_toFinset _
    rw [hA, hB, ← O.norm_map (X.pos i + O.symm t), map_add, O.apply_symm_apply]
  change A.card ≤ N
  rw [hAB]; exact hN (O.symm t)

theorem mapIsom_unitGap (X : Config) (O : E4 ≃ₗᵢ[ℝ] E4) (hg : X.UnitGap) :
    (mapIsom X O).UnitGap := by
  intro f hf_supp hf_ball
  let f' : 𝓢(E4, ℂ) := Poisson2D.schwartzCompIsom4 O f
  have hf'_supp : HasCompactSupport f' := hf_supp.comp_homeomorph O.toHomeomorph
  have hf'_ball : tsupport f' ⊆ Metric.ball (0 : E4) 1 := by
    intro x hx
    have h1 : O x ∈ tsupport f := by
      have hpre := tsupport_comp_eq_preimage (f : E4 → ℂ) O.toHomeomorph
      have heq : (f' : E4 → ℂ) = (f : E4 → ℂ) ∘ O.toHomeomorph := rfl
      rw [heq, hpre] at hx; exact hx
    have h2 := hf_ball h1
    simpa [Metric.mem_ball, dist_zero_right, O.norm_map] using h2
  have hsum := hg f' hf'_supp hf'_ball
  have hf'0 : f' 0 = f 0 := by change f (O 0) = f 0; rw [map_zero]
  rw [hf'0] at hsum
  refine hsum.congr_fun fun i => ?_
  have hF := Poisson2D.fourier_schwartzCompIsom4 O f (O (X.pos i))
  rw [O.symm_apply_apply] at hF
  exact hF.symm

private lemma tendsto_sum_fin4 {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [ContinuousAdd α]
    {f : Fin 4 → ℕ → α} {a : Fin 4 → α} (hf : ∀ i, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k => ∑ i : Fin 4, f i k) atTop (𝓝 (∑ i : Fin 4, a i)) := by
  simp_rw [Fin.sum_univ_four]
  exact (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)

/-- Compactness of `O(4)`: every sequence of linear isometries of `E4` has a convergent subsequence. -/
theorem orthogonal_subseq_compact (O : ℕ → (E4 ≃ₗᵢ[ℝ] E4)) :
    ∃ (φ : ℕ → ℕ) (O_lim : E4 ≃ₗᵢ[ℝ] E4), StrictMono φ ∧
      ∀ x : E4, Tendsto (fun k => O (φ k) x) atTop (𝓝 (O_lim x)) := by
  let std : Fin 4 → E4 := fun i => WithLp.toLp 2 (fun j => if j = i then (1 : ℝ) else 0)
  let seq : ℕ → (Fin 4 → E4) := fun k i => O k (std i)
  have hmem : ∀ k, seq k ∈ Set.pi Set.univ (fun _ : Fin 4 => Metric.closedBall (0 : E4) 1) := by
    intro k i _
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [seq]; rw [LinearIsometryEquiv.norm_map]
    have hsq : ‖std i‖ ^ 2 = 1 := by
      simp [std, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    nlinarith [hsq, norm_nonneg (std i)]
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin 4 => Metric.closedBall (0 : E4) 1)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨v, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hmem
  have hv_tend : ∀ i : Fin 4, Tendsto (fun k => O (φ k) (std i)) atTop (𝓝 (v i)) := fun i =>
    (continuous_apply i).continuousAt.tendsto.comp hφ_tend
  have hlin : ∀ x : E4, x = ∑ i : Fin 4, x i • std i := fun x => by
    ext j; simp [std, Finset.sum_apply]
  let f : E4 →ₗ[ℝ] E4 :=
    { toFun := fun x => ∑ i : Fin 4, x i • v i
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.smul_sum, mul_smul] }
  have hf_tend : ∀ x : E4, Tendsto (fun k => O (φ k) x) atTop (𝓝 (f x)) := fun x => by
    have hrew : ∀ k, O (φ k) x = ∑ i : Fin 4, x i • O (φ k) (std i) := fun k => by
      conv_lhs => rw [hlin x]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
    simp_rw [hrew]
    exact tendsto_sum_fin4 fun i => (hv_tend i).const_smul (x i)
  have hf_norm : ∀ x : E4, ‖f x‖ = ‖x‖ := fun x => by
    have h1 : Tendsto (fun k => ‖O (φ k) x‖) atTop (𝓝 ‖f x‖) :=
      (continuous_norm.tendsto (f x)).comp (hf_tend x)
    have h2 : (fun k => ‖O (φ k) x‖) = fun _ => ‖x‖ := funext fun k => (O (φ k)).norm_map x
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  let L : E4 →ₗᵢ[ℝ] E4 := ⟨f, hf_norm⟩
  have hsurj : Function.Surjective L := by
    have hinj : Function.Injective L.toLinearMap := L.injective
    exact LinearMap.injective_iff_surjective.mp hinj
  let O_lim : E4 ≃ₗᵢ[ℝ] E4 := LinearIsometryEquiv.ofSurjective L hsurj
  exact ⟨φ, O_lim, hφ_mono, hf_tend⟩

/-- Pointwise convergence `O k → O_lim` of linear isometries preserves vague convergence under `mapIsom`. -/
theorem vague_mapIsom_tendsto {Z : ℕ → Config} {Y : Config}
    {O : ℕ → (E4 ≃ₗᵢ[ℝ] E4)} {O_lim : E4 ≃ₗᵢ[ℝ] E4}
    (hV : Config.Vague Z Y)
    (hO : ∀ x : E4, Tendsto (fun k => O k x) atTop (𝓝 (O_lim x))) :
    Config.Vague (fun k => mapIsom (Z k) (O k).symm) (mapIsom Y O_lim.symm) := by
  -- First note `(O k).symm x → O_lim.symm x` pointwise because `‖O_k⁻¹ x - O_lim⁻¹ x‖ = ‖x - O_k (O_lim⁻¹ x)‖ → 0`!
  have hO_symm : ∀ x : E4, Tendsto (fun k => (O k).symm x) atTop (𝓝 (O_lim.symm x)) := fun x => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h := Metric.tendsto_nhds.mp (hO (O_lim.symm x)) ε hε
    filter_upwards [h] with k hk
    rw [dist_eq_norm, ← (O k).norm_map ((O k).symm x - O_lim.symm x), map_sub,
      (O k).apply_symm_apply, norm_sub_rev]
    simpa [dist_eq_norm, O_lim.apply_symm_apply] using hk
  -- Operator norm bound `‖(O k).symm x - O_lim.symm x‖ ≤ M_k * ‖x‖` with `M_k → 0`!
  let std : Fin 4 → E4 := fun i => WithLp.toLp 2 (fun j => if j = i then (1 : ℝ) else 0)
  let M : ℕ → ℝ := fun k => ∑ i : Fin 4, ‖(O k).symm (std i) - O_lim.symm (std i)‖
  have hM_tend : Tendsto M atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _i : Fin 4, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_sum_fin4 fun i => ?_
    have h : Tendsto (fun k => ‖(O k).symm (std i) - O_lim.symm (std i)‖) atTop
        (𝓝 ‖O_lim.symm (std i) - O_lim.symm (std i)‖) :=
      ((hO_symm (std i)).sub tendsto_const_nhds).norm
    simpa only [sub_self, norm_zero] using h
  have hM_bound : ∀ k (x : E4), ‖(O k).symm x - O_lim.symm x‖ ≤ M k * ‖x‖ := fun k x => by
    have hlin : x = ∑ i : Fin 4, x i • std i := by ext j; simp [std, Finset.sum_apply]
    have hsub : (O k).symm x - O_lim.symm x = ∑ i : Fin 4, x i • ((O k).symm (std i) - O_lim.symm (std i)) := by
      conv_lhs => rw [hlin]
      rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_sub]
    rw [hsub]
    calc ‖∑ i : Fin 4, x i • ((O k).symm (std i) - O_lim.symm (std i))‖
        ≤ ∑ i : Fin 4, ‖x i • ((O k).symm (std i) - O_lim.symm (std i))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 4, ‖x‖ * ‖(O k).symm (std i) - O_lim.symm (std i)‖ :=
          Finset.sum_le_sum fun i _ => by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) (norm_nonneg _)
      _ = M k * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]
  -- Apply vague convergence directly on each compactly supported `f : E4 → ℝ`!
  intro f hf hfc
  obtain ⟨r, hr⟩ := hfc.isCompact.isBounded.subset_ball (0 : E4)
  have hr_pos : 0 < max 1 r := lt_of_lt_of_le zero_lt_one (le_max_left 1 r)
  set R : ℝ := max 1 r
  have hz : ∀ x : E4, R ≤ ‖x‖ → f x = 0 := fun x hx => by
    apply image_eq_zero_of_notMem_tsupport; intro hxs
    have hlt := Metric.mem_ball.mp (hr hxs); rw [dist_zero_right] at hlt
    linarith [le_max_right (1 : ℝ) r]
  have hV_lim : Config.Vague (fun k => mapIsom (Z k) O_lim.symm) (mapIsom Y O_lim.symm) := by
    intro g hg hgc
    exact hV (g ∘ O_lim.symm) (hg.comp O_lim.symm.continuous) (hgc.comp_homeomorph O_lim.symm.toHomeomorph)
  obtain ⟨C, hC, hcount⟩ := vague_window_bound hV_lim R
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have hhalf : 0 < η / 2 := half_pos hη
  let a : ℝ := (η / 2) / C
  have ha : 0 < a := div_pos hhalf hC
  obtain ⟨δ, hδ, hu⟩ :=
    Metric.uniformContinuous_iff.mp (hfc.uniformContinuous_of_continuous hf) a ha
  have hM_small : ∀ᶠ k in atTop, M k * R < δ := by
    have h := hM_tend.mul_const R; rw [zero_mul] at h
    exact h.eventually_lt tendsto_const_nhds hδ
  have htest := Metric.tendsto_nhds.mp (hV_lim f hf hfc) (η / 2) hhalf
  filter_upwards [hcount, hM_small, htest] with k hk hMk hfk
  have hsum_eq1 : (∑' i : (Z k).Site, f ((O k).symm ((Z k).pos i))) =
      ∑ i ∈ (mapIsom (Z k) O_lim.symm).window R, f ((O k).symm ((Z k).pos i)) := by
    refine tsum_eq_sum fun i hi => hz _ ?_
    rw [(O k).symm.norm_map]
    have h1 : R ≤ ‖O_lim.symm ((Z k).pos i)‖ := le_of_not_gt fun h => hi (mem_window.mpr h)
    rwa [O_lim.symm.norm_map] at h1
  have hsum_eq2 : (∑' i : (Z k).Site, f (O_lim.symm ((Z k).pos i))) =
      ∑ i ∈ (mapIsom (Z k) O_lim.symm).window R, f (O_lim.symm ((Z k).pos i)) := by
    refine tsum_eq_sum fun i hi => hz _ (le_of_not_gt fun h => hi (mem_window.mpr h))
  have herr : dist (∑' i : (Z k).Site, f ((O k).symm ((Z k).pos i)))
      (∑' i : (Z k).Site, f (O_lim.symm ((Z k).pos i))) ≤
      (((mapIsom (Z k) O_lim.symm).window R).card : ℝ) * a := by
    rw [hsum_eq1, hsum_eq2]
    calc dist (∑ i ∈ (mapIsom (Z k) O_lim.symm).window R, f ((O k).symm ((Z k).pos i)))
            (∑ i ∈ (mapIsom (Z k) O_lim.symm).window R, f (O_lim.symm ((Z k).pos i)))
        ≤ ∑ _i ∈ (mapIsom (Z k) O_lim.symm).window R, a := by
          refine dist_sum_sum_le_of_le _ fun i hi => (hu ?_).le
          rw [dist_eq_norm]
          have hnorm : ‖(Z k).pos i‖ < R := by
            have := mem_window.mp hi; simpa [mapIsom, O_lim.symm.norm_map] using this
          have hMnn : 0 ≤ M k := Finset.sum_nonneg fun _ _ => norm_nonneg _
          exact lt_of_le_of_lt (hM_bound k ((Z k).pos i))
            (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnorm.le hMnn) hMk)
      _ = (((mapIsom (Z k) O_lim.symm).window R).card : ℝ) * a := by rw [Finset.sum_const, nsmul_eq_mul]
  have hprod : (((mapIsom (Z k) O_lim.symm).window R).card : ℝ) * a < η / 2 := by
    calc (((mapIsom (Z k) O_lim.symm).window R).card : ℝ) * a < C * a := mul_lt_mul_of_pos_right hk ha
      _ = η / 2 := by rw [mul_comm C a]; exact div_mul_cancel₀ (η / 2) hC.ne'
  have htri := dist_triangle (∑' i : (mapIsom (Z k) (O k).symm).Site, f ((mapIsom (Z k) (O k).symm).pos i))
    (∑' i : (mapIsom (Z k) O_lim.symm).Site, f ((mapIsom (Z k) O_lim.symm).pos i))
    (∑' i : (mapIsom Y O_lim.symm).Site, f ((mapIsom Y O_lim.symm).pos i))
  have herr' : dist (∑' i : (mapIsom (Z k) (O k).symm).Site, f ((mapIsom (Z k) (O k).symm).pos i))
      (∑' i : (mapIsom (Z k) O_lim.symm).Site, f ((mapIsom (Z k) O_lim.symm).pos i)) < η / 2 :=
    herr.trans_lt hprod
  linarith [htri, herr', hfk]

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
      exact mem_window.mp hi
    set r := (M.max' hM_ne + 1) / 2 with hr_def
    have hr_pos : 0 < r := by
      obtain ⟨i, hi⟩ := hemp
      have h0 : 0 ≤ M.max' hM_ne :=
        le_trans (norm_nonneg _) (Finset.le_max' M _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
      rw [hr_def]; linarith
    have hsub : Yt.window 1 ⊆ Yt.window r := fun i hi => by
      rw [mem_window]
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
    have h2 := Poisson2D.summable_int2_prod_rpow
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
            if R ≤ ‖intVec4 z‖ then ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) else 0) := by
    intro W hWN
    let cell : W.Site → (Fin 4 → ℤ) := fun i j => ⌊2 * (W.pos i) j⌋
    have hcell_dist : ∀ i : W.Site, ‖(2 : ℝ) • W.pos i - intVec4 (cell i)‖ ≤ 2 := fun i => by
      have hsq : ‖(2 : ℝ) • W.pos i - intVec4 (cell i)‖ ^ 2 ≤ 4 := by
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, intVec4, Real.norm_eq_abs, sq_abs]
        have hc : ∀ j : Fin 4, (2 * (W.pos i) j - (cell i j : ℝ)) ^ 2 ≤ 1 := fun j => by
          have h1 : (cell i j : ℝ) ≤ 2 * (W.pos i) j := Int.floor_le _
          have h2 : 2 * (W.pos i) j < (cell i j : ℝ) + 1 := Int.lt_floor_add_one _
          nlinarith
        linarith [hc 0, hc 1, hc 2, hc 3]
      nlinarith [hsq, norm_nonneg ((2 : ℝ) • W.pos i - intVec4 (cell i))]
    have hcell_card : ∀ z : Fin 4 → ℤ,
        ({i : W.Site | cell i = z}).Finite ∧ ({i : W.Site | cell i = z}).ncard ≤ N := by
      intro z
      let c : E4 := WithLp.toLp 2 (fun j : Fin 4 => ((z j : ℝ) + 1 / 2) / 2)
      let Wc : Finset W.Site := (W.translate (-c)).window 1
      have hsub : {i : W.Site | cell i = z} ⊆ (Wc : Set W.Site) := by
        intro i hi; rw [Finset.mem_coe]; exact mem_window.mpr (by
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
      have htri : ‖intVec4 z‖ ≤ 2 * ‖W.pos i.1‖ + 2 := by
        have h1 := norm_sub_le ((2 : ℝ) • W.pos i.1) ((2 : ℝ) • W.pos i.1 - intVec4 z)
        simp only [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
        have h2 := hcell_dist i.1; rw [i.2] at h2; linarith
      have hmul : 1 + ‖intVec4 z‖ ≤ 6 * (1 + ‖W.pos i.1‖) := by linarith [norm_nonneg (W.pos i.1)]
      have hj : ∀ j : Fin 4, |(z j : ℝ)| ≤ ‖intVec4 z‖ := fun j => by
        have := PiLp.norm_apply_le (intVec4 z) j; simpa [intVec4, Real.norm_eq_abs] using this
      have hprod : ∏ j : Fin 4, (1 + |(z j : ℝ)|) ≤ (1 + ‖intVec4 z‖) ^ 4 := by
        rw [Fin.prod_univ_four]
        have ha : (1 + |(z 0 : ℝ)|) * (1 + |(z 1 : ℝ)|) ≤ (1 + ‖intVec4 z‖) ^ 2 := by
          nlinarith [hj 0, hj 1, abs_nonneg (z 0 : ℝ), abs_nonneg (z 1 : ℝ), norm_nonneg (intVec4 z)]
        have hb : (1 + |(z 2 : ℝ)|) * (1 + |(z 3 : ℝ)|) ≤ (1 + ‖intVec4 z‖) ^ 2 := by
          nlinarith [hj 2, hj 3, abs_nonneg (z 2 : ℝ), abs_nonneg (z 3 : ℝ), norm_nonneg (intVec4 z)]
        nlinarith [ha, hb, show (0 : ℝ) ≤ (1 + |(z 0 : ℝ)|) * (1 + |(z 1 : ℝ)|) by positivity,
          show (0 : ℝ) ≤ (1 + |(z 2 : ℝ)|) * (1 + |(z 3 : ℝ)|) by positivity]
      have hpow : (∏ j : Fin 4, (1 + |(z j : ℝ)|)) ^ 2 ≤ (6 * (1 + ‖W.pos i.1‖)) ^ 8 := by
        calc (∏ j : Fin 4, (1 + |(z j : ℝ)|)) ^ 2
            ≤ ((1 + ‖intVec4 z‖) ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) hprod 2
          _ = (1 + ‖intVec4 z‖) ^ 8 := by ring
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
      letI : Fintype {i : W.Site // cell i = z} := (hcell_card z).1.fintype
      rw [tsum_fintype]
      calc ∑ i : {i : W.Site // cell i = z}, ‖(𝓕 f) (W.pos i.1)‖
          ≤ ∑ _i : {i : W.Site // cell i = z}, (B * 6 ^ 8 * ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ)) :=
            Finset.sum_le_sum fun i _ => hterm_le z i
        _ = (Fintype.card {i : W.Site // cell i = z} : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (N : ℝ) * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le z _) (by positivity)
    have hW_sum : Summable fun i : W.Site => ‖(𝓕 f) (W.pos i)‖ := by
      rw [← es.summable_iff]
      refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun z => ?_, hfib_sum⟩
      letI : Fintype {i : W.Site // cell i = z} := (hcell_card z).1.fintype
      exact (hasSum_fintype _).summable
    refine ⟨hW_sum, fun R hR => ?_⟩
    have htail_sum : Summable fun i : W.Site => if R ≤ ‖W.pos i‖ then ‖(𝓕 f) (W.pos i)‖ else 0 :=
      Summable.of_nonneg_of_le (fun i => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
        (fun i => by split_ifs <;> [exact le_rfl; exact norm_nonneg _]) hW_sum
    have hdom_sum : Summable fun z : Fin 4 → ℤ =>
        if R ≤ ‖intVec4 z‖ then ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) else 0 :=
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
      letI : Fintype {i : W.Site // cell i = z} := (hcell_card z).1.fintype
      exact (hasSum_fintype _).summable)]
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun z => ?_)
      (Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
        (fun z => Summable.tsum_le_tsum (fun i => by split_ifs <;> [exact le_rfl; exact norm_nonneg _])
          (by haveI : Fintype {i : W.Site // cell i = z} := (hcell_card z).1.fintype; exact (hasSum_fintype _).summable)
          (by haveI : Fintype {i : W.Site // cell i = z} := (hcell_card z).1.fintype; exact (hasSum_fintype _).summable))
        hfib_sum)
      ((hdom_sum.mul_left (B * 6 ^ 8)).mul_left (N : ℝ))
    haveI : Fintype {i : W.Site // cell i = z} := (hcell_card z).1.fintype
    rw [tsum_fintype]
    by_cases hzR : R ≤ ‖intVec4 z‖
    · rw [if_pos hzR]
      calc ∑ i : {i : W.Site // cell i = z}, (if R ≤ ‖W.pos i.1‖ then ‖(𝓕 f) (W.pos i.1)‖ else 0)
          ≤ ∑ _i : {i : W.Site // cell i = z}, (B * 6 ^ 8 * ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ)) :=
            Finset.sum_le_sum fun i _ => by split_ifs; exact hterm_le z i; positivity
        _ = (Fintype.card {i : W.Site // cell i = z} : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (B * 6 ^ 8 * ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le z _) (by positivity)
    · rw [if_neg hzR, mul_zero, mul_zero]
      push Not at hzR
      refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
      rw [if_neg]
      intro hge
      have htri : 2 * ‖W.pos i.1‖ ≤ ‖intVec4 z‖ + 2 := by
        have h1 := norm_add_le ((2 : ℝ) • W.pos i.1 - intVec4 z) (intVec4 z)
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
        if R ≤ ‖intVec4 z‖ then ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) else 0) < ε / 3 := by
    have h0 : Tendsto (fun n : ℕ => ∑' z : Fin 4 → ℤ,
        if (n : ℝ) ≤ ‖intVec4 z‖ then ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) else 0)
        atTop (𝓝 0) := by
      have h := tendsto_tsum_of_dominated_convergence hsum_z4
        (f := fun (n : ℕ) (z : Fin 4 → ℤ) => if (n : ℝ) ≤ ‖intVec4 z‖ then ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) else 0)
        (g := fun _ => (0 : ℝ))
        (fun z => tendsto_const_nhds.congr' (by
          filter_upwards [eventually_gt_atTop (Nat.ceil ‖intVec4 z‖ + 1)] with n hn
          rw [if_neg]; push Not
          have : ‖intVec4 z‖ ≤ (Nat.ceil ‖intVec4 z‖ : ℝ) := Nat.le_ceil _
          have : ((Nat.ceil ‖intVec4 z‖ + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hn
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
        tsum_eq_sum fun i hi => hg _ (le_of_not_gt fun h => hi (mem_window.mpr h))
      have hfin_r : ∀ (g : E4 → ℝ), (∀ x, R + 1 ≤ ‖x‖ → g x = 0) →
          (∑' i : W.Site, g (W.pos i)) = ∑ i ∈ W.window (R + 1), g (W.pos i) := fun g hg =>
        tsum_eq_sum fun i hi => hg _ (le_of_not_gt fun h => hi (mem_window.mpr h))
      have hχ0 : ∀ x, R + 1 ≤ ‖x‖ → χ x = 0 := fun x hx =>
        max_eq_left ((min_le_right _ _).trans (by linarith))
      have hts_c : (∑' i : W.Site, ((χ (W.pos i) : ℝ) : ℂ) * (𝓕 f) (W.pos i)) =
          ∑ i ∈ W.window (R + 1), ((χ (W.pos i) : ℝ) : ℂ) * (𝓕 f) (W.pos i) :=
        tsum_eq_sum fun i hi => by simp [hχ0 _ (le_of_not_gt fun h => hi (mem_window.mpr h))]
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
          · rw [if_pos hi]
            have hfac : (𝓕 f) (W.pos i) - ((χ (W.pos i) : ℝ) : ℂ) * (𝓕 f) (W.pos i) =
                (((1 - χ (W.pos i) : ℝ) : ℂ)) * (𝓕 f) (W.pos i) := by push_cast; ring
            rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bd _)
          · rw [if_neg hi]; push Not at hi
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

end RotationsPlanar.VagueCompact
