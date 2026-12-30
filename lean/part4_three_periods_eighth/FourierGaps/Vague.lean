-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Definitions
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Filter
open scoped Topology

/-- A continuous radial cutoff bounds the number of sites in a fixed window. -/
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
  have hgn (x : E4) : 0 ≤ g x :=
    le_max_left 0 (min 1 (r + 1 - ‖x‖))
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (r + 1)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact hg0 x (lt_of_not_ge hx).le
  have hcard (W : Config) :
      ((W.window r).card : ℝ) ≤ ∑' i : W.Site, g (W.pos i) := by
    have hsub : W.window r ⊆ W.window (r + 1) := by
      intro i hi
      exact Config.mem_window.mpr
        (lt_add_of_lt_of_nonneg (Config.mem_window.mp hi) zero_le_one)
    calc
      ((W.window r).card : ℝ) = ∑ _i ∈ W.window r, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ i ∈ W.window r, g (W.pos i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact (hg1 (W.pos i) (Config.mem_window.mp hi)).symm
      _ ≤ ∑ i ∈ W.window (r + 1), g (W.pos i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro i _ _
        exact hgn (W.pos i)
      _ = ∑' i : W.Site, g (W.pos i) := by
        symm
        refine tsum_eq_sum ?_
        intro i hi
        exact hg0 (W.pos i) (le_of_not_gt fun hi' => hi (Config.mem_window.mpr hi'))
  let L : ℝ := ∑' i : Z.Site, g (Z.pos i)
  have hL : L < |L| + 1 :=
    lt_add_of_le_of_pos (le_abs_self L) zero_lt_one
  have hbound : ∀ᶠ n in atTop, (∑' i : (Y n).Site, g ((Y n).pos i)) < |L| + 1 :=
    (h g hg hgc).eventually_lt tendsto_const_nhds hL
  refine ⟨|L| + 1, add_pos_of_nonneg_of_pos (abs_nonneg L) zero_lt_one, ?_⟩
  filter_upwards [hbound] with n hn
  exact (hcard (Y n)).trans_lt hn

/-- Reindex the displaced sum and estimate both sums on the same finite window. -/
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
    rw [Equiv.apply_symm_apply] at hj
    exact hj
  have hout (j : W.Site) (hj : j ∉ W.window (r + 1)) :
      f (p j) = 0 ∧ f (W.pos j) = 0 := by
    have hw : r + 1 ≤ ‖W.pos j‖ :=
      le_of_not_gt fun hj' => hj (Config.mem_window.mpr hj')
    have ht := dist_triangle (W.pos j) (p j) (0 : E4)
    rw [dist_comm (W.pos j) (p j)] at ht
    simp only [dist_zero_right] at ht
    constructor
    · apply hr (p j)
      linarith only [hw, ht, hd j, hε]
    · apply hr (W.pos j)
      linarith only [hw]
  have hV : (∑' i : V.Site, f (V.pos i)) =
      ∑ j ∈ W.window (r + 1), f (p j) := by
    calc
      (∑' i : V.Site, f (V.pos i)) = ∑' j : W.Site, f (p j) :=
        (e.symm.tsum_eq (fun i : V.Site => f (V.pos i))).symm
      _ = ∑ j ∈ W.window (r + 1), f (p j) := by
        refine tsum_eq_sum ?_
        intro j hj
        exact (hout j hj).1
  have hW : (∑' j : W.Site, f (W.pos j)) =
      ∑ j ∈ W.window (r + 1), f (W.pos j) := by
    refine tsum_eq_sum ?_
    intro j hj
    exact (hout j hj).2
  rw [hV, hW]
  calc
    dist (∑ j ∈ W.window (r + 1), f (p j))
        (∑ j ∈ W.window (r + 1), f (W.pos j)) ≤
        ∑ _j ∈ W.window (r + 1), a := by
      refine dist_sum_sum_le_of_le (W.window (r + 1)) ?_
      intro j _
      exact hu (p j) (W.pos j) (hd j)
    _ = ((W.window (r + 1)).card : ℝ) * a := by
      rw [Finset.sum_const, nsmul_eq_mul]

theorem Config.Vague.displaced {X Y : ℕ → Config} {Z : Config} {ε : ℕ → ℝ}
    (h : Config.Vague Y Z)
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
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
  refine Metric.tendsto_nhds.mpr ?_
  intro η hη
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
    calc
      (((Y n).window (r + 1)).card : ℝ) * a < C * a :=
        mul_lt_mul_of_pos_right hn ha
      _ = η / 2 := by
        rw [mul_comm C a]
        exact div_mul_cancel₀ (η / 2) hC.ne'
  refine lt_of_le_of_lt
    (dist_triangle _ (∑' i : (Y n).Site, f ((Y n).pos i)) _) ?_
  calc
    _ < η / 2 + η / 2 := add_lt_add (herr.trans_lt hprod) hfn
    _ = η := add_halves η

end FourierGaps
