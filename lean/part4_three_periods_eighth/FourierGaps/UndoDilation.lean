-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Vague

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Filter
open scoped Topology

/-- Compare two tests that vanish outside the same open window. -/
private theorem window_test_sum_dist_le (W : Config) (f g : E4 → ℝ)
    (r a : ℝ)
    (hf : ∀ x : E4, r ≤ ‖x‖ → f x = 0)
    (hg : ∀ x : E4, r ≤ ‖x‖ → g x = 0)
    (hfg : ∀ x : E4, ‖x‖ < r → dist (f x) (g x) ≤ a) :
    dist (∑' i : W.Site, f (W.pos i)) (∑' i : W.Site, g (W.pos i)) ≤
      ((W.window r).card : ℝ) * a := by
  have hsum (p : E4 → ℝ) (hp : ∀ x : E4, r ≤ ‖x‖ → p x = 0) :
      (∑' i : W.Site, p (W.pos i)) = ∑ i ∈ W.window r, p (W.pos i) := by
    refine tsum_eq_sum ?_
    intro i hi
    exact hp (W.pos i) (le_of_not_gt fun hlt => hi (Config.mem_window.mpr hlt))
  rw [hsum f hf, hsum g hg]
  calc
    dist (∑ i ∈ W.window r, f (W.pos i))
        (∑ i ∈ W.window r, g (W.pos i)) ≤
        ∑ _i ∈ W.window r, a := by
      refine dist_sum_sum_le_of_le (W.window r) ?_
      intro i hi
      exact hfg (W.pos i) (Config.mem_window.mp hi)
    _ = ((W.window r).card : ℝ) * a := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- Undo a dilation tending to one when the dilated configurations agree
with a vaguely convergent sequence on expanding windows. -/
theorem undo_dilation {X Y : ℕ → Config} {Z : Config} {d R : ℕ → ℝ}
    (hv : Config.Vague Y Z)
    (hd : Tendsto d atTop (𝓝 1))
    (hR : Tendsto R atTop atTop)
    (ha : ∀ k, ∀ f : E4 → ℝ, Continuous f →
      (∀ x, R k ≤ ‖x‖ → f x = 0) →
      (∑' i : (Y k).Site, f ((Y k).pos i)) =
        ∑' i : (X k).Site, f (d k • (X k).pos i)) :
    Config.Vague X Z := by
  intro f hf hfc
  obtain ⟨r, hr⟩ := hfc.isCompact.isBounded.subset_ball (0 : E4)
  have hz (x : E4) (hx : r ≤ ‖x‖) : f x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hxs
    have hlt := Metric.mem_ball.mp (hr hxs)
    rw [dist_zero_right] at hlt
    exact (not_lt_of_ge hx) hlt
  -- Both tests vanish at and beyond this radius once the inverse scale
  -- is greater than one half.
  let s : ℝ := max r (2 * r)
  have hfs (x : E4) (hx : s ≤ ‖x‖) : f x = 0 :=
    hz x ((le_max_left r (2 * r)).trans hx)
  obtain ⟨C, hC, hcount⟩ := vague_window_bound hv s
  have hinv : Tendsto (fun k => (d k)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hd.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hlower : ∀ᶠ k in atTop, (1 / 2 : ℝ) < (d k)⁻¹ :=
    tendsto_const_nhds.eventually_lt hinv (show (1 / 2 : ℝ) < 1 by norm_num)
  have hwindow : ∀ᶠ k in atTop, s ≤ R k :=
    hR.eventually (eventually_ge_atTop s)
  have hscale : Tendsto (fun k => ‖(d k)⁻¹ - 1‖ * s) atTop (𝓝 0) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have hs : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) :=
      tendsto_const_nhds
    simpa only [sub_self, norm_zero, zero_mul] using (hinv.sub hone).norm.mul hs
  refine Metric.tendsto_nhds.mpr ?_
  intro η hη
  have hhalf : 0 < η / 2 := half_pos hη
  let a : ℝ := (η / 2) / C
  have ha0 : 0 < a := div_pos hhalf hC
  obtain ⟨δ, hδ, hu⟩ :=
    Metric.uniformContinuous_iff.mp (hfc.uniformContinuous_of_continuous hf) a ha0
  have hsmall : ∀ᶠ k in atTop, ‖(d k)⁻¹ - 1‖ * s < δ :=
    hscale.eventually_lt tendsto_const_nhds hδ
  have htest := Metric.tendsto_nhds.mp (hv f hf hfc) (η / 2) hhalf
  filter_upwards [hcount, hlower, hwindow, hsmall, htest] with k hk hdk hRk hδk hfk
  have hpos : 0 < (d k)⁻¹ := lt_trans (half_pos zero_lt_one) hdk
  have hne : d k ≠ 0 := (inv_pos.mp hpos).ne'
  let g : E4 → ℝ := fun x => f ((d k)⁻¹ • x)
  have hg : Continuous g := by
    have hl : Continuous (fun x : E4 => (d k)⁻¹ • x) :=
      (continuous_const : Continuous (fun _ : E4 => (d k)⁻¹)).smul continuous_id
    exact hf.comp hl
  have hgs (x : E4) (hx : s ≤ ‖x‖) : g x = 0 := by
    apply hz ((d k)⁻¹ • x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    have h2 : 2 * r ≤ ‖x‖ := (le_max_right r (2 * r)).trans hx
    have hm := mul_le_mul_of_nonneg_right hdk.le (norm_nonneg x)
    linarith only [h2, hm]
  have hgR (x : E4) (hx : R k ≤ ‖x‖) : g x = 0 :=
    hgs x (hRk.trans hx)
  have hcancel (x : E4) : g (d k • x) = f x := by
    unfold g
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  have heq : (∑' i : (X k).Site, f ((X k).pos i)) =
      ∑' i : (Y k).Site, g ((Y k).pos i) := by
    rw [ha k g hg hgR]
    exact tsum_congr fun i => (hcancel ((X k).pos i)).symm
  have hpair (x : E4) (hx : ‖x‖ < s) : dist (g x) (f x) ≤ a := by
    have hdist : dist ((d k)⁻¹ • x) x < δ := by
      calc
        dist ((d k)⁻¹ • x) x = ‖((d k)⁻¹ - 1) • x‖ := by
          rw [dist_eq_norm, sub_smul, one_smul]
        _ = ‖(d k)⁻¹ - 1‖ * ‖x‖ := norm_smul _ _
        _ ≤ ‖(d k)⁻¹ - 1‖ * s :=
          mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)
        _ < δ := hδk
    exact (hu hdist).le
  have herr : dist (∑' i : (X k).Site, f ((X k).pos i))
      (∑' i : (Y k).Site, f ((Y k).pos i)) ≤
      (((Y k).window s).card : ℝ) * a := by
    rw [heq]
    exact window_test_sum_dist_le (Y k) g f s a hgs hfs hpair
  have hprod : (((Y k).window s).card : ℝ) * a < η / 2 := by
    calc
      (((Y k).window s).card : ℝ) * a < C * a :=
        mul_lt_mul_of_pos_right hk ha0
      _ = η / 2 := by
        rw [mul_comm C a]
        exact div_mul_cancel₀ (η / 2) hC.ne'
  refine lt_of_le_of_lt
    (dist_triangle _ (∑' i : (Y k).Site, f ((Y k).pos i)) _) ?_
  calc
    _ < η / 2 + η / 2 := add_lt_add (herr.trans_lt hprod) hfk
    _ = η := add_halves η

end FourierGaps
