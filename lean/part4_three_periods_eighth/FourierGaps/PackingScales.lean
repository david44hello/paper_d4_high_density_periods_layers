-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Grid

/-!
# Restoring the density
Version 1.00. The relative side of a padded cell tends to one. Choose padding proportional
to the cell side divided by the grid radius before restoring the prescribed density.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open Filter Real
open scoped Topology

theorem packing_scales (N M J r : ℕ → ℝ) (V R B ε : ℝ)
    (hV : 0 < V) (_hR : 0 < R) (he : 0 < ε)
    (hr : ∀ n : ℕ, (n : ℝ) ^ 4 ≤ r n)
    (hN : Tendsto (fun n => N n / (r n) ^ 4) atTop (𝓝 (V / 2)))
    (hM : Tendsto (fun n => M n / (n : ℝ) ^ 4) atTop (𝓝 V))
    (hJ : Tendsto (fun n => J n / (n : ℝ) ^ 4) atTop (𝓝 V)) :
    ∀ᶠ n : ℕ in atTop, ∃ t g d : ℝ,
      1 ≤ t ∧ 0 < g ∧ 0 < d ∧ |d - 1| ≤ ε ∧ r n ≤ g ^ 2 ∧
      2 * R < t - 2 * g ∧ d * (r n / n) = t - 2 * g ∧
      M n * t ^ 4 = 2 * N n ∧
      1 - J n * (t - 2 * g - 2 * R) ^ 4 / (M n * t ^ 4) ≤ ε ∧
      max 1 (d ^ 4)⁻¹ * (B + 1) ≤ B + 1 + ε / 2 := by
  let q (n : ℕ) := √(√(2 * (N n / (r n) ^ 4) / (M n / (n : ℝ) ^ 4)))
  let l (n : ℕ) := r n / n
  let d (n : ℕ) := q n - 2 / n
  have hq : Tendsto q atTop (𝓝 1) := by
    have h := ((hN.const_mul 2).div hM hV.ne').sqrt.sqrt
    rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), div_self hV.ne',
      Real.sqrt_one, Real.sqrt_one] at h
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd : Tendsto d atTop (𝓝 1) := by
    simpa using hq.sub ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop ht)
  have hl : Tendsto l atTop atTop := by
    apply tendsto_atTop_mono' _ _ ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp ht)
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    apply (le_div_iff₀ hn).mpr
    exact (pow_succ (n : ℝ) 3).symm.trans_le (hr n)
  have hcost : Tendsto (fun n => max 1 (d n ^ 4)⁻¹ * (B + 1)) atTop (𝓝 (B + 1)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.max
      ((hd.pow 4).inv₀ (by norm_num))).mul_const (B + 1)
  have hfrac : Tendsto (fun n =>
      1 - (J n / (n : ℝ) ^ 4) / (M n / (n : ℝ) ^ 4) *
      ((d n - 2 * R / l n) / q n) ^ 4) atTop (𝓝 0) := by
    have h := ((hJ.div hM hV.ne').mul
      (((hd.sub ((tendsto_const_nhds (x := 2 * R)).div_atTop hl)).div hq one_ne_zero).pow 4)).const_sub 1
    simpa [hV.ne'] using h
  have hdev : Tendsto (fun n => |d n - 1|) atTop (𝓝 0) := by
    simpa using (hd.sub_const 1).abs
  have hs : Tendsto (fun n => d n * l n) atTop atTop :=
    hd.pos_mul_atTop one_pos hl
  have ht' : Tendsto (fun n => q n * l n) atTop atTop :=
    hq.pos_mul_atTop one_pos hl
  filter_upwards [ht.eventually (eventually_gt_atTop 0), hl.eventually (eventually_gt_atTop 0),
    hN.eventually (lt_mem_nhds (half_pos hV)), hM.eventually (lt_mem_nhds hV),
    hq.eventually (lt_mem_nhds one_pos), hd.eventually (lt_mem_nhds one_pos),
    hdev.eventually (gt_mem_nhds he), hs.eventually (eventually_gt_atTop (2 * R)),
    ht'.eventually (eventually_ge_atTop 1), hfrac.eventually (gt_mem_nhds he),
    hcost.eventually (gt_mem_nhds (lt_add_of_pos_right (B + 1) (half_pos he)))]
    with n hn hl' hn' hm' hq' hd' he' hs' ht'' hf hc
  have hr' : 0 < r n := (pow_pos hn 4).trans_le (hr n)
  have hm : 0 < M n := by simpa using (lt_div_iff₀ (pow_pos hn 4)).mp hm'
  have hw : d n * l n = q n * l n - 2 * (l n / n) := by unfold d; ring
  refine ⟨q n * l n, l n / n, d n, ht'', div_pos hl' hn, hd', he'.le, ?_,
    hs'.trans_eq hw, hw, ?_, ?_, hc.le⟩
  · have hh : r n * (n : ℝ) ^ 4 ≤ (r n) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hr n) hr'.le
    unfold l
    rw [div_div, div_pow, le_div_iff₀ (by positivity)]
    convert hh using 1
    ring
  · have heq : q n ^ 4 = 2 * (N n / (r n) ^ 4) / (M n / (n : ℝ) ^ 4) := by
      unfold q
      rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hn'.le) hm'.le)]
    rw [mul_pow, heq]
    unfold l
    field_simp
  · rw [← hw]
    refine le_trans (le_of_eq ?_) hf.le
    field_simp

end FourierGaps
