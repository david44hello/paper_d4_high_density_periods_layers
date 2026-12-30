-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Shared
import Layers.Cycle.Enclosure
import Layers.Prior.Triangle

/-! The cycle tests force the parameters into the triangular box. There the
unattenuated excess grows at least linearly in the gap, while the attenuation
loss is quadratic. -/

noncomputable section
namespace Layers.LongPair
open Real MarkedGaps.Triangle
open Layers.Integer (gainL)

private lemma clipped_gain (s r : ℝ) : gain s r = max 0 (gainL s r) := by
  unfold gain gainL
  split_ifs
  · simp
  · exact (max_eq_right (by positivity)).symm
  · rfl

private lemma triangle_gain_le {s r : ℝ} (hs : 0 < s) (hr : 1 / 2 ≤ r) :
    L s r ≤ gain s r := by
  rw [clipped_gain, gainL, ite_eq_right (not_or.mpr ⟨hs.not_ge, hr.not_gt⟩)]
  exact le_max_right _ _

/-- The second gain is at most one, so attenuation costs at most its coefficient loss. -/
private lemma excess_le_loss {g k u δ : ℝ} (hg : 0 ≤ g) (hk : 0 ≤ k)
    (hu : u ≤ 1) (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 2)
    (ht : π / 4 + g + (1 - δ) * k ≤ u) :
    π / 4 + g + k - u ≤ δ := by
  have hk' : k ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - δ by linarith) hk
    linarith only [h, ht, hu, hg, Real.pi_gt_three]
  linarith only [ht, mul_le_of_le_one_right hδ hk']

private lemma loss_lt_margin {x y : ℝ} (hx : 2 / 3 - 1 / 1000 ≤ x)
    (hxy : x < y) (hy : y ≤ 2 / 3 + 1 / 1000) :
    2 * (1 - x / y) ^ 2 < 0.013 * (y - x) := by
  have hy₀ : 0 < y := by linarith
  have h₀ : 0 ≤ 1 - x / y := sub_nonneg.mpr ((div_le_one hy₀).mpr hxy.le)
  have h₁ : 1 - x / y ≤ 8 / 5 * (y - x) := by
    rw [show 1 - x / y = (y - x) / y by field_simp, div_le_iff₀ hy₀]
    linarith only [mul_nonneg (sub_nonneg.mpr hxy.le) (show 0 ≤ y - 5 / 8 by linarith)]
  calc
    _ ≤ 2 * (8 / 5 * (y - x)) ^ 2 := by gcongr
    _ < _ := by
      linarith only [mul_pos (sub_pos.mpr hxy) (show 0 < 1 / 400 - (y - x) by linarith),
        hxy]

variable {u x y : ℝ}

/-- Specialize the segment estimate to the two equal longer lengths. -/
private lemma triangle_margin (p : Parameters u x y)
    (hx : |x - 2 / 3| ≤ 0.001) (hy : |y - 2 / 3| ≤ 0.001) :
    0.013 * (y - x) ≤ π / 4 + L (√(1 - y) / 2) (√(1 - x)) +
      L (√(1 - y) / 2) (√(1 - y)) - u := by
  have hu : 0 < u := lt_of_lt_of_le (by positivity) p.minArea
  have hdet : (4 * x * y - (x + y - y) ^ 2) * u ^ 2 = 1 := by
    rw [add_sub_cancel_right, ← p.det, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl,
      zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
  have hd : density (2 / 3 - x) (2 / 3 - y) (2 / 3 - y) = u :=
    density_eq_of_det hu (by simpa only [D, sub_sub_cancel] using hdet)
  have hmax := shortest_le p.strict.le le_rfl (by linarith [p.lower]) p.minArea hdet
  rw [abs_sub_comm] at hx hy
  have he := E_lower_bound hx hy hy (sub_nonneg.mpr hmax)
    (sub_le_sub_left p.strict.le _) le_rfl
  have shift (t : ℝ) : 1 / 3 + (2 / 3 - t) = 1 - t := by ring
  simp only [E, hd, shift, J] at he
  refine le_trans ?_ he
  linarith only [le_abs_self (2 / 3 - x), neg_le_abs (2 / 3 - y), abs_nonneg (2 / 3 - y)]

/-- At the endpoint of the double test the attenuation cannot absorb the excess. -/
private lemma retained_impossible (p : Parameters u x y) (t : CycleTests u x y)
    (hx : 2 / 3 - 1 / 1000 ≤ x) (hy : y ≤ 2 / 3 + 1 / 1000) : False := by
  have ax : |x - 2 / 3| ≤ 0.001 := abs_le.mpr (by constructor <;> linarith [p.strict])
  have ay : |y - 2 / 3| ≤ 0.001 := abs_le.mpr (by constructor <;> linarith [p.strict])
  obtain ⟨hs, _, hstep, hr, hk⟩ := triangle_radii ax ay ay
  have test := t.double _ hs hstep.le
  have rx : radius x = √(1 - x) := by
    rw [radius, max_eq_right (show 0 ≤ 1 - x by linarith [p.strict])]
  have ry : radius y = √(1 - y) := by
    rw [radius, max_eq_right (show 0 ≤ 1 - y by linarith)]
  rw [rx, ry] at test
  have nn (s r : ℝ) : 0 ≤ gain s r := by rw [clipped_gain]; exact le_max_left _ _
  have loss := loss_lt_margin hx p.strict hy
  have small : 2 * (1 - x / y) ^ 2 ≤ 1 / 2 := by linarith only [loss, hx, hy]
  have bound := excess_le_loss (nn _ _) (nn _ _) p.maxArea (by positivity) small test
  linarith only [bound, loss, triangle_margin p ax ay, triangle_gain_le hs hr.1,
    triangle_gain_le hs hk.1]

/-- Numerical verification for the long-pair cycle tests. -/
public theorem zVerification : ∀ {u x y : ℝ}, Parameters u x y → ¬ CycleTests u x y := by
  intro u x y p t
  have hs := t.single
  have hd := t.double
  have rx : 0 ≤ 1 - x := by linarith [p.strict, p.upper]
  have ry : 0 ≤ 1 - y := by linarith [p.upper]
  simp only [radius, max_eq_right rx, max_eq_right ry, clipped_gain] at hs hd
  obtain ⟨hx, hy⟩ := Enclosure.enclosure_sound x y u p.lower p.strict
    (by linarith [p.upper]) p.minArea p.maxArea p.det hs hd
  exact retained_impossible p t hx hy

end Layers.LongPair
