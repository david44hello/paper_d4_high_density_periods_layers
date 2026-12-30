-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.NormalizedGram

/-!
# Normalized scalar products
Version 1.00. The determinant is the product of the squared lengths times the normalized determinant.
-/
@[expose] public section
noncomputable section
namespace FourierGaps

theorem scaled_pair {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 2 * |x| ≤ a^2 ∧ 2 * |x| ≤ b^2) :
    |2*x/(a*b)| ≤ 1 := by
  rw [abs_div, abs_of_pos (mul_pos ha hb), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (div_le_one (mul_pos ha hb)).mpr ?_
  rcases le_total a b with hl|hl
  · nlinarith only [h.1,mul_le_mul_of_nonneg_left hl ha.le]
  · nlinarith only [h.2,mul_le_mul_of_nonneg_left hl hb.le]

theorem scaled_identity {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x y z : ℝ) :
    a^2*b^2*c^2 + 2*x*y*z - a^2*z^2 - b^2*y^2 - c^2*x^2 =
    a^2*b^2*c^2 * (1 - ((2*x/(a*b))^2 + (2*y/(a*c))^2 + (2*z/(b*c))^2 -
      (2*x/(a*b))*(2*y/(a*c))*(2*z/(b*c))) / 4) := by
  field_simp
  ring

end FourierGaps
