-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic

/-!
# The sharp determinant inequality for a reduced triple
Version 1.00. Work with the absolute doubled cosines. Keeping a third of the
quadratic slack gives the equality information without a separate optimization.
-/
@[expose] public section
noncomputable section
namespace FourierGaps

def gramSlack (x : ℝ) := x * (1-x)

theorem slack_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ gramSlack x := mul_nonneg hx (sub_nonneg.mpr hx')

theorem slack_zero {x : ℝ} (h : gramSlack x = 0) : x = 0 ∨ x = 1 :=
  (mul_eq_zero.mp h).imp_right fun h' => (sub_eq_zero.mp h').symm

private theorem product_slack {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (h : x+y+z ≤ 2) :
    x*y*z ≤ gramSlack x + gramSlack y := by
  have ht := mul_le_mul_of_nonneg_left (show z ≤ (1-x)+(1-y) by linarith only [h])
    (mul_nonneg hx hy)
  have h1 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hx hy')
    (sub_nonneg.mpr hx')
  have h2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hy hx')
    (sub_nonneg.mpr hy')
  unfold gramSlack
  linarith only [ht,h1,h2]

theorem normalized_gram {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hneg : x*y*z < 0 → |x| + |y| + |z| ≤ 2) :
    x^2 + y^2 + z^2 - x*y*z +
      (gramSlack |x| + gramSlack |y| + gramSlack |z|) / 3 ≤ 2 := by
  have he : |x*y*z| = |x| * |y| * |z| := by rw [abs_mul, abs_mul]
  have he' (t : ℝ) : t^2 + gramSlack |t| = |t| := by
    unfold gramSlack
    nlinarith only [sq_abs t]
  rcases lt_or_ge (x*y*z) 0 with h|h
  · rw [abs_of_neg h] at he
    have h1 := hneg h
    have h2 := product_slack (abs_nonneg x) (abs_nonneg y) hx hy h1
    have h3 := product_slack (abs_nonneg y) (abs_nonneg z) hy hz
      (by linarith only [h1] : |y|+|z|+|x| ≤ 2)
    have h4 := product_slack (abs_nonneg z) (abs_nonneg x) hz hx
      (by linarith only [h1] : |z|+|x|+|y| ≤ 2)
    linarith only [h1,h2,h3,h4,he,he' x,he' y,he' z]
  · rw [abs_of_nonneg h] at he
    have h1 := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
    have h2 := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr
      ((mul_le_of_le_one_right (abs_nonneg x) hy).trans hx))
    linarith only [h1,h2,he,he' x,he' y,he' z,
      slack_nonneg (abs_nonneg x) hx, slack_nonneg (abs_nonneg y) hy,
      slack_nonneg (abs_nonneg z) hz]

theorem normalized_equality {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hneg : x*y*z < 0 → |x| + |y| + |z| ≤ 2)
    (he : 2 ≤ x^2 + y^2 + z^2 - x*y*z) :
    (|x| = 0 ∨ |x| = 1) ∧ (|y| = 0 ∨ |y| = 1) ∧ (|z| = 0 ∨ |z| = 1) := by
  have h := normalized_gram hx hy hz hneg
  have h1 := slack_nonneg (abs_nonneg x) hx
  have h2 := slack_nonneg (abs_nonneg y) hy
  have h3 := slack_nonneg (abs_nonneg z) hz
  exact ⟨slack_zero (by linarith only [h,he,h1,h2,h3]),
    slack_zero (by linarith only [h,he,h1,h2,h3]), slack_zero (by linarith only [h,he,h1,h2,h3])⟩

end FourierGaps
