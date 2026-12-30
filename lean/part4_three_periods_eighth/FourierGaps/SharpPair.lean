-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

theorem sharp_negative_sum (a b c x y z : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 2 * |x| ≤ a^2 ∧ 2 * |x| ≤ b^2)
    (hy : 2 * |y| ≤ a^2 ∧ 2 * |y| ≤ c^2)
    (hz : 2 * |z| ≤ b^2 ∧ 2 * |z| ≤ c^2)
    (ht1 : 2 * (|x| + |y| + |z|) ≤ b^2+c^2)
    (ht2 : 2 * (|x| + |y| + |z|) ≤ a^2+c^2)
    (ht3 : 2 * (|x| + |y| + |z|) ≤ a^2+b^2) :
    2 * |x|/(a*b) + 2 * |y|/(a*c) + 2 * |z|/(b*c) ≤ 2 := by
  have hsorted (p q r u v : ℝ) (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
      (hu : 2 * |u| ≤ p ^ 2) (hv : 2 * |v| ≤ p ^ 2)
      (ht : 2 * (|x| + |y| + |z|) ≤ p ^ 2 + q ^ 2) :
      2 * |u| * (r - p) + 2 * |v| * (q - p) + p * (2 * (|x| + |y| + |z|)) ≤
        2 * (p * q * r) := by
    calc
      _ ≤ p ^ 2 * (r - p) + p ^ 2 * (q - p) + p * (p ^ 2 + q ^ 2) :=
        add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (hpq.trans hqr)))
            (mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hpq)))
          (mul_le_mul_of_nonneg_left ht hp.le)
      _ ≤ 2 * (p * q * r) := by
        have hq : 0 ≤ 2 * q - p := by
          linarith only [hp, hpq]
        have hslack : 0 ≤ p * ((q - p) ^ 2 + (2 * q - p) * (r - q)) :=
          mul_nonneg hp.le
            (add_nonneg (sq_nonneg (q - p)) (mul_nonneg hq (sub_nonneg.mpr hqr)))
        linear_combination hslack
  calc
    _ = (2 * |x| * c + 2 * |y| * b + 2 * |z| * a) / (a * b * c) := by
      field_simp [ha.ne', hb.ne', hc.ne']
    _ ≤ 2 := by
      apply (div_le_iff₀ (mul_pos (mul_pos ha hb) hc)).mpr
      rcases le_total a b with hab | hba
      · rcases le_total b c with hbc | hcb
        · linear_combination (hsorted a b c x y ha hab hbc hx.1 hy.1 ht3)
        · rcases le_total a c with hac | hca
          · linear_combination (hsorted a c b y x ha hac hcb hy.1 hx.1 ht2)
          · linear_combination (hsorted c a b y z hc hca hab hy.2 hz.2
              (ht2.trans_eq (add_comm (a ^ 2) (c ^ 2))))
      · rcases le_total a c with hac | hca
        · linear_combination (hsorted b a c x z hb hba hac hx.2 hz.1
            (ht3.trans_eq (add_comm (a ^ 2) (b ^ 2))))
        · rcases le_total b c with hbc | hcb
          · linear_combination (hsorted b c a z x hb hbc hca hz.1 hx.2 ht1)
          · linear_combination (hsorted c b a z y hc hcb hba hz.2 hy.2
              (ht1.trans_eq (add_comm (b ^ 2) (c ^ 2))))

end FourierGaps
