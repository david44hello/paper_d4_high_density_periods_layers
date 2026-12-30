-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace FourierGaps

set_option autoImplicit false

theorem mordell_minima {r s v : ℝ} (hr : 0 < r) (hs : 0 < s) (hv : 0 < v)
    (h : r ^ 6 ≤ 2 * v ^ 2 * s ^ 2)
    (h' : s ^ 6 ≤ 2 * v⁻¹ ^ 2 * r ^ 2) :
    r ^ 8 ≤ 4 * v ^ 2 ∧ (1 ≤ r → v ≤ 1 / 2 → r = 1 ∧ s ^ 2 = 2 ∧ v = 1/2) := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hs2 : 0 < s ^ 2 := pow_pos hs 2
  have hrs : r ^ 2 * s ^ 2 ≤ 2 := by
    have hsq : (r ^ 2 * s ^ 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      refine le_of_mul_le_mul_right ?_ (mul_pos hr2 hs2)
      calc
        (r ^ 2 * s ^ 2) ^ 2 * (r ^ 2 * s ^ 2) = r ^ 6 * s ^ 6 := by ring
        _ ≤ (2 * v ^ 2 * s ^ 2) * (2 * v⁻¹ ^ 2 * r ^ 2) :=
          mul_le_mul h h' (pow_nonneg hs.le 6) (by positivity)
        _ = 2 ^ 2 * (r ^ 2 * s ^ 2) * (v * v⁻¹) ^ 2 := by ring
        _ = 2 ^ 2 * (r ^ 2 * s ^ 2) := by
          rw [mul_inv_cancel₀ hv.ne', one_pow, mul_one]
    nlinarith only [hsq, sq_nonneg (r ^ 2 * s ^ 2 - 2)]
  have h8 : r ^ 8 ≤ 4 * v ^ 2 := by
    calc
      r ^ 8 = r ^ 6 * r ^ 2 := by ring
      _ ≤ 2 * v ^ 2 * s ^ 2 * r ^ 2 :=
        mul_le_mul_of_nonneg_right h hr2.le
      _ = 2 * v ^ 2 * (r ^ 2 * s ^ 2) := by ring
      _ ≤ 2 * v ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left hrs (by positivity)
      _ = 4 * v ^ 2 := by ring
  refine ⟨h8, ?_⟩
  intro hr1 hvhalf
  have hr8 : r ≤ r ^ 8 := by
    calc
      r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ 8 := pow_le_pow_right₀ hr1 (by norm_num)
  have hrv : r ≤ 2 * v := by
    nlinarith only [hr8, h8, mul_le_mul_of_nonneg_right hvhalf hv.le]
  have hre : r = 1 := by
    linarith only [hr1, hrv, hvhalf]
  have hve : v = 1 / 2 := by
    linarith only [hr1, hrv, hvhalf]
  refine ⟨hre, ?_, hve⟩
  rw [hre, hve] at h
  rw [hre] at hrs
  norm_num at h hrs
  linarith only [h, hrs]

end FourierGaps
