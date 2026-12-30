-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Plane

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

theorem partner_bound {u b c t d g : ℝ}
    (hu : 0 < u) (hb : 0 < b) (ht : 0 < t)
    (h2 : t^2 ≤ cap u b)
    (h3 : c ≤ (1001/1000) * t) (h4 : 1/(2*u) ≤ b*c*t)
    (h5 : (1/(2*u))^2 = b^2 * (t^2*d^2 - g^2)) (h6 : |2*g| ≤ t^2) :
    d^2 ≤ (109/100) * cap u b := by
  have hB : 0 < cap u b := by
    unfold cap
    positivity
  have hM : 1 / (2 * u) = b * (Real.sqrt 3 / 2 * cap u b) := by
    have hs : 0 < Real.sqrt 3 := by positivity
    unfold cap
    field_simp
  have hroot : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have harea : Real.sqrt 3 / 2 * cap u b ≤ c * t := by
    rw [hM, mul_assoc b c t] at h4
    exact le_of_mul_le_mul_left h4 hb
  have hlow : (865 / 1000) * cap u b ≤ t ^ 2 := by
    have hr := mul_le_mul_of_nonneg_right hroot hB.le
    have hct := mul_le_mul_of_nonneg_right h3 ht.le
    nlinarith only [hr, hct, harea, hB]
  have hdet : t ^ 2 * d ^ 2 - g ^ 2 = (3 / 4) * cap u b ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne')
    calc
      b ^ 2 * (t ^ 2 * d ^ 2 - g ^ 2) = (1 / (2 * u)) ^ 2 := h5.symm
      _ = b ^ 2 * (3 / 4 * cap u b ^ 2) := by
        rw [hM, mul_pow, mul_pow, div_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring
  have hg : g ^ 2 ≤ (t ^ 2) ^ 2 / 4 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg (2 * g)) h6 2
    rw [sq_abs] at hsq
    nlinarith only [hsq]
  -- The chord bound on the interval [0.865 B, B], after clearing t².
  have hchord :
      (3 / 4) * cap u b ^ 2 + (t ^ 2) ^ 2 / 4 ≤
        t ^ 2 * ((109 / 100) * cap u b) := by
    have hx := mul_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr h2)
    have hy := mul_le_mul_of_nonneg_right hlow hB.le
    nlinarith only [hx, hy, sq_nonneg (cap u b)]
  apply le_of_mul_le_mul_left _ (pow_pos ht 2)
  linarith only [hdet, hg, hchord]

end FourierGaps
