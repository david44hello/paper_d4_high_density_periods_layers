-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Plane

@[expose] public section

noncomputable section

namespace FourierGaps

set_option autoImplicit false

theorem cap_strict {u b : ℝ} (hu : 1 ≤ u) (hu' : u < 2) (hb : 0 < b)
    (hb1 : 3/4 ≤ u^2 * b^2) (hb2 : b^2 < 1-u^2/8) :
    cap u b + b^2 / 4 < 1-u^2/16 ∧ cap u b ≤ 2/3 := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hbR : b ^ 2 < 1 - u ^ 2 / 16 := by
    linarith only [hb2, sq_nonneg u]
  let R := Real.sqrt (1 - u ^ 2 / 16)
  have hpos : 0 < 1 - u ^ 2 / 16 :=
    lt_of_le_of_lt (sq_nonneg b) hbR
  have hR : 0 < R := Real.sqrt_pos.mpr hpos
  have hR2 : R ^ 2 = 1 - u ^ 2 / 16 := Real.sq_sqrt hpos.le
  have hhi : b ≤ R := by
    apply (sq_le_sq₀ hb.le hR.le).mp
    rw [hR2]
    exact hbR.le
  have h3 : (Real.sqrt 3) ^ 2 = 3 :=
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hprod : Real.sqrt 3 ≤ b * (2 * u) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg 3)
      (by positivity : 0 ≤ b * (2 * u))).mp
    rw [h3]
    linear_combination 4 * hb1
  constructor
  · have hlo : Real.sqrt 3 / (2 * u) ≤ b :=
      (div_le_iff₀ (by positivity : 0 < 2 * u)).mpr hprod
    have h := first_lift_bound u R b ⟨hu, hu'.le⟩ hR hR2 hlo hhi
    rw [hR2] at h
    exact h
  · unfold cap
    apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 3 * u * b)).mpr
    have hs := mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg 3)
    rw [← sq (Real.sqrt 3), h3] at hs
    calc
      (1 : ℝ) = 3 / 3 := by norm_num
      _ ≤ Real.sqrt 3 * (b * (2 * u)) / 3 :=
        div_le_div_of_nonneg_right hs (by norm_num)
      _ = 2 / 3 * (Real.sqrt 3 * u * b) := by ring

theorem cap_of_reduced {u b c d g : ℝ} (hu : 0 < u) (hb : 0 < b)
    (hc : 0 < c) (hd : c ≤ d)
    (he : (1/(2*u))^2 = b^2 * (c^2*d^2 - g^2)) (hg : |2*g| ≤ c^2) :
    c^2 ≤ cap u b := by
  have hg2 := (sq_le_sq₀ (abs_nonneg (2 * g)) (sq_nonneg c)).mpr hg
  rw [sq_abs] at hg2
  have hcd : c ^ 2 ≤ d ^ 2 :=
    (sq_le_sq₀ hc.le (hc.le.trans hd)).mpr hd
  have harea : 3 * (c ^ 2) ^ 2 ≤ 4 * (c ^ 2 * d ^ 2 - g ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hcd (sq_nonneg c)
    linear_combination hg2 + 4 * hm
  rw [div_pow, one_pow] at he
  have hdet := (div_eq_iff (by positivity : (2 * u) ^ 2 ≠ 0)).mp he
  unfold cap
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt 3 * u * b)).mpr
  apply (sq_le_sq₀
    (by positivity : 0 ≤ c ^ 2 * (Real.sqrt 3 * u * b))
    (zero_le_one : (0 : ℝ) ≤ 1)).mp
  rw [mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_pow, hdet]
  have hscaled := mul_le_mul_of_nonneg_left harea
    (mul_nonneg (sq_nonneg u) (sq_nonneg b))
  linear_combination hscaled

theorem final_strict {u b c d g : ℝ} (hu : 1 ≤ u) (hu' : u < 2) (hb : 0 < b)
    (hc : 0 < c) (hbR : b^2 < 1-u^2/16) (hcR : c^2 < 1-u^2/16)
    (hl : 1/2 ≤ u^2 * (b^2*c^2))
    (he : (1/(2*u))^2 = b^2 * (c^2*d^2 - g^2)) (hg : |2*g| ≤ c^2) :
    d^2 + b^2/4 < 1-u^2/16 := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  let R := Real.sqrt (1 - u ^ 2 / 16)
  have hpos : 0 < 1 - u ^ 2 / 16 :=
    lt_of_le_of_lt (sq_nonneg b) hbR
  have hR : 0 < R := Real.sqrt_pos.mpr hpos
  have hR2 : R ^ 2 = 1 - u ^ 2 / 16 := Real.sq_sqrt hpos.le
  have hbr : b ≤ R := by
    apply (sq_le_sq₀ hb.le hR.le).mp
    rw [hR2]
    exact hbR.le
  have hcr : c ≤ R := by
    apply (sq_le_sq₀ hc.le hR.le).mp
    rw [hR2]
    exact hcR.le
  have hmin : 1 / (Real.sqrt 2 * u) ≤ b * c := by
    apply (sq_le_sq₀
      (by positivity : 0 ≤ 1 / (Real.sqrt 2 * u))
      (mul_pos hb hc).le).mp
    rw [div_pow, one_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
    apply (div_le_iff₀ (by positivity : 0 < 2 * u ^ 2)).mpr
    linear_combination 2 * hl
  have h := second_lift_bound u R b c (b * c)
    ⟨hu, hu'.le⟩ hR hR2 hb hbr hc hcr rfl hmin
  rw [hR2] at h
  have hg2 := (sq_le_sq₀ (abs_nonneg (2 * g)) (sq_nonneg c)).mpr hg
  rw [sq_abs] at hg2
  rw [div_pow, one_pow] at he
  have hdet := (div_eq_iff (by positivity : (2 * u) ^ 2 ≠ 0)).mp he
  have hd : d ^ 2 - c ^ 2 / 4 ≤ 1 / (4 * u ^ 2 * (b * c) ^ 2) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * u ^ 2 * (b * c) ^ 2)).mpr
    rw [hdet]
    have hscaled := mul_le_mul_of_nonneg_left hg2
      (mul_nonneg (sq_nonneg u) (sq_nonneg b))
    linear_combination hscaled
  linear_combination hd + h

end FourierGaps

end
