-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Plane

@[expose] public section

noncomputable section

namespace FourierGaps

set_option autoImplicit false

theorem last_length {u b c : ℝ} (hu : 2 ≤ u) (hu6 : u^2 ≤ 6)
    (hb : 0 < b) (hblo : (1-u^2/16)/4 ≤ b^2) (hbhi : b^2 ≤ 1/2)
    (hc : c^2 ≤ cap u b + b^2/4) :
    b^2 + c^2 < 25/24 := by
  have hu0 : 0 < u := by linarith only [hu]
  have hlo : 1 / 3 ≤ b := by
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) hb.le).mp
    nlinarith only [hu6, hblo]
  have hhi : b ≤ 17 / 24 := by
    apply (sq_le_sq₀ hb.le (by norm_num : (0 : ℝ) ≤ 17 / 24)).mp
    nlinarith only [hbhi]
  -- The cubic b * (25/24 - 5*b^2/4) lies above its chord.
  have hchord : 0 ≤ (b - 1 / 3) * (17 / 24 - b) * (b + 25 / 24) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi))
      (by positivity)
  have hpoly : 7 / 24 < (25 / 24 - 5 * b ^ 2 / 4) * b := by
    nlinarith only [hchord, hhi]
  have hs : (12 : ℝ) / 7 < Real.sqrt 3 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsu : 12 / 7 * 2 ≤ Real.sqrt 3 * u :=
    mul_le_mul hs.le hu (by norm_num) (Real.sqrt_nonneg 3)
  have hcap : cap u b < 25 / 24 - 5 * b ^ 2 / 4 := by
    unfold cap
    apply (div_lt_iff₀ (by positivity : 0 < Real.sqrt 3 * u * b)).mpr
    calc
      (1 : ℝ) = 7 / 24 * (12 / 7 * 2) := by norm_num
      _ ≤ 7 / 24 * (Real.sqrt 3 * u) :=
        mul_le_mul_of_nonneg_left hsu (by norm_num)
      _ < ((25 / 24 - 5 * b ^ 2 / 4) * b) * (Real.sqrt 3 * u) :=
        mul_lt_mul_of_pos_right hpoly (by positivity)
      _ = (25 / 24 - 5 * b ^ 2 / 4) * (Real.sqrt 3 * u * b) := by ring
  linarith only [hc, hcap]

theorem last_spacing {u V d : ℝ} (hu : 2 ≤ u) (hu6 : u^2 ≤ 6)
    (hd : 0 < d) (hV : 0 < V) (he : 2*u*V*d = 1)
    (hl : 1-u^2/16 < d^2 + 25/96) :
    1/2 < d ∧ V^2 < 3*(1-u^2/16)/16 := by
  have hu0 : 0 < u := by linarith only [hu]
  have hu4 : 4 ≤ u ^ 2 := by
    nlinarith only [hu, sq_nonneg (u - 2)]
  have hd2 : 1 - u ^ 2 / 16 - 25 / 96 < d ^ 2 := by
    linarith only [hl]
  constructor
  · apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hd.le).mp
    nlinarith only [hd2, hu6]
  · have hmin : 0 < 1 - u ^ 2 / 16 - 25 / 96 := by
      linarith only [hu6]
    -- The cubic in u^2 lies above its chord on [4, 6].
    have hchord : 0 ≤ (u ^ 2 - 4) * (6 - u ^ 2) * (107 - 6 * u ^ 2) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hu4) (sub_nonneg.mpr hu6))
        (by linarith only [hu6])
    have hpoly :
        4 < 3 * u ^ 2 * (1 - u ^ 2 / 16) * (1 - u ^ 2 / 16 - 25 / 96) := by
      nlinarith only [hchord, hu6]
    have hscale := mul_lt_mul_of_pos_left hd2
      (by positivity : 0 < 16 * u ^ 2 * V ^ 2)
    have he2 : (2 * u * V * d) ^ 2 = 1 := by
      rw [he, one_pow]
    refine lt_of_mul_lt_mul_right ?_
      (mul_pos (by positivity : 0 < 16 * u ^ 2) hmin).le
    linear_combination hscale + 4 * he2 + hpoly

end FourierGaps

end
