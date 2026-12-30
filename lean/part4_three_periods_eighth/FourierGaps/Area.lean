-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section

namespace FourierGaps

set_option autoImplicit false

def triArea (x y z : ℝ) : ℝ :=
  (x + y + z) ^ 2 / 4 - (x ^ 2 + y ^ 2 + z ^ 2) / 2

-- The difference of the two areas pairs each increment with the
-- sum of the corresponding nonobtuse margins at the two endpoints.
theorem triArea_mono_nonobtuse (x y z X Y Z : ℝ)
    (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Z)
    (hx0 : x ≤ y + z) (hy0 : y ≤ x + z) (hz0 : z ≤ x + y)
    (hx1 : X ≤ Y + Z) (hy1 : Y ≤ X + Z) (hz1 : Z ≤ X + Y) :
    triArea x y z ≤ triArea X Y Z := by
  have h1 := mul_nonneg (sub_nonneg.mpr hx)
    (add_nonneg (sub_nonneg.mpr hx0) (sub_nonneg.mpr hx1))
  have h2 := mul_nonneg (sub_nonneg.mpr hy)
    (add_nonneg (sub_nonneg.mpr hy0) (sub_nonneg.mpr hy1))
  have h3 := mul_nonneg (sub_nonneg.mpr hz)
    (add_nonneg (sub_nonneg.mpr hz0) (sub_nonneg.mpr hz1))
  apply sub_nonneg.mp
  calc
    0 ≤ ((X - x) * ((y + z - x) + (Y + Z - X)) +
         (Y - y) * ((x + z - y) + (X + Z - Y)) +
         (Z - z) * ((x + y - z) + (X + Y - Z))) / 4 :=
      div_nonneg (add_nonneg (add_nonneg h1 h2) h3) (by norm_num)
    _ = triArea X Y Z - triArea x y z := by
      unfold triArea
      ring

-- Each squared lift component is bounded both by the squared
-- half-length and by the half-length times the component.
theorem lift_sq_bounds (b z : ℝ)
    (hz : 0 ≤ z ∧ z ≤ b / 2) :
    z ^ 2 ≤ b ^ 2 / 4 ∧ z ^ 2 ≤ z * (b / 2) := by
  have h : z ^ 2 ≤ z * (b / 2) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hz.2 hz.1
  refine ⟨?_, h⟩
  calc
    z ^ 2 ≤ z * (b / 2) := h
    _ ≤ (b / 2) * (b / 2) :=
      mul_le_mul_of_nonneg_right hz.2 (hz.1.trans hz.2)
    _ = b ^ 2 / 4 := by ring

theorem lift_sq_sum_bound (b z1 z2 z3 : ℝ)
    (hb : 0 < b)
    (hz1 : 0 ≤ z1 ∧ z1 ≤ b / 2)
    (hz2 : 0 ≤ z2 ∧ z2 ≤ b / 2)
    (hz3 : 0 ≤ z3 ∧ z3 ≤ b / 2)
    (hsum : z1 + z2 + z3 ≤ b) :
    z1 ^ 2 + z2 ^ 2 + z3 ^ 2 ≤ b ^ 2 / 2 := by
  have h1 := (lift_sq_bounds b z1 hz1).2
  have h2 := (lift_sq_bounds b z2 hz2).2
  have h3 := (lift_sq_bounds b z3 hz3).2
  calc
    z1 ^ 2 + z2 ^ 2 + z3 ^ 2
        ≤ z1 * (b / 2) + z2 * (b / 2) + z3 * (b / 2) :=
      add_le_add (add_le_add h1 h2) h3
    _ = (z1 + z2 + z3) * (b / 2) := by ring
    _ ≤ b * (b / 2) :=
      mul_le_mul_of_nonneg_right hsum (div_nonneg hb.le (by norm_num))
    _ = b ^ 2 / 2 := by ring

-- The first summand measures the unused allowance in the sum of
-- the squared components. The remaining summands measure the slack
-- in the inequalities ti^2 ≤ (B / 4) * ti.
theorem triArea_lower_on_box (p B t1 t2 t3 : ℝ)
    (hBp : B ≤ p)
    (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3)
    (ht1B : t1 ≤ B / 4)
    (ht2B : t2 ≤ B / 4)
    (ht3B : t3 ≤ B / 4)
    (hsum : t1 + t2 + t3 ≤ B / 2) :
    p * (3 * p - B) / 4 ≤ triArea (p - t1) (p - t2) (p - t3) := by
  have hsum' : t1 + t2 + t3 ≤ 2 * p := by
    linarith only [ht1, ht2, ht3, hsum, hBp]
  have h0 := mul_nonneg (sub_nonneg.mpr hsum) (sub_nonneg.mpr hsum')
  have h1 := mul_nonneg ht1 (sub_nonneg.mpr ht1B)
  have h2 := mul_nonneg ht2 (sub_nonneg.mpr ht2B)
  have h3 := mul_nonneg ht3 (sub_nonneg.mpr ht3B)
  apply sub_nonneg.mp
  calc
    0 ≤ (B / 2 - (t1 + t2 + t3)) * (2 * p - (t1 + t2 + t3)) / 4 +
        (t1 * (B / 4 - t1) + t2 * (B / 4 - t2) +
          t3 * (B / 4 - t3)) / 2 :=
      add_nonneg (div_nonneg h0 (by norm_num))
        (div_nonneg (add_nonneg (add_nonneg h1 h2) h3) (by norm_num))
    _ = triArea (p - t1) (p - t2) (p - t3) - p * (3 * p - B) / 4 := by
      unfold triArea
      ring

-- The lower bound is attained at the indicated extreme point.
theorem triArea_box_extremum (p B : ℝ) :
    triArea (p - B / 4) (p - B / 4) p = p * (3 * p - B) / 4 := by
  unfold triArea
  ring

theorem triArea_lower_of_lifts (p b z1 z2 z3 s1 s2 s3 : ℝ)
    (hb : 0 < b)
    (hbp : b ^ 2 ≤ p)
    (hz1 : 0 ≤ z1 ∧ z1 ≤ b / 2)
    (hz2 : 0 ≤ z2 ∧ z2 ≤ b / 2)
    (hz3 : 0 ≤ z3 ∧ z3 ≤ b / 2)
    (hsum : z1 + z2 + z3 ≤ b)
    (hs1 : p - z1 ^ 2 ≤ s1)
    (hs2 : p - z2 ^ 2 ≤ s2)
    (hs3 : p - z3 ^ 2 ≤ s3)
    (hn1 : s1 ≤ s2 + s3)
    (hn2 : s2 ≤ s1 + s3)
    (hn3 : s3 ≤ s1 + s2) :
    p * (3 * p - b ^ 2) / 4 ≤ triArea s1 s2 s3 := by
  have ht1 := (lift_sq_bounds b z1 hz1).1
  have ht2 := (lift_sq_bounds b z2 hz2).1
  have ht3 := (lift_sq_bounds b z3 hz3).1
  have ht := lift_sq_sum_bound b z1 z2 z3 hb hz1 hz2 hz3 hsum
  have htp : z1 ^ 2 + z2 ^ 2 + z3 ^ 2 ≤ p := by
    linarith only [ht, hbp, sq_nonneg b]
  have hl1 : p - z1 ^ 2 ≤ (p - z2 ^ 2) + (p - z3 ^ 2) := by
    linarith only [htp, sq_nonneg z1]
  have hl2 : p - z2 ^ 2 ≤ (p - z1 ^ 2) + (p - z3 ^ 2) := by
    linarith only [htp, sq_nonneg z2]
  have hl3 : p - z3 ^ 2 ≤ (p - z1 ^ 2) + (p - z2 ^ 2) := by
    linarith only [htp, sq_nonneg z3]
  calc
    p * (3 * p - b ^ 2) / 4
        ≤ triArea (p - z1 ^ 2) (p - z2 ^ 2) (p - z3 ^ 2) :=
      triArea_lower_on_box p (b ^ 2) (z1 ^ 2) (z2 ^ 2) (z3 ^ 2)
        hbp (sq_nonneg z1) (sq_nonneg z2) (sq_nonneg z3)
        ht1 ht2 ht3 ht
    _ ≤ triArea s1 s2 s3 :=
      triArea_mono_nonobtuse
        (p - z1 ^ 2) (p - z2 ^ 2) (p - z3 ^ 2) s1 s2 s3
        hs1 hs2 hs3 hl1 hl2 hl3 hn1 hn2 hn3

-- Factor the difference from the value at B = p / 4.
theorem area_side_lower (p B : ℝ)
    (hp : 0 ≤ p) (hlo : p / 4 ≤ B) (hhi : B ≤ p) :
    11 * p ^ 3 / 64 ≤ B * (p * (3 * p - B) / 4) := by
  have hfactor : 0 ≤ 11 * p / 4 - B := by
    linarith only [hp, hhi]
  apply sub_nonneg.mp
  calc
    0 ≤ p * (B - p / 4) * (11 * p / 4 - B) / 4 :=
      div_nonneg
        (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hlo)) hfactor)
        (by norm_num)
    _ = B * (p * (3 * p - B) / 4) - 11 * p ^ 3 / 64 := by
      ring

-- A finite-difference certificate for antitonicity on [4, 6].
theorem area_parameter_antitone (x y : ℝ)
    (hx : 4 ≤ x) (hxy : x ≤ y) (hy : y ≤ 6) :
    y * (1 - y / 16) ^ 3 ≤ x * (1 - x / 16) ^ 3 := by
  let a : ℝ := 1 - x / 16
  let c : ℝ := 1 - y / 16
  have hx0 : 0 ≤ x := by
    linarith only [hx]
  have hdiff : 0 ≤ a - c := by
    dsimp [a, c]
    linarith only [hxy]
  have hsum : 0 ≤ a + 2 * c := by
    dsimp [a, c]
    linarith only [hxy, hy]
  have hfactor : 0 ≤ 3 * x - 16 * c := by
    dsimp [c]
    linarith only [hx, hxy]
  apply sub_nonneg.mp
  calc
    0 ≤ x * (a - c) ^ 2 * (a + 2 * c) +
        (a - c) * (3 * x - 16 * c) * c ^ 2 :=
      add_nonneg
        (mul_nonneg (mul_nonneg hx0 (sq_nonneg (a - c))) hsum)
        (mul_nonneg (mul_nonneg hdiff hfactor) (sq_nonneg c))
    _ = x * (1 - x / 16) ^ 3 - y * (1 - y / 16) ^ 3 := by
      dsimp [a, c]
      ring

theorem area_parameter_strict (u p : ℝ)
    (hu : 2 ≤ u) (hu6 : u ^ 2 ≤ 6)
    (hp : p = 1 - u ^ 2 / 16) :
    16 / 11 < u ^ 2 * p ^ 3 := by
  have hu4 : 4 ≤ u ^ 2 := by
    apply sub_nonneg.mp
    calc
      0 ≤ (u - 2) * (u + 2) :=
        mul_nonneg (sub_nonneg.mpr hu) (by linarith only [hu])
      _ = u ^ 2 - 4 := by ring
  rw [hp]
  calc
    (16 / 11 : ℝ) < 6 * (5 / 8 : ℝ) ^ 3 := by norm_num
    _ = 6 * (1 - (6 : ℝ) / 16) ^ 3 := by norm_num
    _ ≤ u ^ 2 * (1 - u ^ 2 / 16) ^ 3 :=
      area_parameter_antitone (u ^ 2) 6 hu4 hu6 le_rfl

theorem no_second_impossible (u p b z1 z2 z3 s1 s2 s3 : ℝ)
    (hu : 2 ≤ u)
    (hu6 : u ^ 2 ≤ 6)
    (hp : p = 1 - u ^ 2 / 16)
    (hb : 0 < b)
    (hblo : p / 4 ≤ b ^ 2)
    (hbhi : b ^ 2 ≤ p)
    (hz1 : 0 ≤ z1 ∧ z1 ≤ b / 2)
    (hz2 : 0 ≤ z2 ∧ z2 ≤ b / 2)
    (hz3 : 0 ≤ z3 ∧ z3 ≤ b / 2)
    (hsum : z1 + z2 + z3 ≤ b)
    (hs1 : p - z1 ^ 2 ≤ s1)
    (hs2 : p - z2 ^ 2 ≤ s2)
    (hs3 : p - z3 ^ 2 ≤ s3)
    (hn1 : s1 ≤ s2 + s3)
    (hn2 : s2 ≤ s1 + s3)
    (hn3 : s3 ≤ s1 + s2)
    (harea : 4 * u ^ 2 * b ^ 2 * triArea s1 s2 s3 ≤ 1) :
    False := by
  have hp0 : 0 ≤ p := (sq_nonneg b).trans hbhi
  have hF : p * (3 * p - b ^ 2) / 4 ≤ triArea s1 s2 s3 :=
    triArea_lower_of_lifts p b z1 z2 z3 s1 s2 s3
      hb hbhi hz1 hz2 hz3 hsum hs1 hs2 hs3 hn1 hn2 hn3
  have hscaled : 11 * p ^ 3 / 64 ≤ b ^ 2 * triArea s1 s2 s3 := by
    calc
      11 * p ^ 3 / 64 ≤ b ^ 2 * (p * (3 * p - b ^ 2) / 4) :=
        area_side_lower p (b ^ 2) hp0 hblo hbhi
      _ ≤ b ^ 2 * triArea s1 s2 s3 :=
        mul_le_mul_of_nonneg_left hF (sq_nonneg b)
  have hstrict : 16 / 11 < u ^ 2 * p ^ 3 :=
    area_parameter_strict u p hu hu6 hp
  have hmul : 0 ≤ 4 * u ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg u)
  have hbad : (1 : ℝ) < 1 := by
    calc
      (1 : ℝ) = (11 / 16) * (16 / 11) := by norm_num
      _ < (11 / 16) * (u ^ 2 * p ^ 3) :=
        mul_lt_mul_of_pos_left hstrict (by norm_num)
      _ = (4 * u ^ 2) * (11 * p ^ 3 / 64) := by ring
      _ ≤ (4 * u ^ 2) * (b ^ 2 * triArea s1 s2 s3) :=
        mul_le_mul_of_nonneg_left hscaled hmul
      _ = 4 * u ^ 2 * b ^ 2 * triArea s1 s2 s3 := by ring
      _ ≤ 1 := harea
  exact (lt_irrefl (1 : ℝ)) hbad

end FourierGaps

end

end
