-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 4: The width estimate

Elementary real inequalities for `√6 ≤ u ≤ √8`, `q = u / 2`, `p = 1 - u² / 16`,
`R = √p`, `C = 1 / (√3 u)`, `b ≥ R / 2`, `b² ≤ (1 / (2 u²))^(1/3) < 7 / 16`,
`c² ≤ C / b`, `0 ≤ z ≤ b / 2`, `p ≤ c² + z²`:
1. `b < 0.46` and `h₂ = √(1 - 4 b²) > 0.391 > q / 4`.
2. `h_y + h_- + h₂ / 2 > q` (`(1)` of Section 4), with `h_y > 0.60`, `h_- > 0.437`.
-/
@[expose] public section
noncomputable section
namespace HeightTransforms.Section4

set_option autoImplicit false

open Real

private lemma exists_convex_comb {a d x : ℝ} (hax : a ≤ x) (hxd : x ≤ d) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) * a + t * d := by
  by_cases had : a = d
  · refine ⟨0, by norm_num, by norm_num, ?_⟩
    have hx : x = a := by linarith
    rw [hx]
    ring
  · have hlt : a < d := lt_of_le_of_ne (hax.trans hxd) had
    have hpos : 0 < d - a := sub_pos.mpr hlt
    refine ⟨(x - a) / (d - a), div_nonneg (sub_nonneg.mpr hax) hpos.le,
      (div_le_one₀ hpos).mpr (by linarith), ?_⟩
    have hmul : (1 - (x - a) / (d - a)) * a + (x - a) / (d - a) * d =
        a + (x - a) / (d - a) * (d - a) := by ring
    rw [hmul, div_mul_cancel₀ _ hpos.ne']
    ring

private lemma convex_comb_pos {a d t : ℝ} (ha : 0 < a) (hd : 0 < d) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (1 - t) * a + t * d := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simpa using ha
  · have h1 : 0 ≤ (1 - t) * a := mul_nonneg (sub_nonneg.mpr ht1) ha.le
    have h2 : 0 < t * d := mul_pos htpos hd
    linarith

private lemma convex_comb_lt {x y m t : ℝ} (hx : x < m) (hy : y < m) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * x + t * y < m := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simpa using hx
  · have h1 : (1 - t) * x ≤ (1 - t) * m := mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr ht1)
    have h2 : t * y < t * m := mul_lt_mul_of_pos_left hy htpos
    have h3 : (1 - t) * m + t * m = m := by ring
    linarith

private lemma convex_comb_gt {x y m t : ℝ} (hx : m < x) (hy : m < y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    m < (1 - t) * x + t * y := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simpa using hx
  · have h1 : (1 - t) * m ≤ (1 - t) * x := mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr ht1)
    have h2 : t * m < t * y := mul_lt_mul_of_pos_left hy htpos
    have h3 : (1 - t) * m + t * m = m := by ring
    linarith

private lemma convex_sq {a d t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * a + t * d) ^ 2 ≤ (1 - t) * a ^ 2 + t * d ^ 2 := by
  have h0 : 0 ≤ t * (1 - t) * (a - d) ^ 2 :=
    mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg (a - d))
  have hid : (1 - t) * a ^ 2 + t * d ^ 2 - ((1 - t) * a + t * d) ^ 2 =
      t * (1 - t) * (a - d) ^ 2 := by ring
  linarith

private lemma convex_inv {a d t : ℝ} (ha : 0 < a) (hd : 0 < d) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / ((1 - t) * a + t * d) ≤ (1 - t) / a + t / d := by
  have hx : 0 < (1 - t) * a + t * d := convex_comb_pos ha hd ht0 ht1
  have had : 0 < a * d := mul_pos ha hd
  rw [div_le_iff₀ hx]
  have hnonneg : 0 ≤ t * (1 - t) * (a - d) ^ 2 :=
    mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg (a - d))
  have hcancel : ((1 - t) / a + t / d) * (a * d) = (1 - t) * d + t * a := by
    calc ((1 - t) / a + t / d) * (a * d)
        = ((1 - t) / a * a) * d + (t / d * d) * a := by ring
      _ = (1 - t) * d + t * a := by rw [div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hd.ne']
  have hineq : 1 * (a * d) ≤ (((1 - t) / a + t / d) * ((1 - t) * a + t * d)) * (a * d) := by
    have hring : (((1 - t) / a + t / d) * ((1 - t) * a + t * d)) * (a * d) =
        (((1 - t) / a + t / d) * (a * d)) * ((1 - t) * a + t * d) := by ring
    rw [hring, hcancel]
    have hid : ((1 - t) * d + t * a) * ((1 - t) * a + t * d) - 1 * (a * d) =
        t * (1 - t) * (a - d) ^ 2 := by ring
    linarith
  exact le_of_mul_le_mul_right hineq had

private lemma convex_div_const {c a d t : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hd : 0 < d)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    c / ((1 - t) * a + t * d) ≤ (1 - t) * (c / a) + t * (c / d) := by
  calc c / ((1 - t) * a + t * d)
      = c * (1 / ((1 - t) * a + t * d)) := by ring
    _ ≤ c * ((1 - t) / a + t / d) := mul_le_mul_of_nonneg_left (convex_inv ha hd ht0 ht1) hc
    _ = (1 - t) * (c / a) + t * (c / d) := by ring

private lemma concave_sqrt {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Real.sqrt x + t * Real.sqrt y ≤ Real.sqrt ((1 - t) * x + t * y) := by
  apply Real.le_sqrt_of_sq_le
  calc ((1 - t) * Real.sqrt x + t * Real.sqrt y) ^ 2
      ≤ (1 - t) * Real.sqrt x ^ 2 + t * Real.sqrt y ^ 2 := convex_sq ht0 ht1
    _ = (1 - t) * x + t * y := by rw [Real.sq_sqrt hx, Real.sq_sqrt hy]

private lemma concave_sqrt_comp {fa fd fx t : ℝ}
    (hfa : 0 ≤ fa) (hfd : 0 ≤ fd) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hf : (1 - t) * fa + t * fd ≤ fx) :
    (1 - t) * Real.sqrt fa + t * Real.sqrt fd ≤ Real.sqrt fx :=
  (concave_sqrt hfa hfd ht0 ht1).trans (Real.sqrt_le_sqrt hf)

private lemma sq_le_sq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  have h1 : 0 ≤ (y - x) * (y + x) := mul_nonneg (sub_nonneg.mpr hxy) (by linarith)
  have h2 : (y - x) * (y + x) = y ^ 2 - x ^ 2 := by ring
  linarith

private lemma sq_lt_sq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : x ^ 2 < y ^ 2 := by
  have h1 : 0 < (y - x) * (y + x) := mul_pos (sub_pos.mpr hxy) (by linarith)
  have h2 : (y - x) * (y + x) = y ^ 2 - x ^ 2 := by ring
  linarith

private lemma lt_of_sq_lt_sq_of_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra hge
  have hle : y ≤ x := by linarith
  have hsq : y ^ 2 ≤ x ^ 2 := sq_le_sq_of_nonneg hy hle
  linarith

private lemma mul_lt_mul_pos {a b c d : ℝ} (hac : a < c) (hbd : b < d) (ha : 0 < a) (hb : 0 < b) :
    a * b < c * d :=
  (mul_lt_mul_of_pos_right hac hb).trans (mul_lt_mul_of_pos_left hbd (ha.trans hac))

private lemma one_div_lt_of_gt {d d0 m : ℝ} (hd : d0 < d) (hd0 : 0 < d0) (hm : 0 < m)
    (hmd : 1 < m * d0) : 1 / d < m := by
  have hd_pos : 0 < d := hd0.trans hd
  rw [div_lt_iff₀ hd_pos]
  have hm_lt : m * d0 < m * d := mul_lt_mul_of_pos_left hd hm
  linarith

private lemma sqrt3_gt : (173205 : ℝ) / 100000 < Real.sqrt 3 := by
  apply Real.lt_sqrt_of_sq_lt
  norm_num

private lemma sqrt6_gt : (244948 : ℝ) / 100000 < Real.sqrt 6 := by
  apply Real.lt_sqrt_of_sq_lt
  norm_num

private lemma sqrt7_gt : (2645 : ℝ) / 1000 < Real.sqrt 7 := by
  apply Real.lt_sqrt_of_sq_lt
  norm_num

private lemma sqrt8_gt : (2828 : ℝ) / 1000 < Real.sqrt 8 := by
  apply Real.lt_sqrt_of_sq_lt
  norm_num

private lemma sqrt8_lt : Real.sqrt 8 < (283 : ℝ) / 100 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 283 / 100)]
  norm_num

private def widthF (u b : ℝ) : ℝ :=
  1 / (Real.sqrt 3 * u * b) + b ^ 2 / 4 + u ^ 2 / 16

private lemma widthF_lt_one_of_u {u1 u2 u b : ℝ}
    (hu1_pos : 0 < u1) (hu2_pos : 0 < u2) (hb_pos : 0 < b)
    (hlo : u1 ≤ u) (hhi : u ≤ u2)
    (hc1 : widthF u1 b < 1) (hc2 : widthF u2 b < 1) :
    widthF u b < 1 := by
  obtain ⟨t, ht0, ht1, rfl⟩ := exists_convex_comb hlo hhi
  set k := 1 / (Real.sqrt 3 * b)
  have hk : 0 ≤ k :=
    div_nonneg (by norm_num) (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hb_pos).le
  have hrew : ∀ x : ℝ, 1 / (Real.sqrt 3 * x * b) = k / x := fun x => by
    have hcomm : Real.sqrt 3 * x * b = (Real.sqrt 3 * b) * x := by ring
    rw [hcomm, ← div_div]
  have hinv : k / ((1 - t) * u1 + t * u2) ≤ (1 - t) * (k / u1) + t * (k / u2) :=
    convex_div_const hk hu1_pos hu2_pos ht0 ht1
  have hsq : ((1 - t) * u1 + t * u2) ^ 2 ≤ (1 - t) * u1 ^ 2 + t * u2 ^ 2 :=
    convex_sq ht0 ht1
  have hle : widthF ((1 - t) * u1 + t * u2) b ≤
      (1 - t) * widthF u1 b + t * widthF u2 b := by
    dsimp only [widthF]
    rw [hrew ((1 - t) * u1 + t * u2), hrew u1, hrew u2]
    have hconst : b ^ 2 / 4 = (1 - t) * (b ^ 2 / 4) + t * (b ^ 2 / 4) := by ring
    have hsq16 : ((1 - t) * u1 ^ 2 + t * u2 ^ 2) / 16 =
        (1 - t) * (u1 ^ 2 / 16) + t * (u2 ^ 2 / 16) := by ring
    have hlin : (1 - t) * (k / u1 + b ^ 2 / 4 + u1 ^ 2 / 16) +
        t * (k / u2 + b ^ 2 / 4 + u2 ^ 2 / 16) =
        ((1 - t) * (k / u1) + t * (k / u2)) +
        ((1 - t) * (b ^ 2 / 4) + t * (b ^ 2 / 4)) +
        ((1 - t) * (u1 ^ 2 / 16) + t * (u2 ^ 2 / 16)) := by ring
    linarith
  exact hle.trans_lt (convex_comb_lt hc1 hc2 ht0 ht1)

private lemma widthF_lt_one_of_b {b1 b2 u b : ℝ}
    (hb1_pos : 0 < b1) (hb2_pos : 0 < b2) (hu_pos : 0 < u)
    (hlo : b1 ≤ b) (hhi : b ≤ b2)
    (hc1 : widthF u b1 < 1) (hc2 : widthF u b2 < 1) :
    widthF u b < 1 := by
  obtain ⟨t, ht0, ht1, rfl⟩ := exists_convex_comb hlo hhi
  set k := 1 / (Real.sqrt 3 * u)
  have hk : 0 ≤ k :=
    div_nonneg (by norm_num) (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hu_pos).le
  have hrew : ∀ y : ℝ, 1 / (Real.sqrt 3 * u * y) = k / y := fun y => by
    rw [← div_div]
  have hinv : k / ((1 - t) * b1 + t * b2) ≤ (1 - t) * (k / b1) + t * (k / b2) :=
    convex_div_const hk hb1_pos hb2_pos ht0 ht1
  have hsq : ((1 - t) * b1 + t * b2) ^ 2 ≤ (1 - t) * b1 ^ 2 + t * b2 ^ 2 :=
    convex_sq ht0 ht1
  have hle : widthF u ((1 - t) * b1 + t * b2) ≤
      (1 - t) * widthF u b1 + t * widthF u b2 := by
    dsimp only [widthF]
    rw [hrew ((1 - t) * b1 + t * b2), hrew b1, hrew b2]
    have hconst : u ^ 2 / 16 = (1 - t) * (u ^ 2 / 16) + t * (u ^ 2 / 16) := by ring
    have hsq4 : ((1 - t) * b1 ^ 2 + t * b2 ^ 2) / 4 =
        (1 - t) * (b1 ^ 2 / 4) + t * (b2 ^ 2 / 4) := by ring
    have hlin : (1 - t) * (k / b1 + b1 ^ 2 / 4 + u ^ 2 / 16) +
        t * (k / b2 + b2 ^ 2 / 4 + u ^ 2 / 16) =
        ((1 - t) * (k / b1) + t * (k / b2)) +
        ((1 - t) * (b1 ^ 2 / 4) + t * (b2 ^ 2 / 4)) +
        ((1 - t) * (u ^ 2 / 16) + t * (u ^ 2 / 16)) := by ring
    linarith
  exact hle.trans_lt (convex_comb_lt hc1 hc2 ht0 ht1)

private lemma widthF_corner1 : widthF (Real.sqrt 6) (46 / 100) < 1 := by
  unfold widthF
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have h36 : (173205 / 100000 : ℝ) * (244948 / 100000) < Real.sqrt 3 * Real.sqrt 6 :=
    mul_lt_mul_pos sqrt3_gt sqrt6_gt (by norm_num) (by norm_num)
  have hd : (173205 / 100000 : ℝ) * (244948 / 100000) * (46 / 100) <
      Real.sqrt 3 * Real.sqrt 6 * (46 / 100) :=
    mul_lt_mul_of_pos_right h36 (by norm_num : (0 : ℝ) < 46 / 100)
  have hinv : 1 / (Real.sqrt 3 * Real.sqrt 6 * (46 / 100)) < (5721 : ℝ) / 10000 :=
    one_div_lt_of_gt hd (by norm_num) (by norm_num) (by norm_num)
  have hnum : (5721 : ℝ) / 10000 + (46 / 100 : ℝ) ^ 2 / 4 + 6 / 16 ≤ 1 := by norm_num
  linarith

private lemma widthF_corner2 : widthF (Real.sqrt 8) (46 / 100) < 1 := by
  unfold widthF
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  have h38 : (173205 / 100000 : ℝ) * (2828 / 1000) < Real.sqrt 3 * Real.sqrt 8 :=
    mul_lt_mul_pos sqrt3_gt sqrt8_gt (by norm_num) (by norm_num)
  have hd : (173205 / 100000 : ℝ) * (2828 / 1000) * (46 / 100) <
      Real.sqrt 3 * Real.sqrt 8 * (46 / 100) :=
    mul_lt_mul_of_pos_right h38 (by norm_num : (0 : ℝ) < 46 / 100)
  have hinv : 1 / (Real.sqrt 3 * Real.sqrt 8 * (46 / 100)) < (4471 : ℝ) / 10000 :=
    one_div_lt_of_gt hd (by norm_num) (by norm_num) (by norm_num)
  have hnum : (4471 : ℝ) / 10000 + (46 / 100 : ℝ) ^ 2 / 4 + 8 / 16 ≤ 1 := by norm_num
  linarith

private lemma widthF_corner3 : widthF (Real.sqrt 6) (Real.sqrt 7 / 4) < 1 := by
  unfold widthF
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have hb2 : (Real.sqrt 7 / 4) ^ 2 / 4 = 7 / 64 := by
    have h1 : (Real.sqrt 7 / 4) ^ 2 / 4 = Real.sqrt 7 ^ 2 / 64 := by ring
    rw [h1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
  rw [hb2]
  have h36 : (173205 / 100000 : ℝ) * (244948 / 100000) < Real.sqrt 3 * Real.sqrt 6 :=
    mul_lt_mul_pos sqrt3_gt sqrt6_gt (by norm_num) (by norm_num)
  have h7 : (2645 / 1000 : ℝ) / 4 < Real.sqrt 7 / 4 := by
    have hs7 : (2645 : ℝ) / 1000 < Real.sqrt 7 := sqrt7_gt
    linarith
  have hd : (173205 / 100000 : ℝ) * (244948 / 100000) * ((2645 / 1000 : ℝ) / 4) <
      Real.sqrt 3 * Real.sqrt 6 * (Real.sqrt 7 / 4) :=
    mul_lt_mul_pos h36 h7 (by norm_num) (by norm_num)
  have hinv : 1 / (Real.sqrt 3 * Real.sqrt 6 * (Real.sqrt 7 / 4)) < (33 : ℝ) / 64 :=
    one_div_lt_of_gt hd (by norm_num) (by norm_num) (by norm_num)
  have hnum : (33 : ℝ) / 64 + 7 / 64 + 6 / 16 ≤ 1 := by norm_num
  linarith

private lemma widthF_corner4 : widthF (Real.sqrt 8) (Real.sqrt 7 / 4) < 1 := by
  unfold widthF
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  have hb2 : (Real.sqrt 7 / 4) ^ 2 / 4 = 7 / 64 := by
    have h1 : (Real.sqrt 7 / 4) ^ 2 / 4 = Real.sqrt 7 ^ 2 / 64 := by ring
    rw [h1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
  rw [hb2]
  have h38 : (173205 / 100000 : ℝ) * (2828 / 1000) < Real.sqrt 3 * Real.sqrt 8 :=
    mul_lt_mul_pos sqrt3_gt sqrt8_gt (by norm_num) (by norm_num)
  have h7 : (2645 / 1000 : ℝ) / 4 < Real.sqrt 7 / 4 := by
    have hs7 : (2645 : ℝ) / 1000 < Real.sqrt 7 := sqrt7_gt
    linarith
  have hd : (173205 / 100000 : ℝ) * (2828 / 1000) * ((2645 / 1000 : ℝ) / 4) <
      Real.sqrt 3 * Real.sqrt 8 * (Real.sqrt 7 / 4) :=
    mul_lt_mul_pos h38 h7 (by norm_num) (by norm_num)
  have hinv : 1 / (Real.sqrt 3 * Real.sqrt 8 * (Real.sqrt 7 / 4)) < (25 : ℝ) / 64 :=
    one_div_lt_of_gt hd (by norm_num) (by norm_num) (by norm_num)
  have hnum : (25 : ℝ) / 64 + 7 / 64 + 8 / 16 ≤ 1 := by norm_num
  linarith

/-- `p ≤ C / b + b² / 4` together with `b ≤ √7 / 4` forces `b < 0.46` on `[√6, √8]`. -/
theorem width_b_lt_46 {u b : ℝ}
    (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8)
    (hb0 : 0 < b) (hb_top : b ^ 2 ≤ 7 / 16)
    (hp : 1 - u ^ 2 / 16 ≤ 1 / (Real.sqrt 3 * u * b) + b ^ 2 / 4) :
    b < 46 / 100 := by
  have _hb : 0 ≤ b * b := mul_nonneg hb0.le hb0.le
  by_contra hge
  have hb_lo : (46 : ℝ) / 100 ≤ b := by linarith
  have h4b : (4 * b) ^ 2 ≤ 7 := by
    have h1 : (4 * b) ^ 2 = 16 * b ^ 2 := by ring
    linarith
  have h4b_le : 4 * b ≤ Real.sqrt 7 := Real.le_sqrt_of_sq_le h4b
  have hb_hi : b ≤ Real.sqrt 7 / 4 := by linarith
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)
  have hs8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)
  have hs7_pos : 0 < Real.sqrt 7 / 4 :=
    div_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)) (by norm_num : (0 : ℝ) < 4)
  have hu_pos : 0 < u := hs6_pos.trans_le hu1
  have hu_b1 : widthF u (46 / 100) < 1 :=
    widthF_lt_one_of_u hs6_pos hs8_pos (by norm_num : (0 : ℝ) < 46 / 100) hu1 hu2
      widthF_corner1 widthF_corner2
  have hu_b2 : widthF u (Real.sqrt 7 / 4) < 1 :=
    widthF_lt_one_of_u hs6_pos hs8_pos hs7_pos hu1 hu2
      widthF_corner3 widthF_corner4
  have hub : widthF u b < 1 :=
    widthF_lt_one_of_b (by norm_num : (0 : ℝ) < 46 / 100) hs7_pos hu_pos hb_lo hb_hi
      hu_b1 hu_b2
  unfold widthF at hub
  linarith

/-- For `b < 0.46` and `u ≤ √8`, `√(1 - 4 b²) > 0.391 > u / 8 = q / 4`. -/
theorem width_h2_gt_q4 {u b : ℝ}
    (hu2 : u ≤ Real.sqrt 8) (hb0 : 0 ≤ b) (hb : b < 46 / 100) :
    u / 8 < Real.sqrt (1 - 4 * b ^ 2) ∧ (391 : ℝ) / 1000 < Real.sqrt (1 - 4 * b ^ 2) := by
  have hb2 : b ^ 2 < (46 / 100 : ℝ) ^ 2 := sq_lt_sq_of_nonneg hb0 hb
  have h391 : (391 : ℝ) / 1000 < Real.sqrt (1 - 4 * b ^ 2) := by
    apply Real.lt_sqrt_of_sq_lt
    have hnum : ((391 : ℝ) / 1000) ^ 2 < 1 - 4 * (46 / 100 : ℝ) ^ 2 := by norm_num
    linarith
  have hs8 : Real.sqrt 8 < 3128 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3128 / 1000)]
    norm_num
  have hu8 : u / 8 < (391 : ℝ) / 1000 := by linarith
  exact ⟨hu8.trans h391, h391⟩

private lemma width_u_sq_bounds {u : ℝ} (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8) :
    6 ≤ u ^ 2 ∧ u ^ 2 ≤ 8 := by
  have hs6_nonneg : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  have hu_nonneg : 0 ≤ u := hs6_nonneg.trans hu1
  have h1 : Real.sqrt 6 ^ 2 ≤ u ^ 2 := sq_le_sq_of_nonneg hs6_nonneg hu1
  have h2 : u ^ 2 ≤ Real.sqrt 8 ^ 2 := sq_le_sq_of_nonneg hu_nonneg hu2
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at h1
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] at h2
  exact ⟨h1, h2⟩

private lemma width_Cb0_lt {u : ℝ} (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8) :
    1 / (Real.sqrt 3 * u * (Real.sqrt (1 - u ^ 2 / 16) / 2)) < 597 / 1000 := by
  obtain ⟨hu_lo, hu_hi⟩ := width_u_sq_bounds hu1 hu2
  have hp_pos : 0 < 1 - u ^ 2 / 16 := by linarith
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)
  have hu_pos : 0 < u := hs6_pos.trans_le hu1
  have hb0_pos : 0 < Real.sqrt (1 - u ^ 2 / 16) / 2 :=
    div_pos (Real.sqrt_pos.mpr hp_pos) (by norm_num : (0 : ℝ) < 2)
  set D := Real.sqrt 3 * u * (Real.sqrt (1 - u ^ 2 / 16) / 2)
  have hD_pos : 0 < D :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hu_pos) hb0_pos
  have hprod : (15 : ℝ) / 4 ≤ u ^ 2 * (1 - u ^ 2 / 16) := by
    have hfac : 0 ≤ (u ^ 2 - 6) * (10 - u ^ 2) := mul_nonneg (by linarith) (by linarith)
    have hid : u ^ 2 * (1 - u ^ 2 / 16) - 15 / 4 = (u ^ 2 - 6) * (10 - u ^ 2) / 16 := by ring
    linarith
  have hD_sq : (45 : ℝ) / 16 ≤ D ^ 2 := by
    have h1 : D ^ 2 = Real.sqrt 3 ^ 2 * u ^ 2 * Real.sqrt (1 - u ^ 2 / 16) ^ 2 / 4 := by ring
    rw [h1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hp_pos.le]
    have h2 : 3 * u ^ 2 * (1 - u ^ 2 / 16) / 4 = (3 / 4 : ℝ) * (u ^ 2 * (1 - u ^ 2 / 16)) := by
      ring
    linarith
  have hsq_lt : ((1000 : ℝ) / 597) ^ 2 < D ^ 2 :=
    lt_of_lt_of_le (by norm_num : ((1000 : ℝ) / 597) ^ 2 < 45 / 16) hD_sq
  have hD_gt : (1000 : ℝ) / 597 < D := lt_of_sq_lt_sq_of_nonneg hD_pos.le hsq_lt
  rw [div_lt_iff₀ hD_pos]
  linarith

private lemma width_Cb1_lt {u : ℝ} (hu1 : Real.sqrt 6 ≤ u) :
    1 / (Real.sqrt 3 * u * (46 / 100)) < 5125 / 10000 := by
  have h36 : (173205 / 100000 : ℝ) * (244948 / 100000) < Real.sqrt 3 * Real.sqrt 6 :=
    mul_lt_mul_pos sqrt3_gt sqrt6_gt (by norm_num) (by norm_num)
  have h3u : Real.sqrt 3 * Real.sqrt 6 ≤ Real.sqrt 3 * u :=
    mul_le_mul_of_nonneg_left hu1 (Real.sqrt_nonneg 3)
  have hd : (173205 / 100000 : ℝ) * (244948 / 100000) * (46 / 100) <
      Real.sqrt 3 * u * (46 / 100) :=
    mul_lt_mul_of_pos_right (h36.trans_le h3u) (by norm_num : (0 : ℝ) < 46 / 100)
  exact one_div_lt_of_gt hd (by norm_num) (by norm_num) (by norm_num)

private lemma width_hy_aux {u b : ℝ}
    (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8)
    (hb_lo : Real.sqrt (1 - u ^ 2 / 16) / 2 ≤ b) (hb_hi : b ≤ 46 / 100) :
    1 / (Real.sqrt 3 * u * b) + b ^ 2 / 4 < 64 / 100 := by
  obtain ⟨hu_lo, hu_hi⟩ := width_u_sq_bounds hu1 hu2
  have hp_pos : 0 < 1 - u ^ 2 / 16 := by linarith
  set b0 := Real.sqrt (1 - u ^ 2 / 16) / 2
  have hb0_pos : 0 < b0 :=
    div_pos (Real.sqrt_pos.mpr hp_pos) (by norm_num : (0 : ℝ) < 2)
  have hu_pos : 0 < u :=
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).trans_le hu1
  obtain ⟨t, ht0, ht1, rfl⟩ := exists_convex_comb hb_lo hb_hi
  set C := 1 / (Real.sqrt 3 * u)
  have hC : 0 ≤ C :=
    div_nonneg (by norm_num) (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hu_pos).le
  have hrew : ∀ y : ℝ, 1 / (Real.sqrt 3 * u * y) = C / y := fun y => by
    rw [← div_div]
  have hCb0 : C / b0 < 597 / 1000 := by
    rw [← hrew b0]
    exact width_Cb0_lt hu1 hu2
  have hCb1 : C / (46 / 100) < 5125 / 10000 := by
    rw [← hrew (46 / 100)]
    exact width_Cb1_lt hu1
  have hb0_sq : b0 ^ 2 / 4 ≤ 5 / 128 := by
    have h1 : b0 ^ 2 / 4 = Real.sqrt (1 - u ^ 2 / 16) ^ 2 / 16 := by ring
    rw [h1, Real.sq_sqrt hp_pos.le]
    linarith
  have he0 : C / b0 + b0 ^ 2 / 4 < 64 / 100 := by linarith
  have he1 : C / (46 / 100) + (46 / 100 : ℝ) ^ 2 / 4 < 64 / 100 := by
    have hnum : (5125 : ℝ) / 10000 + (46 / 100 : ℝ) ^ 2 / 4 < 64 / 100 := by norm_num
    linarith
  have hinv : C / ((1 - t) * b0 + t * (46 / 100)) ≤
      (1 - t) * (C / b0) + t * (C / (46 / 100)) :=
    convex_div_const hC hb0_pos (by norm_num : (0 : ℝ) < 46 / 100) ht0 ht1
  have hsq : ((1 - t) * b0 + t * (46 / 100)) ^ 2 ≤
      (1 - t) * b0 ^ 2 + t * (46 / 100 : ℝ) ^ 2 :=
    convex_sq ht0 ht1
  rw [hrew ((1 - t) * b0 + t * (46 / 100))]
  have hle : C / ((1 - t) * b0 + t * (46 / 100)) + ((1 - t) * b0 + t * (46 / 100)) ^ 2 / 4 ≤
      (1 - t) * (C / b0 + b0 ^ 2 / 4) + t * (C / (46 / 100) + (46 / 100 : ℝ) ^ 2 / 4) := by
    have hsq4 : ((1 - t) * b0 ^ 2 + t * (46 / 100 : ℝ) ^ 2) / 4 =
        (1 - t) * (b0 ^ 2 / 4) + t * ((46 / 100 : ℝ) ^ 2 / 4) := by ring
    have hlin : (1 - t) * (C / b0 + b0 ^ 2 / 4) +
        t * (C / (46 / 100) + (46 / 100 : ℝ) ^ 2 / 4) =
        ((1 - t) * (C / b0) + t * (C / (46 / 100))) +
        ((1 - t) * (b0 ^ 2 / 4) + t * ((46 / 100 : ℝ) ^ 2 / 4)) := by ring
    linarith
  exact hle.trans_lt (convex_comb_lt he0 he1 ht0 ht1)

private lemma width_z_min {A b z : ℝ} (hb : 0 < b) (hbA : b ^ 2 ≤ A)
    (hz0 : 0 ≤ z) (hzb : z ≤ b) :
    Real.sqrt A + Real.sqrt (A - b ^ 2) ≤
      Real.sqrt (A - z ^ 2) + Real.sqrt (A - (b - z) ^ 2) := by
  have hA : 0 ≤ A := (sq_nonneg b).trans hbA
  have hAb : 0 ≤ A - b ^ 2 := sub_nonneg.mpr hbA
  set t := z / b
  have ht0 : 0 ≤ t := div_nonneg hz0 hb.le
  have ht1 : t ≤ 1 := (div_le_one₀ hb).mpr hzb
  have htb : t * b = z := div_mul_cancel₀ z hb.ne'
  have hzb_nonneg : 0 ≤ z * (b - z) := mul_nonneg hz0 (sub_nonneg.mpr hzb)
  have htb2 : t * b ^ 2 = z * b := by
    calc t * b ^ 2 = (t * b) * b := by ring
      _ = z * b := by rw [htb]
  have hf1 : (1 - t) * A + t * (A - b ^ 2) ≤ A - z ^ 2 := by
    have hid : (A - z ^ 2) - ((1 - t) * A + t * (A - b ^ 2)) = t * b ^ 2 - z ^ 2 := by ring
    rw [htb2] at hid
    have hid2 : z * b - z ^ 2 = z * (b - z) := by ring
    linarith
  have hf2 : (1 - (1 - t)) * A + (1 - t) * (A - b ^ 2) ≤ A - (b - z) ^ 2 := by
    have hid : (A - (b - z) ^ 2) - ((1 - (1 - t)) * A + (1 - t) * (A - b ^ 2)) =
        b ^ 2 - t * b ^ 2 - (b - z) ^ 2 := by ring
    rw [htb2] at hid
    have hid2 : b ^ 2 - z * b - (b - z) ^ 2 = z * (b - z) := by ring
    linarith
  have hs1 : (1 - t) * Real.sqrt A + t * Real.sqrt (A - b ^ 2) ≤ Real.sqrt (A - z ^ 2) :=
    concave_sqrt_comp hA hAb ht0 ht1 hf1
  have hs2 : (1 - (1 - t)) * Real.sqrt A + (1 - t) * Real.sqrt (A - b ^ 2) ≤
      Real.sqrt (A - (b - z) ^ 2) :=
    concave_sqrt_comp hA hAb (sub_nonneg.mpr ht1) (by linarith) hf2
  have hsum : ((1 - t) * Real.sqrt A + t * Real.sqrt (A - b ^ 2)) +
      ((1 - (1 - t)) * Real.sqrt A + (1 - t) * Real.sqrt (A - b ^ 2)) =
      Real.sqrt A + Real.sqrt (A - b ^ 2) := by ring
  linarith

private lemma width_g_gt {u b : ℝ}
    (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8)
    (hb_lo : Real.sqrt (1 - u ^ 2 / 16) / 2 ≤ b) (hb_hi : b ≤ 46 / 100) :
    (1415 : ℝ) / 1000 <
      Real.sqrt (1 - 1 / (Real.sqrt 3 * u * b)) +
      Real.sqrt (1 - 1 / (Real.sqrt 3 * u * b) - b ^ 2) +
      (1 / 2 : ℝ) * Real.sqrt (1 - 4 * b ^ 2) := by
  obtain ⟨hu_lo, hu_hi⟩ := width_u_sq_bounds hu1 hu2
  have hp_pos : 0 < 1 - u ^ 2 / 16 := by linarith
  set b0 := Real.sqrt (1 - u ^ 2 / 16) / 2
  have hb0_pos : 0 < b0 :=
    div_pos (Real.sqrt_pos.mpr hp_pos) (by norm_num : (0 : ℝ) < 2)
  set C := 1 / (Real.sqrt 3 * u)
  have hu_pos : 0 < u :=
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).trans_le hu1
  have hC : 0 ≤ C :=
    div_nonneg (by norm_num) (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hu_pos).le
  have hrew : ∀ y : ℝ, 1 / (Real.sqrt 3 * u * y) = C / y := fun y => by
    rw [← div_div]
  have hCb0 : C / b0 < 597 / 1000 := by
    rw [← hrew b0]
    exact width_Cb0_lt hu1 hu2
  have hCb1 : C / (46 / 100) < 5125 / 10000 := by
    rw [← hrew (46 / 100)]
    exact width_Cb1_lt hu1
  have hb0_sq_eq : b0 ^ 2 = (1 - u ^ 2 / 16) / 4 := by
    have h1 : b0 ^ 2 = Real.sqrt (1 - u ^ 2 / 16) ^ 2 / 4 := by ring
    rw [h1, Real.sq_sqrt hp_pos.le]
  have hb0_sq_le : b0 ^ 2 ≤ 5 / 32 := by linarith
  have hg0_1 : (634 : ℝ) / 1000 < Real.sqrt (1 - C / b0) := by
    apply Real.lt_sqrt_of_sq_lt
    have hnum : ((634 : ℝ) / 1000) ^ 2 < 1 - 597 / 1000 := by norm_num
    linarith
  have hg0_2 : (496 : ℝ) / 1000 < Real.sqrt (1 - C / b0 - b0 ^ 2) := by
    apply Real.lt_sqrt_of_sq_lt
    have hnum : ((496 : ℝ) / 1000) ^ 2 < 1 - 597 / 1000 - 5 / 32 := by norm_num
    linarith
  have hg0_3 : (612 : ℝ) / 1000 < Real.sqrt (1 - 4 * b0 ^ 2) := by
    apply Real.lt_sqrt_of_sq_lt
    have hnum : ((612 : ℝ) / 1000) ^ 2 < 6 / 16 := by norm_num
    linarith
  have hg0 : (1415 : ℝ) / 1000 <
      Real.sqrt (1 - C / b0) + Real.sqrt (1 - C / b0 - b0 ^ 2) +
      (1 / 2 : ℝ) * Real.sqrt (1 - 4 * b0 ^ 2) := by linarith
  have hg1_1 : (698 : ℝ) / 1000 < Real.sqrt (1 - C / (46 / 100)) := by
    apply Real.lt_sqrt_of_sq_lt
    have hnum : ((698 : ℝ) / 1000) ^ 2 < 1 - 5125 / 10000 := by norm_num
    linarith
  have hg1_2 : (525 : ℝ) / 1000 < Real.sqrt (1 - C / (46 / 100) - (46 / 100 : ℝ) ^ 2) := by
    apply Real.lt_sqrt_of_sq_lt
    have hnum : ((525 : ℝ) / 1000) ^ 2 < 1 - 5125 / 10000 - (46 / 100 : ℝ) ^ 2 := by norm_num
    linarith
  have hg1_3 : (390 : ℝ) / 1000 < Real.sqrt (1 - 4 * (46 / 100 : ℝ) ^ 2) := by
    apply Real.lt_sqrt_of_sq_lt
    norm_num
  have hg1 : (1415 : ℝ) / 1000 <
      Real.sqrt (1 - C / (46 / 100)) + Real.sqrt (1 - C / (46 / 100) - (46 / 100 : ℝ) ^ 2) +
      (1 / 2 : ℝ) * Real.sqrt (1 - 4 * (46 / 100 : ℝ) ^ 2) := by linarith
  obtain ⟨t, ht0, ht1, rfl⟩ := exists_convex_comb hb_lo hb_hi
  rw [hrew ((1 - t) * b0 + t * (46 / 100))]
  have hinv : C / ((1 - t) * b0 + t * (46 / 100)) ≤
      (1 - t) * (C / b0) + t * (C / (46 / 100)) :=
    convex_div_const hC hb0_pos (by norm_num : (0 : ℝ) < 46 / 100) ht0 ht1
  have hsq : ((1 - t) * b0 + t * (46 / 100)) ^ 2 ≤
      (1 - t) * b0 ^ 2 + t * (46 / 100 : ℝ) ^ 2 :=
    convex_sq ht0 ht1
  have hc1 : (1 - t) * Real.sqrt (1 - C / b0) + t * Real.sqrt (1 - C / (46 / 100)) ≤
      Real.sqrt (1 - C / ((1 - t) * b0 + t * (46 / 100))) := by
    refine concave_sqrt_comp (by linarith) (by linarith) ht0 ht1 ?_
    have hlin : (1 - t) * (1 - C / b0) + t * (1 - C / (46 / 100)) =
        1 - ((1 - t) * (C / b0) + t * (C / (46 / 100))) := by ring
    linarith
  have hc2 : (1 - t) * Real.sqrt (1 - C / b0 - b0 ^ 2) +
      t * Real.sqrt (1 - C / (46 / 100) - (46 / 100 : ℝ) ^ 2) ≤
      Real.sqrt (1 - C / ((1 - t) * b0 + t * (46 / 100)) -
        ((1 - t) * b0 + t * (46 / 100)) ^ 2) := by
    refine concave_sqrt_comp (by linarith) (by
      have hnum : (0 : ℝ) ≤ 1 - 5125 / 10000 - (46 / 100 : ℝ) ^ 2 := by norm_num
      linarith) ht0 ht1 ?_
    have hlin : (1 - t) * (1 - C / b0 - b0 ^ 2) +
        t * (1 - C / (46 / 100) - (46 / 100 : ℝ) ^ 2) =
        1 - ((1 - t) * (C / b0) + t * (C / (46 / 100))) -
          ((1 - t) * b0 ^ 2 + t * (46 / 100 : ℝ) ^ 2) := by ring
    linarith
  have hc3 : (1 - t) * Real.sqrt (1 - 4 * b0 ^ 2) +
      t * Real.sqrt (1 - 4 * (46 / 100 : ℝ) ^ 2) ≤
      Real.sqrt (1 - 4 * ((1 - t) * b0 + t * (46 / 100)) ^ 2) := by
    refine concave_sqrt_comp (by linarith) (by norm_num) ht0 ht1 ?_
    have hlin : (1 - t) * (1 - 4 * b0 ^ 2) + t * (1 - 4 * (46 / 100 : ℝ) ^ 2) =
        1 - 4 * ((1 - t) * b0 ^ 2 + t * (46 / 100 : ℝ) ^ 2) := by ring
    linarith
  have hcomb : (1 - t) * (Real.sqrt (1 - C / b0) + Real.sqrt (1 - C / b0 - b0 ^ 2) +
        (1 / 2 : ℝ) * Real.sqrt (1 - 4 * b0 ^ 2)) +
      t * (Real.sqrt (1 - C / (46 / 100)) +
        Real.sqrt (1 - C / (46 / 100) - (46 / 100 : ℝ) ^ 2) +
        (1 / 2 : ℝ) * Real.sqrt (1 - 4 * (46 / 100 : ℝ) ^ 2)) ≤
      Real.sqrt (1 - C / ((1 - t) * b0 + t * (46 / 100))) +
      Real.sqrt (1 - C / ((1 - t) * b0 + t * (46 / 100)) -
        ((1 - t) * b0 + t * (46 / 100)) ^ 2) +
      (1 / 2 : ℝ) * Real.sqrt (1 - 4 * ((1 - t) * b0 + t * (46 / 100)) ^ 2) := by
    have hlin : (1 - t) * (Real.sqrt (1 - C / b0) + Real.sqrt (1 - C / b0 - b0 ^ 2) +
          (1 / 2 : ℝ) * Real.sqrt (1 - 4 * b0 ^ 2)) +
        t * (Real.sqrt (1 - C / (46 / 100)) +
          Real.sqrt (1 - C / (46 / 100) - (46 / 100 : ℝ) ^ 2) +
          (1 / 2 : ℝ) * Real.sqrt (1 - 4 * (46 / 100 : ℝ) ^ 2)) =
        ((1 - t) * Real.sqrt (1 - C / b0) + t * Real.sqrt (1 - C / (46 / 100))) +
        ((1 - t) * Real.sqrt (1 - C / b0 - b0 ^ 2) +
          t * Real.sqrt (1 - C / (46 / 100) - (46 / 100 : ℝ) ^ 2)) +
        (1 / 2 : ℝ) * ((1 - t) * Real.sqrt (1 - 4 * b0 ^ 2) +
          t * Real.sqrt (1 - 4 * (46 / 100 : ℝ) ^ 2)) := by ring
    linarith
  exact (convex_comb_gt hg0 hg1 ht0 ht1).trans_le hcomb

/-- Essential width bound `(1)` of Section 4:
`√(1 - (c² + z²)) + √(1 - (c² + (b - z)²)) + (1/2) √(1 - 4 b²) > u / 2`
together with `c² + z² < 1`, `c² + (b - z)² < 1`, and `√(1 - (c² + z²)) > 0.60`. -/
theorem width_essential_bound {u b c z : ℝ}
    (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8)
    (hb_lo : Real.sqrt (1 - u ^ 2 / 16) / 2 ≤ b)
    (hb_hi : b < 46 / 100)
    (hc0 : 0 ≤ c) (hc_hi : c ^ 2 ≤ 1 / (Real.sqrt 3 * u * b))
    (hz0 : 0 ≤ z) (hz_hi : z ≤ b / 2) :
    c ^ 2 + z ^ 2 < 1 ∧
    c ^ 2 + (b - z) ^ 2 < 1 ∧
    (60 : ℝ) / 100 < Real.sqrt (1 - (c ^ 2 + z ^ 2)) ∧
    u / 2 < Real.sqrt (1 - (c ^ 2 + z ^ 2)) +
            Real.sqrt (1 - (c ^ 2 + (b - z) ^ 2)) +
            (1 / 2 : ℝ) * Real.sqrt (1 - 4 * b ^ 2) := by
  have _hc : 0 ≤ c * c := mul_nonneg hc0 hc0
  obtain ⟨_, hu_hi⟩ := width_u_sq_bounds hu1 hu2
  have hp_pos : 0 < 1 - u ^ 2 / 16 := by linarith
  set b0 := Real.sqrt (1 - u ^ 2 / 16) / 2
  have hb0_pos : 0 < b0 :=
    div_pos (Real.sqrt_pos.mpr hp_pos) (by norm_num : (0 : ℝ) < 2)
  have hb_pos : 0 < b := hb0_pos.trans_le hb_lo
  have hu_pos : 0 < u :=
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).trans_le hu1
  have hD0_pos : 0 < Real.sqrt 3 * u * b0 :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hu_pos) hb0_pos
  have hD_le : Real.sqrt 3 * u * b0 ≤ Real.sqrt 3 * u * b :=
    mul_le_mul_of_nonneg_left hb_lo
      (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hu_pos).le
  have hCb_lt : 1 / (Real.sqrt 3 * u * b) < 597 / 1000 :=
    (one_div_le_one_div_of_le hD0_pos hD_le).trans_lt (width_Cb0_lt hu1 hu2)
  have hzb : z ≤ b := by linarith
  have hz_sq : z ^ 2 ≤ b ^ 2 / 4 := by
    have h1 : z ^ 2 ≤ (b / 2) ^ 2 := sq_le_sq_of_nonneg hz0 hz_hi
    have h2 : (b / 2) ^ 2 = b ^ 2 / 4 := by ring
    linarith
  have hbz_sq : (b - z) ^ 2 ≤ b ^ 2 :=
    sq_le_sq_of_nonneg (sub_nonneg.mpr hzb) (by linarith)
  have hb_sq_lt : b ^ 2 < (46 / 100 : ℝ) ^ 2 := sq_lt_sq_of_nonneg hb_pos.le hb_hi
  have hhy_aux : 1 / (Real.sqrt 3 * u * b) + b ^ 2 / 4 < 64 / 100 :=
    width_hy_aux hu1 hu2 hb_lo hb_hi.le
  have hcz_lt64 : c ^ 2 + z ^ 2 < 64 / 100 := by linarith
  have hconj1 : c ^ 2 + z ^ 2 < 1 := by linarith
  have hconj3 : (60 : ℝ) / 100 < Real.sqrt (1 - (c ^ 2 + z ^ 2)) := by
    apply Real.lt_sqrt_of_sq_lt
    have hnum : ((60 : ℝ) / 100) ^ 2 ≤ 1 - 64 / 100 := by norm_num
    linarith
  have hCb_b2 : 1 / (Real.sqrt 3 * u * b) + b ^ 2 < 1 := by
    have hnum : (597 : ℝ) / 1000 + (46 / 100 : ℝ) ^ 2 < 1 := by norm_num
    linarith
  have hconj2 : c ^ 2 + (b - z) ^ 2 < 1 := by linarith
  have hmono1 : Real.sqrt (1 - 1 / (Real.sqrt 3 * u * b) - z ^ 2) ≤
      Real.sqrt (1 - (c ^ 2 + z ^ 2)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hmono2 : Real.sqrt (1 - 1 / (Real.sqrt 3 * u * b) - (b - z) ^ 2) ≤
      Real.sqrt (1 - (c ^ 2 + (b - z) ^ 2)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hzmin : Real.sqrt (1 - 1 / (Real.sqrt 3 * u * b)) +
      Real.sqrt (1 - 1 / (Real.sqrt 3 * u * b) - b ^ 2) ≤
      Real.sqrt (1 - 1 / (Real.sqrt 3 * u * b) - z ^ 2) +
      Real.sqrt (1 - 1 / (Real.sqrt 3 * u * b) - (b - z) ^ 2) :=
    width_z_min hb_pos (by linarith) hz0 hzb
  have hg : (1415 : ℝ) / 1000 <
      Real.sqrt (1 - 1 / (Real.sqrt 3 * u * b)) +
      Real.sqrt (1 - 1 / (Real.sqrt 3 * u * b) - b ^ 2) +
      (1 / 2 : ℝ) * Real.sqrt (1 - 4 * b ^ 2) :=
    width_g_gt hu1 hu2 hb_lo hb_hi.le
  have hu_half : u / 2 < (1415 : ℝ) / 1000 := by
    have hs8 : Real.sqrt 8 < (283 : ℝ) / 100 := sqrt8_lt
    linarith
  have hconj4 : u / 2 < Real.sqrt (1 - (c ^ 2 + z ^ 2)) +
      Real.sqrt (1 - (c ^ 2 + (b - z) ^ 2)) +
      (1 / 2 : ℝ) * Real.sqrt (1 - 4 * b ^ 2) := by
    linarith
  exact ⟨hconj1, hconj2, hconj3, hconj4⟩

end HeightTransforms.Section4
