-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section

namespace FourierGaps

set_option autoImplicit false

private theorem gram_pair (p q t : ℝ) (hp : 0 < p)
    (h : 2 * |t| ≤ p ∧ 2 * |t| ≤ q) :
    4 * t ^ 2 ≤ p * q ∧ (p * q < 5 * t ^ 2 → 2 * p < 5 * |t|) := by
  have ht : 0 ≤ 2 * |t| := by
    linarith only [abs_nonneg t]
  constructor
  · have hm := mul_le_mul h.1 h.2 ht hp.le
    nlinarith only [hm, sq_abs t]
  · intro hlarge
    by_contra hn
    have hs : 5 * |t| ≤ 2 * p := le_of_not_gt hn
    have hp' : 0 ≤ 2 * p := by
      linarith only [hp]
    have hm := mul_le_mul hs h.2 ht hp'
    nlinarith only [hm, sq_abs t, hlarge]

theorem gram_lower (a b c x y z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hxy : 2 * |x| ≤ a ∧ 2 * |x| ≤ b)
    (hxz : 2 * |y| ≤ a ∧ 2 * |y| ≤ c)
    (hyz : 2 * |z| ≤ b ∧ 2 * |z| ≤ c)
    (ht : ∀ i j : ℝ, (i = 1 ∨ i = -1) → (j = 1 ∨ j = -1) →
      (a + b + c) / 3 ≤ a + b + c + 2 * (i * x + j * y + i * j * z)) :
    a * b * c / 32 ≤
      a * b * c + 2 * x * y * z - a * z ^ 2 - b * y ^ 2 - c * x ^ 2 := by
  -- The cyclic ordering gives one strict bound for each squared length.
  obtain ⟨hx, hxlarge⟩ := gram_pair a b x ha hxy
  obtain ⟨hy, hylarge⟩ := gram_pair c a y hc ⟨hxz.2, hxz.1⟩
  obtain ⟨hz, hzlarge⟩ := gram_pair b c z hb hyz
  have hx4 := mul_le_mul_of_nonneg_left hx hc.le
  have hy4 := mul_le_mul_of_nonneg_left hy hb.le
  have hz4 := mul_le_mul_of_nonneg_left hz ha.le
  have habc : 0 ≤ a * b * c :=
    mul_nonneg (mul_nonneg ha.le hb.le) hc.le
  by_cases hsign : 0 ≤ x * y * z
  · nlinarith only [hx4, hy4, hz4, habc, hsign]
  have hprod : -(a * b * c / 8) ≤ x * y * z := by
    have hz0 : 0 ≤ 2 * |z| := by
      linarith only [abs_nonneg z]
    have hy0 : 0 ≤ 2 * |y| := by
      linarith only [abs_nonneg y]
    have hm := mul_le_mul hxy.1 hyz.1 hz0 ha.le
    have hn := mul_le_mul hm hxz.2 hy0 (mul_nonneg ha.le hb.le)
    have habs : |x * y * z| ≤ a * b * c / 8 := by
      rw [abs_mul, abs_mul]
      nlinarith only [hn]
    exact (abs_le.mp habs).1
  -- A single improved square bound suffices.
  by_cases hsx : 5 * x ^ 2 ≤ a * b
  · have hx5 := mul_le_mul_of_nonneg_left hsx hc.le
    nlinarith only [hx5, hy4, hz4, habc, hprod]
  by_cases hsy : 5 * y ^ 2 ≤ c * a
  · have hy5 := mul_le_mul_of_nonneg_left hsy hb.le
    nlinarith only [hx4, hy5, hz4, habc, hprod]
  by_cases hsz : 5 * z ^ 2 ≤ b * c
  · have hz5 := mul_le_mul_of_nonneg_left hsz ha.le
    nlinarith only [hx4, hy4, hz5, habc, hprod]
  -- All three absolute values are now large.
  have hxa : 2 * a < 5 * |x| := hxlarge (lt_of_not_ge hsx)
  have hyc : 2 * c < 5 * |y| := hylarge (lt_of_not_ge hsy)
  have hzb : 2 * b < 5 * |z| := hzlarge (lt_of_not_ge hsz)
  -- The negative product permits all three signed terms to be nonpositive.
  have hsum : (a + b + c) / 3 ≤
      a + b + c - 2 * (|x| + |y| + |z|) := by
    rcases le_total 0 x with hxp | hxn
    · rcases le_total 0 y with hyp | hyn
      · have hzn : z ≤ 0 :=
          le_of_not_gt fun hzp =>
            hsign (mul_nonneg (mul_nonneg hxp hyp) hzp.le)
        rw [abs_of_nonneg hxp, abs_of_nonneg hyp, abs_of_nonpos hzn]
        linarith only [ht (-1) (-1) (Or.inr rfl) (Or.inr rfl)]
      · have hzp : 0 ≤ z :=
          le_of_not_gt fun hzn =>
            hsign (mul_nonneg_of_nonpos_of_nonpos
              (mul_nonpos_of_nonneg_of_nonpos hxp hyn) hzn.le)
        rw [abs_of_nonneg hxp, abs_of_nonpos hyn, abs_of_nonneg hzp]
        linarith only [ht (-1) 1 (Or.inr rfl) (Or.inl rfl)]
    · rcases le_total 0 y with hyp | hyn
      · have hzp : 0 ≤ z :=
          le_of_not_gt fun hzn =>
            hsign (mul_nonneg_of_nonpos_of_nonpos
              (mul_nonpos_of_nonpos_of_nonneg hxn hyp) hzn.le)
        rw [abs_of_nonpos hxn, abs_of_nonneg hyp, abs_of_nonneg hzp]
        linarith only [ht 1 (-1) (Or.inl rfl) (Or.inr rfl)]
      · have hzn : z ≤ 0 :=
          le_of_not_gt fun hzp =>
            hsign (mul_nonneg
              (mul_nonneg_of_nonpos_of_nonpos hxn hyn) hzp.le)
        rw [abs_of_nonpos hxn, abs_of_nonpos hyn, abs_of_nonpos hzn]
        linarith only [ht 1 1 (Or.inl rfl) (Or.inl rfl)]
  exfalso
  linarith only [ha, hb, hc, hxa, hyc, hzb, hsum]

end FourierGaps
