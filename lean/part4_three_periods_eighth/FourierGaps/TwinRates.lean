-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Twin

@[expose] public section
noncomputable section
namespace FourierGaps.Line

set_option autoImplicit false

theorem twin_rates {u b : ℝ} (hu : 2 ≤ u) (hu' : u ≤ Real.sqrt 6)
    (hb : 2*u^2*b^6 ≤ 1) :
    b^2 ≤ 1/2 ∧ u-1 < 2*Real.sqrt (1-b^2) := by
  have bound (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y)
      (hxu : x ≤ u) (hxy : 1 ≤ 2 * x ^ 2 * y ^ 3) :
      b ^ 2 ≤ y := by
    by_contra! hyb
    apply not_lt_of_ge hb
    calc
      1 ≤ 2 * x ^ 2 * y ^ 3 := hxy
      _ < 2 * x ^ 2 * (b ^ 2) ^ 3 :=
        mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ hyb hy (by norm_num : (3 : ℕ) ≠ 0))
          (by positivity)
      _ ≤ 2 * u ^ 2 * (b ^ 2) ^ 3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxu 2)
            (by norm_num))
          (by positivity)
      _ = 2 * u ^ 2 * b ^ 6 := by ring
  have hhalf : b ^ 2 ≤ 1 / 2 :=
    bound 2 (1 / 2) (by norm_num) (by norm_num) hu (by norm_num)
  refine ⟨hhalf, ?_⟩
  suffices hs : ((u - 1) / 2) ^ 2 < 1 - b ^ 2 by
    linarith only [Real.lt_sqrt_of_sq_lt hs]
  rcases le_or_gt u (12 / 5) with h | h
  · have hsq : ((u - 1) / 2) ^ 2 ≤ (7 / 10 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hu]) (by linarith only [h]) 2
    nlinarith only [hsq, hhalf]
  · have hsmall : b ^ 2 ≤ 9 / 20 :=
      bound (12 / 5) (9 / 20) (by norm_num) (by norm_num) h.le (by norm_num)
    have hu2 : u ^ 2 ≤ (Real.sqrt 6) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hu]) hu' 2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at hu2
    nlinarith only [hu2, h, hsmall]

theorem twin_windows {u h : ℝ} (hu : 2 ≤ u)
    (hh' : h ≤ 1) (hs : u-1 < 2*h) :
    ∃ W V : Window, W.c < 1 ∧ V.c < h ∧ V.a < W.a ∧ u < W.a + 2*V.a := by
  have hr : 0 < (u - 1) / 2 := by linarith only [hu]
  have hrh : (u - 1) / 2 < h := by linarith only [hs]
  obtain ⟨V, hVa, hVc⟩ := window_exists hr hrh
  have hV1 : V.a < 1 := (V.lt.trans hVc).trans_le hh'
  have hpos : 0 < max V.a (u - 2 * V.a) :=
    V.pos.trans_le (le_max_left _ _)
  have hmax : max V.a (u - 2 * V.a) < 1 :=
    max_lt_iff.mpr ⟨hV1, by linarith only [hVa]⟩
  obtain ⟨W, hWa, hWc⟩ := window_exists hpos hmax
  obtain ⟨hVW, hsum⟩ := max_lt_iff.mp hWa
  exact ⟨W, V, hWc, hVc, hVW, sub_lt_iff_lt_add.mp hsum⟩

end FourierGaps.Line
