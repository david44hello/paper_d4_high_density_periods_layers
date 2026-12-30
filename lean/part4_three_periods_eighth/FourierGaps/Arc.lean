-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section

namespace FourierGaps

set_option autoImplicit false

theorem arc_bounds :
    0 < 1 - (2 * Real.pi * 0.1465) ^ 2 / 8 ∧
    2 * Real.sin (Real.pi * 0.1465) <
      1 - (2 * Real.pi * 0.1465) ^ 2 / 8 := by
  rw [show (0.1465 : ℝ) = 293 / 2000 by norm_num]
  have hpi : Real.pi < 22 / 7 :=
    lt_trans Real.pi_lt_d4 (by norm_num)
  have hden : (893 : ℝ) / 1000 <
      1 - (2 * Real.pi * (293 / 2000)) ^ 2 / 8 := by
    nlinarith only [mul_self_le_mul_self Real.pi_pos.le hpi.le]
  refine ⟨lt_trans (by norm_num) hden, lt_trans ?_ hden⟩
  -- The triple-angle identity gives a sufficiently sharp polynomial upper bound.
  let x : ℝ := Real.pi * (293 / 2000) / 3
  have hx : 0 ≤ x := by
    dsimp [x]
    positivity
  have hxpi : x ≤ Real.pi := by
    dsimp [x]
    linarith only [Real.pi_pos]
  have hs₀ : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx hxpi
  have hs : Real.sin x ≤ 307 / 2000 := by
    apply le_trans (Real.sin_le hx)
    dsimp [x]
    linarith only [hpi]
  have harg : Real.pi * (293 / 2000) = x + x + x := by
    dsimp [x]
    ring
  have htriple : Real.sin (Real.pi * (293 / 2000)) =
      3 * Real.sin x - 4 * Real.sin x ^ 3 := by
    rw [harg, Real.sin_add, Real.sin_add, Real.cos_add]
    linear_combination 3 * Real.sin x * Real.sin_sq_add_cos_sq x
  have hfactor : 0 ≤ 3 - 4 * (Real.sin x ^ 2 +
      Real.sin x * (307 / 2000) + (307 / 2000 : ℝ) ^ 2) := by
    nlinarith only [hs, mul_self_le_mul_self hs₀ hs]
  rw [htriple]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs) hfactor]

theorem arc_no_holes (f : ℤ → ℂ) (M : ℝ)
    (hunit : ∀ n : ℤ, ‖f n‖ = 0 ∨ ‖f n‖ = 1)
    (hne : ∃ n : ℤ, f n ≠ 0)
    (hdiff : ∀ n : ℤ, ‖f (n + 1) - f n‖ ≤
      2 * Real.sin (Real.pi * 0.1465) * M)
    (hM : 0 ≤ M)
    (hderiv : M ≤ 1 + (2 * Real.pi * 0.1465) ^ 2 * M / 8) :
    ∀ n : ℤ, f n ≠ 0 := by
  have hgap : 2 * Real.sin (Real.pi * 0.1465) * M < 1 := by
    rcases eq_or_lt_of_le hM with h | h
    · rw [← h, mul_zero]
      exact zero_lt_one
    · calc
        2 * Real.sin (Real.pi * 0.1465) * M
            < (1 - (2 * Real.pi * 0.1465) ^ 2 / 8) * M :=
          mul_lt_mul_of_pos_right arc_bounds.2 h
        _ = M - (2 * Real.pi * 0.1465) ^ 2 * M / 8 := by ring
        _ ≤ 1 := sub_le_iff_le_add.mpr hderiv
  have hsmall (n : ℤ) (h : ‖f n‖ < 1) : f n = 0 := by
    exact norm_eq_zero.mp ((hunit n).resolve_right (ne_of_lt h))
  have hstep (n : ℤ) : f n = 0 ↔ f (n + 1) = 0 := by
    have h : ‖f (n + 1) - f n‖ < 1 :=
      lt_of_le_of_lt (hdiff n) hgap
    constructor
    · intro hz
      rw [hz, sub_zero] at h
      exact hsmall (n + 1) h
    · intro hz
      rw [hz, zero_sub, norm_neg] at h
      exact hsmall n h
  have hshift (a : ℤ) (k : ℕ) :
      f a = 0 ↔ f (a + (k : ℤ)) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (hstep (a + (k : ℤ)))
  obtain ⟨m, hm⟩ := hne
  intro n hn
  have hcommon : n + ((m - n).toNat : ℤ) =
      m + ((n - m).toNat : ℤ) := by
    omega
  have hz := (hshift n (m - n).toNat).mp hn
  rw [hcommon] at hz
  exact hm ((hshift m (n - m).toNat).mpr hz)

theorem arc_threshold :
    (1 : ℝ) / 2 - 1 / Real.sqrt 8 < 0.1465 := by
  rw [show (0.1465 : ℝ) = 293 / 2000 by norm_num]
  have hs : 0 < Real.sqrt 8 := by positivity
  have hsq : Real.sqrt 8 ^ 2 = 8 :=
    Real.sq_sqrt (by norm_num)
  have h : (707 : ℝ) / 2000 < 1 / Real.sqrt 8 := by
    apply (lt_div_iff₀ hs).mpr
    apply lt_of_not_ge
    intro hle
    have hmul := mul_self_le_mul_self zero_le_one hle
    nlinarith only [hmul, hsq]
  linarith only [h]

end FourierGaps

end

end
