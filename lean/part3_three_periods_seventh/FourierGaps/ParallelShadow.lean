-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Plane

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace

theorem parallel_sign {y z : E4}
    (he : ‖y‖ ^ 2 * ‖z‖ ^ 2 - ⟪y, z⟫_ℝ ^ 2 = 0) :
    ‖y - z‖ = |‖y‖ - ‖z‖| ∨ ‖y + z‖ = |‖y‖ - ‖z‖| := by
  have hs : ⟪y, z⟫_ℝ ^ 2 = (‖y‖ * ‖z‖) ^ 2 := by
    rw [mul_pow]
    exact (sub_eq_zero.mp he).symm
  have hnorm (v : E4) (hv : ‖v‖ ^ 2 = (‖y‖ - ‖z‖) ^ 2) :
      ‖v‖ = |‖y‖ - ‖z‖| := by
    rw [← Real.sqrt_sq (norm_nonneg v), hv, Real.sqrt_sq_eq_abs]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · left
    apply hnorm (y - z)
    rw [norm_sub_sq_real, h]
    ring
  · right
    apply hnorm (y + z)
    rw [norm_add_sq_real, h]
    ring

theorem parallel_smul {y z : E4} (hy : y ≠ 0)
    (he : ‖y‖ ^ 2 * ‖z‖ ^ 2 - ⟪y, z⟫_ℝ ^ 2 = 0) :
    ∃ t : ℝ, z = t • y := by
  have hy2 : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy) 2
  let t : ℝ := ⟪y, z⟫_ℝ / ‖y‖ ^ 2
  have ht : t * ‖y‖ ^ 2 = ⟪y, z⟫_ℝ :=
    div_mul_cancel₀ ⟪y, z⟫_ℝ hy2.ne'
  have hn : ‖z‖ ^ 2 = t * ⟪y, z⟫_ℝ := by
    apply mul_left_cancel₀ hy2.ne'
    rw [← mul_assoc, mul_comm (‖y‖ ^ 2) t, ht, ← sq ⟪y, z⟫_ℝ]
    exact sub_eq_zero.mp he
  have hz : ‖t • y - z‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, hn, sq t, mul_assoc t t, ht]
    ring
  exact ⟨t, (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm⟩

theorem parallel_integer_bound {y z w : E4} {k : ℤ}
    (hy : y ≠ 0) (he : z - w = (k : ℝ) • y)
    (hw : |2 * ⟪y, w⟫_ℝ| ≤ ‖y‖ ^ 2)
    (hz : ‖z‖ ≤ (1001 / 1000) * ‖y‖) :
    k = 0 ∨ k = 1 ∨ k = -1 := by
  have hy2 : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy) 2
  have htri := abs_sub ⟪y, z⟫_ℝ ⟪y, w⟫_ℝ
  rw [← inner_sub_right, he, real_inner_smul_right, real_inner_self_eq_norm_sq,
    abs_mul, abs_of_pos hy2] at htri
  have hbound : |⟪y, z⟫_ℝ| ≤ (1001 / 1000) * ‖y‖ ^ 2 := by
    calc
      |⟪y, z⟫_ℝ| ≤ ‖y‖ * ‖z‖ := abs_real_inner_le_norm y z
      _ ≤ ‖y‖ * ((1001 / 1000) * ‖y‖) :=
        mul_le_mul_of_nonneg_left hz (norm_nonneg y)
      _ = (1001 / 1000) * ‖y‖ ^ 2 := by ring
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hw
  have hk : |(k : ℝ)| < 2 := by
    apply lt_of_not_ge
    intro h
    have hmul := mul_le_mul_of_nonneg_right h hy2.le
    linarith only [hmul, htri, hbound, hw, hy2]
  obtain ⟨hl, hu⟩ := abs_lt.mp hk
  have hl' : (-2 : ℤ) < k := by exact_mod_cast hl
  have hu' : k < (2 : ℤ) := by exact_mod_cast hu
  omega

end FourierGaps
