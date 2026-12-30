-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ReducedLift

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical

private def triDist (t : ℝ) : ℝ := min t (1 - t)

private theorem tri_fraction (r : ℝ) :
    ∃ (n : ℤ) (t : ℝ), 0 ≤ t ∧ t < 1 ∧ r + (n : ℝ) = t := by
  refine ⟨-⌊r⌋, Int.fract r, Int.fract_nonneg r, Int.fract_lt_one r, ?_⟩
  change r + ((-⌊r⌋ : ℤ) : ℝ) = r - (⌊r⌋ : ℝ)
  rw [Int.cast_neg, sub_eq_add_neg]

private theorem tri_dist_bounds {t r : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : 0 ≤ r) :
    0 ≤ triDist t * r ∧ triDist t * r ≤ r / 2 := by
  unfold triDist
  have hh : min t (1 - t) ≤ 1 / 2 := by
    linarith only [min_le_left t (1 - t), min_le_right t (1 - t)]
  refine ⟨mul_nonneg (le_min ht (sub_nonneg.mpr ht')) hr, ?_⟩
  calc
    min t (1 - t) * r ≤ 1 / 2 * r := mul_le_mul_of_nonneg_right hh hr
    _ = r / 2 := by ring

private theorem tri_dist_sum (t s : ℝ) :
    triDist t + triDist s + triDist |t - s| ≤ 1 := by
  calc
    triDist t + triDist s + triDist |t - s|
        ≤ triDist t + triDist s + |t - s| :=
      add_le_add le_rfl (min_le_left |t - s| (1 - |t - s|))
    _ ≤ 1 := by
      unfold triDist
      rcases le_total t s with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [min_le_left t (1 - t), min_le_right s (1 - s)]
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        linarith only [min_le_right t (1 - t), min_le_left s (1 - s)]

private theorem tri_shift_sq (r : ℝ) (n : ℤ) {t : ℝ}
    (ht : |r + (n : ℝ)| = t) :
    ∃ m : ℤ, (r + (m : ℝ)) ^ 2 = (triDist t) ^ 2 := by
  unfold triDist
  rcases le_total t (1 - t) with h | h
  · refine ⟨n, ?_⟩
    rw [min_eq_left h, ← ht, sq_abs]
  · rw [min_eq_right h, ← ht]
    rcases le_total 0 (r + (n : ℝ)) with hr | hr
    · refine ⟨n - 1, ?_⟩
      rw [Int.cast_sub, Int.cast_one, abs_of_nonneg hr]
      ring
    · refine ⟨n + 1, ?_⟩
      rw [Int.cast_add, Int.cast_one, abs_of_nonpos hr]
      ring

private theorem tri_lift_bound {x v : E4} {p t : ℝ} (hx : x ≠ 0)
    (hv : ∀ m : ℤ, p ≤ ‖v + (m : ℝ) • x‖ ^ 2)
    (n : ℤ) (ht : |⟪x,v⟫_ℝ / ‖x‖ ^ 2 + (n : ℝ)| = t) :
    p - (triDist t * ‖x‖) ^ 2 ≤ ‖shadow x v‖ ^ 2 := by
  have hp : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  obtain ⟨m, hm⟩ := tri_shift_sq (⟪x,v⟫_ℝ / ‖x‖ ^ 2) n ht
  have hi : ⟪x,v + (m : ℝ) • x⟫_ℝ =
      (⟪x,v⟫_ℝ / ‖x‖ ^ 2 + (m : ℝ)) * ‖x‖ ^ 2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      add_mul, div_mul_cancel₀ _ hp.ne']
  have hg := shadow_gram x (v + (m : ℝ) • x)
  rw [shadow_add, shadow_smul, shadow_self, smul_zero, add_zero,
    hi, mul_pow, hm] at hg
  apply le_of_mul_le_mul_left _ hp
  rw [hg]
  calc
    ‖x‖ ^ 2 * (p - (triDist t * ‖x‖) ^ 2)
        = ‖x‖ ^ 2 * p - (triDist t) ^ 2 * (‖x‖ ^ 2) ^ 2 := by ring
    _ ≤ ‖x‖ ^ 2 * ‖v + (m : ℝ) • x‖ ^ 2 -
        (triDist t) ^ 2 * (‖x‖ ^ 2) ^ 2 :=
      sub_le_sub (mul_le_mul_of_nonneg_left (hv m) hp.le) le_rfl

theorem tri_lifts {x y z : E4} {p : ℝ} (hx : x ≠ 0)
    (hy : ∀ m : ℤ, p ≤ ‖y+(m:ℝ) • x‖^2)
    (hz : ∀ m : ℤ, p ≤ ‖z+(m:ℝ) • x‖^2)
    (hw : ∀ m : ℤ, p ≤ ‖(y-z)+(m:ℝ) • x‖^2) :
    ∃ a b c : ℝ, (0 ≤ a ∧ a ≤ ‖x‖/2) ∧ (0 ≤ b ∧ b ≤ ‖x‖/2) ∧
      (0 ≤ c ∧ c ≤ ‖x‖/2) ∧ a+b+c ≤ ‖x‖ ∧
      p-a^2 ≤ ‖shadow x y‖^2 ∧ p-b^2 ≤ ‖shadow x z‖^2 ∧
      p-c^2 ≤ ‖shadow x (y-z)‖^2 := by
  obtain ⟨i, t, ht₀, ht₁, ht⟩ := tri_fraction (⟪x,y⟫_ℝ / ‖x‖ ^ 2)
  obtain ⟨j, s, hs₀, hs₁, hs⟩ := tri_fraction (⟪x,z⟫_ℝ / ‖x‖ ^ 2)
  have hd : |t - s| ≤ 1 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [ht₀, hs₁]
    · linarith only [hs₀, ht₁]
  refine ⟨triDist t * ‖x‖, triDist s * ‖x‖, triDist |t - s| * ‖x‖,
    tri_dist_bounds ht₀ ht₁.le (norm_nonneg x),
    tri_dist_bounds hs₀ hs₁.le (norm_nonneg x),
    tri_dist_bounds (abs_nonneg (t - s)) hd (norm_nonneg x),
    ?_, ?_, ?_, ?_⟩
  · rw [← add_mul, ← add_mul]
    exact mul_le_of_le_one_left (norm_nonneg x) (tri_dist_sum t s)
  · apply tri_lift_bound hx hy i
    rw [ht, abs_of_nonneg ht₀]
  · apply tri_lift_bound hx hz j
    rw [hs, abs_of_nonneg hs₀]
  · apply tri_lift_bound hx hw (i - j)
    rw [inner_sub_right, sub_div, Int.cast_sub, ← ht, ← hs]
    congr 1
    ring

end FourierGaps
