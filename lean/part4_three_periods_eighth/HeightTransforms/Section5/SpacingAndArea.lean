-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame

/-!
# Section 5: Last spacing (`d > 1/2`), kernel area (`V² < 3p/16`), and sign-kernel basis bounds (`u² ≤ 8`)

Elementary real inequalities of Section 5 for `√6 ≤ u ≤ √8`, `p = 1 - u² / 16`:
1. `b² + c² < 1`, so `4p ≤ 4d² + b² + c²` gives `d > 1 / 2`.
2. `V² < 3 p / 16` where `V = b c`, `c² ≥ 3 b² / 4`, `c² ≤ 1 / (√3 u b)`, and
   `4p ≤ 4 d² + b² + c²` with `d = 1 / (2 u V)`.
3. Generalization of `FourierGaps.reduced_sign_bounds` from `u² ≤ 6` to `u² ≤ 8`:
   the reduced basis `(p, q)` of the horizontal sign kernel satisfies
   `‖p‖² < 1 - (u/2)²/16` and `‖q‖² < 1 - (u/2)²/16`.
-/
@[expose] public section
noncomputable section
namespace HeightTransforms.Section5

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Real
open scoped InnerProductSpace

/-- Section 5: `b² + 1 / (√3 u b) < 1` for `1 / √8 ≤ b ≤ √7 / 4` and `u ≥ √6`,
hence `b² + c² < 1` and `4p ≤ 4d² + b² + c²` gives `d > 1 / 2`. -/
theorem last_spacing_eighth {u b c d : ℝ}
    (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8)
    (hb_lo : 1 / Real.sqrt 8 ≤ b) (hb_hi : b ^ 2 ≤ 7 / 16)
    (hc0 : 0 ≤ c) (hc_hi : c ^ 2 ≤ 1 / (Real.sqrt 3 * u * b))
    (hd0 : 0 < d) (h4p : 4 * (1 - u ^ 2 / 16) ≤ 4 * d ^ 2 + b ^ 2 + c ^ 2) :
    b ^ 2 + c ^ 2 < 1 ∧ 1 / 2 < d := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
  have hsqrt6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)
  have hsqrt8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)
  have hu0 : 0 < u := hsqrt6.trans_le hu1
  have hb0 : 0 < b := (div_pos zero_lt_one hsqrt8).trans_le hb_lo
  have hu6 : 6 ≤ u ^ 2 := by
    have h := pow_le_pow_left₀ hsqrt6.le hu1 2
    rwa [hsq6] at h
  have hu8 : u ^ 2 ≤ 8 := by
    have h := pow_le_pow_left₀ hu0.le hu2 2
    rwa [hsq8] at h
  have hb8 : 1 / 8 ≤ b ^ 2 := by
    have h1 : 1 ≤ b * Real.sqrt 8 := (div_le_iff₀ hsqrt8).mp hb_lo
    have h2 : (1 : ℝ) ^ 2 ≤ (b * Real.sqrt 8) ^ 2 := pow_le_pow_left₀ zero_le_one h1 2
    have h3 : (b * Real.sqrt 8) ^ 2 = b ^ 2 * Real.sqrt 8 ^ 2 := by ring
    rw [h3, hsq8, one_pow] at h2
    linarith only [h2]
  have hc2_nn : 0 ≤ c ^ 2 := pow_nonneg hc0 2
  have hc_mul : c ^ 2 * (Real.sqrt 3 * u * b) ≤ 1 :=
    (le_div_iff₀ (mul_pos (mul_pos hsqrt3 hu0) hb0)).mp hc_hi
  have hc_sq : 18 * b ^ 2 * (c ^ 2) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ c ^ 2 * (Real.sqrt 3 * u * b) :=
      mul_nonneg hc2_nn (mul_nonneg (mul_nonneg hsqrt3.le hu0.le) hb0.le)
    have h1 : (c ^ 2 * (Real.sqrt 3 * u * b)) ^ 2 ≤ (1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ h0 hc_mul 2
    have hbc_nn : 0 ≤ 3 * (b ^ 2 * (c ^ 2) ^ 2) :=
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 3)
        (mul_nonneg (pow_nonneg hb0.le 2) (pow_nonneg hc2_nn 2))
    calc 18 * b ^ 2 * (c ^ 2) ^ 2
      _ = 6 * (3 * (b ^ 2 * (c ^ 2) ^ 2)) := by ring
      _ ≤ u ^ 2 * (3 * (b ^ 2 * (c ^ 2) ^ 2)) := mul_le_mul_of_nonneg_right hu6 hbc_nn
      _ = Real.sqrt 3 ^ 2 * (u ^ 2 * (b ^ 2 * (c ^ 2) ^ 2)) := by rw [hsq3]; ring
      _ = (c ^ 2 * (Real.sqrt 3 * u * b)) ^ 2 := by ring
      _ ≤ (1 : ℝ) ^ 2 := h1
      _ = 1 := by norm_num
  have hcubic_gt : 1 < 18 * b ^ 2 * (1 - b ^ 2) ^ 2 := by
    have h_lo : 0 ≤ b ^ 2 - 1 / 8 := by linarith only [hb8]
    have h_hi : 0 ≤ 7 / 16 - b ^ 2 := by linarith only [hb_hi]
    have h_k : 0 ≤ 207 / 8 - 18 * b ^ 2 := by linarith only [hb_hi]
    have h_t1 : 0 ≤ 315 / 128 * (b ^ 2 - 1 / 8) :=
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 315 / 128) h_lo
    have h_t2 : 0 ≤ (207 / 8 - 18 * b ^ 2) * (b ^ 2 - 1 / 8) * (7 / 16 - b ^ 2) :=
      mul_nonneg (mul_nonneg h_k h_lo) h_hi
    have hid : 18 * b ^ 2 * (1 - b ^ 2) ^ 2 - 1 =
        185 / 256 + 315 / 128 * (b ^ 2 - 1 / 8) +
          (207 / 8 - 18 * b ^ 2) * (b ^ 2 - 1 / 8) * (7 / 16 - b ^ 2) := by ring
    linarith only [hid, h_t1, h_t2]
  have hc_lt : c ^ 2 < 1 - b ^ 2 := by
    have h1mb : 0 ≤ 1 - b ^ 2 := by linarith only [hb_hi]
    have h18b : 0 ≤ 18 * b ^ 2 :=
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 18) (pow_nonneg hb0.le 2)
    exact (sq_lt_sq₀ hc2_nn h1mb).mp (lt_of_mul_lt_mul_left (hc_sq.trans_lt hcubic_gt) h18b)
  have hbc : b ^ 2 + c ^ 2 < 1 := by linarith only [hc_lt]
  have hd_sq : (1 / 2 : ℝ) ^ 2 < d ^ 2 := by
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    linarith only [hu8, h4p, hbc]
  exact ⟨hbc, (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hd0.le).mp hd_sq⟩

/-- Section 5 repeated-height area estimate: `V² < 3 p / 16` where `V = b * c`,
`d = 1 / (2 u V)`, `c² ≥ 3 b² / 4`, `c² ≤ 1 / (√3 u b)`, `4p ≤ 4d² + b² + c²`. -/
theorem repeated_area_eighth {u b c : ℝ}
    (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8)
    (hb0 : 0 < b) (hc0 : 0 < c)
    (hred : 3 * b ^ 2 / 4 ≤ c ^ 2)
    (hplan : c ^ 2 ≤ 1 / (Real.sqrt 3 * u * b))
    (h4p : 4 * (1 - u ^ 2 / 16) ≤ 4 * (1 / (2 * u * (b * c))) ^ 2 + b ^ 2 + c ^ 2) :
    (b * c) ^ 2 < 3 * (1 - u ^ 2 / 16) / 16 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
  have hsqrt6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)
  have hu0 : 0 < u := hsqrt6.trans_le hu1
  have hu6 : 6 ≤ u ^ 2 := by
    have h := pow_le_pow_left₀ hsqrt6.le hu1 2
    rwa [hsq6] at h
  have hu8 : u ^ 2 ≤ 8 := by
    have h := pow_le_pow_left₀ hu0.le hu2 2
    rwa [hsq8] at h
  obtain ⟨p, hp_def⟩ : ∃ p : ℝ, p = 1 - u ^ 2 / 16 := ⟨_, rfl⟩
  have hp_lo : 1 / 2 ≤ p := by linarith only [hp_def, hu8]
  have hp_hi : p ≤ 5 / 8 := by linarith only [hp_def, hu6]
  have hp0 : 0 < p := by linarith only [hp_lo]
  have hup2 : 2 ≤ u ^ 2 * p ^ 2 := by
    have h1 : 0 ≤ 8 - u ^ 2 := by linarith only [hu8]
    have h2 : 0 ≤ u ^ 2 - 6 := by linarith only [hu6]
    have h3 : 0 ≤ 18 - u ^ 2 := by linarith only [hu8]
    have h4 : 0 ≤ 44 + (u ^ 2 - 6) * (18 - u ^ 2) := by
      have h23 : 0 ≤ (u ^ 2 - 6) * (18 - u ^ 2) := mul_nonneg h2 h3
      linarith only [h23]
    have h5 : 0 ≤ (8 - u ^ 2) * (44 + (u ^ 2 - 6) * (18 - u ^ 2)) := mul_nonneg h1 h4
    have hid : 256 * (u ^ 2 * p ^ 2 - 2) =
        (8 - u ^ 2) * (44 + (u ^ 2 - 6) * (18 - u ^ 2)) := by
      rw [hp_def]
      ring
    linarith only [hid, h5]
  rw [← hp_def] at h4p ⊢
  by_contra hnot
  have hV_lo : 3 * p / 16 ≤ (b * c) ^ 2 := le_of_not_gt hnot
  obtain ⟨w, hw_def⟩ : ∃ w : ℝ, w = (b * c) ^ 2 / p := ⟨_, rfl⟩
  obtain ⟨y, hy_def⟩ : ∃ y : ℝ, y = c ^ 2 / p := ⟨_, rfl⟩
  have hw_eq : p * w = (b * c) ^ 2 := by
    rw [hw_def]
    exact mul_div_cancel₀ ((b * c) ^ 2) hp0.ne'
  have hy_eq : p * y = c ^ 2 := by
    rw [hy_def]
    exact mul_div_cancel₀ (c ^ 2) hp0.ne'
  have hy0 : 0 < y := by
    rw [hy_def]
    exact div_pos (sq_pos_of_pos hc0) hp0
  have hw_lo : 3 / 16 ≤ w := by
    refine le_of_mul_le_mul_left ?_ hp0
    calc p * (3 / 16)
      _ = 3 * p / 16 := by ring
      _ ≤ (b * c) ^ 2 := hV_lo
      _ = p * w := hw_eq.symm
  have hw0 : 0 < w := by linarith only [hw_lo]
  have hy_lo : 9 / 20 < y := by
    have h3w : 3 * w ≤ 4 * (p * y ^ 2) := by
      refine le_of_mul_le_mul_left ?_ hp0
      calc p * (3 * w)
        _ = 3 * (p * w) := by ring
        _ = 3 * (b * c) ^ 2 := by rw [hw_eq]
        _ = 4 * c ^ 2 * (3 * b ^ 2 / 4) := by ring
        _ ≤ 4 * c ^ 2 * c ^ 2 :=
          mul_le_mul_of_nonneg_left hred
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hc0.le 2))
        _ = 4 * (p * y) ^ 2 := by rw [← hy_eq]; ring
        _ = p * (4 * (p * y ^ 2)) := by ring
    have hy2 : (9 / 20 : ℝ) ^ 2 < y ^ 2 := by
      have hpy2 : p * y ^ 2 ≤ 5 / 8 * y ^ 2 :=
        mul_le_mul_of_nonneg_right hp_hi (pow_nonneg hy0.le 2)
      rw [show (9 / 20 : ℝ) ^ 2 = 81 / 400 by norm_num]
      linarith only [hw_lo, h3w, hpy2]
    exact (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 9 / 20) hy0.le).mp hy2
  have hwy : 6 * (w * y) ≤ 1 := by
    have hc_mul : c ^ 2 * (Real.sqrt 3 * u * b) ≤ 1 :=
      (le_div_iff₀ (mul_pos (mul_pos hsqrt3 hu0) hb0)).mp hplan
    have h0 : 0 ≤ c ^ 2 * (Real.sqrt 3 * u * b) :=
      mul_nonneg (pow_nonneg hc0.le 2) (mul_nonneg (mul_nonneg hsqrt3.le hu0.le) hb0.le)
    have h1 : (c ^ 2 * (Real.sqrt 3 * u * b)) ^ 2 ≤ (1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ h0 hc_mul 2
    have hwy_nn : 0 ≤ 3 * (w * y) :=
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (mul_nonneg hw0.le hy0.le)
    calc 6 * (w * y)
      _ = 2 * (3 * (w * y)) := by ring
      _ ≤ (u ^ 2 * p ^ 2) * (3 * (w * y)) := mul_le_mul_of_nonneg_right hup2 hwy_nn
      _ = Real.sqrt 3 ^ 2 * u ^ 2 * (p * y) * (p * w) := by rw [hsq3]; ring
      _ = Real.sqrt 3 ^ 2 * u ^ 2 * c ^ 2 * (b * c) ^ 2 := by rw [hy_eq, hw_eq]
      _ = (c ^ 2 * (Real.sqrt 3 * u * b)) ^ 2 := by ring
      _ ≤ (1 : ℝ) ^ 2 := h1
      _ = 1 := by norm_num
  have hw_hi : w < 10 / 27 := by
    have h6w : 0 < 6 * w := mul_pos (by norm_num : (0 : ℝ) < 6) hw0
    have h1 : (6 * w) * (9 / 20) < (6 * w) * y := mul_lt_mul_of_pos_left hy_lo h6w
    have h2 : 27 / 10 * w < 6 * (w * y) := by
      calc 27 / 10 * w
        _ = (6 * w) * (9 / 20) := by ring
        _ < (6 * w) * y := h1
        _ = 6 * (w * y) := by ring
    linarith only [h2, hwy]
  have hpoly_le : 8 * w * y ≤ y + 4 * w ^ 2 + 2 * w * y ^ 2 := by
    have hD_pos : 0 < 2 * u * (b * c) :=
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hu0) (mul_pos hb0 hc0)
    have hD_inv : 1 / (2 * u * (b * c)) * (2 * u * (b * c)) = 1 :=
      one_div_mul_cancel hD_pos.ne'
    have hM_nn : 0 ≤ (2 * u * (b * c)) ^ 2 * c ^ 2 :=
      mul_nonneg (pow_nonneg hD_pos.le 2) (pow_nonneg hc0.le 2)
    have hD2 : (2 * u * (b * c)) ^ 2 = 4 * u ^ 2 * (p * w) := by
      calc (2 * u * (b * c)) ^ 2
        _ = 4 * u ^ 2 * (b * c) ^ 2 := by ring
        _ = 4 * u ^ 2 * (p * w) := by rw [hw_eq]
    have ht_pos : 0 < u ^ 2 * p ^ 2 := by linarith only [hup2]
    have h2pt_pos : 0 < 2 * p * (u ^ 2 * p ^ 2) :=
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hp0) ht_pos
    have h_term1 : 4 * (1 / (2 * u * (b * c))) ^ 2 * ((2 * u * (b * c)) ^ 2 * c ^ 2) ≤
        2 * p * (u ^ 2 * p ^ 2) * y := by
      have h2py_nn : 0 ≤ 2 * p * y :=
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp0.le) hy0.le
      calc 4 * (1 / (2 * u * (b * c))) ^ 2 * ((2 * u * (b * c)) ^ 2 * c ^ 2)
        _ = 4 * (1 / (2 * u * (b * c)) * (2 * u * (b * c))) ^ 2 * c ^ 2 := by ring
        _ = 4 * (1 : ℝ) ^ 2 * (p * y) := by rw [hD_inv, hy_eq]
        _ = 2 * (2 * p * y) := by ring
        _ ≤ (u ^ 2 * p ^ 2) * (2 * p * y) := mul_le_mul_of_nonneg_right hup2 h2py_nn
        _ = 2 * p * (u ^ 2 * p ^ 2) * y := by ring
    have h_term2 : b ^ 2 * ((2 * u * (b * c)) ^ 2 * c ^ 2) ≤
        2 * p * (u ^ 2 * p ^ 2) * (4 * w ^ 2) := by
      have htw2_nn : 0 ≤ 4 * (u ^ 2 * p ^ 2) * w ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ht_pos.le) (pow_nonneg hw0.le 2)
      calc b ^ 2 * ((2 * u * (b * c)) ^ 2 * c ^ 2)
        _ = (2 * u * (b * c)) ^ 2 * (b * c) ^ 2 := by ring
        _ = (4 * u ^ 2 * (p * w)) * (p * w) := by rw [hD2, hw_eq]
        _ = 1 / 2 * (2 * (4 * (u ^ 2 * p ^ 2) * w ^ 2)) := by ring
        _ ≤ p * (2 * (4 * (u ^ 2 * p ^ 2) * w ^ 2)) :=
            mul_le_mul_of_nonneg_right hp_lo
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) htw2_nn)
        _ = 2 * p * (u ^ 2 * p ^ 2) * (4 * w ^ 2) := by ring
    have h_term3 : c ^ 2 * ((2 * u * (b * c)) ^ 2 * c ^ 2) =
        2 * p * (u ^ 2 * p ^ 2) * (2 * w * y ^ 2) := by
      rw [hD2, ← hy_eq]
      ring
    refine le_of_mul_le_mul_left ?_ h2pt_pos
    calc 2 * p * (u ^ 2 * p ^ 2) * (8 * w * y)
      _ = 4 * p * ((4 * u ^ 2 * (p * w)) * (p * y)) := by ring
      _ = (4 * p) * ((2 * u * (b * c)) ^ 2 * c ^ 2) := by rw [← hD2, hy_eq]
      _ ≤ (4 * (1 / (2 * u * (b * c))) ^ 2 + b ^ 2 + c ^ 2) *
            ((2 * u * (b * c)) ^ 2 * c ^ 2) :=
          mul_le_mul_of_nonneg_right h4p hM_nn
      _ = 4 * (1 / (2 * u * (b * c))) ^ 2 * ((2 * u * (b * c)) ^ 2 * c ^ 2) +
            b ^ 2 * ((2 * u * (b * c)) ^ 2 * c ^ 2) +
            c ^ 2 * ((2 * u * (b * c)) ^ 2 * c ^ 2) := by ring
      _ = 4 * (1 / (2 * u * (b * c))) ^ 2 * ((2 * u * (b * c)) ^ 2 * c ^ 2) +
            b ^ 2 * ((2 * u * (b * c)) ^ 2 * c ^ 2) +
            2 * p * (u ^ 2 * p ^ 2) * (2 * w * y ^ 2) := by rw [h_term3]
      _ ≤ 2 * p * (u ^ 2 * p ^ 2) * y +
            2 * p * (u ^ 2 * p ^ 2) * (4 * w ^ 2) +
            2 * p * (u ^ 2 * p ^ 2) * (2 * w * y ^ 2) := by
          linarith only [h_term1, h_term2]
      _ = 2 * p * (u ^ 2 * p ^ 2) * (y + 4 * w ^ 2 + 2 * w * y ^ 2) := by ring
  have h_w_lo : 0 ≤ w - 3 / 16 := by linarith only [hw_lo]
  have h_w_hi : 0 ≤ 10 / 27 - w := by linarith only [hw_hi]
  have hP1_pos : 0 < -12 * w ^ 2 + 1917 / 200 * w - 27 / 20 := by
    have ht1 : 0 ≤ 5203 / 1800 * (w - 3 / 16) :=
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 5203 / 1800) h_w_lo
    have ht2 : 0 ≤ 12 * (w - 3 / 16) * (10 / 27 - w) :=
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) h_w_lo) h_w_hi
    have hid : -12 * w ^ 2 + 1917 / 200 * w - 27 / 20 =
        81 / 3200 + 5203 / 1800 * (w - 3 / 16) +
          12 * (w - 3 / 16) * (10 / 27 - w) := by ring
    linarith only [hid, ht1, ht2]
  have hP2_pos : 0 < -72 * w ^ 3 + 24 * w - 4 := by
    have hk : 0 ≤ 72 * w + 241 / 6 := by linarith only [hw0]
    have ht1 : 0 ≤ 17087 / 2592 * (w - 3 / 16) :=
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 17087 / 2592) h_w_lo
    have ht2 : 0 ≤ (72 * w + 241 / 6) * (w - 3 / 16) * (10 / 27 - w) :=
      mul_nonneg (mul_nonneg hk h_w_lo) h_w_hi
    have hid : -72 * w ^ 3 + 24 * w - 4 =
        13 / 512 + 17087 / 2592 * (w - 3 / 16) +
          (72 * w + 241 / 6) * (w - 3 / 16) * (10 / 27 - w) := by ring
    linarith only [hid, ht1, ht2]
  have h_1m27w : 0 < 1 - 27 / 10 * w := by linarith only [hw_hi]
  have h_ym : 0 < y - 9 / 20 := by linarith only [hy_lo]
  have h_1m6wy : 0 ≤ 1 - 6 * (w * y) := by linarith only [hwy]
  have h_lhs_le :
      (1 - 27 / 10 * w) * 3 * (8 * w * y - y - 4 * w ^ 2 - 2 * w * y ^ 2) ≤ 0 := by
    have h1 : 0 ≤ (1 - 27 / 10 * w) * 3 :=
      mul_nonneg h_1m27w.le (by norm_num : (0 : ℝ) ≤ 3)
    have h2 : 0 ≤ y + 4 * w ^ 2 + 2 * w * y ^ 2 - 8 * w * y := by
      linarith only [hpoly_le]
    have h3 : 0 ≤ (1 - 27 / 10 * w) * 3 * (y + 4 * w ^ 2 + 2 * w * y ^ 2 - 8 * w * y) :=
      mul_nonneg h1 h2
    have hid : (1 - 27 / 10 * w) * 3 * (8 * w * y - y - 4 * w ^ 2 - 2 * w * y ^ 2) =
        -((1 - 27 / 10 * w) * 3 * (y + 4 * w ^ 2 + 2 * w * y ^ 2 - 8 * w * y)) := by ring
    linarith only [hid, h3]
  have h_rhs_gt :
      0 < (1 - 27 / 10 * w) * 3 * (8 * w * y - y - 4 * w ^ 2 - 2 * w * y ^ 2) := by
    have hs1 : 0 ≤ (1 - 27 / 10 * w) * (y - 9 / 20) * (1 - 6 * (w * y)) :=
      mul_nonneg (mul_nonneg h_1m27w.le h_ym.le) h_1m6wy
    have hs2 : 0 ≤ (1 - 6 * (w * y)) * (-12 * w ^ 2 + 1917 / 200 * w - 27 / 20) :=
      mul_nonneg h_1m6wy hP1_pos.le
    have hs3 : 0 < (y - 9 / 20) * (-72 * w ^ 3 + 24 * w - 4) :=
      mul_pos h_ym hP2_pos
    have hid : (1 - 27 / 10 * w) * 3 * (8 * w * y - y - 4 * w ^ 2 - 2 * w * y ^ 2) =
        (1 - 27 / 10 * w) * (y - 9 / 20) * (1 - 6 * (w * y)) +
          (1 - 6 * (w * y)) * (-12 * w ^ 2 + 1917 / 200 * w - 27 / 20) +
          (y - 9 / 20) * (-72 * w ^ 3 + 24 * w - 4) := by ring
    linarith only [hid, hs1, hs2, hs3]
  linarith only [h_lhs_le, h_rhs_gt]

/-- Generalization of `FourierGaps.reduced_sign_bounds` to `u² ≤ 8`. -/
theorem reduced_sign_bounds_eighth {p q : E4} {u : ℝ}
    (hu : 2 ≤ u) (hu8 : u ^ 2 ≤ 8) (hm : 1 - u ^ 2 / 16 ≤ ‖p‖ ^ 2)
    (hpq : ‖p‖ ≤ ‖q‖) (ha : |2 * ⟪p, q⟫_ℝ| ≤ ‖p‖ ^ 2)
    (hg : gramTwo p q < 3 * (1 - u ^ 2 / 16) / 4) :
    ‖p‖ ^ 2 < 1 - (u / 2) ^ 2 / 16 ∧ ‖q‖ ^ 2 < 1 - (u / 2) ^ 2 / 16 := by
  have hs : 0 < ‖p‖ ^ 2 := by linarith only [hm, hu8]
  have hu4 : (2 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
  have hle := pow_le_pow_left₀ (norm_nonneg p) hpq 2
  have hangle := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hangle
  unfold gramTwo at hg
  have hbound :
      ‖p‖ ^ 2 * ‖q‖ ^ 2 < 3 * (1 - u ^ 2 / 16) / 4 + (‖p‖ ^ 2) ^ 2 / 4 := by
    linarith only [hg, hangle]
  have hs1 : ‖p‖ ^ 2 ≤ 1 := by
    apply (sq_le_sq₀ hs.le zero_le_one).mp
    linarith only [hbound, mul_le_mul_of_nonneg_left hle hs.le, hu4]
  have hprod := mul_nonneg (sub_nonneg.mpr hm)
    (show 0 ≤ 3 - ‖p‖ ^ 2 by linarith only [hs1])
  have hq : ‖q‖ ^ 2 < 1 - (u / 2) ^ 2 / 16 := by
    refine lt_of_mul_lt_mul_left ?_ hs.le
    linear_combination hbound + hprod / 4
  exact ⟨hle.trans_lt hq, hq⟩

end HeightTransforms.Section5
