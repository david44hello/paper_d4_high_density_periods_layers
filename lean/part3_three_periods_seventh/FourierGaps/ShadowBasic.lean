-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Plane

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

theorem shadow_zero (x : E4) : shadow x 0 = 0 := by
  rw [shadow, inner_zero_right, zero_div, zero_smul, sub_zero]

theorem shadow_add (x y z : E4) : shadow x (y+z) = shadow x y + shadow x z := by
  unfold shadow
  rw [inner_add_right, add_div, add_smul]
  abel

theorem shadow_sub (x y z : E4) : shadow x (y-z) = shadow x y - shadow x z := by
  unfold shadow
  rw [inner_sub_right, sub_div, sub_smul]
  abel

theorem shadow_smul (x y : E4) (r : ℝ) : shadow x (r • y) = r • shadow x y := by
  unfold shadow
  rw [real_inner_smul_right, mul_div_assoc, mul_smul, smul_sub]

theorem shadow_self (x : E4) : shadow x x = 0 := by
  by_cases hx : x = 0
  · rw [hx, shadow_zero]
  · rw [shadow, real_inner_self_eq_norm_sq,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), one_smul, sub_self]

theorem shadow_neg (x y : E4) : shadow x (-y) = -shadow x y := by
  simpa only [zero_sub, shadow_zero] using shadow_sub x 0 y

private theorem shadow_coeff_mul (x y : E4) :
    (⟪x,y⟫_ℝ / ‖x‖ ^ 2) * ‖x‖ ^ 2 = ⟪x,y⟫_ℝ := by
  by_cases hx : x = 0
  · rw [hx, inner_zero_left, zero_div, zero_mul]
  · exact div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))

private theorem shadow_orthogonal (x y : E4) :
    ⟪shadow x y,x⟫_ℝ = 0 := by
  rw [real_inner_comm, shadow, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, shadow_coeff_mul, sub_self]

private theorem shadow_pythagoras (x y : E4) :
    ‖y‖ ^ 2 = ‖shadow x y‖ ^ 2 + (⟪x,y⟫_ℝ / ‖x‖ ^ 2) ^ 2 * ‖x‖ ^ 2 := by
  calc
    ‖y‖ ^ 2 = ‖shadow x y + (⟪x,y⟫_ℝ / ‖x‖ ^ 2) • x‖ ^ 2 := by
      rw [shadow, sub_add_cancel]
    _ = _ := by
      rw [norm_add_sq_real, real_inner_smul_right, shadow_orthogonal,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring

theorem shadow_gram (x y : E4) :
    ‖x‖^2 * ‖shadow x y‖^2 = ‖x‖^2 * ‖y‖^2 - ⟪x,y⟫_ℝ^2 := by
  have hs : ((⟪x,y⟫_ℝ / ‖x‖ ^ 2) * ‖x‖ ^ 2) ^ 2 = ⟪x,y⟫_ℝ ^ 2 := by
    rw [shadow_coeff_mul]
  rw [shadow_pythagoras x y, ← hs]
  ring

theorem shadow_le (x y : E4) : ‖shadow x y‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg (shadow x y)) (norm_nonneg y)).mp
  rw [shadow_pythagoras x y]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem shadow_indep {x y : E4} (hx : x ≠ 0) (hy : shadow x y ≠ 0) :
    LinearIndependent ℝ ![x,y] := by
  have hp : 0 < ‖x‖ ^ 2 * ‖shadow x y‖ ^ 2 :=
    mul_pos (pow_pos (norm_pos_iff.mpr hx) 2)
      (pow_pos (norm_pos_iff.mpr hy) 2)
  rw [shadow_gram] at hp
  apply Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ)
  rw [Matrix.det_fin_two]
  have hxy : ⟪y,x⟫_ℝ = ⟪x,y⟫_ℝ := real_inner_comm _ _
  simpa only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    real_inner_self_eq_norm_sq, hxy, sq] using hp.ne'

private theorem shadow_round (a : ℝ) :
    ∃ m : ℤ, |a + (m : ℝ)| ≤ 1 / 2 := by
  let m : ℤ := ⌊-a + 1 / 2⌋
  have hlo : (m : ℝ) ≤ -a + 1 / 2 :=
    Int.floor_le (-a + 1 / 2)
  have hhi : -a + 1 / 2 < (m : ℝ) + 1 :=
    Int.lt_floor_add_one (-a + 1 / 2)
  refine ⟨m, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hhi]
  · linarith only [hlo]

theorem reduce_along {x : E4} (hx : x ≠ 0) (y : E4) :
    ∃ m : ℤ, |2 * ⟪x,y+(m:ℝ) • x⟫_ℝ| ≤ ‖x‖^2 ∧
      ‖y+(m:ℝ) • x‖^2 ≤ ‖shadow x y‖^2 + ‖x‖^2/4 := by
  have hp : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  let a : ℝ := ⟪x,y⟫_ℝ / ‖x‖ ^ 2
  obtain ⟨m, hm⟩ := shadow_round a
  have ha : a * ‖x‖ ^ 2 = ⟪x,y⟫_ℝ := shadow_coeff_mul x y
  have hd : ⟪x,y + (m : ℝ) • x⟫_ℝ = (a + (m : ℝ)) * ‖x‖ ^ 2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      add_mul, ha]
  refine ⟨m, ?_, ?_⟩
  · rw [hd, ← mul_assoc, abs_mul, abs_of_pos hp]
    apply mul_le_of_le_one_left hp.le
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hm]
  · have hs := pow_le_pow_left₀ (abs_nonneg (a + (m : ℝ))) hm 2
    rw [sq_abs] at hs
    rw [shadow_pythagoras x (y + (m : ℝ) • x), shadow_add, shadow_smul,
      shadow_self, smul_zero, add_zero, hd, mul_div_cancel_right₀ _ hp.ne']
    calc
      ‖shadow x y‖ ^ 2 + (a + (m : ℝ)) ^ 2 * ‖x‖ ^ 2
          ≤ ‖shadow x y‖ ^ 2 + (1 / 2 : ℝ) ^ 2 * ‖x‖ ^ 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hs hp.le)
      _ = ‖shadow x y‖ ^ 2 + ‖x‖ ^ 2 / 4 := by ring

end FourierGaps
