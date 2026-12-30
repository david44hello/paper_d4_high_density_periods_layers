-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Coherence

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Matrix

private theorem lift_gram_two (x y : E4) :
    (Matrix.gram ℝ ![x, y]).det =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [Matrix.gram_apply, real_inner_comm x y, pow_two]

private theorem lift_gram_three (p q r : E4) {d : ℝ} (hd : 0 < d)
    (he : ‖p‖ ^ 2 * ‖q‖ ^ 2 * ‖r‖ ^ 2 +
      2 * ⟪p, q⟫_ℝ * ⟪p, r⟫_ℝ * ⟪q, r⟫_ℝ -
      ‖p‖ ^ 2 * ⟪q, r⟫_ℝ ^ 2 -
      ‖q‖ ^ 2 * ⟪p, r⟫_ℝ ^ 2 -
      ‖r‖ ^ 2 * ⟪p, q⟫_ℝ ^ 2 = d) :
    LinearIndependent ℝ ![p, q, r] ∧ covol ![p, q, r] ^ 2 = d := by
  have hdet : (Matrix.gram ℝ ![p, q, r]).det = d := by
    rw [← he, Matrix.det_fin_three]
    simp [Matrix.gram_apply,
      real_inner_comm p q, real_inner_comm p r, real_inner_comm q r]
    ring
  have hi : LinearIndependent ℝ ![p, q, r] := by
    apply Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ)
    rw [hdet]
    exact hd.ne'
  exact ⟨hi, (LayerFrame.gram_formula hi).trans he⟩

theorem lifted_area {v x y : E4} (hv : ‖v‖ = 1) (hx : ⟪v,x⟫_ℝ = 0) (hy : ⟪v,y⟫_ℝ = 0)
    (u a b : ℝ) (hu : 0 < u) (hi : LinearIndependent ℝ ![x,y]) :
    LinearIndependent ℝ ![u • v, x + a • v, y + b • v] ∧
    covol ![u • v, x + a • v, y + b • v] ^ 2 =
      u ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x,y⟫_ℝ ^ 2) := by
  have hxy : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x,y⟫_ℝ ^ 2 := by
    rw [← lift_gram_two x y]
    exact (Matrix.posDef_gram_iff_linearIndependent.mpr hi).det_pos
  have hvv : ⟪v,v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hxv : ⟪x,v⟫_ℝ = 0 := by rw [real_inner_comm, hx]
  have hyv : ⟪y,v⟫_ℝ = 0 := by rw [real_inner_comm, hy]
  refine lift_gram_three (u • v) (x + a • v) (y + b • v)
    (mul_pos (pow_pos hu 2) hxy) ?_
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hvv, hx, hy, hxv, hyv]
  ring

theorem lifted_length {v x : E4} (hv : ‖v‖ = 1) (hx : ⟪v,x⟫_ℝ = 0)
    (u a : ℝ) (hu : 0 < u) (hi : x ≠ 0) :
    LinearIndependent ℝ ![u • v, x + a • v] ∧
      ‖u • v‖^2 * ‖x + a • v‖^2 - ⟪u • v,x + a • v⟫_ℝ^2 = u^2 * ‖x‖^2 := by
  have hvv : ⟪v,v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hxv : ⟪x,v⟫_ℝ = 0 := by rw [real_inner_comm, hx]
  have he : ‖u • v‖ ^ 2 * ‖x + a • v‖ ^ 2 -
      ⟪u • v, x + a • v⟫_ℝ ^ 2 = u ^ 2 * ‖x‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hvv, hx, hxv]
    ring
  refine ⟨?_, he⟩
  apply Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ)
  rw [lift_gram_two, he]
  exact (mul_pos (pow_pos hu 2) (pow_pos (norm_pos_iff.mpr hi) 2)).ne'

end FourierGaps
