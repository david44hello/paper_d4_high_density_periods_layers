-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ReducedFrame

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Matrix
open scoped InnerProductSpace

namespace LayerFrame

theorem negative_pairs {b : Frame} (hb : Minimal b)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
    (hn : ⟪b i, b j⟫_ℝ * ⟪b i, b k⟫_ℝ * ⟪b j, b k⟫_ℝ < 0) :
    2 * (|⟪b i, b j⟫_ℝ| + |⟪b i, b k⟫_ℝ| + |⟪b j, b k⟫_ℝ|) ≤
      ‖b j‖ ^ 2 + ‖b k‖ ^ 2 := by
  have hmm := double_change hb hij hik (-1) (-1)
  have hmp := double_change hb hij hik (-1) 1
  have hpm := double_change hb hij hik 1 (-1)
  have hpp := double_change hb hij hik 1 1
  simp only [Int.cast_neg, Int.cast_one, norm_add_sq_real, inner_add_left,
    real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs] at hmm hmp hpm hpp
  norm_num at hmm hmp hpm hpp
  have hsign := not_le.mpr hn
  rcases le_total 0 ⟪b i, b j⟫_ℝ with hxp | hxn
  · rcases le_total 0 ⟪b i, b k⟫_ℝ with hyp | hyn
    · have hzn : ⟪b j, b k⟫_ℝ ≤ 0 :=
        le_of_not_gt fun hzp =>
          hsign (mul_nonneg (mul_nonneg hxp hyp) hzp.le)
      rw [abs_of_nonneg hxp, abs_of_nonneg hyp, abs_of_nonpos hzn]
      linarith only [hmm]
    · have hzp : 0 ≤ ⟪b j, b k⟫_ℝ :=
        le_of_not_gt fun hzn =>
          hsign (mul_nonneg_of_nonpos_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos hxp hyn) hzn.le)
      rw [abs_of_nonneg hxp, abs_of_nonpos hyn, abs_of_nonneg hzp]
      linarith only [hmp]
  · rcases le_total 0 ⟪b i, b k⟫_ℝ with hyp | hyn
    · have hzp : 0 ≤ ⟪b j, b k⟫_ℝ :=
        le_of_not_gt fun hzn =>
          hsign (mul_nonneg_of_nonpos_of_nonpos
            (mul_nonpos_of_nonpos_of_nonneg hxn hyp) hzn.le)
      rw [abs_of_nonpos hxn, abs_of_nonneg hyp, abs_of_nonneg hzp]
      linarith only [hpm]
    · have hzn : ⟪b j, b k⟫_ℝ ≤ 0 :=
        le_of_not_gt fun hzp =>
          hsign (mul_nonneg
            (mul_nonneg_of_nonpos_of_nonpos hxn hyn) hzp.le)
      rw [abs_of_nonpos hxn, abs_of_nonpos hyn, abs_of_nonpos hzn]
      linarith only [hpp]

theorem gram_formula {b : Frame} (hi : LinearIndependent ℝ b) :
    covol b ^ 2 =
      ‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 * ‖b 2‖ ^ 2 +
      2 * ⟪b 0, b 1⟫_ℝ * ⟪b 0, b 2⟫_ℝ * ⟪b 1, b 2⟫_ℝ -
      ‖b 0‖ ^ 2 * ⟪b 1, b 2⟫_ℝ ^ 2 -
      ‖b 1‖ ^ 2 * ⟪b 0, b 2⟫_ℝ ^ 2 -
      ‖b 2‖ ^ 2 * ⟪b 0, b 1⟫_ℝ ^ 2 := by
  change Real.sqrt (gram ℝ b).det ^ 2 = _
  rw [Real.sq_sqrt (det_pos hi).le, Matrix.det_fin_three]
  simp only [Matrix.gram_apply, real_inner_self_eq_norm_sq,
    real_inner_comm (b 0) (b 1), real_inner_comm (b 0) (b 2),
    real_inner_comm (b 1) (b 2)]
  ring

end LayerFrame
end FourierGaps
