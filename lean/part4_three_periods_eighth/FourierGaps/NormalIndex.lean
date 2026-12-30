-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Matrix

theorem normal_index {v x y z : E4} (h : NormalFrame v ![x,y,z]) :
    ∃ ξ : E4, NormalIndex v x y z ξ ∧ covol ![x,y,z] * ‖ξ‖ = Real.sqrt (gramTwo x y) := by
  have hv : ⟪v,v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, h.1, one_pow]
  obtain ⟨hi, hvol⟩ := extend_basis h (w := v) (ne_of_eq_of_ne hv one_ne_zero)
  rw [hv, abs_one, one_mul] at hvol
  let b : Basis4 := ![z,v,x,y]
  let e : Equiv.Perm (Fin 4) :=
    { toFun := ![3,0,1,2]
      invFun := ![1,2,3,0]
      left_inv := by
        intro i
        fin_cases i <;> rfl
      right_inv := by
        intro i
        fin_cases i <;> rfl }
  have hp : Same4 (extend4 v ![x,y,z]) b := by
    have he : b = extend4 v ![x,y,z] ∘ e := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact perm4_same (extend4 v ![x,y,z]) e
  have hb : LinearIndependent ℝ b := hp.indep hi
  have hvolb : vol4 b = covol ![x,y,z] := hp.1.trans hvol
  -- The permutation puts the last vector z in slot zero.
  let ξ : E4 := dualBasis4 b hb 0
  have hpair (j : Fin 4) :
      ⟪ξ,b j⟫_ℝ = if (0 : Fin 4) = j then 1 else 0 :=
    dualBasis4_inner b hb 0 j
  have hz : ⟪ξ,b 0⟫_ℝ = 1 := (hpair 0).trans (ite_eq_left rfl)
  have horth (i : Fin 3) : ⟪ξ,fullTail b i⟫_ℝ = 0 :=
    (hpair i.succ).trans (ite_eq_right (Fin.succ_ne_zero i).symm)
  refine ⟨ξ, ⟨horth 0, horth 1, horth 2, hz⟩, ?_⟩
  have hs : Section4 b ξ := by
    refine ⟨horth, (1 : ℤ), one_ne_zero, ?_⟩
    rw [Int.cast_one, hz]
  have htail : fullTail b = ![v,x,y] := by
    funext i
    fin_cases i <;> rfl
  have hd := (section_det hb hs).2
  rw [htail, hz, abs_one, mul_one, hvolb] at hd
  rw [← hd]
  have hvx : ⟪v,x⟫_ℝ = 0 := h.2.2 0
  have hvy : ⟪v,y⟫_ℝ = 0 := h.2.2 1
  have hyx : ⟪y,x⟫_ℝ = ⟪x,y⟫_ℝ := real_inner_comm _ _
  unfold covol gramTwo
  apply congrArg Real.sqrt
  simp [Matrix.det_fin_three, hvx, hvy, hyx, h.1]
  ring

theorem normal_index_shadow {v x y z ξ : E4} (h : NormalFrame v ![x,y,z])
    (hn : NormalIndex v x y z ξ)
    (he : covol ![x,y,z] * ‖ξ‖ = Real.sqrt (gramTwo x y))
    (hh : |2 * ⟪shadow x y,shadow x z⟫_ℝ| ≤ ‖shadow x y‖^2) :
    ‖shadow x z‖^2 ≤ (1/‖ξ‖)^2 + ‖shadow x y‖^2/4 := by
  have hξ : 0 < ‖ξ‖ := by
    apply norm_pos_iff.mpr
    intro hzero
    have hz : ⟪ξ,z⟫_ℝ = 1 := hn.2.2.2
    rw [hzero, inner_zero_left] at hz
    exact zero_ne_one hz
  have hx : x ≠ 0 := h.2.1.ne_zero 0
  have hg : (covol ![x,y,z] * ‖ξ‖)^2 =
      ‖x‖^2 * ‖shadow x y‖^2 := by
    rw [he, gramTwo, ← shadow_gram x y]
    exact Real.sq_sqrt (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hp : 0 < ‖x‖^2 * ‖shadow x y‖^2 := by
    rw [← hg]
    exact pow_pos (mul_pos (LayerFrame.covol_pos h.2.1) hξ) 2
  have hd : ‖x‖^2 * ‖shadow x y‖^2 * (1/‖ξ‖)^2 =
      ‖x‖^2 * (‖shadow x y‖^2 * ‖shadow x z‖^2 -
        ⟪shadow x y,shadow x z⟫_ℝ^2) := by
    rw [← hg, ← mul_pow, mul_assoc, one_div, mul_inv_cancel₀ hξ.ne',
      mul_one, ← orient_abs h, sq_abs]
    exact orient_sq h.1 hx (h.2.2 0) (h.2.2 1) (h.2.2 2)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hs
  refine le_of_mul_le_mul_left ?_ hp
  rw [mul_add, hd]
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg ‖x‖)]

end FourierGaps
