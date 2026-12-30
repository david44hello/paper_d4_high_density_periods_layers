-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ReducedLift
import all FourierGaps.SecondColumn
import all FourierGaps.AcuteFrame

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

theorem frame_partner {b : Frame} {x y : E4} (hi : LinearIndependent ℝ b)
    (hx : x ∈ Set.range (shift b)) (hm : MinLength (Set.range (shift b)) ‖x‖)
    (hy : y ∈ Set.range (shift b)) (hn : shadow x y ≠ 0)
    (hs : ∀ p ∈ Set.range (shift b), shadow x p ≠ 0 → ‖shadow x y‖ < 2 * ‖shadow x p‖) :
    ∃ z : E4, LayerFrame.Same b ![x,y,z] ∧ shadow x z ≠ 0 ∧
      ‖z‖^2 ≤ ‖shadow x z‖^2 + ‖x‖^2/4 ∧
      0 ≤ ⟪shadow x y,shadow x z⟫_ℝ ∧ 2*⟪shadow x y,shadow x z⟫_ℝ ≤ ‖shadow x y‖^2 := by
  obtain ⟨p, q, hpq⟩ := first_column hi hx hm
  rw [← hpq.2] at hy hs
  obtain ⟨z, hz⟩ := second_column hy hn hs
  obtain ⟨a, ha, _⟩ := reduce_along hn (shadow x z)
  let v : E4 := z + (a : ℝ) • y
  have hv : LayerFrame.Same b ![x,y,v] :=
    (hpq.trans hz).trans (second_shear x y z 1 (by decide) a)
  obtain ⟨k, _, hk⟩ := reduce_along (norm_pos_iff.mp hm.1) v
  let w : E4 := v + (k : ℝ) • x
  have hw : LayerFrame.Same b ![x,y,w] :=
    hv.trans (second_shear x y v 0 (by decide) k)
  have he : shadow x w = shadow x v := by
    unfold w
    rw [shadow_add, shadow_smul, shadow_self, smul_zero, add_zero]
  have hred : ‖w‖^2 ≤ ‖shadow x w‖^2 + ‖x‖^2/4 := by
    rw [he]
    exact hk
  have hang : |2 * ⟪shadow x y,shadow x w⟫_ℝ| ≤ ‖shadow x y‖^2 := by
    rw [he]
    unfold v
    rw [shadow_add, shadow_smul]
    exact ha
  have hnz : shadow x w ≠ 0 := by
    have hwi : LinearIndependent ℝ ![x,y,w] := by
      apply LayerFrame.independent
      rw [hw.1]
      exact LayerFrame.covol_pos hi
    have hmem : w ∈ Set.range (shift b) := by
      rw [← hw.2]
      exact LayerFrame.mem ![x,y,w] 2
    have hle : ‖x‖ ≤ ‖w‖ := hm.2 w hmem (hwi.ne_zero 2)
    intro hzero
    rw [hzero, norm_zero] at hred
    linarith only [hred, pow_le_pow_left₀ hm.1.le hle 2, pow_pos hm.1 2]
  rcases le_total 0 ⟪shadow x y,shadow x w⟫_ℝ with h | h
  · exact ⟨w, hw, hnz, hred, h, (abs_le.mp hang).2⟩
  · refine ⟨-w, hw.trans (acute_neg_last x y w), ?_, ?_, ?_, ?_⟩
    · rw [shadow_neg]
      exact neg_ne_zero.mpr hnz
    · rw [norm_neg, shadow_neg, norm_neg]
      exact hred
    · rw [shadow_neg, inner_neg_right]
      exact neg_nonneg.mpr h
    · rw [shadow_neg, inner_neg_right, mul_neg]
      exact (neg_le_abs _).trans hang

end FourierGaps
end
end
