-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Line
open scoped InnerProductSpace Classical

namespace DoubleStack

variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
variable (P : DoubleStack D b)

theorem offset_period (hp : P.τ = 0)
    (hn : ∃ y ∈ spectrum3 D.v b, P.seq y true 0 = - P.seq y false 0)
    (h : ∀ y ∈ spectrum3 D.v b, P.sameSign y) :
    P.offset ∉ Set.range (shift b) ∧ P.offset+P.offset ∈ Set.range (shift b) ∧
      ∀ n, P.point n true - P.point n false - P.offset ∈ Set.range (shift b) := by
  have hsub (a c y : E4) (r : ℂ) (he : phase4 a y = r * phase4 c y) :
      phase4 (a-c) y = r := by
    apply mul_right_cancel₀ (phase4_nz c y)
    rw [← phase4_left_add y (a-c) c, sub_add_cancel, he]
  have hsign (y : E4) (hy : y ∈ spectrum3 D.v b) :
      ∃ r : ℂ, (r = 1 ∨ r = -1) ∧
        ∀ n : ℤ, phase4 (P.point n true - P.point n false) y = r := by
    obtain ⟨_, r, hr, hs⟩ := h y hy
    exact ⟨r, hr, fun n => hsub (P.point n true) (P.point n false) y r (hs n)⟩
  have h₀ : ⟪D.v,P.offset⟫_ℝ = 0 := P.offset_height.trans hp
  refine ⟨?_, ?_, ?_⟩
  · intro ho
    obtain ⟨y, hy, he⟩ := hn
    have hone : phase4 P.offset y = 1 :=
      (phase4_one P.offset y).mpr (((direct_criterion P.normal P.offset).mp ho).2 y hy)
    have hneg : phase4 P.offset y = -1 := by
      refine hsub (P.point 0 true) (P.point 0 false) y (-1) ?_
      rw [neg_one_mul]
      exact he
    rw [hone] at hneg
    norm_num at hneg
  · refine (direct_criterion P.normal (P.offset+P.offset)).mpr ⟨?_, ?_⟩
    · rw [inner_add_right, h₀, add_zero]
    · intro y hy
      obtain ⟨r, hr, hs⟩ := hsign y hy
      have he : phase4 P.offset y = r := hs 0
      apply (phase4_one (P.offset+P.offset) y).mp
      rw [phase4_left_add, he]
      rcases hr with rfl | rfl <;> simp
  · intro n
    refine (direct_criterion P.normal
      (P.point n true - P.point n false - P.offset)).mpr ⟨?_, ?_⟩
    · simp [inner_sub_right, P.point_height, h₀, hp]
    · intro y hy
      obtain ⟨r, _, hs⟩ := hsign y hy
      apply (phase4_one (P.point n true - P.point n false - P.offset) y).mp
      refine hsub (P.point n true - P.point n false) P.offset y 1 ?_
      rw [one_mul]
      exact (hs n).trans (hs 0).symm

end DoubleStack
end FourierGaps
