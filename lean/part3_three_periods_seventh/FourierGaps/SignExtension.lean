-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ModeCoordinates
public import FourierGaps.ModeBasis

/-!
# Extending the phase from a central section
Version 1.00. When the spacing exceeds one half, only two adjacent slices can
contain additional short vectors. A single scalar adjusts the phase on both.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical ComplexConjugate Matrix
variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame} {x y z : E4}

variable {v ξ w p : E4} {q a c t : ℝ}

theorem phase4_half {x y : E4} (h : ⟪x,y⟫_ℝ = 1/2) : phase4 x y = -1 := by
  rw [phase4,h]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

theorem phase4_neg_right {x y : E4} (h : phase4 x (-y) = -1) :
    phase4 x y = -1 := by
  have he := phase4_right_add x y (-y)
  rw [add_neg_cancel,h,mul_neg_one] at he
  have hz : phase4 x 0 = 1 := by simp [phase4]
  rw [hz] at he
  rw [he,neg_neg]

theorem phase4_zero (x : E4) : phase4 x 0 = 1 := by simp [phase4]

theorem phase4_adjust (p ξ w : E4) (s : ℝ) (h : ⟪ξ,w⟫_ℝ = 0) :
    phase4 (p+s • ξ) w = phase4 p w := by
  simp [phase4,inner_add_left,real_inner_smul_left,h]

theorem sign_extend (h : NormalIndex v x y z ξ) (hξ : ‖ξ‖ < 2)
    (h0 : ∀ w ∈ shortSet (modeBasis v q x y z a c t), ⟪ξ,w⟫_ℝ = 0 → phase4 p w = -1)
    (h1 : ∀ w ∈ shortSet (modeBasis v q x y z a c t), ⟪ξ,w⟫_ℝ = 1 →
      ∀ w' ∈ shortSet (modeBasis v q x y z a c t), ⟪ξ,w'⟫_ℝ = 1 → phase4 p w = phase4 p w') :
    ∃ s : ℝ, ∀ w ∈ shortSet (modeBasis v q x y z a c t), phase4 (p+s • ξ) w = -1 := by
  let S := shortSet (modeBasis v q x y z a c t)
  have ex : ∃ s : ℝ, ∀ w ∈ S, ⟪ξ,w⟫_ℝ = 1 → phase4 (p+s • ξ) w = -1 := by
    by_cases hn : ∃ w ∈ S, ⟪ξ,w⟫_ℝ = 1
    · obtain ⟨w,hw,he⟩ := hn
      let s := 1/2 - ⟪p,w⟫_ℝ
      have hs : phase4 (p+s • ξ) w = -1 := by
        apply phase4_half
        rw [inner_add_left,real_inner_smul_left,he,mul_one]
        unfold s
        ring
      refine ⟨s,fun u hu hu' => ?_⟩
      rw [← hs,phase4_left_add,phase4_left_add,h1 u hu hu' w hw he]
      congr 1
      rw [phase4,phase4,real_inner_smul_left,real_inner_smul_left,he,hu']
    · exact ⟨0,fun w hw he => False.elim (hn ⟨w,hw,he⟩)⟩
  obtain ⟨s,hs⟩ := ex
  refine ⟨s,fun w hw => ?_⟩
  rcases h.small hξ hw.1 hw.2.2 with he|he|he
  · rw [phase4_adjust _ _ _ _ he,h0 w hw he]
  · exact hs w hw he
  · exact phase4_neg_right (hs (-w) ⟨orbit4_neg hw.1,neg_ne_zero.mpr hw.2.1,
      by rw [norm_neg]; exact hw.2.2⟩ (by rw [inner_neg_right,he,neg_neg]))

theorem mode_quarter (h : NormalFrame v ![x,y,z]) (hu : 0 < u)
    (hvol : covol ![x,y,z] = 1/(2*u)) (a c t : ℝ) :
    LinearIndependent ℝ (modeBasis v (u/2) x y z a c t) ∧
    vol4 (modeBasis v (u/2) x y z a c t) = 1/4 := by
  obtain ⟨hi,he⟩ := mode_basis h (half_pos hu) a c t
  exact ⟨hi,by rw [he,hvol]; field_simp; norm_num⟩

theorem adjusted_kernel (h : NormalFrame v ![x,y,z]) (hu : 0 < u)
    (hvol : covol ![x,y,z] = 1/(2*u))
    (hs : ∀ w ∈ shortSet (modeBasis v (u/2) x y z a c t), phase4 p w = -1) :
    (∀ w ∈ orbit4 (modeBasis v (u/2) x y z a c t), phase4 p w = 1 ∨ phase4 p w = -1) ∧
    ∃ d : Basis4, LinearIndependent ℝ d ∧ vol4 d = 1/2 ∧
      MinLength (orbit4 d) 1 ∧ ∀ w, w ∈ orbit4 d ↔
        w ∈ orbit4 (modeBasis v (u/2) x y z a c t) ∧ phase4 p w = 1 := by
  obtain ⟨hi,hv⟩ := mode_quarter h hu hvol a c t
  exact sign_order hi hv (phase4_zero p) (phase4_right_add p) hs

end FourierGaps
