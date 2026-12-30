-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame
public import FourierGaps.ModeCoordinates
public import FourierGaps.SignalGroup

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Line
open scoped InnerProductSpace Classical Matrix

namespace DoubleStack

variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
variable {P : DoubleStack D b}

theorem mode_step {x y z : E4} {a c t : ℝ} (hu : 0 < u)
    (hx : P.signal x a) (hy : P.signal y c) (hz : P.signal z t) (n : ℤ) (i : Bool) :
    P.point n i - P.point 0 i ∈ dual4 (modeBasis D.v (u/2) x y z a c t) := by
  have hv : ⟪P.point n i - P.point 0 i, (u/2) • D.v⟫_ℝ = (n : ℝ) := by
    rw [real_inner_smul_right, real_inner_comm, inner_sub_right,
      P.point_height n i, P.point_height 0 i, add_sub_add_right_eq_sub,
      add_sub_add_left_eq_sub, Int.cast_zero, zero_div, sub_zero,
      mul_comm, div_mul_cancel₀ _ (half_pos hu).ne']
  have hmode (r : E4) (s : ℝ) (hr : P.signal r s) :
      ∃ k : ℤ, ⟪P.point n i - P.point 0 i, raiseMode D.v (u/2) r s⟫_ℝ = k := by
    have hf : phase4 (P.point n i - P.point 0 i) ((u/2 * s) • D.v) =
        freq s (n : ℂ) := by
      rw [mul_comm (u/2) s, mul_smul, phase4, real_inner_smul_right, hv,
        Complex.ofReal_mul, Complex.ofReal_intCast, freq, ← mul_assoc]
    apply (phase4_one (P.point n i - P.point 0 i) (raiseMode D.v (u/2) r s)).mp
    apply mul_right_cancel₀
      (phase4_nz (P.point n i - P.point 0 i) ((u/2 * s) • D.v))
    rw [← phase4_right_add, raiseMode, sub_add_cancel, one_mul, hf]
    apply mul_right_cancel₀ (phase4_nz (P.point 0 i) r)
    rw [← phase4_left_add, sub_add_cancel, mul_comm (freq s (n : ℂ))]
    exact hr.2 n i
  intro j
  fin_cases j
  · exact ⟨n, hv⟩
  · exact hmode x a hx
  · exact hmode y c hy
  · exact hmode z t hz

theorem mode_horizontal (P : DoubleStack D b) {x y z : E4} (a c t : ℝ)
    (he : spectrum3 D.v b = Set.range (shift ![x,y,z])) (w : E4) (hw : ⟪D.v,w⟫_ℝ = 0) :
    w ∈ dual4 (modeBasis D.v (u/2) x y z a c t) ↔ w ∈ Set.range (shift b) := by
  have hv : ⟪w,D.v⟫_ℝ = 0 := by
    rw [real_inner_comm, hw]
  have hraise (r : E4) (s : ℝ) :
      ⟪w,raiseMode D.v (u/2) r s⟫_ℝ = ⟪w,r⟫_ℝ := by
    rw [raiseMode, inner_sub_right, real_inner_smul_right, hv, mul_zero, sub_zero]
  have htail (j : Fin 3) :
      ⟪w,modeBasis D.v (u/2) x y z a c t j.succ⟫_ℝ = ⟪w,![x,y,z] j⟫_ℝ := by
    fin_cases j
    · exact hraise x a
    · exact hraise y c
    · exact hraise z t
  rw [direct_criterion P.normal w, he]
  constructor
  · intro h
    have hi (j : Fin 3) : ∃ k : ℤ, ⟪w,![x,y,z] j⟫_ℝ = k := by
      rw [← htail j]
      exact h j.succ
    choose m hm using hi
    refine ⟨hw, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine ⟨∑ j : Fin 3, n j * m j, ?_⟩
    simp only [shift, inner_sum, real_inner_smul_right, hm, Int.cast_sum, Int.cast_mul]
  · rintro ⟨_, h⟩ j
    cases j using Fin.cases with
    | zero =>
      refine ⟨(0 : ℤ), ?_⟩
      change ⟪w,(u/2) • D.v⟫_ℝ = ((0 : ℤ) : ℝ)
      rw [real_inner_smul_right, hv, mul_zero, Int.cast_zero]
    | succ j =>
      rw [htail j]
      exact h _ (LayerFrame.mem ![x,y,z] j)

end DoubleStack
end FourierGaps
