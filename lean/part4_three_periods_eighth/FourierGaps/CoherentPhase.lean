-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Coherence

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Line
open scoped InnerProductSpace Classical

theorem exp_two_pi_I_mul_real_eq_one_iff (t : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) = 1 ↔
      ∃ k : ℤ, t = (k : ℝ) := by
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  rw [← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro k
  constructor
  · intro hk
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ hd
    rw [hk]
    push_cast
    ring
  · intro hk
    rw [hk]
    push_cast
    ring

namespace Progression

variable {X : Config} {u : ℝ} {D : Stack X u} (P : Progression D)

private theorem coeff_of_common {y : E4} (hy : P.common y) (n : ℤ) :
    P.coeff y n = phase4 (P.point n) y := by
  have hn : y ∈ spectrum3 D.v (D.b (P.e n)) := hy n
  unfold coeff Stack.mode modeAt point
  exact ite_eq_left hn

private theorem coeff_phase_iff {y : E4} (hy : P.common y) (t : ℝ) (n : ℤ) :
    P.coeff y n = phase4 (P.point 0) y * freq t (n : ℂ) ↔
      ∃ k : ℤ, ⟪P.point n - P.point 0, y⟫_ℝ - (n : ℝ) * t = (k : ℝ) := by
  rw [P.coeff_of_common hy n, ← exp_two_pi_I_mul_real_eq_one_iff, inner_sub_left]
  unfold phase4 freq
  rw [← Complex.exp_add, ← div_eq_one_iff_eq (Complex.exp_ne_zero _),
    ← Complex.exp_sub]
  apply iff_of_eq
  congr 2
  push_cast
  ring

theorem short_coherent (hu : 0 < u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    {y : E4} (hy : P.common y) (hr : ‖y‖^2 < 1-u^2/16) : P.coherent y := by
  refine ⟨hy, ?_⟩
  by_cases hy0 : y = 0
  · subst y
    intro n
    exact ⟨0, by simp⟩
  obtain ⟨t, hphase⟩ := P.short_phase hu ht hg hy hy0 hr
  have h (m : ℤ) :
      ∃ k : ℤ, ⟪P.point m - P.point 0, y⟫_ℝ - (m : ℝ) * t = (k : ℝ) := by
    apply (P.coeff_phase_iff hy t m).mp
    rw [hphase m, P.coeff_of_common hy 0]
  obtain ⟨k₁, hk₁⟩ := h 1
  rw [Int.cast_one, one_mul] at hk₁
  intro n
  obtain ⟨k, hk⟩ := h n
  refine ⟨k - n * k₁, ?_⟩
  rw [defect, inner_sub_left, real_inner_smul_left, stepVector,
    Int.cast_sub, Int.cast_mul, ← hk, ← hk₁]
  ring

theorem coherent_coeff {y : E4} (hy : P.coherent y) (n : ℤ) :
    P.coeff y n = phase4 (P.point 0) y * freq ⟪P.stepVector,y⟫_ℝ (n : ℂ) := by
  apply (P.coeff_phase_iff hy.1 ⟪P.stepVector,y⟫_ℝ n).mpr
  obtain ⟨k, hk⟩ := hy.2 n
  refine ⟨k, ?_⟩
  rw [defect, inner_sub_left, real_inner_smul_left] at hk
  exact hk

end Progression
end FourierGaps
