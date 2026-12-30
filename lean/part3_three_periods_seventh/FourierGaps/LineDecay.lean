-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineIBP

/-!
# Exponential decay above the real line
Version 1.00. Integrating twice in the frequency variable controls all
horizontal translates by the same reciprocal-square majorant.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ContDiff ComplexConjugate Interval

theorem norm_freq (s : ℝ) (z : ℂ) :
    ‖freq s z‖ = Real.exp (-2 * Real.pi * s * z.im) := by
  rw [freq, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem Window.K_bound (W : Window) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ), z ≠ 0 → ∀ u : ℝ,
      (∀ s ∈ Set.Icc W.a W.c, -2 * Real.pi * s * z.im ≤ u) →
      ‖W.K z‖ * ‖z‖ ^ 2 ≤ C * Real.exp u := by
  have hc := W.pos.trans W.lt
  have hder : Continuous (deriv (deriv W.cutoff)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp W.smooth).2).2.continuous
  obtain ⟨M,hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := W.c)).exists_bound_of_continuousOn
    (f := deriv (deriv W.cutoff)) hder.continuousOn
  let B := max 1 M
  have hb : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B * W.c / (2 * Real.pi), by positivity, fun z hz u hu => ?_⟩
  have h (s : ℝ) (hs : s ∈ Set.uIoc 0 W.c) :
      ‖deriv (deriv W.cutoff) s * freq s z‖ ≤ B * Real.exp u := by
    rw [Set.uIoc_of_le hc.le] at hs
    by_cases ha : s < W.a
    · rw [W.flat (show |s| < W.a by rwa [abs_of_pos hs.1]), zero_mul, norm_zero]
      positivity
    · rw [norm_mul,norm_freq]
      exact mul_le_mul ((hm s ⟨hs.1.le,hs.2⟩).trans (le_max_right 1 M))
        (Real.exp_le_exp.mpr (hu s ⟨not_lt.mp ha,hs.2⟩)) (Real.exp_pos _).le hb.le
  have he := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [sub_zero, abs_of_pos hc] at he
  rw [W.ibp hz, norm_mul, norm_inv, norm_mul, norm_mul, norm_mul, norm_pow,
    Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    show ‖(2:ℂ)‖ = 2 by norm_num]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (2 * Real.pi * 1 * ‖z‖ ^ 2)⁻¹)) (sq_nonneg _)).trans_eq ?_
  have h0 := norm_pos_iff.mpr hz
  field_simp

theorem Window.K_strip (W : Window) (R : ℝ) (hr : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z ≠ 0 → -R ≤ z.im → ‖W.K z‖ * ‖z‖ ^ 2 ≤ C := by
  obtain ⟨B,hB,h⟩ := W.K_bound
  refine ⟨B * Real.exp (2 * Real.pi * W.c * R), by positivity, fun z hz hy => ?_⟩
  apply h z hz
  intro s hs
  have hp := W.pos.trans_le hs.1
  rw [show -2 * Real.pi * s * z.im = 2 * Real.pi * s * (-z.im) by ring]
  exact (mul_le_mul_of_nonneg_left (neg_le.mp hy) (by positivity :
    0 ≤ 2 * Real.pi * s)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs.2 (by positivity)) hr.le)

theorem Window.K_upper (W : Window) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im →
      ‖W.K z‖ * ‖z‖ ^ 2 ≤ C * Real.exp (-2 * Real.pi * W.a * z.im) := by
  obtain ⟨B,hB,h⟩ := W.K_bound
  refine ⟨B,hB, fun z hz => h z (by intro he; simp [he] at hz) _ ?_⟩
  intro s hs
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hs.1
    (by linarith only [Real.pi_pos])) hz.le

end FourierGaps.Line
