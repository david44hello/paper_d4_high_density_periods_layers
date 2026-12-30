-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Band
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section
noncomputable section

namespace FourierGaps
namespace Line

set_option autoImplicit false

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

-- Away from the real axis, the larger exponential in the sine formula
-- dominates the smaller one uniformly.

private theorem sin_growth_exp (w : ℂ) (hw : 1 ≤ |w.im|) :
    Real.exp |w.im| ≤ 4 * ‖Complex.sin w‖ := by
  have hrev := abs_norm_sub_norm_le
    (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))
  simp only [Complex.norm_exp, Complex.mul_I_re, Complex.neg_im, neg_neg] at hrev
  have hdiff : Real.exp |w.im| - Real.exp (-|w.im|) ≤
      |Real.exp w.im - Real.exp (-w.im)| := by
    rcases le_total 0 w.im with h | h
    · rw [abs_of_nonneg h]
      exact le_abs_self _
    · rw [abs_of_nonpos h, neg_neg, abs_sub_comm]
      exact le_abs_self _
  have hsmall : Real.exp (-|w.im|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  linarith only [hdiff.trans hrev, hsmall, hw, Real.add_one_le_exp |w.im|]

private theorem sin_growth_outer (z : ℂ) (hz : 1 ≤ |z.im|) :
    Real.exp (Real.pi * |z.im|) ≤ 4 * ‖Complex.sin (Real.pi * z)‖ := by
  have him : |((Real.pi : ℂ) * z).im| = Real.pi * |z.im| := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, abs_mul, abs_of_pos Real.pi_pos]
  have hw : 1 ≤ |((Real.pi : ℂ) * z).im| := by
    rw [him]
    linarith only [Real.two_le_pi, mul_le_mul_of_nonneg_left hz Real.pi_pos.le]
  rw [← him]
  exact sin_growth_exp ((Real.pi : ℂ) * z) hw

-- A circle of radius 5/2 about an integer misses every zero of sin πz.
-- Periodicity of the norm transfers one positive minimum to all the circles.
private theorem sin_growth_circles :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℤ) (w : ℂ), ‖w - (n : ℂ)‖ = 5 / 2 →
      c ≤ ‖Complex.sin (Real.pi * w)‖ := by
  have hne : (Metric.sphere (0 : ℂ) (5 / 2)).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (by norm_num)
  have hlin : Continuous (fun w : ℂ => (Real.pi : ℂ) * w) :=
    continuous_const.mul continuous_id
  have hcont : Continuous (fun w : ℂ => ‖Complex.sin (Real.pi * w)‖) :=
    (Complex.continuous_sin.comp hlin).norm
  obtain ⟨v, hv, hmin⟩ :=
    (isCompact_sphere (0 : ℂ) (5 / 2)).exists_isMinOn hne hcont.continuousOn
  have hs : Complex.sin (Real.pi * v) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
    have he : v = (k : ℂ) := by
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      exact hk.trans (mul_comm (k : ℂ) (Real.pi : ℂ))
    rw [Metric.mem_sphere, dist_zero_right, he, Complex.norm_intCast,
      ← Int.cast_abs] at hv
    have hreal : 2 * ((|k| : ℤ) : ℝ) = 5 := by
      linarith only [hv]
    have hodd : 2 * |k| = (5 : ℤ) := by
      exact_mod_cast hreal
    omega
  have hper : Function.Periodic (fun u : ℂ => ‖Complex.sin u‖) (Real.pi : ℂ) := by
    intro u
    simp only [Complex.sin_add_pi, norm_neg]
  refine ⟨‖Complex.sin (Real.pi * v)‖, norm_pos_iff.mpr hs, ?_⟩
  intro n w hw
  have hm : w - (n : ℂ) ∈ Metric.sphere (0 : ℂ) (5 / 2) := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact hw
  calc
    ‖Complex.sin (Real.pi * v)‖ ≤
        ‖Complex.sin (Real.pi * (w - (n : ℂ)))‖ := hmin hm
    _ = ‖Complex.sin (Real.pi * w)‖ := by
      rw [mul_sub, mul_comm (Real.pi : ℂ) (n : ℂ)]
      exact hper.sub_int_mul_eq (x := (Real.pi : ℂ) * w) n

-- The disks of radius 5/2 centered at the integers cover the entire strip.
private theorem sin_growth_strip {r C : ℝ} (hr : 0 ≤ r) (hC : 0 < C)
    {G : ℂ → ℂ} (hg : Differentiable ℂ G)
    (hb : ∀ w : ℂ, ‖Complex.sin (Real.pi * w)‖ * ‖G w‖ ≤
      C * Real.exp (2 * Real.pi * r * |w.im|)) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, |z.im| ≤ 1 → ‖G z‖ ≤ B := by
  obtain ⟨c, hc, hcircle⟩ := sin_growth_circles
  refine ⟨C * Real.exp (2 * Real.pi * r * (5 / 2)) / c,
    div_pos (mul_pos hC (Real.exp_pos _)) hc, ?_⟩
  intro z hz
  let n : ℤ := ⌊z.re⌋
  have hle : (n : ℝ) ≤ z.re := Int.floor_le z.re
  have hlt : z.re < (n : ℝ) + 1 := Int.lt_floor_add_one z.re
  have hball : z ∈ Metric.ball (n : ℂ) (5 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    rw [Complex.sub_re, Complex.intCast_re, Complex.sub_im, Complex.intCast_im,
      sub_zero, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith only [hlt, hz]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := Metric.ball (n : ℂ) (5 / 2)) Metric.isBounded_ball
    hg.diffContOnCl ?_ (subset_closure hball)
  intro w hw
  have hd : ‖w - (n : ℂ)‖ = 5 / 2 := by
    have hm := Metric.frontier_ball_subset_sphere hw
    rw [Metric.mem_sphere, dist_eq_norm] at hm
    exact hm
  have hi : |w.im| ≤ 5 / 2 := by
    have h := Complex.abs_im_le_norm (w - (n : ℂ))
    rw [Complex.sub_im, Complex.intCast_im, sub_zero, hd] at h
    exact h
  have hr' : 0 ≤ 2 * Real.pi * r := by positivity
  rw [le_div_iff₀ hc, mul_comm ‖G w‖]
  calc
    c * ‖G w‖ ≤ ‖Complex.sin (Real.pi * w)‖ * ‖G w‖ :=
      mul_le_mul_of_nonneg_right (hcircle n w hd) (norm_nonneg (G w))
    _ ≤ C * Real.exp (2 * Real.pi * r * |w.im|) := hb w
    _ ≤ C * Real.exp (2 * Real.pi * r * (5 / 2)) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi hr')) hC.le

theorem sin_growth {r : ℝ} (hr : 0 ≤ r) {F G : ℂ → ℂ} (hf : Growth r F)
    (hg : Differentiable ℂ G) (he : ∀ z, F z = Complex.sin (Real.pi * z) * G z) :
    Growth (r - 1/2) G := by
  obtain ⟨_, C, hC, hF⟩ := hf
  have hb (w : ℂ) : ‖Complex.sin (Real.pi * w)‖ * ‖G w‖ ≤
      C * Real.exp (2 * Real.pi * r * |w.im|) := by
    rw [← norm_mul, ← he w]
    exact hF w
  obtain ⟨B, hB, hstrip⟩ := sin_growth_strip hr hC hg hb
  let M : ℝ := max (Real.exp Real.pi * B) (4 * C)
  have hM : 0 < M :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos Real.pi) hB)
      (le_max_left (Real.exp Real.pi * B) (4 * C))
  refine ⟨hg, M, hM, ?_⟩
  intro z
  have hrate : 2 * Real.pi * (r - 1 / 2) * |z.im| =
      2 * Real.pi * r * |z.im| - Real.pi * |z.im| := by
    ring
  rw [hrate, Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _),
    mul_comm ‖G z‖]
  rcases le_total |z.im| 1 with hz | hz
  · have hexp : Real.exp (Real.pi * |z.im|) ≤ Real.exp Real.pi :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right Real.pi_pos.le hz)
    have hone : 1 ≤ Real.exp (2 * Real.pi * r * |z.im|) :=
      Real.one_le_exp_iff.mpr (by positivity)
    calc
      Real.exp (Real.pi * |z.im|) * ‖G z‖ ≤ Real.exp Real.pi * B :=
        mul_le_mul hexp (hstrip z hz) (norm_nonneg (G z)) (Real.exp_pos Real.pi).le
      _ ≤ M := le_max_left (Real.exp Real.pi * B) (4 * C)
      _ ≤ M * Real.exp (2 * Real.pi * r * |z.im|) :=
        le_mul_of_one_le_right hM.le hone
  · have hs := sin_growth_outer z hz
    calc
      Real.exp (Real.pi * |z.im|) * ‖G z‖ ≤
          4 * ‖Complex.sin (Real.pi * z)‖ * ‖G z‖ :=
        mul_le_mul_of_nonneg_right hs (norm_nonneg (G z))
      _ = 4 * (‖Complex.sin (Real.pi * z)‖ * ‖G z‖) := mul_assoc _ _ _
      _ ≤ 4 * (C * Real.exp (2 * Real.pi * r * |z.im|)) :=
        mul_le_mul_of_nonneg_left (hb z) (by norm_num)
      _ = 4 * C * Real.exp (2 * Real.pi * r * |z.im|) :=
        (mul_assoc _ _ _).symm
      _ ≤ M * Real.exp (2 * Real.pi * r * |z.im|) :=
        mul_le_mul_of_nonneg_right (le_max_right (Real.exp Real.pi * B) (4 * C))
          (Real.exp_pos _).le

end Line
end FourierGaps
