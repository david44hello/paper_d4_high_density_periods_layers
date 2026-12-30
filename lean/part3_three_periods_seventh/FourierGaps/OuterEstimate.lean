-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineKernel

@[expose] public section
noncomputable section
namespace FourierGaps.Line

set_option autoImplicit false

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate ContDiff

private theorem outer_exp_increment (w : ℂ) (C : ℝ) (hw : ‖w‖ ≤ C) :
    ‖Complex.exp w - 1‖ ≤ Real.exp C * ‖w‖ := by
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) C := by
    rw [Metric.mem_closedBall, dist_self]
    exact (norm_nonneg w).trans hw
  have hw' : w ∈ Metric.closedBall (0 : ℂ) C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hw
  have hbound : ∀ u ∈ Metric.closedBall (0 : ℂ) C,
      ‖Complex.exp u‖ ≤ Real.exp C := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm u).trans hu)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.exp) (f' := Complex.exp)
    (s := Metric.closedBall (0 : ℂ) C)
    (x := 0) (y := w) (C := Real.exp C)
    (fun u _ => (Complex.hasDerivAt_exp u).hasDerivWithinAt)
    hbound (convex_closedBall (0 : ℂ) C) h0 hw'
  simpa only [Complex.exp_zero, sub_zero] using h

theorem outer_estimate {f G : ℂ → ℂ} {A : ℂ} {ρ a C : ℝ}
    (hr : 0 < ρ) (ha : Real.pi * ρ < a) (hc : 0 < C)
    (hf : ∀ z ∈ upper, f z = A * Complex.exp (G z - Complex.I * Real.pi * ρ * z))
    (hg : ∀ z : ℂ, 1 ≤ z.im → ‖G z‖ ≤ C * Real.exp (-a * z.im)) :
    ∃ (B d : ℝ), 0 < B ∧ 0 < d ∧ ∀ z : ℂ, 1 ≤ z.im →
      ‖f z - (A * Complex.exp (-Complex.I * Real.pi * ρ * z) +
        conj A * Complex.exp (Complex.I * Real.pi * ρ * z))‖ ≤ B * Real.exp (-d * z.im) := by
  let b : ℝ := Real.pi * ρ
  have hb : 0 < b := mul_pos Real.pi_pos hr
  have hab : b < a := ha
  have ha0 : 0 < a := hb.trans hab
  let d : ℝ := min b (a - b)
  have hd : 0 < d := lt_min hb (sub_pos.mpr hab)
  let K : ℝ := ‖A‖ * Real.exp C * C
  have hK : 0 ≤ K :=
    mul_nonneg (mul_nonneg (norm_nonneg A) (Real.exp_pos C).le) hc.le
  refine ⟨K + ‖A‖ + 1, d, ?_, hd, ?_⟩
  · exact add_pos_of_nonneg_of_pos (add_nonneg hK (norm_nonneg A)) zero_lt_one
  intro z hz
  have hy : 0 < z.im := lt_of_lt_of_le zero_lt_one hz
  have hu : z ∈ upper := hy
  have hG : ‖G z‖ ≤ C * Real.exp (-a * z.im) := hg z hz
  have hGC : ‖G z‖ ≤ C := by
    refine hG.trans (mul_le_of_le_one_right hc.le ?_)
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha0.le) hy.le)
  have hinc : ‖Complex.exp (G z) - 1‖ ≤
      Real.exp C * (C * Real.exp (-a * z.im)) :=
    (outer_exp_increment (G z) C hGC).trans
      (mul_le_mul_of_nonneg_left hG (Real.exp_pos C).le)
  have hdec (r : ℝ) (hdr : d ≤ r) :
      Real.exp (-r * z.im) ≤ Real.exp (-d * z.im) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hdr) hy.le)
  let w : ℂ := Complex.I * Real.pi * ρ * z
  have hw : w.re = -(b * z.im) := by
    simp only [w, b, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      mul_zero, one_mul, zero_add, sub_zero, zero_sub]
  have hphase : -Complex.I * Real.pi * ρ * z = -w := by
    simp only [w, neg_mul]
  have hfz : f z = A * Complex.exp (G z - w) := hf z hu
  have hmain : ‖f z - A * Complex.exp (-w)‖ ≤
      K * Real.exp (-d * z.im) := by
    calc
      ‖f z - A * Complex.exp (-w)‖ =
          ‖A * Complex.exp (-w) * (Complex.exp (G z) - 1)‖ := by
        rw [hfz, sub_eq_add_neg (G z) w, add_comm (G z) (-w),
          Complex.exp_add, mul_sub, mul_one, mul_assoc]
      _ = ‖A‖ * Real.exp (b * z.im) * ‖Complex.exp (G z) - 1‖ := by
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.neg_re, hw, neg_neg]
      _ ≤ ‖A‖ * Real.exp (b * z.im) *
          (Real.exp C * (C * Real.exp (-a * z.im))) :=
        mul_le_mul_of_nonneg_left hinc
          (mul_nonneg (norm_nonneg A) (Real.exp_pos (b * z.im)).le)
      _ = K * Real.exp (-(a - b) * z.im) := by
        rw [show -(a - b) * z.im = b * z.im + -a * z.im by ring,
          Real.exp_add]
        unfold K
        ring
      _ ≤ K * Real.exp (-d * z.im) :=
        mul_le_mul_of_nonneg_left
          (hdec (a - b) (min_le_right b (a - b))) hK
  have hconj : ‖conj A * Complex.exp w‖ ≤
      ‖A‖ * Real.exp (-d * z.im) := by
    rw [norm_mul, Complex.norm_conj, Complex.norm_exp, hw, ← neg_mul]
    exact mul_le_mul_of_nonneg_left
      (hdec b (min_le_left b (a - b))) (norm_nonneg A)
  rw [hphase, sub_add_eq_sub_sub]
  calc
    _ ≤ ‖f z - A * Complex.exp (-w)‖ + ‖conj A * Complex.exp w‖ :=
      norm_sub_le (f z - A * Complex.exp (-w)) (conj A * Complex.exp w)
    _ ≤ K * Real.exp (-d * z.im) + ‖A‖ * Real.exp (-d * z.im) :=
      add_le_add hmain hconj
    _ = (K + ‖A‖) * Real.exp (-d * z.im) :=
      (add_mul K ‖A‖ (Real.exp (-d * z.im))).symm
    _ ≤ (K + ‖A‖ + 1) * Real.exp (-d * z.im) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.exp_pos (-d * z.im)).le

end FourierGaps.Line
