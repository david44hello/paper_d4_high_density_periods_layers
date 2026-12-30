-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.EntireLine

/-!
# Upper half-plane control
Version 1.00. The singular part of every term has nonpositive imaginary part.
This gives a uniform one-sided bound right down to the real axis.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

variable {I : Type} {p : I → ℝ}

private theorem K_im (W : Window) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, 0 < z.im →
      (W.K z).im ≤ B * (1 + z.re^2)⁻¹ := by
  obtain ⟨C,hC,hk⟩ := W.K_upper
  obtain ⟨D,hD,hj⟩ := W.J_bound 1
  refine ⟨2*(C+D), by positivity, fun z hz => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hsq : z.re^2 ≤ ‖z‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2
  rcases le_total 1 (z.re ^ 2) with h|h
  · have he := hk z hz
    have he' : Real.exp (-2 * Real.pi * W.a * z.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have ha := W.pos
        rw [neg_mul,neg_mul,neg_mul]
        exact neg_nonpos.mpr (by positivity))
    have hh : 1 + z.re^2 ≤ 2 * ‖z‖^2 := by linarith only [h,hsq]
    have hb := mul_le_mul (Complex.im_le_norm (W.K z)) hh (by positivity) (norm_nonneg _)
    linarith only [hb,he,mul_le_of_le_one_right hC.le he',hD]
  · have hneg : (z⁻¹).im ≤ 0 := by
      rw [Complex.inv_im]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) (Complex.normSq_nonneg _)
    have hd : (W.K z).im ≤ D := by
      rw [Window.K,Complex.add_im]
      linarith only [hneg,Complex.im_le_norm (W.J z),hj z (by linarith only [hz])]
    exact (mul_le_mul hd (show 1 + z.re^2 ≤ 2 by linarith only [h])
      (by positivity) hD.le).trans (by linarith only [hC])

theorem field_im (W : Window) (ht : LineTB p) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ upper, (field W p z).im ≤ B := by
  obtain ⟨B,hB,h⟩ := K_im W
  obtain ⟨C,hC,hw⟩ := ht.weights
  refine ⟨B*C, by positivity, fun z hz => ?_⟩
  have hs := field_sum W ht z
  obtain ⟨hs',hle⟩ := hw z.re
  have hp (i : I) : (W.K (z - p i)).im ≤ B * (1 + (p i - z.re)^2)⁻¹ := by
    have he := h (z - p i) (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using
      (show 0 < z.im from hz))
    simpa only [Complex.sub_re,Complex.ofReal_re,sub_sq_comm z.re (p i)] using he
  rw [field, Complex.im_tsum hs]
  have hi : Summable (fun i => (W.K (z - p i)).im) := by
    refine Summable.of_norm_bounded hs.norm (fun i => ?_)
    rw [Real.norm_eq_abs]
    exact Complex.abs_im_le_norm _
  refine (hi.tsum_le_tsum hp (hs'.mul_left B)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hle hB.le

theorem field_upper (W : Window) (ht : LineTB p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ z.im →
      ‖field W p z‖ ≤ C * Real.exp (-(2*Real.pi*W.a) * z.im) := by
  obtain ⟨B,hB,h⟩ := W.K_upper
  obtain ⟨C,hC,hw⟩ := ht.weights
  refine ⟨B*C, by positivity, fun z hz => ?_⟩
  have hs := field_sum W ht z
  obtain ⟨hs',hle⟩ := hw z.re
  let a := B * Real.exp (-(2*Real.pi*W.a) * z.im)
  have ha : 0 ≤ a := mul_nonneg hB.le (Real.exp_pos _).le
  have hp (i : I) : ‖W.K (z-p i)‖ ≤ a * (1+(p i-z.re)^2)⁻¹ := by
    have hi : (z-p i).im = z.im := by simp
    have hk := h (z-p i) (by rw [hi]; linarith only [hz])
    rw [hi, neg_mul, neg_mul] at hk
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans hk
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hi, Complex.sub_re,Complex.ofReal_re]
    nlinarith only [hz]
  refine (norm_tsum_le_tsum_norm hs.norm).trans
    ((hs.norm.tsum_le_tsum hp (hs'.mul_left a)).trans ?_)
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hle ha).trans_eq (by unfold a; ring)

end FourierGaps.Line
