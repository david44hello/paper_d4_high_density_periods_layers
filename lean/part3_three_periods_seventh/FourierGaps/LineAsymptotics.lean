-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FieldBounds
public import FourierGaps.PrimitiveLimit
public import FourierGaps.UpperPrimitive
public import FourierGaps.LineStrip

/-!
# Uniform leading term in the upper half-plane
Version 1.00. A primitive of the decaying field tends to a common constant
on all vertical rays. Subtract it before taking the exponential.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

variable {I : Type} {p : I → ℝ} {ρ : ℝ} {f : ℂ → ℂ}

theorem normalized_primitive (W : Window) (ht : LineTB p)
    (hf : Solution p (fun z => field W p z - Complex.I * Real.pi * ρ) f) :
    ∃ (G : ℂ → ℂ) (C : ℝ), 0 < C ∧ (∀ z ∈ upper, HasDerivAt G (field W p z) z) ∧
      ∀ z : ℂ, 1 ≤ z.im → ‖G z‖ ≤ C * Real.exp (-(2*Real.pi*W.a) * z.im) := by
  obtain ⟨g,hg⟩ := upper_primitive (field_hol W hf)
  obtain ⟨B,hB,h⟩ := field_upper W ht
  have ha := W.pos
  have hw : 0 < 2*Real.pi*W.a := by positivity
  obtain ⟨L,hL⟩ := primitive_limit (G := g) hB hw (fun z hz =>
    (hg z hz).differentiableAt) (by
      intro z hz
      have hz' : z ∈ upper := zero_lt_one.trans_le hz
      rw [(hg z hz').deriv]
      exact h z hz)
  exact ⟨fun z => g z - L, B/(2*Real.pi*W.a), by positivity,
    fun z hz => (hg z hz).sub_const L, hL⟩

theorem leading_exp (W : Window) (ht : LineTB p) (hr : 0 < ρ)
    (hf : Solution p (fun z => field W p z - Complex.I * Real.pi * ρ) f) :
    (∃ C : ℝ, ∀ z : ℂ, 0 < z.im → z.im ≤ 1 → ‖f z‖ ≤ C) ∧
    ∃ (A : ℂ) (G : ℂ → ℂ) (C : ℝ), A ≠ 0 ∧ 0 < C ∧
      (∀ z ∈ upper, f z = A * Complex.exp (G z - Complex.I * Real.pi * ρ * z)) ∧
      ∀ z : ℂ, 1 ≤ z.im → ‖G z‖ ≤ C * Real.exp (-(2*Real.pi*W.a) * z.im) := by
  obtain ⟨G,C,hC,hg,h⟩ := normalized_primitive W ht hf
  have hd (z) (hz : z ∈ upper) := (hg z hz).differentiableAt
  obtain ⟨A,hA,ha⟩ := primitive_factor (ρ := ρ) (f := f) (G := G)
    (fun z hz => by rw [(hg z hz).deriv]; exact hf.ode z hz)
    hd (hf.nonzero (by simp [upper]))
  refine ⟨?_, A,G,C,hA,hC,ha,h⟩
  obtain ⟨B,hB,hb⟩ := field_im W ht
  refine ⟨‖A‖ * Real.exp (C+B+Real.pi*ρ), fun z hz hz' => ?_⟩
  have hi : (G (z.re + Complex.I)).re ≤ C := by
    have hu : ((z.re:ℂ) + Complex.I).im = 1 := by simp
    have he := h _ hu.ge
    rw [hu, mul_one] at he
    have hp := W.pos
    exact (Complex.re_le_norm _).trans (he.trans (mul_le_of_le_one_right hC.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))))
  have hg' := primitive_strip (C := B) hd (fun w hw => by
    rw [(hg w hw).deriv]; exact hb w hw) z hz hz'
  rw [ha z hz, norm_mul, Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  linarith only [hi,hg',mul_nonneg hB.le hz.le,
    mul_le_mul_of_nonneg_left hz' (mul_pos Real.pi_pos hr).le]

end FourierGaps.Line
