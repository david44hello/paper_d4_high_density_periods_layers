-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Band
public import FourierGaps.BoundedRealPart

@[expose] public section
noncomputable section
namespace FourierGaps.Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

set_option autoImplicit false

private theorem phase_log_primitive {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hne : ∀ z : ℂ, F z ≠ 0) :
    ∃ G : ℂ → ℂ, G 0 = 0 ∧ Differentiable ℂ G ∧
      ∀ z : ℂ, F z = F 0 * Complex.exp (G z) := by
  have hD : Differentiable ℂ (fun z : ℂ => deriv F z / F z) :=
    hF.deriv.div hF hne
  obtain ⟨G, hG0, hprim⟩ := hD.isExactOn_univ.with_val_at 0 0
  have dG (z : ℂ) : HasDerivAt G (deriv F z / F z) z :=
    hprim z (Set.mem_univ z)
  refine ⟨G, hG0, fun z => (dG z).differentiableAt, ?_⟩
  let H : ℂ → ℂ := fun z => F z * Complex.exp (-G z)
  have hH (z : ℂ) : HasDerivAt H 0 z := by
    have hf' : HasDerivAt F (deriv F z / F z * F z) z := by
      rw [div_mul_cancel₀ _ (hne z)]
      exact (hF z).hasDerivAt
    refine (hf'.fun_mul (dG z).fun_neg.cexp).congr_deriv ?_
    ring
  intro z
  have hconst : H z = H 0 := by
    refine isOpen_univ.is_const_of_deriv_eq_zero (f := H)
      isPreconnected_univ ?_ ?_ (Set.mem_univ z) (Set.mem_univ 0)
    · intro w _
      exact (hH w).differentiableAt.differentiableWithinAt
    · intro w _
      exact (hH w).deriv
  change F z * Complex.exp (-G z) = F 0 * Complex.exp (-G 0) at hconst
  rw [hG0, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

theorem phase_log {F : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r) (hf : Growth r F)
    (h : ∀ z, F z * mirror F z = 1) :
    ∃ t : ℝ, ∀ z, F z = F 0 * freq t z := by
  obtain ⟨hF, C, hC, hbound⟩ := hf
  have hne (z : ℂ) : F z ≠ 0 := by
    intro hz
    have he := h z
    rw [hz, zero_mul] at he
    exact zero_ne_one he
  obtain ⟨G, hG0, hG, hrep⟩ := phase_log_primitive hF hne
  have hprod (z : ℂ) : ‖F z‖ * ‖F (conj z)‖ = 1 := by
    simpa only [mirror, norm_mul, Complex.norm_conj, norm_one] using
      congrArg (fun w : ℂ => ‖w‖) (h z)
  have hunit (z : ℂ) (hz : conj z = z) : ‖F z‖ = 1 := by
    have he := hprod z
    rw [hz] at he
    apply mul_right_cancel₀ (show ‖F z‖ + 1 ≠ 0 by positivity)
    rw [mul_add, he, mul_one, one_mul, add_comm]
  have hnorm (z : ℂ) : ‖F z‖ = Real.exp (G z).re := by
    rw [hrep z, norm_mul, hunit 0 (by simp), one_mul, Complex.norm_exp]
  have hneg (z : ℂ) : Real.exp (-(G z).re) = ‖F (conj z)‖ := by
    apply mul_left_cancel₀ (Real.exp_pos (G z).re).ne'
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, ← hnorm z, hprod z]
  have hGb (z : ℂ) :
      |(G z).re| ≤ Real.log C + 2 * Real.pi * r * |z.im| := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · rw [neg_le, ← Real.exp_le_exp, hneg z, Real.exp_add, Real.exp_log hC]
      simpa only [Complex.conj_im, abs_neg] using hbound (conj z)
    · rw [← Real.exp_le_exp, ← hnorm z, Real.exp_add, Real.exp_log hC]
      exact hbound z
  have hA : 0 ≤ Real.log C := by
    simpa only [hG0, Complex.zero_re, Complex.zero_im, abs_zero,
      mul_zero, add_zero] using hGb 0
  have hB : 0 ≤ 2 * Real.pi * r := by positivity
  have haff := affine_real_growth hG hA hB hGb
  have hG1 : G 1 = deriv G 0 := by
    rw [haff 1, hG0, zero_add, mul_one]
  have hre : (deriv G 0).re = 0 := by
    apply Real.exp_strictMono.injective
    rw [← hG1, ← hnorm 1, hunit 1 (by simp), Real.exp_zero]
  let t : ℝ := (deriv G 0).im / (2 * Real.pi)
  have ht : t * (2 * Real.pi) = (deriv G 0).im :=
    div_mul_cancel₀ (deriv G 0).im (show 2 * Real.pi ≠ 0 by positivity)
  have hcoef : deriv G 0 = 2 * Real.pi * Complex.I * (t : ℂ) := by
    calc
      deriv G 0 = ((deriv G 0).im : ℂ) * Complex.I := by
        simpa only [hre, Complex.ofReal_zero, zero_add] using
          (Complex.re_add_im (deriv G 0)).symm
      _ = _ := by
        rw [← ht]
        push_cast
        ring
  refine ⟨t, fun z => ?_⟩
  rw [freq, hrep z, haff z, hG0, zero_add, hcoef]

end FourierGaps.Line
