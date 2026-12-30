-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Band

@[expose] public section
noncomputable section
namespace FourierGaps
namespace Line

set_option autoImplicit false

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

theorem sin_quotient {F : ℂ → ℂ} (hf : Differentiable ℂ F) (hz : ∀ n : ℤ, F n = 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, F z = Complex.sin (Real.pi * z) * G z := by
  let S : ℂ → ℂ := fun z => Complex.sin (Real.pi * z)
  have hpi : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hSderiv (z : ℂ) :
      HasDerivAt S (Complex.cos ((Real.pi : ℂ) * z) * (Real.pi : ℂ)) z := by
    have hlin : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w) (Real.pi : ℂ) z := by
      simpa only [id_eq, mul_one] using
        (hasDerivAt_id z).const_mul (Real.pi : ℂ)
    exact hlin.csin
  have hS : Differentiable ℂ S :=
    fun z => (hSderiv z).differentiableAt
  have hzero (z : ℂ) (h : S z = 0) : F z = 0 := by
    change Complex.sin ((Real.pi : ℂ) * z) = 0 at h
    obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp h
    have hzn : z = (n : ℂ) :=
      mul_right_cancel₀ hpi ((mul_comm z (Real.pi : ℂ)).trans hn)
    rw [hzn]
    exact hz n
  have hsimple (z : ℂ) (h : S z = 0) : deriv S z ≠ 0 := by
    have hcos : Complex.cos ((Real.pi : ℂ) * z) ≠ 0 := by
      intro hc
      have hid : S z ^ 2 + Complex.cos ((Real.pi : ℂ) * z) ^ 2 = 1 :=
        Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * z)
      simp only [h, hc, sq, zero_mul, zero_add] at hid
      exact zero_ne_one hid
    rw [(hSderiv z).deriv]
    exact mul_ne_zero hcos hpi
  let G : ℂ → ℂ := fun z =>
    if S z = 0 then deriv F z / deriv S z else F z / S z
  have hquot (z : ℂ) (h : S z ≠ 0) : G z = F z / S z := by
    simp only [G, ite_eq_right h]
  have hfac (z : ℂ) : F z = S z * G z := by
    by_cases h : S z = 0
    · rw [hzero z h, h, zero_mul]
    · rw [mul_comm (S z) (G z), hquot z h, div_mul_cancel₀ _ h]
  refine ⟨G, ?_, hfac⟩
  intro z
  by_cases h : S z = 0
  · have hdF : DifferentiableAt ℂ (dslope F z) z :=
      ((hf.analyticAt z).dslope z).differentiableAt
    have hdS : DifferentiableAt ℂ (dslope S z) z :=
      ((hS.analyticAt z).dslope z).differentiableAt
    have hne : dslope S z z ≠ 0 := by
      rw [dslope_same]
      exact hsimple z h
    refine (hdF.div hdS hne).congr_of_eventuallyEq ?_
    filter_upwards [hdS.continuousAt.eventually_ne hne] with w hw
    change G w = dslope F z w / dslope S z w
    by_cases hwz : w = z
    · subst w
      simp only [G, ite_eq_left h, dslope_same]
    · have hSw : (w - z) * dslope S z w = S w := by
        simpa only [smul_eq_mul] using sub_smul_dslope_of_zero h w
      have hFw : (w - z) * dslope F z w = F w := by
        simpa only [smul_eq_mul] using sub_smul_dslope_of_zero (hzero z h) w
      apply (eq_div_iff hw).mpr
      apply mul_left_cancel₀ (sub_ne_zero.mpr hwz)
      rw [mul_comm (G w) (dslope S z w), ← mul_assoc, hSw, hFw, hfac w]
  · refine ((hf z).div (hS z) h).congr_of_eventuallyEq ?_
    filter_upwards [(hS z).continuousAt.eventually_ne h] with w hw
    exact hquot w hw

end Line
end FourierGaps
