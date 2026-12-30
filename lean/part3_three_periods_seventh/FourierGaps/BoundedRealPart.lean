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

theorem affine_real_growth {G : ℂ → ℂ} (hg : Differentiable ℂ G) {A B : ℝ} (ha : 0 ≤ A)
    (hb : 0 ≤ B) (h : ∀ z : ℂ, |(G z).re| ≤ A + B*|z.im|) :
    ∀ z, G z = G 0 + deriv G 0 * z := by
  have hbound (z : ℂ) : ‖deriv G z‖ ≤ Real.exp (2 * A + 3 * B) := by
    let R : ℝ := 1 + |z.im|
    have hR1 : 1 ≤ R := le_add_of_nonneg_right (abs_nonneg z.im)
    have hR : 0 < R := zero_lt_one.trans_le hR1
    have hz : |z.im| ≤ R := le_add_of_nonneg_left zero_le_one
    let H : ℂ → ℂ := fun w => Complex.exp ((G w - G z) / (R : ℂ))
    have hH (w : ℂ) : HasDerivAt H (H w * (deriv G w / (R : ℂ))) w :=
      (((hg w).hasDerivAt.sub_const (G z)).div_const (R : ℂ)).cexp
    have hdiff : Differentiable ℂ H := fun w => (hH w).differentiableAt
    have hcenter : H z = 1 := by
      simp only [H, sub_self, zero_div, Complex.exp_zero]
    have hdisk (w : ℂ) (hw : w ∈ Metric.closedBall z R) :
        ‖H w‖ ≤ Real.exp (2 * A + 3 * B) := by
      have hd : ‖w - z‖ ≤ R := by
        rw [← dist_eq_norm]
        exact Metric.mem_closedBall.mp hw
      have him : |w.im| ≤ R + R := by
        calc
          |w.im| = |(w - z).im + z.im| := by
            rw [Complex.sub_im, sub_add_cancel]
          _ ≤ |(w - z).im| + |z.im| := abs_add_le _ _
          _ ≤ R + R := add_le_add ((Complex.abs_im_le_norm (w - z)).trans hd) hz
      unfold H
      rw [Complex.norm_exp, Real.exp_le_exp, Complex.div_ofReal_re, Complex.sub_re,
        div_le_iff₀ hR]
      linarith only [(le_abs_self (G w).re).trans (h w),
        (neg_le_abs (G z).re).trans (h z), le_mul_of_one_le_right ha hR1,
        mul_le_mul_of_nonneg_left him hb, mul_le_mul_of_nonneg_left hz hb]
    have hc : ‖deriv H z‖ ≤ Real.exp (2 * A + 3 * B) / R :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        (c := z) (f := H) hR hdiff.diffContOnCl
        (fun w hw => hdisk w (Metric.sphere_subset_closedBall hw))
    rw [(hH z).deriv, hcenter, one_mul, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR] at hc
    exact (div_le_div_iff_of_pos_right hR).mp hc
  have hbdd : Bornology.IsBounded (Set.range (deriv G)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.exp (2 * A + 3 * B), ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hbound z
  have hconst (z : ℂ) : deriv G z = deriv G 0 :=
    hg.deriv.apply_eq_apply_of_bounded hbdd z 0
  let F : ℂ → ℂ := fun z => G z - deriv G 0 * z
  have hF (z : ℂ) : HasDerivAt F 0 z := by
    have hlin : HasDerivAt (fun w : ℂ => deriv G 0 * w) (deriv G 0) z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul (deriv G 0)
    refine ((hg z).hasDerivAt.fun_sub hlin).congr_deriv ?_
    rw [hconst z, sub_self]
  have hdiff : Differentiable ℂ F := fun z => (hF z).differentiableAt
  intro z
  have heq : F z = F 0 :=
    is_const_of_deriv_eq_zero hdiff (fun w => (hF w).deriv) z 0
  apply sub_eq_iff_eq_add.mp
  simpa only [F, mul_zero, sub_zero] using heq

end Line
end FourierGaps
