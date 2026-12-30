-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Twin
import all FourierGaps.OuterEstimate

/-!
# Growth estimates on the upper half-plane
Version 1.00. All growth rates are measured in the imaginary part, with the
factor of two pi included. Negative rates express uniform decay.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

variable {I : Type} {p : I → ℝ} {u h : ℝ} {w : I → ℂ}
  {f G A B E : ℂ → ℂ} {a b : ℝ}

namespace UpBound

theorem mono (h : UpBound a f) (hab : a ≤ b) : UpBound b f := by
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨C,hC,fun z hz => (hh z hz).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hab (zero_le_one.trans hz))) hC.le

theorem congr (h : UpBound a f) (he : ∀ z : ℂ, 1 ≤ z.im → G z = f z) : UpBound a G := by
  obtain ⟨C,hC,hh⟩ := h
  exact ⟨C,hC,fun z hz => by rw [he z hz]; exact hh z hz⟩

theorem add (h : UpBound a f) (k : UpBound a G) :
    UpBound a (fun z => f z + G z) := by
  obtain ⟨C,hC,hh⟩ := h
  obtain ⟨D,hD,kk⟩ := k
  refine ⟨C+D,add_pos hC hD,fun z hz => (norm_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hh z hz) (kk z hz)

theorem sub (h : UpBound a f) (k : UpBound a G) :
    UpBound a (fun z => f z - G z) := by
  obtain ⟨C,hC,hh⟩ := h
  obtain ⟨D,hD,kk⟩ := k
  refine ⟨C+D,add_pos hC hD,fun z hz => (norm_sub_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hh z hz) (kk z hz)

theorem mul (h : UpBound a f) (k : UpBound b G) :
    UpBound (a+b) (fun z => f z * G z) := by
  obtain ⟨C,hC,hh⟩ := h
  obtain ⟨D,hD,kk⟩ := k
  refine ⟨C*D,mul_pos hC hD,fun z hz => ?_⟩
  rw [norm_mul,add_mul,Real.exp_add,mul_mul_mul_comm]
  exact mul_le_mul (hh z hz) (kk z hz) (norm_nonneg _) (by positivity)

theorem scale (h : UpBound a f) (c : ℂ) : UpBound a (fun z => c * f z) := by
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨(‖c‖ + 1)*C,by positivity,fun z hz => ?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (hh z hz) (norm_nonneg _) (by positivity)

end UpBound

theorem exp_spin (u : ℝ) (z : ℂ) : ‖Complex.exp (spin u * z)‖ =
    Real.exp (-(Real.pi*u) * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [spin,Complex.mul_re,Complex.mul_im]

theorem exp_spin_neg (u : ℝ) (z : ℂ) : ‖Complex.exp (-spin u * z)‖ =
    Real.exp (Real.pi*u * z.im) := by
  rw [neg_mul,Complex.norm_exp]
  congr 1
  simp [spin,Complex.mul_re,Complex.mul_im]

theorem leading_growth {c : ℂ} {C : ℝ}
    (ha : 0 < a) (hc : 0 < C)
    (hf : ∀ z ∈ upper, f z = c * Complex.exp (G z - spin u * z))
    (hg : ∀ z : ℂ, 1 ≤ z.im → ‖G z‖ ≤ C * Real.exp (-a * z.im)) :
    UpBound (Real.pi*u) f ∧
      UpBound (Real.pi*u-a) (fun z => f z - c * Complex.exp (-spin u*z)) := by
  have hm (z : ℂ) (hz : 1 ≤ z.im) : ‖G z‖ ≤ C :=
    (hg z hz).trans (mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (zero_le_one.trans hz))))
  have he (z : ℂ) (hz : 1 ≤ z.im) : f z = c * (Complex.exp (G z) * Complex.exp (-spin u*z)) := by
    rw [hf z (show 0 < z.im from zero_lt_one.trans_le hz),← Complex.exp_add,neg_mul,sub_eq_add_neg]
  constructor
  · refine UpBound.congr (UpBound.scale (f := fun z => Complex.exp (G z) *
      Complex.exp (-spin u*z)) ?_ c) he
    refine ⟨Real.exp C,Real.exp_pos _,fun z hz => ?_⟩
    rw [norm_mul,exp_spin_neg,Complex.norm_exp]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hm z hz))) (Real.exp_pos _).le
  · have main : UpBound (-a) (fun z => Complex.exp (G z) - 1) := by
      refine ⟨Real.exp C * C,by positivity,fun z hz => ?_⟩
      rw [mul_assoc]
      exact (outer_exp_increment _ _ (hm z hz)).trans
        (mul_le_mul_of_nonneg_left (hg z hz) (Real.exp_pos _).le)
    have wave : UpBound (Real.pi*u) (fun z => Complex.exp (-spin u*z)) :=
      ⟨1,one_pos,fun z _ => by rw [exp_spin_neg,one_mul]⟩
    rw [sub_eq_add_neg]
    apply ((wave.mul main).scale c).congr
    intro z hz
    rw [he z hz]
    ring

end FourierGaps.Line
