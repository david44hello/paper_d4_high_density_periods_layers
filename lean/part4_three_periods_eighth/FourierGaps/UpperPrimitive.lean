-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineKernel
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section
noncomputable section

namespace FourierGaps
namespace Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate ContDiff

set_option autoImplicit false

theorem upper_primitive {L : ℂ → ℂ} (hl : DifferentiableOn ℂ L upper) :
    ∃ G : ℂ → ℂ, ∀ z ∈ upper, HasDerivAt G (L z) z := by
  classical
  let r (z : ℂ) : ℝ :=
    max 1 ((z.re ^ 2 + z.im ^ 2) / (2 * z.im) + 1)
  let B (z : ℂ) : Set ℂ :=
    Metric.ball (Complex.I * (r z : ℂ)) (r z)
  have hr (z : ℂ) : 1 ≤ r z := le_max_left _ _
  have hrpos (z : ℂ) : 0 < r z :=
    lt_of_lt_of_le zero_lt_one (hr z)
  have hball (z w : ℂ) :
      w ∈ B z ↔ w.re ^ 2 + w.im ^ 2 < r z * (2 * w.im) := by
    change w ∈ Metric.ball (Complex.I * (r z : ℂ)) (r z) ↔ _
    rw [Metric.mem_ball, dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq,
      Real.sqrt_lt' (hrpos z)]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, sub_zero, zero_add]
    constructor <;> intro h <;> nlinarith only [h]
  have hsub (z : ℂ) : B z ⊆ upper := by
    intro w hw
    change 0 < w.im
    have hp : 0 < r z * (2 * w.im) :=
      lt_of_le_of_lt (add_nonneg (sq_nonneg w.re) (sq_nonneg w.im))
        ((hball z w).mp hw)
    have hwpos : 0 < 2 * w.im :=
      pos_of_mul_pos_right hp (hrpos z).le
    exact pos_of_mul_pos_right hwpos (by norm_num)
  have hI (z : ℂ) : Complex.I ∈ B z := by
    rw [hball z Complex.I, Complex.I_re, Complex.I_im]
    norm_num
    linarith only [hr z]
  have hmem (z : ℂ) (hz : z ∈ upper) : z ∈ B z := by
    change 0 < z.im at hz
    apply (hball z z).mpr
    apply (div_lt_iff₀ (show 0 < 2 * z.im by positivity)).mp
    exact lt_of_lt_of_le (lt_add_of_pos_right _ zero_lt_one) (le_max_right _ _)
  have hopen (z : ℂ) : IsOpen (B z) := Metric.isOpen_ball
  have hconv (z : ℂ) : Convex ℝ (B z) := convex_ball _ _
  have hlocal (z : ℂ) :
      ∃ g : ℂ → ℂ, g Complex.I = 0 ∧ ∀ w ∈ B z, HasDerivAt g (L w) w := by
    have hd : DifferentiableOn ℂ L
        (Metric.ball (Complex.I * (r z : ℂ)) (r z)) :=
      hl.mono (hsub z)
    exact hd.isExactOn_ball.with_val_at Complex.I 0
  choose g hgI hg using hlocal
  have hagree (z w : ℂ) : Set.EqOn (g z) (g w) (B z ∩ B w) := by
    refine ((hopen z).inter (hopen w)).eqOn_of_deriv_eq (x := Complex.I)
      ((hconv z).inter (hconv w)).isPreconnected ?_ ?_ ?_
      ⟨hI z, hI w⟩ ((hgI z).trans (hgI w).symm)
    · intro u hu
      exact (hg z u hu.1).differentiableAt.differentiableWithinAt
    · intro u hu
      exact (hg w u hu.2).differentiableAt.differentiableWithinAt
    · intro u hu
      exact (hg z u hu.1).deriv.trans (hg w u hu.2).deriv.symm
  refine ⟨fun z => g z z, ?_⟩
  intro z hz
  refine (hg z z (hmem z hz)).congr_of_eventuallyEq ?_
  filter_upwards [(hopen z).mem_nhds (hmem z hz)] with w hw
  exact hagree w z (show w ∈ B w ∩ B z from ⟨hmem w (hsub z hw), hw⟩)

end Line
end FourierGaps
