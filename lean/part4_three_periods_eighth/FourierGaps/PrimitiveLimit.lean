-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineKernel

@[expose] public section
noncomputable section
namespace FourierGaps
namespace Line

set_option autoImplicit false

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate ContDiff

private def primitivePoint (x t : ℝ) : ℂ :=
  (x : ℂ) + (t : ℂ) * Complex.I

private theorem primitivePoint_im (x t : ℝ) :
    (primitivePoint x t).im = t := by
  unfold primitivePoint
  rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
    Complex.ofReal_re, zero_add]

-- Compare the vertical displacement with the difference of exponential tails.
private theorem primitive_vertical {G : ℂ → ℂ} {C a : ℝ}
    (hc : 0 < C) (ha : 0 < a)
    (hg : ∀ z ∈ upper, DifferentiableAt ℂ G z)
    (h : ∀ z : ℂ, 1 ≤ z.im → ‖deriv G z‖ ≤ C * Real.exp (-a * z.im))
    (x u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) :
    dist (G (primitivePoint x u)) (G (primitivePoint x v)) ≤
      C / a * Real.exp (-a * u) := by
  let F : ℝ → ℂ := fun t =>
    G (primitivePoint x t) - G (primitivePoint x u)
  let D : ℝ → ℂ := fun t =>
    deriv G (primitivePoint x t) * Complex.I
  let B : ℝ → ℝ := fun t =>
    C / a * Real.exp (-a * u) - C / a * Real.exp (-a * t)
  have hF (t : ℝ) (ht : u ≤ t) : HasDerivAt F (D t) t := by
    have hmem : primitivePoint x t ∈ upper := by
      change 0 < (primitivePoint x t).im
      rw [primitivePoint_im]
      exact zero_lt_one.trans_le (hu.trans ht)
    have hp : HasDerivAt (primitivePoint x) Complex.I t := by
      have hd :=
        ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
      rw [Complex.ofReal_one, one_mul] at hd
      exact hd
    exact ((hg (primitivePoint x t) hmem).hasDerivAt.comp t hp).sub_const
      (G (primitivePoint x u))
  have hB (t : ℝ) : HasDerivAt B (C * Real.exp (-a * t)) t := by
    have he : HasDerivAt (fun s : ℝ => -a * s) (-a) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-a)
    have hd := (he.exp.const_mul (C / a)).const_sub
      (C / a * Real.exp (-a * u))
    have heq :
        -(C / a * (Real.exp (-a * t) * (-a))) =
          C * Real.exp (-a * t) := by
      calc
        _ = (C / a * a) * Real.exp (-a * t) := by ring
        _ = _ := by rw [div_mul_cancel₀ C ha.ne']
    rw [heq] at hd
    exact hd
  have hD (t : ℝ) (ht : t ∈ Set.Ico u v) :
      ‖D t‖ ≤ C * Real.exp (-a * t) := by
    have ht' : 1 ≤ (primitivePoint x t).im := by
      rw [primitivePoint_im]
      exact hu.trans ht.1
    have hh := h (primitivePoint x t) ht'
    rw [primitivePoint_im] at hh
    dsimp only [D]
    rw [norm_mul, Complex.norm_I, mul_one]
    exact hh
  have hBv : ‖F v‖ ≤ B v := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := F) (f' := D) (a := u) (b := v)
      (B := B) (B' := fun t => C * Real.exp (-a * t))
      (x := v) ?_ ?_ ?_ hB hD ⟨huv, le_rfl⟩
    · intro t ht
      exact (hF t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      exact (hF t ht.1).hasDerivWithinAt
    · simp [F, B]
  have hnonneg : 0 ≤ C / a * Real.exp (-a * v) :=
    mul_nonneg (div_nonneg hc.le ha.le) (Real.exp_pos _).le
  rw [dist_comm, dist_eq_norm]
  exact hBv.trans (sub_le_self _ hnonneg)

-- On a horizontal line the derivative bound is constant.
private theorem primitive_horizontal {G : ℂ → ℂ} {C a : ℝ}
    (hg : ∀ z ∈ upper, DifferentiableAt ℂ G z)
    (h : ∀ z : ℂ, 1 ≤ z.im → ‖deriv G z‖ ≤ C * Real.exp (-a * z.im))
    (x t : ℝ) (ht : 1 ≤ t) :
    dist (G (primitivePoint x t)) (G (primitivePoint 0 t)) ≤
      C * Real.exp (-a * t) * ‖(x : ℂ)‖ := by
  let S : Set ℂ := {w | w.im = t}
  have hs : Convex ℝ S :=
    convex_hyperplane Complex.imLm.isLinear t
  have hd : ∀ w ∈ S, DifferentiableAt ℂ G w := by
    intro w hw
    change w.im = t at hw
    apply hg w
    change 0 < w.im
    rw [hw]
    exact zero_lt_one.trans_le ht
  have hb : ∀ w ∈ S, ‖deriv G w‖ ≤ C * Real.exp (-a * t) := by
    intro w hw
    change w.im = t at hw
    have hw' : 1 ≤ w.im := by
      rw [hw]
      exact ht
    rw [← hw]
    exact h w hw'
  have h0 : primitivePoint 0 t ∈ S := primitivePoint_im 0 t
  have hx : primitivePoint x t ∈ S := primitivePoint_im x t
  have hmv := hs.norm_image_sub_le_of_norm_deriv_le hd hb h0 hx
  have hsub : primitivePoint x t - primitivePoint 0 t = (x : ℂ) := by
    simp [primitivePoint]
  rw [hsub] at hmv
  rw [dist_eq_norm]
  exact hmv

theorem primitive_limit {G : ℂ → ℂ} {C a : ℝ} (hc : 0 < C) (ha : 0 < a)
    (hg : ∀ z ∈ upper, DifferentiableAt ℂ G z)
    (h : ∀ z : ℂ, 1 ≤ z.im → ‖deriv G z‖ ≤ C * Real.exp (-a*z.im)) :
    ∃ L : ℂ, ∀ z : ℂ, 1 ≤ z.im → ‖G z - L‖ ≤ C / a * Real.exp (-a*z.im) := by
  have hdec : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => -a * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
    exact Real.tendsto_exp_atBot.comp ht
  have htail :
      Tendsto (fun t : ℝ => C / a * Real.exp (-a * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdec.const_mul (C / a)
  -- Obtain the limit on the imaginary axis.
  let g : ℝ → ℂ := fun t => G (primitivePoint 0 t)
  have hcauchy : CauchySeq g := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨u, hu, he⟩ :=
      ((eventually_ge_atTop (1 : ℝ)).and (htail.eventually_lt_const hε)).exists
    refine ⟨u, ?_⟩
    intro v huv
    rw [dist_comm]
    exact (primitive_vertical hc ha hg h 0 u v hu huv).trans_lt he
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, ?_⟩
  intro z hz
  -- Compare z with the imaginary axis at an arbitrarily large height.
  have hleft :
      Tendsto (fun t : ℝ => dist (G z) (g t)) atTop (𝓝 (dist (G z) L)) :=
    tendsto_const_nhds.dist hL
  have hright :
      Tendsto (fun t : ℝ =>
        C / a * Real.exp (-a * z.im) +
          C * Real.exp (-a * t) * ‖(z.re : ℂ)‖)
        atTop (𝓝 (C / a * Real.exp (-a * z.im))) := by
    simpa only [mul_zero, zero_mul, add_zero] using
      ((hdec.const_mul C).mul_const ‖(z.re : ℂ)‖).const_add
        (C / a * Real.exp (-a * z.im))
  rw [← dist_eq_norm]
  refine le_of_tendsto_of_tendsto hleft hright ?_
  filter_upwards [eventually_ge_atTop z.im] with t ht
  have hv := primitive_vertical hc ha hg h z.re z.im t hz ht
  have hp : primitivePoint z.re z.im = z := Complex.re_add_im z
  rw [hp] at hv
  have hh := primitive_horizontal hg h z.re t (hz.trans ht)
  exact (dist_triangle (G z) (G (primitivePoint z.re t)) (g t)).trans
    (add_le_add hv hh)

end Line
end FourierGaps
