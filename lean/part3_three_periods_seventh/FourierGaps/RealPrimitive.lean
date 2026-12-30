-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineKernel
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section
noncomputable section
namespace FourierGaps.Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate ContDiff

set_option autoImplicit false

theorem mirror_deriv {f : ℂ → ℂ} {z d : ℂ} (hf : HasDerivAt f d (conj z)) :
    HasDerivAt (fun t => conj (f (conj t))) (conj d) z := by
  have hc : Tendsto (fun t : ℂ => conj t) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
    refine Complex.continuous_conj.continuousWithinAt.tendsto_nhdsWithin ?_
    intro t ht
    change t ≠ z at ht
    change conj t ≠ conj z
    exact fun he => ht (Complex.isometry_conj.injective he)
  have hlim : Tendsto (fun t : ℂ => conj (slope f (conj z) (conj t)))
      (𝓝[≠] z) (𝓝 (conj d)) :=
    (Complex.continuous_conj.tendsto d).comp (hf.tendsto_slope.comp hc)
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine hlim.congr' (Eventually.of_forall fun t => ?_)
  simp only [slope_def_field, map_div₀, map_sub, starRingEnd_self_apply]

theorem mirror_primitive {D : ℂ → ℂ} {x R : ℝ} (hr : 0 < R)
    (hD : DifferentiableOn ℂ D (Metric.ball (x : ℂ) R))
    (h : ∀ z ∈ Metric.ball (x : ℂ) R, conj (D (conj z)) = D z) :
    ∃ G : ℂ → ℂ, G x = 0 ∧ (∀ z ∈ Metric.ball (x : ℂ) R, HasDerivAt G (D z) z) ∧
      ∀ z ∈ Metric.ball (x : ℂ) R, conj (G (conj z)) = G z := by
  obtain ⟨G, hGx, hG⟩ := hD.isExactOn_ball.with_val_at (x : ℂ) 0
  refine ⟨G, hGx, hG, ?_⟩
  let F : ℂ → ℂ := fun z => conj (G (conj z)) - G z
  have hF : ∀ z ∈ Metric.ball (x : ℂ) R, HasDerivAt F 0 z := by
    intro z hz
    have hzc : conj z ∈ Metric.ball (x : ℂ) R := by
      rw [Metric.mem_ball, Complex.dist_conj_comm, Complex.conj_ofReal]
      exact Metric.mem_ball.mp hz
    have hm := mirror_deriv (f := G) (z := z) (d := D (conj z))
      (hG (conj z) hzc)
    rw [h z hz] at hm
    simpa only [F, sub_self] using hm.fun_sub (hG z hz)
  have hFx : F (x : ℂ) = 0 := by
    simp only [F, Complex.conj_ofReal, hGx, map_zero, sub_self]
  intro z hz
  apply sub_eq_zero.mp
  change F z = 0
  refine Eq.trans ?_ hFx
  refine Metric.isOpen_ball.is_const_of_deriv_eq_zero (f := F)
    (convex_ball (x : ℂ) R).isPreconnected ?_ ?_ hz (Metric.mem_ball_self hr)
  · intro w hw
    exact (hF w hw).differentiableAt.differentiableWithinAt
  · intro w hw
    exact (hF w hw).deriv

end FourierGaps.Line
