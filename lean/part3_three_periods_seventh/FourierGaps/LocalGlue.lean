-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineKernel
public import FourierGaps.LocalProduct

@[expose] public section
noncomputable section
namespace FourierGaps
namespace Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate ContDiff

set_option autoImplicit false

private theorem localSolution_eqOn_of_le
    {I : Type} {p : I → ℝ} {D : ℂ → ℂ} {x R S : ℝ} {f g : ℂ → ℂ}
    (hf : LocalSolution p D x R f) (hg : LocalSolution p D x S g)
    (hR : 0 < R) (hRS : R ≤ S) :
    Set.EqOn f g (Metric.ball (x : ℂ) R) := by
  have hsub : Metric.ball (x : ℂ) R ⊆ Metric.ball (x : ℂ) S :=
    Metric.ball_subset_ball hRS
  have hgR : DifferentiableOn ℂ g (Metric.ball (x : ℂ) R) :=
    hg.hol.mono hsub
  have hbx : Metric.ball (x : ℂ) R ∈ 𝓝 (x : ℂ) :=
    Metric.ball_mem_nhds (x : ℂ) hR
  have hfn : ∀ᶠ z in 𝓝 (x : ℂ), f z ≠ 0 :=
    (hf.hol.differentiableAt hbx).continuousAt.eventually_ne (by
      rw [hf.norm]
      exact one_ne_zero)
  have hgn : ∀ᶠ z in 𝓝 (x : ℂ), g z ≠ 0 :=
    (hgR.differentiableAt hbx).continuousAt.eventually_ne (by
      rw [hg.norm]
      exact one_ne_zero)
  have hmem : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ Metric.ball (x : ℂ) R := hbx
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hmem.and (hfn.and hgn))
  have hq (z : ℂ) (hz : z ∈ Metric.ball (x : ℂ) r) :
      HasDerivAt (f / g) 0 z := by
    obtain ⟨hzR, hfz, hgz⟩ := hball z hz
    have hd := (hf.ode z hzR hfz).div (hg.ode z (hsub hzR) hgz) hgz
    rw [mul_assoc (D z) (f z) (g z), mul_left_comm (D z) (f z) (g z),
      sub_self, zero_div] at hd
    exact hd
  have hqd : DifferentiableOn ℂ (f / g) (Metric.ball (x : ℂ) r) := by
    intro z hz
    exact (hq z hz).differentiableAt.differentiableWithinAt
  have hq0 : Set.EqOn (deriv (f / g)) 0 (Metric.ball (x : ℂ) r) := by
    intro z hz
    exact (hq z hz).deriv
  have hfg : f =ᶠ[𝓝 (x : ℂ)] g := by
    filter_upwards [Metric.ball_mem_nhds (x : ℂ) hr] with z hz
    have he : (f / g) z = (f / g) (x : ℂ) :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero
        (convex_ball (x : ℂ) r).isPreconnected hqd hq0 hz
        (Metric.mem_ball_self hr)
    change f z / g z = f (x : ℂ) / g (x : ℂ) at he
    rw [hf.norm, hg.norm, div_one] at he
    exact (div_eq_one_iff_eq (hball z hz).2.2).mp he
  exact (hf.hol.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hgR.analyticOnNhd Metric.isOpen_ball)
    (convex_ball (x : ℂ) R).isPreconnected (Metric.mem_ball_self hR) hfg

theorem glue_solution {I : Type} {p : I → ℝ} {D : ℂ → ℂ} {x : ℝ}
    (h : ∀ R : ℝ, 0 < R → ∃ f, LocalSolution p D x R f) :
    ∃ f, Solution p D f := by
  let r : ℂ → ℝ := fun z => dist z (x : ℂ) + 1
  have hr (z : ℂ) : 0 < r z :=
    add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one
  have hmem (z : ℂ) : z ∈ Metric.ball (x : ℂ) (r z) :=
    Metric.mem_ball.mpr (lt_add_of_pos_right (dist z (x : ℂ)) zero_lt_one)
  let F : ℂ → ℂ → ℂ := fun z => Classical.choose (h (r z) (hr z))
  have hF (z : ℂ) : LocalSolution p D x (r z) (F z) :=
    Classical.choose_spec (h (r z) (hr z))
  let f : ℂ → ℂ := fun z => F z z
  have hEq (z : ℂ) : Set.EqOn f (F z) (Metric.ball (x : ℂ) (r z)) := by
    intro w hw
    change F w w = F z w
    rcases le_total (r w) (r z) with hle | hle
    · exact localSolution_eqOn_of_le (hF w) (hF z) (hr w) hle (hmem w)
    · exact (localSolution_eqOn_of_le (hF z) (hF w) (hr z) hle hw).symm
  have hlocal (z : ℂ) : f =ᶠ[𝓝 z] F z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (hmem z)] with w hw
    exact hEq z hw
  refine ⟨f, ?_⟩
  constructor
  · intro z
    have hd : DifferentiableAt ℂ (F z) z :=
      (hF z).hol.differentiableAt (Metric.isOpen_ball.mem_nhds (hmem z))
    exact hd.congr_of_eventuallyEq (hlocal z)
  · intro z
    have hconj : conj z ∈ Metric.ball (x : ℂ) (r z) := by
      rw [Metric.mem_ball, Complex.dist_conj_comm, Complex.conj_ofReal]
      exact Metric.mem_ball.mp (hmem z)
    rw [hEq z hconj]
    exact (hF z).mirror z (hmem z)
  · intro z
    exact (hF z).zeros z (hmem z)
  · intro i j hij hp
    exact (hlocal (p i : ℂ)).deriv_eq.trans
      ((hF (p i : ℂ)).double i j hij hp (hmem (p i : ℂ)))
  · intro z hz
    have hn : F z z ≠ 0 := by
      intro hzero
      obtain ⟨i, hi⟩ := ((hF z).zeros z (hmem z)).mp hzero
      have hpos : 0 < z.im := hz
      rw [hi, Complex.ofReal_im] at hpos
      exact (lt_irrefl (0 : ℝ)) hpos
    exact ((hF z).ode z (hmem z) hn).congr_of_eventuallyEq (hlocal z)

end Line
end FourierGaps
