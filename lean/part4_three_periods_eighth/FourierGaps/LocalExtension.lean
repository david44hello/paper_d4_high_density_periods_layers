-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Twin

@[expose] public section
noncomputable section
namespace FourierGaps.Line

open Filter
open scoped Topology

set_option autoImplicit false

theorem local_extension (H : ℂ → ℂ)
    (hs : ∀ z : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ H =ᶠ[𝓝[≠] z] g) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, ContinuousAt H z → G z = H z := by
  let g : ℂ → ℂ → ℂ := fun z => Classical.choose (hs z)
  have hg (z : ℂ) : AnalyticAt ℂ (g z) z ∧ H =ᶠ[𝓝[≠] z] g z :=
    Classical.choose_spec (hs z)
  let G : ℂ → ℂ := fun z => g z z
  have hvalue (z : ℂ) (u : ℂ → ℂ) (hu : ContinuousAt u z)
      (he : H =ᶠ[𝓝[≠] z] u) : G z = u z := by
    have ht : Tendsto (g z) (𝓝[≠] z) (𝓝 (g z z)) :=
      (hg z).1.continuousAt.continuousWithinAt
    have ht' : Tendsto u (𝓝[≠] z) (𝓝 (u z)) :=
      hu.continuousWithinAt
    exact tendsto_nhds_unique_of_eventuallyEq ht ht' ((hg z).2.symm.trans he)
  refine ⟨G, ?_, fun z hz => hvalue z H hz (Eventually.of_forall fun _ => rfl)⟩
  intro z
  refine (hg z).1.differentiableAt.congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ t in 𝓝 z, t ≠ z → H t = g z t :=
    eventually_nhdsWithin_iff.mp (hg z).2
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  filter_upwards [Metric.ball_mem_nhds z hr, (hg z).1.eventually_analyticAt] with w hw haw
  by_cases hwz : w = z
  · subst w
    rfl
  · have hne : ∀ᶠ t in 𝓝 w, t ≠ z :=
      (continuousAt_id : ContinuousAt (fun t : ℂ => t) w).eventually_ne hwz
    have he : H =ᶠ[𝓝 w] g z := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw, hne] with t ht htz
      exact hball t ht htz
    exact hvalue w (g z) haw.continuousAt (he.filter_mono nhdsWithin_le_nhds)

theorem remove_quadratic (f A B C : ℂ → ℂ) (z a b c : ℂ)
    (hf : Differentiable ℂ f)
    (ha : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ ∀ᶠ t in 𝓝[≠] z, A t = g t + a / (t-z))
    (hb : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ ∀ᶠ t in 𝓝[≠] z, B t = g t + b / (t-z))
    (hc : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ ∀ᶠ t in 𝓝[≠] z, C t = g t + c / (t-z))
    (hz : f z = 0) (h : a*b = c^2 ∨ deriv f z = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      (fun t => f t * (A t * B t - (C t)^2)) =ᶠ[𝓝[≠] z] g := by
  obtain ⟨u, hu, hA⟩ := ha
  obtain ⟨v, hv, hB⟩ := hb
  obtain ⟨w, hw, hC⟩ := hc
  let P : ℂ → ℂ := fun t =>
    ((t-z) * u t + a) * ((t-z) * v t + b) - ((t-z) * w t + c)^2
  have hP : AnalyticAt ℂ P z := by
    have hlin : AnalyticAt ℂ (fun t : ℂ => t - z) z :=
      (differentiable_id.sub_const z).analyticAt z
    have hconst (r : ℂ) : AnalyticAt ℂ (fun _ : ℂ => r) z :=
      (differentiable_const r).analyticAt z
    have hu' := (hlin.mul hu).add (hconst a)
    have hv' := (hlin.mul hv).add (hconst b)
    have hw' := (hlin.mul hw).add (hconst c)
    simp only [P, sq]
    exact (hu'.mul hv').sub (hw'.mul hw')
  have hd : AnalyticAt ℂ (dslope f z) z :=
    (hf.analyticAt z).dslope z
  have hfac (F : ℂ → ℂ) (hF : F z = 0) (t : ℂ) :
      (t-z) * dslope F z t = F t := by
    simpa only [smul_eq_mul] using sub_smul_dslope_of_zero hF t
  have hremove : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      ∀ t : ℂ, (t-z) * g t = dslope f z t * P t := by
    rcases h with hres | hder
    · have hPz : P z = 0 := by
        simp [P, hres]
      refine ⟨fun t => dslope f z t * dslope P z t, hd.mul (hP.dslope z), ?_⟩
      intro t
      rw [mul_left_comm, hfac P hPz t]
    · have hdz : dslope f z z = 0 := by
        rw [dslope_same, hder]
      refine ⟨fun t => dslope (dslope f z) z t * P t, (hd.dslope z).mul hP, ?_⟩
      intro t
      rw [← mul_assoc, hfac (dslope f z) hdz t]
  obtain ⟨g, hg, hge⟩ := hremove
  refine ⟨g, hg, ?_⟩
  filter_upwards [hA, hB, hC, self_mem_nhdsWithin] with t htA htB htC htz
  change t ≠ z at htz
  have hne : t-z ≠ 0 := sub_ne_zero.mpr htz
  have hscale (x r : ℂ) : (t-z) * x + r = (t-z) * (x + r / (t-z)) := by
    rw [mul_add, mul_comm (t-z) (r / (t-z)), div_mul_cancel₀ _ hne]
  have hPt : P t = (t-z)^2 * (A t * B t - (C t)^2) := by
    dsimp only [P]
    rw [htA, htB, htC, hscale (u t) a, hscale (v t) b, hscale (w t) c]
    ring
  change f t * (A t * B t - (C t)^2) = g t
  apply mul_left_cancel₀ hne
  rw [hge t, hPt, ← hfac f hz t]
  ring

end FourierGaps.Line
