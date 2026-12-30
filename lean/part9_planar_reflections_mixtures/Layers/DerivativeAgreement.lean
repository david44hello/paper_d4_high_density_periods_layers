-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Shared
import Layers.Prior.Triangle
import Mathlib.Analysis.Calculus.LineDeriv.Basic

noncomputable section
namespace Layers
open MarkedGaps.Triangle Real Filter
open scoped Topology

private abbrev Triple := ℝ × ℝ × ℝ
private def excess (v : Triple) : ℝ := E v.1 v.2.1 v.2.2

private theorem near_shift {a : ℝ} (ha : |a| ≤ 0.001) : Near (1 / 3 + a) := by
  simpa only [Near, add_sub_cancel_left] using ha

private theorem gain_eq_J {A B : ℝ} (ha : 1 / 4 < A) (hb : 0 < B) :
    Integer.gainL (√(max 0 B) / 2) (√A) = J A B := by
  have ht : 0 < √B / 2 := by positivity
  have hr : 1 / 2 < √A := Real.lt_sqrt_of_sq_lt (by linarith)
  rw [max_eq_right hb.le, Integer.gainL, ite_eq_right (not_or.mpr ⟨ht.not_ge, hr.not_gt⟩)]
  rfl

variable {a b c : ℝ}

/-- The two formulas agree on a neighborhood even at a face of the closed box. -/
private theorem excess_agreement (ha : |a| ≤ 0.001) (hb : |b| ≤ 0.001) (hc : |c| ≤ 0.001) :
    triExcess =ᶠ[𝓝 (a,b,c)] excess := by
  have h₁ : ∀ᶠ v : Triple in 𝓝 (a,b,c), 1 / 4 < 1 / 3 + v.1 :=
    (show ContinuousAt (fun v : Triple => 1 / 3 + v.1) (a,b,c) by fun_prop).eventually
      (lt_mem_nhds (show 1 / 4 < 1 / 3 + a by linarith only [(near_shift ha).bounds.1]))
  have h₂ : ∀ᶠ v : Triple in 𝓝 (a,b,c), 1 / 4 < 1 / 3 + v.2.1 :=
    (show ContinuousAt (fun v : Triple => 1 / 3 + v.2.1) (a,b,c) by fun_prop).eventually
      (lt_mem_nhds (show 1 / 4 < 1 / 3 + b by linarith only [(near_shift hb).bounds.1]))
  have h₃ : ∀ᶠ v : Triple in 𝓝 (a,b,c), 0 < 1 / 3 + v.2.2 :=
    (show ContinuousAt (fun v : Triple => 1 / 3 + v.2.2) (a,b,c) by fun_prop).eventually
      (lt_mem_nhds (near_shift hc).pos)
  have shift (x : ℝ) : 1 - (2 / 3 - x) = 1 / 3 + x := by ring
  filter_upwards [h₁,h₂,h₃] with v hx hy hz
  simp only [triExcess, shift, gain_eq_J hx hz, gain_eq_J hy hz, excess, E, density, D]
  rw [one_div (Real.sqrt _)]

private theorem diff_div {x : Triple} {f g : Triple → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h : g x ≠ 0) :
    DifferentiableAt ℝ (fun v => f v / g v) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

/-- Use the smooth overlap branch locally, with strictly positive denominators. -/
private theorem diff_J {x : Triple} {f g : Triple → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (ha : Near (f x)) (hb : Near (g x)) :
    DifferentiableAt ℝ (fun v => J (f v) (g v)) x := by
  have hp : DifferentiableAt ℝ (fun v => p (f v) (g v)) x := by unfold p; fun_prop
  have hq : DifferentiableAt ℝ (fun v => q (f v) (g v)) x := by unfold q; fun_prop
  have hrad : f x - p (f x) (g x) ^ 2 ≠ 0 := by linarith only [(radicand_bounds ha hb).1]
  have hC : DifferentiableAt ℝ (fun v => C (f v) (g v)) x := (hf.sub (hp.pow 2)).sqrt hrad
  have hα := (diff_div hC hp (by linarith only [(p_bounds ha hb).1])).arctan
  have hβ := (diff_div hC hq (q_pos ha hb).ne').arctan
  have hd := diff_div (((hC.const_mul 2).sub hα).const_mul π) (hβ.const_mul 4)
    (mul_ne_zero (by norm_num) (beta_pos ha hb).ne')
  refine hd.congr_of_eventuallyEq ?_
  obtain ⟨⟨_, hr⟩, ht, _⟩ := radii_bounds ha hb
  have hi : √(f x) < 1 / 2 + √(g x) / 2 := by linarith
  have hlt : ∀ᶠ v in 𝓝 x, √(f v) < 1 / 2 + √(g v) / 2 :=
    hf.continuousAt.sqrt.eventually_lt (continuousAt_const.add (hg.continuousAt.sqrt.div_const 2)) hi
  filter_upwards [hlt, hf.continuousAt.eventually (lt_mem_nhds ha.pos),
    hg.continuousAt.eventually (lt_mem_nhds hb.pos)] with v h h₁ h₂
  have hs : (√(g v) / 2)^2 = g v / 4 := by rw [div_pow, sq_sqrt h₂.le]; norm_num
  rw [J, L, ite_eq_right h.not_ge, sq_sqrt h₁.le, hs]
  rfl

private theorem diff_excess (ha : |a| ≤ 0.001) (hb : |b| ≤ 0.001) (hc : |c| ≤ 0.001) :
    DifferentiableAt ℝ excess (a,b,c) := by
  have da : DifferentiableAt ℝ (fun v : Triple => 1 / 3 + v.1) (a,b,c) := by fun_prop
  have db : DifferentiableAt ℝ (fun v : Triple => 1 / 3 + v.2.1) (a,b,c) := by fun_prop
  have dc : DifferentiableAt ℝ (fun v : Triple => 1 / 3 + v.2.2) (a,b,c) := by fun_prop
  have d₁ := diff_J da dc (near_shift ha) (near_shift hc)
  have d₂ := diff_J db dc (near_shift hb) (near_shift hc)
  have dD : DifferentiableAt ℝ (fun v : Triple => D v.1 v.2.1 v.2.2) (a,b,c) := by
    unfold D
    fun_prop
  have hD : 0 < D a b c := by linarith only [(D_bounds ha hb hc).1]
  exact ((d₁.const_add (π / 4)).add d₂).sub
    ((dD.sqrt hD.ne').inv (Real.sqrt_pos.2 hD).ne')

private theorem eval_excess {F : Triple →L[ℝ] ℝ} (hF : HasFDerivAt excess F (a,b,c))
    (ha : |a| ≤ 0.001) (hb : |b| ≤ 0.001) (hc : |c| ≤ 0.001) (u v w : ℝ) :
    F (u,v,w) = Ea a b c * u + Eb a b c * v + Ec a b c * w := by
  have ray (x d : ℝ) : HasDerivAt (fun t => x + t * d) d 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add x)
  apply (hF.hasLineDerivAt (u,v,w)).unique
  change HasDerivAt (fun t : ℝ => E (a + t * u) (b + t * v) (c + t * w)) _ 0
  simpa only [zero_mul, add_zero] using hasDerivAt_E (ray a u) (ray b v) (ray c w)
    (by simpa using ha) (by simpa using hb) (by simpa using hc)

/-- The Y triangle estimates give the full derivative required by this paper. -/
public theorem yDerivatives : YDerivatives := by
  constructor
  · have hz : |(0 : ℝ)| ≤ 0.001 := by norm_num
    exact (excess_agreement hz hz hz).eq_of_nhds.trans E_center
  intro a b c ha hb hc
  rw [show (1 : ℝ) / 1000 = 0.001 by norm_num] at ha hb hc
  have hF := (diff_excess ha hb hc).hasFDerivAt
  refine ⟨_, hF.congr_of_eventuallyEq (excess_agreement ha hb hc), ?_⟩
  obtain ⟨⟨al,au⟩,⟨bl,bu⟩,cl,cu⟩ := E_bounds ha hb hc
  simp only [eval_excess hF ha hb hc, mul_one, mul_zero, add_zero, zero_add]
  exact ⟨⟨al.le,au.le⟩,⟨bl.le,bu.le⟩,cl.le,cu.le⟩

end Layers
