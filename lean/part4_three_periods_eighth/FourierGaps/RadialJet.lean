-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic
public import D4GaussianOptimality.Defs

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open Filter
open scoped InnerProductSpace Topology

theorem radial_jet (f : E4 → ℝ) (g : ℝ → ℝ)
    (he : ∀ y, g (‖y‖ ^ 2) = f y)
    (x : E4) (hg : ContDiffAt ℝ 3 g (‖x‖ ^ 2)) (u : E4) :
    fderiv ℝ f x u = 2 * deriv g (‖x‖ ^ 2) * ⟪x,u⟫_ℝ ∧
    1 / 2 * iteratedFDeriv ℝ 2 f x ![u,u] =
      deriv g (‖x‖ ^ 2) * ‖u‖ ^ 2 +
        2 * deriv (deriv g) (‖x‖ ^ 2) * ⟪x,u⟫_ℝ ^ 2 := by
  let q : E4 → ℝ := fun y => ‖y‖ ^ 2
  let D : E4 → E4 →L[ℝ] ℝ := fun y => 2 • innerSL ℝ y
  have hD (y v : E4) : D y v = 2 * ⟪y,v⟫_ℝ := by
    unfold D
    rw [two_smul, two_mul]
    rfl
  have hsymm (y v : E4) : D y v = D v y := by
    rw [hD y v, hD v y, real_inner_comm y v]
  have hq (y : E4) : HasFDerivAt q (D y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hfg : f = g ∘ q := funext fun y => (he y).symm
  have hnear : (fun y : E4 => fderiv ℝ f y u) =ᶠ[𝓝 x]
      (fun y : E4 => deriv g (q y) * D u y) := by
    have hcont : ∀ᶠ t in 𝓝 (q x), ContDiffAt ℝ 3 g t :=
      hg.eventually (by decide)
    filter_upwards [(hq x).continuousAt.tendsto.eventually hcont] with y hy
    have hgy : DifferentiableAt ℝ g (q y) :=
      hy.differentiableAt (by decide)
    rw [hfg, (hgy.hasDerivAt.comp_hasFDerivAt y (hq y)).fderiv]
    change deriv g (q y) * D y u = _
    rw [hsymm y u]
  constructor
  · have hx : fderiv ℝ f x u = deriv g (q x) * D u x :=
      hnear.eq_of_nhds
    rw [hx, hsymm u x, hD x u]
    dsimp only [q]
    ring
  · have hqc : ContDiff ℝ 3 q := contDiff_norm_sq ℝ
    have hfc : ContDiffAt ℝ 3 f x := by
      rw [hfg]
      exact hg.comp x hqc.contDiffAt
    have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ f) x :=
      hfc.fderiv_right (m := 2) le_rfl
    have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ g) (q x) :=
      hg.fderiv_right (m := 2) le_rfl
    have hgd : DifferentiableAt ℝ (deriv g) (q x) := by
      change DifferentiableAt ℝ (fun t : ℝ => fderiv ℝ g t 1) (q x)
      exact (hg₂.differentiableAt (by decide)).clm_apply
        (differentiableAt_const (𝕜 := ℝ) (x := q x) (1 : ℝ))
    have hleft :=
      (hf₂.differentiableAt (by decide)).hasFDerivAt.clm_apply
        (hasFDerivAt_const (𝕜 := ℝ) u x)
    have hright :=
      (hgd.hasDerivAt.comp_hasFDerivAt x (hq x)).mul
        ((D u).hasFDerivAt (x := x))
    have huv := congrArg (fun A : E4 →L[ℝ] ℝ => A u)
      (hleft.unique (hright.congr_of_eventuallyEq hnear))
    change fderiv ℝ f x 0 + fderiv ℝ (fderiv ℝ f) x u u =
      deriv g (q x) * D u u +
        D u x * (deriv (deriv g) (q x) * D x u) at huv
    rw [map_zero, zero_add, hsymm u x, hD u u, real_inner_self_eq_norm_sq,
      hD x u] at huv
    rw [iteratedFDeriv_two_apply (𝕜 := ℝ) f x ![u,u]]
    change 1 / 2 * fderiv ℝ (fderiv ℝ f) x u u =
      deriv g (q x) * ‖u‖ ^ 2 +
        2 * deriv (deriv g) (q x) * ⟪x,u⟫_ℝ ^ 2
    rw [huv]
    ring

end FourierGaps
