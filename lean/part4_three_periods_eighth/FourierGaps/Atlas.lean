-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Alignment
public import FourierGaps.RootWalk

/-!
# Coordinates for walking along visible edges
Version 1.00. Choose one frame at each clear site, allowing every symmetry when
selecting the initial labeling or changing centers.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical

structure Atlas (X : Config) (θ : ℝ) where
  pos : 0 < θ
  small : θ ≤ 1 / 1000000000
  frame : X.Site → E4 ≃ₗᵢ[ℝ] E4
  fits : ∀ i, X.Clear θ 5 i → ∃ a : FittedStar X θ i, a.frame = frame i

namespace Atlas

variable {X : Config} {θ : ℝ} (A : Atlas X θ)

def Periodic (P : Presentation X) : Prop :=
  ∀ i m, A.frame (P.label (i,m)) = A.frame (P.label (i,0))

def axes (i : X.Site) (g : latticeAut) (v : L) := A.frame i (g.val v).val

theorem axes_norm (i : X.Site) (g : latticeAut) (v : L) : ‖A.axes i g v‖ = ‖v.val‖ := by
  rw [axes, LinearIsometryEquiv.norm_map, latticeAut_norm]

theorem axes_add (i : X.Site) (g : latticeAut) (v w : L) :
    A.axes i g (v+w) = A.axes i g v + A.axes i g w := by
  rw [axes, map_add, AddSubgroup.coe_add, map_add]
  rfl

theorem step (i : X.Site) (hi : X.Clear θ 7 i) (g : latticeAut) (r : Root) :
    ∃ (j : X.Site) (g' : latticeAut), dist (X.pos i) (X.pos j) ≤ 2 ∧
      ‖X.pos j - X.pos i - A.axes i g (rootVec r)‖ ≤ 4800 * X.tolerance θ i ∧
      ∀ v : L, ‖A.axes j g' v - A.axes i g v‖ ≤
        24 * (4800 * (X.tolerance θ i + X.tolerance θ j)) * ‖v.val‖ := by
  obtain ⟨a, ha⟩ := A.fits i (hi.shrink (by rw [dist_self]; norm_num))
  let s := rootAction g r
  let j := a.site s
  have hd : dist (X.pos i) (X.pos j) ≤ 2 :=
    (((a.labels.2 _).mp ⟨s,rfl⟩).2).trans (by norm_num)
  obtain ⟨b, hb⟩ := A.fits j (hi.shrink (by linarith))
  obtain ⟨f, _, hf⟩ := a.drift A.pos A.small s b
  refine ⟨j, f * g, hd, ?_, fun v => ?_⟩
  · unfold axes
    rw [← ha]
    exact a.fit s
  · have hv := hf (g.val v).val
    rw [realizeAut_apply, ha, hb, latticeAut_norm] at hv
    exact hv

end Atlas
end FourierGaps
