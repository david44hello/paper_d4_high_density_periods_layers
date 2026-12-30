-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LinkTransport
public import FourierGaps.Reliable
public import FourierGaps.PeriodicAtlas

/-!
# Actual displacement observations
Version 1.00. Use the unique reversible match when one exists and zero otherwise.
At any reliable radius the matches have small, simultaneous errors.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Atlas
open D4GaussianOptimality
open scoped Classical

variable {X : Config} {θ : ℝ} (A : Atlas X θ)

def rotation (i : X.Site) (g : latticeAut) : E4 ≃ₗᵢ[ℝ] E4 :=
  (realizeAut g).trans (A.frame i)

theorem rotation_axes (i : X.Site) (g : latticeAut) (v : L) :
    A.rotation i g v.val = A.axes i g v := by
  change A.frame i (realizeAut g v.val) = _
  rw [realizeAut_apply]
  rfl

def delta (i : X.Site) (g : latticeAut) (v : L) : E4 :=
  if h : ∃ j f, A.Link v i g j f then
    (A.rotation i g).symm (X.pos h.choose - X.pos i - A.axes i g v)
  else 0

variable {A} {v : L} {i j : X.Site} {g f : latticeAut}

theorem Link.delta_eq (e : A.Link v i g j f) :
    A.delta i g v = (A.rotation i g).symm (X.pos j - X.pos i - A.axes i g v) := by
  have h : ∃ j f, A.Link v i g j f := ⟨j,f,e⟩
  rw [delta, dite_eq_left h, (h.choose_spec.choose_spec.unique e).1]

theorem Link.actual (e : A.Link v i g j f) :
    v.val + A.delta i g v = (A.rotation i g).symm (X.pos j - X.pos i) := by
  rw [e.delta_eq, map_sub, ← rotation_axes, LinearIsometryEquiv.symm_apply_apply,
    add_sub_cancel]

theorem delta_bound (A : Atlas X θ) (i : X.Site) (g : latticeAut) (v : L) :
    ‖A.delta i g v‖ ≤ 1 / 10 := by
  unfold delta
  split
  · rename_i h
    rw [LinearIsometryEquiv.norm_map]
    exact h.choose_spec.choose_spec.forward
  · norm_num

theorem delta_zero (A : Atlas X θ) (i : X.Site) (g : latticeAut) :
    A.delta i g 0 = 0 := by
  by_cases h : ∃ j f, A.Link 0 i g j f
  · have e : A.Link 0 i g i g :=
      ⟨h.choose_spec.choose_spec.source, h.choose_spec.choose_spec.source,
        by norm_num [axes], by norm_num [axes], by intro w; simp⟩
    rw [e.delta_eq]
    simp [axes]
  · exact dite_eq_right h

theorem reliable_delta (A : Atlas X θ) {R : ℝ} (hr : 1 ≤ R)
    (hi : X.Reliable θ R i) (g : latticeAut) (hv : ‖v.val‖ ≤ R) :
    ‖A.delta i g v‖ ≤ 4 * 10 ^ 8 * X.radiusError θ (40 * R) i * R ^ 2 := by
  obtain ⟨j, f, e, he, _⟩ := A.reliable_link hr hi g v hv
  rwa [e.delta_eq, LinearIsometryEquiv.norm_map]

end FourierGaps.Atlas
