-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CellSphere
public import FourierGaps.FacetFit
public import FourierGaps.CrossHalfspace
public import FourierGaps.SeparationPlane
public import FourierGaps.PhysicalCell

/-!
# Uniqueness of the center
Version 1.00. An affine functional vanishes exactly on the common face and has
opposite signs in the two regions if the reference centers are distinct.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical InnerProductSpace

theorem cross_meet {v w : Vertices} {u : L} {s : latticeAut}
    (hu : ‖u.val‖ ≤ 7)
    (hv : ∀ i b, ‖v i b - crossRef i b‖ ≤ 1/1000)
    (hw : ∀ i b, ‖w i b - shiftedRef u s i b‖ ≤ 1/1000)
    (h : ∀ i b j a, crossRef i b = shiftedRef u s j a → v i b = w j a)
    {x : E4} (hx : x ∈ crossRegion v) (hy : x ∈ crossRegion w) :
    u.val + realizeAut s (gridBasis 0) = gridBasis 0 := by
  let c := gridBasis 0
  let d := u.val + realizeAut s c
  by_contra hne
  obtain ⟨σ,hσ⟩ := unique_face (d := d) hne
  obtain ⟨U,hU,hu'⟩ := facet_fit σ v hv
  obtain ⟨f,b,hf⟩ := radius_difference c d U
  have he (i : Fin 4) (a : Bool) (he' : radiusCell d (crossRef i a) = 1) :
      f (v i a) + b = 0 := by
    have hi := hU i
    rw [hσ i a he'] at hi
    rw [hf, hi, add_sub_cancel, he', crossRef_sphere, sub_self]
  have hv' (i : Fin 4) (a : Bool) :
      0 ≤ f (v i a) + b ∧ (f (v i a) + b = 0 → radiusCell d (crossRef i a) = 1) := by
    rcases shifted_dichotomy u s (endPoint i a) with ⟨j,t,heq⟩ | hfar
    · have hm : radiusCell d (crossRef i a) = 1 := by
        rw [show crossRef i a = shiftedRef u s j t from heq]
        exact shifted_sphere u s j t
      exact ⟨(he i a hm).ge, fun _ => hm⟩
    · have hh : 0 < f (v i a) + b := by
        rw [hf, sub_pos]
        exact perturbed_radius (crossRef_sphere i a) hfar (straight_near hu' (endpoint_length 0)
          ((endpoint_small i a).trans (by norm_num)) (hv i a))
      exact ⟨hh.le, fun heq => (hh.ne' heq).elim⟩
  have hw' (j : Fin 4) (a : Bool) : 0 ≤ (-f) (w j a) + -b := by
    rw [LinearMap.neg_apply, ← neg_add, neg_nonneg]
    rcases sphere_dichotomy (u + s.val (endPoint j a)) with ⟨i,t,heq⟩ | hfar
    · have hm : crossRef i t = shiftedRef u s j a := heq.symm
      rw [← h i t j a hm]
      exact (he i t (by rw [hm]; exact shifted_sphere u s j a)).le
    · rw [hf, sub_nonpos]
      exact (perturbed_radius (shifted_sphere u s j a) hfar (straight_near hu'
        (endpoint_length 0) (Atlas.shifted_small hu s j a) (hw j a))).le
  obtain ⟨hl,hl'⟩ := cross_halfspace v f b (fun i a => (hv' i a).1) hx
  have hr := (cross_halfspace w (-f) (-b) hw' hy).1
  rw [LinearMap.neg_apply, ← neg_add, neg_nonneg] at hr
  obtain ⟨hp,hm⟩ := hl' (le_antisymm hr hl)
  exact hne (opposite_radii d 0 ((hv' 0 true).2 hp) ((hv' 0 false).2 hm))

theorem Atlas.meet_center {X : Config} {θ : ℝ} {A : Atlas X θ}
    {i : X.Site} {g : latticeAut} {u : L} {s : latticeAut} {x : E4}
    (hi : X.Reliable θ 10 i) (hu : ‖u.val‖ ≤ 7)
    (hx : x ∈ crossRegion (A.vertices i g)) (hy : x ∈ crossRegion (A.shiftedVertices i g u s)) :
    u.val + realizeAut s (gridBasis 0) = gridBasis 0 := by
  refine cross_meet hu (A.vertices_near hi g) (A.shifted_near hi g hu s) ?_ hx hy
  intro k b l a he
  have he' : endPoint k b = u + s.val (endPoint l a) := Subtype.ext he
  rw [vertices, shiftedVertices, shiftedRef, he']

end FourierGaps
