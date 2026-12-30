-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CrossRegion
public import FourierGaps.VisibleCover

/-!
# Cells in a common frame
Version 1.00. The endpoint labeling of each neighboring cell can be written
in the first cell's coordinates, using a translation and a lattice symmetry.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical InnerProductSpace

variable {X : Config} {θ : ℝ} {P : Presentation X}

theorem Presentation.reliable_shift (P : Presentation X) (hd : X.HalfDensity)
    (θ R : ℝ) (i : Fin P.size) (m : Fin 4 → ℤ) :
    X.Reliable θ R (P.label (i,m)) ↔ X.Reliable θ R (P.label (i,0)) := by
  unfold Config.Reliable
  rw [P.radiusError_shift hd θ (40 * R) i m]
  apply and_congr_left'
  obtain ⟨e,he,hn⟩ := P.perm_shift m
  have h (j : X.Site) : X.Visible θ (e j) ↔ X.Visible θ j := by
    obtain ⟨⟨k,l⟩,rfl⟩ := P.label.surjective j
    rw [hn, P.visible_shift θ k (l+m), P.visible_shift θ k l]
  have heq (j : X.Site) :
      dist (X.pos (P.label (i,m))) (X.pos (e j)) =
        dist (X.pos (P.label (i,0))) (X.pos j) := by
    have hi := he (P.label (i,0))
    rw [hn, zero_add] at hi
    rw [hi, he, dist_add_right]
  constructor
  · intro hv j hj
    exact (h j).mp (hv (e j) (by rwa [heq]))
  · intro hv j hj
    obtain ⟨k,rfl⟩ := e.surjective j
    rw [heq] at hj
    exact (h k).mpr (hv k hj)

namespace Atlas
variable (A : Atlas X θ) {i j : X.Site} {g h : latticeAut} {u : L}

def region (i : X.Site) (g : latticeAut) : Set E4 :=
  if X.Reliable θ 10 i then crossRegion (A.physical i g) else ∅

theorem local_error (hi : X.Reliable θ 10 i) (g : latticeAut) (v : L)
    (hv : ‖v.val‖ ≤ 10) : ‖A.delta i g v‖ ≤ 1 / 1000 := by
  have hc : 10 ^ 12 * X.radiusError θ (40 * 10) i * 10 ^ 2 ≤ 1 := hi.2
  refine (A.reliable_delta (by norm_num : (1:ℝ) ≤ 10) hi g hv).trans ?_
  norm_num at hc ⊢
  linarith only [hc]

theorem vertices_near (hi : X.Reliable θ 10 i) (g : latticeAut) (k : Fin 4) (b : Bool) :
    ‖A.vertices i g k b - crossRef k b‖ ≤ 1 / 1000 := by
  rw [vertices, crossRef, add_sub_cancel_left]
  exact A.local_error hi g _ ((endpoint_small _ _).trans (by norm_num))

theorem vertices_bound (i : X.Site) (g : latticeAut) (k : Fin 4) (b : Bool) :
    ‖A.vertices i g k b‖ ≤ 3 := by
  rw [vertices]
  exact (norm_add_le _ _).trans
    ((add_le_add (endpoint_small k b) (A.delta_bound i g _)).trans (by norm_num))

theorem physical_shift (ha : A.Periodic P) (i : Fin P.size) (m : Fin 4 → ℤ) (g : latticeAut) :
    A.physical (P.label (i,m)) g =
      fun k b => latticeShift P.basis m + A.physical (P.label (i,0)) g k b := by
  funext k b
  simp only [physical, vertices, rotation, ha i m, delta_shift ha i m,
    P.sites, show latticeShift P.basis 0 = 0 by simp [latticeShift]]
  abel

theorem physical_eq {k : Fin 4} {b : Bool} {f : latticeAut}
    (e : A.Link (endPoint k b) i g j f) : A.physical i g k b = X.pos j := by
  rw [physical, vertices, e.actual, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]

def shiftedVertices (i : X.Site) (g : latticeAut) (u : L) (s : latticeAut) : Vertices :=
  fun k b => shiftedRef u s k b + A.delta i g (u + s.val (endPoint k b))

theorem shifted_small (hu : ‖u.val‖ ≤ 7) (s : latticeAut) (k : Fin 4) (b : Bool) :
    ‖(u + s.val (endPoint k b)).val‖ ≤ 10 := by
  rw [AddSubgroup.coe_add]
  refine (norm_add_le _ _).trans ?_
  rw [latticeAut_norm]
  exact (add_le_add hu (endpoint_small _ _)).trans (by norm_num)

theorem shifted_near (hi : X.Reliable θ 10 i) (g : latticeAut) (hu : ‖u.val‖ ≤ 7)
    (s : latticeAut) (k : Fin 4) (b : Bool) :
    ‖A.shiftedVertices i g u s k b - shiftedRef u s k b‖ ≤ 1 / 1000 := by
  rw [shiftedVertices, add_sub_cancel_left]
  exact A.local_error hi g _ (shifted_small hu s k b)

theorem physical_recenter (hi : X.Reliable θ 10 i) (e : A.Link u i g j h)
    (hu : ‖u.val‖ ≤ 7) (s : latticeAut) :
    A.physical j (h * s) = fun k b =>
      X.pos i + A.rotation i g (A.shiftedVertices i g u s k b) := by
  funext k b
  have hr : (1:ℝ) ≤ 10 := by norm_num
  let w := s.val (endPoint k b)
  have hw : ‖w.val‖ ≤ 10 := by
    rw [show w = s.val (endPoint k b) from rfl, latticeAut_norm]
    exact (endpoint_small _ _).trans (by norm_num)
  have hv : ‖(u+w).val‖ ≤ 10 := shifted_small hu s k b
  obtain ⟨l,f,he,_,_⟩ := A.reliable_link hr hi g (u+w) hv
  have hk := (e.compatible he hr hi (hu.trans (by norm_num)) hw hv).relabel s
  rw [show s.val.symm w = endPoint k b from s.val.symm_apply_apply _] at hk
  rw [A.physical_eq hk]
  change X.pos l = X.pos i + A.rotation i g ((u+w).val + A.delta i g (u+w))
  rw [he.actual, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]

end Atlas
end FourierGaps
