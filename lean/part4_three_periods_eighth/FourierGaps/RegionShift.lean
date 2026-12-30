-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.CrossRegion
public import FourierGaps.PhysicalCell
public import FourierGaps.CrossAffine

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory
open scoped Classical

theorem Atlas.region_shift {X : Config} {θ : ℝ} {A : Atlas X θ} {P : Presentation X}
    (ha : A.Periodic P) (hd : X.HalfDensity) (i : Fin P.size) (m : Fin 4 → ℤ)
    (g : latticeAut) (x : E4) :
    x ∈ A.region (P.label (i,m)) g ↔ x - latticeShift P.basis m ∈ A.region (P.label (i,0)) g := by
  have hr := P.reliable_shift hd θ 10 i m
  unfold Atlas.region
  by_cases hi : X.Reliable θ 10 (P.label (i,0))
  · rw [ite_eq_left (hr.mpr hi), ite_eq_left hi, A.physical_shift ha i m g]
    let a : E4 := latticeShift P.basis m
    let v : Vertices := A.physical (P.label (i,0)) g
    have hmap : a + (x - a) ∈ crossRegion (fun k b => a + v k b) ↔
        x - a ∈ crossRegion v :=
      cross_map v a (LinearIsometryEquiv.refl ℝ E4) (x - a)
    rw [add_sub_cancel] at hmap
    exact hmap
  · simp [hi, mt hr.mp hi]

theorem Atlas.region_near {X : Config} {θ : ℝ} {A : Atlas X θ} {i : X.Site} {g : latticeAut}
    {x : E4} (hx : x ∈ A.region i g) : X.Reliable θ 10 i ∧ dist x (X.pos i) ≤ 3 := by
  unfold Atlas.region at hx
  by_cases hi : X.Reliable θ 10 i
  · rw [ite_eq_left hi] at hx
    refine ⟨hi, ?_⟩
    have hy : (A.rotation i g).symm (x - X.pos i) ∈ crossRegion (A.vertices i g) := by
      apply (cross_map (A.vertices i g) (X.pos i) (A.rotation i g)
        ((A.rotation i g).symm (x - X.pos i))).mp
      rw [LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]
      exact hx
    have hb := cross_small (A.vertices_bound i g) hy
    rw [LinearIsometryEquiv.norm_map] at hb
    rw [dist_eq_norm]
    exact hb
  · simp [hi] at hx

theorem Atlas.region_measurable {X : Config} {θ : ℝ} (A : Atlas X θ) (i : X.Site) (g : latticeAut) :
    MeasurableSet (A.region i g) := by
  unfold Atlas.region
  split
  · unfold crossRegion
    exact MeasurableSet.iUnion fun s : Fin 4 → Bool =>
      (cone_measure (apex (A.physical i g)) (fun j => A.physical i g j (s j))).1
  · exact MeasurableSet.empty

end FourierGaps
