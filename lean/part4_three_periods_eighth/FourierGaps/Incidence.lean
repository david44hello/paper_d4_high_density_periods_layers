-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CellMeet
public import FourierGaps.RegionShift
public import FourierGaps.CrossCount
public import FourierGaps.PeriodicVolume

/-!
# Incidence bound
Version 1.00. At most eight choices of the site can cover a fixed point.
At one site the opposite diagonal determines at most a twenty-fourth of the labels.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Atlas
open D4GaussianOptimality MeasureTheory
open scoped Classical

variable {X : Config} {θ : ℝ} {A : Atlas X θ} {i j : X.Site}
    {g h f : latticeAut} {x : E4} {u : L}

theorem center_of_link (hx : x ∈ A.region i g) (hy : x ∈ A.region j f)
    (e : A.Link u i g j h) (hu : ‖u.val‖ ≤ 7) :
    u.val + realizeAut (h⁻¹ * f) (gridBasis 0) = gridBasis 0 := by
  have hi := (region_near hx).1
  have hj := (region_near hy).1
  rw [region, ite_eq_left hi] at hx
  rw [region, ite_eq_left hj] at hy
  let s := h⁻¹ * f
  have he := A.physical_recenter hi e hu s
  rw [show h*s = f from mul_inv_cancel_left h f] at he
  rw [he] at hy
  let y := (A.rotation i g).symm (x - X.pos i)
  have hm (v : Vertices) :
      x ∈ crossRegion (fun k b => X.pos i + A.rotation i g (v k b)) ↔ y ∈ crossRegion v := by
    have hz := cross_map v (X.pos i) (A.rotation i g) y
    rw [show X.pos i + A.rotation i g y = x by
      unfold y; rw [LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]] at hz
    exact hz
  exact meet_center hi hu ((hm (A.vertices i g)).mp hx) ((hm _).mp hy)

theorem same_diagonal (hx : x ∈ A.region i g) (hy : x ∈ A.region i f) :
    g.val (plusEnd 0) = f.val (plusEnd 0) := by
  have hi := (region_near hx).1.1.visible (by norm_num)
  have he : A.Link 0 i g i g := ⟨hi,hi,by norm_num [axes], by norm_num [axes], by simp⟩
  have hc := center_of_link hx hy he (by norm_num)
  change (0 : E4) + realizeAut (g⁻¹ * f) (gridBasis 0) = _ at hc
  rw [zero_add] at hc
  have hh : (g⁻¹ * f).val (plusEnd 0) = plusEnd 0 := by
    apply Subtype.ext
    rw [← realizeAut_apply, plusEnd_val, map_add, hc]
  change g.val.symm (f.val (plusEnd 0)) = plusEnd 0 at hh
  exact (congrArg g.val hh.symm).trans (g.val.apply_symm_apply _)

theorem shared_site (hx : x ∈ A.region i g) (hy : x ∈ A.region j f) :
    ∃ (k : Fin 4) (b : Bool) (h : latticeAut), A.Link (endPoint k b) i g j h := by
  obtain ⟨hi,h₁⟩ := region_near hx
  obtain ⟨hj,h₂⟩ := region_near hy
  have hdist : dist (X.pos j) (X.pos i) ≤ 6 := by
    rw [dist_comm] at h₂
    linarith only [h₁,h₂,dist_triangle (X.pos j) x (X.pos i)]
  obtain ⟨v,h,_,he⟩ := A.link_cover (by norm_num : (2:ℝ) ≤ 10) hi g j
    (hj.1.visible (by norm_num)) (by linarith only [hdist])
  have hv : ‖v.val‖ ≤ 7 := by
    have hh := norm_sub_le (X.pos j - X.pos i) (X.pos j - X.pos i - A.axes i g v)
    rw [sub_sub_cancel, A.axes_norm] at hh
    rw [dist_eq_norm] at hdist
    linarith only [he.forward, hdist, hh]
  have hc := center_of_link hx hy he hv
  have hs : radiusCell (gridBasis 0) v.val = 1 := by
    unfold radiusCell
    rw [show v.val - gridBasis 0 = -realizeAut (h⁻¹ * f) (gridBasis 0) by
      rw [← sub_eq_zero, sub_neg_eq_add, sub_add_eq_add_sub, hc, sub_self],
      norm_neg, LinearIsometryEquiv.norm_map, endpoint_length, one_pow]
  rcases sphere_dichotomy v with ⟨k,b,hk⟩ | herr
  · have h' : v = endPoint k b := Subtype.ext hk
    exact ⟨k,b,h,h' ▸ he⟩
  · linarith only [hs,herr]

theorem occupancy (A : Atlas X θ) (x : E4) (S : Finset (X.Site × latticeAut))
    (hs : ∀ p ∈ S, x ∈ A.region p.1 p.2) : 3 * S.card ≤ Fintype.card latticeAut := by
  refine cross_count S (fun i g f hg hf => same_diagonal (hs (i,g) hg) (hs (i,f) hf)) ?_
  intro p hp
  have hx := hs p hp
  have hi := (region_near hx).1
  have hv (k : Fin 4) (b : Bool) : ∃ j h, A.Link (endPoint k b) p.1 p.2 j h := by
    obtain ⟨j,h,e,_,_⟩ := A.reliable_link (by norm_num : (1:ℝ) ≤ 10) hi p.2 (endPoint k b)
      ((endpoint_small _ _).trans (by norm_num))
    exact ⟨j,h,e⟩
  choose v h e using hv
  refine ⟨v, fun q hq => ?_⟩
  obtain ⟨k,b,_,he⟩ := shared_site hx (hs q hq)
  exact ⟨k,b,(he.unique (e k b)).1⟩

theorem mean_volume {P : Presentation X} (ha : A.Periodic P) (hd : X.HalfDensity) :
    expectation P (fun p => volume.real (A.region (P.label (p.1,0)) p.2)) ≤ 2/3 :=
  periodic_volume P hd A.region A.region_measurable (region_shift ha hd) A.occupancy

end FourierGaps.Atlas
