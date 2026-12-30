-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ConeDisjoint
public import FourierGaps.CrossDet
public import FourierGaps.RegionShift

/-!
# Volume from the signed column expansion
Version 1.00. The lower bound by the determinant suffices. The simplex volumes
are nonnegative even before we sum the signed column contributions.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality MeasureTheory
open scoped Classical ENNReal

theorem cross_lower {v : Vertices} (hv : ∀ i b, ‖v i b - crossRef i b‖ ≤ 1/1000) :
    (2/3:ℝ) * (Matrix.of (fun i j : Fin 4 => (1/2:ℝ) * (v j true i - v j false i))).det ≤
      volume.real (crossRegion v) := by
  let S (s : Fin 4 → Bool) := coneRegion (apex v) (fun j => v j (s j))
  have hs (s : Fin 4 → Bool) := cone_measure (apex v) (fun j => v j (s j))
  have hm (s) : MeasurableSet (S s) := (hs s).1
  have hf (s) : volume (S s) ≠ ⊤ := (hs s).2.1
  have hd : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 4 → Bool)) : Set (Fin 4 → Bool)) S := by
    intro i _ j _ hij
    exact cone_disjoint hv (Set.mem_univ i) (Set.mem_univ j) hij
  have hvol : volume.real (crossRegion v) = ∑ s, volume.real (S s) := by
    have hu : crossRegion v = ⋃ s ∈ (Finset.univ : Finset (Fin 4 → Bool)), S s := by
      simp only [crossRegion, S, Finset.mem_univ, Set.iUnion_true]
    simp only [hu, measureReal_def]
    rw [measure_biUnion_finset hd (fun i _ => hm i), ENNReal.toReal_sum (fun i _ => hf i)]
  rw [hvol]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun s _ => (hs s).2.2)
  rw [← Finset.sum_div] at he
  refine le_trans ?_ he
  linarith only [cube_det_sum v (apex v)]

theorem Atlas.volume_bound {X : Config} {θ : ℝ} (A : Atlas X θ) (P : Presentation X)
    (p : Sample P) :
    (1 + chartG (A.obs P p)).det ≤
      3/2 * volume.real (A.region (P.label (p.1,0)) p.2) +
        1000 * (if X.Reliable θ 10 (P.label (p.1,0)) then 0 else 1) := by
  let i := P.label (p.1,0)
  by_cases hi : X.Reliable θ 10 i
  · rw [region, ite_eq_left hi, ite_eq_left hi, mul_zero, add_zero, chart_det]
    have hm : volume.real (crossRegion (A.physical i p.2)) =
        volume.real (crossRegion (A.vertices i p.2)) :=
      cross_volume_map (A.vertices i p.2) (X.pos i) (A.rotation i p.2)
    rw [hm]
    have he := cross_lower (A.vertices_near hi p.2)
    exact le_trans (by linarith only [he] :
      (Matrix.of (fun a b : Fin 4 => (1/2:ℝ) *
        (A.vertices i p.2 b true a - A.vertices i p.2 b false a))).det ≤
        3/2 * volume.real (crossRegion (A.vertices i p.2))) le_rfl
  · rw [ite_eq_right hi, mul_one]
    exact (chart_det_bound A P p).trans (le_add_of_nonneg_left
      (mul_nonneg (by norm_num) measureReal_nonneg))

end FourierGaps
