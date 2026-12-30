-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.CrossRegion

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory
open scoped Classical

theorem cross_map (v : Vertices) (a : E4) (Q : E4 ≃ₗᵢ[ℝ] E4) (x : E4) :
    a + Q x ∈ crossRegion (fun i b => a + Q (v i b)) ↔ x ∈ crossRegion v := by
  have ha : apex (fun i b => a + Q (v i b)) = a + Q (apex v) := by
    simp only [apex, map_smul, map_add, smul_add]
    rw [add_add_add_comm, ← add_smul,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  have he (s : Fin 4 → Bool) (t : Fin 4 → ℝ) :
      a + Q (apex v) +
        (∑ i, t i • ((a + Q (v i (s i))) - (a + Q (apex v)))) =
      a + Q (apex v + ∑ i, t i • (v i (s i) - apex v)) := by
    simp only [add_sub_add_left_eq_sub, map_add, map_sum, map_smul, map_sub,
      add_assoc]
  simp only [crossRegion, Set.mem_iUnion, coneRegion, Set.mem_ofPred_eq, ha]
  constructor
  · rintro ⟨s, t, ht, hx⟩
    rw [he s t] at hx
    exact ⟨s, t, ht, Q.injective (add_left_cancel hx)⟩
  · rintro ⟨s, t, ht, hx⟩
    refine ⟨s, t, ht, ?_⟩
    rw [he s t, hx]

theorem cross_volume_map (v : Vertices) (a : E4) (Q : E4 ≃ₗᵢ[ℝ] E4) :
    volume.real (crossRegion (fun i b => a + Q (v i b))) = volume.real (crossRegion v) := by
  let w : Vertices := fun i b => a + Q (v i b)
  let T : Set E4 := (fun y : E4 => a + y) ⁻¹' crossRegion w
  have hw : MeasurableSet (crossRegion w) := by
    unfold crossRegion
    exact MeasurableSet.iUnion fun s : Fin 4 → Bool =>
      (cone_measure (apex w) (fun i => w i (s i))).1
  have hT : MeasurableSet T := by
    have hf : Measurable (fun y : E4 => a + y) :=
      measurable_const.add measurable_id
    exact hf hw
  have hpre : Q ⁻¹' T = crossRegion v := by
    ext x
    exact cross_map v a Q x
  change volume.real (crossRegion w) = volume.real (crossRegion v)
  rw [Measure.real_def, Measure.real_def]
  apply congrArg ENNReal.toReal
  calc
    volume (crossRegion w) = volume T :=
      (measure_preimage_add volume a (crossRegion w)).symm
    _ = volume (Q ⁻¹' T) :=
      (Q.measurePreserving.measure_preimage hT.nullMeasurableSet).symm
    _ = volume (crossRegion v) := by rw [hpre]

theorem cross_small {v : Vertices} (h : ∀ i b, ‖v i b‖ ≤ 3) {x : E4}
    (hx : x ∈ crossRegion v) : ‖x‖ ≤ 3 := by
  have hc : ‖apex v‖ ≤ 3 := by
    unfold apex
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      _ ≤ (1 / 2 : ℝ) * (3 + 3) :=
        mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add (h 0 true) (h 0 false)))
          (by norm_num)
      _ = 3 := by norm_num
  unfold crossRegion at hx
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
  obtain ⟨t, ht, he⟩ := hs
  have hpos : ∀ i, 0 < t i := ht.1
  have hsum : ∑ i, t i < 1 := ht.2
  have hrem : 0 ≤ 1 - ∑ i, t i := sub_nonneg.mpr hsum.le
  have hrepr :
      x = (1 - ∑ i, t i) • apex v + ∑ i, t i • v i (s i) := by
    rw [he]
    simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul,
      Finset.sum_smul]
    abel
  have hbound :
      ‖∑ i, t i • v i (s i)‖ ≤ (∑ i, t i) * 3 := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hpos i).le]
    exact mul_le_mul_of_nonneg_left (h i (s i)) (hpos i).le
  rw [hrepr]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hrem]
  calc
    _ ≤ (1 - ∑ i, t i) * 3 + (∑ i, t i) * 3 :=
      add_le_add (mul_le_mul_of_nonneg_left hc hrem) hbound
    _ = 3 := by ring

end FourierGaps
