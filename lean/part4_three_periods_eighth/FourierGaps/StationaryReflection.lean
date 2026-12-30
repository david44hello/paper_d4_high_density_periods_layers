-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.StrainForm

@[expose] public section
noncomputable section
namespace FourierGaps

open D4GaussianOptimality
open scoped InnerProductSpace Classical

set_option autoImplicit false

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The sum of the four squared sides equals the sum of the two
squared diagonals and the squared mixed difference. -/
private theorem four_point_norm_sq (a b c d : H) :
    (‖b - a‖ ^ 2 + ‖d - c‖ ^ 2) + (‖c - a‖ ^ 2 + ‖d - b‖ ^ 2) =
      (‖d - a‖ ^ 2 + ‖b - c‖ ^ 2) + ‖d - b - (c - a)‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
  ring

/-- Stationarity identifies a squared distance with the squared
increment at the origin indexed by the difference of its endpoints. -/
theorem stationary_distance_sq (V : Field4 L H)
    (hs : StationaryMoments L H V) (x y : L) (i : Fin 4) :
    ‖V x i - V y i‖ ^ 2 = ‖V (x - y) i - V 0 i‖ ^ 2 := by
  have shift (a b t : L) :
      ‖V (a + t) i - V (b + t) i‖ ^ 2 = ‖V a i - V b i‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      hs a a t i i, hs a b t i i, hs b a t i i, hs b b t i i]
  simpa only [sub_add_cancel, zero_add] using shift (x - y) 0 y

private theorem stationary_component_parallelogram (V : Field4 L H)
    (hs : StationaryMoments L H V) (x y : L) (i : Fin 4) :
    ‖V (x + y) i - V 0 i‖ ^ 2 + ‖V (x - y) i - V 0 i‖ ^ 2 =
      2 * ‖V x i - V 0 i‖ ^ 2 + 2 * ‖V y i - V 0 i‖ ^ 2 -
        ‖mixedStep H x y i V‖ ^ 2 := by
  have h := four_point_norm_sq (V 0 i) (V x i) (V y i) (V (x + y) i)
  rw [stationary_distance_sq V hs (x + y) y i, add_sub_cancel_right,
    stationary_distance_sq V hs (x + y) x i, add_sub_cancel_left,
    stationary_distance_sq V hs x y i] at h
  rw [eq_sub_iff_add_eq, two_mul, two_mul]
  exact h.symm

theorem stationary_parallelogram (V : Field4 L H) (hs : StationaryMoments L H V) :
    D4Parallelogram (fun v => stepSq V (latticePoint v))
      (fun x y => doubleSq V (latticePoint x) (latticePoint y)) := by
  intro w u hw hu
  let x : L := ⟨w, hw⟩
  let y : L := ⟨u, hu⟩
  have hx : latticePoint w = x := latticePoint_coe x
  have hy : latticePoint u = y := latticePoint_coe y
  have hadd : latticePoint (w + u) = x + y := latticePoint_coe (x + y)
  have hsub : latticePoint (w - u) = x - y := latticePoint_coe (x - y)
  simp only [hx, hy, hadd, hsub, stepSq, doubleSq, displacement, zero_add,
    Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    stationary_component_parallelogram V hs x y i

theorem stationary_reflection (V : Field4 L H) (hs : StationaryMoments L H V)
    (hi : D4SignedInvariant (fun v => stepSq V (latticePoint v))) (z : ℝ)
    (hz : ∀ v ∈ D4Roots, stepSq V (latticePoint v) = z) (v : L) :
    stepSq V v = ‖v.val‖ ^ 2 / 2 * z - reflected V v := by
  obtain ⟨m, hm⟩ := d4_norm_sq_even v.val v.property
  have h0 : latticePoint 0 = 0 := latticePoint_coe (0 : L)
  have hz0 : stepSq V (latticePoint 0) = 0 := by
    rw [h0]
    simp [stepSq, displacement]
  have hhalf : ‖v.val‖ ^ 2 / 2 = (m : ℝ) := by
    rw [hm]
    ring
  rw [hhalf]
  simpa only [latticePoint_coe, reflected] using
    (expansion_spec v hm).identity
      (fun x => stepSq V (latticePoint x))
      (fun x y => doubleSq V (latticePoint x) (latticePoint y))
      z hz0 hz hi (stationary_parallelogram V hs)

end FourierGaps
