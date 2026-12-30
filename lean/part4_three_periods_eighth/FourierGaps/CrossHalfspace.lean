-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.CrossRegion

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical InnerProductSpace

theorem cross_halfspace (v : Vertices) (f : E4 →ₗ[ℝ] ℝ) (b : ℝ)
    (hv : ∀ i s, 0 ≤ f (v i s) + b) {x : E4} (hx : x ∈ crossRegion v) :
    0 ≤ f x + b ∧ (f x + b = 0 → f (v 0 true) + b = 0 ∧ f (v 0 false) + b = 0) := by
  unfold crossRegion at hx
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
  change ∃ t ∈ openWeights, x = apex v + ∑ i, t i • (v i (s i) - apex v) at hs
  obtain ⟨t, ht, hxt⟩ := hs
  have hweight : 0 < 1 - ∑ i, t i := sub_pos.mpr ht.2
  have hcomb : f x + b =
      (1 - ∑ i, t i) * (f (apex v) + b) +
        ∑ i, t i * (f (v i (s i)) + b) := by
    rw [hxt, map_add, map_sum]
    simp only [map_smul, map_sub, smul_eq_mul, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  have hmid : f (apex v) + b =
      ((f (v 0 true) + b) + (f (v 0 false) + b)) / 2 := by
    rw [apex, map_smul, smul_eq_mul, map_add]
    ring
  have ha : 0 ≤ f (apex v) + b := by
    linarith only [hmid, hv 0 true, hv 0 false]
  have hsum : 0 ≤ ∑ i, t i * (f (v i (s i)) + b) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (ht.1 i).le (hv i (s i))
  rw [hcomb]
  refine ⟨add_nonneg (mul_nonneg hweight.le ha) hsum, ?_⟩
  intro hz
  have ha0 : f (apex v) + b ≤ 0 := by
    apply le_of_not_gt
    intro hp
    exact (add_pos_of_pos_of_nonneg (mul_pos hweight hp) hsum).ne' hz
  constructor <;> linarith only [hmid, ha0, hv 0 true, hv 0 false]

theorem radius_difference (c d : E4) (U : E4 ≃ₗ[ℝ] E4) :
    ∃ (f : E4 →ₗ[ℝ] ℝ) (b : ℝ), ∀ y : E4, f y + b =
      radiusCell d (c + U (y-c)) - radiusCell c (c + U (y-c)) := by
  let f : E4 →ₗ[ℝ] ℝ :=
    { toFun := fun z => (-2 : ℝ) * ⟪U z, d - c⟫_ℝ
      map_add' := by
        intro z w
        simp only [map_add, inner_add_left, mul_add]
      map_smul' := by
        intro a z
        change (-2 : ℝ) * ⟪U (a • z), d - c⟫_ℝ =
          a * ((-2 : ℝ) * ⟪U z, d - c⟫_ℝ)
        rw [map_smul, real_inner_smul_left]
        ring }
  refine ⟨f, ‖d - c‖ ^ 2 - f c, ?_⟩
  intro y
  have hd : c + U (y - c) - d = U (y - c) - (d - c) := by
    abel
  have hc : c + U (y - c) - c = U (y - c) := by
    abel
  calc
    f y + (‖d - c‖ ^ 2 - f c) = f (y - c) + ‖d - c‖ ^ 2 := by
      rw [map_sub]
      ring
    _ = radiusCell d (c + U (y - c)) - radiusCell c (c + U (y - c)) := by
      unfold radiusCell
      rw [hd, hc, norm_sub_sq_real (U (y - c)) (d - c)]
      change (-2 : ℝ) * ⟪U (y - c), d - c⟫_ℝ + ‖d - c‖ ^ 2 = _
      ring

end FourierGaps
