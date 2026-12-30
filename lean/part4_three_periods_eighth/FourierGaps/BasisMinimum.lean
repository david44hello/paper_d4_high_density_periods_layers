-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FullBasis

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Matrix Classical

theorem orbit4_mem (b : Basis4) (i : Fin 4) : b i ∈ orbit4 b := by
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  simp [latticeShift, ite_smul]

theorem orbit4_add {b : Basis4} {x y : E4}
    (hx : x ∈ orbit4 b) (hy : y ∈ orbit4 b) : x + y ∈ orbit4 b := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  refine ⟨m + n, ?_⟩
  simp only [latticeShift, Pi.add_apply, Int.cast_add, add_smul,
    Finset.sum_add_distrib]

theorem orbit4_neg {b : Basis4} {x : E4}
    (hx : x ∈ orbit4 b) : -x ∈ orbit4 b := by
  obtain ⟨n, rfl⟩ := hx
  refine ⟨-n, ?_⟩
  simp only [latticeShift, Pi.neg_apply, Int.cast_neg, neg_smul,
    Finset.sum_neg_distrib]

theorem orbit4_zsmul {b : Basis4} {x : E4}
    (hx : x ∈ orbit4 b) (m : ℤ) : (m : ℝ) • x ∈ orbit4 b := by
  obtain ⟨n, rfl⟩ := hx
  refine ⟨fun i => m * n i, ?_⟩
  simp only [latticeShift, Int.cast_mul, mul_smul, Finset.smul_sum]

theorem fullTail_orbit (b : Basis4) :
    Set.range (shift (fullTail b)) ⊆ orbit4 b := by
  rintro _ ⟨n, rfl⟩
  refine ⟨![0, n 0, n 1, n 2], ?_⟩
  simp [latticeShift, shift, fullTail, Fin.sum_univ_four, Fin.sum_univ_three]

theorem basis_minimum (b : Basis4) (hb : LinearIndependent ℝ b) :
    ∃ x ∈ orbit4 b, MinLength (orbit4 b) ‖x‖ := by
  let S : Set E4 := {x | x ∈ orbit4 b ∧ x ≠ 0 ∧ ‖x‖ ≤ ‖b 0‖}
  have hS : S.Finite := by
    have hc := (isCompact_closedBall (0 : E4) ‖b 0‖).image
      (latticeLinearEquiv b hb).symm.continuous
    obtain ⟨R, hR⟩ := hc.isBounded.subset_ball (0 : E4)
    refine ((grid R).finite_toSet.image (latticeShift b)).subset ?_
    rintro _ ⟨⟨n, rfl⟩, _, hn⟩
    refine ⟨n, ?_, rfl⟩
    have hm : intVec n ∈ Metric.ball (0 : E4) R := by
      apply hR
      refine ⟨latticeShift b n, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact hn
      · rw [← latticeLinearEquiv_intVec b hb n,
          (latticeLinearEquiv b hb).symm_apply_apply]
    rw [Metric.mem_ball, dist_zero_right] at hm
    exact mem_grid.mpr hm
  have hne : S.Nonempty :=
    ⟨b 0, orbit4_mem b 0, hb.ne_zero 0, le_rfl⟩
  obtain ⟨x, hx, hmin⟩ :=
    Set.exists_min_image S (fun y : E4 => ‖y‖) hS hne
  refine ⟨x, hx.1, norm_pos_iff.mpr hx.2.1, ?_⟩
  intro y hy hy0
  rcases le_total ‖y‖ ‖b 0‖ with h | h
  · exact hmin y ⟨hy, hy0, h⟩
  · exact hx.2.2.trans h

end FourierGaps
