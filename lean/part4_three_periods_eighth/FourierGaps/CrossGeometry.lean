-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.StrainForm
public import FourierGaps.Grid

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace

private theorem crossBasis_apply (i j : Fin 4) :
    gridBasis i j = if j = i then 1 else 0 := by
  change (1 : Matrix (Fin 4) (Fin 4) ℝ) j i = _
  rw [Matrix.one_apply]

private theorem crossBasis_inner (i j : Fin 4) :
    ⟪gridBasis i, gridBasis j⟫_ℝ = if i = j then 1 else 0 := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [crossBasis_apply]
  · intro k _ hki
    simp [crossBasis_apply, hki]
  · simp

private theorem crossBasis_norm_sq (i : Fin 4) :
    ‖gridBasis i‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, crossBasis_inner, ite_eq_left rfl]

private theorem cross_latticePoint_val (v : E4) (hv : v ∈ D4) :
    (latticePoint v).val = v := by
  rw [latticePoint, dite_eq_left hv]

def plusEnd (i : Fin 4) : L := latticePoint (gridBasis 0 + gridBasis i)

def minusEnd (i : Fin 4) : L := latticePoint (gridBasis 0 - gridBasis i)

theorem plusEnd_val (i : Fin 4) :
    (plusEnd i).val = gridBasis 0 + gridBasis i := by
  refine cross_latticePoint_val (gridBasis 0 + gridBasis i) ?_
  refine ⟨fun j => (if j = 0 then 1 else 0) + (if j = i then 1 else 0),
    ?_, 1, ?_⟩
  · intro j
    simp only [PiLp.add_apply, crossBasis_apply, Int.cast_add]
    split_ifs <;> norm_num
  · simp [Finset.sum_add_distrib]

theorem minusEnd_val (i : Fin 4) :
    (minusEnd i).val = gridBasis 0 - gridBasis i := by
  refine cross_latticePoint_val (gridBasis 0 - gridBasis i) ?_
  refine ⟨fun j => (if j = 0 then 1 else 0) - (if j = i then 1 else 0),
    ?_, 0, ?_⟩
  · intro j
    simp only [PiLp.sub_apply, crossBasis_apply, Int.cast_sub]
    split_ifs <;> norm_num
  · simp [Finset.sum_sub_distrib]

theorem opposite_ends (i j : Fin 4) :
    plusEnd i + minusEnd i = plusEnd j + minusEnd j := by
  apply Subtype.ext
  change (plusEnd i).val + (minusEnd i).val =
    (plusEnd j).val + (minusEnd j).val
  simp only [plusEnd_val, minusEnd_val]
  abel

private theorem cross_root (x y : L) (v : E4)
    (hv : ‖v‖ ^ 2 = 2) (hxy : x.val - y.val = v) :
    (x - y).val ∈ D4Roots := by
  refine ⟨(x - y).property, ?_⟩
  change ‖x.val - y.val‖ ^ 2 = 2
  rw [hxy, hv]

theorem cell_roots (i j : Fin 4) (h : i < j) :
    (plusEnd i - plusEnd j).val ∈ D4Roots ∧
    (plusEnd i - minusEnd j).val ∈ D4Roots ∧
    (minusEnd i - plusEnd j).val ∈ D4Roots ∧
    (minusEnd i - minusEnd j).val ∈ D4Roots := by
  have horth : ⟪gridBasis i, gridBasis j⟫_ℝ = 0 := by
    rw [crossBasis_inner, ite_eq_right (ne_of_lt h)]
  have hsub : ‖gridBasis i - gridBasis j‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, crossBasis_norm_sq i, crossBasis_norm_sq j, horth]
    norm_num
  have hadd : ‖gridBasis i + gridBasis j‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, crossBasis_norm_sq i, crossBasis_norm_sq j, horth]
    norm_num
  refine ⟨cross_root (plusEnd i) (plusEnd j)
      (gridBasis i - gridBasis j) hsub ?_,
    cross_root (plusEnd i) (minusEnd j)
      (gridBasis i + gridBasis j) hadd ?_,
    cross_root (minusEnd i) (plusEnd j)
      (-(gridBasis i + gridBasis j)) (by rw [norm_neg, hadd]) ?_,
    cross_root (minusEnd i) (minusEnd j)
      (-(gridBasis i - gridBasis j)) (by rw [norm_neg, hsub]) ?_⟩
  all_goals
    simp only [plusEnd_val, minusEnd_val]
    abel

theorem end_diff (i j : Fin 4) :
    ((plusEnd i).val j - (minusEnd i).val j) = if j = i then 2 else 0 := by
  rw [plusEnd_val i, minusEnd_val i, PiLp.add_apply, PiLp.sub_apply,
    crossBasis_apply i j]
  split_ifs <;> ring

end FourierGaps
