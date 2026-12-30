-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Patch
public import FourierGaps.ObservationData

@[expose] public section

noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical InnerProductSpace

def chartG (f : L → E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (fun i j => (1/2:ℝ) * (f (plusEnd j) i - f (minusEnd j) i))

def edgeDelta (f : L → E4) (v w : L) : ℝ :=
  ‖(v.val + f v) - (w.val + f w)‖ ^ 2 - ‖(v-w).val‖ ^ 2

def cellDelta (f : L → E4) : ℝ :=
  ∑ j : Fin 4, ∑ k ∈ Finset.univ.filter (fun k : Fin 4 => j < k),
    (edgeDelta f (plusEnd j) (plusEnd k) + edgeDelta f (plusEnd j) (minusEnd k) +
     edgeDelta f (minusEnd j) (plusEnd k) + edgeDelta f (minusEnd j) (minusEnd k))

private theorem edge_grid_inner (j : Fin 4) (v : E4) :
    ⟪gridBasis j, v⟫_ℝ = v j := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp [gridBasis]
  · intro i _ hij
    simp [gridBasis, Matrix.one_apply, hij]
  · simp

/-- Separate the quadratic and linear terms of a single edge. -/
private theorem edgeDelta_expand (f : L → E4) (v w : L) :
    edgeDelta f v w = ‖f v - f w‖ ^ 2 +
      2 * ⟪v.val - w.val, f v - f w⟫_ℝ := by
  have h : (v.val + f v) - (w.val + f w) =
      (v.val - w.val) + (f v - f w) := by
    abel
  rw [edgeDelta, AddSubgroup.coe_sub, h,
    norm_add_sq_real (v.val - w.val) (f v - f w)]
  ring

/-- The four sign choices cancel the off-diagonal linear terms. -/
private theorem edgeDelta_four (f : L → E4) (j k : Fin 4) :
    edgeDelta f (plusEnd j) (plusEnd k) +
      edgeDelta f (plusEnd j) (minusEnd k) +
      edgeDelta f (minusEnd j) (plusEnd k) +
      edgeDelta f (minusEnd j) (minusEnd k) =
    (∑ i : Fin 4,
      (‖f (plusEnd j) i - f (plusEnd k) i‖ ^ 2 +
       ‖f (plusEnd j) i - f (minusEnd k) i‖ ^ 2 +
       ‖f (minusEnd j) i - f (plusEnd k) i‖ ^ 2 +
       ‖f (minusEnd j) i - f (minusEnd k) i‖ ^ 2)) +
      8 * (chartG f j j + chartG f k k) := by
  simp only [edgeDelta_expand, plusEnd_val, minusEnd_val,
    inner_sub_left, inner_add_left, edge_grid_inner,
    EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Finset.sum_add_distrib,
    chartG, Matrix.of_apply]
  ring

/-- Each diagonal entry occurs in three unordered pairs. -/
private theorem edge_trace_sum (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (∑ j : Fin 4, ∑ k ∈ Finset.univ.filter (fun k : Fin 4 => j < k),
      8 * (A j j + A k k)) = 24 * A.trace := by
  simp only [Finset.sum_filter, Fin.sum_univ_four, Matrix.trace, Matrix.diag]
  simp +decide
  ring

theorem cellDelta_eq (f : L → E4) :
    cellDelta f = observeD plusEnd minusEnd (fun v i => f v i) +
      24 * ((chartG f).trace + e₂ ℝ (fun i j => chartG f i j)) := by
  let p : Fin 4 → Fin 4 → ℝ := fun j i => f (plusEnd j) i
  let q : Fin 4 → Fin 4 → ℝ := fun j i => f (minusEnd j) i
  have hG : cellG p q = (fun i j => chartG f i j) := by
    funext i j
    simp only [cellG, p, q, smul_eq_mul, chartG, Matrix.of_apply]
  have hΔ : cellDelta f = cellEdges p q + 24 * (chartG f).trace := by
    rw [cellDelta, cellEdges, ← edge_trace_sum (chartG f),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact edgeDelta_four f j k
  change cellDelta f = cellD p q +
    24 * ((chartG f).trace + e₂ ℝ (fun i j => chartG f i j))
  rw [hΔ, cellD, hG]
  ring

end FourierGaps
