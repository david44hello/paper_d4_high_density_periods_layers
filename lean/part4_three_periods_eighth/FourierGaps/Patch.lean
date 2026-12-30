-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CellFit
public import FourierGaps.CrossGeometry

/-!
# Fitting a cell in a small reference patch
Version 1.00. Every rotated translate of a cross-polytope in the patch inherits the
same edge tolerance and the same coarse bounds on its diagonals.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical

def endPoint (i : Fin 4) (s : Bool) : L := if s then plusEnd i else minusEnd i

theorem endpoint_zero : endPoint 0 false = 0 := by
  apply Subtype.ext
  simp [endPoint, minusEnd_val]

theorem endpoint_length (i : Fin 4) : ‖gridBasis i‖ = 1 := by
  have hh : ‖gridBasis i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [gridBasis, Matrix.one_apply]
  rw [← Real.sqrt_sq (norm_nonneg (gridBasis i)), hh, Real.sqrt_one]

theorem endpoint_small (i : Fin 4) (s : Bool) : ‖(endPoint i s).val‖ ≤ 2 := by
  cases s
  · rw [show endPoint i false = minusEnd i from rfl, minusEnd_val]
    exact (norm_sub_le _ _).trans (by rw [endpoint_length, endpoint_length]; norm_num)
  · rw [show endPoint i true = plusEnd i from rfl, plusEnd_val]
    exact (norm_add_le _ _).trans (by rw [endpoint_length, endpoint_length]; norm_num)

theorem endpoint_diag (i : Fin 4) :
    ‖(endPoint i true - endPoint i false).val‖ = 2 := by
  change ‖(plusEnd i).val - (minusEnd i).val‖ = 2
  rw [plusEnd_val, minusEnd_val, show gridBasis 0 + gridBasis i -
    (gridBasis 0 - gridBasis i) = (2 : ℝ) • gridBasis i by rw [two_smul]; abel,
    norm_smul, endpoint_length]
  norm_num

theorem endpoint_edge (i j : Fin 4) (h : i ≠ j) (s t : Bool) :
    ‖(endPoint i s - endPoint j t).val‖ ^ 2 = 2 := by
  have aux (a b : Fin 4) (hab : a < b) (c d : Bool) :
      ‖(endPoint a c - endPoint b d).val‖ ^ 2 = 2 := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := cell_roots a b hab
    cases c <;> cases d
    · exact h₄.2
    · exact h₃.2
    · exact h₂.2
    · exact h₁.2
  rcases lt_or_gt_of_ne h with h'|h'
  · exact aux i j h' s t
  · rw [AddSubgroup.coe_sub, norm_sub_rev]
    exact aux j i h' t s

structure Patch (Y : L → E4) (ε : ℝ) : Prop where
  zero : Y 0 = 0
  tol : 0 ≤ ε
  small : ε ≤ 1 / 50000
  edge : ∀ x y : L, ‖x.val‖ ≤ 4 → ‖y.val‖ ≤ 4 → ‖(x-y).val‖ ^ 2 = 2 →
    |‖Y x - Y y‖ ^ 2 - 2| ≤ ε
  diag : ∀ x y : L, ‖x.val‖ ≤ 4 → ‖y.val‖ ≤ 4 → ‖(x-y).val‖ = 2 →
    9 / 10 ≤ ‖(1 / 2 : ℝ) • (Y x - Y y)‖ ∧ ‖(1 / 2 : ℝ) • (Y x - Y y)‖ ≤ 11 / 10

theorem Patch.edge_length {Y : L → E4} {ε : ℝ} (h : Patch Y ε)
    (x y : L) (hx : ‖x.val‖ ≤ 4) (hy : ‖y.val‖ ≤ 4) (hd : ‖(x-y).val‖ ^ 2 = 2) :
    Real.sqrt 2 - ε ≤ ‖Y x - Y y‖ ∧ ‖Y x - Y y‖ ≤ Real.sqrt 2 + ε := by
  have hb := abs_le.mp (h.edge x y hx hy hd)
  have hr : 1 ≤ Real.sqrt 2 := by exact Real.one_le_sqrt.mpr (by norm_num)
  have hr' := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor <;> nlinarith [h.tol, h.small, norm_nonneg (Y x - Y y),
    mul_le_mul_of_nonneg_right hr h.tol]

theorem Patch.cell_fit {Y : L → E4} {ε : ℝ} (h : Patch Y ε) :
    ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ i s,
      ‖Y (endPoint i s) - O (endPoint i s).val‖ ≤ 42 * ε := by
  have hp (i s) : ‖(endPoint i s).val‖ ≤ 4 := (endpoint_small i s).trans (by norm_num)
  obtain ⟨O, p, he⟩ := fit_cell h.tol h.small (fun i s => Y (endPoint i s))
    (fun i => h.diag _ _ (hp i true) (hp i false) (endpoint_diag i))
    (fun i j hij s t => h.edge_length _ _ (hp i s) (hp j t) (endpoint_edge i j hij s t))
  have h0 : ‖p - O (gridBasis 0)‖ ≤ 21 * ε := by
    rw [norm_sub_rev]
    simpa [endpoint_zero, h.zero, sub_eq_add_neg] using he 0 false
  refine ⟨O, fun i s => ?_⟩
  have ha : p + (if s then (1 : ℝ) else -1) • O (gridBasis i) - O (endPoint i s).val =
      p - O (gridBasis 0) := by
    cases s <;> simp [endPoint, plusEnd_val, minusEnd_val]
    abel
  rw [show Y (endPoint i s) - O (endPoint i s).val =
      Y (endPoint i s) - (p + (if s then (1 : ℝ) else -1) • O (gridBasis i)) +
      (p - O (gridBasis 0)) by rw [← ha]; abel]
  exact (norm_add_le _ _).trans ((add_le_add (he i s) h0).trans_eq (by ring))

end FourierGaps
