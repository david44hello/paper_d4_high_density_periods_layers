-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Patch
public import FourierGaps.DiagonalOrbit

/-!
# Propagating the edge tolerance to the next shell
Version 1.00. Any difference of length two is a diameter of a cross-polytope
whose edges are roots, including differences with four odd coordinates.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical

variable {Y : L → E4} {ε : ℝ}

theorem Patch.diagonal_estimate (h : Patch Y ε) (x y : L) (hy : ‖y.val‖ ≤ 2)
    (hd : ‖(x-y).val‖ ^ 2 = 4) :
    |‖Y x - Y y‖ ^ 2 - 4| ≤ 24 * ε := by
  obtain ⟨e, he, hxy⟩ := diagonal_transitive (x-y) hd
  let p (i : Fin 4) (s : Bool) := e (endPoint i s) + y
  have hsmall (i s) : ‖(p i s).val‖ ≤ 4 := by
    unfold p
    rw [AddSubgroup.coe_add]
    exact (norm_add_le _ _).trans (by rw [he]; linarith [endpoint_small i s])
  have hp (i j : Fin 4) (s t : Bool) :
      ‖(p i s - p j t).val‖ = ‖(endPoint i s - endPoint j t).val‖ := by
    unfold p
    rw [add_sub_add_right_eq_sub, ← map_sub, he]
  have hcell := local_cell_estimate h.tol h.small (fun i s => Y (p i s))
    (fun i => h.diag _ _ (hsmall _ _) (hsmall _ _) ((hp _ _ _ _).trans (endpoint_diag i)))
    (fun i j hij s t => h.edge_length _ _ (hsmall _ _) (hsmall _ _)
      (by rw [hp, endpoint_edge i j hij]))
  have hx : p 0 true = x := by
    change e (plusEnd 0) + y = x
    rw [hxy, sub_add_cancel]
  have hy' : p 0 false = y := by simp [p, endpoint_zero]
  have hl := hcell.2.1 0
  rw [hx, hy', norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2), mul_pow] at hl
  rw [abs_le] at hl ⊢
  constructor <;> linarith

theorem Patch.two_shells (h : Patch Y ε) (x y : L) (hx : ‖x.val‖ ≤ 2)
    (hy : ‖y.val‖ ≤ 2) (hd : ‖x.val - y.val‖ ^ 2 ≤ 4) :
    |‖Y x - Y y‖ ^ 2 - ‖x.val - y.val‖ ^ 2| ≤ 24 * ε := by
  obtain ⟨m, hm⟩ := d4_norm_sq_even (x - y).val (x - y).property
  rw [AddSubgroup.coe_sub] at hm
  have hm' : m ≤ 2 := by
    have h' : (m : ℝ) ≤ 2 := by linarith
    exact_mod_cast h'
  interval_cases m
  · have hx' : x = y := Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (by simpa using hm))))
    rw [hx', sub_self, sub_self, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) h.tol
  · norm_num at hm
    rw [hm]
    exact (h.edge x y (hx.trans (by norm_num)) (hy.trans (by norm_num)) hm).trans
      (by linarith [h.tol])
  · norm_num at hm
    rw [hm]
    exact h.diagonal_estimate x y hy hm

end FourierGaps
