-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical Matrix

theorem mode_basis {v x y z : E4} (h : NormalFrame v ![x,y,z]) {q : ℝ} (hq : 0 < q)
    (a c t : ℝ) :
    LinearIndependent ℝ (modeBasis v q x y z a c t) ∧
    vol4 (modeBasis v q x y z a c t) = q * covol ![x,y,z] := by
  have hshear (b d : Basis4) (j : Fin 4) (hj : j ≠ 0) (s : ℝ)
      (he : latticeMatrix d = (latticeMatrix b).updateCol j
        (fun i => raiseMode (b 0) q (b j) s i)) :
      (latticeMatrix d).det = (latticeMatrix b).det := by
    have hr : raiseMode (b 0) q (b j) s = b j + (-(q * s)) • b 0 := by
      rw [raiseMode, neg_smul, sub_eq_add_neg]
    rw [he, hr]
    exact Matrix.det_updateCol_add_smul_self (latticeMatrix b) hj (-(q * s))
  let x' : E4 := raiseMode v q x a
  let y' : E4 := raiseMode v q y c
  let z' : E4 := raiseMode v q z t
  have hdet : orient v x' y' z' = orient v x y z := by
    calc
      orient v x' y' z' = orient v x' y' z :=
        hshear ![v,x',y',z] ![v,x',y',z'] 3 (by decide) t (by
          ext i j
          fin_cases j <;> rfl)
      _ = orient v x' y z :=
        hshear ![v,x',y,z] ![v,x',y',z] 2 (by decide) c (by
          ext i j
          fin_cases j <;> rfl)
      _ = orient v x y z :=
        hshear ![v,x,y,z] ![v,x',y,z] 1 (by decide) a (by
          ext i j
          fin_cases j <;> rfl)
  have hcol (w : E4) :
      orient w x' y' z' =
        ((latticeMatrix ![v,x',y',z']).updateCol 0 (fun i => w i)).det := by
    unfold orient
    congr 1
    ext i j
    fin_cases j <;> rfl
  have hscale : orient (q • v) x' y' z' = q * orient v x' y' z' := by
    rw [hcol (q • v), hcol v]
    exact Matrix.det_updateCol_smul (latticeMatrix ![v,x',y',z']) 0 q (fun i => v i)
  let d : Basis4 := modeBasis v q x y z a c t
  have hvol : vol4 d = q * covol ![x,y,z] := by
    change |orient (q • v) x' y' z'| = q * covol ![x,y,z]
    rw [hscale, hdet, abs_mul, abs_of_pos hq, orient_abs h]
  refine ⟨?_, hvol⟩
  change LinearIndependent ℝ d
  have hd : (latticeMatrix d).det ≠ 0 := by
    apply abs_pos.mp
    change 0 < vol4 d
    rw [hvol]
    exact mul_pos hq (LayerFrame.covol_pos h.2.1)
  let T : E4 ≃L[ℝ] E4 := latticeMatrixEquiv (latticeMatrix d) hd.isUnit
  apply Fintype.linearIndependent_iff.mpr
  intro u hu i
  have hz : WithLp.toLp 2 u = (0 : E4) := by
    apply T.injective
    rw [map_zero]
    change (latticeMatrix d).toEuclideanLin (WithLp.toLp 2 u) = 0
    rw [latticeMatrix_apply d (WithLp.toLp 2 u)]
    exact hu
  exact congrArg (fun w : E4 => w i) hz

end FourierGaps
