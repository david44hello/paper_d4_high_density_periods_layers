-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Plane

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

private theorem orient_det_swap (a b : Basis4) (i j : Fin 4)
    (hij : i ≠ j) (hab : a = b ∘ Equiv.swap i j) :
    (latticeMatrix a).det = -(latticeMatrix b).det := by
  have hs : ((Equiv.Perm.sign (Equiv.swap i j) : ℤ) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap hij]
    norm_num
  rw [hab]
  change ((latticeMatrix b).submatrix id (Equiv.swap i j)).det = _
  rw [Matrix.det_permute' (Equiv.swap i j) (latticeMatrix b), hs, neg_one_mul]

theorem orient_swap (v x y z : E4) :
    orient v x y z = -orient v x z y := by
  exact orient_det_swap ![v,x,y,z] ![v,x,z,y] 2 3 (by decide) (by
    funext i
    fin_cases i <;> rfl)

theorem orient_self (v x y : E4) : orient v x y y = 0 := by
  linarith only [orient_swap v x y y]

theorem orient_x (v x y : E4) : orient v x y x = 0 := by
  have h : orient v x y x = -orient v x y x :=
    orient_det_swap ![v,x,y,x] ![v,x,y,x] 1 3 (by decide) (by
      funext i
      fin_cases i <;> rfl)
  linarith only [h]

private theorem orient_eq_update (v x y z : E4) :
    orient v x y z =
      ((latticeMatrix ![v,x,y,0]).updateCol 3 (fun j => z j)).det := by
  unfold orient
  congr 1
  ext i j
  fin_cases j <;> rfl

theorem orient_smul (v x y z : E4) (t : ℝ) :
    orient v x y (t • z) = t * orient v x y z := by
  rw [orient_eq_update v x y (t • z), orient_eq_update v x y z]
  exact Matrix.det_updateCol_smul _ 3 t (fun i => z i)

theorem orient_add (v x y z w : E4) :
    orient v x y (z + w) = orient v x y z + orient v x y w := by
  rw [orient_eq_update v x y (z + w), orient_eq_update v x y z,
    orient_eq_update v x y w]
  exact Matrix.det_updateCol_add _ 3 (fun i => z i) (fun i => w i)

theorem orient_neg (v x y z : E4) :
    orient v x y (-z) = -orient v x y z := by
  simpa only [neg_one_smul, neg_one_mul] using orient_smul v x y z (-1)

theorem orient_sub (v x y z w : E4) :
    orient v x y (z - w) = orient v x y z - orient v x y w := by
  rw [sub_eq_add_neg, orient_add v x y z (-w), orient_neg v x y w,
    sub_eq_add_neg]

theorem orient_abs {v x y z : E4} (h : NormalFrame v ![x,y,z]) :
    |orient v x y z| = covol ![x,y,z] := by
  have hv : ⟪v,v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, h.1, one_pow]
  have hv' : ⟪v,v⟫_ℝ ≠ 0 := ne_of_eq_of_ne hv one_ne_zero
  have he : extend4 v ![x,y,z] = ![v,x,y,z] := by
    funext i
    fin_cases i <;> rfl
  have hd := (extend_basis (v := v) (b := ![x,y,z]) h (w := v) hv').2
  rw [he, hv, abs_one, one_mul] at hd
  exact hd

end FourierGaps
