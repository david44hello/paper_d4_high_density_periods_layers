-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Plane

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Matrix

theorem orient_sq {v x y z : E4}
    (hv : ‖v‖ = 1) (hx : x ≠ 0) (ho : ⟪v,x⟫_ℝ = 0)
    (hy : ⟪v,y⟫_ℝ = 0) (hz : ⟪v,z⟫_ℝ = 0) :
    orient v x y z ^ 2 = ‖x‖ ^ 2 *
      (‖shadow x y‖ ^ 2 * ‖shadow x z‖ ^ 2 - ⟪shadow x y,shadow x z⟫_ℝ ^ 2) := by
  let b : Fin 4 → E4 := ![v,x,y,z]
  let A := (latticeMatrix b)ᵀ * latticeMatrix b
  have ha (i j : Fin 4) : A i j = ⟪b i,b j⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [A, Matrix.mul_apply, latticeMatrix, dotProduct, mul_comm]
  have ha0 : A 0 0 = 1 := by
    rw [ha]
    change ⟪v,v⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have haz (j : Fin 3) : A 0 j.succ = 0 := by
    rw [ha]
    fin_cases j
    · exact ho
    · exact hy
    · exact hz
  have hskip : (0 : Fin 4).succAbove = (Fin.succ : Fin 3 → Fin 4) := by
    funext i
    simp [Fin.succAbove]
  have htail (i : Fin 3) : b i.succ = ![x,y,z] i := by
    fin_cases i <;> rfl
  have hminor : A.submatrix Fin.succ Fin.succ = Matrix.gram ℝ ![x,y,z] := by
    ext i j
    rw [Matrix.submatrix_apply, ha, htail, htail, Matrix.gram_apply]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have horth (p : E4) : ⟪x,shadow x p⟫_ℝ = 0 := by
    rw [shadow, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 hn), sub_self]
  have hproj (p q : E4) :
      ⟪shadow x p,shadow x q⟫_ℝ =
        ⟪p,q⟫_ℝ - ⟪x,p⟫_ℝ * ⟪x,q⟫_ℝ / ‖x‖ ^ 2 := by
    have hpx : ⟪p,x⟫_ℝ = ⟪x,p⟫_ℝ := real_inner_comm _ _
    rw [show shadow x p = p - (⟪x,p⟫_ℝ / ‖x‖ ^ 2) • x from rfl, inner_sub_left, real_inner_smul_left, horth q,
      mul_zero, sub_zero, shadow, inner_sub_right, real_inner_smul_right, hpx]
    ring
  have hnorm (p : E4) :
      ‖shadow x p‖ ^ 2 = ‖p‖ ^ 2 - ⟪x,p⟫_ℝ ^ 2 / ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hproj, real_inner_self_eq_norm_sq,
      sq (⟪x,p⟫_ℝ)]
  calc
    orient v x y z ^ 2 = A.det := by
      change (latticeMatrix b).det ^ 2 = A.det
      simp only [A, Matrix.det_mul, Matrix.det_transpose, sq]
    _ = (Matrix.gram ℝ ![x,y,z]).det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      simp [hskip, hminor, ha0, haz]
    _ = _ := by
      rw [Matrix.det_fin_three, hnorm y, hnorm z, hproj y z]
      simp [Matrix.gram_apply, real_inner_comm x y,
        real_inner_comm x z, real_inner_comm y z]
      field_simp [hn]
      ring

end FourierGaps
