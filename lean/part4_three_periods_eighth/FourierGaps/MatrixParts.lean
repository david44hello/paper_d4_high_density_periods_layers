-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.AffineSeries
public import FourierGaps.Moment

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Matrix

def symPart (A : Mat4) : Mat4 := (1 / 2 : ℝ) • (A + Aᵀ)

def squareDifference (A : Mat4) : Mat4 :=
  Aᵀ * A - (symPart A)ᵀ * symPart A

theorem symPart_symm (A : Mat4) : (symPart A).IsSymm := by
  unfold Matrix.IsSymm symPart
  rw [Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm Aᵀ A]

theorem symPart_trace (A : Mat4) : (symPart A).trace = A.trace := by
  change (∑ i : Fin 4, symPart A i i) = ∑ i : Fin 4, A i i
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

theorem squareDifference_symm (A : Mat4) : (squareDifference A).IsSymm := by
  unfold Matrix.IsSymm squareDifference
  simp only [Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose]

private theorem inner_transpose_apply (A : Mat4) (x y : E4) :
    ⟪x, (Aᵀ).toEuclideanLin y⟫_ℝ = ⟪A.toEuclideanLin x, y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, toEuclideanLin_apply_coord, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem symPart_inner (A : Mat4) (x : E4) :
    ⟪x, (symPart A).toEuclideanLin x⟫_ℝ = ⟪x, A.toEuclideanLin x⟫_ℝ := by
  rw [symPart, map_smul, map_add, LinearMap.smul_apply,
    LinearMap.add_apply, inner_smul_right, inner_add_right,
    inner_transpose_apply, real_inner_comm (A.toEuclideanLin x) x]
  ring

theorem inner_transpose_mul_self (A : Mat4) (x : E4) :
    ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ = ‖A.toEuclideanLin x‖ ^ 2 := by
  have h : (Aᵀ * A).toEuclideanLin x =
      (Aᵀ).toEuclideanLin (A.toEuclideanLin x) := by
    ext i
    simp only [toEuclideanLin_apply_coord, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [h, inner_transpose_apply, real_inner_self_eq_norm_sq]

theorem squareDifference_inner (A : Mat4) (x : E4) :
    ⟪x, (squareDifference A).toEuclideanLin x⟫_ℝ =
      ‖A.toEuclideanLin x‖ ^ 2 - ‖(symPart A).toEuclideanLin x‖ ^ 2 := by
  rw [squareDifference, map_sub, LinearMap.sub_apply, inner_sub_right,
    inner_transpose_mul_self A x, inner_transpose_mul_self (symPart A) x]

theorem e₂_symPart (A : Mat4) :
    e₂ ℝ (fun i j => A i j) = e₂ ℝ (fun i j => symPart A i j) +
      (1 / 2 : ℝ) * (squareDifference A).trace := by
  simp only [e₂, Finset.sum_filter, Fin.sum_univ_four, Real.inner_apply,
    squareDifference, Matrix.trace, Matrix.diag, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.transpose_apply, symPart,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  simp +decide
  ring

end FourierGaps
