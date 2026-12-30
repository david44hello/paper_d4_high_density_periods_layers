-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LocalCell
public import FourierGaps.Grid

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Matrix

private theorem cell_mul_apply (A B : Matrix (Fin 4) (Fin 4) ℝ) (x : E4) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp only [toEuclideanLin_apply_coord, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

private theorem cell_inner_transpose (A : Matrix (Fin 4) (Fin 4) ℝ) (x y : E4) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, (Aᵀ).toEuclideanLin y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    toEuclideanLin_apply_coord, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem cell_orthogonal_isometry (U : Matrix (Fin 4) (Fin 4) ℝ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) :
    ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ x : E4, O x = U.toEuclideanLin x := by
  have hleft : ∀ x : E4, (Uᵀ).toEuclideanLin (U.toEuclideanLin x) = x := by
    intro x
    rw [← cell_mul_apply, hUtU]
    simp
  have hright : ∀ x : E4, U.toEuclideanLin ((Uᵀ).toEuclideanLin x) = x := by
    intro x
    rw [← cell_mul_apply, hUUt]
    simp
  have hnorm : ∀ x : E4, ‖U.toEuclideanLin x‖ = ‖x‖ := by
    intro x
    have hsq : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        cell_inner_transpose U x (U.toEuclideanLin x), hleft x]
    rw [← Real.sqrt_sq (norm_nonneg (U.toEuclideanLin x)), hsq,
      Real.sqrt_sq (norm_nonneg x)]
  let e : E4 ≃ₗ[ℝ] E4 :=
    { toLinearMap := U.toEuclideanLin
      invFun := (Uᵀ).toEuclideanLin
      left_inv := hleft
      right_inv := hright }
  let O : E4 ≃ₗᵢ[ℝ] E4 :=
    { toLinearEquiv := e
      norm_map' := hnorm }
  exact ⟨O, fun x => rfl⟩

private theorem cell_gridBasis_norm (i : Fin 4) : ‖gridBasis i‖ = 1 := by
  have hsq : ‖gridBasis i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · simp [gridBasis, Matrix.one_apply]
    · intro j _ hji
      simp [gridBasis, Matrix.one_apply, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [← Real.sqrt_sq (norm_nonneg (gridBasis i)), hsq, Real.sqrt_one]

private theorem cell_diagonal_apply (v : Fin 4 → Bool → E4) (i : Fin 4) :
    (diagonalMatrix v).toEuclideanLin (gridBasis i) =
      (1 / 2 : ℝ) • (v i true - v i false) := by
  ext r
  rw [toEuclideanLin_apply_coord]
  change (∑ j : Fin 4, diagonalMatrix v r j *
    (1 : Matrix (Fin 4) (Fin 4) ℝ) j i) = diagonalMatrix v r i
  rw [← Matrix.mul_apply, Matrix.mul_one]

set_option maxHeartbeats 1000000 in
theorem fit_cell {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 50000)
    (v : Fin 4 → Bool → E4)
    (hdiag : ∀ i : Fin 4, (9 / 10 : ℝ) ≤ ‖(1 / 2 : ℝ) • (v i true - v i false)‖ ∧
      ‖(1 / 2 : ℝ) • (v i true - v i false)‖ ≤ 11 / 10)
    (hedge : ∀ i j : Fin 4, i ≠ j → ∀ σ τ : Bool,
      Real.sqrt 2 - ε ≤ ‖v i σ - v j τ‖ ∧ ‖v i σ - v j τ‖ ≤ Real.sqrt 2 + ε) :
    ∃ (O : E4 ≃ₗᵢ[ℝ] E4) (p : E4), ∀ i (σ : Bool),
      ‖v i σ - (p + (if σ then (1:ℝ) else -1) • O (gridBasis i))‖ ≤ 21 * ε := by
  obtain ⟨hmiddle, _, hGram⟩ := local_cell_estimate hε0 hε v hdiag hedge
  have hnear : frobNorm ((diagonalMatrix v)ᵀ * diagonalMatrix v - 1) ≤ 0.003 :=
    hGram.trans (by linarith only [hε])
  obtain ⟨U, H, hUtU, hUUt, _, hM, hH⟩ := polar_fit (diagonalMatrix v) hnear
  obtain ⟨O, hO⟩ := cell_orthogonal_isometry U hUtU hUUt
  have hHle : frobNorm H ≤ 14 * ε := hH.trans hGram
  refine ⟨O, cellMiddle v 0, ?_⟩
  intro i σ
  have hHi : ‖H.toEuclideanLin (gridBasis i)‖ ≤ 14 * ε := by
    have hb := norm_toEuclideanLin_le_q3 H (gridBasis i)
    rw [cell_gridBasis_norm i, mul_one] at hb
    exact hb.trans hHle
  have herror :
      (1 / 2 : ℝ) • (v i true - v i false) - O (gridBasis i) =
        O (H.toEuclideanLin (gridBasis i)) := by
    rw [← cell_diagonal_apply v i, hM, Matrix.mul_add, Matrix.mul_one]
    simp only [map_add, LinearMap.add_apply, cell_mul_apply, hO]
    abel
  let s : ℝ := if σ then 1 else -1
  have hs : ‖s‖ = 1 := by
    cases σ <;> simp [s]
  have hv : v i σ = cellMiddle v i + s • ((1 / 2 : ℝ) • (v i true - v i false)) := by
    cases σ <;> (ext r; simp [s, cellMiddle]; ring)
  change ‖v i σ - (cellMiddle v 0 + s • O (gridBasis i))‖ ≤ 21 * ε
  rw [hv, add_sub_add_comm, ← smul_sub, herror]
  calc
    ‖cellMiddle v i - cellMiddle v 0 + s • O (H.toEuclideanLin (gridBasis i))‖
        ≤ ‖cellMiddle v i - cellMiddle v 0‖ +
          ‖s • O (H.toEuclideanLin (gridBasis i))‖ :=
            norm_add_le _ _
    _ = ‖cellMiddle v i - cellMiddle v 0‖ + ‖H.toEuclideanLin (gridBasis i)‖ := by
          rw [norm_smul, hs, one_mul, O.norm_map]
    _ ≤ 7 * ε + 14 * ε := add_le_add (hmiddle i 0) hHi
    _ = 21 * ε := by ring

end FourierGaps
