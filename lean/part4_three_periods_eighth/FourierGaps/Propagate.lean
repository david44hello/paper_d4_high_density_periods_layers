-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Grid

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace

theorem anchor_projection (O : E4 ≃ₗᵢ[ℝ] E4) (s w y z : E4) (δ B : ℝ)
    (hδ : 0 ≤ δ) (hb : 0 ≤ B) (hy : ‖y‖ ≤ 2)
    (hz : ‖z - O s‖ ≤ B * δ)
    (hs : |‖z‖ ^ 2 - ‖s‖ ^ 2| ≤ δ)
    (hw : |‖y‖ ^ 2 - ‖w‖ ^ 2| ≤ δ)
    (hd : |‖y - z‖ ^ 2 - ‖w - s‖ ^ 2| ≤ δ) :
    |⟪O s, y - O w⟫_ℝ| ≤ (2 * B + 2) * δ := by
  have herr : |⟪y, z - O s⟫_ℝ| ≤ 2 * (B * δ) := by
    calc
      |⟪y, z - O s⟫_ℝ| ≤ ‖y‖ * ‖z - O s‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_inner_le_norm y (z - O s)
      _ ≤ ‖y‖ * (B * δ) :=
        mul_le_mul_of_nonneg_left hz (norm_nonneg y)
      _ ≤ 2 * (B * δ) :=
        mul_le_mul_of_nonneg_right hy (mul_nonneg hb hδ)
  rw [inner_sub_right] at herr
  rw [norm_sub_sq_real, norm_sub_sq_real] at hd
  rw [real_inner_comm, inner_sub_left, O.inner_map_map]
  apply abs_le.mpr
  constructor
  · linarith only [hδ, (abs_le.mp hs).1, (abs_le.mp hw).1,
      (abs_le.mp hd).2, (abs_le.mp herr).2]
  · linarith only [hδ, (abs_le.mp hs).2, (abs_le.mp hw).2,
      (abs_le.mp hd).1, (abs_le.mp herr).1]

theorem axis_norm_control (O : E4 ≃ₗᵢ[ℝ] E4) (x : E4) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ j : Fin 4, |⟪O (gridBasis j), x⟫_ℝ| ≤ B) : ‖x‖ ≤ 2 * B := by
  have hgrid (j : Fin 4) (v : E4) : ⟪gridBasis j, v⟫_ℝ = v j := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp [gridBasis]
    · intro i _ hij
      simp [gridBasis, Matrix.one_apply, hij]
    · simp
  have hcoord (j : Fin 4) : ‖(O.symm x) j‖ ≤ B := by
    have hj := O.inner_map_map (gridBasis j) (O.symm x)
    rw [O.apply_symm_apply, hgrid] at hj
    rw [Real.norm_eq_abs, ← hj]
    exact h j
  have hsq : ‖O.symm x‖ ^ 2 ≤ (2 * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      (∑ j : Fin 4, ‖(O.symm x) j‖ ^ 2) ≤ ∑ _j : Fin 4, B ^ 2 := by
        refine Finset.sum_le_sum ?_
        intro j _
        exact pow_le_pow_left₀ (norm_nonneg ((O.symm x) j)) (hcoord j) 2
      _ = (2 * B) ^ 2 := by
        rw [Fin.sum_univ_four]
        ring
  rw [O.symm.norm_map] at hsq
  exact (sq_le_sq₀ (norm_nonneg x) (mul_nonneg (by norm_num) hb)).mp hsq

end FourierGaps
