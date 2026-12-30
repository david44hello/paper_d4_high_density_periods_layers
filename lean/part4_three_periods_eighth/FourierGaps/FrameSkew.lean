-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.Patch

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace

theorem near_skew (Q : E4 ≃ₗᵢ[ℝ] E4) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ v : L, ‖Q v.val - v.val‖ ≤ d * ‖v.val‖) :
    ∃ B : E4 →ₗ[ℝ] E4, (∀ u v : E4, ⟪B u,v⟫_ℝ + ⟪u,B v⟫_ℝ = 0) ∧
      (∀ z : E4, ‖Q z - z‖ ≤ 4 * d * ‖z‖) ∧
      ∀ z : E4, ‖Q z - z - B z‖ ≤ 8 * d ^ 2 * ‖z‖ := by
  have hbasis (i : Fin 4) : ‖Q (gridBasis i) - gridBasis i‖ ≤ d := by
    have he : (plusEnd i - minusEnd i).val = (2 : ℝ) • gridBasis i := by
      change (plusEnd i).val - (minusEnd i).val = _
      rw [plusEnd_val, minusEnd_val, two_smul]
      abel
    have hi := h (plusEnd i - minusEnd i)
    rw [he, map_smul, ← smul_sub, norm_smul, norm_smul, endpoint_length,
      mul_one, mul_comm d] at hi
    exact le_of_mul_le_mul_left hi
      (norm_pos_iff.mpr (two_ne_zero : (2 : ℝ) ≠ 0))
  have hQ (z : E4) : ‖Q z - z‖ ≤ 4 * d * ‖z‖ := by
    have hexp : Q z - z =
        ∑ i : Fin 4, z i • (Q (gridBasis i) - gridBasis i) := by
      conv_lhs => rw [← gridBasis_sum z, map_sum]
      simp only [map_smul, smul_sub, Finset.sum_sub_distrib]
    rw [hexp]
    calc
      _ ≤ ∑ i : Fin 4, ‖z i • (Q (gridBasis i) - gridBasis i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i : Fin 4, ‖z‖ * d := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le z i) (hbasis i)
          (norm_nonneg _) (norm_nonneg z)
      _ = 4 * d * ‖z‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  let B : E4 →ₗ[ℝ] E4 :=
    (1 / 2 : ℝ) • (Q.toLinearEquiv.toLinearMap - Q.symm.toLinearEquiv.toLinearMap)
  have hB (x : E4) : B x = (1 / 2 : ℝ) • (Q x - Q.symm x) := rfl
  refine ⟨B, ?_, hQ, ?_⟩
  · intro u v
    have h₁ := Q.inner_map_map u (Q.symm v)
    have h₂ := Q.inner_map_map (Q.symm u) v
    rw [Q.apply_symm_apply] at h₁ h₂
    rw [hB u, hB v, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, inner_sub_right, h₁, h₂]
    ring
  · intro z
    have hinv : ‖z - Q.symm z‖ ≤ 4 * d * ‖z‖ := by
      have hz := hQ (Q.symm z)
      rw [Q.apply_symm_apply, Q.symm.norm_map] at hz
      exact hz
    have he : Q z - z - B z =
        (1 / 2 : ℝ) • (Q (z - Q.symm z) - (z - Q.symm z)) := by
      rw [hB z, map_sub, Q.apply_symm_apply]
      ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hhalf : 0 ≤ (1 / 2 : ℝ) := by positivity
    rw [he, norm_smul, Real.norm_of_nonneg hhalf]
    calc
      _ ≤ (1 / 2 : ℝ) * (4 * d * (4 * d * ‖z‖)) :=
        mul_le_mul_of_nonneg_left
          ((hQ (z - Q.symm z)).trans
            (mul_le_mul_of_nonneg_left hinv (by positivity))) hhalf
      _ = 8 * d ^ 2 * ‖z‖ := by ring

end FourierGaps
