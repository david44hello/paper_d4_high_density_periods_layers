-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FullBasis
public import D4GaussianOptimality.Witnesses

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Matrix

def sectionDual (u : Frame) (i : Fin 3) : E4 :=
  (2 : ℝ) • u i - (1/2 : ℝ) • ∑ j, u j

theorem sectionDual_dot {u : Frame} (hu : Triangular u) (i j : Fin 3) :
    ⟪sectionDual u i, u j⟫_ℝ = if i = j then 1 else 0 := by
  have hdot (k : Fin 3) :
      ⟪u k, u j⟫_ℝ = 1/2 + (if k = j then 1/2 else 0) := by
    by_cases hkj : k = j
    · subst k
      rw [real_inner_self_eq_norm_sq, hu.1 j, ite_eq_left rfl]
      norm_num
    · rw [hu.2 k j hkj, ite_eq_right hkj, add_zero]
  have hsum : ⟪(∑ k, u k), u j⟫_ℝ = 2 := by
    simp only [sum_inner, hdot, Finset.sum_add_distrib]
    norm_num [Finset.sum_const, nsmul_eq_mul]
  rw [sectionDual, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, hsum, hdot i]
  by_cases hij : i = j <;> norm_num [hij]

theorem sectionDual_pair {u : Frame} (hu : Triangular u) (i j : Fin 3) :
    ⟪sectionDual u i, sectionDual u j⟫_ℝ = if i = j then 3/2 else -1/2 := by
  have hsum : ⟪sectionDual u i, (∑ k, u k)⟫_ℝ = 1 := by
    simp [inner_sum, sectionDual_dot hu]
  change ⟪sectionDual u i, (2 : ℝ) • u j - (1/2 : ℝ) • (∑ k, u k)⟫_ℝ = _
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    sectionDual_dot hu i j, hsum]
  by_cases hij : i = j <;> norm_num [hij]

theorem sectionDual_orth {u : Frame} {y : E4}
    (hy : ∀ i, ⟪y, u i⟫_ℝ = 0) (i : Fin 3) :
    ⟪y, sectionDual u i⟫_ℝ = 0 := by
  simp [sectionDual, inner_sub_right, real_inner_smul_right, inner_sum, hy]

theorem dual_gram_isometry {q : Frame} {y : E4} (hy : ‖y‖^2 = 2)
    (hq : ∀ i j, ⟪q i, q j⟫_ℝ = if i = j then 2 else 0)
    (h : ∀ i, ⟪y, q i⟫_ℝ = 1) :
    ∃ U : E4 ≃ₗᵢ[ℝ] E4, U (d4BasisVec 0) = q 0 ∧ U (d4BasisVec 1) = -q 1 ∧
      U (d4BasisVec 2) = y ∧ U (d4BasisVec 3) = q 2 := by
  let v : Basis4 := ![q 0, -q 1, y, q 2]
  have hqq (i : Fin 3) : ‖q i‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, hq, ite_eq_left rfl]
  have hqy (i : Fin 3) : ⟪q i, y⟫_ℝ = 1 := by
    rw [real_inner_comm, h i]
  have hgram (i j : Fin 4) :
      ⟪v i, v j⟫_ℝ = ⟪d4BasisVec i, d4BasisVec j⟫_ℝ := by
    conv_rhs =>
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      norm_num [v, d4BasisVec, inner_neg_left, inner_neg_right, hq, h, hqy, hqq, hy]
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ E4 := by
    simp [finrank_euclideanSpace]
  let B : Module.Basis (Fin 4) ℝ E4 :=
    basisOfLinearIndependentOfCardEqFinrank linearIndependent_d4BasisVec hcard
  let L : E4 →ₗ[ℝ] E4 := B.constr ℝ v
  have hB (i : Fin 4) : B i = d4BasisVec i := by
    simp [B]
  have hL (i : Fin 4) : L (d4BasisVec i) = v i := by
    rw [← hB i]
    exact B.constr_basis ℝ v i
  have hinner (x z : E4) : ⟪L x, L z⟫_ℝ = ⟪x, z⟫_ℝ := by
    rw [← B.sum_repr x, ← B.sum_repr z]
    simp only [hB, map_sum, map_smul, hL, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, hgram]
  have hnorm (x : E4) : ‖L x‖ = ‖x‖ := by
    have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner x x]
    nlinarith only [hsq, norm_nonneg (L x), norm_nonneg x]
  let li : E4 →ₗᵢ[ℝ] E4 := ⟨L, hnorm⟩
  let U : E4 ≃ₗᵢ[ℝ] E4 := li.toLinearIsometryEquiv rfl
  exact ⟨U, hL 0, hL 1, hL 2, hL 3⟩

end FourierGaps
