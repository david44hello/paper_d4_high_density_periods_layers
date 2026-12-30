-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FormIdentities
public import FourierGaps.AdditiveField

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def matrixD (A : Fin 4 → Fin 4 → H) : ℝ :=
  12 * (∑ i, ∑ j, ‖A i j‖ ^ 2) - 24 * e₂ H A

private theorem affine_components_of_basis {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ H) (A : Fin 4 → Fin 4 → H) :
    ∃ B : Fin m → Mat4,
      matrixD A = ∑ k, affineCell (B k) ∧
      ∀ v : L, longSq (matrixField A) v =
        ∑ k, longSq (matrixField (fun i j => B k i j)) v := by
  let B : Fin m → Mat4 := fun k =>
    Matrix.of fun i j => ⟪b k, A i j⟫_ℝ
  have hinner (x y : H) :
      (∑ k, ⟪b k, x⟫_ℝ * ⟪b k, y⟫_ℝ) = ⟪x, y⟫_ℝ := by
    rw [← b.sum_inner_mul_inner x y]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_comm x (b k)]
  have hnorm (x : H) :
      (∑ k, ⟪b k, x⟫_ℝ ^ 2) = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [pow_two] using hinner x x
  refine ⟨B, ?_, ?_⟩
  · have hfrob :
        (∑ k, frobNorm (B k) ^ 2) = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
      simp only [frobNorm_sq_q3]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => hnorm (A i j)
    have hminor :
        (∑ k, e₂ ℝ (fun i j => B k i j)) = e₂ H A := by
      unfold e₂
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [B, Matrix.of_apply, Real.inner_apply,
        Finset.sum_sub_distrib, hinner]
    unfold matrixD affineCell
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hfrob, hminor]
  · intro v
    unfold longSq
    rw [← hnorm (longitudinal H v (matrixField A))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcoord :
        ⟪b k, longitudinal H v (matrixField A)⟫_ℝ =
          longitudinal ℝ v (matrixField (fun i j => B k i j)) := by
      simp only [longitudinal, LinearMap.coe_mk, AddHom.coe_mk,
        matrixField, inner_sum, inner_smul_right, inner_sub_right,
        B, Matrix.of_apply, smul_eq_mul]
    rw [hcoord, Real.norm_eq_abs, sq_abs]

theorem affine_components (A : Fin 4 → Fin 4 → H) :
    ∃ (m : ℕ) (B : Fin m → Mat4),
      matrixD A = ∑ k, affineCell (B k) ∧
      ∀ v : L, longSq (matrixField A) v =
        ∑ k, longSq (matrixField (fun i j => B k i j)) v := by
  let f : Fin 4 × Fin 4 → H := fun p => A p.1 p.2
  let K : Submodule ℝ H := Submodule.span ℝ (Set.range f)
  let : FiniteDimensional ℝ K :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let U : Fin 4 → Fin 4 → K := fun i j =>
    ⟨A i j, Submodule.subset_span
      (show A i j ∈ Set.range f from ⟨(i, j), rfl⟩)⟩
  let b := stdOrthonormalBasis ℝ K
  obtain ⟨B, hD, hlong⟩ := affine_components_of_basis b U
  refine ⟨Module.finrank ℝ K, B, ?_, ?_⟩
  · calc
      matrixD A = matrixD U := rfl
      _ = ∑ k, affineCell (B k) := hD
  · intro v
    have hentry (i j : Fin 4) : K.subtype (U i j) = A i j := rfl
    have hsub :
        K.subtype (longitudinal K v (matrixField U)) =
          longitudinal H v (matrixField A) := by
      simp only [longitudinal, LinearMap.coe_mk, AddHom.coe_mk,
        matrixField, map_sum, map_smul, map_sub, hentry]
    calc
      longSq (matrixField A) v = longSq (matrixField U) v :=
        congrArg (fun x : H => ‖x‖ ^ 2) hsub.symm
      _ = ∑ k, longSq (matrixField (fun i j => B k i j)) v :=
        hlong v

end FourierGaps
