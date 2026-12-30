-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.AffineComponents
public import FourierGaps.LongControl
public import FourierGaps.ObservableCell
public import FourierGaps.CrossGeometry

/-!
# Evaluation on additive fields
Version 1.00. Reduce to the finite span of the sixteen matrix entries. The pressure
correction retains precisely the quadratic determinant term for the affine bound.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem matrix_cell (A : Fin 4 → Fin 4 → H) :
    observeD plusEnd minusEnd (matrixField A) = matrixD A := by
  let p := matrixField A ∘ plusEnd
  let q := matrixField A ∘ minusEnd
  have hg : cellG p q = A := by
    funext i j
    change (1 / 2 : ℝ) • ((∑ k, (plusEnd j).val k • A i k) -
      (∑ k, (minusEnd j).val k • A i k)) = A i j
    rw [← Finset.sum_sub_distrib]
    simp only [← sub_smul, end_diff, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, smul_smul]
    norm_num
  have hm (j k i : Fin 4) : cellM p q j i = cellM p q k i := by
    have hx := congrArg (matrixField A) (opposite_ends j k)
    rw [matrixField_additive, matrixField_additive] at hx
    exact congrArg (fun f : Fin 4 → H => (1 / 2 : ℝ) • f i) hx
  change cellD p q = matrixD A
  rw [cellD, cell_edges_eq, hg, matrixD]
  have he (j k i : Fin 4) : cellM p q j i - cellM p q k i = 0 :=
    sub_eq_zero.mpr (hm j k i)
  simp only [he, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
    mul_zero, add_zero]
  rw [Finset.sum_comm]

theorem scalar_evaluation :
    ∃ c : ℝ, 0 < c ∧ ∀ T ≥ T₀, ∀ A : Mat4,
      let V := matrixField (fun i j => A i j)
      Summable (strainTerm T V) ∧
        c * longRoots V ≤ strainForm T V (affineCell A) := by
  obtain ⟨c, hc, h⟩ := affine_coercivity
  refine ⟨c / 96, by positivity, ?_⟩
  intro T ht A
  let V := matrixField (fun i j => A i j)
  have he (v : L) : displacement V 0 v = (A.toEuclideanLin v.val).ofLp := by
    funext i
    simp [displacement, V, scalar_matrixField]
  obtain ⟨hs, hq⟩ := affine_strainForm ht A V he
    (additive_reflected_zero _ (matrixField_additive _))
  refine ⟨hs, ?_⟩
  change c / 96 * longRoots V ≤ strainForm T V (affineCell A)
  rw [hq]
  apply le_trans _ (h T ht A).2
  unfold V
  rw [scalar_matrixField]
  linarith only [mul_le_mul_of_nonneg_left (scalar_longRoots_le A) hc.le]

theorem additive_evaluation :
    ∃ c : ℝ, 0 < c ∧ ∀ T ≥ T₀, ∀ {H : Type} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] (U : Field4 L H),
      (∀ x y, U (x + y) = U x + U y) →
      Summable (strainTerm T U) ∧
      c * longRoots U ≤ strainForm T U (observeD plusEnd minusEnd U) := by
  obtain ⟨c, hc, h⟩ := scalar_evaluation
  refine ⟨c, hc, ?_⟩
  intro T ht H _ _ U hu
  obtain ⟨A, rfl⟩ := additive_matrix U hu
  obtain ⟨m, B, he, hb⟩ := affine_components A
  let W (k : Fin m) := matrixField (fun i j => B k i j)
  have hs (k : Fin m) : Summable (strainTerm T (W k)) := (h T ht (B k)).1
  have hw (k : Fin m) := additive_reflected_zero (W k) (matrixField_additive _)
  have hm (v : L) : strainTerm T (matrixField A) v = ∑ k, strainTerm T (W k) v := by
    have hv := additive_reflected_zero _ hu v
    simp only [strainTerm, hv, hw, mul_zero, neg_zero, zero_add, hb, Finset.mul_sum, W]
  have hf : Summable (strainTerm T (matrixField A)) :=
    (summable_sum (s := Finset.univ) (f := fun k => strainTerm T (W k))
      (fun k _ => hs k)).congr fun v => (hm v).symm
  refine ⟨hf, ?_⟩
  have hl : longRoots (matrixField A) = ∑ k, longRoots (W k) := by
    simp only [longRoots, hb, W]
    rw [Finset.sum_comm]
  rw [hl, Finset.mul_sum, matrix_cell, he, strainForm, tsum_congr hm,
    Summable.tsum_finsetSum (f := fun k => strainTerm T (W k)) (s := Finset.univ)
      (fun k _ => hs k), Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun k _ => (h T ht (B k)).2

end FourierGaps
