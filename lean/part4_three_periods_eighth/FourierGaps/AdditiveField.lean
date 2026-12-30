-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.StrainForm

@[expose] public section
noncomputable section
namespace FourierGaps

open D4GaussianOptimality
open scoped InnerProductSpace Classical

set_option autoImplicit false

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def matrixField (A : Fin 4 → Fin 4 → H) : Field4 L H :=
  fun v i => ∑ j, v.val j • A i j

/-- The doubled coordinate vector `2eⱼ` belongs to the checkerboard. -/
private def doubleAxis (j : Fin 4) : L :=
  ⟨intVec (fun k => if j = k then 2 else 0), by
    refine ⟨fun k => if j = k then 2 else 0, fun _ => rfl, ⟨1, ?_⟩⟩
    norm_num [Finset.sum_ite_eq]⟩

/-- Twice a lattice vector is an integer combination of the doubled axes. -/
private theorem double_decomposition (v : L) (z : Fin 4 → ℤ)
    (hz : ∀ j, v.val j = (z j : ℝ)) :
    (2 : ℤ) • v = ∑ j, z j • doubleAxis j := by
  apply Subtype.ext
  ext k
  let p : L →+ ℝ :=
    { toFun := fun x => x.val k
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hp (j : Fin 4) :
      p (doubleAxis j) = if j = k then (2 : ℝ) else 0 := by
    change (↑(if j = k then (2 : ℤ) else 0) : ℝ) = _
    by_cases hj : j = k <;> simp [hj]
  have hv : p v = (z k : ℝ) := hz k
  change p ((2 : ℤ) • v) = p (∑ j, z j • doubleAxis j)
  simp only [map_sum, map_zsmul, hp, hv, zsmul_eq_mul, mul_ite, mul_zero]
  simp [mul_comm]

private def fieldComponentHom (U : Field4 L H)
    (hU : ∀ x y, U (x + y) = U x + U y) (i : Fin 4) : L →+ H where
  toFun v := U v i
  map_zero' := by
    have h : U 0 + U 0 = U 0 + 0 := by
      rw [← hU 0 0, zero_add, add_zero]
    exact congrFun (add_left_cancel h) i
  map_add' x y := congrFun (hU x y) i

theorem additive_matrix (U : Field4 L H) (hU : ∀ x y, U (x + y) = U x + U y) :
    ∃ A : Fin 4 → Fin 4 → H, U = matrixField A := by
  refine ⟨fun i j => (2 : ℝ)⁻¹ • U (doubleAxis j) i, ?_⟩
  funext v i
  obtain ⟨z, hz, _⟩ := (show v.val ∈ D4 from v.property)
  let f : L →+ H := fieldComponentHom U hU i
  have h : (2 : ℝ) • f v = ∑ j, (z j : ℝ) • f (doubleAxis j) := by
    have he := congrArg f (double_decomposition v z hz)
    simp only [map_sum, map_zsmul] at he
    simpa only [Int.cast_smul_eq_zsmul, two_smul] using he
  change f v = ∑ j, v.val j • ((2 : ℝ)⁻¹ • f (doubleAxis j))
  calc
    f v = (2 : ℝ)⁻¹ • ((2 : ℝ) • f v) :=
      (inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0) (f v)).symm
    _ = ∑ j, v.val j • ((2 : ℝ)⁻¹ • f (doubleAxis j)) := by
      rw [h, Finset.smul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [hz j]
      exact smul_comm (2 : ℝ)⁻¹ (z j : ℝ) (f (doubleAxis j))

theorem matrixField_additive (A : Fin 4 → Fin 4 → H) (x y : L) :
    matrixField A (x + y) = matrixField A x + matrixField A y := by
  funext i
  change (∑ j, (x.val + y.val) j • A i j) =
    (∑ j, x.val j • A i j) + ∑ j, y.val j • A i j
  simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]

theorem scalar_matrixField (A : Mat4) :
    matrixField (fun i j => A i j) = fun v : L => fun i => (A.toEuclideanLin v.val) i := by
  funext v i
  simp only [matrixField, toEuclideanLin_apply_coord, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm (v.val j) (A i j)

theorem additive_reflected_zero (U : Field4 L H) (hU : ∀ x y, U (x + y) = U x + U y)
    (v : L) : reflected U v = 0 := by
  have hstep (x y : L) (i : Fin 4) : mixedStep H x y i U = 0 := by
    let f : L →+ H := fieldComponentHom U hU i
    change f (x + y) - f x - (f y - f 0) = 0
    rw [map_add, map_zero, add_sub_cancel_left, sub_zero, sub_self]
  have hd (x y : L) : doubleSq U x y = 0 := by
    simp [doubleSq, hstep]
  unfold reflected reflectionSum
  simp only [hd, mul_zero]
  induction expansion v with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ih, zero_add]

end FourierGaps
