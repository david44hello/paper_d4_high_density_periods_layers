-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FullBasis

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Matrix

theorem dualBasis4_inner (b : Basis4) (hb : LinearIndependent ℝ b)
    (i j : Fin 4) :
    ⟪dualBasis4 b hb i, b j⟫_ℝ = if i = j then 1 else 0 := by
  rw [← latticeTransposeEquiv_apply b hb, dualBasis4,
    (latticeTransposeEquiv b hb).apply_symm_apply]
  change (1 : Matrix (Fin 4) (Fin 4) ℝ) j i = _
  simp only [Matrix.one_apply, eq_comm]

theorem inner_dualBasis4 (b : Basis4) (hb : LinearIndependent ℝ b)
    (i j : Fin 4) :
    ⟪b i, dualBasis4 b hb j⟫_ℝ = if i = j then 1 else 0 := by
  rw [real_inner_comm, dualBasis4_inner b hb]
  simp only [eq_comm]

theorem latticeMatrix_transpose_mul_dualBasis4 (b : Basis4)
    (hb : LinearIndependent ℝ b) :
    (latticeMatrix b)ᵀ * latticeMatrix (dualBasis4 b hb) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← inner_dualBasis4 b hb i j,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [latticeMatrix, dotProduct, mul_comm]

theorem det_latticeMatrix_dualBasis4 (b : Basis4)
    (hb : LinearIndependent ℝ b) :
    (latticeMatrix (dualBasis4 b hb)).det = (latticeMatrix b).det⁻¹ := by
  have h := congrArg Matrix.det (latticeMatrix_transpose_mul_dualBasis4 b hb)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [← one_div, eq_div_iff (latticeMatrix_det_ne_zero b hb), mul_comm]
  exact h

theorem vol4_dualBasis4 (b : Basis4) (hb : LinearIndependent ℝ b) :
    vol4 (dualBasis4 b hb) = (vol4 b)⁻¹ := by
  unfold vol4
  rw [det_latticeMatrix_dualBasis4 b hb, abs_inv]

theorem sum_inner_of_pairing4 (d b : Basis4)
    (h : ∀ i j : Fin 4, ⟪d i, b j⟫_ℝ = if i = j then 1 else 0)
    (a : Fin 4 → ℝ) (j : Fin 4) :
    ⟪∑ i : Fin 4, a i • d i, b j⟫_ℝ = a j := by
  simp [sum_inner, real_inner_smul_left, h, mul_ite]

theorem linearIndependent_of_pairing4 (d b : Basis4)
    (h : ∀ i j : Fin 4, ⟪d i, b j⟫_ℝ = if i = j then 1 else 0) :
    LinearIndependent ℝ d := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  simpa only [ha, inner_zero_left] using
    (sum_inner_of_pairing4 d b h a j).symm

theorem latticeShift_inner_of_pairing4 (d b : Basis4)
    (h : ∀ i j : Fin 4, ⟪d i, b j⟫_ℝ = if i = j then 1 else 0)
    (m : Fin 4 → ℤ) (j : Fin 4) :
    ⟪latticeShift d m, b j⟫_ℝ = (m j : ℝ) :=
  sum_inner_of_pairing4 d b h (fun i => (m i : ℝ)) j

theorem orbit4_eq_dual4_of_pairing (d b : Basis4)
    (hb : LinearIndependent ℝ b)
    (h : ∀ i j : Fin 4, ⟪d i, b j⟫_ℝ = if i = j then 1 else 0) :
    orbit4 d = dual4 b := by
  apply Set.ext
  intro ξ
  change (∃ m : Fin 4 → ℤ, latticeShift d m = ξ) ↔
    ∀ i : Fin 4, ∃ z : ℤ, ⟪ξ, b i⟫_ℝ = (z : ℝ)
  constructor
  · rintro ⟨m, rfl⟩ i
    exact ⟨m i, latticeShift_inner_of_pairing4 d b h m i⟩
  · intro hξ
    let m : Fin 4 → ℤ := fun i => (hξ i).choose
    refine ⟨m, ?_⟩
    apply (latticeTransposeEquiv b hb).injective
    ext i
    rw [latticeTransposeEquiv_apply b hb (latticeShift d m) i,
      latticeTransposeEquiv_apply b hb ξ i,
      latticeShift_inner_of_pairing4 d b h m i]
    exact (hξ i).choose_spec.symm

theorem dual_basis4 (b : Basis4) (hb : LinearIndependent ℝ b) :
    LinearIndependent ℝ (dualBasis4 b hb) ∧ vol4 (dualBasis4 b hb) = (vol4 b)⁻¹ ∧
    orbit4 (dualBasis4 b hb) = dual4 b ∧ dual4 (dualBasis4 b hb) = orbit4 b := by
  have hd : LinearIndependent ℝ (dualBasis4 b hb) :=
    linearIndependent_of_pairing4 (dualBasis4 b hb) b (dualBasis4_inner b hb)
  exact ⟨hd, vol4_dualBasis4 b hb,
    orbit4_eq_dual4_of_pairing (dualBasis4 b hb) b hb (dualBasis4_inner b hb),
    (orbit4_eq_dual4_of_pairing b (dualBasis4 b hb) hd (inner_dualBasis4 b hb)).symm⟩

end FourierGaps
