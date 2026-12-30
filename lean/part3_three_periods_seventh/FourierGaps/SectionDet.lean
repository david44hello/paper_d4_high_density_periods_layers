-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FullBasis

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Matrix

theorem section_det {b : Basis4} {ξ : E4} (hb : LinearIndependent ℝ b) (h : Section4 b ξ) :
    LinearIndependent ℝ (fullTail b) ∧
    covol (fullTail b) * |⟪ξ,b 0⟫_ℝ| = vol4 b * ‖ξ‖ := by
  have ht : LinearIndependent ℝ (fullTail b) :=
    hb.comp (fun i : Fin 3 => i.succ) (by
      intro i j hij
      simpa using hij)
  refine ⟨ht, ?_⟩
  let g : ℝ := (Matrix.gram ℝ (fullTail b)).det
  have hg : 0 < g := LayerFrame.det_pos ht
  let c : Basis4 := Function.update b 0 ξ
  have hc0 : c 0 = ξ := by simp [c]
  have hc (i : Fin 3) : c i.succ = fullTail b i := by
    simp [c, fullTail]
  have hskip : (0 : Fin 4).succAbove = (Fin.succ : Fin 3 → Fin 4) := by
    funext i
    simp [Fin.succAbove]
  have hdet (d : Basis4) (hd : ∀ i : Fin 3, d i.succ = fullTail b i) :
      (latticeMatrix c).det * (latticeMatrix d).det = ⟪ξ, d 0⟫_ℝ * g := by
    let A := (latticeMatrix c)ᵀ * latticeMatrix d
    have ha (i j : Fin 4) : A i j = ⟪c i, d j⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [A, Matrix.mul_apply, latticeMatrix, dotProduct, mul_comm]
    have ha0 : A 0 0 = ⟪ξ, d 0⟫_ℝ := by
      rw [ha, hc0]
    have haz (j : Fin 3) : A 0 j.succ = 0 := by
      rw [ha, hc0, hd, h.1 j]
    have hminor : A.submatrix Fin.succ Fin.succ =
        Matrix.gram ℝ (fullTail b) := by
      ext i j
      rw [Matrix.submatrix_apply, ha, hc, hd, Matrix.gram_apply]
    calc
      (latticeMatrix c).det * (latticeMatrix d).det = A.det := by
        simp only [A, Matrix.det_mul, Matrix.det_transpose]
      _ = ⟪ξ, d 0⟫_ℝ * g := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        simp [hskip, hminor, ha0, haz, g]
  have hmix := hdet b (fun i => rfl)
  have hself := hdet c hc
  rw [hc0, real_inner_self_eq_norm_sq] at hself
  have hsq : g * ⟪ξ, b 0⟫_ℝ ^ 2 = (latticeMatrix b).det ^ 2 * ‖ξ‖ ^ 2 := by
    apply mul_right_cancel₀ hg.ne'
    calc
      g * ⟪ξ, b 0⟫_ℝ ^ 2 * g = (⟪ξ, b 0⟫_ℝ * g) ^ 2 := by ring
      _ = (latticeMatrix b).det ^ 2 * ‖ξ‖ ^ 2 * g := by
        rw [← hmix, mul_pow, sq (latticeMatrix c).det, hself]
        ring
  change Real.sqrt g * |⟪ξ, b 0⟫_ℝ| = |(latticeMatrix b).det| * ‖ξ‖
  calc
    Real.sqrt g * |⟪ξ, b 0⟫_ℝ| = Real.sqrt (g * ⟪ξ, b 0⟫_ℝ ^ 2) := by
      rw [Real.sqrt_mul hg.le, Real.sqrt_sq_eq_abs]
    _ = |(latticeMatrix b).det| * ‖ξ‖ := by
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
        Real.sqrt_sq (norm_nonneg ξ)]

end FourierGaps
