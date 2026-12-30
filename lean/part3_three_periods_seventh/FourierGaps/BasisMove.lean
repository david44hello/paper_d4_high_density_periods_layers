-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FullBasis

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

def move4 (b : Basis4) (i j : Fin 4) (k : ℤ) : Basis4 :=
  Function.update b i (b i + (k : ℝ) • b j)

theorem move4_same (b : Basis4) {i j : Fin 4} (hij : i ≠ j) (k : ℤ) :
    Same4 b (move4 b i j k) := by
  constructor
  · have he : latticeMatrix (move4 b i j k) =
        (latticeMatrix b).updateCol i
          (fun l => latticeMatrix b l i + (k : ℝ) • latticeMatrix b l j) := by
      ext l m
      by_cases hm : m = i
      · subst m
        rw [Matrix.updateCol_self]
        simp [latticeMatrix, move4, PiLp.add_apply, PiLp.smul_apply]
      · rw [Matrix.updateCol_ne hm]
        simp [latticeMatrix, move4, hm]
    unfold vol4
    rw [he, Matrix.det_updateCol_add_smul_self (latticeMatrix b) hij (k : ℝ)]
  · have move4_subset (a : Basis4) (t : ℤ) :
        orbit4 (move4 a i j t) ⊆ orbit4 a := by
      rintro _ ⟨n, rfl⟩
      let u : Fin 4 → ℤ := fun l => if l = j then n i * t else 0
      refine ⟨n + u, ?_⟩
      have hadd : latticeShift a (n + u) = latticeShift a n + latticeShift a u := by
        simp only [latticeShift, Pi.add_apply, Int.cast_add, add_smul,
          Finset.sum_add_distrib]
      have hu : latticeShift a u = (n i : ℝ) • (t : ℝ) • a j := by
        simp [latticeShift, u, ite_smul, mul_smul]
      rw [hadd, hu]
      have hterm (l : Fin 4) : (n l : ℝ) • move4 a i j t l =
          (n l : ℝ) • a l +
            (if l = i then (n i : ℝ) • (t : ℝ) • a j else 0) := by
        by_cases hl : l = i <;> simp [move4, hl, smul_add]
      simp only [latticeShift, hterm, Finset.sum_add_distrib]
      simp
    apply Set.Subset.antisymm (move4_subset b k)
    have he : move4 (move4 b i j k) i j (-k) = b := by
      funext l
      by_cases hl : l = i <;> simp [move4, hl, hij.symm]
    have hs := move4_subset (move4 b i j k) (-k)
    rw [he] at hs
    exact hs

theorem perm4_same (b : Basis4) (e : Equiv.Perm (Fin 4)) :
    Same4 b (b ∘ e) := by
  constructor
  · have hsign : |((Equiv.Perm.sign e : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign e) with hs | hs <;> simp [hs]
    change |((latticeMatrix b).submatrix id e).det| = |(latticeMatrix b).det|
    rw [Matrix.det_permute' e (latticeMatrix b), abs_mul, hsign, one_mul]
  · have hshift (n : Fin 4 → ℤ) :
        latticeShift (b ∘ e) (n ∘ e) = latticeShift b n :=
      Equiv.sum_comp e (fun l : Fin 4 => (n l : ℝ) • b l)
    apply Set.Subset.antisymm
    · rintro _ ⟨n, rfl⟩
      refine ⟨n ∘ e.symm, ?_⟩
      simpa [Function.comp_def] using (hshift (n ∘ e.symm)).symm
    · rintro _ ⟨n, rfl⟩
      exact ⟨n ∘ e, hshift n⟩

theorem Same4.dual {b d : Basis4} (h : Same4 b d) :
    dual4 d = dual4 b := by
  have dual4_iff_orbit (a : Basis4) (ξ : E4) :
      ξ ∈ dual4 a ↔ ∀ x ∈ orbit4 a, ∃ m : ℤ, ⟪ξ, x⟫_ℝ = m := by
    constructor
    · intro hξ
      change ∀ i : Fin 4, ∃ m : ℤ, ⟪ξ, a i⟫_ℝ = m at hξ
      choose m hm using hξ
      rintro _ ⟨n, rfl⟩
      refine ⟨∑ i : Fin 4, n i * m i, ?_⟩
      simp only [latticeShift, inner_sum, real_inner_smul_right, hm,
        Int.cast_sum, Int.cast_mul]
    · intro hξ i
      apply hξ (a i)
      refine ⟨fun l => if l = i then 1 else 0, ?_⟩
      simp [latticeShift, ite_smul]
  ext ξ
  rw [dual4_iff_orbit d ξ, dual4_iff_orbit b ξ, h.2]

theorem Same4.indep {b d : Basis4} (h : Same4 b d)
    (hb : LinearIndependent ℝ b) : LinearIndependent ℝ d := by
  have hd : (latticeMatrix d).det ≠ 0 := by
    apply abs_pos.mp
    change 0 < vol4 d
    rw [h.1]
    exact abs_pos.mpr (latticeMatrix_det_ne_zero b hb)
  let T : E4 ≃L[ℝ] E4 := latticeMatrixEquiv (latticeMatrix d) hd.isUnit
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have hz : WithLp.toLp 2 a = (0 : E4) := by
    apply T.injective
    rw [map_zero]
    change (latticeMatrix d).toEuclideanLin (WithLp.toLp 2 a) = 0
    rw [latticeMatrix_apply d (WithLp.toLp 2 a)]
    exact ha
  exact congrArg (fun x : E4 => x i) hz

end FourierGaps
