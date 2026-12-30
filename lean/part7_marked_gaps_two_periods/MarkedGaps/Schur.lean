-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic

/-!
# Weighted Schur trace bounds

Version 1.00. Use the Schur product of two positive semidefinite
complements to control a weighted sum of their diagonal entries.
-/
@[expose] public section
noncomputable section

namespace MarkedGaps.Schur

open scoped ComplexConjugate ComplexOrder Matrix

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}

/-- Expand the quadratic form with the two coefficients adjacent. -/
theorem quadratic_form_eq_sum (A : Matrix ι ι ℂ) (c : ι → ℂ) :
    star c ⬝ᵥ (A *ᵥ c) =
      ∑ i, ∑ j, conj (c i) * c j * A i j := by
  change (∑ i, conj (c i) * ∑ j, A i j * c j) = _
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Positivity of the entrywise product with the conjugate of a second matrix. -/
theorem schur_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef) (c : ι → ℂ) :
    0 ≤ (∑ i, ∑ j, conj (c i) * c j * A i j * conj (B i j)).re := by
  have h := (hA.hadamard hB.transpose).dotProduct_mulVec_nonneg c
  rw [quadratic_form_eq_sum] at h
  have hb (i j : ι) : Bᵀ i j = conj (B i j) := (hB.isHermitian.apply j i).symm
  simpa only [Matrix.hadamard_apply, hb, ← mul_assoc] using
    (Complex.nonneg_iff.mp h).1

variable [DecidableEq ι]

/-- The upper bound on the real quadratic form of a Hermitian matrix
implies positivity of the complementary matrix at that scale. -/
theorem complement_posSemidef {u : ℝ} (hA : A.IsHermitian)
    (h : ∀ c : ι → ℂ, (∑ i, ∑ j, conj (c i) * c j * A i j).re ≤ u * ∑ i, ‖c i‖ ^ 2) :
    ((u : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec_of_complex]
  intro c
  have hn : star c ⬝ᵥ c = (↑(∑ i, ‖c i‖ ^ 2) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      Complex.ofReal_sum, Complex.ofReal_pow]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hn, ← Complex.ofReal_mul, Complex.nonneg_iff,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Matrix.isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp hA c, sub_zero,
    sub_nonneg, quadratic_form_eq_sum]
  exact ⟨h c, rfl⟩

/-- At unit scale the complementary matrix is `1 - A`. -/
theorem one_sub_posSemidef_of_sum_le (hA : A.IsHermitian)
    (h : ∀ c : ι → ℂ, (∑ i, ∑ j, conj (c i) * c j * A i j).re ≤ ∑ i, ‖c i‖ ^ 2) :
    (1 - A).PosSemidef := by
  simpa using complement_posSemidef (u := 1) hA (by simpa using h)

/-- The weighted trace lower bound at a common scale. Only the two
complements are required to be positive semidefinite. -/
theorem scaled_schur_trace_lower_bound {u : ℝ}
    (hA : ((u : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef)
    (hB : ((u : ℂ) • (1 : Matrix ι ι ℂ) - B).PosSemidef) (c : ι → ℂ) :
    (∑ i, (((A i i).re + (B i i).re - u) * u) * ‖c i‖ ^ 2) ≤
      (∑ i, ∑ j, conj (c i) * c j * A i j * conj (B i j)).re := by
  have hentry (i j : ι) :
      conj (c i) * c j * ((u : ℂ) • (1 : Matrix ι ι ℂ) - A) i j *
        conj (((u : ℂ) • (1 : Matrix ι ι ℂ) - B) i j) =
      conj (c i) * c j * A i j * conj (B i j) -
        (if i = j then
          (A j j + conj (B j j) - u) * u * (↑(‖c j‖ ^ 2) : ℂ)
        else 0) := by
    by_cases hij : i = j
    · subst j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, ite_true, map_sub, Complex.conj_ofReal, Complex.ofReal_pow,
        ← Complex.conj_mul']
      ring
    · simp [Matrix.one_apply_ne hij, hij]
  have h := schur_nonneg hA hB c
  simp only [hentry, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Complex.sub_re] at h
  refine le_of_eq_of_le ?_ (sub_nonneg.mp h)
  simp only [Complex.re_sum, Complex.mul_re, Complex.sub_re, Complex.add_re,
    Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- The unit-scale version of the weighted trace inequality. -/
theorem schur_trace_lower_bound (hA : (1 - A).PosSemidef) (hB : (1 - B).PosSemidef)
    (c : ι → ℂ) :
    (∑ i, ‖c i‖ ^ 2 * ((A i i).re + (B i i).re - 1)) ≤
      (∑ i, ∑ j, conj (c i) * c j * A i j * conj (B i j)).re := by
  have h := scaled_schur_trace_lower_bound (u := 1) (A := A) (B := B)
    (by simpa using hA) (by simpa using hB) c
  simpa only [mul_one, mul_comm (‖c _‖ ^ 2)] using h

end MarkedGaps.Schur
