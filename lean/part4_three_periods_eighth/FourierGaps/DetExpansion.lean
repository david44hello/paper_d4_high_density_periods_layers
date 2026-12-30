-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Defs
public import FourierGaps.Moment

@[expose] public section

noncomputable section

namespace FourierGaps

set_option autoImplicit false

open Filter
open scoped Topology Matrix InnerProductSpace

/-- The minor on rows 1, 2, 3 and columns i, j, k in that order. -/
private def lowerMinor (A : Matrix (Fin 4) (Fin 4) ℝ)
    (i j k : Fin 4) : ℝ :=
  A 1 i * A 2 j * A 3 k - A 1 i * A 2 k * A 3 j -
    A 1 j * A 2 i * A 3 k + A 1 j * A 2 k * A 3 i +
    A 1 k * A 2 i * A 3 j - A 1 k * A 2 j * A 3 i

/-- Expansion along row zero. -/
private theorem det_firstRow (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * lowerMinor A 1 2 3 -
      A 0 1 * lowerMinor A 0 2 3 +
      A 0 2 * lowerMinor A 0 1 3 -
      A 0 3 * lowerMinor A 0 1 2 := by
  rw [Matrix.det_succ_row_zero (n := 3) A, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change
    (-1 : ℝ) ^ 0 * A 0 0 * lowerMinor A 1 2 3 +
    (-1 : ℝ) ^ 1 * A 0 1 * lowerMinor A 0 2 3 +
    (-1 : ℝ) ^ 2 * A 0 2 * lowerMinor A 0 1 3 +
    (-1 : ℝ) ^ 3 * A 0 3 * lowerMinor A 0 1 2 = _
  ring

private def tailTrace (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  A 1 1 + A 2 2 + A 3 3

private def tailQuad (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (A 1 1 * A 2 2 - A 1 2 * A 2 1) +
  (A 1 1 * A 3 3 - A 1 3 * A 3 1) +
  (A 2 2 * A 3 3 - A 2 3 * A 3 2)

private def mixedQuad (A : Matrix (Fin 4) (Fin 4) ℝ)
    (i j k : Fin 4) : ℝ :=
  A i 0 * (A j j + A k k) - A i j * A j 0 - A i k * A k 0

private theorem trace_split (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.trace = A 0 0 + tailTrace A := by
  change (∑ i : Fin 4, A i i) = _
  rw [Fin.sum_univ_four]
  unfold tailTrace
  ring

/-- The six scalar principal two-row minors grouped according to
whether they contain row zero. -/
private theorem scalar_e₂_split (A : Matrix (Fin 4) (Fin 4) ℝ) :
    e₂ ℝ (fun i j => A i j) =
      tailQuad A + A 0 0 * tailTrace A -
      A 0 1 * A 1 0 - A 0 2 * A 2 0 - A 0 3 * A 3 0 := by
  simp only [e₂, Finset.sum_filter, Fin.sum_univ_four,
    Real.inner_apply, tailQuad, tailTrace]
  simp +decide
  ring

private theorem shifted_entry (A : Matrix (Fin 4) (Fin 4) ℝ)
    (t : ℝ) (i j : Fin 4) :
    (1 + t • A) i j = (if i = j then 1 else 0) + t * A i j := by
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

/-- Exact cubic expansions of the four minors appearing in the
first-row expansion of the shifted determinant. -/
private theorem shifted_minor₀ (A : Matrix (Fin 4) (Fin 4) ℝ)
    (t : ℝ) :
    lowerMinor (1 + t • A) 1 2 3 =
      1 + t * tailTrace A + t ^ 2 * tailQuad A +
      t ^ 3 * lowerMinor A 1 2 3 := by
  simp only [lowerMinor, shifted_entry, tailTrace, tailQuad]
  simp +decide
  ring

private theorem shifted_minor₁ (A : Matrix (Fin 4) (Fin 4) ℝ)
    (t : ℝ) :
    lowerMinor (1 + t • A) 0 2 3 =
      t * A 1 0 + t ^ 2 * mixedQuad A 1 2 3 +
      t ^ 3 * lowerMinor A 0 2 3 := by
  simp only [lowerMinor, shifted_entry, mixedQuad]
  simp +decide
  ring

private theorem shifted_minor₂ (A : Matrix (Fin 4) (Fin 4) ℝ)
    (t : ℝ) :
    lowerMinor (1 + t • A) 0 1 3 =
      -(t * A 2 0) - t ^ 2 * mixedQuad A 2 1 3 +
      t ^ 3 * lowerMinor A 0 1 3 := by
  simp only [lowerMinor, shifted_entry, mixedQuad]
  simp +decide
  ring

private theorem shifted_minor₃ (A : Matrix (Fin 4) (Fin 4) ℝ)
    (t : ℝ) :
    lowerMinor (1 + t • A) 0 1 2 =
      t * A 3 0 + t ^ 2 * mixedQuad A 3 1 2 +
      t ^ 3 * lowerMinor A 0 1 2 := by
  simp only [lowerMinor, shifted_entry, mixedQuad]
  simp +decide
  ring

/-- The cubic coefficient collected from the first-row expansion. -/
private def detCubic (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  lowerMinor A 1 2 3 + A 0 0 * tailQuad A -
    A 0 1 * mixedQuad A 1 2 3 -
    A 0 2 * mixedQuad A 2 1 3 -
    A 0 3 * mixedQuad A 3 1 2

/-- Exact factorization of the remainder after the linear term. -/
private theorem det_remainder (A : Matrix (Fin 4) (Fin 4) ℝ)
    (t : ℝ) :
    (1 + t • A).det - 1 - t * A.trace =
      (e₂ ℝ (fun i j => A i j) + t * (detCubic A + t * A.det)) *
        t ^ 2 := by
  rw [det_firstRow (1 + t • A),
    shifted_minor₀ A t, shifted_minor₁ A t,
    shifted_minor₂ A t, shifted_minor₃ A t,
    det_firstRow A, trace_split A, scalar_e₂_split A]
  simp only [shifted_entry, detCubic]
  simp +decide
  ring

/-- The second-order coefficient of the determinant at the identity
is the sum of the six principal two-row minors. -/
theorem det_quadratic (A : Matrix (Fin 4) (Fin 4) ℝ) :
    Tendsto (fun t : ℝ => ((1 + t • A).det - 1 - t * A.trace) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (e₂ ℝ (fun i j => A i j))) := by
  let p : ℝ → ℝ := fun t =>
    e₂ ℝ (fun i j => A i j) + t * (detCubic A + t * A.det)
  have hp : Continuous p := by
    unfold p
    fun_prop
  have hlim : Tendsto p (𝓝[≠] 0) (𝓝 (p 0)) :=
    (hp.tendsto 0).mono_left nhdsWithin_le_nhds
  have hp0 : p 0 = e₂ ℝ (fun i j => A i j) := by
    simp only [p, zero_mul, add_zero]
  rw [hp0] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  symm
  apply (div_eq_iff (pow_ne_zero 2 ht)).2
  exact det_remainder A t

end FourierGaps
