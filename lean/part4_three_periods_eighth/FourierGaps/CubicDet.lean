-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.Moment
import all FourierGaps.DetExpansion

@[expose] public section

noncomputable section

namespace FourierGaps

set_option autoImplicit false

open scoped Matrix InnerProductSpace

set_option maxHeartbeats 800000 in
/-- The remainder after the quadratic term in the determinant
expansion is uniformly bounded by a constant times the cube
of the entrywise bound. -/
theorem det_cubic_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (d : ℝ), 0 ≤ d → d ≤ 1 →
    (∀ i j, |A i j| ≤ d) →
    |(1 + A).det - 1 - A.trace - e₂ ℝ (fun i j => A i j)| ≤ C * d ^ 3 := by
  let K : Set (Fin 4 → Fin 4 → ℝ) :=
    Set.univ.pi fun _ : Fin 4 =>
      Set.univ.pi fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1
  have hK : IsCompact K := by
    unfold K
    exact isCompact_univ_pi fun _ =>
      isCompact_univ_pi fun _ => isCompact_Icc
  have hI : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  let f : (Fin 4 → Fin 4 → ℝ) × ℝ → ℝ :=
    fun p => detCubic (Matrix.of p.1) + p.2 * (Matrix.of p.1).det
  have hf : Continuous f := by
    unfold f
    apply Continuous.add
    · simp only [detCubic, lowerMinor, tailQuad, mixedQuad, Matrix.of_apply]
      fun_prop
    · apply Continuous.mul continuous_snd
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      simp only [Matrix.of_apply]
      fun_prop
  obtain ⟨B, hB⟩ := (hK.prod hI).exists_bound_of_continuousOn
    (f := f) hf.continuousOn
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left 1 B), ?_⟩
  intro A d hd hd1 hA
  let m : Fin 4 → Fin 4 → ℝ := fun i j => A i j / d
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of m
  have hm : m ∈ K := by
    intro i _ j _
    change -(1 : ℝ) ≤ A i j / d ∧ A i j / d ≤ 1
    apply abs_le.mp
    rw [abs_div, abs_of_nonneg hd]
    exact div_le_one_of_le₀ (hA i j) hd
  have hbound : |detCubic M + d * M.det| ≤ max 1 B := by
    have h := hB (m, d) ⟨hm, hd, hd1⟩
    change ‖detCubic M + d * M.det‖ ≤ B at h
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_right 1 B)
  have hscale : d • M = A := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    change d * (A i j / d) = A i j
    by_cases hd0 : d = 0
    · have hz : A i j = 0 :=
        abs_nonpos_iff.mp ((hA i j).trans hd0.le)
      rw [hd0, zero_mul, hz]
    · rw [mul_comm, div_mul_cancel₀ _ hd0]
  have hquad : e₂ ℝ (fun i j => (d • M) i j) =
      d ^ 2 * e₂ ℝ (fun i j => M i j) := by
    rw [scalar_e₂_split (d • M), scalar_e₂_split M]
    simp only [tailQuad, tailTrace, Matrix.smul_apply, smul_eq_mul]
    ring
  have hrem :
      (1 + d • M).det - 1 - (d • M).trace -
        e₂ ℝ (fun i j => (d • M) i j) =
      (detCubic M + d * M.det) * d ^ 3 := by
    rw [Matrix.trace_smul, smul_eq_mul, hquad, det_remainder M d]
    ring
  rw [← hscale, hrem, abs_mul, abs_of_nonneg (pow_nonneg hd 3)]
  exact mul_le_mul_of_nonneg_right hbound (pow_nonneg hd 3)

end FourierGaps
