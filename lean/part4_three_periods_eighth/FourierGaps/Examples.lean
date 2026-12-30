-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Applications

/-!
# Configurations satisfying the exact hypotheses
Version 1.00. Two period descriptions of the same unit-gap counting measure.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter Real
open scoped InnerProductSpace Matrix Topology

theorem checkerboard_period {v : E4} (hv : v ∈ D4) : IsPeriod checkerboard v := by
  let e : D4 ≃ D4 :=
    { toFun := fun x => ⟨(x : E4) + v, d4_add_mem x.2 hv⟩
      invFun := fun y => ⟨(y : E4) - v, d4_sub_mem y.2 hv⟩
      left_inv := fun _ => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun _ => Subtype.ext (sub_add_cancel _ _) }
  exact ⟨e, fun _ => rfl⟩

def exampleFrame (k : ℕ) : Frame :=
  ![d4BasisVec 0, d4BasisVec 1, (k : ℝ) • d4BasisVec 2]

theorem exampleFrame_independent {k : ℕ} (hk : 0 < k) :
    LinearIndependent ℝ (exampleFrame k) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  have h : ∀ i, (![(a 0), a 1, a 2 * (k : ℝ), (0 : ℝ)] : Fin 4 → ℝ) i = 0 := by
    apply Fintype.linearIndependent_iff.mp linearIndependent_d4BasisVec
    simpa [exampleFrame, Fin.sum_univ_four, Fin.sum_univ_three, mul_smul] using ha
  intro i
  fin_cases i
  · simpa using h 0
  · simpa using h 1
  · have h2 : a 2 * (k : ℝ) = 0 := by simpa using h 2
    exact (mul_eq_zero.mp h2).resolve_right (by positivity)

theorem exampleFrame_period (k : ℕ) (m : Fin 3 → ℤ) :
    IsPeriod checkerboard (shift (exampleFrame k) m) := by
  apply checkerboard_period
  rw [isPeriodicWith_D4.2.2.2]
  refine ⟨0, by simp, ![m 0, m 1, m 2 * (k : ℤ), 0], ?_⟩
  simp [latticeShift, shift, exampleFrame, Fin.sum_univ_four, Fin.sum_univ_three, mul_smul]

theorem exampleFrame_covol (k : ℕ) : covol (exampleFrame k) = 2 * (k : ℝ) := by
  unfold covol
  have he : (Matrix.of fun i j : Fin 3 =>
      ⟪exampleFrame k i, exampleFrame k j⟫_ℝ).det = (2 * (k : ℝ)) ^ 2 := by
    rw [Matrix.det_fin_three]
    simp [exampleFrame, d4BasisVec, PiLp.inner_apply, Fin.sum_univ_four]
    ring
  rw [he, Real.sqrt_sq (by positivity)]

theorem checkerboard_periods {k : ℕ} (hk : 0 < k) :
    ThreePeriods checkerboard k :=
  (threePeriods_iff_isPeriod _ _).mpr ⟨exampleFrame k, exampleFrame_independent hk,
    exampleFrame_covol k, exampleFrame_period k⟩

theorem layer_witness :
    checkerboard ∈ layerClass 1 ∧ checkerboard.TranslationBounded ∧ checkerboard.UnitGap :=
  ⟨⟨checkerboard_density, 1, by norm_num, le_rfl,
    by simpa using (checkerboard_periods (k := 1) (by decide)).layers⟩,
    checkerboard_bounded, checkerboard_gap⟩

theorem period_witness :
    2 ≤ √6 ∧ ThreePeriods checkerboard 2 ∧
      checkerboard.TranslationBounded ∧ checkerboard.UnitGap :=
  ⟨by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_nonneg 6],
    by simpa using checkerboard_periods (k := 2) (by decide),
    checkerboard_bounded, checkerboard_gap⟩

end FourierGaps
