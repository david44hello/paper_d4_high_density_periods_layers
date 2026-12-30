-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
public import MarkedGaps.CircleAverage

/-!
# Plane rotations and angular shifts

Version 1.00. Identify the angular parameter of a frequency, and express shifts
of this parameter by real linear isometries in Cartesian coordinates.
-/

@[expose] public section
noncomputable section
namespace MarkedGaps.ArcFTC

open Real CircleAverage
open scoped InnerProductSpace

/-- The action of the standard rotation matrix on coordinates. -/
def turn (θ : ℝ) (x : Plane) : Plane :=
  !₂[cos θ * x 0 - sin θ * x 1, sin θ * x 0 + cos θ * x 1]

private theorem turn_add (θ φ : ℝ) (x : Plane) : turn (θ + φ) x = turn θ (turn φ x) := by
  ext i
  fin_cases i <;> simp [turn, cos_add, sin_add] <;> ring

private theorem turn_zero (x : Plane) : turn 0 x = x := by
  ext i
  fin_cases i <;> simp [turn]

/-- The anticlockwise rotation by `θ` radians. -/
def rot (θ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun := turn θ
  invFun := turn (-θ)
  left_inv x := by rw [← turn_add, neg_add_cancel, turn_zero]
  right_inv x := by rw [← turn_add, add_neg_cancel, turn_zero]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [turn] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [turn] <;> ring
  norm_map' x := by
    change ‖turn θ x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [turn, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ

theorem rot_apply (θ : ℝ) (x : Plane) :
    rot θ x = !₂[cos θ * x 0 - sin θ * x 1, sin θ * x 0 + cos θ * x 1] := rfl

theorem rot_add (θ φ : ℝ) (x : Plane) : rot (θ + φ) x = rot θ (rot φ x) :=
  turn_add θ φ x

@[simp] theorem rot_π (x : Plane) : rot π x = -x := by
  ext i
  fin_cases i <;> simp [rot_apply]

@[simp] theorem rot_0 (x : Plane) : rot 0 x = x := turn_zero x

theorem rot_symm (θ : ℝ) : (rot θ).symm = rot (-θ) := by
  apply LinearIsometryEquiv.ext
  intro x
  rfl

theorem rot_n (θ φ : ℝ) : rot θ (n φ) = n (φ + θ) := by
  ext i
  fin_cases i <;> simp [rot_apply, n, cos_add, sin_add] <;> ring

theorem n_sub (φ θ : ℝ) : n (φ - θ) = (rot θ).symm (n φ) := by
  rw [rot_symm, rot_n, sub_eq_add_neg]

theorem exists_direction {ξ : Plane} {h : ℝ} (hξ : ‖ξ‖ = h) :
    ∃ φ : ℝ, ξ = h • n φ := by
  obtain ⟨φ, hp⟩ := exists_phase ξ
  refine ⟨φ, ?_⟩
  subst h
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real,
    real_inner_smul_right, hp, sub_self, cos_zero, norm_smul, norm_n, norm_norm]
  ring

theorem rot_quarter_twice (x : Plane) :
    rot (2 * (π / 4)) (rot (2 * (π / 4)) x) = -x := by
  rw [← rot_add, show 2 * (π / 4) + 2 * (π / 4) = π by ring, rot_π]

theorem rot_third_sum (x : Plane) :
    x + rot (2 * (π / 3)) x + rot (2 * (π / 3)) (rot (2 * (π / 3)) x) = 0 := by
  rw [← rot_add, show 2 * (π / 3) + 2 * (π / 3) = π / 3 + π by ring,
    show 2 * (π / 3) = π - π / 3 by ring]
  ext i
  fin_cases i <;> simp [rot_apply, cos_pi_sub, sin_pi_sub, cos_add_pi, sin_add_pi,
    cos_pi_div_three] <;> ring

end MarkedGaps.ArcFTC
