-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.KernelRadial
public import FourierGaps.RadialJet
public import FourierGaps.AffineVariation
public import FourierGaps.KernelForm

/-!
# Radial coefficients and the pressure sum
Version 1.00. We retain the zero mode with zero coefficients because all increments there vanish.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical

def slopeCoeff (T : ℝ) (v : checkerGroup) : ℝ :=
  if v = 0 then 0 else deriv (signedProfile T) (‖v.val‖ ^ 2)

def longCoeff (T : ℝ) (v : checkerGroup) : ℝ :=
  if v = 0 then 0 else 2 * deriv (deriv (signedProfile T)) (‖v.val‖ ^ 2)

theorem radial_coefficients {T : ℝ} (ht : T₀ ≤ T) (v : checkerGroup) (u : E4)
    (hu : v = 0 → u = 0) :
    fderiv ℝ (fStar T) v.val u = 2 * slopeCoeff T v * ⟪v.val, u⟫_ℝ ∧
    (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 (fStar T) v.val ![u,u] =
      slopeCoeff T v * ‖u‖ ^ 2 + longCoeff T v * ⟪v.val,u⟫_ℝ ^ 2 := by
  by_cases hv : v = 0
  · rw [hu hv]
    simp [iteratedFDeriv_two_apply]
  have hpos : 0 < ‖v.val‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (fun h => hv (Subtype.ext h)))
  rw [slopeCoeff, longCoeff, ite_eq_right hv, ite_eq_right hv]
  exact radial_jet _ _ (signedProfile_eq T) v.val (signedProfile_smooth ht hpos) u

theorem firstJet_eq {T : ℝ} (ht : T₀ ≤ T) (A : Mat4) (v : checkerGroup) :
    firstJet T A v = 2 * slopeCoeff T v * ⟪v.val, A.toEuclideanLin v.val⟫_ℝ :=
  (radial_coefficients ht _ _ (by rintro rfl; simp)).1

theorem secondJet_eq {T : ℝ} (ht : T₀ ≤ T) (A : Mat4) (v : checkerGroup) :
    secondJet T A v = slopeCoeff T v * ‖A.toEuclideanLin v.val‖ ^ 2 +
      longCoeff T v * ⟪v.val, A.toEuclideanLin v.val⟫_ℝ ^ 2 :=
  (radial_coefficients ht _ _ (by rintro rfl; simp)).2

theorem pressure_sum {T : ℝ} (ht : T₀ ≤ T) :
    (∑' v : checkerGroup, ‖v.val‖ ^ 2 / 2 * slopeCoeff T v) = -pStar T := by
  obtain ⟨_, _, h⟩ := symmetric_variations
  have he := (h T ht 1 (by simp [Matrix.IsSymm])).1
  have hc (v : checkerGroup) : firstJet T 1 v =
      4 * (‖v.val‖ ^ 2 / 2 * slopeCoeff T v) := by
    rw [firstJet_eq ht]
    have hone : (1 : Mat4).toEuclideanLin v.val = v.val := by simp
    rw [hone, real_inner_self_eq_norm_sq]
    ring
  rw [tsum_congr hc, tsum_mul_left, Matrix.trace_one] at he
  norm_num at he
  linarith

theorem scalar_kernel_eq {T : ℝ} (ht : T₀ ≤ T) {v : checkerGroup} (hv : v ≠ 0)
    (z : Fin 4 → ℝ) : quad4 (kernelForm T v) z =
      slopeCoeff T v * (∑ i, z i ^ 2) + longCoeff T v * (∑ i, v.val i * z i) ^ 2 := by
  rw [kernelForm_eq, (radial_coefficients ht v _ (fun h => (hv h).elim)).2,
    EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  simp only [Real.norm_eq_abs, sq_abs, Real.inner_apply]

end FourierGaps
