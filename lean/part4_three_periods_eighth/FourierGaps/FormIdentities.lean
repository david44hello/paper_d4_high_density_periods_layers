-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.StrainForm

/-!
# Recombining the pressure
Version 1.00. A correction proportional to half the squared radius gives an
exact pressure term in the energy.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Matrix Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem pressure_summable {T : ℝ} (ht : T₀ ≤ T) :
    Summable (fun v : L => ‖v.val‖ ^ 2 / 2 * slopeCoeff T v) := by
  have he (v : L) : ‖v.val‖ ^ 2 / 2 * slopeCoeff T v = (1 / 4 : ℝ) * firstJet T 1 v := by
    rw [firstJet_eq ht, show (1 : Mat4).toEuclideanLin v.val = v.val by simp,
      real_inner_self_eq_norm_sq]
    ring
  exact ((firstJet_summable ht 1).mul_left (1 / 4 : ℝ)).congr fun v => (he v).symm

theorem rowForm_stationary {T : ℝ} (ht : T₀ ≤ T)
    (V : Field4 L H) (hs : StationaryMoments L H V) (z : ℝ)
    (he : ∀ v : L, stepSq V v = ‖v.val‖ ^ 2 / 2 * z - reflected V v) :
    strainForm T V (24 * z) = rowForm (kernelForm T) V 0 := by
  have hsum : Summable fun v => quad4 (kernelForm T v) (displacement V 0 v) := by
    apply (kernelForm_summable ht).bounded (fun v => displacement V 0 v)
      (fun i => ‖V 0 i‖ + ‖V 0 i‖)
    intro v i
    rw [displacement, Pi.sub_apply, zero_add]
    exact (norm_sub_le _ _).trans_eq (by rw [hs.norm v i])
  have hterm (v : L) : strainTerm T V v =
      quad4 (kernelForm T v) (displacement V 0 v) -
        ‖v.val‖ ^ 2 / 2 * slopeCoeff T v * z := by
    rw [strainTerm, kernel_eq ht V v, he]
    ring
  rw [strainForm, tsum_congr hterm, hsum.tsum_sub ((pressure_summable ht).mul_right z),
    tsum_mul_right, pressure_sum ht, rowForm]
  ring

/-- The affine analogue of replacing the increment sum by the pressure.
The effective cell value is twelve times the squared matrix norm before the minors. -/
theorem affine_slope_sum {T : ℝ} (ht : T₀ ≤ T) (A : Mat4) :
    Summable (fun v : L => slopeCoeff T v * ‖A.toEuclideanLin v.val‖ ^ 2) ∧
    (∑' v : L, slopeCoeff T v * ‖A.toEuclideanLin v.val‖ ^ 2) =
      -(pStar T * frobNorm A ^ 2 / 2) := by
  obtain ⟨_, _, h⟩ := affine_coercivity
  have htr : (Aᵀ * A).trace = frobNorm A ^ 2 := by
    rw [frobNorm_sq_q3]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    rw [Finset.sum_comm]
  have he (v : L) : slopeCoeff T v * ‖A.toEuclideanLin v.val‖ ^ 2 =
      firstJet T (Aᵀ * A) v * (1 / 2) := by
    rw [firstJet_eq ht, inner_transpose_mul_self]
    ring
  constructor
  · exact ((firstJet_summable ht (Aᵀ * A)).mul_right (1 / 2)).congr (fun v => (he v).symm)
  · have hs := (h T ht (Aᵀ * A)).1
    rw [htr] at hs
    rw [tsum_congr he, tsum_mul_right]
    linarith

def affineCell (A : Mat4) := 12 * frobNorm A ^ 2 - 24 * e₂ ℝ (fun i j => A i j)

theorem affine_strainForm {T : ℝ} (ht : T₀ ≤ T) (A : Mat4)
    (V : Field4 L ℝ) (he : ∀ v, displacement V 0 v = (A.toEuclideanLin v.val).ofLp)
    (hz : ∀ v, reflected V v = 0) :
    Summable (strainTerm T V) ∧
    strainForm T V (affineCell A) =
      (∑' v, secondJet T A v) + pStar T * e₂ ℝ (fun i j => A i j) := by
  have hstep (v : L) : stepSq V v = ‖A.toEuclideanLin v.val‖ ^ 2 := by
    rw [stepSq, he, EuclideanSpace.norm_sq_eq]
  have hterm (v : L) : strainTerm T V v = secondJet T A v -
      slopeCoeff T v * ‖A.toEuclideanLin v.val‖ ^ 2 := by
    have hk := kernel_eq ht V v
    rw [hstep, he, kernelForm_eq] at hk
    rw [strainTerm, hz, secondJet]
    rw [WithLp.toLp_ofLp] at hk
    linarith
  obtain ⟨hs, hp⟩ := affine_slope_sum ht A
  refine ⟨((secondJet_summable ht A).sub hs).congr (fun v => (hterm v).symm), ?_⟩
  rw [strainForm, tsum_congr hterm, (secondJet_summable ht A).tsum_sub hs, hp, affineCell]
  ring

end FourierGaps
