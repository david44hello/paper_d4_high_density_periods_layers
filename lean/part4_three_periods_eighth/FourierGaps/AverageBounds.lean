-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.StrainForm
@[expose] public section
noncomputable section
namespace FourierGaps
open scoped Classical InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem Covariant.average_le {T : L → H ≃ₗᵢ[ℝ] H} {V : Field4 L H}
    {a : Field4 L H →ₗ[ℝ] H} (h : Covariant T V a) (n : ℕ) :
    ‖a (stationarize (avgBall n) V)‖ ^ 2 ≤ 4 * ‖a V‖ ^ 2 := by
  rw [h.stationarize_eq]
  have hc : 0 < ((avgBall n).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (avgBall_nonempty n)
  have hu : ‖((avgBall n).card : ℝ)⁻¹ • ∑ x ∈ avgBall n, T x (a V)‖ ≤ ‖a V‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_le_iff₀ hc]
    refine (norm_sum_le _ _).trans_eq ?_
    simp [nsmul_eq_mul]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add le_rfl hu)) 2)
  exact le_of_eq (by ring)

theorem LongCovariant.average_le {T : L → H ≃ₗᵢ[ℝ] H} {V : Field4 L H}
    (h : LongCovariant T V) (n : ℕ) (v : L) :
    longSq (stationarize (avgBall n) V) v ≤ 4 * longSq V v :=
  (h.longitudinal_covariant v).average_le n

theorem SecondCovariant.average_le {T : L → H ≃ₗᵢ[ℝ] H} {V : Field4 L H}
    (h : SecondCovariant T V) (n : ℕ) (u v : L) :
    doubleSq (stationarize (avgBall n) V) u v ≤ 4 * doubleSq V u v := by
  rw [doubleSq, doubleSq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (h.mixedStep_covariant u v i).average_le n

end FourierGaps
