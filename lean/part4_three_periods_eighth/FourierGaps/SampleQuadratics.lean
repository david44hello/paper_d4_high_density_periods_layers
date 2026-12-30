-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical InnerProductSpace

variable {X : Config} {θ : ℝ}

private theorem sample_norm_sq (P : Presentation X) (θ : ℝ)
    (w : EuclideanSpace ℝ (Sample P)) (f : Sample P → ℝ)
    (hw : ∀ p : Sample P, w p = Atlas.amplitude P θ * f p) :
    ‖w‖ ^ 2 = (P.strain θ + P.badMass θ)⁻¹ *
      expectation P (fun p => (f p) ^ 2) := by
  have hnonneg :
      0 ≤ (Fintype.card (Sample P) : ℝ) * (P.strain θ + P.badMass θ) :=
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (P.strain_nonneg θ) (P.badMass_nonneg θ))
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, hw, mul_pow]
  rw [← Finset.mul_sum, Atlas.amplitude, inv_pow, Real.sq_sqrt hnonneg,
    mul_inv_rev, expectation, mul_assoc]

variable (A : Atlas X θ) (P : Presentation X)

private theorem sample_field_apply (v : L) (i : Fin 4) (p : Sample P) :
    A.field P v i p = Atlas.amplitude P θ * A.obs P p v i := rfl

theorem Atlas.longSq_sample (v : L) :
    longSq (A.field P) v = (P.strain θ + P.badMass θ)⁻¹ *
      expectation P (fun p => ⟪v.val, A.obs P p v⟫_ℝ ^ 2) := by
  rw [longSq]
  refine sample_norm_sq P θ
    (longitudinal (EuclideanSpace ℝ (Sample P)) v (A.field P))
    (fun p => ⟪v.val, A.obs P p v⟫_ℝ) ?_
  intro p
  simp only [longitudinal, LinearMap.coe_mk, AddHom.coe_mk,
    A.field_zero P, Pi.zero_apply, sub_zero]
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_four,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sample_field_apply A P]
  ring

theorem Atlas.doubleSq_sample (u v : L) :
    doubleSq (A.field P) u v = (P.strain θ + P.badMass θ)⁻¹ *
      expectation P (fun p => ‖A.obs P p (u + v) - A.obs P p u - A.obs P p v‖ ^ 2) := by
  have hstep (i : Fin 4) :
      ‖mixedStep (EuclideanSpace ℝ (Sample P)) u v i (A.field P)‖ ^ 2 =
        (P.strain θ + P.badMass θ)⁻¹ *
          expectation P (fun p =>
            ((A.obs P p (u + v) - A.obs P p u - A.obs P p v) i) ^ 2) := by
    refine sample_norm_sq P θ
      (mixedStep (EuclideanSpace ℝ (Sample P)) u v i (A.field P))
      (fun p => (A.obs P p (u + v) - A.obs P p u - A.obs P p v) i) ?_
    intro p
    have hz : A.obs P p 0 = 0 := by
      rw [Atlas.obs, Atlas.delta_zero]
    simp only [mixedStep, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply,
      sample_field_apply A P, hz, PiLp.zero_apply, mul_zero, sub_zero, mul_sub]
  simp only [doubleSq, hstep, expectation]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

theorem Atlas.field_sq_sample (v : L) (i : Fin 4) :
    ‖A.field P v i‖ ^ 2 = (P.strain θ + P.badMass θ)⁻¹ *
      expectation P (fun p => (A.obs P p v i) ^ 2) := by
  exact sample_norm_sq P θ (A.field P v i) (fun p => A.obs P p v i)
    (sample_field_apply A P v i)

end FourierGaps
