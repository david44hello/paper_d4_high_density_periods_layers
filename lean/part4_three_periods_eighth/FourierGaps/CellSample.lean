-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.SampleMean
public import FourierGaps.MeasurementSkew

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical InnerProductSpace

private theorem cell_sample_inner {X : Config} {θ : ℝ}
    (A : Atlas X θ) (P : Presentation X) (a b : Measurement) :
    ⟪a.read (A.field P), b.read (A.field P)⟫_ℝ =
      (P.strain θ + P.badMass θ)⁻¹ *
        expectation P (fun p =>
          ⟪a.read (fun v i => A.obs P p v i),
            b.read (fun v i => A.obs P p v i)⟫_ℝ) := by
  have hzero {H : Type} (V : Field4 L H) : movedField V 0 = V := by
    funext x
    simp only [movedField, add_zero]
  have hread (m : Measurement) (p : Sample P) :
      (m.read (A.field P)) p =
        Atlas.amplitude P θ * m.read (fun v i => A.obs P p v i) := by
    simpa only [hzero] using Measurement.sample_read A P m 0 p
  have hnonneg :
      0 ≤ (Fintype.card (Sample P) : ℝ) * (P.strain θ + P.badMass θ) :=
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (P.strain_nonneg θ) (P.badMass_nonneg θ))
  have hprod (x y : ℝ) :
      ⟪Atlas.amplitude P θ * x, Atlas.amplitude P θ * y⟫_ℝ =
        Atlas.amplitude P θ ^ 2 * ⟪x, y⟫_ℝ := by
    simp only [Real.inner_apply]
    ring
  rw [PiLp.inner_apply]
  simp only [hread, hprod]
  rw [← Finset.mul_sum, Atlas.amplitude, inv_pow, Real.sq_sqrt hnonneg,
    mul_inv_rev, expectation, mul_assoc]

theorem Atlas.observeD_sample {X : Config} {θ : ℝ} (A : Atlas X θ) (P : Presentation X) :
    observeD plusEnd minusEnd (A.field P) = (P.strain θ + P.badMass θ)⁻¹ *
      expectation P (fun p => observeD plusEnd minusEnd (fun v i => A.obs P p v i)) := by
  let avg (f : Sample P → ℝ) : ℝ :=
    (P.strain θ + P.badMass θ)⁻¹ * expectation P f
  have hadd (f g : Sample P → ℝ) :
      avg (fun p => f p + g p) = avg f + avg g := by
    unfold avg
    rw [expectation_add P f g, mul_add]
  have hsub (f g : Sample P → ℝ) :
      avg (fun p => f p - g p) = avg f - avg g := by
    unfold avg
    rw [expectation_sub P f g, mul_sub]
  have hmul (c : ℝ) (f : Sample P → ℝ) :
      avg (fun p => c * f p) = c * avg f := by
    unfold avg
    rw [expectation_mul P c f, mul_left_comm]
  have hsum (s : Finset (Fin 4)) (f : Fin 4 → Sample P → ℝ) :
      avg (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, avg (f i) := by
    unfold avg
    rw [expectation_sum P s f, Finset.mul_sum]
  change observeD plusEnd minusEnd (A.field P) =
    avg (fun p => observeD plusEnd minusEnd (fun v i => A.obs P p v i))
  simp only [observed_formula, ← real_inner_self_eq_norm_sq,
    hadd, hsub, hmul, hsum]
  refine congrArg₂ (fun x y : ℝ => x + y) ?_ ?_
  · refine congrArg (fun x : ℝ => 12 * x) ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact cell_sample_inner A P (.diagonal i) (.diagonal i)
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    refine congrArg₂ (fun x y : ℝ => x + y) ?_ ?_
    · refine congrArg₂ (fun x y : ℝ => x - y) ?_ ?_
      · refine congrArg (fun x : ℝ => 12 * x) ?_
        exact cell_sample_inner A P (.symmetric j k) (.symmetric j k)
      · refine congrArg (fun x : ℝ => 24 * x) ?_
        exact cell_sample_inner A P (.diagonal j) (.diagonal k)
    · refine congrArg (fun x : ℝ => 4 * x) ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      exact cell_sample_inner A P (.midpoint j k i) (.midpoint j k i)

end FourierGaps
