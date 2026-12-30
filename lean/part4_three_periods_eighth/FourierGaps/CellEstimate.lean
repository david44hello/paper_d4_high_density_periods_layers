-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CellSample
public import FourierGaps.SampleRows
public import FourierGaps.MeanCellEdge
public import FourierGaps.CrossDet
import all FourierGaps.CellMagnitude

/-!
# From mean determinant to the pressure bound
Version 1.00. The cubic determinant remainder is small on the strain scale
and the normalization of the cell statistic costs only bad mass.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical InnerProductSpace

variable {X : Config} {θ : ℝ}

def MeanDeterminant : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ {X : Config} {θ : ℝ} {A : Atlas X θ} {P : Presentation X},
    A.Periodic P → X.HalfDensity →
      expectation P (fun p => (1 + chartG (A.obs P p)).det) - 1 ≤
        K * (θ * P.strain θ + P.badMass θ)

theorem cell_scale (A : Atlas X θ) (P : Presentation X) (hd : X.HalfDensity) :
    expectation P (fun p => observeD plusEnd minusEnd (fun v i => A.obs P p v i)) ≤
      P.strain θ * observeD plusEnd minusEnd (A.field P) +
        1792 * (10 ^ 61 * 10 ^ 10) * P.badMass θ := by
  let f (p : Sample P) := observeD plusEnd minusEnd (fun v i => A.obs P p v i)
  have h (p : Sample P) : |f p| ≤ 1792 * sampleError P θ 10 p ^ 2 := by
    have he (j i : Fin 4) (b : Bool) :
        ‖A.obs P p (endPoint j b) i‖ ≤ sampleError P θ 10 p :=
      (PiLp.norm_apply_le _ i).trans (A.obs_bound P p (by norm_num : (1:ℝ) ≤ 10)
        ((endpoint_small j b).trans (by norm_num)))
    exact cell_mag_bound ℝ (fun j i => A.obs P p (plusEnd j) i)
      (fun j i => A.obs P p (minusEnd j) i) _ (sampleError_nonneg A.pos p)
      (fun j i => he j i true) (fun j i => he j i false)
  have hc := sample_scale_cost (R := 10) P hd A.pos A.small (by norm_num)
    f (K := 1792) (by norm_num) h
  rw [A.observeD_sample P]
  change expectation P f ≤ P.strain θ * ((P.strain θ + P.badMass θ)⁻¹ * expectation P f) + _
  linarith only [(abs_le.mp hc).1]

theorem volume_from_determinant (hdet : MeanDeterminant) : SampleVolume := by
  obtain ⟨K,hK,h⟩ := hdet
  obtain ⟨C,hC,hc⟩ := chart_remainder
  refine ⟨10 ^ 77 + 24 * K + C * (10 ^ 72 * 10 ^ 12), 1, by positivity, one_pos, ?_⟩
  intro θ hθ _ X A P hd ha
  have he := expectation_mono (P := P) (hc A P)
  rw [expectation_add, expectation_add, expectation_mul P 24, expectation_sub,
    expectation_const P hd, expectation_mul P C] at he
  have hq := (abs_le.mp (Atlas.cell_average ha hd)).1
  have hp := mul_le_mul_of_nonneg_left (sampleError_cube (R := 10) P hd hθ A.small
    (by norm_num)) hC.le
  linarith only [he, hq, hp, h ha hd, cell_scale A P hd, P.badMass_nonneg θ,
    mul_nonneg hθ.le (P.strain_nonneg θ)]

end FourierGaps
