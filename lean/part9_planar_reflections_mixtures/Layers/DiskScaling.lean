-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.Gains
public import Layers.Lens
public import Layers.Endpoint
public import Layers.Shared

@[expose] public section
noncomputable section

namespace Layers
open Real MeasureTheory Metric
open scoped Pointwise

/-- Dilating both disks and their center separation multiplies area by the
square of the dilation factor. -/
theorem Integer.diskOverlap_smul {c : ℝ} (hc : 0 < c) (s t d : ℝ) :
    Integer.diskOverlap (c * s) (c * t) (c * d) = c ^ 2 * Integer.diskOverlap s t d := by
  have hcenter : c • (WithLp.toLp 2 ![d, 0] : E2) = WithLp.toLp 2 ![c * d, 0] := by
    ext i
    fin_cases i <;> simp
  have hball (x : E2) (r : ℝ) : c • ball x r = ball (c • x) (c * r) := by
    simpa only [Real.norm_eq_abs, abs_of_pos hc] using smul_ball hc.ne' x r
  have hzero := hball 0 s
  rw [smul_zero] at hzero
  have hdim : Module.finrank ℝ E2 = 2 := by simp [E2, finrank_euclideanSpace]
  unfold Integer.diskOverlap
  rw [← hzero, ← hcenter, ← hball, ← Set.smul_set_inter₀ hc.ne',
    Measure.real_def, Measure.addHaar_smul, hdim, abs_of_nonneg (sq_nonneg c),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c), Measure.real_def]

/-- The two equal-disk kernels in the label and square tests follow from
the half-disk formula. The half-disk kernel uses the closed cutoff at one. -/
theorem equal_disks_of_half (h : YHalfLens) :
    (∀ ξ : E2, Integer.diskOverlap (1 / 2) (1 / 2) ‖ξ‖ = labelLens ‖ξ‖) ∧
    (∀ ξ : E2, Integer.diskOverlap 0.20 0.20 ‖ξ‖ = Endpoint.squareOverlap ‖ξ‖) := by
  constructor
  · intro ξ
    rcases lt_trichotomy ‖ξ‖ 1 with hr | hr | hr
    · rw [labelLens, ite_eq_left hr.le, h _ (norm_nonneg ξ) hr]
    · rw [Integer.diskOverlap_zero (norm_nonneg ξ) (by linarith only [hr]), hr]
      simp [labelLens]
    · rw [labelLens, ite_eq_right hr.not_ge,
        Integer.diskOverlap_zero (norm_nonneg ξ) (by linarith only [hr])]
  · intro ξ
    by_cases hr : ‖ξ‖ < 0.40
    · have hc : (0 : ℝ) < 0.40 := by norm_num
      have hscale := Integer.diskOverlap_smul hc (1 / 2) (1 / 2) (‖ξ‖ / 0.40)
      rw [show (0.40 : ℝ) * (1 / 2) = 0.20 by norm_num,
        mul_div_cancel₀ _ hc.ne'] at hscale
      rw [Endpoint.squareOverlap, ite_eq_left hr, hscale,
        h _ (div_nonneg (norm_nonneg ξ) hc.le) ((div_lt_one hc).mpr hr)]
      ring
    · rw [Endpoint.squareOverlap, ite_eq_right hr,
        Integer.diskOverlap_zero (norm_nonneg ξ) (by linarith only [hr])]

end Layers
