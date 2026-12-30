-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.RegionVolume
public import FourierGaps.Incidence
public import FourierGaps.CellEstimate

/-!
# The cell volume estimate
Version 1.00. Apply the multiplicity bound on the physical side and the signed
column identity in the chart, including the cost of rejected cells.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality MeasureTheory
open scoped Classical

theorem mean_determinant : MeanDeterminant := by
  refine ⟨1000 * (10 ^ 60 * 10 ^ 10), by positivity, ?_⟩
  intro X θ A P ha hd
  have hv := Atlas.mean_volume ha hd
  have hc := failure_mean (R := 10) P hd A.pos A.small (by norm_num)
  have h := expectation_mono (P := P) (A.volume_bound P)
  rw [expectation_add, expectation_mul P (3/2), expectation_mul P 1000] at h
  linarith only [hv,hc,h]

theorem sample_volume : SampleVolume := volume_from_determinant mean_determinant

theorem sample_rows : RowComparison sampledCharts := rows_from_volume sample_volume

end FourierGaps
