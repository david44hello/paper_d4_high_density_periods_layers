-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Assembly
public import Layers.Shared

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


open MeasureTheory LossTests

/-- In the second test retain the circle of radius r while discarding the
open disk, whose contribution is paid for separately by the error. -/
theorem moving_center (h : YGappedGain) : YMovingCenter := by
  intro η hη s r hs hs' hr
  apply h _ _ hs hs' hr
  · rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    simp
  · intro c
    exact (Measure.restrict_le_self _).trans (hη c)

end Layers
