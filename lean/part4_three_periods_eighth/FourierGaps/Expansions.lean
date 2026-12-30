-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.DualOrthogonality
public import FourierGaps.ProbeMean
public import FourierGaps.ProbeSeries

/-!
# Periodic residual and probe formulas
Version 1.00. Both series use the density normalization of the period cell.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality MeasureTheory

theorem expansions_of_density
    (normCell : ∀ {X : Config} (P : Presentation X), X.HalfDensity →
        0 < P.size ∧ volume.real (latticeFundDomain P.basis) = 2 * (P.size : ℝ)) :
    PeriodicExpansions := by
  intro X P hx
  obtain ⟨hm, hv⟩ := normCell P hx
  refine ⟨residual_modes P hm hv, fun φ => ?_⟩
  obtain ⟨A, hz, he⟩ := probe_series P hm hv φ
  exact probe_mean P φ (law_univ P) (dual_orthogonality P) A hz he

end FourierGaps
