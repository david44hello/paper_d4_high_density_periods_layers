-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThreePeriodsSeven.Defs
public import ThreePeriodsSeven.Sec5LastDir
public import ThreePeriodsSeven.Sec6Gaussian

/-!
# Three periods through the seventh shell: main statements
Version 1.00. Public theorem statements matching version 1.00 of the paper.
-/
@[expose] public section
noncomputable section

namespace ThreePeriodsSeven

open D4GaussianOptimality FourierGaps

/-- Theorem 1: every translation-bounded counting measure on `ℝ⁴` with the open unit
Fourier gap and a three-period lattice of covolume `2u ≤ 2√7` is congruent to `L = D₄`,
taking `PlanarBravaisClassification` (Part II of *High-density Gaussian optimality of
the four-dimensional checkerboard on parallel lines and planes*) as an explicit hypothesis. -/
theorem period_classification_seven (hK : PlanarBravaisClassification) :
    PeriodClassificationSeven :=
  period_classification_seven_proof hK

/-- Theorem 2: there are absolute `σ, ε, a₀ > 0` such that high-density Gaussian
comparison (with periodic equality rigidity) holds for all half-density configurations
with a three-period lattice of covolume `≤ 2√7 + σ` under arbitrary `≤ ε` displacements,
taking `GapReduction` (Theorem 2 of *Fourier gaps and high-density crystallization for
the four-dimensional Gaussian core model*) and `PlanarBravaisClassification` (Part II of
*High-density Gaussian optimality of the four-dimensional checkerboard on parallel lines
and planes*) as explicit hypotheses. -/
theorem high_density_periods_seven (hG : GapReduction) (hK : PlanarBravaisClassification) :
    HighDensityPeriodsSeven :=
  high_density_periods_seven_of_thm1 hG (period_classification_seven hK)

end ThreePeriodsSeven
