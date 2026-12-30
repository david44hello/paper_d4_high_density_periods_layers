-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Proofs.LatticeD4
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Fourier gaps and Gaussian energy in four dimensions
Version 1.00. Local finiteness, multiplicities, density, the gap and the two comparison classes.
-/

@[expose] public section
noncomputable section

namespace FourierGaps

open D4GaussianOptimality Real Filter MeasureTheory FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap Topology ENNReal Classical

namespace Config

@[simp] theorem mem_window {X : Config} {r : ℝ} {i : X.Site} :
    i ∈ X.window r ↔ ‖X.pos i‖ < r := Set.Finite.mem_toFinset _

end Config
end FourierGaps
