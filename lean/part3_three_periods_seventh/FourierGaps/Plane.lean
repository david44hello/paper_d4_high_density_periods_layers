-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Generators

/-!
# The projected plane perpendicular to the first short label
Version 1.00. The determinant keeps the first vector at its original length.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

def shadow (x y : E4) := y - (⟪x,y⟫_ℝ / ‖x‖ ^ 2) • x

def orient (v x y z : E4) := (latticeMatrix ![v,x,y,z]).det

def cap (u b : ℝ) := 1 / (Real.sqrt 3 * u * b)

end FourierGaps
