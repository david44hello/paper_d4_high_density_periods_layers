-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CommonBasis
public import Mathlib.Data.ZMod.Basic

/-!
# Sign conditions on vectors shorter than one
Version 1.00. Work with the coefficient vectors of a four-dimensional frame.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

abbrev Parity4 := Fin 4 → ZMod 2
abbrev Indices4 := Fin 4 → ℤ
def parity (n : Indices4) : Parity4 := fun i => (n i : ZMod 2)
def shortSet (b : Basis4) := {x ∈ orbit4 b | x ≠ 0 ∧ ‖x‖ < 1}
def halfGrid : Set E4 := {x | (∀ i, ∃ m : ℤ, x i = (m:ℝ)) ∨
    (∀ i, ∃ m : ℤ, x i = (m:ℝ) + 1/2)}
def halfStep : E4 := WithLp.toLp 2 (fun _ => (1/2:ℝ))

end FourierGaps
