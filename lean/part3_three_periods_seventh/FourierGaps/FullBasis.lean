-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LatticePoisson
public import FourierGaps.ReducedFrame
public import FourierGaps.Grid

/-!
# Four-dimensional section arguments
Version 1.00. Keep integer orbits explicit, as in the mixed-rank descriptions of the limit.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

abbrev Basis4 := Fin 4 → E4

def vol4 (b : Basis4) : ℝ := |(latticeMatrix b).det|

def orbit4 (b : Basis4) : Set E4 := Set.range (latticeShift b)

def Same4 (b d : Basis4) : Prop := vol4 d = vol4 b ∧ orbit4 d = orbit4 b

theorem Same4.trans {b c d : Basis4} (h : Same4 b c) (k : Same4 c d) : Same4 b d :=
  ⟨k.1.trans h.1, k.2.trans h.2⟩

def dual4 (b : Basis4) : Set E4 := {ξ | ∀ i, ∃ m : ℤ, ⟪ξ,b i⟫_ℝ = m}

def dualBasis4 (b : Basis4) (hb : LinearIndependent ℝ b) : Basis4 :=
  fun i => (latticeTransposeEquiv b hb).symm (gridBasis i)

def fullTail (b : Basis4) : Frame := fun i => b i.succ

def MinLength (s : Set E4) (r : ℝ) : Prop :=
  0 < r ∧ ∀ x ∈ s, x ≠ 0 → r ≤ ‖x‖

def Section4 (b : Basis4) (ξ : E4) : Prop :=
  (∀ i, ⟪ξ, fullTail b i⟫_ℝ = 0) ∧ ∃ m : ℤ, m ≠ 0 ∧ ⟪ξ,b 0⟫_ℝ = m

def Triangular (b : Frame) : Prop :=
  (∀ i, ‖b i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 1/2

end FourierGaps
