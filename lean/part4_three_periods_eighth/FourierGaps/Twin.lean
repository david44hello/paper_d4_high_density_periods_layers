-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ExactComb

/-!
# Fields at a pair of opposite horizontal frequencies
Version 1.00. The same heights enter all three transforms with different weights.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

variable {I : Type}

def weighted (W : Window) (p : I → ℝ) (w : I → ℂ) (z : ℂ) :=
  ∑' i, w i * W.K (z - p i)

def clear (p : I → ℝ) (z : ℂ) := ∀ i, z ≠ (p i : ℂ)

def fiber (p : I → ℝ) (z : ℂ) (S : Finset I) := ∀ i, i ∈ S ↔ z = (p i : ℂ)

def Twins (q : ℝ) (p : I → ℝ) : Prop :=
  ∃ t τ : ℝ, 0 ≤ τ ∧ τ < 1/q ∧ ∃ e : ℤ × Bool ≃ I,
    ∀ n b, p (e (n,b)) = t + (n:ℝ)/q + if b then τ else 0

def spin (ρ : ℝ) : ℂ := Complex.I * Real.pi * ρ

def UpBound (a : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, 1 ≤ z.im → ‖f z‖ ≤ B * Real.exp (a * z.im)

def LowerMirror (f : ℂ → ℂ) (z : ℂ) := conj (f (conj z))

end FourierGaps.Line
