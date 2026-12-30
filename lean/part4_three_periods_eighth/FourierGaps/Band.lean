-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ExactComb

/-!
# Entire interpolation of bounded sequences
Version 1.00. The frequency is in cycles. A centered interval of radius r gives
exponential growth with exponent 2πr in the imaginary direction.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

abbrev SeqC := ℤ → ℂ

def BoundedSeq (a : SeqC) := ∀ n, ‖a n‖ ≤ 1

def Arc (d : ℝ) (a : SeqC) : Prop :=
  BoundedSeq a ∧ ∀ φ : 𝓢(ℝ,ℂ), HasCompactSupport φ →
    tsupport φ ⊆ Set.Ioo d (1-d) →
    HasSum (fun n : ℤ => a n * (𝓕 φ) (n:ℝ)) 0

def Growth (r : ℝ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∃ C : ℝ, 0 < C ∧
    ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (2 * Real.pi * r * |z.im|)

def pure (a : SeqC) : Prop :=
  ∃ t : ℝ, ∀ n : ℤ, a n = a 0 * freq t (n:ℂ)

def bandKernel (φ : 𝓢(ℝ,ℂ)) (z : ℂ) : ℂ :=
  ∫ s : ℝ, φ s * freq s z

def interpolate (φ : 𝓢(ℝ,ℂ)) (a : SeqC) (z : ℂ) : ℂ :=
  ∑' n : ℤ, a n * bandKernel φ (z-n)

def mirror (F : ℂ → ℂ) (z : ℂ) := conj (F (conj z))

end FourierGaps.Line
