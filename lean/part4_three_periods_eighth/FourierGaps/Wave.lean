-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LowerLabel

/-!
# Local tests for periodic spectra
Version 1.00. The weighted Fourier series is used only through its pairings
against smooth compact tests. Frequencies are normalized modulo one.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

variable {I : Type} {p : I → ℝ} {u h : ℝ} {w : I → ℂ}
  {f G A B E : ℂ → ℂ} {a b : ℝ}

def Wave (a : SeqC) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ φ : 𝓢(ℝ,ℂ), HasCompactSupport φ ∧
    tsupport φ ⊆ Set.Ioo (t-ε) (t+ε) ∧
    ¬ HasSum (fun n : ℤ => a n * (𝓕 φ) (n:ℝ)) 0

def joint (a b : SeqC) (t : ℝ) := Wave a t ∨ Wave b t

end FourierGaps.Line
