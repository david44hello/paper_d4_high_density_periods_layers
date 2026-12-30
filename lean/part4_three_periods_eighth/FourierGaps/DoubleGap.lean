-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ShortArcs
public import FourierGaps.CoherentPhase
public import FourierGaps.Twin

/-!
# A pair of height grids
Version 1.00. The normalized offset lies in the half-open unit interval.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

variable {I : Type} {p : I → ℝ} {u h : ℝ} {w : I → ℂ}
  {f G A B E : ℂ → ℂ} {a b : ℝ}

def DoubleGap (H δ : ℝ) (a b : SeqC) :=
  ∀ φ : 𝓢(ℝ,ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (-H) H →
    HasSum (fun n : ℤ =>
      a n * (𝓕 φ) (n:ℝ) + b n * (𝓕 φ) ((n:ℝ)+δ)) 0

def paired (a b : SeqC) : Prop :=
  ∃ t : ℝ, (∀ n, a n = a 0 * freq t (n:ℂ)) ∧ ∀ n, b n = b 0 * freq t (n:ℂ)

end FourierGaps.Line
