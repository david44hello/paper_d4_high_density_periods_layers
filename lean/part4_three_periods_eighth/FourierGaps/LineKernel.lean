-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineWeights
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The truncated Cauchy kernel
Version 1.00. The analytic correction to a simple pole comes from a smooth
compactly supported test within the frequency gap.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ContDiff ComplexConjugate

structure Window where
  a : ℝ
  c : ℝ
  pos : 0 < a
  lt : a < c
  cutoff : ℝ → ℂ
  smooth : ContDiff ℝ ∞ cutoff
  inside : ∀ s, |s| ≤ a → cutoff s = 1
  outside : ∀ s, c ≤ |s| → cutoff s = 0
  even : ∀ s, cutoff (-s) = cutoff s
  real : ∀ s, conj (cutoff s) = cutoff s

def freq (s : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (s:ℂ) * z)

def Window.J (W : Window) (z : ℂ) :=
  (2 * Real.pi * Complex.I) * ∫ s in (0:ℝ)..W.c, W.cutoff s * freq s z

def Window.K (W : Window) (z : ℂ) :=
  z⁻¹ + W.J z

def regularized {I : Type} (W : Window) (p : I → ℝ) (S : Finset I)
    (z : ℂ) (i : I) : ℂ := by
  classical
  exact if i ∈ S then W.J (z - (p i:ℂ)) else W.K (z - (p i:ℂ))

def logField {I : Type} (W : Window) (p : I → ℝ) (ρ : ℝ)
    (S : Finset I) (z : ℂ) : ℂ :=
  (∑' i, regularized W p S z i) - Complex.I * Real.pi * ρ

def upper : Set ℂ := {z | 0 < z.im}

def Comb (ρ : ℝ) {I : Type} (p : I → ℝ) : Prop :=
  ∃ t : ℝ, ∃ e : ℤ ≃ I, ∀ n, p (e n) = t + (n:ℝ) / ρ

end FourierGaps.Line
