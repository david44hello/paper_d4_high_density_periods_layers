-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineKernel

/-!
# A local form of the entire product
Version 1.00. Only the finitely many zeros in a neighborhood need explicit
factors. All remaining terms are handled by a holomorphic primitive.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

variable {I : Type}

def poly (p : I → ℝ) (S : Finset I) (z : ℂ) :=
  ∏ i ∈ S, (z - (p i:ℂ))

def localF (p : I → ℝ) (S : Finset I) (x : ℝ) (G : ℂ → ℂ) (z : ℂ) :=
  Complex.exp (G z) * poly p S z / poly p S x

structure LocalSolution (p : I → ℝ) (D : ℂ → ℂ) (x R : ℝ) (f : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ f (Metric.ball (x : ℂ) R)
  norm : f x = 1
  mirror : ∀ z ∈ Metric.ball (x : ℂ) R, conj (f (conj z)) = f z
  zeros : ∀ z ∈ Metric.ball (x : ℂ) R, f z = 0 ↔ ∃ i, z = (p i : ℂ)
  double : ∀ i j, i ≠ j → p i = p j → (p i : ℂ) ∈ Metric.ball (x : ℂ) R →
    deriv f (p i) = 0
  ode : ∀ z ∈ Metric.ball (x : ℂ) R, f z ≠ 0 → HasDerivAt f (D z * f z) z

structure Solution (p : I → ℝ) (D : ℂ → ℂ) (f : ℂ → ℂ) : Prop where
  hol : Differentiable ℂ f
  mirror : ∀ z, conj (f (conj z)) = f z
  zeros : ∀ z, f z = 0 ↔ ∃ i, z = (p i : ℂ)
  double : ∀ i j, i ≠ j → p i = p j → deriv f (p i) = 0
  ode : ∀ z ∈ upper, HasDerivAt f (D z * f z) z

end FourierGaps.Line
