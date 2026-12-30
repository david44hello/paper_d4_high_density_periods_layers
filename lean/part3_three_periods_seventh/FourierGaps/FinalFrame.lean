-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.TwoPeriods
public import FourierGaps.SignOrder
public import FourierGaps.Wave

/-!
# A basis for the lifted reciprocal lattice
Version 1.00. The last coordinate of the four-frame records the layer number
relative to the central three-dimensional section.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical ComplexConjugate Matrix
variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame} {x y z : E4}

def raiseMode (v : E4) (q : ℝ) (x : E4) (s : ℝ) : E4 := x - (q*s) • v

def modeBasis (v : E4) (q : ℝ) (x y z : E4) (a c t : ℝ) : Basis4 :=
  ![q • v, raiseMode v q x a, raiseMode v q y c, raiseMode v q z t]

def binaryPlane (x y : E4) : Set E4 :=
  {p | ∃ i j : ℤ, p = (i:ℝ) • x + (j:ℝ) • y}

def gramTwo (x y : E4) := ‖x‖^2 * ‖y‖^2 - ⟪x,y⟫_ℝ^2

def NormalIndex (v x y z ξ : E4) :=
  ⟪ξ,v⟫_ℝ = 0 ∧ ⟪ξ,x⟫_ℝ = 0 ∧ ⟪ξ,y⟫_ℝ = 0 ∧ ⟪ξ,z⟫_ℝ = 1

namespace DoubleStack
variable (P : DoubleStack D b)

def signal (x : E4) (t : ℝ) : Prop :=
  x ∈ spectrum3 D.v b ∧ ∀ n i, P.seq x i n = P.seq x i 0 * freq t (n:ℂ)

def sameSign (x : E4) : Prop :=
  x ∈ spectrum3 D.v b ∧ ∃ r : ℂ, (r = 1 ∨ r = -1) ∧
    ∀ n, P.seq x true n = r * P.seq x false n

def aligned (x : E4) : Prop :=
  x ∈ spectrum3 D.v b ∧ ∀ n, P.seq x true n = P.seq x false n

end DoubleStack
end FourierGaps
