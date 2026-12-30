-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Displacements

/-!
# Quadratic displacement forms
Version 1.00. Extend scalar inequalities to fields with values in a common real Hilbert space.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open scoped InnerProductSpace

abbrev Coeff4 := Fin 4 → Fin 4 → ℝ
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def quad4 (B : Coeff4) (u : Fin 4 → H) : ℝ :=
  ∑ i, ∑ j, B i j * ⟪u i, u j⟫_ℝ

variable {E : Type} [AddCommGroup E]

def displacement (V : Field4 E H) (x v : E) : Fin 4 → H :=
  V (x + v) - V x

def rowForm (B : E → Coeff4) (V : Field4 E H) (x : E) : ℝ :=
  ∑' v, quad4 (B v) (displacement V x v)

def finiteCoercive (B : E → Coeff4) : Prop :=
  ∀ V : Field4 E ℝ, V.support.Finite → 0 ≤ ∑' x, rowForm B V x

def Summable4 (B : E → Coeff4) : Prop :=
  ∀ i j, Summable fun v => B v i j

end FourierGaps
