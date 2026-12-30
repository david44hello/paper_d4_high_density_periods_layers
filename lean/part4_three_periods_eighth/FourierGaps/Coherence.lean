-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Persistence
public import FourierGaps.HermiteEquality

/-!
# Common horizontal labels and their lifts
Version 1.00. Use the difference between two consecutive offsets as a single
candidate translation. Coherent labels pair integrally with the defects of this progression.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical

def reciprocal (v : E4) (b : Frame) : Frame :=
  if h : NormalFrame v b then fullTail (dualBasis4 (halfPeriod v b) h.independent) else 0

def extend4 (w : E4) (b : Frame) : Basis4 := Fin.cons w b

namespace Progression
variable {X : Config} {u : ℝ} {D : Stack X u} (P : Progression D)

def point (n : ℤ) := D.p (P.e n)

def stepVector := P.point 1 - P.point 0

def defect (n : ℤ) := P.point n - P.point 0 - (n:ℝ) • P.stepVector

def coherent (y : E4) : Prop :=
  P.common y ∧ ∀ n, ∃ k : ℤ, ⟪P.defect n, y⟫_ℝ = k

def lift (y : E4) (k : ℤ) :=
  y + (u * ((k:ℝ) - ⟪P.stepVector,y⟫_ℝ)) • D.v

def commonBasis : Prop :=
  ∃ b : Frame, (∀ n, P.labels n = Set.range (shift b)) ∧
    ∀ i, ‖b i‖ ^ 2 < 1 - u ^ 2 / 16

theorem step_height : ⟪D.v,P.stepVector⟫_ℝ = 1/u := by
  rw [stepVector,inner_sub_right]
  change D.height (P.e 1) - D.height (P.e 0) = 1/u
  rw [P.heights,P.heights,Int.cast_one,Int.cast_zero,zero_div,add_zero,add_sub_cancel_left]

theorem defect_horizontal (n : ℤ) : ⟪D.v,P.defect n⟫_ℝ = 0 := by
  rw [defect,inner_sub_right,inner_sub_right,real_inner_smul_right,step_height]
  change D.height (P.e n) - D.height (P.e 0) - _ = 0
  rw [P.heights,P.heights,Int.cast_zero]
  ring

end Progression
end FourierGaps
