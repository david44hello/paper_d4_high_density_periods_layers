-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.HermiteTwo
public import FourierGaps.LiftArea
public import FourierGaps.LiftMinimum

/-!
# Volume obstructions for one and two persistent labels
Version 1.00. Integer combinations preserve coherence, so every nonzero
vector in either lifted lattice has length at least one.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Progression
open D4GaussianOptimality
open scoped InnerProductSpace Classical

variable {X : Config} {u : ℝ} {D : Stack X u} (P : Progression D)
    (hu : 0 < u) (ht : X.TranslationBounded) (hg : X.UnitGap)

include hu ht hg in
theorem first_area {x : E4} (hx : P.coherent x) (hne : x ≠ 0) :
    3/4 ≤ u^2 * ‖x‖^2 := by
  have ho : ⟪D.v,x⟫_ℝ = 0 := (hx.1 0).1
  obtain ⟨hi,he⟩ := lifted_length D.unit ho u (u * (((0:ℤ):ℝ) - ⟪P.stepVector,x⟫_ℝ)) hu hne
  rw [← he]
  apply hermite_two _ _ (hi.ne_zero 0) (hi.ne_zero 1) hi
  intro k m
  have h : (k:ℝ) • u • D.v + (m:ℝ) • P.lift x 0 = P.lift ((m:ℝ) • x) k := by
    rw [← lift_vertical, ← lift_zsmul, ← lift_add, zero_add, mul_zero, add_zero]
  change (k:ℝ) • u • D.v + (m:ℝ) • P.lift x 0 ≠ 0 →
    1 ≤ ‖(k:ℝ) • u • D.v + (m:ℝ) • P.lift x 0‖
  rw [h]
  exact P.minimum_lift hu ht hg (coherent_zsmul hx m) _

include hu ht hg in
theorem second_area {x y : E4} (hx : P.coherent x) (hy : P.coherent y)
    (hi : LinearIndependent ℝ ![x,y]) :
    1/2 ≤ u^2 * (‖x‖^2 * ‖y‖^2 - ⟪x,y⟫_ℝ^2) := by
  let B : Frame := ![u • D.v, P.lift x 0, P.lift y 0]
  obtain ⟨hB,he⟩ := lifted_area D.unit (show ⟪D.v,x⟫_ℝ = 0 from (hx.1 0).1)
    (show ⟪D.v,y⟫_ℝ = 0 from (hy.1 0).1) u (u * (((0:ℤ):ℝ) - ⟪P.stepVector,x⟫_ℝ))
    (u * (((0:ℤ):ℝ) - ⟪P.stepVector,y⟫_ℝ)) hu hi
  have hm : MinLength (Set.range (shift B)) 1 := by
    refine ⟨one_pos,?_⟩
    rintro _ ⟨n,rfl⟩
    have hn : shift B n = P.lift ((n 1:ℝ) • x + (n 2:ℝ) • y) (n 0) := by
      rw [shift, Fin.sum_univ_three]
      change (n 0:ℝ) • u • D.v + (n 1:ℝ) • P.lift x 0 + (n 2:ℝ) • P.lift y 0 = _
      rw [← lift_vertical, ← lift_zsmul, ← lift_zsmul, ← lift_add, ← lift_add,
        zero_add, mul_zero, mul_zero, add_zero, add_zero]
    rw [hn]
    exact P.minimum_lift hu ht hg (coherent_add (coherent_zsmul hx _) (coherent_zsmul hy _)) _
  have hh := hermite_three (b := B) hB hm
  change covol B ^ 2 = _ at he
  rw [he] at hh
  linarith only [hh]

end FourierGaps.Progression
