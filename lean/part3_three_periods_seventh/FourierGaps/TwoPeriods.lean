-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.TwoLabels
import all FourierGaps.ShortestLabel

/-!
# Two short independent labels for a stack with a common horizontal lattice
Version 1.00. Both height cases give the same reduced basis. The phase arguments
for the last reciprocal label can start with that basis.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical ComplexConjugate Matrix
variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame} {x y z : E4}

namespace DoubleStack
variable (P : DoubleStack D b)

include P in
theorem two_labels (hu : 2 ≤ u) (hu' : u ≤ Real.sqrt 6) (ht : X.TranslationBounded)
    (hg : X.UnitGap) : ∃ x y z, ReducedThree D.v u (reciprocal D.v b) x y z := by
  have hu0 : 0 < u := by linarith only [hu]
  have hu6 := pow_le_pow_left₀ hu0.le hu' 2
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)] at hu6
  obtain ⟨x,hx,hm,hb⟩ := Progression.shortest_in_spectrum P.normal
  rw [P.volume] at hb
  have he := (le_div_iff₀ (by positivity : 0 < (2*u)^2)).mp hb
  have h1 := (twin_rates (u := u) (b := ‖x‖) hu hu' (by linarith only [he])).1
  have h2 := P.first_lower hu hu6 ht hg hx (norm_pos_iff.mp hm.1)
  obtain ⟨hr,hv,hb',_⟩ := reciprocal_frame P.normal
  rw [← hb'] at hx hm
  rw [P.volume,← one_div] at hv
  exact ⟨x,second_short hu hu6 hr hv hx hm h2 h1⟩

end DoubleStack

/-- The remaining three-period assertion, with the two grids and the reduced
reciprocal basis already constructed. -/
def LastDirection : Prop :=
  ∀ {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}, DoubleStack D b →
    2 ≤ u → u ≤ Real.sqrt 6 → X.TranslationBounded → X.UnitGap →
    ∀ x y z, ReducedThree D.v u (reciprocal D.v b) x y z → X.Rigid

theorem periods_from_last (H : LastDirection) : Proposition4 := by
  intro X u hu hu' hp ht hg
  obtain ⟨D,b,⟨P⟩⟩ := double_stack hu hu' hp ht hg
  obtain ⟨x,y,z,h⟩ := P.two_labels hu hu' ht hg
  exact H P hu hu' ht hg x y z h

end FourierGaps
