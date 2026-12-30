-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ShortestLabel
public import FourierGaps.LiftRigidity
public import FourierGaps.LiftDimensions
public import FourierGaps.Lifts

/-!
# From a common shortest label to a common basis
Version 1.10. The two further common generators are constructed in CommonBasis.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical

variable {X : Config} {u : ℝ} {D : Stack X u}

structure InitialLabel (P : Progression D) (x : E4) : Prop where
  nonzero : x ≠ 0
  coherent : P.coherent x
  shortest : ∀ n, MinLength (P.labels n) ‖x‖
  upper : 2 * u ^ 2 * ‖x‖ ^ 6 ≤ 1
  short : ‖x‖ ^ 2 < 1 - u ^ 2 / 8
  lower : 3 / 4 ≤ u ^ 2 * ‖x‖ ^ 2

theorem initial_label (P : Progression D) (hu : 0 < u) (hu' : u < 2)
    (ht : X.TranslationBounded) (hg : X.UnitGap) :
    ∃ x : E4, InitialLabel P x := by
  obtain ⟨x,hx,h,hmin,hb,hs⟩ := P.first_label hu hu' ht hg
  exact ⟨x,hx,h,hmin,hb,hs,P.first_area hu ht hg h hx⟩

def CommonGenerators : Prop :=
  ∀ {X : Config} {u : ℝ} {D : Stack X u} (P : Progression D),
    1 ≤ u → u < 2 → X.TranslationBounded → X.UnitGap →
      ∀ x : E4, InitialLabel P x → P.commonBasis

theorem layers_from_generators (h : CommonGenerators) : Proposition3 := by
  intro X u hu hu' hl ht hg
  obtain ⟨D⟩ := Stack.varying hu hl ht hg
  obtain ⟨P⟩ := D.progression hu hu' ht hg
  obtain ⟨x,hx⟩ := initial_label P hu hu' ht hg
  exact P.rigid hu ht hg (h P (P.density_lower hu ht hg) hu' ht hg x hx)

end FourierGaps
