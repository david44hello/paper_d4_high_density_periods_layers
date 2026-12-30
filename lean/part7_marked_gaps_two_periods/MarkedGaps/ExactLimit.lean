-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Equations
public import MarkedGaps.Selection

/-!
# Realizing every observation on one translated limit
Version 1.00. A diagonal choice of centers controls an increasing family of local tests for a single configuration.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.Vanish.Arc
open Real

theorem exact_limit {X : Marked} {u h s α : ℝ} (a : Arc h s α) (hp : Peak X u h s) :
    ∃ Y : Marked, X.TranslatedLimit Y ∧ Y.Admissible u h ∧ a.Exact Y u := by
  obtain ⟨ε,hε,he,hv⟩ := Vanish.sequence hp
  obtain ⟨t,ht⟩ := Selection.exists_translations hε he (a.tests u)
    (fun j => hv _ (a.generated _ j))
  exact a.realize hp.admissible t ht

end MarkedGaps.Vanish.Arc
