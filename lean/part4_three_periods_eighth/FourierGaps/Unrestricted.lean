-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Assembly

/-!
# The conditional unrestricted consequence of Theorem 2
Version 1.00. Take the constant sequence of all configurations of half-density.
-/
@[expose] public section
noncomputable section
namespace FourierGaps

/-- The open rigidity problem is an explicit premise. Under that premise,
one positive threshold works for all configurations of half-density. -/
theorem unrestricted_of_gap_rigidity
    (h : ∀ Y : Config, Y.TranslationBounded → Y.UnitGap → Y.Rigid) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ X : Config, X.HalfDensity →
      ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a := by
  let C : ℕ → Set Config := fun _ => {X | X.HalfDensity}
  have hg : GapLimits C := fun _ _ _ Y _ _ _ hb hu => h Y hb hu
  obtain ⟨n, a₀, ha, hc⟩ := gap_reduction C (fun _ _ hx => hx) hg
  exact ⟨a₀, ha, hc n le_rfl⟩

end FourierGaps
