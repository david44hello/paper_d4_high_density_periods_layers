-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Applications
public import FourierGaps.DoubleStack

/-!
# Target statements and auxiliary definitions

*Determinants of height transforms and three periods in the four-dimensional
Gaussian problem* (version 1.00).

All definitions referenced by the compared statements live in
`D4GaussianOptimality.Foundation`, in the exact order of `RegistryChallenge.lean`.
-/
@[expose] public section
noncomputable section
namespace HeightTransforms

open D4GaussianOptimality FourierGaps Real
open scoped InnerProductSpace

/-- **Section 3 Consequence:** For `√6 ≤ u ≤ √8`, a translation-bounded unit-gap
configuration with three horizontal periods of covolume `2u` has heights forming
two arithmetic progressions of step `1 / q = 2 / u` (allowing coincidence). -/
def ForcingTwoProgressions : Prop :=
  ∀ (X : Config) (u : ℝ), Real.sqrt 6 ≤ u → u ≤ Real.sqrt 8 →
    X.TranslationBounded → X.UnitGap →
  ∀ (I : Type) (p : I → E4) (b : Frame) (e : I × (Fin 3 → ℤ) ≃ X.Site) (v : E4),
    NormalFrame v b → covol b = 2 * u →
    (∀ i m, X.pos (e (i, m)) = p i + shift b m) →
    HeightProgressions (fun i => ⟪v, p i⟫_ℝ) 2 (2 / u)

end HeightTransforms
