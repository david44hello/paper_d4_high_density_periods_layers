-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.LocalCount
public import Layers.Weighted
public import Layers.Multiplier

@[expose] public section
namespace Layers.ShortPair

/-- The full transverse sampling estimates used in the selected-layer proofs. -/
theorem zScalarData : ZScalarData := by
  intro X hx D ha
  have h := weighted hx D ha
  exact ⟨transverse_local hx D ha, h, multiplier D h⟩

end Layers.ShortPair
