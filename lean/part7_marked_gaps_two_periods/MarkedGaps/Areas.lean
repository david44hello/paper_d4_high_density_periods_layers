-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Reduced

/-!
# The possible period areas at the unit gap
Version 1.00. Neither primitivity nor any additional periods are assumed.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps
open FourierGaps D4GaussianOptimality

theorem area_dichotomy (cert : Packing.OpenAICertificate)
    {X : Config} (hb : X.TranslationBounded) (hx : X.UnitGap)
    {p q : E4} (hp : IsPeriod X p) (hq : IsPeriod X q)
    (hpos : 0 < area p q) (hle : area p q ≤ 2) :
    area p q = Real.sqrt 3 ∨ area p q = 2 := by
  obtain ⟨_,_,_,_,_,_,h⟩ := PeriodPlane.exists_coordinates hp hq hpos
  obtain ⟨D⟩ := Orbits.exists_decomposition hb h
  rcases Reduced.shapes hx h D cert hle with ht|hs
  · exact Or.inl ht.2.2.2
  · exact Or.inr hs.2.2.2

end MarkedGaps
