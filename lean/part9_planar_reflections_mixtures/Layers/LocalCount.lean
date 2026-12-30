-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Horizontal

@[expose] public section
noncomputable section

namespace Layers.ShortPair
open FourierGaps

/-- Test all finite subsets in a translated unit ball. The larger centered
ball in the horizontal estimate contains every member of such a subset. -/
theorem transverse_local {X : Config} (hx : Exact X) (D : PlanarLayerDecomp X)
    (ha : Areas D 2) : LocalCounts D.transverse := by
  classical
  have data := ImportedZ.PartIIHorizontal.transverse_data_of_unit_gap X hx.1 hx.2 D ha
  obtain ⟨N, hN⟩ := data.local_count
  refine ⟨N, fun c S hS => (Finset.card_le_card ?_).trans (hN (-c))⟩
  intro i hi
  refine Finset.mem_filter.mpr ⟨Set.Finite.mem_toFinset _ |>.mpr ?_, ?_⟩
  · change ‖D.transverse i‖ < 1 + ‖-c‖
    rw [norm_neg]
    exact (norm_le_norm_sub_add (D.transverse i) c).trans_lt (add_lt_add_left (hS i hi) _)
  · simpa only [sub_eq_add_neg] using hS i hi

end Layers.ShortPair
