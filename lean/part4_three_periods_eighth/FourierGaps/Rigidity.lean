-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Centered
public import FourierGaps.Star
public import FourierGaps.StrainLimit
public import FourierGaps.Neighbors
public import D4GaussianOptimality.Proofs.MatchedCharts

/-!
# Rigidity from the matched stars
Version 1.00. Exact edge lengths follow from zero strain, and local matches supply the frames.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter

theorem rigid_from_matched_stars {X : Config} (hd : X.HalfDensity)
    (hstar : ∀ i : X.Site, (∀ j : X.Site, j ≠ i → Real.sqrt 2 ≤ dist (X.pos i) (X.pos j)) ∧
      MatchedStar (1 / 1000000) 0 (Set.range X.pos) (X.pos i)) : X.Rigid := by
  have hinj : Function.Injective X.pos := by
    intro i j he
    by_contra hn
    have h := (hstar i).1 j (Ne.symm hn)
    rw [he, dist_self] at h
    exact (not_le.mpr (by positivity : 0 < Real.sqrt 2)) h
  obtain ⟨r, hr⟩ := hd.eventually_window_card_ge_25.exists
  obtain ⟨x, _⟩ := Finset.card_pos.mp (show 0 < (X.window r).card by omega)
  have h : ∀ p ∈ Set.range X.pos, MatchedStar (1 / 1000000) 0 (Set.range X.pos) p := by
    rintro _ ⟨i, rfl⟩
    exact (hstar i).2
  obtain ⟨ch⟩ := chart_of_matched_stars (P := Set.range X.pos) ⟨_, x, rfl⟩ h
  obtain ⟨g, hg⟩ := rigid_of_unit_root_edges (by norm_num) (by norm_num) ch (by
    intro v hv q hq
    have h' := ch.root_edge_bound v hv q hq
    exact le_antisymm (by simpa using h'.2) (by simpa using h'.1))
  have hex (i : X.Site) : ∃ v : D4, X.pos i = g v.val := by
    obtain ⟨v, hv, he⟩ := (Set.ext_iff.mp hg _).mp (Set.mem_range_self i)
    exact ⟨⟨v, hv⟩, he.symm⟩
  choose f hf using hex
  have hb : Function.Bijective f := by
    constructor
    · intro i j he
      exact hinj (by rw [hf i, hf j, he])
    · intro v
      obtain ⟨i, hi⟩ := (Set.ext_iff.mp hg _).mpr (Set.mem_image_of_mem g v.property)
      exact ⟨i, Subtype.ext (g.injective ((hf i).symm.trans hi))⟩
  exact ⟨g, Equiv.ofBijective f hb, hf⟩

/-- The exact equality assertion of the signed estimate. -/
theorem chartRigidity : ChartRigidity := by
  refine ⟨1 / 10000000, by norm_num, ?_⟩
  intro θ hθ hsmall X P hd hb hs
  exact rigid_from_matched_stars hd (fun i => star_at_site hd hθ hsmall i
    (centered_good P hd hb hs i))

end FourierGaps
