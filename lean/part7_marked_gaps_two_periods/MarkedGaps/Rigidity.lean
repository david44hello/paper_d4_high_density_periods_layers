-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Parallel
public import MarkedGaps.ExactLimit
public import MarkedGaps.Recovered

/-!
# The geometry of a translated limit
Version 1.10. The square and triangular arc identities recover full simple lattices. The first also recovers the marks.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps
open Real Vanish Planar

theorem square_of_equations {X : Marked} (hx : X.Admissible 1 (1/√2))
    (he : square_arc.Exact X 1) : X.Square :=
  Recovered.square hx square_arc.compact square_arc.ψ_apply (square_arc.null hx zero_lt_one he)
    (square_arc.factor_ne zero_lt_one) (square_arc.marks he) (square_arc.rotation hx.1 he)

/-- At u = 1 and h = 1/√2 the translation closure contains a marked square. -/
theorem square_limit {X : Marked} (hx : X.Admissible 1 (1/√2)) :
    ∃ Y : Marked, X.TranslatedLimit Y ∧ Y.Square := by
  obtain ⟨Y,hl,hy,hm⟩ := square_arc.exact_limit (peak_square hx)
  exact ⟨Y,hl,square_of_equations hy hm⟩

theorem filled_limit {X : Marked} (hp : Peak X 1 (1/√2) (1/2) ∨ Peak X (√3/2) (1/√3) (1/√3/2)) :
    ∃ Y : Marked, X.TranslatedLimit Y ∧ Filled Y := by
  rcases hp with hs|ht
  · obtain ⟨Y,hl,hy,hm⟩ := square_arc.exact_limit hs
    obtain ⟨t,v,w,hv,hw,he,hb⟩ := Recovered.square_filling hy
      square_arc.compact square_arc.ψ_apply (square_arc.null hy hs.positive hm)
      (square_arc.factor_ne hs.positive) (square_arc.marks hm) (square_arc.rotation hy.1 hm)
    exact ⟨Y,hl,t,v,w,hv,hw,Or.inl he,hb⟩
  · obtain ⟨Y,hl,hy,hm⟩ := triangle_arc.exact_limit ht
    obtain ⟨t,v,w,hv,hw,he,hb⟩ := Recovered.triangle_filling hy
      triangle_arc.compact triangle_arc.ψ_apply (triangle_arc.null hy ht.positive hm)
      (triangle_arc.factor_ne ht.positive) (triangle_arc.marks hm) (triangle_arc.rotation hy.1 hm)
    exact ⟨Y,hl,t,v,w,hv,hw,Or.inr he,hb⟩

/-- All of Theorem 3 for a single configuration, without a stationary hypothesis. -/
theorem marked_configuration (u h : ℝ) (hu : 0 < u) (hh : 0 < h) (hh' : h < 1)
    (X : Marked) (hx : X.Admissible u h) :
    π*h*√(1-h^2)/(2*arccos h) ≤ u ∧ (1/√2 ≤ h → 1 ≤ u) ∧
      (u=1 → 1/√2 ≤ h → h=1/√2 ∧ ∃ Y, X.TranslatedLimit Y ∧ Y.Square) := by
  obtain ⟨hl,ht,he⟩ := density hu hh hh' hx
  refine ⟨hl,ht,fun hm hq => ⟨he hm hq,?_⟩⟩
  rw [he hm hq,hm] at hx
  exact square_limit hx

end MarkedGaps
