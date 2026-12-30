-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rotations.Defs
public import Rotations.PartII_Recovery
public import Rotations.PartV_Slots
public import Rotations.PartVI_Transfer
public import Rotations.PartVI_Corollary

/-!
# Main Theorem Statements
Version 1.00. Exact statements of Theorems 1, 2, 3, the two explicit corollaries of
Theorem 2, and the Part VI deterministic marked planar equality Corollary, wired directly
to the proof modules.
-/

@[expose] public section
noncomputable section

namespace RotationsPlanar

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-- **Theorem 1** (Part I). A translation-bounded counting measure on `ℝ⁴` with
the unit Fourier gap that is a superposition of independently rotated (orientation-preserving)
and translated copies of a single planar Bravais lattice of area at most `2` is congruent
to `L = D₄`. -/
theorem theorem_1
    (hY : Input_Y) (hJ : Input_J) (hK : Input_K) (hH : Input_H)
    (X : Config) (hb : X.TranslationBounded) (hg : X.UnitGap)
    (hrot : RotatedCopies X 2) :
    X.Rigid :=
  PartVSlots.theorem_1_proof hY hJ hK hH X hb hg hrot

/-- **Theorem 2, part 1** (Part I). A translation-bounded unit-gap superposition
of planar Bravais layers of individual areas at most `2` is congruent to `D₄` if one layer
has a nonzero horizontal reciprocal vector of length at most `1/√2`. -/
theorem theorem_2_part1
    (hY : Input_Y) (hK : Input_K) (hH : Input_H)
    (X : Config) (hb : X.TranslationBounded) (hg : X.UnitGap)
    (D : PlanarLayerDecomp X) (harea : ∀ l, area2 (D.basis l) ≤ 2)
    (hshort : HasShortReciprocal D (1 / Real.sqrt 2)) :
    X.Rigid :=
  PartIIRecovery.theorem_2_part1_proof hY hK hH X hb hg D harea hshort

/-- **Theorem 2, rectangular corollary** (Part I). In particular, a single
rectangular layer with longer side at least `√2` (including any rectangular layer of area `2`)
suffices for congruence to `D₄`. -/
theorem theorem_2_rectangular
    (hY : Input_Y) (hK : Input_K) (hH : Input_H)
    (X : Config) (hb : X.TranslationBounded) (hg : X.UnitGap)
    (D : PlanarLayerDecomp X) (harea : ∀ l, area2 (D.basis l) ≤ 2)
    (hrect : HasRectangularLongSide D (Real.sqrt 2)) :
    X.Rigid :=
  PartIIRecovery.theorem_2_rectangular_proof hY hK hH X hb hg D harea hrect

/-- **Theorem 2, part 2** (Part I). A translation-bounded unit-gap superposition
of planar Bravais layers of individual areas at most `2` is congruent to `D₄` if one
occurring type of area at least `√3` shares no nonzero reciprocal vector of length `< 1`
with any other occurring type. -/
theorem theorem_2_part2
    (hY : Input_Y) (hK : Input_K) (hH : Input_H)
    (X : Config) (hb : X.TranslationBounded) (hg : X.UnitGap)
    (D : PlanarLayerDecomp X) (harea : ∀ l, area2 (D.basis l) ≤ 2)
    (hiso : HasIsolatedLargeType D) :
    X.Rigid :=
  PartIIRecovery.theorem_2_part2_proof hY hK hH X hb hg D harea hiso

/-- **Theorem 2, disjoint-reciprocal corollary** (Part I). In particular, it
suffices that different occurring types share no nonzero reciprocal vector of length `< 1`
(using companion paper J if all layer areas are strictly below `√3`). -/
theorem theorem_2_disjoint
    (hY : Input_Y) (hJ : Input_J) (hK : Input_K) (hH : Input_H)
    (X : Config) (hb : X.TranslationBounded) (hg : X.UnitGap)
    (D : PlanarLayerDecomp X) (harea : ∀ l, area2 (D.basis l) ≤ 2)
    (hdisj : DisjointShortReciprocals D) :
    X.Rigid :=
  PartIIRecovery.theorem_2_disjoint_proof hY hJ hK hH X hb hg D harea hdisj

/-- **Theorem 3** (Part I & Part VI). There exist absolute `ε, σ, a₀ > 0` such
that for every locally finite density-`1/2` superposition of planar Bravais layers of areas
at most `2 + σ` satisfying either independent `ε`-near-identity linear deformation + rotation
+ translation of one reference planar lattice, or every layer having a nonzero reciprocal
vector of length `≤ 1/√2 + ε`, moving every occurrence by at most `ε` gives a configuration
whose normalized Gaussian energy is at least that of `D₄` for all `0 < a ≤ a₀`, with periodic
equality forcing congruence to `D₄`. -/
theorem theorem_3
    (hG : Input_G) (hY : Input_Y) (hJ : Input_J) (hK : Input_K) (hH : Input_H) :
    ∃ ε σ a₀ : ℝ, 0 < ε ∧ 0 < σ ∧ 0 < a₀ ∧
      ∀ X₀ X : Config, X₀.HalfDensity →
        (PerturbedRotatedCopies X₀ σ ε ∨ AllShortReciprocal X₀ σ ε) →
        X₀.Displaced X ε →
        ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a :=
  PartVITransfer.theorem_3_proof hG hY hJ hK hH

/-- **Corollary** (Part VI). The equality conclusion in companion paper Y Theorem 3 at
`u = 1, h = 1/√2` holds for every deterministic marked planar configuration: the sites form
a translated and rotated unit square lattice and the marks are a common unit factor times
`(-1)^(i+j)` in square coordinates. -/
theorem corollary_marked_planar
    (hY : Input_Y) (hJ : Input_J) (hK : Input_K) (hH : Input_H)
    (ν : Config2) (w : ν.Site → ℂ)
    (hb : ν.TranslationBounded2) (hg : ν.PlanarGap 1)
    (hm : ν.MarkedGap w (1 / Real.sqrt 2)) :
    Config2.IsMarkedSquare ν w :=
  PartVICorollary.corollary_marked_planar_proof hY hJ hK hH ν w hb hg hm

end RotationsPlanar
