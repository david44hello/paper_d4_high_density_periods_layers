-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Theorems
public import Layers.Certificate

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


/-- Proposition 4. Given the selected-class inputs, assume translation
boundedness, the unit gap and parallel layers of area at most two.
One occurring class of area at least √3 suffices if its nonzero reciprocal
vectors shorter than one appear only in this class. No positive density
of the selected class is assumed. -/
theorem proposition_four (H : SelectedInputs) {X : Config}
    (hx : Exact X) (D : PlanarLayerDecomp X) (ha : Areas D 2)
    (i : D.Layer) (hi : √3 ≤ area2 (D.basis i)) (he : Exclusive D i) : X.Rigid :=
  selected H hx D ha i hi he

/-- Theorem 1. Given the selected-class and small-area inputs, assume a
translation-bounded unit-gap superposition of parallel layers of area
at most two. The layers are independent orthogonal images and translates
of one lattice. -/
theorem theorem_one (H : SelectedInputs) (J : SmallAreas) {X : Config}
    (hx : Exact X) (D : PlanarLayerDecomp X) (ha : Areas D 2) (h : OneClass D) :
    X.Rigid :=
  theorem1 J (selected H) hx D ha h

/-- Theorem 2. Given the selected-class, small-area and transfer inputs,
allow independent orthogonal placements of one planar lattice with small
linear changes and translations. The area cap of two plus a positive margin
and centered ball density one half precede small displacements. For all
sufficiently small positive parameters, periodic equality forces rigidity
of the displaced configuration. -/
theorem theorem_two (H : SelectedInputs) (J : SmallAreas)
    (G : GapReduction) :
    ∃ ε σ a₀ : ℝ, 0 < ε ∧ 0 < σ ∧ 0 < a₀ ∧
      ∀ X Y : Config, X.HalfDensity → Common σ ε X → X.Displaced Y ε →
      ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison Y a :=
  theorem2 G (layer_compactness Extraction.zExtraction) J (selected H)

/-- Theorem 3 and Section 9. Given the transfer, small-area, short-vector,
and translation-closure inputs, start with area at most two
and require rectangles or the squared-length criterion above area √3.
Centered ball density one half is imposed after small changes of shape
and before small displacements. The uniform comparison for sufficiently
small positive parameters includes rigidity at periodic equality. -/
theorem theorem_three (G : GapReduction) (J : SmallAreas)
    (Z : ShortRigidity) (H : TranslationRigidity) :
    Uniform (Mixture LargeRect) ∧ Uniform (Mixture Criterion) :=
  mixed_energy G J Z H

/-- The general exact mixture with separate short lengths from Section 8. -/
theorem separated_layers (H : SelectedInputs) (J : SmallAreas)
    {X : Config} (hx : Exact X) (D : PlanarLayerDecomp X)
    (ha : Areas D 2) (hs : Separate D) : X.Rigid :=
  separated_exact J H.short (selected H) hx D ha hs

/-- Mixtures of positive scales avoiding the listed ratios in Section 8.4. -/
theorem scaled_layers (H : SelectedInputs) (J : SmallAreas)
    {X : Config} (hx : Exact X) (D : PlanarLayerDecomp X)
    (ha : Areas D 2) {b : Frame2} (hb : LinearIndependent ℝ b)
    (R : ReducedBasis2 (DualLattice2 b)) (hc : ∀ i, ScaledCopy b (D.basis i))
    (hr : AvoidsAreaRatios D R.squares) : X.Rigid :=
  rotated_scaled J H.short (selected H) hx D ha hb R hc hr

/-- Triangular layers of arbitrary positive scales up to area two. -/
theorem triangular_layers (H : SelectedInputs) (J : SmallAreas)
    {X : Config} (hx : Exact X) (D : PlanarLayerDecomp X)
    (ha : Areas D 2) (ht : ∀ i, Triangular (D.basis i)) : X.Rigid :=
  separated_layers H J hx D ha (separate_of_triangular D ha ht)

/-- Section 8.4 for compact families with disjoint sets of short lengths
in the open interval between the two cutoffs. -/
theorem family_energy (H : SelectedInputs) (J : SmallAreas)
    (G : GapReduction) (K : Set Frame2)
    (hk : CompactClasses K) (hs : SeparateClasses K) : Uniform (Mixture (InFamily K)) :=
  classes_energy G Extraction.zExtraction J H.short (selected H) K hk hs

end Layers
