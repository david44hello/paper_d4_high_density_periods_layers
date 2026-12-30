-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Assembly
public import Layers.Horizontal
public import Layers.Extraction
public import Layers.TaggedBasis
public import Layers.LensAgreement
public import Layers.AngleAgreement
public import Layers.DiskAgreement
public import Layers.PairAgreement
public import Layers.DerivativeAgreement
public import Layers.Infinitude
public import Layers.Signs
public import Layers.RepeatedGeometry
public import Layers.ScalarData
public import Layers.Certificate
public import Layers.DiskScaling
public import Layers.LongPair
public import Layers.ShortPair
public import Layers.TwoMark
public import Layers.Moving
public import Layers.Joint
public import Layers.Trace
public import Layers.SelectedLimits
public import Layers.KernelGap
public import Layers.WeightLabel
public import Layers.RepeatedSmall
public import Layers.RepeatedBoxes
public import Layers.Middle
public import Layers.SmoothSampling
public import Layers.Shared

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical

namespace ShortPair

theorem complete_calculation (g : LongPair.YGeometry)
    (y : YHalfLens) : ZCalculation where
  boxes := boxes g
  intermediate := intermediate y
  small := small_angle y
  segments := segments y
  radial := radial

end ShortPair


theorem full_scalar_limits : ZScalarLimits :=
  scalar_limits (MarkTests.ZFullSample.of_scalarData ShortPair.zScalarData) ShortPair.zScalarData

theorem full_label_sampling : ZLabelSampling :=
  zLabelSampling ImportedZ.horizontal ShortPair.zScalarData yHalfLens

/-- The two localization tests without reflection losses follow from the same
subdivision used for the scalene case. This includes the right-angle endpoint. -/
theorem repeated_tests : LongPair.YGeometry :=
  LongPair.repeated_geometry Integer.check_eq_true Integer.yAngleBound
    (Integer.yDiskBound Integer.yAngleBound) (Integer.yPairBound Integer.yAngleBound)

theorem repeated_long (h : SelectedInputs) : RepeatedStep false := by
  intro X hX D ha hn i hu hex R hr x y z _ hshape
  have hp : x < y ∧ y = z := by simpa using hshape
  exact long_pair_rigid ImportedZ.horizontal LongPair.zSigns h.slots
    (LongPair.ZIISampling.of_scalarLimits full_scalar_limits zInfinite) repeated_tests
    hX ha hn hu hex R hr hp.1 hp.2

theorem repeated_short : RepeatedStep true := by
  intro X hX D ha hn i hu hex R hr x y z S hshape
  have hp : x = y ∧ y < z := by simpa using hshape
  exact (short_pair_false ImportedZ.horizontal ShortPair.zScalarData ShortPair.z_disks Boundary.zBoundary
    ShortPair.zJointBessel ShortPair.zScalarPairing ShortPair.zPairData
    (ShortPair.complete_calculation repeated_tests yHalfLens)
    hX ha hn hu hex R hr hp.1 hp.2 S.acute).elim

theorem selected (h : SelectedInputs) : SelectedRigidity :=
  selected_of_steps h.short h.isolated (label_estimate full_label_sampling yLensUpper)
    ImportedZ.horizontal
    (sampling_step full_scalar_limits (moving_center yGappedGain) (equal_disks_of_half yHalfLens))
    repeated_short (repeated_long h) Integer.yAngleBound (Integer.yDiskBound Integer.yAngleBound)
    (Integer.yPairBound Integer.yAngleBound) yDerivatives Integer.check_eq_true

/-- Mixed-layer exact rigidity for the two squared-length inequalities
of Section 9, including equality at their upper endpoints. -/
theorem exact_criterion (J : SmallAreas) (Z : ShortRigidity)
    (H : TranslationRigidity) :
    MixedRigidity :=
  mixed_exact J Z H (label_estimate full_label_sampling yLensUpper) (tagged_compactness taggedBasis)

theorem exact_rectangles (J : SmallAreas) (Z : ShortRigidity)
    (H : TranslationRigidity)
    {X : Config} (hx : Exact X) (D : PlanarLayerDecomp X) (ha : Areas D 2)
    (hr : ∀ i, LargeRect (D.basis i)) : X.Rigid :=
  exact_criterion J Z H hx D ha (fun i => criterion_of_largeRect (ha i) (hr i))

/-- Theorem 3, including the more general criterion of Section 9.
Neither assertion uses the selected-class theorem or its finite calculation. -/
theorem mixed_energy (G : GapReduction) (J : SmallAreas)
    (Z : ShortRigidity) (H : TranslationRigidity) :
    Uniform (Mixture LargeRect) ∧ Uniform (Mixture Criterion) := by
  have h := mixed_comparison G Extraction.zExtraction J Z H full_label_sampling yLensUpper taggedBasis
  exact ⟨uniform_rectangles h,h⟩

end Layers
