# Reading the proofs
<!-- Version 1.10. Locate the shared definitions and distinguish them from the proofs using them. -->

The four principal statements in [Results.lean](Layers/Results.lean) use the hypotheses listed below. [Shared.lean](Layers/Shared.lean) gives their types. [Theorems.lean](Layers/Theorems.lean) combines these inputs with the proved results. Each input is a proposition in Lean. The comparison statements specify all hypotheses. Comments on intermediate lemmas describe their use and sometimes omit conditions. The Lean type below each comment gives the exact claim.

## Start with Section 9

[Shared.lean](Layers/Shared.lean) models a locally finite counting measure by an occurrence type and a position function. The unit gap is tested on compactly supported Schwartz functions in the open unit ball, at frequency in cycles. Congruence requires an isometry and a bijection of occurrences. A common orthogonal map places the layers parallel to any fixed two-plane. The same file defines the congruence of two planar lattices, the label test and the density condition. [Definitions.lean](Layers/Definitions.lean) proves that congruence is an equivalence relation and states the exact rigidity properties for mixtures.

[Rigidity.lean](Layers/Rigidity.lean) restricts the infimum to layers with area strictly above the square root of three. A witness for both upper bounds suffices in each of these layers. Only layers carrying the chosen reciprocal vector contribute to its effective coefficient. The area cap applies to every layer, including smaller carriers. When such a large layer exists and the short-vector case has been excluded, [Mixed.lean](Layers/Mixed.lean) derives a linear estimate from the lens ratio and forces an approximating sequence with squared lengths tending to one half. [Tagged.lean](Layers/Tagged.lean) recovers the limiting label. [Rectangles.lean](Layers/Rectangles.lean) allows an orthogonal generating basis different from the one used to enumerate sites.

## Selected layers and reflections

The short-vector list and reciprocal-vector estimate for rectangles in [Geometry.lean](Layers/Geometry.lean) follow Part III and Theorem 2 of Z. The predicate `Exclusive` concerns actual nonzero reciprocal vectors of length strictly below one. The predicate `Short` asks whether some nonzero reciprocal vector has squared length at most one half.

[Branches.lean](Layers/Branches.lean) splits the selected class by reduced lengths. [Symmetry.lean](Layers/Symmetry.lean) proves that one shared short label fixes the type for an equilateral shape. [LongPair.lean](Layers/LongPair.lean) treats paths and cycles. [ShortPair.lean](Layers/ShortPair.lean) uses the four directed labels, normalizes the two aggregated measures and proves the second-moment comparison with compressed contractions. The proof assumes no unweighted Fourier gap on the selection.

For a strictly ordered triangle, [Selection.lean](Layers/Selection.lean) removes the constant weight on the selected class. [Roles.lean](Layers/Roles.lean) transfers the three scalar identities to the unitary matrices built in [Marks.lean](Layers/Marks.lean). The error estimate averages over eight sign choices. [Sampling.lean](Layers/Sampling.lean) and [MarkTests.lean](Layers/MarkTests.lean) prove the matrix comparisons from scalar data. The relative product is U times the adjoint of V. [Assembly.lean](Layers/Assembly.lean) applies the overlap estimates and the sector bound.

[Scalene.lean](Layers/Scalene.lean) combines the angle enclosures, the rounded gains and both endpoint exclusions. It uses the same angular errors in the finite comparison and in the limiting loss. The proof of the finite calculation compares an optimized recurrence with the integer recurrence and joins the successful subtrees. The analytic soundness argument is independent of the arithmetic evaluation.

## Limits and examples

[Compactness.lean](Layers/Compactness.lean) removes the displacements, bounds areas and recovers the undistorted bases using [Rebase.lean](Layers/Rebase.lean). [Limits.lean](Layers/Limits.lean) proves that orthogonal congruence survives a convergent change of basis. [Persistence.lean](Layers/Persistence.lean) keeps both reciprocal length bounds for limiting areas strictly above the cutoff. [Transfer.lean](Layers/Transfer.lean) applies the Gaussian reduction. [Families.lean](Layers/Families.lean) treats compact families by subsequences of representatives and proves the scale-ratio and triangular examples.

## External hypotheses

| Paper and location | Lean names and use |
| --- | --- |
| G, *Fourier gaps and high-density crystallization for the four-dimensional Gaussian core model*, Theorem 2 | `FourierGaps.GapReduction` transfers classification of translation-bounded unit-gap limits to a uniform energy result. |
| H, *One regular ball forces global rigidity at a Fourier gap in four dimensions*, Theorem 2, as used in Z II | `TranslationRigidity` is the consequence for a rigid member of the translation closure. |
| J, *High-density Gaussian crystallization from planar projections in four dimensions*, Sections 2–5 | `SmallAreas` classifies the case with all areas at most the square root of three. |
| Z, *Independent rotations of planar lattices and high-density Gaussian energy in four dimensions*, Theorem 2 and Part II | `ShortRigidity` and `TypeRigidity` are the two alternatives for a short vector or an isolated large type. K, *High-density Gaussian optimality of the four-dimensional checkerboard on parallel lines and planes*, Part II, enters Z's recovery argument. |
| Z, Parts II and V with Y IV | `LongPair.ZV` gives two bounds on the layers of a cycle of shared longer directions. The single bound uses Z II.1–2 and Y IV test 1 as invoked in Z V.3. The double bound is Z V.2 (1). The proof here establishes the required label and pair gaps before applying them. |

Proposition 4 takes the two alternatives of Z and its cycle results as the fields of `SelectedInputs`. Theorem 1 adds J. Theorem 2 takes these inputs and G. Theorem 3 has a separate proof using G, J, the short-vector alternative of Z and H. Its proof does not use the reflected-layer classification.

## Companion arguments proved in this library

[CycleVerification.lean](Layers/CycleVerification.lean) proves the numerical exclusion following the cycle sampling bounds in Z V. Its [interval calculation](Layers/Cycle/Check.lean) is separate from the subdivision in Section 6. The triangular estimate then compares a linear increase of the excess with a quadratic loss.

[TaggedBasis.lean](Layers/TaggedBasis.lean) centers an occurrence in each tagged layer and proves the layer survives along a subsequence. [TaggedGap.lean](Layers/TaggedGap.lean) keeps the gap when passing to the limit. These arguments justify the compactness step used for Theorem 3.

The [horizontal argument](Layers/Horizontal.lean) uses planar Poisson summation and compactly supported Fourier tests as in Z II. Under translation boundedness, the unit gap and the layer area bound of two, [Weighted.lean](Layers/Weighted.lean) proves a sampling isometry for smooth tests compactly supported in open regions of diameter at most one. It deduces the finite sampling inequality on those regions. [Multiplier.lean](Layers/Multiplier.lean) proves positivity and contractivity for smooth radial multipliers with values in [0, 1] supported inside disks of radius 0 < s ≤ 1/2. [ScalarData.lean](Layers/ScalarData.lean) collects these results. [SmoothSampling.lean](Layers/SmoothSampling.lean) constructs the sampling map and derives its smooth product, diagonal and finite adjoint formulas. [Infinitude.lean](Layers/Infinitude.lean) uses a Vandermonde argument to rule out a finite nonempty family of distinct transverse positions with a unimodular mark and a gap of positive radius.

[Signs.lean](Layers/Signs.lean) propagates signs along paths with no cycle. [Middle.lean](Layers/Middle.lean) verifies the intermediate-radius and circular segment inequalities used in Z IV. [RepeatedSmall.lean](Layers/RepeatedSmall.lean) proves the small-angle estimate. [RepeatedBoxes.lean](Layers/RepeatedBoxes.lean) proves the large-gap reduction. [Extraction.lean](Layers/Extraction.lean) derives the diagonal extraction of Z VI using an eventual area bound of eight.

The planar estimates follow Y, *Marked Fourier gaps in the plane and the four-dimensional checkerboard with two periods*, Parts II, IV and VI. The proofs under [Prior](Layers/Prior) supply circle averages, disk areas, angle rounding and the triangular comparisons. [LensAgreement.lean](Layers/LensAgreement.lean), [AngleAgreement.lean](Layers/AngleAgreement.lean), [DiskAgreement.lean](Layers/DiskAgreement.lean), [PairAgreement.lean](Layers/PairAgreement.lean) and [DerivativeAgreement.lean](Layers/DerivativeAgreement.lean) apply them to the formulas of this paper. [RepeatedGeometry.lean](Layers/RepeatedGeometry.lean) uses the subdivision of Section 6 with zero loss to localize the repeated-length cases. It includes the right-angle endpoint separately.

[WeightLabel.lean](Layers/WeightLabel.lean) proves the single-label sampling statement at all the lengths needed in Section 9. [Moving.lean](Layers/Moving.lean) restricts a measure to the exterior of an open disk before applying the gapped estimate. [SelectedLimits.lean](Layers/SelectedLimits.lean) constructs simultaneous scalar limits from full scalar sampling. [TwoMark.lean](Layers/TwoMark.lean) specializes the resulting matrix estimates to the repeated longer pair. [Windows.lean](Layers/Windows.lean), [Boundary.lean](Layers/Boundary.lean), [Joint.lean](Layers/Joint.lean), [KernelGap.lean](Layers/KernelGap.lean) and [Trace.lean](Layers/Trace.lean) handle the window selection, relative boundary argument, orthogonality and trace limits used by the repeated shorter pair. The open-disk upper lens estimate is proved in [Sector.lean](Layers/Sector.lean).

Y and J use Theorem 1.1 of *A sharp Fourier certificate for planar circle packing* (September 23, 2026). This is a mathematical citation through the earlier papers. The library imports no code from that source. The formalization makes no claim about arbitrary configurations outside the stated classes.

## Checking the results

The dependency audit takes each declaration in [the map](CLAIM_MAP.tsv) and asks Lean which axioms it uses. Comparator separately elaborates the challenge and the solution. It compares the types and definitions behind each target and checks the exported proofs. The additional kernels requested by the paranoid command include nanoda, which checks the exported declarations independently of Lean. These procedures check the formal statements. The correspondence to the printed text is described above.
