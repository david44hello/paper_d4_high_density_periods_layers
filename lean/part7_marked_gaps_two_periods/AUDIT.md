# Kernel axiom audit

Lean reported dependencies for 45 distinct declarations in 45 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `FourierGaps.stable_tail` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.AngleResidual.residual_le` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.ArcFTC.exists_weight` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.AverageError.weighted_of_limit` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.BallPassage.rigid_of_vague_translate` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Bessel.half` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Bessel.joint` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Boxes.certificate` | 32 | None |
| `MarkedGaps.Cardinal.filling` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.FieldSupport.common_frequency` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Geometry.regions` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Horizontal.coefficient` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Joint.sector_estimate` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Law.matches_ae` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Lifting.lift` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.MeanSquare.vanishes_of_residual` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Orbits.exists_decomposition` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Packing.intensity_bound` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.PeriodPlane.exists_coordinates` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Planar.density` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Planar.square_concentration` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Projections.one` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Projections.three` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Recovered.square` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Reduced.contact` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Spectral.classify` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Spectral.real_gains` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Square.square_endpoint` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.SquareExample.square_example` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.ThreeLabels.exact_estimates` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Triangle.triangle_endpoint_of_inv_sq` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Vanish.Arc.exact_limit` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.Vanish.square_sequence` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.WeakLimit.exists_localLimit` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.WindowBump.exists_window` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.area_dichotomy` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.checkerboard_rigidity` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.filled_limit` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.gaussian_comparison` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.gaussian_of_rigidity` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.marked_gap` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.periods_pass` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.square_limit` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.stationary_square` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedGaps.triangle_peak` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
