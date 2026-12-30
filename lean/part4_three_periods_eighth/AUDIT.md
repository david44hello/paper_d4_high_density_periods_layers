# Kernel axiom audit

Lean reported dependencies for 33 distinct declarations in 19 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `HeightTransforms.Section2.minorA_entire_and_strip` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section2.minorA_support` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section2.minorIsubA_entire_and_strip` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section2.minorIsubA_support` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section2.pair_and_triangle_twins` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section3.conorm_form_and_det` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section3.conorm_lt_73` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section3.conorm_triangle_all` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section3.exists_obtuse_superbase` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section3.large_vector_from_conorm` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section3.small_vector_criterion` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section3.verifyCert_sound` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section4.distinct_second_generator` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section4.double_second_generator` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section4.parallelPlaneLattice_of_small_b` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section4.width_b_lt_46` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section4.width_essential_bound` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section4.width_h2_gt_q4` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section5.distinct_final_eighth` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section5.double_stack_eighth` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section5.last_spacing_eighth` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section5.reduced_sign_bounds_eighth` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section5.repeated_area_eighth` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.Section5.repeated_final_eighth` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.checkerboard_parallelPlaneLattice` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.checkerboard_threePeriods_sqrt8` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.eighthLabels2_witness` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.height_theorem` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.highDensityEighth_of_threePeriodsEighth` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.high_density_eighth` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.lattice_triangle_lemma` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.periodClosureEighth` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightTransforms.three_periods_eighth` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
