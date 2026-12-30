# Kernel axiom audit

Lean reported dependencies for 24 distinct declarations in 24 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ThreePeriodsSeven.CertCore.certRange0_ok` | 14 | `Classical.choice`, `propext` |
| `ThreePeriodsSeven.CertCore.certRange1_ok` | 15 | `Classical.choice`, `propext` |
| `ThreePeriodsSeven.CertCore.certRange2_ok` | 16 | `Classical.choice`, `propext` |
| `ThreePeriodsSeven.CertCore.certRange3_ok` | 17 | `Classical.choice`, `propext` |
| `ThreePeriodsSeven.CertCore.certRange4_ok` | 18 | `Classical.choice`, `propext` |
| `ThreePeriodsSeven.CertCore.certRange5_ok` | 19 | `Classical.choice`, `propext` |
| `ThreePeriodsSeven.CertCore.checkCert_sound` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThreePeriodsSeven.checkerboard_planarBravais` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThreePeriodsSeven.checkerboard_threePeriods_sqrt7` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThreePeriodsSeven.double_stack_of_bound` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThreePeriodsSeven.exists_obtuse_superbase` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThreePeriodsSeven.first_lower_or_rigid` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThreePeriodsSeven.first_vector_eq1` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThreePeriodsSeven.gram_det_eq_detReal` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThreePeriodsSeven.hermite_three_bounds` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThreePeriodsSeven.high_density_periods_seven` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThreePeriodsSeven.high_density_periods_seven_of_thm1` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThreePeriodsSeven.norm_sq_eq_formReal` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThreePeriodsSeven.periodClosure_seven` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThreePeriodsSeven.period_classification_seven` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThreePeriodsSeven.period_classification_seven_proof` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThreePeriodsSeven.second_gen_seven` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThreePeriodsSeven.superbase_edge_lt` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThreePeriodsSeven.variable_width_sampling` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
