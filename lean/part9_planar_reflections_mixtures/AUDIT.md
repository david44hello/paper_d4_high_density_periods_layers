# Kernel axiom audit

Lean reported dependencies for 26 distinct declarations in 26 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Layers.Extraction.zExtraction` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.ImportedZ.horizontal` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.Integer.check_eq_true` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.Integer.visit_report` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.LongPair.zSigns` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.LongPair.zVerification` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.ShortPair.zScalarData` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.Witnesses.energyD4_pos` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.Witnesses.energyD4_summable` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.common_reference` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.exact_criterion` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.exact_rectangles` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.family_energy` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.full_label_sampling` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.mixed_energy` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.proposition_four` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.repeated_tests` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.sampling_step` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.scaled_layers` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.scalene_contradiction` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.separated_layers` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.taggedBasis` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.theorem_one` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.theorem_three` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.theorem_two` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Layers.triangular_layers` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
