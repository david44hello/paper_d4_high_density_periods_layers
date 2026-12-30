<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization of version 1 of the paper.** This folder assembles six independently verified Lean 4 subprojects (`part3_three_periods_seventh/`, `part4_three_periods_eighth/`, `part6_planar_projections/`, `part7_marked_gaps_two_periods/`, `part8_planar_rotations/`, and `part9_planar_reflections_mixtures/`) covering **Parts 3, 4, 6, 7, 8, and 9** of version 1 of the paper (23 compared declarations in total: 3 unconditional and 20 conditional on explicit typed hypotheses), with no custom axioms and no external computer checks assumed (every finite certificate used inside these six parts is checked inside the Lean 4 kernel). **Missing results:** **Parts 1–2, Part 5, and Parts 10–40 of version 1 of the paper (34 of the 40 parts) are not formalized in this folder.** Within Parts 3, 4, 6, 7, 8, and 9, no proof step of those six parts is assumed, while cited companion and prior results (including the planar circle-packing Fourier certificate, the Fourier-gap reduction to Gaussian optimality, one-regular-ball rigidity, the parallel-planes classification, and inter-part dependencies passed as explicit typed records) are taken as explicit theorem hypotheses and are not proved inside each standalone subproject. The unrestricted high-density Gaussian conjecture and the unrestricted classification of unit-gap counting measures remain open mathematically.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all six subprojects' proofs (v4.37.1). | Passed (all six subprojects) |
| nanoda | An independent proof checker verified the exported proofs of all six subprojects. | Passed (all six subprojects) |
| Comparator | The proved theorems in each subproject match its independent `RegistryChallenge.lean` statements (23 declarations total). | Passed (all six subprojects) |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_d4_high_density_periods_layers/
<!-- LIVE-LINKS-END -->

# At High Density, the Torquato–Stillinger (2008) 4D Gaussian Crystallization Conjecture Holds Across Selected Multi-Period, Planar, and Varying Bravais-Layer Classes

Theorem numbers as in version 1 of the paper.

Copyright (C) Dave Goel 2026--now. All rights reserved. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).

The paper's link and release details are on the [front page of this repository](../README.md).

## What Is Formalized and What Is Not

Version 1 of the paper consists of forty self-contained parts (Parts 1–40), each using local theorem and equation numbering. This folder provides verified Lean 4 proofs for **six of the forty parts (Parts 3, 4, 6, 7, 8, and 9)** via six standalone subprojects, totaling 23 compared declarations (3 unconditional, 20 conditional on explicit typed hypotheses, no custom axioms, no external computer checks assumed):

- **Formalized — Part 3 (`part3_three_periods_seventh/`, 2 compared declarations: 0 unconditional, 2 conditional):** Three independent periods through the seventh reciprocal shell (`2u <= 2 sqrt(7)`). Covers Part 3 Theorem 1 (`ThreePeriodsSeven.period_classification_seven`) and Theorem 2 (`ThreePeriodsSeven.high_density_periods_seven`), conditional on the explicit typed hypotheses for the parallel-planes Bravais classification and (for Theorem 2) the Fourier-gap reduction; the finite variable-width sampling certificate is checked directly inside the Lean kernel.
- **Formalized — Part 4 (`part4_three_periods_eighth/`, 4 compared declarations: 2 unconditional, 2 conditional):** Determinants of height transforms and three independent periods through the eighth shell (`2u <= 2 sqrt(8)`). Covers the Section 2 Height Theorem (`HeightTransforms.height_theorem`, unconditional), the Section 3 Lattice Triangle Lemma (`HeightTransforms.lattice_triangle_lemma`, unconditional, with its 24,003-box finite integer check verified inside the Lean kernel), and Part 4 Theorems 1–2 (`HeightTransforms.three_periods_eighth`, `HeightTransforms.high_density_eighth`, conditional on the explicit typed parallel-planes classification hypothesis).
- **Formalized — Part 6 (`part6_planar_projections/`, 3 compared declarations: 0 unconditional, 3 conditional):** High-density Gaussian crystallization from planar projections. Covers Part 6 Theorems 1–3 (`PlanarProj.theorem1`, `PlanarProj.theorem2`, `PlanarProj.theorem3`), conditional on the explicit typed hypotheses for the planar circle-packing Fourier certificate, the Fourier-gap reduction, and one-regular-ball rigidity.
- **Formalized — Part 7 (`part7_marked_gaps_two_periods/`, 3 compared declarations: 1 unconditional, 2 conditional):** Marked Fourier gaps in the plane and two independent periods of area at most 2. Covers Part 7 Theorem 3 (`MarkedGaps.marked_gap`, unconditional, with its finite box-subdivision certificate verified inside the Lean kernel) and Part 7 Theorems 1–2 (`MarkedGaps.checkerboard_rigidity`, `MarkedGaps.gaussian_comparison`, conditional on the explicit typed hypotheses for the planar circle-packing certificate, parallel-plane classification, one-regular-ball rigidity, and—for Theorem 2—the Fourier-gap reduction).
- **Formalized — Part 8 (`part8_planar_rotations/`, 7 compared declarations: 0 unconditional, 7 conditional):** Independent rotations of planar lattices. Covers Part 8 Theorem 1 (`RotationsPlanar.theorem_1`), Theorem 2 (`RotationsPlanar.theorem_2_part1`, `RotationsPlanar.theorem_2_rectangular`, `RotationsPlanar.theorem_2_part2`, `RotationsPlanar.theorem_2_disjoint`), Theorem 3 (`RotationsPlanar.theorem_3`), and the Part VI marked planar equality Corollary (`RotationsPlanar.corollary_marked_planar`), conditional on five explicit typed prior/companion-result hypotheses; the Part V integer enclosure certificate is verified inside the Lean kernel.
- **Formalized — Part 9 (`part9_planar_reflections_mixtures/`, 4 compared declarations: 0 unconditional, 4 conditional):** Independent reflections and mixtures of planar lattices. Covers Part 9 Theorems 1–3 (`Layers.theorem_one`, `Layers.theorem_two`, `Layers.theorem_three`) and Proposition 4 (`Layers.proposition_four`), conditional on explicit typed companion/prior-part hypotheses; the Section 6 integer subdivision certificate (4,385 visits) is verified inside the Lean kernel.
- **Not formalized in this folder — Parts 1–2, Part 5, and Parts 10–40 (34 of the 40 parts):** Small periodic motifs of up to seven translates and three independent periods below covolume four / growing-motif estimates (Parts 1–2), three independent periods through volume six and phase rigidity (Part 5), varying planar lattices with a common reciprocal vector and parallel arithmetic progressions (Parts 10–12), Fourier lines, half-space determination, patch counts, periodic layers and finite coset replacements, short character sums, algebraic-curve and positive tempered recovery on planes, and saturated-layer checkerboard rigidity (Parts 13–30), and stacks of three-dimensional Bravais layers across fixed, varying, and distinct affine hyperplane directions (Parts 31–40) are **not formalized in this folder**.

## Statement Map (Version 1 Local Part Numbering)

| Version 1 part & result | Subdirectory | Lean declaration | Scope |
| --- | --- | --- | --- |
| Part 3, Theorem 1 (three periods through seventh shell) | [`part3_three_periods_seventh/`](part3_three_periods_seventh/README.md) | `ThreePeriodsSeven.period_classification_seven` | Conditional on parallel-planes Bravais classification (`PlanarBravaisClassification`). |
| Part 3, Theorem 2 (high-density Gaussian comparison) | [`part3_three_periods_seventh/`](part3_three_periods_seventh/README.md) | `ThreePeriodsSeven.high_density_periods_seven` | Conditional on `PlanarBravaisClassification` and `GapReduction`. |
| Part 4, Section 2 Height Theorem | [`part4_three_periods_eighth/`](part4_three_periods_eighth/README.md) | `HeightTransforms.height_theorem` | Unconditional (Mathlib only). |
| Part 4, Section 3 Lattice Triangle Lemma | [`part4_three_periods_eighth/`](part4_three_periods_eighth/README.md) | `HeightTransforms.lattice_triangle_lemma` | Unconditional (24,003-box check verified in Lean kernel). |
| Part 4, Theorem 1 (three periods through eighth shell) | [`part4_three_periods_eighth/`](part4_three_periods_eighth/README.md) | `HeightTransforms.three_periods_eighth` | Conditional on parallel-planes classification (`K_PartII_Planes`). |
| Part 4, Theorem 2 (high-density Gaussian comparison) | [`part4_three_periods_eighth/`](part4_three_periods_eighth/README.md) | `HeightTransforms.high_density_eighth` | Conditional on `K_PartII_Planes`. |
| Part 6, Theorem 1 (local planar projection bound) | [`part6_planar_projections/`](part6_planar_projections/README.md) | `PlanarProj.theorem1` | Conditional on `PlanarPackingCert`, `GapReduction`, `OneBallRigidity`. |
| Part 6, Theorem 2 (coincident planar layers) | [`part6_planar_projections/`](part6_planar_projections/README.md) | `PlanarProj.theorem2` | Conditional on `PlanarPackingCert`, `GapReduction`, `OneBallRigidity`. |
| Part 6, Theorem 3 (larger-intensity lattice projections) | [`part6_planar_projections/`](part6_planar_projections/README.md) | `PlanarProj.theorem3` | Conditional on `PlanarPackingCert`, `GapReduction`, `OneBallRigidity`. |
| Part 7, Theorem 1 (two-period rigidity, area `<= 2`) | [`part7_marked_gaps_two_periods/`](part7_marked_gaps_two_periods/README.md) | `MarkedGaps.checkerboard_rigidity` | Conditional on planar packing certificate, parallel-plane rigidity, and one-ball rigidity. |
| Part 7, Theorem 2 (two-period Gaussian stability) | [`part7_marked_gaps_two_periods/`](part7_marked_gaps_two_periods/README.md) | `MarkedGaps.gaussian_comparison` | Conditional on Theorem 1 inputs plus Fourier-gap reduction. |
| Part 7, Theorem 3 (marked planar Fourier gap) | [`part7_marked_gaps_two_periods/`](part7_marked_gaps_two_periods/README.md) | `MarkedGaps.marked_gap` | Unconditional (finite box certificate verified in Lean kernel). |
| Part 8, Theorem 1 (rotated/translated copies of one lattice) | [`part8_planar_rotations/`](part8_planar_rotations/README.md) | `RotationsPlanar.theorem_1` | Conditional on explicit typed companion-paper inputs. |
| Part 8, Theorem 2, part 1 (selected-layer rigidity) | [`part8_planar_rotations/`](part8_planar_rotations/README.md) | `RotationsPlanar.theorem_2_part1` | Conditional on explicit typed companion-paper inputs. |
| Part 8, Theorem 2 (rectangular-layer case) | [`part8_planar_rotations/`](part8_planar_rotations/README.md) | `RotationsPlanar.theorem_2_rectangular` | Conditional on explicit typed companion-paper inputs. |
| Part 8, Theorem 2, part 2 (unrestricted second case) | [`part8_planar_rotations/`](part8_planar_rotations/README.md) | `RotationsPlanar.theorem_2_part2` | Conditional on explicit typed companion-paper inputs. |
| Part 8, Theorem 2 (disjoint-class case) | [`part8_planar_rotations/`](part8_planar_rotations/README.md) | `RotationsPlanar.theorem_2_disjoint` | Conditional on explicit typed companion-paper inputs. |
| Part 8, Theorem 3 (high-density Gaussian comparison) | [`part8_planar_rotations/`](part8_planar_rotations/README.md) | `RotationsPlanar.theorem_3` | Conditional on explicit typed companion-paper inputs. |
| Part 8, Part VI Corollary (deterministic marked equality) | [`part8_planar_rotations/`](part8_planar_rotations/README.md) | `RotationsPlanar.corollary_marked_planar` | Conditional on explicit typed companion-paper inputs. |
| Part 9, Theorem 1 (reflected parallel copies of one lattice) | [`part9_planar_reflections_mixtures/`](part9_planar_reflections_mixtures/README.md) | `Layers.theorem_one` | Conditional on explicit typed companion/prior-part inputs. |
| Part 9, Theorem 2 (Gaussian comparison, one class) | [`part9_planar_reflections_mixtures/`](part9_planar_reflections_mixtures/README.md) | `Layers.theorem_two` | Conditional on explicit typed companion/prior-part inputs. |
| Part 9, Theorem 3 (Gaussian comparison, mixed classes) | [`part9_planar_reflections_mixtures/`](part9_planar_reflections_mixtures/README.md) | `Layers.theorem_three` | Conditional on explicit typed companion/prior-part inputs. |
| Part 9, Proposition 4 (exclusive class rigidity) | [`part9_planar_reflections_mixtures/`](part9_planar_reflections_mixtures/README.md) | `Layers.proposition_four` | Conditional on explicit typed companion/prior-part inputs. |

Note on inner subproject guides: each subdirectory preserves its verified `README.md`, `WHAT_TO_READ.md`, `CLAIM_MAP.tsv`, `comparator.json`, `PrintAxioms.lean`, `RegistryChallenge.lean`, and `RegistrySolution.lean` (with `part4_three_periods_eighth/README.md` filling the repository slug for this repository). Any standalone version number inside an inner `README.md` refers to the standalone draft of that part prior to merging into version 1 of the combined paper; local theorem and equation numbering inside Parts 3, 4, 6, 7, 8, and 9 is unchanged in version 1.

## How to Verify Each Subproject

Install Lean with [elan](https://lean-lang.org/install/), Python 3, and Bash. All six subprojects pin Lean `v4.37.1` and Mathlib via their own `lean-toolchain` and `lake-manifest.json`. From inside any of the six subdirectories:

```sh
lake build
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

Subprojects `part3_three_periods_seventh/`, `part4_three_periods_eighth/`, `part7_marked_gaps_two_periods/`, and `part9_planar_reflections_mixtures/` also ship a self-contained `bash scripts/check.sh` inside the subdirectory. Each subproject's `RegistryChallenge.lean` contains intentional proof placeholders (`sorry`) for the comparison targets only; the proof libraries and `RegistrySolution.lean` files contain none and declare no custom axioms.
