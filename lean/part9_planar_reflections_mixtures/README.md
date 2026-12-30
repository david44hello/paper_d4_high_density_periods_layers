<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked all four conditional proofs. Comparator matched them to the independent Lean statements.**

All four results use explicit external inputs that are not proved here. Proposition 4 uses the short-vector, isolated-type and cycle results of Z. Theorem 1 adds the small-area theorem of J. Theorem 2 also uses the Gaussian reduction of G. Theorem 3 uses that reduction, J, the short-vector result of Z and the translation-closure consequence of H.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all four proofs. | Passed |
| nanoda | An independent kernel checked the exported proofs. | Passed |
| Comparator | The four proved theorems match the Lean statements in the challenge. | Passed |
<!-- LIVE-LINKS-END -->

# Reflections and mixtures of planar lattices in the four-dimensional Gaussian problem
Version 1.20. Four conditional results, the complete integer report and independent proof checks.

Dave Goel

Theorem numbers as in version 1.00 of the paper.

The comparisons do not settle rigidity for general configurations. The [input list](WHAT_TO_READ.md) names each mathematical assumption and where the proof uses it.

| Statement | Declaration in `Layers` | Conclusion |
| --- | --- | --- |
| Theorem 1 | `theorem_one` | A translation-bounded configuration with the unit Fourier gap made of parallel copies of one planar lattice of area at most two is congruent to the four-dimensional checkerboard. Each copy may be reflected independently. |
| Theorem 2 | `theorem_two` | For copies of one lattice, the Gaussian energy comparison holds for all sufficiently small positive parameters. A positive area margin above two is allowed after independent small linear changes. |
| Theorem 3 | `theorem_three` | The Gaussian comparison holds for mixtures of layers of area at most two before the linear changes. Layers of area strictly above the square root of three must be rectangular or satisfy the more general two inequalities of Section 9. |
| Proposition 4 | `proposition_four` | One occurring class of area at least the square root of three suffices for exact rigidity when all of its nonzero reciprocal vectors shorter than one occur only in that class. All layers have area at most two. |

Both exact rigidity statements assume translation boundedness and the unit Fourier gap. Proposition 4 needs no lower bound on the fraction of layers in the selected class.

In both energy theorems the configuration has centered ball density one half after the layerwise changes and before arbitrary small displacements of individual occurrences. For each radius with a nonempty centered ball, the energy sum counts ordered pairs of different occurrences in that ball, including pairs at coincident sites, and is divided by its number of occurrences. The lower limit as the radius grows is at least the sum over nonzero checkerboard vectors for every sufficiently small positive Gaussian parameter. Equality for a periodic displaced configuration forces congruence to the checkerboard.

## Assumptions

The [reading guide](WHAT_TO_READ.md) gives the titles and precise roles of G, H, J, K, Y and Z. The simple-fiber result of K and the planar packing certificate enter through earlier results. The library proves the horizontal identities, weighted sampling estimates, disk inequalities, angle and integer bounds, triangular derivative estimates and extraction of surviving layers. The Lean proofs introduce no extra axioms.

[Integer.lean](Layers/Integer.lean) defines the tests in Section 6 and proves coverage on successful termination. In [Certificate.lean](Layers/Certificate.lean), `Integer.visit_report` verifies the full report by kernel reduction. The subdivision visits 4,385 boxes with maximum depth 29. Its terminal counts in the order of the paper are 0, 142, 12, 4, 324, 11, 1,666 and 34. The geometric proof needs only successful termination.

## Checking the proofs

Use Lean and Mathlib 4.37.1. From this directory with the Lean toolchain installed, run

```sh
./scripts/check.sh
lake --no-cache comparator
lake --no-cache comparator --paranoid
```

The first command builds the library and checks kernel dependencies against [the claim map](CLAIM_MAP.tsv). The second compares the statements in the standalone challenge with the proofs imported by the solution. The third requests additional kernel checks. The challenge has one open body per comparison target. The solution and its dependencies have none. A dependency report cannot by itself tell whether a mathematical result entered as a hypothesis.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
