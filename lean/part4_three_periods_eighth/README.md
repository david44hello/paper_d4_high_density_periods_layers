<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All 4 main results of the paper are proved (2 unconditional, 2 conditional on 1 explicit cited theorem hypothesis `HeightTransforms.K_PartII_Planes` from the parallel-planes companion paper, not proved in this repository; zero custom Lean axioms, zero own steps assumed).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean 4.37.1 kernel verifies every proof in `HeightTransforms/` using only standard axioms | Pass |
| nanoda | Independent checker `nanoda` (0.4.31 and 0.4.32) verifies the exported proof terms | Pass |
| Comparator | `lake comparator` confirms the 4 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | Pass |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_d4_high_density_periods_layers/
<!-- LIVE-LINKS-END -->

# Determinants of height transforms and three periods in the four-dimensional Gaussian problem

Theorem numbers as in version 1.00 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_d4_high_density_periods_layers).

Lean 4 formalization of *Determinants of height transforms and three periods in the four-dimensional Gaussian problem* (version 1.00).

## Main results

The proof library exports four compared theorems matching `RegistryChallenge.lean` via `RegistrySolution.lean`:

- `HeightTransforms.height_theorem` (Section 2, Height Theorem; unconditional): under three horizontal periods of covolume `2u` (`u > 2`) and the unit Fourier gap, `n ≥ 1` distinct horizontal reciprocal labels with pairwise distances `< 1` and minimum permutation sums satisfying `d_j + d_{n + 1 - j} > u` (`1 ≤ j ≤ n`) force the heights modulo horizontal periods (with multiplicity) to be `n` arithmetic progressions of step `n / u`.
- `HeightTransforms.lattice_triangle_lemma` (Section 3, Lemma; unconditional): for `√6 ≤ u ≤ √8` and a three-dimensional horizontal reciprocal lattice of covolume `1 / (2u)` with shortest nonzero vector length `b`, either `√(1 - b²) > u / 2 - 1 / 2` or three distinct lattice labels satisfy the triangle criterion `(1)`. The Section 3.3 finite integer verification (24,003 boxes across `[2.449, 2.600]`, `[2.600, 2.750]`, `[2.750, 2.829]`) is verified directly inside the Lean 4 kernel with zero `native_decide`.
- `HeightTransforms.three_periods_eighth` (Section 1, Theorem 1; conditional on the explicit cited hypothesis `HeightTransforms.K_PartII_Planes`): every translation-bounded unit-gap configuration with a three-period lattice of covolume `2u ≤ 2√8` is congruent to `D₄`.
- `HeightTransforms.high_density_eighth` (Section 1, Theorem 2; conditional on the explicit cited hypothesis `HeightTransforms.K_PartII_Planes`): there are absolute `σ, ε, a₀ > 0` such that every half-density configuration with a three-period lattice of covolume at most `2√8 + σ`, after arbitrary displacements of norm at most `ε`, satisfies the Gaussian energy comparison for `0 < a ≤ a₀`, with periodic equality forcing congruence to `D₄`.

## External input

`HeightTransforms.three_periods_eighth` and `HeightTransforms.high_density_eighth` take the explicit typed hypothesis `HeightTransforms.K_PartII_Planes`, stating the parallel-planes classification from *High-density Gaussian optimality of the four-dimensional checkerboard on parallel lines and planes* (Part II). That cited result is assumed as an explicit theorem hypothesis and is not proved in this repository. All dependencies from *Fourier gaps and high-density crystallization for the four-dimensional Gaussian core model* are proved inside this repository.

Concrete non-vacuity witnesses on `D₄` attaining the closed endpoint `u = √8`, `ParallelPlaneLattice`, and a non-degenerate `n = 2` instance of the Height Theorem are proved in `HeightTransforms/Witnesses.lean`.

## Verification

Run `scripts/check.sh` (builds with Mathlib `v4.37.1`, checks `FROZEN_STATEMENTS_SHA256SUMS`, scans all Lean sources, prints kernel axioms, and audits `CLAIM_MAP.tsv`).

See `WHAT_TO_READ.md` for a guided tour of the modules and `CLAIM_MAP.tsv` for the claim-to-declaration map.

## License

Copyright (C) Dave Goel 2026–now. All rights reserved.
