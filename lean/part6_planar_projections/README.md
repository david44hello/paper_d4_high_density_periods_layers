<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Theorems 1, 2, and 3 are checked in Lean 4 from Lean's standard logical foundation together with the three cited external hypotheses listed below (`PlanarPackingCert`, `GapReduction`, and `OneBallRigidity`), with no step of the paper's own proof assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Elaboration and kernel verification of Theorems 1, 2, and 3 | passed |
| nanoda | Independent proof-term checking of the exported proofs | passed |
| Comparator | The three proved declarations match their stated Lean declarations | passed |
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2.00 of the paper.

# High-density Gaussian crystallization from planar projections in four dimensions

Dave Goel

## Scope of the proofs

This Lean 4.37.1 package formalizes Theorems 1, 2, and 3 of version 2.00 of *High-density Gaussian crystallization from planar projections in four dimensions*. The arguments establishing the three results use the three named hypotheses listed below together with Mathlib and Lean's standard logical foundation, with no custom axioms added and no open proof placeholders in the proof library.

The three external inputs are not proved here. Theorems 1, 2 and 3 are proved given the following three cited results from Section 1 of the paper.

1. `PlanarPackingCert` — *A sharp Fourier certificate for planar circle packing* (September 23, 2026), Theorem 1.1 and eq. (5.5): existence of a real radial Schwartz function `f` on `ℝ²` with `f(0) = 2 / √3`, `f(x) ≤ 0` for `‖x‖ ≥ 1`, `𝓕 f(0) = 1`, `𝓕 f ≥ 0` real-valued, and all zeros of `𝓕 f` having squared norm in `(4 / 3) ℤ_{>0}`.
2. `GapReduction` — *Fourier gaps and high-density crystallization for the four-dimensional Gaussian core model*, Theorem 2: if every translation-bounded unit-gap vague limit of translates along a sequence of classes `C (n j)` of half-density configurations (`n j → ∞`) is congruent to `D₄`, then the Gaussian energy comparison `(1)` and periodic uniqueness hold uniformly for all sufficiently large `n` and all `0 < a ≤ a₀`.
3. `OneBallRigidity` — *One regular ball forces global rigidity at a Fourier gap in four dimensions*, Theorem 2: existence of absolute constants `e > 0` and `r > 0` such that any translation-bounded unit-gap configuration with first and twenty-fourth squared neighbor distances within `e` of `2` throughout some open ball `B(x, r)` is congruent to `D₄`.

| Lean declaration | Paper place | What Lean proves and exact scope |
| --- | --- | --- |
| `PlanarProj.theorem1` | Theorem 1 (Section 1) | Conditional on `PlanarPackingCert`, `GapReduction`, `OneBallRigidity`. For any nonnegative `h(r) = o(r²)` on `[1, ∞)`, there exist an integer `R > 1` and constants `ε > 0`, `a₀ > 0` such that every locally finite configuration `X` of centered-ball density `1/2` (`X.HalfDensity`) satisfying `LocalSparsePlanarProj X R ε h` obeys the Gaussian energy comparison `(1)` and periodic uniqueness (`Comparison X a`) for all `0 < a ≤ a₀`. |
| `PlanarProj.theorem2` | Theorem 2 (Section 1) | Conditional on `PlanarPackingCert`, `GapReduction`, `OneBallRigidity`. There exist `ε > 0` and `a₀ > 0` such that whenever `X₀` is a locally finite superposition of parallel planar Bravais layers of covolume at most `√3 + ε` (`PlanarBravaisLayers X₀ (Real.sqrt 3 + ε)`) and `X` has centered-ball density `1/2` (`X.HalfDensity`) and lies within occurrence-preserving displacement at most `ε` of `X₀` (`X.Displaced X₀ ε`), `X` obeys `Comparison X a` for all `0 < a ≤ a₀`. |
| `PlanarProj.theorem3` | Theorem 3 (Section 7) | Conditional on `PlanarPackingCert`, `GapReduction`, `OneBallRigidity`. There exist absolute constants `ε > 0`, `σ > 0`, `a₀ > 0` such that whenever `X₀` has centered-ball density `1/2` (`X₀.HalfDensity`) and projects orthogonally onto a 2-plane inside a translate of a planar lattice of point density at most `δ_* + σ` (`LatticeIndexedPlanes X₀ (deltaStar + σ)`, where `δ_* = √((17 + √33) / 24) > 0.973`), every occurrence-preserving `ε`-displacement `X` of `X₀` (`X.Displaced X₀ ε`) obeys `Comparison X a` for all `0 < a ≤ a₀`, with arbitrary fiber contents including empty fibers. |

### Statement details (density placement and displacements)

- **Half-density in Theorem 2 vs. Theorem 3:** In `PlanarProj.theorem2`, centered-ball density `1/2` is assumed on the displaced configuration `X` (`X.HalfDensity`), matching Section 1's standing assumption on `X`. In `PlanarProj.theorem3`, centered-ball density `1/2` is assumed on the undisplaced configuration `X₀` (`X₀.HalfDensity`), matching Section 7's wording ("Suppose a locally finite configuration of centered density one half ... even after displacing every site by at most `ε`"); `Config.Displaced.halfDensity` in `PlanarProj/Common.lean` proves that any `ε`-displacement `X` of `X₀` automatically inherits `X.HalfDensity`.
- **Occurrence-preserving displacement (`Config.Displaced`):** Displacing each site by at most `ε` is formalized as `∃ e : X.Site ≃ Y.Site, ∀ i, dist (X.pos i) (Y.pos (e i)) ≤ ε`, preserving site multiplicities.
- **Non-vacuous compiled witnesses:** `PlanarProj/Witnesses.lean` verifies concretely that the four-dimensional checkerboard lattice `checkerboard` (`D₄`) satisfies `checkerboard.HalfDensity`, `LocalSparsePlanarProj checkerboard R ε hChecker` for every `R` and `ε ≥ 0`, `PlanarBravaisLayers checkerboard (Real.sqrt 3)`, and `LatticeIndexedPlanes checkerboard alpha`, as well as `deltaStar = √(1 - cStar²)`, `973 / 1000 < deltaStar`, and `alpha < deltaStar`.

The [claim map](CLAIM_MAP.tsv) has one row per compared declaration, and the [reading guide](WHAT_TO_READ.md) explains the module layout, proof architecture, and verification commands.

## How to verify

Install [elan](https://github.com/leanprover/elan), Git, Bash, and Python 3. From this directory, run:

```bash
bash scripts/check.sh
lake --no-cache comparator --config=comparator.json
```

`scripts/check.sh` checks source hygiene, frozen statement hashes, builds `PlanarProj` and `RegistrySolution`, and runs `PrintAxioms.lean`. Its final line is `PASS Build, source checks and mapped axiom reports.` `lake comparator` compares the three declarations in `comparator.json` against `RegistrySolution` and ends with `Your solution is okay!` The three open proof placeholders in `RegistryChallenge.lean` are intentional comparator targets.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
