# Reading Guide: High-Density Gaussian Crystallization from Planar Projections in Four Dimensions (Version 2.00)

Dave Goel

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Overview and layout

This package formalizes Theorems 1, 2, and 3 from version 2.00 of *High-density Gaussian crystallization from planar projections in four dimensions*. The arguments establishing the three results use the three named hypotheses cited in Section 1 (`PlanarPackingCert`, `GapReduction`, and `OneBallRigidity`) together with Mathlib and Lean's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms added and zero open proof placeholders in the proof library.

### Files in this package

- `PlanarProj/Defs.lean` — All definitions used in the statements of Theorems 1, 2, and 3 and the three external hypotheses (`E4`, `E2`, `D4`, `Config`, `HalfDensity`, `Comparison`, `GapReduction`, `OneBallRigidity`, `PlanarPackingCert`, `alpha`, `cStar`, `deltaStar`, `LocalSparsePlanarProj`, `PlanarBravaisLayers`, `LatticeIndexedPlanes`), matching `RegistryChallenge.lean` verbatim in identical order.
- `PlanarProj/Common.lean` — Shared foundations: discrete counting measures on `ℝ²` and `ℝ⁴`, Fourier transforms, vague convergence, translation-boundedness, local count bounds, and `Config.Displaced.halfDensity`.
- `PlanarProj/Witnesses.lean` — Compiled non-vacuous witnesses on the checkerboard lattice `D₄` (`checkerboard_halfDensity`, `checkerboard_localSparsePlanarProj`, `checkerboard_planarBravaisLayers`, `checkerboard_latticeIndexedPlanes`) and numerical identities (`deltaStar_eq_sqrt_one_sub_sq`, `deltaStar_gt_973`, `alpha_lt_deltaStar`).
- `PlanarProj/Lattice2D.lean` — Planar lattice geometry, Gram reduction, minimal covolume `2/√3` for even-norm integral difference groups, circumradius covering bound `(5)` and its equality case (Section 7.1), and irrationality of `1 / (2 (1 + c_*))` (Section 7.2).
- `PlanarProj/PlanarSaturation.lean` — Section 2 deterministic window-error lemmas (for `ρ > 0` under slot-count and mass bounds): vanishing disk averages of `planarWindowError` under upper count density `≤ α` or weights `≥ ρ/α`, triangular-coset rigidity of zero-error limits, and `ρ ≥ α` (given `PlanarPackingCert`) for translation-bounded counting configurations with unit gap `ρ > 0`.
- `PlanarProj/TransverseProjection.lean` — Section 3 transverse projection via band-limited horizontal Schwartz averaging, fundamental-parallelogram disk-covering density bounds for Bravais layers, and simultaneous translation limits yielding a triangular transverse lattice `P`.
- `PlanarProj/FiberGapAndSpectrum.lean` — Sections 4, 5, and 7.1–7.2 cardinal Fourier test isolating each horizontal fiber (`r = √(1 - d²)` for dual covering radius `d`), simultaneous horizontal saturation of all countable fibers, and modulated Fourier spectrum exclusion for phase sequences `a_j(ξ)`.
- `PlanarProj/PlacementRecovery.lean` — Section 5 recovery of common horizontal triangular lattice `H`, pure order-3 character offset coloring, and explicit Euclidean isometry to `D₄` followed by `OneBallRigidity`.
- `PlanarProj/LatticeClassification.lean` — Sections 7.1–7.2 classification of translation-bounded unit-gap configurations projecting into a planar lattice of intensity `≤ δ_*`, including the algebraic exclusion of `c_* < c < 1/2` and the infinite-order character exclusion of the endpoint `c = c_*`.
- `PlanarProj/EnergyPassage.lean` — Sections 6 and 7.3 compactness and vague-limit passage (for local sparse projections, displaced Bravais layer superpositions, and displaced lattice-indexed planes) invoking `GapReduction` to prove `theorem1_proof`, `theorem2_proof`, and `theorem3_proof`.
- `PlanarProj/Statements.lean` — Public declarations of `PlanarProj.theorem1`, `PlanarProj.theorem2`, and `PlanarProj.theorem3`.
- `PlanarProj.lean` — Root module importing `Defs`, `Statements`, and `Witnesses`.
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json` — Independent statement-solution comparison files.

## The three compared declarations

### 1. `PlanarProj.theorem1` (Theorem 1, Section 1)

Given `PlanarPackingCert`, `GapReduction`, `OneBallRigidity`, and a nonnegative function `h : ℝ → ℝ` on `[1, ∞)` with `h(r) / r² → 0` as `r → ∞`, there exist an integer `R > 1` and constants `ε > 0`, `a₀ > 0` such that every locally finite configuration `X` satisfying `X.HalfDensity` and `LocalSparsePlanarProj X R ε h` obeys `Comparison X a` (both the energy lower bound `(1)` and periodic uniqueness) for every `0 < a ≤ a₀`.

### 2. `PlanarProj.theorem2` (Theorem 2, Section 1)

Given `PlanarPackingCert`, `GapReduction`, and `OneBallRigidity`, there exist `ε > 0` and `a₀ > 0` such that whenever `X₀` is a locally finite superposition of parallel planar Bravais layers of covolume at most `√3 + ε` (`PlanarBravaisLayers X₀ (Real.sqrt 3 + ε)`) and `X` satisfies `X.HalfDensity` and `X.Displaced X₀ ε`, `X` obeys `Comparison X a` for every `0 < a ≤ a₀`.

### 3. `PlanarProj.theorem3` (Theorem 3, Section 7)

Given `PlanarPackingCert`, `GapReduction`, and `OneBallRigidity`, there exist absolute constants `ε > 0`, `σ > 0`, `a₀ > 0` such that whenever `X₀` satisfies `X₀.HalfDensity` and `LatticeIndexedPlanes X₀ (deltaStar + σ)` (orthogonal projection onto a 2-plane contained in a translate of a planar lattice of point density at most `δ_* + σ`, with arbitrary fiber contents including empty fibers), every `ε`-displacement `X` of `X₀` (`X.Displaced X₀ ε`) obeys `Comparison X a` for every `0 < a ≤ a₀`.

### Notes on density assumptions and displacement

- **Half-density placement (`X.HalfDensity` vs. `X₀.HalfDensity`):** Theorem 2 places `X.HalfDensity` on the displaced configuration `X`, following Section 1 ("Assume `X` locally finite and `#(X ∩ B_s)/|B_s| → 1/2`"). Theorem 3 places `X₀.HalfDensity` on the undisplaced configuration `X₀`, following Section 7 ("Suppose a locally finite configuration of centered density one half ... even after displacing every site by at most `ε`"). In `PlanarProj/Common.lean`, `Config.Displaced.halfDensity` shows that `X.Displaced X₀ ε` and `X₀.HalfDensity` imply `X.HalfDensity` (and symmetrically `X.HalfDensity` implies `X₀.HalfDensity`), so the two placements are equivalent under bounded occurrence-preserving displacement.
- **Occurrence-preserving displacement (`Config.Displaced`):** Defined as `∃ e : X.Site ≃ Y.Site, ∀ i, dist (X.pos i) (Y.pos (e i)) ≤ ε`, preserving site multiplicities.

## Mathlib foundations and checks

Mathlib provides Euclidean spaces, inner products, linear isometries, Lebesgue measure and ball volumes, Schwartz functions and Fourier transforms, compact-support continuous functions, filter limits, and real analysis.

Run `bash scripts/check.sh` to run source hygiene checks, frozen statement hash verification, a library build, and `PrintAxioms.lean` (confirming only Lean's three standard logical axioms: propositional extensionality, classical choice, and soundness of quotients). Run `lake --no-cache comparator --config=comparator.json` to compare the three declarations in `RegistryChallenge.lean` against `RegistrySolution.lean`.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
