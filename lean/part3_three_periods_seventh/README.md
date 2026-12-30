<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Both main theorems of the paper are proved conditionally on two cited companion results (`PlanarBravaisClassification` and `GapReduction`), passed as explicit typed hypotheses with no custom axioms and no step of this paper assumed. These two external cited inputs are not proved in this repository.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs of the main results. | Passed |
| nanoda | An independent kernel checked the exported proofs of those results. | Passed |
| Comparator | The proved theorems match the Lean statements in the comparison file. | Passed |
<!-- LIVE-LINKS-END -->

# Three periods through the seventh shell in the four-dimensional Gaussian comparison
Version 1.00. Exact unit-gap classification through covolume `2√7` and high-density Gaussian comparison with displacement stability.

Copyright (C) Dave Goel 2026–now. All rights reserved.

Theorem numbers as in version 1.00 of the paper.

Dave Goel

## What is proved

A configuration is a locally finite collection of occurrences in four-dimensional Euclidean space. Coincident points retain their multiplicities. At half-density the number of occurrences in a centered ball divided by its volume tends to one half. Gaussian energy counts ordered pairs of distinct occurrences, divides by the number of occurrences in the ball, and takes the lower limit as its radius grows. The reference energy is the sum over the nonzero vectors of the checkerboard lattice `D₄`.

The **unit gap** means that on the open unit ball in frequency space the Fourier transform of the counting measure equals a point mass of weight one half at zero. Frequencies are in cycles per unit length. A **three-period configuration of covolume `2u`** is a disjoint union of labelled orbits of a single rank-three period lattice of three-dimensional covolume `2u`.

| Result | Declaration in `ThreePeriodsSeven` | Scope and explicit named inputs |
| --- | --- | --- |
| Theorem 1 | `period_classification_seven` | Every translation-bounded counting measure on `ℝ⁴` with the open unit Fourier gap and a three-period lattice of covolume `2u ≤ 2√7` is congruent to `D₄`. Takes `PlanarBravaisClassification` (cited Part II planar Bravais classification) as an explicit typed hypothesis. |
| Theorem 2 | `high_density_periods_seven` | There exist absolute `σ, ε, a₀ > 0` such that every half-density configuration with a three-period lattice of covolume `≤ 2√7 + σ`, after any occurrence-wise displacement of at most `ε`, has Gaussian energy at least the `D₄` reference energy for all `0 < a ≤ a₀`, with periodic equality forcing congruence to `D₄`. Takes `GapReduction` (cited Theorem 2 of the Fourier-gap reduction paper) and `PlanarBravaisClassification` as explicit typed hypotheses. |

Both cited inputs are passed as explicit `Prop` hypotheses rather than custom axioms and are not proved in this repository:
- `ThreePeriodsSeven.PlanarBravaisClassification`: Part II of *High-density Gaussian optimality of the four-dimensional checkerboard on parallel lines and planes* (every translation-bounded unit-gap configuration supported on parallel planes indexed by a translated planar lattice of point density at most one, with each nonempty fiber a single multiplicity-one planar Bravais lattice translate, is rigid).
- `FourierGaps.GapReduction`: Theorem 2 of *Fourier gaps and high-density crystallization for the four-dimensional Gaussian core model* (uniform high-density Gaussian comparison on a tail of a sequence of half-density classes under the vague-limit unit-gap rigidity hypothesis).

The finite verification of Section 2.2 (Equation (1) across `u ∈ [5/2, √7]`) is proved inside Lean's kernel via a pure-`Nat`, zero-Mathlib certificate checker (`ThreePeriodsSeven.CertCore.checkCert`, 23,080 leaves across six `u`-ranges, verified directly by `rfl` with zero `native_decide`) together with a complete soundness proof (`checkCert_sound`). No external computation is assumed as a hypothesis.

Non-vacuity and sharpness witnesses are proved in [Witnesses](ThreePeriodsSeven/Witnesses.lean):
- `ThreePeriodsSeven.checkerboard_planarBravais`: `D₄` satisfies `PlanarBravaisPlanes` with `covol2 a = 1`.
- `ThreePeriodsSeven.checkerboard_threePeriods_sqrt7`: `D₄` admits a primitive three-period section orthogonal to `(2, 1, 1, 1)` of covolume `2√7`.

The positive margin `σ` beyond `2√7` and the displacement tolerance `ε` belong to Theorem 2 only. Exact unit-gap classification in Theorem 1 reaches the closed endpoint `2√7`. Unrestricted Gaussian crystallization remains open.

[Defs](ThreePeriodsSeven/Defs.lean) and [Foundation](D4GaussianOptimality/Foundation.lean) define the terms. [Statements](ThreePeriodsSeven/Statements.lean) states Theorems 1 and 2. The [reading guide](WHAT_TO_READ.md) explains the proof structure and reused base modules. The [claim map](CLAIM_MAP.tsv) identifies the compared declarations and supporting lemmas. [AUDIT.md](AUDIT.md) records the kernel axiom dependencies of all mapped declarations.

## Reproduce the checks

From this directory, with the pinned Lean (`v4.37.1`) and Mathlib (`v4.37.1`) versions, run

```sh
./scripts/check.sh --test
./scripts/check.sh
lake --no-cache comparator
```

The first two commands test the audit controls, verify the frozen statement hashes, scan all Lean sources for forbidden constructs, build the library, inspect the main declarations, and audit all mapped declarations against Lean's three standard axioms. The comparison command checks [RegistrySolution](RegistrySolution.lean) against [RegistryChallenge](RegistryChallenge.lean), whose two theorem bodies are intentionally open placeholders.
