<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper (Theorems 1, 2, and 3 and the Part VI Corollary, stated as 7 checked statements) are proved from Lean's three standard axioms and five explicit typed theorem inputs from prior papers (not proved in this repository), with no step of this paper's own proof assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs of the 7 compared theorems. | Passed |
| nanoda | An independent kernel checked the exported proofs of those theorems. | Passed |
| Comparator | The 7 proved theorems match their stated Lean declarations in `RegistryChallenge.lean`. | Passed |
<!-- LIVE-LINKS-END -->

# Independent rotations of planar lattices and high-density Gaussian energy in four dimensions
Version 1.00. Scope of Theorems 1, 2, and 3 and the Part VI marked planar Corollary.

Copyright (C) Dave Goel 2026–now. All rights reserved.

Theorem numbers as in version 1.00 of the paper.

Dave Goel

## What is proved

A four-dimensional configuration is a locally finite collection of occurrences in `ℝ⁴` (multiplicities permitted). The **unit gap** means that on the open unit ball in frequency space (cycles per unit length) the Fourier transform of the counting measure equals a point mass of weight one half at zero. A planar-layer decomposition partitions the occurrences into parallel translates of rank-two planar Bravais lattices in a common horizontal two-space.

All 7 compared statements in [Rotations/Statements.lean](Rotations/Statements.lean) are proved without custom Lean axioms and without assuming any step of this paper's own proof. The finite integer enclosure of Part V.3 (895 tree visits, maximum depth 21) is checked directly inside Lean's kernel via `decide` with explicit integer square-root witnesses and a proved real soundness bridge; no external computer check is assumed.

| Result | Declaration in `RotationsPlanar` | Scope |
| --- | --- | --- |
| Theorem 1 | `theorem_1` | Translation-bounded unit-gap superposition of orientation-preserving rotated and translated copies of one planar Bravais lattice of area `≤ 2` is congruent to `D₄`. |
| Theorem 2, part 1 | `theorem_2_part1` | Translation-bounded unit-gap planar-layer superposition of individual areas `≤ 2` with one layer having a nonzero reciprocal vector of length `≤ 1/√2` is congruent to `D₄`. |
| Theorem 2, rectangular corollary | `theorem_2_rectangular` | Same setting with one rectangular layer whose longer side is `≥ √2` (including any rectangular layer of area `2`). |
| Theorem 2, part 2 | `theorem_2_part2` | Same setting with one occurring layer type of area `≥ √3` sharing no nonzero reciprocal vector of length `< 1` with any other occurring type. |
| Theorem 2, disjoint-reciprocal corollary | `theorem_2_disjoint` | Same setting where distinct occurring types share no nonzero reciprocal vector of length `< 1`. |
| Theorem 3 | `theorem_3` | Absolute `ε, σ, a₀ > 0` for uniform high-density Gaussian energy comparison against `D₄` (with periodic equality rigidity) under `ε`-displacement of half-density layers of area `≤ 2 + σ` satisfying either perturbed rotated copies or all-short-reciprocal (`≤ 1/√2 + ε`). |
| Part VI Corollary | `corollary_marked_planar` | Deterministic marked planar equality at `u = 1, h = 1/√2`: sites form a translated and rotated unit square lattice and marks equal a unit constant times `(-1)^(i+j)`. |

## What is assumed

Every theorem above takes its external dependencies as explicit typed theorem hypotheses defined in [Rotations/Defs.lean](Rotations/Defs.lean), rather than declaring custom Lean axioms. These five external inputs correspond to cited prior papers and are not proved in this repository:

- `Input_G`: uniform high-density Gaussian energy transfer from vague-limit unit-gap rigidity (companion paper G, Theorem 2).
- `Input_H`: translation-closure rigidity for translation-bounded unit-gap measures (companion paper H, Theorem 2).
- `Input_K`: rigidity when transverse positions lie injectively in a planar lattice translate of covolume `≥ 1` (companion paper K, Part II).
- `Input_J`: rigidity when all planar Bravais layers have individual area `≤ √3` (companion paper J, Sections 2–5).
- `Input_Y`: planar diffraction-equality, finite box elimination, triangular derivative, and translated-limit classification results (companion paper Y, Parts II–VI and Theorem 3).

No step of this paper's own proof is assumed, and no external computational result is assumed.

[Rotations/Defs.lean](Rotations/Defs.lean) defines all mathematical objects and typed external inputs. [Rotations/Witnesses.lean](Rotations/Witnesses.lean) verifies non-vacuity and concrete agreement on `D₄` and `ℤ²`. The [reading guide](WHAT_TO_READ.md) walks through each part of the proof. The [claim map](CLAIM_MAP.tsv) lists the 7 compared targets and supporting theorems.

## How to verify

From the repository root, with the pinned Lean (`v4.37.1`) and Mathlib versions, run:

```sh
scripts/check.sh
cd lean
lake --no-cache comparator
lake --no-cache comparator --paranoid
```

The first script scans `Rotations/` for forbidden tokens, builds `Rotations` and `RegistrySolution`, and runs [PrintAxioms.lean](PrintAxioms.lean). The Comparator commands compare [RegistrySolution.lean](RegistrySolution.lean) against [RegistryChallenge.lean](RegistryChallenge.lean) using [comparator.json](comparator.json). The [audit](AUDIT.md) summarizes the declaration and dependency checks. An axiom check alone does not inspect theorem hypotheses; read [Rotations/Defs.lean](Rotations/Defs.lean) and [Rotations/Statements.lean](Rotations/Statements.lean) alongside the proof checks.
