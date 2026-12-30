<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked all three proofs. Comparator matched them to the independent Lean statements.**

Theorem 3 is proved without external inputs. Theorems 1 and 2 use explicit external inputs that are not proved here. Both assume OpenAI’s planar packing certificate, the classification on parallel planes and the one-ball rigidity theorem. Theorem 2 also assumes the Gaussian transfer theorem. No proof step of this paper is assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean’s kernel checked the proofs. | Passed |
| nanoda | An independent kernel checked the exported proofs. | Passed |
| Comparator | The proved theorems match the independent Lean statements. | Passed |
<!-- LIVE-LINKS-END -->

# Marked Fourier gaps in the plane and the four-dimensional checkerboard with two periods
Version 1.20. Statements, hypotheses and reproducible proof checks.

Dave Goel

Copyright (C) Dave Goel 2026–now. All rights reserved.

Theorem numbers as in version 1.00 of the paper.

## What is proved

A site label denotes an occurrence, so two labels can have the same position. Fourier frequencies are in cycles. The gap conditions test smooth compactly supported functions on **open** balls. The four-dimensional unit gap prescribes half a point mass at frequency zero.

| Result | Statement and scope | Lean declaration |
| --- | --- | --- |
| Theorem 1 | A translation-bounded counting measure in four dimensions with the unit gap and two independent periods of area at most two is a translated orthogonal copy of the even-sum integer lattice D₄. | [checkerboard_rigidity](MarkedGaps/Checkerboard.lean) |
| Theorem 2 | For a locally finite counting measure of centered-ball density one half, two independent periods spanning area at most two plus a fixed positive margin suffice for the high-density Gaussian comparison. Each occurrence may be moved independently within a fixed positive tolerance. The same positive upper bound on the Gaussian rate works for all these choices. Equality for a periodic displaced configuration forces congruence to D₄. | [gaussian_comparison](MarkedGaps/Checkerboard.lean) |
| Theorem 3 | For a translation-bounded planar counting measure with unweighted gap one of intensity u > 0 and a unimodular marking with gap 0 < h < 1, the inequality is u ≥ πh√(1−h²)/(2 arccos h). If h ≥ 1/√2 then u ≥ 1. Equality u = 1 in that range requires h = 1/√2. At u = 1 and h = 1/√2, almost surely in any stationary probability law of such configurations, the configuration is a translated, rotated unit square lattice with alternating marks up to a common unit factor. At this threshold every individual equality configuration has a translated limit of this form. The [square example](MarkedGaps/SquareExample.lean) attains the bound at h = 1/√2. | [marked_gap](MarkedGaps/MarkedTheorem.lean) |

The Gaussian energy is the lower limit over centered balls of the ordered pair sum divided by the number of occurrences. Only pairs of a label with itself are omitted. The comparison value is the sum of the Gaussian over the nonzero vectors of D₄. The result gives no unrestricted all-rate comparison.

## Earlier results used explicitly

The hypotheses below are propositions in [Foundation.lean](MarkedGaps/Foundation.lean). They are arguments of the indicated theorems. This package does not prove those earlier results.

| Used in | Hypothesis | Source |
| --- | --- | --- |
| 1 and 2 | `Packing.OpenAICertificate` gives a radial Schwartz function with the specified normalization and signs. The intensity estimate is derived in this library. | OpenAI, *A sharp Fourier certificate for planar circle packing* (September 23, 2026), Theorem 1.1 |
| 1 and 2 | `ParallelRigidity` is the common-basis case of the exact unit-gap classification for translation-bounded configurations on parallel planes, with a transverse indexing lattice of density at most one and a single Bravais translate on each plane. | Dave Goel, *High-density Gaussian optimality of the four-dimensional checkerboard on parallel lines and planes*, Part II |
| 1 and 2 | For translation-bounded configurations with the unit gap, `OneBallRigidity` gives rigidity when the first and twenty-fourth neighbor tests hold throughout one ball of a fixed radius. | Dave Goel, *One regular ball forces global rigidity at a Fourier gap in four dimensions*, Theorem 2 |
| 2 | `FourierGaps.GapReduction` transfers a classification of unit-gap limits of translates to uniform Gaussian comparison for classes of centered density one half. | Dave Goel, *Fourier gaps and high-density crystallization for the four-dimensional Gaussian core model*, Theorem 2 |

## How the proof works

The proof uses a common smooth frequency window for the marks. Finite matrices give the sampling inequalities. A limit of the windowed spectra gives the exact gap and the two possible endpoint geometries. At equality, angular integrals recover rotation identities for a filtered field. The proof uses those identities to locate the sites. It only needs a stationary law for the almost-sure assertion.

The [finite calculation](MarkedGaps/Boxes.lean) verifies 2,979 visits and maximum depth 29. Its rounding estimates and the deductions about real configurations are proved separately. The proof has no external computation hypothesis.

## Checking the files

Use Lean and Mathlib 4.37.1 with the pinned dependency manifest. With the toolchain installed, first fetch the pinned packages and prebuilt Mathlib files if they are missing locally. Run the checks from this directory on Linux with Bubblewrap installed.

```sh
lake exe cache get
./scripts/check.sh
lake comparator
```

[RegistryChallenge.lean](RegistryChallenge.lean) supplies the three statements for comparison. Only this independent file has open proof bodies. [RegistrySolution.lean](RegistrySolution.lean) imports the proof library, which does not import the challenge.

See [the reading guide](WHAT_TO_READ.md), [the claim map](CLAIM_MAP.tsv) and [the declaration audit](AUDIT.md).
