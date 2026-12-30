# Reading the audit for Marked Fourier gaps

Version 1.20 · December 28, 2026 · Comparison targets, external hypotheses and scope of the supporting results.

Author Dave Goel

Copyright (C) Dave Goel 2026–now. See [LICENSE](../LICENSE).

The [claim map](CLAIM_MAP.tsv) lists 45 declarations. Its three `yes` rows
match the theorem names in [comparator.json](comparator.json). The other
42 rows identify supporting results. The `paper` column refers to version
1.00 of the paper. Equation numbers are local to each part.

## What the three proofs assume

[Foundation](MarkedGaps/Foundation.lean) defines the conclusions and the four
external propositions. The proofs take those propositions as arguments.

* **Theorem 1.** [`MarkedGaps.checkerboard_rigidity`](MarkedGaps/Checkerboard.lean)
  proves `TwoPeriodRigidity` given the OpenAI certificate, K Part II and
  H Theorem 2. A translation-bounded configuration in ℝ⁴ with the unit gap
  and two independent periods of area at most two is congruent to D₄.
  The unit gap prescribes half a point mass at zero on the open unit ball.
* **Theorem 2.** [`MarkedGaps.gaussian_comparison`](MarkedGaps/Checkerboard.lean)
  proves `GaussianStability` given those three inputs and G Theorem 2.
  Uniform constants `σ, ε, a₀ > 0` apply to every locally finite source
  in ℝ⁴ of centered ball density one half with two independent periods of
  area at most `2 + σ`. Move each occurrence by at most `ε`. The resulting
  configuration has Gaussian energy at least that of D₄ for every
  `0 < a ≤ a₀`. Equality implies rigidity when that configuration is periodic.
* **Theorem 3.** [`MarkedGaps.marked_gap`](MarkedGaps/MarkedTheorem.lean)
  proves `MarkedGapTheorem` without external mathematical hypotheses.
  It assumes translation-bounded planar counts, an ordinary unit gap of
  intensity `u > 0` and unit marks with gap `0 < h < 1`. The bound is
  sharp at `h = 1/√2`. If `u = 1` and `h ≥ 1/√2`, then `h = 1/√2`
  and some translated limit is a unit square grid with parity marks up
  to a common unit factor. In any stationary probability law of such
  equality configurations, the sampled configuration itself has this form
  almost surely.

The following are the exact uses of the earlier results in Part I.

* **OpenAI, Theorem 1.1 of [A sharp Fourier certificate for planar circle packing](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf).** `MarkedGaps.Packing.OpenAICertificate` supplies a real radial
  Schwartz function on the plane with `f(0) = 2/√3` and `f(x) ≤ 0` for
  `|x| ≥ 1`. Its Fourier transform is real and nonnegative and equals one
  at zero. [Packing](MarkedGaps/Packing.lean) derives `u ≥ √3/2` for an
  ordinary unit gap of intensity `u > 0` given a sampling bound.
  [Reduced](MarkedGaps/Reduced.lean) supplies it for the ordinary bump
  windows of every width `0 < δ < 1/2`. Each open disk of radius `1/2`
  has spectral mass at most one.
* **K, Part II of *High-density Gaussian optimality of the four-dimensional
  checkerboard on parallel lines and planes*.** `MarkedGaps.ParallelRigidity`
  classifies translation-bounded configurations in ℝ⁴ with the unit gap
  and `BravaisPlanes` as copies of D₄. The proof uses the common-basis
  case. A translated transverse lattice of density at most one indexes the
  planes. Each carries exactly one translate of the same horizontal lattice.
* **H, Theorem 2 of *One regular ball forces global rigidity at a Fourier
  gap in four dimensions*.** `MarkedGaps.OneBallRigidity` gives fixed
  `ε, r > 0`. A translation-bounded configuration in ℝ⁴ with the unit gap
  is rigid if every occurrence in some open ball of radius `r` passes
  `RegularAt`. All other occurrences must be at squared distance at least
  `2 − ε`, and at least 24 distinct others at squared distance at most
  `2 + ε`. Neighbors may lie outside the ball.
  [`BallPassage.rigid_window`](MarkedGaps/BallPassage.lean) supplies the
  local test from vague convergence to a rigid configuration.
* **G, Theorem 2 of *Fourier gaps and high-density crystallization for the
  four-dimensional Gaussian core model*.** `FourierGaps.GapReduction`
  assumes a sequence of classes of centered ball density one half and
  `GapLimits`. The latter requires rigidity only for translation-bounded
  unit-gap vague limits of translates along indices tending to infinity.
  The conclusion gives Gaussian comparison with one `a₀ > 0` for all
  sufficiently large indices, all class members and all `0 < a ≤ a₀`.
  [Transfer](MarkedGaps/Transfer.lean) uses Theorem 1 to establish
  `GapLimits` for the source classes. [LimitTools](MarkedGaps/LimitTools.lean)
  extends it to classes displaced by at most `1/(j+1)` at index `j`.

## How to interpret the entries

`PROVED` refers to the full Lean type with its hypotheses. `PROVED GIVEN`
calls attention to specific inputs. For example, `gaussian_of_rigidity`
takes `TwoPeriodRigidity` as an argument, which the proof of Theorem 2
obtains from Theorem 1. The four earlier results remain external.
The [declaration audit](AUDIT.md) lists the kernel axioms used by proof
terms. Such a list cannot establish a premise or verify the mathematical
interpretation of a definition.

A paper reference can identify the role of a result in an alternative proof.
The [reading guide](WHAT_TO_READ.md) explains how common windowed spectra
replace stationary diffraction in Parts II and III and direct arc integrals
replace the angular Fourier series in II.3 and VI. The limiting estimates
use an ordinary disk of radius `1/2` and a particular joint pair. The proof
lifts one filled transverse limit. It makes no claim about every stationary
triangular limit.

The finite check in Part IV is internal.
[`Boxes.certificate`](MarkedGaps/Boxes.lean) uses `decide +kernel` to
verify the integer subdivision, including 2,979 visits and maximum depth 29.
[BoxesRounding](MarkedGaps/BoxesRounding.lean), [GainRound](MarkedGaps/GainRound.lean)
and [PairRound](MarkedGaps/PairRound.lean) justify the rounding.
[Enclosure](MarkedGaps/Enclosure.lean) and [Geometry](MarkedGaps/Geometry.lean)
apply the result under the stated ordering, determinant, intensity and gain
hypotheses. The OpenAI certificate enters only through the intensity bound.
