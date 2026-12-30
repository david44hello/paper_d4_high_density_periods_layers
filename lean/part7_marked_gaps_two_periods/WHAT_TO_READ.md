# Guide to the formalization

Version 1.20 · December 28, 2026 · Windowed spectra, equality and the two-period application in Lean 4.37.1 with Mathlib v4.37.1.

Author Dave Goel

Copyright (C) Dave Goel 2026–now. See [LICENSE](../LICENSE).

*Marked Fourier gaps in the plane and the four-dimensional checkerboard with two periods*

## Where to start

[Foundation](MarkedGaps/Foundation.lean) defines the three conclusions and
the external inputs. Names below are relative to `MarkedGaps` unless qualified.

* **Theorem 3.** [`marked_gap`](MarkedGaps/MarkedTheorem.lean) proves the
  planar inequality and both equality conclusions without external inputs.
* **Theorem 1.** [`checkerboard_rigidity`](MarkedGaps/Checkerboard.lean)
  proves rigidity in four dimensions given the OpenAI certificate,
  K Part II and H Theorem 2.
* **Theorem 2.** [`gaussian_comparison`](MarkedGaps/Checkerboard.lean)
  deduces the Gaussian comparison from those inputs and G Theorem 2.

The [audit notes](AUDIT_NOTES.md) describe the four hypotheses.
The [claim map](CLAIM_MAP.tsv) relates the declarations to the paper.
The comments on the three compared theorems describe their hypotheses.
Elsewhere, short comments may omit some hypotheses. Read the Lean statement
below each comment for the full conditions.

Start with Theorem 3. The proof takes two different limits. First it
forms spectra of a single configuration using a smooth window. A limit
of these measures gives the inequality. At equality, a second limit,
this time of translates of the configuration, satisfies exact equations
at every occurrence. Stationarity enters separately to prove the
almost-sure conclusion for a given law.

Windowed spectra replace the stationary diffraction argument in Parts II
and III, including II (2)–(6). Direct arc integration replaces the angular
Fourier series in II.3 and VI. For the four-dimensional application the
proof constructs one filled transverse limit. It does not classify every
stationary triangular limit.

## One marked gap · Parts I and II

A marked configuration is a locally finite collection of planar
occurrences. Each label `i` has a position `pᵢ` and a complex mark `wᵢ`
of modulus one. Distinct labels may have the same position.
`X.Admissible u h` requires uniformly bounded counts in open unit disks
and two distributional Fourier identities in cycles per unit length.
The ordinary transform is `u` times the point mass at zero on the open
unit disk. The marked transform vanishes on the open disk of radius `h`
about zero. `Marked.Gap` requires convergence of the sums for Schwartz
tests compactly supported in the indicated disk.

For `X.Admissible u h` with `u > 0` and `0 < h < 1`,
[`Planar.density`](MarkedGaps/PlanarBound.lean) proves Part I (1).

```text
u ≥ π h √(1 − h²) / (2 arccos h).
```

If `h ≥ 1/√2` then `u ≥ 1`. If also `u = 1` then `h = 1/√2`.
The bound is **sharp at this threshold**.
[SquareExample](MarkedGaps/SquareExample.lean) gives the unit square grid
with marks `(−1)^(i+j)`. For general `h` the example in `Radial.bound_sharp`
is a measure on radii. It does not establish optimality among configurations
at each radius.

### The window and the two estimates

For `0 < δ < 1/2`, [WindowBump](MarkedGaps/WindowBump.lean) constructs
a smooth nonnegative function `g` supported in `|ξ| < δ`, with
`∫ |g|² = 1` and nonnegative Fourier transform. Its transform samples
`cᵢ` at the sites satisfy [`Window.Normalized`](MarkedGaps/Window.lean)
by the ordinary gap. They are nonnegative and summable, with
`Σᵢ |cᵢ|² = u`. At each width the same coefficients serve every marking.

For `u > 0` and any unit marks `wᵢ` on these sites, write

```text
A(ξ) = Σᵢ cᵢ wᵢ exp(−2πi ⟨ξ,pᵢ⟩),     dηδ(ξ) = |A(ξ)|² dξ / u².
```

A marked gap of radius `h` gives `A(ξ) = 0` for `|ξ| < h − δ`.
The next two estimates need only the ordinary unit gap of intensity
`u > 0`, normalized coefficients and unit marks, except where a joint
estimate needs the additional quotient gap.

1. **Disk mass.** [DiscTrace](MarkedGaps/DiscTrace.lean) applies the
   gap to correlations of smooth tests.
   [FiniteJoint](MarkedGaps/FiniteJoint.lean) uses duality on finite sets
   of occurrence labels, and [Bessel](MarkedGaps/Bessel.lean) passes to
   the full sums. Every open disk of radius `1/2` has spectral mass at
   most one. For two markings on the same sites with shared coefficients,
   suppose their quotient has gap `k`. On bounded open frequency sets
   `E,F` with all internal distances less than one and all cross-distances
   less than `k`, the first mass on `E` plus the second on `F` is at most one.
2. **Overlap.** [TraceBridge](MarkedGaps/TraceBridge.lean) forms finite
   sampling Gram matrices. Their complements at scale `u` are positive
   semidefinite. [Schur](MarkedGaps/Schur.lean) evaluates the entrywise
   product of one complement and the conjugate of the other on the
   coefficient vector. [Projections](MarkedGaps/Projections.lean) then
   exhausts the occurrences. For `0 ≤ s ≤ 1/2` let `Fₛ(r)` be the overlap
   area of disks of radii `1/2` and `s` at separation `r`. The result is
   `π/4 + πs² − ∫ Fₛ(|ξ|) dηδ(ξ) ≤ u`.

### What passes to the limit

The widths `δₙ = 1/(4(n+1))` tend to zero. The spectra are locally finite
and the disk bound controls their mass on compact sets.
[WeakLimit](MarkedGaps/WeakLimit.lean) restricts to the closed disk of
radius two and extracts a finite subsequential limit `μ`.
`LocalLimit` gives convergence of integrals for continuous real tests
supported in the closed unit disk. On open subsets of the open disk of
radius two the limit mass is at most the lower limit of the masses.

Thus the moving disk bounds persist. Every disk about zero of radius
less than `h` eventually has zero mass, so `μ` has the full open
gap. The overlap tests are continuous and supported in the closed unit
disk. Their integrals converge along the same subsequence.

For `0 < r < 1` put `F(r) = (arccos r − r√(1−r²))/2` and
`G(r) = arccos(r)/π`. These are the overlap for `s = 1/2` and the
fraction of open disks of radius `1/2` containing a point at radius `r`
when their centers are uniform on the circle of radius `1/2`. Both
vanish for `r ≥ 1`. The gap excludes mass at zero.

For this limit under the hypotheses of `Planar.density`,
[CircleAverage](MarkedGaps/CircleAverage.lean) and
[Radial](MarkedGaps/Radial.lean) give, with `r = |ξ|`,

```text
π/2 − u ≤ ∫ F dμ ≤ (F(h)/G(h)) ∫ G dμ ≤ F(h)/G(h).
```

The middle inequality uses strict decrease of `F/G` on `(0,1)`, proved
using secant slopes of sine on `[0,π]`. Rearranging yields (1).
At `u = 1` and `h = 1/√2` all inequalities are equalities.
Below radius one the radial measure is four times the point mass at
`1/√2`, and almost every moving disk has mass one.

## From equality to a lattice · Parts II.3 and VI

[`Peak X u h s`](MarkedGaps/Peak.lean) combines admissibility,
`u > 0`, `0 < s ≤ 1/2` and `0 < h < 1/2+s` with a spectral witness.
Some finite subsequential local limit of the marked spectra concentrates
on `|ξ| = h` below radius `1/2+s`. The open disks of radius `1/2` with
centers uniform on the circle of radius `s` have mean mass one.

The rotation argument also requires a contact angle `0 < α < π` with
`2sh cos α = h² + s² − 1/4`. Then the center angles whose disks contain
a given frequency of length `h` form an arc of half-width `α`. Both
applications have such an angle.

* **Square.** `u = 1`, `h = 1/√2`, `s = 1/2` and `α = π/4`.
  The one-mark equality supplies the witness.
* **Triangular.** `u = √3/2`, `h = 1/√3`, `s = 1/(2√3)` and `α = π/3`.
  The witness comes from equality in a two-mark estimate in Part VI.

### Removing the window

Under the ordinary unit gap of positive intensity, with normalized coefficients
and unit marks, [Residual](MarkedGaps/Residual.lean) filters the amplitude
by the indicator of a moving disk `D`. It samples the inverse transform
divided by `u` at each site. On any finite set of occurrence labels the
sum of squared errors from `cᵢ wᵢ` is at most `u(1 − ηδ(D))`.

[AngleResidual](MarkedGaps/AngleResidual.lean) averages the filters with
a bounded continuous complex weight `f`, using `dθ/(2π)` over one turn.
If `|f| ≤ C` and `f` has mean `m`, the target becomes `m cᵢ wᵢ` and
the bound is `C²u` times the mean disk deficit.

Along a sequence witnessing `Peak` the mean deficit tends to zero.
Away from zero, a frequency lies on the disk boundary for only a null
set of angles. This gives continuity of the averaged multiplier there.
The gap allows a cutoff near zero. [Concentration](MarkedGaps/Concentration.lean)
and [AverageError](MarkedGaps/AverageError.lean) allow the multiplier to
be replaced by a Schwartz test `φ` agreeing with it on `|ξ| = h` and
vanishing for `|ξ| ≥ 1/2+s`. The sum of squared errors still tends to
zero for any sequence of finite sets of labels.

[Fields](MarkedGaps/Fields.lean) uses the field
`Vφ(x) = Σᵢ wᵢ (𝓕φ)(pᵢ − x)`. An observation `(φ,b)` compares
`Vφ(pᵢ)` with `b wᵢ`. For the tests just described, `b = u m`.
[MeanSquare](MarkedGaps/MeanSquare.lean) replaces the coefficient at each
summation site by the one at the observation site.
[WindowScale](MarkedGaps/WindowScale.lean) bounds the Lipschitz constant
of the transformed bump by `4πδ²` and its value on `|x| ≤ 1/(8δ)`
from below by `δ/12`. Translation boundedness controls both the Schwartz
tails and the number of sites. For these observations along the chosen
widths this gives

```text
δ² Σ_{|pᵢ| < 1/(8δ)} |Vφ(pᵢ) − u m wᵢ|² → 0.
```

### Which equations become exact

For either contact arc, choose a smooth compactly supported cutoff `χ`
equal to one at radius `h` and zero at and beyond `1/2+s`.
[Vanish](MarkedGaps/Vanish.lean) constructs three types of observation.
[Equations](MarkedGaps/Equations.lean) derives the following identities
when the countable family of observations agrees exactly at every site.

* The weight `π/α` integrates to one over the visible arc in measure
  `dθ/(2π)`. It yields `Vχ(pᵢ) = u(π/α)wᵢ`.
* The test `ψ(ξ) = (|ξ|² − h²)χ(ξ)` vanishes on the contact circle.
  Modulations of this test yield `Vψ(x) = 0` for all `x`.
* For any displacement `a`, [ArcFTC](MarkedGaps/ArcFTC.lean) integrates
  a scaled derivative of a periodic plane wave over the visible arc. The
  weight has mean zero over a full turn. The endpoint phases give
  `Vχ(pᵢ + a) = Vχ(pᵢ + R a)`, where `R` rotates by `2α`.

Continuity extends the identities from a countable dense set of
displacements. Translations move positions and preserve marks. Sums
of continuous compactly supported real tests on position–mark pairs
define marked convergence and generate the sigma algebra for laws.

**One configuration.** [Selection](MarkedGaps/Selection.lean) averages
local errors over integer translates. At a fixed radius each label
contributes to only a bounded number of translated disks. A diagonal
choice makes the errors for each observation tend uniformly to zero on
every bounded disk. [TranslateLimit](MarkedGaps/TranslateLimit.lean)
extracts a marked limit, retaining multiplicities.
[FieldLimit](MarkedGaps/FieldLimit.lean) and [ExactLimit](MarkedGaps/ExactLimit.lean)
give one admissible translated limit satisfying all the observations.

**A stationary probability law.** Suppose `X.Admissible 1 (1/√2)`
holds almost surely. For each generated square observation every
subsequence of the prescribed widths has a further subsequence giving
decay. Thus `Vanish.square_sequence` gives decay along the full sequence,
common to all such configurations. [Law](MarkedGaps/Law.lean) truncates
the local squared error at one before averaging over translates.
Stationarity keeps its expectation fixed and dominated convergence forces
it to zero. Countably many observations and radii give the identities at
every occurrence almost surely.

### Recovering the sites and marks

The ordinary gap at positive intensity guarantees a site. The mark
equation makes `Vχ` nonzero there. Rotations about two sites show that
`d − R d` is a period of `Vχ` for every site difference `d`. Rotations
also take periods to periods. Using `Vψ = 0`,
[FieldSupport](MarkedGaps/FieldSupport.lean) finds one frequency `ξ` of
length `h` whose character is one on every period of `Vχ`.

[Recovered](MarkedGaps/Recovered.lean) deduces that each site difference
has integral pairings with `v = ξ − R⁻¹ξ` and `w = R⁻¹v`. These are
**unit reciprocal vectors** at 90° in the square case and 120° in the
triangular case. In each case their area is `u`. Given the integral
pairings relative to a fixed site, translation boundedness and the
ordinary unit gap of intensity `u > 0`,
[Cardinal](MarkedGaps/Cardinal.lean) counts exactly one occurrence at
each integer pair. This fills a square or dual triangular lattice translate.

In the square case the diagonal periods of the field make the marks
constant on each parity class. Adding the marked measure to its translate
by one axis gives constant weight equal to the sum of the two values.
The marked and ordinary gaps force that sum to vanish. The marks are
therefore `c(−1)^(i+j)` with `|c| = 1`.

At `u = 1` and `h = 1/√2`, [`square_limit`](MarkedGaps/Rigidity.lean)
gives a square with these marks in the translation closure.
[`stationary_square`](MarkedGaps/MarkedTheorem.lean) gives the square
itself almost surely under the stated stationary law. The deterministic
conclusion concerns the limit only.

## Two periods and three labels · Parts III–VI

Theorem 1 concerns a translation-bounded counting configuration in ℝ⁴.
On the open unit ball its Fourier transform is half a point mass at zero.
A period acts by a permutation of the occurrences. The two given periods
span area `0 < 2u ≤ 2`. They need not generate the full group of periods.
[D4Sites](MarkedGaps/D4Sites.lean) exhibits pairs of areas `√3` and `2`
in the even-sum integer lattice D₄.

[PeriodPlane](MarkedGaps/PeriodPlane.lean) splits the ambient space into
the horizontal period plane and its orthogonal complement. Here `v,w`
denote a reduced reciprocal basis in the horizontal plane.
[Orbits](MarkedGaps/Orbits.lean) records a horizontal offset and transverse
position for each representative modulo the period lattice. The transverse
list is translation bounded and retains multiplicities.

[Horizontal](MarkedGaps/Horizontal.lean) isolates each reciprocal label
by a product test and planar Poisson summation. The zero label gives
the ordinary transverse unit gap of intensity `u`. A nonzero label `a`
gives gap `√(max(0,1−|a|²))` for the negative phase at `a` on the
offsets. This is the paper's marking at `−a`.

Given the OpenAI certificate, [Packing](MarkedGaps/Packing.lean) and
[Reduced](MarkedGaps/Reduced.lean) give `u ≥ √3/2`. The argument uses
the ordinary gap with `u > 0` and the mass bound on disks of radius
`1/2` for every ordinary bump window of width `0 < δ < 1/2`. Diagonal
terms give a lower bound of `1/u` on the spectral integral of the
certificate. The ordinary amplitude near zero, the disk bound near
the unit circle and the sign outside give an upper bound of `2/√3`
up to an arbitrarily small error.

Write `x = |v|²`, `y = |w|²` and `z = |v−w|²`. Let `h,k,e` be the
respective gap radii for `v,w,v−w`. The last marking is the quotient
of the first two. [ThreeLabels](MarkedGaps/ThreeLabels.lean) uses the
**same normalized coefficients** for all three at every width.
[SpectralLimit](MarkedGaps/SpectralLimit.lean) takes one subsequence
for all three spectra, giving finite local limits `μ,ν,ρ` respectively.

Under the ordinary unit gap with `u > 0`, `Projections.three` allows
three unit markings, shared normalized coefficients and three radii
in `[0,1/2]`. It assumes joint sampling for the first two disks and
retains two overlap integrals at fixed width. In the limit,
[`Spectral.Estimates`](MarkedGaps/Spectral.lean) specializes Part III
as follows.

* Each measure has its indicated open gap and gives mass at most one
  to open disks of radius `1/2` centered at distance at most `1/2`
  from zero. The joint Bessel bound pairs `μ` and `ρ` at cross-gap `k`.
* The ordinary disk has radius `1/2`. For `0 ≤ s,t ≤ 1/2` the first
  marked gain at radius `s` can be added to `π/4` to bound `u` from
  below. If `s+t ≤ e`, the second gain at `t` can be added as well.
  A gain is the marked disk area less its integrated overlap with the
  ordinary disk.
* For `0 ≤ s,t ≤ 1/2`, require `1/2+s ≤ h` when `s > 0` and
  `1/2+t ≤ k` when `t > 0`. Then the lower bound is the sum of the
  three areas less the overlap of the disks of radii `s,t` integrated
  against `ρ`. The extra overlap at finite width disappears when the
  full gap is restored, including at tangency.

Reduction gives `0 < x ≤ y ≤ z ≤ x+y` and `4xy − (x+y−z)² = 1/u²`.
With `u ≤ 1` the first spectral bound forces `x ≥ 1/2`.
[Lens](MarkedGaps/Lens.lean) and [Moving](MarkedGaps/Moving.lean) extend
the angular comparison to unequal disk radii. Under these estimates
`Spectral.real_gains` gives the three bounds in `Geometry.Gains`. They
allow omission of a disk and use an upper bound on the overlap of the
small pair obtained by enlarging the smaller disk.

[Boxes](MarkedGaps/Boxes.lean) proves the integer subdivision report
at scale `10⁹`. [BoxesRounding](MarkedGaps/BoxesRounding.lean) verifies
the arctangent bounds. Given the reduced ordering with `x ≥ 1/2`, the
determinant identity, `√3/2 ≤ u ≤ 1` and all three gain bounds,
[`Geometry.regions`](MarkedGaps/Geometry.lean) leaves two regions.
The exact conclusions use further real inequalities.

* **Square.** For `y ≤ 0.52` and `z ≥ 15/16`,
  [Square](MarkedGaps/Square.lean) uses `0 < u ≤ 1`, the ordering and
  determinant, nonnegative slack in the one-mark bound and
  `Square.DiffractionBounds`. [Shape](MarkedGaps/Shape.lean) supplies
  the analytic hypotheses from the spectral estimates. If `e > 0`, the
  small disks force `ρ` to have mass greater than `0.29` inside radius
  `0.40`. The [sector estimate](MarkedGaps/Joint.lean) and the scalar
  deficit bound put that mass below `0.26`. Thus `e = 0` and the scalar
  bounds force `(x,y,z,u) = (1/2,1/2,1,1)`.
* **Triangular.** Suppose `x ≤ y ≤ z` are each within `0.001` of `2/3`.
  With `u ≥ √3/2` and the determinant identity,
  [Triangle](MarkedGaps/Triangle.lean) compares
  `π/4 + L(e/2,h) + L(e/2,k)` with the determinant density `u`.
  Here `L` is the gain bound in Part IV. The excess over `u` is at
  least `0.013` times the sum of the absolute coordinate deviations.
  The two-gain bound requires the excess to be nonpositive.
  Hence `x = y = z = 2/3` and `u = √3/2`.

[Areas](MarkedGaps/Areas.lean) gives the corresponding area dichotomy
under the OpenAI certificate. [Contact](MarkedGaps/Contact.lean) obtains
`Peak` for the first marking. At the triangular endpoint,
`triangle_peak` uses the two-mark equality to prove concentration below
tangency and mean disk mass one for a selected spectral limit.
[`filled_limit`](MarkedGaps/Rigidity.lean) then supplies a single
translated limit with simple transverse filling in either case.

## Returning to four dimensions · Part VII

**Theorem 1.** [Ambient](MarkedGaps/Ambient.lean) takes a further
subsequence of the same transverse shifts to get a translation-bounded
ambient vague limit with the unit gap. [Lifting](MarkedGaps/Lifting.lean)
uses a partition of unity along the horizontal lattice. Its weights sum
to one on each orbit. After forgetting marks, the transverse occurrences
of the ambient limit therefore match the selected limit bijectively.
Each transverse point carries one translate of the same horizontal lattice.

[Parallel](MarkedGaps/Parallel.lean) establishes `BravaisPlanes`, so K
Part II gives congruence of the limit to D₄.
[BallPassage](MarkedGaps/BallPassage.lean) uses this convergence to
obtain the regular ball in the original configuration. Its translation
boundedness and unit gap allow H Theorem 2 to give rigidity there as well.

**Theorem 2.** [Transfer](MarkedGaps/Transfer.lean) takes classes of
locally finite sources in ℝ⁴ of centered ball density one half with two
independent periods of area at most `2 + 1/(j+1)`. Consider any
translation-bounded unit-gap vague limit of translates along indices
tending to infinity. The gap gives a site. A nearby site in the
approximants and a local count bound keep nonzero periods away from zero.
[Compact](MarkedGaps/Compact.lean) reduces bases in ambient space. On a
subsequence they converge to independent periods of area at most two.
Theorem 1 classifies the limit.

[LimitTools](MarkedGaps/LimitTools.lean) shows that bounded displacements
preserve centered ball density and vanishing displacements preserve the
vague limit. G Theorem 2 therefore applies to classes displaced by at
most `1/(j+1)`. Fixing one sufficiently large index gives uniform positive
constants `σ, ε, a₀`. For any such source with period area at most `2+σ`,
a bijection may move every occurrence independently by at most `ε`.
The resulting configuration `Y` satisfies `FourierGaps.Comparison Y a`
for every `0 < a ≤ a₀`.

The energy sums `exp(−a |x−y|²)` over ordered pairs of distinct
occurrences in centered open balls, divides by the occurrence count
and takes the lower limit in the extended nonnegative reals.
The comparison identifies the energy of D₄ with the Gaussian sum over
its nonzero vectors and bounds the energy of `Y` below by that sum.
Equality forces congruence to D₄ when **the displaced configuration**
`Y` is periodic, meaning a finite list of translates of a common
full-rank lattice.
