# Guide to the formalization
Version 1.00. Theorem 1 (unit Fourier gap classification through covolume `2√7`) and Theorem 2 (high-density Gaussian comparison with displacement stability).

What is proved is the Lean statement below each comment. The declarations and the predicates they reference specify the full hypotheses. [RegistryChallenge](RegistryChallenge.lean) gives a self-contained list of the two comparison targets. [RegistrySolution](RegistrySolution.lean) imports their proofs. The [claim map](CLAIM_MAP.tsv) identifies the supporting results.

## 1. Statements, Named Inputs, and Witnesses
- [Foundation](D4GaussianOptimality/Foundation.lean): `E4`, `D4`, `Config`, `HalfDensity`, `energy`, `Rigid`, `Periodic`, `Displaced`, `TranslationBounded`, `Vague`, `UnitGap`, `Comparison`, `GapLimits`, `GapReduction`, `Frame`, `shift`, `covol`, `ThreePeriods`, `Stable`.
- [Defs](ThreePeriodsSeven/Defs.lean): `Frame2`, `shift2`, `covol2`, `PlanarBravaisPlanes`, `PlanarBravaisClassification` (Part II of *High-density Gaussian optimality of the four-dimensional checkerboard on parallel lines and planes*), `periods7`, `PeriodClassificationSeven` (Theorem 1), `HighDensityPeriodsSeven` (Theorem 2).
- [Statements](ThreePeriodsSeven/Statements.lean): Public entry points `period_classification_seven` (Theorem 1) and `high_density_periods_seven` (Theorem 2).
- [Witnesses](ThreePeriodsSeven/Witnesses.lean): Non-vacuity and sharpness witnesses `checkerboard_planarBravais` (`D₄` satisfies `PlanarBravaisPlanes` with `covol2 a = 1`) and `checkerboard_threePeriods_sqrt7` (`D₄` admits a primitive three-period section orthogonal to `(2, 1, 1, 1)` of covolume `2√7`).
- [RegistryChallenge](RegistryChallenge.lean), [RegistrySolution](RegistrySolution.lean), and [comparator.json](comparator.json): Frozen challenge/solution pair for independent kernel comparison.

## 2. Proof Architecture (Paper Sections 2–6)
- **Section 2 (Variable-width sampling and exact 3D superbase verification):**
  - [Sec2Sampling](ThreePeriodsSeven/Sec2Sampling.lean): Proves Eq. (2) (`variable_width_sampling`), using compactly supported smooth bumps convolved with themselves and modulated to `D.height i₀` against `D.unweighted` and `D.weighted`.
  - [Sec2Superbase](ThreePeriodsSeven/Sec2Superbase.lean): Proves existence of an obtuse superbase (`exists_obtuse_superbase`), the quadratic form identity (`norm_sq_eq_formReal`), the 16-tree determinant identity (`gram_det_eq_detReal`), and the initial edge bound `x_e < 0.55` (`superbase_edge_lt`).
  - [Sec2CertCore](ThreePeriodsSeven/Sec2CertCore.lean): Pure-`Nat`, zero-Mathlib certificate checker `checkCert` supporting ordering/cut/determinant tightening, box splits, and both constant-width and affine-width sampling leaves.
  - [Sec2CertSound](ThreePeriodsSeven/Sec2CertSound.lean): Soundness theorem `checkCert_sound` (including secant convexity `secant_quad_le`, Taylor determinant lower bound `detReal_taylor_ge`, and knapsack elimination).
  - `ThreePeriodsSeven/Cert/Range0.lean` .. `Range5.lean` (and sharded leaf modules `R{r}_{k}.lean`): Pure kernel `rfl` verification of the six ranges covering `u ∈ [2.500, 2.645752]` (`23,080` leaves total, zero `native_decide`).
  - [Sec2Cert](ThreePeriodsSeven/Sec2Cert.lean): Combines `hermite_three_bounds` (`u ≤ 5/2`) with `Sec2Sampling`, `Sec2Superbase`, `Sec2CertSound`, and `Cert.Range0..5` (`u ∈ [5/2, √7]`) to prove Eq. (1) (`first_vector_eq1`).
- **Section 3 (Twin heights and `b ≥ R / 2`):**
  - [Sec3TwinHeights](ThreePeriodsSeven/Sec3TwinHeights.lean): `double_stack_of_bound` (applies `twin_heights` via Eq. (1)) and `first_lower_or_rigid` (constructs `PlanarBravaisPlanes X` when `b < R / 2` and invokes `PlanarBravaisClassification`).
- **Section 4 (Second generator):**
  - [Sec4SecondGen](ThreePeriodsSeven/Sec4SecondGen.lean): `second_gen_seven` produces `SevenPlane P x y z` in both Case A (`‖y‖ < R`) and Case B (via Eq. (5) `b < 0.41`, Eq. (6) height bounds, and phase recovery in the distinct non-half-stagger, half-stagger, and repeated-height cases).
- **Section 5 (Last direction and Theorem 1):**
  - [Sec5LastDir](ThreePeriodsSeven/Sec5LastDir.lean): `last_spacing_seven`, `distinct_seven`, `repeated_seven`, and `period_classification_seven_proof`, reusing `wave_kernel`, `WaveKernel.unique`, `adjusted_kernel`, `coset_dual`, `orbit_pair`, `rigid_of_dual`, `coincident_min`, `next_section`, `varying_classification`, and `period_classification` from `FourierGaps`.
- **Section 6 (High-density Gaussian comparison and Theorem 2):**
  - [Sec6Gaussian](ThreePeriodsSeven/Sec6Gaussian.lean): `periodClosure_seven` and `high_density_periods_seven_of_thm1`, passing from Theorem 1 and `GapReduction` to Theorem 2.

## 3. How the Proof Differs from the Paper and Reused Base Modules
- In Section 2.2, instead of an external C++ search using assignment duality (Eq. (3)) over 553,357 boxes, the Lean formalization verifies Eq. (1) inside Lean's kernel via a tighter 23,080-leaf branch-and-bound certificate using pure-`Nat` arithmetic, constant and affine variable-width sampling leaves, and `rfl` kernel reduction. Both the paper and Lean establish the exact same inequality (Eq. (1)) on `u ∈ [5/2, √7]`, with no external computation assumed.
- The modules under `D4GaussianOptimality/` and `FourierGaps/` are reused from Dave Goel's Lean 4 developments (*A common neighborhood for local universal optimality of the four-dimensional checkerboard lattice* and *Fourier gaps and high-density crystallization for the four-dimensional Gaussian core model*, Sections 6–8). They supply lattice geometry, Fourier-gap mechanics, twin heights, short-arc rigidity, wave-kernel classification, Propositions 3–4 through covolume `2√6`, and rank-three lattice compactness, all verified using only Lean's three standard axioms.
- The library comments summarize each lemma briefly; the Lean statement immediately below each comment specifies all hypotheses and conclusions.
