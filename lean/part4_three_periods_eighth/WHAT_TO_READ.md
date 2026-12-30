# What to read

This guide maps the sections of *Determinants of height transforms and three periods in the four-dimensional Gaussian problem* (version 1.00) to the Lean 4 modules in `HeightTransforms/`.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Entry points and definitions

- `RegistryChallenge.lean`: self-contained statements of the four compared theorems (`height_theorem`, `lattice_triangle_lemma`, `three_periods_eighth`, `high_density_eighth`) and all definitions they reference.
- `D4GaussianOptimality/Foundation.lean` and `HeightTransforms/Defs.lean`: shared definitions referenced by the compared statements (`ParallelPlaneLattice`, `K_PartII_Planes`, `pairWeight`, `permWeight`, `minPermWeight`, `HeightProgressions`, `HeightTheorem`, `TriangleCriterion`, `LatticeTriangleLemma`, `ThreePeriodsEighth`, `periodsEighth`, `HighDensityEighth`, and `ForcingTwoProgressions`), ordered identically to `RegistryChallenge.lean`.
- `HeightTransforms/Witnesses.lean`: concrete non-vacuity witnesses on `D₄` (`checkerboard_parallelPlaneLattice`, `checkerboard_threePeriods_sqrt8`, `eighthLabels2_witness`).
- `HeightTransforms/Assembly.lean` and `RegistrySolution.lean`: export the four compared declarations.

## Proof modules by paper section

- **Section 2 (Quantization by minors of the Cauchy transform):**
  - `HeightTransforms/Section2/MinorPoles.lean`: Cauchy matrix `Cmat`, normalized matrix `Amat`, residue-rank pole cancellation (`det_rank_pole_cancel`), zero-order matching (`solution_zero_order`), and entire horizontal strip bounds (`minorA_entire_and_strip`, `minorIsubA_entire_and_strip`).
  - `HeightTransforms/Section2/MinorSupport.lean`: Paley-Wiener contour shifts (`entire_fourier_vanish_left`, `entire_fourier_vanish_right`) and support bounds `(1)` (`minorA_support`, `minorIsubA_support`).
  - `HeightTransforms/Section2/HeightInterp.lean`: polynomial interpolation (`poly_interp_eq`), spectral synthesis (`finite_spectrum_exponentials`), trigonometric polynomial zero indexing (`trig_poly_progressions`), the Height Theorem (`height_theorem_proof`), and the Pair-and-Triangle Criterion (`pair_and_triangle_twins`).
- **Section 3 (Forcing two height progressions):**
  - `HeightTransforms/Section3/SmallVector.lean`: Section 3.1 small shortest vector criterion (`b ≤ 0.53`).
  - `HeightTransforms/Section3/ObtuseSuperbase.lean`: Section 3.2 Selling reduction (`exists_obtuse_superbase`), conorm quadratic form and 16-tree determinant (`conorm_form_and_det`), `conorm_lt_73`, and `large_vector_from_conorm`.
  - `HeightTransforms/Section3/CertCore.lean`, `HeightTransforms/Section3/CertSound.lean`, and `HeightTransforms/Section3/Certs/CertR1..R3`: Section 3.3 kernel-verified finite integer triangle test (24,003 boxes, zero `native_decide`).
  - `HeightTransforms/Section3/LatticeLemma.lean`: assembles `lattice_triangle_lemma_proof`.
- **Section 4 (Recovery of a second generator):**
  - `HeightTransforms/Section4/SmallB.lean`: small `b < R/2` reduction to `ParallelPlaneLattice` (`parallelPlaneLattice_of_small_b`).
  - `HeightTransforms/Section4/WidthEstimate.lean`: `b < 0.46`, `h₂ > q/4`, and `h_y + h_- + h₂/2 > q`.
  - `HeightTransforms/Section4/DistinctSecond.lean`: distinct-height second generator recovery (non-half and half stagger).
  - `HeightTransforms/Section4/DoubleSecond.lean`: repeated-height (`τ = 0`) bandlimited product vanishing and sign character recovery.
- **Section 5 (Final direction and Theorem 1):**
  - `HeightTransforms/Section5/SpacingAndArea.lean`: `d > 1/2`, `V² < 3p/16`, and reduced sign-kernel basis bounds.
  - `HeightTransforms/Section5/FinalEighth.lean`: `double_stack_eighth`, `distinct_final_eighth`, `repeated_final_eighth`, and `three_periods_eighth_proof`.
- **Section 6 (Passage to Gaussian energies and Theorem 2):**
  - `HeightTransforms/Section6/GaussianEighth.lean`: rank-three lattice compactness at `2√8` (`periodClosureEighth`) and reduction via G Theorem 2 (`highDensityEighth_of_threePeriodsEighth`).
- **Reused earlier libraries:** `FourierGaps/` and `D4GaussianOptimality/` provide the unit-gap framework, canonical product theory, and high-density Gaussian energy reduction through `u = √6`.
