# At High Density, the Torquato–Stillinger (2008) 4D Gaussian Crystallization Conjecture Holds Across Selected Multi-Period, Planar, and Varying Bravais-Layer Classes

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/TPHMK.HCLNJ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25772093  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25772092

## Abstract

Torquato and Stillinger (2008) conjectured that the four-dimensional checkerboard root lattice D4 minimizes the Gaussian core energy at every density among all locally finite point configurations, a conjecture established for full-rank lattices by Luo and Wei (2026) and at low density in earlier work (2026). Building on the Fourier-gap reduction and one-ball rigidity framework of our companion paper (2026), we prove high-density Gaussian optimality of D4 (equivalently, small positive Gaussian rate a at centered density 1/2, with periodic uniqueness and small arbitrary nonperiodic site displacements) and exact unit-Fourier-gap rigidity across three broad non-lattice regimes. First, we establish rigidity and high-density optimality for small periodic motifs of up to seven translates of any full-rank lattice, for configurations with three independent periods spanning covolume up to 6 (with a positive margin for the Gaussian comparison), for configurations with two independent periods of area at most 2, for parallel planar Bravais layers of area at most 2 under independent rotations, reflections, and structured mixtures or common-reciprocal variations, and for parallel arithmetic progressions (giving both a spacing lower bound above 1.3765 at the unit gap and a strict all-rate Gaussian comparison at or below spacing 1.2). Second, for general unit-gap configurations we prove half-space determination outside a countable union of great circles, and under finite local complexity we establish an O(1 + R^2) quadratic bound on the logarithm of the radius-R patch count and (when the Fourier transform is a locally finite complex measure on a translate of the open annulus of radii between 0.62 and 1.68) prove that the existence of such a nonperiodic configuration is equivalent to the possibility of a finite coset replacement on one layer of a fully periodic configuration; we further prove uniqueness of up to three cosets in a layer of ambient rank-three periods and up to six planar cosets from short character sums, algebraic-curve and positive tempered recovery on planes, and checkerboard rigidity from a single saturated layer of m in {4, 5, 6} sites modulo three periods of covolume at most 2m (volume through 12). Third, we prove exact-gap rigidity and high-density Gaussian optimality for stacks of three-dimensional Bravais layers: up to three cosets of a varying lattice per layer (and independently chosen lattices under sublinear covering-radius growth), common covolume through 4.004, independently varying parallel covolumes through 4, and layers lying in arbitrary distinct affine hyperplane directions through covolume 2 sqrt(3) (classifying all mixed-direction decompositions at the endpoint). Parts of the proof are computer-assisted: finitely many exact integer, rational, and interval inequalities are verified and specified in full inside the corresponding parts of the manuscript so that every check is independently reproducible. The unrestricted high-density Gaussian comparison and the unrestricted classification of unit-gap counting measures remain open.

## Lean 4 verification

- **Lean 4 source:** https://github.com/david44hello/paper_d4_high_density_periods_layers/tree/main/lean
- **Scope (partial formalization of version 1):** Six standalone verified Lean 4 subprojects (`part3_three_periods_seventh/`, `part4_three_periods_eighth/`, `part6_planar_projections/`, `part7_marked_gaps_two_periods/`, `part8_planar_rotations/`, and `part9_planar_reflections_mixtures/`) formalize **Parts 3, 4, 6, 7, 8, and 9** of version 1 of the paper (23 compared declarations in total: 3 unconditional and 20 conditional on explicit typed hypotheses), checked by Lean 4 (`v4.37.1`), `nanoda`, and `lake comparator` with no custom axioms and no external computer checks assumed inside these six parts (every finite certificate used inside these six parts is checked inside the Lean 4 kernel).
- **Missing results:** **Parts 1–2, Part 5, and Parts 10–40 of version 1 of the paper (34 of the 40 parts) are not formalized in this release.** Within Parts 3, 4, 6, 7, 8, and 9, no proof step of those six parts is assumed, while cited companion and prior results (the planar circle-packing Fourier certificate, the Fourier-gap reduction to Gaussian optimality, one-regular-ball rigidity, the parallel-planes classification, and inter-part dependencies passed as explicit typed records) are taken as explicit theorem hypotheses and are not proved inside each standalone subproject. The unrestricted high-density Gaussian conjecture and the unrestricted classification of unit-gap counting measures remain open mathematically.
- **Guide and statement map:** See [`lean/README.md`](lean/README.md) for the full part-by-part statement map and verification commands, and [the Lean proof page](https://mathpreprints.org/u/davegoel/lean/repo/paper_d4_high_density_periods_layers/) for proof news.

## Contents

- `paper/d4_high_density_periods_layers_v1.pdf`: the paper (v1, 283 pages).
- `paper/d4_high_density_periods_layers_v1.tex`: its LaTeX source.
- `lean/`: partial Lean 4 formalization covering Parts 3, 4, 6, 7, 8, and 9 of version 1 (six standalone subprojects).
- `LICENSE` and `NOTICE`: terms and origin notice for the Lean 4 formalization and documentation.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 formalization (`lean/`) and documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_d4_high_density_periods_layers/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_d4_high_density_periods_layers/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 03:15:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982248** (`2026-12-30 03:31:29 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_d4_high_density_periods_layers/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_d4_high_density_periods_layers/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (1109 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 03:54:42 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 03:54 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
