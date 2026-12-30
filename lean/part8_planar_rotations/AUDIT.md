# Kernel axiom and verification audit

## 1. Scope and comparison targets

This Lean 4 formalization (`v4.37.1`, Mathlib `v4.37.1`) targets all seven main claims of this paper (Theorems 1, 2, and 3, both explicit corollaries of Theorem 2, and the Part VI marked planar equality Corollary), declared in `Rotations/Statements.lean`, re-exported by `RegistrySolution.lean`, and compared against `RegistryChallenge.lean` via `comparator.json`.

- **Permitted kernel axioms:** `propext`, `Classical.choice`, `Quot.sound` only.
- **Custom Lean axioms:** `0`.
- **Assumed steps of this paper's own proof:** `0` (`NONE`).
- **External computer checks assumed:** `0` (`PartV_Kernel.lean` verifies the 448-leaf, 895-visit, depth-21 integer enclosure certificate natively in Lean's kernel using `by decide` with zero `native_decide`, paired with the real soundness proof in `PartV_Soundness.lean`).

## 2. Explicit typed external inputs (zero custom axioms)

All cited prior-paper dependencies are passed as explicit `Prop`-valued theorem hypotheses defined in `Rotations/Defs.lean`:

| Typed input | Source cited in paper | Used by |
| --- | --- | --- |
| `Input_G` | Companion paper G, Theorem 2 (high-density Gaussian energy transfer from `GapLimits`) | `theorem_3` |
| `Input_H` | Companion paper H, Theorem 2 (translation-closure rigidity for unit-gap measures) | all 7 targets |
| `Input_K` | Companion paper K, Part II (rigidity from injective covolume-`≥ 1` transverse lattice) | all 7 targets |
| `Input_J` | Companion paper J, Sections 2–5 (rigidity for planar layers of individual area `≤ √3`) | `theorem_1`, `theorem_2_disjoint`, `theorem_3`, `corollary_marked_planar` |
| `Input_Y` | Companion paper Y, Parts II–VI & Theorem 3 (planar diffraction equality, box elimination, triangular derivatives, planar limit classification) | all 7 targets |

## 3. Compared target declarations

Run `scripts/check.sh` (from the repository root) and `lake --no-cache comparator` / `lake --no-cache comparator --paranoid` (from `lean/`) to reproduce all checks and verify the exact `#print axioms` output of `PrintAxioms.lean`.

| Lean declaration | `CLAIM_MAP.tsv` line | Expected kernel axioms |
| --- | --- | --- |
| `RotationsPlanar.theorem_1` | 2 | `propext`, `Classical.choice`, `Quot.sound` |
| `RotationsPlanar.theorem_2_part1` | 3 | `propext`, `Classical.choice`, `Quot.sound` |
| `RotationsPlanar.theorem_2_rectangular` | 4 | `propext`, `Classical.choice`, `Quot.sound` |
| `RotationsPlanar.theorem_2_part2` | 5 | `propext`, `Classical.choice`, `Quot.sound` |
| `RotationsPlanar.theorem_2_disjoint` | 6 | `propext`, `Classical.choice`, `Quot.sound` |
| `RotationsPlanar.theorem_3` | 7 | `propext`, `Classical.choice`, `Quot.sound` |
| `RotationsPlanar.corollary_marked_planar` | 8 | `propext`, `Classical.choice`, `Quot.sound` |

## 4. Forbidden-token policy

`scripts/check.sh` scans all files under `lean/Rotations/` and `lean/RegistrySolution.lean` for `sorry`, `admit`, `axiom`, and `native_decide` and rejects any occurrence. Only `lean/RegistryChallenge.lean` contains intentional challenge `sorry` bodies for Comparator comparison, and neither `Rotations` nor `RegistrySolution` imports `RegistryChallenge`.
