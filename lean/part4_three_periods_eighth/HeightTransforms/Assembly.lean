-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Defs
public import HeightTransforms.Witnesses
public import HeightTransforms.Section2.HeightInterp
public import HeightTransforms.Section3.LatticeLemma
public import HeightTransforms.Section5.FinalEighth
public import HeightTransforms.Section6.GaussianEighth

/-!
# Assembly of all main theorems

Exports the four compared declarations matching `RegistryChallenge.lean`:
- `HeightTransforms.height_theorem` (Section 2 Height Theorem, unconditional)
- `HeightTransforms.lattice_triangle_lemma` (Section 3 Lemma, unconditional)
- `HeightTransforms.three_periods_eighth` (Theorem 1, conditional on `K_PartII_Planes`)
- `HeightTransforms.high_density_eighth` (Theorem 2, conditional on `K_PartII_Planes`)
-/
@[expose] public section
noncomputable section
namespace HeightTransforms

/-- Section 2 Height Theorem (unconditional from Lean's three standard foundations). -/
theorem height_theorem : HeightTheorem :=
  Section2.height_theorem_proof

/-- Section 3 Lemma (geometric part; unconditional, including kernel-checked
Section 3.3 finite integer triangle verification). -/
theorem lattice_triangle_lemma : LatticeTriangleLemma :=
  Section3.lattice_triangle_lemma_proof

/-- Theorem 1 (conditional only on `K_PartII_Planes`, K Part II). -/
theorem three_periods_eighth : ThreePeriodsEighth :=
  Section5.three_periods_eighth_proof

/-- Theorem 2 (conditional only on `K_PartII_Planes`, K Part II). -/
theorem high_density_eighth : HighDensityEighth :=
  highDensityEighth_of_threePeriodsEighth three_periods_eighth

end HeightTransforms
