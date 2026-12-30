-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanarProj.Defs
import PlanarProj.EnergyPassage

/-!
# Main Theorems

Statements of Theorems 1, 2, and 3 (version 2.00) from the three named external inputs
`PlanarPackingCert`, `GapReduction`, and `OneBallRigidity`.
-/

@[expose] public section
noncomputable section

namespace PlanarProj

open Real Filter
open scoped Topology

/-- **Theorem 1** (high-density Gaussian optimality and periodic uniqueness from local sparse
planar projections):
Fix a nonnegative function `h(r) = o(r²)` on `[1, ∞)`. Given the three external inputs
(`PlanarPackingCert`, `GapReduction`, `OneBallRigidity`), there exist an integer `R > 1` and
constants `ε > 0`, `a₀ > 0` such that every half-density configuration satisfying
`LocalSparsePlanarProj X R ε h` obeys `Comparison X a` for all `0 < a ≤ a₀`. -/
theorem theorem1
    (hPack : PlanarPackingCert)
    (hGap : GapReduction)
    (hBall : OneBallRigidity)
    (h : ℝ → ℝ)
    (h_nonneg : ∀ r : ℝ, 1 ≤ r → 0 ≤ h r)
    (h_littleO : Tendsto (fun r : ℝ => h r / r ^ 2) atTop (𝓝 0)) :
    ∃ (R : ℕ) (ε a₀ : ℝ), 1 < R ∧ 0 < ε ∧ 0 < a₀ ∧
      ∀ X : Config, X.HalfDensity → LocalSparsePlanarProj X R ε h →
        ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a :=
  theorem1_proof hPack hGap hBall h h_nonneg h_littleO

/-- **Theorem 2** (high-density Gaussian optimality and periodic uniqueness for superpositions of
parallel planar Bravais layers of covolume at most `√3 + ε`, stable under `ε`-displacements):
Given the three external inputs (`PlanarPackingCert`, `GapReduction`, `OneBallRigidity`), there
exist `ε > 0` and `a₀ > 0` such that every half-density configuration `X` within displacement `ε`
of a locally finite superposition `X₀` of parallel planar Bravais layers of covolume at most
`√3 + ε` obeys `Comparison X a` for all `0 < a ≤ a₀`. -/
theorem theorem2
    (hPack : PlanarPackingCert)
    (hGap : GapReduction)
    (hBall : OneBallRigidity) :
    ∃ ε a₀ : ℝ, 0 < ε ∧ 0 < a₀ ∧
      ∀ X₀ X : Config, X.HalfDensity →
        PlanarBravaisLayers X₀ (Real.sqrt 3 + ε) →
        X.Displaced X₀ ε →
        ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a :=
  theorem2_proof hPack hGap hBall

/-- **Theorem 3** (high-density Gaussian optimality and periodic uniqueness for lattice-indexed
parallel planes up to indexing density `δ_* + σ`, where `δ_* = √((17 + √33) / 24) > 0.973`,
stable under `ε`-displacements with arbitrary fiber contents including empty fibers):
Given the three external inputs (`PlanarPackingCert`, `GapReduction`, `OneBallRigidity`), there
exist absolute constants `ε > 0`, `σ > 0`, `a₀ > 0` such that whenever `X₀` has centered density
`1/2` and projects orthogonally onto a 2-plane inside a translate of a planar lattice of point
density at most `δ_* + σ`, every `ε`-displacement `X` of `X₀` obeys `Comparison X a` for all
`0 < a ≤ a₀`. -/
theorem theorem3
    (hPack : PlanarPackingCert)
    (hGap : GapReduction)
    (hBall : OneBallRigidity) :
    ∃ ε σ a₀ : ℝ, 0 < ε ∧ 0 < σ ∧ 0 < a₀ ∧
      ∀ X₀ X : Config, X₀.HalfDensity →
        LatticeIndexedPlanes X₀ (deltaStar + σ) →
        X.Displaced X₀ ε →
        ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a :=
  theorem3_proof hPack hGap hBall

end PlanarProj
