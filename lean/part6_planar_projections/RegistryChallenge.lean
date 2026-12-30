-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic

/-!
# Comparison Statements — High-Density Gaussian Crystallization from Planar Projections in Four Dimensions (Version 2.00)

Comparison statements for Theorems 1, 2, and 3 in version 2.00 of *High-density Gaussian
crystallization from planar projections in four dimensions*, conditional only on the three cited
external inputs (`PlanarPackingCert`, `GapReduction`, `OneBallRigidity`) named in Section 1:

* `PlanarProj.theorem1` — Theorem 1 (Section 1): high-density Gaussian energy comparison `(1)`
  and periodic uniqueness from local sparse planar projections.
* `PlanarProj.theorem2` — Theorem 2 (Section 1): high-density Gaussian energy comparison `(1)`
  and periodic uniqueness for `ε`-displacements of locally finite superpositions of parallel
  planar Bravais layers of covolume at most `√3 + ε` (with half-density assumed on the displaced
  configuration `X`).
* `PlanarProj.theorem3` — Theorem 3 (Section 7): high-density Gaussian energy comparison `(1)`
  and periodic uniqueness for `ε`-displacements of half-density configurations `X₀` projecting
  orthogonally into a translate of a planar lattice of point density at most `δ_* + σ`, where
  `δ_* = √((17 + √33) / 24) > 0.973`, with arbitrary fiber contents including empty fibers.

The three open proof placeholders in this file are intentional comparator targets; their proofs
are verified independently via `RegistrySolution`. All definitions below match `PlanarProj/Defs.lean`
verbatim in identical order.
-/

@[expose] public section
noncomputable section

namespace PlanarProj

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-- Four-dimensional Euclidean space `ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Two-dimensional Euclidean space `ℝ²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Integer vector in `ℝ⁴`. -/
def intVec (z : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => (z i : ℝ))

/-- The four-dimensional checkerboard lattice `L = D₄ = {x ∈ ℤ⁴ : ∑ i, x_i ∈ 2ℤ}`. -/
def D4 : Set E4 :=
  {x | ∃ z : Fin 4 → ℤ, (∀ i, x i = (z i : ℝ)) ∧ Even (∑ i : Fin 4, z i)}

/-- The nonzero vectors of `D₄`. -/
def D4Nonzero : Set E4 := {v | v ∈ D4 ∧ v ≠ 0}

/-- The ordered Gaussian energy per site of `D₄`, `E_L(a) = ∑_{v ∈ D₄ \ {0}} e^{-a |v|²}`. -/
def energyD4 (a : ℝ) : ℝ :=
  ∑' v : D4Nonzero, Real.exp (-a * ‖(v : E4)‖ ^ 2)

/-- Integer linear combination of four vectors in `ℝ⁴`. -/
def latticeShift (b : Fin 4 → E4) (n : Fin 4 → ℤ) : E4 :=
  ∑ i : Fin 4, (n i : ℝ) • b i

/-- Locally finite counting configuration in `ℝ⁴`, allowing repeated positions. -/
structure Config where
  Site : Type
  pos : Site → E4
  finite : ∀ r : ℝ, {i | ‖pos i‖ < r}.Finite

/-- The checkerboard configuration `D₄`, with each site occurring once. -/
def checkerboard : Config where
  Site := D4
  pos v := v
  finite r := by
    obtain ⟨N, hN⟩ := exists_nat_gt r
    let B : Finset (Fin 4 → ℤ) :=
      Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(N : ℤ)) (N : ℤ)
    refine ((B.finite_toSet.image intVec).preimage (f := (Subtype.val : D4 → E4))
      Subtype.val_injective.injOn).subset ?_
    intro v hv
    obtain ⟨z, hz, _⟩ := v.property
    refine ⟨z, ?_, by ext i; exact (hz i).symm⟩
    change z ∈ B
    refine Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr ?_)
    have hi : |(z i : ℝ)| ≤ (N : ℝ) := by
      rw [← hz i, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (v : E4) i).trans (lt_trans hv hN).le
    constructor
    · apply (Int.cast_le (R := ℝ)).mp
      rw [Int.cast_neg, Int.cast_natCast]
      exact (abs_le.mp hi).1
    · apply (Int.cast_le (R := ℝ)).mp
      rw [Int.cast_natCast]
      exact (abs_le.mp hi).2

namespace Config

/-- Sites strictly inside the centered open ball of radius `r`. -/
def window (X : Config) (r : ℝ) : Finset X.Site := (X.finite r).toFinset

/-- Translate every occurrence of `X` by `t`. -/
def translate (X : Config) (t : E4) : Config where
  Site := X.Site
  pos i := X.pos i + t
  finite r := by
    refine (X.finite (r + ‖t‖)).subset fun i hi => ?_
    change ‖X.pos i + t‖ < r at hi
    change ‖X.pos i‖ < r + ‖t‖
    calc
      ‖X.pos i‖ = ‖X.pos i + t - t‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖X.pos i + t‖ + ‖t‖ := norm_sub_le _ _
      _ < _ := by linarith

/-- Centered-ball density `1/2`: `#(X ∩ B_r) / |B_r| → 1/2` as `r → ∞`. -/
def HalfDensity (X : Config) : Prop :=
  Tendsto (fun r : ℝ => ((X.window r).card : ℝ) / volume.real (Metric.ball (0 : E4) r))
    atTop (𝓝 (1 / 2))

/-- Mean ordered Gaussian pair sum on `B_r`, excluding only identical occurrences. -/
def finiteEnergy (X : Config) (a r : ℝ) : ℝ :=
  ((X.window r).card : ℝ)⁻¹ *
    ∑ i ∈ X.window r, ∑ j ∈ (X.window r).erase i,
      Real.exp (-a * ‖X.pos j - X.pos i‖ ^ 2)

/-- Lower limit of finite-window Gaussian energy per site. -/
def energy (X : Config) (a : ℝ) : ℝ≥0∞ :=
  liminf (fun r : ℝ => ENNReal.ofReal (X.finiteEnergy a r)) atTop

/-- Congruence to `D₄` via a Euclidean isometry and a bijection of occurrences. -/
def Rigid (X : Config) : Prop :=
  ∃ (g : E4 ≃ᵢ E4) (e : X.Site ≃ D4), ∀ i, X.pos i = g (e i : E4)

/-- Periodic configuration: a finite list of translates of one full-rank lattice. -/
def Periodic (X : Config) : Prop :=
  ∃ (b : Fin 4 → E4) (m : ℕ) (p : Fin m → E4) (e : Fin m × (Fin 4 → ℤ) ≃ X.Site),
    LinearIndependent ℝ b ∧ ∀ j n, X.pos (e (j, n)) = p j + latticeShift b n

/-- Uniform upper bound on counts in translates of the open unit ball. -/
def TranslationBounded (X : Config) : Prop :=
  ∃ N : ℕ, ∀ t : E4, ((X.translate t).window 1).card ≤ N

/-- Unit Fourier gap in cycles: `∑_{i ∈ X} (𝓕 f)(X.pos i) = (1/2) f(0)` for all smooth
complex Schwartz tests compactly supported inside the open unit ball. -/
def UnitGap (X : Config) : Prop :=
  ∀ f : 𝓢(E4, ℂ), HasCompactSupport f → tsupport f ⊆ Metric.ball (0 : E4) 1 →
    HasSum (fun i : X.Site => (𝓕 f) (X.pos i)) ((1 / 2 : ℂ) * f 0)

/-- Occurrence-by-occurrence displacement by at most `ε`. -/
def Displaced (X Y : Config) (ε : ℝ) : Prop :=
  ∃ e : X.Site ≃ Y.Site, ∀ i, dist (X.pos i) (Y.pos (e i)) ≤ ε

/-- Vague convergence of counting measures on `ℝ⁴` against continuous compactly supported tests. -/
def Vague (X : ℕ → Config) (Y : Config) : Prop :=
  ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => ∑' i : (X n).Site, f ((X n).pos i)) atTop
      (𝓝 (∑' i : Y.Site, f (Y.pos i)))

end Config

/-- Reference Gaussian energy of `D₄`. -/
def reference (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (energyD4 a)

/-- Energy comparison `(1)` with periodic uniqueness. -/
def Comparison (X : Config) (a : ℝ) : Prop :=
  checkerboard.energy a = reference a ∧ reference a ≤ X.energy a ∧
    (X.Periodic → X.energy a = reference a → X.Rigid)

/-- Limiting unit-gap classification hypothesis for a sequence of configuration classes. -/
def GapLimits (C : ℕ → Set Config) : Prop :=
  ∀ (n : ℕ → ℕ) (X : ℕ → Config) (t : ℕ → E4) (Y : Config),
    Tendsto n atTop atTop → (∀ j, X j ∈ C (n j)) →
    Config.Vague (fun j => (X j).translate (t j)) Y →
    Y.TranslationBounded → Y.UnitGap → Y.Rigid

/-- **External Input 2 (Companion paper, *Fourier gaps and high-density crystallization for the
four-dimensional Gaussian core model*, Theorem 2):**
If every translation-bounded unit-gap vague limit of translates of members of `C (n j)` along
`n j → ∞` is congruent to `D₄`, then Gaussian comparison and periodic uniqueness hold uniformly
for all sufficiently large indices and uniformly small positive `a ≤ a₀`. -/
def GapReduction : Prop :=
  ∀ C : ℕ → Set Config, (∀ n, ∀ X ∈ C n, X.HalfDensity) → GapLimits C →
    ∃ (n₀ : ℕ) (a₀ : ℝ), 0 < a₀ ∧ ∀ n ≥ n₀, ∀ X ∈ C n,
      ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a

/-- First and 24th squared neighbor distances within `e` of `2` at site `i`. -/
def RegularAt (X : Config) (e : ℝ) (i : X.Site) : Prop :=
  (∀ j : X.Site, j ≠ i → 2 - e ≤ dist (X.pos i) (X.pos j) ^ 2) ∧
  ∃ F : Finset X.Site, F.card = 24 ∧ i ∉ F ∧
    ∀ j ∈ F, dist (X.pos i) (X.pos j) ^ 2 ≤ 2 + e

/-- All sites of `X` in `B(x, r)` satisfy `RegularAt X e`. -/
def Window (X : Config) (e r : ℝ) (x : E4) : Prop :=
  ∀ i : X.Site, dist (X.pos i) x < r → RegularAt X e i

/-- **External Input 3 (Companion paper, *One regular ball forces global rigidity at a Fourier gap
in four dimensions*, Theorem 2):**
There exist absolute `e > 0` and `r > 0` such that any translation-bounded unit-gap configuration
with `Window X e r x` at some center `x` is congruent to `D₄`. -/
def OneBallRigidity : Prop :=
  ∃ e r : ℝ, 0 < e ∧ 0 < r ∧
    ∀ X : Config, X.TranslationBounded → X.UnitGap → (∃ x, Window X e r x) → X.Rigid

/-- **External Input 1 (*A sharp Fourier certificate for planar circle packing*, September 23, 2026,
Theorem 1.1 and (5.5)):**
There exists a real radial Schwartz function `f` on `ℝ²` with `f(0) = 2/√3`, `f(x) ≤ 0` for
`‖x‖ ≥ 1`, `𝓕 f(0) = 1`, `𝓕 f ≥ 0` real-valued, and all zeros of `𝓕 f` having squared norm in
`(4/3) ℤ_{>0}`. -/
def PlanarPackingCert : Prop :=
  ∃ f : 𝓢(E2, ℂ),
    (∀ x : E2, (f x).im = 0) ∧
    (∀ x y : E2, ‖x‖ = ‖y‖ → f x = f y) ∧
    (f 0).re = 2 / Real.sqrt 3 ∧
    (∀ x : E2, 1 ≤ ‖x‖ → (f x).re ≤ 0) ∧
    ((𝓕 f) 0).re = 1 ∧
    (∀ ξ : E2, ((𝓕 f) ξ).im = 0 ∧ 0 ≤ ((𝓕 f) ξ).re) ∧
    (∀ ξ : E2, ((𝓕 f) ξ).re = 0 → ∃ k : ℕ, 0 < k ∧ ‖ξ‖ ^ 2 = (4 / 3 : ℝ) * (k : ℝ))

/-- Nominal triangular transverse intensity `α = √3 / 2`. -/
def alpha : ℝ := Real.sqrt 3 / 2

/-- Endpoint parameter `c_* = (√33 - 3) / 12` in Section 7. -/
def cStar : ℝ := (Real.sqrt 33 - 3) / 12

/-- Indexing-density threshold `δ_* = √((17 + √33) / 24) = √(1 - c_*²)` in Theorem 3. -/
def deltaStar : ℝ := Real.sqrt ((17 + Real.sqrt 33) / 24)

/-- Canonical horizontal projection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁)`. -/
def projX (x : E4) : E2 := WithLp.toLp 2 ![x 0, x 1]

/-- Canonical transverse projection `(x₀, x₁, x₂, x₃) ↦ (x₂, x₃)`. -/
def projY (x : E4) : E2 := WithLp.toLp 2 ![x 2, x 3]

/-- Canonical pairing of horizontal and transverse planar coordinates into `ℝ⁴`. -/
def combine2 (x y : E2) : E4 := WithLp.toLp 2 ![x 0, x 1, y 0, y 1]

/-- Integer linear combination of two planar vectors. -/
def shift2 (b : Fin 2 → E2) (n : Fin 2 → ℤ) : E2 :=
  (n 0 : ℝ) • b 0 + (n 1 : ℝ) • b 1

/-- Covolume `|det(b₀, b₁)|` of a planar lattice basis `b`. -/
def covol2 (b : Fin 2 → E2) : ℝ :=
  |b 0 0 * b 1 1 - b 0 1 * b 1 0|

/-- Hypothesis of Theorem 1: in every ball of radius `R`, there is an orthogonal projection onto
some 2-plane (represented via `O : E4 ≃ₗᵢ[ℝ] E4` and `projY`) under which sites in the ball lie
within `ε` of a finite set `Y` satisfying `#(Y ∩ (y + D_r)) ≤ (α + ε) π r² + h(r)` for all
integer radii `1 ≤ r ≤ R` and all centers `y`. -/
def LocalSparsePlanarProj (X : Config) (R : ℕ) (ε : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ z : E4, ∃ (O : E4 ≃ₗᵢ[ℝ] E4) (Y : Finset E2),
    (∀ i : X.Site, dist (X.pos i) z < (R : ℝ) →
      ∃ y ∈ Y, dist (projY (O (X.pos i))) y ≤ ε) ∧
    (∀ (y : E2) (r : ℕ), 1 ≤ r → r ≤ R →
      ((Y.filter fun p => dist p y < (r : ℝ)).card : ℝ) ≤
        (alpha + ε) * Real.pi * (r : ℝ) ^ 2 + h (r : ℝ))

/-- Hypothesis of Theorem 2 (before displacement): locally finite superposition of planar Bravais
layers in parallel 2-planes, each of covolume at most `C`. Shapes, orientations, areas, shifts,
and transverse spacings may all vary arbitrarily and layers may coincide. -/
def PlanarBravaisLayers (X : Config) (C : ℝ) : Prop :=
  ∃ (O : E4 ≃ₗᵢ[ℝ] E4) (I : Type) (y p : I → E2) (b : I → Fin 2 → E2)
    (e : I × (Fin 2 → ℤ) ≃ X.Site),
    (∀ i, LinearIndependent ℝ (b i) ∧ covol2 (b i) ≤ C) ∧
    ∀ i n, O (X.pos (e (i, n))) = combine2 (p i + shift2 (b i) n) (y i)

/-- Hypothesis of Theorem 3 (before displacement): orthogonal projection onto a 2-plane is
contained in a translate of a planar lattice of point density `(covol2 b)⁻¹ ≤ δ`. Individual
fibers may be arbitrary, including empty. -/
def LatticeIndexedPlanes (X : Config) (δ : ℝ) : Prop :=
  ∃ (O : E4 ≃ₗᵢ[ℝ] E4) (b : Fin 2 → E2) (t₀ : E2),
    LinearIndependent ℝ b ∧ (covol2 b)⁻¹ ≤ δ ∧
    ∀ i : X.Site, ∃ n : Fin 2 → ℤ, projY (O (X.pos i)) = t₀ + shift2 b n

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
        ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a := by
  sorry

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
        ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a := by
  sorry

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
        ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a := by
  sorry

end PlanarProj
