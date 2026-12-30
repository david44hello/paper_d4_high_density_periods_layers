-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Foundation
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Definitions for Local Optimality of the Four-Dimensional Checkerboard Lattice

Version 1.10. Companion definitions for *A common neighborhood for local universal
optimality of the four-dimensional checkerboard lattice*. The basic lattice,
energy and kernel definitions are in Foundation. The external hypotheses and
certificate listed below play no role in the Fourier gap theorems.

- The four-dimensional checkerboard lattice `D4`, its root shell `D4Roots`, shells `d4Shell m`,
  and ordered Gaussian energy `energyD4 a`.
- Ordered neighbor distances `kthDist`, `ε`-regular sites for finite configurations (`IsRegular`)
  and locally finite sets (`IsRegularSet`), ordered pair energy `orderedGaussianEnergy`,
  regular strain sum `regularStrainSum`, and periodic configurations (`IsPeriodicWith`,
  `periodicGaussianEnergy`).
- The Appendix P shifted second moment `shiftedSecondMoment`, Gaussian Hessian `gaussianHessian`,
  and displacement symbol `displacementSymbol`.
- The two cited external theorems stated as typed hypotheses (`DLMK_Kissing24` = de Laat,
  Leijenhorst & de Muinck Keizer, Theorem 5.3; `CDM_CubicRigidity` = Conti, Dolzmann & Müller,
  Theorem 1.1 with `p = 3, q = 4, g = 0`) and the single finite rational certificate check
  (`BernsteinSchurCert36` = Appendix P.3 positivity of the 91,375 degree-36 Bernstein matrices
  of weight `3 ≤ |α| ≤ 36`).
-/

@[expose] public section
noncomputable section

namespace D4GaussianOptimality

open Real MeasureTheory Filter
open scoped InnerProductSpace Matrix Classical

/-- The 24 roots `R = {v ∈ D₄ : |v|² = 2}`. -/
def D4Roots : Set E4 := {v | v ∈ D4 ∧ ‖v‖ ^ 2 = 2}

/-- Even-sum integer vectors in the box `[-B, B]⁴`. -/
def d4IntBox (B : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
    fun z => (∑ i : Fin 4, z i) % 2 = 0

/-- The finite shell `{v ∈ D₄ : |v|² = 2m}` as a `Finset E4`. -/
def d4Shell (m : ℕ) : Finset E4 :=
  ((d4IntBox m).filter fun z => ∑ i : Fin 4, z i ^ 2 = (2 * m : ℤ)).image intVec

/-! ## Finite configurations, sorted neighbor distances, and regularity -/

/-- Distances from `x` to `X \ {x}` sorted in nondecreasing order, counted with multiplicity. -/
def sortedDists (X : Finset E4) (x : E4) : List ℝ :=
  ((X.erase x).val.map (fun y => dist x y)).sort (· ≤ ·)

/-- The `(i + 1)`-th smallest distance from `x` to another point of `X` (0-indexed: `i = 0` is `d₁(x)`,
`i = 23` is `d₂₄(x)`). Only evaluated under `IsRegular`, where `24 ≤ (X.erase x).card`. -/
def kthDist (X : Finset E4) (x : E4) (i : ℕ) : ℝ :=
  (sortedDists X x).getD i 0

/-- A site `x ∈ X` is `ε`-regular if `X` has at least 24 other points and
`√2 - ε ≤ d₁(x) ≤ d₂₄(x) ≤ √2 + ε`. -/
def IsRegular (ε : ℝ) (X : Finset E4) (x : E4) : Prop :=
  x ∈ X ∧ 24 ≤ (X.erase x).card ∧
    Real.sqrt 2 - ε ≤ kthDist X x 0 ∧ kthDist X x 23 ≤ Real.sqrt 2 + ε

/-- A site `x ∈ P` in a (possibly infinite) set `P ⊆ ℝ⁴` is `ε`-regular if every other point of `P`
lies at distance at least `√2 - ε` from `x` and at least 24 other points of `P` lie within
`√2 + ε` of `x`. Agrees with `IsRegular` for finite sets `X`. -/
def IsRegularSet (ε : ℝ) (P : Set E4) (x : E4) : Prop :=
  x ∈ P ∧
    (∀ y ∈ P, y ≠ x → Real.sqrt 2 - ε ≤ dist x y) ∧
    (24 : ENat) ≤ {y : E4 | y ∈ P ∧ y ≠ x ∧ dist x y ≤ Real.sqrt 2 + ε}.encard

/-- Ordered pair Gaussian energy `∑_{x ≠ y ∈ X} e^{-a |x - y|²}` of a finite set `X`. -/
def orderedGaussianEnergy (a : ℝ) (X : Finset E4) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ X.erase x, Real.exp (-a * ‖x - y‖ ^ 2)

/-- Regular nearest-24 squared-length strain sum
`∑_{x regular} ∑_{i=1}^{24} (d_i(x)² - 2)²`. -/
def regularStrainSum (ε : ℝ) (X : Finset E4) : ℝ :=
  ∑ x ∈ X.filter (fun x => IsRegular ε X x),
    ∑ i : Fin 24, (kthDist X x i.val ^ 2 - 2) ^ 2

/-! ## Periodic configurations -/

/-- `P` is a periodic set with full-rank lattice basis `b` and finite motif `F` of distinct
representatives modulo the lattice. -/
def IsPeriodicWith (P : Set E4) (b : Fin 4 → E4) (F : Finset E4) : Prop :=
  LinearIndependent ℝ b ∧
    F.Nonempty ∧
    (∀ x ∈ F, ∀ y ∈ F, ∀ n : Fin 4 → ℤ, x + latticeShift b n = y → x = y ∧ n = 0) ∧
    P = {x | ∃ f ∈ F, ∃ n : Fin 4 → ℤ, x = f + latticeShift b n}

/-- Density `|F| / vol(fundamental domain)` of a periodic set `(P, b, F)`. -/
def periodicDensity (b : Fin 4 → E4) (F : Finset E4) : ℝ :=
  (F.card : ℝ) / (volume (latticeFundDomain b)).toReal

/-- Ordered Gaussian energy per site of a periodic set `(P, b, F)` at parameter `a > 0`. -/
def periodicGaussianEnergy (a : ℝ) (P : Set E4) (F : Finset E4) : ℝ :=
  (F.card : ℝ)⁻¹ *
    ∑ x ∈ F, ∑' y : {y : E4 // y ∈ P ∧ y ≠ x}, Real.exp (-a * ‖(y : E4) - x‖ ^ 2)

/-- Standard basis of `D₄`: `(1,1,0,0), (1,-1,0,0), (0,1,1,0), (0,0,1,1)` (covolume 2). -/
def d4BasisVec (i : Fin 4) : E4 :=
  match i with
  | ⟨0, _⟩ => WithLp.toLp 2 ![1, 1, 0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![1, -1, 0, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, 1, 1, 0]
  | ⟨3, _⟩ => WithLp.toLp 2 ![0, 0, 1, 1]

/-- The reference fundamental parallelepiped of `D₄` (volume `2`). -/
def d4FundDomain : Set E4 := latticeFundDomain d4BasisVec

/-! ## Appendix P objects: shifted second moment and displacement symbol -/

/-- Rank-one outer product `Q(z) = z zᵀ` as a `4 × 4` real matrix. -/
def outerSq (z : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => z i * z j

/-- Shifted Gaussian second moment `S(a, w) = ∑_{v ∈ D₄} Q(v + w) exp(a (2 - |v + w|²))`. -/
def shiftedSecondMoment (a : ℝ) (w : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    ∑' v : D4, ((v : E4) + w) i * ((v : E4) + w) j * Real.exp (a * (2 - ‖(v : E4) + w‖ ^ 2))

/-- Hessian matrix `D² f_s(v)` of the Gaussian `f_s(x) = exp(-s |x|²)` at `v ∈ ℝ⁴`:
`(D² f_s(v))_{ij} = 2 s e^{-s |v|²} (2 s v_i v_j - δ_{ij})`. -/
def gaussianHessian (s : ℝ) (v : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    2 * s * Real.exp (-s * ‖v‖ ^ 2) * (2 * s * v i * v j - if i = j then 1 else 0)

/-- The displacement symbol matrix `∑_{v ∈ D₄} (1 - cos(2π q · v)) D² f_s(v)` of `(P2)`. -/
def displacementSymbol (s : ℝ) (q : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    ∑' v : D4, (1 - Real.cos (2 * Real.pi * ⟪q, (v : E4)⟫_ℝ)) * gaussianHessian s (v : E4) i j

/-- Root-shell displacement multiplier `∑_{r ∈ R} |1 - e^{2π i q · r}|²`. -/
def rootDisplacementNormSq (q : E4) : ℝ :=
  ∑ r ∈ d4Shell 1, ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (⟪q, r⟫_ℝ : ℂ))‖ ^ 2

/-! ## Exact rational polynomials and degree-36 Bernstein coefficients (Appendix P.1–P.3) -/

/-- Reciprocal threshold `c = 111 / 50` of Appendix P. -/
def cApp : ℝ := 111 / 50

/-- Simplex vertex matrix `W` of Appendix P.1, with columns the four nonzero simplex vertices. -/
def Wmat : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 12 : ℝ) • !![12, 6, 8, 9; 0, 6, 4, 3; 0, 0, 4, 3; 0, 0, 0, 3]

/-- Coordinate linear forms `w_k(z) = (W z)_k` as multivariate polynomials in `z : Fin 4 → ℝ`. -/
def wPoly (k : Fin 4) : MvPolynomial (Fin 4) ℝ :=
  ∑ j : Fin 4, MvPolynomial.C (Wmat k j) * MvPolynomial.X j

/-- Squared norm polynomial `X(z) = |W z|²`. -/
def XPoly : MvPolynomial (Fin 4) ℝ :=
  ∑ k : Fin 4, wPoly k ^ 2

/-- Rank-one matrix polynomial `U(z)_{ij} = (W z)_i (W z)_j`. -/
def UPoly (i j : Fin 4) : MvPolynomial (Fin 4) ℝ :=
  wPoly i * wPoly j

/-- Linear exponent polynomial `b_v(z) = -2 ⟨v, W z⟩`. -/
def bPoly (v : E4) : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.C (-2 : ℝ) * ∑ k : Fin 4, MvPolynomial.C (v k) * wPoly k

/-- Shifted outer product polynomial `Q_v(z)_{ij} = (v_i + (W z)_i)(v_j + (W z)_j)`. -/
def QPoly (v : E4) (i j : Fin 4) : MvPolynomial (Fin 4) ℝ :=
  (MvPolynomial.C (v i) + wPoly i) * (MvPolynomial.C (v j) + wPoly j)

/-- Truncated exponential polynomial `∑_{d=0}^{N} p^d / d!`. -/
def truncExp (N : ℕ) (p : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℝ :=
  ∑ d ∈ Finset.range (N + 1), MvPolynomial.C ((Nat.factorial d : ℝ)⁻¹) * p ^ d

/-- Truncated shell polynomial `E_j` (each exponential truncated at degree 36). -/
def EPoly (shell : Finset E4) (i j : Fin 4) : MvPolynomial (Fin 4) ℝ :=
  ∑ v ∈ shell, QPoly v i j * truncExp 36 (MvPolynomial.C cApp * bPoly v)

/-- Truncated derivative shell polynomial `H_j` (each exponential truncated at degree 36). -/
def HPoly (shell : Finset E4) (i j : Fin 4) : MvPolynomial (Fin 4) ℝ :=
  ∑ v ∈ shell, bPoly v * QPoly v i j * truncExp 36 (MvPolynomial.C cApp * bPoly v)

/-- Truncated polynomial `M` of Appendix P.2. -/
def MPoly (i j : Fin 4) : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.C 84 * UPoly i j +
    EPoly (d4Shell 1) i j +
    MvPolynomial.C (85 : ℝ)⁻¹ * XPoly * EPoly (d4Shell 2) i j

/-- Truncated polynomial `D` of Appendix P.2 (terms of total degree `≤ 36` give `D₃₆`). -/
def DPoly (i j : Fin 4) : MvPolynomial (Fin 4) ℝ :=
  MPoly i j -
    if i = j then
      (MvPolynomial.C 12 + MvPolynomial.C (24 / 85 + 6 / 5 : ℝ) * XPoly) *
        truncExp 36 (MvPolynomial.C cApp * XPoly)
    else 0

/-- Truncated polynomial `J` of Appendix P.2 (terms of total degree `≤ 36` give `J₃₆`). -/
def JPoly (i j : Fin 4) : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.C 168 * UPoly i j +
    HPoly (d4Shell 1) i j +
    MvPolynomial.C (85 : ℝ)⁻¹ * XPoly *
      (HPoly (d4Shell 2) i j - MvPolynomial.C 2 * EPoly (d4Shell 2) i j) -
    XPoly * MPoly i j -
    if i = j then MvPolynomial.C (10 : ℝ)⁻¹ * XPoly else 0

/-- Degree-36 Bernstein matrix coefficient `B_α` of a `4 × 4` matrix polynomial `P` on the
4-simplex `z_i ≥ 0, ∑ z_i ≤ 1`:
`B_α = ∑_{β ≤ α} (∏_k C(α_k, β_k)) ((36 - |β|)! / 36!) (∏_k β_k!) [z^β] P`. -/
def bernsteinCoeff36 (P : Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℝ)
    (α : Fin 4 → ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    ∑ β ∈ Fintype.piFinset (fun k : Fin 4 => Finset.range (α k + 1)),
      (∏ k : Fin 4, (Nat.choose (α k) (β k) : ℝ)) *
      ((Nat.factorial (36 - ∑ k : Fin 4, β k) : ℝ) / (Nat.factorial 36 : ℝ)) *
      (∏ k : Fin 4, (Nat.factorial (β k) : ℝ)) *
      MvPolynomial.coeffAddMonoidHom (Finsupp.equivFunOnFinite.symm β) (P i j)

/-! ## Explicit typed external inputs (two cited theorems + one A3 finite computer check) -/

/-- **Cited Input 1 (de Laat, Leijenhorst & de Muinck Keizer, Theorem 5.3, arXiv:2404.18794):**
Uniqueness of the 24-point kissing configuration in `ℝ⁴` up to `O(4)`. Every set of 24 unit
vectors in `ℝ⁴` with mutual distance at least `1` is orthogonally equivalent to the normalized
`D₄` root system `(1 / √2) R`. -/
def DLMK_Kissing24 : Prop :=
  ∀ S : Finset E4, S.card = 24 →
    (∀ u ∈ S, ‖u‖ = 1) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ ‖u - v‖) →
    ∃ O : E4 ≃ₗᵢ[ℝ] E4,
      (S : Set E4) = (fun r => O ((1 / Real.sqrt 2 : ℝ) • r)) '' D4Roots

/-- Frobenius norm `‖M‖_F = √(∑_{i,j} M_{ij}²)` of a `4 × 4` real matrix. -/
def frobNorm (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 4, ∑ j : Fin 4, (M i j) ^ 2)

/-- Frobenius distance `dist_F(A, SO(4))` from a `4 × 4` real matrix `A` to `SO(4)`. -/
def distToSO4 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  sInf {d : ℝ | ∃ Q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, d = frobNorm (A - Q)}

/-- **Cited Input 2 (Conti, Dolzmann & Müller, Theorem 1.1, arXiv:1203.1138, `p = 3, q = 4, g = 0`;
see also Friesecke–James–Müller and Conti–Schweizer):**
Quantitative cubic geometric rigidity on the reference fundamental parallelepiped `d4FundDomain`
of `D₄`. There exists `C > 0` such that for every Lipschitz map `u : ℝ⁴ → ℝ⁴` with measurable
a.e. derivative `G` on `d4FundDomain`, there is a rotation `Q ∈ SO(4)` with
`∫_{Ω} ‖G(x) - Q‖_F³ dx ≤ C ∫_{Ω} dist_F(G(x), SO(4))³ dx`. -/
def CDM_CubicRigidity : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (u : E4 → E4) (G : E4 → Matrix (Fin 4) (Fin 4) ℝ),
      (∃ K : NNReal, LipschitzWith K u) →
      (∀ i j : Fin 4, Measurable (fun x => G x i j)) →
      (∀ᵐ x ∂(volume.restrict d4FundDomain),
        HasFDerivAt u (Matrix.toEuclideanLin (G x)).toContinuousLinearMap x) →
      ∃ Q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ,
        ∫ x in d4FundDomain, frobNorm (G x - Q) ^ 3 ≤
          C * ∫ x in d4FundDomain, distToSO4 (G x) ^ 3

/-- **Computer-Check Input (Appendix P.3, A3 finite rational sign certificate):**
For each of the `91,375 = C(40,4) - 15` multi-indices `α : Fin 4 → ℕ` with `3 ≤ |α| ≤ 36`,
both degree-36 Bernstein matrix coefficients `B_α(D₃₆)` and `B_α(J₃₆)` are positive semidefinite
(verified in exact rational arithmetic via two independent integer/Schur implementations).
Weights `0`, `1`, and the grouped quadratic `2` are NOT assumed here and are proved directly in Lean. -/
def BernsteinSchurCert36 : Prop :=
  ∀ α : Fin 4 → ℕ, 3 ≤ ∑ i : Fin 4, α i → ∑ i : Fin 4, α i ≤ 36 →
    (bernsteinCoeff36 DPoly α).PosSemidef ∧ (bernsteinCoeff36 JPoly α).PosSemidef

/-! ## Quantitative local optimality bound and periodic equality predicates -/

/-- The quantitative local optimality bound `(1)` at parameter `a`, threshold `ε`, and coercivity
constant `c_a` for every sequence of finite configurations `X_j ⊆ B(0, T_j)` of lower density
`≥ 1/2` with vanishing irregular fraction. -/
def LocalOptimalityBound (a ε c_a : ℝ) : Prop :=
  ∀ (T : ℕ → ℝ) (X : ℕ → Finset E4),
    (∀ j, 0 < T j) →
    Tendsto T atTop atTop →
    (∀ j, (X j).Nonempty) →
    (∀ j, (X j : Set E4) ⊆ Metric.ball (0 : E4) (T j)) →
    ((1 / 2 : ℝ) : EReal) ≤
      Filter.liminf
        (fun j => ((((X j).card : ℝ) / (volume (Metric.ball (0 : E4) (T j))).toReal : ℝ) : EReal))
        atTop →
    Tendsto
      (fun j => (((X j).filter (fun x => ¬ IsRegular ε (X j) x)).card : ℝ) / ((X j).card : ℝ))
      atTop (nhds 0) →
    (energyD4 a : EReal) ≤
      Filter.liminf
        (fun j =>
          (((1 / ((X j).card : ℝ)) * orderedGaussianEnergy a (X j) -
            (c_a / ((X j).card : ℝ)) * regularStrainSum ε (X j) : ℝ) : EReal))
        atTop

/-- Periodic equality at parameter `a` and threshold `ε`: any periodic set of density `1/2`
whose every site is `ε`-regular and whose ordered Gaussian energy per site equals `E_L(a)` is
an isometric copy of `D₄`. -/
def PeriodicEquality (a ε : ℝ) : Prop :=
  ∀ (P : Set E4) (b : Fin 4 → E4) (F : Finset E4),
    IsPeriodicWith P b F →
    periodicDensity b F = 1 / 2 →
    (∀ x ∈ P, IsRegularSet ε P x) →
    periodicGaussianEnergy a P F = energyD4 a →
    ∃ Φ : E4 ≃ᵢ E4, P = Φ '' D4

/-! ## Positive Gaussian mixtures (Appendix Q, Theorem Q) -/

/-- Positive Gaussian mixture potential `Φ_ν(t) = ∫_{[0, ∞)} e^{-a t} dν(a)` evaluated in `ℝ≥0∞`.
By Bernstein's theorem, this class contains every completely monotone function of squared distance. -/
def mixturePotential (ν : Measure ℝ) (t : ℝ) : ENNReal :=
  ∫⁻ a in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-a * t)) ∂ν

/-- Ordered mixture energy per site of `D₄`, `∑_{v ∈ D₄ \ {0}} Φ_ν(|v|²)`. -/
def mixtureEnergyD4 (ν : Measure ℝ) : ENNReal :=
  ∑' v : D4Nonzero, mixturePotential ν (‖(v : E4)‖ ^ 2)

/-- Ordered pair mixture energy `∑_{x ≠ y ∈ X} Φ_ν(|x - y|²)` of a finite configuration `X`. -/
def orderedMixtureEnergy (ν : Measure ℝ) (X : Finset E4) : ENNReal :=
  ∑ x ∈ X, ∑ y ∈ X.erase x, mixturePotential ν (‖x - y‖ ^ 2)

/-- Ordered mixture energy per site of a periodic set `(P, b, F)`. -/
def periodicMixtureEnergy (ν : Measure ℝ) (P : Set E4) (F : Finset E4) : ENNReal :=
  (F.card : ENNReal)⁻¹ *
    ∑ x ∈ F, ∑' y : {y : E4 // y ∈ P ∧ y ≠ x}, mixturePotential ν (‖(y : E4) - x‖ ^ 2)

/-- Local optimality energy comparison for a positive Gaussian mixture `ν` at common
neighborhood threshold `ε`. -/
def MixtureOptimalityBound (ν : Measure ℝ) (ε : ℝ) : Prop :=
  ∀ (T : ℕ → ℝ) (X : ℕ → Finset E4),
    (∀ j, 0 < T j) →
    Tendsto T atTop atTop →
    (∀ j, (X j).Nonempty) →
    (∀ j, (X j : Set E4) ⊆ Metric.ball (0 : E4) (T j)) →
    ((1 / 2 : ℝ) : EReal) ≤
      Filter.liminf
        (fun j => ((((X j).card : ℝ) / (volume (Metric.ball (0 : E4) (T j))).toReal : ℝ) : EReal))
        atTop →
    Tendsto
      (fun j => (((X j).filter (fun x => ¬ IsRegular ε (X j) x)).card : ℝ) / ((X j).card : ℝ))
      atTop (nhds 0) →
    mixtureEnergyD4 ν ≤
      Filter.liminf
        (fun j => ((X j).card : ENNReal)⁻¹ * orderedMixtureEnergy ν (X j))
        atTop

/-- Periodic equality for a positive Gaussian mixture `ν` at threshold `ε`. -/
def MixturePeriodicEquality (ν : Measure ℝ) (ε : ℝ) : Prop :=
  ∀ (P : Set E4) (b : Fin 4 → E4) (F : Finset E4),
    IsPeriodicWith P b F →
    periodicDensity b F = 1 / 2 →
    (∀ x ∈ P, IsRegularSet ε P x) →
    periodicMixtureEnergy ν P F = mixtureEnergyD4 ν →
    ∃ Φ : E4 ≃ᵢ E4, P = Φ '' D4

end D4GaussianOptimality
