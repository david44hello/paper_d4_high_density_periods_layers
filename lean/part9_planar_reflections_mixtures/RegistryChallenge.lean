-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
noncomputable section

-- Version 1.10. Definitions used in the four-dimensional rigidity and energy statements.
/-! ## The reference lattice and locally finite configurations -/
namespace D4GaussianOptimality
open Real

abbrev E4 := EuclideanSpace ℝ (Fin 4)
def intVec (z : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => (z i : ℝ))
def D4 : Set E4 :=
  {x | ∃ z : Fin 4 → ℤ, (∀ i, x i = (z i : ℝ)) ∧ Even (∑ i : Fin 4, z i)}
def D4Nonzero : Set E4 := {v | v ∈ D4 ∧ v ≠ 0}

def energyD4 (a : ℝ) : ℝ :=
  ∑' v : D4Nonzero, Real.exp (-a * ‖(v : E4)‖ ^ 2)
def latticeShift (b : Fin 4 → E4) (n : Fin 4 → ℤ) : E4 :=
  ∑ i : Fin 4, (n i : ℝ) • b i
end D4GaussianOptimality

namespace FourierGaps
open D4GaussianOptimality Real Filter MeasureTheory FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap Topology ENNReal Classical

structure Config where
  Site : Type
  pos : Site → E4
  finite : ∀ r : ℝ, {i | ‖pos i‖ < r}.Finite

def checkerboard : Config where
  Site := D4
  pos v := v
  finite r := by
    obtain ⟨N,hN⟩ := exists_nat_gt r
    let B : Finset (Fin 4 → ℤ) :=
      Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(N : ℤ)) (N : ℤ)
    refine ((B.finite_toSet.image intVec).preimage (f := (Subtype.val : D4 → E4))
      Subtype.val_injective.injOn).subset ?_
    intro v hv
    obtain ⟨z,hz,_⟩ := v.property
    refine ⟨z,?_,by ext i; exact (hz i).symm⟩
    change z ∈ B
    refine Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr ?_)
    have hi : |(z i : ℝ)| ≤ (N:ℝ) := by
      rw [← hz i,← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (v:E4) i).trans (lt_trans hv hN).le
    constructor
    · apply (Int.cast_le (R := ℝ)).mp
      rw [Int.cast_neg,Int.cast_natCast]
      exact (abs_le.mp hi).1
    · apply (Int.cast_le (R := ℝ)).mp
      rw [Int.cast_natCast]
      exact (abs_le.mp hi).2

namespace Config
def window (X : Config) (r : ℝ) : Finset X.Site := (X.finite r).toFinset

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

def HalfDensity (X : Config) : Prop :=
  Tendsto (fun r : ℝ => ((X.window r).card : ℝ) / volume.real (Metric.ball (0 : E4) r))
    atTop (𝓝 (1 / 2))

def finiteEnergy (X : Config) (a r : ℝ) : ℝ :=
  ((X.window r).card : ℝ)⁻¹ *
    ∑ i ∈ X.window r, ∑ j ∈ (X.window r).erase i,
      Real.exp (-a * ‖X.pos j - X.pos i‖ ^ 2)
def energy (X : Config) (a : ℝ) : ℝ≥0∞ :=
  liminf (fun r : ℝ => ENNReal.ofReal (X.finiteEnergy a r)) atTop

def Rigid (X : Config) : Prop :=
  ∃ (g : E4 ≃ᵢ E4) (e : X.Site ≃ D4), ∀ i, X.pos i = g (e i : E4)
def Periodic (X : Config) : Prop :=
  ∃ (b : Fin 4 → E4) (m : ℕ) (p : Fin m → E4) (e : Fin m × (Fin 4 → ℤ) ≃ X.Site),
    LinearIndependent ℝ b ∧ ∀ j n, X.pos (e (j, n)) = p j + latticeShift b n

def Displaced (X Y : Config) (ε : ℝ) : Prop :=
  ∃ e : X.Site ≃ Y.Site, ∀ i, dist (X.pos i) (Y.pos (e i)) ≤ ε
def TranslationBounded (X : Config) : Prop :=
  ∃ N : ℕ, ∀ t : E4, ((X.translate t).window 1).card ≤ N

def Vague (X : ℕ → Config) (Y : Config) : Prop :=
  ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => ∑' i : (X n).Site, f ((X n).pos i)) atTop
      (𝓝 (∑' i : Y.Site, f (Y.pos i)))

def UnitGap (X : Config) : Prop :=
  ∀ f : 𝓢(E4, ℂ), HasCompactSupport f → tsupport f ⊆ Metric.ball (0 : E4) 1 →
    HasSum (fun i : X.Site => (𝓕 f) (X.pos i)) ((1 / 2 : ℂ) * f 0)
end Config

def reference (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (energyD4 a)
def Comparison (X : Config) (a : ℝ) : Prop :=
  checkerboard.energy a = reference a ∧ reference a ≤ X.energy a ∧
    (X.Periodic → X.energy a = reference a → X.Rigid)

def GapLimits (C : ℕ → Set Config) : Prop :=
  ∀ (n : ℕ → ℕ) (X : ℕ → Config) (t : ℕ → E4) (Y : Config),
    Tendsto n atTop atTop → (∀ j, X j ∈ C (n j)) →
    Config.Vague (fun j => (X j).translate (t j)) Y →
    Y.TranslationBounded → Y.UnitGap → Y.Rigid

def GapReduction : Prop :=
  ∀ C : ℕ → Set Config, (∀ n, ∀ X ∈ C n, X.HalfDensity) → GapLimits C →
    ∃ (n₀ : ℕ) (a₀ : ℝ), 0 < a₀ ∧ ∀ n ≥ n₀, ∀ X ∈ C n,
      ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a
end FourierGaps

/-! ## Planar layers, shape conditions and Gaussian comparison -/
namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical

abbrev E2 := EuclideanSpace ℝ (Fin 2)
def embed4 (x y : E2) : E4 :=
  WithLp.toLp 2 ![x 0, x 1, y 0, y 1]
abbrev Frame2 := Fin 2 → E2

def shift2 (b : Frame2) (n : Fin 2 → ℤ) : E2 :=
  (n 0 : ℝ) • b 0 + (n 1 : ℝ) • b 1
def det2 (b : Frame2) : ℝ :=
  b 0 0 * b 1 1 - b 0 1 * b 1 0
def area2 (b : Frame2) : ℝ := |det2 b|

def Lattice2 (b : Frame2) : Set E2 := Set.range (shift2 b)
def DualLattice2 (b : Frame2) : Set E2 :=
  {a : E2 | ∀ n : Fin 2 → ℤ, ∃ k : ℤ, ⟪a, shift2 b n⟫_ℝ = (k : ℝ)}

structure PlanarLayerDecomp (X : Config) where
  orient : E4 ≃ₗᵢ[ℝ] E4
  Layer : Type
  transverse : Layer → E2
  offset : Layer → E2
  basis : Layer → Frame2
  indep : ∀ l, LinearIndependent ℝ (basis l)
  label : Layer × (Fin 2 → ℤ) ≃ X.Site
  sites : ∀ l n, X.pos (label (l, n)) =
    orient (embed4 (offset l + shift2 (basis l) n) (transverse l))

def Congruent (b c : Frame2) : Prop :=
  ∃ R : E2 ≃ₗᵢ[ℝ] E2, Lattice2 c = R '' Lattice2 b
def Label (b : Frame2) (a : E2) : Prop := a ∈ DualLattice2 b ∧ a ≠ 0
def HasSq (b : Frame2) (x : ℝ) : Prop := ∃ a, Label b a ∧ ‖a‖ ^ 2 = x

def Criterion (b : Frame2) : Prop :=
  √3 < area2 b → ∃ x, HasSq b x ∧
    x ≤ 1 / 2 + (1 - area2 b / 2) / 1.5 ∧ x ≤ 1 / √3

def Rectangular (b : Frame2) : Prop :=
  ∃ c : Frame2, LinearIndependent ℝ c ∧ Lattice2 c = Lattice2 b ∧ ⟪c 0, c 1⟫_ℝ = 0
def LargeRect (b : Frame2) : Prop := √3 < area2 b → Rectangular b

section
variable {X : Config}
def Areas (D : PlanarLayerDecomp X) (A : ℝ) : Prop := ∀ l, area2 (D.basis l) ≤ A
def OneClass (D : PlanarLayerDecomp X) : Prop :=
  ∀ l m, Congruent (D.basis l) (D.basis m)

def Exclusive (D : PlanarLayerDecomp X) (l : D.Layer) : Prop :=
  ∀ i, Congruent (D.basis l) (D.basis i) →
    ∀ a, Label (D.basis i) a → ‖a‖ < 1 →
      ∀ j, a ∈ DualLattice2 (D.basis j) → Congruent (D.basis l) (D.basis j)

def Short (D : PlanarLayerDecomp X) : Prop :=
  ∃ i x, HasSq (D.basis i) x ∧ x ≤ 1 / 2
def IsolatedType (D : PlanarLayerDecomp X) (i : D.Layer) : Prop :=
  ∀ a, Label (D.basis i) a → ‖a‖ < 1 →
    ∀ j, a ∈ DualLattice2 (D.basis j) → Lattice2 (D.basis j) = Lattice2 (D.basis i)
end

structure Original (X : Config) (ε : ℝ) where
  layers : PlanarLayerDecomp X
  base : layers.Layer → Frame2
  indep : ∀ i, LinearIndependent ℝ (base i)
  change : ∀ i, ∃ T : E2 →L[ℝ] E2, ‖T - ContinuousLinearMap.id ℝ E2‖ ≤ ε ∧
    Lattice2 (layers.basis i) = T '' Lattice2 (base i)

def Common (σ ε : ℝ) (X : Config) : Prop :=
  ∃ P : Original X ε, Areas P.layers (2 + σ) ∧
    ∀ i j, Congruent (P.base i) (P.base j)

def Mixture (Q : Frame2 → Prop) (ε : ℝ) (X : Config) : Prop :=
  ∃ P : Original X ε, ∀ i, area2 (P.base i) ≤ 2 ∧ Q (P.base i)

def Uniform (F : ℝ → Config → Prop) : Prop :=
  ∃ ε a₀ : ℝ, 0 < ε ∧ 0 < a₀ ∧
    ∀ X Y : Config, X.HalfDensity → F ε X → X.Displaced Y ε →
    ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison Y a

/-! ## Rigidity and compactness properties -/
def Exact (X : Config) : Prop := X.TranslationBounded ∧ X.UnitGap
def SmallAreas : Prop :=
  ∀ {X : Config}, Exact X → ∀ D : PlanarLayerDecomp X, Areas D (√3) → X.Rigid
def ShortRigidity : Prop :=
  ∀ {X : Config}, Exact X → ∀ D : PlanarLayerDecomp X, Areas D 2 → Short D → X.Rigid

def TranslationRigidity : Prop :=
  ∀ {X Y : Config}, Exact X → ∀ t : ℕ → E4,
    Config.Vague (fun n => X.translate (t n)) Y → Y.Rigid → X.Rigid

def TypeRigidity : Prop :=
  ∀ {X : Config}, Exact X → ∀ D : PlanarLayerDecomp X, Areas D 2 →
    ∀ i, √3 ≤ area2 (D.basis i) → IsolatedType D i → X.Rigid

open MeasureTheory
/-! ## Reduced bases and horizontal Fourier tests -/
structure ReducedBasis2 (L : Set E2) where
  v : E2
  w : E2
  indep : LinearIndependent ℝ ![v, w]
  gen : Lattice2 ![v, w] = L
  v_pos : 0 < ‖v‖
  le_vw : ‖v‖ ^ 2 ≤ ‖w‖ ^ 2
  inner_nonneg : 0 ≤ ⟪v, w⟫_ℝ
  inner_le_half : ⟪v, w⟫_ℝ ≤ ‖v‖ ^ 2 / 2

namespace Marks
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def phase (t : ℝ) : ℂ := Complex.exp (t * Complex.I)
def chi (x v : Plane) : ℂ := phase (2 * π * ⟪v, x⟫_ℝ)
end Marks

open FourierTransform
open scoped SchwartzMap Matrix ComplexConjugate
abbrev Carries {X : Config} (D : PlanarLayerDecomp X) (a : E2) :=
  {j : D.Layer // a ∈ DualLattice2 (D.basis j)}
def Test (d : ℝ) (φ : 𝓢(E2, ℂ)) : Prop :=
  HasCompactSupport φ ∧ tsupport φ ⊆ Metric.ball (0 : E2) (√(max 0 (1-d)))

def Horizontal : Prop :=
  ∀ {X : Config}, Exact X → ∀ D : PlanarLayerDecomp X, Areas D 2 →
    ∀ φ : 𝓢(E2, ℂ), Summable (fun i => (𝓕 φ) (D.transverse i)) ∧
    ∀ a : E2, a ≠ 0 → ‖a‖ < 1 → Test (‖a‖ ^ 2) φ →
      HasSum (fun j : Carries D a =>
        ((area2 (D.basis j.val) / 2 : ℝ) : ℂ)⁻¹ *
          ((𝓕 φ) (D.transverse j.val) * Marks.chi (D.offset j.val) a)) 0

namespace Integer
def gainL (s r : ℝ) : ℝ :=
  if s ≤ 0 ∨ r < 1 / 2 then 0
  else if 1 / 2 + s ≤ r then π * s ^ 2
  else
    let a := r ^ 2 + 1 / 4 - s ^ 2
    let b := r ^ 2 + s ^ 2 - 1 / 4
    let c := √(r ^ 2 - a ^ 2)
    π * (2 * c - arctan (c / a)) / (4 * arctan (c / b))

end Integer

/-! ## Two equal longer lengths -/
namespace LongPair
variable {X : Config} {L : Set E2} {P : Type}

structure Size (R : ReducedBasis2 L) (x y : ℝ) : Prop where
  first : ‖R.v‖ ^ 2 = x
  second : ‖R.w‖ ^ 2 = y
  third : ‖R.w - R.v‖ ^ 2 = y
def Shape (L : Set E2) (x y : ℝ) : Prop := ∃ R : ReducedBasis2 L, Size R x y

structure Cycle (y : ℝ) where
  extra : ℕ
  vertex : Fin (extra + 3) → Set E2
  distinct : Function.Injective vertex
  link : ∀ j, ∃ a : E2, ‖a‖ ^ 2 = y ∧ a ∈ vertex j ∧ a ∈ vertex (j + 1)

def weight (D : PlanarLayerDecomp X) (e : P ↪ D.Layer) (j : P) : ℝ :=
  (area2 (D.basis (e j)) / 2)⁻¹

structure Selected (D : PlanarLayerDecomp X) (e : P ↪ D.Layer) (u : ℝ) : Prop where
  occurs : Nonempty P
  constant : ∀ j, area2 (D.basis (e j)) / 2 = u
  mass : ∀ s : Finset P, (∑ j ∈ s, weight D e j) = (s.card : ℝ) / u
  trace : ∀ s : Finset P, s.Nonempty → (s.card : ℝ) / ∑ j ∈ s, weight D e j = u

def radius (d : ℝ) := √(max 0 (1 - d))
abbrev dual (D : PlanarLayerDecomp X) (e : P ↪ D.Layer) (j : P) :=
  DualLattice2 (D.basis (e j))
def Full (D : PlanarLayerDecomp X) (e : P ↪ D.Layer) (a : E2) : Prop :=
  ∀ j, a ∈ dual D e j → ∀ k, a ∈ DualLattice2 (D.basis k) → k ∈ Set.range e

def LabelGap (D : PlanarLayerDecomp X) (e : P ↪ D.Layer) (a : E2) : Prop :=
  ∀ φ : 𝓢(E2, ℂ), Test (‖a‖ ^ 2) φ →
    HasSum (fun j : {j : P // a ∈ dual D e j} =>
      (𝓕 φ) (D.transverse (e j.val)) * Marks.chi (D.offset (e j.val)) a) 0

def PairGap (D : PlanarLayerDecomp X) (e : P ↪ D.Layer) (a b : E2) : Prop :=
  ∀ φ : 𝓢(E2, ℂ), Test (‖a - b‖ ^ 2) φ →
    HasSum (fun j : {j : P // a ∈ dual D e j ∧ b ∈ dual D e j} =>
      (𝓕 φ) (D.transverse (e j.val)) * (Marks.chi (D.offset (e j.val)) a *
        conj (Marks.chi (D.offset (e j.val)) b))) 0

def gain (s r : ℝ) : ℝ :=
  if s ≤ 0 ∨ r < 1 / 2 then 0
  else if 1 / 2 + s ≤ r then π * s ^ 2
  else
    let a := r ^ 2 + 1 / 4 - s ^ 2
    let b := r ^ 2 + s ^ 2 - 1 / 4
    let c := √(r ^ 2 - a ^ 2)
    max 0 (π * (2 * c - arctan (c / a)) / (4 * arctan (c / b)))

structure CycleTests (u x y : ℝ) : Prop where
  single : π / 4 + gain (1 / 2) (radius x) ≤ u
  double : ∀ s : ℝ, 0 < s → 2 * s ≤ radius y →
    π / 4 + gain s (radius x) + (1 - 2 * (1 - x / y) ^ 2) * gain s (radius y) ≤ u

structure ZV : Prop where
  slots : ∀ {X : Config}, Exact X → ∀ D : PlanarLayerDecomp X, Areas D 2 →
    ∀ {P : Type} (e : P ↪ D.Layer) {u x y : ℝ}, Selected D e u → Infinite P →
    1 / 2 < x → x < y → y ≤ 19 / 24 →
    ∀ C : Cycle y, Set.range (dual D e) = Set.range C.vertex →
    (∀ j, Shape (dual D e j) x y) →
    (∀ a : E2, ‖a‖ ^ 2 = x ∨ ‖a‖ ^ 2 = y → Full D e a ∧ LabelGap D e a) →
    (∀ a b : E2, ‖a‖ ^ 2 = y → ‖b‖ ^ 2 = y → ‖a - b‖ ^ 2 = x → PairGap D e a b) →
    CycleTests u x y
end LongPair

end Layers

/-! ## Selected class hypotheses -/
namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical

structure SelectedInputs : Prop where
  short : ShortRigidity
  isolated : TypeRigidity
  slots : LongPair.ZV

theorem theorem_one (H : SelectedInputs) (J : SmallAreas) {X : Config}
    (hx : Exact X) (D : PlanarLayerDecomp X) (ha : Areas D 2) (h : OneClass D) :
    X.Rigid := by sorry

theorem theorem_two (H : SelectedInputs) (J : SmallAreas)
    (G : GapReduction) :
    ∃ ε σ a₀ : ℝ, 0 < ε ∧ 0 < σ ∧ 0 < a₀ ∧
      ∀ X Y : Config, X.HalfDensity → Common σ ε X → X.Displaced Y ε →
      ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison Y a := by sorry

theorem theorem_three (G : GapReduction) (J : SmallAreas)
    (Z : ShortRigidity) (H : TranslationRigidity) :
    Uniform (Mixture LargeRect) ∧ Uniform (Mixture Criterion) := by sorry

theorem proposition_four (H : SelectedInputs) {X : Config}
    (hx : Exact X) (D : PlanarLayerDecomp X) (ha : Areas D 2)
    (i : D.Layer) (hi : √3 ≤ area2 (D.basis i)) (he : Exclusive D i) : X.Rigid := by sorry

end Layers
