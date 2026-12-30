-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.StrainCompact
public import FourierGaps.StrainLimit
public import FourierGaps.FiniteDefect

/-!
# Finite estimates needed from the charts
Version 1.10. The enlarged error includes failures of the accumulated strain test.
The estimates are meaningful at zero strain too, without division by zero.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter
open scoped Topology InnerProductSpace Classical

/-- A normalized field of observations and the unnormalized, truncated changes
of the squared distances. -/
structure ChartData where
  H : Type
  normed : NormedAddCommGroup H
  ip : InnerProductSpace ℝ H
  V : Field4 L H
  z : E4 → ℝ
  root : ℝ

attribute [instance] ChartData.normed ChartData.ip

def drift {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Field4 L H) (a b : Measurement) (x y t : L) : ℝ :=
  ⟪a.read (movedField V (x + t)), b.read (movedField V (y + t))⟫_ℝ -
    ⟪a.read (movedField V x), b.read (movedField V y)⟫_ℝ

abbrev DriftBound := Measurement → Measurement → L → L → L → ℝ

/-- The field observations entering the compactness argument. -/
structure ChartData.Moments (D : ChartData) (S b θ C : ℝ) (k : ℕ) (K : DriftBound) : Prop where
  centered : D.V 0 = 0
  growth : FieldBound D.V C k
  symmetry : TraceSymmetry D.V
  strain : S * |4 * longRoots D.V - 1| ≤ C * (θ * S + b)
  covariance : ∀ a d x y t, S * |drift D.V a d x y t| ≤ K a d x y t * (θ * S + b)

/-- The row after first- and second-order expansion, before eliminating
the linear term by the volume estimate and reflection. -/
def ChartData.taylor (D : ChartData) (S T : ℝ) (v : L) :=
  slopeCoeff T v * D.z v.val + S * (longCoeff T v * longSq D.V v)

/-- Equations (7), the approximate parallelogram identity and (9).
The norm bounds have polynomial losses independent of the period. -/
structure ChartData.Rows (D : ChartData) (S b θ C : ℝ) (k : ℕ) (T E : ℝ) : Prop where
  zero : D.z 0 = 0
  roots : ∀ r ∈ D4Roots, D.z r = D.root
  symmetry : D4SignedInvariant D.z
  volume : 24 * D.root ≤ S * observeD plusEnd minusEnd D.V + C * (θ * S + b)
  parallelogram : ∀ (R : ℝ), 0 ≤ R → ∀ w u : E4, w ∈ D4 → u ∈ D4 →
    ‖w‖ ≤ R → ‖u‖ ≤ R →
    |D.z (w + u) + D.z (w - u) - 2 * D.z w - 2 * D.z u +
      S * doubleSq D.V (latticePoint w) (latticePoint u)| ≤ C * (1 + R) ^ k * (θ * S + b)
  expansion : (∑' v, D.taylor S T v) - C * (θ * S + b) ≤ E

/-- The witnesses can be chosen separately for each periodic configuration
and tolerance. Both estimates refer to the same displacement field. -/
def ChartFamily := ∀ (X : Config), Presentation X → ℝ → ChartData

def MomentConstruction (F : ChartFamily) : Prop :=
  ∃ (C η : ℝ) (k : ℕ) (K : DriftBound), 0 < C ∧ 0 < η ∧
    ∀ θ, 0 < θ → θ ≤ η → ∀ (X : Config) (P : Presentation X), X.HalfDensity →
      (F X P θ).Moments (P.strain θ) (P.badMass θ) θ C k K

def RowComparison (F : ChartFamily) : Prop :=
  ∃ (C η T₁ : ℝ) (k : ℕ), 0 < C ∧ 0 < η ∧ T₀ ≤ T₁ ∧
    ∀ θ, 0 < θ → θ ≤ η → ∀ T ≥ T₁, ∀ (X : Config) (P : Presentation X), X.HalfDensity →
      (F X P θ).Rows (P.strain θ) (P.badMass θ) θ C k T (P.signedExcess T)

end FourierGaps
