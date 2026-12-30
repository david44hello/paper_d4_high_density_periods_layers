-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ChartData
public import FourierGaps.Compatible
public import FourierGaps.FailureCost
public import FourierGaps.DeltaShift
public import FourierGaps.Relabel

/-!
# Sampling the actual displacement field
Version 1.00. Sample motif occurrences and all lattice symmetries with equal weights.
The normalization includes the bad mass, so that failures of the local charts are allowed.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical InnerProductSpace

noncomputable instance latticeAutFintype : Fintype latticeAut := Fintype.ofFinite _

variable {X : Config} {θ : ℝ}

abbrev Sample (P : Presentation X) := Fin P.size × latticeAut

def expectation (P : Presentation X) (f : Sample P → ℝ) :=
  (Fintype.card (Sample P) : ℝ)⁻¹ * ∑ p, f p

namespace Atlas
variable (A : Atlas X θ) (P : Presentation X)

def obs (p : Sample P) (v : L) : E4 := A.delta (P.label (p.1,0)) p.2 v

def changeSq (v : L) : ℝ :=
  expectation P fun p => ‖v.val + A.obs P p v‖ ^ 2 - ‖v.val‖ ^ 2

def amplitude (P : Presentation X) (θ : ℝ) :=
  (Real.sqrt ((Fintype.card (Sample P) : ℝ) * (P.strain θ + P.badMass θ)))⁻¹

def field : Field4 L (EuclideanSpace ℝ (Sample P)) :=
  fun v i => WithLp.toLp 2 fun p => amplitude P θ * A.obs P p v i

def data : ChartData where
  H := EuclideanSpace ℝ (Sample P)
  normed := inferInstance
  ip := inferInstance
  V := A.field P
  z x := A.changeSq P (latticePoint x)
  root := A.changeSq P (plusEnd 1)

@[simp] theorem field_zero : A.field P 0 = 0 := by
  funext i
  ext p
  simp [field, obs, delta_zero]

theorem changeSq_zero : A.changeSq P 0 = 0 := by
  simp [changeSq, expectation, obs, delta_zero]

theorem data_zero : (A.data P).z 0 = 0 := by
  change A.changeSq P (latticePoint 0) = 0
  rw [show latticePoint 0 = 0 from latticePoint_coe (0 : L), changeSq_zero]

end Atlas

/-- For arguments outside the range of the estimates, any fixed value suffices. -/
def emptyData : ChartData where
  H := ℝ
  normed := inferInstance
  ip := inferInstance
  V := 0
  z := 0
  root := 0

def sampledCharts : ChartFamily := fun X P θ =>
  if h : ∃ A : Atlas X θ, A.Periodic P then h.choose.data P else emptyData

theorem sampledCharts_eq (P : Presentation X) (hd : X.HalfDensity)
    (hθ : 0 < θ) (hs : θ ≤ 1 / 1000000000) :
    ∃ A : Atlas X θ, A.Periodic P ∧ sampledCharts X P θ = A.data P := by
  have h := periodic_atlas P hd hθ hs
  exact ⟨h.choose, h.choose_spec, dite_eq_left h⟩

end FourierGaps
