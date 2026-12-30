-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Peak

/-!
# Local observations of a marked structure
Version 1.20. A test specifies an observation of the marks and its expected multiple of the central mark.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.Fields
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Topology

abbrev Test := 𝓢(Plane, ℂ)
abbrev Observation := Test × ℂ

/-- The unnormalized filtered field at an arbitrary position. -/
def value (X : Marked) (f : Test) (x : Plane) : ℂ :=
  ∑' i : X.Site, X.mark i * (𝓕 f) (X.pos i - x)

/-- The marked sum uses relative positions of all occurrences, including the central occurrence. -/
def error (X : Marked) (q : Observation) (i : X.Site) : ℂ :=
  value X q.1 (X.pos i) - q.2 * X.mark i

def window (X : Marked) (ε : ℝ) := (X.finite (1 / (8*ε))).toFinset

/-- Vanishing scaled squared error on the specified windows. Their radii
tend to infinity when the widths tend to zero through positive values. -/
def Vanishes (X : Marked) (ε : ℕ → ℝ) (q : Observation) : Prop :=
  Tendsto (fun n => (ε n)^2 * ∑ i ∈ window X (ε n), ‖error X q i‖^2) atTop (𝓝 0)

/-- Agreement at all occurrences. -/
def Matches (X : Marked) (q : Observation) : Prop :=
  ∀ i : X.Site, error X q i = 0

/-- A test multiplied by a translation phase. -/
def Modulates (f g : Test) (a : Plane) : Prop :=
  ∀ ξ : Plane, g ξ = f ξ * star (Window.wave a ξ)

end MarkedGaps.Fields
