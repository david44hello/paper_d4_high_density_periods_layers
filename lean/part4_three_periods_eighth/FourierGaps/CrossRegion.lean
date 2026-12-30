-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ConeMeasure
public import FourierGaps.ColumnSum

/-!
# Open cones in a deformed cross-polytope
Version 1.00. The midpoint of one fixed diagonal is the common apex.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical InnerProductSpace

abbrev Vertices := Fin 4 → Bool → E4

def apex (v : Vertices) := (1/2:ℝ) • (v 0 true + v 0 false)

def crossRegion (v : Vertices) : Set E4 :=
  ⋃ s : Fin 4 → Bool, coneRegion (apex v) (fun j => v j (s j))

def crossRef : Vertices := fun i b => (endPoint i b).val

def shiftedRef (u : L) (g : latticeAut) : Vertices :=
  fun i b => (u + g.val (endPoint i b)).val

def radiusCell (c : E4) (x : E4) : ℝ := ‖x - c‖ ^ 2

def Atlas.vertices {X : Config} {θ : ℝ} (A : Atlas X θ) (i : X.Site) (g : latticeAut) :
    Vertices :=
  fun k b => (endPoint k b).val + A.delta i g (endPoint k b)

def Atlas.physical {X : Config} {θ : ℝ} (A : Atlas X θ) (i : X.Site) (g : latticeAut) :
    Vertices :=
  fun k b => X.pos i + A.rotation i g (A.vertices i g k b)

end FourierGaps
