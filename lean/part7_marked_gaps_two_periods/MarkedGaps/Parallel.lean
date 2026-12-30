-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Contact
public import MarkedGaps.BallPassage

/-!
# Parallel Bravais planes and the one-ball criterion
Version 1.00. Specialize the classification on parallel planes to the common horizontal basis obtained from the periods.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps
open FourierGaps D4GaussianOptimality Real
open scoped InnerProductSpace

/-- A simple translate indexed by the reciprocal coordinates of the square
or triangular lattice. -/
def Filled (Y : Marked) : Prop :=
  ∃ t v w : Plane, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
    (⟪v,w⟫_ℝ = 0 ∨ ⟪v,w⟫_ℝ = -1/2) ∧
    ∃ e : ℤ × ℤ ≃ Y.Site, ∀ i j : ℤ,
      ⟪v,Y.pos (e (i,j))-t⟫_ℝ = i ∧ ⟪w,Y.pos (e (i,j))-t⟫_ℝ = j

theorem planes_of_filled {X Z : Config} {a b : E4} {ih iv : Plane →ₗᵢ[ℝ] E4}
    {p q v w : Plane} {Y : Marked} (h : PeriodPlane.Coordinates X a b ih iv p q v w)
    (hy : Filled Y) (off : Y.Site → Plane) (label : Y.Site × (ℤ × ℤ) ≃ Z.Site)
    (hs : ∀ i m n, Z.pos (label (i,m,n)) =
      ih (off i + (m:ℝ) • p + (n:ℝ) • q) + iv (Y.pos i)) :
    BravaisPlanes Z := by
  obtain ⟨t,r,s,hr,hs',hang,e,he⟩ := hy
  refine ⟨ih,iv,p,q,r,s,t,Y.pos ∘ e,off ∘ e,(e.prodCongr (Equiv.refl _)).trans label,
    h.toOrthogonalPlanes.orthogonal,h.toOrthogonalPlanes.jointly_onto,
    h.toReducedPair.direct_independent,?_,?_,he,fun i m n => hs (e i) m n⟩
  · rcases hang with ha|ha <;> norm_num [hr,hs',ha]
  · rcases hang with ha|ha <;> norm_num [hr,hs',ha]

end MarkedGaps
