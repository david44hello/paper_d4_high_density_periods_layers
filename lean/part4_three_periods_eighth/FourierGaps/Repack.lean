-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.PaddedRow

/-!
# The motif attached to a full window
Version 1.00. Each occurrence survives with its original label, even at coincident sites.
-/

@[expose] public section
noncomputable section
namespace FourierGaps.Row
open D4GaussianOptimality
open scoped Classical

variable (D : Row) (X : Config)

def label (i : ↥(X.window D.r)) : D.boxes :=
  D.box (X.pos i.val) (Config.mem_window.mp i.property)

def place (i : ↥(X.window D.r)) : E4 :=
  D.anchor (D.label X i) + D.loc (D.label X i).val (X.pos i.val)

theorem label_inside (i : ↥(X.window D.r)) :
    D.Inside (D.loc (D.label X i).val (X.pos i.val)) :=
  (D.inside_iff _ _).mpr rfl

structure Realizes {Y : Config} (P : Presentation Y) (e : ↥(X.window D.r) ≃ Fin P.size) : Prop where
  basis : P.basis = rectBasis D.L
  points : ∀ i, P.motif (e i) = D.place X i

theorem realize (hN : 0 < (X.window D.r).card)
    (hvol : (D.boxes.card : ℝ) * D.t ^ 4 = 2 * (X.window D.r).card) :
    ∃ (Y : Config) (P : Presentation Y) (e : ↥(X.window D.r) ≃ Fin P.size),
      Y.HalfDensity ∧ D.Realizes X P e := by
  let F := (X.window D.r).equivFin
  obtain ⟨Y, P, e, hb, hp, hy⟩ := rect_half_density D.L D.pos_L
    (fun i => D.place X (F.symm i)) hN (D.prod_L.trans hvol)
  exact ⟨Y, P, F.trans e, hy, hb, fun i => (hp (F i)).trans (by rw [F.symm_apply_apply])⟩

variable {D X} {Y : Config} {P : Presentation Y} {e : ↥(X.window D.r) ≃ Fin P.size}

theorem Realizes.bounds (h : D.Realizes X P e) :
    ∀ i k, 0 ≤ P.motif i k ∧ P.motif i k ≤ D.L k := by
  intro i k
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [h.points]
  exact D.point_bounds _ (D.label_inside X j) k

theorem Realizes.pairs (h : D.Realizes X P e) (i j : ↥(X.window D.r)) (m : Z) :
    D.g ≤ ‖P.motif (e i) - P.motif (e j) + latticeShift (rectBasis D.L) m‖ ∨
      (m = 0 ∧ P.motif (e i) - P.motif (e j) = D.d • (X.pos i.val - X.pos j.val)) := by
  rw [h.points, h.points]
  refine or_iff_not_imp_left.mpr fun hn => ?_
  obtain ⟨hij, hm⟩ := D.near (D.label_inside X i) (D.label_inside X j) (lt_of_not_ge hn)
  refine ⟨hm, ?_⟩
  rw [place, place, hij, loc, loc, smul_sub]
  abel

end FourierGaps.Row
