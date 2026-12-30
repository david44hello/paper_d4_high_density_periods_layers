-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Plane
public import FourierGaps.CoherentAdd

/-!
# Coordinates of a reciprocal layer
Version 1.00. Attach the basis, covolume and label set to the same layer index.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

variable {X : Config} {u : ℝ} {D : Stack X u} {P : Progression D} {x y z w : E4}

namespace Progression

def based (P : Progression D) (n : ℤ) (x y z : E4) :=
  LayerFrame.Same (reciprocal D.v (D.b (P.e n))) ![x,y,z]

variable {n : ℤ}

theorem based.labels (h : P.based n x y z) :
    P.labels n = Set.range (shift ![x,y,z]) :=
  ((reciprocal_frame (D.normal _)).2.2.1).symm.trans h.2.symm

theorem based.volume (h : P.based n x y z) :
    covol ![x,y,z] = 1/(2*u) := by
  rw [h.1, (reciprocal_frame (D.normal _)).2.1,D.vol,one_div]

theorem based.normal (h : P.based n x y z) :
    NormalFrame D.v ![x,y,z] := by
  have hi := (reciprocal_frame (D.normal (P.e n))).1.2.1
  refine ⟨D.unit, LayerFrame.independent (h.1.symm ▸ LayerFrame.covol_pos hi), fun i => ?_⟩
  have ht : ![x,y,z] i ∈ P.labels n := h.labels.symm ▸ LayerFrame.mem _ i
  exact ht.1

theorem based.left (h : P.based n x y z) : x ∈ P.labels n := by
  rw [h.labels]
  exact LayerFrame.mem _ 0

theorem based.mid (h : P.based n x y z) : y ∈ P.labels n := by
  rw [h.labels]
  exact LayerFrame.mem _ 1

theorem based.right (h : P.based n x y z) : z ∈ P.labels n := by
  rw [h.labels]
  exact LayerFrame.mem _ 2

theorem based.coords (h : P.based n x y z) (hw : w ∈ P.labels n) :
    ∃ a b c : ℤ, w = (a:ℝ) • x + (b:ℝ) • y + (c:ℝ) • z := by
  rw [h.labels] at hw
  obtain ⟨m,rfl⟩ := hw
  exact ⟨m 0,m 1,m 2, by rw [shift, Fin.sum_univ_three]; rfl⟩

theorem based.shear (h : P.based n x y z) (a b : ℤ) :
    P.based n x y (z + (a:ℝ) • y + (b:ℝ) • x) := by
  have h1 := LayerFrame.shear_same ![x,y,z] (i := 2) (j := 1) (by decide) a
  have h2 := LayerFrame.shear_same ![x,y,z+(a:ℝ) • y] (i := 2) (j := 0) (by decide) b
  have he : LayerFrame.shear ![x,y,z] 2 1 a = ![x,y,z+(a:ℝ) • y] := by
    funext i
    fin_cases i <;> rfl
  have he' : LayerFrame.shear ![x,y,z+(a:ℝ) • y] 2 0 b =
      ![x,y,z+(a:ℝ) • y + (b:ℝ) • x] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at h1
  rw [he'] at h2
  exact LayerFrame.Same.trans h (h1.trans h2)

theorem based.neg (h : P.based n x y z) : P.based n x y (-z) := by
  apply LayerFrame.Same.trans h
  constructor
  · unfold covol
    apply congrArg Real.sqrt
    simp [Matrix.det_fin_three, inner_neg_left, inner_neg_right]
  · apply Set.Subset.antisymm
    · rintro _ ⟨m, rfl⟩
      exact ⟨![m 0,m 1,-m 2], by simp [shift,Fin.sum_univ_three]⟩
    · rintro _ ⟨m, rfl⟩
      exact ⟨![m 0,m 1,-m 2], by simp [shift,Fin.sum_univ_three]⟩

theorem label_sub (hy : y ∈ P.labels n) (hz : z ∈ P.labels n) :
    y-z ∈ P.labels n := by
  rw [sub_eq_add_neg]
  exact spectrum3_add (b := D.b (P.e n)) (v := D.v) hy (spectrum3_neg hz)

theorem label_add (hy : y ∈ P.labels n) (hz : z ∈ P.labels n) :
    y+z ∈ P.labels n :=
  spectrum3_add (b := D.b (P.e n)) (v := D.v) hy hz

theorem label_neg (hy : y ∈ P.labels n) : -y ∈ P.labels n :=
  spectrum3_neg (b := D.b (P.e n)) (v := D.v) hy

theorem label_mul (hy : y ∈ P.labels n) (k : ℤ) : (k:ℝ) • y ∈ P.labels n :=
  spectrum3_zsmul (b := D.b (P.e n)) (v := D.v) hy k

end Progression

theorem InitialLabel.norm (h : InitialLabel P x) : 0 < ‖x‖ := norm_pos_iff.mpr h.nonzero

theorem InitialLabel.horiz (h : InitialLabel P x) : ⟪D.v,x⟫_ℝ = 0 := (h.coherent.1 0).1

theorem InitialLabel.lt (h : InitialLabel P x) : ‖x‖ ^ 2 < 1-u^2/16 := by
  linarith only [h.short,sq_nonneg u]

end FourierGaps
