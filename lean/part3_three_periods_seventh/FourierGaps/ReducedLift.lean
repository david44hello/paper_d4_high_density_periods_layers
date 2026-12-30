-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LayerIndex
public import FourierGaps.PlaneMinimum
public import FourierGaps.SecondColumn
public import FourierGaps.PlaneScalars

/-!
# Two adapted columns and a reduced third lift
Version 1.00. The sign of the oriented volume can be specified independently of the reductions.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

variable {X : Config} {u : ℝ} {D : Stack X u} {P : Progression D} {x y z w : E4}

open Progression

structure Partner (P : Progression D) (n : ℤ) (x y z : E4) : Prop where
  basis : P.based n x y z
  reduced : ‖z‖^2 ≤ ‖shadow x z‖^2 + ‖x‖^2 / 4
  angle : |2 * ⟪shadow x y,shadow x z⟫_ℝ| ≤ ‖shadow x y‖^2

variable {n : ℤ}

theorem Partner.neg (r : Partner P n x y z) : Partner P n x y (-z) := by
  refine ⟨r.basis.neg,?_,?_⟩
  · rw [norm_neg,shadow_neg,norm_neg]
    exact r.reduced
  · rw [shadow_neg,inner_neg_right,mul_neg,abs_neg]
    exact r.angle

theorem Partner.oriented (r : Partner P n x y z) {t : ℝ} (ht : |t| = 1/(2*u)) :
    ∃ w, Partner P n x y w ∧ orient D.v x y w = t := by
  rcases abs_eq_abs.mp (r.basis.area.trans ht.symm) with he|he
  · exact ⟨z,r,he⟩
  · exact ⟨-z,r.neg,by rw [orient_neg,he,neg_neg]⟩

theorem InitialLabel.partner (h : InitialLabel P x) (hy : y ∈ P.labels n) (hn : shadow x y ≠ 0)
    (hm : ∀ p ∈ P.labels n, shadow x p ≠ 0 → ‖shadow x y‖ < 2 * ‖shadow x p‖) :
    ∃ z, Partner P n x y z := by
  obtain ⟨p,q,hb⟩ := h.basis n
  rw [hb.labels] at hy hm
  obtain ⟨z,hs⟩ := second_column hy hn hm
  have hr : P.based n x y z := LayerFrame.Same.trans hb hs
  obtain ⟨a,ha,_⟩ := reduce_along hn (shadow x z)
  obtain ⟨b,_,hb'⟩ := reduce_along h.nonzero (z+(a:ℝ) • y)
  refine ⟨_, hr.shear a b,?_,?_⟩
  · rw [shadow_add x _ ((b:ℝ) • x),shadow_smul,shadow_self,smul_zero,add_zero]
    exact hb'
  · rw [shadow_add,shadow_smul,shadow_self,smul_zero,add_zero,shadow_add,shadow_smul]
    exact ha

theorem LeastShadow.partner (s : LeastShadow P x n y) (h : InitialLabel P x) :
    ∃ z, Partner P n x y z := by
  apply h.partner s.mem s.nz
  intro p hp hn
  linarith only [s.least _ hp hn,norm_pos_iff.mpr hn]

theorem Partner.nz (r : Partner P n x y z) :
    shadow x z ≠ 0 := by
  intro he
  have hg := r.basis.gram
  rw [he,norm_zero,inner_zero_right] at hg
  have hp := pow_pos (LayerFrame.covol_pos r.basis.normal.2.1) 2
  rw [r.basis.volume,hg] at hp
  norm_num at hp

theorem LeastShadow.bound (s : LeastShadow P x n y) (h : InitialLabel P x) (hu : 0 < u) :
    ‖shadow x y‖^2 ≤ cap u ‖x‖ := by
  obtain ⟨z,r⟩ := s.partner h
  exact cap_of_reduced hu h.norm (norm_pos_iff.mpr s.nz)
    (s.least z r.basis.right r.nz) r.basis.gram r.angle

theorem LeastShadow.short (s : LeastShadow P x n y) (h : InitialLabel P x)
    (hu : 1 ≤ u) (hu' : u < 2) :
    ‖y‖^2 < 1-u^2/16 := by
  have hu0 := zero_lt_one.trans_le hu
  linarith only [s.reduced,s.bound h hu0,(cap_strict hu hu' h.norm h.lower h.short).1]

end FourierGaps
