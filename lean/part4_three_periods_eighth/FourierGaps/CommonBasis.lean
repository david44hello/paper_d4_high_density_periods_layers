-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.PlaneTransfer

/-!
# A common basis for the varying layers
Version 1.00. Lift with the same orientation everywhere. Pairwise intersection suffices
because the kernel of the oriented determinant on each layer is the common plane.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

variable {X : Config} {u : ℝ} {D : Stack X u} {P : Progression D} {x y z w : E4}

open Progression
variable {n m j : ℤ}

theorem Progression.based.kernel (b : P.based j x y z) (hw : w ∈ P.labels j)
    (he : orient D.v x y w = 0) (hx : x ∈ P.labels m) (hy : y ∈ P.labels m) :
    w ∈ P.labels m := by
  obtain ⟨a,k,c,hh⟩ := b.coords hw
  rw [hh,orient_lin,orient_self,mul_zero,zero_add] at he
  have hp := LayerFrame.covol_pos b.normal.2.1
  rw [← orient_abs b.normal] at hp
  have hc := (mul_eq_zero.mp he).resolve_right (abs_pos.mp hp)
  rw [hh,hc,zero_smul,add_zero]
  exact label_add (label_mul hx a) (label_mul hy k)

theorem NearShadow.third (s : NearShadow P x n y) (h : InitialLabel P x)
    (hu : 1 ≤ u) (hu' : u < 2) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hy : P.common y) (m : ℤ) :
    ∃ z, P.based m x y z ∧ orient D.v x y z = 1/(2*u) ∧
      z ≠ 0 ∧ ‖z‖^2 < 1-u^2/16 := by
  have hu0 := zero_lt_one.trans_le hu
  have hr := s.toLeastShadow.short h hu hu'
  have hl := P.second_area hu0 ht hg h.coherent (P.short_coherent hu0 ht hg hy hr)
    (shadow_indep h.nonzero s.nz)
  rw [← shadow_gram] at hl
  obtain ⟨_,r⟩ := s.basis h (hy m)
  obtain ⟨z,b,he⟩ := r.oriented (abs_of_pos (show 0 < 1/(2*u) by positivity))
  have hs := (pow_le_pow_left₀ (norm_nonneg _) (shadow_le x y) 2).trans_lt hr
  exact ⟨z,b.basis,he,shadow_ne_label b.nz,b.reduced.trans_lt
    (final_strict hu hu' h.norm (norm_pos_iff.mpr s.nz) h.lt hs hl b.basis.gram b.angle)⟩

theorem common_generators : CommonGenerators := by
  intro X u D P hu hu' ht hg x h
  obtain ⟨n,y,hr,ha⟩ := h.near
  have s : NearShadow P x n y := ⟨hr,ha⟩
  have hy := s.common h hu hu' ht hg
  choose a ba ea na sa using s.third h hu hu' ht hg hy
  have hb (m : ℤ) : P.based m x y (a 0) := by
    obtain ⟨j,hj,hj'⟩ := P.short_intersection (zero_lt_one.trans_le hu) ht hg
      ⟨0,(ba 0).right⟩ ⟨m,(ba m).right⟩ (na 0) (na m) (sa 0) (sa m)
    have hm := (ba j).kernel (label_sub hj hj')
      (by rw [orient_sub,ea,ea,sub_self]) (h.coherent.1 m) (hy m)
    have hp := label_add hm (ba m).right
    rw [sub_add_cancel] at hp
    exact (ba m).replace hp ((ea 0).trans (ea m).symm)
  refine ⟨![x,y,a 0],fun m => (hb m).labels,fun i => ?_⟩
  fin_cases i
  · exact h.lt
  · exact hr.short h hu hu'
  · exact sa 0

/-- Proposition 3. The layer lattices can initially vary from one occurrence to the next. -/
theorem varying_classification : Proposition3 :=
  layers_from_generators common_generators

end FourierGaps
