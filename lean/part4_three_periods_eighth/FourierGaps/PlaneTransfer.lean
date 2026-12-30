-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.PlanePair

/-!
# Transferring a primitive second generator
Version 1.00. Each application of the intersection test concerns only two labels.
No common occurrence of three distinct tests is needed.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

variable {X : Config} {u : ℝ} {D : Stack X u} {P : Progression D} {x y z w : E4}

open Progression
variable {n m j : ℤ}

theorem orient_shadow (v x y z : E4) :
    orient v x y (shadow x z) = orient v x y z := by
  rw [shadow,orient_sub,orient_smul,orient_x,mul_zero,sub_zero]

theorem Partner.multiple (r : Partner P m x z w) (h : InitialLabel P x)
    (hz : shadow x z ≠ 0) (hy : y ∈ P.labels j) (hw : w ∈ P.labels j)
    (he : orient D.v x z w = orient D.v x z y) :
    ∃ k : ℤ, shadow x y - shadow x w = (k:ℝ) • shadow x z := by
  have hd := orient_sq D.unit h.nonzero h.horiz r.basis.mid.1 (label_sub hy hw).1
  rw [orient_sub,he,sub_self,zero_pow (by decide : 2 ≠ 0)] at hd
  obtain ⟨t,ht⟩ := parallel_smul hz
    ((mul_eq_zero.mp hd.symm).resolve_left (pow_ne_zero 2 h.norm.ne'))
  have hs : orient D.v x w (y-w) = t * orient D.v x w z := by
    rw [← orient_shadow D.v x w (y-w),ht,orient_smul,orient_shadow]
  obtain ⟨k,hk⟩ := h.integral hw (label_sub hy hw)
  have ha : |orient D.v x w z| = 1/(2*u) := by rw [orient_swap,abs_neg,r.basis.area]
  have hp : 0 < 1/(2*u) := by
    rw [← r.basis.volume]
    exact LayerFrame.covol_pos r.basis.normal.2.1
  have heq : ∃ l : ℤ, t = (l:ℝ) := by
    rw [hk] at hs
    rcases le_total 0 (orient D.v x w z) with hpos|hneg
    · rw [abs_of_nonneg hpos] at ha
      rw [ha] at hs
      exact ⟨k,mul_right_cancel₀ hp.ne' hs.symm⟩
    · rw [abs_of_nonpos hneg] at ha
      rw [show orient D.v x w z = -(1/(2*u)) by linarith only [ha],mul_neg] at hs
      refine ⟨-k,?_⟩
      rw [Int.cast_neg]
      apply mul_right_cancel₀ hp.ne'
      rw [neg_mul,hs,neg_neg]
  obtain ⟨k,rfl⟩ := heq
  exact ⟨k,by rw [← shadow_sub,ht]⟩

/-- A label can be transferred between layers if it has the same sufficiently
short projection as a short label already in the target. -/
theorem InitialLabel.transfer (h : InitialLabel P x)
    (hu : 1 ≤ u) (hu' : u < 2) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hy : y ∈ P.labels j) (hz : z ∈ P.labels m)
    (he : shadow x y = shadow x z) (hn : shadow x z ≠ 0)
    (hc : ‖shadow x z‖ ^ 2 ≤ cap u ‖x‖) (hr : ‖z‖^2 < 1-u^2/16) :
    y ∈ P.labels m := by
  obtain ⟨k,_,hk⟩ := reduce_along h.nonzero y
  have hmem := label_add hy (label_mul (h.coherent.1 j) k)
  have heq : shadow x (y+(k:ℝ) • x) = shadow x z := by
    rw [shadow_add,shadow_smul,shadow_self,smul_zero,add_zero,he]
  have hs : ‖y+(k:ℝ) • x‖^2 < 1-u^2/16 := by
    rw [he] at hk
    linarith only [hk,hc,(cap_strict hu hu' h.norm h.lower h.short).1]
  obtain ⟨i,hi,hi'⟩ := P.short_intersection (zero_lt_one.trans_le hu) ht hg
    ⟨j,hmem⟩ ⟨m,hz⟩ (shadow_ne_label (heq ▸ hn)) (shadow_ne_label hn) hs hr
  obtain ⟨l,hl⟩ := h.line (label_sub hi hi') (by rw [shadow_sub,heq,sub_self])
  have hm := label_sub (label_add (label_mul (h.coherent.1 m) l) hz) (label_mul (h.coherent.1 m) k)
  rwa [← hl,sub_add_cancel,add_sub_cancel_right] at hm

theorem NearShadow.common (s : NearShadow P x n y) (h : InitialLabel P x)
    (hu : 1 ≤ u) (hu' : u < 2) (ht : X.TranslationBounded) (hg : X.UnitGap) :
    P.common y := by
  have hu0 := zero_lt_one.trans_le hu
  rcases lt_or_ge (‖y‖^2) (1-u^2/8) with hs|hs
  · exact P.no_holes hu0 ht hg ⟨n,s.mem⟩ (shadow_ne_label s.nz) hs
  intro m
  obtain ⟨z,r⟩ := h.least m
  rcases s.pair h hu hu' ht hg r hs with hm|⟨w,b,he,j,hy,hw⟩
  · exact hm
  obtain ⟨k,hk⟩ := b.multiple h r.nz hy hw he
  have ht' : y-w ∈ P.labels m := by
    rcases parallel_integer_bound r.nz hk b.angle (s.near z ⟨m,r.mem⟩ r.nz) with h0|h1|h2
    · rw [h0,Int.cast_zero,zero_smul] at hk
      obtain ⟨l,hl⟩ := h.line (label_sub hy hw) (by rw [shadow_sub,hk])
      rw [hl]
      exact label_mul (h.coherent.1 m) l
    · rw [h1,Int.cast_one,one_smul] at hk
      exact h.transfer hu hu' ht hg (label_sub hy hw) r.mem (by rw [shadow_sub,hk]) r.nz
        (r.bound h hu0) (r.short h hu hu')
    · rw [h2,Int.cast_neg,Int.cast_one,neg_smul,one_smul] at hk
      refine h.transfer hu hu' ht hg (label_sub hy hw) (label_neg r.mem) ?_ ?_ ?_ ?_
      · rw [shadow_sub,hk,shadow_neg]
      · rw [shadow_neg]
        exact neg_ne_zero.mpr r.nz
      · rw [shadow_neg,norm_neg]
        exact r.bound h hu0
      · rw [norm_neg]
        exact r.short h hu hu'
  simpa only [sub_add_cancel] using label_add ht' b.basis.right

end FourierGaps
