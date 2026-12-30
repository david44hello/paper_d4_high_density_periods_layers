-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ReducedLift
public import FourierGaps.ParallelShadow
public import FourierGaps.PartnerBound
public import FourierGaps.OverlapBound

/-!
# Comparing projected minima
Version 1.00. The short labels can be compared in a single layer, which need
not be either of the layers where the two minima were chosen.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

variable {X : Config} {u : ℝ} {D : Stack X u} {P : Progression D} {x y z w : E4}

open Progression
variable {n m : ℤ}

structure NearShadow (P : Progression D) (x : E4) (n : ℤ) (y : E4) : Prop
    extends LeastShadow P x n y where
  near : ∀ z, P.present z → shadow x z ≠ 0 → ‖shadow x y‖ ≤ (1001/1000) * ‖shadow x z‖

theorem det_small {u b a c d g : ℝ} (hu : 0 < u) (hb : 0 < b)
    (ha : 0 < a) (hc : 0 < c)
    (h1 : a^2 ≤ cap u b) (h2 : c^2 ≤ cap u b)
    (he : d^2 = b^2 * (a^2*c^2 - g^2)) :
    |d| ≤ b*c*a ∧ |d| < 2*(1/(2*u)) := by
  have hd : |d| ≤ b*c*a := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,he]
    nlinarith only [mul_nonneg (sq_nonneg b) (sq_nonneg g)]
  refine ⟨hd,hd.trans_lt ?_⟩
  have hs : c*a ≤ cap u b := by nlinarith only [h1,h2,sq_nonneg (c-a)]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hs hb.le).trans_lt ?_
  have h3 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold cap
  field_simp
  linarith only [h3]

theorem det_unit {u d : ℝ} (hu : 0 < u) (hd : d ≠ 0)
    (hm : ∃ k : ℤ, d = (k:ℝ) * (1/(2*u))) (hs : |d| < 2*(1/(2*u))) :
    |d| = 1/(2*u) := by
  obtain ⟨k,rfl⟩ := hm
  have hp : 0 < 1/(2*u) := by positivity
  rw [abs_mul,abs_of_pos hp] at hs ⊢
  have hk : |k| < 2 := by exact_mod_cast (lt_of_mul_lt_mul_right hs hp.le)
  have hn : k ≠ 0 := by intro h; rw [h,Int.cast_zero,zero_mul] at hd; exact hd rfl
  have he : |(k:ℝ)| = 1 := by exact_mod_cast (show |k| = 1 by have := abs_pos.mpr hn; omega)
  rw [he,one_mul]

theorem NearShadow.ratio (s : NearShadow P x n y) (hz : z ∈ P.labels m)
    (hn : shadow x z ≠ 0) : ‖shadow x y‖ < 2 * ‖shadow x z‖ := by
  linarith only [s.near z ⟨m,hz⟩ hn,norm_pos_iff.mpr hn]

theorem NearShadow.basis (s : NearShadow P x n y) (h : InitialLabel P x)
    (hy : y ∈ P.labels m) : ∃ z, Partner P m x y z :=
  h.partner hy s.nz (fun _ hz hn => s.ratio hz hn)

theorem NearShadow.parallel (s : NearShadow P x n y) (h : InitialLabel P x)
    (hu : 1 ≤ u) (hu' : u < 2) (hbig : 1-u^2/8 ≤ ‖y‖^2)
    (r : LeastShadow P x m z) {j : ℤ} (hy : y ∈ P.labels j)
    (hz : z ∈ P.labels j) (he : orient D.v x z y = 0) : y ∈ P.labels m := by
  obtain ⟨q,b⟩ := s.basis h hy
  obtain ⟨a,k,c,hh⟩ := b.basis.coords hz
  have h0 : (c:ℝ) = 0 := by
    rw [orient_swap,hh,orient_lin,orient_self,mul_zero,zero_add,neg_eq_zero] at he
    have hp := LayerFrame.covol_pos b.basis.normal.2.1
    rw [← orient_abs b.basis.normal] at hp
    exact (mul_eq_zero.mp he).resolve_right (abs_pos.mp hp)
  rw [h0,zero_smul,add_zero] at hh
  have hf : shadow x z = (k:ℝ) • shadow x y := by
    rw [hh,shadow_add,shadow_smul,shadow_self,smul_zero,zero_add,shadow_smul]
  have hn : k ≠ 0 := by
    intro hk
    rw [hk,Int.cast_zero,zero_smul] at hf
    exact r.nz hf
  have hlarge : 1/2 < ‖shadow x y‖ := by
    have hlt : u^2 < 4 := by nlinarith only [hu,hu']
    nlinarith only [hlt,hbig,s.reduced,h.short,sq_nonneg u,norm_nonneg (shadow x y)]
  have hl : ‖shadow x z‖ < 1 := by
    have hr := r.bound h (zero_lt_one.trans_le hu)
    nlinarith only [hr,(cap_strict hu hu' h.norm h.lower h.short).2]
  rw [hf,norm_smul,Real.norm_eq_abs] at hl
  have hsmall : |(k:ℝ)| < 2 := by
    by_contra! hge
    linarith only [hl,hlarge,mul_le_mul_of_nonneg_right hge (norm_nonneg (shadow x y))]
  have hk : |k| < 2 := by exact_mod_cast hsmall
  rw [abs_lt] at hk
  have ht := label_sub r.mem (label_mul (h.coherent.1 m) a)
  rw [hh,add_sub_cancel_left] at ht
  rcases (show k = 1 ∨ k = -1 by omega) with he'|he'
  · rwa [he',Int.cast_one,one_smul] at ht
  · rw [he',Int.cast_neg,Int.cast_one,neg_smul,one_smul] at ht
    simpa only [neg_neg] using label_neg ht

theorem NearShadow.pair (s : NearShadow P x n y) (h : InitialLabel P x)
    (hu : 1 ≤ u) (hu' : u < 2) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (r : LeastShadow P x m z) (hbig : 1-u^2/8 ≤ ‖y‖^2) :
    y ∈ P.labels m ∨
    ∃ w, Partner P m x z w ∧ orient D.v x z w = orient D.v x z y ∧
      ∃ j, y ∈ P.labels j ∧ w ∈ P.labels j := by
  have hu0 := zero_lt_one.trans_le hu
  obtain ⟨j,hy,hz⟩ := P.short_intersection hu0 ht hg ⟨n,s.mem⟩ ⟨m,r.mem⟩
    (shadow_ne_label s.nz) (shadow_ne_label r.nz)
    (s.toLeastShadow.short h hu hu') (r.short h hu hu')
  by_cases he : orient D.v x z y = 0
  · exact Or.inl (s.parallel h hu hu' hbig r hy hz he)
  right
  have h1 := s.toLeastShadow.bound h hu0
  have h2 := r.bound h hu0
  have hc := norm_pos_iff.mpr s.nz
  have hc' := norm_pos_iff.mpr r.nz
  obtain ⟨hl,hs⟩ := det_small hu0 h.norm hc' hc h2 h1
    (orient_sq D.unit h.nonzero h.horiz hz.1 hy.1)
  have hd := det_unit hu0 he (h.integral hz hy) hs
  obtain ⟨_,hw'⟩ := r.partner h
  obtain ⟨w,hw,hw0⟩ := hw'.oriented hd
  rw [hd] at hl
  have hm := partner_bound hu0 h.norm hc' h2 (s.near z ⟨m,r.mem⟩ r.nz)
    hl hw.basis.gram hw.angle
  obtain ⟨hya,hwa,ho⟩ := overlap_bound hu hu'.le h.norm h.lower h.upper
    (a := ‖y‖^2) (d := ‖w‖^2) (by linarith only [s.reduced,h1])
    (by linarith only [hw.reduced,hm])
  exact ⟨w,hw,hw0,P.intersection hu0 ht hg ⟨j,hy⟩ ⟨m,hw.basis.right⟩
    (shadow_ne_label s.nz) (shadow_ne_label hw.nz) (by nlinarith only [hya])
    (by nlinarith only [hwa]) ho⟩

end FourierGaps
