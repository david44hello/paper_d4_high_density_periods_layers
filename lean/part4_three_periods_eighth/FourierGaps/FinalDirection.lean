-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Coincident

/-!
# Classification for repeated levels
Version 1.00. If both last-label sums were nonzero, the two extremal extensions
would force the odd first label into the even plane. The surviving sign gives
one horizontal orbit at each height, so the varying-layer theorem applies.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical ComplexConjugate Matrix
variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame} {x y z : E4}

namespace DoubleStack
variable {P : DoubleStack D b} {ξ p q : E4} {a c s t : ℝ}

theorem clash (hu : 2 ≤ u) (ht : X.TranslationBounded) (hg : X.UnitGap) (hp : P.τ = 0)
    (r : ReducedThree D.v u (reciprocal D.v b) x y z)
    (h : NormalIndex D.v x y z ξ) (hξ : ‖ξ‖ < 2)
    (hs : binaryPlane p q = binaryPlane (x+y) (x-y))
    (hap : P.aligned p) (haq : P.aligned q) (hsp : P.signal p a) (hsq : P.signal q c)
    (h1 : Wave (P.sumSeq z) t) (h2 : Wave (P.sumSeq (z+x)) s) : False := by
  have hu0 : 0 < u := by linarith only [hu]
  obtain ⟨⟨hn,hv⟩,⟨hn',hv'⟩,hex⟩ := splice_frame r.normal hs
  obtain ⟨hxl,_,hzl⟩ := P.label_triple r
  have hzero (w) (hw : w ∈ binaryPlane p q) : ⟪ξ,w⟫_ℝ = 0 := by
    rw [hs] at hw
    obtain ⟨i,j,rfl⟩ := hw
    simp [inner_add_right,inner_sub_right,real_inner_smul_right,h.2.1,h.2.2.1]
  have hi : NormalIndex D.v p q z ξ :=
    ⟨h.1,hzero p ⟨1,0,by simp⟩,hzero q ⟨0,1,by simp⟩,h.2.2.2⟩
  have hi' : NormalIndex D.v p q (z+x) ξ :=
    ⟨hi.1,hi.2.1,hi.2.2.1,by rw [inner_add_right,h.2.2.2,h.2.1,add_zero]⟩
  obtain ⟨hd,hdv⟩ := mode_basis hn (half_pos hu0) a c t
  obtain ⟨he,hev⟩ := mode_basis hn' (half_pos hu0) a c s
  rw [hv,r.volume] at hdv
  rw [hv',r.volume] at hev
  have hv2 : u/2*(2*(1/(2*u))) = 1/2 := by field_simp
  have hmd := coincident_min hu ht hg hp hi hξ hsp hsq hap haq hzl h1
  have hme := coincident_min hu ht hg hp hi' hξ hsp hsq hap haq (spectrum3_add hzl hxl) h2
  have heq := next_section hd he hmd hme (hdv.trans hv2) (hev.trans hv2) h.nonzero hξ
    (hi.dual _ _ _ _) (hi'.dual _ _ _ _) (fun w hw =>
      ⟨fun hm => center_equal hi hm hw,fun hm => center_equal hi' hm hw⟩)
  have hm : raiseMode D.v (u/2) (z+x) s ∈ orbit4 (modeBasis D.v (u/2) p q z a c t) := by
    rw [heq]
    exact orbit4_mem _ 3
  have hb := mode_incompatible hn hi hi'.2.2.2 (hn'.2.2 2) hm
  rw [add_sub_cancel_left] at hb
  exact hex hb

theorem final_sign (hu : 2 ≤ u) (hu6 : u^2 ≤ 6)
    (ht : X.TranslationBounded) (hg : X.UnitGap) (hp : P.τ = 0)
    (r : ReducedThree D.v u (reciprocal D.v b) x y z)
    (hx : ∀ n, P.seq x true n = - P.seq x false n)
    (hy : ∀ n, P.seq y true n = - P.seq y false n) : P.sameSign z := by
  obtain ⟨hxl,hyl,hzl⟩ := P.label_triple r
  refine ⟨hzl,?_⟩
  rcases lt_or_ge (‖z‖^2) (1-u^2/16) with hl|hl
  · refine ⟨-1,Or.inr rfl,fun n => ?_⟩
    rw [neg_one_mul]
    exact eq_neg_of_add_eq_zero_right (P.short_cancel hu ht hg hp hzl
      (r.normal.2.1.ne_zero 2) hl n)
  obtain ⟨ξ,h,hξ,hsmall⟩ := r.long hu hu6 hl
  obtain ⟨ha,hc⟩ := negative_pair hxl hyl hx hy
  have hpos : 0 < gramTwo x y := by
    rw [gramTwo,← shadow_gram]
    exact mul_pos (pow_pos (norm_pos_iff.mpr (r.normal.2.1.ne_zero 0)) 2)
      (pow_pos (norm_pos_iff.mpr r.proj) 2)
  obtain ⟨p,q,hs,hap,haq,a,c,hsp,hsq⟩ := aligned_basis hu hu6 ht hg hp ha hc hpos hsmall
  by_cases hw : ∃ t, Wave (P.sumSeq z) t
  · obtain ⟨t,ht'⟩ := hw
    have hno : ∀ s, ¬ Wave (P.sumSeq (z+x)) s :=
      fun _ hs' => clash hu ht hg hp r h hξ hs hap haq hsp hsq ht' hs'
    refine ⟨1,Or.inl rfl,fun n => ?_⟩
    have he := absent_zero hno n
    rw [sumSeq,seq_add,seq_add,hx,mul_neg,← sub_eq_add_neg,← sub_mul] at he
    rw [one_mul,eq_comm]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (phase4_nz _ _))
  · refine ⟨-1,Or.inr rfl,fun n => ?_⟩
    rw [neg_one_mul]
    exact eq_neg_of_add_eq_zero_right (absent_zero (not_exists.mp hw) n)

theorem repeated (hu : 2 ≤ u) (hu6 : u^2 ≤ 6)
    (ht : X.TranslationBounded) (hg : X.UnitGap) (hp : P.τ = 0)
    (r : ReducedThree D.v u (reciprocal D.v b) x y z) : X.Rigid := by
  obtain ⟨hxl,hyl,_⟩ := P.label_triple r
  have hx (n) := eq_neg_of_add_eq_zero_right
    (P.short_cancel hu ht hg hp hxl (r.normal.2.1.ne_zero 0) r.first n)
  have hy (n) := eq_neg_of_add_eq_zero_right
    (P.short_cancel hu ht hg hp hyl (r.normal.2.1.ne_zero 1) r.second n)
  have h1 : P.sameSign x := ⟨hxl,-1,Or.inr rfl,fun n => by rw [neg_one_mul,hx]⟩
  have h2 : P.sameSign y := ⟨hyl,-1,Or.inr rfl,fun n => by rw [neg_one_mul,hy]⟩
  have h3 := final_sign hu hu6 ht hg hp r hx hy
  have hall (w) (hw : w ∈ spectrum3 D.v b) : P.sameSign w := by
    rw [P.labels_eq r] at hw
    obtain ⟨m,rfl⟩ := hw
    rw [shift,Fin.sum_univ_three]
    exact sameSign_add (sameSign_add (sameSign_mul h1 (m 0)) (sameSign_mul h2 (m 1)))
      (sameSign_mul h3 (m 2))
  obtain ⟨h0,hd,he⟩ := P.offset_period hp ⟨x,hxl,hx 0⟩ hall
  have hu0 : 0 < u := by linarith only [hu]
  exact varying_classification X (u/2) (half_pos hu0) (by nlinarith only [hu6])
    (P.reindex_period h0 hd he) ht hg

end DoubleStack

theorem last_direction : LastDirection := by
  intro X u D b P hu hu' ht hg x y z r
  have hu0 : 0 < u := by linarith only [hu]
  have hu6 := pow_le_pow_left₀ hu0.le hu' 2
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)] at hu6
  rcases P.lower.eq_or_lt with hp|hp
  · exact DoubleStack.repeated hu hu6 ht hg hp.symm r
  · exact P.distinct hu hu6 ht hg hp r

/-- Proposition 4, through the closed endpoint. -/
theorem period_classification : Proposition4 := periods_from_last last_direction

end FourierGaps
