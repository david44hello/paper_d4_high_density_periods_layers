-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LowerLabel
public import FourierGaps.FrameMinimum
public import FourierGaps.MinPartner
public import FourierGaps.TriLifts
public import FourierGaps.LastScalars
public import FourierGaps.Area

/-!
# A second independent vector at larger covolume
Version 1.00. A nonobtuse projected triangle gives three lifts. Their combined
area rules out the possibility that every independent label is long.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical ComplexConjugate Matrix
variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame} {x y z : E4}

theorem reduced_triangle {v : E4}
    (hn : NormalFrame v ![x,y,z]) (hx : x ≠ 0)
    (hv : covol ![x,y,z] = 1/(2*u)) :
    (1/(2*u))^2 = ‖x‖ ^ 2 *
      (‖shadow x y‖ ^ 2 * ‖shadow x z‖ ^ 2 - ⟪shadow x y,shadow x z⟫_ℝ ^ 2) := by
  rw [← hv,← orient_abs hn,sq_abs]
  exact orient_sq hn.1 hx (hn.2.2 0) (hn.2.2 1) (hn.2.2 2)

theorem lift_triangle {v : E4} (hu : 2 ≤ u) (hu6 : u^2 ≤ 6)
    (hn : NormalFrame v ![x,y,z]) (hv : covol ![x,y,z] = 1/(2*u))
    (hb : 0 < ‖x‖) (hblo : (1-u^2/16)/4 ≤ ‖x‖^2) (hbhi : ‖x‖^2 ≤ 1/2)
    (hmin : ‖shadow x y‖ ≤ ‖shadow x z‖)
    (hlo : 0 ≤ ⟪shadow x y,shadow x z⟫_ℝ)
    (hhi : 2*⟪shadow x y,shadow x z⟫_ℝ ≤ ‖shadow x y‖^2)
    (hy : ∀ m : ℤ, 1-u^2/16 ≤ ‖y+(m:ℝ) • x‖^2)
    (hz : ∀ m : ℤ, 1-u^2/16 ≤ ‖z+(m:ℝ) • x‖^2)
    (hw : ∀ m : ℤ, 1-u^2/16 ≤ ‖(y-z)+(m:ℝ) • x‖^2) :
    False := by
  have hx := norm_pos_iff.mp hb
  obtain ⟨a,b,c,ha,hb',hc,hs,h1,h2,h3⟩ := tri_lifts hx hy hz hw
  have hm := pow_le_pow_left₀ (norm_nonneg _) hmin 2
  have he := reduced_triangle hn hx hv
  have hu0 : 0 < u := by linarith only [hu]
  have ht : ‖shadow x (y-z)‖ ^ 2 =
      ‖shadow x y‖^2 - 2*⟪shadow x y,shadow x z⟫_ℝ + ‖shadow x z‖^2 := by
    rw [shadow_sub,norm_sub_sq_real]
  refine no_second_impossible u (1-u^2/16) ‖x‖ a b c (‖shadow x y‖^2)
    (‖shadow x z‖^2) (‖shadow x (y-z)‖^2) hu hu6 rfl hb hblo
    (by linarith only [hbhi,hu6]) ha hb' hc hs h1 h2 h3 ?_ ?_ ?_ ?_
  · linarith only [hm, sq_nonneg ‖shadow x (y-z)‖]
  · linarith only [ht,hhi,sq_nonneg ‖shadow x y‖]
  · linarith only [ht,hlo]
  · rw [ht,triArea]
    apply le_of_eq
    calc
      _ = 4*u^2*(1/(2*u))^2 := by rw [he]; ring
      _ = 1 := by field_simp; ring

structure ReducedThree (v : E4) (u : ℝ) (b : Frame) (x y z : E4) : Prop where
  same : LayerFrame.Same b ![x,y,z]
  normal : NormalFrame v ![x,y,z]
  volume : covol ![x,y,z] = 1/(2*u)
  proj : shadow x y ≠ 0
  first : ‖x‖^2 < 1-u^2/16
  second : ‖y‖^2 < 1-u^2/16
  total : ‖x‖^2 + ‖shadow x y‖^2 < 25/24
  reduced : ‖z‖^2 ≤ ‖shadow x z‖^2 + ‖x‖^2/4
  angle : |2 * ⟪shadow x y,shadow x z⟫_ℝ| ≤ ‖shadow x y‖^2

theorem normal_same {v : E4} {d : Frame} (hb : NormalFrame v b)
    (hs : LayerFrame.Same b d) : NormalFrame v d := by
  refine ⟨hb.1,LayerFrame.independent (hs.1.symm ▸ LayerFrame.covol_pos hb.2.1),fun i => ?_⟩
  have hi := LayerFrame.mem d i
  rw [hs.2] at hi
  obtain ⟨m,hm⟩ := hi
  rw [← hm]
  simp [shift,inner_sum,real_inner_smul_right,hb.2.2]

theorem second_short {v : E4} (hu : 2 ≤ u) (hu6 : u^2 ≤ 6)
    (hn : NormalFrame v b) (hv : covol b = 1/(2*u))
    (hx : x ∈ Set.range (shift b)) (hm : MinLength (Set.range (shift b)) ‖x‖)
    (hblo : (1-u^2/16)/4 ≤ ‖x‖^2) (hbhi : ‖x‖^2 ≤ 1/2) :
    ∃ y z, ReducedThree v u b x y z := by
  have hi := hn.2.1
  have hx0 := norm_pos_iff.mp hm.1
  have hu0 : 0 < u := by linarith only [hu]
  obtain ⟨p,hp,hp0,hpr,hpm,y,hy,hy0,hym⟩ := frame_minimum hi hx hm
  obtain ⟨q,hq,hq0,_,hl,hr⟩ := frame_partner hi hx hm hp hp0 (by
    intro w hw hw0
    linarith only [hpm _ hw hw0,norm_pos_iff.mpr hw0])
  have hq' : q ∈ Set.range (shift b) := hq.2 ▸ LayerFrame.mem ![x,p,q] 2
  have hle := hpm q hq' hq0
  have he := reduced_triangle (normal_same hn hq) hx0 (hq.1.trans hv)
  have hc := cap_of_reduced hu0 hm.1 (norm_pos_iff.mpr hp0) hle he
    (by rw [abs_of_nonneg (mul_nonneg (by norm_num) hl)]; exact hr)
  have hys : ‖y‖^2 < 1-u^2/16 := by
    by_contra! hlong
    have bound (w : E4) (hw : w ∈ Set.range (shift b)) (hw0 : shadow x w ≠ 0) (m : ℤ) :
        1-u^2/16 ≤ ‖w+(m:ℝ) • x‖^2 := by
      have hw' : w+(m:ℝ) • x ∈ Set.range (shift b) := by
        obtain ⟨i,rfl⟩ := hw
        obtain ⟨j,hj⟩ := hx
        refine ⟨i + fun k => m * j k,?_⟩
        rw [PeriodOrbits.shift_add,← hj]
        simp [shift,mul_smul,Finset.smul_sum]
      exact hlong.trans (pow_le_pow_left₀ (norm_nonneg _) (hym _ hw'
        (by rwa [shadow_add,shadow_smul,shadow_self,smul_zero,add_zero])) 2)
    have hw : p-q ∈ Set.range (shift b) := by
      rw [← hq.2]
      exact ⟨![0,1,-1], by simp [shift,Fin.sum_univ_three,sub_eq_add_neg]⟩
    have hw0 : shadow x (p-q) ≠ 0 := by
      rw [shadow_sub,sub_ne_zero]
      intro hh
      rw [← hh,real_inner_self_eq_norm_sq] at hr
      linarith only [hr,pow_pos (norm_pos_iff.mpr hp0) 2]
    exact lift_triangle hu hu6 (normal_same hn hq) (hq.1.trans hv)
      hm.1 hblo hbhi hle hl hr (bound p hp hp0) (bound q hq' hq0) (bound _ hw hw0)
  have hpy := hym p hp hp0
  have hxy := hm.2 _ hy (shadow_ne_label hy0)
  have hpr' := pow_le_pow_left₀ (norm_nonneg _) hpy 2
  have hy' := pow_le_pow_left₀ (norm_nonneg _) (shadow_le x y) 2
  have ht := last_length hu hu6 hm.1 hblo hbhi (c := ‖shadow x y‖)
    (by linarith only [hpr',hy',hc,hpr])
  have hp1 : ‖x‖^2 ≤ ‖p‖^2 := pow_le_pow_left₀ hm.1.le (hxy.trans hpy) 2
  obtain ⟨z,hz,_,hz',h1,h2⟩ := frame_partner hi hx hm hy hy0 (by
    intro w hw hw0
    have hw' := pow_le_pow_left₀ (norm_nonneg _) (hpm _ hw hw0) 2
    apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
    linarith only [hw',hp1,hpr,hpr',hy',pow_pos hm.1 2])
  exact ⟨y,z,hz,normal_same hn hz,hz.1.trans hv,hy0,by linarith only [hbhi,hu6],hys,ht,hz',
    by rw [abs_of_nonneg (mul_nonneg (by norm_num) h1)]; exact h2⟩

end FourierGaps
