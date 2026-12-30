-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ModeSigns

/-!
# The relative phase in an adjacent slice
Version 1.00. Two potentially different phase ratios produce two local linear
relations. At a point of the joint support the determinant must vanish.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical ComplexConjugate Matrix
variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame} {x y z : E4}

theorem NormalIndex.off {v ξ p : E4} (h : NormalIndex v x y z ξ)
    (hp : p ∈ binaryPlane x y) : z+p ≠ 0 := by
  obtain ⟨i,j,rfl⟩ := hp
  intro he
  have he' := congrArg (fun v : E4 => ⟪ξ,v⟫_ℝ) he
  simp [inner_add_right,real_inner_smul_right,h.2.1,h.2.2.1,h.2.2.2] at he'

namespace DoubleStack
variable {P : DoubleStack D b} {a c s t : ℝ} {ξ w : E4}

theorem adjacent_equal (hu : 0 < u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hz : z ∈ spectrum3 D.v b) (hw : joint (P.seq z false) (P.seq z true) t)
    (hx : P.signal x a) (hy : P.signal y c) (hn : z+x ≠ 0) (hn' : z+y ≠ 0)
    (hl : ‖raiseMode D.v (u/2) (z+x) (t+a)‖ < 1)
    (hl' : ‖raiseMode D.v (u/2) (z+y) (t+c)‖ < 1) :
    phase4 P.offset (raiseMode D.v (u/2) (z+x) (t+a)) =
    phase4 P.offset (raiseMode D.v (u/2) (z+y) (t+c)) := by
  obtain ⟨hgx,hax⟩ := adjacent_test hu ht hg hz hx hn hl
  obtain ⟨hgy,hay⟩ := adjacent_test hu ht hg hz hy hn' hl'
  obtain ⟨ε,he,h1⟩ := double_translate (t := t) hgx hax
  obtain ⟨η,hh,h2⟩ := double_translate (t := t) hgy hay
  have hd := wave_separate he hh hw h1 h2
  rw [P.phase_factor,P.phase_factor,← mul_assoc,← mul_assoc,mul_comm (P.seq y false 0)
    (P.seq x false 0)] at hd
  have hx' : P.seq x false 0 ≠ 0 := phase4_nz _ _
  have hy' : P.seq y false 0 ≠ 0 := phase4_nz _ _
  rw [raise_add,raise_add,phase4_right_add,phase4_right_add,mul_left_cancel₀ (mul_ne_zero hx' hy') hd]

theorem wave_sign (hu : 2 ≤ u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (h : NormalIndex D.v x y z ξ) (hξ : ‖ξ‖ < 2)
    (hx : P.signal x a) (hy : P.signal y c) (hz : z ∈ spectrum3 D.v b)
    (hw : joint (P.seq z false) (P.seq z true) t) :
    ∃ r : ℝ, ∀ w ∈ shortSet (modeBasis D.v (u/2) x y z a c t),
        phase4 (P.offset + r • ξ) w = -1 := by
  apply sign_extend h hξ
  · intro w hw' he
    obtain ⟨p,s,hs,rfl⟩ := central_signal h hx hy hw'.1 he
    exact short_signal hu ht hg hs hw'.2.1 hw'.2.2
  · intro w hw' he w' hw'' he'
    obtain ⟨p,s,hs,hp,rfl⟩ := adjacent_signal h hx hy hw'.1 he
    obtain ⟨p',s',hs',hp',rfl⟩ := adjacent_signal h hx hy hw''.1 he'
    exact adjacent_equal (by linarith only [hu]) ht hg hz hw hs hs' (h.off hp) (h.off hp')
      hw'.2.2 hw''.2.2

theorem vertical_ne (hu : 0 < u) (hp : 0 < P.τ) :
    phase4 P.offset ((u/2) • D.v) ≠ 1 := by
  intro he
  obtain ⟨k,hk⟩ := (phase4_one _ _).mp he
  rw [real_inner_smul_right,real_inner_comm,P.offset_height] at hk
  have hl : 0 < (k:ℝ) := hk ▸ mul_pos (half_pos hu) hp
  have hr : (k:ℝ) < 1 := by rw [← hk]; exact P.delta_lt hu
  have hkl : 0 < k := by exact_mod_cast hl
  have hkr : k < 1 := by exact_mod_cast hr
  omega

end DoubleStack
end FourierGaps
