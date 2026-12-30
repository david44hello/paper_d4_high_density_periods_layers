-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.SignalGroup
public import FourierGaps.SignExtension
public import FourierGaps.WaveUnique

/-!
# Short modes in and next to the central section
Version 1.00. A horizontal mode in the central section is already known.
The phase ratio for an adjacent short vector is determined by local tests.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical ComplexConjugate Matrix
variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame} {x y z : E4}

namespace DoubleStack
variable {P : DoubleStack D b} {a c s t : ℝ} {ξ w : E4}

theorem signal_center (hx : P.signal x a) (hy : P.signal y c) (i j k : ℤ) :
    P.signal ((i:ℝ) • x + (j:ℝ) • y) ((i:ℝ)*a+(j:ℝ)*c + (-(k:ℝ))) := by
  have h := signal_add (signal_add (signal_mul hx i) (signal_mul hy j)) (P.signal_int (-k))
  rwa [add_zero,Int.cast_neg] at h

theorem signal_full (hx : P.signal x a) (hy : P.signal y c) (hz : P.signal z t)
    (hw : w ∈ orbit4 (modeBasis D.v (u/2) x y z a c t)) :
    ∃ p s, P.signal p s ∧ w = raiseMode D.v (u/2) p s := by
  obtain ⟨i,j,k,l,he⟩ := mode_coords hw
  exact ⟨_,_,signal_add (signal_center hx hy i j k) (signal_mul hz l),he⟩

theorem phase_factor (P : DoubleStack D b) (x : E4) (s : ℝ) :
    P.seq x true 0 * freq (-P.delta) s =
      P.seq x false 0 * phase4 P.offset (raiseMode D.v (u/2) x s) := by
  unfold seq phase4 freq
  rw [raiseMode,inner_sub_right,real_inner_smul_right,real_inner_comm D.v P.offset,
    P.offset_height,offset,inner_sub_left,← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold delta
  push_cast
  ring

theorem short_signal (hu : 2 ≤ u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hx : P.signal x s) (hn : raiseMode D.v (u/2) x s ≠ 0)
    (hl : ‖raiseMode D.v (u/2) x s‖ < 1) :
    phase4 P.offset (raiseMode D.v (u/2) x s) = -1 := by
  have hu0 : 0 < u := by linarith only [hu]
  obtain ⟨hx1,hs⟩ := raise_lt D.unit hx.1.1 hu0 hl
  have hx0 : x ≠ 0 := by
    intro he
    subst x
    have h := hx.2 1 false
    simp only [seq,phase4,inner_zero_right,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
      one_mul,freq,Int.cast_one,mul_one] at h
    obtain ⟨k,hk⟩ := (exp_two_pi_I_mul_real_eq_one_iff s).mp h.symm
    have hk0 : k ≠ 0 := by
      intro he
      apply hn
      simp [raiseMode,hk,he]
    have hpos : 1 ≤ |s| := by
      rw [hk]
      exact_mod_cast (show (1:ℤ) ≤ |k| by have := abs_pos.mpr hk0; omega)
    have hrad : radius u 0 ≤ 1 := by
      simp only [radius,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,Real.sqrt_one]
      exact (div_le_iff₀ (half_pos hu0)).mpr (by linarith only [hu])
    exact (not_lt_of_ge (hrad.trans hpos)) hs
  have he := double_sign (P.gap hu0 ht hg hx.1 hx0 hx1)
    (fun n => hx.2 n false) (fun n => hx.2 n true) hs
  rw [P.phase_factor] at he
  apply mul_left_cancel₀ (show P.seq x false 0 ≠ 0 from phase4_nz _ _)
  rw [mul_neg_one]
  exact eq_neg_of_add_eq_zero_right he

theorem central_signal (h : NormalIndex D.v x y z ξ) (hx : P.signal x a)
    (hy : P.signal y c) (hw : w ∈ orbit4 (modeBasis D.v (u/2) x y z a c t))
    (he : ⟪ξ,w⟫_ℝ = 0) : ∃ p s, P.signal p s ∧ w = raiseMode D.v (u/2) p s := by
  obtain ⟨i,j,k,hk⟩ := h.split hw
  rw [he,zero_smul,add_zero] at hk
  exact ⟨_,_,signal_center hx hy i j k,hk⟩

theorem adjacent_signal (h : NormalIndex D.v x y z ξ) (hx : P.signal x a)
    (hy : P.signal y c) (hw : w ∈ orbit4 (modeBasis D.v (u/2) x y z a c t))
    (he : ⟪ξ,w⟫_ℝ = 1) :
    ∃ p s, P.signal p s ∧ p ∈ binaryPlane x y ∧ w = raiseMode D.v (u/2) (z+p) (t+s) := by
  obtain ⟨i,j,k,hk⟩ := h.split hw
  rw [he,one_smul,add_comm (raiseMode _ _ _ _),← raise_add] at hk
  exact ⟨_,_,signal_center hx hy i j k,⟨i,j,rfl⟩,hk⟩

theorem adjacent_test (hu : 0 < u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hz : z ∈ spectrum3 D.v b) (hx : P.signal x s) (hne : z+x ≠ 0)
    (hl : ‖raiseMode D.v (u/2) (z+x) (t+s)‖ < 1) :
    DoubleGap (radius u (z+x)) P.delta (fun n => P.seq x false 0 * freq s (n:ℂ) * P.seq z false n)
      (fun n => P.seq x true 0 * freq s (n:ℂ) * P.seq z true n) ∧ |t+s| < radius u (z+x) := by
  have h := spectrum3_add hz hx.1
  obtain ⟨hr,hs⟩ := raise_lt D.unit h.1 hu hl
  have he (i : Bool) : P.seq (z+x) i = fun n : ℤ =>
      P.seq x i 0 * freq s (n:ℂ) * P.seq z i n := by
    funext n
    rw [seq_add,hx.2 n i,mul_comm]
  exact ⟨by rw [← he false,← he true]; exact P.gap hu ht hg h hne hr,hs⟩

end DoubleStack
end FourierGaps
