-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Distinct
public import FourierGaps.AlignedMode
public import FourierGaps.OffsetPeriod
public import FourierGaps.PairReindex
public import FourierGaps.BinaryReduce
public import FourierGaps.BinarySplice

/-!
# The horizontal sign kernel at repeated levels
Version 1.00. The even plane has a reduced basis short enough to recover
a pure mode on each generator. A supported last mode gives another extremal lattice.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical ComplexConjugate Matrix
variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame} {x y z : E4}

namespace DoubleStack
variable {P : DoubleStack D b} {ξ w p : E4} {s t a c : ℝ}

theorem aligned_plane (hx : P.aligned x) (hy : P.aligned y) (hp : p ∈ binaryPlane x y) :
    P.aligned p := by
  obtain ⟨i,j,rfl⟩ := hp
  exact aligned_add (aligned_mul hx i) (aligned_mul hy j)

theorem aligned_lower (hu : 2 ≤ u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hp : P.τ = 0) (hx : P.aligned x) (hn : x ≠ 0) : 1-u^2/16 ≤ ‖x‖^2 := by
  by_contra! hl
  have he := P.short_cancel hu ht hg hp hx.1 hn hl 0
  rw [hx.2,← two_mul] at he
  exact (mul_ne_zero two_ne_zero (show P.seq x false 0 ≠ 0 from phase4_nz _ _)) he

theorem aligned_basis (hu : 2 ≤ u) (hu6 : u^2 ≤ 6) (ht : X.TranslationBounded)
    (hg : X.UnitGap) (hp : P.τ = 0)
    (h1 : P.aligned (x+y)) (h2 : P.aligned (x-y))
    (hlo : 0 < gramTwo x y) (hhi : gramTwo x y < 3*(1-u^2/16)/16) :
    ∃ p q, binaryPlane p q = binaryPlane (x+y) (x-y) ∧
      P.aligned p ∧ P.aligned q ∧ ∃ a c, P.signal p a ∧ P.signal q c := by
  have he : gramTwo (x+y) (x-y) = 4*gramTwo x y := by
    rw [gramTwo,gramTwo,norm_add_sq_real,norm_sub_sq_real,inner_add_left,
      inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      real_inner_comm x y]
    ring
  have hr : 0 < 1-u^2/16 := by linarith only [hu6]
  have hlow : ∀ z ∈ binaryPlane (x+y) (x-y), z ≠ 0 → Real.sqrt (1-u^2/16) ≤ ‖z‖ :=
    fun z hz hn => Real.sqrt_le_iff.mpr ⟨norm_nonneg _,
      aligned_lower hu ht hg hp (aligned_plane h1 h2 hz) hn⟩
  obtain ⟨p,q,hspan,he',hp0,hq0,hle,ha⟩ :=
    binary_reduce (Real.sqrt_pos.mpr hr) (by rw [he]; positivity) hlow
  have hap := aligned_plane h1 h2 (show p ∈ binaryPlane (x+y) (x-y) from by
    rw [← hspan]; exact ⟨1,0,by simp⟩)
  have haq := aligned_plane h1 h2 (show q ∈ binaryPlane (x+y) (x-y) from by
    rw [← hspan]; exact ⟨0,1,by simp⟩)
  obtain ⟨hl1,hl2⟩ := reduced_sign_bounds hu hu6 (aligned_lower hu ht hg hp hap hp0) hle ha
    (by rw [he',he]; linarith only [hhi])
  obtain ⟨s,hs⟩ := P.aligned_signal hu ht hg hp hap hp0 hl1
  obtain ⟨t,ht'⟩ := P.aligned_signal hu ht hg hp haq hq0 hl2
  exact ⟨p,q,hspan,hap,haq,s,t,hs,ht'⟩

def sumSeq (P : DoubleStack D b) (z : E4) : SeqC :=
  fun n => P.seq z false n + P.seq z true n

theorem aligned_adjacent (hu : 0 < u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hp : P.τ = 0) (hw : Wave (P.sumSeq z) t)
    (hz : z ∈ spectrum3 D.v b) (hx : P.signal x s) (he : P.aligned x)
    (hn : z+x ≠ 0) : 1 ≤ ‖raiseMode D.v (u/2) (z+x) (t+s)‖ := by
  by_contra! hl
  obtain ⟨hd,hr⟩ := adjacent_test hu ht hg hz hx hn hl
  rw [delta,hp,mul_zero,he.2] at hd
  apply not_le_of_gt hr
  apply wave_exclude hd
  have hscale := wave_scale (c := P.seq x false 0) (phase4_nz _ _) (wave_mod (r := s) hw)
  simpa only [sumSeq,mul_add,mul_assoc] using hscale

theorem central_min (hu : 2 ≤ u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hp : P.τ = 0) (h : NormalIndex D.v x y z ξ)
    (hx : P.signal x a) (hy : P.signal y c) (ha : P.aligned x) (hc : P.aligned y)
    (hw : w ∈ shortSet (modeBasis D.v (u/2) x y z a c t))
    (he : ⟪ξ,w⟫_ℝ = 0) : False := by
  obtain ⟨i,j,k,hk⟩ := h.split hw.1
  rw [he,zero_smul,add_zero] at hk
  let p := (i:ℝ) • x + (j:ℝ) • y
  have hal : P.aligned p := aligned_add (aligned_mul ha i) (aligned_mul hc j)
  have hs := signal_center hx hy i j k
  rw [hk] at hw
  have hsign := short_signal hu ht hg hs hw.2.1 hw.2.2
  have hf := P.phase_factor p ((i:ℝ)*a+(j:ℝ)*c + (-(k:ℝ)))
  rw [hsign,hal.2,delta,hp,mul_zero,neg_zero,mul_neg_one] at hf
  simp only [freq,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one] at hf
  have hn : P.seq p false 0 ≠ 0 := phase4_nz _ _
  exact hn (by linear_combination hf / 2)

theorem coincident_min (hu : 2 ≤ u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hp : P.τ = 0) (h : NormalIndex D.v x y z ξ) (hξ : ‖ξ‖ < 2)
    (hx : P.signal x a) (hy : P.signal y c) (ha : P.aligned x) (hc : P.aligned y)
    (hz : z ∈ spectrum3 D.v b) (hw : Wave (P.sumSeq z) t) :
    MinLength (orbit4 (modeBasis D.v (u/2) x y z a c t)) 1 := by
  have near (w) (hw' : w ∈ orbit4 (modeBasis D.v (u/2) x y z a c t))
      (he : ⟪ξ,w⟫_ℝ = 1) : 1 ≤ ‖w‖ := by
    obtain ⟨p,s,hs,hp',rfl⟩ := adjacent_signal h hx hy hw' he
    exact aligned_adjacent (by linarith only [hu]) ht hg hp hw hz hs
      (aligned_plane ha hc hp') (h.off hp')
  refine ⟨one_pos,fun w hm hn => ?_⟩
  by_contra! hl
  rcases h.small hξ hm hl with he|he|he
  · exact central_min hu ht hg hp h hx hy ha hc ⟨hm,hn,hl⟩ he
  · exact (not_lt_of_ge (near w hm he)) hl
  · have hh := near (-w) (orbit4_neg hm) (by rw [inner_neg_right,he,neg_neg])
    rw [norm_neg] at hh
    exact (not_lt_of_ge hh) hl

end DoubleStack
end FourierGaps
