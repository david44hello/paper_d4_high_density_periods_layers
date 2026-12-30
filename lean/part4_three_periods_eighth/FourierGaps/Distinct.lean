-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.WaveKernel
public import FourierGaps.ModeDual
public import FourierGaps.CosetDual
public import FourierGaps.StackImage

/-!
# Classification for distinct heights
Version 1.00. All three generators now have paired modes. The two translates
exhaust the dual of the sign kernel, so the original occurrences form a checkerboard.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical ComplexConjugate Matrix
variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame} {x y z : E4}

namespace DoubleStack
variable (P : DoubleStack D b)

include P in
theorem labels_eq (r : ReducedThree D.v u (reciprocal D.v b) x y z) :
    spectrum3 D.v b = Set.range (shift ![x,y,z]) := by
  rw [r.same.2,(reciprocal_frame P.normal).2.2.1]

include P in
theorem label_triple (r : ReducedThree D.v u (reciprocal D.v b) x y z) :
    x ∈ spectrum3 D.v b ∧ y ∈ spectrum3 D.v b ∧ z ∈ spectrum3 D.v b := by
  rw [P.labels_eq r]
  exact ⟨LayerFrame.mem _ 0,LayerFrame.mem _ 1,LayerFrame.mem _ 2⟩

theorem distinct (hu : 2 ≤ u) (hu6 : u^2 ≤ 6)
    (ht : X.TranslationBounded) (hg : X.UnitGap) (hp : 0 < P.τ)
    (r : ReducedThree D.v u (reciprocal D.v b) x y z) : X.Rigid := by
  have hu0 : 0 < u := by linarith only [hu]
  obtain ⟨h1,h2,h3⟩ := P.label_triple r
  obtain ⟨a,hx⟩ := coherent_signal (P.short_coherent hu ht hg hp h1
    (r.normal.2.1.ne_zero 0) r.first)
  obtain ⟨c,hy⟩ := coherent_signal (P.short_coherent hu ht hg hp h2
    (r.normal.2.1.ne_zero 1) r.second)
  obtain ⟨t,hz⟩ := coherent_signal (final_paired hu hu6 ht hg hp r hx hy h3)
  let B := modeBasis D.v (u/2) x y z a c t
  have hshort (w) (hw : w ∈ shortSet B) : phase4 P.offset w = -1 := by
    obtain ⟨p,s,hs,rfl⟩ := signal_full hx hy hz hw.1
    exact short_signal hu ht hg hs hw.2.1 hw.2.2
  obtain ⟨hall,d,hd,hv,hm,he⟩ := adjusted_kernel r.normal hu0 r.volume hshort
  obtain ⟨hiB,hvB⟩ := mode_quarter r.normal hu0 r.volume a c t
  obtain ⟨w,hw⟩ := quarter_short hiB hvB
  have hdual := coset_dual he hall ⟨w,hw.1,hshort w hw⟩
  have hr := P.orbit_pair hu0 (a := B) (orbit4_mem B 0) (mode_step hu0 hx hy hz)
    (P.mode_horizontal a c t (P.labels_eq r))
  refine rigid_of_dual (P.pair_injective hu0 hp) hd hm hv.le (a := P.point 0 false) ?_
  apply Set.ext
  intro p
  have hh : p ∈ Set.range X.pos ↔ p-P.point 0 false ∈ dual4 d := by
    rw [hr,hdual,offset,sub_sub_sub_cancel_right]
  rw [hh]
  constructor
  · exact fun h => ⟨_,h,add_sub_cancel _ _⟩
  · rintro ⟨u,hu,rfl⟩
    rwa [add_sub_cancel_left]

end DoubleStack
end FourierGaps
