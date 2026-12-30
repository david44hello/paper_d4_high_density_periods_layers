-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Adjacent
public import FourierGaps.CentralEqual
public import FourierGaps.LongSpacing

/-!
# The last frequency on distinct height grids
Version 1.00. Every candidate frequency gives an extremal sign kernel.
Uniqueness of the next slice forces any two candidates to agree modulo one.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical ComplexConjugate Matrix
variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame} {x y z : E4}

namespace DoubleStack
variable {P : DoubleStack D b} {a c s t : ℝ} {ξ w : E4}

def WaveKernel (P : DoubleStack D b) (x y z ξ : E4) (a c t : ℝ) (d : Basis4) : Prop :=
  LinearIndependent ℝ d ∧ vol4 d = 1/2 ∧ MinLength (orbit4 d) 1 ∧ ξ ∈ dual4 d ∧
  orbit4 d ⊆ orbit4 (modeBasis D.v (u/2) x y z a c t) ∧
  (∀ w, ⟪ξ,w⟫_ℝ = 0 → (w ∈ orbit4 d ↔
      w ∈ orbit4 (modeBasis D.v (u/2) x y z a c t) ∧ phase4 P.offset w = 1)) ∧
  (raiseMode D.v (u/2) z t ∈ orbit4 d ∨
    raiseMode D.v (u/2) z t + (u/2) • D.v ∈ orbit4 d)

theorem wave_kernel (hu : 2 ≤ u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hp : 0 < P.τ) (hn : NormalFrame D.v ![x,y,z]) (hv : covol ![x,y,z] = 1/(2*u))
    (h : NormalIndex D.v x y z ξ) (hξ : ‖ξ‖ < 2)
    (hx : P.signal x a) (hy : P.signal y c) (hz : z ∈ spectrum3 D.v b)
    (hw : joint (P.seq z false) (P.seq z true) t) :
    ∃ d, P.WaveKernel x y z ξ a c t d := by
  obtain ⟨r,hr⟩ := wave_sign hu ht hg h hξ hx hy hz hw
  have hu0 : 0 < u := by linarith only [hu]
  obtain ⟨ha,d,hd,hv',hm,he⟩ := adjusted_kernel hn hu0 hv hr
  let B := modeBasis D.v (u/2) x y z a c t
  have hsub : orbit4 d ⊆ orbit4 B := fun _ hh => ((he _).mp hh).1
  have hdual : ξ ∈ dual4 d := by
    intro i
    obtain ⟨m,hh⟩ := hsub (orbit4_mem d i)
    rw [← hh]
    exact ⟨m 3,h.index _ _ _ _ _⟩
  refine ⟨d,hd,hv',hm,hdual,hsub,fun w h0 => ?_,?_⟩
  · rw [he,phase4_adjust _ _ _ _ h0]
  have hz' : raiseMode D.v (u/2) z t ∈ orbit4 B := orbit4_mem B 3
  have hq : (u/2) • D.v ∈ orbit4 B := orbit4_mem B 0
  have hφ := ha _ hq
  have hφ' := hφ.resolve_left (by
    rw [phase4_adjust _ _ _ _ (by rw [real_inner_smul_right,h.1,mul_zero])]
    exact vertical_ne hu0 hp)
  rcases ha _ hz' with h1|h1
  · exact Or.inl ((he _).mpr ⟨hz',h1⟩)
  · exact Or.inr ((he _).mpr ⟨orbit4_add hz' hq,
      by rw [phase4_right_add,h1,hφ',neg_mul_neg,mul_one]⟩)

theorem WaveKernel.unique {d e : Basis4}
    (hf : P.WaveKernel x y z ξ a c t d) (hg : P.WaveKernel x y z ξ a c s e)
    (hu : 0 < u) (hn : NormalFrame D.v ![x,y,z]) (h : NormalIndex D.v x y z ξ)
    (hξ : ‖ξ‖ < 2) : ∃ k : ℤ, t-s = k := by
  obtain ⟨hi,hv,hm,hd,_,he,hz⟩ := hf
  obtain ⟨hi',hv',hm',hd',hsub,he',_⟩ := hg
  have hsame := next_section hi hi' hm hm' hv hv' h.nonzero hξ hd hd' (by
    intro w hw
    rw [he w hw,he' w hw]
    exact and_congr ⟨fun h' => h.change s h' hw,fun h' => h.change t h' hw⟩ Iff.rfl)
  apply mode_unique (a := a) (c := c) hn (half_pos hu)
  rw [hsame] at hz
  rcases hz with hz|hz
  · exact hsub hz
  · have hv0 : (u/2) • D.v ∈ orbit4 (modeBasis D.v (u/2) x y z a c s) :=
      orbit4_mem _ 0
    simpa only [add_sub_cancel_right] using orbit4_sub (hsub hz) hv0

theorem final_paired (hu : 2 ≤ u) (hu6 : u^2 ≤ 6) (ht : X.TranslationBounded)
    (hg : X.UnitGap) (hp : 0 < P.τ)
    (r : ReducedThree D.v u (reciprocal D.v b) x y z)
    (hx : P.signal x a) (hy : P.signal y c) (hz : z ∈ spectrum3 D.v b) : P.coherent z := by
  rcases lt_or_ge (‖z‖^2) (1-u^2/16) with hl|hl
  · exact P.short_coherent hu ht hg hp hz (r.normal.2.1.ne_zero 2) hl
  obtain ⟨ξ,h,hξ,_⟩ := r.long hu hu6 hl
  refine ⟨hz,joint_single (P.seq_unit z false) (P.seq_unit z true) ?_⟩
  intro t s ht' hs'
  have hk := wave_kernel (t := t) hu ht hg hp r.normal r.volume h hξ hx hy hz
  obtain ⟨d,hd⟩ := hk ht'
  obtain ⟨e,he⟩ := wave_kernel hu ht hg hp r.normal r.volume h hξ hx hy hz hs'
  exact hd.unique he (by linarith only [hu]) r.normal h hξ

end DoubleStack
end FourierGaps
