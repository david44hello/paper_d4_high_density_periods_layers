-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineAsymptotics
public import FourierGaps.OuterEstimate
public import FourierGaps.CombLiouville
public import FourierGaps.CombZeros
public import FourierGaps.Stack

/-!
# Exact gaps on the real line
Version 1.00. A gap of radius strictly larger than half the density forces
exactly one occurrence at each point of a translated arithmetic progression.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Line FourierTransform
open scoped InnerProductSpace SchwartzMap Classical

theorem exact_comb {I : Type} {p : I → ℝ} {ρ b : ℝ} (hr : 0 < ρ) (hb : ρ/2 < b)
    (ht : LineTB p) (hg : heightGap p (fun _ => 1) ρ b) : Comb ρ p := by
  obtain ⟨W,hw,hc⟩ := window_exists (half_pos hr) hb
  have hi : Nonempty I := by
    by_contra! h
    obtain ⟨φ,hφ,hs,h0,_⟩ := W.test 0
    have hz := (hg φ hφ (hs.trans (Set.Icc_subset_Ioo (neg_lt_neg hc) hc))).tsum_eq
    rw [h0,mul_one,tsum_empty] at hz
    exact (Complex.ofReal_ne_zero.mpr hr.ne') hz.symm
  obtain ⟨f,hf⟩ := entire_line W hc ht hg
  obtain ⟨hs,A,G,C,ha,hC,hg',hG⟩ := leading_exp W ht hr hf
  have hrate : Real.pi * ρ < 2 * Real.pi * W.a := by
    linarith only [mul_lt_mul_of_pos_left hw Real.pi_pos]
  have he := comb_liouville hf.hol hf.mirror hs (outer_estimate hr hrate hC hg' hG)
  refine comb_of_exponential hr ha f he ?_ hf.double hi
  intro x
  rw [hf.zeros]
  simp [eq_comm]

theorem Stack.single_heights {X : Config} {u : ℝ} (D : Stack X u)
    (hu : 0 < u) (hu' : u < 2) (ht : X.TranslationBounded) (hg : X.UnitGap) :
    Comb u D.height :=
  exact_comb hu (by linarith only [hu'] : u/2 < 1) (D.bounded ht) (D.unweighted hu ht hg)

end FourierGaps
