-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.TwinPoles
public import FourierGaps.TwinCosine
public import FourierGaps.TwinIndex
public import FourierGaps.TwinRoots
public import FourierGaps.TwinRates

/-!
# Two height progressions from one weighted gap
Version 1.00. The real zeros are counted with their full multiplicity. A zero
offset represents two different occurrences at every point of one progression.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

variable {I : Type} {p : I → ℝ} {u h : ℝ} {w : I → ℂ}
  {f G A B E : ℂ → ℂ} {a b : ℝ}

theorem weighted_cosine (W V : Window) (hu : 2 ≤ u)
    (hW : W.c < 1) (hV : V.c < h) (hv : V.a < W.a) (hr : u < W.a + 2*V.a)
    (ht : LineTB p) (hw : ∀ i, ‖w i‖ = 1)
    (hg : heightGap p (fun _ => 1) u 1) (hg' : heightGap p w 0 h)
    (hf : Solution p (fun z => field W p z - spin u) f) :
    ∃ c C : ℂ, c ≠ 0 ∧ ∀ z, f z = c * Complex.exp (-spin u*z) +
      conj c * Complex.exp (spin u*z) + C := by
  have hu0 : 0 < u := by linarith only [hu]
  obtain ⟨hs,c,g,K,hc,hK,he,hgK⟩ := leading_exp (ρ := u) W ht hu0 hf
  obtain ⟨hf1,hf2⟩ := leading_growth (u := u) (f := f) (c := c) (G := g)
    (mul_pos (by positivity) W.pos) hK he hgK
  obtain ⟨G,hG,hclear⟩ := quad_extend W V ht hw hf
  have hstrip := quad_strip W V ht hw hG
    (middle_bound hf.hol hf.mirror hs (mul_pos Real.pi_pos hu0) hf1) hclear
  have hp (z : ℂ) (hz : z ∈ upper) : clear p z := by
    intro i hi
    change 0 < z.im at hz
    simp [hi] at hz
  have hn (z : ℂ) (hz : z ∈ upper) :
      LowerMirror G z = f z * (weighted V p w z *
      weighted V p (fun i => conj (w i)) z - (field W p z - 2*spin u) ^ 2) := by
    have hm : clear p (conj z) := by
      intro i hi
      have he' := congrArg (fun z : ℂ => conj z) hi
      exact hp z hz i (by simpa using he')
    have hm' : conj (weighted V p w (conj z)) = weighted V p (fun i => conj (w i)) z := by
      rw [← weighted_mirror V ht hw hV hg' (conj z),starRingEnd_self_apply,starRingEnd_self_apply]
    rw [LowerMirror,hclear _ hm,map_mul,hf.mirror,map_sub,map_mul,map_pow,hm',
      weighted_mirror V ht hw hV hg', field_mirror W ht hW hg, mul_comm (weighted V _ _ _)]
  have iden := dual_growth W V hu hW hv hr ht hw hf1 hf2 hG hstrip
    (fun z hz => hclear z (hp z hz)) hn
  obtain ⟨C,hC⟩ := quad_cosine hu0 hf.hol hf.ode
    (fun z hz => hclear z (hp z hz)) hn iden
  exact ⟨c,C,hc,hC⟩

theorem twin_heights (hu : 2 ≤ u) (hh : h ≤ 1) (hs : u-1 < 2*h)
    (ht : LineTB p) (hw : ∀ i, ‖w i‖ = 1)
    (hg : heightGap p (fun _ => 1) u 1) (hg' : heightGap p w 0 h) :
    Twins (u/2) p := by
  have hu0 : 0 < u := by linarith only [hu]
  obtain ⟨W,V,hW,hV,hv,hr⟩ := twin_windows hu hh hs
  have hi : Nonempty I := by
    by_contra! h
    obtain ⟨φ,hφ,hsub,h0,_⟩ := W.test 0
    have hz := (hg φ hφ (hsub.trans (Set.Icc_subset_Ioo (neg_lt_neg hW) hW))).tsum_eq
    rw [h0,mul_one,tsum_empty] at hz
    exact (Complex.ofReal_ne_zero.mpr hu0.ne') hz.symm
  obtain ⟨i⟩ := hi
  obtain ⟨f,hf⟩ := entire_line W hW ht hg
  obtain ⟨c,C,hc,he⟩ := weighted_cosine W V hu hW hV hv hr ht hw hg hg' hf
  have hz (x : ℝ) : f x = 0 ↔ ∃ j, x = p j := by
    rw [hf.zeros]
    simp only [Complex.ofReal_inj]
  obtain ⟨τ,hτ,hτ',hm,hd⟩ := twin_roots hu0 hc he ((hz (p i)).mpr ⟨i,rfl⟩)
  refine twin_index (half_pos hu0) hτ hτ' (fun x => (hz x).symm.trans (hm x)) ?_
  intro x hx
  obtain ⟨S,hS⟩ := fiber_exists ht x
  have he' := (hz x).mpr hx
  obtain ⟨h1,h2⟩ := hf.count (u := u) W ht he' hS
  refine ⟨S,hS,?_⟩
  split
  · rename_i hzero
    have hder := (hd x he').mpr hzero
    exact h2 hder (waves_simple_or_double hu0 hc he _ hder)
  · rename_i hn
    exact h1 (mt (hd x he').mp hn)

end FourierGaps.Line
