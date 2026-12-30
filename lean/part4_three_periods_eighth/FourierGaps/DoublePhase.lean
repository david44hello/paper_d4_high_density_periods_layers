-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.DoubleArc
public import FourierGaps.DoubleSamples
public import FourierGaps.DoubleUnique
public import FourierGaps.DoubleCancel
public import FourierGaps.DoubleScale
public import FourierGaps.DoubleStack

/-!
# Two shifted grids have the same phase increment
Version 1.00. The common interpolant has constant modulus on both sequences
of samples. Its growth rate also bounds the frequency of the resulting mode.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical ComplexConjugate Matrix
variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame} {x y z : E4}

namespace Line
theorem slope_bound {F : ℂ → ℂ} {t r : ℝ} (hf : Growth r F)
    (he : ∀ z, F z = F 0 * freq t z) (hu : ‖F 0‖ = 1) : |t| ≤ r := by
  obtain ⟨_,C,hC,hb⟩ := hf
  have hl (x : ℝ) : -2*Real.pi*t*x ≤ Real.log C + 2*Real.pi*r*|x| := by
    have h := hb (⟨0,x⟩ : ℂ)
    rw [he _,norm_mul,hu,one_mul,norm_freq] at h
    rw [← Real.exp_le_exp,Real.exp_add,Real.exp_log hC]
    exact h
  have hle (a : ℝ) (h : ∀ x : ℝ, 0 < x → a*x ≤ Real.log C) : a ≤ 0 := by
    by_contra! ha
    let x := (|Real.log C|+1)/a
    have hh := h x (by unfold x; positivity)
    rw [show a*x = |Real.log C|+1 by unfold x; field_simp] at hh
    linarith only [hh,le_abs_self (Real.log C)]
  have h₁ := hle (2*Real.pi*(-t-r)) (by
    intro x hx
    have h := hl x
    rw [abs_of_pos hx] at h
    linarith only [h])
  have h₂ := hle (2*Real.pi*(t-r)) (by
    intro x hx
    have h := hl (-x)
    rw [abs_neg,abs_of_pos hx] at h
    linarith only [h])
  have hp : 0 < 2 * Real.pi := by positivity
  exact abs_le.mpr ⟨by linarith only [nonpos_of_mul_nonpos_right h₁ hp],
    by linarith only [nonpos_of_mul_nonpos_right h₂ hp]⟩

theorem double_phase {a b : SeqC} {H δ r : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (ha : ∀ n, ‖a n‖ = 1) (hb : ∀ n, ‖b n‖ = 1)
    (hg : DoubleGap H δ a b) (hH : H ≤ 1) (hr : 1-H < r) (hr' : r < 1/2) :
    ∃ t, |t| ≤ r ∧ (∀ n, a n = a 0 * freq t (n:ℂ)) ∧ ∀ n, b n = b 0 * freq t (n:ℂ) := by
  obtain ⟨ha',hb'⟩ := double_arcs hd hd' (fun n => (ha n).le) (fun n => (hb n).le) hg
  obtain ⟨F,hf,hf1,hf2⟩ := double_samples (by linarith only [hr,hr']) hH hr hr' ha' hb' hg
  have hr0 : 0 ≤ r := (sub_nonneg.mpr hH).trans hr.le
  have hu := double_unit hd hd' hr0 hr' hf (fun n => by rw [hf1,ha])
    (fun n => by rw [hf2,norm_neg,hb])
  obtain ⟨t,ht⟩ := phase_log hr0 hf hu
  have hf0 := hf1 0
  have hf0' := hf2 0
  rw [Int.cast_zero] at hf0
  rw [Int.cast_zero,zero_add,ht] at hf0'
  refine ⟨t,slope_bound hf ht (by rw [hf0,ha]),fun n => by rw [← hf1,ht,hf0],fun n => ?_⟩
  apply neg_injective
  rw [← hf2,ht,← neg_mul,← hf0',freq,freq,freq,mul_add,Complex.exp_add]
  ring
end Line

namespace DoubleStack
variable (P : DoubleStack D b)

def radius (u : ℝ) (x : E4) := Real.sqrt (1-‖x‖^2)/(u/2)

theorem gap (hu : 0 < u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hx : x ∈ spectrum3 D.v b) (hn : x ≠ 0) (hr : ‖x‖ < 1) :
    DoubleGap (radius u x) P.delta (P.seq x false) (P.seq x true) := by
  have hz := double_scale P.e (half_pos hu) P.heights (D.weighted hu ht hg hx.1 hn hr)
  simp only [Stack.mode,P.fixed,modeAt,ite_eq_left hx] at hz
  exact hz

theorem cutoff (hu : 2 ≤ u) (hr : ‖x‖^2 < 1-u^2/16) :
    ‖x‖ < 1 ∧ 1/2 < radius u x ∧ radius u x ≤ 1 := by
  have hp : 0 < u/2 := by linarith only [hu]
  unfold radius
  refine ⟨by nlinarith only [hr,sq_nonneg u],(lt_div_iff₀ hp).mpr
    (Real.lt_sqrt_of_sq_lt (by linarith only [hr])), (div_le_iff₀ hp).mpr ?_⟩
  rw [one_mul]
  exact Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith only [hu,sq_nonneg ‖x‖]⟩

theorem short_cancel (hu : 2 ≤ u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hp : P.τ = 0) (hx : x ∈ spectrum3 D.v b) (hn : x ≠ 0) (hr : ‖x‖^2 < 1-u^2/16) :
    ∀ n, P.seq x false n + P.seq x true n = 0 := by
  obtain ⟨hr',hs,_⟩ := cutoff hu hr
  have hh := P.gap (by linarith only [hu]) ht hg hx hn hr'
  rw [delta,hp,mul_zero] at hh
  exact double_cancel hs hh

theorem short_coherent (hu : 2 ≤ u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hp : 0 < P.τ) (hx : x ∈ spectrum3 D.v b) (hn : x ≠ 0) (hr : ‖x‖^2 < 1-u^2/16) :
    P.coherent x := by
  have hu0 : 0 < u := by linarith only [hu]
  obtain ⟨hr',hs,hs'⟩ := cutoff hu hr
  obtain ⟨r,hr₁,hr₂⟩ := exists_between (show 1-radius u x < 1/2 by linarith only [hs])
  obtain ⟨t,_,ha,hb⟩ := double_phase (mul_pos (half_pos hu0) hp) (P.delta_lt hu0)
    (P.seq_unit x false) (P.seq_unit x true) (P.gap hu0 ht hg hx hn hr') hs' hr₁ hr₂
  exact ⟨hx,t,ha,hb⟩

end DoubleStack
end FourierGaps
