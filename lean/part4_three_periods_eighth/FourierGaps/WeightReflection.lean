-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Twin

@[expose] public section
noncomputable section
namespace FourierGaps.Line

set_option autoImplicit false

open FourierTransform
open scoped SchwartzMap ComplexConjugate Classical

theorem weighted_sum {I : Type} {p : I → ℝ} {w : I → ℂ} (W : Window)
    (ht : LineTB p) (hw : ∀ i, ‖w i‖ = 1) (z : ℂ) :
    Summable (fun i => w i * W.K (z-p i)) := by
  apply Summable.of_norm
  simpa only [norm_mul, hw, one_mul] using (field_sum W ht z).norm

private theorem weighted_reflection {I : Type} {p : I → ℝ} {w : I → ℂ}
    {ρ h : ℝ} (W : Window) (ht : LineTB p) (hw : ∀ i, ‖w i‖ = 1)
    (hh : W.c < h) (hg : heightGap p w ρ h) (z : ℂ) :
    conj (weighted W p (fun i => conj (w i)) (conj z)) =
      weighted W p w z - 2 * spin ρ := by
  obtain ⟨φ, hφ, hr, h0, he⟩ := W.test z
  have hf := (hg φ hφ (hr.trans (Set.Icc_subset_Ioo (neg_lt_neg hh) hh))).tsum_eq
  rw [h0, mul_one] at hf
  have hs := weighted_sum W ht hw z
  have hs' : Summable (fun i => conj (conj (w i) * W.K (conj z - p i))) := by
    apply Summable.of_norm
    simpa only [Complex.norm_conj, norm_mul] using (weighted_sum W ht hw (conj z)).norm
  have hd (i : I) :
      w i * W.K (z - p i) - conj (conj (w i) * W.K (conj z - p i)) =
        2 * Real.pi * Complex.I * (w i * (𝓕 φ) (p i)) := by
    have hk := W.K_reflect (z - p i)
    rw [map_sub, Complex.conj_ofReal] at hk
    rw [map_mul, starRingEnd_self_apply, ← mul_sub, hk, he (p i), mul_left_comm]
  have hdif : weighted W p w z - conj (weighted W p (fun i => conj (w i)) (conj z)) =
      2 * spin ρ := by
    unfold weighted spin
    rw [Complex.conj_tsum, ← hs.tsum_sub hs', tsum_congr hd, tsum_mul_left, hf]
    ring
  rw [← hdif, sub_sub_cancel]

theorem weighted_mirror {I : Type} {p : I → ℝ} {w : I → ℂ} {h : ℝ} (W : Window)
    (ht : LineTB p) (hw : ∀ i, ‖w i‖ = 1) (hh : W.c < h)
    (hg : heightGap p w 0 h) (z : ℂ) :
    conj (weighted W p (fun i => conj (w i)) (conj z)) = weighted W p w z := by
  simpa only [spin, Complex.ofReal_zero, mul_zero, sub_zero] using
    (weighted_reflection W ht hw hh hg z)

theorem field_mirror {I : Type} {p : I → ℝ} {ρ h : ℝ} (W : Window)
    (ht : LineTB p) (hh : W.c < h) (hg : heightGap p (fun _ => 1) ρ h) (z : ℂ) :
    conj (field W p (conj z)) = field W p z - 2 * spin ρ := by
  simpa only [weighted, field, map_one, one_mul] using
    (weighted_reflection (w := fun _ : I => (1 : ℂ)) W ht
      (fun _ => norm_one) hh hg z)

theorem weighted_upper {I : Type} {p : I → ℝ} {w : I → ℂ} (W : Window)
    (ht : LineTB p) (hw : ∀ i, ‖w i‖ = 1) :
    UpBound (-(2*Real.pi*W.a)) (weighted W p w) := by
  obtain ⟨B, hB, hk⟩ := W.K_upper
  obtain ⟨C, hC, hweights⟩ := ht.weights
  refine ⟨B*C, mul_pos hB hC, fun z hz => ?_⟩
  have hs := weighted_sum W ht hw z
  obtain ⟨hs', hle⟩ := hweights z.re
  let a := B * Real.exp (-(2*Real.pi*W.a) * z.im)
  have ha : 0 ≤ a := mul_nonneg hB.le (Real.exp_pos _).le
  have hp (i : I) : ‖w i * W.K (z-p i)‖ ≤ a * (1+(p i-z.re)^2)⁻¹ := by
    have hi : (z-p i).im = z.im := by
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    have hb := hk (z-p i) (by
      rw [hi]
      exact zero_lt_one.trans_le hz)
    rw [hi, neg_mul, neg_mul] at hb
    rw [norm_mul, hw i, one_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans hb
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hi,
      Complex.sub_re, Complex.ofReal_re]
    nlinarith only [hz]
  unfold weighted
  refine (norm_tsum_le_tsum_norm hs.norm).trans
    ((hs.norm.tsum_le_tsum hp (hs'.mul_left a)).trans ?_)
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hle ha).trans_eq (by unfold a; ring)

end FourierGaps.Line
