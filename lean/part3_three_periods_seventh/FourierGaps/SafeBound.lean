-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Twin

@[expose] public section
noncomputable section
namespace FourierGaps.Line

set_option autoImplicit false

theorem weighted_safe {I : Type} {p : I → ℝ} {w : I → ℂ} (W : Window)
    (ht : LineTB p) (hw : ∀ i, ‖w i‖ = 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, |z.im| ≤ 2 → (∀ i, δ ≤ ‖z - (p i : ℂ)‖) →
      ‖weighted W p w z‖ ≤ B := by
  obtain ⟨B, hB, hk⟩ := W.K_strip 2 (by norm_num)
  obtain ⟨C, hC, hweights⟩ := ht.weights
  let A := B / δ ^ 2 + B
  have hA : 0 < A := by
    unfold A
    positivity
  refine ⟨A * C, mul_pos hA hC, fun z hz hsep => ?_⟩
  obtain ⟨hs, hle⟩ := hweights z.re
  have hp (i : I) :
      ‖w i * W.K (z - (p i : ℂ))‖ ≤ A * (1 + (p i - z.re) ^ 2)⁻¹ := by
    have hne : z - (p i : ℂ) ≠ 0 :=
      norm_pos_iff.mp (hd.trans_le (hsep i))
    have him : -2 ≤ (z - (p i : ℂ)).im := by
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact (abs_le.mp hz).1
    have hb := hk (z - (p i : ℂ)) hne him
    have h0 : ‖W.K (z - (p i : ℂ))‖ ≤ B / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hd.le (hsep i) 2) (norm_nonneg _)).trans hb
    have hr : (p i - z.re) ^ 2 ≤ ‖z - (p i : ℂ)‖ ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _)
        (Complex.abs_re_le_norm (z - (p i : ℂ))) 2
      rw [sq_abs, Complex.sub_re, Complex.ofReal_re, sub_sq_comm z.re (p i)] at h
      exact h
    rw [norm_mul, hw i, one_mul, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), mul_add, mul_one]
    exact add_le_add h0 ((mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans hb)
  have hsum : Summable (fun i => w i * W.K (z - (p i : ℂ))) :=
    Summable.of_norm_bounded (hs.mul_left A) hp
  rw [weighted]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans
    ((hsum.norm.tsum_le_tsum hp (hs.mul_left A)).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hle hA.le

end FourierGaps.Line
