-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

namespace Line

theorem double_phase_sharp {a b : SeqC} {H δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (ha : ∀ n, ‖a n‖ = 1) (hb : ∀ n, ‖b n‖ = 1)
    (hg : DoubleGap H δ a b) (hH : H ≤ 1) (hr : 1/2 < H) :
    ∃ t, |t| ≤ 1-H ∧ (∀ n, a n = a 0 * freq t (n:ℂ)) ∧ ∀ n, b n = b 0 * freq t (n:ℂ) := by
  obtain ⟨r, hr₁, hr₂⟩ := exists_between (show 1-H < 1/2 by linarith only [hr])
  obtain ⟨t, ht, hat, hbt⟩ := double_phase hd hd' ha hb hg hH hr₁ hr₂
  refine ⟨t, ?_, hat, hbt⟩
  by_contra! h
  obtain ⟨q, hq₁, hq₂⟩ := exists_between h
  have ht' : |t| < 1/2 := ht.trans_lt hr₂
  obtain ⟨s, hs, has, _⟩ := double_phase hd hd' ha hb hg hH hq₁ (hq₂.trans ht')
  have ha0 : a 0 ≠ 0 := norm_pos_iff.mp (by rw [ha 0]; exact zero_lt_one)
  have he := mul_left_cancel₀ ha0 ((hat 1).symm.trans (has 1))
  have hint : ∃ k : ℤ, t - s = (k : ℝ) := by
    rw [← exp_two_pi_I_mul_real_eq_one_iff, Complex.ofReal_sub, mul_sub,
      Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    simpa only [freq, Int.cast_one, mul_one] using he
  obtain ⟨k, hk⟩ := hint
  have hkabs : |(k : ℝ)| < 1 := by
    rw [← hk, sub_eq_add_neg]
    refine (abs_add_le t (-s)).trans_lt ?_
    rw [abs_neg]
    linarith only [ht', hs, hq₂]
  have hklt : |k| < 1 := by exact_mod_cast hkabs
  have hk0 : k = 0 := by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hklt
    omega
  rw [hk0, Int.cast_zero] at hk
  rw [sub_eq_zero.mp hk] at hq₂
  exact (not_lt_of_ge hs) hq₂

end Line

open D4GaussianOptimality Line

/-- Section 8.2, with the physical spectral parameter β = -q t. The two
sequences share one frequency, with no slack in the closed bound. -/
theorem DoubleStack.phase_bound {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    (P : DoubleStack D b) {x : E4} (hu : 2 ≤ u)
    (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hp : 0 < P.τ) (hx : x ∈ spectrum3 D.v b) (hn : x ≠ 0) (hr : ‖x‖^2 < 1-u^2/16) :
    ∃ β : ℝ, |β| ≤ u/2 - Real.sqrt (1 - ‖x‖^2) ∧
      ∀ i n, P.seq x i n = P.seq x i 0 * freq (-β / (u/2)) (n : ℂ) := by
  have hu0 : 0 < u := by linarith only [hu]
  have hq := half_pos hu0
  obtain ⟨hr',hs,hs'⟩ := DoubleStack.cutoff hu hr
  obtain ⟨t,ht',ha,hb⟩ := double_phase_sharp (mul_pos hq hp) (P.delta_lt hu0)
    (P.seq_unit x false) (P.seq_unit x true) (P.gap hu0 ht hg hx hn hr') hs' hs
  refine ⟨-(u/2 * t), ?_, ?_⟩
  · rw [abs_neg, abs_mul, abs_of_pos hq]
    refine (mul_le_mul_of_nonneg_left ht' hq.le).trans_eq ?_
    rw [DoubleStack.radius, mul_sub, mul_one, mul_div_cancel₀ _ hq.ne']
  · rw [neg_neg, mul_div_cancel_left₀ _ hq.ne']
    intro i n
    cases i
    · exact ha n
    · exact hb n

end FourierGaps
