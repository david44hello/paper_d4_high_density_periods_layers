-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Line FourierTransform
open scoped SchwartzMap Classical

namespace DoubleStack

variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame} {x : E4}
variable (P : DoubleStack D b)

theorem aligned_signal (hu : 2 ≤ u) (ht : X.TranslationBounded) (hg : X.UnitGap) (hp : P.τ = 0)
    (hx : P.aligned x) (hn : x ≠ 0) (hr : ‖x‖^2 < 1-(u/2)^2/16) :
    ∃ s, P.signal x s := by
  have hu0 : 0 < u := by linarith only [hu]
  have hq : 0 < u/2 := half_pos hu0
  have hx1 : ‖x‖ < 1 := by
    nlinarith only [hr, sq_nonneg (u/2)]
  have hrad : 1/4 < radius u x := by
    unfold radius
    exact (lt_div_iff₀ hq).mpr
      (Real.lt_sqrt_of_sq_lt (by linarith only [hr]))
  have heq : P.seq x true = P.seq x false := funext hx.2
  have hd := P.gap hu0 ht hg hx.1 hn hx1
  rw [delta, hp, mul_zero, heq] at hd
  obtain ⟨H, hlo, hhi⟩ := exists_between
    (lt_min hrad (by norm_num : (1 : ℝ)/4 < 1/2))
  have hle : H ≤ radius u x := hhi.le.trans (min_le_left _ _)
  have hsingle : heightGap (fun n : ℤ => 0 + (n : ℝ)/1) (P.seq x false) 0 H := by
    intro φ hc hs
    have hz := hd φ hc (hs.trans (Set.Ioo_subset_Ioo (neg_le_neg hle) hle))
    have hsum := HasSum.const_smul (2 : ℂ)⁻¹ hz
    rw [smul_zero] at hsum
    rw [Complex.ofReal_zero, zero_mul]
    refine hsum.congr_fun ?_
    intro n
    change P.seq x false n * (𝓕 φ) (0 + (n : ℝ)/1) =
      (2 : ℂ)⁻¹ • (P.seq x false n * (𝓕 φ) (n : ℝ) +
        P.seq x false n * (𝓕 φ) ((n : ℝ) + 0))
    rw [div_one, zero_add, add_zero, smul_eq_mul, ← two_mul,
      ← mul_assoc (2 : ℂ)⁻¹ (2 : ℂ), inv_mul_cancel₀ two_ne_zero, one_mul]
  have harc := height_arc (P.seq x false) (fun n => (P.seq_unit x false n).le)
    1 0 H zero_lt_one hsingle
  rw [div_one] at harc
  have hunit (n : ℤ) : ‖freq (1/2) (n : ℂ) * P.seq x false n‖ = 1 := by
    rw [norm_mul, norm_freq, Complex.intCast_im, mul_zero,
      Real.exp_zero, one_mul, P.seq_unit]
  obtain ⟨t, hmode⟩ := harc.character (by linarith only [hlo]) hunit
  refine ⟨t-1/2, hx.1, ?_⟩
  intro n i
  have hi : P.seq x i = P.seq x false := by
    cases i
    · rfl
    · exact heq
  rw [hi]
  have he : freq (1/2) (n : ℂ) * P.seq x false n =
      P.seq x false 0 * freq t (n : ℂ) := by
    simpa only [Int.cast_zero, freq, mul_zero, Complex.exp_zero, one_mul]
      using hmode n
  have hne : freq (1/2) (n : ℂ) ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ hne
  rw [he, mul_left_comm (freq (1/2) (n : ℂ)), ← freq_add,
    show (1 : ℝ)/2 + (t-1/2) = t by ring]

end DoubleStack
end FourierGaps

end
end
