-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.DoubleGap

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

namespace Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

theorem double_cancel {a b : SeqC} {H : ℝ} (hh : 1/2 < H)
    (hg : DoubleGap H 0 a b) :
    ∀ n, a n + b n = 0 := by
  -- Choose d so that both cardinal windows fit inside the gap.
  let d : ℝ := max 0 (1 - H)
  have hd : 0 ≤ d := le_max_left _ _
  have hdH : 1 - H ≤ d := le_max_right _ _
  have hd' : d < 1 / 2 := by
    unfold d
    exact max_lt (by norm_num) (by linarith only [hh])
  obtain ⟨r, hdr, hr⟩ := exists_between hd'
  obtain ⟨φ, ψ, hφ, hcψ, hψ, hw⟩ := arc_window hd hdr hr
  have hcφ : HasCompactSupport φ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport φ) hφ
  have hφH : tsupport φ ⊆ Set.Ioo (-H) H := by
    intro t ht
    obtain ⟨hl, hu⟩ := hφ ht
    exact ⟨lt_of_lt_of_le (neg_lt_neg (hr.trans hh)) hl,
      lt_of_le_of_lt hu (hr.trans hh)⟩
  have hψH : tsupport ψ ⊆ Set.Ioo (-H) H := by
    intro t ht
    obtain ⟨hl, hu⟩ := hψ ht
    exact ⟨by linarith only [hl, hd, hh],
      by linarith only [hu, hdH]⟩
  intro m
  -- Modulation moves the cardinal sample to m.
  have htest (f : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport f)
      (hs : tsupport f ⊆ Set.Ioo (-H) H) :
      HasSum (fun n : ℤ =>
        (a n + b n) * (𝓕 f) ((n - m : ℤ) : ℝ)) 0 := by
    obtain ⟨η, hcη, hsη, heη⟩ := modulated f hc (m : ℂ)
    simpa only [add_zero, heη, Complex.ofReal_intCast, band_shift, add_mul]
      using hg η hcη (hsη.trans hs)
  have hz := (htest φ hcφ hφH).add (htest ψ hcψ hψH)
  rw [add_zero] at hz
  have hsum : HasSum (fun n : ℤ => if n = m then a m + b m else 0)
      (a m + b m) :=
    hasSum_ite_eq m (a m + b m)
  refine hsum.unique (hz.congr_fun ?_)
  intro n
  simp only [← mul_add, window_cardinal hr hφ hw, sub_eq_zero]
  by_cases hnm : n = m
  · subst n
    simp
  · simp only [ite_eq_right hnm, mul_zero]

end Line
end FourierGaps
