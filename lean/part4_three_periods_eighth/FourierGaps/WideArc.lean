-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Band
public import FourierGaps.BandWindow
public import FourierGaps.CardinalWindow
public import FourierGaps.BandSamples

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

namespace Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

theorem arc_nonnegative {a : SeqC} {d : ℝ} (h : Arc d a)
    (hne : ∃ n, a n ≠ 0) : 0 ≤ d := by
  apply le_of_not_gt
  intro hd
  let r : ℝ := min (1 / 4) (-d / 2)
  have hr : 0 < r := by
    unfold r
    exact lt_min (by norm_num) (by linarith only [hd])
  have hr₁ : r ≤ 1 / 4 := min_le_left _ _
  have hr₂ : r ≤ -d / 2 := min_le_right _ _
  have hs : r < 1 / 2 := by
    linarith only [hr₁]
  obtain ⟨φ, ψ, hφ, hcψ, hsψ, heψ⟩ :=
    arc_window (d := 0) (r := r) le_rfl hr hs
  have hcφ : HasCompactSupport φ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport φ) hφ
  have hφd : tsupport φ ⊆ Set.Ioo d (1 - d) := by
    intro t ht
    obtain ⟨hl, hu⟩ := hφ ht
    exact ⟨by linarith only [hl, hr₂, hd],
      by linarith only [hu, hr₁, hd]⟩
  have hψd : tsupport ψ ⊆ Set.Ioo d (1 - d) := by
    intro t ht
    obtain ⟨hl, hu⟩ := hsψ ht
    exact ⟨hd.trans hl, by linarith only [hu, hd]⟩
  obtain ⟨n, hn⟩ := hne
  have hsample : interpolate φ a (n : ℂ) = a n :=
    arc_samples (φ := φ) (ψ := ψ) h hcψ hψd
      (window_cardinal (r := r) (φ := φ) (ψ := ψ) hs hφ heψ) n
  obtain ⟨η, hcη, hsη, heη⟩ := modulated φ hcφ (n : ℂ)
  have hz := h.2 η hcη (hsη.trans hφd)
  apply hn
  rw [← hsample]
  simpa only [interpolate, heη, Complex.ofReal_intCast] using hz.tsum_eq

end Line
end FourierGaps
