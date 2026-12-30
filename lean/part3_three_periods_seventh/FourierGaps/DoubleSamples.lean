-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.DoubleGap

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

namespace Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap Classical

private theorem double_samples_hasSum {b : SeqC} {d : ℝ} (hb : Arc d b)
    {φ ψ : 𝓢(ℝ,ℂ)} (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Set.Ioo d (1-d))
    (he : ∀ k : ℤ, (𝓕 φ) (k:ℝ) + (𝓕 ψ) (k:ℝ) = if k = 0 then 1 else 0)
    (n : ℤ) :
    HasSum (fun j : ℤ => b j * bandKernel φ ((n:ℂ)-j)) (b n) := by
  obtain ⟨η,hcη,hsη,heη⟩ := modulated ψ hc (n:ℂ)
  have hz := hb.2 η hcη (hsη.trans hs)
  have hsum : HasSum (fun j : ℤ => if j = n then b n else 0) (b n) :=
    hasSum_ite_eq n (b n)
  have hsplit (j : ℤ) :
      (if j = n then b n else 0) =
        b j * bandKernel φ ((n:ℂ)-j) + b j * (𝓕 η) (j:ℝ) := by
    rw [heη, Complex.ofReal_intCast, ← mul_add, band_shift, band_shift, he]
    by_cases hj : j = n
    · subst j
      simp
    · rw [ite_eq_right hj, ite_eq_right (sub_ne_zero.mpr hj), mul_zero]
  have ht := hsum.sub hz
  rw [sub_zero] at ht
  refine ht.congr_fun ?_
  intro j
  simp only [hsplit j, add_sub_cancel_right]

theorem double_samples {a b : SeqC} {H δ r : ℝ} (hh : 1/2 < H) (hh' : H ≤ 1)
    (hr : 1-H < r) (hr' : r < 1/2)
    (ha : Arc (1-H) a) (hb : Arc (1-H) b) (hg : DoubleGap H δ a b) :
    ∃ F, Growth r F ∧ (∀ n : ℤ, F n = a n) ∧ ∀ n : ℤ, F ((n:ℂ)+δ) = -b n := by
  have hd : 0 ≤ 1-H := sub_nonneg.mpr hh'
  obtain ⟨φ,ψ,hφ,hcψ,hsψ,hw⟩ := arc_window hd hr hr'
  have hcard := window_cardinal (r := r) (φ := φ) (ψ := ψ) hr' hφ hw
  have hcφ : HasCompactSupport φ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport φ) hφ
  have hrH : r < H := hr'.trans hh
  have hsφ : tsupport φ ⊆ Set.Ioo (-H) H := by
    intro t ht
    obtain ⟨hl,hu⟩ := hφ ht
    exact ⟨lt_of_lt_of_le (neg_lt_neg hrH) hl, lt_of_le_of_lt hu hrH⟩
  refine ⟨Line.interpolate φ a, interpolate_growth (hd.trans_lt hr) hφ ha.1,
    arc_samples ha hcψ hsψ hcard, ?_⟩
  intro n
  have hB := double_samples_hasSum (φ := φ) (ψ := ψ) hb hcψ hsψ hcard n
  obtain ⟨η,hcη,hsη,heη⟩ := modulated φ hcφ ((n:ℂ)+δ)
  have hz := hg η hcη (hsη.trans hsφ)
  have hA := hz.sub hB
  rw [zero_sub] at hA
  have hshift (j : ℤ) :
      (n:ℂ) + δ - ((j:ℂ) + δ) = (n:ℂ) - j := by
    ring
  unfold interpolate
  refine HasSum.tsum_eq ?_
  refine hA.congr_fun ?_
  intro j
  simp only [heη, Complex.ofReal_add, Complex.ofReal_intCast, hshift,
    add_sub_cancel_right]

end Line
end FourierGaps
