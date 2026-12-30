-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Wave

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

namespace Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

private theorem wave_test {a : SeqC} {t H : ℝ}
    (hw : Wave a t) (hh : |t| < H) :
    ∃ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ ∧
      tsupport φ ⊆ Set.Ioo (-H) H ∧
      ¬ HasSum (fun n : ℤ => a n * (𝓕 φ) (n : ℝ)) 0 := by
  obtain ⟨φ, hc, hs, hn⟩ := hw (H - |t|) (sub_pos.mpr hh)
  have hlo : -H ≤ t - (H - |t|) := by
    linarith only [neg_le_abs t]
  have hhi : t + (H - |t|) ≤ H := by
    linarith only [le_abs_self t]
  exact ⟨φ, hc, hs.trans (Set.Ioo_subset_Ioo hlo hhi), hn⟩

private theorem wave_elim {f g u : SeqC} {r : ℂ}
    (hr : r ≠ 0) (p q : ℂ) (hf : HasSum f 0) (hg : HasSum g 0)
    (he : ∀ n : ℤ, p * f n - q * g n = r * u n) :
    HasSum u 0 := by
  have hs := HasSum.const_smul r⁻¹
    ((HasSum.const_smul p hf).sub (HasSum.const_smul q hg))
  simp only [smul_zero, sub_zero] at hs
  refine hs.congr_fun ?_
  intro n
  change u n = r⁻¹ • (p • f n - q • g n)
  simp only [smul_eq_mul]
  rw [he n, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]

theorem wave_pair {a b : SeqC} {H K t δ : ℝ} {A B C D : ℂ}
    (hg : DoubleGap H δ (fun n => A * a n) (fun n => B * b n))
    (hk : DoubleGap K δ (fun n => C * a n) (fun n => D * b n))
    (ht : joint a b t) (hh : |t| < H) (hl : |t| < K) :
    A * D = C * B := by
  by_contra hne
  have hd : A * D - C * B ≠ 0 := sub_ne_zero.mpr hne
  have hm : |t| < min H K := lt_min hh hl
  have hH : min H K ≤ H := min_le_left H K
  have hK : min H K ≤ K := min_le_right H K
  have hsep (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ Set.Ioo (-(min H K)) (min H K)) :
      HasSum (fun n : ℤ => a n * (𝓕 φ) (n : ℝ)) 0 ∧
      HasSum (fun n : ℤ => b n * (𝓕 φ) ((n : ℝ) + δ)) 0 := by
    have hg' := hg φ hc (hs.trans (Set.Ioo_subset_Ioo (neg_le_neg hH) hH))
    have hk' := hk φ hc (hs.trans (Set.Ioo_subset_Ioo (neg_le_neg hK) hK))
    constructor
    · refine wave_elim hd D B hg' hk' ?_
      intro n
      ring
    · refine wave_elim hd A C hk' hg' ?_
      intro n
      ring
  rcases ht with ha | hb
  · obtain ⟨φ, hc, hs, hn⟩ := wave_test ha hm
    exact hn (hsep φ hc hs).1
  · obtain ⟨φ, hc, hs, hn⟩ := wave_test hb hm
    obtain ⟨ψ, hψc, hψs, hψ⟩ := modulated φ hc (δ : ℂ)
    have hz := (hsep ψ hψc (hψs.trans hs)).2
    apply hn
    refine hz.congr_fun ?_
    intro n
    have he : (δ : ℂ) - (((n : ℝ) + δ : ℝ) : ℂ) =
        ((0 : ℤ) : ℂ) - (n : ℂ) := by
      push_cast
      ring
    rw [hψ, he, band_shift φ 0 n, sub_zero]

theorem wave_exclude {a b : SeqC} {H t : ℝ}
    (hg : DoubleGap H 0 a b) (ht : Wave (fun n => a n + b n) t) :
    H ≤ |t| := by
  refine le_of_not_gt fun hh => ?_
  obtain ⟨φ, hc, hs, hn⟩ := wave_test ht hh
  apply hn
  simpa only [add_zero, add_mul] using hg φ hc hs

end Line
end FourierGaps

end
end
