-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Wave
import all FourierGaps.HeightDensity

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

namespace Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

theorem double_translate {a b : SeqC} {H t δ s : ℝ} {A B : ℂ}
    (hg : DoubleGap H δ (fun n => A * freq s (n:ℂ) * a n)
      (fun n => B * freq s (n:ℂ) * b n))
    (ht : |t+s| < H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ φ : 𝓢(ℝ,ℂ), HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo (t-ε) (t+ε) →
      HasSum (fun n : ℤ => A * a n * (𝓕 φ) (n:ℝ) +
        (B * freq (-δ) (s:ℂ)) * b n * (𝓕 φ) ((n:ℝ)+δ)) 0 := by
  obtain ⟨ε, hε, hε'⟩ := exists_between (sub_pos.mpr ht)
  refine ⟨ε, hε, ?_⟩
  intro φ _ hφs
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ s φ
  have hψs : tsupport ψ ⊆ Set.Icc (t + s - ε) (t + s + ε) := by
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    change (SchwartzMap.compSubConstCLM ℂ s φ) x ≠ 0 at hx
    rw [SchwartzMap.compSubConstCLM_apply] at hx
    have hx' : x - s ∈ tsupport φ := subset_tsupport φ hx
    obtain ⟨hl, hu⟩ := hφs hx'
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  have hψc : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport ψ) hψs
  have hlo : -H < t + s - ε := by
    linarith only [hε', neg_le_abs (t + s)]
  have hhi : t + s + ε < H := by
    linarith only [hε', le_abs_self (t + s)]
  have hterm (n : ℤ) (d : ℝ) (c z : ℂ) :
      (c * freq (-d) (s : ℂ)) * z * (𝓕 φ) ((n : ℝ) + d) =
        c * freq s (n : ℂ) * z * (𝓕 ψ) ((n : ℝ) + d) := by
    have hp : freq s (n : ℂ) * verticalPhase s ((n : ℝ) + d) =
        freq (-d) (s : ℂ) := by
      unfold freq verticalPhase
      rw [← Complex.exp_add]
      apply congrArg Complex.exp
      push_cast
      ring
    dsimp only [ψ]
    rw [height_fourier_translate, ← hp]
    ring
  refine (hg ψ hψc (hψs.trans (Set.Icc_subset_Ioo hlo hhi))).congr_fun ?_
  intro n
  have h₀ : A * a n * (𝓕 φ) (n : ℝ) =
      A * freq s (n : ℂ) * a n * (𝓕 ψ) (n : ℝ) := by
    simpa [freq] using hterm n 0 A (a n)
  exact congrArg₂ (fun x y : ℂ => x + y) h₀ (hterm n δ B (b n))

theorem wave_separate {a b : SeqC} {t δ ε η : ℝ} {A B C D : ℂ}
    (he : 0 < ε) (hh : 0 < η) (ht : joint a b t)
    (h1 : ∀ φ : 𝓢(ℝ,ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (t-ε) (t+ε) →
      HasSum (fun n : ℤ => A * a n * (𝓕 φ) (n:ℝ) + B * b n * (𝓕 φ) ((n:ℝ)+δ)) 0)
    (h2 : ∀ φ : 𝓢(ℝ,ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (t-η) (t+η) →
      HasSum (fun n : ℤ => C * a n * (𝓕 φ) (n:ℝ) + D * b n * (𝓕 φ) ((n:ℝ)+δ)) 0) :
    A * D = C * B := by
  by_contra hne
  have hd : A * D - C * B ≠ 0 := sub_ne_zero.mpr hne
  have hlin {p q f : SeqC} (x y : ℂ)
      (hp : HasSum p 0) (hq : HasSum q 0)
      (heq : ∀ n : ℤ, x * p n - y * q n = (A * D - C * B) * f n) :
      HasSum f 0 := by
    have hs := HasSum.const_smul (A * D - C * B)⁻¹
      ((HasSum.const_smul x hp).sub (HasSum.const_smul y hq))
    simp only [smul_zero, sub_zero] at hs
    refine hs.congr_fun ?_
    intro n
    change f n = (A * D - C * B)⁻¹ • (x • p n - y • q n)
    simp only [smul_eq_mul]
    rw [heq n, inv_mul_cancel_left₀ hd]
  have hsub (r : ℝ) (hr : min ε η ≤ r) :
      Set.Ioo (t - min ε η) (t + min ε η) ⊆ Set.Ioo (t - r) (t + r) :=
    Set.Ioo_subset_Ioo (by linarith only [hr]) (by linarith only [hr])
  have hsep (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ Set.Ioo (t - min ε η) (t + min ε η)) :
      HasSum (fun n : ℤ => a n * (𝓕 φ) (n : ℝ)) 0 ∧
      HasSum (fun n : ℤ => b n * (𝓕 φ) ((n : ℝ) + δ)) 0 := by
    have hp := h1 φ hc (hs.trans (hsub ε (min_le_left ε η)))
    have hq := h2 φ hc (hs.trans (hsub η (min_le_right ε η)))
    constructor
    · refine hlin D B hp hq ?_
      intro n
      ring
    · refine hlin A C hq hp ?_
      intro n
      ring
  have hr : 0 < min ε η := lt_min he hh
  rcases ht with ha | hb
  · obtain ⟨φ, hc, hs, hn⟩ := ha (min ε η) hr
    exact hn (hsep φ hc hs).1
  · obtain ⟨φ, hc, hs, hn⟩ := hb (min ε η) hr
    obtain ⟨ψ, hψc, hψs, hψ⟩ := modulated φ hc (δ : ℂ)
    have hz := (hsep ψ hψc (hψs.trans hs)).2
    apply hn
    refine hz.congr_fun ?_
    intro n
    have heq : (δ : ℂ) - (((n : ℝ) + δ : ℝ) : ℂ) =
        ((0 : ℤ) : ℂ) - (n : ℂ) := by
      push_cast
      ring
    rw [hψ, heq, band_shift φ 0 n, sub_zero]

end Line
end FourierGaps

end
end
