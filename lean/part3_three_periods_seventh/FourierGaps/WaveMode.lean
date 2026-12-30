-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Wave
import all FourierGaps.DoubleSign
import all FourierGaps.HeightDensity

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

namespace Line

open MeasureTheory FourierTransform
open scoped Topology SchwartzMap Classical

theorem wave_mod {a : SeqC} {t r : ℝ} (ht : Wave a t) :
    Wave (fun n => freq r (n : ℂ) * a n) (t + r) := by
  intro ε hε
  obtain ⟨φ, _, hs, hφ⟩ := ht ε hε
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ r φ
  have hpre : tsupport ψ ⊆ (fun x : ℝ => x - r) ⁻¹' tsupport φ := by
    have hcont : Continuous (fun x : ℝ => x - r) :=
      continuous_id.sub continuous_const
    refine closure_minimal ?_ ((isClosed_tsupport φ).preimage hcont)
    intro x hx
    change (SchwartzMap.compSubConstCLM ℂ r φ) x ≠ 0 at hx
    rw [SchwartzMap.compSubConstCLM_apply] at hx
    change x - r ∈ tsupport φ
    exact subset_tsupport φ hx
  have hψs : tsupport ψ ⊆ Set.Ioo (t + r - ε) (t + r + ε) := by
    intro x hx
    have hx' : t - ε < x - r ∧ x - r < t + ε := hs (hpre hx)
    exact ⟨by linarith only [hx'.1], by linarith only [hx'.2]⟩
  have hψc : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport ψ)
      (hψs.trans Set.Ioo_subset_Icc_self)
  refine ⟨ψ, hψc, hψs, ?_⟩
  intro hsum
  apply hφ
  refine hsum.congr_fun ?_
  intro n
  have hcancel : freq r (n : ℂ) * verticalPhase r (n : ℝ) = 1 := by
    unfold freq verticalPhase
    rw [Complex.ofReal_intCast, ← Complex.exp_add, ← Complex.exp_zero]
    apply congrArg Complex.exp
    ring
  change a n * (𝓕 φ) (n : ℝ) =
    freq r (n : ℂ) * a n * (𝓕 ψ) (n : ℝ)
  dsimp only [ψ]
  rw [height_fourier_translate, mul_mul_mul_comm (freq r (n : ℂ)) (a n),
    hcancel, one_mul]

theorem wave_mode {a : SeqC} {t : ℝ} (hn : a 0 ≠ 0)
    (h : ∀ n, a n = a 0 * freq t (n : ℂ)) :
    Wave a t := by
  have h0 : Wave (fun _ : ℤ => a 0) 0 := by
    intro ε hε
    obtain ⟨φ, hc, hs, hφ, hz⟩ :=
      double_test (H := ε) (t := 0) (by rwa [abs_zero])
    refine ⟨φ, hc, ?_, ?_⟩
    · rwa [zero_sub, zero_add]
    · intro hsum
      have hp : (∑' n : ℤ, (𝓕 φ) (n : ℝ)) = 1 := by
        simpa only [freq, Complex.ofReal_zero, mul_zero, zero_mul,
          Complex.exp_zero, mul_one] using
          (double_poisson φ 0 hz).symm.trans hφ
      have he : (∑' n : ℤ, a 0 * (𝓕 φ) (n : ℝ)) = 0 :=
        hsum.tsum_eq
      rw [tsum_mul_left, hp, mul_one] at he
      exact hn he
  have ha : a = fun n : ℤ => freq t (n : ℂ) * a 0 := by
    funext n
    exact (h n).trans (mul_comm _ _)
  rw [ha]
  simpa only [zero_add] using (wave_mod (r := t) h0)

end Line
end FourierGaps

end
end
