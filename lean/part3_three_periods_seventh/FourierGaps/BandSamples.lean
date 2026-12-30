-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Band

/-!
# Evaluating a band kernel at integers
Version 1.00. Modulation keeps the support of the correcting window inside
the gap. The resulting sum vanishes at every evaluation index.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate ContDiff Classical

theorem band_shift (φ : 𝓢(ℝ,ℂ)) (m n : ℤ) :
    bandKernel φ ((m:ℂ)-n) = (𝓕 φ) ((n-m:ℤ):ℝ) := by
  rw [bandKernel,SchwartzMap.fourier_coe,Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [smul_eq_mul,Real.inner_apply,freq]
  rw [mul_comm (φ s)]
  congr 2
  push_cast
  ring

theorem modulated (φ : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport φ) (z : ℂ) :
    ∃ ψ : 𝓢(ℝ,ℂ), HasCompactSupport ψ ∧ tsupport ψ ⊆ tsupport φ ∧
      ∀ x : ℝ, (𝓕 ψ) x = bandKernel φ (z-x) := by
  let f (s : ℝ) := φ s * freq s z
  have hs : tsupport f ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro s h
    apply subset_tsupport
    exact left_ne_zero_of_mul h
  have hk : HasCompactSupport f := IsCompact.of_isClosed_subset hc.isCompact (isClosed_tsupport f) hs
  have hd : ContDiff ℝ ∞ f := by
    have he : ContDiff ℝ ∞ (fun s => freq s z) := by
      have h : ContDiff ℝ ∞ (fun s : ℝ => (s:ℂ)) := Complex.ofRealCLM.contDiff
      exact ((contDiff_const.mul h).mul contDiff_const).cexp
    exact (φ.smooth ⊤).mul he
  let ψ : 𝓢(ℝ,ℂ) := HasCompactSupport.toSchwartzMap hk hd
  refine ⟨ψ,hk,hs,fun x => ?_⟩
  rw [SchwartzMap.fourier_coe,Real.fourier_eq',bandKernel]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have he : ψ s = φ s * freq s z := rfl
  simp only [he,freq,smul_eq_mul,Real.inner_apply]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem arc_samples {a : SeqC} {d : ℝ} (h : Arc d a) {φ ψ : 𝓢(ℝ,ℂ)}
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Set.Ioo d (1-d))
    (he : ∀ k : ℤ, (𝓕 φ) (k:ℝ) + (𝓕 ψ) (k:ℝ) = if k = 0 then 1 else 0)
    (m : ℤ) : interpolate φ a m = a m := by
  obtain ⟨η,hη,hη',hη''⟩ := modulated ψ hc (m:ℂ)
  have hz := h.2 η hη (hη'.trans hs)
  have hsum : HasSum (fun n : ℤ => if n = m then a m else 0) (a m) :=
    hasSum_ite_eq m (a m)
  refine HasSum.tsum_eq ?_
  simpa only [sub_zero] using (hsum.sub hz).congr_fun (g := fun n =>
    a n * bandKernel φ ((m:ℂ)-n)) (by
      intro n
      simp only [hη'',Complex.ofReal_intCast,band_shift]
      have hw := he (n-m)
      by_cases hm : n = m
      · subst n
        rw [ite_eq_left rfl]
        rw [ite_eq_left (sub_self m)] at hw
        linear_combination (a m) * hw
      · rw [ite_eq_right hm]
        rw [ite_eq_right (sub_ne_zero.mpr hm)] at hw
        linear_combination (a n) * hw)

end FourierGaps.Line
