-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.DoubleGap
public import Mathlib.Analysis.Fourier.PoissonSummation

@[expose] public section
noncomputable section
namespace FourierGaps.Line

set_option autoImplicit false

open MeasureTheory Filter
open scoped FourierTransform SchwartzMap ContDiff Classical

private theorem double_test {H t : ℝ} (ht : |t| < H) :
    ∃ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ ∧
      tsupport φ ⊆ Set.Ioo (-H) H ∧ φ t = 1 ∧
      ∀ n : ℤ, n ≠ 0 → φ (t + (n : ℝ)) = 0 := by
  have hm : 0 < min 1 (H - |t|) :=
    lt_min zero_lt_one (sub_pos.mpr ht)
  obtain ⟨r, hr, hrm⟩ := exists_between hm
  obtain ⟨W, _, hc⟩ := window_exists hr hrm
  have hc1 : W.c < 1 := lt_of_lt_of_le hc (min_le_left _ _)
  have hcH : W.c < H - |t| := lt_of_lt_of_le hc (min_le_right _ _)
  obtain ⟨ψ, _, hψs, hψ0, _⟩ := W.test 0
  let φ : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ t ψ
  have hφs : tsupport φ ⊆ Set.Icc (t - W.c) (t + W.c) := by
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    change (SchwartzMap.compSubConstCLM ℂ t ψ) x ≠ 0 at hx
    rw [SchwartzMap.compSubConstCLM_apply] at hx
    have hx' : x - t ∈ tsupport ψ := subset_tsupport ψ hx
    obtain ⟨hl, hu⟩ := hψs hx'
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  have hφc : HasCompactSupport φ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport φ) hφs
  have hlo : -H < t - W.c := by
    linarith only [hcH, neg_le_abs t]
  have hhi : t + W.c < H := by
    linarith only [hcH, le_abs_self t]
  refine ⟨φ, hφc, hφs.trans (Set.Icc_subset_Ioo hlo hhi), ?_, ?_⟩
  · simp only [φ, SchwartzMap.compSubConstCLM_apply, sub_self, hψ0]
  · intro n hn
    dsimp only [φ]
    rw [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_left]
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have hn' : 1 ≤ |(n : ℝ)| := by
      exact_mod_cast Int.one_le_abs hn
    have hle : |(n : ℝ)| ≤ W.c := abs_le.mpr (hψs hx)
    exact (not_le_of_gt hc1) (hn'.trans hle)

private theorem double_modulation (φ : 𝓢(ℝ, ℂ))
    (hc : HasCompactSupport φ) (δ : ℝ) :
    ∃ ψ : 𝓢(ℝ, ℂ),
      (∀ x : ℝ, ψ x = freq (-δ) (x : ℂ) * φ x) ∧
      ∀ ξ : ℝ, (𝓕 ψ) ξ = (𝓕 φ) (ξ + δ) := by
  let m (x : ℝ) := freq (-δ) (x : ℂ)
  have hm : ContDiff ℝ ∞ m := by
    have hx : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) :=
      Complex.ofRealCLM.contDiff
    unfold m freq
    exact (contDiff_const.mul hx).cexp
  have hk : HasCompactSupport (m * (φ : ℝ → ℂ)) := hc.mul_left
  let ψ : 𝓢(ℝ, ℂ) :=
    HasCompactSupport.toSchwartzMap hk (hm.mul (φ.smooth ⊤))
  have he (x : ℝ) : ψ x = freq (-δ) (x : ℂ) * φ x := rfl
  refine ⟨ψ, he, fun ξ => ?_⟩
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_eq', Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [he, freq, smul_eq_mul, Real.inner_apply]
  rw [← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
  apply congrArg (fun z : ℂ => Complex.exp z * φ x)
  push_cast
  ring

private theorem double_poisson (f : 𝓢(ℝ, ℂ)) (t : ℝ)
    (hz : ∀ n : ℤ, n ≠ 0 → f (t + (n : ℝ)) = 0) :
    f t = ∑' n : ℤ, (𝓕 f) (n : ℝ) * freq t (n : ℂ) := by
  have hp := SchwartzMap.tsum_eq_tsum_fourier f t
  rw [tsum_eq_single (0 : ℤ) hz, Int.cast_zero, add_zero] at hp
  refine hp.trans ?_
  refine tsum_congr fun n => ?_
  simp only [AddCircle.fourier_coe_apply, freq, Complex.ofReal_one, div_one]
  rw [mul_right_comm _ (n:ℂ) (t:ℂ)]

theorem double_sign {a b : SeqC} {H δ t : ℝ}
    (hg : DoubleGap H δ a b)
    (ha : ∀ n, a n = a 0 * freq t (n : ℂ))
    (hb : ∀ n, b n = b 0 * freq t (n : ℂ))
    (ht : |t| < H) : a 0 + b 0 * freq (-δ) (t : ℂ) = 0 := by
  obtain ⟨φ, hc, hs, hφ, hz⟩ := double_test ht
  obtain ⟨ψ, hψ, hshift⟩ := double_modulation φ hc δ
  -- Apply Poisson summation to both progressions together.
  let f : 𝓢(ℝ, ℂ) := a 0 • φ + b 0 • ψ
  have hf (x : ℝ) : f x = a 0 * φ x + b 0 * ψ x := rfl
  have hfz (n : ℤ) (hn : n ≠ 0) : f (t + (n : ℝ)) = 0 := by
    simp only [hf, hψ, hz n hn, mul_zero, add_zero]
  have hF (x : ℝ) :
      (𝓕 f) x = a 0 * (𝓕 φ) x + b 0 * (𝓕 φ) (x + δ) := by
    dsimp only [f]
    rw [FourierTransform.fourier_add, FourierTransform.fourier_smul,
      FourierTransform.fourier_smul]
    change a 0 * (𝓕 φ) x + b 0 * (𝓕 ψ) x = _
    rw [hshift x]
  calc
    a 0 + b 0 * freq (-δ) (t : ℂ) = f t := by
      simp only [hf, hψ, hφ, mul_one]
    _ = ∑' n : ℤ, (𝓕 f) (n : ℝ) * freq t (n : ℂ) :=
      double_poisson f t hfz
    _ = ∑' n : ℤ, (a n * (𝓕 φ) (n : ℝ) +
        b n * (𝓕 φ) ((n : ℝ) + δ)) := by
      refine tsum_congr fun n => ?_
      rw [hF, ha n, hb n]
      ring
    _ = 0 := (hg φ hc hs).tsum_eq

end FourierGaps.Line
