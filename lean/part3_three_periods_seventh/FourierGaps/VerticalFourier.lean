-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Slices

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open MeasureTheory FourierTransform
open scoped InnerProductSpace SchwartzMap ENNReal

theorem vertical_test (φ : 𝓢(ℝ, ℂ)) (hs : tsupport φ ⊆ Set.Ioo (-1) 1) (h : ℝ) :
    (∫ t in Set.Icc (-1 : ℝ) 1, verticalPhase t h * φ t) = (𝓕 φ) h := by
  calc
    _ = ∫ t : ℝ, verticalPhase t h * φ t := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      have hφ : φ t = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hm
        exact ht ⟨(hs hm).1.le, (hs hm).2.le⟩
      rw [hφ, mul_zero]
    _ = _ := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [verticalPhase, smul_eq_mul, Real.inner_apply]
      congr 2
      push_cast
      ring

set_option maxHeartbeats 600000 in
theorem vertical_integer (k : ℤ) :
    (∫ t in Set.Icc (-1 : ℝ) 1, Complex.exp (Real.pi * Complex.I * (t : ℂ) * (k : ℂ))) =
      if k = 0 then 2 else 0 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  by_cases hk : k = 0
  · subst k
    norm_num [intervalIntegral.integral_const, Complex.real_smul]
  rw [ite_eq_right hk]
  let c : ℂ := Real.pi * Complex.I * (k : ℂ)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hk)
  have harg (t : ℝ) :
      Real.pi * Complex.I * (t : ℂ) * (k : ℂ) = c * (t : ℂ) := by
    dsimp only [c]
    ring
  simp_rw [harg]
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
        (Complex.exp (c * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    simpa only [mul_div_cancel_right₀ _ hc] using (h1.cexp).div_const c
  have hint : IntervalIntegrable
      (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume (-1) 1 :=
    (Continuous.cexp (by fun_prop)).intervalIntegrable (-1) 1
  have hperiod : Complex.exp c = Complex.exp (-c) := by
    calc
      Complex.exp c =
          Complex.exp (-c + (k : ℂ) * (2 * Real.pi * Complex.I)) := by
        congr 1
        dsimp only [c]
        ring
      _ = Complex.exp (-c) := by
        rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one,
    hperiod, sub_self]

set_option maxHeartbeats 600000 in
theorem vertical_average {ι : Type} (f : ι → ℂ) (k : ι → ℤ) (hf : Summable f) :
    (∫ t in Set.Icc (-1 : ℝ) 1,
      ∑' j, Complex.exp (Real.pi * Complex.I * (t : ℂ) * (k j : ℂ)) * f j) =
      2 * ∑' j, if k j = 0 then f j else 0 := by
  classical
  let S : Set ι := Function.support f
  let _ : Countable S := hf.countable_support.to_subtype
  let μ : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  let F (j : ι) (t : ℝ) : ℂ :=
    Complex.exp (Real.pi * Complex.I * (t : ℂ) * (k j : ℂ)) * f j
  have hrestrict (g : ι → ℂ) (hg : ∀ j : ι, f j = 0 → g j = 0) :
      (∑' j : S, g j.val) = ∑' j : ι, g j := by
    refine tsum_subtype_eq_of_support_subset (s := S) (f := g) ?_
    intro j hj
    exact fun hz => hj (hg j hz)
  have hmeas (j : S) : AEStronglyMeasurable (F j.val) μ := by
    have hcont : Continuous (F j.val) := by
      dsimp only [F]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hnorm (j : S) (t : ℝ) : ‖F j.val t‖ = ‖f j.val‖ := by
    have heq :
        Real.pi * Complex.I * (t : ℂ) * (k j.val : ℂ) =
          ((Real.pi * t * (k j.val : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp only [F]
    rw [norm_mul, heq, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hfs : Summable (fun j : S => ‖f j.val‖) :=
    hf.norm.comp_injective
      (show Function.Injective (fun j : S => j.val) from Subtype.val_injective)
  have hμ : μ Set.univ ≠ ⊤ := by
    dsimp only [μ]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hfinite : (∑' j : S, ∫⁻ t, ‖F j.val t‖ₑ ∂μ) ≠ ⊤ := by
    simp_rw [← ofReal_norm, hnorm, lintegral_const]
    rw [ENNReal.tsum_mul_right,
      ← ENNReal.ofReal_tsum_of_nonneg (fun j : S => norm_nonneg (f j.val)) hfs]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ
  change (∫ t, ∑' j : ι, F j t ∂μ) = _
  calc
    _ = ∫ t, ∑' j : S, F j.val t ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      exact (hrestrict (fun j => F j t) (fun j hj => by simp [F, hj])).symm
    _ = ∑' j : S, ∫ t, F j.val t ∂μ :=
      integral_tsum (f := fun j : S => F j.val) (μ := μ) hmeas hfinite
    _ = ∑' j : ι, ∫ t, F j t ∂μ := by
      refine hrestrict (fun j => ∫ t, F j t ∂μ) ?_
      intro j hj
      simp [F, hj]
    _ = 2 * ∑' j : ι, if k j = 0 then f j else 0 := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j => ?_
      dsimp only [F, μ]
      rw [integral_mul_const, vertical_integer (k j)]
      by_cases hj : k j = 0
      · simp [hj]
      · simp [hj]

end FourierGaps
