-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Band

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

namespace Line

private def cardinalPhase (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) * (t : ℂ))

private theorem cardinalPhase_continuous (k : ℤ) :
    Continuous (cardinalPhase k) := by
  unfold cardinalPhase
  fun_prop

private theorem cardinalPhase_sub_one (k : ℤ) (t : ℝ) :
    cardinalPhase k (t - 1) = cardinalPhase k t := by
  unfold cardinalPhase
  rw [Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one,
    Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

set_option maxHeartbeats 600000 in
private theorem cardinalPhase_integral (k : ℤ) :
    (∫ t in (0 : ℝ)..1, cardinalPhase k t) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [cardinalPhase, intervalIntegral.integral_const]
  rw [ite_eq_right hk]
  let c : ℂ := ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero
      (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hk))
      (mul_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero)
  have hexp : Complex.exp c = 1 := by
    dsimp only [c]
    rw [Complex.exp_int_mul_two_pi_mul_I]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
        (Complex.exp (c * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    simpa only [mul_div_cancel_right₀ _ hc] using (h1.cexp).div_const c
  have hint : IntervalIntegrable
      (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume 0 1 :=
    (cardinalPhase_continuous k).intervalIntegrable 0 1
  change (∫ t in (0 : ℝ)..1, Complex.exp (c * (t : ℂ))) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, hexp, sub_self]

private theorem cardinal_fourier_interval (k : ℤ) (f : 𝓢(ℝ, ℂ))
    (a b : ℝ) (hab : a ≤ b)
    (hf : ∀ t : ℝ, t ∉ Set.Icc a b → f t = 0) :
    (𝓕 f) (k : ℝ) = ∫ t in a..b, cardinalPhase k t * f t := by
  symm
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ t : ℝ, cardinalPhase k t * f t := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [hf t ht, mul_zero]
    _ = _ := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [cardinalPhase, smul_eq_mul, Real.inner_apply]
      congr 2
      push_cast
      ring

set_option maxHeartbeats 600000 in
theorem window_cardinal {r : ℝ} (hr : r < 1/2) {φ ψ : 𝓢(ℝ,ℂ)}
    (h : tsupport φ ⊆ Set.Icc (-r) r)
    (hψ : ∀ t : ℝ, ψ t = if t ∈ Set.Icc (0:ℝ) 1 then 1 - φ t - φ (t-1) else 0)
    (k : ℤ) :
    (𝓕 φ) (k:ℝ) + (𝓕 ψ) (k:ℝ) = if k = 0 then 1 else 0 := by
  let F : ℝ → ℂ := fun t => cardinalPhase k t * φ t
  let G : ℝ → ℂ := fun t => cardinalPhase k t * ψ t
  have hF : Continuous F :=
    (cardinalPhase_continuous k).mul φ.continuous
  have hG : Continuous G :=
    (cardinalPhase_continuous k).mul ψ.continuous
  have hshift : Continuous (fun t : ℝ => F (t - 1)) :=
    hF.comp (continuous_id.sub continuous_const)
  have hsf : Continuous (fun t : ℝ => F (t-1) + F t) := hshift.add hF
  have hr1 : r ≤ 1 := hr.le.trans (by norm_num)
  have hφI : (𝓕 φ) (k : ℝ) = ∫ t in (-1 : ℝ)..1, F t := by
    refine cardinal_fourier_interval k φ (-1) 1 (by norm_num) ?_
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    exact ht ⟨(neg_le_neg hr1).trans (h hm).1, (h hm).2.trans hr1⟩
  have hψI : (𝓕 ψ) (k : ℝ) = ∫ t in (0 : ℝ)..1, G t := by
    refine cardinal_fourier_interval k ψ 0 1 zero_le_one ?_
    intro t ht
    rw [hψ t, ite_eq_right ht]
  have htrans :
      (∫ t in (0 : ℝ)..1, F (t - 1)) = ∫ t in (-1 : ℝ)..0, F t := by
    simp only [sub_eq_add_neg]
    rw [intervalIntegral.integral_comp_add_right (f := F),
      zero_add, add_neg_cancel]
  have hsplit :=
    intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (μ := volume) (-1) 0)
      (hF.intervalIntegrable (μ := volume) 0 1)
  calc
    _ = ∫ t in (0 : ℝ)..1, F (t - 1) + F t + G t := by
      rw [hφI, hψI,
        intervalIntegral.integral_add
          (hsf.intervalIntegrable (μ := volume) 0 1)
          (hG.intervalIntegrable (μ := volume) 0 1),
        intervalIntegral.integral_add
          (hshift.intervalIntegrable (μ := volume) 0 1)
          (hF.intervalIntegrable (μ := volume) 0 1),
        htrans, hsplit]
    _ = ∫ t in (0 : ℝ)..1, cardinalPhase k t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      dsimp only [F, G]
      rw [cardinalPhase_sub_one k t, hψ t, ite_eq_left ht]
      ring
    _ = _ := cardinalPhase_integral k

end Line
end FourierGaps
