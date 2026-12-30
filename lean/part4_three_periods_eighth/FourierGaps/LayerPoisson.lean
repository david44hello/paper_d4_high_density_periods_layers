-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.SliceSum
public import FourierGaps.LayerMode
public import FourierGaps.VerticalFourier

/-!
# Poisson summation on one layer
Version 1.00. Extract the constant Fourier coefficient for the auxiliary normal
period. The reciprocal sum sees at most one label, so it is a single integral.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality MeasureTheory FourierTransform
open scoped InnerProductSpace Classical SchwartzMap

variable {b : Frame} {v : E4}

private theorem shifted_probe (f : 𝓢(E4, ℂ)) (x y : E4) :
    (𝓕 (𝓕 (SchwartzMap.compSubConstCLM ℂ (-x) f))) y = f (x-y) := by
  let g := SchwartzMap.compSubConstCLM ℂ (-x) f
  have he : 𝓕⁻ (𝓕 g) = g := FourierTransform.fourierInv_fourier_eq g
  have h := congrArg (fun φ : 𝓢(E4, ℂ) => φ (-y)) he
  change (𝓕 (𝓕 g)) (- -y) = g (-y) at h
  rw [neg_neg] at h
  rw [h, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, add_comm, sub_eq_add_neg]

private theorem slice_identity (h : NormalFrame v b) (p : E4)
    {χ : E4 → ℂ} {φ : 𝓢(ℝ, ℂ)} (hs : tsupport φ ⊆ Set.Ioo (-1) 1)
    (hχ : ∀ w ∈ spectrum3 v b, ∀ z ∈ spectrum3 v b, χ w ≠ 0 → χ z ≠ 0 → w = z)
    (f : 𝓢(E4, ℂ)) (he : ∀ x, f x = beam v χ φ x)
    {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    (∑' n : Fin 4 → ℤ, Complex.exp (Real.pi * Complex.I * (t:ℂ) * ((n 0 : ℤ):ℂ)) *
      (𝓕 f) (p + latticeShift (halfPeriod v b) n)) =
      (((covol b / 2)⁻¹ : ℝ) : ℂ) * modePick v b p χ *
        (verticalPhase t ⟪v,p⟫_ℝ * φ t) := by
  simp_rw [← slice_sum_phase h f p t]
  rw [tsum_mul_left, poisson_lattice_schwartz _ h.independent,
    volume_real_latticeFundDomain, Complex.real_smul]
  have hv := h.volume
  unfold vol4 at hv
  rw [hv]
  simp_rw [shifted_probe, he]
  have h' := layer_mode h p (χ := χ) hs hχ ht
  unfold phase4 at h'
  rw [h']
  ring

theorem layer_poisson (h : NormalFrame v b) (p : E4)
    {χ : E4 → ℂ} {φ : 𝓢(ℝ, ℂ)} (hs : tsupport φ ⊆ Set.Ioo (-1) 1)
    (hχ : ∀ w ∈ spectrum3 v b, ∀ z ∈ spectrum3 v b, χ w ≠ 0 → χ z ≠ 0 → w = z)
    (f : 𝓢(E4, ℂ)) (he : ∀ x, f x = beam v χ φ x) :
    (∑' m : Fin 3 → ℤ, (𝓕 f) (p + shift b m)) =
      ((covol b : ℂ))⁻¹ * modePick v b p χ * (𝓕 φ) ⟪v,p⟫_ℝ := by
  have hsum := summable_lattice_schwartz _ h.independent (𝓕 f) p
  have hav := vertical_average (fun n => (𝓕 f) (p + latticeShift (halfPeriod v b) n))
    (fun n => n 0) hsum
  rw [slice_sum v p b f] at hav
  have hint := setIntegral_congr_fun (μ := volume) (s := Set.Icc (-1:ℝ) 1)
    measurableSet_Icc (fun t ht => slice_identity h p hs hχ f he ht)
  rw [hint, integral_const_mul, vertical_test φ hs] at hav
  have hp := LayerFrame.covol_pos h.2.1
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  rw [← hav]
  push_cast
  field_simp

end FourierGaps
