-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Tactic
public import MarkedGaps.Window

/-!
# Dual tests for finite Fourier polynomials

Version 1.00. Pair samples with the coefficients using the negative Fourier
sign, and localize the conjugated polynomial by a smooth inner cutoff.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.FiniteJoint

open FourierTransform MeasureTheory Window
open scoped ComplexConjugate ContDiff InnerProductSpace SchwartzMap

variable {X : Marked} {E : Set Plane}

theorem contDiff_wave (p : Plane) : ContDiff ℝ ∞ (wave p) := by
  unfold wave
  simp only [Real.fourierChar_apply]
  apply ContDiff.cexp
  apply ContDiff.mul _ contDiff_const
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    ((contDiff_id.inner ℝ contDiff_const).neg))

theorem contDiff_poly (w c : X.Site → ℂ) (I : Finset X.Site) :
    ContDiff ℝ ∞ (poly X w c I) := by
  unfold poly
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_wave (X.pos i))

/-- Both transforms have the same sign, so this pairing is bilinear. -/
theorem pairing_eq_integral (w c : X.Site → ℂ) (I : Finset X.Site)
    (f : 𝓢(Plane, ℂ)) (hc : HasCompactSupport f) :
    ∑ i ∈ I, c i * (w i * (𝓕 f) (X.pos i)) = ∫ ξ, poly X w c I ξ * f ξ := by
  have hi : ∀ i ∈ I, Integrable (fun ξ => c i * w i * wave (X.pos i) ξ * f ξ) := by
    intro i _
    exact ((continuous_const.mul (contDiff_wave (X.pos i)).continuous).mul
      f.continuous).integrable_of_hasCompactSupport hc.mul_left
  simp only [poly, Finset.sum_mul]
  rw [integral_finsetSum I hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SchwartzMap.fourier_coe f, Real.fourier_eq]
  simp only [Circle.smul_def, smul_eq_mul, wave, mul_assoc, integral_const_mul]

/-- A compact subset admits a smooth inner cutoff. Its product with the
conjugate of a polynomial has energy at most the real pairing, while
the pairing dominates the energy of the polynomial on the compact set. -/
theorem exists_test {K : Set Plane} (hE : IsOpen E) (hK : IsCompact K) (hKE : K ⊆ E)
    {P : Plane → ℂ} (hP : ContDiff ℝ ∞ P) :
    ∃ f : 𝓢(Plane, ℂ), HasCompactSupport f ∧ tsupport f ⊆ E ∧
      (∫ ξ in K, ‖P ξ‖ ^ 2) ≤ (∫ ξ, P ξ * f ξ).re ∧
      (∫ ξ, ‖f ξ‖ ^ 2) ≤ (∫ ξ, P ξ * f ξ).re := by
  obtain ⟨V, hV, hKV, hVE, hVc⟩ := exists_open_between_and_isCompact_closure hK hE hKE
  obtain ⟨ψ, hs, hr, hVψ, h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK.isClosed hKV
  have hψ : ∀ ξ, ψ ξ ∈ Set.Icc (0 : ℝ) 1 := fun ξ => hr (Set.mem_range_self ξ)
  let H : Plane → ℂ := fun ξ => (ψ ξ : ℂ) * conj (P ξ)
  have hH : ContDiff ℝ ∞ H :=
    (Complex.ofRealCLM.contDiff.comp hs).mul (Complex.conjCLE.contDiff.comp hP)
  have hsub : tsupport H ⊆ closure V := by
    rw [← hVψ]
    apply closure_mono
    intro ξ hξ
    change ψ ξ ≠ 0
    intro hzero
    exact hξ (by simp [H, hzero])
  have hc : HasCompactSupport H := hVc.of_isClosed_subset (isClosed_tsupport _) hsub
  refine ⟨hc.toSchwartzMap hH, hc, hsub.trans hVE, ?_⟩
  let A : Plane → ℝ := fun ξ => ψ ξ * ‖P ξ‖ ^ 2
  have hA : Integrable A := by
    have hcψ : HasCompactSupport ψ := by
      change IsCompact (closure (Function.support ψ))
      rwa [hVψ]
    exact (hs.continuous.mul (hP.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      hcψ.mul_right
  have heq : (∫ ξ, P ξ * H ξ).re = ∫ ξ, A ξ := by
    have h : ∀ ξ, P ξ * H ξ = (A ξ : ℂ) := by
      intro ξ
      dsimp only [H, A]
      rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
    simp only [h, integral_complex_ofReal, Complex.ofReal_re]
  change (∫ ξ in K, ‖P ξ‖ ^ 2) ≤ (∫ ξ, P ξ * H ξ).re ∧
      (∫ ξ, ‖H ξ‖ ^ 2) ≤ (∫ ξ, P ξ * H ξ).re
  rw [heq]
  constructor
  · calc
      _ = ∫ ξ in K, A ξ := by
        apply setIntegral_congr_fun hK.measurableSet
        exact fun ξ hξ => by simp [A, (h1 ξ).mp hξ]
      _ ≤ _ := setIntegral_le_integral hA
        (ae_of_all _ fun ξ => mul_nonneg (hψ ξ).1 (sq_nonneg _))
  · have hI : Integrable (fun ξ => ‖H ξ‖ ^ 2) := by
      simp only [sq]
      exact (hH.continuous.norm.mul hH.continuous.norm).integrable_of_hasCompactSupport
        hc.norm.mul_right
    apply integral_mono hI hA
    intro ξ
    change ‖(ψ ξ : ℂ) * conj (P ξ)‖ ^ 2 ≤ ψ ξ * ‖P ξ‖ ^ 2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ ξ).1,
      RCLike.norm_conj, mul_pow]
    have hsq : ψ ξ ^ 2 ≤ ψ ξ := by
      rw [sq]
      exact mul_le_of_le_one_right (hψ ξ).1 (hψ ξ).2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

end MarkedGaps.FiniteJoint
