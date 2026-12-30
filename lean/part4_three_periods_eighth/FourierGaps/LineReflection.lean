-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineKernel

@[expose] public section
noncomputable section

namespace FourierGaps.Line

set_option autoImplicit false

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate ContDiff

private theorem Window.reflection_smooth (W : Window) (z : ℂ) :
    ContDiff ℝ ∞ (fun s : ℝ => W.cutoff s * freq s z) := by
  have hs : ContDiff ℝ ∞ (fun s : ℝ => (s : ℂ)) :=
    Complex.ofRealCLM.contDiff
  have hp : ContDiff ℝ ∞
      (fun s : ℝ => 2 * Real.pi * Complex.I * (s : ℂ) * z) :=
    (contDiff_const.mul hs).mul contDiff_const
  exact W.smooth.mul hp.cexp

private theorem Window.reflection_half (W : Window) (z : ℂ) :
    conj (∫ s in (0 : ℝ)..W.c, W.cutoff s * freq s (conj z)) =
      ∫ s in (-W.c)..0, W.cutoff s * freq s z := by
  have hc : 0 ≤ W.c := (W.pos.trans W.lt).le
  calc
    _ = ∫ s in (0 : ℝ)..W.c, W.cutoff (-s) * freq (-s) z := by
      simp only [intervalIntegral.integral_of_le hc, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [W.even, freq, map_mul, W.real, ← Complex.exp_conj,
        map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        starRingEnd_self_apply, Complex.ofReal_neg, mul_neg, neg_mul]
    _ = ∫ s in (-W.c)..0, W.cutoff s * freq s z := by
      simpa only [neg_zero] using
        (intervalIntegral.integral_comp_neg (a := 0) (b := W.c)
          (fun s : ℝ => W.cutoff s * freq s z))

private theorem Window.reflection_integral (W : Window) (z : ℂ) :
    W.J z - conj (W.J (conj z)) =
      2 * Real.pi * Complex.I * (∫ s : ℝ, W.cutoff s * freq s z) := by
  have hc : 0 ≤ W.c := (W.pos.trans W.lt).le
  have hle : -W.c ≤ W.c := (neg_nonpos.mpr hc).trans hc
  have hf : Continuous (fun s : ℝ => W.cutoff s * freq s z) :=
    (W.reflection_smooth z).continuous
  have hsplit :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) (-W.c) 0)
      (hf.intervalIntegrable (μ := volume) 0 W.c)
  have hwhole :
      (∫ s in (-W.c)..W.c, W.cutoff s * freq s z) =
        ∫ s : ℝ, W.cutoff s * freq s z := by
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    have hs' : W.c ≤ |s| :=
      le_of_not_gt fun h => hs (abs_le.mp h.le)
    rw [W.outside s hs', zero_mul]
  have hfactor :
      conj (2 * Real.pi * Complex.I) = -(2 * Real.pi * Complex.I) := by
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  unfold Window.J
  rw [map_mul, hfactor, W.reflection_half z, ← hwhole, ← hsplit]
  ring

theorem Window.test (W : Window) (z : ℂ) :
    ∃ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ ∧ tsupport φ ⊆ Set.Icc (-W.c) W.c ∧
      φ 0 = 1 ∧ ∀ t : ℝ, W.J (z-t) - conj (W.J (conj z-t)) =
        2 * Real.pi * Complex.I * (𝓕 φ) t := by
  let f : ℝ → ℂ := fun s => W.cutoff s * freq s z
  have hsub : tsupport f ⊆ Set.Icc (-W.c) W.c := by
    refine closure_minimal (fun s hs => ?_) isClosed_Icc
    change W.cutoff s * freq s z ≠ 0 at hs
    have hlt : |s| < W.c := by
      apply lt_of_not_ge
      intro h
      apply hs
      rw [W.outside s h, zero_mul]
    exact abs_le.mp hlt.le
  have hk : HasCompactSupport f :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport f) hsub
  let φ : 𝓢(ℝ, ℂ) :=
    HasCompactSupport.toSchwartzMap (f := f) hk (W.reflection_smooth z)
  have hφ (s : ℝ) : φ s = W.cutoff s * freq s z := rfl
  refine ⟨φ, hk, hsub, ?_, ?_⟩
  · have hzero : W.cutoff 0 = 1 :=
      W.inside 0 (by simpa only [abs_zero] using W.pos.le)
    simp only [hφ, hzero, freq, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_mul]
  · intro t
    have ht : conj (z - (t : ℂ)) = conj z - (t : ℂ) := by
      rw [map_sub, Complex.conj_ofReal]
    rw [← ht, W.reflection_integral (z - (t : ℂ)),
      SchwartzMap.fourier_coe, Real.fourier_eq']
    apply congrArg (fun u : ℂ => 2 * Real.pi * Complex.I * u)
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [smul_eq_mul, Real.inner_apply, hφ, freq]
    rw [mul_left_comm _ (W.cutoff s) _, ← Complex.exp_add]
    apply congrArg (fun u : ℂ => W.cutoff s * Complex.exp u)
    push_cast
    ring

theorem Window.K_reflect (W : Window) (z : ℂ) :
    W.K z - conj (W.K (conj z)) = W.J z - conj (W.J (conj z)) := by
  unfold Window.K
  rw [map_add, Complex.conj_inv, starRingEnd_self_apply]
  abel

end FourierGaps.Line
