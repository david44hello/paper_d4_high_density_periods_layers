-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Detection
public import Mathlib.Analysis.Fourier.Convolution

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory Real FourierTransform
open scoped InnerProductSpace SchwartzMap

private def probeCut : ContDiffBump (0 : ℝ) :=
  { rIn := (1 / 200 : ℝ) ^ 2
    rOut := (1 / 100 : ℝ) ^ 2
    rIn_pos := by norm_num
    rIn_lt_rOut := by norm_num }

private def probeBump : 𝓢(E4, ℂ) :=
  radialBumpSchwartz probeCut

private theorem probeBump_apply (y : E4) :
    probeBump y = ((probeCut (‖y‖ ^ 2) : ℝ) : ℂ) := rfl

private theorem probeBump_zero (y : E4) (hy : 1 / 100 ≤ ‖y‖) :
    probeBump y = 0 := by
  rw [probeBump_apply, Complex.ofReal_eq_zero]
  apply probeCut.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖y‖)]
  exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 100) hy 2

private theorem probeBump_re_integrable :
    Integrable (fun y : E4 => (probeBump y).re) :=
  (probeBump.integrable (μ := volume)).re

private theorem probeBump_mass_pos :
    0 < ∫ y : E4, (probeBump y).re := by
  have hcont : Continuous (fun y : E4 => (probeBump y).re) :=
    Complex.continuous_re.comp probeBump.continuous
  refine integral_pos_of_integrable_nonneg_ne_zero
    (x := (0 : E4)) hcont probeBump_re_integrable ?_ ?_
  · intro y
    change 0 ≤ (probeBump y).re
    rw [probeBump_apply, Complex.ofReal_re]
    exact probeCut.nonneg
  · have hzero : probeCut 0 = 1 :=
      probeCut.one_of_mem_closedBall
        (Metric.mem_closedBall_self probeCut.rIn_pos.le)
    change (probeBump 0).re ≠ 0
    simp [probeBump_apply, hzero]

/-- The Fourier transform of the real even bump is real-valued. -/
private theorem probeBump_fourier_im (x : E4) :
    ((𝓕 probeBump) x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, probeBump_apply, norm_neg, inner_neg_left,
    map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  simp only [mul_neg, neg_mul, Complex.ofReal_neg, neg_neg]

/-- The Fourier phase stays within `[-π/4, π/4]` on the bump support. -/
private theorem probe_cos_lower (x y : E4)
    (hx : ‖x‖ ≤ 5) (hy : ‖y‖ ≤ 1 / 100) :
    Real.cos (π / 4) ≤ Real.cos (-2 * π * ⟪y, x⟫_ℝ) := by
  have hi : |⟪y, x⟫_ℝ| ≤ 1 / 100 * 5 :=
    (abs_real_inner_le_norm y x).trans
      (mul_le_mul hy hx (norm_nonneg x) (by norm_num))
  rw [← Real.cos_abs (-2 * π * ⟪y, x⟫_ℝ)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi
    (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
  rw [abs_mul, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
  calc
    2 * π * |⟪y, x⟫_ℝ| ≤ 2 * π * (1 / 100 * 5) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ π / 4 := by linarith [Real.pi_pos]

/-- A uniform positive lower bound for the Fourier transform of the bump. -/
private theorem probeBump_fourier_lower (x : E4) (hx : ‖x‖ ≤ 5) :
    Real.cos (π / 4) * (∫ y : E4, (probeBump y).re) ≤
      ((𝓕 probeBump) x).re := by
  let H : E4 → ℂ := fun y =>
    Complex.exp (((-2 * π * ⟪y, x⟫_ℝ : ℝ) : ℂ) * Complex.I) * probeBump y
  have hH : Integrable H := by
    refine (probeBump.integrable (μ := volume)).norm.mono' ?_
      (Filter.Eventually.of_forall fun y => ?_)
    · dsimp only [H]
      exact ((Continuous.cexp (by fun_prop)).mul
        probeBump.continuous).aestronglyMeasurable
    · dsimp only [H]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hHre : Integrable (fun y : E4 => (H y).re) := hH.re
  have hre : ((𝓕 probeBump) x).re = ∫ y : E4, (H y).re := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    change (∫ y : E4, H y).re = _
    exact (ContinuousLinearMap.integral_comp_comm Complex.reCLM hH).symm
  rw [hre, ← integral_const_mul]
  refine integral_mono
    (probeBump_re_integrable.const_mul (Real.cos (π / 4))) hHre ?_
  intro y
  change Real.cos (π / 4) * (probeBump y).re ≤ (H y).re
  by_cases hy : 1 / 100 ≤ ‖y‖
  · simp [H, probeBump_zero y hy]
  · have hy' : ‖y‖ ≤ 1 / 100 := (lt_of_not_ge hy).le
    simp only [H, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      probeBump_apply, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (probe_cos_lower x y hx hy') probeCut.nonneg

/-- The self-convolution of the small radial bump. -/
private def probeSquare : 𝓢(E4, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) probeBump probeBump

private theorem probeSquare_support :
    tsupport probeSquare ⊆ Metric.closedBall (0 : E4) (1 / 50) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hxnorm
  change probeSquare x ≠ 0 at hx
  apply hx
  unfold probeSquare
  rw [SchwartzMap.convolution_apply]
  change (∫ y : E4, probeBump y * probeBump (x - y)) = 0
  have hzero : ∀ y : E4, probeBump y * probeBump (x - y) = 0 := by
    intro y
    by_cases hy : 1 / 100 ≤ ‖y‖
    · rw [probeBump_zero y hy, zero_mul]
    · have hy' : ‖y‖ < 1 / 100 := lt_of_not_ge hy
      have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - y) y
      have hsub : 1 / 100 ≤ ‖x - y‖ := by linarith
      rw [probeBump_zero (x - y) hsub, mul_zero]
  simp only [hzero, integral_zero]

private theorem probeSquare_compact :
    HasCompactSupport probeSquare := by
  rw [HasCompactSupport]
  exact IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : E4) (1 / 50))
    (isClosed_tsupport _) probeSquare_support

private theorem probeSquare_fourier (x : E4) :
    ((𝓕 probeSquare) x).re = ((𝓕 probeBump) x).re ^ 2 := by
  unfold probeSquare
  rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  change ((𝓕 probeBump) x * (𝓕 probeBump) x).re = _
  rw [Complex.mul_re, probeBump_fourier_im x, zero_mul, sub_zero, sq]

theorem positive_probe :
    ∃ (φ : Probe) (c : ℝ), 0 < c ∧
      (∀ x : E4, 0 ≤ ((𝓕 φ.test) x).re) ∧
      (∀ x : E4, ‖x‖ ≤ 5 → c ≤ ((𝓕 φ.test) x).re) := by
  let φ : Probe :=
    { test := probeSquare
      compact := probeSquare_compact
      support := probeSquare_support.trans
        (Metric.closedBall_subset_ball (by norm_num : (1 / 50 : ℝ) < 1)) }
  let a : ℝ := Real.cos (π / 4) * (∫ y : E4, (probeBump y).re)
  have hcos : 0 < Real.cos (π / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  have ha : 0 < a := mul_pos hcos probeBump_mass_pos
  refine ⟨φ, a ^ 2, pow_pos ha 2, ?_, ?_⟩
  · intro x
    change 0 ≤ ((𝓕 probeSquare) x).re
    rw [probeSquare_fourier]
    exact sq_nonneg _
  · intro x hx
    change a ^ 2 ≤ ((𝓕 probeSquare) x).re
    rw [probeSquare_fourier]
    exact pow_le_pow_left₀ ha.le (probeBump_fourier_lower x hx) 2

end FourierGaps
