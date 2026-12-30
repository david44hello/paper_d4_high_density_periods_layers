-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import Mathlib.Tactic
public import MarkedGaps.WindowBump

/-!
# Scale estimates for the normalized autocorrelation window

Version 1.00. The support and unit squared norm control the upper mass.
The autocorrelation formula and the seed's inner disc control the lower mass.
-/

@[expose] public section
noncomputable section

namespace MarkedGaps.WindowScale

set_option autoImplicit false

open FourierTransform MeasureTheory WindowBump
open scoped InnerProductSpace SchwartzMap

/-- Absolute constant in the Lipschitz bound. -/
def C : ℝ := 4 * Real.pi

/-- Absolute constant in the lower bound on the central disc. -/
def c : ℝ := 1 / 12

theorem C_pos : 0 < C := mul_pos (by norm_num) Real.pi_pos

theorem c_pos : 0 < c := by norm_num [c]

variable {ε : ℝ}

private theorem bump_re_eq_norm (hε : 0 < ε) (t : Plane) :
    (bump hε t).re = ‖bump hε t‖ := by
  obtain ⟨hr, hi⟩ := bump_nonneg hε t
  exact (abs_of_nonneg hr).symm.trans (Complex.abs_re_eq_norm.mpr hi)

private theorem integrable_sq (hε : 0 < ε) :
    Integrable (fun t : Plane => ‖bump hε t‖ ^ 2) :=
  Integrable.of_integral_ne_zero ((integral_norm_sq_bump hε).trans_ne one_ne_zero)

/-- The zero Fourier coefficient gives the mass of the normalized autocorrelation. -/
theorem integral_norm_bump_eq (hε : 0 < ε) :
    (∫ t : Plane, ‖bump hε t‖) = scale hε * (∫ t : Plane, seed hε t) ^ 2 := by
  calc
    _ = ∫ t : Plane, (bump hε t).re := by simp_rw [bump_re_eq_norm hε]
    _ = (∫ t : Plane, bump hε t).re := integral_re (bump hε).integrable
    _ = ((𝓕 (bump hε)) 0).re := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
    _ = _ := by
      rw [fourier_bump, Complex.ofReal_re, fourier_seedSchwartz_zero,
        Complex.norm_of_nonneg (seed hε).integral_pos.le]

private theorem norm_bump_le (hε : 0 < ε) (x : Plane) :
    ‖bump hε x‖ ≤ scale hε * ∫ t : Plane, seed hε t := by
  rw [← bump_re_eq_norm, bump_apply, Complex.real_smul, raw_apply,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  apply mul_le_mul_of_nonneg_left _ (scale_pos hε).le
  exact integral_mono_of_nonneg
    (ae_of_all _ fun _ => mul_nonneg (seed hε).nonneg (seed hε).nonneg)
    (seed hε).integrable
    (ae_of_all _ fun _ => mul_le_of_le_one_right (seed hε).nonneg (seed hε).le_one)

/-- Write `M` for the seed mass and `B` for the bump mass. Pointwise,
`M * ‖bump t‖ ≤ B`. Integrating against `‖bump t‖` gives `M ≤ B²`. -/
theorem integral_seed_le_sq_integral_norm_bump (hε : 0 < ε) :
    (∫ t : Plane, seed hε t) ≤ (∫ t : Plane, ‖bump hε t‖) ^ 2 := by
  let M := ∫ t : Plane, seed hε t
  let B := ∫ t : Plane, ‖bump hε t‖
  have hM : 0 ≤ M := (seed hε).integral_pos.le
  have hpoint (t : Plane) : M * ‖bump hε t‖ ^ 2 ≤ B * ‖bump hε t‖ := by
    calc
      _ = (M * ‖bump hε t‖) * ‖bump hε t‖ := by ring
      _ ≤ (M * (scale hε * M)) * ‖bump hε t‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_bump_le hε t) hM)
          (norm_nonneg _)
      _ = _ := by rw [show B = scale hε * M ^ 2 from integral_norm_bump_eq hε]; ring
  calc
    M = ∫ t : Plane, M * ‖bump hε t‖ ^ 2 := by
      rw [integral_const_mul, integral_norm_sq_bump, mul_one]
    _ ≤ ∫ t : Plane, B * ‖bump hε t‖ :=
      integral_mono ((integrable_sq hε).const_mul M)
        ((bump hε).integrable.norm.const_mul B) hpoint
    _ = B ^ 2 := by rw [integral_const_mul, sq]

/-- The seed equals one on the closed disc of radius `ε / 6`. -/
theorem integral_norm_bump_lower (hε : 0 < ε) :
    ε / 6 ≤ ∫ t : Plane, ‖bump hε t‖ := by
  apply le_of_sq_le_sq _ (integral_nonneg fun _ => norm_nonneg _)
  refine le_trans ?_ (integral_seed_le_sq_integral_norm_bump hε)
  refine le_trans ?_ ((seed hε).measure_closedBall_le_integral volume)
  change (ε / 6) ^ 2 ≤ volume.real (Metric.closedBall (0 : Plane) (ε / 6))
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 6),
    ENNReal.toReal_ofReal Real.pi_pos.le]
  exact le_mul_of_one_le_right (sq_nonneg _) (by linarith [Real.two_le_pi])

private theorem bump_zero_of_outside (hε : 0 < ε) {t : Plane}
    (ht : t ∉ Metric.ball (0 : Plane) ε) : bump hε t = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm => ht (tsupport_bump hε hm)

/-- Cauchy–Schwarz on the support disc, obtained by integrating the
nonnegative square of the mass times the bump norm minus one. -/
theorem sq_integral_norm_bump_le (hε : 0 < ε) :
    (∫ t : Plane, ‖bump hε t‖) ^ 2 ≤ ε ^ 2 * Real.pi := by
  let B := ∫ t : Plane, ‖bump hε t‖
  let D := Metric.ball (0 : Plane) ε
  have hi : Integrable (D.indicator (fun _ => (1 : ℝ))) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hs := (integrable_sq hε).const_mul (B ^ 2)
  have h : 2 * B * B ≤ B ^ 2 + ε ^ 2 * Real.pi := by
    calc
      _ = ∫ t : Plane, 2 * B * ‖bump hε t‖ := by rw [integral_const_mul]
      _ ≤ ∫ t : Plane, B ^ 2 * ‖bump hε t‖ ^ 2 + D.indicator (fun _ => (1 : ℝ)) t := by
        apply integral_mono ((bump hε).integrable.norm.const_mul _) (hs.add hi)
        intro t
        simp only [Pi.add_apply]
        by_cases ht : t ∈ D
        · rw [Set.indicator_of_mem ht]
          nlinarith only [sq_nonneg (B * ‖bump hε t‖ - 1)]
        · simp [bump_zero_of_outside hε ht, ht]
      _ = _ := by
        rw [integral_add hs hi, integral_const_mul, integral_norm_sq_bump, mul_one,
          integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
        rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal Real.pi_pos.le]
  change B ^ 2 ≤ _
  linarith only [h]

theorem integral_norm_bump_upper (hε : 0 < ε) :
    (∫ t : Plane, ‖bump hε t‖) ≤ 2 * ε := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ ε ^ 2 * Real.pi := sq_integral_norm_bump_le hε
    _ ≤ ε ^ 2 * 4 := mul_le_mul_of_nonneg_left Real.pi_le_four (sq_nonneg _)
    _ = (2 * ε) ^ 2 := by ring

private theorem fourier_bump_eq_integral (hε : 0 < ε) (x : Plane) :
    (𝓕 (bump hε)) x = ∫ t : Plane, Window.wave x t * bump hε t := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  simp only [Window.wave, Circle.smul_def, smul_eq_mul]

private theorem integrable_wave_mul_bump (hε : 0 < ε) (x : Plane) :
    Integrable (fun t : Plane => Window.wave x t * bump hε t) := by
  simpa only [Window.wave, Circle.smul_def, smul_eq_mul] using
    (Real.fourierIntegral_convergent_iff x).mpr (bump hε).integrable

/-- A chord on the unit circle is no longer than the corresponding arc. -/
private theorem norm_wave_sub_one_le (x t : Plane) :
    ‖Window.wave x t - 1‖ ≤ 2 * Real.pi * (‖t‖ * ‖x‖) := by
  rw [Window.wave, Real.fourierChar_apply, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_neg]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm t x) (by positivity)

private theorem norm_wave_sub_le (x y t : Plane) :
    ‖Window.wave x t - Window.wave y t‖ ≤ 2 * Real.pi * (‖t‖ * ‖x - y‖) := by
  have he : Window.wave x t = Window.wave (x - y) t * Window.wave y t := by
    unfold Window.wave
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_sub_right,
      show -(⟪t, x⟫_ℝ - ⟪t, y⟫_ℝ) + -⟪t, y⟫_ℝ = -⟪t, x⟫_ℝ by abel]
  calc
    _ = ‖(Window.wave (x - y) t - 1) * Window.wave y t‖ := by
      rw [he, sub_mul, one_mul]
    _ = ‖Window.wave (x - y) t - 1‖ := by
      rw [norm_mul, show ‖Window.wave y t‖ = 1 from Circle.norm_coe _, mul_one]
    _ ≤ _ := norm_wave_sub_one_le _ _

/-- The Fourier coefficients of the unit-energy window vary on scale `ε²`. -/
theorem fourier_bump_lipschitz (hε : 0 < ε) (x y : Plane) :
    ‖(𝓕 (WindowBump.bump hε)) x - (𝓕 (WindowBump.bump hε)) y‖ ≤ C * ε ^ 2 * ‖x - y‖ := by
  let K := 2 * Real.pi * (ε * ‖x - y‖)
  have hK : 0 ≤ K := by unfold K; positivity
  rw [fourier_bump_eq_integral hε x, fourier_bump_eq_integral hε y,
    ← integral_sub (integrable_wave_mul_bump hε x) (integrable_wave_mul_bump hε y)]
  calc
    _ ≤ ∫ t : Plane, K * ‖bump hε t‖ := by
      refine norm_integral_le_of_norm_le ((bump hε).integrable.norm.const_mul K) ?_
      refine ae_of_all _ fun t => ?_
      rw [← sub_mul, norm_mul]
      by_cases ht : t ∈ Metric.ball (0 : Plane) ε
      · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [Metric.mem_ball, dist_zero_right] at ht
        exact (norm_wave_sub_le x y t).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)) (by positivity))
      · simp [bump_zero_of_outside hε ht]
    _ = K * ∫ t : Plane, ‖bump hε t‖ := integral_const_mul _ _
    _ ≤ K * (2 * ε) := mul_le_mul_of_nonneg_left (integral_norm_bump_upper hε) hK
    _ = C * ε ^ 2 * ‖x - y‖ := by unfold K C; ring

/-- On the support disc, the phase angle has magnitude at most `π / 4`. -/
private theorem half_le_wave_re (hε : 0 < ε) (x : Plane) (hx : ‖x‖ ≤ 1 / (8 * ε))
    (t : Plane) (ht : ‖t‖ ≤ ε) : 1 / 2 ≤ (Window.wave x t).re := by
  rw [Window.wave, Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs,
    ← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_neg]
  calc
    _ ≤ 2 * Real.pi * (ε * (1 / (8 * ε))) :=
      mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm t x).trans
        (mul_le_mul ht hx (norm_nonneg _) hε.le)) (by positivity)
    _ = Real.pi / 4 := by field_simp; norm_num
    _ ≤ Real.pi / 3 := by linarith [Real.pi_pos]

/-- On the central frequency disc, the real part retains at least half the mass. -/
theorem half_integral_norm_bump_le_re (hε : 0 < ε) (x : Plane) (hx : ‖x‖ ≤ 1 / (8 * ε)) :
    1 / 2 * (∫ t : Plane, ‖bump hε t‖) ≤ ((𝓕 (bump hε)) x).re := by
  have hi := integrable_wave_mul_bump hε x
  calc
    _ = ∫ t : Plane, 1 / 2 * ‖bump hε t‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ t : Plane, (Window.wave x t * bump hε t).re := by
      refine integral_mono ((bump hε).integrable.norm.const_mul _) hi.re ?_
      intro t
      change 1 / 2 * ‖bump hε t‖ ≤ (Window.wave x t * bump hε t).re
      by_cases ht : t ∈ Metric.ball (0 : Plane) ε
      · rw [Metric.mem_ball, dist_zero_right] at ht
        rw [Complex.mul_re, (bump_nonneg hε t).2, mul_zero, sub_zero, bump_re_eq_norm]
        exact mul_le_mul_of_nonneg_right (half_le_wave_re hε x hx t ht.le) (norm_nonneg _)
      · simp [bump_zero_of_outside hε ht]
    _ = (∫ t : Plane, Window.wave x t * bump hε t).re := integral_re hi
    _ = _ := by rw [fourier_bump_eq_integral]

/-- Uniform lower bound on a disc of radius inversely proportional to the support radius. -/
theorem fourier_bump_lower (hε : 0 < ε) (x : Plane) (hx : ‖x‖ ≤ 1 / (8 * ε)) :
    c * ε ≤ ‖(𝓕 (WindowBump.bump hε)) x‖ := by
  calc
    c * ε = 1 / 2 * (ε / 6) := by unfold c; ring
    _ ≤ 1 / 2 * (∫ t : Plane, ‖bump hε t‖) :=
      mul_le_mul_of_nonneg_left (integral_norm_bump_lower hε) (by norm_num)
    _ ≤ ((𝓕 (bump hε)) x).re := half_integral_norm_bump_le_re hε x hx
    _ ≤ _ := Complex.re_le_norm _

end MarkedGaps.WindowScale
