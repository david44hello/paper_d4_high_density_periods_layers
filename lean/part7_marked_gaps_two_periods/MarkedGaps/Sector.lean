-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace MarkedGaps.Sector

open Real

/-! Part V.2. Scalar estimates for the angular test. -/

variable {e T h k r d q : ℝ}

private theorem height_lt (hh : h ≤ 1 / √2) : h < 0.7075 := by
  have hs : (1.414 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  refine lt_of_le_of_lt hh ?_
  rw [div_lt_iff₀ (by positivity)]
  exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 0.7075 * 1.414)
    (mul_le_mul_of_nonneg_left hs (by norm_num))

/-- The outer radius of the truncated moving disk. -/
theorem H_lt (he : e ≤ 1 / 4) (hh : h ≤ 1 / √2) :
    h + 0.23 * e < 0.765 := by
  have hu := height_lt hh
  norm_num at hu ⊢
  linarith only [hu, he]

/-- The angle triangle inequality gives the required scalar cosine constraint. -/
theorem cosine_of_triangle {α β θ : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hα : α ≤ arccos r) (hβ : β ≤ 0.26)
    (hθ : 0 ≤ θ) (htri : θ ≤ α + β) :
    r * cos 0.26 - √(1 - r ^ 2) * sin 0.26 ≤ cos θ := by
  have hu : arccos r + 0.26 ≤ π := by
    norm_num
    linarith only [Real.arccos_le_pi_div_two.mpr hr, Real.pi_gt_three]
  have ht : θ ≤ arccos r + 0.26 := htri.trans (add_le_add hα hβ)
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hθ hu ht
  have hm : -1 ≤ r := by linarith only [hr]
  rw [Real.cos_add, Real.cos_arccos hm hr', Real.sin_arccos] at hc
  exact hc

/-- Quadratic lower bound for the real cosine from the half-angle identity. -/
theorem cos_quadratic_lower (x : ℝ) :
    1 - x ^ 2 / 2 ≤ cos x := by
  have hsin : |sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hs := pow_le_pow_left₀ (abs_nonneg _) hsin 2
  rw [sq_abs, sq_abs] at hs
  have hc := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hc
  nlinarith only [hs, hc, Real.sin_sq_add_cos_sq (x / 2)]

/-- The angular lower bound holds down to radius 0.70. -/
theorem cosine_lower (hr : 0.70 ≤ r) :
    0.48 < r * cos 0.26 - √(1 - r ^ 2) * sin 0.26 := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.70) hr 2
  have hroot : √(1 - r ^ 2) ≤ 0.715 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    exact (sub_le_sub_left hsq 1).trans (by norm_num)
  have hc := cos_quadratic_lower 0.26
  have hs : sin 0.26 ≤ 0.26 := Real.sin_le (by norm_num)
  have hcos : 0.70 * (1 - (0.26 : ℝ) ^ 2 / 2) ≤ r * cos 0.26 :=
    mul_le_mul hr hc (by norm_num) hr0
  have hsin : √(1 - r ^ 2) * sin 0.26 ≤ 0.715 * 0.26 :=
    (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (1 - r ^ 2))).trans
      (mul_le_mul_of_nonneg_right hroot (by norm_num))
  exact lt_of_lt_of_le (by norm_num) (sub_le_sub hcos hsin)

/-- Positivity of the cosine follows from the angular constraint alone. -/
theorem q_lower (hr : 0.70 ≤ r)
    (hq : r * cos 0.26 - √(1 - r ^ 2) * sin 0.26 ≤ q) :
    0.48 < q :=
  lt_of_lt_of_le (cosine_lower hr) hq

/-- The radial increase is bounded by the first estimate of Part V.2. -/
theorem radial_cost
    (he : 0 < e) (he' : e ≤ 1 / 4)
    (hT : T ≤ 2.35 * e ^ 4) (hh : h ≤ 1 / √2)
    (hhk : h ^ 2 - k ^ 2 ≤ T)
    (hr : 0 ≤ r) (hr' : r ≤ h + 0.23 * e) :
    r ^ 2 - k ^ 2 ≤ T + 0.46 * h * e + 0.23 ^ 2 * e ^ 2 ∧
      T + 0.46 * h * e + 0.23 ^ 2 * e ^ 2 < 0.38 * e := by
  constructor
  · have hs := pow_le_pow_left₀ hr hr' 2
    norm_num at hs ⊢
    nlinarith only [hs, hhk]
  · have hcoef : 2.35 * e ^ 3 + 0.46 * h + 0.23 ^ 2 * e < 0.38 := by
      have he3 := pow_le_pow_left₀ he.le he' 3
      have hu := height_lt hh
      norm_num at he3 hu ⊢
      linarith only [he3, hu, he']
    have hm := mul_lt_mul_of_pos_right hcoef he
    norm_num at hT hm ⊢
    nlinarith only [hT, hm]

/-- Comparison with the lower endpoint of the concave quadratic.
The difference factors as (d - 0.99e)(0.672 - 0.99e - d). -/
theorem quadratic_lower
    (he : 0 < e) (he' : e ≤ 1 / 4)
    (hd : 0.99 * e < d) (hd' : d < 0.40) :
    0.40 * e < d * (0.672 - d) := by
  have hs : 0 < 0.672 - 0.99 * e - d := by
    norm_num at hd' ⊢
    linarith only [he', hd']
  have hdiff := mul_pos (sub_pos.mpr hd) hs
  have he2 := mul_le_mul_of_nonneg_left he' he.le
  norm_num at hdiff ⊢
  nlinarith only [hdiff, he2, he]

/-- The scalar product gives the second estimate of Part V.2. -/
theorem angular_gain
    (hr : 0.70 ≤ r) (hd : 0 < d) (hq : 0.48 < q) :
    d * (0.672 - d) < 2 * r * d * q - d ^ 2 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hp : 0.70 * 0.48 < r * q := by
    calc
      _ ≤ r * 0.48 := mul_le_mul_of_nonneg_right hr (by norm_num)
      _ < r * q := mul_lt_mul_of_pos_left hq hr0
  have hm := mul_lt_mul_of_pos_right hp hd
  norm_num at hm ⊢
  nlinarith only [hm]

/-- Uniform squared-distance slack. The weaker lower radius hypothesis
also permits the enlargement below h used in the angular test. -/
theorem distance_sq_with_slack
    (he : 0 < e) (he' : e ≤ 1 / 4)
    (hT : T ≤ 2.35 * e ^ 4) (hh : h ≤ 1 / √2)
    (hhk : h ^ 2 - k ^ 2 ≤ T)
    (hr : 0.70 ≤ r) (hr' : r ≤ h + 0.23 * e)
    (hd : 0.99 * e < d) (hd' : d < 0.40)
    (hq : 0.48 < q) :
    r ^ 2 + d ^ 2 - 2 * r * d * q < k ^ 2 - 0.02 * e := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  have hd0 : 0 < d := lt_trans (mul_pos (by norm_num) he) hd
  obtain ⟨h₁, h₂⟩ := radial_cost he he' hT hh hhk hr0 hr'
  have hrad : r ^ 2 - k ^ 2 < 0.38 * e := lt_of_le_of_lt h₁ h₂
  have hgain : 0.40 * e < 2 * r * d * q - d ^ 2 :=
    lt_trans (quadratic_lower he he' hd hd') (angular_gain hr hd0 hq)
  norm_num at hrad hgain ⊢
  linarith only [hrad, hgain]

/-- All three scalar conclusions of Part V.2, including the explicit
uniform margin of 0.02e in squared distance. -/
theorem sector_estimates
    (he : 0 < e) (he' : e ≤ 1 / 4)
    (hT : T ≤ 2.35 * e ^ 4)
    (hh : 0.70 < h) (hh' : h ≤ 1 / √2)
    (hhk : h ^ 2 - k ^ 2 ≤ T)
    (hr : h ≤ r) (hr' : r ≤ h + 0.23 * e)
    (hd : 0.99 * e < d) (hd' : d < 0.40)
    (hq : r * cos 0.26 - √(1 - r ^ 2) * sin 0.26 ≤ q) :
    h + 0.23 * e < 0.765 ∧
      0.48 < q ∧
      r ^ 2 + d ^ 2 - 2 * r * d * q < k ^ 2 - 0.02 * e ∧
      r ^ 2 + d ^ 2 - 2 * r * d * q < k ^ 2 := by
  have hr₀ : 0.70 ≤ r := hh.le.trans hr
  have hq' := q_lower hr₀ hq
  have hdist := distance_sq_with_slack he he' hT hh' hhk hr₀ hr' hd hd' hq'
  have hslack : 0 < 0.02 * e := mul_pos (by norm_num) he
  exact ⟨H_lt he' hh', hq', hdist, hdist.trans (sub_lt_self _ hslack)⟩

/-- An explicit enlargement retaining the same squared-distance margin. -/
theorem enlarged_sector_estimates {ε : ℝ}
    (he : 0 < e) (he' : e ≤ 1 / 4)
    (hT : T ≤ 2.35 * e ^ 4)
    (hh : h ≤ 1 / √2) (hhk : h ^ 2 - k ^ 2 ≤ T)
    (hε : ε ≤ h - 0.70)
    (hr : h - ε ≤ r) (hr' : r ≤ h + 0.23 * e)
    (hd : 0.99 * e < d) (hd' : d < 0.40)
    (hq : r * cos 0.26 - √(1 - r ^ 2) * sin 0.26 ≤ q) :
    0.48 < q ∧
      r ^ 2 + d ^ 2 - 2 * r * d * q < k ^ 2 - 0.02 * e := by
  have hr₀ : 0.70 ≤ r := by linarith only [hε, hr]
  have hq' := q_lower hr₀ hq
  exact ⟨hq', distance_sq_with_slack he he' hT hh hhk hr₀ hr' hd hd' hq'⟩

end MarkedGaps.Sector
