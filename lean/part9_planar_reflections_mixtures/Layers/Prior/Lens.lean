-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace MarkedGaps.Lens

open Real Set MeasureTheory

/-!
# Analytic bounds for the overlap of disks of radii 1/2 and s

The variable `r` is the distance between the centers. We use the sector formula
only on the annulus in Part IV. Truncating the two integrands to this annulus
preserves the overlap integral for a radial measure with gap at least 1/2.
-/

def a (s r : ℝ) := r ^ 2 + 1 / 4 - s ^ 2
def b (s r : ℝ) := r ^ 2 + s ^ 2 - 1 / 4
def c (s r : ℝ) := Real.sqrt (r ^ 2 - a s r ^ 2)
def alpha (s r : ℝ) := Real.arctan (c s r / a s r)
def beta (s r : ℝ) := Real.arctan (c s r / b s r)

/-- The sector formula before truncation, used for differentiation. -/
def area (s r : ℝ) := alpha s r / 4 + s ^ 2 * beta s r - c s r / 2

/-- Overlap area on the relevant annulus, extended by zero. -/
def F (s r : ℝ) := if 1 / 2 ≤ r ∧ r < 1 / 2 + s then area s r else 0

/-- Angular fraction on the same annulus, extended by zero. -/
def G (s r : ℝ) := if 1 / 2 ≤ r ∧ r < 1 / 2 + s then beta s r / π else 0

/-- Lower bound for the gain from a disk of radius `s` at gap height `r ≥ 1/2`. -/
def L (s r : ℝ) := if 1 / 2 + s ≤ r then π * s ^ 2 else
  π * (2 * c s r - alpha s r) / (4 * beta s r)

/-- The contribution after subtracting the overlap against a radial measure. -/
def gain (s : ℝ) (μ : Measure ℝ) := π * s ^ 2 - ∫ t, F s t ∂μ

variable {s r : ℝ} {μ : Measure ℝ}

theorem a_pos (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r) : 0 < a s r := by
  unfold a
  nlinarith [sq_le_sq₀ hs.le (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mpr hs']

theorem b_pos (hs : 0 < s) (hr : 1 / 2 ≤ r) : 0 < b s r := by
  unfold b
  nlinarith [sq_pos_of_pos hs]

theorem radicand_pos (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hr' : r < 1 / 2 + s) : 0 < r ^ 2 - a s r ^ 2 := by
  have ha := a_pos hs hs' hr
  have h : a s r < r := by
    unfold a
    nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < r - 1 / 2 + s by linarith)]
  nlinarith

theorem c_pos (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hr' : r < 1 / 2 + s) : 0 < c s r :=
  Real.sqrt_pos.2 (radicand_pos hs hs' hr hr')

theorem c_sq (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hr' : r < 1 / 2 + s) : c s r ^ 2 = r ^ 2 - a s r ^ 2 :=
  Real.sq_sqrt (radicand_pos hs hs' hr hr').le

theorem beta_pos (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hr' : r < 1 / 2 + s) : 0 < beta s r :=
  Real.arctan_pos.2 (div_pos (c_pos hs hs' hr hr') (b_pos hs hr))

theorem c_right (s : ℝ) : c s (1 / 2 + s) = 0 := by
  have h : a s (1 / 2 + s) = 1 / 2 + s := by unfold a; ring
  rw [c, h, sub_self, Real.sqrt_zero]

theorem beta_right (s : ℝ) : beta s (1 / 2 + s) = 0 := by
  rw [beta, c_right, zero_div, Real.arctan_zero]

theorem area_right (s : ℝ) : area s (1 / 2 + s) = 0 := by
  rw [area, beta_right, alpha, c_right]
  simp

/-! ## Differentiation on the overlap interval -/

private theorem deriv_sq (r : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
  simpa using (hasDerivAt_id' r).fun_pow 2

theorem hasDerivAt_a (s r : ℝ) : HasDerivAt (a s) (2 * r) r :=
  ((deriv_sq r).add_const (1 / 4)).sub_const (s ^ 2)

theorem hasDerivAt_b (s r : ℝ) : HasDerivAt (b s) (2 * r) r :=
  ((deriv_sq r).add_const (s ^ 2)).sub_const (1 / 4)

theorem hasDerivAt_c (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hr' : r < 1 / 2 + s) :
    HasDerivAt (c s) (r * (1 - 2 * a s r) / c s r) r := by
  have hd := (deriv_sq r).sub ((hasDerivAt_a s r).fun_pow 2)
  refine (hd.sqrt (radicand_pos hs hs' hr hr').ne').congr_deriv ?_
  change (2 * r - (2 : ℕ) * a s r ^ (2 - 1 : ℕ) * (2 * r)) / (2 * c s r) = _
  have hc := c_pos hs hs' hr hr'
  norm_num
  field_simp

/-- Both angle derivatives use the same identity for the squared length
of the vector with coordinates `u, v`, which is proportional to `r²`. -/
private theorem hasDerivAt_angle {u v : ℝ → ℝ} {u' v' : ℝ}
    (du : HasDerivAt u u' r) (dv : HasDerivAt v v' r)
    (hr : 0 < r) (hu : 0 < u r) (hv : 0 < v r)
    (h : r * (u r * u' + v r * v') = u r ^ 2 + v r ^ 2) :
    HasDerivAt (fun x => arctan (v x / u x)) ((u r - r * u') / (r * v r)) r := by
  refine (dv.fun_div du hu.ne').arctan.congr_deriv ?_
  have hn : 0 < u r ^ 2 + v r ^ 2 := by positivity
  rw [show 1 + (v r / u r) ^ 2 = (u r ^ 2 + v r ^ 2) / u r ^ 2 by field_simp]
  field_simp
  linear_combination u r * h

theorem hasDerivAt_alpha (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hr' : r < 1 / 2 + s) :
    HasDerivAt (alpha s) (-b s r / (r * c s r)) r := by
  have hc := c_pos hs hs' hr hr'
  refine (hasDerivAt_angle (hasDerivAt_a s r) (hasDerivAt_c hs hs' hr hr')
    (by linarith) (a_pos hs hs' hr) hc ?_).congr_deriv ?_
  · rw [c_sq hs hs' hr hr']
    field_simp
    ring
  · unfold a b
    ring

theorem hasDerivAt_beta (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hr' : r < 1 / 2 + s) :
    HasDerivAt (beta s) (-a s r / (r * c s r)) r := by
  have hc := c_pos hs hs' hr hr'
  refine (hasDerivAt_angle (hasDerivAt_b s r) (hasDerivAt_c hs hs' hr hr')
    (by linarith) (b_pos hs hr) hc ?_).congr_deriv ?_
  · rw [c_sq hs hs' hr hr']
    field_simp
    unfold a b
    ring
  · unfold a b
    ring

theorem hasDerivAt_area (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hr' : r < 1 / 2 + s) :
    HasDerivAt (area s) (-c s r / r) r := by
  have hd := ((hasDerivAt_alpha hs hs' hr hr').div_const 4).add
    ((hasDerivAt_beta hs hs' hr hr').const_mul (s ^ 2))
  refine (hd.sub ((hasDerivAt_c hs hs' hr hr').div_const 2)).congr_deriv ?_
  have hc := c_pos hs hs' hr hr'
  have hr0 : 0 < r := by linarith
  field_simp
  rw [c_sq hs hs' hr hr']
  unfold a b
  ring

theorem continuous_c (s : ℝ) : Continuous (c s) := by
  unfold c a
  fun_prop

theorem continuousAt_alpha (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r) :
    ContinuousAt (alpha s) r :=
  Real.continuousAt_arctan.comp
    ((continuous_c s).continuousAt.div (hasDerivAt_a s r).continuousAt (a_pos hs hs' hr).ne')

theorem continuousAt_beta (hs : 0 < s) (hr : 1 / 2 ≤ r) :
    ContinuousAt (beta s) r :=
  Real.continuousAt_arctan.comp
    ((continuous_c s).continuousAt.div (hasDerivAt_b s r).continuousAt (b_pos hs hr).ne')

theorem continuousAt_area (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r) :
    ContinuousAt (area s) r :=
  (((continuousAt_alpha hs hs' hr).div_const 4).add
    (continuousAt_const.mul (continuousAt_beta hs hr))).sub
      ((continuous_c s).continuousAt.div_const 2)

/-! ## Cauchy's mean value theorem and strict decrease -/

/-- The quotient of derivatives of the area and the angle on the overlap interval. -/
def slopeRatio (s r : ℝ) := (r ^ 2 - a s r ^ 2) / a s r

theorem hasDerivAt_slopeRatio (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r) :
    HasDerivAt (slopeRatio s) (2 * r * ((1 / 4 - s ^ 2) / a s r ^ 2 - 1)) r := by
  have ha := a_pos hs hs' hr
  have hd := (deriv_sq r).sub ((hasDerivAt_a s r).fun_pow 2)
  refine (hd.fun_div (hasDerivAt_a s r) ha.ne').congr_deriv ?_
  norm_num
  field_simp
  unfold a
  ring

theorem slopeRatio_strictAntiOn (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    StrictAntiOn (slopeRatio s) (Ici (1 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun x hx =>
    (hasDerivAt_slopeRatio hs hs' hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hx' : 1 / 2 ≤ x := interior_subset hx
  have ha := a_pos hs hs' hx'
  have h : 1 / 4 - s ^ 2 < a s x ^ 2 := by
    have hl : 1 / 2 - s ^ 2 ≤ a s x := by unfold a; nlinarith
    have hn : 0 ≤ 1 / 2 - s ^ 2 := by nlinarith
    nlinarith [pow_le_pow_left₀ hn hl 2, pow_pos hs 4]
  rw [(hasDerivAt_slopeRatio hs hs' hx').deriv]
  exact mul_neg_of_pos_of_neg (by linarith)
    (sub_neg.mpr ((div_lt_one (sq_pos_of_pos ha)).2 h))

theorem deriv_area_eq_slopeRatio_mul (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hr : 1 / 2 ≤ r) (hr' : r < 1 / 2 + s) :
    -c s r / r = slopeRatio s r * (-a s r / (r * c s r)) := by
  have ha := a_pos hs hs' hr
  have hc := c_pos hs hs' hr hr'
  have hr0 : 0 < r := by linarith
  rw [slopeRatio, ← c_sq hs hs' hr hr']
  field_simp

/-- Apply the mean value theorem up to tangency. Only continuity is needed there. -/
theorem exists_area_eq_beta_mul (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hr : 1 / 2 ≤ r) (hr' : r < 1 / 2 + s) :
    ∃ x ∈ Ioo r (1 / 2 + s), area s r = beta s r * slopeRatio s x := by
  obtain ⟨x, hx, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (area s) (fun t => -c s t / t) hr'
    (fun _ ht => (continuousAt_area hs hs' (hr.trans ht.1)).continuousWithinAt)
    (fun _ ht => hasDerivAt_area hs hs' (hr.trans ht.1.le) ht.2)
    (beta s) (fun t => -a s t / (t * c s t))
    (fun _ ht => (continuousAt_beta hs (hr.trans ht.1)).continuousWithinAt)
    (fun _ ht => hasDerivAt_beta hs hs' (hr.trans ht.1.le) ht.2)
  have hx' := hr.trans hx.1.le
  have hx0 : 0 < x := by linarith
  have hd : -a s x / (x * c s x) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (a_pos hs hs' hx').ne')
      (mul_ne_zero hx0.ne' (c_pos hs hs' hx' hx.2).ne')
  rw [area_right, beta_right, zero_sub, zero_sub,
    deriv_area_eq_slopeRatio_mul hs hs' hx' hx.2] at he
  refine ⟨x, hx, mul_right_cancel₀ hd ?_⟩
  linear_combination he

theorem area_pos (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hr' : r < 1 / 2 + s) : 0 < area s r := by
  obtain ⟨x, hx, he⟩ := exists_area_eq_beta_mul hs hs' hr hr'
  have hx' := hr.trans hx.1.le
  rw [he]
  exact mul_pos (beta_pos hs hs' hr hr')
    (div_pos (radicand_pos hs hs' hx' hx.2) (a_pos hs hs' hx'))

theorem area_lt_beta_mul_slopeRatio (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hr' : r < 1 / 2 + s) : area s r < beta s r * slopeRatio s r := by
  obtain ⟨x, hx, he⟩ := exists_area_eq_beta_mul hs hs' hr hr'
  rw [he]
  exact mul_lt_mul_of_pos_left
    (slopeRatio_strictAntiOn hs hs' hr (hr.trans hx.1.le) hx.1) (beta_pos hs hs' hr hr')

theorem area_div_beta_strictAntiOn (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    StrictAntiOn (fun t => area s t / beta s t) (Ico (1 / 2) (1 / 2 + s)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _) ?_ ?_
  · intro x hx
    exact ((continuousAt_area hs hs' hx.1).div (continuousAt_beta hs hx.1)
      (beta_pos hs hs' hx.1 hx.2).ne').continuousWithinAt
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := show x ∈ Ico (1 / 2) (1 / 2 + s) from interior_subset hx
  have hb := beta_pos hs hs' hx₁ hx₂
  have hd : -a s x / (x * c s x) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (a_pos hs hs' hx₁))
      (mul_pos (by linarith) (c_pos hs hs' hx₁ hx₂))
  rw [((hasDerivAt_area hs hs' hx₁ hx₂).fun_div
    (hasDerivAt_beta hs hs' hx₁ hx₂) hb.ne').deriv]
  refine div_neg_of_neg_of_pos (sub_neg.mpr ?_) (sq_pos_of_pos hb)
  rw [deriv_area_eq_slopeRatio_mul hs hs' hx₁ hx₂, mul_comm _ (beta s x), ← mul_assoc]
  exact mul_lt_mul_of_neg_right (area_lt_beta_mul_slopeRatio hs hs' hx₁ hx₂) hd

theorem F_overlap (hr : 1 / 2 ≤ r) (hr' : r < 1 / 2 + s) :
    F s r = area s r := ite_eq_left ⟨hr, hr'⟩

theorem G_overlap (hr : 1 / 2 ≤ r) (hr' : r < 1 / 2 + s) :
    G s r = beta s r / π := ite_eq_left ⟨hr, hr'⟩

/-- At the lower endpoint the derivative of the truncated function is taken
from the right. The untruncated sector formula has a two-sided derivative. -/
theorem hasDerivWithinAt_F (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hr : 1 / 2 ≤ r) (hr' : r < 1 / 2 + s) :
    HasDerivWithinAt (F s) (-c s r / r) (Ico (1 / 2) (1 / 2 + s)) r :=
  (hasDerivAt_area hs hs' hr hr').hasDerivWithinAt.congr
    (fun _ ht => F_overlap ht.1 ht.2) (F_overlap hr hr')

theorem hasDerivWithinAt_G (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hr : 1 / 2 ≤ r) (hr' : r < 1 / 2 + s) :
    HasDerivWithinAt (G s) (-a s r / (r * c s r) / π) (Ico (1 / 2) (1 / 2 + s)) r :=
  ((hasDerivAt_beta hs hs' hr hr').div_const π).hasDerivWithinAt.congr
    (fun _ ht => G_overlap ht.1 ht.2) (G_overlap hr hr')

theorem hasDerivAt_F (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hr : 1 / 2 < r) (hr' : r < 1 / 2 + s) : HasDerivAt (F s) (-c s r / r) r :=
  (hasDerivWithinAt_F hs hs' hr.le hr').hasDerivAt (Ico_mem_nhds_iff.mpr ⟨hr, hr'⟩)

theorem hasDerivAt_G (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hr : 1 / 2 < r) (hr' : r < 1 / 2 + s) :
    HasDerivAt (G s) (-a s r / (r * c s r) / π) r :=
  (hasDerivWithinAt_G hs hs' hr.le hr').hasDerivAt (Ico_mem_nhds_iff.mpr ⟨hr, hr'⟩)

theorem deriv_F_div_deriv_beta (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hr : 1 / 2 < r) (hr' : r < 1 / 2 + s) :
    deriv (F s) r / deriv (beta s) r = c s r ^ 2 / a s r := by
  have ha := a_pos hs hs' hr.le
  have hc := c_pos hs hs' hr.le hr'
  have hr₀ : 0 < r := by linarith
  rw [(hasDerivAt_F hs hs' hr hr').deriv, (hasDerivAt_beta hs hs' hr.le hr').deriv]
  field_simp

theorem F_no_overlap (hr : 1 / 2 + s ≤ r) : F s r = 0 :=
  ite_eq_right (fun h => hr.not_gt h.2)

theorem G_no_overlap (hr : 1 / 2 + s ≤ r) : G s r = 0 :=
  ite_eq_right (fun h => hr.not_gt h.2)

theorem F_pos (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hr' : r < 1 / 2 + s) : 0 < F s r := by
  rw [F_overlap hr hr']
  exact area_pos hs hs' hr hr'

theorem G_pos (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hr' : r < 1 / 2 + s) : 0 < G s r := by
  rw [G_overlap hr hr']
  exact div_pos (beta_pos hs hs' hr hr') pi_pos

theorem F_nonneg (hs : 0 < s) (hs' : s ≤ 1 / 2) (r : ℝ) : 0 ≤ F s r := by
  unfold F
  split
  · next h => exact (area_pos hs hs' h.1 h.2).le
  · exact le_rfl

theorem G_nonneg (hs : 0 < s) (hs' : s ≤ 1 / 2) (r : ℝ) : 0 ≤ G s r := by
  unfold G
  split
  · next h => exact (div_pos (beta_pos hs hs' h.1 h.2) pi_pos).le
  · exact le_rfl

theorem ratio_overlap (hr : 1 / 2 ≤ r) (hr' : r < 1 / 2 + s) :
    F s r / G s r = area s r / beta s r * π := by
  rw [F_overlap hr hr', G_overlap hr hr', div_div_eq_mul_div, div_mul_eq_mul_div]

theorem ratio_strictAntiOn (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    StrictAntiOn (fun t => F s t / G s t) (Ico (1 / 2) (1 / 2 + s)) := by
  intro x hx y hy hxy
  change F s y / G s y < F s x / G s x
  rw [ratio_overlap hx.1 hx.2, ratio_overlap hy.1 hy.2]
  exact mul_lt_mul_of_pos_right (area_div_beta_strictAntiOn hs hs' hx hy hxy) pi_pos

theorem ratio_antitoneOn (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    AntitoneOn (fun t => F s t / G s t) (Ici (1 / 2)) := by
  intro x hx y hy hxy
  rcases lt_or_ge y (1 / 2 + s) with h | h
  · exact (ratio_strictAntiOn hs hs').antitoneOn ⟨hx, hxy.trans_lt h⟩ ⟨hy, h⟩ hxy
  · change F s y / G s y ≤ F s x / G s x
    rw [F_no_overlap h, zero_div]
    exact div_nonneg (F_nonneg hs hs' x) (G_nonneg hs hs' x)

/-! ## Lower bound as a function of gap height -/

theorem L_no_overlap (hr : 1 / 2 + s ≤ r) : L s r = π * s ^ 2 := ite_eq_left hr

theorem L_overlap (hr' : r < 1 / 2 + s) :
    L s r = π * (2 * c s r - alpha s r) / (4 * beta s r) := ite_eq_right hr'.not_ge

theorem L_eq_sub_ratio (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r) :
    L s r = π * s ^ 2 - F s r / G s r := by
  rcases lt_or_ge r (1 / 2 + s) with h | h
  · have hb := beta_pos hs hs' hr h
    rw [L_overlap h, ratio_overlap hr h, area]
    field_simp
    ring
  · rw [L_no_overlap h, F_no_overlap h, zero_div, sub_zero]

theorem L_strictMonoOn (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    StrictMonoOn (L s) (Ico (1 / 2) (1 / 2 + s)) := by
  intro x hx y hy hxy
  rw [L_eq_sub_ratio hs hs' hx.1, L_eq_sub_ratio hs hs' hy.1]
  exact sub_lt_sub_left (ratio_strictAntiOn hs hs' hx hy hxy) _

theorem L_mono (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    MonotoneOn (L s) (Ici (1 / 2)) := by
  intro x hx y hy hxy
  rw [L_eq_sub_ratio hs hs' hx, L_eq_sub_ratio hs hs' hy]
  exact sub_le_sub_left (ratio_antitoneOn hs hs' hx hy hxy) _

theorem L_le_disk (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r) :
    L s r ≤ π * s ^ 2 := by
  rw [L_eq_sub_ratio hs hs' hr]
  exact sub_le_self _ (div_nonneg (F_nonneg hs hs' r) (G_nonneg hs hs' r))

/-! ## The gain estimate for a radial measure -/

theorem measurable_F (s : ℝ) : Measurable (F s) := by
  have hf : Measurable (area s) := by
    unfold area alpha beta c a b
    fun_prop
  exact Measurable.ite measurableSet_Ico hf measurable_const

theorem measurable_G (s : ℝ) : Measurable (G s) := by
  have hg : Measurable (fun x => beta s x / π) := by
    unfold beta c a b
    fun_prop
  exact Measurable.ite measurableSet_Ico hg measurable_const

theorem integrable_G [IsLocallyFiniteMeasure μ] (hs : 0 < s) : Integrable (G s) μ := by
  have hc : ContinuousOn (fun t => beta s t / π) (Icc (1 / 2) (1 / 2 + s)) :=
    fun _ ht => ((continuousAt_beta hs ht.1).div_const π).continuousWithinAt
  have hi : IntegrableOn (fun t => beta s t / π) (Ico (1 / 2) (1 / 2 + s)) μ :=
    hc.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have he : G s = (Ico (1 / 2) (1 / 2 + s)).indicator (fun t => beta s t / π) := by
    funext t
    by_cases h : t ∈ Ico (1 / 2) (1 / 2 + s)
    · rw [indicator_of_mem h, G_overlap h.1 h.2]
    · rw [indicator_of_notMem h, G]
      exact ite_eq_right h
  rw [he]
  exact hi.integrable_indicator measurableSet_Ico

theorem F_le_ratio_mul_G (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hr : 1 / 2 ≤ r) {t : ℝ} (ht : r ≤ t) :
    F s t ≤ F s r / G s r * G s t := by
  rcases lt_or_ge t (1 / 2 + s) with h | h
  · exact (div_le_iff₀ (G_pos hs hs' (hr.trans ht) h)).mp
      (ratio_antitoneOn hs hs' hr (hr.trans ht) ht)
  · rw [F_no_overlap h, G_no_overlap h, mul_zero]

theorem integrable_F_of_integrable_G (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hi : Integrable (G s) μ) : Integrable (F s) μ := by
  refine (hi.const_mul (F s (1 / 2) / G s (1 / 2))).mono'
    (measurable_F s).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (F_nonneg hs hs' t)]
  rcases le_or_gt (1 / 2 : ℝ) t with h | h
  · exact F_le_ratio_mul_G hs hs' le_rfl h
  · have hn : ¬(1 / 2 ≤ t ∧ t < 1 / 2 + s) := fun ht => h.not_ge ht.1
    rw [show F s t = 0 from ite_eq_right hn, show G s t = 0 from ite_eq_right hn, mul_zero]

theorem integrable_F [IsLocallyFiniteMeasure μ] (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    Integrable (F s) μ :=
  integrable_F_of_integrable_G hs hs' (integrable_G hs)

theorem integral_F_le_ratio (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hgap : ∀ᵐ t ∂μ, r ≤ t) (hi : Integrable (G s) μ) (hG : (∫ t, G s t ∂μ) ≤ 1) :
    (∫ t, F s t ∂μ) ≤ F s r / G s r := by
  calc
    _ ≤ ∫ t, F s r / G s r * G s t ∂μ :=
      integral_mono_ae (integrable_F_of_integrable_G hs hs' hi) (hi.const_mul _)
        (hgap.mono fun _ ht => F_le_ratio_mul_G hs hs' hr ht)
    _ = F s r / G s r * (∫ t, G s t ∂μ) := integral_const_mul _ _
    _ ≤ F s r / G s r := mul_le_of_le_one_right
      (div_nonneg (F_nonneg hs hs' r) (G_nonneg hs hs' r)) hG

theorem L_le_gain_of_integrable (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hgap : ∀ᵐ t ∂μ, r ≤ t) (hi : Integrable (G s) μ) (hG : (∫ t, G s t ∂μ) ≤ 1) :
    L s r ≤ gain s μ := by
  rw [L_eq_sub_ratio hs hs' hr, gain]
  exact sub_le_sub_left (integral_F_le_ratio hs hs' hr hgap hi hG) _

theorem L_le_gain [IsLocallyFiniteMeasure μ] (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hr : 1 / 2 ≤ r) (hgap : ∀ᵐ t ∂μ, r ≤ t) (hG : (∫ t, G s t ∂μ) ≤ 1) :
    L s r ≤ gain s μ :=
  L_le_gain_of_integrable hs hs' hr hgap (integrable_G hs) hG

theorem gain_of_no_overlap (hgap : ∀ᵐ t ∂μ, 1 / 2 + s ≤ t) :
    gain s μ = π * s ^ 2 := by
  have hz : F s =ᵐ[μ] 0 := hgap.mono fun _ ht => F_no_overlap ht
  rw [gain, integral_eq_zero_of_ae hz, sub_zero]

/-- Transfer the estimate to a full overlap function. Values below the gap
are immaterial, including the region of containment of one disk in the other. -/
theorem gain_eq_of_overlap_formula {K : ℝ → ℝ} (hr : 1 / 2 ≤ r)
    (hgap : ∀ᵐ t ∂μ, r ≤ t)
    (hover : ∀ t, r ≤ t → t < 1 / 2 + s → K t = area s t)
    (hzero : ∀ t, 1 / 2 + s ≤ t → K t = 0) :
    gain s μ = π * s ^ 2 - ∫ t, K t ∂μ := by
  have he : F s =ᵐ[μ] K := by
    filter_upwards [hgap] with t ht
    rcases lt_or_ge t (1 / 2 + s) with h | h
    · rw [F_overlap (hr.trans ht) h, hover t ht h]
    · rw [F_no_overlap h, hzero t h]
  rw [gain, integral_congr_ae he]

/-- Version before taking the radial pushforward, for any measurable radius map. -/
theorem L_le_gain_map {X : Type*} [MeasurableSpace X] {ν : Measure X} {ρ : X → ℝ}
    (hρ : AEMeasurable ρ ν) (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hgap : ∀ᵐ x ∂ν, r ≤ ρ x) (hi : Integrable (fun x => G s (ρ x)) ν)
    (hG : (∫ x, G s (ρ x) ∂ν) ≤ 1) :
    L s r ≤ π * s ^ 2 - ∫ x, F s (ρ x) ∂ν := by
  rw [← integral_map hρ (measurable_F s).aestronglyMeasurable]
  apply L_le_gain_of_integrable hs hs' hr
  · exact (ae_map_iff hρ measurableSet_Ici).2 hgap
  · exact (integrable_map_measure (measurable_G s).aestronglyMeasurable hρ).2 hi
  · rw [integral_map hρ (measurable_G s).aestronglyMeasurable]
    exact hG

theorem L_le_gain_of_lintegral (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hgap : ∀ᵐ t ∂μ, r ≤ t) (hG : (∫⁻ t, ENNReal.ofReal (G s t) ∂μ) ≤ 1) :
    L s r ≤ gain s μ := by
  have hn : 0 ≤ᵐ[μ] G s := ae_of_all _ (G_nonneg hs hs')
  have hm : AEStronglyMeasurable (G s) μ := (measurable_G s).aestronglyMeasurable
  have hi : Integrable (G s) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hm hn).mp
      (ne_of_lt (hG.trans_lt ENNReal.one_lt_top))
  refine L_le_gain_of_integrable hs hs' hr hgap hi ?_
  rw [integral_eq_lintegral_of_nonneg_ae hn hm]
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hG

/-! ## Rounding a squared height and omitting a disk -/

/-- A lower bound for the squared gap height can be used directly. -/
theorem L_mono_sq (hs : 0 < s) (hs' : s ≤ 1 / 2) {J : ℝ} (hJ : 1 / 4 ≤ J)
    (hr : 0 ≤ r) (h : J ≤ r ^ 2) : L s (√J) ≤ L s r := by
  have h₁ : 1 / 2 ≤ √J := Real.le_sqrt_of_sq_le (by linarith)
  have h₂ : √J ≤ r := Real.sqrt_le_iff.mpr ⟨hr, h⟩
  exact L_mono hs hs' h₁ (h₁.trans h₂) h₂

/-- When an estimate would be negative or the height is too small, omit the disk. -/
def optionalL (s r : ℝ) := if 1 / 2 ≤ r then max 0 (L s r) else 0

theorem optionalL_nonneg (s r : ℝ) : 0 ≤ optionalL s r := by
  unfold optionalL
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem optionalL_zero (r : ℝ) : optionalL 0 r = 0 := by
  unfold optionalL
  split
  · next h =>
      rw [L_no_overlap (s := 0) (by simpa using h)]
      simp
  · rfl

theorem optionalL_mono (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) : Monotone (optionalL s) := by
  rcases hs.eq_or_lt with hs₀ | hs₀
  · subst s
    intro x y _
    rw [optionalL_zero, optionalL_zero]
  intro x y hxy
  rcases le_or_gt (1 / 2 : ℝ) x with hx | hx
  · have hy := hx.trans hxy
    rw [optionalL, ite_eq_left hx, optionalL, ite_eq_left hy]
    exact max_le_max le_rfl (L_mono hs₀ hs' hx hy hxy)
  · rw [optionalL, ite_eq_right hx.not_ge]
    exact optionalL_nonneg _ _

theorem optionalL_mono_sq (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) {J : ℝ}
    (hr : 0 ≤ r) (h : J ≤ r ^ 2) : optionalL s (√J) ≤ optionalL s r :=
  optionalL_mono hs hs' (Real.sqrt_le_iff.mpr ⟨hr, h⟩)

theorem gain_zero (μ : Measure ℝ) : gain 0 μ = 0 := by
  have hz : F 0 = 0 := by
    funext t
    exact ite_eq_right (fun h => (show 1 / 2 ≤ t from h.1).not_gt (by simpa using h.2))
  simp [gain, hz]

/-- The optional bound is attained as a lower bound by choosing the proposed
disk or radius zero. A lower bound on the height suffices for the choice. -/
theorem exists_gain_ge_optionalL [IsLocallyFiniteMeasure μ]
    (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) (hgap : ∀ᵐ t ∂μ, r ≤ t)
    (hG : (∫ t, G s t ∂μ) ≤ 1) :
    ∃ t : ℝ, (t = 0 ∨ t = s) ∧ optionalL s r ≤ gain t μ := by
  rcases hs.eq_or_lt with hs₀ | hs₀
  · subst s
    exact ⟨0, Or.inl rfl, by rw [optionalL_zero, gain_zero]⟩
  unfold optionalL
  split
  · next hr =>
      rcases le_total (L s r) 0 with h | h
      · exact ⟨0, Or.inl rfl, by rw [max_eq_left h, gain_zero]⟩
      · exact ⟨s, Or.inr rfl, by rw [max_eq_right h]; exact L_le_gain hs₀ hs' hr hgap hG⟩
  · exact ⟨0, Or.inl rfl, (gain_zero μ).ge⟩

/-- The real inequality used in the overlap branch of the integer tests.
The lower bound `C` for `c s r` is at scale `M`, the upper bound `U` at
scale `M²`. Both angle bounds and the bound for π are at scale `M`. -/
theorem scaled_overlap_le_L (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hr' : r < 1 / 2 + s) {M P C U A B N : ℝ} (hM : 0 < M)
    (hP : P ≤ M * π) (hC : C ≤ M * c s r) (hU : M ^ 2 * c s r ≤ U)
    (hA : M * arctan (U / (M ^ 2 * a s r)) ≤ A)
    (hB : M * arctan (U / (M ^ 2 * b s r)) ≤ B)
    (hN₀ : 0 ≤ N) (hN : N ≤ 2 * C - A) :
    P * N / (4 * B) ≤ M * L s r := by
  have hangle {d : ℝ} (hd : 0 < d) :
      M * arctan (c s r / d) ≤ M * arctan (U / (M ^ 2 * d)) := by
    apply mul_le_mul_of_nonneg_left (arctan_mono _) hM.le
    calc
      _ = M ^ 2 * c s r / (M ^ 2 * d) := (mul_div_mul_left _ _ (pow_ne_zero 2 hM.ne')).symm
      _ ≤ _ := div_le_div_of_nonneg_right hU (by positivity)
  have ha : M * alpha s r ≤ A := (hangle (a_pos hs hs' hr)).trans hA
  have hb : M * beta s r ≤ B := (hangle (b_pos hs hr)).trans hB
  have hb₀ := beta_pos hs hs' hr hr'
  have hn : N ≤ M * (2 * c s r - alpha s r) := by linarith only [hC, hN, ha]
  have hp : 0 ≤ M * π := (mul_pos hM pi_pos).le
  calc
    _ ≤ M * π * (M * (2 * c s r - alpha s r)) / (4 * (M * beta s r)) :=
      div_le_div₀ (mul_nonneg hp (hN₀.trans hn)) (mul_le_mul hP hn hN₀ hp)
        (by positivity) (by linarith only [hb])
    _ = M * L s r := by rw [L_overlap hr']; field_simp

/-! ## Rigidity of the integral comparison on the overlap annulus -/

/-- Equality forces saturation of the angular bound. Below tangency all mass
is at the first allowed radius, with total mass `π / beta s r`. -/
theorem gain_eq_imp (hs : 0 < s) (hs' : s ≤ 1 / 2) (hr : 1 / 2 ≤ r)
    (hr' : r < 1 / 2 + s) (hgap : ∀ᵐ t ∂μ, r ≤ t)
    (hi : Integrable (G s) μ) (hG : (∫ t, G s t ∂μ) ≤ 1)
    (he : gain s μ = L s r) :
    (∫ t, G s t ∂μ) = 1 ∧ (∀ᵐ t ∂μ, t < 1 / 2 + s → t = r) ∧
      μ.real {r} = π / beta s r := by
  let q := F s r / G s r
  have hq : 0 < q := div_pos (F_pos hs hs' hr hr') (G_pos hs hs' hr hr')
  have hf : (∫ t, F s t ∂μ) = q := by
    rw [gain, L_eq_sub_ratio hs hs' hr] at he
    exact sub_right_inj.mp he
  have hle : F s ≤ᵐ[μ] (fun t => q * G s t) :=
    hgap.mono fun _ ht => F_le_ratio_mul_G hs hs' hr ht
  have hfi := integrable_F_of_integrable_G hs hs' hi
  have hsat : (∫ t, G s t ∂μ) = 1 := by
    have hm := integral_mono_ae hfi (hi.const_mul q) hle
    rw [hf, integral_const_mul] at hm
    exact le_antisymm hG (le_of_mul_le_mul_left (by rwa [mul_one]) hq)
  have heq : F s =ᵐ[μ] (fun t => q * G s t) := by
    apply (integral_eq_iff_of_ae_le hfi (hi.const_mul q) hle).mp
    rw [integral_const_mul, hsat, mul_one, hf]
  have hsupport : ∀ᵐ t ∂μ, t < 1 / 2 + s → t = r := by
    filter_upwards [hgap, heq] with t ht het
    intro ht'
    by_contra hn
    have hlt := ratio_strictAntiOn hs hs' ⟨hr, hr'⟩ ⟨hr.trans ht, ht'⟩
      (lt_of_le_of_ne ht (Ne.symm hn))
    exact ((div_lt_iff₀ (G_pos hs hs' (hr.trans ht) ht')).mp hlt).ne het
  refine ⟨hsat, hsupport, ?_⟩
  have hind : G s =ᵐ[μ] ({r} : Set ℝ).indicator (G s) := by
    filter_upwards [hsupport] with t ht
    by_cases htr : t = r
    · exact (indicator_of_mem (mem_singleton_iff.mpr htr) (G s)).symm
    · rw [indicator_of_notMem (mt mem_singleton_iff.mp htr)]
      exact G_no_overlap (le_of_not_gt (mt ht htr))
  rw [integral_congr_ae hind, integral_indicator (measurableSet_singleton _),
    integral_singleton, smul_eq_mul, G_overlap hr hr'] at hsat
  apply (eq_div_iff (beta_pos hs hs' hr hr').ne').mpr
  rw [← mul_div_assoc, div_eq_iff pi_ne_zero, one_mul] at hsat
  exact hsat

end MarkedGaps.Lens
