-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Twin

@[expose] public section
noncomputable section
namespace FourierGaps.Line

set_option autoImplicit false

open Filter
open scoped Topology ComplexConjugate

theorem tilt_liouville {G : ℂ → ℂ} {a b : ℝ} (hg : Differentiable ℂ G)
    (hu : UpBound a G) (hl : UpBound b (LowerMirror G))
    (hs : ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → ‖G z‖ ≤ C)
    (hab : a + b < 0) : ∀ z, G z = 0 := by
  obtain ⟨A, hA, hU⟩ := hu
  obtain ⟨B, hB, hL⟩ := hl
  obtain ⟨C, hC⟩ := hs
  let t : ℝ := (a - b) / 2
  let r : ℝ := (a + b) / 2
  have hr : r < 0 := by
    dsimp [r]
    linarith only [hab]
  let c : ℂ := Complex.I * (t : ℂ)
  let F : ℂ → ℂ := fun z => G z * Complex.exp (c * z)
  have hF : Differentiable ℂ F := by
    have hlin : Differentiable ℂ (fun z : ℂ => c * z) :=
      (differentiable_id : Differentiable ℂ (id : ℂ → ℂ)).const_mul c
    exact hg.mul hlin.cexp
  have hnorm (z : ℂ) :
      ‖F z‖ = ‖G z‖ * Real.exp (-(t * z.im)) := by
    have hre : (c * z).re = -(t * z.im) := by
      simp [c, Complex.mul_re, Complex.mul_im]
    simp only [F, norm_mul, Complex.norm_exp, hre]
  have hshift (z : ℂ) (D x : ℝ) (h : ‖G z‖ ≤ D * Real.exp x) :
      ‖F z‖ ≤ D * Real.exp (x - t * z.im) := by
    rw [hnorm, sub_eq_add_neg, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  -- The midpoint tilt gives the same negative rate in both half-planes.
  have hupper (z : ℂ) (hz : 1 ≤ z.im) :
      ‖F z‖ ≤ A * Real.exp (r * z.im) := by
    rw [show r * z.im = a * z.im - t * z.im by
      dsimp [r, t]
      ring]
    exact hshift z A (a * z.im) (hU z hz)
  have hlower (z : ℂ) (hz : 1 ≤ -z.im) :
      ‖F z‖ ≤ B * Real.exp (r * (-z.im)) := by
    have hz' : 1 ≤ (conj z).im := by
      rw [Complex.conj_im]
      exact hz
    have hG : ‖G z‖ ≤ B * Real.exp (b * (-z.im)) := by
      simpa only [LowerMirror, starRingEnd_self_apply, Complex.norm_conj,
        Complex.conj_im] using hL (conj z) hz'
    rw [show r * (-z.im) = b * (-z.im) - t * z.im by
      dsimp [r, t]
      ring]
    exact hshift z B (b * (-z.im)) hG
  have htail (D y : ℝ) (hD : 0 < D) (hy : 1 ≤ y) :
      D * Real.exp (r * y) ≤ D := by
    apply mul_le_of_le_one_right hD.le
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg hr.le (zero_le_one.trans hy))
  -- The exponential multiplier is uniformly bounded on the central strip.
  have hstrip (z : ℂ) (hz : |z.im| ≤ 1) :
      ‖F z‖ ≤ C * Real.exp |t| := by
    have he : -(t * z.im) ≤ |t| := by
      refine (neg_le_abs (t * z.im)).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg t) hz
    rw [hnorm]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
      (norm_nonneg (G z))).trans
        (mul_le_mul_of_nonneg_right (hC z hz) (Real.exp_pos |t|).le)
  have hbounded : Bornology.IsBounded (Set.range F) := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨max (max A B) (C * Real.exp |t|), ?_⟩
    rintro _ ⟨z, rfl⟩
    rcases le_total 1 z.im with hz | hz
    · exact ((hupper z hz).trans (htail A z.im hA hz)).trans
        ((le_max_left A B).trans (le_max_left _ _))
    rcases le_total 1 (-z.im) with hz' | hz'
    · exact ((hlower z hz').trans (htail B (-z.im) hB hz')).trans
        ((le_max_right A B).trans (le_max_left _ _))
    have hmid : |z.im| ≤ 1 := by
      exact abs_le.mpr ⟨by linarith only [hz'], hz⟩
    exact (hstrip z hmid).trans (le_max_right (max A B) _)
  -- Liouville makes the tilted function constant.
  have hconst (z w : ℂ) : F z = F w :=
    hF.apply_eq_apply_of_bounded hbounded z w
  -- Decay along the positive imaginary axis forces the constant to vanish.
  have hdec : Tendsto (fun y : ℝ => Real.exp (r * y)) atTop (𝓝 0) := by
    have ht : Tendsto (fun y : ℝ => r * y) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg hr
    exact Real.tendsto_exp_atBot.comp ht
  have hlim : Tendsto (fun y : ℝ => A * Real.exp (r * y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdec.const_mul A
  intro z
  have hzero : ‖F z‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have him : ((y : ℂ) * Complex.I).im = y := by
      rw [Complex.mul_I_im, Complex.ofReal_re]
    have hy' : 1 ≤ ((y : ℂ) * Complex.I).im := by
      rw [him]
      exact hy
    have h := hupper ((y : ℂ) * Complex.I) hy'
    rw [him] at h
    change ‖F z‖ ≤ A * Real.exp (r * y)
    rw [hconst z ((y : ℂ) * Complex.I)]
    exact h
  have heq : F z = 0 :=
    norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _))
  change G z * Complex.exp (c * z) = 0 at heq
  exact (mul_eq_zero.mp heq).resolve_right (Complex.exp_ne_zero (c * z))

end FourierGaps.Line
