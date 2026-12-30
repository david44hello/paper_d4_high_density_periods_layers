-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
public import MarkedGaps.Moving
public import MarkedGaps.Window
public import MarkedGaps.AngleResidual
public import MarkedGaps.ArcFTCRotation

/-!
# Angular weights at a contact circle

Version 1.00. For a periodic weight, center the integration interval on the
frequency direction. The moving disks then select a single open arc. Integrating
a derivative on that arc gives a difference of rotated plane waves.
-/

@[expose] public section
noncomputable section
namespace MarkedGaps.ArcFTC

open Real MeasureTheory Set Metric CircleAverage AngleResidual
open scoped ComplexConjugate InnerProductSpace ContDiff

variable {s h α : ℝ}

theorem integral_angles_complex (f : ℝ → ℂ) :
    (∫ θ, f θ ∂CircleAverage.angles) = (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, f θ := by
  rw [CircleAverage.angles, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), intervalIntegral.integral_of_le (by positivity)]

theorem inner_n (φ θ : ℝ) : ⟪n φ, n θ⟫_ℝ = cos (θ - φ) := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, n, cos_sub]

/-- At contact, membership in a moving disk is a strict cosine inequality. -/
theorem mem_diskAt_iff (hs : 0 < s) (hh : 0 < h)
    (hcontact : 2 * s * h * cos α = h^2 + s^2 - 1/4) (φ θ : ℝ) :
    h • n φ ∈ Moving.diskAt s θ ↔ cos α < cos (θ - φ) := by
  rw [Moving.diskAt, mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1/2), norm_sub_sq_real, real_inner_smul_right,
    real_inner_smul_left, inner_n, norm_smul, norm_smul, norm_n, norm_n,
    Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hh.le]
  conv_rhs => rw [← mul_lt_mul_iff_right₀ (show 0 < 2 * s * h by positivity)]
  constructor <;> intro hlt <;> linarith only [hcontact, hlt]

private theorem arc_inter (hα : 0 ≤ α) (hαπ : α ≤ π) (φ : ℝ) :
    Ioc (φ - π) (φ + π) ∩ {θ : ℝ | cos α < cos (θ - φ)} = Ioo (φ - α) (φ + α) := by
  ext θ
  simp only [mem_inter_iff, mem_Ioc, mem_ofPred_eq, mem_Ioo]
  rw [← Real.cos_abs (θ - φ)]
  constructor
  · rintro ⟨⟨hl, hr⟩, hc⟩
    have hle : |θ - φ| ≤ π := abs_le.mpr ⟨by linarith, by linarith⟩
    have hlt := (strictAntiOn_cos.lt_iff_gt ⟨hα, hαπ⟩ ⟨abs_nonneg _, hle⟩).mp hc
    obtain ⟨hl', hr'⟩ := abs_lt.mp hlt
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hr⟩
    exact ⟨⟨by linarith, by linarith⟩, cos_lt_cos_of_nonneg_of_le_pi
      (abs_nonneg _) hαπ (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩

/-- A single interval formula, including when the arc crosses the end of the turn. -/
theorem multiplier_arc (hs : 0 < s) (hh : 0 < h) (hα : 0 ≤ α) (hαπ : α ≤ π)
    (hcontact : 2 * s * h * cos α = h^2 + s^2 - 1/4)
    {f : ℝ → ℂ} (hf : Function.Periodic f (2 * π)) (φ : ℝ) :
    multiplier s f (h • n φ) = (2 * π)⁻¹ • ∫ θ in (φ - α)..(φ + α), f θ := by
  let S := {θ : ℝ | cos α < cos (θ - φ)}
  have hm : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hp : Function.Periodic (S.indicator f) (2 * π) := by
    intro θ
    simp [S, Set.indicator, show θ + 2 * π - φ = θ - φ + 2 * π by ring,
      cos_add_two_pi, hf θ]
  have hi : (fun θ => f θ * (Moving.diskAt s θ).indicator (fun _ => (1 : ℂ)) (h • n φ)) =
      S.indicator f := by
    funext θ
    by_cases hc : cos α < cos (θ - φ) <;>
      simp [Set.indicator, S, mem_diskAt_iff hs hh hcontact, hc]
  have hshift := hp.intervalIntegral_add_eq 0 (φ - π)
  rw [zero_add, show φ - π + 2 * π = φ + π by ring] at hshift
  rw [multiplier, hi, integral_angles_complex, hshift,
    intervalIntegral.integral_of_le (by linarith [pi_pos] : φ - π ≤ φ + π),
    setIntegral_indicator hm, arc_inter hα hαπ, ← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by linarith : φ - α ≤ φ + α)]

theorem multiplier_const (hs : 0 < s) (hh : 0 < h) (hα : 0 < α) (hαπ : α < π)
    (hcontact : 2 * s * h * cos α = h^2 + s^2 - 1/4) (ξ : Plane) (hξ : ‖ξ‖ = h) :
    AngleResidual.multiplier s (fun _ => ((π / α : ℝ) : ℂ)) ξ = 1 := by
  obtain ⟨φ, rfl⟩ := exists_direction hξ
  rw [multiplier_arc hs hh hα.le hαπ.le hcontact (fun _ => rfl), intervalIntegral.integral_const,
    smul_smul, Complex.real_smul, ← Complex.ofReal_mul]
  have heq : (2 * π)⁻¹ * (φ + α - (φ - α)) * (π / α) = 1 := by
    field_simp
    ring
  rw [heq, Complex.ofReal_one]

/-- The factor `2π` cancels the normalization of `CircleAverage.angles`. -/
def angularDerivative (g : ℝ → ℂ) (θ : ℝ) : ℂ := (2 * π) • deriv g θ

variable {g : ℝ → ℂ}

theorem periodic_angularDerivative (hp : Function.Periodic g (2 * π)) :
    Function.Periodic (angularDerivative g) (2 * π) := by
  intro θ
  have hshift : (fun t => g (t + 2 * π)) = g := funext hp
  unfold angularDerivative
  rw [← deriv_comp_add_const, hshift]

theorem continuous_angularDerivative (hg : ContDiff ℝ 1 g) :
    Continuous (angularDerivative g) := by
  unfold angularDerivative
  exact (continuous_const (y := 2 * π)).smul hg.continuous_deriv_one

theorem bounded_angularDerivative (hg : ContDiff ℝ 1 g) (hp : Function.Periodic g (2 * π)) :
    ∃ C : ℝ, ∀ θ, ‖angularDerivative g θ‖ ≤ C := by
  have hb := (periodic_angularDerivative hp).isBounded_of_continuous
    (by positivity) (continuous_angularDerivative hg)
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  exact ⟨C, fun θ => hC _ (mem_range_self θ)⟩

theorem integral_angularDerivative (hg : ContDiff ℝ 1 g) (a b : ℝ) :
    (2 * π)⁻¹ • (∫ θ in a..b, angularDerivative g θ) = g b - g a := by
  unfold angularDerivative
  rw [intervalIntegral.integral_smul, inv_smul_smul₀ (by positivity : 2 * π ≠ 0)]
  exact intervalIntegral.integral_deriv_eq_sub (fun x _ => hg.differentiable (by simp) x)
    (hg.continuous_deriv_one.intervalIntegrable a b)

theorem mean_angularDerivative (hg : ContDiff ℝ 1 g) (hp : Function.Periodic g (2 * π)) :
    (∫ θ, angularDerivative g θ ∂CircleAverage.angles) = 0 := by
  have h0 := hp 0
  rw [zero_add] at h0
  rw [integral_angles_complex, integral_angularDerivative hg, h0, sub_self]

/-- The angular multiplier of a periodic derivative is its primitive's endpoint difference. -/
theorem multiplier_angularDerivative (hs : 0 < s) (hh : 0 < h) (hα : 0 ≤ α) (hαπ : α ≤ π)
    (hcontact : 2 * s * h * cos α = h^2 + s^2 - 1/4)
    (hg : ContDiff ℝ 1 g) (hp : Function.Periodic g (2 * π)) (φ : ℝ) :
    multiplier s (angularDerivative g) (h • n φ) = g (φ + α) - g (φ - α) := by
  rw [multiplier_arc hs hh hα hαπ hcontact (periodic_angularDerivative hp),
    integral_angularDerivative hg]

/-- Shift the wave by one arc half-width so that the upper endpoint is the original wave. -/
def primitive (h α : ℝ) (a : Plane) (θ : ℝ) : ℂ :=
  conj (Window.wave a (h • n (θ - α)))

theorem periodic_primitive (h α : ℝ) (a : Plane) :
    Function.Periodic (primitive h α a) (2 * π) := by
  intro θ
  simp [primitive, show θ + 2 * π - α = θ - α + 2 * π by ring, n,
    cos_add_two_pi, sin_add_two_pi]

theorem contDiff_primitive (h α : ℝ) (a : Plane) :
    ContDiff ℝ 1 (primitive h α a) := by
  have hn : ContDiff ℝ ∞ n := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i <;> simp [n] <;> fun_prop
  have hd : ContDiff ℝ ∞ (fun θ : ℝ => h • n (θ - α)) :=
    (hn.comp (contDiff_id.sub contDiff_const)).const_smul h
  exact (Complex.conjCLE.contDiff.comp ((FiniteJoint.contDiff_wave a).comp hd)).of_le (by simp)

/-- Pulling a rotation back through the frequency argument rotates the displacement forward. -/
theorem wave_n_sub (a : Plane) (h φ θ : ℝ) :
    Window.wave a (h • n (φ - θ)) = Window.wave (rot θ a) (h • n φ) := by
  rw [n_sub, ← map_smul, Window.wave, Window.wave, LinearIsometryEquiv.inner_map_eq_flip,
    LinearIsometryEquiv.symm_symm]

theorem multiplier_primitive (hs : 0 < s) (hh : 0 < h) (hα : 0 ≤ α) (hαπ : α ≤ π)
    (hcontact : 2 * s * h * cos α = h^2 + s^2 - 1/4) (a ξ : Plane) (hξ : ‖ξ‖ = h) :
    multiplier s (angularDerivative (primitive h α a)) ξ =
      conj (Window.wave a ξ) - conj (Window.wave (rot (2 * α) a) ξ) := by
  obtain ⟨φ, rfl⟩ := exists_direction hξ
  rw [multiplier_angularDerivative hs hh hα hαπ hcontact (contDiff_primitive h α a)
    (periodic_primitive h α a)]
  unfold primitive
  rw [add_sub_cancel_right, show φ - α - α = φ - 2 * α by ring, wave_n_sub]

/-- A single bounded continuous mean-zero weight works simultaneously on the entire circle. -/
theorem exists_weight (hs : 0 < s) (hh : 0 < h) (hα : 0 < α) (hαπ : α < π)
    (hcontact : 2 * s * h * cos α = h^2 + s^2 - 1/4) (a : Plane) :
    ∃ f : ℝ → ℂ, Continuous f ∧ (∃ C : ℝ, ∀ θ, ‖f θ‖ ≤ C) ∧
      (∫ θ, f θ ∂CircleAverage.angles) = 0 ∧
      ∀ ξ : Plane, ‖ξ‖ = h → AngleResidual.multiplier s f ξ =
        conj (Window.wave a ξ) - conj (Window.wave (rot (2 * α) a) ξ) := by
  have hg := contDiff_primitive h α a
  have hp := periodic_primitive h α a
  exact ⟨angularDerivative (primitive h α a), continuous_angularDerivative hg,
    bounded_angularDerivative hg hp, mean_angularDerivative hg hp,
    multiplier_primitive hs hh hα.le hαπ.le hcontact a⟩

/-! ### The two contact circles -/

theorem square_contact :
    2 * (1/2) * (1/√2) * cos (π/4) = (1/√2)^2 + (1/2)^2 - 1/4 := by
  rw [cos_pi_div_four]
  field_simp
  norm_num [Real.sq_sqrt]

theorem triangle_contact :
    2 * (1/√3/2) * (1/√3) * cos (π/3) = (1/√3)^2 + (1/√3/2)^2 - 1/4 := by
  rw [cos_pi_div_three]
  field_simp
  norm_num [Real.sq_sqrt]

theorem multiplier_four (ξ : Plane) (hξ : ‖ξ‖ = 1/√2) :
    multiplier (1/2) (fun _ => 4) ξ = 1 := by
  have h := multiplier_const (by norm_num) (by positivity) (by positivity)
    (by linarith [pi_pos]) square_contact ξ hξ
  simpa [show π / (π/4) = 4 by field_simp] using h

theorem multiplier_three (ξ : Plane) (hξ : ‖ξ‖ = 1/√3) :
    multiplier (1/√3/2) (fun _ => 3) ξ = 1 := by
  have h := multiplier_const (by positivity) (by positivity) (by positivity)
    (by linarith [pi_pos]) triangle_contact ξ hξ
  simpa [show π / (π/3) = 3 by field_simp] using h

end MarkedGaps.ArcFTC
