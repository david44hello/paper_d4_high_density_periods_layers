-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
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
public import MarkedGaps.Residual
public import MarkedGaps.Moving

/-!
# Angular averages of sampled residuals

Version 1.00. Interchange angular and frequency integrals and bound the
mean square of the residual on any finite set of occurrences.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.AngleResidual

open MeasureTheory Metric Window CircleAverage
open scoped ComplexConjugate

/-- The moving half-disk indicator averaged against an angular weight. -/
def multiplier (s : ℝ) (f : ℝ → ℂ) (ξ : Plane) : ℂ :=
  ∫ θ, f θ * (Moving.diskAt s θ).indicator (fun _ => (1 : ℂ)) ξ ∂CircleAverage.angles

variable {X : Marked} {w c : X.Site → ℂ} {u s C : ℝ} {f : ℝ → ℂ}

/-- The open disks exclude even the outer boundary of their union. -/
theorem multiplier_eq_zero (hs : 0 ≤ s) {ξ : Plane} (hξ : 1 / 2 + s ≤ ‖ξ‖) :
    multiplier s f ξ = 0 := by
  have h (θ : ℝ) : ξ ∉ Moving.diskAt s θ := by
    intro hmem
    have ht := dist_triangle ξ (s • n θ) 0
    rw [dist_zero_right, dist_zero_right, norm_smul, norm_n, mul_one,
      Real.norm_of_nonneg hs] at ht
    linarith only [ht, hξ, mem_ball.mp hmem]
  simp [multiplier, Set.indicator_of_notMem, h]

/-- The pointwise support is contained in the open outer disk. -/
theorem support_multiplier_subset (hs : 0 ≤ s) :
    Function.support (multiplier s f) ⊆ ball (0 : Plane) (1 / 2 + s) := by
  intro ξ hξ
  rw [mem_ball, dist_zero_right]
  exact lt_of_not_ge fun h => hξ (multiplier_eq_zero hs h)

private theorem measurable_diskAt (s : ℝ) :
    MeasurableSet {p : ℝ × Plane | p.2 ∈ Moving.diskAt s p.1} := by
  simp only [Moving.diskAt, mem_ball]
  exact measurableSet_lt (by fun_prop) measurable_const

/-- Angular integration preserves measurability in frequency. -/
theorem measurable_multiplier (s : ℝ) (hf : Measurable f) :
    Measurable (multiplier s f) := by
  let S := {p : ℝ × Plane | p.2 ∈ Moving.diskAt s p.1}
  have hm : Measurable (fun p : ℝ × Plane =>
      f p.1 * S.indicator (fun _ => (1 : ℂ)) p) :=
    (hf.comp measurable_fst).mul (measurable_const.indicator (measurable_diskAt s))
  exact (hm.stronglyMeasurable.integral_prod_left' (μ := angles)).measurable

/-- The normalized angular measure preserves the uniform bound. -/
theorem norm_multiplier_le (s : ℝ) (hC : ∀ θ, ‖f θ‖ ≤ C) (ξ : Plane) :
    ‖multiplier s f ξ‖ ≤ C := by
  unfold multiplier
  have hb (θ : ℝ) :
      ‖f θ * (Moving.diskAt s θ).indicator (fun _ => (1 : ℂ)) ξ‖ ≤ C := by
    by_cases h : ξ ∈ Moving.diskAt s θ
    · simpa [h] using hC θ
    · simpa [h] using (norm_nonneg (f θ)).trans (hC θ)
  simpa using norm_integral_le_of_norm_le_const (μ := angles) (ae_of_all _ hb)

private theorem integrable_weight (hf : Continuous f) (hC : ∀ θ, ‖f θ‖ ≤ C) :
    Integrable f angles :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

/-- Truncate the frequency factor to the unit ball before using product
integrability. The disk indicator then removes the truncation. -/
private theorem integrable_kernel (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hf : Integrable f angles) {g : Plane → ℂ} (hg : Continuous g) :
    Integrable (fun p : ℝ × Plane =>
      f p.1 * (Moving.diskAt s p.1).indicator (fun _ => (1 : ℂ)) p.2 * g p.2)
      (angles.prod volume) := by
  have hi : IntegrableOn g (ball 0 1) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have hj := (hf.mul_prod (hi.integrable_indicator isOpen_ball.measurableSet)).indicator
    (measurable_diskAt s)
  refine hj.congr (ae_of_all _ fun p => ?_)
  by_cases h : p.2 ∈ Moving.diskAt s p.1
  · simp [h, Moving.disk_sub hs.le hs' p.1 h]
  · simp [h]

/-- Fubini for the weighted moving disks, with a continuous frequency factor. -/
theorem integral_multiplier (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hf : Integrable f angles) {g : Plane → ℂ} (hg : Continuous g) :
    (∫ ξ, multiplier s f ξ * g ξ) =
      ∫ θ, f θ * (∫ ξ, (Moving.diskAt s θ).indicator (fun _ => (1 : ℂ)) ξ * g ξ)
        ∂angles := by
  have hi := integrable_kernel hs hs' hf hg
  have he := (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
  simp only [integral_mul_const] at he
  unfold multiplier
  rw [← he]
  simp only [mul_assoc, integral_const_mul]

private theorem continuous_amp (hc : Summable c) (hw : ∀ i, ‖w i‖ = 1) :
    Continuous (amp X w c) := by
  unfold amp
  refine continuous_tsum
    (fun i => continuous_const.mul (FiniteJoint.contDiff_wave (X.pos i)).continuous)
    hc.norm fun i ξ => ?_
  have h : ‖wave (X.pos i) ξ‖ = 1 := Circle.norm_coe _
  simp [h, hw]

private theorem continuous_sample (hc : Summable c) (hw : ∀ i, ‖w i‖ = 1) (i : X.Site) :
    Continuous (fun ξ => amp X w c ξ * conj (wave (X.pos i) ξ)) :=
  (continuous_amp hc hw).mul (FiniteJoint.contDiff_wave (X.pos i)).continuous.conj

/-- Sampling the angular multiplier commutes with angular averaging. -/
theorem field_multiplier (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hf : Continuous f) (hC : ∀ θ, ‖f θ‖ ≤ C)
    (hc : Summable c) (hw : ∀ i, ‖w i‖ = 1) (i : X.Site) :
    Residual.field X w c u (multiplier s f) i =
      ∫ θ, f θ * Residual.field X w c u
        ((Moving.diskAt s θ).indicator (fun _ => 1)) i ∂CircleAverage.angles := by
  simp only [Residual.field, mul_assoc]
  simp_rw [mul_left_comm (f _) (u : ℂ)⁻¹]
  rw [integral_const_mul]
  exact congrArg ((u : ℂ)⁻¹ * ·)
    (integral_multiplier hs hs' (integrable_weight hf hC) (continuous_sample hc hw i))

private theorem integrable_disk_field (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hf : Integrable f angles) (hc : Summable c) (hw : ∀ i, ‖w i‖ = 1) (i : X.Site) :
    Integrable (fun θ => f θ * Residual.field X w c u
      ((Moving.diskAt s θ).indicator (fun _ => 1)) i) angles := by
  have hi := (integrable_kernel hs hs' hf (continuous_sample hc hw i)).integral_prod_left
  simp only [mul_assoc, integral_const_mul] at hi
  simp only [Residual.field, mul_assoc]
  simp_rw [mul_left_comm (f _) (u : ℂ)⁻¹]
  exact hi.const_mul _

/-- Cauchy–Schwarz against the constant function, applied one site at a time.
The pointwise bound supplies integrability of each square. -/
private theorem sum_norm_integral_sq_le {ι : Type*} (I : Finset ι)
    (g : ι → ℝ → ℂ) (hg : ∀ i, Integrable (g i) angles)
    {b : ℝ → ℝ} (hb : Integrable b angles)
    (h : ∀ θ, ∑ i ∈ I, ‖g i θ‖ ^ 2 ≤ b θ) :
    ∑ i ∈ I, ‖∫ θ, g i θ ∂angles‖ ^ 2 ≤ ∫ θ, b θ ∂angles := by
  have hi (i : ι) (hi : i ∈ I) : Integrable (fun θ => ‖g i θ‖ ^ 2) angles := by
    refine hb.mono_nonneg ((hg i).aemeasurable.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun θ => ?_)
    exact le_trans (Finset.single_le_sum (f := fun j => ‖g j θ‖ ^ 2)
      (fun _ _ => sq_nonneg _) hi) (h θ)
  refine le_trans ?_ (integral_mono (integrable_finsetSum I hi) hb h)
  rw [integral_finsetSum I hi]
  refine Finset.sum_le_sum fun i hi' => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm (g i)) 2).trans ?_
  exact (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (continuous_id.pow 2).continuousOn
    isClosed_Ici (ae_of_all _ fun θ => norm_nonneg (g i θ)) (hg i).norm (hi i hi')

private theorem narrow_diskAt (s θ : ℝ) : Narrow (Moving.diskAt s θ) := by
  refine ⟨isOpen_ball, isBounded_ball, fun x hx y hy => ?_⟩
  linarith only [mem_ball.mp hx, mem_ball.mp hy, dist_triangle_right x y (s • n θ)]

/-- Integrating the finite-set sampling bound against the angular probability
measure controls the error by the average missing spectral mass. -/
theorem residual_le (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hf : Continuous f) (hC : ∀ θ, ‖f θ‖ ≤ C)
    (hu : 0 < u) (hgap : X.Gap (fun _ => 1) 1 u)
    (hc : Window.Normalized X u c) (hw : ∀ i, ‖w i‖ = 1) (I : Finset X.Site) :
    ∑ i ∈ I, ‖Residual.field X w c u (multiplier s f) i -
      (∫ θ, f θ ∂CircleAverage.angles) * c i * w i‖ ^ 2 ≤
      C ^ 2 * u * (1 - ∫ θ, (Window.spectrum X w c u).real (Moving.diskAt s θ)
        ∂CircleAverage.angles) := by
  let A (i : X.Site) (θ : ℝ) := Residual.field X w c u
    ((Moving.diskAt s θ).indicator (fun _ => 1)) i
  let r (i : X.Site) (θ : ℝ) := f θ * A i θ - f θ * (c i * w i)
  let m (θ : ℝ) := (spectrum X w c u).real (Moving.diskAt s θ)
  have hfi := integrable_weight hf hC
  have hA (i : X.Site) : Integrable (fun θ => f θ * A i θ) angles :=
    integrable_disk_field hs hs' hfi hc.1 hw i
  have hr (i : X.Site) : Integrable (r i) angles :=
    (hA i).sub (hfi.mul_const (c i * w i))
  have he (i : X.Site) : Residual.field X w c u (multiplier s f) i -
      (∫ θ, f θ ∂angles) * c i * w i = ∫ θ, r i θ ∂angles := by
    unfold r
    rw [integral_sub (hA i) (hfi.mul_const _), integral_mul_const,
      field_multiplier hs hs' hf hC hc.1 hw, mul_assoc]
  have := WindowMeasure.isLocallyFiniteMeasure_spectrum u (continuous_amp hc.1 hw)
  have hm : Integrable m angles :=
    (average_mass (spectrum X w c u) (Moving.diskAt s) (measurable_diskAt s)
      (Moving.disk_sub hs.le hs')).1
  have hbound (θ : ℝ) : ∑ i ∈ I, ‖r i θ‖ ^ 2 ≤ C ^ 2 * u * (1 - m θ) := by
    calc
      _ = ‖f θ‖ ^ 2 * ∑ i ∈ I, ‖A i θ - c i * w i‖ ^ 2 := by
        simp only [r, ← mul_sub, norm_mul, mul_pow, Finset.mul_sum]
      _ ≤ C ^ 2 * (u * (1 - m θ)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC θ) 2)
          (Residual.residual_le hu hgap hc hw (narrow_diskAt s θ) I)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  simp_rw [he]
  refine (sum_norm_integral_sq_le I r hr (b := fun θ => C ^ 2 * u * (1 - m θ))
    (((integrable_const (1 : ℝ)).sub hm).const_mul (C ^ 2 * u)) hbound).trans_eq ?_
  rw [integral_const_mul, integral_sub (integrable_const _) hm]
  simp [m]

end MarkedGaps.AngleResidual
