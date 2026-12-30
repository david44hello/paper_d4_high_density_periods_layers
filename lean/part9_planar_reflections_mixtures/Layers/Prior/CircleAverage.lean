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
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Circular averages of moving disk and sector masses

Version 1.00. The angular parameter has the uniform probability law on one turn.
-/

@[expose] public section
noncomputable section

abbrev MarkedGaps.Plane := EuclideanSpace ℝ (Fin 2)

namespace MarkedGaps.CircleAverage

open Real MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal

/-- The direction at angle `θ`. -/
def n (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

/-- Lebesgue probability measure on one full turn, with angles in radians. -/
def angles : Measure ℝ :=
  (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ioc 0 (2 * π))

instance : IsProbabilityMeasure angles where
  measure_univ := by
    rw [angles, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.inv_mul_cancel]
    · exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    · exact ENNReal.ofReal_ne_top

theorem integral_angles (f : ℝ → ℝ) :
    (∫ θ, f θ ∂angles) = (∫ θ in Ioc 0 (2 * π), f θ) / (2 * π) := by
  rw [angles, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, div_eq_inv_mul]

@[simp] theorem norm_n (θ : ℝ) : ‖n θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simp [n]

@[fun_prop] theorem continuous_n : Continuous n := by
  change Continuous ((WithLp.toLp 2) ∘ fun θ : ℝ => ![cos θ, sin θ])
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

/-- A phase is needed only pointwise, so no measurable choice of argument is required. -/
theorem exists_phase (x : Plane) :
    ∃ φ : ℝ, ∀ θ : ℝ, ⟪x, n θ⟫_ℝ = ‖x‖ * cos (θ - φ) := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hz : ‖z‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [z, sq]
  refine ⟨z.arg, fun θ => ?_⟩
  rw [Real.cos_sub, ← hz, mul_add, mul_left_comm ‖z‖, Complex.norm_mul_cos_arg,
    mul_left_comm ‖z‖, Complex.norm_mul_sin_arg]
  simp [PiLp.inner_apply, Fin.sum_univ_two, n, z]

/-- Integrate one period centered at the peak of the cosine. The strict inequality
selects the open arc, including the degenerate cases of half-width zero or π. -/
theorem angles_cos_lt (φ : ℝ) {a : ℝ} (ha : 0 ≤ a) (haπ : a ≤ π) :
    angles.real {θ | cos a < cos (θ - φ)} = a / π := by
  let S := {θ : ℝ | cos a < cos θ}
  let f : ℝ → ℝ := S.indicator 1
  have hm : MeasurableSet {θ : ℝ | cos a < cos (θ - φ)} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hper : Function.Periodic f (2 * π) := by
    intro t
    simp [f, S, Set.indicator, Real.cos_add_two_pi]
  have heq : Ioc (-π) π ∩ S = Ioo (-a) a := by
    ext t
    simp only [S, mem_inter_iff, mem_Ioc, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨⟨ht, ht'⟩, hc⟩
      rw [← Real.cos_abs t] at hc
      exact abs_lt.mp ((strictAntiOn_cos.lt_iff_gt ⟨ha, haπ⟩
        ⟨abs_nonneg _, abs_le.mpr ⟨ht.le, ht'⟩⟩).mp hc)
    · rintro ⟨ht, ht'⟩
      refine ⟨⟨lt_of_le_of_lt (neg_le_neg haπ) ht, ht'.le.trans haπ⟩, ?_⟩
      rw [← Real.cos_abs t]
      exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) haπ (abs_lt.mpr ⟨ht, ht'⟩)
  rw [← integral_indicator_one hm, integral_angles]
  change (∫ θ in Ioc 0 (2 * π), f (θ - φ)) / (2 * π) = a / π
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
    intervalIntegral.integral_comp_sub_right f, show 2 * π - φ = 0 - φ + 2 * π by ring,
    hper.intervalIntegral_add_eq (0 - φ) (-π), show -π + 2 * π = π by ring,
    intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  have hS : MeasurableSet S := measurableSet_lt measurable_const Real.continuous_cos.measurable
  unfold f
  rw [setIntegral_indicator hS, heq]
  simp only [Pi.one_apply]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith)]
  simp only [smul_eq_mul, mul_one]
  ring

/-- The angular fraction of the directions in a cone about a nonzero point. -/
theorem angles_cone (x : Plane) (hx : 0 < ‖x‖) {a : ℝ} (ha : 0 ≤ a) (haπ : a ≤ π) :
    angles.real {θ | ‖x‖ * cos a < ⟪x, n θ⟫_ℝ} = a / π := by
  obtain ⟨φ, hφ⟩ := exists_phase x
  simp_rw [hφ, mul_lt_mul_iff_right₀ hx]
  exact angles_cos_lt φ ha haπ

variable (η : Measure Plane) [IsLocallyFiniteMeasure η]

/-- Fubini for a jointly measurable family of subsets of a fixed bounded ball.
Local finiteness suffices even when the ambient measure has infinite total mass. -/
theorem average_mass (E : ℝ → Set Plane)
    (hm : MeasurableSet {p : ℝ × Plane | p.2 ∈ E p.1}) {R : ℝ}
    (hb : ∀ θ, E θ ⊆ ball (0 : Plane) R) :
    Integrable (fun θ => η.real (E θ)) angles ∧
    Integrable (fun x => angles.real {θ | x ∈ E θ}) η ∧
    (∫ θ, η.real (E θ) ∂angles) = ∫ x, angles.real {θ | x ∈ E θ} ∂η := by
  let S := {p : ℝ × Plane | p.2 ∈ E p.1}
  let f : ℝ × Plane → ℝ := S.indicator 1
  have hsub : S ⊆ univ ×ˢ ball (0 : Plane) R := fun p hp => ⟨mem_univ _, hb p.1 hp⟩
  have hfin : (angles.prod η) S < ∞ := by
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [Measure.prod_prod, measure_univ, one_mul]
    exact measure_ball_lt_top
  have hi : Integrable f (angles.prod η) :=
    (integrableOn_const hfin.ne).integrable_indicator hm
  have left : (fun θ => ∫ x, f (θ, x) ∂η) = (fun θ => η.real (E θ)) := by
    funext θ
    exact integral_indicator_one (μ := η) (s := E θ) (measurable_prodMk_left hm)
  have right : (fun x => ∫ θ, f (θ, x) ∂angles) =
      (fun x => angles.real {θ | x ∈ E θ}) := by
    funext x
    exact integral_indicator_one (μ := angles) (s := {θ | x ∈ E θ}) (measurable_prodMk_right hm)
  rw [← left, ← right]
  exact ⟨hi.integral_prod_left, hi.integral_prod_right,
    (integral_prod f hi).symm.trans (integral_prod_symm f hi)⟩

omit [IsLocallyFiniteMeasure η] in
theorem map_norm_Iio (H : ℝ) :
    (η.map (fun x => ‖x‖)) (Iio H) = η (ball 0 H) := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
  congr 1
  ext x
  simp [mem_ball]

/-- Local finiteness of the radial measure used in the radial comparisons. -/
theorem isLocallyFiniteMeasure_map_norm :
    IsLocallyFiniteMeasure (η.map (fun x => ‖x‖)) := by
  refine ⟨fun r => ⟨Iio (r + 1), Iio_mem_nhds (by linarith), ?_⟩⟩
  rw [map_norm_Iio]
  exact measure_ball_lt_top

omit [IsLocallyFiniteMeasure η] in
theorem ae_map_norm_ge {h : ℝ} (hη : ∀ᵐ x ∂η, h ≤ ‖x‖) :
    ∀ᵐ r ∂(η.map (fun x => ‖x‖)), h ≤ r :=
  (ae_map_iff (by fun_prop) measurableSet_Ici).mpr hη

end MarkedGaps.CircleAverage
