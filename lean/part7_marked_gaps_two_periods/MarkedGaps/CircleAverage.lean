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
public import MarkedGaps.Foundation
public import MarkedGaps.Radial

/-!
# Circular averages of moving disk and sector masses

Version 1.00. The angular parameter has the uniform probability law on one turn.
-/

@[expose] public section
noncomputable section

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

/-- The open moving disk of Part II. -/
def disk (θ : ℝ) : Set Plane := ball ((1 / 2 : ℝ) • n θ) (1 / 2)

def truncatedDisk (H θ : ℝ) : Set Plane := disk θ ∩ {x | ‖x‖ < H}

/-- The open sector of Part V. -/
def sector (e θ : ℝ) : Set Plane :=
  {s | 0.99 * e < ‖s‖ ∧ ‖s‖ < 0.40 ∧ ‖s‖ * cos 0.26 < ⟪s, n θ⟫_ℝ}

theorem mem_disk_iff (x : Plane) (θ : ℝ) :
    x ∈ disk θ ↔ ‖x‖ ^ 2 < ⟪x, n θ⟫_ℝ := by
  rw [disk, mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_n, Real.norm_of_nonneg (by norm_num)]
  constructor <;> intro h <;> linarith only [h]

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

theorem angles_disk (x : Plane) : angles.real {θ | x ∈ disk θ} = Radial.G ‖x‖ := by
  by_cases hx : 0 < ‖x‖ ∧ ‖x‖ < 1
  · rw [Radial.G_eq hx.1 hx.2, ← angles_cone x hx.1 (arccos_nonneg _) (arccos_le_pi _),
      cos_arccos (by linarith [hx.1]) hx.2.le]
    simp_rw [mem_disk_iff, sq]
  · have hempty : {θ | x ∈ disk θ} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro θ hθ
      have hlt := (mem_disk_iff x θ).mp hθ
      have hle := real_inner_le_norm x (n θ)
      rw [norm_n, mul_one] at hle
      exact hx ⟨by nlinarith, by nlinarith⟩
    rw [hempty, Radial.G, ite_eq_right hx, measureReal_empty]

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

theorem disk_subset (θ : ℝ) : disk θ ⊆ ball (0 : Plane) 1 := by
  intro x hx
  have hlt := (mem_disk_iff x θ).mp hx
  have hle := real_inner_le_norm x (n θ)
  rw [norm_n, mul_one] at hle
  rw [mem_ball, dist_zero_right]
  nlinarith

theorem measurableSet_disk : MeasurableSet {p : ℝ × Plane | p.2 ∈ disk p.1} := by
  simp_rw [mem_disk_iff]
  exact measurableSet_lt (by fun_prop) (by fun_prop)

theorem integrable_disk : Integrable (fun θ => η.real (disk θ)) angles :=
  (average_mass η disk measurableSet_disk disk_subset).1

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

theorem integrable_G_map_norm : Integrable Radial.G (η.map (fun x => ‖x‖)) := by
  let := isLocallyFiniteMeasure_map_norm η
  exact Radial.integrable_G _

/-- Part II. Since the origin lies on the boundary of every moving disk and
`Radial.G 0 = 0`, this identity even permits mass at the origin. -/
theorem integral_G_eq :
    (∫ r, Radial.G r ∂(η.map (fun x => ‖x‖))) = ∫ θ, η.real (disk θ) ∂angles := by
  rw [integral_map (by fun_prop) Radial.measurable_G.aestronglyMeasurable,
    (average_mass η disk measurableSet_disk disk_subset).2.2]
  simp_rw [angles_disk]

theorem integral_G_eq_average :
    (∫ r, Radial.G r ∂(η.map (fun x => ‖x‖))) =
      (∫ θ in Ioc 0 (2 * π), η.real (ball ((1 / 2 : ℝ) • n θ) (1 / 2))) / (2 * π) := by
  rw [integral_G_eq, integral_angles]
  rfl

theorem integral_G_le_one_ae (hdisks : ∀ᵐ θ ∂angles, η.real (disk θ) ≤ 1) :
    (∫ r, Radial.G r ∂(η.map (fun x => ‖x‖))) ≤ 1 := by
  rw [integral_G_eq]
  simpa using integral_mono_ae (integrable_disk η) (integrable_const (1 : ℝ)) hdisks

theorem integral_G_le_one (hdisks : ∀ θ : ℝ, η.real (disk θ) ≤ 1) :
    (∫ r, Radial.G r ∂(η.map (fun x => ‖x‖))) ≤ 1 :=
  integral_G_le_one_ae η (Filter.Eventually.of_forall hdisks)

/-- Equality in the disk bound gives saturation for almost every direction. -/
theorem ae_disk_eq_one (hdisks : ∀ᵐ θ ∂angles, η.real (disk θ) ≤ 1)
    (hsat : (∫ r, Radial.G r ∂(η.map (fun x => ‖x‖))) = 1) :
    ∀ᵐ θ ∂angles, η.real (disk θ) = 1 :=
  Radial.ae_eq_one_of_angular_average (integral_G_eq η).symm hdisks hsat

omit [IsLocallyFiniteMeasure η] in
theorem restrict_disk (H θ : ℝ) :
    (η.restrict {x | ‖x‖ < H}).real (disk θ) = η.real (truncatedDisk H θ) :=
  measureReal_restrict_apply measurableSet_ball

omit [IsLocallyFiniteMeasure η] in
/-- The extra lower cutoff used in Part V keeps all mass on the gap circle. -/
theorem truncatedDisk_inter_eq {h ε : ℝ} (hη : ∀ᵐ x ∂η, h ≤ ‖x‖) (hε : 0 < ε)
    (H θ : ℝ) :
    η.real (truncatedDisk H θ ∩ {x | h - ε < ‖x‖}) = η.real (truncatedDisk H θ) := by
  apply measureReal_congr
  filter_upwards [hη] with x hx
  exact and_iff_left ((sub_lt_self h hε).trans_le hx)

theorem integrable_truncatedDisk (H : ℝ) :
    Integrable (fun θ => η.real (truncatedDisk H θ)) angles := by
  simp_rw [← restrict_disk]
  exact integrable_disk _

/-- Cutting off the radial pushforward on `Iio H` keeps precisely the points
of the moving disk with norm strictly below `H`. -/
theorem integral_G_Iio_eq (H : ℝ) :
    (∫ r in Iio H, Radial.G r ∂(η.map (fun x => ‖x‖))) =
      ∫ θ, η.real (truncatedDisk H θ) ∂angles := by
  rw [Measure.restrict_map (by fun_prop) measurableSet_Iio, integral_G_eq]
  exact congrArg (fun f : ℝ → ℝ => ∫ θ, f θ ∂angles) (funext (restrict_disk η H))

/-- A uniform truncated mass bound controls the truncated radial integral. -/
theorem integral_G_Iio_le_one {H : ℝ}
    (hdisks : ∀ θ : ℝ, η.real (truncatedDisk H θ) ≤ 1) :
    (∫ r in Iio H, Radial.G r ∂(η.map (fun x => ‖x‖))) ≤ 1 := by
  rw [Measure.restrict_map (by fun_prop) measurableSet_Iio]
  apply integral_G_le_one
  intro θ
  exact (restrict_disk η H θ).trans_le (hdisks θ)

theorem measurableSet_sector (e : ℝ) :
    MeasurableSet {p : ℝ × Plane | p.2 ∈ sector e p.1} := by
  simp only [sector, mem_ofPred_eq]
  rw [ofPred_and, ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  all_goals exact measurableSet_lt (by fun_prop) (by fun_prop)

theorem sector_subset (e θ : ℝ) : sector e θ ⊆ ball (0 : Plane) 0.40 := by
  intro x hx
  rw [mem_ball, dist_zero_right]
  exact hx.2.1

/-- On the support of the second measure, the lower radial cutoff is automatic. -/
theorem angles_sector {e : ℝ} (he : 0 < e) (s : Plane) (hs : e ≤ ‖s‖) :
    angles.real {θ | s ∈ sector e θ} =
      {x : Plane | ‖x‖ < 0.40}.indicator (fun _ => 0.26 / π) s := by
  have hlo : 0.99 * e < ‖s‖ := by linarith
  by_cases hhi : ‖s‖ < 0.40
  · rw [indicator_of_mem (show s ∈ {x : Plane | ‖x‖ < 0.40} from hhi)]
    simp only [sector, mem_ofPred_eq, hlo, hhi, true_and]
    exact angles_cone s (he.trans_le hs) (by norm_num) (by linarith [Real.pi_gt_three])
  · rw [indicator_of_notMem (show s ∉ {x : Plane | ‖x‖ < 0.40} from hhi)]
    simp [sector, hhi]

variable (ν : Measure Plane) [IsLocallyFiniteMeasure ν]

theorem integrable_sector (e : ℝ) :
    Integrable (fun θ => ν.real (sector e θ)) angles :=
  (average_mass ν (sector e) (measurableSet_sector e) (sector_subset e)).1

/-- The sector term in the angular test of Part V. -/
theorem integral_sector_eq {e : ℝ} (he : 0 < e) (hν : ∀ᵐ s ∂ν, e ≤ ‖s‖) :
    (∫ θ, ν.real (sector e θ) ∂angles) = 0.26 / π * ν.real {s | ‖s‖ < 0.40} := by
  have hm : MeasurableSet {s : Plane | ‖s‖ < 0.40} :=
    measurableSet_lt continuous_norm.measurable measurable_const
  rw [(average_mass ν (sector e) (measurableSet_sector e) (sector_subset e)).2.2,
    integral_congr_ae (hν.mono (angles_sector he)), integral_indicator hm, setIntegral_const,
    smul_eq_mul, mul_comm]

/-- Part V (6), by integrating the joint mass inequality. -/
theorem sector_le_deficit {e H : ℝ} (he : 0 < e) (hν : ∀ᵐ s ∂ν, e ≤ ‖s‖)
    (hjoint : ∀ θ : ℝ, η.real (truncatedDisk H θ) + ν.real (sector e θ) ≤ 1) :
    0.26 / π * ν.real {s | ‖s‖ < 0.40} ≤
      1 - ∫ r in Iio H, Radial.G r ∂(η.map (fun x => ‖x‖)) := by
  rw [integral_G_Iio_eq, ← integral_sector_eq ν he hν, le_sub_iff_add_le', ← integral_add
    (integrable_truncatedDisk η H) (integrable_sector ν e)]
  simpa using integral_mono ((integrable_truncatedDisk η H).add (integrable_sector ν e))
    (integrable_const (1 : ℝ)) hjoint

/-- Form of Part V (6) in which the joint estimate is assumed only for disks
cut down to the open annulus used in the geometric argument. -/
theorem sector_le_deficit_of_cutoff {e h H ε : ℝ}
    (he : 0 < e) (hν : ∀ᵐ s ∂ν, e ≤ ‖s‖)
    (hη : ∀ᵐ x ∂η, h ≤ ‖x‖) (hε : 0 < ε)
    (hjoint : ∀ θ : ℝ, η.real (truncatedDisk H θ ∩ {x | h - ε < ‖x‖}) +
      ν.real (sector e θ) ≤ 1) :
    0.26 / π * ν.real {s | ‖s‖ < 0.40} ≤
      1 - ∫ r in Iio H, Radial.G r ∂(η.map (fun x => ‖x‖)) := by
  apply sector_le_deficit η ν he hν
  intro θ
  rw [← truncatedDisk_inter_eq η hη hε]
  exact hjoint θ

end MarkedGaps.CircleAverage
