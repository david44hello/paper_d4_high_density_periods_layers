-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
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

@[expose] public section

noncomputable section

namespace MarkedGaps.Radial

/-! # The one-mark radial comparison

The two overlap functions are extended by zero off the open interval. The gap excludes
the origin. A measure may charge the outer endpoint, where both functions vanish.
-/

open Real Set MeasureTheory

/-- Lower bound on the intensity at marked gap radius `h`. -/
def bound (h : ℝ) := Real.pi * h * Real.sqrt (1 - h ^ 2) / (2 * Real.arccos h)

/-- Overlap area for two disks of radius one half, on positive radii. -/
def F (r : ℝ) := if 0 < r ∧ r < 1 then (Real.arccos r - r * Real.sqrt (1 - r ^ 2)) / 2 else 0

/-- Fraction of the moving disks containing the point at radius `r`. -/
def G (r : ℝ) := if 0 < r ∧ r < 1 then Real.arccos r / Real.pi else 0

def ratio (r : ℝ) := F r / G r

variable {r h u : ℝ}

theorem F_eq (hr : 0 < r) (hr' : r < 1) :
    F r = (arccos r - r * √(1 - r ^ 2)) / 2 := ite_eq_left ⟨hr, hr'⟩

theorem G_eq (hr : 0 < r) (hr' : r < 1) : G r = arccos r / π := ite_eq_left ⟨hr, hr'⟩

theorem F_eq_zero (hr : 1 ≤ r) : F r = 0 := ite_eq_right fun h => hr.not_gt h.2

theorem G_eq_zero (hr : 1 ≤ r) : G r = 0 := ite_eq_right fun h => hr.not_gt h.2

theorem G_pos (hr : 0 < r) (hr' : r < 1) : 0 < G r := by
  rw [G_eq hr hr']
  exact div_pos (arccos_pos.mpr hr') pi_pos

theorem G_nonneg (r : ℝ) : 0 ≤ G r := by
  unfold G
  split
  · exact div_nonneg (arccos_nonneg _) pi_pos.le
  · exact le_rfl

theorem bound_eq_sin (h0 : 0 < h) (h1 : h < 1) :
    bound h = π / 2 * (sin (2 * arccos h) / (2 * arccos h)) := by
  rw [bound, sin_two_mul, sin_arccos, cos_arccos (by linarith : -1 ≤ h) h1.le]
  ring

/-- The secant slope of sine from zero strictly decreases on `(0, π]`.
The doubled angle strictly decreases with the radius. -/
theorem strictMonoOn_bound : StrictMonoOn bound (Ioo 0 1) := by
  intro x hx y hy hxy
  have angles : ∀ {z : ℝ}, z ∈ Ioo (0 : ℝ) 1 → 2 * arccos z ∈ Ioo (0 : ℝ) π := by
    intro z hz
    exact ⟨mul_pos two_pos (arccos_pos.mpr hz.2), by linarith [arccos_lt_pi_div_two.mpr hz.1]⟩
  have hxy' := mul_lt_mul_of_pos_left
    (arccos_lt_arccos (by linarith [hx.1] : -1 ≤ x) hxy hy.2.le) two_pos
  rw [bound_eq_sin hx.1 hx.2, bound_eq_sin hy.1 hy.2]
  apply mul_lt_mul_of_pos_left _ pi_div_two_pos
  simpa only [sin_zero, sub_zero] using
    strictConcaveOn_sin_Icc.secant_strict_mono ⟨le_rfl, pi_pos.le⟩
      (Ioo_subset_Icc_self (angles hy)) (Ioo_subset_Icc_self (angles hx))
      (angles hy).1.ne' (angles hx).1.ne' hxy'

theorem ratio_eq (h0 : 0 < h) (h1 : h < 1) : ratio h = π / 2 - bound h := by
  have hθ := arccos_pos.mpr h1
  rw [ratio, F_eq h0 h1, G_eq h0 h1, bound]
  field_simp

theorem strictAntiOn_ratio : StrictAntiOn ratio (Ioo 0 1) := by
  intro x hx y hy hxy
  rw [ratio_eq hx.1 hx.2, ratio_eq hy.1 hy.2]
  exact sub_lt_sub_left (strictMonoOn_bound hx hy hxy) _

theorem ratio_pos (h0 : 0 < h) (h1 : h < 1) : 0 < ratio h := by
  have hθ := mul_pos two_pos (arccos_pos.mpr h1)
  rw [ratio_eq h0 h1, bound_eq_sin h0 h1, sub_pos]
  exact mul_lt_of_lt_one_right pi_div_two_pos ((div_lt_one hθ).mpr (sin_lt hθ))

theorem one_div_sqrt_two_mem : 1 / √2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨by positivity, (div_lt_one (by positivity : 0 < √2)).mpr one_lt_sqrt_two⟩

theorem arccos_one_div_sqrt_two : arccos (1 / √2) = π / 4 := by
  have hcos : cos (π / 4) = 1 / √2 := by
    rw [cos_pi_div_four, div_eq_div_iff (by norm_num) (by positivity)]
    rw [mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_mul]
  rw [← hcos, arccos_cos (by positivity) (by linarith [pi_pos])]

theorem bound_one_div_sqrt_two : bound (1 / Real.sqrt 2) = 1 := by
  rw [bound_eq_sin one_div_sqrt_two_mem.1 one_div_sqrt_two_mem.2,
    arccos_one_div_sqrt_two, show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two]
  field_simp

theorem G_one_div_sqrt_two : G (1 / √2) = 1 / 4 := by
  rw [G_eq one_div_sqrt_two_mem.1 one_div_sqrt_two_mem.2, arccos_one_div_sqrt_two]
  field_simp

theorem F_eq_ratio_mul_G (r : ℝ) : F r = ratio r * G r := by
  by_cases hr : 0 < r ∧ r < 1
  · exact (div_mul_cancel₀ _ (G_pos hr.1 hr.2).ne').symm
  · simp [F, G, hr]

theorem F_pos (hr : 0 < r) (hr' : r < 1) : 0 < F r := by
  rw [F_eq_ratio_mul_G]
  exact mul_pos (ratio_pos hr hr') (G_pos hr hr')

theorem F_nonneg (r : ℝ) : 0 ≤ F r := by
  by_cases hr : 0 < r ∧ r < 1
  · exact (F_pos hr.1 hr.2).le
  · simp [F, hr]

theorem F_lt_ratio_mul_G (h0 : 0 < h) (hr : h < r) (hr' : r < 1) :
    F r < ratio h * G r := by
  rw [F_eq_ratio_mul_G]
  exact mul_lt_mul_of_pos_right
    (strictAntiOn_ratio ⟨h0, hr.trans hr'⟩ ⟨h0.trans hr, hr'⟩ hr) (G_pos (h0.trans hr) hr')

/-- The comparison includes radii at and above one, with no restriction on their mass. -/
theorem F_le_ratio_mul_G (h0 : 0 < h) (hr : h ≤ r) : F r ≤ ratio h * G r := by
  rcases hr.eq_or_lt with rfl | hlt
  · exact (F_eq_ratio_mul_G _).le
  rcases lt_or_ge r 1 with hr' | hr'
  · exact (F_lt_ratio_mul_G h0 hlt hr').le
  · rw [F_eq_zero hr', G_eq_zero hr', mul_zero]

theorem F_eq_indicator :
    F = (Ioo (0 : ℝ) 1).indicator (fun r => (arccos r - r * √(1 - r ^ 2)) / 2) := by
  funext r
  simp only [F, indicator, mem_Ioo]

theorem G_eq_indicator :
    G = (Ioo (0 : ℝ) 1).indicator (fun r => arccos r / π) := by
  funext r
  simp only [G, indicator, mem_Ioo]

@[fun_prop]
theorem measurable_F : Measurable F := by
  rw [F_eq_indicator]
  exact Continuous.measurable (by fun_prop) |>.indicator measurableSet_Ioo

@[fun_prop]
theorem measurable_G : Measurable G := by
  rw [G_eq_indicator]
  exact Continuous.measurable (by fun_prop) |>.indicator measurableSet_Ioo

theorem integrable_F (η : Measure ℝ) [IsLocallyFiniteMeasure η] : Integrable F η := by
  rw [F_eq_indicator, integrable_indicator_iff measurableSet_Ioo]
  exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self

theorem integrable_G (η : Measure ℝ) [IsLocallyFiniteMeasure η] : Integrable G η := by
  rw [G_eq_indicator, integrable_indicator_iff measurableSet_Ioo]
  exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self

variable {η : Measure ℝ} [IsLocallyFiniteMeasure η]

theorem integral_F_le_mul (h0 : 0 < h) (hη : ∀ᵐ r ∂η, h ≤ r) :
    ∫ r, F r ∂η ≤ ratio h * ∫ r, G r ∂η := by
  rw [← integral_const_mul]
  exact integral_mono_ae (integrable_F η) ((integrable_G η).const_mul _)
    (hη.mono fun _ hr => F_le_ratio_mul_G h0 hr)

theorem integral_F_le (h0 : 0 < h) (h1 : h < 1) (hη : ∀ᵐ r ∂η, h ≤ r)
    (hG : ∫ r, G r ∂η ≤ 1) : ∫ r, F r ∂η ≤ ratio h :=
  (integral_F_le_mul h0 hη).trans (mul_le_of_le_one_right (ratio_pos h0 h1).le hG)

/-- Sharp intensity bound from the overlap trace and the angular disk estimate. -/
theorem bound_le (h0 : 0 < h) (h1 : h < 1) (hη : ∀ᵐ r ∂η, h ≤ r)
    (hF : π / 2 - u ≤ ∫ r, F r ∂η) (hG : ∫ r, G r ∂η ≤ 1) : bound h ≤ u := by
  have hl := hF.trans (integral_F_le h0 h1 hη hG)
  rwa [ratio_eq h0 h1, sub_le_sub_iff_left] at hl

theorem one_le_bound (hh : 1 / √2 ≤ h) (h1 : h < 1) : 1 ≤ bound h := by
  rw [← bound_one_div_sqrt_two]
  exact strictMonoOn_bound.monotoneOn one_div_sqrt_two_mem
    ⟨one_div_sqrt_two_mem.1.trans_le hh, h1⟩ hh

theorem one_le_of_gap (hh : 1 / √2 ≤ h) (h1 : h < 1) (hη : ∀ᵐ r ∂η, h ≤ r)
    (hF : π / 2 - u ≤ ∫ r, F r ∂η) (hG : ∫ r, G r ∂η ≤ 1) : 1 ≤ u :=
  (one_le_bound hh h1).trans (bound_le (one_div_sqrt_two_mem.1.trans_le hh) h1 hη hF hG)

/-- Equality in the overlap comparison is equivalent to angular saturation and
concentration at the first allowed radius inside the open unit disk. -/
theorem integral_F_eq_ratio_iff (h0 : 0 < h) (h1 : h < 1) (hη : ∀ᵐ r ∂η, h ≤ r)
    (hG : ∫ r, G r ∂η ≤ 1) :
    (∫ r, F r ∂η) = ratio h ↔ (∫ r, G r ∂η) = 1 ∧ (∀ᵐ r ∂η, r < 1 → r = h) := by
  have hcomp : F ≤ᵐ[η] (fun r => ratio h * G r) :=
    hη.mono fun _ hr => F_le_ratio_mul_G h0 hr
  have hiff := integral_eq_iff_of_ae_le (integrable_F η) ((integrable_G η).const_mul _) hcomp
  rw [integral_const_mul] at hiff
  constructor
  · intro hs
    have hsat : (∫ r, G r ∂η) = 1 := by
      refine le_antisymm hG ?_
      apply (mul_le_mul_iff_of_pos_left (ratio_pos h0 h1)).mp
      rw [mul_one]
      exact hs.ge.trans (integral_F_le_mul h0 hη)
    refine ⟨hsat, ?_⟩
    have hae := hiff.mp (by rw [hsat, mul_one, hs])
    filter_upwards [hη, hae] with r hr heq hr'
    exact (hr.eq_or_lt.resolve_right fun hlt => (F_lt_ratio_mul_G h0 hlt hr').ne heq).symm
  · rintro ⟨hsat, hsupp⟩
    rw [hsat, mul_one] at hiff
    apply hiff.mpr
    filter_upwards [hsupp] with r hr
    rcases lt_or_ge r 1 with hr' | hr'
    · rw [hr hr']
      exact F_eq_ratio_mul_G h
    · rw [F_eq_zero hr', G_eq_zero hr', mul_zero]

/-- On the equality support the angular integral measures a single atom. -/
theorem integral_G_of_ae_eq {μ : Measure ℝ} (hsupp : ∀ᵐ r ∂μ, r < 1 → r = h) :
    (∫ r, G r ∂μ) = μ.real {h} * G h := by
  have hae : G =ᵐ[μ] ({h} : Set ℝ).indicator (fun _ => G h) := by
    filter_upwards [hsupp] with r hr
    by_cases he : r = h
    · simp [he]
    · rw [indicator_of_notMem (by simpa using he : r ∉ ({h} : Set ℝ))]
      exact G_eq_zero (le_of_not_gt fun hlt => he (hr hlt))
  rw [integral_congr_ae hae, integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul]

theorem equality (h0 : 0 < h) (h1 : h < 1) (hη : ∀ᵐ r ∂η, h ≤ r)
    (hF : π / 2 - u ≤ ∫ r, F r ∂η) (hG : ∫ r, G r ∂η ≤ 1) (heq : u = bound h) :
    (∫ r, G r ∂η) = 1 ∧ (∀ᵐ r ∂η, r < 1 → r = h) ∧ η.real {h} * G h = 1 := by
  rw [heq, ← ratio_eq h0 h1] at hF
  obtain ⟨hsat, hsupp⟩ := (integral_F_eq_ratio_iff h0 h1 hη hG).mp
    (le_antisymm (integral_F_le h0 h1 hη hG) hF)
  exact ⟨hsat, hsupp, (integral_G_of_ae_eq hsupp).symm.trans hsat⟩

/-- The scalar comparison is sharp for every admissible gap radius. The witness
is a radial measure, with no claim of a realization as a diffraction measure. -/
theorem bound_sharp (h0 : 0 < h) (h1 : h < 1) :
    ∃ μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧ (∀ᵐ r ∂μ, h ≤ r) ∧
      (∫ r, F r ∂μ) = π / 2 - bound h ∧ (∫ r, G r ∂μ) = 1 := by
  have hg := G_pos h0 h1
  refine ⟨ENNReal.ofReal (G h)⁻¹ • Measure.dirac h,
    (Measure.dirac h).isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top, ?_, ?_, ?_⟩
  · exact Measure.ae_smul_measure (by simp [ae_dirac_eq]) _
  · rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal
      (inv_nonneg.mpr hg.le), ← ratio_eq h0 h1, ratio, div_eq_inv_mul]
  · rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal
      (inv_nonneg.mpr hg.le), inv_mul_cancel₀ hg.ne']

/-- At unit intensity and gap at least `1 / √2`, the gap and the interior mass
are forced. The angular upper bound is attained. -/
theorem square_equality (hh : 1 / Real.sqrt 2 ≤ h) (h1 : h < 1) (hη : ∀ᵐ r ∂η, h ≤ r)
    (hF : π / 2 - 1 ≤ ∫ r, F r ∂η) (hG : ∫ r, G r ∂η ≤ 1) :
    h = 1 / Real.sqrt 2 ∧ (∫ r, G r ∂η) = 1 ∧ (∀ᵐ r ∂η, r < 1 → r = h) ∧ η {h} = 4 := by
  have h0 := one_div_sqrt_two_mem.1.trans_le hh
  have heq := le_antisymm (one_le_bound hh h1) (bound_le h0 h1 hη hF hG)
  have hh' := strictMonoOn_bound.injOn ⟨h0, h1⟩ one_div_sqrt_two_mem
    (heq.symm.trans bound_one_div_sqrt_two.symm)
  obtain ⟨hsat, hsupp, hmass⟩ := equality h0 h1 hη hF hG heq
  refine ⟨hh', hsat, hsupp, ?_⟩
  rw [show G h = 1 / 4 by rw [hh', G_one_div_sqrt_two]] at hmass
  have hm : η.real {h} = 4 := by linarith
  rw [← ofReal_measureReal (μ := η) (s := {h}) measure_singleton_lt_top.ne, hm]
  norm_num

theorem square_restrict (hh : 1 / √2 ≤ h) (h1 : h < 1) (hη : ∀ᵐ r ∂η, h ≤ r)
    (hF : π / 2 - 1 ≤ ∫ r, F r ∂η) (hG : ∫ r, G r ∂η ≤ 1) :
    η.restrict (Iio 1) = (4 : ENNReal) • Measure.dirac (1 / √2) := by
  obtain ⟨heq, _, hsupp, hm⟩ := square_equality hh h1 hη hF hG
  have hset : Iio (1 : ℝ) =ᵐ[η] ({h} : Set ℝ) := by
    filter_upwards [hsupp] with r hr
    exact ⟨hr, fun he => (show r = h from he) ▸ h1⟩
  rw [Measure.restrict_congr_set hset, Measure.restrict_singleton, hm, heq]

/-- Splitting at radius `H` improves the comparison outside the smaller disk.
The boundary radius `H` belongs to the outer region. -/
theorem integral_F_le_cutoff {H : ℝ} (h0 : 0 < h) (hhH : h ≤ H) (hη : ∀ᵐ r ∂η, h ≤ r) :
    ∫ r, F r ∂η ≤ ratio H * (∫ r, G r ∂η) + (ratio h - ratio H) * ∫ r in Iio H, G r ∂η := by
  have hg := integrable_G η
  have hg' := hg.indicator (measurableSet_Iio (a := H))
  rw [← integral_indicator measurableSet_Iio, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hg.const_mul _) (hg'.const_mul _)]
  refine integral_mono_ae (integrable_F η) ((hg.const_mul _).add (hg'.const_mul _)) ?_
  filter_upwards [hη] with r hr
  by_cases hr' : r ∈ Iio H
  · rw [indicator_of_mem hr']
    linarith only [F_le_ratio_mul_G h0 hr]
  · rw [indicator_of_notMem hr', mul_zero, add_zero]
    exact F_le_ratio_mul_G (h0.trans_le hhH) (le_of_not_gt hr')

/-- Quantitative comparison used in the square case of Part V. -/
theorem deficit_le {H : ℝ} (h0 : 0 < h) (hhH : h ≤ H) (H1 : H < 1)
    (hη : ∀ᵐ r ∂η, h ≤ r) (hF : π / 2 - u ≤ ∫ r, F r ∂η) (hG : ∫ r, G r ∂η ≤ 1) :
    (ratio h - ratio H) * (1 - ∫ r in Iio H, G r ∂η) ≤ ratio h - (π / 2 - u) := by
  have hcut := hF.trans (integral_F_le_cutoff h0 hhH hη)
  have hmul := mul_le_of_le_one_right (ratio_pos (h0.trans_le hhH) H1).le hG
  linarith only [hcut, hmul]

/-- The cutoff inequality in terms of the elementary expression for the bound. -/
theorem deficit_le_bound {H : ℝ} (h0 : 0 < h) (hhH : h ≤ H) (H1 : H < 1)
    (hη : ∀ᵐ r ∂η, h ≤ r) (hF : π / 2 - u ≤ ∫ r, F r ∂η) (hG : ∫ r, G r ∂η ≤ 1) :
    ((π / 2 - bound h) - (π / 2 - bound H)) * (1 - ∫ r in Iio H, G r ∂η) ≤
      (π / 2 - bound h) - (π / 2 - u) := by
  rw [← ratio_eq h0 (hhH.trans_lt H1), ← ratio_eq (h0.trans_le hhH) H1]
  exact deficit_le h0 hhH H1 hη hF hG

/-- If the angular average of the moving disk masses is given by the radial integral,
saturation forces each disk to have mass one almost surely. -/
theorem ae_eq_one_of_angular_average {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {mass : α → ℝ} {μ : Measure ℝ}
    (havg : (∫ t, mass t ∂ν) = ∫ r, G r ∂μ) (hdisks : ∀ᵐ t ∂ν, mass t ≤ 1)
    (hsat : (∫ r, G r ∂μ) = 1) : ∀ᵐ t ∂ν, mass t = 1 := by
  have h := havg.trans hsat
  have hi := Integrable.of_integral_ne_zero (h.trans_ne one_ne_zero)
  exact (integral_eq_iff_of_ae_le hi (integrable_const (1 : ℝ)) hdisks).mp (by simpa using h)

end MarkedGaps.Radial
