-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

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
public import MarkedGaps.Moving
public import MarkedGaps.WeakLimit

/-!
# Concentration and angular averages of moving disks

Version 1.00. A radial cutoff transfers tests continuous off the origin through a local
limit. Angular integration gives such tests even for the open moving disks.
-/

@[expose] public section
noncomputable section

namespace MarkedGaps.Concentration

open MeasureTheory Filter Set Metric Real CircleAverage Moving WeakLimit
open scoped Topology InnerProductSpace

variable {η : ℕ → Measure Plane} {μ : Measure Plane} {ε : ℕ → ℝ} {h s : ℝ}

/-- Linear on the annulus between radii `h / 4` and `h / 2`. -/
private def cutoff (h : ℝ) (ξ : Plane) : ℝ :=
  max 0 (min 1 ((4 * ‖ξ‖ - h) / h))

private theorem cutoff_eq_one (hh : 0 < h) {ξ : Plane} (hξ : h / 2 ≤ ‖ξ‖) :
    cutoff h ξ = 1 := by
  unfold cutoff
  rw [min_eq_left ((le_div_iff₀ hh).mpr (by linarith)), max_eq_right zero_le_one]

private theorem continuous_cutoff_mul (hh : 0 < h) {f : Plane → ℝ}
    (hf : ∀ ξ, ξ ≠ 0 → ContinuousAt f ξ) :
    Continuous (fun ξ => cutoff h ξ * f ξ) := by
  apply continuous_iff_continuousAt.mpr
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [ball_mem_nhds (0 : Plane) (show 0 < h / 4 by positivity)] with x hx
    have hsmall : (4 * ‖x‖ - h) / h ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [mem_ball_zero_iff.mp hx]) hh.le
    rw [cutoff, max_eq_left ((min_le_right _ _).trans hsmall), zero_mul]
  · have hc : Continuous (cutoff h) := by
      unfold cutoff
      fun_prop
    exact hc.continuousAt.mul (hf ξ hξ)

private theorem cutoff_mul_support (h : ℝ) {f : Plane → ℝ}
    (hf₀ : ∀ ξ, 1 ≤ ‖ξ‖ → f ξ = 0) :
    tsupport (fun ξ => cutoff h ξ * f ξ) ⊆ closedBall (0 : Plane) 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro ξ hξ
  rw [mem_closedBall_zero_iff]
  by_contra! hlt
  exact hξ (by simp [hf₀ ξ hlt.le])

private theorem eventually_cutoff_mul_eq (hh : 0 < h) (hε : Tendsto ε atTop (𝓝 0))
    (hg : ∀ k, ∀ᵐ ξ ∂η k, h - ε k ≤ ‖ξ‖) (f : Plane → ℝ) :
    ∀ᶠ k in atTop, (fun ξ => cutoff h ξ * f ξ) =ᵐ[η k] f := by
  filter_upwards [hε.eventually_lt_const (half_pos hh)] with k hk
  filter_upwards [hg k] with ξ hξ
  rw [cutoff_eq_one hh (show h / 2 ≤ ‖ξ‖ by linarith), one_mul]

/-- The integrals along the tail are genuine even for a test unbounded near zero. -/
theorem eventually_integrable_of_gap [∀ k, IsLocallyFiniteMeasure (η k)]
    (hh : 0 < h) (hε : Tendsto ε atTop (𝓝 0)) (hg : ∀ k, ∀ᵐ ξ ∂η k, h - ε k ≤ ‖ξ‖)
    {f : Plane → ℝ} (hf : ∀ ξ, ξ ≠ 0 → ContinuousAt f ξ)
    (hf₀ : ∀ ξ, 1 ≤ ‖ξ‖ → f ξ = 0) :
    ∀ᶠ k in atTop, Integrable f (η k) := by
  have hc : HasCompactSupport (fun ξ => cutoff h ξ * f ξ) :=
    (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset
      isClosed_closure (cutoff_mul_support h hf₀)
  filter_upwards [eventually_cutoff_mul_eq hh hε hg f] with k hk
  exact ((continuous_cutoff_mul hh hf).integrable_of_hasCompactSupport hc).congr hk

/-- The test may be singular at the origin. The gap makes the radial cutoff invisible
to the limit measure and, eventually, to the approximating measures. -/
theorem tendsto_integral_of_gap (hl : LocalLimit η μ) (hh : 0 < h)
    (hε : Tendsto ε atTop (𝓝 0)) (hg : ∀ k, ∀ᵐ ξ ∂η k, h - ε k ≤ ‖ξ‖)
    (hμ : ∀ᵐ ξ ∂μ, h ≤ ‖ξ‖)
    {f : Plane → ℝ} (hf : ∀ ξ, ξ ≠ 0 → ContinuousAt f ξ)
    (hf₀ : ∀ ξ, 1 ≤ ‖ξ‖ → f ξ = 0) :
    Tendsto (fun k => ∫ ξ, f ξ ∂η k) atTop (𝓝 (∫ ξ, f ξ ∂μ)) := by
  have heq : (∫ ξ, cutoff h ξ * f ξ ∂μ) = ∫ ξ, f ξ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hμ] with ξ hξ
    rw [cutoff_eq_one hh ((half_le_self hh.le).trans hξ), one_mul]
  have ht := hl.1 _ (continuous_cutoff_mul hh hf) (cutoff_mul_support h hf₀)
  rw [heq] at ht
  apply ht.congr'
  filter_upwards [eventually_cutoff_mul_eq hh hε hg f] with k hk
  exact integral_congr_ae hk

/-- Tests vanishing on the inner circle and at and beyond the outer boundary
concentrate at zero in integral. No bound near the origin is needed. -/
theorem tendsto_integral_zero (hl : LocalLimit η μ) (hh : 0 < h) (hhs : h < 1 / 2 + s)
    (hs' : s ≤ 1 / 2) (hε : Tendsto ε atTop (𝓝 0))
    (hg : ∀ k, ∀ᵐ ξ ∂η k, h - ε k ≤ ‖ξ‖)
    (hμ : ∀ᵐ ξ ∂μ, ‖ξ‖ = h ∨ 1 / 2 + s ≤ ‖ξ‖)
    {f : Plane → ℝ} (hf : ∀ ξ, ξ ≠ 0 → ContinuousAt f ξ)
    (hf₁ : ∀ ξ, ‖ξ‖ = h → f ξ = 0) (hf₂ : ∀ ξ, 1 / 2 + s ≤ ‖ξ‖ → f ξ = 0) :
    Tendsto (fun k => ∫ ξ, f ξ ∂η k) atTop (𝓝 0) := by
  have ht := tendsto_integral_of_gap hl hh hε hg
    (hμ.mono fun _ hx => hx.elim (fun e => e.ge) (fun he => hhs.le.trans he))
    hf (fun ξ hξ => hf₂ ξ (by linarith))
  have hz : (∫ ξ, f ξ ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hμ] with ξ hξ
    exact hξ.elim (hf₁ ξ) (hf₂ ξ)
  rwa [hz] at ht

/-- The two opposite open arcs have total mass one. This also covers the two
tangent levels, where one of the open arcs is empty. -/
theorem ae_cos_ne (φ t : ℝ) : ∀ᵐ θ ∂angles, cos (θ - φ) ≠ t := by
  by_cases ht : t ∈ Icc (-1 : ℝ) 1
  · let A := {θ : ℝ | t < cos (θ - φ)}
    let B := {θ : ℝ | cos (θ - φ) < t}
    have hA : angles.real A = arccos t / π := by
      simpa only [Real.cos_arccos ht.1 ht.2] using
        angles_cos_lt φ (arccos_nonneg t) (arccos_le_pi t)
    have hB : angles.real B = (π - arccos t) / π := by
      have ha : 0 ≤ π - arccos t := sub_nonneg.mpr (arccos_le_pi t)
      have ha' : π - arccos t ≤ π := sub_le_self _ (arccos_nonneg t)
      simpa only [cos_pi_sub, Real.cos_arccos ht.1 ht.2, ← sub_sub, cos_sub_pi,
        neg_lt_neg_iff] using angles_cos_lt (φ + π) ha ha'
    have hmA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
    have hmB : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
    have hsub : B ⊆ Aᶜ := by
      intro θ hx
      change cos (θ - φ) < t at hx
      exact not_lt.mpr hx.le
    have hz : angles.real (Aᶜ \ B) = 0 := by
      rw [measureReal_sdiff hsub hmB, measureReal_compl hmA, probReal_univ, hA, hB]
      field_simp [Real.pi_ne_zero]
      ring
    apply ae_iff.mpr
    apply measure_mono_null _ ((measureReal_eq_zero_iff (measure_ne_top angles _)).mp hz)
    intro θ hθ
    have he : cos (θ - φ) = t := not_not.mp hθ
    exact ⟨not_lt.mpr he.le, not_lt.mpr he.ge⟩
  · exact Eventually.of_forall fun θ he =>
      ht (he ▸ show cos (θ - φ) ∈ Icc (-1 : ℝ) 1 from
        ⟨neg_one_le_cos _, cos_le_one _⟩)

private theorem exists_cos_level (hs : 0 < s) {ξ : Plane} (hξ : ξ ≠ 0) :
    ∃ φ t : ℝ, ∀ θ, dist ξ (s • n θ) = 1 / 2 → cos (θ - φ) = t := by
  obtain ⟨φ, hφ⟩ := exists_phase ξ
  have hpos := norm_pos_iff.mpr hξ
  refine ⟨φ, (‖ξ‖ ^ 2 + s ^ 2 - (1 / 2) ^ 2) / (2 * s * ‖ξ‖), fun θ he => ?_⟩
  rw [eq_div_iff (by positivity : (2 : ℝ) * s * ‖ξ‖ ≠ 0)]
  have he' := congrArg (fun r : ℝ => r ^ 2) he
  simp only [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right, hφ θ,
    norm_smul, norm_n, mul_one, Real.norm_of_nonneg hs.le] at he'
  linarith only [he']

/-- Among the angles of a single turn there are at most two exceptional centers. -/
theorem boundary_subset_pair (hs : 0 < s) {ξ : Plane} (hξ : ξ ≠ 0) :
    ∃ a b : ℝ, {θ ∈ Ioc 0 (2 * π) | dist ξ (s • n θ) = 1 / 2} ⊆ {a, b} := by
  obtain ⟨φ, t, ht⟩ := exists_cos_level hs hξ
  let _ : Fact (0 < 2 * π) := ⟨by positivity⟩
  let rep : Real.Angle → ℝ := fun α => (AddCircle.equivIoc (2 * π) 0 α).val
  let α : Real.Angle := arccos t
  refine ⟨rep (α + φ), rep (-α + φ), ?_⟩
  rintro θ ⟨hθ, he⟩
  have hr : rep θ = θ :=
    AddCircle.equivIoc_coe_of_mem (p := 2 * π) (a := 0) (by simpa using hθ)
  have hc : cos (θ - φ) = cos (arccos t) := by
    rw [← ht θ he, Real.cos_arccos (neg_one_le_cos _) (cos_le_one _)]
  have hd := Real.Angle.cos_eq_iff_coe_eq_or_eq_neg.mp hc
  rw [Real.Angle.coe_sub, sub_eq_iff_eq_add, sub_eq_iff_eq_add] at hd
  exact hd.imp (fun ha => hr.symm.trans (congrArg rep ha))
    (fun hb => hr.symm.trans (congrArg rep hb))

/-- For each fixed nonzero frequency, almost every center avoids the boundary. -/
theorem ae_dist_ne (hs : 0 < s) {ξ : Plane} (hξ : ξ ≠ 0) :
    ∀ᵐ θ ∂angles, dist ξ (s • n θ) ≠ 1 / 2 := by
  obtain ⟨φ, t, ht⟩ := exists_cos_level hs hξ
  exact (ae_cos_ne φ t).mono fun θ hθ he => hθ (ht θ he)

private theorem measurableSet_incidence (s : ℝ) :
    MeasurableSet {p : ℝ × Plane | p.2 ∈ diskAt s p.1} := by
  simp only [diskAt, mem_ball]
  exact measurableSet_lt (by fun_prop) measurable_const

private theorem measurableSet_arc (s : ℝ) (ξ : Plane) :
    MeasurableSet {θ | ξ ∈ diskAt s θ} :=
  measurable_prodMk_right (measurableSet_incidence s)

/-- Integrating any integrable angular weight over the moving arc gives a continuous
function of the frequency away from zero. -/
theorem continuousAt_integral_indicator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : 0 < s) {f : ℝ → E} (hf : Integrable f angles) {ξ : Plane} (hξ : ξ ≠ 0) :
    ContinuousAt (fun x : Plane => ∫ θ, {a | x ∈ diskAt s a}.indicator f θ ∂angles) ξ := by
  refine continuousAt_of_dominated (bound := fun θ => ‖f θ‖) ?_ ?_ hf.norm ?_
  · exact Eventually.of_forall fun x =>
      (hf.indicator (measurableSet_arc s x)).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun θ =>
      norm_indicator_le_norm_self f θ
  filter_upwards [ae_dist_ne hs hξ] with θ hθ
  have hc : ContinuousAt (fun x => dist x (s • n θ)) ξ := by fun_prop
  rcases hθ.lt_or_gt with hin | hout
  · apply (continuousAt_const (y := f θ)).congr
    filter_upwards [hc.eventually_lt continuousAt_const hin] with x hx
    exact (indicator_of_mem (show θ ∈ {a | x ∈ diskAt s a} from mem_ball.mpr hx) f).symm
  · apply (continuousAt_const (y := (0 : E))).congr
    filter_upwards [continuousAt_const.eventually_lt hc hout] with x hx
    have hn : θ ∉ {a | x ∈ diskAt s a} := fun hm => (mem_ball.mp hm).not_gt hx
    exact (indicator_of_notMem hn f).symm

/-- The same continuity in the multiplicative form of the complex multiplier. -/
theorem continuousAt_multiplier (hs : 0 < s) {f : ℝ → ℂ} (hf : Integrable f angles)
    {ξ : Plane} (hξ : ξ ≠ 0) :
    ContinuousAt (fun x : Plane => ∫ θ, f θ * (diskAt s θ).indicator
      (fun _ => (1 : ℂ)) x ∂angles) ξ := by
  have heq (x : Plane) (θ : ℝ) :
      f θ * (diskAt s θ).indicator (fun _ => (1 : ℂ)) x =
        {a | x ∈ diskAt s a}.indicator f θ := by
    by_cases hx : x ∈ diskAt s θ <;> simp [hx]
  simp_rw [heq]
  exact continuousAt_integral_indicator hs hf hξ

/-- Includes points strictly inside the half-radius circle and points of tangency. -/
theorem continuousAt_fraction (hs : 0 < s) {ξ : Plane} (hξ : ξ ≠ 0) :
    ContinuousAt (fun x : Plane => angles.real {θ | x ∈ diskAt s θ}) ξ := by
  have heq (x : Plane) := integral_indicator_one (μ := angles) (measurableSet_arc s x)
  simp_rw [← heq]
  exact continuousAt_integral_indicator hs (integrable_const (1 : ℝ)) hξ

/-- Compute the average mass by the fraction of centers containing a frequency.
The measures may have infinite total mass. -/
theorem disk_average_eq (ν : Measure Plane) [IsLocallyFiniteMeasure ν]
    (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    (∫ θ, ν.real (diskAt s θ) ∂angles) = ∫ ξ, angles.real {θ | ξ ∈ diskAt s θ} ∂ν :=
  (average_mass ν (diskAt s) (measurableSet_incidence s) (disk_sub hs hs')).2.2

/-- The local limit determines the limit of the angular averages, even if the limit
measure charges boundaries of individual disks. -/
theorem tendsto_disk_average [∀ k, IsLocallyFiniteMeasure (η k)] [IsFiniteMeasure μ]
    (hl : LocalLimit η μ) (hh : 0 < h) (hhs : h < 1 / 2 + s)
    (hs : 0 < s) (hs' : s ≤ 1 / 2) (hε : Tendsto ε atTop (𝓝 0))
    (hg : ∀ k, ∀ᵐ ξ ∂η k, h - ε k ≤ ‖ξ‖) :
    Tendsto (fun k => ∫ θ, (η k).real (diskAt s θ) ∂angles) atTop
      (𝓝 (∫ θ, μ.real (diskAt s θ) ∂angles)) := by
  have hf₀ (ξ : Plane) (hξ : 1 ≤ ‖ξ‖) : angles.real {θ | ξ ∈ diskAt s θ} = 0 := by
    have he : {θ | ξ ∈ diskAt s θ} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro θ hθ
      exact (mem_ball_zero_iff.mp (disk_sub hs.le hs' θ hθ)).not_ge hξ
    rw [he, measureReal_empty]
  simp_rw [disk_average_eq _ hs.le hs']
  exact tendsto_integral_of_gap hl hh hε hg (hl.ae_gap (by linarith) hε hg)
    (fun _ hξ => continuousAt_fraction hs hξ) hf₀

/-- In particular, almost-everywhere disk saturation in the limit gives a
vanishing averaged deficit along the sequence. -/
theorem tendsto_disk_deficit [∀ k, IsLocallyFiniteMeasure (η k)] [IsFiniteMeasure μ]
    (hl : LocalLimit η μ) (hh : 0 < h) (hhs : h < 1 / 2 + s)
    (hs : 0 < s) (hs' : s ≤ 1 / 2) (hε : Tendsto ε atTop (𝓝 0))
    (hg : ∀ k, ∀ᵐ ξ ∂η k, h - ε k ≤ ‖ξ‖)
    (hsat : ∀ᵐ θ ∂angles, μ.real (diskAt s θ) = 1) :
    Tendsto (fun k => 1 - ∫ θ, (η k).real (diskAt s θ) ∂angles) atTop (𝓝 0) := by
  have hlim := tendsto_disk_average hl hh hhs hs hs' hε hg
  have he : (∫ θ, μ.real (diskAt s θ) ∂angles) = 1 := by
    rw [integral_congr_ae (show (fun θ => μ.real (diskAt s θ)) =ᵐ[angles]
      (fun _ => (1 : ℝ)) from hsat)]
    simp
  rw [he] at hlim
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim

/-- Continuous angular weights are integrable because the average uses just one turn. -/
theorem integrable_angles {f : ℝ → ℂ} (hf : Continuous f) : Integrable f angles := by
  unfold angles
  exact Integrable.smul_measure hf.integrableOn_Ioc
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)))

/-- The mean-square form of concentration for a complex test. -/
theorem tendsto_integral_norm_sq (hl : LocalLimit η μ) (hh : 0 < h) (hhs : h < 1 / 2 + s)
    (hs' : s ≤ 1 / 2) (hε : Tendsto ε atTop (𝓝 0))
    (hg : ∀ k, ∀ᵐ ξ ∂η k, h - ε k ≤ ‖ξ‖)
    (hμ : ∀ᵐ ξ ∂μ, ‖ξ‖ = h ∨ 1 / 2 + s ≤ ‖ξ‖)
    {φ : Plane → ℂ} (hφ : ∀ ξ, ξ ≠ 0 → ContinuousAt φ ξ)
    (hφ₁ : ∀ ξ, ‖ξ‖ = h → φ ξ = 0) (hφ₂ : ∀ ξ, 1 / 2 + s ≤ ‖ξ‖ → φ ξ = 0) :
    Tendsto (fun k => ∫ ξ, ‖φ ξ‖ ^ 2 ∂η k) atTop (𝓝 0) := by
  refine tendsto_integral_zero hl hh hhs hs' hε hg hμ (f := fun ξ => ‖φ ξ‖ ^ 2)
    (fun ξ hξ => (hφ ξ hξ).norm.pow 2) ?_ ?_
  · intro ξ hξ
    simp [hφ₁ ξ hξ]
  · intro ξ hξ
    simp [hφ₂ ξ hξ]

/-- Agreement on the inner circle suffices for replacing the angular multiplier in
mean square. Both terms vanish on the outer circle, where mass is still allowed. -/
theorem tendsto_multiplier_error (hl : LocalLimit η μ) (hh : 0 < h) (hhs : h < 1 / 2 + s)
    (hs : 0 < s) (hs' : s ≤ 1 / 2) (hε : Tendsto ε atTop (𝓝 0))
    (hg : ∀ k, ∀ᵐ ξ ∂η k, h - ε k ≤ ‖ξ‖)
    (hμ : ∀ᵐ ξ ∂μ, ‖ξ‖ = h ∨ 1 / 2 + s ≤ ‖ξ‖)
    {f : ℝ → ℂ} (hf : Integrable f angles)
    {φ : Plane → ℂ} (hφ : ∀ ξ, ξ ≠ 0 → ContinuousAt φ ξ)
    (heq : ∀ ξ, ‖ξ‖ = h → φ ξ = ∫ θ, f θ * (diskAt s θ).indicator
      (fun _ => (1 : ℂ)) ξ ∂angles)
    (hout : ∀ ξ, 1 / 2 + s ≤ ‖ξ‖ → φ ξ = 0) :
    Tendsto (fun k => ∫ ξ, ‖φ ξ - ∫ θ, f θ * (diskAt s θ).indicator
      (fun _ => (1 : ℂ)) ξ ∂angles‖ ^ 2 ∂η k) atTop (𝓝 0) := by
  refine tendsto_integral_norm_sq hl hh hhs hs' hε hg hμ
    (φ := fun ξ => φ ξ - ∫ θ, f θ * (diskAt s θ).indicator
      (fun _ => (1 : ℂ)) ξ ∂angles)
    (fun ξ hξ => (hφ ξ hξ).sub (continuousAt_multiplier hs hf hξ)) ?_ ?_
  · exact fun ξ hξ => sub_eq_zero.mpr (heq ξ hξ)
  · intro ξ hξ
    have hn (θ : ℝ) : ξ ∉ diskAt s θ := by
      intro hm
      have ht := dist_triangle ξ (s • n θ) 0
      rw [dist_zero_right, dist_zero_right, norm_smul, norm_n, mul_one,
        Real.norm_of_nonneg hs.le] at ht
      linarith only [ht, hξ, mem_ball.mp hm]
    simp [hout ξ hξ, hn]

end MarkedGaps.Concentration
