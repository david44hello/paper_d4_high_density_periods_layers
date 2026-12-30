-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Common

@[expose] public section
noncomputable section

namespace Layers
open FourierGaps Real Filter MeasureTheory
open scoped InnerProductSpace Topology Classical

/-- The transverse occurrence weight of Z, Part II. -/
def labelWeight {X : Config} (D : PlanarLayerDecomp X) (j : D.Layer) : ℝ :=
  (area2 (D.basis j) / 2)⁻¹

/-- The normalized squared Fourier amplitude of a finite section of
the marked measure, with frequencies in cycles. -/
def labelPower {X : Config} (D : PlanarLayerDecomp X) (a : E2)
    (s : Finset D.Layer) (ξ : E2) : ℝ :=
  let z : ℂ := ∑ j ∈ s, (labelWeight D j : ℂ) *
    Complex.exp ((2 * π * (⟪a, D.offset j⟫_ℝ -
      ⟪ξ, D.transverse j⟫_ℝ) : ℝ) * Complex.I)
  ‖z‖ ^ 2 / ∑ j ∈ s, labelWeight D j

/-- Y, Part II (5). The intersection area of two disks of radius
one half whose centers have distance `r`. -/
def labelLens (r : ℝ) : ℝ :=
  if r ≤ 1 then (arccos r - r * √(1 - r ^ 2)) / 2 else 0

/-- The selected sections and diffraction of Z, Part II, case 1.
The sections contain every occurrence of the label in the transverse
disk. The identity trace and diffraction use the same normalization. -/
structure LabelSample {X : Config} (D : PlanarLayerDecomp X) (a : E2) where
  R : ℕ → ℝ
  S : ℕ → Finset D.Layer
  U : ℝ
  η : Measure E2
  grows : Tendsto R atTop atTop
  mem_iff : ∀ n j, j ∈ S n ↔
    a ∈ DualLattice2 (D.basis j) ∧ ‖D.transverse j‖ < R n
  weight_pos : ∀ n, 0 < ∑ j ∈ S n, labelWeight D j
  ratio : Tendsto
    (fun n => ((S n).card : ℝ) / ∑ j ∈ S n, labelWeight D j)
    atTop (𝓝 U)
  diffraction : ∀ f : E2 → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => ∫ ξ, f ξ * labelPower D a (S n) ξ)
      atTop (𝓝 (∫ ξ, f ξ ∂η))
  gap : η (Metric.ball (0 : E2) (√(1 - ‖a‖ ^ 2))) = 0
  halfDisk : ∀ c : E2, η (Metric.ball c (1 / 2)) ≤ 1
  traceLower : π / 2 - U ≤ ∫ ξ, labelLens ‖ξ‖ ∂η

/-- Z, Part II §§1–2, including the two-disk trace comparison
for the labels zero and `a`. The selected family may have zero density. -/
def ZLabelSampling : Prop :=
  ∀ {X : Config}, Exact X → ∀ D : PlanarLayerDecomp X, Areas D 2 →
    ∀ i a, Label (D.basis i) a → ‖a‖ < 1 → Nonempty (LabelSample D a)

/-- Y, Part II, sharp upper integral estimate after (5).
The angular coverage fraction at the gap radius is `arccos h / π`.
This estimate concerns arbitrary positive measures on the plane. -/
def YLensUpper : Prop :=
  ∀ (η : Measure E2) (h : ℝ), 0 < h → h < 1 →
    η (Metric.ball (0 : E2) h) = 0 →
    (∀ c : E2, η (Metric.ball c (1 / 2)) ≤ 1) →
    (∫ ξ, labelLens ‖ξ‖ ∂η) ≤ labelLens h / (arccos h / π)

/-- Combine the two lens inequalities at `h = √(1 - x)` and
express the result in squared reciprocal length coordinates. -/
theorem label_lower_of_lens (hY : YLensUpper) {x U : ℝ} {η : Measure E2}
    (hx : 0 < x) (hx₁ : x < 1)
    (hgap : η (Metric.ball (0 : E2) (√(1 - x))) = 0)
    (hdisk : ∀ c : E2, η (Metric.ball c (1 / 2)) ≤ 1)
    (htrace : π / 2 - U ≤ ∫ ξ, labelLens ‖ξ‖ ∂η) :
    π * √(x * (1 - x)) / (2 * arcsin (√x)) ≤ U := by
  have hsub : 0 < 1 - x := sub_pos.mpr hx₁
  have hr : √(1 - x) < 1 := by
    simpa only [sqrt_one] using
      sqrt_lt_sqrt hsub.le (sub_lt_self (1 : ℝ) hx)
  have hs : √x < 1 := by
    simpa only [sqrt_one] using sqrt_lt_sqrt hx.le hx₁
  have ht : 0 < arcsin (√x) := by
    simpa only [arcsin_zero] using
      arcsin_lt_arcsin (by norm_num : (-1 : ℝ) ≤ 0) (sqrt_pos.mpr hx) hs.le
  have hangle : arccos (√(1 - x)) = arcsin (√x) := by
    have hc : cos (arcsin (√x)) = √(1 - x) := by
      rw [cos_arcsin, sq_sqrt hx.le]
    rw [← hc]
    exact arccos_cos ht.le
      ((arcsin_le_pi_div_two _).trans (by linarith only [pi_pos]))
  have h := htrace.trans (hY η _ (sqrt_pos.mpr hsub) hr hgap hdisk)
  rw [labelLens, ite_eq_left hr.le, hangle, sq_sqrt hsub.le, sub_sub_cancel,
    le_div_iff₀ (div_pos ht pi_pos), ← mul_div_assoc, div_le_iff₀ pi_pos] at h
  rw [sqrt_mul hx.le, div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) ht)]
  linarith only [h]

/-- The single-label estimate used in §9 of Reflections and mixtures.
The cutoff is needed only to ensure that the label has length below one. -/
theorem label_estimate (hZ : ZLabelSampling) (hY : YLensUpper) :
    LabelEstimate := by
  intro X hX D hA i a ha hlo hhi
  have hx : 0 < ‖a‖ ^ 2 := by linarith only [hlo]
  have hx₁ : ‖a‖ ^ 2 < 1 := by linarith only [hhi]
  have hshort : ‖a‖ < 1 := by
    nlinarith only [hx₁, sq_nonneg (‖a‖ - 1)]
  obtain ⟨q⟩ := hZ hX D hA i a ha hshort
  refine ⟨q.S, q.U, fun n j hj => ((q.mem_iff n j).mp hj).1, ?_, ?_⟩
  · simpa only [labelWeight] using q.ratio
  · exact label_lower_of_lens hY hx hx₁ q.gap q.halfDisk q.traceLower

end Layers
