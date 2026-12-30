-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.Gains
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Layers.Shared

@[expose] public section
noncomputable section

namespace Layers
namespace LossTests

open Real MeasureTheory Metric
open scoped ENNReal Classical
open Integer (diskOverlap gainL GainTests)

variable {s t d e h k p u : ℝ} {η : Measure E2}

/-- The measure hypothesis used for the part inside a possibly inexact gap. -/
def InnerBound (η : Measure E2) (k p : ℝ) : Prop :=
  ∀ c : E2, (η.restrict (disk k)) (ball c (1 / 2)) ≤ ENNReal.ofReal p

/-- The matched moving-center estimate of Y, Part IV, on the outer region.
No assumption of a gap is imposed on the original measure. -/
def YMovingCenter : Prop :=
  ∀ (η : Measure E2), HalfDisk η → ∀ {s r : ℝ}, 0 < s → s ≤ 1 / 2 → 1 / 2 ≤ r →
    overlap (η.restrict (disk r)ᶜ) (1 / 2) s ≤ π * s ^ 2 - gainL s r

theorem disk_area (c : E2) (hr : 0 ≤ s) : volume.real (ball c s) = π * s ^ 2 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal pi_pos.le, mul_comm]

theorem overlap_nonneg (s t d : ℝ) : 0 ≤ diskOverlap s t d := measureReal_nonneg

theorem overlap_area (hs : 0 ≤ s) (ht : 0 ≤ t) (d : ℝ) :
    diskOverlap s t d ≤ π * (min s t) ^ 2 := by
  unfold diskOverlap
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, ← disk_area 0 hs]
    exact measureReal_mono Set.inter_subset_left measure_ball_lt_top.ne
  · rw [min_eq_right hts, ← disk_area (WithLp.toLp 2 ![d, 0] : E2) ht]
    exact measureReal_mono Set.inter_subset_right measure_ball_lt_top.ne

private def axis (r : ℝ) : E2 := WithLp.toLp 2 ![r, 0]

private theorem norm_axis (hd : 0 ≤ d) : ‖axis d‖ = d := by
  have hsq : ‖axis d‖ ^ 2 = d ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, axis, Fin.sum_univ_two, Real.norm_eq_abs]
  nlinarith only [hsq, hd, norm_nonneg (axis d)]

/-- Rotate or reflect the second center from the first coordinate axis to ξ. -/
theorem overlap_center (s t : ℝ) (ξ : E2) :
    diskOverlap s t ‖ξ‖ = volume.real (disk s ∩ ball ξ t) := by
  let v := axis ‖ξ‖
  let T := (ℝ ∙ (v - ξ))ᗮ.reflection
  have hv : T v = ξ := Submodule.reflection_sub (norm_axis (norm_nonneg ξ))
  have hpre : T ⁻¹' (disk s ∩ ball ξ t) = disk s ∩ ball v t := by
    ext x
    simp only [disk, Set.mem_preimage, Set.mem_inter_iff, mem_ball, dist_zero_right,
      T.norm_map, ← hv, T.dist_map]
  have hvol := T.measurePreserving.measure_preimage
    (measurableSet_ball.inter measurableSet_ball : MeasurableSet (disk s ∩ ball ξ t)).nullMeasurableSet
  rw [hpre] at hvol
  exact congrArg ENNReal.toReal hvol

/-- Midpoint inversion exchanges the centers and preserves the overlap area. -/
theorem overlap_swap (s t : ℝ) (ξ : E2) :
    diskOverlap s t ‖ξ‖ = volume.real (disk t ∩ ball ξ s) := by
  rw [overlap_center]
  have hpre : (fun x => ξ - x) ⁻¹' (disk t ∩ ball ξ s) = disk s ∩ ball ξ t := by
    ext x
    simp only [disk, Set.mem_preimage, Set.mem_inter_iff, mem_ball, sub_zero,
      dist_eq_norm, show ξ - x - ξ = -x by abel, norm_neg, norm_sub_rev ξ x, and_comm]
  have hvol := (Measure.measurePreserving_sub_left volume ξ).measure_preimage
    (measurableSet_ball.inter measurableSet_ball : MeasurableSet (disk t ∩ ball ξ s)).nullMeasurableSet
  rw [hpre] at hvol
  exact congrArg ENNReal.toReal hvol

private theorem dist_axis_sq (x : E2) (d : ℝ) :
    dist x (axis d) ^ 2 = (x 0 - d) ^ 2 + (x 1) ^ 2 := by
  simp [dist_eq_norm, EuclideanSpace.norm_sq_eq, axis, Fin.sum_univ_two, Real.norm_eq_abs]

/-- On the side nearer the farther center, inversion about the midpoint
does not increase the distance to the origin. -/
private theorem inversion_norm (he : 0 ≤ e) (hed : e < d) (x : E2)
    (hx : dist x (axis d) < dist x (axis e)) : ‖axis e + axis d - x‖ ≤ ‖x‖ := by
  have hsq := pow_lt_pow_left₀ hx dist_nonneg (by decide : 2 ≠ 0)
  rw [dist_axis_sq, dist_axis_sq] at hsq
  have hside : e + d ≤ 2 * x 0 := by
    by_contra! hn
    nlinarith only [hsq, mul_pos (sub_pos.mpr hed) (sub_pos.mpr hn)]
  have hnorm : ‖axis e + axis d - x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, axis, Fin.sum_univ_two, Real.norm_eq_abs]
    nlinarith only [mul_nonneg (add_nonneg he (he.trans hed.le)) (sub_nonneg.mpr hside)]
  exact le_of_sq_le_sq hnorm (norm_nonneg _)

private theorem invert_dist (a b x : E2) : dist (a + b - x) a = dist x b := by
  rw [dist_eq_norm, dist_eq_norm, show a + b - x - a = b - x by abel, norm_sub_rev]

/-- Reflect just the excess of the farther lens into the excess of the nearer lens.
This proof also works when one disk contains the other. -/
theorem diskOverlap_antitone (s t : ℝ) (he : 0 ≤ e) (hed : e ≤ d) :
    diskOverlap s t d ≤ diskOverlap s t e := by
  rcases hed.eq_or_lt with rfl | hd
  · exact le_rfl
  let A := disk s ∩ ball (axis d) t
  let B := disk s ∩ ball (axis e) t
  have hA : MeasurableSet A := measurableSet_ball.inter measurableSet_ball
  have hB : MeasurableSet B := measurableSet_ball.inter measurableSet_ball
  have hincl : A \ B ⊆ (fun x => axis e + axis d - x) ⁻¹' (B \ A) := by
    intro x hx
    have h₁ := mem_ball.mp hx.1.2
    have h₂ : t ≤ dist x (axis e) := not_lt.mp fun hh => hx.2 ⟨hx.1.1, mem_ball.mpr hh⟩
    have h₃ := inversion_norm he hd x (h₁.trans_le h₂)
    refine ⟨⟨mem_ball.mpr ?_, mem_ball.mpr ?_⟩, fun h => ?_⟩
    · rw [dist_zero_right]
      exact h₃.trans_lt (by simpa only [mem_ball, dist_zero_right] using hx.1.1)
    · rw [invert_dist]
      exact h₁
    · have h₄ := mem_ball.mp h.2
      rw [add_comm (axis e), invert_dist] at h₄
      exact h₂.not_gt h₄
  have hdiff : volume (A \ B) ≤ volume (B \ A) :=
    (measure_mono hincl).trans_eq
      ((Measure.measurePreserving_sub_left volume _).measure_preimage
        (hB.diff hA).nullMeasurableSet)
  have hvol : volume A ≤ volume B := by
    calc
      _ = volume (A ∩ B) + volume (A \ B) := (measure_inter_add_sdiff A hB).symm
      _ ≤ volume (A ∩ B) + volume (B \ A) := add_le_add_right hdiff _
      _ = _ := by rw [Set.inter_comm, measure_inter_add_sdiff B hA]
  exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt
    (measure_mono Set.inter_subset_left) measure_ball_lt_top)) hvol

private theorem norm_lt_of_mem_disk {x : E2} (hx : x ∈ disk s) : ‖x‖ < s := by
  simpa only [disk, mem_ball, dist_zero_right] using hx

private theorem norm_ge_of_notMem_disk {x : E2} (hx : x ∉ disk s) : s ≤ ‖x‖ := by
  simpa only [disk, mem_ball, dist_zero_right, not_lt] using hx

private theorem real_le {G : Set E2} (hp : 0 ≤ p) (hb : η G ≤ ENNReal.ofReal p) :
    η.real G ≤ p := by
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hp)

/-- Relative mark in the third test. The full mass bound is needed only
on the open support disk. At the inner cutoff the outer bound applies. -/
theorem relative_loss (hs : 0 ≤ s) (ht : 0 ≤ t) (he : 0 ≤ e) (hp : 0 ≤ p)
    (hst : s + t < 1 / 2) (htotal : η (disk (s + t)) ≤ 1)
    (hinner : η (disk (min e (1 / 2))) ≤ ENNReal.ofReal p) :
    overlap η s t ≤ diskOverlap s t e + π * (min s t) ^ 2 * p := by
  let A := disk (s + t)
  let B := disk (min e (1 / 2))
  let a := diskOverlap s t e
  let b := π * (min s t) ^ 2
  have ha : 0 ≤ a := overlap_nonneg _ _ _
  have hb : 0 ≤ b := mul_nonneg pi_pos.le (sq_nonneg _)
  have hA : MeasurableSet A := measurableSet_ball
  have hB : MeasurableSet B := measurableSet_ball
  have hiA : Integrable (A.indicator fun _ => a) η :=
    (integrable_indicator_iff hA).mpr (integrableOn_const (htotal.trans_lt (by simp)).ne)
  have hiB : Integrable (B.indicator fun _ => b) η :=
    (integrable_indicator_iff hB).mpr (integrableOn_const (hinner.trans_lt ENNReal.ofReal_lt_top).ne)
  have hdom (x : E2) : diskOverlap s t ‖x‖ ≤
      A.indicator (fun _ => a) x + B.indicator (fun _ => b) x := by
    have h₁ : 0 ≤ A.indicator (fun _ => a) x := Set.indicator_nonneg (fun _ _ => ha) _
    have h₂ : 0 ≤ B.indicator (fun _ => b) x := Set.indicator_nonneg (fun _ _ => hb) _
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      exact (overlap_area hs ht _).trans (le_add_of_nonneg_left h₁)
    by_cases hy : x ∈ A
    · have hxe : e ≤ ‖x‖ := (min_le_iff.mp (norm_ge_of_notMem_disk hx)).resolve_right
        (not_le.mpr ((norm_lt_of_mem_disk hy).trans hst))
      rw [Set.indicator_of_mem hy]
      exact (diskOverlap_antitone s t he hxe).trans (le_add_of_nonneg_right h₂)
    rw [Integer.diskOverlap_zero (norm_nonneg x) (norm_ge_of_notMem_disk hy)]
    exact add_nonneg h₁ h₂
  unfold overlap
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => overlap_nonneg _ _ _)
    (hiA.add hiB) (Filter.Eventually.of_forall hdom)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hiA hiB, integral_indicator_const _ hA, integral_indicator_const _ hB,
    smul_eq_mul, smul_eq_mul]
  have hm : η.real A ≤ 1 := real_le zero_le_one (by rw [ENNReal.ofReal_one]; exact htotal)
  exact add_le_add (mul_le_of_le_one_left ha hm)
    ((mul_le_mul_of_nonneg_right (real_le hp hinner) hb).trans_eq (mul_comm _ _))

/-! ### Integrating the moving disks -/

private def hit (s : ℝ) (ξ c : E2) : ℝ := (ball ξ s).indicator 1 c

private theorem hit_open (s : ℝ) :
    MeasurableSet {x : E2 × E2 | dist x.2 x.1 < s} :=
  (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet

private theorem hit_measurable (s : ℝ) : StronglyMeasurable (Function.uncurry (hit s)) := by
  exact (stronglyMeasurable_const (b := (1 : ℝ))).indicator (hit_open s)

private theorem hit_integral (s t : ℝ) (ξ : E2) :
    diskOverlap s t ‖ξ‖ = ∫ c in disk t, hit s ξ c := by
  rw [overlap_swap]
  unfold hit
  rw [integral_indicator_one measurableSet_ball, Measure.real_def, Measure.real_def,
    Measure.restrict_apply measurableSet_ball, Set.inter_comm]

private theorem hit_symm (s : ℝ) (ξ c : E2) : hit s ξ c = hit s c ξ := by
  simp only [hit, Set.indicator, mem_ball, Pi.one_apply, dist_comm ξ c]

/-- Fubini for open disk incidence. In particular, atoms at the boundary
of a moving disk are excluded on both sides. -/
theorem moving_disks (η : Measure E2) [IsFiniteMeasure η] (s t : ℝ) :
    overlap η s t = ∫ c in disk t, η.real (ball c s) := by
  have : IsFiniteMeasure (volume.restrict (disk t)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_ball_lt_top⟩
  have hi : Integrable (Function.uncurry (hit s)) (η.prod (volume.restrict (disk t))) :=
    (integrable_const (1 : ℝ)).indicator (hit_open s)
  unfold overlap
  simp only [hit_integral s t]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  simp_rw [fun ξ => hit_symm s ξ c]
  exact integral_indicator_one measurableSet_ball

private theorem local_of_bound {q : ℝ≥0∞} (hq : q < ∞)
    (hb : ∀ c : E2, η (ball c (1 / 2)) ≤ q) : IsLocallyFiniteMeasure η :=
  ⟨fun c => ⟨ball c (1 / 2), ball_mem_nhds _ (by norm_num), (hb c).trans_lt hq⟩⟩

private theorem finite_inner (hi : InnerBound η k p) : IsFiniteMeasure (η.restrict (disk k)) := by
  have : IsLocallyFiniteMeasure (η.restrict (disk k)) := local_of_bound ENNReal.ofReal_lt_top hi
  have h : η.restrict (disk k) (disk k) < ∞ := measure_ball_lt_top
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rwa [Measure.restrict_apply measurableSet_ball, Set.inter_self] at h

/-- The contribution inside the open gap in the second test. The only mass
bound used here concerns half-disks intersected with the gap. -/
theorem inner_loss (hs : 0 < s) (hp : 0 ≤ p) (hi : InnerBound η k p) :
    overlap (η.restrict (disk k)) (1 / 2) s ≤ π * s ^ 2 * p := by
  have := finite_inner hi
  rw [moving_disks]
  have hdom (c : E2) : (η.restrict (disk k)).real (ball c (1 / 2)) ≤ p :=
    real_le hp (hi c)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
    (integrableOn_const measure_ball_lt_top.ne) (Filter.Eventually.of_forall hdom)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, disk_area _ hs.le]

/-! ### The gain after truncating at the open gap -/

/-- Integrability follows from the two disk radii and local finiteness.
The same estimate applies before taking restrictions to the gap. -/
theorem overlap_integrable [IsLocallyFiniteMeasure η] (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (fun ξ => diskOverlap s t ‖ξ‖) η := by
  have hm : StronglyMeasurable (fun ξ : E2 => diskOverlap s t ‖ξ‖) := by
    simp only [hit_integral s t]
    exact (hit_measurable s).integral_prod_right
  have hi : Integrable ((disk (s + t)).indicator fun _ => π * (min s t) ^ 2) η :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  refine hi.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (overlap_nonneg _ _ _)]
  by_cases hx : x ∈ disk (s + t)
  · rw [Set.indicator_of_mem hx]
    exact overlap_area hs ht _
  rw [Set.indicator_of_notMem hx, Integer.diskOverlap_zero (norm_nonneg x)
    (norm_ge_of_notMem_disk hx)]

theorem overlap_comm (η : Measure E2) (s t : ℝ) : overlap η s t = overlap η t s := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => (overlap_swap s t ξ).trans (overlap_center t s ξ).symm

theorem gain_with_loss (Y : YMovingCenter) (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hk : 1 / 2 ≤ k) (hp : 0 ≤ p) (hb : HalfDisk η) (hi : InnerBound η k p) :
    gainL s k - π * s ^ 2 * p ≤ π * s ^ 2 - overlap η (1 / 2) s := by
  have : IsLocallyFiniteMeasure η := local_of_bound (by simp : (1 : ℝ≥0∞) < ∞) hb
  have hsum : overlap (η.restrict (disk k)) (1 / 2) s +
      overlap (η.restrict (disk k)ᶜ) (1 / 2) s = overlap η (1 / 2) s :=
    integral_add_compl measurableSet_ball (overlap_integrable (by norm_num) hs.le)
  linarith only [hsum, inner_loss hs hp hi, Y η hb hs hs' hk]

theorem gain_exact (Y : YMovingCenter) (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hh : 1 / 2 ≤ h) (hb : HalfDisk η) (hg : η (disk h) = 0) :
    gainL s h ≤ π * s ^ 2 - overlap η (1 / 2) s := by
  have hi : InnerBound η h 0 := by
    intro c
    rw [Measure.restrict_apply measurableSet_ball, ENNReal.ofReal_zero]
    exact (measure_mono_null Set.inter_subset_right hg).le
  simpa using gain_with_loss Y hs hs' hh le_rfl hb hi

/-! ### Scalar tests in the normalization of §3 -/

/-- Transfer the half-disk bound of the error using equality in the open gap. -/
theorem innerBound_of_agree {ν : Measure E2}
    (ha : η.restrict (disk k) = ν.restrict (disk k))
    (hb : ∀ c : E2, ν (ball c (1 / 2)) ≤ ENNReal.ofReal p) :
    InnerBound η k p := by
  intro c
  rw [ha, Measure.restrict_apply measurableSet_ball]
  exact (measure_mono Set.inter_subset_left).trans (hb c)

theorem InnerBound.center (hi : InnerBound η e p) :
    η (disk (min e (1 / 2))) ≤ ENNReal.ofReal p := by
  have h := hi 0
  rw [Measure.restrict_apply measurableSet_ball] at h
  exact (measure_mono (Set.subset_inter (ball_subset_ball (min_le_right _ _))
    (ball_subset_ball (min_le_left _ _)))).trans h

variable {U V' W : Measure E2}

theorem single (Y : YMovingCenter) (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hh : 1 / 2 ≤ h) (hU : HalfDisk U) (hg : U (disk h) = 0)
    (raw : π / 4 + π * s ^ 2 - overlap U (1 / 2) s ≤ u) :
    π / 4 + gainL s h ≤ u := by
  linarith only [raw, gain_exact Y hs hs' hh hU hg]

/-- The separation of the two marked disks is used in the raw inequality.
Only the corrected mark V' pays for an inexact gap. -/
theorem second (Y : YMovingCenter) (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hh : 1 / 2 ≤ h) (hk : 1 / 2 ≤ k) (hp : 0 ≤ p)
    (hU : HalfDisk U) (hg : U (disk h) = 0) (hV : HalfDisk V') (hi : InnerBound V' k p)
    (raw : π / 4 + π * s ^ 2 + π * s ^ 2 - overlap U (1 / 2) s - overlap V' (1 / 2) s ≤ u) :
    π / 4 + gainL s h + gainL s k - π * s ^ 2 * p ≤ u := by
  linarith only [raw, gain_exact Y hs hs' hh hU hg, gain_with_loss Y hs hs' hk hp hV hi]

/-- The two exact marks leave only the relative overlap in the trace test. -/
theorem third (hs : 0 ≤ s) (ht : 0 ≤ t) (he : 0 ≤ e) (hp : 0 ≤ p)
    (hst : s + t < 1 / 2) (hW : HalfDisk W) (hi : InnerBound W e p)
    (raw : π / 4 + π * s ^ 2 + π * t ^ 2 - overlap W s t ≤ u) :
    π / 4 + (π * s ^ 2 + π * t ^ 2 - diskOverlap s t e) - π * (min s t) ^ 2 * p ≤ u := by
  have hm : W (disk (s + t)) ≤ 1 :=
    (measure_mono (ball_subset_ball hst.le)).trans (hW 0)
  linarith only [raw, relative_loss hs ht he hp hst hm hi.center]

/-- Assemble the ordinary, single, corrected and exact tests at one loss
budget. The measures correspond respectively to the ideal U, the corrected
V' and the relative product UV*. The raw bounds allow unequal radii. -/
theorem gainTests {u h k e p : ℝ} {U V' W : Measure E2}
    (Y : YMovingCenter) (hp : 0 ≤ p)
    (hU : HalfDisk U) (hg : U (disk h) = 0)
    (hV : HalfDisk V') (hiV : InnerBound V' k p)
    (hW : HalfDisk W) (hiW : InnerBound W e p)
    (ordinary : π / 4 ≤ u)
    (one : ∀ {s : ℝ}, 0 < s → s ≤ 1 / 2 →
      π / 4 + π * s ^ 2 - overlap U (1 / 2) s ≤ u)
    (two : ∀ {s t : ℝ}, 0 < s → s ≤ 1 / 2 → 0 < t → t ≤ 1 / 2 → s + t ≤ e →
      π / 4 + π * s ^ 2 + π * t ^ 2 - overlap U (1 / 2) s - overlap V' (1 / 2) t ≤ u)
    (three : ∀ {s t : ℝ}, 0 < s → s ≤ 1 / 2 → 0 < t → t ≤ 1 / 2 →
      s + 1 / 2 ≤ h → t + 1 / 2 ≤ k →
      π / 4 + π * s ^ 2 + π * t ^ 2 - overlap W s t ≤ u) :
    Integer.GainTests u h k e p := by
  refine ⟨ordinary, ?_, ?_, ?_⟩
  · intro s hs hs' hh
    exact single Y hs hs' hh hU hg (one hs hs')
  · intro s hs hs' he hh hk
    exact second Y hs hs' hh hk hp hU hg hV hiV
      (two hs hs' hs hs' (by rwa [← two_mul]))
  · intro s t he ht hts hsh htk _ hst
    have hs := ht.trans_le hts
    have hs' : s ≤ 1 / 2 := by linarith only [ht, hst]
    exact third hs.le ht.le he.le hp hst hW hiW
      (three hs hs' ht (hts.trans hs') (le_sub_iff_add_le.mp hsh) (le_sub_iff_add_le.mp htk))

end LossTests
end Layers
