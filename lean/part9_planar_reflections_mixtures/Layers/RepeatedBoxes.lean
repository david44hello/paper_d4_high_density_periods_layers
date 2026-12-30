-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.Scalene
public import Layers.LossTests
public import Layers.LongPair
public import Layers.ShortPair

@[expose] public section
noncomputable section

namespace Layers
namespace ShortPair

open Real MeasureTheory Metric Filter
open LossTests (disk)

/-! The scalar tests for a repeated shorter pair in §8.2 and Z IV. -/

/-- The open gap bounds the overlap on the support of the lens. At tangency
the lens vanishes, so only the open disk of radius twice the test radius
contributes. -/
theorem radial {ζ : Measure E2} [IsLocallyFiniteMeasure ζ] {e s : ℝ}
    (hg : ζ (ball 0 e) = 0) (he : 0 ≤ e) (_hs : 0 < s) :
    lens s s ζ ≤ ζ.real (ball 0 (2*s)) * overlapArea s s e := by
  have hnull : ∀ᵐ ξ ∂ζ, ξ ∉ ball (0 : E2) e := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hg
  let A := disk (2*s)
  have hA : MeasurableSet A := measurableSet_ball
  have hi : Integrable (A.indicator fun _ => overlapArea s s e) ζ :=
    (integrable_indicator_iff hA).mpr (integrableOn_const measure_ball_lt_top.ne)
  unfold lens
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
    hi ?_).trans_eq ?_
  · filter_upwards [hnull] with ξ hξ
    simp only [mem_ball, dist_zero_right, not_lt] at hξ
    by_cases h : ξ ∈ A
    · rw [Set.indicator_of_mem h]
      exact LossTests.diskOverlap_antitone s s he hξ
    rw [Set.indicator_of_notMem h]
    simp only [A, disk, mem_ball, dist_zero_right, not_lt, two_mul] at h
    exact (Integer.diskOverlap_zero (norm_nonneg ξ) h).le
  · rw [integral_indicator_const _ hA, smul_eq_mul]

variable {u x z : ℝ} {η : Measure E2} [IsLocallyFiniteMeasure η]

/-- All radii up to one half use the same finite restriction of the
diffraction. This lets us compare the resulting moving-disk integrals. -/
private theorem moving_lens {s : ℝ} (hs : s ≤ 1/2) :
    lens (1/2) s η = ∫ c in disk s, (η.restrict (disk 1)).real (ball c (1/2)) := by
  have hfin : IsFiniteMeasure (η.restrict (disk 1)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_ball_lt_top⟩
  rw [← LossTests.moving_disks]
  change (∫ ξ, Integer.diskOverlap (1/2) s ‖ξ‖ ∂η) =
    ∫ ξ in disk 1, Integer.diskOverlap (1/2) s ‖ξ‖ ∂η
  rw [← integral_indicator measurableSet_ball]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  by_cases h : ξ ∈ disk 1
  · rw [Set.indicator_of_mem h]
  rw [Set.indicator_of_notMem h]
  simp only [disk, mem_ball, dist_zero_right, not_lt] at h
  exact Integer.diskOverlap_zero (norm_nonneg ξ) (by linarith)

/-- The gain for a single disk integrates one minus the moving half-disk
mass. It increases with the radius, so the scalar test at one half suffices. -/
private theorem single_of_scalar (hu : u ≤ 1) (hb : HalfDisks η)
    (hscalar : π/2 - u ≤ lens (1/2) (1/2) η) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) :
    π/4 + π*s^2 - lens (1/2) s η ≤ u := by
  let f := fun c : E2 => (η.restrict (disk 1)).real (ball c (1/2))
  have hf (c : E2) : f c ≤ 1 := by
    have hm : η.restrict (disk 1) (ball c (1/2)) ≤ 1 := by
      rw [Measure.restrict_apply measurableSet_ball]
      exact (measure_mono Set.inter_subset_left).trans (hb c)
    simpa [f, Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top hm
  rw [moving_lens le_rfl] at hscalar
  rw [moving_lens hs']
  have hi : IntegrableOn f (disk (1/2)) volume := by
    by_contra hn
    change π/2 - u ≤ ∫ c in disk (1/2), f c at hscalar
    rw [integral_undef hn] at hscalar
    linarith only [hu, hscalar, Real.pi_gt_d4]
  have hsub : disk s ⊆ disk (1/2) := ball_subset_ball hs'
  have hone : IntegrableOn (fun _ : E2 => (1 : ℝ)) (disk (1/2)) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hmono : (∫ c in disk s, 1 - f c) ≤ ∫ c in disk (1/2), 1 - f c :=
    setIntegral_mono_set (hone.sub hi)
      (Eventually.of_forall fun c => sub_nonneg.mpr (hf c))
      (Eventually.of_forall fun _ h => hsub h)
  rw [integral_sub (hone.mono_set hsub) (hi.mono_set hsub), integral_sub hone hi,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    LossTests.disk_area 0 hs.le, LossTests.disk_area 0 (by norm_num : (0:ℝ) ≤ 1/2)] at hmono
  unfold f at hmono
  linarith only [hscalar, hmono]

/-- Use the same spectrum for both shortest lengths. In the large-gap
range the two inner disks are separated. Their bound follows from the
equal-radius joint test with zero ordinary overlap, so the zero measure
suffices for the relative spectrum in the numerical comparison. -/
private theorem repeated_tests (hp : Parameters u x z) (hb : HalfDisks η)
    (hg : η (ball 0 (√(1-x))) = 0) (hscalar : π/2 - u ≤ lens (1/2) (1/2) η)
    (hjoint : ∀ s : ℝ, 0 < s → s ≤ 1/2 → 2*s ≤ √(max 0 (1-z)) →
      π/4 + 2 * (π*s^2) - 2 * lens (1/2) s η ≤ u)
    (he : 2 * (√(1-x) - 1/2) ≤ √(max 0 (1-z))) :
    LongPair.Tests u x x z η η 0 := by
  have hr : LongPair.radius x = √(1-x) := by
    rw [LongPair.radius, max_eq_right (sub_nonneg.mpr hp.lt_one.le)]
  have hη : LongPair.Spectrum η x := ⟨by rwa [hr], hb⟩
  have hzero : LongPair.Spectrum 0 z := ⟨by simp, by simp⟩
  refine ⟨hη, hη, hzero, hscalar, fun _ hs hs' => single_of_scalar hp.hi hb hscalar hs hs',
    ?_, ?_⟩
  · intro s hs hs' hsep
    change π/4 + 2*π*s^2 - lens (1/2) s η - lens (1/2) s η ≤ u
    linarith only [hjoint s hs hs' hsep]
  · intro s t ht hts hs hsx _
    rw [hr] at hsx
    have h := hjoint s (ht.trans_le hts) hs (by linarith only [hsx, he])
    rw [lens_zero hg hsx] at h
    rw [LongPair.overlap, integral_zero_measure, sub_zero]
    have hsq := pow_le_pow_left₀ ht.le hts 2
    linarith only [h, mul_le_mul_of_nonneg_left hsq pi_pos.le]

/-- Z IV.2, including the equilateral endpoint. Apply the ordered
comparison of Y IV and VI to the tests derived from the aggregate. -/
theorem boxes (hY : LongPair.YGeometry) {u x z : ℝ} {η : Measure E2}
    [IsLocallyFiniteMeasure η] (hp : Parameters u x z) (hb : HalfDisks η)
    (hg : η (ball 0 (√(1-x))) = 0) (hscalar : π/2 - u ≤ lens (1/2) (1/2) η)
    (hjoint : ∀ s : ℝ, 0 < s → s ≤ 1/2 → 2*s ≤ √(max 0 (1-z)) →
      π/4 + 2 * (π*s^2) - 2 * lens (1/2) s η ≤ u)
    (he : 2 * (√(1-x) - 1/2) ≤ √(max 0 (1-z))) :
    (x = 2/3 ∧ z = 2/3) ∨ √(max 0 (1-z)) ≤ 1/4 := by
  have tests := repeated_tests hp hb hg hscalar hjoint he
  have hd : u ^ (-2 : ℤ) = 4*x*x - (x+x-z)^2 := by rw [hp.det]; ring
  rcases hY.boxes hp.hx.le le_rfl hp.hxz (by linarith [hp.hz]) hp.lo hp.hi hd
      η η 0 tests with ⟨_, hz⟩ | htri
  · right
    rw [sqrt_le_iff]
    exact ⟨by norm_num, max_le (by norm_num) (by linarith)⟩
  have hz : 0 < 1 - z := by linarith only [(abs_le.mp htri.2.2).2]
  have hpos : 0 < LongPair.radius z := sqrt_pos.mpr (lt_max_of_lt_right hz)
  have hle : LongPair.radius z ≤ 1 := by
    rw [LongPair.radius, max_eq_right hz.le, sqrt_le_one]
    linarith [hp.hx, hp.hxz]
  have hj := tests.joint (LongPair.radius z / 2) (half_pos hpos) (by linarith) (by linarith)
  obtain ⟨hx, _, hz'⟩ := hY.triangle le_rfl hp.hxz htri hp.lo hp.hi hd
    η η tests.first tests.second hj
  exact Or.inl ⟨hx, hz'⟩

end ShortPair
end Layers
