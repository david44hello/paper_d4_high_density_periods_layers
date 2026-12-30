-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.ShortPair
public import Layers.DiskScaling
public import Layers.LossTests

@[expose] public section
noncomputable section

namespace Layers
namespace ShortPair

open Real

/-! Z IV.3–4, for the intersection areas of §8.2. The numerical comparisons
adapt the companion proofs in PartIV_Intermediate and PartIV_SmallAngle.
Monotonicity of disk overlap lets us use the half-disk formula only at
fixed separations. -/

private lemma scaled_segment (hY : YHalfLens) {s e r : ℝ} (hs : 0 < s)
    (hr : 0 ≤ r) (hr' : r < 1) (he : 2 * s * r ≤ e) :
    overlapArea s s e ≤ 2 * s ^ 2 * (arccos r - r * √(1 - r ^ 2)) := by
  refine (LossTests.diskOverlap_antitone s s (by positivity) he).trans_eq ?_
  have h := Integer.diskOverlap_smul (show 0 < 2 * s by positivity) (1 / 2) (1 / 2) r
  rw [show 2 * s * (1 / 2) = s by ring, hY r hr hr'] at h
  rw [h]
  ring

private lemma arccos_le_double {r t c : ℝ} (ht : 0 ≤ t) (ht' : 2 * t ≤ π)
    (hc : |cos t| ≤ c) (hr : 2 * c ^ 2 - 1 ≤ r) : arccos r ≤ 2 * t := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at h
  have hcos : cos (2 * t) ≤ r := by rw [cos_two_mul]; linarith only [h, hr]
  simpa only [arccos_cos (by positivity : 0 ≤ 2 * t) ht'] using arccos_le_arccos hcos

/-- The three left-endpoint estimates in Z IV.4. -/
theorem segments (hY : YHalfLens) (e : ℝ) (_he : 0 < e) (_he' : e ≤ 0.30) :
    (e ≤ 0.20 → overlapArea 0.20 0.20 e ≤ 0.126) ∧
    (0.20 ≤ e → e ≤ 0.25 → overlapArea 0.20 0.20 e ≤ 0.050) ∧
    (0.25 ≤ e → overlapArea 0.20 0.20 e ≤ 0.034) := by
  have hs : (0 : ℝ) < 0.20 := by norm_num
  refine ⟨fun _ => ?_, fun h _ => ?_, fun h => ?_⟩
  · refine (LossTests.overlap_area hs.le hs.le e).trans ?_
    rw [min_self]
    linarith only [pi_lt_d4]
  · refine (scaled_segment hY hs (r := 1 / 2) (by norm_num) (by norm_num)
      (by linarith only [h])).trans ?_
    have ha : arccos (1 / 2) = π / 3 := by
      rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith only [pi_pos])]
    have hb : 0.866 < √(1 - (1 / 2 : ℝ) ^ 2) :=
      (lt_sqrt (by norm_num)).mpr (by norm_num)
    rw [ha]
    linarith only [hb, pi_lt_d4]
  · refine (scaled_segment hY hs (r := 5 / 8) (by norm_num) (by norm_num)
      (by linarith only [h])).trans ?_
    have hc : |cos 0.45| ≤ 0.9013 := by
      have ht := cos_bound (x := 0.45) (by norm_num)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.45)] at ht
      obtain ⟨hl, hu⟩ := abs_le.mp ht
      exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
    have ha := arccos_le_double (r := 5 / 8) (by norm_num) (by linarith only [pi_gt_d4])
      hc (by norm_num)
    have hb : 0.78 < √(1 - (5 / 8 : ℝ) ^ 2) :=
      (lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith only [ha, hb]

private lemma intermediate_overlap (hY : YHalfLens) {s e : ℝ}
    (hs : 0 < s) (hs' : s ≤ 0.20) (he : 0.30 ≤ e) :
    overlapArea s s e < 0.15 * (π * s ^ 2) := by
  refine (scaled_segment hY hs (r := 3 / 4) (by norm_num) (by norm_num)
    (by linarith only [hs', he])).trans_lt ?_
  have hc : |cos 0.365| ≤ 0.935 := by
    have ht := cos_bound (x := 0.365) (by norm_num)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.365)] at ht
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  have ha := arccos_le_double (r := 3 / 4) (by norm_num) (by linarith only [pi_gt_d4])
    hc (by norm_num)
  have hb : 0.661 < √(1 - (3 / 4 : ℝ) ^ 2) :=
    (lt_sqrt (by norm_num)).mpr (by norm_num)
  have h : 2 * (arccos (3 / 4) - 3 / 4 * √(1 - (3 / 4 : ℝ) ^ 2)) < 0.15 * π := by
    linarith only [ha, hb, pi_gt_d4]
  linarith only [mul_lt_mul_of_pos_right h (sq_pos_of_pos hs)]

/- For the uncapped radius the determinant is at least the first factor.
The coefficient 40/23 is 2/1.15 in the density comparison of Z IV.3.
Use affine lower bounds for both factors, expanding at s = 0.175 and
bounding the square of the second base by its tangent at 0.95. The
product of the affine bounds is concave and exceeds one at both ends. -/
private lemma intermediate_product {s : ℝ} (hs : 0.15 ≤ s) (hs' : s ≤ 0.20) :
    1 < 2 * (1 - 2 * s) * (1 - 4 * s ^ 2) * (π / 4 + 40 * (π * s ^ 2) / 23) ^ 2 := by
  have ha : 2.0735 - 5.33 * s ≤ 2 * (1 - 2 * s) * (1 - 4 * s ^ 2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (s - 0.175))]
  have hb : 0.27 + 3.64 * s ≤ (π / 4 + 40 * (π * s ^ 2) / 23) ^ 2 := by
    have hπ := mul_nonneg (sub_nonneg.mpr pi_gt_d4.le)
      (show 0 ≤ 1 / 4 + 40 * s ^ 2 / 23 by positivity)
    linarith only [hπ, hs', sq_nonneg (s - 0.175),
      sq_nonneg (π / 4 + 40 * (π * s ^ 2) / 23 - 0.95)]
  have hab : 1 < (2.0735 - 5.33 * s) * (0.27 + 3.64 * s) := by
    linarith only [hs', mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hs')]
  exact hab.trans_le (mul_le_mul ha hb (by linarith only [hs])
    ((show 0 ≤ 2.0735 - 5.33 * s by linarith only [hs']).trans ha))

private lemma intermediate_density {u x z s : ℝ} (hp : Parameters u x z)
    (hs : 0.15 ≤ s) (hs' : s ≤ 0.20) (hsx : s = √(1 - x) - 1 / 2)
    (he : √(max 0 (1 - z)) < 2 * s) :
    u < π / 4 + 40 * (π * s ^ 2) / 23 := by
  have hz : 1 - z ≤ (2 * s) ^ 2 :=
    (le_max_right 0 (1 - z)).trans (sqrt_le_iff.mp he.le).2
  have hx : x = 1 - (s + 1 / 2) ^ 2 := by
    rw [hsx, sub_add_cancel, sq_sqrt (sub_nonneg.mpr hp.lt_one.le), sub_sub_cancel]
  have hd : 2 * (1 - 2 * s) * (1 - 4 * s ^ 2) ≤ (u ^ 2)⁻¹ := by
    have hdet := hp.det
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast] at hdet
    rw [hdet]
    calc
      _ = 4 * x ^ 2 - (2 * x - (1 - 4 * s ^ 2)) ^ 2 := by rw [hx]; ring
      _ ≤ _ := sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hp.hz)
        (by linarith only [hz] : 2 * x - z ≤ 2 * x - (1 - 4 * s ^ 2)) 2) _
  have h := (intermediate_product hs hs').trans_le (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
  have hu : 0 < u := lt_trans (by positivity) hp.pi_lt
  rw [inv_mul_eq_div, lt_div_iff₀ (by positivity), one_mul] at h
  have hpos : 0 < π / 4 + 40 * (π * s ^ 2) / 23 := by positivity
  nlinarith only [h, hu, hpos]

/-- Z IV.3. With the radius capped at 0.20, the second-moment lower
bound strictly exceeds the largest possible overlap at the gap. -/
theorem intermediate (hY : YHalfLens) {u x z : ℝ} (hp : Parameters u x z) (_hxz : x < z)
    (he : 0.30 ≤ √(max 0 (1 - z)))
    (he' : √(max 0 (1 - z)) < 2 * (√(1 - x) - 1 / 2)) :
    let s := min 0.20 (√(1 - x) - 1 / 2)
    overlapArea s s (√(max 0 (1 - z))) < 2 * (π * s ^ 2) ^ 2 / (u - π / 4) - π * s ^ 2 := by
  intro s
  have hs : 0.15 < s := lt_min (by norm_num) (by linarith only [he, he'])
  have hs' : s ≤ 0.20 := min_le_left _ _
  have hs₀ : 0 < s := by linarith only [hs]
  refine (intermediate_overlap hY hs₀ hs' he).trans ?_
  have hu : u < π / 4 + 40 * (π * s ^ 2) / 23 := by
    rcases le_total 0.20 (√(1 - x) - 1 / 2) with h | h
    · rw [show s = 0.20 from min_eq_left h]
      linarith only [hp.hi, pi_gt_d4]
    · have hse : s = √(1 - x) - 1 / 2 := min_eq_right h
      exact intermediate_density hp hs.le hs' hse (by rw [hse]; exact he')
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (sub_pos.mpr hp.pi_lt)]
  linarith only [mul_lt_mul_of_pos_right hu (show 0 < π * s ^ 2 by positivity)]

end ShortPair
end Layers
