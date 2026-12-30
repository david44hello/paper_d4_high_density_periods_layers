-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Shared
import Layers.LossTests
import Layers.Prior.DiskArea

public section
noncomputable section

namespace Layers.Integer
open Real MeasureTheory Metric

private theorem pair_scale_pos : (0 : ℝ) < M := by norm_num [M]

/-- Move to the lower separation and enlarge the smaller disk to the larger radius. -/
private theorem pair_lens {s t d e : ℝ} (hts : t ≤ s) (hd : 0 < d)
    (hde : d ≤ e) (hds : d ≤ 2 * s) :
    diskOverlap s t e ≤
      2 * s ^ 2 * arctan (√(4 * s ^ 2 - d ^ 2) / d) - d * √(4 * s ^ 2 - d ^ 2) / 2 := by
  apply (LossTests.diskOverlap_antitone s t hd.le hde).trans
  let w : E2 := WithLp.toLp 2 ![d, 0]
  have hw : dist (0 : E2) w = d := by
    rw [dist_zero_left]
    have hsq : ‖w‖ ^ 2 = d ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, w, Fin.sum_univ_two, Real.norm_eq_abs]
    nlinarith only [hsq, hd, norm_nonneg w]
  have hlens := MarkedGaps.DiskArea.volumeReal_ball_inter_ball_eq_arctan 0 w
    (r := s) (by rwa [hw]) (by rwa [hw])
  rw [hw] at hlens
  rw [← hlens]
  exact measureReal_mono (fun _ hx => ⟨hx.1, ball_subset_ball hts hx.2⟩)
    ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne

/-- The two ends of the integer square-root interval have opposite roles. -/
private theorem pair_chord {m E : ℤ} (hr : 0 ≤ 4 * sq m - sq E) :
    let c := rt (4 * sq m - sq E)
    let x := √(4 * radius m ^ 2 - radius E ^ 2)
    radius c ≤ x ∧ x ≤ radius (c + 1) := by
  obtain ⟨hc, hl, hu⟩ := rt_spec hr
  have heq : 4 * radius m ^ 2 - radius E ^ 2 =
      ((4 * sq m - sq E : ℤ) : ℝ) / (M : ℝ) ^ 2 := by
    unfold radius sq
    push_cast
    ring
  dsimp only
  rw [heq, sqrt_div' _ (sq_nonneg _), sqrt_sq pair_scale_pos.le]
  constructor
  · apply div_le_div_of_nonneg_right _ pair_scale_pos.le
    apply le_sqrt_of_sq_le
    rw [pow_two]
    exact_mod_cast hl
  · apply div_le_div_of_nonneg_right _ pair_scale_pos.le
    apply sqrt_le_iff.mpr
    constructor
    · exact_mod_cast add_nonneg hc zero_le_one
    rw [pow_two]
    exact_mod_cast hu.le

private theorem pair_sector (h : YAngleBound) (m : ℤ) {k E θ : ℤ} {x : ℝ}
    (hk : 0 ≤ k) (hE : 0 < E) (ha : angle k E = some θ) (hx : x ≤ radius k) :
    M * (2 * radius m ^ 2 * arctan (x / radius E)) ≤
      (ceilRatio (2 * sq m * θ) S : ℝ) := by
  have hM := pair_scale_pos
  have hang : (M : ℝ) * arctan (x / radius E) ≤ θ := by
    have hle := arctan_mono (div_le_div_of_nonneg_right hx (radius_pos hE).le)
    unfold radius at hle
    rw [div_div_div_cancel_right₀ hM.ne'] at hle
    exact (mul_le_mul_of_nonneg_left hle hM.le).trans (h hk hE ha)
  have hS : 0 < S := by norm_num [S, M]
  have hc : 2 * sq m * θ ≤ ceilRatio (2 * sq m * θ) S * S :=
    (ceilRatio_le_iff hS).mp le_rfl
  calc
    _ = 2 * radius m ^ 2 * (M * arctan (x / radius E)) := by ring
    _ ≤ 2 * radius m ^ 2 * θ := mul_le_mul_of_nonneg_left hang (by positivity)
    _ = ((2 * sq m * θ : ℤ) : ℝ) / S := by
      unfold radius sq S
      push_cast
      ring
    _ ≤ _ := (div_le_iff₀ (Int.cast_pos.mpr hS)).mpr (by exact_mod_cast hc)

private theorem pair_triangle {E c : ℤ} {x : ℝ} (hE : 0 < E) (hx : radius c ≤ x) :
    ((E * c / (2 * M) : ℤ) : ℝ) ≤ M * (radius E * x / 2) := by
  have hM := pair_scale_pos
  calc
    _ ≤ ((E * c : ℤ) : ℝ) / ((2 * M : ℤ) : ℝ) := by
      apply (le_div_iff₀ (by push_cast; positivity)).mpr
      exact_mod_cast Int.ediv_mul_le (E * c) (show 2 * M ≠ 0 by norm_num [M])
    _ = M * (radius E * radius c / 2) := by
      unfold radius
      push_cast
      field_simp
    _ ≤ _ := by gcongr; exact (radius_pos hE).le

/-- The successful overlapping branch uses only the angle estimate from Y.
The two disk areas and the triangle round down, while the sectors round up. -/
theorem yPairBound (h : YAngleBound) : YPairBound := by
  intro a b E g e _ hba hE he hn hmn _ hg
  dsimp only
  have hts := radius_mono (innerRadius_mono hba)
  have hds : radius E ≤ 2 * radius (innerRadius a) := by
    have hsum := radius_mono hmn.le
    rw [radius_add] at hsum
    linarith only [hsum, hts]
  have hlens := pair_lens hts (radius_pos hE) he hds
  have hinner (p : ℤ) : max 0 (p - M / 2) = innerRadius p := rfl
  simp [pairGain, hinner, not_le.mpr hmn, hn.ne', hE.ne', guard,
    Option.bind_eq_some_iff] at hg
  obtain ⟨hsq, θ, ha, rfl⟩ := hg
  have hr := sub_nonneg.mpr hsq
  obtain ⟨hl, hu⟩ := pair_chord hr
  have hk := add_nonneg (rt_spec hr).1 zero_le_one
  have hsec := pair_sector h (innerRadius a) hk hE ha hu
  have htri := pair_triangle hE hl
  rw [Int.cast_add, Int.cast_sub, Int.cast_add]
  linarith only [disk_bound (innerRadius a), disk_bound (innerRadius b), hsec, htri,
    mul_le_mul_of_nonneg_left hlens pair_scale_pos.le]

end Layers.Integer
