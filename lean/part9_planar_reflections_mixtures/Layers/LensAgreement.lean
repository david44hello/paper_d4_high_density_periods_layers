-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.LossTests
public import Layers.Prior.Moving

/-! # Disk areas and the gain from moving the center
Version 1.00. Apply the sector argument on the exterior of an open disk.
-/
@[expose] public section
noncomputable section

namespace Layers
open MeasureTheory Metric Real LossTests MarkedGaps
open scoped ENNReal

theorem yHalfLens : YHalfLens := by
  intro r hr hr'
  let c : E2 := WithLp.toLp 2 ![r, 0]
  have hc : dist (0 : E2) c = r := by
    rw [dist_zero_left, ← sq_eq_sq₀ (norm_nonneg _) hr]
    simp [EuclideanSpace.norm_sq_eq, c, Fin.sum_univ_two, Real.norm_eq_abs]
  change volume.real (ball (0 : E2) (1 / 2) ∩ ball c (1 / 2)) = _
  rcases hr.eq_or_lt with he | hp
  · rw [dist_eq_zero.mp (hc.trans he.symm), Set.inter_self, disk_area _ (by norm_num), ← he,
      arccos_zero]
    ring
  · rw [DiskArea.volumeReal_ball_inter_ball_eq_arccos _ _ (by rwa [hc]) (by rw [hc]; linarith),
      hc, show 2 * (1/2 : ℝ) = 1 by norm_num, div_one,
      show 4 * (1/2 : ℝ)^2 = 1 by norm_num]
    ring

theorem gainL_eq_lens {s r : ℝ} (hs : 0 < s) (hr : 1 / 2 ≤ r) :
    Integer.gainL s r = Lens.L s r := by
  rw [Integer.gainL, ite_eq_right (not_or.mpr ⟨hs.not_ge, hr.not_gt⟩)]
  rfl

theorem yGappedGain : YGappedGain := by
  intro η hB s r hs hs' hr hgap
  let : IsLocallyFiniteMeasure η :=
    ⟨fun c => ⟨ball c (1/2), ball_mem_nhds _ (by norm_num), (hB c).trans_lt ENNReal.one_lt_top⟩⟩
  have hg : ∀ᵐ x ∂η, r ≤ ‖x‖ := by
    rw [ae_iff]
    simpa only [not_le, disk, ball, dist_zero_right] using hgap
  have hhalf : ∀ᵐ x ∂η, 1/2 ≤ ‖x‖ := hg.mono (fun _ hx => hr.trans hx)
  have hD : Moving.HalfDisks η := by
    intro z _
    simpa only [Measure.real_def, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (hB z)
  have h := Lens.L_le_gain (μ := Moving.radial η) hs hs' hr
    (CircleAverage.ae_map_norm_ge η hg) (Moving.G_le η hs hs' hhalf hD)
  rw [← Moving.gain_eq η hs hs' hhalf, Moving.gainAt] at h
  rw [gainL_eq_lens hs hr]
  apply le_sub_comm.mpr
  simpa only [LossTests.overlap, LossTests.overlap_center, Moving.overlap, disk] using h

end Layers
