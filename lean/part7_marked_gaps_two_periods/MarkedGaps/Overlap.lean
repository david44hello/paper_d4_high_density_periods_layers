-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Spectral
public import MarkedGaps.LensIntegral

/-!
# Continuity of the area of overlap
Version 1.00. Keep the two radii fixed and vary the second center. The exceptional circle has zero area.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.Moving
open MeasureTheory Filter Metric Set
open scoped Topology

theorem overlap_continuous (s t : ℝ) : Continuous (overlap s t) := by
  let f (x : Plane) := (ball (0:Plane) s ∩ ball x t).indicator (fun _ => (1:ℝ))
  have eq : overlap s t = fun x => ∫ y, f x y := by
    ext x
    dsimp only [f]
    rw [integral_indicator_const _ (measurableSet_ball.inter measurableSet_ball)]
    simp [overlap]
  rw [eq]
  apply continuous_iff_continuousAt.mpr
  intro x
  let bound := (ball (0:Plane) s).indicator (fun _ => (1:ℝ))
  apply tendsto_integral_filter_of_dominated_convergence (F := f) (f := f x) bound
  · exact Eventually.of_forall fun z => (measurable_const.indicator
      (measurableSet_ball.inter measurableSet_ball)).aestronglyMeasurable
  · refine Eventually.of_forall fun z => ae_of_all _ fun y => ?_
    by_cases h : y ∈ ball (0:Plane) s
    · simp [f,bound,h,Set.indicator]
      split <;> norm_num
    · simp [f,bound,h]
  · exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  · have hn : ∀ᵐ y : Plane, dist y x ≠ t := by
      exact ae_iff.mpr (by simpa only [not_not, ← Metric.mem_sphere, ofPred_mem_eq] using
        Measure.addHaar_sphere (volume : Measure Plane) x t)
    filter_upwards [hn] with y hy
    have ht : Tendsto (fun z : Plane => dist y z) (𝓝 x) (𝓝 (dist y x)) :=
      (continuous_const.dist continuous_id).tendsto x
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hy with hl|hg
    · filter_upwards [ht.eventually (gt_mem_nhds hl)] with z hz
      have hx : y ∈ ball x t := hl
      have hz' : y ∈ ball z t := hz
      simp [f,Set.indicator,hx,hz']
    · filter_upwards [ht.eventually (lt_mem_nhds hg)] with z hz
      have hx : y ∉ ball x t := not_lt.mpr hg.le
      have hz' : y ∉ ball z t := not_lt.mpr (le_of_lt hz)
      simp [f,hx,hz']

theorem overlap_support {s t : ℝ} (hs : s ≤ 1/2) (ht : t ≤ 1/2) :
    tsupport (overlap s t) ⊆ closedBall 0 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (Spectral.disjoint_overlap (by linarith))

end MarkedGaps.Moving
