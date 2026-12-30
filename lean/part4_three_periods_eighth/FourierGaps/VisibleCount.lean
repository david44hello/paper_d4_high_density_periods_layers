-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Visible
public import FourierGaps.StarBounds
public import FourierGaps.Grid

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory
open scoped Classical

variable {X : Config}

theorem visible_separated {θ : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000)
    {i : X.Site} (hi : X.Visible θ i) (j : X.Site) (hne : j ≠ i) :
    1 ≤ dist (X.pos i) (X.pos j) := by
  obtain ⟨t, ht, hg⟩ := hi
  obtain ⟨F, _, hd, hf⟩ := star_distances hθ hs i t ht hg
  by_cases hj : j ∈ F
  · have hx : (13 : ℝ) / 10 < Real.sqrt 2 := by
      apply Real.lt_sqrt_of_sq_lt
      norm_num
    linarith only [(abs_lt.mp (hd j hj)).1, hx, hs]
  · linarith only [hf j hne hj, hs]

theorem visible_count {θ : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000)
    (p : E4) (r : ℝ) (hr : 0 ≤ r) (A : Finset X.Site)
    (hA : ∀ i ∈ A, X.Visible θ i ∧ dist p (X.pos i) ≤ r) :
    (A.card : ℝ) ≤ (2 * r + 1) ^ 4 := by
  let B (i : X.Site) : Set E4 := Metric.ball (X.pos i) (1 / 2)
  have hdist (i : X.Site) (x : E4) (hx : x ∈ B i) :
      dist (X.pos i) x < 1 / 2 := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hx
  have hd : Set.PairwiseDisjoint (A : Set X.Site) B := by
    intro i hi j _ hij
    refine Set.disjoint_left.mpr ?_
    intro x hxi hxj
    have hsep := visible_separated hθ hs (hA i hi).1 j (Ne.symm hij)
    have hxj' : dist x (X.pos j) < 1 / 2 := Metric.mem_ball.mp hxj
    linarith only [hsep, dist_triangle (X.pos i) x (X.pos j),
      hdist i x hxi, hxj']
  have hsub : (⋃ i ∈ A, B i) ⊆ Metric.ball p (r + 1 / 2) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    rw [Metric.mem_ball, dist_comm]
    exact (dist_triangle p (X.pos i) x).trans_lt
      (add_lt_add_of_le_of_lt (hA i hi).2 (hdist i x hxi))
  have hm : ∀ i ∈ A, MeasurableSet (B i) :=
    fun i _ => Metric.isOpen_ball.measurableSet
  have hfin : ∀ i ∈ A, volume (B i) ≠ ⊤ :=
    fun i _ => measure_ball_lt_top.ne
  have hcenter (c : E4) (s : ℝ) :
      volume.real (Metric.ball c s) = volume.real (Metric.ball (0 : E4) s) := by
    simp only [measureReal_def]
    rw [InnerProductSpace.volume_ball c s,
      InnerProductSpace.volume_ball (0 : E4) s]
  have hvol : volume.real (⋃ i ∈ A, B i) =
      (A.card : ℝ) * volume.real (Metric.ball (0 : E4) (1 / 2)) := by
    calc
      _ = ∑ i ∈ A, volume.real (B i) := by
        simp only [measureReal_def]
        rw [measure_biUnion_finset hd hm, ENNReal.toReal_sum hfin]
      _ = ∑ _i ∈ A, volume.real (Metric.ball (0 : E4) (1 / 2)) :=
        Finset.sum_congr rfl fun i _ => hcenter (X.pos i) (1 / 2)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine le_of_mul_le_mul_right ?_ (grid_ball_pos (1 / 2) (by norm_num))
  calc
    (A.card : ℝ) * volume.real (Metric.ball (0 : E4) (1 / 2)) =
        volume.real (⋃ i ∈ A, B i) := hvol.symm
    _ ≤ volume.real (Metric.ball p (r + 1 / 2)) :=
      measureReal_mono hsub measure_ball_lt_top.ne
    _ = (2 * r + 1) ^ 4 * volume.real (Metric.ball (0 : E4) (1 / 2)) := by
      rw [hcenter p (r + 1 / 2), grid_ball_volume (r + 1 / 2) (by positivity),
        grid_ball_volume (1 / 2) (by norm_num)]
      ring

end FourierGaps
