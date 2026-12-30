-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Grid

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory
open scoped Classical

theorem reciprocal_count {X : Config} (w : X.Site → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hl : ∀ x : E4, ∀ F : Finset X.Site,
      (∀ i ∈ F, dist x (X.pos i) < 1/8) → (∑ i ∈ F, w i) ≤ 1)
    (p : E4) (r : ℝ) (hr : 0 ≤ r) (A : Finset X.Site)
    (hA : ∀ i ∈ A, dist p (X.pos i) ≤ r) :
    (∑ i ∈ A, w i) ≤ (8 * r + 1) ^ 4 := by
  let B (i : X.Site) : Set E4 := Metric.ball (X.pos i) (1 / 8)
  let f (i : X.Site) : E4 → ℝ := (B i).indicator (fun _ => w i)
  have hint (c : E4) (s a : ℝ) :
      Integrable ((Metric.ball c s).indicator (fun _ : E4 => a)) volume := by
    rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    exact integrableOn_const measure_ball_lt_top.ne
  have hcenter (c : E4) (s : ℝ) :
      volume.real (Metric.ball c s) = volume.real (Metric.ball (0 : E4) s) := by
    simp only [measureReal_def]
    rw [InnerProductSpace.volume_ball c s,
      InnerProductSpace.volume_ball (0 : E4) s]
  have hmass (c : E4) (s a : ℝ) :
      (∫ x : E4, (Metric.ball c s).indicator (fun _ => a) x) =
        a * volume.real (Metric.ball (0 : E4) s) := by
    rw [integral_indicator Metric.isOpen_ball.measurableSet,
      setIntegral_const, smul_eq_mul, hcenter c s, mul_comm]
  have hsum (x : E4) :
      (∑ i ∈ A, f i x) = ∑ i ∈ A.filter (fun i => x ∈ B i), w i := by
    simp only [f, Set.indicator_apply, Finset.sum_filter]
  have hle (x : E4) :
      (∑ i ∈ A, f i x) ≤
        (Metric.ball p (r + 1 / 8)).indicator (fun _ => (1 : ℝ)) x := by
    rw [hsum x, Set.indicator_apply]
    split
    · refine hl x (A.filter (fun i => x ∈ B i)) ?_
      intro i hi
      exact Metric.mem_ball.mp (Finset.mem_filter.mp hi).2
    · rename_i hx
      apply le_of_eq
      refine Finset.sum_eq_zero fun i hi => ?_
      obtain ⟨hiA, hxi⟩ := Finset.mem_filter.mp hi
      have hix : dist (X.pos i) x < 1 / 8 := by
        rw [dist_comm]
        exact Metric.mem_ball.mp hxi
      exfalso
      apply hx
      rw [Metric.mem_ball, dist_comm]
      exact (dist_triangle p (X.pos i) x).trans_lt
        (add_lt_add_of_le_of_lt (hA i hiA) hix)
  refine le_of_mul_le_mul_right ?_ (grid_ball_pos (1 / 8) (by norm_num))
  calc
    (∑ i ∈ A, w i) * volume.real (Metric.ball (0 : E4) (1 / 8)) =
        ∑ i ∈ A, ∫ x : E4, f i x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (hmass (X.pos i) (1 / 8) (w i)).symm
    _ = ∫ x : E4, ∑ i ∈ A, f i x := by
      symm
      apply integral_finsetSum
      intro i _
      exact hint (X.pos i) (1 / 8) (w i)
    _ ≤ ∫ x : E4,
        (Metric.ball p (r + 1 / 8)).indicator (fun _ => (1 : ℝ)) x := by
      refine integral_mono_of_nonneg ?_ (hint p (r + 1 / 8) 1)
        (Filter.Eventually.of_forall hle)
      refine Filter.Eventually.of_forall fun x => ?_
      change 0 ≤ ∑ i ∈ A, f i x
      rw [hsum x]
      exact Finset.sum_nonneg fun i _ => hw i
    _ = volume.real (Metric.ball (0 : E4) (r + 1 / 8)) := by
      rw [hmass p (r + 1 / 8) 1, one_mul]
    _ = (8 * r + 1) ^ 4 * volume.real (Metric.ball (0 : E4) (1 / 8)) := by
      rw [grid_ball_volume (r + 1 / 8) (by positivity),
        grid_ball_volume (1 / 8) (by norm_num)]
      ring

end FourierGaps
