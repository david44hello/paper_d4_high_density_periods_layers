-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CoreCopy
public import FourierGaps.PackedVolume

/-!
# Exceptional volume and Gaussian tail
Version 1.00. The width is chosen so its square dominates the radius of the ball.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality MeasureTheory Filter Real
open scoped Topology Classical

theorem Row.Realizes.exceptional {D : Row} {X Y : Config} {P : Presentation Y}
    {e : ↥(X.window D.r) ≃ Fin P.size} (p : D.Realizes X P e)
    {R : ℝ} (hR : 0 < R) (hg : R ≤ D.g) (ha : 2 * R < D.A) :
    ∃ q : E4 → ℝ, (∀ t, 0 ≤ q t) ∧ Integrable q P.law ∧
      (∫ t, q t ∂P.law) = 1 - (D.core.card : ℝ) * (D.A - 2 * R) ^ 4 /
        (D.boxes.card * D.t ^ 4) ∧
      ∀ t, q t < 1 → ∃ v : E4, LocalCopy (X.translate v) (Y.translate t) D.d R := by
  obtain ⟨q, hq, hi, he, hs⟩ := packed_volume P (D.lower R) (D.A - 2 * R)
    (sub_pos.mpr ha) (D.safe R) (fun _ => rfl)
    (by rw [p.basis]; exact D.safe_subset hR) (D.safe_disjoint hR)
  rw [p.basis, rect_volume _ D.pos_L, D.prod_L, Fintype.card_coe] at he
  refine ⟨q, hq, hi, he, fun t ht => ?_⟩
  obtain ⟨j, hj⟩ := hs t ht
  exact ⟨D.move j t, p.local_copy hR hg hj⟩

theorem Config.HalfDensity.ball_count {X : Config} (hd : X.HalfDensity) :
    Tendsto (fun r : ℝ => ((X.window r).card : ℝ) / r ^ 4)
      atTop (𝓝 (volume.real (Metric.ball (0 : E4) 1) / 2)) := by
  let V := volume.real (Metric.ball (0 : E4) 1)
  have hV : 0 < V := grid_ball_pos 1 one_pos
  have h := (show Tendsto _ _ _ from hd).mul_const V
  rw [show 1 / 2 * V = V / 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [grid_ball_volume r hr.le]
  change _ / (r ^ 4 * V) * V = _
  field_simp

theorem Config.HalfDensity.packing_tail {X : Config} (hd : X.HalfDensity)
    {a : ℝ} (ha : 0 < a) (C : ℝ) :
    Tendsto (fun r : ℝ => ((X.window r).card : ℝ) * (C * exp (-a * r / 2)))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x ^ (4 : ℕ) * exp (-(a / 2) * x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      ((4 : ℕ) : ℝ) (a / 2) (half_pos ha)
  have hl := (hd.ball_count.mul ht).mul_const C
  rw [mul_zero, zero_mul] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [show -(a / 2) * r = -a * r / 2 by ring]
  field_simp

end FourierGaps
