-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.SampleVolume
import all FourierGaps.CellMagnitude

/-!
# Volume bound on complete samples
Version 1.00. Charge the whole quadratic statistic on rejected patches
and truncate the distinguished root separately at its prescribed radius.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical InnerProductSpace

variable {X : Config} {θ : ℝ}

/-- Average a statistic only when the entire patch passes the radius test,
with zero for every rejected sample. -/
def acceptedMean (P : Presentation X) (θ R : ℝ) (f : Sample P → ℝ) : ℝ :=
  expectation P (fun p => if X.Reliable θ R (P.label (p.1, 0)) then f p else 0)

private theorem accepted_cost (A : Atlas X θ) (P : Presentation X) (hd : X.HalfDensity)
    {R K : ℝ} (hr : 1 ≤ R) (hk : 0 ≤ K)
    (f : Sample P → ℝ) (hf : ∀ p, |f p| ≤ K) :
    |acceptedMean P θ R f - expectation P f| ≤
      K * (10 ^ 60 * R ^ 10 * (θ * P.strain θ + P.badMass θ)) := by
  let w (p : Sample P) : ℝ := if X.Reliable θ R (P.label (p.1,0)) then 0 else 1
  unfold acceptedMean
  refine (expectation_diff (z := fun p => K * w p) ?_).trans ?_
  · intro p
    by_cases h : X.Reliable θ R (P.label (p.1,0))
    · simp [h, w]
    · simpa [h, w] using hf p
  · rw [expectation_mul]
    exact mul_le_mul_of_nonneg_left (failure_mean P hd A.pos A.small hr) hk

def Atlas.cellStatistic (A : Atlas X θ) (P : Presentation X) (p : Sample P) :=
  observeD plusEnd minusEnd (fun v i => A.obs P p v i)

def Atlas.rootChange (A : Atlas X θ) (P : Presentation X) (p : Sample P) :=
  ‖(plusEnd 1).val + A.obs P p (plusEnd 1)‖ ^ 2 - ‖(plusEnd 1).val‖ ^ 2

private theorem cell_statistic_bound (A : Atlas X θ) (P : Presentation X) (p : Sample P) :
    |A.cellStatistic P p| ≤ 1792 * sampleError P θ 10 p ^ 2 := by
  have he (j i : Fin 4) (b : Bool) :
      ‖A.obs P p (endPoint j b) i‖ ≤ sampleError P θ 10 p :=
    (PiLp.norm_apply_le _ i).trans (A.obs_bound P p (by norm_num : (1:ℝ) ≤ 10)
      ((endpoint_small j b).trans (by norm_num)))
  exact cell_mag_bound ℝ (fun j i => A.obs P p (plusEnd j) i)
    (fun j i => A.obs P p (minusEnd j) i) _ (sampleError_nonneg A.pos p)
    (fun j i => he j i true) (fun j i => he j i false)

private theorem root_change_bound (A : Atlas X θ) (P : Presentation X) (p : Sample P) :
    |A.rootChange P p| ≤ 9 := by
  have hu : ‖(plusEnd 1).val‖ ≤ 2 := endpoint_small 1 true
  have ho := (A.obs_bound P p (show (1:ℝ) ≤ 2 by norm_num) hu).trans
    (sampleError_le A.pos p)
  have hx := (norm_add_le (plusEnd 1).val (A.obs P p (plusEnd 1))).trans (add_le_add hu ho)
  unfold Atlas.rootChange
  apply abs_le.mpr
  constructor
  · linarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2,
      sq_nonneg ‖(plusEnd 1).val + A.obs P p (plusEnd 1)‖]
  · linarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2, sq_nonneg ‖(plusEnd 1).val‖]

/-- A version of (7) for the periodic atlas. The entire cell statistic is
discarded on failure at radius ten. The root uses its own larger radius. -/
theorem truncated_volume :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ θ : ℝ, 0 < θ → θ ≤ η →
      ∀ {X : Config} (A : Atlas X θ) (P : Presentation X), X.HalfDensity → A.Periodic P →
        24 * acceptedMean P θ (10 * (1 + ‖(plusEnd 1).val‖)) (A.rootChange P) ≤
          acceptedMean P θ 10 (A.cellStatistic P) + C * (θ * P.strain θ + P.badMass θ) := by
  obtain ⟨C, η, hC, hη, hv⟩ := sample_volume
  let R : ℝ := 10 * (1 + ‖(plusEnd 1).val‖)
  refine ⟨C + 24 * 9 * 10 ^ 60 * R ^ 10 + 1792 * (10 ^ 61 + 10 ^ 60) * 10 ^ 10,
    η, by positivity, hη, ?_⟩
  intro θ ht hs X A P hd ha
  have hr : 1 ≤ R := by unfold R; linarith only [norm_nonneg (plusEnd 1).val]
  have hz := (abs_le.mp (accepted_cost A P hd hr (by norm_num : (0:ℝ) ≤ 9)
    (A.rootChange P) (root_change_bound A P))).2
  have hc := (abs_le.mp (accepted_cost A P hd (by norm_num : (1:ℝ) ≤ 10)
    (by norm_num : (0:ℝ) ≤ 1792) (A.cellStatistic P) (fun p =>
      (cell_statistic_bound A P p).trans (by
        have h := pow_le_pow_left₀ (sampleError_nonneg (R := 10) ht p) (sampleError_le ht p) 2
        linarith only [h])))).1
  have he := (abs_le.mp (sample_scale_cost (R := 10) P hd ht A.small (by norm_num)
    (A.cellStatistic P) (K := 1792) (by norm_num) (cell_statistic_bound A P))).2
  have h := hv θ ht hs A P hd ha
  rw [A.observeD_sample P] at h
  change 24 * expectation P (A.rootChange P) ≤
    P.strain θ * ((P.strain θ + P.badMass θ)⁻¹ * expectation P (A.cellStatistic P)) + _ at h
  change 24 * acceptedMean P θ R (A.rootChange P) ≤ _
  linarith only [h, he, hc, hz, mul_nonneg ht.le (P.strain_nonneg θ)]

end FourierGaps
