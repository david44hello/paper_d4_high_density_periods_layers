-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.SampleMean

/-!
# A common error bound on a finite patch
Version 1.10. A failed match costs one. On a reliable patch we use the maximum
edge error with a quadratic loss in the radius. At fixed radius the cubed error is
negligible relative to positive strain if the tolerance and the ratio of bad
mass to strain both tend to zero.
-/
@[expose] public section
noncomputable section
namespace FourierGaps

open D4GaussianOptimality
open scoped Classical

variable {X : Config} {P : Presentation X} {θ R : ℝ}

def sampleError (P : Presentation X) (θ R : ℝ) (p : Sample P) : ℝ :=
  if X.Reliable θ R (P.label (p.1,0)) then
    10 ^ 9 * X.radiusError θ (40 * R) (P.label (p.1,0)) * R ^ 2 else 1

theorem sampleError_nonneg (hθ : 0 < θ) (p : Sample P) :
    0 ≤ sampleError P θ R p := by
  unfold sampleError
  split
  · exact mul_nonneg (mul_nonneg (by norm_num) (X.radiusError_bounds hθ _ _).1) (sq_nonneg _)
  · exact zero_le_one

theorem sampleError_le (_hθ : 0 < θ) (p : Sample P) :
    sampleError P θ R p ≤ 1 := by
  unfold sampleError
  split
  · rename_i h
    have h' := h.2
    linarith only [h']
  · exact le_rfl

theorem Atlas.obs_bound (A : Atlas X θ) (P : Presentation X) (p : Sample P)
    (hr : 1 ≤ R) {v : L} (hv : ‖v.val‖ ≤ R) :
    ‖A.obs P p v‖ ≤ sampleError P θ R p := by
  unfold sampleError obs
  split
  · rename_i h
    refine (A.reliable_delta hr h p.2 hv).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num) (X.radiusError_bounds A.pos _ _).1) (sq_nonneg _)
  · exact (A.delta_bound _ _ _).trans (by norm_num)

theorem failure_mean (P : Presentation X) (hd : X.HalfDensity)
    (hθ : 0 < θ) (hs : θ ≤ 1 / 1000000000) (hr : 1 ≤ R) :
    expectation P (fun p => if X.Reliable θ R (P.label (p.1,0)) then 0 else 1) ≤
      10 ^ 60 * R ^ 10 * (θ * P.strain θ + P.badMass θ) := by
  rw [expectation_site P (fun i => if X.Reliable θ R i then 0 else 1)]
  exact P.failure_cost hd hθ (hs.trans (by norm_num)) hr

private theorem reliable_square (P : Presentation X) (hd : X.HalfDensity)
    (hθ : 0 < θ) (hs : θ ≤ 1 / 1000000000) (hr : 1 ≤ R) :
    expectation P (fun p => if X.Visible θ (P.label (p.1,0)) then
      X.radiusError θ (40 * R) (P.label (p.1,0)) ^ 2 else 0) ≤
      10 ^ 18 * R ^ 4 * (P.strain θ + P.badMass θ) := by
  have hR := zero_lt_one.trans_le hr
  rw [expectation_site P (fun i => if X.Visible θ i then X.radiusError θ (40 * R) i ^ 2 else 0)]
  refine (P.radiusError_square hd hθ (hs.trans (by norm_num))
    (by positivity : 0 ≤ 40 * R)).trans ?_
  have hb := P.badMass_nonneg θ
  have hs' := P.strain_nonneg θ
  have hw : 3072 * θ ^ 2 ≤ 1 := by nlinarith only [pow_le_pow_left₀ hθ.le hs 2]
  have h1 := add_le_add_right (mul_le_of_le_one_left hb hw) (P.strain θ)
  have h2 : (2 * (40 * R) + 1) ^ 4 ≤ 81 ^ 4 * R ^ 4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hr]) 4
  calc
    _ ≤ 81 ^ 4 * R ^ 4 * (11 ^ 4 * (P.strain θ + P.badMass θ)) :=
      mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity) (by positivity)
    _ = (81 ^ 4 * 11 ^ 4) * R ^ 4 * (P.strain θ + P.badMass θ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)

theorem sampleError_square (P : Presentation X) (hd : X.HalfDensity)
    (hθ : 0 < θ) (hs : θ ≤ 1 / 1000000000) (hr : 1 ≤ R) :
    expectation P (fun p => sampleError P θ R p ^ 2) ≤
      10 ^ 61 * R ^ 10 * (P.strain θ + P.badMass θ) := by
  have hR := zero_lt_one.trans_le hr
  have hb := P.badMass_nonneg θ
  have hs' := P.strain_nonneg θ
  let f (p : Sample P) : ℝ := if X.Reliable θ R (P.label (p.1,0)) then 0 else 1
  let w (p : Sample P) : ℝ := if X.Visible θ (P.label (p.1,0)) then
    X.radiusError θ (40 * R) (P.label (p.1,0)) ^ 2 else 0
  have hm (p : Sample P) : sampleError P θ R p ^ 2 ≤ f p + (10 ^ 9 * R ^ 2) ^ 2 * w p := by
    unfold sampleError f w
    split
    · rename_i h
      have hv := h.1.visible (by positivity)
      rw [ite_eq_left hv]
      exact le_of_eq (by ring)
    · split <;> simp only [one_pow] <;> exact le_add_of_nonneg_right (by positivity)
  refine (expectation_mono hm).trans ?_
  rw [expectation_add, expectation_mul]
  have hf : expectation P f ≤ 10 ^ 60 * R ^ 10 * (P.strain θ + P.badMass θ) :=
    (failure_mean P hd hθ hs hr).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_of_le_one_left hs' (hs.trans (by norm_num))) _) (by positivity))
  have hw : expectation P w ≤ 10 ^ 18 * R ^ 4 * (P.strain θ + P.badMass θ) :=
    reliable_square P hd hθ hs hr
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by decide : 8 ≤ 10))
    (add_nonneg hs' hb)
  linarith only [hf, mul_le_mul_of_nonneg_left hw (sq_nonneg (10 ^ 9 * R ^ 2)), hp,
    mul_nonneg (show 0 ≤ R ^ 10 by positivity) (add_nonneg hs' hb)]

theorem sampleError_cube (P : Presentation X) (hd : X.HalfDensity)
    (hθ : 0 < θ) (hs : θ ≤ 1 / 1000000000) (hr : 1 ≤ R) :
    expectation P (fun p => sampleError P θ R p ^ 3) ≤
      10 ^ 72 * R ^ 12 * (θ * P.strain θ + P.badMass θ) := by
  have hR := zero_lt_one.trans_le hr
  have hb := P.badMass_nonneg θ
  have hs' := P.strain_nonneg θ
  let f (p : Sample P) : ℝ := if X.Reliable θ R (P.label (p.1,0)) then 0 else 1
  have hm (p : Sample P) : sampleError P θ R p ^ 3 ≤
      f p + (10 ^ 10 * θ * R ^ 2) * sampleError P θ R p ^ 2 := by
    by_cases h : X.Reliable θ R (P.label (p.1,0))
    · have he : sampleError P θ R p ≤ 10 ^ 10 * θ * R ^ 2 := by
        rw [sampleError, ite_eq_left h]
        exact mul_le_mul_of_nonneg_right
          (by linarith only [hθ, (X.radiusError_bounds hθ (40 * R) (P.label (p.1,0))).2])
          (sq_nonneg R)
      rw [show f p = 0 from ite_eq_left h, zero_add, pow_succ' _ 2]
      exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
    · simp only [f, sampleError, ite_eq_right h, one_pow]
      exact le_add_of_nonneg_right (by positivity)
  refine (expectation_mono hm).trans ?_
  rw [expectation_add, expectation_mul]
  have hf : expectation P f ≤ 10 ^ 60 * R ^ 10 * (θ * P.strain θ + P.badMass θ) :=
    failure_mean P hd hθ hs hr
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by decide : 10 ≤ 12))
    (add_nonneg (mul_nonneg hθ.le hs') hb)
  have hw := mul_le_mul_of_nonneg_left (sampleError_square P hd hθ hs hr)
    (show 0 ≤ 10 ^ 10 * θ * R ^ 2 by positivity)
  have hm' := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hb (hs.trans (by norm_num)))
    (show 0 ≤ R ^ 12 by positivity)
  linarith only [hf, hp, hw, hm',
    mul_nonneg (show 0 ≤ R ^ 12 by positivity) (add_nonneg (mul_nonneg hθ.le hs') hb)]

end FourierGaps
