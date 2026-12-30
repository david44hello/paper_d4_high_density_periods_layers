-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.SampleQuadratics
public import FourierGaps.SampleError

/-!
# Normalization by the total strain and bad mass
Version 1.00. Second moment estimates include a zero denominator. Multiplying
back by strain alone costs at most the bad mass times the moment bound.
-/
@[expose] public section
noncomputable section
namespace FourierGaps

open D4GaussianOptimality
open scoped InnerProductSpace Classical

variable {X : Config} {θ R : ℝ}

theorem scale_le {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (z : ℝ) :
    s * |(s + b)⁻¹ * z| ≤ |z| := by
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s+b)⁻¹), ← mul_assoc]
  exact mul_le_of_le_one_left (abs_nonneg z)
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (by positivity :
      0 ≤ (s + b)⁻¹)).trans mul_inv_le_one)

theorem scale_cost {s b K z : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (hz : |z| ≤ K * (s+b)) :
    |s * ((s+b)⁻¹ * z) - z| ≤ K * b := by
  rcases (add_nonneg hs hb).eq_or_lt with h|h
  · rw [← h, mul_zero] at hz
    have hb' : b = 0 := by linarith only [hs,hb,h]
    rw [abs_nonpos_iff.mp hz, hb']
    simp
  have he : s * ((s+b)⁻¹ * z) - z = -(b * ((s+b)⁻¹ * z)) := by
    field_simp
    ring
  rw [he, abs_neg, abs_mul, abs_of_nonneg hb, abs_mul, abs_of_pos (inv_pos.mpr h), mul_comm K b]
  apply mul_le_mul_of_nonneg_left _ hb
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ h).mpr hz

theorem sample_scale_cost (P : Presentation X) (hd : X.HalfDensity)
    (hθ : 0 < θ) (hs : θ ≤ 1 / 1000000000) (hr : 1 ≤ R)
    (f : Sample P → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (hf : ∀ p, |f p| ≤ K * sampleError P θ R p ^ 2) :
    |P.strain θ * ((P.strain θ + P.badMass θ)⁻¹ * expectation P f) - expectation P f| ≤
      K * (10 ^ 61 * R ^ 10) * P.badMass θ := by
  apply scale_cost (P.strain_nonneg θ) (P.badMass_nonneg θ)
  refine (expectation_abs_le hf).trans ?_
  rw [expectation_mul, mul_assoc K]
  exact mul_le_mul_of_nonneg_left (sampleError_square P hd hθ hs hr) hk

theorem Atlas.field_growth (A : Atlas X θ) (P : Presentation X) (hd : X.HalfDensity)
    {C : ℝ} (hc : 10 ^ 31 ≤ C) : FieldBound (A.field P) C 5 := by
  intro v i
  let R := 1 + ‖v.val‖
  have hr : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have hv : ‖v.val‖ ≤ R := le_add_of_nonneg_left zero_le_one
  have hR := zero_lt_one.trans_le hr
  have hs := P.strain_nonneg θ
  have hb := P.badMass_nonneg θ
  have hc' : 0 < C := lt_of_lt_of_le (by norm_num) hc
  have h (p : Sample P) : A.obs P p v i ^ 2 ≤ sampleError P θ R p ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le _ i).trans
      (A.obs_bound P p hr hv)) 2
  have hw := (expectation_mono h).trans (sampleError_square P hd A.pos A.small hr)
  have hq : ‖A.field P v i‖ ^ 2 ≤ 10 ^ 61 * R ^ 10 := by
    rw [A.field_sq_sample P v i]
    refine (mul_le_mul_of_nonneg_left hw (by positivity :
      0 ≤ (P.strain θ + P.badMass θ)⁻¹)).trans ?_
    rw [mul_left_comm, mul_comm (P.strain θ + P.badMass θ)⁻¹]
    exact mul_le_of_le_one_right (by positivity) mul_inv_le_one
  change ‖A.field P v i‖ ≤ C * R ^ 5
  have h' : 10 ^ 61 * R ^ 10 ≤ (C * R ^ 5) ^ 2 := by
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (10 : ℝ) ^ 61 ≤ (10 ^ 31) ^ 2).trans
      (pow_le_pow_left₀ (by positivity) hc 2)) (by positivity)
  exact le_of_sq_le_sq (hq.trans h') (by positivity)

end FourierGaps
