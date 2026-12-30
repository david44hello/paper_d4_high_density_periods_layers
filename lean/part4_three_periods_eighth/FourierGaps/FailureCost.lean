-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Reliable

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

private theorem failure_cost_pointwise (X : Config) (θ R : ℝ)
    (hθ : 0 < θ) (hr : 1 ≤ R) (i : X.Site) :
    (if X.Reliable θ R i then (0 : ℝ) else 1) ≤
      (if X.Clear θ (40 * R + 7) i then (0 : ℝ) else 1) +
        (10 ^ 12 * R ^ 2) ^ 3 * (8 * θ) *
          (if X.Visible θ i then X.radiusError θ (40 * R) i ^ 2 else 0) := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  by_cases hc : X.Clear θ (40 * R + 7) i
  · have hv : X.Visible θ i := hc.visible (by positivity)
    rw [ite_eq_left hc, ite_eq_left hv, zero_add]
    by_cases hi : X.Reliable θ R i
    · rw [ite_eq_left hi]
      positivity
    · rw [ite_eq_right hi]
      have hf : 1 ≤ 10 ^ 12 * X.radiusError θ (40 * R) i * R ^ 2 := by
        exact (lt_of_not_ge (fun h => hi ⟨hc, h⟩)).le
      have he : X.radiusError θ (40 * R) i ≤ 8 * θ :=
        (X.radiusError_bounds hθ (40 * R) i).2
      calc
        (1 : ℝ) ≤ (10 ^ 12 * X.radiusError θ (40 * R) i * R ^ 2) ^ 3 := by
          simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hf 3
        _ = (10 ^ 12 * R ^ 2) ^ 3 * X.radiusError θ (40 * R) i *
              X.radiusError θ (40 * R) i ^ 2 := by ring
        _ ≤ _ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left he (by positivity)) (sq_nonneg _)
  · have hi : ¬ X.Reliable θ R i := fun h => hc h.1
    rw [ite_eq_right hi, ite_eq_right hc]
    apply le_add_of_nonneg_right
    split <;> positivity

private theorem failure_cost_estimate (θ R s b : ℝ)
    (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000) (hr : 1 ≤ R)
    (hs0 : 0 ≤ s) (hb : 0 ≤ b) :
    2 * (1 + (2 * (40 * R + 7) + 1) ^ 4) * b +
      (10 ^ 12 * R ^ 2) ^ 3 * (8 * θ) *
        ((2 * (40 * R) + 1) ^ 4 * (11 ^ 4 * (s + 3072 * θ ^ 2 * b))) ≤
      10 ^ 60 * R ^ 10 * (θ * s + b) := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hθ1 : θ ≤ 1 := hs.trans (by norm_num)
  have hθ3 : θ ^ 3 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hθ.le hθ1 3
  have hmix : θ * (s + 3072 * θ ^ 2 * b) ≤ 3072 * (θ * s + b) := by
    have ht : θ ^ 3 * b ≤ b := mul_le_of_le_one_left hb hθ3
    have hn : 0 ≤ θ * s := mul_nonneg hθ.le hs0
    linarith only [ht, hn]
  have h81 : (2 * (40 * R) + 1) ^ 4 ≤ 81 ^ 4 * R ^ 4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hr]) 4
  have h95 : (2 * (40 * R + 7) + 1) ^ 4 ≤ 95 ^ 4 * R ^ 4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hr]) 4
  have h1 : 1 ≤ 95 ^ 4 * R ^ 4 := by
    rw [← mul_pow]
    have h : 1 ≤ 95 * R := by linarith only [hr]
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h 4
  have hclear :
      2 * (1 + (2 * (40 * R + 7) + 1) ^ 4) ≤ 4 * 95 ^ 4 * R ^ 4 := by
    calc
      _ ≤ 2 * (95 ^ 4 * R ^ 4 + 95 ^ 4 * R ^ 4) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h95) (by norm_num)
      _ = _ := by ring
  have hpow : R ^ 4 ≤ R ^ 10 := pow_le_pow_right₀ hr (by norm_num)
  have hu :
      2 * (1 + (2 * (40 * R + 7) + 1) ^ 4) * b ≤
        4 * 95 ^ 4 * R ^ 10 * (θ * s + b) := by
    exact mul_le_mul
      (hclear.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
      (le_add_of_nonneg_left (mul_nonneg hθ.le hs0)) hb (by positivity)
  have he :
      (10 ^ 12 * R ^ 2) ^ 3 * (8 * θ) *
        ((2 * (40 * R) + 1) ^ 4 * (11 ^ 4 * (s + 3072 * θ ^ 2 * b))) ≤
        (8 * 81 ^ 4 * 11 ^ 4 * 3072 * 10 ^ 36) * R ^ 10 * (θ * s + b) := by
    calc
      _ ≤ (10 ^ 12 * R ^ 2) ^ 3 * (8 * θ) *
            ((81 ^ 4 * R ^ 4) * (11 ^ 4 * (s + 3072 * θ ^ 2 * b))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h81 (by positivity)) (by positivity)
      _ = (8 * 81 ^ 4 * 11 ^ 4 * 10 ^ 36 * R ^ 10) *
            (θ * (s + 3072 * θ ^ 2 * b)) := by ring
      _ ≤ (8 * 81 ^ 4 * 11 ^ 4 * 10 ^ 36 * R ^ 10) *
            (3072 * (θ * s + b)) :=
        mul_le_mul_of_nonneg_left hmix (by positivity)
      _ = _ := by ring
  refine (add_le_add hu he).trans ?_
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)

theorem Presentation.failure_cost {X : Config} (P : Presentation X) (hd : X.HalfDensity)
    {θ R : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000) (hr : 1 ≤ R) :
    P.siteMean (fun i => if X.Reliable θ R i then 0 else 1) ≤
      10 ^ 60 * R ^ 10 * (θ * P.strain θ + P.badMass θ) := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hmean :
      P.siteMean (fun i => if X.Reliable θ R i then 0 else 1) ≤
        P.siteMean (fun i => if X.Clear θ (40 * R + 7) i then 0 else 1) +
          (10 ^ 12 * R ^ 2) ^ 3 * (8 * θ) *
            P.siteMean (fun i => if X.Visible θ i then
              X.radiusError θ (40 * R) i ^ 2 else 0) := by
    unfold Presentation.siteMean
    rw [mul_left_comm ((10 ^ 12 * R ^ 2) ^ 3 * (8 * θ)), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ =>
      failure_cost_pointwise X θ R hθ hr (P.label (i, 0))
  have hu := P.unclear_bound hd hθ hs (by positivity : 0 ≤ 40 * R + 7)
  have he := P.radiusError_square hd hθ hs (by positivity : 0 ≤ 40 * R)
  refine hmean.trans (le_trans ?_
    (failure_cost_estimate θ R (P.strain θ) (P.badMass θ) hθ hs hr
      (P.strain_nonneg θ) (P.badMass_nonneg θ)))
  exact add_le_add hu (mul_le_mul_of_nonneg_left he (by positivity))

end FourierGaps
