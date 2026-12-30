-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Layers.Prior.Boxes

@[expose] public section

noncomputable section

namespace MarkedGaps.Boxes

/-!
# Upper bounds for arctangents

Version 1.00. Apply the rounded half-angle formula twice, then use the
eleven-term alternating sum. The main estimate is `angle_upper`.
-/

theorem M_pos : 0 < (M : ℝ) := by norm_num [M]

theorem pi_lower : (Pi : ℝ) < Real.pi * M := by
  norm_num [Pi, M]
  linarith [Real.pi_gt_d20]

theorem rt_bounds (n : ℕ) : rt n * rt n ≤ n ∧ n < (rt n + 1) * (rt n + 1) :=
  Nat.eq_sqrt.mp (rt_eq n)

theorem ceilDiv_le {a d k : ℕ} (hd : 0 < d) : ceilDiv a d ≤ k ↔ a ≤ k * d := by
  rw [ceilDiv, Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul hd, Nat.add_one_mul]
  omega

theorem le_ceilDiv_mul (a : ℕ) {d : ℕ} (hd : 0 < d) : a ≤ ceilDiv a d * d :=
  (ceilDiv_le hd).mp le_rfl

theorem halfTan_le (n d : ℕ) : halfTan n d ≤ M := by
  have h : n ≤ rt (n * n + d * d) := by
    rw [rt_eq, Nat.le_sqrt]
    exact Nat.le_add_right _ _
  unfold halfTan
  by_cases hd : 0 < d + rt (n * n + d * d)
  · exact (ceilDiv_le hd).mpr (Nat.mul_le_mul_left _ (by omega))
  · have e : d + rt (n * n + d * d) = 0 := by omega
    simp [e, ceilDiv]

/-- The angle guard follows already from 1.41² < 2, including the
downward rounding of the second square root. -/
theorem quarter_le (n d : ℕ) : quarter n d ≤ 415000000 := by
  unfold quarter
  have ht := halfTan_le n d
  generalize halfTan n d = t at ht ⊢
  have hr : 141 * t / 100 ≤ rt (t * t + M * M) := by
    rw [rt_eq, Nat.le_sqrt]
    have h : 141 * t / 100 * 100 ≤ 141 * t := Nat.div_mul_le_self _ _
    have hh := Nat.mul_le_mul h h
    have hm := Nat.mul_le_mul ht ht
    nlinarith
  unfold halfTan
  apply (ceilDiv_le (Nat.add_pos_left (show 0 < M by decide) _)).mpr
  generalize rt (t * t + M * M) = r at hr ⊢
  unfold M at *
  omega

theorem rt_le (n : ℕ) : (rt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact_mod_cast (rt_bounds n).1

theorem div_le_ceilDiv (a d : ℕ) : (a : ℝ) / d ≤ (ceilDiv a d : ℝ) := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp
  rw [div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
  exact_mod_cast le_ceilDiv_mul a hd

private theorem arctan_half (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) :
    Real.arctan (u / v) = 2 * Real.arctan (u / (v + Real.sqrt (u*u + v*v))) := by
  let w := Real.sqrt (u*u + v*v)
  have hw : w ^ 2 = u*u + v*v := Real.sq_sqrt (by positivity)
  have huw : u ≤ w := Real.le_sqrt_of_sq_le (by nlinarith)
  have hvw : 0 < v + w := by linarith
  have h₀ : 0 ≤ u / (v + w) := div_nonneg hu hvw.le
  have h₁ : u / (v + w) < 1 := (div_lt_one hvw).mpr (by linarith)
  have he : 1 - (u / (v + w)) ^ 2 = 2 * v / (v + w) := by
    field_simp
    nlinarith
  rw [Real.two_mul_arctan (by linarith : -1 < u / (v + w)) h₁, he]
  congr 1
  field_simp

theorem halfTan_upper (n d : ℕ) (hd : 0 < d) :
    Real.arctan ((n : ℝ) / d) ≤ 2 * Real.arctan ((halfTan n d : ℝ) / M) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hr := rt_le (n*n + d*d)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hr
  have hc := div_le_ceilDiv (M*n) (d + rt (n*n + d*d))
  rw [Nat.cast_mul, Nat.cast_add] at hc
  rw [arctan_half _ _ (Nat.cast_nonneg _) hd']
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.arctan_mono
  refine le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n)
    (by positivity) (add_le_add_right hr (d : ℝ))) ?_
  rw [le_div_iff₀ M_pos, div_mul_eq_mul_div, mul_comm]
  exact hc

theorem quarter_upper (n d : ℕ) (hd : 0 < d) :
    Real.arctan ((n : ℝ) / d) ≤ 4 * Real.arctan ((quarter n d : ℝ) / M) := by
  unfold quarter
  linarith only [halfTan_upper n d hd, halfTan_upper (halfTan n d) M (by decide)]

open Finset

/-- The unsigned terms of the arctangent series on nonnegative arguments. -/
def term (x : ℝ) (j : ℕ) : ℝ := x ^ (2 * j + 1) / ↑(2 * j + 1 : ℕ)

theorem arctan_le_partial {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (k : ℕ) :
    Real.arctan x ≤ ∑ j ∈ range (2 * k + 1), (-1) ^ j * term x j := by
  have ha : Antitone (term x) := by
    intro i j hij
    unfold term
    exact div_le_div₀ (pow_nonneg hx _)
      (pow_le_pow_of_le_one hx hx'.le (by omega)) (by positivity)
      (Nat.cast_le.mpr (by omega))
  have h := (Real.hasSum_arctan (x := x)
    (by rwa [Real.norm_eq_abs, abs_of_nonneg hx])).tendsto_sum_nat
  simp only [mul_div_assoc] at h
  exact ha.tendsto_le_alternating_series h k

private theorem power_step (q j : ℕ) :
    ((q : ℝ) / M) ^ (2 * (j + 1) + 1) * M =
      ((q : ℝ) / M) ^ (2 * j + 1) * M * q * q / S := by
  rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, S, Nat.cast_mul]
  ring

/-- Bracketing the scaled odd power for every iteration. -/
theorem power_bounds (q j : ℕ) :
    ((series q j).p : ℝ) ≤ ((q : ℝ) / M) ^ (2 * j + 1) * M ∧
    ((q : ℝ) / M) ^ (2 * j + 1) * M ≤ ((series q j).P : ℝ) := by
  induction j with
  | zero => simp [series, M_pos.ne']
  | succ j ih =>
    rw [power_step, series]
    constructor
    · refine le_trans (Nat.cast_div_le (m := (series q j).p * q * q) (n := S)) ?_
      rw [Nat.cast_mul, Nat.cast_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ih.1 (Nat.cast_nonneg q)) (Nat.cast_nonneg q)) (Nat.cast_nonneg S)
    · refine le_trans ?_ (div_le_ceilDiv ((series q j).P * q * q) S)
      rw [Nat.cast_mul, Nat.cast_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ih.2 (Nat.cast_nonneg q)) (Nat.cast_nonneg q)) (Nat.cast_nonneg S)

/-- At odd indices the subtrahend is rounded down twice. At even indices
the addend is rounded up twice. Natural subtraction can only increase the
result relative to subtraction in the reals. -/
private theorem step_bound (B p P j : ℕ) (x : ℝ)
    (hp : (p : ℝ) ≤ x ^ (2 * j + 1) * M)
    (hP : x ^ (2 * j + 1) * M ≤ (P : ℝ)) :
    (B : ℝ) + (-1) ^ j * term x j * M ≤
      ((bif (j % 2).beq 1 then B - p / (2 * j + 1)
        else B + ceilDiv P (2 * j + 1) : ℕ) : ℝ) := by
  let d := 2 * j + 1
  rw [term, mul_assoc, div_mul_eq_mul_div]
  cases h : (j % 2).beq 1 with
  | false =>
    have he : Even j := by
      have he' : ¬ j % 2 = 1 := by
        rw [← Nat.beq_eq, h]
        decide
      exact Nat.even_iff.mpr (by omega)
    rw [he.neg_one_pow, one_mul]
    change _ ≤ ((B + ceilDiv P d : ℕ) : ℝ)
    conv_rhs => rw [Nat.cast_add]
    exact add_le_add le_rfl ((div_le_div_of_nonneg_right hP (Nat.cast_nonneg d)).trans
      (div_le_ceilDiv _ d))
  | true =>
    have ho := Nat.odd_iff.mpr (Nat.eq_of_beq_eq_true h)
    rw [ho.neg_one_pow, neg_one_mul, ← sub_eq_add_neg]
    refine le_trans (sub_le_sub_left (le_trans (Nat.cast_div_le (m := p) (n := d))
      (div_le_div_of_nonneg_right hp (Nat.cast_nonneg d))) (B : ℝ)) ?_
    rw [sub_le_iff_le_add]
    exact_mod_cast (show B ≤ B - p / d + p / d by omega)

theorem series_upper (q j : ℕ) :
    (∑ i ∈ range (j + 1), (-1) ^ i * term ((q : ℝ) / M) i) * M ≤
      ((series q j).B : ℝ) := by
  induction j with
  | zero => simp [term, series, M_pos.ne']
  | succ j ih =>
    obtain ⟨hp,hP⟩ := power_bounds q (j + 1)
    rw [sum_range_succ, add_mul]
    simp only [series, Taylor.step] at hp hP ⊢
    exact le_trans (add_le_add ih le_rfl) (step_bound (series q j).B _ _ (j + 1) _ hp hP)

/-- Certified upper angle for every numerator and positive denominator. -/
theorem angle_upper (n d : ℕ) (hd : 0 < d) :
    Real.arctan ((n : ℝ) / d) * M ≤ (angle n d : ℝ) := by
  have hq : ((quarter n d : ℝ) / M) < 1 := by
    rw [div_lt_one M_pos]
    exact_mod_cast (quarter_le n d).trans_lt (show 415000000 < M by decide)
  have ht := arctan_le_partial (div_nonneg (Nat.cast_nonneg _) M_pos.le) hq 5
  have hs := (mul_le_mul_of_nonneg_right ht M_pos.le).trans (series_upper (quarter n d) 10)
  rw [angle, Nat.cast_mul, Nat.cast_ofNat]
  refine le_trans (mul_le_mul_of_nonneg_right (quarter_upper n d hd) M_pos.le) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

theorem angle_pos {n d : ℕ} (hn : 0 < n) (hd : 0 < d) : 0 < angle n d := by
  have h := (mul_pos (Real.arctan_pos.mpr (show 0 < (n : ℝ) / d by positivity))
    M_pos).trans_le (angle_upper n d hd)
  exact_mod_cast h

end MarkedGaps.Boxes
