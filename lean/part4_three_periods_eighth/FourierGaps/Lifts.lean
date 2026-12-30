-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section

namespace FourierGaps

set_option autoImplicit false

/-! Section 6.4. Two inequalities for lifts. -/

private theorem lift_square_range (u : ℝ) (hu : u ∈ Set.Icc (1 : ℝ) 2) :
    u ^ 2 ∈ Set.Icc (1 : ℝ) 4 := by
  have hu0 : 0 ≤ u := le_trans zero_le_one hu.1
  constructor
  · simpa only [one_pow] using
      (sq_le_sq₀ (show (0 : ℝ) ≤ 1 by norm_num) hu0).mpr hu.1
  · have h := (sq_le_sq₀ hu0 (show (0 : ℝ) ≤ 2 by norm_num)).mpr hu.2
    norm_num at h
    exact h

/-
Writing t = u², the difference t(1-t/16)³ - (15/16)³
factors as t-1 times a polynomial with positive coefficients in 4-t.
-/
private theorem lift_radius_square (u R : ℝ)
    (hu : u ∈ Set.Icc (1 : ℝ) 2)
    (hR2 : R ^ 2 = 1 - u ^ 2 / 16) :
    (15 / 16 : ℝ) ^ 3 ≤ (u * R ^ 3) ^ 2 := by
  have ht := lift_square_range u hu
  have h1 : 0 ≤ u ^ 2 - 1 := sub_nonneg.mpr ht.1
  have h4 : 0 ≤ 4 - u ^ 2 := sub_nonneg.mpr ht.2
  have heq : (u * R ^ 3) ^ 2 = u ^ 2 * (1 - u ^ 2 / 16) ^ 3 := by
    rw [← hR2]
    ring
  rw [heq]
  apply sub_nonneg.mp
  calc
    0 ≤ (u ^ 2 - 1) *
        (1179 + 393 * (4 - u ^ 2) + 35 * (4 - u ^ 2) ^ 2 +
          (4 - u ^ 2) ^ 3) / 4096 := by positivity
    _ = u ^ 2 * (1 - u ^ 2 / 16) ^ 3 - (15 / 16 : ℝ) ^ 3 := by ring

/-- The preliminary radius estimate of Section 6.4. -/
theorem lift_radius_bound (u R : ℝ)
    (hu : u ∈ Set.Icc (1 : ℝ) 2)
    (hR : 0 < R)
    (hR2 : R ^ 2 = 1 - u ^ 2 / 16) :
    (15 / 16 : ℝ) ^ (3 / 2 : ℝ) ≤ u * R ^ 3 ∧
      4 / (3 * Real.sqrt 3) < (15 / 16 : ℝ) ^ (3 / 2 : ℝ) := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
  have hp : 0 ≤ (15 / 16 : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_nonneg (by norm_num) _
  have hp2 :
      ((15 / 16 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (15 / 16 : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((15 / 16 : ℝ) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 15 / 16),
      show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  constructor
  · apply (sq_le_sq₀ hp (by positivity : 0 ≤ u * R ^ 3)).mp
    rw [hp2]
    exact lift_radius_square u R hu hR2
  · apply (sq_lt_sq₀
      (by positivity : 0 ≤ 4 / (3 * Real.sqrt 3)) hp).mp
    rw [hp2, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num

/-
Both endpoint arguments use a reciprocal plus a polynomial
of degree at most two with nonnegative quadratic coefficient.
-/
private def liftValue (d k m q x : ℝ) : ℝ :=
  1 / (d * x) + (k + x * m + q * x ^ 2) / 4

/-
The chord identity proves the required convexity directly.
The case x = a also covers the degenerate interval a = b.
-/
private theorem lift_endpoint_bound (d k m q a x b t : ℝ)
    (hd : 0 < d) (hq : 0 ≤ q)
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b)
    (hleft : liftValue d k m q a < t)
    (hright : liftValue d k m q b < t) :
    liftValue d k m q x < t := by
  rcases eq_or_lt_of_le hax with heq | hlt
  · rw [← heq]
    exact hleft
  have hx : 0 < x := lt_trans ha hlt
  have hb : 0 < b := lt_of_lt_of_le hx hxb
  have hxa : 0 < x - a := sub_pos.mpr hlt
  have hbx : 0 ≤ b - x := sub_nonneg.mpr hxb
  have hba : 0 < b - a := sub_pos.mpr (lt_of_lt_of_le hlt hxb)
  have hchord :
      (b - a) * (t - liftValue d k m q x) =
        (b - x) * (t - liftValue d k m q a) +
        (x - a) * (t - liftValue d k m q b) +
        (b - a) * (x - a) * (b - x) *
          (1 / (d * a * x * b) + q / 4) := by
    unfold liftValue
    field_simp
    ring
  have hpos : 0 < (b - a) * (t - liftValue d k m q x) := by
    rw [hchord]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos
        (mul_nonneg hbx (sub_nonneg.mpr hleft.le))
        (mul_pos hxa (sub_pos.mpr hright)))
      (by positivity)
  apply lt_of_not_ge
  intro hge
  exact (not_le_of_gt hpos)
    (mul_nonpos_of_nonneg_of_nonpos hba.le (sub_nonpos.mpr hge))

/-
These are the two lower-endpoint checks with t = u².
The factorizations include the strictly positive endpoint margins.
-/
private theorem lift_lower_endpoint_checks (t : ℝ)
    (ht : t ∈ Set.Icc (1 : ℝ) 4) :
    2 / 3 + 3 / (16 * t) < 1 - t / 16 ∧
      1 < 2 * t * (1 - t / 16) * (3 * (1 - t / 16) - 2) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  have h1 : 0 ≤ t - 1 := sub_nonneg.mpr ht.1
  have h4 : 0 ≤ 4 - t := sub_nonneg.mpr ht.2
  constructor
  · apply sub_pos.mp
    calc
      0 < (3 + t + 3 * (t - 1) * (4 - t)) / (48 * t) := by
        positivity
      _ = 1 - t / 16 - (2 / 3 + 3 / (16 * t)) := by
        field_simp
        ring
  · apply sub_pos.mp
    calc
      0 < (64 + (4 - t) +
          (t - 1) * (4 - t) * (37 + 3 * (4 - t))) / 128 := by
        positivity
      _ = 2 * t * (1 - t / 16) * (3 * (1 - t / 16) - 2) - 1 := by
        ring

/-- The first lift inequality, including both endpoints of the interval for b. -/
theorem first_lift_bound (u R b : ℝ)
    (hu : u ∈ Set.Icc (1 : ℝ) 2)
    (hR : 0 < R)
    (hR2 : R ^ 2 = 1 - u ^ 2 / 16)
    (hlo : Real.sqrt 3 / (2 * u) ≤ b)
    (hhi : b ≤ R) :
    1 / (Real.sqrt 3 * u * b) + b ^ 2 / 4 < R ^ 2 := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
  have hs : 0 < Real.sqrt 3 := by positivity
  have hends := lift_endpoint_bound
    (Real.sqrt 3 * u) 0 0 1 (Real.sqrt 3 / (2 * u)) b R (R ^ 2)
    (by positivity) (by norm_num) (by positivity) hlo hhi
  simp only [liftValue, mul_zero, zero_add, one_mul] at hends
  apply hends
  · -- The lower endpoint b = √3/(2u).
    calc
      1 / (Real.sqrt 3 * u * (Real.sqrt 3 / (2 * u))) +
          (Real.sqrt 3 / (2 * u)) ^ 2 / 4 =
          2 / (Real.sqrt 3) ^ 2 + (Real.sqrt 3) ^ 2 / (16 * u ^ 2) := by
        field_simp
        ring
      _ = 2 / 3 + 3 / (16 * u ^ 2) := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      _ < 1 - u ^ 2 / 16 :=
        (lift_lower_endpoint_checks (u ^ 2) (lift_square_range u hu)).1
      _ = R ^ 2 := hR2.symm
  · -- The upper endpoint b = R.
    obtain ⟨hbound, hstrict⟩ := lift_radius_bound u R hu hR hR2
    have h4 : 4 < u * R ^ 3 * (3 * Real.sqrt 3) :=
      (div_lt_iff₀ (by positivity : 0 < 3 * Real.sqrt 3)).mp
        (lt_of_lt_of_le hstrict hbound)
    apply sub_pos.mp
    calc
      0 < (u * R ^ 3 * (3 * Real.sqrt 3) - 4) /
          (4 * Real.sqrt 3 * u * R) :=
        div_pos (sub_pos.mpr h4) (by positivity)
      _ = R ^ 2 - (1 / (Real.sqrt 3 * u * R) + R ^ 2 / 4) := by
        field_simp
        ring

/-- The two strict polynomial inequalities for the second lift endpoints. -/
theorem second_lift_endpoint_factors (u R : ℝ)
    (hu : u ∈ Set.Icc (1 : ℝ) 2)
    (hR2 : R ^ 2 = 1 - u ^ 2 / 16) :
    1 < 2 * u ^ 2 * R ^ 2 * (3 * R ^ 2 - 2) ∧
      1 < 2 * u ^ 2 * R ^ 6 := by
  constructor
  · rw [hR2]
    exact (lift_lower_endpoint_checks (u ^ 2) (lift_square_range u hu)).2
  · calc
      (1 : ℝ) < 2 * (15 / 16 : ℝ) ^ 3 := by norm_num
      _ ≤ 2 * (u * R ^ 3) ^ 2 :=
        mul_le_mul_of_nonneg_left (lift_radius_square u R hu hR2)
          (by norm_num)
      _ = 2 * u ^ 2 * R ^ 6 := by ring

/-- The second lift estimate on the entire closed interval for x = V². -/
theorem second_lift_interval_bound (u R x : ℝ)
    (hu : u ∈ Set.Icc (1 : ℝ) 2)
    (hR : 0 < R)
    (hR2 : R ^ 2 = 1 - u ^ 2 / 16)
    (hlo : 1 / (2 * u ^ 2) ≤ x)
    (hhi : x ≤ R ^ 4) :
    1 / (4 * u ^ 2 * x) + (R ^ 2 + x / R ^ 2) / 4 < R ^ 2 := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
  obtain ⟨hleft, hright⟩ := second_lift_endpoint_factors u R hu hR2
  have hends := lift_endpoint_bound
    (4 * u ^ 2) (R ^ 2) (R ^ 2)⁻¹ 0
    (1 / (2 * u ^ 2)) x (R ^ 4) (R ^ 2)
    (by positivity) (by norm_num) (by positivity) hlo hhi
  simp only [liftValue, zero_mul, add_zero, ← div_eq_mul_inv] at hends
  apply hends
  · -- The lower endpoint x = 1/(2u²).
    apply sub_pos.mp
    calc
      0 < (2 * u ^ 2 * R ^ 2 * (3 * R ^ 2 - 2) - 1) /
          (8 * u ^ 2 * R ^ 2) :=
        div_pos (sub_pos.mpr hleft) (by positivity)
      _ = R ^ 2 -
          (1 / (4 * u ^ 2 * (1 / (2 * u ^ 2))) +
            (R ^ 2 + (1 / (2 * u ^ 2)) / R ^ 2) / 4) := by
        field_simp
        ring
  · -- The upper endpoint x = R⁴.
    apply sub_pos.mp
    calc
      0 < (2 * u ^ 2 * R ^ 6 - 1) / (4 * u ^ 2 * R ^ 4) :=
        div_pos (sub_pos.mpr hright) (by positivity)
      _ = R ^ 2 -
          (1 / (4 * u ^ 2 * R ^ 4) +
            (R ^ 2 + R ^ 4 / R ^ 2) / 4) := by
        field_simp
        ring

/-- Both comparisons in the second displayed lift inequality. -/
theorem second_lift_chain (u R b c V : ℝ)
    (hu : u ∈ Set.Icc (1 : ℝ) 2)
    (hR : 0 < R)
    (hR2 : R ^ 2 = 1 - u ^ 2 / 16)
    (hb : 0 < b) (hbR : b ≤ R)
    (hc : 0 < c) (hcR : c ≤ R)
    (hV : V = b * c)
    (hmin : 1 / (Real.sqrt 2 * u) ≤ V) :
    1 / (4 * u ^ 2 * V ^ 2) + (b ^ 2 + c ^ 2) / 4 ≤
        1 / (4 * u ^ 2 * V ^ 2) + (R ^ 2 + V ^ 2 / R ^ 2) / 4 ∧
      1 / (4 * u ^ 2 * V ^ 2) + (R ^ 2 + V ^ 2 / R ^ 2) / 4 <
        R ^ 2 := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
  have hV0 : 0 < V := by
    rw [hV]
    exact mul_pos hb hc
  constructor
  · have hb2 : b ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hb.le hR.le).mpr hbR
    have hc2 : c ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hc.le hR.le).mpr hcR
    refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by norm_num))
    apply sub_nonneg.mp
    calc
      0 ≤ (R ^ 2 - b ^ 2) * (R ^ 2 - c ^ 2) / R ^ 2 :=
        div_nonneg
          (mul_nonneg (sub_nonneg.mpr hb2) (sub_nonneg.mpr hc2))
          (sq_nonneg R)
      _ = R ^ 2 + V ^ 2 / R ^ 2 - (b ^ 2 + c ^ 2) := by
        rw [hV]
        field_simp
        ring
  · have hlo : 1 / (2 * u ^ 2) ≤ V ^ 2 := by
      calc
        1 / (2 * u ^ 2) = (1 / (Real.sqrt 2 * u)) ^ 2 := by
          rw [div_pow, one_pow, mul_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ V ^ 2 :=
          (sq_le_sq₀ (by positivity : 0 ≤ 1 / (Real.sqrt 2 * u))
            hV0.le).mpr hmin
    have hVR : V ≤ R ^ 2 := by
      rw [hV, sq]
      exact mul_le_mul hbR hcR hc.le hR.le
    have hhi : V ^ 2 ≤ R ^ 4 := by
      calc
        V ^ 2 ≤ (R ^ 2) ^ 2 := (sq_le_sq₀ hV0.le (sq_nonneg R)).mpr hVR
        _ = R ^ 4 := by ring
    exact second_lift_interval_bound u R (V ^ 2) hu hR hR2 hlo hhi

/-- The strict second lift bound under the printed product hypothesis. -/
theorem second_lift_bound (u R b c V : ℝ)
    (hu : u ∈ Set.Icc (1 : ℝ) 2)
    (hR : 0 < R)
    (hR2 : R ^ 2 = 1 - u ^ 2 / 16)
    (hb : 0 < b) (hbR : b ≤ R)
    (hc : 0 < c) (hcR : c ≤ R)
    (hV : V = b * c)
    (hmin : 1 / (Real.sqrt 2 * u) ≤ V) :
    1 / (4 * u ^ 2 * V ^ 2) + (b ^ 2 + c ^ 2) / 4 < R ^ 2 := by
  obtain ⟨h₁, h₂⟩ :=
    second_lift_chain u R b c V hu hR hR2 hb hbR hc hcR hV hmin
  exact lt_of_le_of_lt h₁ h₂

end FourierGaps

end
