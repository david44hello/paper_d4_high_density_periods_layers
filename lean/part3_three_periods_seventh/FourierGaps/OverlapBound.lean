-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Plane

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

/-! Section 7.3. The numerical overlap estimate for two reduced lifts. -/

/-
The difference between the two lift bounds factors as b - c times
a nonnegative expression whenever 0 < c ≤ b and 2u²b⁶ ≤ 1.
-/
private theorem overlap_cap_mono (u b c k : ℝ)
    (hu : 0 < u) (hc : 0 < c) (hcb : c ≤ b)
    (hs : 2 * u ^ 2 * b ^ 6 ≤ 1) (hk : 1 ≤ k) :
    k * cap u b + b ^ 2 / 4 ≤ k * cap u c + c ^ 2 / 4 := by
  have hb : 0 < b := lt_of_lt_of_le hc hcb
  have hr : 0 < Real.sqrt 3 := by positivity
  have hcub : Real.sqrt 3 * u * b ^ 3 ≤ 2 := by
    apply (sq_le_sq₀
      (by positivity : 0 ≤ Real.sqrt 3 * u * b ^ 3)
      (by norm_num : (0 : ℝ) ≤ 2)).mp
    calc
      (Real.sqrt 3 * u * b ^ 3) ^ 2 =
          (3 / 2) * (2 * u ^ 2 * b ^ 6) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring
      _ ≤ (3 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hs (by norm_num)
      _ ≤ (2 : ℝ) ^ 2 := by norm_num
  have hprod : Real.sqrt 3 * u * b * c * (b + c) ≤ 4 * k := by
    calc
      Real.sqrt 3 * u * b * c * (b + c) ≤
          Real.sqrt 3 * u * b * b * (b + b) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hcb (by positivity))
          (add_le_add le_rfl hcb) (by positivity) (by positivity)
      _ = 2 * (Real.sqrt 3 * u * b ^ 3) := by ring
      _ ≤ 4 * k := by linarith only [hcub, hk]
  apply sub_nonneg.mp
  calc
    0 ≤ (b - c) * (4 * k - Real.sqrt 3 * u * b * c * (b + c)) /
        (4 * Real.sqrt 3 * u * b * c) :=
      div_nonneg
        (mul_nonneg (sub_nonneg.mpr hcb) (sub_nonneg.mpr hprod))
        (by positivity)
    _ = k * cap u c + c ^ 2 / 4 - (k * cap u b + b ^ 2 / 4) := by
      unfold cap
      field_simp
      ring

/-- The chord bound for the reciprocal on the interval [1,4]. -/
private theorem overlap_reciprocal_chord (t : ℝ)
    (ht : 1 ≤ t) (ht' : t ≤ 4) :
    3 / (16 * t) ≤ 3 / 64 * (5 - t) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  apply (div_le_iff₀ (by positivity : 0 < 16 * t)).mpr
  apply sub_nonneg.mp
  calc
    0 ≤ 3 / 4 * (t - 1) * (4 - t) :=
      mul_nonneg
        (mul_nonneg (by norm_num) (sub_nonneg.mpr ht))
        (sub_nonneg.mpr ht')
    _ = 3 / 64 * (5 - t) * (16 * t) - 3 := by ring

private theorem overlap_sqrt_lower (z y : ℝ)
    (hy : 0 ≤ y) (h : y ^ 2 < 1 - z) :
    z < 1 ∧ y < Real.sqrt (1 - z) := by
  have hz : 0 < 1 - z := lt_of_le_of_lt (sq_nonneg y) h
  refine ⟨sub_pos.mp hz, ?_⟩
  apply (sq_lt_sq₀ hy (Real.sqrt_nonneg (1 - z))).mp
  rw [Real.sq_sqrt hz.le]
  exact h

/-- The two reduced lifts satisfy the overlap inequality of Section 7.3. -/
theorem overlap_bound {u b a d : ℝ}
    (hu : 1 ≤ u) (hu' : u ≤ 2) (hb : 0 < b) (hb' : 3/4 ≤ u^2 * b^2)
    (hs : 2 * u^2 * b^6 ≤ 1)
    (ha : a ≤ cap u b + b^2/4) (hd : d ≤ (109/100) * cap u b + b^2/4) :
    a < 1 ∧ d < 1 ∧ u/2 < Real.sqrt (1-a) + Real.sqrt (1-d) := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hr : 0 < Real.sqrt 3 := by positivity
  have hu1 : 1 ≤ u ^ 2 := by
    simpa only [one_pow] using
      (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hu0.le).mpr hu
  have hu4 : u ^ 2 ≤ 4 := by
    have h := (sq_le_sq₀ hu0.le (by norm_num : (0 : ℝ) ≤ 2)).mpr hu'
    norm_num at h
    exact h
  have hlo : Real.sqrt 3 / (2 * u) ≤ b := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * u)).mpr
    apply (sq_le_sq₀ hr.le (by positivity : 0 ≤ b * (2 * u))).mp
    calc
      (Real.sqrt 3) ^ 2 = (3 : ℝ) :=
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      _ = 4 * (3 / 4 : ℝ) := by norm_num
      _ ≤ 4 * (u ^ 2 * b ^ 2) :=
        mul_le_mul_of_nonneg_left hb' (by norm_num)
      _ = (b * (2 * u)) ^ 2 := by ring
  have hchord := overlap_reciprocal_chord (u ^ 2) hu1 hu4
  -- Evaluate both decreasing bounds at b₀ = √3/(2u).
  have hend (k : ℝ) (hk : 1 ≤ k) :
      k * cap u b + b ^ 2 / 4 ≤
        k * (2 / 3) + 3 / 64 * (5 - u ^ 2) := by
    calc
      k * cap u b + b ^ 2 / 4 ≤
          k * cap u (Real.sqrt 3 / (2 * u)) +
            (Real.sqrt 3 / (2 * u)) ^ 2 / 4 :=
        overlap_cap_mono u b (Real.sqrt 3 / (2 * u)) k
          hu0 (by positivity) hlo hs hk
      _ = k * (2 / (Real.sqrt 3) ^ 2) +
          (Real.sqrt 3) ^ 2 / (16 * u ^ 2) := by
        unfold cap
        field_simp
        ring
      _ = k * (2 / 3) + 3 / (16 * u ^ 2) := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      _ ≤ k * (2 / 3) + 3 / 64 * (5 - u ^ 2) :=
        add_le_add le_rfl hchord
  have ha' : a ≤ 2 / 3 + 3 / 64 * (5 - u ^ 2) := by
    refine le_trans ha ?_
    simpa only [one_mul] using hend 1 le_rfl
  have hd' : d ≤ (109 / 100) * (2 / 3) + 3 / 64 * (5 - u ^ 2) :=
    le_trans hd (hend (109 / 100) (by norm_num))
  -- Both squared lower bounds have their smallest margin at u² = 4.
  have hasq : (4 / 15 * u) ^ 2 < 1 - a := by
    rw [mul_pow]
    norm_num
    linarith only [ha', hu4]
  have hdsq : (7 / 30 * u) ^ 2 < 1 - d := by
    rw [mul_pow]
    norm_num
    linarith only [hd', hu4]
  obtain ⟨ha1, hsa⟩ :=
    overlap_sqrt_lower a (4 / 15 * u) (by positivity) hasq
  obtain ⟨hd1, hsd⟩ :=
    overlap_sqrt_lower d (7 / 30 * u) (by positivity) hdsq
  refine ⟨ha1, hd1, ?_⟩
  calc
    u / 2 = 4 / 15 * u + 7 / 30 * u := by ring
    _ < Real.sqrt (1 - a) + Real.sqrt (1 - d) := add_lt_add hsa hsd

end FourierGaps

end
