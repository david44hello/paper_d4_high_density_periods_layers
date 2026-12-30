-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Defs
public import FourierGaps.PlaneMinimum
public import FourierGaps.TwoLabels

/-!
# Section 3.1: Small shortest vector (`b ≤ 0.53`)

Proves `TriangleCriterion u (spectrum3 v b) ‖v₁‖` whenever `√6 ≤ u ≤ √8` and
the shortest nonzero reciprocal vector `v₁` has length `‖v₁‖ ≤ 0.53`:
- For `b ≤ 0.405`, `√(1 - b²) > √2 - 1/2 ≥ u/2 - 1/2`.
- For `0.405 ≤ b ≤ 0.53`, projecting off `v₁` and lifting a shortest nonzero
  projected vector with component in `[0, b/2]` along `v₁ / b` gives
  `max(|y|², |y - v₁|²) ≤ b² + 1 / (√3 u b) < 1 - (u/2 - √(1 - b²))²`,
  checked via four-corner convexity in `(u, b)` on `[√6, √8] × [0.405, 0.53]`.
-/
@[expose] public section
noncomputable section
namespace HeightTransforms.Section3

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Real
open scoped InnerProductSpace Matrix Classical

private lemma one_sub_sq_nonneg {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : 0 ≤ 1 - x ^ 2 := by
  have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [hfac]
  exact mul_nonneg (by linarith) (by linarith)

private lemma sq_le_sq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  have hfac : y ^ 2 - x ^ 2 = (y - x) * (y + x) := by ring
  have hnn : 0 ≤ (y - x) * (y + x) := mul_nonneg (by linarith) (by linarith)
  linarith

private lemma convex_comb_lt₂ {w₁ w₂ x₁ x₂ y₁ y₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : 0 < w₁ + w₂)
    (hx₁ : x₁ < y₁) (hx₂ : x₂ < y₂) :
    w₁ * x₁ + w₂ * x₂ < w₁ * y₁ + w₂ * y₂ := by
  rcases eq_or_lt_of_le hw₁ with h0 | hw₁'
  · rw [← h0] at hw ⊢
    have hw₂' : 0 < w₂ := by linarith
    have h2 : w₂ * x₂ < w₂ * y₂ := mul_lt_mul_of_pos_left hx₂ hw₂'
    linarith
  · have h1 : w₁ * x₁ < w₁ * y₁ := mul_lt_mul_of_pos_left hx₁ hw₁'
    have h2 : w₂ * x₂ ≤ w₂ * y₂ := mul_le_mul_of_nonneg_left hx₂.le hw₂
    linarith

private lemma inv_sq_secant_bound {u₁ u₂ u : ℝ}
    (hu₁ : 0 < u₁) (h1 : u₁ ≤ u) (h2 : u ≤ u₂) :
    1 / u ^ 2 ≤ (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 - (u₁ + u₂) * u) / (u₁ ^ 2 * u₂ ^ 2) := by
  have hu : 0 < u := lt_of_lt_of_le hu₁ h1
  have hu₂ : 0 < u₂ := lt_of_lt_of_le hu h2
  rw [div_le_div_iff₀ (pow_pos hu 2) (mul_pos (pow_pos hu₁ 2) (pow_pos hu₂ 2))]
  have hfac : (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 - (u₁ + u₂) * u) * u ^ 2 - 1 * (u₁ ^ 2 * u₂ ^ 2) =
      (u - u₁) * (u₂ - u) * ((u₁ + u₂) * u + u₁ * u₂) := by
    ring
  have hnn : 0 ≤ (u - u₁) * (u₂ - u) * ((u₁ + u₂) * u + u₁ * u₂) := by
    refine mul_nonneg (mul_nonneg (by linarith) (by linarith)) ?_
    positivity
  linarith

private lemma u_convex_bound {u₁ u₂ u b M : ℝ}
    (hu₁ : 0 < u₁) (hlt : u₁ < u₂) (h1 : u₁ ≤ u) (h2 : u ≤ u₂) (hb : 0 < b)
    (hL : u₁ / 4 + 1 / (Real.sqrt 3 * u₁ ^ 2 * b) < M)
    (hR : u₂ / 4 + 1 / (Real.sqrt 3 * u₂ ^ 2 * b) < M) :
    u / 4 + 1 / (Real.sqrt 3 * u ^ 2 * b) < M := by
  have hsec := inv_sq_secant_bound hu₁ h1 h2
  have hu : 0 < u := lt_of_lt_of_le hu₁ h1
  have hu₂ : 0 < u₂ := lt_of_lt_of_le hu₁ hlt.le
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hu₁_ne : u₁ ≠ 0 := ne_of_gt hu₁
  have hu₂_ne : u₂ ≠ 0 := ne_of_gt hu₂
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3
  have h_rew : 1 / (Real.sqrt 3 * u ^ 2 * b) = (1 / (Real.sqrt 3 * b)) * (1 / u ^ 2) := by
    field_simp <;> ring
  have h_upper : u / 4 + 1 / (Real.sqrt 3 * u ^ 2 * b) ≤
      u / 4 + (1 / (Real.sqrt 3 * b)) *
        ((u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 - (u₁ + u₂) * u) / (u₁ ^ 2 * u₂ ^ 2)) := by
    rw [h_rew]
    have hmul := mul_le_mul_of_nonneg_left hsec (by positivity : 0 ≤ 1 / (Real.sqrt 3 * b))
    linarith
  have h_aff : (u₂ - u₁) *
      (u / 4 + (1 / (Real.sqrt 3 * b)) *
        ((u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 - (u₁ + u₂) * u) / (u₁ ^ 2 * u₂ ^ 2))) =
      (u₂ - u) * (u₁ / 4 + 1 / (Real.sqrt 3 * u₁ ^ 2 * b)) +
      (u - u₁) * (u₂ / 4 + 1 / (Real.sqrt 3 * u₂ ^ 2 * b)) := by
    field_simp <;> ring
  have h_comb : (u₂ - u) * (u₁ / 4 + 1 / (Real.sqrt 3 * u₁ ^ 2 * b)) +
      (u - u₁) * (u₂ / 4 + 1 / (Real.sqrt 3 * u₂ ^ 2 * b)) <
      (u₂ - u) * M + (u - u₁) * M :=
    convex_comb_lt₂ (by linarith) (by linarith) (by linarith) hL hR
  have h_rhs : (u₂ - u) * M + (u - u₁) * M = (u₂ - u₁) * M := by ring
  rw [← h_aff, h_rhs] at h_comb
  have h_sec_lt : u / 4 + (1 / (Real.sqrt 3 * b)) *
      ((u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 - (u₁ + u₂) * u) / (u₁ ^ 2 * u₂ ^ 2)) < M :=
    lt_of_mul_lt_mul_left h_comb (by linarith)
  exact lt_of_le_of_lt h_upper h_sec_lt

private lemma concave_circle_step {b₁ b₂ b t₁ t₂ y₁ y₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht_sum : t₁ + t₂ = 1)
    (hb_eq : t₁ * b₁ + t₂ * b₂ = b)
    (hy₁ : y₁ ^ 2 = 1 - b₁ ^ 2) (hy₂ : y₂ ^ 2 = 1 - b₂ ^ 2) :
    t₁ * y₁ + t₂ * y₂ ≤ Real.sqrt (1 - b ^ 2) := by
  have hlhs : (1 - b ^ 2) - (t₁ * y₁ + t₂ * y₂) ^ 2 =
      t₁ * t₂ * (2 - 2 * b₁ * b₂ - 2 * y₁ * y₂) := by
    have h1 : (1 - b ^ 2) - (t₁ * y₁ + t₂ * y₂) ^ 2 =
        (t₁ + t₂) ^ 2 - (t₁ * b₁ + t₂ * b₂) ^ 2 -
          (t₁ ^ 2 * y₁ ^ 2 + 2 * t₁ * t₂ * y₁ * y₂ + t₂ ^ 2 * y₂ ^ 2) := by
      rw [hb_eq, ht_sum]; ring
    rw [h1, hy₁, hy₂]
    ring
  have hrhs : t₁ * t₂ * ((b₁ - b₂) ^ 2 + (y₁ - y₂) ^ 2) =
      t₁ * t₂ * (2 - 2 * b₁ * b₂ - 2 * y₁ * y₂) := by
    have h2 : (b₁ - b₂) ^ 2 + (y₁ - y₂) ^ 2 =
        b₁ ^ 2 - 2 * b₁ * b₂ + b₂ ^ 2 + y₁ ^ 2 - 2 * y₁ * y₂ + y₂ ^ 2 := by
      ring
    rw [h2, hy₁, hy₂]
    ring
  have hnn : 0 ≤ t₁ * t₂ * ((b₁ - b₂) ^ 2 + (y₁ - y₂) ^ 2) :=
    mul_nonneg (mul_nonneg ht₁ ht₂) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma b_convex_bound {u₀ d b₁ b₂ b : ℝ}
    (hd : 0 < d) (hb₁ : 0 < b₁) (hlt : b₁ < b₂) (hb₂1 : b₂ ≤ 1)
    (h1 : b₁ ≤ b) (h2 : b ≤ b₂)
    (hL : u₀ / 4 + 1 / (d * b₁) < Real.sqrt (1 - b₁ ^ 2))
    (hR : u₀ / 4 + 1 / (d * b₂) < Real.sqrt (1 - b₂ ^ 2)) :
    u₀ / 4 + 1 / (d * b) < Real.sqrt (1 - b ^ 2) := by
  have hb : 0 < b := lt_of_lt_of_le hb₁ h1
  have hb₂ : 0 < b₂ := lt_of_lt_of_le hb₁ hlt.le
  have hdiff : 0 < b₂ - b₁ := by linarith
  have hdiff_ne : b₂ - b₁ ≠ 0 := ne_of_gt hdiff
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hb₁_ne : b₁ ≠ 0 := ne_of_gt hb₁
  have hb₂_ne : b₂ ≠ 0 := ne_of_gt hb₂
  have hweights : ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ t₁ + t₂ = 1 ∧ t₁ * b₁ + t₂ * b₂ = b := by
    refine ⟨(b₂ - b) / (b₂ - b₁), (b - b₁) / (b₂ - b₁),
      div_nonneg (by linarith) hdiff.le, div_nonneg (by linarith) hdiff.le, ?_, ?_⟩
    · field_simp <;> ring
    · field_simp <;> ring
  obtain ⟨t₁, t₂, ht₁, ht₂, ht_sum, hb_eq⟩ := hweights
  have h_inv_b : 1 / b ≤ (t₁ * b₂ + t₂ * b₁) / (b₁ * b₂) := by
    rw [div_le_div_iff₀ hb (mul_pos hb₁ hb₂)]
    have hid : (t₁ * b₂ + t₂ * b₁) * b - 1 * (b₁ * b₂) = t₁ * t₂ * (b₁ - b₂) ^ 2 := by
      calc (t₁ * b₂ + t₂ * b₁) * b - 1 * (b₁ * b₂)
          = (t₁ * b₂ + t₂ * b₁) * (t₁ * b₁ + t₂ * b₂) - (t₁ + t₂) ^ 2 * (b₁ * b₂) := by
            rw [hb_eq, ht_sum]; ring
        _ = t₁ * t₂ * (b₁ - b₂) ^ 2 := by ring
    have hnn : 0 ≤ t₁ * t₂ * (b₁ - b₂) ^ 2 :=
      mul_nonneg (mul_nonneg ht₁ ht₂) (sq_nonneg _)
    linarith
  have h_lhs_le : u₀ / 4 + 1 / (d * b) ≤
      t₁ * (u₀ / 4 + 1 / (d * b₁)) + t₂ * (u₀ / 4 + 1 / (d * b₂)) := by
    have h_rew1 : 1 / (d * b) = (1 / d) * (1 / b) := by
      field_simp <;> ring
    have h_rew2 : t₁ * (u₀ / 4 + 1 / (d * b₁)) + t₂ * (u₀ / 4 + 1 / (d * b₂)) =
        (t₁ + t₂) * (u₀ / 4) + (1 / d) * ((t₁ * b₂ + t₂ * b₁) / (b₁ * b₂)) := by
      field_simp <;> ring
    rw [h_rew1, h_rew2, ht_sum]
    have hmul := mul_le_mul_of_nonneg_left h_inv_b (by positivity : 0 ≤ 1 / d)
    linarith
  have h_comb : t₁ * (u₀ / 4 + 1 / (d * b₁)) + t₂ * (u₀ / 4 + 1 / (d * b₂)) <
      t₁ * Real.sqrt (1 - b₁ ^ 2) + t₂ * Real.sqrt (1 - b₂ ^ 2) :=
    convex_comb_lt₂ ht₁ ht₂ (by linarith) hL hR
  have h_rhs_le : t₁ * Real.sqrt (1 - b₁ ^ 2) + t₂ * Real.sqrt (1 - b₂ ^ 2) ≤
      Real.sqrt (1 - b ^ 2) :=
    concave_circle_step ht₁ ht₂ ht_sum hb_eq
      (Real.sq_sqrt (one_sub_sq_nonneg (by linarith) (le_trans hlt.le hb₂1)))
      (Real.sq_sqrt (one_sub_sq_nonneg (by linarith) hb₂1))
  exact lt_of_le_of_lt h_lhs_le (lt_of_lt_of_le h_comb h_rhs_le)

private lemma corner_check {u₀ u_sq b₀ c_u r : ℝ}
    (hu : u₀ < c_u) (hu_sq_pos : 0 < u_sq) (hb₀ : 0 < b₀)
    (hr : r < Real.sqrt (1 - b₀ ^ 2))
    (hnum : c_u / 4 + 1 / (((433 : ℝ) / 250) * u_sq * b₀) < r) :
    u₀ / 4 + 1 / (Real.sqrt 3 * u_sq * b₀) < Real.sqrt (1 - b₀ ^ 2) := by
  have hs3 : (433 : ℝ) / 250 < Real.sqrt 3 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hprod_pos : 0 < u_sq * b₀ := mul_pos hu_sq_pos hb₀
  have hden_lt : ((433 : ℝ) / 250) * (u_sq * b₀) < Real.sqrt 3 * (u_sq * b₀) :=
    mul_lt_mul_of_pos_right hs3 hprod_pos
  have hden_pos : 0 < ((433 : ℝ) / 250) * (u_sq * b₀) :=
    mul_pos (by norm_num) hprod_pos
  have hinv : 1 / (Real.sqrt 3 * u_sq * b₀) < 1 / (((433 : ℝ) / 250) * u_sq * b₀) := by
    have h1 : ((433 : ℝ) / 250) * u_sq * b₀ = ((433 : ℝ) / 250) * (u_sq * b₀) := by ring
    have h2 : Real.sqrt 3 * u_sq * b₀ = Real.sqrt 3 * (u_sq * b₀) := by ring
    rw [h1, h2]
    exact one_div_lt_one_div_of_lt hden_pos hden_lt
  linarith

/-- Key four-corner inequality of Section 3.1:
`u / 4 + 1 / (√3 u² b) < √(1 - b²)` on `[√6, √8] × [0.405, 0.53]`. -/
theorem four_corner_small_b {u b : ℝ}
    (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8)
    (hb1 : (405 : ℝ) / 1000 ≤ b) (hb2 : b ≤ (53 : ℝ) / 100) :
    u / 4 + 1 / (Real.sqrt 3 * u ^ 2 * b) < Real.sqrt (1 - b ^ 2) := by
  have h6 : Real.sqrt 6 < (49 : ℝ) / 20 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h8 : Real.sqrt 8 < (5657 : ℝ) / 2000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hr1 : (9143 : ℝ) / 10000 < Real.sqrt (1 - ((405 : ℝ) / 1000) ^ 2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hr2 : (8479 : ℝ) / 10000 < Real.sqrt (1 - ((53 : ℝ) / 100) ^ 2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  refine u_convex_bound (by positivity) (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    hu1 hu2 (by linarith) ?_ ?_
  · rw [hs6]
    refine b_convex_bound (by positivity) (by norm_num) (by norm_num) (by norm_num)
      hb1 hb2 ?_ ?_
    · exact corner_check h6 (by norm_num) (by norm_num) hr1 (by norm_num)
    · exact corner_check h6 (by norm_num) (by norm_num) hr2 (by norm_num)
  · rw [hs8]
    refine b_convex_bound (by positivity) (by norm_num) (by norm_num) (by norm_num)
      hb1 hb2 ?_ ?_
    · exact corner_check h8 (by norm_num) (by norm_num) hr1 (by norm_num)
    · exact corner_check h8 (by norm_num) (by norm_num) hr2 (by norm_num)

/-- Equivalent squared-length form:
`b² + 1 / (√3 u b) < 1 - (u / 2 - √(1 - b²))²` on `[√6, √8] × [0.405, 0.53]`. -/
theorem small_b_sq_bound {u b : ℝ}
    (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8)
    (hb1 : (405 : ℝ) / 1000 ≤ b) (hb2 : b ≤ (53 : ℝ) / 100) :
    b ^ 2 + 1 / (Real.sqrt 3 * u * b) < 1 - (u / 2 - Real.sqrt (1 - b ^ 2)) ^ 2 := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu1
  have hb0 : 0 < b := by linarith
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hu_ne : u ≠ 0 := ne_of_gt hu0
  have hb_ne : b ≠ 0 := ne_of_gt hb0
  have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3
  have h1mb2 : 0 ≤ 1 - b ^ 2 := one_sub_sq_nonneg (by linarith) (by linarith)
  have hfc := four_corner_small_b hu1 hu2 hb1 hb2
  have hmul : u * (u / 4 + 1 / (Real.sqrt 3 * u ^ 2 * b)) < u * Real.sqrt (1 - b ^ 2) :=
    mul_lt_mul_of_pos_left hfc hu0
  have heq1 : u * (u / 4 + 1 / (Real.sqrt 3 * u ^ 2 * b)) =
      u ^ 2 / 4 + 1 / (Real.sqrt 3 * u * b) := by
    field_simp <;> ring
  have heq2 : 1 - (u / 2 - Real.sqrt (1 - b ^ 2)) ^ 2 =
      1 - Real.sqrt (1 - b ^ 2) ^ 2 - u ^ 2 / 4 + u * Real.sqrt (1 - b ^ 2) := by
    ring
  rw [heq1] at hmul
  rw [heq2, Real.sq_sqrt h1mb2]
  linarith

private lemma exists_short_shadow {u : ℝ} (hu : 0 < u)
    {v : E4} {b : Frame} (hn : NormalFrame v b) (hc : covol b = 2 * u)
    {v₁ : E4} (hv₁ : v₁ ∈ spectrum3 v b) (hv₁0 : v₁ ≠ 0)
    (hmin : ∀ w ∈ spectrum3 v b, w ≠ 0 → ‖v₁‖ ≤ ‖w‖) :
    ∃ w : E4, w ∈ spectrum3 v b ∧ shadow v₁ w ≠ 0 ∧ ‖shadow v₁ w‖ ^ 2 ≤ cap u ‖v₁‖ := by
  obtain ⟨hrec, hvol, hrange, _⟩ := reciprocal_frame hn
  have hv₁_mem : v₁ ∈ Set.range (shift (reciprocal v b)) := by rwa [hrange]
  have hm : MinLength (Set.range (shift (reciprocal v b))) ‖v₁‖ :=
    ⟨norm_pos_iff.mpr hv₁0, fun w hw hw0 => hmin w (hrange ▸ hw) hw0⟩
  obtain ⟨p, hp, hp0, _, hpm, _, _, _, _⟩ := frame_minimum hrec.2.1 hv₁_mem hm
  obtain ⟨q, hq, hq0, _, hl, hr⟩ := frame_partner hrec.2.1 hv₁_mem hm hp hp0 (by
    intro w hw hw0
    linarith only [hpm _ hw hw0, norm_pos_iff.mpr hw0])
  have hq' : q ∈ Set.range (shift (reciprocal v b)) := hq.2 ▸ LayerFrame.mem ![v₁, p, q] 2
  have hle := hpm q hq' hq0
  have hvol' : covol (reciprocal v b) = 1 / (2 * u) := by
    rw [hvol, hc, one_div]
  have he := reduced_triangle (normal_same hrec hq) hv₁0 (hq.1.trans hvol')
  have hcap := cap_of_reduced hu hm.1 (norm_pos_iff.mpr hp0) hle he
    (by rw [abs_of_nonneg (mul_nonneg (by norm_num) hl)]; exact hr)
  exact ⟨p, hrange ▸ hp, hp0, hcap⟩

/-- Section 3.1: for `√6 ≤ u ≤ √8` and shortest nonzero reciprocal vector `v₁`
with `‖v₁‖ ≤ 0.53`, the triangle criterion `(1)` holds. -/
theorem small_vector_criterion {u : ℝ}
    (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8)
    {v : E4} {b : Frame} (hn : NormalFrame v b) (hc : covol b = 2 * u)
    {v₁ : E4} (hv₁ : v₁ ∈ spectrum3 v b) (hv₁0 : v₁ ≠ 0)
    (hmin : ∀ w ∈ spectrum3 v b, w ≠ 0 → ‖v₁‖ ≤ ‖w‖)
    (hb : ‖v₁‖ ≤ (53 : ℝ) / 100) :
    TriangleCriterion u (spectrum3 v b) ‖v₁‖ := by
  rw [TriangleCriterion]
  have h8 : Real.sqrt 8 < (5657 : ℝ) / 2000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rcases le_or_gt ‖v₁‖ ((405 : ℝ) / 1000) with hb_low | hb_high
  · refine Or.inl ?_
    rw [heightOfLen]
    have hr1 : (9143 : ℝ) / 10000 < Real.sqrt (1 - ((405 : ℝ) / 1000) ^ 2) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hv1_sq : ‖v₁‖ ^ 2 ≤ ((405 : ℝ) / 1000) ^ 2 :=
      sq_le_sq_of_nonneg (norm_nonneg v₁) hb_low
    have hmono : Real.sqrt (1 - ((405 : ℝ) / 1000) ^ 2) ≤ Real.sqrt (1 - ‖v₁‖ ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  · refine Or.inr ?_
    have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu1
    obtain ⟨w, hw_mem, hw_sh, hw_cap⟩ := exists_short_shadow hu0 hn hc hv₁ hv₁0 hmin
    rw [cap] at hw_cap
    obtain ⟨m, hm_ip, hm_norm⟩ := reduce_along hv₁0 w
    have hm_abs : -‖v₁‖ ^ 2 ≤ 2 * ⟪v₁, w + (m : ℝ) • v₁⟫_ℝ ∧
        2 * ⟪v₁, w + (m : ℝ) • v₁⟫_ℝ ≤ ‖v₁‖ ^ 2 :=
      abs_le.mp hm_ip
    have hw'_mem : w + (m : ℝ) • v₁ ∈ spectrum3 v b :=
      spectrum3_add hw_mem (spectrum3_zsmul hv₁ m)
    have hw'_sh : shadow v₁ (w + (m : ℝ) • v₁) = shadow v₁ w := by
      rw [shadow_add, shadow_smul, shadow_self, smul_zero, add_zero]
    have hy_ex : ∃ y : E4, y ∈ spectrum3 v b ∧ shadow v₁ y ≠ 0 ∧
        ‖shadow v₁ y‖ ^ 2 ≤ 1 / (Real.sqrt 3 * u * ‖v₁‖) ∧
        ‖y‖ ^ 2 ≤ ‖shadow v₁ w‖ ^ 2 + ‖v₁‖ ^ 2 / 4 ∧
        0 ≤ ⟪v₁, y⟫_ℝ ∧ 2 * ⟪v₁, y⟫_ℝ ≤ ‖v₁‖ ^ 2 := by
      rcases le_or_gt 0 ⟪v₁, w + (m : ℝ) • v₁⟫_ℝ with hip | hip
      · refine ⟨w + (m : ℝ) • v₁, hw'_mem, ?_, ?_, hm_norm, hip, hm_abs.2⟩
        · rw [hw'_sh]; exact hw_sh
        · rw [hw'_sh]; exact hw_cap
      · refine ⟨-(w + (m : ℝ) • v₁), spectrum3_neg hw'_mem, ?_, ?_, ?_, ?_, ?_⟩
        · intro h0
          apply hw_sh
          have hneg : -shadow v₁ w = 0 := by
            rw [← hw'_sh, ← shadow_neg]
            exact h0
          exact neg_eq_zero.mp hneg
        · rw [shadow_neg, norm_neg, hw'_sh]
          exact hw_cap
        · rw [norm_neg]
          exact hm_norm
        · rw [inner_neg_right]
          linarith
        · rw [inner_neg_right]
          linarith
    obtain ⟨y, hy_mem, hy_sh, hy_sh_cap, hy_norm, hy_ip0, hy_ip1⟩ := hy_ex
    have hv1_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁0
    have hv1_sq_pos : 0 < ‖v₁‖ ^ 2 := pow_pos hv1_pos 2
    have h_sq_bound : ‖v₁‖ ^ 2 + 1 / (Real.sqrt 3 * u * ‖v₁‖) <
        1 - (u / 2 - heightOfLen ‖v₁‖) ^ 2 := by
      rw [heightOfLen]
      exact small_b_sq_bound hu1 hu2 hb_high.le hb
    have hy_sq_le : ‖y‖ ^ 2 ≤ ‖v₁‖ ^ 2 + 1 / (Real.sqrt 3 * u * ‖v₁‖) := by
      linarith
    have hy_sq_lt : ‖y‖ ^ 2 < 1 - (u / 2 - heightOfLen ‖v₁‖) ^ 2 :=
      lt_of_le_of_lt hy_sq_le h_sq_bound
    have hdiff_sq_le : ‖v₁ - y‖ ^ 2 ≤ ‖v₁‖ ^ 2 + 1 / (Real.sqrt 3 * u * ‖v₁‖) := by
      have hgram := shadow_gram v₁ y
      have hsub := norm_sub_sq_real v₁ y
      have hident : ‖v₁‖ ^ 2 * ‖v₁ - y‖ ^ 2 =
          ‖v₁‖ ^ 2 * ‖shadow v₁ y‖ ^ 2 + (‖v₁‖ ^ 2 - ⟪v₁, y⟫_ℝ) ^ 2 := by
        calc ‖v₁‖ ^ 2 * ‖v₁ - y‖ ^ 2
            = ‖v₁‖ ^ 2 * (‖v₁‖ ^ 2 - 2 * ⟪v₁, y⟫_ℝ) + ‖v₁‖ ^ 2 * ‖y‖ ^ 2 := by
              rw [hsub]; ring
          _ = ‖v₁‖ ^ 2 * (‖v₁‖ ^ 2 - 2 * ⟪v₁, y⟫_ℝ) +
                (‖v₁‖ ^ 2 * ‖shadow v₁ y‖ ^ 2 + ⟪v₁, y⟫_ℝ ^ 2) := by
              have hgy : ‖v₁‖ ^ 2 * ‖y‖ ^ 2 =
                  ‖v₁‖ ^ 2 * ‖shadow v₁ y‖ ^ 2 + ⟪v₁, y⟫_ℝ ^ 2 := by linarith
              rw [hgy]
          _ = ‖v₁‖ ^ 2 * ‖shadow v₁ y‖ ^ 2 + (‖v₁‖ ^ 2 - ⟪v₁, y⟫_ℝ) ^ 2 := by ring
      have hrem_sq : (‖v₁‖ ^ 2 - ⟪v₁, y⟫_ℝ) ^ 2 ≤ (‖v₁‖ ^ 2) ^ 2 :=
        sq_le_sq_of_nonneg (by linarith) (by linarith)
      have hmul_le : ‖v₁‖ ^ 2 * ‖v₁ - y‖ ^ 2 ≤
          ‖v₁‖ ^ 2 * (‖v₁‖ ^ 2 + ‖shadow v₁ y‖ ^ 2) := by
        have hrhs : ‖v₁‖ ^ 2 * (‖v₁‖ ^ 2 + ‖shadow v₁ y‖ ^ 2) =
            ‖v₁‖ ^ 2 * ‖shadow v₁ y‖ ^ 2 + (‖v₁‖ ^ 2) ^ 2 := by ring
        linarith
      have hstep : ‖v₁ - y‖ ^ 2 ≤ ‖v₁‖ ^ 2 + ‖shadow v₁ y‖ ^ 2 :=
        le_of_mul_le_mul_left hmul_le hv1_sq_pos
      linarith
    have hdiff_sq_lt : ‖v₁ - y‖ ^ 2 < 1 - (u / 2 - heightOfLen ‖v₁‖) ^ 2 :=
      lt_of_le_of_lt hdiff_sq_le h_sq_bound
    have hy_norm_lt : ‖y‖ < 1 := by
      have h1 : ‖y‖ ^ 2 < 1 := by
        have := sq_nonneg (u / 2 - heightOfLen ‖v₁‖)
        linarith
      have h2 := Real.lt_sqrt_of_sq_lt h1
      rwa [Real.sqrt_one] at h2
    have hdiff_norm_lt : ‖v₁ - y‖ < 1 := by
      have h1 : ‖v₁ - y‖ ^ 2 < 1 := by
        have := sq_nonneg (u / 2 - heightOfLen ‖v₁‖)
        linarith
      have h2 := Real.lt_sqrt_of_sq_lt h1
      rwa [Real.sqrt_one] at h2
    have hy_h_gt : u / 2 - heightOfLen ‖v₁‖ < heightOfLen ‖y‖ := by
      change u / 2 - heightOfLen ‖v₁‖ < Real.sqrt (1 - ‖y‖ ^ 2)
      exact Real.lt_sqrt_of_sq_lt (by linarith)
    have hdiff_h_gt : u / 2 - heightOfLen ‖v₁‖ < heightOfLen ‖v₁ - y‖ := by
      change u / 2 - heightOfLen ‖v₁‖ < Real.sqrt (1 - ‖v₁ - y‖ ^ 2)
      exact Real.lt_sqrt_of_sq_lt (by linarith)
    have hh1_gt : u / 2 - heightOfLen ‖v₁‖ < heightOfLen ‖v₁‖ := by
      have hr2 : (8479 : ℝ) / 10000 < Real.sqrt (1 - ((53 : ℝ) / 100) ^ 2) :=
        (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      have hv1_sq53 : ‖v₁‖ ^ 2 ≤ ((53 : ℝ) / 100) ^ 2 :=
        sq_le_sq_of_nonneg (norm_nonneg v₁) hb
      have hmono53 : Real.sqrt (1 - ((53 : ℝ) / 100) ^ 2) ≤ heightOfLen ‖v₁‖ := by
        rw [heightOfLen]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hh1_le_one : heightOfLen ‖v₁‖ ≤ 1 := by
      rw [heightOfLen]
      exact Real.sqrt_le_one.mpr (by have := sq_nonneg ‖v₁‖; linarith)
    refine ⟨0, v₁, y, spectrum3_zero v b, hv₁, hy_mem, hv₁0.symm, ?_, ?_,
      ?_, ?_, hdiff_norm_lt, ?_, ?_⟩
    · intro h0
      apply hy_sh
      rw [← h0, shadow_zero]
    · intro h1
      apply hy_sh
      rw [← h1, shadow_self]
    · simp only [zero_sub, norm_neg]
      linarith
    · simp only [zero_sub, norm_neg]
      exact hy_norm_lt
    · simp only [zero_sub, norm_neg]
      have hmin_gt : u / 2 - heightOfLen ‖v₁‖ <
          min (heightOfLen ‖v₁‖) (min (heightOfLen ‖y‖) (heightOfLen ‖v₁ - y‖)) :=
        lt_min hh1_gt (lt_min hy_h_gt hdiff_h_gt)
      linarith
    · simp only [zero_sub, norm_neg]
      linarith

end HeightTransforms.Section3
