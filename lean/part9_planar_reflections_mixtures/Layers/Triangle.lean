-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Mathlib.Geometry.Euclidean.Triangle

@[expose] public section
noncomputable section

namespace Layers
open InnerProductGeometry Real Set
open scoped InnerProductSpace

/-- The internal angles at 0, v, w face the squared lengths z, y, x respectively.
The closed intervals and cosine laws are in the form used by the endpoint estimates. -/
structure TriangleData (x y z θ₀ θ₁ θ₂ : ℝ) : Prop where
  range₀ : θ₀ ∈ Ioo (π / 4) (π / 2)
  range₁ : θ₁ ∈ Ioo (π / 4) (π / 2)
  range₂ : θ₂ ∈ Ioo (π / 4) (π / 2)
  lt₁₀ : θ₁ < θ₀
  lt₂₁ : θ₂ < θ₁
  sum : θ₀ + θ₁ + θ₂ = π
  icc₀ : θ₀ ∈ Icc 0 π
  icc₁ : θ₁ ∈ Icc 0 π
  icc₂ : θ₂ ∈ Icc 0 π
  cos₀ : cos θ₀ = (x + y - z) / (2 * √(x * y))
  cos₁ : cos θ₁ = (x + z - y) / (2 * √(x * z))
  cos₂ : cos θ₂ = (y + z - x) / (2 * √(y * z))
  cot₀ : cot θ₀ = (x + y - z) / √(4 * x * y - (x + y - z) ^ 2)
  cot₁ : cot θ₁ = (x + z - y) / √(4 * x * y - (x + y - z) ^ 2)
  cot₂ : cot θ₂ = (y + z - x) / √(4 * x * y - (x + y - z) ^ 2)
  cot₂_le : cot θ₂ ≤ √(4 * x * y - (x + y - z) ^ 2) / (2 * x)

/-- At one vertex, multiplying cosine and sine by the same factor gives
twice the inner product and twice the area of the parallelogram. -/
private theorem triangle_vertex (p q : E2) (a b c J : ℝ)
    (ha : ‖p‖ ^ 2 = a) (hb : ‖q‖ ^ 2 = b) (hc : ‖p - q‖ ^ 2 = c)
    (hn : 0 < a + b - c) (hJ : 4 * a * b - (a + b - c) ^ 2 = J) :
    angle p q ∈ Ico 0 (π / 2) ∧
    cos (angle p q) = (a + b - c) / (2 * √(a * b)) ∧
    cot (angle p q) = (a + b - c) / √J := by
  have hr : √(a * b) = ‖p‖ * ‖q‖ := by
    rw [← ha, ← hb, sqrt_mul (sq_nonneg _), sqrt_sq (norm_nonneg _), sqrt_sq (norm_nonneg _)]
  have hd : 2 * ⟪p, q⟫_ℝ = a + b - c := by
    rw [← ha, ← hb, ← hc, norm_sub_sq_real]
    ring
  have hcos : cos (angle p q) * (2 * √(a * b)) = a + b - c := by
    rw [hr, mul_left_comm, cos_angle_mul_norm_mul_norm, hd]
  have hsin : sin (angle p q) * (2 * √(a * b)) = √J := by
    have hj : J = 2 ^ 2 * (a * b - ⟪p, q⟫_ℝ * ⟪p, q⟫_ℝ) := by
      rw [← hJ, ← hd]
      ring
    rw [hr, mul_left_comm, sin_angle_mul_norm_mul_norm, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, ha, hb, hj, sqrt_mul (sq_nonneg _), sqrt_sq (by norm_num)]
  have hpos := hn.trans_eq hcos.symm
  have hcp := pos_of_mul_pos_left hpos (by positivity)
  have hden := pos_of_mul_pos_right hpos hcp.le
  refine ⟨⟨angle_nonneg p q, ?_⟩, (eq_div_iff hden.ne').mpr hcos, ?_⟩
  · have hπ : π / 2 ∈ Icc (0 : ℝ) π := ⟨by positivity, by linarith [pi_pos]⟩
    apply (strictAntiOn_cos.lt_iff_gt hπ ⟨angle_nonneg p q, angle_le_pi p q⟩).mp
    rwa [cos_pi_div_two]
  · rw [cot_eq_cos_div_sin, ← mul_div_mul_right _ _ hden.ne', hcos, hsin]

private theorem triangle_lt_of_cot_lt {α β : ℝ}
    (ha : α ∈ Ico 0 (π / 2)) (hb : β ∈ Ico 0 (π / 2))
    (hp : 0 < cot β) (hc : cot β < cot α) : α < β := by
  have hn : -(π / 2) < 0 := neg_neg_of_pos (by positivity)
  apply (strictMonoOn_tan.lt_iff_lt ⟨hn.trans_le ha.1, ha.2⟩ ⟨hn.trans_le hb.1, hb.2⟩).mp
  rw [← cot_inv_eq_tan, ← cot_inv_eq_tan]
  simpa only [one_div] using one_div_lt_one_div_of_lt hp hc

/-- Section 2 for the actual triangle of a reduced pair. The single-label
estimate enters only through the hypothesis that the reciprocal area is below x. -/
theorem triangle_data (v w : E2) {u : ℝ} (hu : 0 < u) :
    let x := ‖v‖ ^ 2
    let y := ‖w‖ ^ 2
    let z := ‖v - w‖ ^ 2
    1 / 2 < x → x < y → y < z → z < x + y → 1 / (2 * u) < x →
    u ^ 2 * (4 * x * y - (x + y - z) ^ 2) = 1 →
    TriangleData x y z (angle v w) (angle (-v) (w - v)) (angle (-w) (v - w)) := by
  intro x y z hx hxy hyz hz hDx hdet
  have rev (p q : E2) : angle (-p) (q - p) = angle p (p - q) := by
    rw [← neg_sub p q, angle_neg_neg]
  rw [rev, rev]
  let J := 4 * x * y - (x + y - z) ^ 2
  have hx0 : 0 < x := by linarith only [hx]
  have hw : w ≠ 0 := by
    have h : 0 < ‖w‖ ^ 2 := hx0.trans hxy
    intro he
    simp [he] at h
  obtain ⟨ha₀, hc₀, ht₀⟩ := triangle_vertex v w x y z J rfl rfl rfl (sub_pos.mpr hz) rfl
  obtain ⟨ha₁, hc₁, ht₁⟩ := triangle_vertex v (v - w) x z y J rfl rfl
    (by rw [sub_sub_cancel]) (by linarith only [hx0, hyz]) (by unfold J; ring)
  obtain ⟨ha₂, hc₂, ht₂⟩ := triangle_vertex w (w - v) y z x J rfl
    (by rw [norm_sub_rev]) (by rw [sub_sub_cancel])
    (by linarith only [hx0, hxy, hyz]) (by unfold J; ring)
  have hroot : √J = 1 / u := by
    have he : J = (1 / u) ^ 2 := by
      rw [div_pow, one_pow, eq_div_iff (pow_pos hu 2).ne', mul_comm]
      exact hdet
    rw [he, sqrt_sq (by positivity)]
  have hJ : 0 < √J := by rw [hroot]; positivity
  -- All three cotangents have the same denominator, so the shortest
  -- opposite side gives the largest cotangent.
  have hp₀ : 0 < cot (angle v w) := ht₀.symm ▸ div_pos (sub_pos.mpr hz) hJ
  have h₀₁ : cot (angle v w) < cot (angle v (v - w)) := by
    rw [ht₀, ht₁]
    exact div_lt_div_of_pos_right (by linarith only [hyz]) hJ
  have h₁₂ : cot (angle v (v - w)) < cot (angle w (w - v)) := by
    rw [ht₁, ht₂]
    exact div_lt_div_of_pos_right (by linarith only [hxy]) hJ
  have h₁₀ := triangle_lt_of_cot_lt ha₁ ha₀ hp₀ h₀₁
  have h₂₁ := triangle_lt_of_cot_lt ha₂ ha₁ (hp₀.trans h₀₁) h₁₂
  -- The estimate at w is cot θ₂ ≤ D / x with 2D = √J.
  have hb : cot (angle w (w - v)) ≤ √J / (2 * x) := by
    rw [ht₂, div_le_div_iff₀ hJ (by positivity : 0 < 2 * x), ← sq,
      sq_sqrt (sqrt_pos.mp hJ).le]
    unfold J
    linarith only [mul_nonneg (sub_nonneg.mpr hz.le)
      (show 0 ≤ x - y + z by linarith only [hx0, hyz])]
  have hquarter : π / 4 < angle w (w - v) := by
    apply triangle_lt_of_cot_lt ⟨by positivity, by linarith [pi_pos]⟩ ha₂
      ((hp₀.trans h₀₁).trans h₁₂)
    rw [← tan_inv_eq_cot (π / 4), tan_pi_div_four, inv_one]
    apply hb.trans_lt
    rw [div_lt_one (by positivity : 0 < 2 * x), hroot, div_lt_iff₀ hu]
    rw [div_lt_iff₀ (by positivity : 0 < 2 * u)] at hDx
    linarith only [hDx]
  exact ⟨⟨(hquarter.trans h₂₁).trans h₁₀, ha₀.2⟩, ⟨hquarter.trans h₂₁, ha₁.2⟩,
    ⟨hquarter, ha₂.2⟩, h₁₀, h₂₁, angle_add_angle_sub_add_angle_sub_eq_pi v hw,
    ⟨ha₀.1, angle_le_pi _ _⟩, ⟨ha₁.1, angle_le_pi _ _⟩, ⟨ha₂.1, angle_le_pi _ _⟩,
    hc₀, hc₁, hc₂, ht₀, ht₁, ht₂, hb⟩

end Layers
