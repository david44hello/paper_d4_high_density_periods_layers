-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.GramScale
public import FourierGaps.SharpPair
public import FourierGaps.SharpSigns
public import FourierGaps.FullBasis

/-!
# The three-dimensional Hermite inequality and equality constraints
Version 1.00. Apply the sharp estimate to a basis minimizing total squared length.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.LayerFrame
open D4GaussianOptimality
open scoped Classical InnerProductSpace

private theorem sharp_scalar {a b c x y z V : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 2 * |x| ≤ a^2 ∧ 2 * |x| ≤ b^2)
    (hy : 2 * |y| ≤ a^2 ∧ 2 * |y| ≤ c^2)
    (hz : 2 * |z| ≤ b^2 ∧ 2 * |z| ≤ c^2)
    (hn : x*y*z < 0 → 2 * (|x| + |y| + |z|) ≤ b^2+c^2 ∧
      2 * (|x| + |y| + |z|) ≤ a^2+c^2 ∧ 2 * (|x| + |y| + |z|) ≤ a^2+b^2)
    (hV : V = a^2*b^2*c^2 + 2*x*y*z - a^2*z^2 - b^2*y^2 - c^2*x^2) :
    a^2*b^2*c^2 / 2 ≤ V ∧ (a = 1 → b = 1 → c = 1 → V = 1/2 →
      (x = 0 ∨ |x| = 1/2) ∧ (y = 0 ∨ |y| = 1/2) ∧ (z = 0 ∨ |z| = 1/2)) := by
  have hx' := scaled_pair ha hb hx
  have hy' := scaled_pair ha hc hy
  have hz' := scaled_pair hb hc hz
  have hn' : 2*x/(a*b) * (2*y/(a*c)) * (2*z/(b*c)) < 0 →
      |2*x/(a*b)| + |2*y/(a*c)| + |2*z/(b*c)| ≤ 2 := by
    intro h
    have h' : x*y*z < 0 := by
      field_simp at h
      linarith only [h]
    obtain ⟨h₁,h₂,h₃⟩ := hn h'
    simp only [abs_div, abs_mul, abs_of_pos ha, abs_of_pos hb, abs_of_pos hc,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact sharp_negative_sum a b c x y z ha hb hc hx hy hz h₁ h₂ h₃
  rw [scaled_identity ha hb hc] at hV
  constructor
  · have h := normalized_gram hx' hy' hz' hn'
    rw [hV, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [h, slack_nonneg (abs_nonneg _) hx',
      slack_nonneg (abs_nonneg _) hy', slack_nonneg (abs_nonneg _) hz']
  · rintro rfl rfl rfl rfl
    have he := normalized_equality hx' hy' hz' hn' (by norm_num at hV ⊢; linarith only [hV])
    norm_num [abs_mul] at he
    rcases he with ⟨hx₁,hy₁,hz₁⟩
    refine ⟨hx₁.imp_right ?_, hy₁.imp_right ?_, hz₁.imp_right ?_⟩ <;> intro e <;> linarith only [e]

theorem sharp_gram {b : Frame} (hb : Minimal b) (hi : LinearIndependent ℝ b) :
    ‖b 0‖^2 * ‖b 1‖^2 * ‖b 2‖^2 / 2 ≤ covol b ^ 2 ∧
      ((∀ i, ‖b i‖ = 1) → covol b ^ 2 = 1/2 → ∀ i j, i ≠ j →
        ⟪b i,b j⟫_ℝ = 0 ∨ |⟪b i,b j⟫_ℝ| = 1/2) := by
  have h (i) := norm_pos_iff.mpr (hi.ne_zero i)
  have hn (hn' : ⟪b 0,b 1⟫_ℝ * ⟪b 0,b 2⟫_ℝ * ⟪b 1,b 2⟫_ℝ < 0) :
      2 * (|⟪b 0,b 1⟫_ℝ| + |⟪b 0,b 2⟫_ℝ| + |⟪b 1,b 2⟫_ℝ|) ≤ ‖b 1‖^2+‖b 2‖^2 ∧
      2 * (|⟪b 0,b 1⟫_ℝ| + |⟪b 0,b 2⟫_ℝ| + |⟪b 1,b 2⟫_ℝ|) ≤ ‖b 0‖^2+‖b 2‖^2 ∧
      2 * (|⟪b 0,b 1⟫_ℝ| + |⟪b 0,b 2⟫_ℝ| + |⟪b 1,b 2⟫_ℝ|) ≤ ‖b 0‖^2+‖b 1‖^2 := by
    have a := negative_pairs hb 1 0 2 (by decide) (by decide)
    have c := negative_pairs hb 2 0 1 (by decide) (by decide)
    rw [← real_inner_comm (b 1) (b 0)] at a
    rw [← real_inner_comm (b 2) (b 0), ← real_inner_comm (b 2) (b 1)] at c
    refine ⟨negative_pairs hb 0 1 2 (by decide) (by decide) hn', ?_, ?_⟩
    · linarith only [a (by linarith only [hn'])]
    · linarith only [c (by linarith only [hn'])]
  obtain ⟨hl,he⟩ := sharp_scalar (h 0) (h 1) (h 2)
    (pair_bounds hb 0 1 (by decide)) (pair_bounds hb 0 2 (by decide))
    (pair_bounds hb 1 2 (by decide)) hn (gram_formula hi)
  refine ⟨hl, fun hu hv i j hij => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := he (hu 0) (hu 1) (hu 2) hv
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact h₁
    | exact h₂
    | exact h₃
    | rw [real_inner_comm]; first | exact h₁ | exact h₂ | exact h₃

end FourierGaps.LayerFrame
