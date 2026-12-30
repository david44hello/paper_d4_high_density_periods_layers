-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ChartData

@[expose] public section
noncomputable section
namespace FourierGaps

open D4GaussianOptimality
open scoped Classical

set_option autoImplicit false

def rowResidual (D : ChartData) (S T : ℝ) (v : L) :=
  slopeCoeff T v * (D.z v.val - (‖v.val‖ ^ 2 / 2) * D.root + S * reflected D.V v)

private theorem reflectionSum_mul_left (ts : List ReflectionTerm) (S : ℝ)
    (P : E4 → E4 → ℝ) :
    reflectionSum ts (fun w u => S * P w u) = S * reflectionSum ts P := by
  induction ts with
  | nil =>
    simp [reflectionSum]
  | cons t ts ih =>
    simp only [reflectionSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem row_reflection_bound {C : ℝ} (hc : 0 < C) (k : ℕ)
    (D : ChartData) (S b θ T E : ℝ) (hb : 0 ≤ θ * S + b)
    (h : D.Rows S b θ C k T E) (v : L) :
    |D.z v.val - (‖v.val‖ ^ 2 / 2) * D.root + S * reflected D.V v| ≤
      (1 + ‖v.val‖) ^ (k + 2) * (C * (θ * S + b)) := by
  obtain ⟨m, hm⟩ := d4_norm_sq_even v.val v.property
  have he : ‖v.val‖ ^ 2 / 2 = (m : ℝ) := by
    linarith only [hm]
  have hmle : (m : ℝ) / 2 ≤ (1 + ‖v.val‖) ^ 2 := by
    nlinarith only [hm, norm_nonneg v.val, sq_nonneg ‖v.val‖]
  have ha : 0 ≤ C * (1 + ‖v.val‖) ^ k * (θ * S + b) := by positivity
  rw [he, reflected, ← reflectionSum_mul_left]
  refine ((expansion_spec v hm).approx D.z
    (fun w u => S * doubleSq D.V (latticePoint w) (latticePoint u))
    D.root (C * (1 + ‖v.val‖) ^ k * (θ * S + b))
    h.zero h.roots h.symmetry ha
    (h.parallelogram ‖v.val‖ (norm_nonneg v.val))).trans ?_
  refine (mul_le_mul_of_nonneg_right hmle ha).trans_eq ?_
  rw [pow_add (1 + ‖v.val‖) k 2]
  ring

theorem row_remainder {C : ℝ} (hc : 0 < C) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D : ChartData) (S b θ T E : ℝ), 0 ≤ θ * S + b → T₀ ≤ T →
      D.Rows S b θ C k T E →
      Summable (rowResidual D S T) ∧ |∑' v, rowResidual D S T v| ≤ K * (θ * S + b) := by
  obtain ⟨A, hA, hdec⟩ := coefficient_decay (k + 2)
  let W : ℝ := ∑' v : L, decayWeight v.val
  have hW : 0 ≤ W := tsum_nonneg fun v : L => (decay_pos v.val).le
  refine ⟨A * C * W + 1, by positivity, ?_⟩
  intro D S b θ T E hb ht h
  have hcb : 0 ≤ C * (θ * S + b) := mul_nonneg hc.le hb
  have hbound (v : L) :
      ‖rowResidual D S T v‖ ≤ A * C * (θ * S + b) * decayWeight v.val := by
    have hp : 0 ≤ (1 + ‖v.val‖) ^ (k + 2) := by positivity
    have hs : |slopeCoeff T v| ≤ |slopeCoeff T v| + |longCoeff T v| :=
      le_add_of_nonneg_right (abs_nonneg (longCoeff T v))
    have hsl : |slopeCoeff T v| * (1 + ‖v.val‖) ^ (k + 2) ≤
        A * decayWeight v.val :=
      (mul_le_mul_of_nonneg_right hs hp).trans (hdec T ht v)
    rw [rowResidual, Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left
      (row_reflection_bound hc k D S b θ T E hb h v)
      (abs_nonneg (slopeCoeff T v))).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hsl hcb).trans_eq (by ring)
  have hmajor : Summable (fun v : L => A * C * (θ * S + b) * decayWeight v.val) :=
    summable_decay.mul_left (A * C * (θ * S + b))
  have hsum : Summable (rowResidual D S T) :=
    Summable.of_norm_bounded hmajor hbound
  refine ⟨hsum, ?_⟩
  rw [← Real.norm_eq_abs]
  calc
    ‖∑' v, rowResidual D S T v‖ ≤ ∑' v, ‖rowResidual D S T v‖ :=
      norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' v : L, A * C * (θ * S + b) * decayWeight v.val :=
      hsum.norm.tsum_le_tsum hbound hmajor
    _ = A * C * W * (θ * S + b) := by
      rw [tsum_mul_left]
      exact mul_right_comm (A * C) (θ * S + b) W
    _ ≤ (A * C * W + 1) * (θ * S + b) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb

end FourierGaps
