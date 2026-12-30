-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.StrainForm

/-!
# Passing the series of strain observations to a limit
Version 1.00. Uniform decay suffices. There is no need to interchange a kernel limit
with a moment limit or to take a limiting kernel.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter
open scoped Topology Classical InnerProductSpace

def PolynomialData (f g : L → ℝ) (B : ℝ) (m : ℕ) : Prop :=
  ∀ v, |f v| + |g v| ≤ B * (1 + ‖v.val‖) ^ m

def weightedData (T : ℝ) (f g : L → ℝ) (v : L) :=
  -(slopeCoeff T v * f v) + longCoeff T v * g v

theorem weighted_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ {B : ℝ} {f g : L → ℝ},
      PolynomialData f g B m → 0 ≤ B → ∀ v,
      ‖weightedData T f g v‖ ≤ B * C * decayWeight v.val := by
  obtain ⟨C, hc, h⟩ := coefficient_decay m
  refine ⟨C, hc, ?_⟩
  intro T ht B f g hg hb v
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul, norm_mul]
  simp only [Real.norm_eq_abs]
  have hf := hg v
  have hl : |f v| ≤ B * (1 + ‖v.val‖) ^ m := (le_add_of_nonneg_right (abs_nonneg _)).trans hf
  have hr : |g v| ≤ B * (1 + ‖v.val‖) ^ m := (le_add_of_nonneg_left (abs_nonneg _)).trans hf
  refine (add_le_add (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hr (abs_nonneg _))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (h T ht v) hb]

theorem weighted_summable {f g : L → ℝ} {B : ℝ} {m : ℕ}
    (hb : 0 ≤ B) (h : PolynomialData f g B m) {T : ℝ} (ht : T₀ ≤ T) :
    Summable (weightedData T f g) := by
  obtain ⟨C, _, hu⟩ := weighted_bound m
  exact Summable.of_norm_bounded (summable_decay.mul_left (B * C)) (hu T ht h hb)

theorem weighted_limit {T : ℝ} (ht : T₀ ≤ T) {B : ℝ} {m : ℕ} (hb : 0 ≤ B)
    {f g : ℕ → L → ℝ} (h : ∀ n, PolynomialData (f n) (g n) B m)
    {p q : L → ℝ}
    (hf : ∀ v, Tendsto (fun n => f n v) atTop (𝓝 (p v)))
    (hg : ∀ v, Tendsto (fun n => g n v) atTop (𝓝 (q v))) :
    Tendsto (fun n => ∑' v, weightedData T (f n) (g n) v) atTop
      (𝓝 (∑' v, weightedData T p q v)) := by
  obtain ⟨C, _, hu⟩ := weighted_bound m
  refine tendsto_tsum_of_dominated_convergence (summable_decay.mul_left (B * C)) ?_
    (Eventually.of_forall fun n => hu T ht (h n) hb)
  intro v
  exact ((hf v).const_mul _).neg.add ((hg v).const_mul _)

theorem reflected_limit {H G : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {V U : Field4 L H} {W : ℕ → Field4 L G}
    (h : ∀ x y, Tendsto (fun n => doubleSq (W n) x y) atTop
      (𝓝 (doubleSq V x y - doubleSq U x y))) (v : L) :
    Tendsto (fun n => reflected (W n) v) atTop (𝓝 (reflected V v - reflected U v)) := by
  unfold reflected reflectionSum
  induction expansion v with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_sub_add_comm, ← mul_sub]
    exact ((h _ _).const_mul _).add ih

end FourierGaps
