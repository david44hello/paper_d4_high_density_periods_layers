-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FiniteQuadratic
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Boundary errors in the energy of a truncated stationary field
Version 1.00. Take the limit for a fixed displacement field before removing the observation average.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open Filter
open scoped Classical Topology InnerProductSpace

variable {E H : Type} [AddCommGroup E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [AddCommGroup E] in
theorem Summable4.bounded {B : E → Coeff4} (hb : Summable4 B)
    (w : E → Fin 4 → H) (C : Fin 4 → ℝ) (hw : ∀ v i, ‖w v i‖ ≤ C i) :
    Summable (fun v => quad4 (B v) (w v)) := by
  unfold quad4
  apply summable_sum
  intro i _
  apply summable_sum
  intro j _
  apply Summable.of_norm_bounded ((hb i j).norm.mul_right (C i * C j))
  intro v
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (hw v i) (hw v j)
    (norm_nonneg _) ((norm_nonneg _).trans (hw v i)))

def lost (S : Finset E) (v : E) : ℝ :=
  ((S.filter fun x => x + v ∉ S).card : ℝ) / S.card

theorem lost_bounds (S : Finset E) (v : E) : 0 ≤ lost S v ∧ lost S v ≤ 1 := by
  unfold lost
  refine ⟨by positivity, ?_⟩
  by_cases h : S.Nonempty
  · rw [div_le_one (by exact_mod_cast Finset.card_pos.mpr h : (0 : ℝ) < S.card)]
    exact_mod_cast Finset.card_filter_le S (fun x => x + v ∉ S)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem vanishing_boundary (S : ℕ → Finset E)
    (hS : ∀ v, Tendsto (fun n => lost (S n) v) atTop (𝓝 0))
    (f g : E → ℝ) (hf : Summable f) (hg : Summable g) :
    Tendsto (fun n => ∑' v, (f v + lost (S n) v * g v)) atTop (𝓝 (∑' v, f v)) := by
  apply tendsto_tsum_of_dominated_convergence (hf.norm.add hg.norm)
  · intro k
    simpa using (tendsto_const_nhds (x := f k)).add ((hS k).mul_const (g k))
  · filter_upwards with n v
    apply (norm_add_le _ _).trans
    apply add_le_add le_rfl
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (lost_bounds _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (lost_bounds _ _).2

end FourierGaps
