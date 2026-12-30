-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Profile
public import FourierGaps.MatrixParts

/-!
# The affine quadratic inequality in arbitrary directions
Version 1.00. Use the first variation in the difference of the two Gram matrices.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Matrix InnerProductSpace

theorem affine_coercivity :
    ∃ c : ℝ, 0 < c ∧ ∀ T ≥ T₀, ∀ A : Mat4,
      (∑' v, firstJet T A v) + pStar T * A.trace = 0 ∧
      c * frobNorm (symPart A) ^ 2 ≤
        (∑' v, secondJet T A v) + pStar T * e₂ ℝ (fun i j => A i j) := by
  obtain ⟨c, hc, h⟩ := symmetric_variations
  refine ⟨c, hc, ?_⟩
  intro T ht A
  obtain ⟨h₁, h₂⟩ := h T ht _ (symPart_symm A)
  have he (v : checkerGroup) : firstJet T (symPart A) v = firstJet T A v := by
    rw [firstJet_eq ht, firstJet_eq ht, symPart_inner]
  rw [symPart_trace, tsum_congr he] at h₁
  refine ⟨h₁, ?_⟩
  have hd := (h T ht _ (squareDifference_symm A)).1
  have he' (v : checkerGroup) :
      secondJet T A v = secondJet T (symPart A) v +
        (1 / 2 : ℝ) * firstJet T (squareDifference A) v := by
    rw [secondJet_eq ht, secondJet_eq ht, firstJet_eq ht, squareDifference_inner, symPart_inner]
    ring
  rw [tsum_congr he', (secondJet_summable ht _).tsum_add
    ((firstJet_summable ht _).mul_left (1 / 2 : ℝ)), tsum_mul_left, e₂_symPart]
  linarith only [hd, h₂]

end FourierGaps
