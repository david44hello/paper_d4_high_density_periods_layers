-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.BadPairs
public import FourierGaps.MassBound
/-!
# Pair counts near the unmatched sites
Version 1.00. Sum the multiplicity ratios in both directions by translation invariance.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Presentation
open D4GaussianOptimality
open scoped Classical
variable {X : Config}

theorem charge_shift (P : Presentation X) (θ R : ℝ)
    (i j : Fin P.size) (m n : Fin 4 → ℤ) :
    X.charge θ R (P.label (i,m)) (P.label (j,n)) =
      X.charge θ R (P.label (i,0)) (P.label (j,n-m)) := by
  obtain ⟨e, he, he'⟩ := P.perm_shift m
  have hdist : dist (X.pos (P.label (i,m))) (X.pos (P.label (j,n))) =
      dist (X.pos (P.label (i,0))) (X.pos (P.label (j,n-m))) := by
    have h : dist (X.pos (e (P.label (i,0)))) (X.pos (e (P.label (j,n-m)))) = _ :=
      (congrArg₂ dist (he _) (he _)).trans (dist_add_right _ _ _)
    rw [he', he', zero_add, sub_add_cancel] at h
    exact h
  simp only [Config.charge, hdist, Config.recip, P.visible_shift θ j n, P.visible_shift θ j (n-m),
    P.mass_shift θ i m, P.mass_shift θ j n, P.mass_shift θ j (n-m)]

theorem bad_pair_count (P : Presentation X) (hd : X.HalfDensity)
    {θ R : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000) (hr : 0 ≤ R) :
    (∑ i : Fin P.size, ∑' j, X.badPair θ R (P.label (i,0)) j) ≤
      (8 * R + 1) ^ 4 * (64 * P.badMass θ * P.size) := by
  obtain ⟨hrev, heq⟩ := P.transport (X.charge θ R) (P.charge_shift θ R)
    (fun i => X.charge_summable θ R _)
  have hcount : (∑ i : Fin P.size, X.mass θ (P.label (i,0))) ≤ 32 * P.badMass θ * P.size := by
    have hp : 0 < (P.size : ℝ) := by exact_mod_cast P.size_pos hd
    have h := P.cluster_mass_le hd θ
    rw [siteMean, inv_mul_le_iff₀ hp, mul_comm (P.size : ℝ)] at h
    exact h
  have hout : (∑ i : Fin P.size, ∑' j, X.charge θ R (P.label (i,0)) j) ≤
      32 * P.badMass θ * P.size * (8 * R + 1) ^ 4 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcount (by positivity))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun _ _ => Config.charge_le hθ hs hr _
  calc
    _ ≤ ∑ i : Fin P.size, ((∑' j, X.charge θ R (P.label (i,0)) j) +
        ∑' j, X.charge θ R j (P.label (i,0))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hfor := X.charge_summable θ R (P.label (i,0))
      rw [← hfor.tsum_add (hrev i)]
      exact (X.badPair_summable θ R _).tsum_le_tsum (X.badPair_le θ R _) (hfor.add (hrev i))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← heq]
      linarith only [hout]

end FourierGaps.Presentation
