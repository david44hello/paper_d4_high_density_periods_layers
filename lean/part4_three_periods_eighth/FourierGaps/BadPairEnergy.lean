-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.BadPairCount
public import FourierGaps.KernelMajorant
public import FourierGaps.PairMajorant

/-!
# Uniformly controlling all pairs with an invisible endpoint
Version 1.00. The comparison uses the centered subcube and an absolute radial majorant.
No independent separation assumption is imposed on the unmatched occurrences.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical

def Config.badInteraction (X : Config) (θ T : ℝ) (i j : X.Site) :=
  if ¬ X.Visible θ i ∨ ¬ X.Visible θ j then fStar T (X.pos j - X.pos i) else 0

theorem bad_pair_energy :
    ∃ K : ℝ, 0 < K ∧ ∀ T ≥ T₀, ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 10000000 →
    ∀ {X : Config} (P : Presentation X), X.HalfDensity →
      (∀ i : Fin P.size, Summable (X.badInteraction θ T (P.label (i,0)))) ∧
      P.siteMean (fun i => ∑' j, |X.badInteraction θ T i j|) ≤ K * P.badMass θ := by
  obtain ⟨W, hw, hs, ht⟩ := signed_majorant
  let M := ∑' n : ℕ, W n * (8 * (n : ℝ) + 1) ^ 4
  have hm : 0 ≤ M := tsum_nonneg fun n => mul_nonneg (hw n) (by positivity)
  refine ⟨M * 64 + 1, by positivity, ?_⟩
  intro T hT θ hθ hsmall X P hd
  let F (i : Fin P.size) := X.badInteraction θ T (P.label (i,0))
  let B (n : ℕ) (i : Fin P.size) := X.badPair θ n (P.label (i,0))
  have hb := P.badMass_nonneg θ
  have hn : 0 < (P.size : ℝ) := by exact_mod_cast P.size_pos hd
  have hmajor (i : Fin P.size) (j : X.Site) :
      |F i j| ≤ ∑' n, W n * B n i j := by
    by_cases h : ¬ X.Visible θ (P.label (i,0)) ∨ ¬ X.Visible θ j
    · simp only [F, Config.badInteraction, B, Config.badPair, h, ite_true,
        and_true, mul_ite, mul_one, mul_zero]
      rw [dist_comm, dist_eq_norm]
      exact ht T hT _
    · simp [F, B, Config.badInteraction, Config.badPair, h]
  obtain ⟨hi, he⟩ := pair_majorant F B W (64 * P.badMass θ * P.size) hw hs
    (fun _ _ _ => by unfold B Config.badPair; split <;> simp)
    (fun n i => X.badPair_summable θ n _) (fun n =>
      P.bad_pair_count hd hθ hsmall (Nat.cast_nonneg n)) hmajor
  refine ⟨hi, ?_⟩
  rw [Presentation.siteMean, inv_mul_le_iff₀ hn]
  refine he.trans ?_
  exact (show M * (64 * P.badMass θ * P.size) ≤ (P.size : ℝ) * ((M * 64 + 1) * P.badMass θ)
    by linarith only [mul_nonneg hn.le hb])

end FourierGaps
