-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ChartData

/-!
# A period-independent bound for the normalized series
Version 1.10. Polynomial growth of the displacement moments suffices for absolute convergence.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace

theorem bounded_series {C : ℝ} (hc : 0 < C) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D : ChartData), FieldBound D.V C k → ∀ T ≥ T₀,
      Summable (strainTerm T D.V) ∧ |∑' v, strainTerm T D.V v| ≤ K := by
  obtain ⟨B, m, hb, hg⟩ := term_growth C k hc
  obtain ⟨F, hf, h⟩ := weighted_bound m
  let w (v : L) := B * F * decayWeight v.val
  have hw : Summable w := summable_decay.mul_left _
  refine ⟨(∑' v, w v) + 1, add_pos_of_nonneg_of_pos
    (tsum_nonneg fun v => mul_nonneg (mul_pos hb hf).le (decay_pos v.val).le) one_pos, ?_⟩
  intro D hD T ht
  have hbound (v : L) : ‖strainTerm T D.V v‖ ≤ w v :=
    h T ht (f := reflected D.V) (g := longSq D.V) (hg D.V hD) hb.le v
  have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hw
  refine ⟨Summable.of_norm_bounded hw hbound, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum hbound hw).trans
    (le_add_of_nonneg_right zero_le_one))

theorem signed_taylor_lower {T C K S b θ E : ℝ} {D : ChartData} {k : ℕ}
    (ht : T₀ ≤ T) (hc : 0 < C) (_hk : 0 < K) (hs : 0 ≤ S) (hb : 0 ≤ b)
    (hθ : 0 ≤ θ) (hr : D.Rows S b θ C k T E)
    (he : |(∑' v, D.taylor S T v) -
      (S * (∑' v, strainTerm T D.V v) - pStar T * D.root)| ≤ K * (θ * S + b)) :
    S * energyForm T D.V - (K + (M_aux + 2) * C) * (θ * S + b) ≤ E := by
  obtain ⟨hlo, hhi⟩ := pressure_bounds ht
  have ha := mul_nonneg hθ hs
  have hp : 0 ≤ pStar T := by linarith
  have he' := (abs_le.mp he).1
  have hv := mul_le_mul_of_nonneg_left hr.volume hp
  have hc' := mul_le_mul_of_nonneg_right hhi
    (mul_nonneg hc.le (add_nonneg ha hb))
  have hpos := mul_nonneg hp (mul_nonneg hc.le (add_nonneg ha hb))
  unfold energyForm strainForm
  linarith only [hv, he', hr.expansion, hc', hpos]

end FourierGaps
