-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.RowAverage
public import FourierGaps.SampleJet
public import FourierGaps.SampleParallelogram
public import FourierGaps.SampleSymmetry

/-!
# The signed row comparison for sampled fields
Version 1.00. After the Taylor expansion and reflection bounds only the cell
volume inequality is needed for the complete row estimate.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical

theorem sample_expansion :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ {X : Config} {θ : ℝ} (A : Atlas X θ)
      (P : Presentation X), X.HalfDensity →
      Summable ((A.data P).taylor (P.strain θ) T) ∧
      |(∑' v, (A.data P).taylor (P.strain θ) T v) - P.signedExcess T| ≤
        C * (θ * P.strain θ + P.badMass θ) := by
  obtain ⟨B,hB,hb⟩ := increment_cost
  obtain ⟨K,hK,hk⟩ := Atlas.jet_bound
  let W := ∑' v : L, decayWeight v.val
  have hW : 0 ≤ W := tsum_nonneg fun _ => (decay_pos _).le
  refine ⟨K * W + B, by positivity, ?_⟩
  intro T ht X θ A P hd
  let m := θ * P.strain θ + P.badMass θ
  let f := (A.data P).taylor (P.strain θ) T
  let g := A.incrementRow P T
  have h (v : L) : ‖f v - g v‖ ≤ K * m * decayWeight v.val := by
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hk T ht A P hd v
  have hs : Summable g := (A.increment_sum P hd ht).1
  have hw := summable_decay.mul_left (K * m)
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hw
  have hf : Summable f := by
    simpa only [sub_add_cancel] using (Summable.of_norm hn).add hs
  refine ⟨hf, (abs_sub_le (∑' v, f v) (∑' v, g v) (P.signedExcess T)).trans ?_⟩
  have he : |(∑' v, f v) - ∑' v, g v| ≤ K * m * W := by
    rw [← hf.tsum_sub hs, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum h hw).trans_eq ?_)
    exact tsum_mul_left
  exact (add_le_add he (hb T ht A P hd)).trans_eq (by dsimp only [m]; ring)

/-- The sampled version of (7), setting each displacement with a missing link to zero. -/
def SampleVolume : Prop :=
  ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ θ, 0 < θ → θ ≤ η →
    ∀ {X : Config} (A : Atlas X θ) (P : Presentation X), X.HalfDensity → A.Periodic P →
      24 * A.changeSq P (plusEnd 1) ≤ P.strain θ * observeD plusEnd minusEnd (A.field P) +
        C * (θ * P.strain θ + P.badMass θ)

theorem rows_from_volume (hv : SampleVolume) : RowComparison sampledCharts := by
  obtain ⟨B,hB,h⟩ := sample_expansion
  obtain ⟨C,η,hC,hη,vol⟩ := hv
  let K : ℝ := B + C + 10 ^ 70
  refine ⟨K, min η (1/1000000000), T₀, 12, by unfold K; positivity, by positivity, le_rfl, ?_⟩
  intro θ hθ hs T ht X P hd
  obtain ⟨hu,hw⟩ := le_min_iff.mp hs
  obtain ⟨A,ha,he⟩ := sampledCharts_eq P hd hθ hw
  have hm := add_nonneg (mul_nonneg hθ.le (P.strain_nonneg θ)) (P.badMass_nonneg θ)
  rw [he]
  refine ⟨A.data_zero P, A.data_roots P, A.data_symmetry P, ?_, ?_, ?_⟩
  · exact (vol θ hθ hu A P hd ha).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (by unfold K; linarith : C ≤ K) hm) _)
  · intro R hr w u hw' hu' hwR huR
    exact (Atlas.parallelogram ha hd R hr w u hw' hu' hwR huR).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by unfold K; linarith : 10 ^ 70 ≤ K) (by positivity)) hm)
  · have he' := (abs_le.mp (h T ht A P hd).2).2
    linarith only [he', mul_le_mul_of_nonneg_right (by unfold K; linarith : B ≤ K) hm]

end FourierGaps
