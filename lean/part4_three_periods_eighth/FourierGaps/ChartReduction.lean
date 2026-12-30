-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.RowRemainder
public import FourierGaps.FormBound
public import FourierGaps.CellMagnitude
public import FourierGaps.FiniteLimit

/-!
# From the finite chart estimates to the signed inequality
Version 1.10. Sum the reflection errors and apply the pressure inequality before
taking the compactness limit. The same field is used in the two finite estimates.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter
open scoped Topology Classical

theorem bounded_form {C : ℝ} (hc : 0 < C) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D : ChartData), FieldBound D.V C k → ∀ T ≥ T₀,
      -K ≤ energyForm T D.V := by
  obtain ⟨B, hb, h⟩ := bounded_series hc k
  obtain ⟨A, ha, h'⟩ := cell_magnitude C k hc
  have hp := M_aux_pos
  refine ⟨B + (M_aux + 1) * (A / 24), by positivity, ?_⟩
  intro D hd T ht
  have hs := (abs_le.mp (h D hd T ht).2).1
  obtain ⟨hl, hu⟩ := pressure_bounds ht
  have hm := (abs_le.mp (h' D.V hd)).2
  have hm' := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ pStar T)
  have hq := mul_le_mul_of_nonneg_right hu ha.le
  unfold energyForm strainForm
  linarith

/-- The difference between the two rows is exactly the sum of the
weighted parallelogram errors. -/
theorem taylor_sub (D : ChartData) (S T : ℝ) (ht : T₀ ≤ T)
    (hs : Summable (strainTerm T D.V)) (he : Summable (rowResidual D S T)) :
    (∑' v, D.taylor S T v) - (S * (∑' v, strainTerm T D.V v) - pStar T * D.root) =
    ∑' v, rowResidual D S T v := by
  have h (v : L) : D.taylor S T v =
      S * strainTerm T D.V v + ‖v.val‖ ^ 2 / 2 * slopeCoeff T v * D.root + rowResidual D S T v := by
    unfold ChartData.taylor rowResidual strainTerm
    ring
  have h₁ := hs.mul_left S
  have h₂ := (pressure_summable ht).mul_right D.root
  rw [tsum_congr h, (h₁.add h₂).tsum_add he, h₁.tsum_add h₂,
    tsum_mul_left, tsum_mul_right, pressure_sum ht]
  ring

theorem chart_lower {C A : ℝ} (hC : 0 < C) (hA : 0 < A) (k m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D : ChartData) (S b θ T E : ℝ), 0 ≤ S → 0 ≤ b → 0 ≤ θ →
      T₀ ≤ T → FieldBound D.V C k → D.Rows S b θ A m T E →
      S * energyForm T D.V - K * (θ * S + b) ≤ E := by
  obtain ⟨K, hk, h⟩ := row_remainder hA m
  obtain ⟨_, _, hs⟩ := bounded_series hC k
  have hp := M_aux_pos
  refine ⟨K + (M_aux + 2) * A, by positivity, ?_⟩
  intro D S b θ T E hS hb hθ ht hf hr
  obtain ⟨he, hl⟩ := h D S b θ T E (add_nonneg (mul_nonneg hθ hS) hb) ht hr
  apply signed_taylor_lower ht hA hk hS hb hθ hr
  rw [taylor_sub D S T ht (hs D hf T ht).1 he]
  exact hl

theorem rough_from_charts {F : ChartFamily} (hm : MomentConstruction F)
    (hr : RowComparison F) : PreliminaryBound := by
  obtain ⟨C, η, k, W, hc, hη, h⟩ := hm
  obtain ⟨A, ε, T₁, m, ha, hε, ht₁, hw⟩ := hr
  obtain ⟨B, hb, hu⟩ := bounded_form hc k
  obtain ⟨K, hk, hl⟩ := chart_lower hc ha k m
  refine ⟨B + K, min 1 (min η ε), T₁, by positivity, by positivity, ht₁, ?_⟩
  intro θ hθ ht T hT X P hd
  obtain ⟨h1, ht'⟩ := le_min_iff.mp ht
  obtain ⟨h2, h3⟩ := le_min_iff.mp ht'
  have hf := (h θ hθ h2 X P hd).growth
  have hs := P.strain_nonneg θ
  have hb' := P.badMass_nonneg θ
  have he := hu _ hf T (ht₁.trans hT)
  refine le_trans ?_ (hl _ _ _ _ _ _ hs hb' hθ.le (ht₁.trans hT) hf (hw θ hθ h3 T hT X P hd))
  linarith only [mul_le_mul_of_nonneg_left he hs, mul_nonneg hb.le hb',
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hs h1) hk.le]

theorem positive_from_charts {F : ChartFamily} (hm : MomentConstruction F)
    (hr : RowComparison F) : PositiveStrainLimit := by
  obtain ⟨C, η, k, W, hc, hη, h⟩ := hm
  obtain ⟨A, ε, T₁, m, ha, hε, ht₁, hw⟩ := hr
  obtain ⟨K, hk, hl⟩ := chart_lower hc ha k m
  intro X P θ T hd hθ ht hT hs hb
  let D (n : ℕ) := F (X n) (P n) (θ n)
  let S (n : ℕ) := (P n).strain (θ n)
  let b (n : ℕ) := (P n).badMass (θ n)
  have hm' : ∀ᶠ n in atTop, (D n).Moments (S n) (b n) (θ n) C k W := by
    filter_upwards [ht.eventually (gt_mem_nhds hη)] with n hn
    exact h _ (hθ n) hn.le _ _ (hd n)
  obtain ⟨c, hc', hlow⟩ := finite_limit D S b θ T hc hs ht hb hT hm'
  have herr : Tendsto (fun n => K * (θ n + b n / S n)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (ht.add hb).const_mul K
  refine ⟨c / 2, half_pos hc', ?_⟩
  filter_upwards [hlow, hm', ht.eventually (gt_mem_nhds hε), hT.eventually (eventually_ge_atTop T₁),
    herr.eventually (gt_mem_nhds (half_pos hc'))] with n hn hmn htn hTn hen
  have hsn : 0 < S n := hs n
  have he := mul_le_mul_of_nonneg_right hen.le hsn.le
  rw [mul_assoc K, add_mul, div_mul_cancel₀ _ hsn.ne'] at he
  have hw' := hw _ (hθ n) htn.le _ hTn _ (P n) (hd n)
  change _ * S n ≤ _
  refine le_trans ?_ (hl (D n) (S n) (b n) (θ n) (T n) _ hsn.le
    ((P n).badMass_nonneg _) (hθ n).le (ht₁.trans hTn) hmn.growth hw')
  linarith only [he, mul_le_mul_of_nonneg_left hn hsn.le]

end FourierGaps
