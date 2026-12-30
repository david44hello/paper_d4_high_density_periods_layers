-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.JointMoments

/-!
# Uniformity in the reciprocal parameter
Version 1.00. Compare the sequence and its limit at exactly the same kernel at each index.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter
open scoped Topology InnerProductSpace Classical

theorem variable_weight_limit {T : ℕ → ℝ} (ht : ∀ᶠ n in atTop, T₀ ≤ T n)
    {B : ℝ} {m : ℕ} (hb : 0 ≤ B) {f g : ℕ → L → ℝ}
    (h : ∀ n, PolynomialData (f n) (g n) B m)
    {p q : L → ℝ} (hp : PolynomialData p q B m)
    (hf : ∀ v, Tendsto (fun n => f n v) atTop (𝓝 (p v)))
    (hg : ∀ v, Tendsto (fun n => g n v) atTop (𝓝 (q v))) :
    Tendsto (fun n => (∑' v, weightedData (T n) (f n) (g n) v) -
      (∑' v, weightedData (T n) p q v)) atTop (𝓝 0) := by
  let E (n : ℕ) (v : L) :=
    weightedData (T n) (f n) (g n) v - weightedData (T n) p q v
  obtain ⟨C, hc, hu⟩ := weighted_bound m
  obtain ⟨D, hd, hd'⟩ := weighted_bound 0
  have hlim (v : L) : Tendsto (fun n => E n v) atTop (𝓝 0) := by
    let a (n : ℕ) := |f n v - p v| + |g n v - q v|
    have ha : Tendsto a atTop (𝓝 0) := by
      simpa using ((hf v).sub_const (p v)).abs.add ((hg v).sub_const (q v)).abs
    have hzero := (ha.mul_const D).mul_const (decayWeight v.val)
    rw [zero_mul, zero_mul] at hzero
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [ht] with n hn
    have he : E n v = weightedData (T n) (fun _ => f n v - p v)
        (fun _ => g n v - q v) v := by unfold E weightedData; ring
    rw [he]
    exact hd' _ hn (B := a n) (fun _ => by rw [pow_zero, mul_one])
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) v
  have hsum : Tendsto (fun n => ∑' v, E n v) atTop (𝓝 (∑' _v : L, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (summable_decay.mul_left (2 * (B * C))) hlim ?_
    filter_upwards [ht] with n hn v
    exact (norm_sub_le _ _).trans ((add_le_add (hu _ hn (h n) hb v)
      (hu _ hn hp hb v)).trans_eq (by ring))
  rw [tsum_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [ht] with n hn
  exact (weighted_summable hb (h n) hn).tsum_sub (weighted_summable hb hp hn)

theorem varying_pressure {T d : ℕ → ℝ} {a : ℝ}
    (ht : ∀ᶠ n in atTop, T₀ ≤ T n) (hd : Tendsto d atTop (𝓝 a)) :
    Tendsto (fun n => pStar (T n) * (d n / 24) - pStar (T n) * (a / 24))
      atTop (𝓝 0) := by
  have hzero := (((hd.div_const 24).sub_const (a / 24)).abs).const_mul (M_aux + 1)
  rw [sub_self, abs_zero, mul_zero] at hzero
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [ht] with n hn
  obtain ⟨hlo, hh⟩ := pressure_bounds hn
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ pStar (T n))]
  exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)

variable {G : ℕ → Type} [∀ n, NormedAddCommGroup (G n)] [∀ n, InnerProductSpace ℝ (G n)]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : ∀ n, Field4 L (G n)} {V : Field4 L H}

theorem GramConverges.energy {T : ℕ → ℝ} (h : GramConverges U V)
    (ht : ∀ᶠ n in atTop, T₀ ≤ T n)
    {C : ℝ} {k : ℕ} (hc : 0 < C) (hb : ∀ n, FieldBound (U n) C k)
    (hv : FieldBound V C k) :
    Tendsto (fun n => energyForm (T n) (U n) - energyForm (T n) V) atTop (𝓝 0) := by
  obtain ⟨B, m, hB, hg⟩ := term_growth C k hc
  have hw := variable_weight_limit ht (m := m) hB.le
    (f := fun n => reflected (U n)) (g := fun n => longSq (U n))
    (fun n => hg _ (hb n)) (p := reflected V) (q := longSq V) (hg V hv) h.reflection h.long
  have hlim := hw.sub (varying_pressure ht h.cell)
  rw [sub_zero] at hlim
  exact hlim.congr fun n => sub_sub_sub_comm _ _ _ _

end FourierGaps
