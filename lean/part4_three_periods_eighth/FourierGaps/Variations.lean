-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Tactic

/-!
# First and second variations
Version 1.00. Read both coefficients from a quadratic lower bound at a minimum.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open Filter
open scoped Topology

theorem coefficients_at_min {f : ℝ → ℝ} {a b c : ℝ}
    (h : Tendsto (fun t => (f t - f 0 - t * a) / t ^ 2) (𝓝[≠] 0) (𝓝 b))
    (hg : ∀ᶠ t in 𝓝 (0 : ℝ), c * t ^ 2 ≤ f t - f 0) :
    a = 0 ∧ c ≤ b := by
  have hmin : IsLocalMin (fun t => f t - c * t ^ 2) 0 := by
    filter_upwards [hg] with t ht
    linarith
  have ha : a = 0 := by
    apply hmin.hasDerivAt_eq_zero
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    have hi : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have ht := ((h.sub_const c).mul hi).add_const a
    rw [mul_zero, zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    simp only [zero_add, smul_eq_mul]
    field_simp
    ring
  refine ⟨ha, ge_of_tendsto h ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hg] with t ht hgt
  change t ≠ 0 at ht
  rw [ha, mul_zero, sub_zero, le_div_iff₀ (sq_pos_of_ne_zero ht)]
  exact hgt

theorem combine_variations {f g : ℝ → ℝ} {a b c p u v : ℝ}
    (hf : Tendsto (fun t => (f t - f 0 - t * a) / t ^ 2) (𝓝[≠] 0) (𝓝 b))
    (hg : Tendsto (fun t => (g t - g 0 - t * u) / t ^ 2) (𝓝[≠] 0) (𝓝 v))
    (hh : ∀ᶠ t in 𝓝 (0 : ℝ), c * t ^ 2 ≤ f t - f 0 + p * (g t - g 0)) :
    a + p * u = 0 ∧ c ≤ b + p * v := by
  apply coefficients_at_min (f := fun t => f t + p * g t)
  · exact (hf.add (hg.const_mul p)).congr fun _ => by ring
  · filter_upwards [hh] with t ht
    exact ht.trans_eq (by ring)

/-- A majorant for the cubic error allows the quadratic expansion to be summed
term by term, without differentiating an infinite series. -/
theorem series_quadratic {ι : Type} (F : ℝ → ι → ℝ) (A B K : ι → ℝ)
    (hF : Summable (F 0)) (ha : Summable A) (hb : Summable B) (hk : Summable K)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v,
      |F t v - F 0 v - t * A v - t ^ 2 * B v| ≤ |t| ^ 3 * K v) :
    Tendsto (fun t : ℝ => ((∑' v, F t v) - (∑' v, F 0 v) - t * ∑' v, A v) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (∑' v, B v)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun t : ℝ => |t| * ∑' v, K v) (𝓝[≠] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hi.abs.mul_const (∑' v, K v)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds he] with t ht herr
  change t ≠ 0 at ht
  let r (v : ι) := F t v - F 0 v - t * A v - t ^ 2 * B v
  have hs : Summable r := Summable.of_norm_bounded (hk.mul_left (|t| ^ 3))
    (fun v => by rw [Real.norm_eq_abs]; exact herr v)
  have hsum := (((hs.hasSum.add (hb.mul_left (t ^ 2)).hasSum).add
    (ha.mul_left t).hasSum).add hF.hasSum)
  have htSum : (∑' v, F t v) = (∑' v, r v) + t ^ 2 * (∑' v, B v) +
      t * (∑' v, A v) + (∑' v, F 0 v) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact (hsum.congr_fun (g := F t) (fun v => by dsimp [r]; ring)).tsum_eq
  have hr : ‖∑' v, r v‖ ≤ |t| ^ 3 * (∑' v, K v) := by
    rw [← tsum_mul_left]
    have he' (v : ι) : ‖r v‖ ≤ |t| ^ 3 * K v := by rw [Real.norm_eq_abs]; exact herr v
    have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he' (hk.mul_left (|t| ^ 3))
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum he' (hk.mul_left _))
  rw [htSum, show ((∑' v, r v) + t ^ 2 * (∑' v, B v) + t * (∑' v, A v) +
      (∑' v, F 0 v) - (∑' v, F 0 v) - t * (∑' v, A v)) / t ^ 2 - (∑' v, B v) =
        (∑' v, r v) / t ^ 2 by field_simp; ring]
  rw [norm_div, norm_pow, Real.norm_eq_abs t, div_le_iff₀ (by positivity)]
  exact hr.trans_eq (by ring)

end FourierGaps
