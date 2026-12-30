-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Cutoffs

/-!
# From the weighted error to Schwartz pairings
Version 1.00. A scaled quadratic inequality gives convergence for each fixed test.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality MeasureTheory Filter Real FourierTransform
open scoped Topology SchwartzMap

theorem weighted_test (g : 𝓢(E4, ℂ)) :
    Integrable (fun x : E4 => (1 + ‖x‖) ^ 8 * ‖g x‖ ^ 2) volume := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (8, 0)) le_rfl le_rfl g
  let C : ℝ := 2 ^ 8 * ((Finset.Iic (8, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) g
  refine (g.integrable.norm.const_mul C).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (show Continuous (fun x : E4 => (1 + ‖x‖) ^ 8 * ‖g x‖ ^ 2) by fun_prop).aestronglyMeasurable
  · have hx := h x
    simp only [norm_iteratedFDeriv_zero] at hx
    rw [Real.norm_of_nonneg (by positivity), sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

def discrepancy (φ : Probe) (X : Config) (x : E4) : ℂ :=
  (∑' j : X.Site, (𝓕 φ.test) (x - X.pos j)) - (1 / 2 : ℂ) * φ.test 0

theorem error_integrable {X : Config} (P : Presentation X) (φ : Probe)
    (hm : 0 < P.size) (hv : volume.real (latticeFundDomain P.basis) = 2 * (P.size : ℝ)) :
    Integrable (fun x => (1 + ‖x‖)⁻¹ ^ 8 * ‖discrepancy φ X x‖ ^ 2) volume := by
  obtain ⟨A, _, h⟩ := probe_series P hm hv φ
  let a : P.modes → ℂ := fun ξ => 1 / 2 * φ.test ξ.val * star (P.amplitude ξ.val)
  have he (x : E4) : discrepancy φ X x =
      ∑ ξ ∈ A, a ξ * reverseWave x ξ.val := by
    simpa [discrepancy, a, reverseWave] using h x 0
  have hc : Continuous (discrepancy φ X) := by
    rw [funext he]
    unfold reverseWave
    fun_prop
  refine (spatial_weight_integrable.mul_const ((∑ ξ ∈ A, ‖a ξ‖) ^ 2)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    fun_prop (disch := intro x; positivity)
  · filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [he]
    exact (norm_sum_le _ _).trans (by simp [reverseWave_norm])

private theorem scaled_young (x y w t : ℝ) (hw : 0 < w) (ht : 0 < t) :
    x * y ≤ t⁻¹ * (w⁻¹ * x ^ 2) + t * (w * y ^ 2) := by
  field_simp
  nlinarith [sq_nonneg (x - t*w*y), sq_nonneg x, sq_nonneg (t*w*y)]

theorem pairing_limit {f : ℕ → E4 → ℂ} (g : 𝓢(E4, ℂ))
    (hi : ∀ n, Integrable (fun x => (1 + ‖x‖)⁻¹ ^ 8 * ‖f n x‖ ^ 2) volume)
    (hz : Tendsto (fun n => ∫ x : E4, (1 + ‖x‖)⁻¹ ^ 8 * ‖f n x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * g x) atTop (𝓝 0) := by
  let C := ∫ x : E4, (1 + ‖x‖) ^ 8 * ‖g x‖ ^ 2
  have hc : 0 ≤ C := integral_nonneg fun _ => by positivity
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let t := ε / 2 / (C + 1)
  have ht : 0 < t := by unfold t; positivity
  have htc : t * C < ε / 2 := by
    have he : t * (C + 1) = ε / 2 := div_mul_cancel₀ _ (by positivity)
    linarith
  have hlim := hz.const_mul t⁻¹
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [dist_zero_right]
  by_cases hfg : Integrable (fun x => f n x * g x) volume
  · refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hb := (hi n).const_mul t⁻¹
    have ha := (weighted_test g).const_mul t
    have he := integral_mono hfg.norm (hb.add ha) (fun x => by
      simp only [Pi.add_apply, norm_mul, inv_pow]
      exact scaled_young _ _ _ _ (by positivity) ht)
    simp only [Pi.add_apply, integral_add hb ha, integral_const_mul] at he
    exact he.trans_lt ((add_lt_add hn htc).trans_eq (add_halves ε))
  · rw [integral_undef hfg, norm_zero]
    exact hε

end FourierGaps
