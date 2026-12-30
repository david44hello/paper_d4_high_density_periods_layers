-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Frequency
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted Parseval identity for finite families
Version 1.00. Orthogonality in the translation variable and an integrable majorant in space.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open Filter MeasureTheory D4GaussianOptimality Real
open scoped ComplexConjugate Classical

theorem spatial_weight_integrable :
    Integrable (fun x : E4 => (1 + ‖x‖)⁻¹ ^ 8) volume := by
  have h : Integrable (fun x : E4 => (1 + ‖x‖) ^ (-(8 : ℝ))) volume :=
    integrable_one_add_norm (by norm_num [finrank_euclideanSpace_fin])
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖), inv_pow]
  norm_cast

theorem finite_parseval {ι : Type} [DecidableEq ι] (μ : Measure E4) [IsFiniteMeasure μ]
    (A : Finset ι) (e : ι → E4 → ℂ)
    (horth : ∀ i j, Integrable (fun t => e i t * star (e j t)) μ ∧
      (∫ t, e i t * star (e j t) ∂μ) = if i = j then 1 else 0) (c : ι → ℂ) :
    (∫ t, ‖∑ i ∈ A, c i * e i t‖ ^ 2 ∂μ) = ∑ i ∈ A, ‖c i‖ ^ 2 := by
  let f : ι → ι → E4 → ℂ := fun i j t =>
    (c i * star (c j)) * (e i t * star (e j t))
  have he (t : E4) : ((‖∑ i ∈ A, c i * e i t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ A, ∑ j ∈ A, f i j t := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [f, Complex.star_def]
    ring
  have hf (i j : ι) : Integrable (f i j) μ := (horth i j).1.const_mul _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_finsetSum A (fun i _ => integrable_finsetSum A (fun j _ => hf i j))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum A (fun j _ => hf i j)]
  simp only [f, integral_const_mul, fun j => (horth i j).2]
  simp [mul_ite, hi, Complex.mul_conj']

theorem weighted_parseval {ι : Type} [DecidableEq ι] (μ : Measure E4) [IsFiniteMeasure μ]
    (A : Finset ι) (e : ι → E4 → ℂ) (he : ∀ i, Continuous (e i))
    (hu : ∀ i t, ‖e i t‖ = 1)
    (ho : ∀ i j, (∫ t, e i t * star (e j t) ∂μ) = if i = j then 1 else 0)
    (c : ι → E4 → ℂ) (hc : ∀ i, Continuous (c i))
    (b : ι → ℝ) (hb : ∀ i x, ‖c i x‖ = b i) :
    let E := fun t => ∫ x : E4, (1 + ‖x‖)⁻¹ ^ 8 * ‖∑ i ∈ A, c i x * e i t‖ ^ 2
    Integrable E μ ∧ (∫ t, E t ∂μ) = weight * ∑ i ∈ A, b i ^ 2 := by
  let g : E4 → E4 → ℝ :=
    fun t x => (1 + ‖x‖)⁻¹ ^ 8 * ‖∑ i ∈ A, c i x * e i t‖ ^ 2
  have hi (i j : ι) : Integrable (fun t => e i t * star (e j t)) μ := by
    refine (integrable_const (μ := μ) (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall ?_)
    · exact ((he i).mul (he j).star).aestronglyMeasurable
    · intro t
      simp [hu]
  have hint : Integrable (Function.uncurry g) (μ.prod volume) := by
    refine ((spatial_weight_integrable.comp_snd μ).mul_const ((∑ i ∈ A, b i) ^ 2)).mono' ?_ ?_
    · have hgc : Continuous (Function.uncurry g) := by
        unfold Function.uncurry g
        fun_prop (disch := intro x; positivity)
      exact hgc.aestronglyMeasurable
    · filter_upwards with p
      have hsum : ‖∑ i ∈ A, c i p.2 * e i p.1‖ ≤ ∑ i ∈ A, b i := by
        refine (norm_sum_le _ _).trans ?_
        simp [hb, hu]
      simp only [Function.uncurry, g]
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsum 2) (by positivity)
  refine ⟨hint.integral_prod_left, ?_⟩
  change (∫ t, ∫ x, g t x ∂volume ∂μ) = _
  rw [integral_integral_swap hint, weight, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [g]
  rw [integral_const_mul, finite_parseval μ A e (fun i j => ⟨hi i j, ho i j⟩)
    (fun i => c i x)]
  simp only [hb]

end FourierGaps
