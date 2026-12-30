-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FiniteDefect
public import FourierGaps.Selection
public import FourierGaps.GoodOpen

/-!
# Finiteness and integrability of the translated cell statistics
Version 1.00. On a bounded set of translations only a fixed finite list can contribute.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality MeasureTheory
open scoped Classical

theorem originCube_measurable : MeasurableSet originCube := by
  have he : originCube = ⋂ i, {x : E4 | x i ∈ Set.Ico (0 : ℝ) 1} := by
    ext x
    simp [originCube, Set.mem_Ico]
  rw [he]
  exact MeasurableSet.iInter (fun i => measurableSet_Ico.preimage
    (show Continuous (fun x : E4 => x i) by fun_prop).measurable)

theorem originCube_norm {x : E4} (hx : x ∈ originCube) : ‖x‖ ≤ 2 := by
  have hsq : ‖x‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      (∑ i, ‖x i‖ ^ 2) ≤ ∑ _i : Fin 4, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : 0 ≤ x i ∧ x i < 1 := hx i
        rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
        nlinarith
      _ = 4 := by norm_num
  nlinarith [norm_nonneg x]

theorem Config.strainAt_translate (X : Config) (t : E4) (i : X.Site) :
    (X.translate t).strainAt i = X.strainAt i := by
  simp only [strainAt, nearest, translate, dist_add_right]
  rfl

def Config.cellSum (X : Config) (A : Finset X.Site) (w : X.Site → ℝ) (t : E4) : ℝ :=
  ∑ i ∈ A, if X.pos i + t ∈ originCube then w i else 0

theorem Config.cellSum_measurable (X : Config) (A : Finset X.Site) (w : X.Site → ℝ) :
    Measurable (X.cellSum A w) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite (originCube_measurable.preimage
    (measurable_const.add measurable_id)) measurable_const measurable_const

theorem Config.cellSum_norm (X : Config) (A : Finset X.Site) (w : X.Site → ℝ) (t : E4) :
    ‖X.cellSum A w t‖ ≤ ∑ i ∈ A, ‖w i‖ := by
  unfold cellSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split <;> simp

theorem Config.in_window (X : Config) {R : ℝ} {t : E4} (ht : ‖t‖ ≤ R) {i : X.Site}
    (hi : X.pos i + t ∈ originCube) : i ∈ X.window (R + 3) := by
  apply mem_window.mpr
  have h := norm_sub_le (X.pos i + t) t
  rw [add_sub_cancel_right] at h
  linarith [originCube_norm hi]

theorem Config.population_eq (X : Config) {R : ℝ} {t : E4} (ht : ‖t‖ ≤ R) :
    ((X.translate t).population : ℝ) = X.cellSum (X.window (R + 3)) (fun _ => 1) t := by
  have he : {i | X.pos i + t ∈ originCube} =
      ↑((X.window (R + 3)).filter (fun i => X.pos i + t ∈ originCube)) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h => ⟨X.in_window ht h, h⟩, And.right⟩
  change ({i | X.pos i + t ∈ originCube}.ncard : ℝ) = _
  rw [he, Set.ncard_coe_finset, cellSum, ← Finset.sum_filter]
  simp

theorem Config.strain_eq (X : Config) {R : ℝ} {t : E4} (ht : ‖t‖ ≤ R) (θ : ℝ) :
    (X.translate t).strain θ =
      if (X.translate t).Good θ then 2 * X.cellSum (X.window (R + 3)) X.strainAt t else 0 := by
  unfold strain
  split
  · congr 1
    change (∑' i : X.Site, if X.pos i + t ∈ originCube then
      (X.translate t).strainAt i else 0) = _
    simp only [strainAt_translate]
    refine tsum_eq_sum (s := X.window (R + 3)) (fun i hi => ?_)
    exact ite_eq_right (fun h => hi (X.in_window ht h))
  · simp_all

private theorem on_cell {b : Fin 4 → E4} (f : E4 → ℝ)
    (g : E4 → ℝ) (hg : Measurable g) (M : ℝ) (hm : ∀ t, ‖g t‖ ≤ M)
    (he : ∀ t, ‖t‖ ≤ ∑ i, ‖b i‖ → f t = g t) :
    IntegrableOn f (latticeFundDomain b) volume := by
  let B := Metric.closedBall (0 : E4) (∑ i, ‖b i‖)
  have hM : IntegrableOn (fun _ : E4 => M) B volume :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have hI : IntegrableOn g B volume :=
    Integrable.mono' hM hg.aestronglyMeasurable (Filter.Eventually.of_forall hm)
  have hI' : IntegrableOn f B volume := hI.congr_fun (by
    intro t ht
    exact (he t (by simpa [B] using ht)).symm) measurableSet_closedBall
  apply hI'.mono_set
  rintro t ⟨a, ha, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (ha i).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha i).2.le

theorem defect_integrable (X : Config) (θ : ℝ) (b : Fin 4 → E4) :
    IntegrableOn (fun t => (X.translate t).defect θ) (latticeFundDomain b) volume := by
  let A := X.window ((∑ i, ‖b i‖) + 3)
  let w : X.Site → ℝ := fun _ => 1
  let g := fun t => if (X.translate t).Good θ then (0 : ℝ) else 1 + (X.cellSum A w t) ^ 2
  refine on_cell _ g ?_ (1 + (∑ i ∈ A, ‖w i‖) ^ 2) ?_ ?_
  · exact Measurable.ite (open_good X θ).measurableSet measurable_const
      (measurable_const.add ((X.cellSum_measurable A w).pow_const 2))
  · intro t
    unfold g
    split
    · rw [norm_zero]; positivity
    · rw [Real.norm_of_nonneg (by positivity)]
      have h := pow_le_pow_left₀ (norm_nonneg _) (X.cellSum_norm A w t) 2
      simpa [Real.norm_eq_abs, sq_abs] using h
  · intro t ht
    rw [Config.defect, X.population_eq ht]

theorem strain_integrable (X : Config) (θ : ℝ) (b : Fin 4 → E4) :
    IntegrableOn (fun t => (X.translate t).strain θ) (latticeFundDomain b) volume := by
  let A := X.window ((∑ i, ‖b i‖) + 3)
  let g := fun t => if (X.translate t).Good θ then 2 * X.cellSum A X.strainAt t else 0
  refine on_cell _ g ?_ (2 * ∑ i ∈ A, ‖X.strainAt i‖) ?_ (fun t ht => X.strain_eq ht θ)
  · exact Measurable.ite (open_good X θ).measurableSet
      (measurable_const.mul (X.cellSum_measurable A X.strainAt)) measurable_const
  · intro t
    unfold g
    split
    · rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (X.cellSum_norm _ _ t) (by norm_num)
    · rw [norm_zero]; positivity

end FourierGaps
