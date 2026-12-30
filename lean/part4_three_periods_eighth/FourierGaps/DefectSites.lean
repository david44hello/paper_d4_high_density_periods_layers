-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.MotifAverage
public import FourierGaps.Visible
public import FourierGaps.StarBounds

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory
open scoped Classical

variable {X : Config}

def Presentation.siteMean (P : Presentation X) (w : X.Site → ℝ) :=
  (P.size : ℝ)⁻¹ * ∑ i, w (P.label (i, 0))

theorem site_integrable_law (P : Presentation X) (f : E4 → ℝ)
    (hf : IntegrableOn f (latticeFundDomain P.basis) volume) :
    Integrable f P.law := by
  rw [Presentation.law]
  apply Integrable.smul_measure
  · exact hf
  · exact ENNReal.inv_ne_top.mpr P.volume_pos.ne'

/-- On a bad cube, the defect dominates the population and hence controls
the sum of any weights with a common nonnegative upper bound. -/
private theorem bad_site_sum (X : Config) (θ : ℝ) (t : E4)
    (hb : ¬ (X.translate t).Good θ) (w : X.Site → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (hw : ∀ i : X.Site, w i ≤ c) :
    (∑' i : X.Site, if X.pos i + t ∈ originCube then w i else 0) ≤
      c * (X.translate t).defect θ := by
  have ht : ‖t‖ ≤ ‖t‖ := le_rfl
  have hp : ((X.translate t).population : ℝ) ≤ (X.translate t).defect θ := by
    rw [Config.defect, ite_eq_right hb]
    nlinarith only [sq_nonneg (((X.translate t).population : ℝ) - 1 / 2)]
  calc
    _ = X.cellSum (X.window (‖t‖ + 3)) w t := by
      unfold Config.cellSum
      refine tsum_eq_sum (s := X.window (‖t‖ + 3)) (fun i hi => ?_)
      exact ite_eq_right (fun h => hi (X.in_window ht h))
    _ ≤ c * ((X.translate t).population : ℝ) := by
      rw [X.population_eq ht]
      unfold Config.cellSum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : X.pos i + t ∈ originCube
      · simpa only [ite_eq_left hi, mul_one] using hw i
      · simp [hi]
    _ ≤ c * (X.translate t).defect θ :=
      mul_le_mul_of_nonneg_left hp hc

theorem Presentation.invisible_bound (P : Presentation X) (hd : X.HalfDensity)
    (θ : ℝ) :
    P.siteMean (fun i => if X.Visible θ i then 0 else 1) ≤ 2 * P.badMass θ := by
  let w : X.Site → ℝ := fun i => if X.Visible θ i then 0 else 1
  have hw (i : Fin P.size) (m : Fin 4 → ℤ) :
      w (P.label (i, m)) = w (P.label (i, 0)) := by
    simp only [w, P.visible_shift θ i m]
  have hw1 (i : X.Site) : w i ≤ 1 := by
    unfold w
    split
    · exact zero_le_one
    · exact le_rfl
  obtain ⟨hi, hmean⟩ := P.motif_average hd w hw
  have hD := site_integrable_law P (fun t => (X.translate t).defect θ)
    (defect_integrable X θ P.basis)
  have hpoint (t : E4) :
      (∑' i : X.Site, if X.pos i + t ∈ originCube then w i else 0) ≤
        (X.translate t).defect θ := by
    by_cases hg : (X.translate t).Good θ
    · have hz : (fun i : X.Site => if X.pos i + t ∈ originCube then w i else 0) =
          (fun _ : X.Site => (0 : ℝ)) := by
        funext i
        by_cases hi' : X.pos i + t ∈ originCube
        · have hv : X.Visible θ i := ⟨t, hi', hg⟩
          simp only [w, ite_eq_left hi', ite_eq_left hv]
        · exact ite_eq_right hi'
      rw [hz, tsum_zero]
      exact (X.translate t).defect_nonneg θ
    · simpa only [one_mul] using bad_site_sum X θ t hg w 1 zero_le_one hw1
  change P.siteMean w ≤ 2 * P.badMass θ
  rw [Presentation.siteMean, ← hmean, P.badMass_integral]
  exact mul_le_mul_of_nonneg_left (integral_mono hi hD hpoint) (by norm_num)

theorem Presentation.visible_strain (P : Presentation X) (hd : X.HalfDensity)
    {θ : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000) :
    P.strain θ ≤ P.siteMean (fun i => if X.Visible θ i then X.strainAt i else 0) ∧
    P.siteMean (fun i => if X.Visible θ i then X.strainAt i else 0) ≤
      P.strain θ + 3072 * θ ^ 2 * P.badMass θ := by
  let w : X.Site → ℝ := fun i => if X.Visible θ i then X.strainAt i else 0
  let f : E4 → ℝ := fun t =>
    ∑' i : X.Site, if X.pos i + t ∈ originCube then w i else 0
  have hw (i : Fin P.size) (m : Fin 4 → ℤ) :
      w (P.label (i, m)) = w (P.label (i, 0)) := by
    simp only [w, P.visible_shift θ i m, P.strainAt_shift hd i m]
  have hwbound (i : X.Site) : 0 ≤ w i ∧ w i ≤ 1536 * θ ^ 2 := by
    unfold w
    by_cases hv : X.Visible θ i
    · rw [ite_eq_left hv]
      obtain ⟨s, hi, hg⟩ := hv
      exact ⟨X.strainAt_nonneg i, star_strain_bound hθ hs i s hi hg⟩
    · rw [ite_eq_right hv]
      exact ⟨le_rfl, by positivity⟩
  obtain ⟨hi, hmean⟩ := P.motif_average hd w hw
  have hi₂ : Integrable (fun t => 2 * f t) P.law := hi.const_mul 2
  have hS := site_integrable_law P (fun t => (X.translate t).strain θ)
    (strain_integrable X θ P.basis)
  have hD := site_integrable_law P (fun t => (X.translate t).defect θ)
    (defect_integrable X θ P.basis)
  have hpoint (t : E4) :
      (X.translate t).strain θ ≤ 2 * f t ∧
      2 * f t ≤ (X.translate t).strain θ +
        3072 * θ ^ 2 * (X.translate t).defect θ := by
    by_cases hg : (X.translate t).Good θ
    · have he : (X.translate t).strain θ = 2 * f t := by
        rw [Config.strain, ite_eq_left hg]
        change 2 * (∑' i : X.Site, if X.pos i + t ∈ originCube then
          (X.translate t).strainAt i else 0) = 2 * f t
        unfold f
        congr 1
        refine tsum_congr fun i => ?_
        by_cases hi' : X.pos i + t ∈ originCube
        · have hv : X.Visible θ i := ⟨t, hi', hg⟩
          simp only [ite_eq_left hi', Config.strainAt_translate, w, ite_eq_left hv]
        · simp only [ite_eq_right hi']
      rw [he, Config.defect, ite_eq_left hg, mul_zero, add_zero]
      exact ⟨le_rfl, le_rfl⟩
    · rw [Config.strain, ite_eq_right hg, zero_add]
      constructor
      · refine mul_nonneg (by norm_num) ?_
        unfold f
        apply tsum_nonneg
        intro i
        split
        · exact (hwbound i).1
        · exact le_rfl
      · calc
          2 * f t ≤ 2 * (1536 * θ ^ 2 * (X.translate t).defect θ) :=
            mul_le_mul_of_nonneg_left
              (bad_site_sum X θ t hg w (1536 * θ ^ 2) (by positivity)
                (fun i => (hwbound i).2)) (by norm_num)
          _ = 3072 * θ ^ 2 * (X.translate t).defect θ := by ring
  have hm : (∫ t, 2 * f t ∂P.law) = P.siteMean w := by
    rw [integral_const_mul]
    exact hmean
  have hstrain : P.strain θ = ∫ t, (X.translate t).strain θ ∂P.law := by
    rw [Presentation.law, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rfl
  change P.strain θ ≤ P.siteMean w ∧
    P.siteMean w ≤ P.strain θ + 3072 * θ ^ 2 * P.badMass θ
  rw [← hm, hstrain, P.badMass_integral]
  constructor
  · exact integral_mono hS hi₂ (fun t => (hpoint t).1)
  · calc
      _ ≤ (∫ t, ((X.translate t).strain θ +
            3072 * θ ^ 2 * (X.translate t).defect θ) ∂P.law) :=
        integral_mono hi₂ (hS.add (hD.const_mul (3072 * θ ^ 2)))
          (fun t => (hpoint t).2)
      _ = _ := by
        rw [integral_add hS (hD.const_mul (3072 * θ ^ 2)), integral_const_mul]

end FourierGaps
