-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.SampleError
import all FourierGaps.DefectSites

/-!
# A selection of sites controlled by the strain alone
Version 1.00. Discard invisible sites and sites above a strain threshold.
Use the largest retained weight and smallest discarded weight to avoid
division by either strain or bad mass, including when both vanish.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality MeasureTheory
open scoped Classical
variable {X : Config}

namespace Presentation

/-- Good cubes pay actual strain, while bad cubes pay the cap times
their population. This works for every periodic minorant of the strain. -/
private theorem capped_mean (P : Presentation X) (hd : X.HalfDensity)
    (θ : ℝ) (w : X.Site → ℝ)
    (hw : ∀ i m, w (P.label (i,m)) = w (P.label (i,0)))
    (hw' : ∀ i, w i ≤ X.strainAt i) {c : ℝ} (hc : 0 ≤ c) (hcap : ∀ i, w i ≤ c) :
    P.siteMean w ≤ P.strain θ + 2 * c * P.badMass θ := by
  let f : E4 → ℝ := fun t =>
    ∑' i : X.Site, if X.pos i + t ∈ originCube then w i else 0
  obtain ⟨hi, hmean⟩ := P.motif_average hd w hw
  have hi₂ : Integrable (fun t => 2 * f t) P.law := hi.const_mul 2
  have hS := site_integrable_law P (fun t => (X.translate t).strain θ)
    (strain_integrable X θ P.basis)
  have hD := site_integrable_law P (fun t => (X.translate t).defect θ)
    (defect_integrable X θ P.basis)
  have hpoint (t : E4) : 2 * f t ≤ (X.translate t).strain θ +
      2 * c * (X.translate t).defect θ := by
    by_cases hg : (X.translate t).Good θ
    · have ht : ‖t‖ ≤ ‖t‖ := le_rfl
      rw [X.strain_eq ht, ite_eq_left hg, Config.defect, ite_eq_left hg, mul_zero, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      unfold f Config.cellSum
      rw [tsum_eq_sum (s := X.window (‖t‖ + 3))
        (fun i h => ite_eq_right (fun g => h (X.in_window ht g)))]
      exact Finset.sum_le_sum fun i _ => by
        by_cases h : X.pos i + t ∈ originCube
        · simpa only [ite_eq_left h] using hw' i
        · simp [h]
    · rw [Config.strain, ite_eq_right hg, zero_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left (bad_site_sum X θ t hg w c hc hcap) (by norm_num)
  have hm : (∫ t, 2 * f t ∂P.law) = P.siteMean w := by
    rw [integral_const_mul]
    exact hmean
  have hstrain : P.strain θ = ∫ t, (X.translate t).strain θ ∂P.law := by
    rw [Presentation.law, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rfl
  rw [← hm, hstrain, P.badMass_integral]
  exact (integral_mono hi₂ (hS.add (hD.const_mul (2*c))) hpoint).trans_eq
    (by
      simp only [Pi.add_apply]
      rw [integral_add hS (hD.const_mul (2*c)), integral_const_mul])

def Core (P : Presentation X) (θ : ℝ) (i : X.Site) : Prop :=
  X.Visible θ i ∧ 2 * P.badMass θ * X.strainAt i ≤ P.strain θ

theorem core_visible (P : Presentation X) (θ : ℝ) (i : X.Site)
    (h : P.Core θ i) : X.Visible θ i := h.1

theorem core_shift (P : Presentation X) (hd : X.HalfDensity) (θ : ℝ)
    (i : Fin P.size) (m : Fin 4 → ℤ) :
    P.Core θ (P.label (i,m)) ↔ P.Core θ (P.label (i,0)) := by
  rw [Core, Core, P.visible_shift, P.strainAt_shift hd]

theorem core_strain (P : Presentation X) (hd : X.HalfDensity) (θ : ℝ) :
    P.siteMean (fun i => if P.Core θ i then X.strainAt i else 0) ≤ 2 * P.strain θ := by
  let w : X.Site → ℝ := fun i => if P.Core θ i then X.strainAt i else 0
  have hw (i : Fin P.size) (m : Fin 4 → ℤ) :
      w (P.label (i,m)) = w (P.label (i,0)) := by
    simp only [w, P.core_shift hd θ i m, P.strainAt_shift hd i m]
  have hsub (i : X.Site) : w i ≤ X.strainAt i := by
    unfold w
    split <;> [exact le_rfl; exact X.strainAt_nonneg i]
  have hn : (Finset.univ : Finset (Fin P.size)).Nonempty :=
    ⟨⟨0, P.size_pos hd⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin P.size => w (P.label (i,0))) hn
  let c := w (P.label (k,0))
  have hc : 0 ≤ c := by
    unfold c w
    split <;> [exact X.strainAt_nonneg _; exact le_rfl]
  have hcap (i : X.Site) : w i ≤ c := by
    obtain ⟨⟨j,m⟩, rfl⟩ := P.label.surjective i
    rw [hw j m]
    exact hk j (Finset.mem_univ _)
  have hbound : 2 * P.badMass θ * c ≤ P.strain θ := by
    unfold c w
    split
    · rename_i h
      exact h.2
    · rw [mul_zero]
      exact P.strain_nonneg θ
  change P.siteMean w ≤ _
  exact (capped_mean P hd θ w hw hsub hc hcap).trans (by linarith only [hbound])

private theorem excess_count (P : Presentation X) (hd : X.HalfDensity) (θ : ℝ) :
    P.siteMean (fun i => if P.strain θ < 2 * P.badMass θ * X.strainAt i then 1 else 0) ≤
      4 * P.badMass θ := by
  let High (i : X.Site) := P.strain θ < 2 * P.badMass θ * X.strainAt i
  let T := Finset.univ.filter (fun i : Fin P.size => High (P.label (i,0)))
  by_cases hn : T.Nonempty
  · obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image T
      (fun i => X.strainAt (P.label (i,0))) hn
    let c := X.strainAt (P.label (k,0))
    have hgt : P.strain θ < 2 * P.badMass θ * c := (Finset.mem_filter.mp hk).2
    have hc : 0 < c := pos_of_mul_pos_right ((P.strain_nonneg θ).trans_lt hgt)
      (mul_nonneg (by norm_num) (P.badMass_nonneg θ))
    let w (i : X.Site) := if High i then c else 0
    have hw (i : Fin P.size) (m : Fin 4 → ℤ) :
        w (P.label (i,m)) = w (P.label (i,0)) := by
      simp only [w, High, P.strainAt_shift hd i m]
    have hcap (i : X.Site) : w i ≤ c := by
      unfold w
      split <;> [exact le_rfl; exact hc.le]
    have hsub (i : X.Site) : w i ≤ X.strainAt i := by
      obtain ⟨⟨j,m⟩,rfl⟩ := P.label.surjective i
      rw [hw j m, P.strainAt_shift hd j m]
      unfold w
      split
      · rename_i h
        exact hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact X.strainAt_nonneg _
    have h := capped_mean P hd θ w hw hsub hc.le hcap
    have he : P.siteMean w =
        c * P.siteMean (fun i => if High i then 1 else 0) := by
      unfold siteMean
      rw [mul_left_comm c, Finset.mul_sum _ _ c]
      refine congrArg (fun q : ℝ => (P.size : ℝ)⁻¹ * q) (Finset.sum_congr rfl fun i _ => ?_)
      simp [w, mul_ite]
    rw [he] at h
    change P.siteMean (fun i => if High i then 1 else 0) ≤ _
    apply le_of_mul_le_mul_left _ hc
    linarith only [hgt, h]
  · have h (i : Fin P.size) : ¬ High (P.label (i,0)) :=
      fun hi => hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    change P.siteMean (fun i => if High i then 1 else 0) ≤ _
    simp only [siteMean, ite_eq_right (h _), Finset.sum_const_zero, mul_zero]
    exact mul_nonneg (by norm_num) (P.badMass_nonneg θ)

theorem outside_core (P : Presentation X) (hd : X.HalfDensity) (θ : ℝ) :
    P.siteMean (fun i => if P.Core θ i then 0 else 1) ≤ 6 * P.badMass θ := by
  have h : P.siteMean (fun i => if P.Core θ i then 0 else 1) ≤
      P.siteMean (fun i => if X.Visible θ i then 0 else 1) +
      P.siteMean (fun i => if P.strain θ < 2 * P.badMass θ * X.strainAt i then 1 else 0) := by
    unfold siteMean
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    dsimp only [Core]
    by_cases hv : X.Visible θ (P.label (i,0)) <;>
      by_cases hs : 2 * P.badMass θ * X.strainAt (P.label (i,0)) ≤ P.strain θ <;>
      simp [hv, hs, ← not_le]
  linarith only [h, P.invisible_bound hd θ, excess_count P hd θ]

def CoreBall (P : Presentation X) (θ R : ℝ) (i : X.Site) : Prop :=
  ∀ j, dist (X.pos i) (X.pos j) ≤ R → P.Core θ j

theorem CoreBall.clear {P : Presentation X} {θ R : ℝ} {i : X.Site}
    (h : P.CoreBall θ R i) : X.Clear θ R i := fun j hj => (h j hj).1

end Presentation
end FourierGaps
