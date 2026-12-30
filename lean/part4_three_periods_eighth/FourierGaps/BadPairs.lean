-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ClusterCount
public import FourierGaps.LocalPackingMass
public import FourierGaps.ClearSites

/-!
# Interactions involving a site outside the matched region
Version 1.00. Weight each unmatched occurrence by its local multiplicity.
Summing ratios of these weights controls pairs even when arbitrarily many positions coincide.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical

variable {X : Config}

def Config.badPair (X : Config) (θ R : ℝ) (i j : X.Site) : ℝ :=
  if dist (X.pos i) (X.pos j) ≤ R ∧ (¬ X.Visible θ i ∨ ¬ X.Visible θ j) then 1 else 0

def Config.recip (X : Config) (θ : ℝ) (j : X.Site) :=
  if X.Visible θ j then 1 else (X.mass θ j)⁻¹

def Config.charge (X : Config) (θ R : ℝ) (i j : X.Site) : ℝ :=
  if dist (X.pos i) (X.pos j) ≤ R then X.mass θ i * X.recip θ j else 0

theorem Config.mass_nonneg (X : Config) (θ : ℝ) (i : X.Site) : 0 ≤ X.mass θ i := by
  unfold mass
  split <;> positivity

theorem Config.badPair_summable (X : Config) (θ R : ℝ) (i : X.Site) :
    Summable (X.badPair θ R i) := by
  apply summable_of_ne_finset_zero (s := X.window (‖X.pos i‖ + R + 1))
  intro j hj
  exact ite_eq_right (fun h => hj (Config.window_of_near h.1))

theorem Config.recip_nonneg (X : Config) (θ : ℝ) (i : X.Site) : 0 ≤ X.recip θ i := by
  unfold recip
  split
  · exact zero_le_one
  · exact inv_nonneg.mpr (X.mass_nonneg θ i)

theorem Config.mass_one {θ : ℝ} {i : X.Site} (hi : ¬ X.Visible θ i) :
    1 ≤ X.mass θ i := by
  have h := X.mass_pos θ hi
  rw [Config.mass, ite_eq_right hi] at h ⊢
  exact_mod_cast (Nat.cast_pos.mp h)

theorem Config.recip_local {θ : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000)
    (x : E4) (F : Finset X.Site) (h : ∀ i ∈ F, dist x (X.pos i) < 1/8) :
    ∑ i ∈ F, X.recip θ i ≤ 1 := by
  by_cases hv : ∃ i ∈ F, X.Visible θ i
  · obtain ⟨i, hi, hv⟩ := hv
    have he (j) (hj : j ∈ F) : j = i := by
      by_contra hji
      have ht := dist_triangle (X.pos i) x (X.pos j)
      rw [dist_comm (X.pos i) x] at ht
      linarith [visible_separated hθ hs hv j hji, h i hi, h j hj]
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => (hji (he j hj)).elim),
      Config.recip, ite_eq_left hv]
  · push Not at hv
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (X.mass_reciprocal θ x F h)
    exact fun i hi => ite_eq_right (hv i hi)

theorem Config.badPair_le (X : Config) (θ R : ℝ) (i j : X.Site) :
    X.badPair θ R i j ≤ X.charge θ R i j + X.charge θ R j i := by
  unfold badPair charge
  rw [dist_comm (X.pos j)]
  by_cases h : dist (X.pos i) (X.pos j) ≤ R
  · simp only [h, ite_true, true_and]
    have hi := mul_nonneg (X.mass_nonneg θ i) (X.recip_nonneg θ j)
    have hj := mul_nonneg (X.mass_nonneg θ j) (X.recip_nonneg θ i)
    by_cases hvi : X.Visible θ i
    · by_cases hvj : X.Visible θ j
      · rw [ite_eq_right (by simp [hvi,hvj])]
        exact add_nonneg hi hj
      · rw [ite_eq_left (Or.inr hvj), show X.recip θ i = 1 from ite_eq_left hvi, mul_one]
        exact (Config.mass_one hvj).trans (le_add_of_nonneg_left hi)
    · rw [ite_eq_left (Or.inl hvi)]
      by_cases hvj : X.Visible θ j
      · rw [show X.recip θ j = 1 from ite_eq_left hvj, mul_one]
        exact (Config.mass_one hvi).trans (le_add_of_nonneg_right hj)
      · have hmi := X.mass_pos θ hvi
        have hmj := X.mass_pos θ hvj
        rw [Config.recip, Config.recip, ite_eq_right hvj, ite_eq_right hvi]
        rcases le_total (X.mass θ i) (X.mass θ j) with hlo|hlo
        · refine le_add_of_nonneg_of_le (mul_nonneg hmi.le (inv_nonneg.mpr hmj.le)) ?_
          rwa [← div_eq_mul_inv, one_le_div hmi]
        · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hmj.le (inv_nonneg.mpr hmi.le))
          rwa [← div_eq_mul_inv, one_le_div hmj]
  · simp [h]

theorem Config.charge_summable (X : Config) (θ R : ℝ) (i : X.Site) :
    Summable (X.charge θ R i) := by
  apply summable_of_ne_finset_zero (s := X.window (‖X.pos i‖ + R + 1))
  intro j hj
  exact ite_eq_right (fun h => hj (Config.window_of_near h))

theorem Config.charge_le {θ R : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000)
    (hr : 0 ≤ R) (i : X.Site) :
    (∑' j, X.charge θ R i j) ≤ X.mass θ i * (8 * R + 1) ^ 4 := by
  let F := (X.window (‖X.pos i‖ + R + 1)).filter fun j => dist (X.pos i) (X.pos j) ≤ R
  have he : (∑' j, X.charge θ R i j) = X.mass θ i * ∑ j ∈ F, X.recip θ j := by
    rw [tsum_eq_sum (s := F), Finset.mul_sum]
    · exact Finset.sum_congr rfl fun _ h => ite_eq_left (Finset.mem_filter.mp h).2
    · exact fun _ h => ite_eq_right fun hd => h (Finset.mem_filter.mpr
        ⟨Config.window_of_near hd, hd⟩)
  rw [he]
  exact mul_le_mul_of_nonneg_left (reciprocal_count (X := X) (X.recip θ) (X.recip_nonneg θ)
    (Config.recip_local hθ hs) (X.pos i) R hr F (fun _ h => (Finset.mem_filter.mp h).2))
    (X.mass_nonneg θ _)

end FourierGaps
