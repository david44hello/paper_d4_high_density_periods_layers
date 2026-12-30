-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ClearSites

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

variable {X : Config}

def Config.tolerance (X : Config) (θ : ℝ) (i : X.Site) : ℝ :=
  min (8 * θ) (Real.sqrt (∑ j ∈ X.nearSites θ 5 i, X.strainAt j))

theorem Config.tolerance_bounds (X : Config) {θ : ℝ} (hθ : 0 < θ) (i : X.Site) :
    0 ≤ X.tolerance θ i ∧ X.tolerance θ i ≤ 8 * θ := by
  unfold Config.tolerance
  exact ⟨le_min (by positivity) (Real.sqrt_nonneg _), min_le_left _ _⟩

theorem Config.local_tolerance (X : Config) {θ : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000)
    (i : X.Site) (hi : X.Clear θ 5 i) :
    ∀ j : X.Site, dist (X.pos i) (X.pos j) ≤ 5 →
      ∀ k : X.Site, j ≠ k → dist (X.pos j) (X.pos k) ≤ 3/2 →
        |dist (X.pos j) (X.pos k) ^ 2 - 2| ≤ X.tolerance θ i := by
  intro j hij k hjk hd
  have hv : X.Visible θ j := hi j hij
  have hj : j ∈ X.nearSites θ 5 i :=
    Config.mem_nearSites.mpr ⟨hv, hij⟩
  obtain ⟨t, ht, hg⟩ := hv
  obtain ⟨F, hn, hnear, hfar⟩ := star_distances hθ hs j t ht hg
  have hk : k ∈ F := by
    by_contra h
    linarith only [hfar k hjk.symm h, hd, hs]
  unfold Config.tolerance
  refine le_min ?_ ?_
  · have hr : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have he : dist (X.pos j) (X.pos k) ^ 2 - 2 =
        (dist (X.pos j) (X.pos k) - Real.sqrt 2) *
        (dist (X.pos j) (X.pos k) + Real.sqrt 2) := by
      rw [mul_comm (_ - _), ← sq_sub_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [he, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg (Real.sqrt_nonneg _))]
    calc
      _ ≤ 2 * θ * 4 :=
        mul_le_mul (hnear k hk).le (by linarith only [hd, hr])
          (add_nonneg dist_nonneg (Real.sqrt_nonneg _)) (by positivity)
      _ = 8 * θ := by ring
  · have hsq : (dist (X.pos j) (X.pos k) ^ 2 - 2) ^ 2 ≤ X.strainAt j := by
      rw [X.strainAt_eq_sum j F hn]
      exact Finset.single_le_sum
        (f := fun l : X.Site => (dist (X.pos j) (X.pos l) ^ 2 - 2) ^ 2)
        (fun l _ => sq_nonneg _) hk
    have hsum : X.strainAt j ≤ ∑ l ∈ X.nearSites θ 5 i, X.strainAt l :=
      Finset.single_le_sum (f := X.strainAt) (fun l _ => X.strainAt_nonneg l) hj
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hsq.trans hsum)

theorem Presentation.tolerance_square (P : Presentation X) (hd : X.HalfDensity)
    {θ : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000) :
    P.siteMean (fun i => if X.Visible θ i then (X.tolerance θ i)^2 else 0) ≤
      11 ^ 4 * (P.strain θ + 3072 * θ ^ 2 * P.badMass θ) := by
  let w (j : X.Site) : ℝ := if X.Visible θ j then X.strainAt j else 0
  have hn (j : X.Site) : 0 ≤ w j := by
    unfold w
    split
    · exact X.strainAt_nonneg j
    · exact le_rfl
  have hw (i : Fin P.size) (m : Fin 4 → ℤ) :
      w (P.label (i,m)) = w (P.label (i,0)) := by
    simp only [w, P.visible_shift θ i m, P.strainAt_shift hd i m]
  have hpoint (i : X.Site) :
      (if X.Visible θ i then (X.tolerance θ i)^2 else 0) ≤
        ∑' j, X.send θ 5 w i j := by
    by_cases hi : X.Visible θ i
    · have hsend (j : X.Site) :
          X.send θ 5 w i j =
            if j ∈ X.nearSites θ 5 i then X.strainAt j else 0 := by
        by_cases hj : X.Visible θ j <;>
          simp [Config.send, hi, w, Config.mem_nearSites, hj]
      have hout : (∑' j, X.send θ 5 w i j) =
          ∑ j ∈ X.nearSites θ 5 i, X.strainAt j := by
        rw [tsum_congr hsend,
          tsum_eq_sum (s := X.nearSites θ 5 i) (fun _ hj => ite_eq_right hj)]
        exact Finset.sum_congr rfl (fun _ hj => ite_eq_left hj)
      have ht : X.tolerance θ i ≤
          Real.sqrt (∑ j ∈ X.nearSites θ 5 i, X.strainAt j) := by
        unfold Config.tolerance
        exact min_le_right _ _
      rw [ite_eq_left hi, hout]
      calc
        _ ≤ (Real.sqrt (∑ j ∈ X.nearSites θ 5 i, X.strainAt j)) ^ 2 :=
          pow_le_pow_left₀ (X.tolerance_bounds hθ i).1 ht 2
        _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun j _ => X.strainAt_nonneg j)
    · simp [Config.send, hi]
  calc
    _ ≤ P.siteMean (fun i => ∑' j, X.send θ 5 w i j) := by
      unfold Presentation.siteMean
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => hpoint (P.label (i,0))) (by positivity)
    _ ≤ 11 ^ 4 * P.siteMean w := by
      have h := P.siteMean_send hθ hs (by norm_num : (0 : ℝ) ≤ 5) w hn hw
      rw [show (2 : ℝ) * 5 + 1 = 11 by norm_num] at h
      exact h
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (P.visible_strain hd hθ hs).2 (by positivity)

end FourierGaps
