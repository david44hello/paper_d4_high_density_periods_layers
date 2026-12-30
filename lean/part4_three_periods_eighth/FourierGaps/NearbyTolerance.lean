-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.PatchTolerance

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

variable {X : Config}

def Config.radiusError (X : Config) (θ R : ℝ) (i : X.Site) : ℝ :=
  min (8 * θ) (Real.sqrt (∑ j ∈ X.nearSites θ R i, (X.tolerance θ j)^2))

theorem Presentation.nearSum_shift (P : Presentation X) (θ R : ℝ) (w : X.Site → ℝ)
    (hw : ∀ i m, w (P.label (i,m)) = w (P.label (i,0))) (i : Fin P.size) (m : Fin 4 → ℤ) :
    (∑ j ∈ X.nearSites θ R (P.label (i,m)), w j) =
      ∑ j ∈ X.nearSites θ R (P.label (i,0)), w j := by
  obtain ⟨e, hpos, hlabel⟩ := P.perm_shift m
  have hcenter : e (P.label (i,0)) = P.label (i,m) := by
    rw [hlabel i 0, zero_add]
  have hvis (j : X.Site) : X.Visible θ (e j) ↔ X.Visible θ j := by
    obtain ⟨⟨k, n⟩, rfl⟩ := P.label.surjective j
    rw [hlabel k n]
    exact (P.visible_shift θ k (n + m)).trans (P.visible_shift θ k n).symm
  have hmem (j : X.Site) :
      j ∈ X.nearSites θ R (P.label (i,0)) ↔
        e j ∈ X.nearSites θ R (P.label (i,m)) := by
    rw [Config.mem_nearSites, Config.mem_nearSites, hvis j, ← hcenter,
      hpos (P.label (i,0)), hpos j, dist_add_right]
  symm
  refine Finset.sum_equiv e hmem ?_
  intro j _
  obtain ⟨⟨k, n⟩, rfl⟩ := P.label.surjective j
  rw [hlabel k n]
  exact (hw k n).trans (hw k (n + m)).symm

theorem Presentation.tolerance_shift (P : Presentation X) (hd : X.HalfDensity) (θ : ℝ)
    (i : Fin P.size) (m : Fin 4 → ℤ) :
    X.tolerance θ (P.label (i,m)) = X.tolerance θ (P.label (i,0)) := by
  unfold Config.tolerance
  rw [P.nearSum_shift θ 5 X.strainAt (P.strainAt_shift hd) i m]

theorem Presentation.radiusError_shift (P : Presentation X) (hd : X.HalfDensity) (θ R : ℝ)
    (i : Fin P.size) (m : Fin 4 → ℤ) :
    X.radiusError θ R (P.label (i,m)) = X.radiusError θ R (P.label (i,0)) := by
  have hw (k : Fin P.size) (n : Fin 4 → ℤ) :
      (X.tolerance θ (P.label (k,n)))^2 =
        (X.tolerance θ (P.label (k,0)))^2 := by
    rw [P.tolerance_shift hd θ k n]
  unfold Config.radiusError
  rw [P.nearSum_shift θ R (fun j => (X.tolerance θ j)^2) hw i m]

theorem Presentation.radiusError_square (P : Presentation X) (hd : X.HalfDensity)
    {θ R : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000) (hr : 0 ≤ R) :
    P.siteMean (fun i => if X.Visible θ i then (X.radiusError θ R i)^2 else 0) ≤
      (2*R+1)^4 * (11 ^ 4 * (P.strain θ + 3072 * θ ^ 2 * P.badMass θ)) := by
  let w (j : X.Site) : ℝ := if X.Visible θ j then (X.tolerance θ j)^2 else 0
  have hn (j : X.Site) : 0 ≤ w j := by
    unfold w
    split
    · exact sq_nonneg _
    · exact le_rfl
  have hw (i : Fin P.size) (m : Fin 4 → ℤ) :
      w (P.label (i,m)) = w (P.label (i,0)) := by
    simp only [w, P.visible_shift θ i m, P.tolerance_shift hd θ i m]
  have hpoint (i : X.Site) :
      (if X.Visible θ i then (X.radiusError θ R i)^2 else 0) ≤
        ∑' j, X.send θ R w i j := by
    by_cases hi : X.Visible θ i
    · have hsend (j : X.Site) :
          X.send θ R w i j =
            if j ∈ X.nearSites θ R i then (X.tolerance θ j)^2 else 0 := by
        by_cases hj : X.Visible θ j <;>
          simp [Config.send, hi, w, Config.mem_nearSites, hj]
      have hout : (∑' j, X.send θ R w i j) =
          ∑ j ∈ X.nearSites θ R i, (X.tolerance θ j)^2 := by
        rw [tsum_congr hsend,
          tsum_eq_sum (s := X.nearSites θ R i) (fun _ hj => ite_eq_right hj)]
        exact Finset.sum_congr rfl (fun _ hj => ite_eq_left hj)
      have hnerr : 0 ≤ X.radiusError θ R i := by
        unfold Config.radiusError
        exact le_min (by positivity) (Real.sqrt_nonneg _)
      have ht : X.radiusError θ R i ≤
          Real.sqrt (∑ j ∈ X.nearSites θ R i, (X.tolerance θ j)^2) := by
        unfold Config.radiusError
        exact min_le_right _ _
      rw [ite_eq_left hi, hout]
      calc
        _ ≤ (Real.sqrt (∑ j ∈ X.nearSites θ R i, (X.tolerance θ j)^2)) ^ 2 :=
          pow_le_pow_left₀ hnerr ht 2
        _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (X.tolerance θ j))
    · simp [Config.send, hi]
  calc
    _ ≤ P.siteMean (fun i => ∑' j, X.send θ R w i j) := by
      unfold Presentation.siteMean
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => hpoint (P.label (i,0))) (by positivity)
    _ ≤ (2 * R + 1) ^ 4 * P.siteMean w :=
      P.siteMean_send hθ hs hr w hn hw
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (P.tolerance_square hd hθ hs) (by positivity)

end FourierGaps
