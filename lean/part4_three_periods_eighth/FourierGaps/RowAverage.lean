-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LinkedRow

/-!
# The two signed averages
Version 1.00. Sum over lattice sites in the reference frame and over occurrences
in the physical configuration. The two averages agree up to the cost of failures.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical

variable {X : Config} {θ T : ℝ}

theorem expectation_tsum {ι : Type} (P : Presentation X) (f : Sample P → ι → ℝ)
    (h : ∀ p, Summable (f p)) :
    Summable (fun i => expectation P (fun p => f p i)) ∧
      (∑' i, expectation P (fun p => f p i)) = expectation P (fun p => ∑' i, f p i) := by
  unfold expectation
  refine ⟨(summable_sum (s := Finset.univ) (f := f) (fun p _ => h p)).mul_left _, ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum (s := Finset.univ) (f := f) (fun p _ => h p)]

theorem expectation_const (P : Presentation X) (hd : X.HalfDensity) (z : ℝ) :
    expectation P (fun _ => z) = z := by
  have h : 0 < (Fintype.card (Sample P) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hsize := P.size_pos hd
    positivity
  rw [expectation, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ h.ne']

def Atlas.incrementRow (A : Atlas X θ) (P : Presentation X) (T : ℝ) (v : L) :=
  expectation P fun p => fStar T (v.val + A.obs P p v) - fStar T v.val

theorem Atlas.increment_sum (A : Atlas X θ) (P : Presentation X) (hd : X.HalfDensity)
    (ht : T₀ ≤ T) :
    Summable (A.incrementRow P T) ∧
      (∑' v, A.incrementRow P T v) =
        expectation P (fun p => ∑' v, A.linked T (P.label (p.1,0)) p.2 v) -
          ∑' v : D4, fStar T (v : E4) := by
  let f (p : Sample P) := A.linked T (P.label (p.1,0)) p.2
  let b (v : L) := fStar T v.val
  have hs (p : Sample P) : Summable (f p) := A.linked_sum ht _ _
  obtain ⟨h,h'⟩ := expectation_tsum P f hs
  have hp := T0_pos.trans_le ht
  have hb : Summable b := summable_reference (fStarSchwartz T hp) (fStarSchwartz_apply T hp)
  have he : A.incrementRow P T = fun v => expectation P (fun p => f p v) - b v := by
    funext v
    rw [incrementRow, expectation_sub, expectation_const P hd]
    rfl
  rw [he, h.tsum_sub hb, h']
  exact ⟨h.sub hb, rfl⟩

theorem signed_site (P : Presentation X) (T : ℝ) :
    P.rows (fStar T) =
      P.siteMean (fun i => ∑' j, fStar T (X.pos j - X.pos i)) := by
  simp [Presentation.rows, Presentation.siteMean, P.sites, latticeShift]

theorem increment_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ {X : Config} {θ : ℝ} (A : Atlas X θ)
      (P : Presentation X), X.HalfDensity →
        |(∑' v, A.incrementRow P T v) - P.signedExcess T| ≤
          C * (θ * P.strain θ + P.badMass θ) := by
  obtain ⟨C,hC,h⟩ := linked_rows
  obtain ⟨K,hK,hk⟩ := lostMass_mean
  obtain ⟨B,hB,hb⟩ := bad_pair_energy
  refine ⟨C*K+B, by positivity, ?_⟩
  intro T ht X θ A P hd
  have hp := T0_pos.trans_le ht
  obtain ⟨hs,hb'⟩ := hb T ht θ A.pos (A.small.trans (by norm_num)) P hd
  let f (p : Sample P) := ∑' v, A.linked T (P.label (p.1,0)) p.2 v
  let g (i : X.Site) := ∑' j, X.visibleTerm θ T i j
  let u (i : X.Site) := ∑' j, fStar T (X.pos j - X.pos i)
  have hg : |expectation P f - P.siteMean g| ≤ C * (K * (θ * P.strain θ + P.badMass θ)) := by
    have he := expectation_diff (P := P) (f := f) (g := fun p => g (P.label (p.1,0)))
      (z := fun p => C * lostMass X θ (P.label (p.1,0))) (fun p => h T ht A P _ _)
    rw [expectation_site P g, expectation_mul, expectation_site P (lostMass X θ)] at he
    exact he.trans (mul_le_mul_of_nonneg_left (hk P hd A.pos A.small) hC.le)
  have hgu : |P.siteMean g - P.siteMean u| ≤ B * P.badMass θ := by
    rw [← expectation_site P g, ← expectation_site P u]
    refine le_trans ?_ hb'
    rw [← expectation_site P (fun i => ∑' j, |X.badInteraction θ T i j|)]
    apply expectation_diff
    intro p
    let i := P.label (p.1,0)
    have hi : Summable (fun j => fStar T (X.pos j - X.pos i)) :=
      summable_row P (fStarSchwartz T hp) (fStarSchwartz_apply T hp) _
    have hj : Summable (X.badInteraction θ T i) := hs p.1
    change |(∑' j, (fStar T (X.pos j - X.pos i) - X.badInteraction θ T i j)) -
      (∑' j, fStar T (X.pos j - X.pos i))| ≤ ∑' j, |X.badInteraction θ T i j|
    rw [hi.tsum_sub hj, sub_right_comm, sub_self, zero_sub, abs_neg]
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hj.norm
  rw [(A.increment_sum P hd ht).2, Presentation.signedExcess, sub_sub_sub_cancel_right,
    signed_site]
  refine (abs_sub_le (expectation P f) (P.siteMean g) (P.siteMean u)).trans ?_
  exact (add_le_add hg hgu).trans (by linarith only [mul_nonneg hB.le (mul_nonneg A.pos.le (P.strain_nonneg θ))])

end FourierGaps
