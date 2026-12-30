-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.CrossRegion

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality

private def coneSigned (b : Bool) (t : ℝ) : ℝ :=
  if b then t else -t

private def coneError (v : Vertices) (i : Fin 4) (b : Bool) : E4 :=
  (crossRef i b - gridBasis 0) - (v i b - apex v)

private theorem cone_apex_close {v : Vertices}
    (hv : ∀ i b, ‖v i b - crossRef i b‖ ≤ 1 / 1000) :
    ‖apex v - gridBasis 0‖ ≤ 1 / 1000 := by
  have hmid : (1 / 2 : ℝ) • (crossRef 0 true + crossRef 0 false) =
      gridBasis 0 := by
    change (1 / 2 : ℝ) • ((plusEnd 0).val + (minusEnd 0).val) = _
    rw [plusEnd_val, minusEnd_val, sub_self, add_zero, smul_add,
      ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, one_smul]
  rw [apex, ← hmid, ← smul_sub, add_sub_add_comm, norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  linarith only [norm_add_le (v 0 true - crossRef 0 true)
    (v 0 false - crossRef 0 false), hv 0 true, hv 0 false]

private theorem coneError_norm {v : Vertices}
    (hv : ∀ i b, ‖v i b - crossRef i b‖ ≤ 1 / 1000)
    (i : Fin 4) (b : Bool) :
    ‖coneError v i b‖ ≤ 2 / 1000 := by
  rw [coneError, norm_sub_rev, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans
    ((add_le_add (hv i b) (cone_apex_close hv)).trans_eq (by ring))

private theorem coneError_smul (v : Vertices) (i : Fin 4) (b : Bool) (t : ℝ) :
    t • coneError v i b =
      coneSigned b t • gridBasis i - t • (v i b - apex v) := by
  rw [coneError, smul_sub]
  apply congrArg (fun z : E4 => z - t • (v i b - apex v))
  cases b
  · change t • ((minusEnd i).val - gridBasis 0) = (-t) • gridBasis i
    rw [minusEnd_val,
      show gridBasis 0 - gridBasis i - gridBasis 0 = -gridBasis i by abel,
      smul_neg, neg_smul]
  · change t • ((plusEnd i).val - gridBasis 0) = t • gridBasis i
    rw [plusEnd_val, add_sub_cancel_left]

private theorem cone_signed_gap (b c : Bool) (t w : ℝ)
    (hne : b ≠ c) (ht : 0 < t) (hw : 0 < w) :
    |coneSigned b t - coneSigned c w| = t + w := by
  cases b <;> cases c
  · exact (hne rfl).elim
  · change |(-t) - w| = t + w
    rw [show -t - w = -(t + w) by abel, abs_neg, abs_of_pos (add_pos ht hw)]
  · change |t - (-w)| = t + w
    rw [sub_neg_eq_add, abs_of_pos (add_pos ht hw)]
  · exact (hne rfl).elim

/-- Equal signs permit cancellation of the common endpoint error.
Opposite signs give the sum of the two positive weights. -/
private theorem cone_error_diff {v : Vertices}
    (hv : ∀ i b, ‖v i b - crossRef i b‖ ≤ 1 / 1000)
    (i : Fin 4) (b c : Bool) (t w : ℝ) (ht : 0 < t) (hw : 0 < w) :
    ‖t • coneError v i b - w • coneError v i c‖ ≤
      |coneSigned b t - coneSigned c w| * (2 / 1000) := by
  by_cases h : b = c
  · subst c
    have hs : |coneSigned b t - coneSigned b w| = |t - w| := by
      cases b
      · change |(-t) - (-w)| = |t - w|
        rw [show -t - (-w) = -(t - w) by abel, abs_neg]
      · rfl
    rw [hs, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (coneError_norm hv i b) (abs_nonneg _)
  · rw [cone_signed_gap b c t w h ht hw, add_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg hw.le]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (coneError_norm hv i b) ht.le)
      (mul_le_mul_of_nonneg_left (coneError_norm hv i c) hw.le)

theorem cone_disjoint {v : Vertices}
    (hv : ∀ i b, ‖v i b - crossRef i b‖ ≤ 1 / 1000) :
    Set.PairwiseDisjoint Set.univ (fun s : Fin 4 → Bool =>
      coneRegion (apex v) (fun j => v j (s j))) := by
  intro s _ r _ hne
  refine Set.disjoint_left.mpr ?_
  intro x hxs hxr
  obtain ⟨t, ht, hxt⟩ := hxs
  obtain ⟨w, hw, hxw⟩ := hxr
  have hsum :
      (∑ i, t i • (v i (s i) - apex v)) =
        ∑ i, w i • (v i (r i) - apex v) :=
    add_left_cancel (hxt.symm.trans hxw)
  let d : Fin 4 → ℝ := fun i =>
    coneSigned (s i) (t i) - coneSigned (r i) (w i)
  have hdiff : (WithLp.toLp 2 d : E4) =
      ∑ i, (t i • coneError v i (s i) - w i • coneError v i (r i)) := by
    simp only [coneError_smul, Finset.sum_sub_distrib]
    rw [sub_sub_sub_comm, hsum, sub_self, sub_zero, ← Finset.sum_sub_distrib]
    simp only [← sub_smul]
    exact (gridBasis_sum (WithLp.toLp 2 d)).symm
  have hnorm : ‖(WithLp.toLp 2 d : E4)‖ ≤
      (∑ i, |d i|) * (2 / 1000) := by
    rw [hdiff, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact cone_error_diff hv i (s i) (r i) (t i) (w i) (ht.1 i) (hw.1 i)
  have hcoord (i : Fin 4) : |d i| ≤ (∑ j, |d j|) * (2 / 1000) := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (WithLp.toLp 2 d) i).trans hnorm
  have htotal : (∑ i, |d i|) ≤ 0 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] at h
    linarith only [h]
  have hz (i : Fin 4) : |d i| = 0 :=
    le_antisymm (by linarith only [hcoord i, htotal]) (abs_nonneg _)
  apply hne
  funext i
  by_contra hi
  have hgap : |d i| = t i + w i :=
    cone_signed_gap (s i) (r i) (t i) (w i) hi (ht.1 i) (hw.1 i)
  exact (add_pos (ht.1 i) (hw.1 i)).ne ((hz i).symm.trans hgap)

end FourierGaps
