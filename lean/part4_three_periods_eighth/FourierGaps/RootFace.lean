-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.DiagonalBound
public import FourierGaps.Propagate

/-!
# Anchors for extending the fitted frame
Version 1.00. Start from the six roots on the positive coordinate face of the cell.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical

theorem root_axis_cases (w : L) (hw : w.val ∈ D4Roots) (i : Fin 4) :
    w.val i = 0 ∨ w.val i = 1 ∨ w.val i = -1 := by
  by_cases he : w.val i = 0
  · exact Or.inl he
  have h := root_coord_sq w.val hw i
  rw [ite_eq_left he] at h
  exact Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow _).symm))

theorem positive_face (w : L) (hw : w.val ∈ D4Roots) (hw0 : 0 < w.val 0) :
    ∃ (i : Fin 4) (s : Bool), w = endPoint i s := by
  have h0 : w.val 0 = 1 := by rcases root_axis_cases w hw 0 with h|h|h <;> linarith
  obtain ⟨a, b, hab, hpair⟩ := root_sq_pair w.val hw
  have hzero : (0 : Fin 4) = a ∨ (0 : Fin 4) = b := by
    by_contra hn
    have h := hpair 0
    rw [h0, ite_eq_right hn] at h
    norm_num at h
  obtain ⟨i, hi, hsq⟩ : ∃ i : Fin 4, i ≠ 0 ∧
      ∀ j : Fin 4, w.val j ^ 2 = if j = 0 ∨ j = i then 1 else 0 := by
    rcases hzero with rfl|rfl
    · exact ⟨b, hab.symm, hpair⟩
    · exact ⟨a, hab, fun j => by simpa only [or_comm] using hpair j⟩
  have hz (j : Fin 4) (hj : j ≠ 0) (hj' : j ≠ i) : w.val j = 0 :=
    sq_eq_zero_iff.mp (by simpa [hj, hj'] using hsq j)
  have hx : w.val i = 1 ∨ w.val i = -1 :=
    (root_axis_cases w hw i).resolve_left (by
      intro h
      have h' := hsq i
      simp [h] at h')
  rcases hx with h|h
  · refine ⟨i, true, Subtype.ext ?_⟩
    change w.val = (plusEnd i).val
    rw [plusEnd_val]
    ext j
    by_cases hj : j = 0
    · subst j; simp [h0, gridBasis, Matrix.one_apply, hi.symm]
    by_cases hij : j = i
    · subst j; simp [h, gridBasis, Matrix.one_apply, hi]
    simp [gridBasis, Matrix.one_apply, hj, hij, hz j hj hij]
  · refine ⟨i, false, Subtype.ext ?_⟩
    change w.val = (minusEnd i).val
    rw [minusEnd_val]
    ext j
    by_cases hj : j = 0
    · subst j; simp [h0, gridBasis, Matrix.one_apply, hi.symm]
    by_cases hij : j = i
    · subst j; simp [h, gridBasis, Matrix.one_apply, hi]
    simp [gridBasis, Matrix.one_apply, hj, hij, hz j hj hij]

theorem root_small (w : L) (hw : w.val ∈ D4Roots) : ‖w.val‖ ≤ 2 := by
  nlinarith [hw.2, norm_nonneg w.val]

theorem Patch.anchor_norm {Y : L → E4} {ε : ℝ} (h : Patch Y ε)
    (w : L) (hw : w.val ∈ D4Roots) :
    |‖Y w‖ ^ 2 - ‖w.val‖ ^ 2| ≤ 24 * ε ∧ ‖Y w‖ ≤ 2 := by
  have hz : ‖(0 : L).val‖ ≤ 2 := by simp
  have he := h.two_shells w 0 (root_small w hw) hz (by norm_num [hw.2])
  simp only [h.zero, AddSubgroup.coe_zero, sub_zero] at he
  exact ⟨he, by nlinarith [h.small, (abs_le.mp he).2, hw.2, norm_nonneg (Y w)]⟩

end FourierGaps
