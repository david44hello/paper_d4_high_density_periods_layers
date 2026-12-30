-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Plane
import all FourierGaps.AcuteFrame

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical Matrix

-- A shear of column j induces the inverse shear of coordinate i.
private theorem first_column_move (d : Frame) (n : Fin 3 → ℤ)
    {i j : Fin 3} (h : i ≠ j) (a : ℤ) :
    shift (LayerFrame.shear d j i (-a)) (Function.update n i (n i + n j * a)) =
      shift d n := by
  let t : E4 := (n j : ℝ) • (a : ℝ) • d i
  have he (l : Fin 3) :
      ((Function.update n i (n i + n j * a) l : ℤ) : ℝ) •
          LayerFrame.shear d j i (-a) l =
        (n l : ℝ) • d l + (if l = i then t else 0) - (if l = j then t else 0) := by
    by_cases hi : l = i
    · subst l
      simp [LayerFrame.shear, h, t, add_smul, mul_smul]
    by_cases hj : l = j
    · subst l
      simp [LayerFrame.shear, h.symm, t, smul_add, sub_eq_add_neg]
    simp [LayerFrame.shear, hi, hj]
  simp only [shift, he, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

-- Minimize the sum of absolute coordinates over all equivalent frames.
private theorem first_column_multiple {b : Frame} {x : E4}
    (hx : x ∈ Set.range (shift b)) (hx0 : x ≠ 0) :
    ∃ (d : Frame) (i : Fin 3) (a : ℤ), LayerFrame.Same b d ∧
      a ≠ 0 ∧ x = (a : ℝ) • d i := by
  let P (k : ℕ) := ∃ (d : Frame) (n : Fin 3 → ℤ), LayerFrame.Same b d ∧
    shift d n = x ∧ ∑ i, (n i).natAbs = k
  have hp : ∃ k, P k := by
    obtain ⟨n, hn⟩ := hx
    exact ⟨_, b, n, ⟨rfl, rfl⟩, hn, rfl⟩
  obtain ⟨d, n, he, hn, hc⟩ := Nat.find_spec hp
  have hmove (i j : Fin 3) (h : i ≠ j) (a : ℤ) :
      (n i).natAbs ≤ (n i + n j * a).natAbs := by
    let m := Function.update n i (n i + n j * a)
    have hm : shift (LayerFrame.shear d j i (-a)) m = x :=
      (first_column_move d n h a).trans hn
    have hle : Nat.find hp ≤ ∑ l, (m l).natAbs :=
      Nat.find_min' hp ⟨_, m, he.trans (LayerFrame.shear_same d h.symm (-a)), hm, rfl⟩
    rw [← hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun l => (m l).natAbs) (Finset.mem_univ i)] at hle
    have hs : (∑ l ∈ Finset.univ.erase i, (m l).natAbs) =
        ∑ l ∈ Finset.univ.erase i, (n l).natAbs :=
      Finset.sum_congr rfl (fun l hl => by rw [show m l = n l from
        Function.update_of_ne (Finset.mem_erase.mp hl).1 _ _])
    rw [hs, show m i = _ from Function.update_self _ _ _] at hle
    exact Nat.le_of_add_le_add_right hle
  have hne : ∃ i, n i ≠ 0 := by
    by_contra! hz
    apply hx0
    rw [← hn]
    simp [shift, hz]
  obtain ⟨i, hi⟩ := hne
  refine ⟨d, i, n i, he, hi, ?_⟩
  rw [← hn, shift]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
  intro j _ hji
  have hj : n j = 0 := by
    have h1 := hmove i j hji.symm 1
    have h2 := hmove i j hji.symm (-1)
    have h3 := hmove j i hji 1
    have h4 := hmove j i hji (-1)
    simp only [mul_one, mul_neg] at h1 h2 h3 h4
    omega
  rw [hj, Int.cast_zero, zero_smul]

private theorem first_column_last (d : Frame) (i : Fin 3) :
    ∃ y z : E4, LayerFrame.Same d ![y, z, d i] := by
  have h012 : LayerFrame.Same d ![d 0, d 1, d 2] := by
    have he : ![d 0, d 1, d 2] = d := by
      funext j
      fin_cases j <;> rfl
    rw [he]
    exact ⟨rfl, rfl⟩
  have h120 := h012.trans (acute_cycle (d 0) (d 1) (d 2))
  have h201 := h120.trans (acute_cycle (d 1) (d 2) (d 0))
  fin_cases i
  · exact ⟨d 1, d 2, h120⟩
  · exact ⟨d 2, d 0, h201⟩
  · exact ⟨d 0, d 1, h012⟩

theorem first_column {b : Frame} {x : E4} (hi : LinearIndependent ℝ b)
    (hx : x ∈ Set.range (shift b)) (hm : MinLength (Set.range (shift b)) ‖x‖) :
    ∃ y z : E4, LayerFrame.Same b ![x,y,z] := by
  obtain ⟨d, i, a, he, ha, hxa⟩ :=
    first_column_multiple hx (norm_pos_iff.mp hm.1)
  have hd : LinearIndependent ℝ d :=
    LayerFrame.independent (he.1.symm ▸ LayerFrame.covol_pos hi)
  have hmem : d i ∈ Set.range (shift b) := by
    rw [← he.2]
    exact LayerFrame.mem d i
  -- The surviving coefficient has absolute value at most one by minimality.
  have habs : |(a : ℝ)| ≤ 1 := by
    have hle := hm.2 (d i) hmem (hd.ne_zero i)
    rw [hxa, norm_smul, Real.norm_eq_abs] at hle
    refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr (hd.ne_zero i))
    rw [one_mul]
    exact hle
  have hlo : (-1 : ℤ) ≤ a := by
    exact_mod_cast (abs_le.mp habs).1
  have hhi : a ≤ 1 := by
    exact_mod_cast (abs_le.mp habs).2
  obtain ⟨y, z, hl⟩ := first_column_last d i
  have hlast : LayerFrame.Same b ![y, z, x] := by
    rcases (show a = 1 ∨ a = -1 by omega) with h | h
    · rw [hxa, h, Int.cast_one, one_smul]
      exact he.trans hl
    · rw [hxa, h, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
      exact (he.trans hl).trans (acute_neg_last y z (d i))
  exact ⟨y, z, (hlast.trans (acute_cycle y z x)).trans (acute_cycle z x y)⟩

end FourierGaps
end
end
