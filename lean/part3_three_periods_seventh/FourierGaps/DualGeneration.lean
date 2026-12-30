-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FullBasis
public import FourierGaps.ReducedFrame
public import FourierGaps.RigidDual
public import FourierGaps.BasisMinimum
public import FourierGaps.DualFrame4

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

theorem dual_generation {b : Basis4} (hb : LinearIndependent ℝ b)
    {u q : Frame} (hu : LayerFrame.Same (fullTail b) u)
    {y : E4} (h0 : |⟪y,b 0⟫_ℝ| = 1) (hy : ∀ j, ⟪y,u j⟫_ℝ = 0)
    (hq : ∀ i, q i ∈ dual4 b)
    (hq' : ∀ i j, ⟪q i,u j⟫_ℝ = if i=j then 1 else 0) :
    dual4 b = orbit4 ![q 0, -q 1, y, q 2] := by
  have htail (x : E4) (hx : ∀ j : Fin 3, ⟪x,u j⟫_ℝ = 0)
      (i : Fin 3) : ⟪x,b i.succ⟫_ℝ = 0 := by
    have hi := LayerFrame.mem (fullTail b) i
    rw [← hu.2] at hi
    obtain ⟨a, ha⟩ := hi
    change ⟪x,fullTail b i⟫_ℝ = 0
    rw [← ha]
    simp [shift, inner_sum, real_inner_smul_right, hx]
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (s : ℝ) = ⟪y,b 0⟫_ℝ := by
    apply LayerFrame.sign_rep
    rcases le_total 0 ⟪y,b 0⟫_ℝ with h | h
    · exact Or.inl ((abs_of_nonneg h).symm.trans h0)
    · right
      rw [← h0, abs_of_nonpos h, neg_neg]
  have hs1 : (s : ℝ) * ⟪y,b 0⟫_ℝ = 1 := by
    rw [hs, ← pow_two, ← sq_abs, h0, one_pow]
  have hd : orbit4 (dualBasis4 b hb) = dual4 b :=
    (dual_basis4 b hb).2.2.1
  have hqd (i : Fin 3) : q i ∈ orbit4 (dualBasis4 b hb) := by
    rw [hd]
    exact hq i
  have hyd : y ∈ orbit4 (dualBasis4 b hb) := by
    rw [hd]
    intro i
    cases i using Fin.cases
    · exact ⟨s, hs.symm⟩
    · rename_i j
      exact ⟨0, by rw [htail y hy j, Int.cast_zero]⟩
  apply Set.Subset.antisymm
  · intro z hz
    have hzint : ∀ i : Fin 4, ∃ k : ℤ, ⟪z,b i⟫_ℝ = (k : ℝ) := hz
    choose k hk using hzint
    have hzu (j : Fin 3) : ∃ r : ℤ, ⟪z,u j⟫_ℝ = (r : ℝ) := by
      have hj := LayerFrame.mem u j
      rw [hu.2] at hj
      obtain ⟨a, ha⟩ := fullTail_orbit b hj
      refine ⟨∑ i : Fin 4, a i * k i, ?_⟩
      rw [← ha]
      simp only [latticeShift, inner_sum, real_inner_smul_right, hk,
        Int.cast_sum, Int.cast_mul]
    choose m hm using hzu
    have horth (j : Fin 3) : ⟪z - shift q m,u j⟫_ℝ = 0 := by
      rw [inner_sub_left, hm j]
      simp [shift, sum_inner, real_inner_smul_left, hq', mul_ite]
    have hres : z - shift q m ∈ dual4 b := by
      rw [← hd] at hz ⊢
      rw [sub_eq_add_neg]
      apply orbit4_add hz
      apply orbit4_neg
      simp only [shift, Fin.sum_univ_three, add_assoc]
      exact orbit4_add (orbit4_zsmul (hqd 0) (m 0))
        (orbit4_add (orbit4_zsmul (hqd 1) (m 1))
          (orbit4_zsmul (hqd 2) (m 2)))
    obtain ⟨t, ht⟩ := hres 0
    let n : ℤ := t * s
    have hn : (n : ℝ) * ⟪y,b 0⟫_ℝ = (t : ℝ) := by
      simp only [n, Int.cast_mul, mul_assoc, hs1, mul_one]
    have he : z - shift q m = (n : ℝ) • y := by
      apply sub_eq_zero.mp
      apply span4_trivial hb
      intro i
      rw [inner_sub_left, real_inner_smul_left]
      cases i using Fin.cases
      · rw [ht, hn, sub_self]
      · rename_i j
        rw [htail (z - shift q m) horth j, htail y hy j, mul_zero, sub_self]
    refine ⟨![m 0, -m 1, n, m 2], ?_⟩
    calc
      latticeShift ![q 0, -q 1, y, q 2] ![m 0, -m 1, n, m 2] =
          (n : ℝ) • y + shift q m := by
        simp [latticeShift, shift, Fin.sum_univ_four, Fin.sum_univ_three,
          neg_smul, smul_neg]
        abel
      _ = z := by rw [← he, sub_add_cancel]
  · rintro _ ⟨a, rfl⟩
    rw [← hd]
    simp only [latticeShift, Fin.sum_univ_four, add_assoc]
    exact orbit4_add (orbit4_zsmul (hqd 0) (a 0))
      (orbit4_add (orbit4_zsmul (orbit4_neg (hqd 1)) (a 1))
        (orbit4_add (orbit4_zsmul hyd (a 2))
          (orbit4_zsmul (hqd 2) (a 3))))

end FourierGaps
