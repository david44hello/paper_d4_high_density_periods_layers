-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LocalLabels
public import D4GaussianOptimality.Proofs.MatchedCharts

@[expose] public section
noncomputable section
namespace FourierGaps

open D4GaussianOptimality
open scoped Classical

set_option autoImplicit false

private theorem root_walk_replicate (r : Root) (m : ℕ) :
    ((List.replicate m r).map rootVec).sum.val = (m : ℝ) • r.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.map_cons, List.sum_cons]
    change r.val + ((List.replicate m r).map rootVec).sum.val = _
    rw [ih, Nat.cast_succ, add_smul, one_smul, add_comm]

private theorem root_walk_multiple (r : Root) (z : ℤ) :
    ∃ p : List Root, (p.map rootVec).sum.val = (z : ℝ) • r.val ∧
      (p.length : ℝ) = |(z : ℝ)| := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, z = (m : ℤ) ∨ z = -(m : ℤ) := by
    cases z with
    | ofNat n => exact ⟨n, Or.inl rfl⟩
    | negSucc n => exact ⟨n + 1, Or.inr rfl⟩
  rcases hm with rfl | rfl
  · refine ⟨List.replicate m r, ?_, ?_⟩
    · rw [root_walk_replicate, Int.cast_natCast]
    · rw [List.length_replicate, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg m)]
  · let s : Root := ⟨-r.val, root_neg_mem r.property⟩
    refine ⟨List.replicate m s, ?_, ?_⟩
    · rw [root_walk_replicate, Int.cast_neg, Int.cast_natCast, neg_smul]
      exact smul_neg (m : ℝ) r.val
    · rw [List.length_replicate, Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg m)]

private theorem root_walk_coeff_bound (x : E4) (n : Fin 4 → ℤ)
    (hx : x = latticeShift d4BasisVec n) (i : Fin 4) :
    |(n i : ℝ)| ≤ 5 * ‖x‖ := by
  have hc (j : Fin 4) :
      -‖x‖ ≤ latticeShift d4BasisVec n j ∧
        latticeShift d4BasisVec n j ≤ ‖x‖ := by
    rw [← hx, ← abs_le, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le x j
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  simp [latticeShift, Fin.sum_univ_four, d4BasisVec] at h0 h1 h2 h3
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    rw [abs_le] <;> constructor <;>
    linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
      norm_nonneg x]

theorem root_walk (v : L) :
    ∃ p : List Root, (p.map rootVec).sum = v ∧ (p.length : ℝ) ≤ 20 * ‖v.val‖ := by
  obtain ⟨f, hf, n, he⟩ :=
    (Set.ext_iff.mp isPeriodicWith_D4.2.2.2 v.val).mp v.property
  rw [Finset.mem_singleton] at hf
  rw [hf, zero_add] at he
  have hseg (i : Fin 4) :
      ∃ p : List Root, (p.map rootVec).sum.val = (n i : ℝ) • d4BasisVec i ∧
        (p.length : ℝ) ≤ 5 * ‖v.val‖ := by
    obtain ⟨p, hp, hl⟩ := root_walk_multiple (d4BasisRoot i) (n i)
    exact ⟨p, hp, hl.le.trans (root_walk_coeff_bound v.val n he i)⟩
  obtain ⟨p0, hs0, hl0⟩ := hseg 0
  obtain ⟨p1, hs1, hl1⟩ := hseg 1
  obtain ⟨p2, hs2, hl2⟩ := hseg 2
  obtain ⟨p3, hs3, hl3⟩ := hseg 3
  refine ⟨((p0 ++ p1) ++ p2) ++ p3, ?_, ?_⟩
  · simp only [List.map_append, List.sum_append]
    apply Subtype.ext
    change (p0.map rootVec).sum.val + (p1.map rootVec).sum.val +
      (p2.map rootVec).sum.val + (p3.map rootVec).sum.val = v.val
    rw [hs0, hs1, hs2, hs3, he, latticeShift, Fin.sum_univ_four]
  · simp only [List.length_append, Nat.cast_add]
    linarith only [hl0, hl1, hl2, hl3]

end FourierGaps
