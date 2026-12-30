-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Coherence

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace

theorem extend_basis {v : E4} {b : Frame} (h : NormalFrame v b) {w : E4}
    (hw : ⟪v,w⟫_ℝ ≠ 0) :
    LinearIndependent ℝ (extend4 w b) ∧ vol4 (extend4 w b) = |⟪v,w⟫_ℝ| * covol b := by
  let ξ : E4 := (⟪v,w⟫_ℝ)⁻¹ • v
  have hpair : ⟪ξ, extend4 w b 0⟫_ℝ = 1 := by
    simp only [ξ, extend4, Fin.cons_zero, real_inner_smul_left, inv_mul_cancel₀ hw]
  have horth (i : Fin 3) : ⟪ξ, extend4 w b i.succ⟫_ℝ = 0 := by
    simp only [ξ, extend4, Fin.cons_succ, real_inner_smul_left, h.2.2 i, mul_zero]
  have hi : LinearIndependent ℝ (extend4 w b) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have ha0 : a 0 = 0 := by
      have hc : ⟪ξ, ∑ j : Fin 4, a j • extend4 w b j⟫_ℝ = a 0 := by
        rw [inner_sum, Fin.sum_univ_succ]
        simp [real_inner_smul_right, hpair, horth]
      rw [ha, inner_zero_right] at hc
      exact hc.symm
    have ht : (∑ j : Fin 3, a j.succ • b j) = 0 := by
      rw [Fin.sum_univ_succ, ha0, zero_smul, zero_add] at ha
      simpa only [extend4, Fin.cons_succ] using ha
    cases i using Fin.cases with
    | zero => exact ha0
    | succ j =>
      exact Fintype.linearIndependent_iff.mp h.2.1
        (fun k : Fin 3 => a k.succ) ht j
  refine ⟨hi, ?_⟩
  have htail : fullTail (extend4 w b) = b := by
    funext i
    simp [fullTail, extend4]
  have hs : Section4 (extend4 w b) ξ := by
    refine ⟨horth, (1 : ℤ), one_ne_zero, ?_⟩
    rw [Int.cast_one, hpair]
  have hn : ‖ξ‖ = |⟪v,w⟫_ℝ|⁻¹ := by
    simp only [ξ, norm_smul, Real.norm_eq_abs, abs_inv, h.1, mul_one]
  have hd := (section_det hi hs).2
  rw [htail, hpair, abs_one, mul_one, hn] at hd
  rw [hd, mul_left_comm, mul_inv_cancel₀ (abs_pos.mpr hw).ne', mul_one]

theorem extend_orbit (w : E4) (b : Frame) (x : E4) :
    x ∈ orbit4 (extend4 w b) ↔ ∃ n : ℤ, ∃ m : Fin 3 → ℤ,
      (n:ℝ) • w + shift b m = x := by
  have hsplit (a : Fin 4 → ℤ) :
      latticeShift (extend4 w b) a =
        (a 0 : ℝ) • w + shift b (fun i : Fin 3 => a i.succ) := by
    rw [latticeShift, Fin.sum_univ_succ]
    simp [extend4, shift]
  change (∃ a : Fin 4 → ℤ, latticeShift (extend4 w b) a = x) ↔ _
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a 0, fun i : Fin 3 => a i.succ, (hsplit a).symm.trans ha⟩
  · rintro ⟨n, m, hm⟩
    refine ⟨Fin.cons n m, ?_⟩
    rw [hsplit]
    simpa only [Fin.cons_zero, Fin.cons_succ] using hm

end FourierGaps
