-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FullBasis
public import FourierGaps.SectionDual

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace

def halfLift (u : Frame) (y : E4) (i : Fin 3) : E4 :=
  sectionDual u i + (1/2 : ℝ) • y

theorem halfLift_mem {b : Basis4} {u : Frame} {y : E4}
    (hu : LayerFrame.Same (fullTail b) u) (ht : Triangular u)
    (hy : ∀ j, ⟪y, u j⟫_ℝ = 0) (hy' : ‖y‖ ^ 2 = 2)
    (h0 : |⟪y, b 0⟫_ℝ| = 1)
    (hm : MinLength (dual4 b) ‖y‖) (i : Fin 3) :
    halfLift u y i ∈ dual4 b := by
  have hsign : ⟪y, b 0⟫_ℝ = 1 ∨ ⟪y, b 0⟫_ℝ = -1 := by
    rcases le_total 0 ⟪y, b 0⟫_ℝ with h | h
    · rw [abs_of_nonneg h] at h0
      exact Or.inl h0
    · rw [abs_of_nonpos h] at h0
      exact Or.inr (by linarith only [h0])
  obtain ⟨s, hs⟩ := LayerFrame.sign_rep hsign
  -- Round the signed pairing so that the lower endpoint is excluded.
  let a : ℝ := ⟪sectionDual u i, b 0⟫_ℝ * ⟪y, b 0⟫_ℝ
  let m : ℤ := ⌊a + 1 / 2⌋
  let t : ℝ := (m : ℝ) - a
  have hlo : -(1 / 2 : ℝ) < t := by
    have h : a + 1 / 2 < (m : ℝ) + 1 :=
      Int.lt_floor_add_one (a + 1 / 2)
    dsimp only [t]
    linarith only [h]
  have hhi : t ≤ (1 / 2 : ℝ) := by
    have h : (m : ℝ) ≤ a + 1 / 2 := Int.floor_le (a + 1 / 2)
    dsimp only [t]
    linarith only [h]
  have hdot (j : Fin 3) :
      ⟪sectionDual u i + t • y, u j⟫_ℝ = if i = j then 1 else 0 := by
    rw [inner_add_left, real_inner_smul_left, hy j, mul_zero, add_zero,
      sectionDual_dot ht i j]
  have hmem : sectionDual u i + t • y ∈ dual4 b := by
    change ∀ k : Fin 4, ∃ z : ℤ,
      ⟪sectionDual u i + t • y, b k⟫_ℝ = (z : ℝ)
    intro k
    cases k using Fin.cases
    · refine ⟨m * s, ?_⟩
      rw [inner_add_left, real_inner_smul_left, Int.cast_mul, hs]
      dsimp only [t, a]
      rcases hsign with h | h <;> rw [h] <;> ring
    · rename_i j
      have hj := LayerFrame.mem (fullTail b) j
      rw [← hu.2] at hj
      obtain ⟨n, hn⟩ := hj
      refine ⟨n i, ?_⟩
      change ⟪sectionDual u i + t • y, fullTail b j⟫_ℝ = (n i : ℝ)
      rw [← hn]
      simp [shift, inner_sum, real_inner_smul_right, hdot, mul_ite]
  have hp : ‖sectionDual u i‖ ^ 2 = 3 / 2 := by
    rw [← real_inner_self_eq_norm_sq, sectionDual_pair ht i i, ite_eq_left rfl]
  have hnorm :
      ‖sectionDual u i + t • y‖ ^ 2 = 3 / 2 + 2 * t ^ 2 := by
    rw [norm_add_sq_real, hp, real_inner_smul_right, real_inner_comm,
      sectionDual_orth hy i, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hy']
    ring
  have hne : sectionDual u i + t • y ≠ 0 := by
    intro he
    rw [he, norm_zero] at hnorm
    nlinarith only [hnorm, sq_nonneg t]
  have hlen := hm.2 (sectionDual u i + t • y) hmem hne
  have hsq := pow_le_pow_left₀ (norm_nonneg y) hlen 2
  rw [hy', hnorm] at hsq
  have heq : t = 1 / 2 := by
    refine le_antisymm hhi ?_
    by_contra h
    have hlt : t < 1 / 2 := lt_of_not_ge h
    have hpos := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hlo)
    nlinarith only [hsq, hpos]
  rw [heq] at hmem
  exact hmem

theorem halfLift_gram {u : Frame} {y : E4} (ht : Triangular u)
    (hy : ∀ j, ⟪y, u j⟫_ℝ = 0) (hy' : ‖y‖ ^ 2 = 2) :
    (∀ i j, ⟪halfLift u y i, halfLift u y j⟫_ℝ =
      if i = j then 2 else 0) ∧
    (∀ i, ⟪y, halfLift u y i⟫_ℝ = 1) ∧
    ∀ i j, ⟪halfLift u y i, u j⟫_ℝ = if i = j then 1 else 0 := by
  have hyy : ⟪y, y⟫_ℝ = 2 := by
    rw [real_inner_self_eq_norm_sq, hy']
  have hyq (i : Fin 3) : ⟪y, halfLift u y i⟫_ℝ = 1 := by
    rw [halfLift, inner_add_right, sectionDual_orth hy i,
      real_inner_smul_right, hyy]
    norm_num
  refine ⟨?_, hyq, ?_⟩
  · intro i j
    have hi : ⟪sectionDual u i, y⟫_ℝ = 0 := by
      rw [real_inner_comm, sectionDual_orth hy i]
    change ⟪sectionDual u i + (1/2 : ℝ) • y, halfLift u y j⟫_ℝ = _
    rw [inner_add_left, real_inner_smul_left, hyq j, halfLift,
      inner_add_right, sectionDual_pair ht i j, real_inner_smul_right, hi]
    by_cases hij : i = j <;> norm_num [hij]
  · intro i j
    rw [halfLift, inner_add_left, sectionDual_dot ht i j,
      real_inner_smul_left, hy j, mul_zero, add_zero]

end FourierGaps
