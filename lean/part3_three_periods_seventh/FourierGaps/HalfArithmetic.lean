-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Sign

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality

theorem half_add {x y : E4} (hx : x ∈ halfGrid) (hy : y ∈ halfGrid) :
    x + y ∈ halfGrid := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left
    intro i
    obtain ⟨m, hm⟩ := hx i
    obtain ⟨n, hn⟩ := hy i
    refine ⟨m + n, ?_⟩
    rw [PiLp.add_apply, hm, hn, Int.cast_add]
  · right
    intro i
    obtain ⟨m, hm⟩ := hx i
    obtain ⟨n, hn⟩ := hy i
    refine ⟨m + n, ?_⟩
    rw [PiLp.add_apply, hm, hn, Int.cast_add]
    ring
  · right
    intro i
    obtain ⟨m, hm⟩ := hx i
    obtain ⟨n, hn⟩ := hy i
    refine ⟨m + n, ?_⟩
    rw [PiLp.add_apply, hm, hn, Int.cast_add]
    ring
  · left
    intro i
    obtain ⟨m, hm⟩ := hx i
    obtain ⟨n, hn⟩ := hy i
    refine ⟨m + n + 1, ?_⟩
    simp only [PiLp.add_apply, hm, hn, Int.cast_add, Int.cast_one]
    ring

theorem half_neg {x : E4} (hx : x ∈ halfGrid) : -x ∈ halfGrid := by
  rcases hx with hx | hx
  · left
    intro i
    obtain ⟨m, hm⟩ := hx i
    refine ⟨-m, ?_⟩
    change -(x i) = ((-m : ℤ) : ℝ)
    rw [hm, Int.cast_neg]
  · right
    intro i
    obtain ⟨m, hm⟩ := hx i
    refine ⟨-m - 1, ?_⟩
    change -(x i) = ((-m - 1 : ℤ) : ℝ) + 1 / 2
    rw [hm, Int.cast_sub, Int.cast_neg, Int.cast_one]
    ring

theorem half_coord (i : Fin 4) : gridBasis i ∈ halfGrid := by
  left
  intro j
  refine ⟨if j = i then 1 else 0, ?_⟩
  by_cases h : j = i <;> simp [gridBasis, Matrix.one_apply, h]

theorem half_step : halfStep ∈ halfGrid := by
  right
  intro i
  refine ⟨0, ?_⟩
  simp [halfStep]

theorem half_norm {x : E4} (hx : x ∈ halfGrid) :
    ∃ n : ℤ, ‖x‖ ^ 2 = (n : ℝ) := by
  rcases hx with hx | hx
  · choose m hm using hx
    refine ⟨∑ i : Fin 4, m i ^ 2, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, hm, Int.cast_sum, Int.cast_pow]
  · choose m hm using hx
    refine ⟨(∑ i : Fin 4, (m i ^ 2 + m i)) + 1, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, hm,
      Int.cast_add, Int.cast_pow, Int.cast_one]
    ring

theorem checker_short {x : E4} (hx : x ∈ D4) (hn : x ≠ 0)
    (hs : ‖x‖ < 2) : ‖x‖ ^ 2 = 2 := by
  obtain ⟨m, hm⟩ := d4_norm_sq_even x hx
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hn
  have hmp : (0 : ℝ) < (m : ℝ) := by
    linarith only [hm, pow_pos hp 2]
  have hml : (m : ℝ) < 2 := by
    nlinarith only [hm, hp, hs]
  have hm0 : 0 < m := by exact_mod_cast hmp
  have hm2 : m < 2 := by exact_mod_cast hml
  have hm1 : m = 1 := by omega
  rw [hm, hm1, Nat.cast_one, mul_one]

end FourierGaps
