-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.UniformDecay

@[expose] public section
noncomputable section
namespace FourierGaps

open D4GaussianOptimality
open scoped Classical

set_option autoImplicit false

theorem signed_majorant :
    ∃ W : ℕ → ℝ, (∀ n, 0 ≤ W n) ∧ Summable (fun n => W n * (8 * (n : ℝ) + 1) ^ 4) ∧
      ∀ T ≥ T₀, ∀ x : E4, |fStar T x| ≤ ∑' n : ℕ, if ‖x‖ ≤ (n : ℝ) then W n else 0 := by
  -- The decayWeight factor already supplies eight powers of decay.
  obtain ⟨C, hC, hdecay⟩ := uniform_derivatives 0 0
  let W : ℕ → ℝ := fun n => C * 2 ^ 8 / ((n : ℝ) + 1) ^ 8
  have hW (n : ℕ) : 0 ≤ W n := by
    unfold W
    positivity
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 4) := by
    have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((4 : ℕ) : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one, Real.rpow_natCast] using
      (summable_nat_add_iff 1).mpr hp
  have hweighted : Summable (fun n => W n * (8 * (n : ℝ) + 1) ^ 4) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hW n) (by positivity))
      (fun n => ?_) (hs.mul_left (C * 2 ^ 8 * 8 ^ 4))
    have hn : 8 * (n : ℝ) + 1 ≤ 8 * ((n : ℝ) + 1) := by linarith
    calc
      W n * (8 * (n : ℝ) + 1) ^ 4
          ≤ W n * (8 * ((n : ℝ) + 1)) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 4) (hW n)
      _ = C * 2 ^ 8 * 8 ^ 4 * (1 / ((n : ℝ) + 1) ^ 4) := by
            unfold W
            have hd : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp
  refine ⟨W, hW, hweighted, ?_⟩
  intro T hT x
  let g : ℕ → ℝ := fun n => if ‖x‖ ≤ (n : ℝ) then W n else 0
  have hg (n : ℕ) : 0 ≤ g n ∧ g n ≤ W n := by
    by_cases hn : ‖x‖ ≤ (n : ℝ)
    · simp only [g, ite_eq_left hn]
      exact ⟨hW n, le_rfl⟩
    · simp only [g, ite_eq_right hn]
      exact ⟨le_rfl, hW n⟩
  have hgs : Summable g := by
    refine Summable.of_nonneg_of_le (fun n => (hg n).1) (fun n => ?_) hweighted
    have hn : (1 : ℝ) ≤ 8 * (n : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
    exact (hg n).2.trans (le_mul_of_one_le_right (hW n) (one_le_pow₀ hn))
  let m : ℕ := ⌈‖x‖⌉₊
  have hm : ‖x‖ ≤ (m : ℝ) := Nat.le_ceil ‖x‖
  have hm' : (m : ℝ) + 1 ≤ 2 * (1 + ‖x‖) := by
    have hc : (m : ℝ) < ‖x‖ + 1 := Nat.ceil_lt_add_one (norm_nonneg x)
    linarith [norm_nonneg x]
  have hx := hdecay T hT x x (by linarith [norm_nonneg x]) 0 le_rfl
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one,
    decayWeight, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hx
  refine le_trans ?_ (hgs.le_tsum m (fun n _ => (hg n).1))
  change |fStar T x| ≤ if ‖x‖ ≤ (m : ℝ) then W m else 0
  rw [ite_eq_left hm]
  change |fStar T x| ≤ C * 2 ^ 8 / ((m : ℝ) + 1) ^ 8
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    |fStar T x| * ((m : ℝ) + 1) ^ 8
        ≤ |fStar T x| * (2 * (1 + ‖x‖)) ^ 8 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm' 8)
            (abs_nonneg _)
    _ = |fStar T x| * (1 + ‖x‖) ^ 8 * 2 ^ 8 := by ring
    _ ≤ C * 2 ^ 8 := mul_le_mul_of_nonneg_right hx (by positivity)

end FourierGaps
