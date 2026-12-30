-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Proofs.AppendixQ_Kernel

/-!
# Residual interaction on the frequency side
Version 1.00. Exponential amplification on compact subsets of the open unit ball.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Real Filter
open scoped Topology

/-- Fourier profile of the normalized Gaussian minus the signed auxiliary. -/
def residual (T s : ℝ) : ℝ := Real.exp (T * (1 - s)) / T - hAux T s

theorem residual_nonneg {T s : ℝ} (hT : T₀ ≤ T) (hs : 0 ≤ s) :
    0 ≤ residual T s := sub_nonneg.mpr (hAux_le_gT T hT s hs)

theorem residual_contact {T : ℝ} (hT : T₀ ≤ T) (n : ℕ) (hn : 1 ≤ n) :
    residual T n = 0 := sub_eq_zero.mpr (hAux_eq_gT_pos_nat T hT n hn).symm

private theorem bounded_profile {T s : ℝ} (hT : 1 ≤ T) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    hAux T s ≤ 10 + M_aux := by
  have ht : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
  have ht' : 0 < T := by linarith
  have hp : T⁻¹ - (s - 1) + 8 * (s - 1) ^ 2 ≤ 10 := by nlinarith
  have hO : chiInf s = 0 := chiInf_zero_of_abs_le (by rw [abs_of_nonneg hs]; linarith)
  rw [hAux, hInf, hO, zero_mul, add_zero, h0]
  refine add_le_add ?_ (mul_le_of_le_one_right M_aux_pos.le (psiCut_le_one s))
  exact (mul_le_mul_of_nonneg_left hp (chiCut_nonneg s)).trans
    (mul_le_of_le_one_left (by norm_num) (chiCut_le_one s))

private theorem exp_dominates_linear {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T)
    (hlarge : (11 + M_aux) / c ^ 2 ≤ T) :
    (11 + M_aux) * T ≤ Real.exp (c * T) ^ 2 := by
  have ht : 0 < T := by linarith
  have hb := (div_le_iff₀ (sq_pos_of_pos hc)).mp hlarge
  calc
    (11 + M_aux) * T ≤ (T * c ^ 2) * T := mul_le_mul_of_nonneg_right hb ht.le
    _ = (c * T) ^ 2 := by ring
    _ ≤ Real.exp (c * T) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (c * T)]) 2

theorem residual_growth {r : ℝ} (hr : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ r →
      Real.exp (c * T) ≤ residual T s := by
  let c := (1 - r) / 3
  have hc : 0 < c := by unfold c; linarith
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((11 + M_aux) / c ^ 2)] with T hT hlarge s hs hsr
  have ht : 0 < T := by linarith
  have hp := exp_dominates_linear hc hT hlarge
  have he : 1 ≤ Real.exp (c * T) := Real.one_le_exp_iff.mpr (by positivity)
  have hm : 0 ≤ (10 + M_aux) * (Real.exp (c * T) - 1) :=
    mul_nonneg (by have := M_aux_pos; positivity) (by linarith)
  apply le_sub_iff_add_le.mpr
  calc
    Real.exp (c * T) + hAux T s ≤ (11 + M_aux) * Real.exp (c * T) := by
      linarith [bounded_profile hT hs (hsr.trans hr.le)]
    _ ≤ Real.exp (T * (1 - s)) / T := by
      apply (le_div_iff₀ ht).mpr
      calc
        (11 + M_aux) * Real.exp (c * T) * T = ((11 + M_aux) * T) * Real.exp (c * T) := by ring
        _ ≤ Real.exp (c * T) ^ 2 * Real.exp (c * T) :=
          mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
        _ = Real.exp (c * T + c * T + c * T) := by rw [Real.exp_add, Real.exp_add, sq]
        _ ≤ Real.exp (T * (1 - s)) := by
          apply Real.exp_le_exp.mpr
          unfold c
          nlinarith

theorem residual_compact_growth {K : Set E4} (hk : IsCompact K)
    (hsub : K ⊆ Metric.ball (0 : E4) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ x ∈ K,
      Real.exp (c * T) ≤ residual T (‖x‖ ^ 2) := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, Eventually.of_forall (by simp [h])⟩
  obtain ⟨y, hy, hymax⟩ := hk.exists_isMaxOn h (continuous_norm.pow 2).continuousOn
  have hy1 := hsub hy
  rw [Metric.mem_ball, dist_zero_right] at hy1
  obtain ⟨c, hc, hb⟩ := residual_growth (r := ‖y‖ ^ 2) (by nlinarith [norm_nonneg y])
  exact ⟨c, hc, hb.mono fun _ ht x hx => ht _ (sq_nonneg _) (hymax hx)⟩

end FourierGaps
