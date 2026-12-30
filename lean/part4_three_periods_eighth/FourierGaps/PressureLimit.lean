-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Normalization
import all D4GaussianOptimality.Proofs.AppendixQ_Kernel

/-!
# Limit of the equilibrium pressure
Version 1.00. Keep the inverse-temperature factor in the uniform Gaussian tail estimate.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter
open scoped Topology Classical

private def pressureTail (T : ℝ) (v : D4) : ℝ :=
  if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
    (1 - (T / 4) * ‖(v : E4)‖ ^ 2) * (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T)
  else 0

private theorem tail_estimate {T : ℝ} (ht : T₀ ≤ T) :
    ‖∑' v : D4, pressureTail T v‖ ≤
      (2 / T) * ∑' v : D4, Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
  have hd : Summable fun v : D4 => (2 / T) * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) :=
    ((summable_D4_poly_exp (1 / 24) (by norm_num) 0 0).congr
      (fun v => by simp)).mul_left (2 / T)
  have hb (v : D4) : ‖pressureTail T v‖ ≤
      (2 / T) * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
    rw [Real.norm_eq_abs]
    exact pStar_tail_term_le ht v
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hd
  exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hb hd).trans_eq tsum_mul_left)

/-- The limiting pressure is positive, and the error from all shells
beyond the first is bounded by a constant times the reciprocal of T. -/
theorem pressure_limit :
    0 < (M_aux - 12) / 2 ∧ Tendsto pStar atTop (𝓝 ((M_aux - 12) / 2)) := by
  refine ⟨by linarith only [M_aux_ge_20], ?_⟩
  have hinv : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have ht : Tendsto (fun T : ℝ => ∑' v : D4, pressureTail T v) atTop (𝓝 0) := by
    have hb := (hinv.const_mul 2).mul_const
      (∑' v : D4, Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2))
    rw [mul_zero, zero_mul] at hb
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop T₀] with T hT
    simpa only [div_eq_mul_inv] using tail_estimate hT
  have hmain := (((hinv.const_mul 24).const_add M_aux).sub_const 12).const_mul (1/2)
  have h := hmain.add (ht.const_mul (1/2))
  rw [show (1 / 2 : ℝ) * (M_aux + 24 * 0 - 12) + 1 / 2 * 0 = (M_aux - 12)/2 by ring] at h
  exact h

end FourierGaps
