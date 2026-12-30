-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LiftAvoidance
public import FourierGaps.CoherentPhase
public import FourierGaps.CoherentAdd

/-!
# Short vectors are excluded in the lift
Version 1.00. For a coherent label, modulation by the increment between the
first two layers exactly cancels its integer phase in the vertical gap.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Progression
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical

variable {X : Config} {u : ℝ} {D : Stack X u} (P : Progression D)

theorem height_gap (hu : 0 < u) (ht : X.TranslationBounded) (hg : X.UnitGap) :
    heightGap (fun n : ℤ => P.t + (n:ℝ)/u) (fun _ => 1) u 1 := by
  intro φ hk hs
  have h := D.unweighted hu ht hg φ hk hs
  simpa only [Function.comp_def,P.heights] using (P.e.hasSum_iff).mpr h

theorem lift_norm {y : E4} (hy : ⟪D.v,y⟫_ℝ = 0) (k : ℤ) :
    ‖P.lift y k‖ ^ 2 = ‖y‖ ^ 2 + (u * ((k:ℝ) - ⟪P.stepVector,y⟫_ℝ)) ^ 2 := by
  rw [lift, norm_add_sq_real, norm_smul, D.unit, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, real_inner_comm D.v y, hy]
  ring

theorem minimum_lift (hu : 0 < u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    {y : E4} (hy : P.coherent y) (k : ℤ) (hn : P.lift y k ≠ 0) :
    1 ≤ ‖P.lift y k‖ := by
  have ho := (show y ∈ spectrum3 D.v (D.b (P.e 0)) from hy.1 0).1
  apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
  rw [one_pow, lift_norm P ho]
  by_cases hy0 : y = 0
  · subst y
    have hk : k ≠ 0 := by
      intro hk
      simp [hk,lift] at hn
    have h₁ : 1 ≤ |(k : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |k| by have := abs_pos.mpr hk; omega)
    have h₂ := one_le_mul_of_one_le_of_one_le (P.density_lower hu ht hg) h₁
    rw [norm_zero,zero_pow (by norm_num : 2 ≠ 0),zero_add,inner_zero_right,sub_zero,
      ← sq_abs,abs_mul,abs_of_pos hu]
    exact one_le_pow₀ h₂
  rcases lt_or_ge ‖y‖ 1 with h|h
  · have hw := P.coeff_gap hu ht hg ho hy0 h
    have hc : P.coeff y = fun n : ℤ => phase4 (P.point 0) y * freq ⟪P.stepVector,y⟫_ℝ (n:ℂ) :=
      funext (P.coherent_coeff hy)
    rw [hc] at hw
    have hp : 0 < 1-‖y‖^2 := by nlinarith only [h,norm_nonneg y]
    have hd := pure_avoid (Complex.exp_ne_zero _) hu (Real.sqrt_pos.mpr hp)
      (P.height_gap hu ht hg) hw k
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2
    rw [Real.sq_sqrt hp.le,sq_abs] at hsq
    linarith only [hsq]
  · exact (one_le_pow₀ h).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem lift_add (x y : E4) (k l : ℤ) :
    P.lift (x+y) (k+l) = P.lift x k + P.lift y l := by
  rw [lift,lift,lift,inner_add_right,Int.cast_add,add_sub_add_comm,mul_add,add_smul]
  abel

theorem lift_zsmul (x : E4) (k m : ℤ) :
    P.lift ((m:ℝ) • x) (m*k) = (m:ℝ) • P.lift x k := by
  rw [lift,lift,real_inner_smul_right,Int.cast_mul,← mul_sub,mul_left_comm u,
    mul_smul,smul_add]

theorem lift_vertical (k : ℤ) : P.lift 0 k = (k:ℝ) • u • D.v := by
  rw [lift,inner_zero_right,sub_zero,zero_add,mul_comm,mul_smul]

end FourierGaps.Progression
