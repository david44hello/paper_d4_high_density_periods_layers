-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic
public import D4GaussianOptimality.Defs
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality

theorem third_order_estimate (f : E4 → ℝ) (hc : ContDiff ℝ 3 f)
    (x u : E4) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖iteratedFDeriv ℝ 3 f (x + s • u)‖ ≤ C) :
    |f (x + u) - f x - fderiv ℝ f x u -
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![u,u]| ≤ C * ‖u‖ ^ 3 := by
  let L : ℝ →L[ℝ] E4 := ContinuousLinearMap.toSpanSingleton ℝ u
  let g : ℝ → ℝ := (fun y : E4 => f (x + y)) ∘ L
  have htrans : ContDiff ℝ 3 (fun y : E4 => x + y) :=
    (contDiff_const (c := x)).add contDiff_id
  have hshift : ContDiff ℝ (3 : ℕ) (fun y : E4 => f (x + y)) :=
    hc.comp htrans
  have hg : ContDiff ℝ (3 : ℕ) g :=
    hshift.comp L.contDiff
  have hg0 : g 0 = f x := by
    simp [g, L]
  have hg1 : g 1 = f (x + u) := by
    simp [g, L]
  -- Restrict each Fréchet derivative to the direction u.
  have hline (k : ℕ) (hk : k ≤ 3) (s : ℝ) :
      iteratedDeriv k g s =
        iteratedFDeriv ℝ k f (x + s • u) (fun _ : Fin k => u) := by
    unfold g
    rw [iteratedDeriv_eq_iteratedFDeriv,
      L.iteratedFDeriv_comp_right (i := k) hshift s (Nat.cast_le.mpr hk),
      iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) k x (L s),
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp only [L, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  -- At the left endpoint the derivatives within the interval agree
  -- with the unrestricted derivatives.
  have hzero (k : ℕ) (hk : k ≤ 3) :
      iteratedDerivWithin k g (Set.uIcc 0 1) 0 =
        iteratedFDeriv ℝ k f x (fun _ : Fin k => u) := by
    have hgk : ContDiff ℝ k g := hg.of_le (Nat.cast_le.mpr hk)
    have hw : iteratedDerivWithin k g (Set.uIcc 0 1) 0 =
        iteratedDeriv k g 0 :=
      iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_uIcc zero_ne_one) hgk.contDiffAt Set.left_mem_uIcc
    rw [hw, hline k hk 0, zero_smul, add_zero]
  have hpair : (fun _ : Fin 2 => u) = ![u,u] := by
    funext i
    fin_cases i <;> rfl
  have hpoly : taylorWithinEval g 2 (Set.uIcc 0 1) 0 1 =
      f x + fderiv ℝ f x u +
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![u,u] := by
    have ht1 := taylorWithinEval_succ g 0 (Set.uIcc 0 1) 0 1
    have ht2 := taylorWithinEval_succ g 1 (Set.uIcc 0 1) 0 1
    simp only [Nat.reduceAdd] at ht1 ht2
    rw [ht2, ht1, taylor_within_zero_eval, hg0,
      hzero 1 (by norm_num), hzero 2 (by norm_num),
      iteratedFDeriv_one_apply, hpair]
    norm_num [Nat.factorial, smul_eq_mul, one_div]
  -- Apply Taylor's theorem with the Lagrange remainder.
  obtain ⟨s, hs, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv
      (f := g) (n := 2) (x₀ := 0) (x := 1) zero_ne_one hg.contDiffOn
  rw [Set.uIoo_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)] at hs
  have hbound : |iteratedDeriv 3 g s| ≤ C * ‖u‖ ^ 3 := by
    rw [hline 3 le_rfl s, ← Real.norm_eq_abs]
    simpa only [Fin.prod_const] using
      (ContinuousMultilinearMap.le_of_opNorm_le
        (h s hs.1.le hs.2.le) (fun _ : Fin 3 => u))
  have hr : g 1 - taylorWithinEval g 2 (Set.uIcc 0 1) 0 1 =
      iteratedDeriv 3 g s / 6 := by
    rw [hrem]
    norm_num [Nat.factorial]
  rw [hg1, hpoly, sub_add_eq_sub_sub, sub_add_eq_sub_sub] at hr
  rw [hr, abs_div, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
  calc
    |iteratedDeriv 3 g s| / 6 ≤ (C * ‖u‖ ^ 3) / 6 :=
      div_le_div_of_nonneg_right hbound (by norm_num)
    _ ≤ C * ‖u‖ ^ 3 :=
      div_le_self (mul_nonneg hC (pow_nonneg (norm_nonneg u) 3)) (by norm_num)

end FourierGaps
