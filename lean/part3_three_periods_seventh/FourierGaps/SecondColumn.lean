-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Plane
import all FourierGaps.AcuteFrame

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

private theorem second_swap (x r s : E4) :
    LayerFrame.Same ![x,r,s] ![x,s,r] := by
  constructor
  · unfold covol
    apply congrArg Real.sqrt
    simp [Matrix.det_fin_three]
    ring
  · apply Set.Subset.antisymm
    all_goals
      rintro _ ⟨n, rfl⟩
      refine ⟨![n 0, n 2, n 1], ?_⟩
      simp [shift, Fin.sum_univ_three]
      abel

private theorem second_shear (x r s : E4) (j : Fin 3)
    (hj : (2 : Fin 3) ≠ j) (t : ℤ) :
    LayerFrame.Same ![x,r,s]
      ![x,r,s + (t : ℝ) • (![x,r,s] : Frame) j] := by
  have he : LayerFrame.shear ![x,r,s] 2 j t =
      ![x,r,s + (t : ℝ) • (![x,r,s] : Frame) j] := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact LayerFrame.shear_same ![x,r,s] (i := 2) (j := j) hj t

private theorem second_one_zero (b c : ℤ)
    (hb : ∀ t : ℤ, b.natAbs ≤ (b - c * t).natAbs)
    (hc : ∀ t : ℤ, c.natAbs ≤ (c - b * t).natAbs) :
    b = 0 ∨ c = 0 := by
  have h1 := hb 1
  have h2 := hb (-1)
  have h3 := hc 1
  have h4 := hc (-1)
  simp only [mul_neg, mul_one, sub_neg_eq_add] at h1 h2 h3 h4
  omega

-- Minimize the sum of the absolute values of the two trailing coefficients.
private theorem second_minimize {x p q y : E4}
    (hy : y ∈ Set.range (shift ![x,p,q])) :
    ∃ (z r : E4) (a k : ℤ), LayerFrame.Same ![x,p,q] ![x,z,r] ∧
      y = (a : ℝ) • x + (k : ℝ) • r := by
  let P (n : ℕ) := ∃ (r s : E4) (a b c : ℤ),
    LayerFrame.Same ![x,p,q] ![x,r,s] ∧
    y = (a : ℝ) • x + (b : ℝ) • r + (c : ℝ) • s ∧
    b.natAbs + c.natAbs = n
  have hp : ∃ n, P n := by
    obtain ⟨m, hm⟩ := hy
    refine ⟨_, p, q, m 0, m 1, m 2, ⟨rfl, rfl⟩, ?_, rfl⟩
    simpa [shift, Fin.sum_univ_three, add_assoc] using hm.symm
  obtain ⟨r, s, a, b, c, he, hrep, hsize⟩ := Nat.find_spec hp
  have hmove (u v : E4) (i j : ℤ)
      (hs : LayerFrame.Same ![x,p,q] ![x,u,v])
      (hv : y = (a : ℝ) • x + (i : ℝ) • u + (j : ℝ) • v)
      (hij : i.natAbs + j.natAbs = Nat.find hp) (t : ℤ) :
      i.natAbs ≤ (i - j * t).natAbs := by
    have hv' : y = (a : ℝ) • x + ((i - j * t : ℤ) : ℝ) • u +
        (j : ℝ) • (v + (t : ℝ) • u) := by
      rw [hv, Int.cast_sub, Int.cast_mul, sub_smul, mul_smul, smul_add]
      abel
    have hle : Nat.find hp ≤ (i - j * t).natAbs + j.natAbs :=
      Nat.find_min' hp ⟨u, v + (t : ℝ) • u, a, i - j * t, j,
        hs.trans (second_shear x u v 1 (by decide) t), hv', rfl⟩
    rw [← hij] at hle
    exact Nat.le_of_add_le_add_right hle
  have hswap := he.trans (second_swap x r s)
  have hb := hmove r s b c he hrep hsize
  have hc := hmove s r c b hswap
    (hrep.trans (add_right_comm _ _ _))
    ((Nat.add_comm c.natAbs b.natAbs).trans hsize)
  rcases second_one_zero b c hb hc with hb0 | hc0
  · refine ⟨r, s, a, c, he, ?_⟩
    simpa only [hb0, Int.cast_zero, zero_smul, add_zero] using hrep
  · refine ⟨s, r, a, b, hswap, ?_⟩
    simpa only [hc0, Int.cast_zero, zero_smul, add_zero] using hrep

private theorem second_shadow (x r : E4) (a k : ℝ) :
    shadow x (a • x + k • r) = k • shadow x r := by
  by_cases hx : x = 0
  · subst x
    simp [shadow]
  have hd : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hdiv : (a * ‖x‖ ^ 2 + k * ⟪x,r⟫_ℝ) / ‖x‖ ^ 2 =
      a + k * (⟪x,r⟫_ℝ / ‖x‖ ^ 2) := by
    rw [add_div, mul_div_cancel_right₀ a hd, mul_div_assoc]
  unfold shadow
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hdiv, add_smul, mul_smul, smul_sub]
  abel

theorem second_column {x p q y : E4}
    (hy : y ∈ Set.range (shift ![x,p,q])) (hne : shadow x y ≠ 0)
    (hm : ∀ z ∈ Set.range (shift ![x,p,q]), shadow x z ≠ 0 →
      ‖shadow x y‖ < 2 * ‖shadow x z‖) :
    ∃ z : E4, LayerFrame.Same ![x,p,q] ![x,y,z] := by
  obtain ⟨z, r, a, k, he, hrep⟩ := second_minimize hy
  have hs : shadow x y = (k : ℝ) • shadow x r := by
    rw [hrep, second_shadow]
  have hr : r ∈ Set.range (shift ![x,p,q]) := by
    rw [← he.2]
    exact LayerFrame.mem ![x,z,r] 2
  have hr0 : shadow x r ≠ 0 := by
    intro h
    apply hne
    rw [hs, h, smul_zero]
  have hk0 : k ≠ 0 := by
    intro h
    apply hne
    rw [hs, h, Int.cast_zero, zero_smul]
  have hlt := hm r hr hr0
  rw [hs, norm_smul, Real.norm_eq_abs] at hlt
  have hk : |(k : ℝ)| < 2 := by
    apply lt_of_not_ge
    intro h
    exact (not_le_of_gt hlt)
      (mul_le_mul_of_nonneg_right h (norm_nonneg (shadow x r)))
  have hki : |k| < 2 := by
    exact_mod_cast hk
  rw [abs_lt] at hki
  have hsign : k = 1 ∨ k = -1 := by omega
  have hframe : LayerFrame.Same ![x,p,q] ![x,z,(k : ℝ) • r] := by
    rcases hsign with h | h
    · rw [h, Int.cast_one, one_smul]
      exact he
    · rw [h, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
      exact he.trans (acute_neg_last x z r)
  have hlast : LayerFrame.Same ![x,p,q] ![x,z,y] := by
    rw [hrep, add_comm ((a : ℝ) • x)]
    exact hframe.trans (second_shear x z ((k : ℝ) • r) 0 (by decide) a)
  exact ⟨z, hlast.trans (second_swap x z y)⟩

end FourierGaps
end
end
