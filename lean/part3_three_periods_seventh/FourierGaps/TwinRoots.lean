-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Twin

@[expose] public section
noncomputable section
namespace FourierGaps.Line

set_option autoImplicit false

open scoped ComplexConjugate

private theorem twin_spin (u x : ℝ) :
    spin u * (x : ℂ) =
      ((x * (u / 2) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
  unfold spin
  push_cast
  ring

private theorem twin_progression (u : ℝ) (hu : 0 < u) (x t τ : ℝ) :
    Complex.exp (spin u * ((x : ℂ) - (t : ℂ))) =
      Complex.exp (spin u * (τ : ℂ)) ↔
    ∃ n : ℤ, x = t + (n : ℝ) / (u / 2) + τ := by
  have hq : 0 < u / 2 := half_pos hu
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  calc
    _ ↔ Complex.exp (spin u * ((x : ℂ) - (t : ℂ)) -
          spin u * (τ : ℂ)) = 1 := by
      rw [Complex.exp_sub, div_eq_iff (Complex.exp_ne_zero _), one_mul]
    _ ↔ ∃ n : ℤ, (x - t - τ) * (u / 2) = (n : ℝ) := by
      rw [← mul_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        twin_spin u (x - t - τ), Complex.exp_eq_one_iff]
      apply exists_congr
      intro n
      constructor
      · intro hn
        apply Complex.ofReal_injective
        apply mul_right_cancel₀ hd
        rw [hn]
        push_cast
        ring
      · intro hn
        rw [hn]
        push_cast
        ring
    _ ↔ _ := by
      apply exists_congr
      intro n
      rw [← eq_div_iff hq.ne']
      constructor <;> intro h <;> linarith only [h]

-- Choose the representative of the second argument in [0, 2π).
private theorem twin_offset (u : ℝ) (hu : 0 < u) (r : ℂ) (hr : ‖r‖ = 1) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ < 1 / (u / 2) ∧
      Complex.exp (spin u * (τ : ℂ)) = r ∧ (r = 1 ↔ τ = 0) := by
  have hq : 0 < u / 2 := half_pos hu
  let a : ℝ := Complex.arg r / (2 * Real.pi)
  let τ : ℝ := (a - (⌊a⌋ : ℝ)) / (u / 2)
  have ha : a * (2 * Real.pi) = Complex.arg r :=
    div_mul_cancel₀ (Complex.arg r) (show 2 * Real.pi ≠ 0 by positivity)
  have hτ : τ * (u / 2) = a - (⌊a⌋ : ℝ) :=
    div_mul_cancel₀ (a - (⌊a⌋ : ℝ)) hq.ne'
  have hlow : 0 ≤ τ :=
    div_nonneg (sub_nonneg.mpr (Int.floor_le a)) hq.le
  have hupp : τ < 1 / (u / 2) := by
    have h : a - (⌊a⌋ : ℝ) < 1 := by
      linarith only [Int.lt_floor_add_one a]
    exact (div_lt_div_iff_of_pos_right hq).mpr h
  have harg :
      spin u * (τ : ℂ) =
        (Complex.arg r : ℂ) * Complex.I -
          (⌊a⌋ : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [twin_spin u τ, hτ, ← ha]
    push_cast
    ring
  have he : Complex.exp (spin u * (τ : ℂ)) = r := by
    rw [harg, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    simpa only [hr, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I r
  refine ⟨τ, hlow, hupp, he, ?_⟩
  constructor
  · intro h
    simp [τ, a, h]
  · intro h
    rw [← he, h, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

-- After multiplication by y = exp (b * (z - t)), the quadratic
-- factors as D * (y - 1) * (y - r).
private theorem twin_quadratic (b A B C : ℂ) (hb : b ≠ 0)
    (f : ℂ → ℂ)
    (hf : ∀ z, f z = A * Complex.exp (-b * z) +
      B * Complex.exp (b * z) + C)
    (t : ℂ) (ht : f t = 0) (D r : ℂ) (hD : D ≠ 0)
    (hpos : B * Complex.exp (b * t) = D)
    (hneg : A * Complex.exp (-b * t) = D * r)
    (z : ℂ) :
    (f z = 0 ↔ Complex.exp (b * (z - t)) = 1 ∨
      Complex.exp (b * (z - t)) = r) ∧
    (f z = 0 → (deriv f z = 0 ↔ r = 1)) := by
  let y : ℂ := Complex.exp (b * (z - t))
  have hy : y ≠ 0 := Complex.exp_ne_zero _
  have hC : C = -(D * r + D) := by
    calc
      C = f t - (D * r + D) := by
        rw [hf t, hneg, hpos, add_sub_cancel_left]
      _ = _ := by rw [ht, zero_sub]
  have hn : A * Complex.exp (-b * z) * y = D * r := by
    dsimp only [y]
    rw [mul_assoc A, ← Complex.exp_add,
      show -b * z + b * (z - t) = -b * t by ring, hneg]
  have hp : B * Complex.exp (b * z) = D * y := by
    dsimp only [y]
    rw [← hpos, mul_assoc B, ← Complex.exp_add,
      show b * t + b * (z - t) = b * z by ring]
  have hfactor : f z * y = D * ((y - 1) * (y - r)) := by
    rw [hf z, add_mul, add_mul, hn, hp, hC]
    ring
  have hzeros : f z = 0 ↔ y = 1 ∨ y = r := by
    calc
      f z = 0 ↔ f z * y = 0 := by
        rw [mul_eq_zero, or_iff_left hy]
      _ ↔ _ := by
        rw [hfactor, mul_eq_zero, or_iff_right hD, mul_eq_zero,
          sub_eq_zero, sub_eq_zero]
  refine ⟨hzeros, ?_⟩
  intro hz
  have hlin (c : ℂ) : HasDerivAt (fun w : ℂ => c * w) c z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul c
  have hfun :
      f = fun w : ℂ =>
        A * Complex.exp (-b * w) + B * Complex.exp (b * w) + C :=
    funext hf
  have hd : HasDerivAt f
      (A * (Complex.exp (-b * z) * (-b)) +
        B * (Complex.exp (b * z) * b)) z := by
    rw [hfun]
    exact (((hlin (-b)).cexp.const_mul A).fun_add
      ((hlin b).cexp.const_mul B)).add_const C
  have hderiv : deriv f z = (b * D) * ((y - 1) + (y - r)) := by
    calc
      deriv f z = b * (2 * (B * Complex.exp (b * z)) + C - f z) := by
        rw [hd.deriv, hf z]
        ring
      _ = _ := by
        rw [hp, hC, hz]
        ring
  rw [hderiv, mul_eq_zero, or_iff_right (mul_ne_zero hb hD)]
  rcases hzeros.mp hz with hy1 | hyr
  · rw [hy1, sub_self, zero_add, sub_eq_zero, eq_comm]
  · rw [hyr, sub_self, add_zero, sub_eq_zero]

theorem twin_roots {u : ℝ} (hu : 0 < u) {A C : ℂ} (ha : A ≠ 0)
    {f : ℂ → ℂ} (he : ∀ z, f z = A * Complex.exp (-(spin u) * z) +
      conj A * Complex.exp (spin u * z) + C) {t : ℝ} (ht : f t = 0) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ < 1/(u/2) ∧
      (∀ x : ℝ, f x = 0 ↔ (∃ n : ℤ, x = t + (n:ℝ)/(u/2)) ∨
        (∃ n : ℤ, x = t + (n:ℝ)/(u/2) + τ)) ∧
      ∀ x : ℝ, f x = 0 → (deriv f x = 0 ↔ τ = 0) := by
  have hb : spin u ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      (Complex.ofReal_ne_zero.mpr hu.ne')
  let D : ℂ := conj A * Complex.exp (spin u * (t : ℂ))
  let r : ℂ := (A * Complex.exp (-(spin u) * (t : ℂ))) / D
  have hre : (spin u * (t : ℂ)).re = 0 := by
    simp [spin, Complex.mul_re]
  have hDn : ‖D‖ = ‖A‖ := by
    dsimp only [D]
    rw [norm_mul, Complex.norm_conj, Complex.norm_exp, hre,
      Real.exp_zero, mul_one]
  have hD : D ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hDn]
    exact norm_ne_zero_iff.mpr ha
  have hr : ‖r‖ = 1 := by
    dsimp only [r]
    rw [norm_div, norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re,
      hre, neg_zero, Real.exp_zero, mul_one, hDn,
      div_self (norm_ne_zero_iff.mpr ha)]
  have hprod : A * Complex.exp (-(spin u) * (t : ℂ)) = D * r := by
    rw [mul_comm D r]
    exact (div_mul_cancel₀ _ hD).symm
  have hroots := twin_quadratic (spin u) A (conj A) C hb f he
    (t : ℂ) ht D r hD rfl hprod
  obtain ⟨τ, hτ₀, hτ₁, hτ, heq⟩ := twin_offset u hu r hr
  refine ⟨τ, hτ₀, hτ₁, ?_, ?_⟩
  · intro x
    have hfirst :
        Complex.exp (spin u * ((x : ℂ) - (t : ℂ))) = 1 ↔
          ∃ n : ℤ, x = t + (n : ℝ) / (u / 2) := by
      simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, add_zero]
        using twin_progression u hu x t 0
    rw [(hroots (x : ℂ)).1, ← hτ, hfirst, twin_progression u hu x t τ]
  · intro x hx
    exact ((hroots (x : ℂ)).2 hx).trans heq

end FourierGaps.Line
