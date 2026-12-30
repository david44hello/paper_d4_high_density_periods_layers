-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineKernel

@[expose] public section
noncomputable section
namespace FourierGaps
namespace Line

set_option autoImplicit false

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate ContDiff

private theorem combZeros_shift (A B b : ℂ) (ha : A ≠ 0)
    (f : ℂ → ℂ)
    (hf : ∀ z, f z = A * Complex.exp (-b * z) + B * Complex.exp (b * z))
    (t : ℂ) (ht : f t = 0) (z : ℂ) :
    f z = 0 ↔ Complex.exp (2 * b * (z - t)) = 1 := by
  have hmul (w : ℂ) :
      f w * Complex.exp (-b * w) = A * Complex.exp (-2 * b * w) + B := by
    rw [hf w, add_mul, mul_assoc A, mul_assoc B,
      ← Complex.exp_add, ← Complex.exp_add,
      show -b * w + -b * w = -2 * b * w by ring,
      show b * w + -b * w = 0 by ring,
      Complex.exp_zero, mul_one]
  have hsub :
      f z * Complex.exp (-b * z) =
        A * (Complex.exp (-2 * b * z) - Complex.exp (-2 * b * t)) := by
    calc
      _ = f z * Complex.exp (-b * z) - f t * Complex.exp (-b * t) := by
        rw [ht, zero_mul, sub_zero]
      _ = _ := by
        rw [hmul z, hmul t]
        ring
  calc
    f z = 0 ↔ f z * Complex.exp (-b * z) = 0 := by
      rw [mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]
    _ ↔ Complex.exp (-2 * b * t) = Complex.exp (-2 * b * z) := by
      rw [hsub, mul_eq_zero, or_iff_right ha, sub_eq_zero, eq_comm]
    _ ↔ Complex.exp (2 * b * (z - t)) = 1 := by
      rw [show 2 * b * (z - t) = -2 * b * t - (-2 * b * z) by ring,
        Complex.exp_sub, div_eq_iff (Complex.exp_ne_zero _), one_mul]

private theorem combZeros_period (ρ : ℝ) (hρ : 0 < ρ) (t x : ℝ) :
    Complex.exp (2 * (Complex.I * Real.pi * (ρ : ℂ)) *
      ((x : ℂ) - (t : ℂ))) = 1 ↔
    ∃ n : ℤ, x = t + (n : ℝ) / ρ := by
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have harg :
      2 * (Complex.I * Real.pi * (ρ : ℂ)) * ((x : ℂ) - (t : ℂ)) =
        (((x - t) * ρ : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_eq_one_iff]
  apply exists_congr
  intro n
  constructor
  · intro hn
    have hmul : (x - t) * ρ = (n : ℝ) := by
      apply Complex.ofReal_injective
      apply mul_right_cancel₀ hd
      rw [hn]; push_cast; ring
    have hdiv : x - t = (n : ℝ) / ρ := (eq_div_iff hρ.ne').mpr hmul
    rw [← hdiv]
    ring
  · intro hx
    rw [hx, add_sub_cancel_left, div_mul_cancel₀ _ hρ.ne']; push_cast; ring

private theorem combZeros_simple (A B b : ℂ) (ha : A ≠ 0) (hb : b ≠ 0)
    (f : ℂ → ℂ)
    (hf : ∀ z, f z = A * Complex.exp (-b * z) + B * Complex.exp (b * z))
    (z : ℂ) (hz : f z = 0) :
    deriv f z ≠ 0 := by
  have hlin (c : ℂ) : HasDerivAt (fun w : ℂ => c * w) c z := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul c
  have hfun :
      f = fun w : ℂ => A * Complex.exp (-b * w) + B * Complex.exp (b * w) :=
    funext hf
  have hd : HasDerivAt f
      (A * (Complex.exp (-b * z) * (-b)) + B * (Complex.exp (b * z) * b)) z := by
    rw [hfun]
    exact ((hlin (-b)).cexp.const_mul A).add ((hlin b).cexp.const_mul B)
  have hderiv : deriv f z = -(2 * b * A * Complex.exp (-b * z)) := by
    calc
      deriv f z = f z * b - 2 * b * A * Complex.exp (-b * z) := by
        rw [hd.deriv, hf z]
        ring
      _ = _ := by rw [hz, zero_mul, zero_sub]
  rw [hderiv]
  exact neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb) ha)
      (Complex.exp_ne_zero _))

theorem comb_of_exponential {I : Type} {p : I → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {A : ℂ} (ha : A ≠ 0)
    (f : ℂ → ℂ)
    (hf : ∀ z, f z = A * Complex.exp (-Complex.I * Real.pi * ρ * z) +
      conj A * Complex.exp (Complex.I * Real.pi * ρ * z))
    (hz : ∀ x : ℝ, f x = 0 ↔ ∃ i, p i = x)
    (hm : ∀ i j, i ≠ j → p i = p j → deriv f (p i) = 0)
    (hi : Nonempty I) : Comb ρ p := by
  classical
  let b : ℂ := Complex.I * Real.pi * ρ
  have hb : b ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      (Complex.ofReal_ne_zero.mpr hρ.ne')
  have hform (z : ℂ) :
      f z = A * Complex.exp (-b * z) + conj A * Complex.exp (b * z) := by
    simpa only [b, neg_mul] using hf z
  obtain ⟨i₀⟩ := hi
  let t : ℝ := p i₀
  have ht : f t = 0 := (hz t).mpr ⟨i₀, rfl⟩
  have hzeros (x : ℝ) :
      (∃ i, p i = x) ↔ ∃ n : ℤ, x = t + (n : ℝ) / ρ := by
    rw [← hz x]
    exact (combZeros_shift A (conj A) b ha f hform t ht x).trans
      (combZeros_period ρ hρ t x)
  have hp : Function.Injective p := by
    intro i j hij
    by_contra hne
    have hroot : f (p i) = 0 := (hz (p i)).mpr ⟨i, rfl⟩
    exact combZeros_simple A (conj A) b ha hb f hform (p i) hroot
      (hm i j hne hij)
  have hall (n : ℤ) : ∃ i, p i = t + (n : ℝ) / ρ :=
    (hzeros (t + (n : ℝ) / ρ)).mpr ⟨n, rfl⟩
  let e : ℤ → I := fun n => Classical.choose (hall n)
  have he (n : ℤ) : p (e n) = t + (n : ℝ) / ρ :=
    Classical.choose_spec (hall n)
  have hein : Function.Injective e := by
    intro m n hmn
    have heq := congrArg p hmn
    rw [he m, he n] at heq
    have hdiv : (m : ℝ) / ρ = (n : ℝ) / ρ := add_left_cancel heq
    have hcast : (m : ℝ) = (n : ℝ) := by
      calc
        (m : ℝ) = (m : ℝ) / ρ * ρ := (div_mul_cancel₀ _ hρ.ne').symm
        _ = (n : ℝ) := by rw [hdiv, div_mul_cancel₀ _ hρ.ne']
    exact_mod_cast hcast
  have hesurj : Function.Surjective e := by
    intro i
    obtain ⟨n, hn⟩ := (hzeros (p i)).mp ⟨i, rfl⟩
    exact ⟨n, hp ((he n).trans hn.symm)⟩
  exact ⟨t, Equiv.ofBijective e ⟨hein, hesurj⟩, he⟩

end Line
end FourierGaps
