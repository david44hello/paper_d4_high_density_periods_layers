-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.TwinIdentity

/-!
# From the quadratic identity to two exponentials and a constant
Version 1.00. Subtract the conjugate identity to cancel the weighted product.
The remaining equation determines the derivative throughout the upper half-plane.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

variable {I : Type} {p : I → ℝ} {u h : ℝ} {w : I → ℂ}
  {f G A B E : ℂ → ℂ} {a b : ℝ}

theorem spin_ne (hu : 0 < u) : spin u ≠ 0 := by
  unfold spin
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (Complex.ofReal_ne_zero.mpr hu.ne')

theorem quad_cosine {c : ℂ} (hu : 0 < u) (hf : Differentiable ℂ f)
    (hde : ∀ z ∈ upper, HasDerivAt f ((E z - spin u) * f z) z)
    (hpos : ∀ z ∈ upper, G z = f z * (A z * B z - E z ^ 2))
    (hneg : ∀ z ∈ upper, LowerMirror G z = f z * (A z * B z - (E z - 2*spin u) ^ 2))
    (he : ∀ z, G z + (2*spin u)^2 * (conj c * Complex.exp (spin u*z)) = 0) :
    ∃ C : ℂ, ∀ z, f z = c * Complex.exp (-spin u*z) +
      conj c * Complex.exp (spin u*z) + C := by
  let T := fun z => f z - (c * Complex.exp (-spin u*z) + conj c * Complex.exp (spin u*z))
  have hlin (a : ℂ) (z : ℂ) : HasDerivAt (fun t : ℂ => a*t) a z := hasDerivAt_const_mul _
  have hd (z : ℂ) : HasDerivAt T (deriv f z -
      (c*(Complex.exp (-spin u*z)* -spin u) + conj c*(Complex.exp (spin u*z)*spin u))) z :=
    (hf z).hasDerivAt.fun_sub ((((hlin (-spin u) z).cexp).const_mul c).fun_add
      (((hlin (spin u) z).cexp).const_mul (conj c)))
  have ht : Differentiable ℂ T := fun z => (hd z).differentiableAt
  have hz : Set.EqOn (deriv T) 0 upper := by
    intro z hz
    have hh := he z
    have hh' := congrArg (fun t : ℂ => conj t) (he (conj z))
    simp only [map_add,map_mul,map_pow,map_ofNat,spin_conj,← Complex.exp_conj,
      starRingEnd_self_apply,map_zero] at hh'
    rw [hpos z hz] at hh
    rw [show conj (G (conj z)) = _ from hneg z hz] at hh'
    change deriv T z = 0
    rw [(hd z).deriv,(hde z hz).deriv]
    apply mul_left_cancel₀ (mul_ne_zero (show (4:ℂ) ≠ 0 by norm_num) (spin_ne hu))
    linear_combination hh' - hh
  have hopen : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im
  have hc : Convex ℝ upper :=
    (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).linear_preimage Complex.imLm
  have hi : Complex.I ∈ upper := by simp [upper]
  have hev : T =ᶠ[𝓝 Complex.I] (fun _ => T Complex.I) := by
    filter_upwards [hopen.mem_nhds hi] with z hz'
    exact hopen.is_const_of_deriv_eq_zero hc.isPreconnected ht.differentiableOn hz hz' hi
  have hglobal := (ht.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    ((differentiable_const (𝕜 := ℂ) (T Complex.I)).differentiableOn.analyticOnNhd isOpen_univ)
    isPreconnected_univ (Set.mem_univ _) hev
  refine ⟨T Complex.I,fun z => ?_⟩
  have hh := hglobal (Set.mem_univ z)
  exact (sub_eq_iff_eq_add'.mp hh)

theorem waves_simple_or_double {c C : ℂ} (hu : 0 < u) (hc : c ≠ 0)
    (he : ∀ z, f z = c * Complex.exp (-spin u*z) + conj c * Complex.exp (spin u*z) + C)
    (z : ℂ) (h : deriv f z = 0) : deriv (deriv f) z ≠ 0 := by
  have hlin (a : ℂ) (z : ℂ) : HasDerivAt (fun t : ℂ => a*t) a z := hasDerivAt_const_mul _
  have hd : deriv f = fun t => c*(Complex.exp (-spin u*t)* -spin u) +
      conj c*(Complex.exp (spin u*t)*spin u) := by
    funext t
    rw [funext he]
    exact (((((hlin (-spin u) t).cexp).const_mul c).fun_add
      (((hlin (spin u) t).cexp).const_mul (conj c))).add_const C).deriv
  have h2 := (((hlin (-spin u) z).cexp.mul_const (-spin u)).const_mul c).fun_add
    (((hlin (spin u) z).cexp.mul_const (spin u)).const_mul (conj c))
  rw [hd,h2.deriv]
  rw [hd] at h
  intro hh
  have hh' : 2 * c * Complex.exp (-spin u*z) * spin u ^ 2 = 0 := by
    linear_combination hh - spin u * h
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) (Complex.exp_ne_zero _))
    (pow_ne_zero 2 (spin_ne hu))) hh'

end FourierGaps.Line
