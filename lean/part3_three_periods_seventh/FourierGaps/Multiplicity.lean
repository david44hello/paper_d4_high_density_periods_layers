-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Twin

@[expose] public section
noncomputable section
namespace FourierGaps.Line

set_option autoImplicit false

open Filter
open scoped Topology

-- Agreement above the real axis determines both the value and the derivative.
private theorem multiplicity_upper {u v : ℂ → ℂ} {x : ℝ} {a b : ℂ}
    (hu : HasDerivAt u a (x : ℂ)) (hv : HasDerivAt v b (x : ℂ))
    (he : ∀ᶠ z in 𝓝[≠] (x : ℂ), 0 < z.im → u z = v z) :
    u x = v x ∧ a = b := by
  let p : ℝ → ℂ := fun t => (x : ℂ) + (t : ℂ) * Complex.I
  have hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
    have hc : Continuous p :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h := hc.tendsto 0
    simp only [p, Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (p t).im := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < ((x : ℂ) + (t : ℂ) * Complex.I).im
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add]
    exact ht
  have hp' : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝[≠] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hp, ?_⟩
    filter_upwards [hi] with t ht
    change p t ≠ (x : ℂ)
    intro h
    rw [h, Complex.ofReal_im] at ht
    exact (lt_irrefl (0 : ℝ)) ht
  have he' : ∀ᶠ t in 𝓝[>] (0 : ℝ), u (p t) = v (p t) := by
    filter_upwards [hp'.eventually he, hi] with t ht ht'
    exact ht ht'
  have hx : u x = v x :=
    tendsto_nhds_unique_of_eventuallyEq
      (hu.continuousAt.tendsto.comp hp) (hv.continuousAt.tendsto.comp hp) he'
  refine ⟨hx, tendsto_nhds_unique_of_eventuallyEq
    (hu.tendsto_slope.comp hp') (hv.tendsto_slope.comp hp') ?_⟩
  filter_upwards [he'] with t ht
  change slope u (x : ℂ) (p t) = slope v (x : ℂ) (p t)
  simp only [slope_def_field, ht, hx]

-- Differentiate the factorization f(z) = (z - a) q(z) twice.
private theorem multiplicity_second {f q : ℂ → ℂ} {a : ℂ}
    (hq : Differentiable ℂ q)
    (h : ∀ z : ℂ, (z - a) * q z = f z) :
    deriv (deriv f) a = 2 * deriv q a := by
  have hf : f = fun z : ℂ => (z - a) * q z :=
    funext fun z => (h z).symm
  have hl (z : ℂ) : HasDerivAt (fun w : ℂ => w - a) 1 z :=
    (hasDerivAt_id z).sub_const a
  have hd : deriv f = fun z : ℂ => q z + (z - a) * deriv q z := by
    funext z
    rw [hf]
    simpa only [one_mul] using
      ((hl z).fun_mul (hq z).hasDerivAt).deriv
  rw [hd]
  simpa only [sub_self, zero_mul, one_mul, add_zero, two_mul] using
    ((hq a).hasDerivAt.fun_add
      ((hl a).fun_mul (hq.deriv a).hasDerivAt)).deriv

theorem multiplicity {f g : ℂ → ℂ} {x : ℝ} {n : ℕ}
    (hf : Differentiable ℂ f) (hg : AnalyticAt ℂ g (x:ℂ)) (hz : f x = 0)
    (he : ∀ᶠ z in 𝓝[≠] (x:ℂ), 0 < z.im →
      deriv f z = (g z + (n:ℂ)/(z-x)) * f z) :
    (deriv f x ≠ 0 → n = 1) ∧
    (deriv f x = 0 → deriv (deriv f) x ≠ 0 → n = 2) := by
  let q : ℂ → ℂ := dslope f (x : ℂ)
  have hq : Differentiable ℂ q := fun z =>
    ((hf.analyticAt z).dslope (x : ℂ)).differentiableAt
  have hq0 : q x = deriv f x := by
    simp only [q, dslope_same]
  have hfac (z : ℂ) : (z - (x : ℂ)) * q z = f z := by
    simpa only [q, smul_eq_mul] using sub_smul_dslope_of_zero hz z
  -- Clear the pole and use the analytic quotient at the zero.
  have he' : ∀ᶠ z in 𝓝[≠] (x : ℂ), 0 < z.im →
      deriv f z = g z * f z + (n : ℂ) * q z := by
    filter_upwards [he, self_mem_nhdsWithin] with z h hne
    intro him
    have hd : z - (x : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    apply mul_left_cancel₀ hd
    calc
      (z - (x : ℂ)) * deriv f z =
          ((z - x) * g z + (n : ℂ)) * f z := by
        rw [h him, ← mul_assoc, mul_add,
          mul_comm (z - (x : ℂ)) ((n : ℂ) / (z - x)),
          div_mul_cancel₀ _ hd]
      _ = (z - x) * (g z * f z + (n : ℂ) * q z) := by
        rw [add_mul, mul_add, mul_left_comm (z - (x : ℂ)) (n : ℂ),
          hfac z, mul_assoc]
  have hr : HasDerivAt (fun z : ℂ => g z * f z + (n : ℂ) * q z)
      (deriv g x * f x + g x * deriv f x + (n : ℂ) * deriv q x)
      (x : ℂ) :=
    (hg.differentiableAt.hasDerivAt.fun_mul (hf (x : ℂ)).hasDerivAt).fun_add
      ((hq (x : ℂ)).hasDerivAt.const_mul (n : ℂ))
  obtain ⟨h₁, h₂⟩ := multiplicity_upper (x := x)
    (hf.deriv (x : ℂ)).hasDerivAt hr he'
  simp only [hz, mul_zero, zero_add, hq0] at h₁
  constructor
  · intro hn
    have hc : (n : ℂ) = 1 :=
      mul_right_cancel₀ hn (h₁.symm.trans (one_mul _).symm)
    exact_mod_cast hc
  · intro hzero hn
    simp only [hz, hzero, mul_zero, zero_add] at h₂
    have hsec : deriv (deriv f) x = 2 * deriv q x :=
      multiplicity_second (a := (x : ℂ)) (f := f) hq hfac
    have hne : deriv q x ≠ 0 := by
      intro h
      apply hn
      rw [hsec, h, mul_zero]
    have hc : (n : ℂ) = 2 :=
      mul_right_cancel₀ hne (h₂.symm.trans hsec)
    exact_mod_cast hc

end FourierGaps.Line
