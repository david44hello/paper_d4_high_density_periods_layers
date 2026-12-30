-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.DoubleGap

@[expose] public section
noncomputable section
namespace FourierGaps.Line

set_option autoImplicit false

open scoped ComplexConjugate

theorem double_unit {F : ℂ → ℂ} {δ r : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (hr : 0 ≤ r) (hr' : r < 1/2)
    (hf : Growth r F) (hu : ∀ n : ℤ, ‖F n‖ = 1) (hv : ∀ n : ℤ, ‖F ((n:ℂ)+δ)‖ = 1) :
    ∀ z, F z * mirror F z = 1 := by
  have h := (hf.mul hf.reflect).sub_one (add_nonneg hr hr)
  have hu' (n : ℤ) : F n * mirror F n - 1 = 0 := by
    rw [mirror_sample F n, hu n, one_pow, Complex.ofReal_one, sub_self]
  obtain ⟨G, hg, hfac⟩ := sin_quotient h.1 hu'
  have hsin (n : ℤ) :
      Complex.sin ((Real.pi : ℂ) * ((n : ℂ) + δ)) ≠ 0 := by
    intro hs
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hs
    have he : (n : ℂ) + δ = (k : ℂ) := by
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      exact hk.trans (mul_comm (k : ℂ) (Real.pi : ℂ))
    have he' := congrArg Complex.re he
    simp only [Complex.add_re, Complex.intCast_re, Complex.ofReal_re] at he'
    have h₁ : (n : ℝ) < (k : ℝ) := by
      linarith only [hd, he']
    have h₂ : (k : ℝ) < (n : ℝ) + 1 := by
      linarith only [hd', he']
    have h₁' : n < k := by exact_mod_cast h₁
    have h₂' : k < n + 1 := by exact_mod_cast h₂
    omega
  have hv' (n : ℤ) : G ((n : ℂ) + δ) = 0 := by
    have hw : F ((n : ℂ) + δ) * mirror F ((n : ℂ) + δ) - 1 = 0 := by
      rw [mirror, map_add, map_intCast, Complex.conj_ofReal,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, hv n, one_pow,
        Complex.ofReal_one, sub_self]
    exact (mul_eq_zero.mp ((hfac ((n : ℂ) + δ)).symm.trans hw)).resolve_left (hsin n)
  have hshift : Growth (r + r - 1/2) (fun z : ℂ => G (z + δ)) := by
    obtain ⟨_, C, hC, hb⟩ := sin_growth (add_nonneg hr hr) h hg hfac
    have ht : Differentiable ℂ (fun z : ℂ => z + (δ : ℂ)) :=
      differentiable_id.add (differentiable_const (δ : ℂ))
    refine ⟨hg.comp ht, C, hC, ?_⟩
    intro z
    simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using hb (z + (δ : ℂ))
  have hz := sampling_zero (by linarith only [hr'] : r + r - 1/2 < 1/2) hshift hv'
  intro z
  have hz' : G z = 0 := by
    simpa only [sub_add_cancel] using hz (z - (δ : ℂ))
  apply sub_eq_zero.mp
  rw [hfac z, hz', mul_zero]

end FourierGaps.Line
