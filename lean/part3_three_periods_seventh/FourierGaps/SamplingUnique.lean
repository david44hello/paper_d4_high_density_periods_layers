-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.GrowthAlgebra
public import FourierGaps.SinGrowth
public import FourierGaps.SinQuotient

/-!
# Uniqueness below the sampling threshold
Version 1.00. Dividing out the zeros on one integer grid reduces the
growth radius by one half. The product argument is valid for arbitrary bounded samples.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open scoped ComplexConjugate

variable {F G : ℂ → ℂ} {r s : ℝ}

theorem sampling_zero (hr : r < 1/2) (hf : Growth r F) (h : ∀ n : ℤ, F n = 0) :
    ∀ z, F z = 0 := by
  rcases lt_or_ge r 0 with hneg|hpos
  · exact hf.zero hneg
  obtain ⟨G,hg,hf'⟩ := sin_quotient hf.1 h
  have hz := (sin_growth hpos hf hg hf').zero (sub_neg.mpr hr)
  intro z
  rw [hf',hz,mul_zero]

theorem product_persistence (h : r+s < 1/2) (hf : Growth r F) (hg : Growth s G)
    {x y : ℂ} (hx : F x ≠ 0) (hy : G y ≠ 0) : ∃ n : ℤ, F n ≠ 0 ∧ G n ≠ 0 := by
  by_contra! he
  have hz (n : ℤ) : F n * G n = 0 := by
    by_cases hn : F n = 0
    · rw [hn,zero_mul]
    · rw [he _ hn,mul_zero]
  exact hy (entire_product_zero hf.1 hg.1 (sampling_zero h (hf.mul hg) hz) hx y)

theorem unit_samples (hr : 0 ≤ r) (hs : r < 1/4) (hf : Growth r F)
    (hu : ∀ n : ℤ, ‖F n‖ = 1) : ∀ z, F z * mirror F z = 1 := by
  have h := (hf.mul hf.reflect).sub_one (add_nonneg hr hr)
  have hz := sampling_zero (by linarith only [hs] : r+r < 1/2) h (by
    intro n
    simp only [mirror_sample, hu, one_pow,Complex.ofReal_one,sub_self])
  intro z
  exact sub_eq_zero.mp (hz z)

theorem cubic_samples (hr : 0 ≤ r) (hs : r < 1/6) (hf : Growth r F)
    (hu : ∀ n : ℤ, ‖F n‖ = 0 ∨ ‖F n‖ = 1) {x : ℂ} (hx : F x ≠ 0) :
    ∀ z, F z * mirror F z = 1 := by
  have h := (hf.mul hf.reflect).sub_one (add_nonneg hr hr)
  have hz := sampling_zero (by linarith only [hs] : r+(r+r) < 1/2) (hf.mul h) (by
    intro n
    rcases hu n with hn|hn
    · rw [norm_eq_zero.mp hn,zero_mul]
    · simp only [mirror_sample,hn,one_pow,Complex.ofReal_one,sub_self,mul_zero])
  intro z
  exact sub_eq_zero.mp (entire_product_zero hf.1 h.1 hz hx z)

end FourierGaps.Line
