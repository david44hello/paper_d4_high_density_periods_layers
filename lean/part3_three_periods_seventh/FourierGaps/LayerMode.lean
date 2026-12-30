-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.SliceMode
public import FourierGaps.ModeIsolation
public import FourierGaps.Slices

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace SchwartzMap Classical

theorem layer_mode {v : E4} {b : Frame} (h : NormalFrame v b)
    (p : E4) {χ : E4 → ℂ} {φ : 𝓢(ℝ, ℂ)} (hs : tsupport φ ⊆ Set.Ioo (-1) 1)
    (hχ : ∀ w ∈ spectrum3 v b, ∀ z ∈ spectrum3 v b, χ w ≠ 0 → χ z ≠ 0 → w = z)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (∑' ξ : LatticeDual (halfPeriod v b), phase4 p ξ.val * beam v χ φ (t • v - ξ.val)) =
      modePick v b p χ * φ t := by
  have hsupport (ξ : LatticeDual (halfPeriod v b))
      (hne : phase4 p ξ.val * beam v χ φ (t • v - ξ.val) ≠ 0) :
      ξ.val ∈ spectrum3 v b ∧ χ ξ.val ≠ 0 := by
    apply mode_isolation (χ := χ) h hs ht ξ
    intro hz
    exact hne (by rw [hz, mul_zero])
  by_cases he : ∃ w ∈ spectrum3 v b, χ w ≠ 0
  · let ξ₀ : LatticeDual (halfPeriod v b) :=
      ⟨he.choose, spectrum3_dual he.choose_spec.1⟩
    have hoff (ξ : LatticeDual (halfPeriod v b)) (hξ : ξ ≠ ξ₀) :
        phase4 p ξ.val * beam v χ φ (t • v - ξ.val) = 0 := by
      by_contra hne
      obtain ⟨hw, hwχ⟩ := hsupport ξ hne
      apply hξ
      apply Subtype.ext
      exact hχ ξ.val hw he.choose he.choose_spec.1 hwχ he.choose_spec.2
    have ho : ⟪v, ξ₀.val⟫_ℝ = 0 := he.choose_spec.1.1
    rw [tsum_eq_single ξ₀ hoff,
      beam_at (χ := χ) (φ := φ) (t := t) h.1 ho,
      modePick, dite_eq_left he, mul_assoc]
  · have hz (ξ : LatticeDual (halfPeriod v b)) :
        phase4 p ξ.val * beam v χ φ (t • v - ξ.val) = 0 := by
      by_contra hne
      exact he ⟨ξ.val, hsupport ξ hne⟩
    rw [modePick, dite_eq_right he, zero_mul]
    simp only [hz, tsum_zero]

end FourierGaps
