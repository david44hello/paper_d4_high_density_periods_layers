-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Slices

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace SchwartzMap

private theorem beam_height {v : E4} (hv : ‖v‖ = 1) (t : ℝ) (ξ : E4) :
    ⟪v, t • v - ξ⟫_ℝ = t - ⟪v, ξ⟫_ℝ := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hv, one_pow, mul_one]

theorem beam_at {v : E4} (hv : ‖v‖ = 1) {χ : E4 → ℂ} {φ : 𝓢(ℝ, ℂ)}
    {t : ℝ} {ξ : E4} (ho : ⟪v, ξ⟫_ℝ = 0) :
    beam v χ φ (t • v - ξ) = χ ξ * φ t := by
  have hh : ⟪v, t • v - ξ⟫_ℝ = t := by
    rw [beam_height hv t ξ, ho, sub_zero]
  have hp : -horizontal v (t • v - ξ) = ξ := by
    rw [horizontal, hh, sub_right_comm, sub_self, zero_sub, neg_neg]
  rw [beam, hp, hh]

theorem spectrum3_dual {v : E4} {b : Frame} {ξ : E4} (hξ : ξ ∈ spectrum3 v b) :
    ξ ∈ dual4 (halfPeriod v b) := by
  obtain ⟨ho, hb⟩ := hξ
  change ∀ i : Fin 4, ∃ m : ℤ, ⟪ξ, halfPeriod v b i⟫_ℝ = (m : ℝ)
  intro i
  cases i using Fin.cases
  · refine ⟨0, ?_⟩
    rw [halfPeriod, Fin.cons_zero, real_inner_smul_right, real_inner_comm,
      ho, mul_zero, Int.cast_zero]
  · rename_i j
    simpa only [halfPeriod, Fin.cons_succ] using hb j

theorem mode_isolation {v : E4} {b : Frame} (h : NormalFrame v b)
    {χ : E4 → ℂ} {φ : 𝓢(ℝ, ℂ)} (hs : tsupport φ ⊆ Set.Ioo (-1) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (ξ : LatticeDual (halfPeriod v b)) (hne : beam v χ φ (t • v - ξ.val) ≠ 0) :
    ξ.val ∈ spectrum3 v b ∧ χ ξ.val ≠ 0 := by
  obtain ⟨m, hm⟩ := ξ.property 0
  have hm' : ⟪ξ.val, (1 / 2 : ℝ) • v⟫_ℝ = (m : ℝ) := by
    simpa only [halfPeriod, Fin.cons_zero] using hm
  rw [real_inner_smul_right, real_inner_comm] at hm'
  have he : ⟪v, ξ.val⟫_ℝ = 2 * (m : ℝ) := by
    linarith only [hm']
  have hφ : t - 2 * (m : ℝ) ∈ Function.support φ := by
    change φ (t - 2 * (m : ℝ)) ≠ 0
    intro hz
    apply hne
    rw [beam, beam_height h.1 t ξ.val, he, hz, mul_zero]
  have hi : t - 2 * (m : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 :=
    hs (subset_tsupport φ hφ)
  have hlo : (-1 : ℤ) < m := by
    have hr : (-1 : ℝ) < (m : ℝ) := by
      linarith only [ht.1, hi.2]
    exact_mod_cast hr
  have hhi : m < (1 : ℤ) := by
    have hr : (m : ℝ) < 1 := by
      linarith only [ht.2, hi.1]
    exact_mod_cast hr
  have hm0 : m = 0 := by omega
  have ho : ⟪v, ξ.val⟫_ℝ = 0 := by
    rw [he, hm0, Int.cast_zero, mul_zero]
  refine ⟨⟨ho, ?_⟩, ?_⟩
  · intro i
    simpa only [halfPeriod, Fin.cons_succ] using ξ.property i.succ
  · intro hz
    apply hne
    rw [beam_at (χ := χ) (φ := φ) (t := t) h.1 ho, hz, zero_mul]

end FourierGaps
