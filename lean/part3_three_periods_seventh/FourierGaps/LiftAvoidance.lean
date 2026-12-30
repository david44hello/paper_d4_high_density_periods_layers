-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Coherence
import all FourierGaps.HeightDensity

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

namespace Line

open MeasureTheory FourierTransform
open scoped Topology SchwartzMap Classical

theorem pure_avoid {u t h : ℝ} {A : ℂ} (ha : A ≠ 0) (hu : 0 < u) (_hh : 0 < h) {β : ℝ}
    (h0 : heightGap (fun n : ℤ => t + (n : ℝ) / u) (fun _ => 1) u 1)
    (hg : heightGap (fun n : ℤ => t + (n : ℝ) / u) (fun n => A * freq β (n : ℂ)) 0 h)
    (k : ℤ) : h ≤ |u * ((k : ℝ) - β)| := by
  apply le_of_not_gt
  intro hk
  let ξ : ℝ := u * (β - (k : ℝ))
  have hξ : |ξ| < h := by
    dsimp only [ξ]
    rw [← neg_sub (k : ℝ) β, mul_neg, abs_neg]
    exact hk
  have hb : 0 < min 1 (h - |ξ|) :=
    lt_min zero_lt_one (sub_pos.mpr hξ)
  obtain ⟨r, hr, hrb⟩ := exists_between hb
  obtain ⟨W, _, hc⟩ := window_exists hr hrb
  have hc1 : W.c < 1 := lt_of_lt_of_le hc (min_le_left _ _)
  have hch : W.c < h - |ξ| := lt_of_lt_of_le hc (min_le_right _ _)
  obtain ⟨ψ, hψc, hψs, hψ0, _⟩ := W.test 0
  have hψsum : (∑' n : ℤ, (𝓕 ψ) (t + (n : ℝ) / u)) = (u : ℂ) := by
    simpa only [one_mul, hψ0, mul_one] using
      (h0 ψ hψc (hψs.trans (Set.Icc_subset_Ioo (neg_lt_neg hc1) hc1))).tsum_eq
  let φ : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ ξ ψ
  have hφs : tsupport φ ⊆ Set.Icc (ξ - W.c) (ξ + W.c) := by
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    change (SchwartzMap.compSubConstCLM ℂ ξ ψ) x ≠ 0 at hx
    rw [SchwartzMap.compSubConstCLM_apply] at hx
    have hm : x - ξ ∈ tsupport ψ := subset_tsupport ψ hx
    obtain ⟨hl, hr'⟩ := hψs hm
    exact ⟨by linarith only [hl], by linarith only [hr']⟩
  have hφc : HasCompactSupport φ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport φ) hφs
  have hlo : -h < ξ - W.c := by
    linarith only [hch, neg_le_abs ξ]
  have hhi : ξ + W.c < h := by
    linarith only [hch, le_abs_self ξ]
  have hφsum :
      (∑' n : ℤ, A * freq β (n : ℂ) * (𝓕 φ) (t + (n : ℝ) / u)) = 0 := by
    simpa only [Complex.ofReal_zero, zero_mul] using
      (hg φ hφc (hφs.trans (Set.Icc_subset_Ioo hlo hhi))).tsum_eq
  have hphase (n : ℤ) :
      freq β (n : ℂ) * verticalPhase ξ (t + (n : ℝ) / u) =
        verticalPhase ξ t := by
    calc
      _ = verticalPhase ξ t *
          Complex.exp (((k * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
        unfold freq verticalPhase
        rw [← Complex.exp_add, ← Complex.exp_add]
        apply congrArg Complex.exp
        have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
        dsimp only [ξ]
        push_cast
        field_simp [hu']
        ring
      _ = _ := by
        rw [Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hfourier (n : ℤ) :
      A * freq β (n : ℂ) * (𝓕 φ) (t + (n : ℝ) / u) =
        (A * verticalPhase ξ t) * (𝓕 ψ) (t + (n : ℝ) / u) := by
    dsimp only [φ]
    rw [height_fourier_translate, ← mul_assoc,
      mul_assoc A (freq β (n : ℂ)), hphase n]
  simp only [hfourier] at hφsum
  rw [tsum_mul_left, hψsum] at hφsum
  have hp : verticalPhase ξ t ≠ 0 := Complex.exp_ne_zero _
  exact (mul_ne_zero (mul_ne_zero ha hp) (Complex.ofReal_ne_zero.mpr hu.ne')) hφsum

end Line
end FourierGaps

end
end
