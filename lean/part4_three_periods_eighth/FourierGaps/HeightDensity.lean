-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Band

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

namespace Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical
open scoped InnerProductSpace

private theorem height_fourier_translate (ψ : 𝓢(ℝ, ℂ)) (u ξ : ℝ) :
    (𝓕 (SchwartzMap.compSubConstCLM ℂ u ψ)) ξ =
      verticalPhase u ξ * (𝓕 ψ) ξ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_eq', Real.fourier_eq']
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun y : ℝ =>
      Complex.exp (((-2 * Real.pi * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • ψ y) u
  rw [← hshift, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [SchwartzMap.compSubConstCLM_apply, verticalPhase, smul_eq_mul]
  rw [← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
  apply congrArg (fun z : ℂ => Complex.exp z * ψ (y - u))
  simp only [Real.inner_apply]
  push_cast
  ring

private theorem height_phase_eq (u t x : ℝ) (n : ℤ)
    (hn : (x - t) * u = (n : ℝ)) :
    verticalPhase u x = verticalPhase u t := by
  have harg :
      -2 * Real.pi * Complex.I * (u : ℂ) * (x : ℂ) =
        -2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ) -
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← Complex.ofReal_intCast, ← hn]
    push_cast
    ring
  unfold verticalPhase
  rw [harg, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

theorem comb_density {I : Type} {p : I → ℝ} {u : ℝ} (hu : 0 < u)
    (hp : Comb u p) (h : heightGap p (fun _ => 1) u 1) : 1 ≤ u := by
  apply le_of_not_gt
  intro hu1
  have hb : 0 < min u (1 - u) := lt_min hu (sub_pos.mpr hu1)
  obtain ⟨r, hr, hrb⟩ := exists_between hb
  obtain ⟨W, _, hc⟩ := window_exists hr hrb
  have hcu : W.c < u := lt_of_lt_of_le hc (min_le_left _ _)
  have hcr : W.c < 1 - u := lt_of_lt_of_le hc (min_le_right _ _)
  have hc1 : W.c < 1 := hcu.trans hu1
  obtain ⟨ψ, hψc, hψs, hψ0, _⟩ := W.test 0
  have hψsum : (∑' i : I, (𝓕 ψ) (p i)) = (u : ℂ) := by
    simpa only [one_mul, hψ0, mul_one] using
      (h ψ hψc (hψs.trans (Set.Icc_subset_Ioo (neg_lt_neg hc1) hc1))).tsum_eq
  let φ : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ u ψ
  have hφs : tsupport φ ⊆ Set.Icc (u - W.c) (u + W.c) := by
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    change (SchwartzMap.compSubConstCLM ℂ u ψ) x ≠ 0 at hx
    rw [SchwartzMap.compSubConstCLM_apply] at hx
    have hm : x - u ∈ tsupport ψ := subset_tsupport ψ hx
    obtain ⟨hl, hr'⟩ := hψs hm
    exact ⟨by linarith only [hl], by linarith only [hr']⟩
  have hφc : HasCompactSupport φ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport φ) hφs
  have hφ0 : φ 0 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    exact (not_le_of_gt (sub_pos.mpr hcu)) (hφs hm).1
  have hlo : -1 < u - W.c := by linarith only [hcu]
  have hhi : u + W.c < 1 := by linarith only [hcr]
  have hφsum : (∑' i : I, (𝓕 φ) (p i)) = 0 := by
    simpa only [one_mul, hφ0, mul_zero] using
      (h φ hφc (hφs.trans (Set.Icc_subset_Ioo hlo hhi))).tsum_eq
  obtain ⟨t, e, he⟩ := hp
  have hfourier (i : I) :
      (𝓕 φ) (p i) = verticalPhase u t * (𝓕 ψ) (p i) := by
    obtain ⟨n, rfl⟩ := e.surjective i
    have hn : (p (e n) - t) * u = (n : ℝ) := by
      rw [he n, add_sub_cancel_left, div_mul_cancel₀ _ hu.ne']
    dsimp only [φ]
    rw [height_fourier_translate, height_phase_eq u t (p (e n)) n hn]
  simp only [hfourier] at hφsum
  rw [tsum_mul_left, hψsum] at hφsum
  have hphase : verticalPhase u t ≠ 0 := Complex.exp_ne_zero _
  exact (mul_ne_zero hphase (Complex.ofReal_ne_zero.mpr hu.ne')) hφsum

end Line
end FourierGaps
