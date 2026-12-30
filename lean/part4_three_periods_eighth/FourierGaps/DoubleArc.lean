-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.DoubleGap

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

namespace Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical InnerProductSpace

private theorem double_arc_translate (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (𝓕 (SchwartzMap.compSubConstCLM ℂ (-1 : ℝ) φ)) x =
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) * (𝓕 φ) x := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_eq', Real.fourier_eq']
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun s : ℝ =>
      Complex.exp (((-2 * Real.pi * ⟪s, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ s)
    (-1 : ℝ)
  rw [← hshift, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [SchwartzMap.compSubConstCLM_apply, smul_eq_mul]
  rw [← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
  apply congrArg (fun z : ℂ => Complex.exp z * φ (s - (-1)))
  simp only [Real.inner_apply]
  push_cast
  ring

private theorem double_arc_separate (A B : SeqC) (c : ℂ) (hc : c ≠ 1)
    (h₀ : HasSum (fun n : ℤ => A n + B n) 0)
    (h₁ : HasSum (fun n : ℤ => A n + c * B n) 0) :
    HasSum A 0 ∧ HasSum B 0 := by
  have hB : HasSum B 0 := by
    have hs := HasSum.const_smul (c - 1)⁻¹ (h₁.sub h₀)
    rw [sub_zero, smul_zero] at hs
    refine hs.congr_fun ?_
    intro n
    change B n = (c - 1)⁻¹ • ((A n + c * B n) - (A n + B n))
    have he : (A n + c * B n) - (A n + B n) = (c - 1) * B n := by
      ring
    rw [smul_eq_mul, he, ← mul_assoc,
      inv_mul_cancel₀ (sub_ne_zero.mpr hc), one_mul]
  refine ⟨?_, hB⟩
  have hs := h₀.sub hB
  rw [sub_zero] at hs
  refine hs.congr_fun ?_
  intro n
  exact (add_sub_cancel_right (A n) (B n)).symm

set_option maxHeartbeats 600000 in
private theorem double_arc_sums {a b : SeqC} {H δ : ℝ}
    (hd : 0 < δ) (hd' : δ < 1) (hg : DoubleGap H δ a b)
    (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Set.Ioo (1 - H) (1 - (1 - H))) :
    HasSum (fun n : ℤ => a n * (𝓕 φ) (n : ℝ)) 0 ∧
    HasSum (fun n : ℤ => b n * (𝓕 φ) ((n : ℝ) + δ)) 0 := by
  rw [sub_sub_cancel] at hs
  have hφs : tsupport φ ⊆ Set.Ioo (-H) H := by
    intro s h
    obtain ⟨hl, hu⟩ := hs h
    exact ⟨by linarith only [hl], hu⟩
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ (-1 : ℝ) φ
  have hpre : tsupport ψ ⊆ (fun s : ℝ => s - (-1)) ⁻¹' tsupport φ := by
    have ht : Continuous (fun s : ℝ => s - (-1)) :=
      continuous_id.sub continuous_const
    refine closure_minimal ?_ ((isClosed_tsupport φ).preimage ht)
    intro s h
    change (SchwartzMap.compSubConstCLM ℂ (-1 : ℝ) φ) s ≠ 0 at h
    rw [SchwartzMap.compSubConstCLM_apply] at h
    change s - (-1) ∈ tsupport φ
    exact subset_tsupport φ h
  have hψs : tsupport ψ ⊆ Set.Ioo (-H) H := by
    intro s h
    have hx : 1 - H < s - (-1) ∧ s - (-1) < H := hs (hpre h)
    exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  have hψc : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport ψ)
      (hψs.trans Set.Ioo_subset_Icc_self)
  let c : ℂ := Complex.exp (2 * Real.pi * Complex.I * (δ : ℂ))
  have hδ : c ≠ 1 := by
    intro he
    obtain ⟨k, hk⟩ := (exp_two_pi_I_mul_real_eq_one_iff δ).mp he
    rw [hk] at hd hd'
    have hk₀ : (0 : ℤ) < k := by exact_mod_cast hd
    have hk₁ : k < 1 := by exact_mod_cast hd'
    omega
  refine double_arc_separate
    (fun n : ℤ => a n * (𝓕 φ) (n : ℝ))
    (fun n : ℤ => b n * (𝓕 φ) ((n : ℝ) + δ))
    c hδ (hg φ hc hφs) ?_
  refine (hg ψ hψc hψs).congr_fun ?_
  intro n
  have hn : Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) : ℂ)) = 1 :=
    (exp_two_pi_I_mul_real_eq_one_iff (n : ℝ)).mpr ⟨n, rfl⟩
  change a n * (𝓕 φ) (n : ℝ) + c * (b n * (𝓕 φ) ((n : ℝ) + δ)) =
    a n * (𝓕 ψ) (n : ℝ) + b n * (𝓕 ψ) ((n : ℝ) + δ)
  unfold ψ
  rw [double_arc_translate, double_arc_translate, Complex.ofReal_add,
    mul_add,Complex.exp_add,hn,one_mul,one_mul]
  exact congrArg (fun x => a n * (𝓕 φ) (n:ℝ) + x) (mul_left_comm c _ _)

theorem double_arcs {a b : SeqC} {H δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (ha : BoundedSeq a) (hb : BoundedSeq b) (hg : DoubleGap H δ a b) :
    Arc (1-H) a ∧ Arc (1-H) b := by
  constructor
  · refine ⟨ha, ?_⟩
    intro φ hc hs
    exact (double_arc_sums hd hd' hg φ hc hs).1
  · refine ⟨hb, ?_⟩
    intro φ hc hs
    obtain ⟨ψ, hψc, hψs, hψ⟩ := modulated φ hc (δ : ℂ)
    have hz := (double_arc_sums hd hd' hg ψ hψc (hψs.trans hs)).2
    refine hz.congr_fun ?_
    intro n
    have he : (δ : ℂ) - (((n : ℝ) + δ : ℝ) : ℂ) =
        ((0 : ℤ) : ℂ) - (n : ℂ) := by
      push_cast
      ring
    rw [hψ, he, band_shift φ 0 n, sub_zero]

end Line
end FourierGaps

end
end
