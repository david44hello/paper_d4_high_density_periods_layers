-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Band

@[expose] public section
noncomputable section
namespace FourierGaps.Line

set_option autoImplicit false

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical ContDiff

private theorem mode_arc_rescale (u : ℝ) (hu : 0 < u) (g : ℝ → ℂ) :
    (∫ s : ℝ, g (s / u + 1 / 2)) = (u : ℂ) * (∫ x : ℝ, g x) := by
  have hs := Measure.integral_comp_mul_left
    (fun x : ℝ => g (x + 1 / 2)) u⁻¹
  rw [inv_inv, abs_of_pos hu, Complex.real_smul,
    integral_add_right_eq_self (μ := (volume : Measure ℝ)) g (1 / 2 : ℝ)] at hs
  have hdiv (s : ℝ) : u⁻¹ * s = s / u := by
    rw [div_eq_mul_inv, mul_comm]
  simpa only [hdiv] using hs

private theorem mode_arc_fourier (u t : ℝ) (hu : 0 < u)
    (ψ φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ s : ℝ, φ s = freq s (t : ℂ) * ψ (s / u + 1 / 2))
    (n : ℤ) :
    (𝓕 φ) (t + (n : ℝ) / u) =
      (u : ℂ) * (freq (1 / 2) (n : ℂ) * (𝓕 ψ) (n : ℝ)) := by
  rw [SchwartzMap.fourier_coe φ, SchwartzMap.fourier_coe ψ,
    Real.fourier_eq', Real.fourier_eq',
    ← integral_const_mul (freq (1 / 2) (n : ℂ)),
    ← mode_arc_rescale u hu]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [smul_eq_mul, Real.inner_apply, hφ, freq,
    ← mul_assoc, ← Complex.exp_add]
  apply congrArg (fun z : ℂ => Complex.exp z * ψ (s / u + 1 / 2))
  push_cast
  ring

private theorem mode_arc_test (u t h : ℝ) (hu : 0 < u)
    (ψ : 𝓢(ℝ, ℂ))
    (hs : tsupport ψ ⊆ Set.Ioo (1 / 2 - h / u) (1 - (1 / 2 - h / u))) :
    ∃ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ ∧
      tsupport φ ⊆ Set.Ioo (-h) h ∧
      ∀ s : ℝ, φ s = freq s (t : ℂ) * ψ (s / u + 1 / 2) := by
  let r : ℝ → ℝ := fun s => s / u + 1 / 2
  let f : ℝ → ℂ := fun s => freq s (t : ℂ) * ψ (r s)
  have hr : ContDiff ℝ ∞ r :=
    (contDiff_id.div_const u).add contDiff_const
  -- The closed preimage controls the entire topological support.
  have hpre : tsupport f ⊆ r ⁻¹' tsupport ψ := by
    refine closure_minimal ?_ ((isClosed_tsupport ψ).preimage hr.continuous)
    intro s hsf
    change freq s (t : ℂ) * ψ (r s) ≠ 0 at hsf
    change r s ∈ tsupport ψ
    exact subset_tsupport ψ (right_ne_zero_of_mul hsf)
  have hsub : tsupport f ⊆ Set.Ioo (-h) h := by
    intro s hsf
    have hx : 1 / 2 - h / u < s / u + 1 / 2 ∧
        s / u + 1 / 2 < 1 - (1 / 2 - h / u) :=
      hs (hpre hsf)
    constructor
    · apply (div_lt_div_iff_of_pos_right hu).mp
      rw [neg_div]
      linarith only [hx.1]
    · apply (div_lt_div_iff_of_pos_right hu).mp
      linarith only [hx.2]
  have hc : HasCompactSupport f :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport f)
      (hsub.trans Set.Ioo_subset_Icc_self)
  have hcast : ContDiff ℝ ∞ (fun s : ℝ => (s : ℂ)) :=
    Complex.ofRealCLM.contDiff
  have hp : ContDiff ℝ ∞
      (fun s : ℝ => 2 * Real.pi * Complex.I * (s : ℂ) * (t : ℂ)) :=
    (contDiff_const.mul hcast).mul contDiff_const
  have hf : ContDiff ℝ ∞ f :=
    hp.cexp.mul ((ψ.smooth ⊤).comp hr)
  let φ : 𝓢(ℝ, ℂ) :=
    HasCompactSupport.toSchwartzMap (f := f) hc hf
  exact ⟨φ, hc, hsub, fun _ => rfl⟩

theorem height_arc (a : SeqC) (ha : BoundedSeq a) (u t h : ℝ) (hu : 0 < u)
    (hg : heightGap (fun n : ℤ => t + (n:ℝ) / u) a 0 h) :
    Arc (1/2 - h/u) (fun n => freq (1/2) (n:ℂ) * a n) := by
  constructor
  · intro n
    change ‖freq (1 / 2) (n : ℂ) * a n‖ ≤ 1
    rw [norm_mul, norm_freq, Complex.intCast_im, mul_zero,
      Real.exp_zero, one_mul]
    exact ha n
  · intro ψ _ hψ
    obtain ⟨φ, hc, hs, hφ⟩ := mode_arc_test u t h hu ψ hψ
    have hz := hg φ hc hs
    rw [Complex.ofReal_zero, zero_mul] at hz
    have hsum := HasSum.const_smul (u : ℂ)⁻¹ hz
    rw [smul_zero] at hsum
    refine hsum.congr_fun ?_
    intro n
    change freq (1 / 2) (n : ℂ) * a n * (𝓕 ψ) (n : ℝ) =
      (u : ℂ)⁻¹ • (a n * (𝓕 φ) (t + (n : ℝ) / u))
    rw [smul_eq_mul, mode_arc_fourier u t hu ψ φ hφ n,
      mul_left_comm (a n) (u : ℂ),
      ← mul_assoc (u : ℂ)⁻¹ (u : ℂ),
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hu.ne'), one_mul]
    ring

end FourierGaps.Line

end

end
