-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.DoubleGap

@[expose] public section
noncomputable section
namespace FourierGaps.Line

set_option autoImplicit false

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical ContDiff

private theorem double_scale_rescale (q : ℝ) (hq : 0 < q) (g : ℝ → ℂ) :
    (∫ s : ℝ, g (s / q)) = (q : ℂ) * (∫ x : ℝ, g x) := by
  have hs := Measure.integral_comp_mul_left g q⁻¹
  rw [inv_inv, abs_of_pos hq, Complex.real_smul] at hs
  have hdiv (s : ℝ) : q⁻¹ * s = s / q := by
    rw [div_eq_mul_inv, mul_comm]
  simpa only [hdiv] using hs

private theorem double_scale_fourier (q t : ℝ) (hq : 0 < q)
    (ψ φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ s : ℝ, φ s = freq s (t : ℂ) * ψ (s / q))
    (x : ℝ) :
    (𝓕 φ) (t + x / q) = (q : ℂ) * (𝓕 ψ) x := by
  rw [SchwartzMap.fourier_coe φ, SchwartzMap.fourier_coe ψ,
    Real.fourier_eq', Real.fourier_eq',
    ← double_scale_rescale q hq]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [smul_eq_mul, Real.inner_apply, hφ, freq,
    ← mul_assoc, ← Complex.exp_add]
  apply congrArg (fun z : ℂ => Complex.exp z * ψ (s / q))
  push_cast
  ring

private theorem double_scale_test (q t h : ℝ) (hq : 0 < q)
    (ψ : 𝓢(ℝ, ℂ))
    (hs : tsupport ψ ⊆ Set.Ioo (-(h / q)) (h / q)) :
    ∃ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ ∧
      tsupport φ ⊆ Set.Ioo (-h) h ∧
      ∀ s : ℝ, φ s = freq s (t : ℂ) * ψ (s / q) := by
  let r : ℝ → ℝ := fun s => s / q
  let f : ℝ → ℂ := fun s => freq s (t : ℂ) * ψ (r s)
  have hr : ContDiff ℝ ∞ r := contDiff_id.div_const q
  have hpre : tsupport f ⊆ r ⁻¹' tsupport ψ := by
    refine closure_minimal ?_ ((isClosed_tsupport ψ).preimage hr.continuous)
    intro s hsf
    change freq s (t : ℂ) * ψ (r s) ≠ 0 at hsf
    change r s ∈ tsupport ψ
    exact subset_tsupport ψ (right_ne_zero_of_mul hsf)
  have hsub : tsupport f ⊆ Set.Ioo (-h) h := by
    intro s hsf
    have hx : -(h / q) < s / q ∧ s / q < h / q := hs (hpre hsf)
    rw [← neg_div] at hx
    exact ⟨(div_lt_div_iff_of_pos_right hq).mp hx.1,
      (div_lt_div_iff_of_pos_right hq).mp hx.2⟩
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

private theorem double_scale_pair (F : ℤ × Bool → ℂ) (hF : HasSum F 0) :
    HasSum (fun n : ℤ => F (n, false) + F (n, true)) 0 := by
  have hs (b : Bool) : Summable (fun n : ℤ => F (n, b)) := by
    have hi : Function.Injective (fun n : ℤ => (n, b)) := by
      intro n m hnm
      exact congrArg (fun j : ℤ × Bool => j.1) hnm
    exact hF.summable.comp_injective hi
  have hz : (∑' n : ℤ, (F (n, false) + F (n, true))) = 0 := by
    rw [← hF.tsum_eq, hF.summable.tsum_prod]
    refine tsum_congr fun n => ?_
    simp only [tsum_fintype, Fintype.sum_bool, add_comm]
  rw [← hz]
  exact ((hs false).add (hs true)).hasSum

theorem double_scale {I : Type} {p : I → ℝ} {w : I → ℂ} {t τ q h : ℝ}
    (e : ℤ × Bool ≃ I) (hq : 0 < q)
    (he : ∀ n b, p (e (n,b)) = t + (n:ℝ)/q + if b then τ else 0)
    (hg : heightGap p w 0 h) : DoubleGap (h/q) (q*τ)
      (fun n => w (e (n,false))) (fun n => w (e (n,true))) := by
  intro ψ _ hψ
  obtain ⟨φ, hc, hs, hφ⟩ := double_scale_test q t h hq ψ hψ
  have hz := hg φ hc hs
  rw [Complex.ofReal_zero, zero_mul] at hz
  let F : ℤ × Bool → ℂ := fun j => w (e j) * (𝓕 φ) (p (e j))
  have hF : HasSum F 0 := e.hasSum_iff.mpr hz
  have hsum := HasSum.const_smul (q : ℂ)⁻¹ (double_scale_pair F hF)
  rw [smul_zero] at hsum
  refine hsum.congr_fun ?_
  intro n
  have hp₀ : p (e (n, false)) = t + (n : ℝ) / q := by
    simp [he]
  have hp₁ : p (e (n, true)) = t + ((n : ℝ) + q * τ) / q := by
    rw [he, ite_eq_left rfl, add_div, mul_comm q τ,
      mul_div_cancel_right₀ τ hq.ne', add_assoc]
  have hpair : F (n, false) + F (n, true) =
      (q : ℂ) * (w (e (n, false)) * (𝓕 ψ) (n : ℝ) +
        w (e (n, true)) * (𝓕 ψ) ((n : ℝ) + q * τ)) := by
    dsimp only [F]
    rw [hp₀, hp₁, double_scale_fourier q t hq ψ φ hφ (n : ℝ),
      double_scale_fourier q t hq ψ φ hφ ((n : ℝ) + q * τ)]
    ring
  change w (e (n, false)) * (𝓕 ψ) (n : ℝ) +
      w (e (n, true)) * (𝓕 ψ) ((n : ℝ) + q * τ) =
    (q : ℂ)⁻¹ • (F (n, false) + F (n, true))
  rw [smul_eq_mul, hpair,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hq.ne')]

end FourierGaps.Line

end

end
