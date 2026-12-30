-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineKernel

@[expose] public section
noncomputable section
namespace FourierGaps.Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate ContDiff

set_option autoImplicit false

private theorem Window.locally_one (W : Window) {s : ℝ} (hs : |s| < W.a) :
    W.cutoff =ᶠ[𝓝 s] fun _ : ℝ => (1 : ℂ) := by
  have ho : IsOpen {t : ℝ | |t| < W.a} :=
    isOpen_lt continuous_abs continuous_const
  have hn : {t : ℝ | |t| < W.a} ∈ 𝓝 s := ho.mem_nhds hs
  filter_upwards [hn] with t ht
  exact W.inside t (le_of_lt ht)

theorem Window.flat (W : Window) {s : ℝ} (hs : |s| < W.a) :
    deriv (deriv W.cutoff) s = 0 := by
  rw [(W.locally_one hs).deriv.deriv_eq, deriv_const', deriv_const]

private theorem Window.deriv_cutoff_at_c (W : Window) :
    deriv W.cutoff W.c = 0 := by
  have hd : Continuous (deriv W.cutoff) :=
    (contDiff_infty_iff_deriv.mp W.smooth).2.continuous
  have he : Set.EqOn (deriv W.cutoff) (fun _ : ℝ => (0 : ℂ))
      (Set.Ioi W.c) := by
    intro s hs
    have hs' : W.c < s := hs
    have hl : W.cutoff =ᶠ[𝓝 s] fun _ : ℝ => (0 : ℂ) := by
      filter_upwards [Ioi_mem_nhds hs'] with t ht
      have ht' : W.c < t := ht
      exact W.outside t (ht'.le.trans (le_abs_self t))
    exact hl.deriv_eq.trans (deriv_const s (0 : ℂ))
  have hc : W.c ∈ closure (Set.Ioi W.c) := by
    rw [closure_Ioi]
    exact le_rfl
  exact he.closure hd continuous_const hc

private theorem hasDerivAt_freq_ibp (s : ℝ) (z : ℂ) :
    HasDerivAt (fun t : ℝ => freq t z)
      (freq s z * (2 * Real.pi * Complex.I * z)) s := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' s).ofReal_comp
  simpa only [freq, mul_one] using
    ((h.const_mul (2 * Real.pi * Complex.I)).mul_const z).cexp

private theorem integral_deriv_mul_freq (f : ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f) (c : ℝ) (z : ℂ) :
    (∫ s in (0 : ℝ)..c, deriv f s * freq s z) =
      f c * freq c z - f 0 * freq 0 z -
        (∫ s in (0 : ℝ)..c, f s * freq s z) *
          (2 * Real.pi * Complex.I * z) := by
  obtain ⟨hdf, hsf⟩ := contDiff_infty_iff_deriv.mp hf
  have hv : Continuous (fun s : ℝ => freq s z) :=
    continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_freq_ibp s z).continuousAt
  have hv' : Continuous (fun s : ℝ =>
      freq s z * (2 * Real.pi * Complex.I * z)) :=
    hv.mul continuous_const
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := c)
    (u := f) (v := fun s : ℝ => freq s z)
    (u' := deriv f)
    (v' := fun s : ℝ => freq s z * (2 * Real.pi * Complex.I * z))
    (fun s _ => (hdf s).hasDerivAt)
    (fun s _ => hasDerivAt_freq_ibp s z)
    (hsf.continuous.intervalIntegrable 0 c)
    (hv'.intervalIntegrable 0 c)
  rw [← intervalIntegral.integral_mul_const
    (2 * Real.pi * Complex.I * z) (fun s : ℝ => f s * freq s z)]
  simp only [mul_assoc] at hp ⊢
  rw [hp, sub_sub_cancel]

theorem Window.ibp (W : Window) {z : ℂ} (hz : z ≠ 0) :
    W.K z = (2 * Real.pi * Complex.I * z ^ 2)⁻¹ *
      ∫ s in (0 : ℝ)..W.c, deriv (deriv W.cutoff) s * freq s z := by
  have hs : ContDiff ℝ ∞ (deriv W.cutoff) :=
    (contDiff_infty_iff_deriv.mp W.smooth).2
  have ha : |(0 : ℝ)| < W.a := by
    simpa only [abs_zero] using W.pos
  have h0 : W.cutoff 0 = 1 := W.inside 0 ha.le
  have hc : W.cutoff W.c = 0 := W.outside W.c (le_abs_self W.c)
  have hd0 : deriv W.cutoff 0 = 0 := by
    rw [(W.locally_one ha).deriv_eq, deriv_const]
  have he0 : freq 0 z = 1 := by
    simp [freq]
  have hn : (2 * Real.pi * Complex.I * z ^ 2 : ℂ) ≠ 0 := by
    norm_num [mul_eq_zero, Real.pi_ne_zero, Complex.I_ne_zero, hz]
  have hK :
      (∫ s in (0 : ℝ)..W.c, deriv (deriv W.cutoff) s * freq s z) =
        (2 * Real.pi * Complex.I * z ^ 2) * W.K z := by
    rw [integral_deriv_mul_freq (deriv W.cutoff) hs W.c z,
      integral_deriv_mul_freq W.cutoff W.smooth W.c z,
      W.deriv_cutoff_at_c, hd0, hc, h0, he0, Window.K, Window.J]
    rw [mul_add, mul_assoc (2 * Real.pi * Complex.I) (z ^ 2) z⁻¹,
      pow_two z, mul_assoc z z z⁻¹, mul_inv_cancel₀ hz]
    ring
  rw [hK, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

end FourierGaps.Line
