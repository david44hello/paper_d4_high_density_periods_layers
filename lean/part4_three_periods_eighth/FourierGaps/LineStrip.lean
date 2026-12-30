-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineKernel

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace FourierGaps
namespace Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate ContDiff

theorem primitive_strip {G : ℂ → ℂ} {C : ℝ} (hg : ∀ z ∈ upper, DifferentiableAt ℂ G z)
    (h : ∀ z ∈ upper, (deriv G z).im ≤ C)
    (z : ℂ) (hz : 0 < z.im) (hz' : z.im ≤ 1) :
    (G z).re ≤ (G (z.re + Complex.I)).re + C * (1 - z.im) := by
  let p : ℂ → ℂ := fun w => (z.re : ℂ) + w * Complex.I
  let F : ℝ → ℝ := fun t => (G (p (t : ℂ))).re + C * t
  have hp (t : ℝ) (ht : 0 < t) : p (t : ℂ) ∈ upper := by
    change 0 < ((z.re : ℂ) + (t : ℂ) * Complex.I).im
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add]
    exact ht
  have hF (t : ℝ) (ht : 0 < t) :
      HasDerivAt F (-(deriv G (p (t : ℂ))).im + C) t := by
    have dp : HasDerivAt p Complex.I (t : ℂ) := by
      simpa only [p, one_mul] using
        (((hasDerivAt_id' (t : ℂ)).mul_const Complex.I).const_add (z.re : ℂ))
    have dG : HasDerivAt (G ∘ p)
        (deriv G (p (t : ℂ)) * Complex.I) (t : ℂ) :=
      (hg (p (t : ℂ)) (hp t ht)).hasDerivAt.comp (t : ℂ) dp
    have dR := dG.real_of_complex
    rw [Complex.mul_I_re] at dR
    have dC : HasDerivAt (fun u : ℝ => C * u) C t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul C
    exact dR.fun_add dC
  have hdiff : DifferentiableOn ℝ F (Set.Ioi (0 : ℝ)) := by
    intro t ht
    exact (hF t ht).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn F (Set.Ioi (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
      hdiff.continuousOn (hdiff.mono interior_subset) ?_
    intro t ht
    have ht' : t ∈ Set.Ioi (0 : ℝ) := interior_subset ht
    rw [(hF t ht').deriv, add_comm, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (h (p (t : ℂ)) (hp t ht'))
  have hle : F z.im ≤ F 1 :=
    hmono (Set.mem_Ioi.mpr hz) (Set.mem_Ioi.mpr zero_lt_one) hz'
  rw [mul_sub, mul_one, ← add_sub_assoc, le_sub_iff_add_le]
  simpa only [F, p, Complex.re_add_im, Complex.ofReal_one, one_mul, mul_one] using hle

theorem primitive_factor {f G : ℂ → ℂ} {ρ : ℝ} (hf : ∀ z ∈ upper,
    HasDerivAt f ((deriv G z - Complex.I * Real.pi * ρ) * f z) z)
    (hg : ∀ z ∈ upper, DifferentiableAt ℂ G z) (h0 : f Complex.I ≠ 0) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ z ∈ upper, f z =
      A * Complex.exp (G z - Complex.I * Real.pi * ρ * z) := by
  let k : ℂ := Complex.I * Real.pi * ρ
  let H : ℂ → ℂ := fun z => G z - k * z
  let F : ℂ → ℂ := fun z => f z * Complex.exp (-H z)
  have hF (z : ℂ) (hz : z ∈ upper) : HasDerivAt F 0 z := by
    have hk : HasDerivAt (fun w : ℂ => k * w) k z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul k
    have hH : HasDerivAt H (deriv G z - k) z :=
      (hg z hz).hasDerivAt.fun_sub hk
    have hf' : HasDerivAt f ((deriv G z - k) * f z) z := hf z hz
    refine (hf'.fun_mul hH.fun_neg.cexp).congr_deriv ?_
    ring
  have hopen : IsOpen upper :=
    (show IsOpen (Set.Ioi (0 : ℝ)) from isOpen_Ioi).preimage Complex.continuous_im
  have hconv : Convex ℝ upper :=
    (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).linear_preimage Complex.imLm
  have hI : Complex.I ∈ upper := by
    simp [upper]
  have hdiff : DifferentiableOn ℂ F upper := by
    intro z hz
    exact (hF z hz).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn (deriv F) 0 upper := by
    intro z hz
    exact (hF z hz).deriv
  refine ⟨F Complex.I, mul_ne_zero h0 (Complex.exp_ne_zero (-H Complex.I)), ?_⟩
  intro z hz
  have heq : F z = F Complex.I :=
    hopen.is_const_of_deriv_eq_zero hconv.isPreconnected hdiff hzero hz hI
  change f z = F Complex.I * Complex.exp (H z)
  rw [← heq]
  change f z = (f z * Complex.exp (-H z)) * Complex.exp (H z)
  rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

end Line
end FourierGaps
