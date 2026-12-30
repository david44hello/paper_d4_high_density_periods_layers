-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic
public import MarkedGaps.Window

/-!
# Sampling Schwartz functions on two frequency sets

Version 1.10. The ordinary gap fixes the diagonal terms and the difference
mark gap kills the mixed term. All sums count occurrences individually.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.FiniteJoint

open FourierTransform MeasureTheory Window
open scoped ComplexConjugate SchwartzMap

variable {X : Marked} {u k : ℝ} {w v : X.Site → ℂ} {E F : Set Plane}

/-- The ordinary gap gives exact squared norms on a single narrow set. -/
theorem hasSum_sample_sq (hgap : X.Gap (fun _ => 1) 1 u)
    (hw : ∀ i, ‖w i‖ = 1) (hE : Narrow E)
    {f : 𝓢(Plane, ℂ)} (hf : tsupport f ⊆ E) :
    HasSum (fun i => ‖w i * (𝓕 f) (X.pos i)‖ ^ 2)
      (u * ∫ ξ : Plane, ‖f ξ‖ ^ 2) := by
  have hd : ∀ x ∈ tsupport f, ∀ y ∈ tsupport f, dist x y < 1 :=
    fun x hx y hy => hE.2.2 x (hf hx) y (hf hy)
  apply Complex.hasSum_ofReal.mp
  rw [Complex.ofReal_mul, ← integral_complex_ofReal]
  simpa only [norm_mul, hw, one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq] using
    DiscTrace.hasSum_of_gap hgap hd

private theorem expand_sq (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * conj b).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add]

/-- The squared sample norm equals u times the sum of the two squared test
norms. For u > 0 normalization gives an isometry. The sets may overlap. -/
theorem hasSum_joint_sq (hgap : X.Gap (fun _ => 1) 1 u)
    (hw : ∀ i, ‖w i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (hcross : X.Gap (fun i => w i * conj (v i)) k 0)
    (hE : Narrow E) (hF : Narrow F) (hEF : Cross E F k)
    {f g : 𝓢(Plane, ℂ)} (hf : tsupport f ⊆ E) (hg : tsupport g ⊆ F) :
    HasSum (fun i => ‖w i * (𝓕 f) (X.pos i) + v i * (𝓕 g) (X.pos i)‖ ^ 2)
      (u * ((∫ ξ : Plane, ‖f ξ‖ ^ 2) + ∫ ξ : Plane, ‖g ξ‖ ^ 2)) := by
  have hd : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, dist x y < k :=
    fun x hx y hy => hEF x (hf hx) y (hg hy)
  have hm := DiscTrace.hasSum_of_gap hcross hd
  rw [zero_mul] at hm
  have ha := (hasSum_sample_sq hgap hw hE hf).add (hasSum_sample_sq hgap hv hF hg)
  have hb := ha.add ((Complex.hasSum_re hm).mul_left 2)
  rw [Complex.zero_re, mul_zero, add_zero, ← mul_add] at hb
  refine hb.congr_fun fun i => ?_
  rw [expand_sq, map_mul]
  ring_nf

/-- Young's inequality for the bilinear pairing with a sample. -/
private theorem sample_le (hu : 0 < u) (a b : ℂ) :
    2 * u * (a * b).re ≤ u ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (Complex.re_le_norm (a * b)) (by positivity : 0 ≤ 2 * u)
  rw [norm_mul] at h
  exact h.trans (by nlinarith only [sq_nonneg (u * ‖a‖ - ‖b‖)])

/-- Restrict the pairing to any finite set of occurrences. Nonnegativity
allows us to use the entire sample energy on the right. -/
theorem finite_pairing_le {ι : Type*} (hu : 0 < u) (c : ι → ℂ) (I : Finset ι)
    {z : ι → ℂ} {B : ℝ} (hz : HasSum (fun i => ‖z i‖ ^ 2) (u * B)) :
    2 * (∑ i ∈ I, c i * z i).re ≤ u * (∑ i ∈ I, ‖c i‖ ^ 2) + B := by
  have h := Finset.sum_le_sum (s := I) (fun i _ => sample_le hu (c i) (z i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have h' := h.trans (add_le_add_right (sum_le_hasSum I (fun i _ => sq_nonneg _) hz) _)
  rw [Complex.re_sum]
  apply le_of_mul_le_mul_left _ hu
  linarith only [h']

end MarkedGaps.FiniteJoint
