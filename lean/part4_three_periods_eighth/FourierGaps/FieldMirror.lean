-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineReflection

/-!
# The Fourier gap gives reflection symmetry
Version 1.00. The pole terms cancel before evaluating the single compact test
associated with a point of the complex plane.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

variable {I : Type} {p : I → ℝ} {ρ b : ℝ}

theorem logField_mirror (W : Window) (hw : W.c < b) (hg : heightGap p (fun _ => 1) ρ b)
    (S : Finset I) (z : ℂ) (hs : Summable (regularized W p S z))
    (ht : Summable (regularized W p S (conj z))) :
    conj (logField W p ρ S (conj z)) = logField W p ρ S z := by
  obtain ⟨φ,hφ,hr,h0,he⟩ := W.test z
  have hf := hg φ hφ (hr.trans (Set.Icc_subset_Ioo (neg_lt_neg hw) hw))
  simp only [one_mul,h0,mul_one] at hf
  have ha (i : I) : regularized W p S z i - conj (regularized W p S (conj z) i) =
      2 * Real.pi * Complex.I * (𝓕 φ) (p i) := by
    unfold regularized
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact he _
    · rw [ite_eq_right hi, ite_eq_right hi]
      have hh := W.K_reflect (z - p i)
      rw [map_sub,Complex.conj_ofReal] at hh
      exact hh.trans (he _)
  have ht' : Summable (fun i => conj (regularized W p S (conj z) i)) :=
    Summable.of_norm (by simpa only [Complex.norm_conj] using ht.norm)
  have h : (∑' i, regularized W p S z i) -
      conj (∑' i, regularized W p S (conj z) i) = 2 * Real.pi * Complex.I * ρ := by
    rw [Complex.conj_tsum, ← hs.tsum_sub ht', tsum_congr ha, tsum_mul_left, hf.tsum_eq]
  unfold logField
  rw [map_sub, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
  linear_combination -h

end FourierGaps.Line
