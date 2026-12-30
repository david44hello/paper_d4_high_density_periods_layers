-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineKernel
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section
noncomputable section
namespace FourierGaps
namespace Line

set_option autoImplicit false

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate ContDiff

theorem comb_liouville {f : ℂ → ℂ} {A : ℂ} {ρ : ℝ}
    (hf : Differentiable ℂ f) (hm : ∀ z, conj (f (conj z)) = f z)
    (hs : ∃ C : ℝ, ∀ z : ℂ, 0 < z.im → z.im ≤ 1 → ‖f z‖ ≤ C)
    (he : ∃ (B d : ℝ), 0 < B ∧ 0 < d ∧ ∀ z : ℂ, 1 ≤ z.im →
      ‖f z - (A * Complex.exp (-Complex.I * Real.pi * ρ * z) +
        conj A * Complex.exp (Complex.I * Real.pi * ρ * z))‖ ≤ B * Real.exp (-d * z.im)) :
    ∀ z, f z = A * Complex.exp (-Complex.I * Real.pi * ρ * z) +
      conj A * Complex.exp (Complex.I * Real.pi * ρ * z) := by
  obtain ⟨C, hC⟩ := hs
  obtain ⟨B, d, hB, hd, hE⟩ := he
  let b : ℂ := Complex.I * Real.pi * ρ
  let g : ℂ → ℂ := fun z =>
    f z - (A * Complex.exp (-b * z) + conj A * Complex.exp (b * z))
  have hbre : b.re = 0 := by
    simp [b, Complex.mul_re]
  have hbconj : conj b = -b := by
    simp only [b, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hg : Differentiable ℂ g := by
    have hlin (c : ℂ) : Differentiable ℂ (fun z : ℂ => c * z) :=
      (differentiable_id : Differentiable ℂ (id : ℂ → ℂ)).const_mul c
    exact hf.fun_sub (((hlin (-b)).cexp.const_mul A).fun_add
      ((hlin b).cexp.const_mul (conj A)))
  have hsym (z : ℂ) : conj (g (conj z)) = g z := by
    simp only [g, map_sub, hm, map_add, map_mul, ← Complex.exp_conj,
      map_neg, hbconj, neg_neg, starRingEnd_self_apply]
    rw [add_comm]
  have htail (z : ℂ) (hz : 1 ≤ z.im) :
      ‖g z‖ ≤ B * Real.exp (-d * z.im) := by
    simpa only [g, b, neg_mul] using hE z hz
  let R : ℝ := ‖A‖ * Real.exp |b.im|
  let M : ℝ := max (C + (R + R)) B
  -- Both exponential terms are uniformly bounded on the upper strip.
  have hupper (z : ℂ) (hz : 0 < z.im) : ‖g z‖ ≤ M := by
    rcases le_total z.im 1 with hz1 | hz1
    · have hre : |(b * z).re| ≤ |b.im| := by
        rw [Complex.mul_re, hbre, zero_mul, zero_sub, abs_neg, abs_mul,
          abs_of_pos hz]
        exact mul_le_of_le_one_right (abs_nonneg _) hz1
      have hn : ‖Complex.exp (-b * z)‖ ≤ Real.exp |b.im| := by
        rw [Complex.norm_exp, neg_mul, Complex.neg_re, Real.exp_le_exp]
        exact (neg_le_abs _).trans hre
      have hp : ‖Complex.exp (b * z)‖ ≤ Real.exp |b.im| := by
        rw [Complex.norm_exp, Real.exp_le_exp]
        exact (le_abs_self _).trans hre
      have hsum :
          ‖A * Complex.exp (-b * z) + conj A * Complex.exp (b * z)‖ ≤
            R + R := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_conj]
        exact add_le_add (mul_le_mul_of_nonneg_left hn (norm_nonneg A))
          (mul_le_mul_of_nonneg_left hp (norm_nonneg A))
      exact ((norm_sub_le (f z) _).trans
        (add_le_add (hC z hz hz1) hsum)).trans (le_max_left _ B)
    · have hexp : Real.exp (-d * z.im) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) hz.le)
      exact ((htail z hz1).trans
        (mul_le_of_le_one_right hB.le hexp)).trans (le_max_right (C + (R + R)) B)
  -- Approach the real axis vertically from above.
  have hclosed (z : ℂ) (hz : 0 ≤ z.im) : ‖g z‖ ≤ M := by
    have hc : Continuous (fun t : ℝ => z + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hlim : Tendsto (fun t : ℝ => z + (t : ℂ) * Complex.I)
        (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      have h := hc.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto (((hg.continuous.tendsto z).comp hlim).norm) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change ‖g (z + (t : ℂ) * Complex.I)‖ ≤ M
    apply hupper
    rw [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
    exact add_pos_of_nonneg_of_pos hz ht
  -- Reflection supplies the same bound in the lower half-plane.
  have hbounded : Bornology.IsBounded (Set.range g) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨z, rfl⟩
    rcases le_total 0 z.im with hz | hz
    · exact hclosed z hz
    · rw [← hsym z, Complex.norm_conj]
      apply hclosed
      rw [Complex.conj_im]
      exact neg_nonneg.mpr hz
  -- Liouville makes the difference constant.
  have hconst (z w : ℂ) : g z = g w :=
    hg.apply_eq_apply_of_bounded hbounded z w
  -- The exponential error tends to zero along the positive imaginary axis.
  have hdec : Tendsto (fun t : ℝ => Real.exp (-d * t)) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => -d * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hd)
    exact Real.tendsto_exp_atBot.comp ht
  have hlim : Tendsto (fun t : ℝ => B * Real.exp (-d * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdec.const_mul B
  intro z
  have hzero : ‖g z‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have him : ((t : ℂ) * Complex.I).im = t := by
      rw [Complex.mul_I_im, Complex.ofReal_re]
    have ht' : 1 ≤ ((t : ℂ) * Complex.I).im := by
      rw [him]
      exact ht
    have h := htail ((t : ℂ) * Complex.I) ht'
    rw [him] at h
    change ‖g z‖ ≤ B * Real.exp (-d * t)
    rw [hconst z ((t : ℂ) * Complex.I)]
    exact h
  have heq : g z = 0 :=
    norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _))
  apply sub_eq_zero.mp
  simpa only [g, b, neg_mul] using heq

end Line
end FourierGaps
