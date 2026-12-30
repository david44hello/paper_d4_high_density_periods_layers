-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineKernel

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate ContDiff

namespace Line

theorem window_exists {r b : ℝ} (hr : 0 < r) (hb : r < b) :
    ∃ W : Window, r < W.a ∧ W.c < b := by
  obtain ⟨a, hra, hab⟩ := exists_between hb
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have ha : 0 < a := hr.trans hra
  have hc : 0 < c := ha.trans hac
  let φ : ContDiffBump (0 : ℝ) :=
    { rIn := a ^ 2
      rOut := c ^ 2
      rIn_pos := by positivity
      rIn_lt_rOut := (sq_lt_sq₀ ha.le hc.le).mpr hac }
  have hsq : ContDiff ℝ ∞ (fun s : ℝ => s ^ 2) := by
    simp only [sq]
    exact contDiff_id.mul contDiff_id
  refine ⟨{
    a := a
    c := c
    pos := ha
    lt := hac
    cutoff := fun s => ((φ (s ^ 2) : ℝ) : ℂ)
    smooth := Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp hsq)
    inside := ?_
    outside := ?_
    even := ?_
    real := ?_ }, hra, hcb⟩
  · intro s hs
    have he : φ (s ^ 2) = 1 := by
      apply φ.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
        abs_of_nonneg (sq_nonneg s)]
      change s ^ 2 ≤ a ^ 2
      simpa only [sq_abs] using
        pow_le_pow_left₀ (abs_nonneg s) hs 2
    change ((φ (s ^ 2) : ℝ) : ℂ) = 1
    rw [he, Complex.ofReal_one]
  · intro s hs
    apply Complex.ofReal_eq_zero.mpr
    apply φ.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg s)]
    change c ^ 2 ≤ s ^ 2
    simpa only [sq_abs] using pow_le_pow_left₀ hc.le hs 2
  · intro s
    simp only [sq, neg_mul_neg]
  · intro s
    simp only [Complex.conj_ofReal]

end Line

theorem LineTB.bounded_finite {I : Type} {p : I → ℝ} (ht : LineTB p) (R : ℝ) :
    {i | |p i| ≤ R}.Finite := by
  obtain ⟨_, _, hw⟩ := ht.weights
  have hs : Summable (fun i : I => (1 + (p i) ^ 2)⁻¹) := by
    simpa only [sub_zero] using (hw 0).1
  have hpos : (0 : ℝ) < (1 + R ^ 2)⁻¹ := by positivity
  have hsmall : ∀ᶠ i in cofinite, (1 + (p i) ^ 2)⁻¹ < (1 + R ^ 2)⁻¹ :=
    hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hpos)
  have hfin : {i : I | ¬ (1 + (p i) ^ 2)⁻¹ < (1 + R ^ 2)⁻¹}.Finite :=
    hsmall
  refine hfin.subset ?_
  intro i hi
  change |p i| ≤ R at hi
  have hsq : (p i) ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (p i)) hi 2
  change ¬ (1 + (p i) ^ 2)⁻¹ < (1 + R ^ 2)⁻¹
  apply not_lt_of_ge
  rw [inv_eq_one_div, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl hsq)

theorem LineTB.nonatom {I : Type} {p : I → ℝ} (ht : LineTB p) :
    ∃ x : ℝ, ∀ i, p i ≠ x := by
  by_contra! h
  have hfin : (Set.Ioo (0 : ℝ) 1).Finite := by
    refine ((ht.bounded_finite 1).image p).subset ?_
    intro x hx
    obtain ⟨i, hi⟩ := h x
    refine ⟨i, ?_, hi⟩
    change |p i| ≤ 1
    rw [hi, abs_of_pos hx.1]
    exact hx.2.le
  have hzero : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← hfin.isClosed.closure_eq, closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  exact (lt_irrefl (0 : ℝ)) hzero.1

end FourierGaps
