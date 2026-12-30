-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineKernel

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace FourierGaps.Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate ContDiff

private theorem window_integrand_continuous (W : Window) (z : ℂ) :
    Continuous (fun s : ℝ => W.cutoff s * freq s z) := by
  have hf : Continuous (fun s : ℝ => freq s z) := by
    unfold freq
    fun_prop
  exact W.smooth.continuous.mul hf

private theorem window_integrand_norm_le (W : Window) (s : ℝ) (v w : ℂ)
    (hs : 0 ≤ s) (hvw : v.im ≤ w.im) :
    ‖W.cutoff s * freq s w‖ ≤ ‖W.cutoff s * freq s v‖ := by
  have hnorm (u : ℂ) :
      ‖freq s u‖ = Real.exp (-(2 * Real.pi * s * u.im)) := by
    rw [freq, Complex.norm_exp]
    apply congrArg Real.exp
    simp [Complex.mul_re, Complex.mul_im]
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (W.cutoff s))
  rw [hnorm w, hnorm v, Real.exp_le_exp]
  exact neg_le_neg (mul_le_mul_of_nonneg_left hvw
    (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hs))

theorem Window.entire (W : Window) : Differentiable ℂ W.J := by
  intro z
  let A : ℝ → ℂ := fun s => 2 * Real.pi * Complex.I * (s : ℂ)
  let F : ℂ → ℝ → ℂ := fun w s => W.cutoff s * freq s w
  let D : ℂ → ℝ → ℂ := fun w s => F w s * A s
  have hA : Continuous A := by
    unfold A
    fun_prop
  have hF (w : ℂ) : Continuous (F w) :=
    window_integrand_continuous W w
  have hD (w : ℂ) : Continuous (D w) :=
    (hF w).mul hA
  have hd (s : ℝ) (w : ℂ) :
      HasDerivAt (fun u : ℂ => F u s) (D w s) w := by
    have ha : HasDerivAt (fun u : ℂ => A s * u) (A s) w :=
      hasDerivAt_const_mul (A s)
    change HasDerivAt (fun u : ℂ => W.cutoff s * freq s u)
      (W.cutoff s * freq s w * A s) w
    rw [mul_assoc]
    exact ha.cexp.const_mul (W.cutoff s)
  -- The derivative at height z.im - 1 dominates throughout a neighborhood of z.
  let v : ℂ := ⟨0, z.im - 1⟩
  let U : Set ℂ := {w | v.im < w.im}
  have hU : U ∈ 𝓝 z := by
    have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
    exact ho.mem_nhds (show z ∈ U from sub_lt_self z.im zero_lt_one)
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) W.c)
  have hb : ∀ᵐ s ∂μ, ∀ w ∈ U, ‖D w s‖ ≤ ‖D v s‖ := by
    refine ae_restrict_of_forall_mem (μ := volume)
      (s := Set.Ioc (0 : ℝ) W.c) measurableSet_Ioc ?_
    intro s hs w hw
    change v.im < w.im at hw
    change ‖F w s * A s‖ ≤ ‖F v s * A s‖
    rw [norm_mul (F w s) (A s), norm_mul (F v s) (A s)]
    exact mul_le_mul_of_nonneg_right
      (window_integrand_norm_le W s v w hs.1.le hw.le) (norm_nonneg (A s))
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := D) (x₀ := z) (s := U)
    (bound := fun s : ℝ => ‖D v s‖) hU
    (Eventually.of_forall fun w => (hF w).aestronglyMeasurable)
    ((hF z).intervalIntegrable (μ := volume) 0 W.c).1
    (hD z).aestronglyMeasurable
    hb
    ((hD v).norm.intervalIntegrable (μ := volume) 0 W.c).1
    (Eventually.of_forall fun s w _ => hd s w)
  change DifferentiableAt ℂ (fun w : ℂ =>
    (2 * Real.pi * Complex.I) * ∫ s in (0 : ℝ)..W.c, F w s) z
  simp only [intervalIntegral.integral_of_le (W.pos.trans W.lt).le]
  exact (hint.2.const_mul (2 * Real.pi * Complex.I)).differentiableAt

theorem Window.J_bound (W : Window) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -M ≤ z.im → ‖W.J z‖ ≤ C := by
  let v : ℂ := ⟨0, -M⟩
  let g : ℝ → ℝ := fun s => ‖W.cutoff s * freq s v‖
  have hg : Continuous g := (window_integrand_continuous W v).norm
  let B : ℝ := ∫ s in (0 : ℝ)..W.c, g s
  let k : ℂ := 2 * Real.pi * Complex.I
  refine ⟨‖k‖ * |B| + 1, ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (norm_nonneg k) (abs_nonneg B)) zero_lt_one
  · intro z hz
    have h : ‖∫ s in (0 : ℝ)..W.c, W.cutoff s * freq s z‖ ≤ B := by
      refine intervalIntegral.norm_integral_le_of_norm_le
        (μ := volume) (f := fun s : ℝ => W.cutoff s * freq s z)
        (g := g) (W.pos.trans W.lt).le ?_
        (hg.intervalIntegrable (μ := volume) 0 W.c)
      refine Eventually.of_forall fun s hs => ?_
      exact window_integrand_norm_le W s v z hs.1.le hz
    rw [Window.J, norm_mul]
    exact (mul_le_mul_of_nonneg_left (h.trans (le_abs_self B))
      (norm_nonneg k)).trans (le_add_of_nonneg_right zero_le_one)

end FourierGaps.Line
