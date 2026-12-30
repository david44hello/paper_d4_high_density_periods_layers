-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Band

/-!
# Operations on entire functions of bounded exponential type
Version 1.00. The cubic expression used to rule out missing layers has
growth radius three times that of the interpolating function.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open Filter
open scoped Topology ComplexConjugate

variable {F G : ℂ → ℂ} {r s : ℝ}

theorem Growth.mul (hf : Growth r F) (hg : Growth s G) :
    Growth (r+s) (fun z => F z * G z) := by
  obtain ⟨h,C,hc,hf⟩ := hf
  obtain ⟨h',D,hd,hg⟩ := hg
  refine ⟨h.mul h',C*D,by positivity,fun z => ?_⟩
  rw [norm_mul, mul_add, add_mul, Real.exp_add, mul_mul_mul_comm C D]
  exact mul_le_mul (hf z) (hg z) (norm_nonneg _) (by positivity)

theorem Growth.reflect (hf : Growth r F) : Growth r (mirror F) := by
  obtain ⟨h,C,hc,hf⟩ := hf
  refine ⟨fun z => (mirror_deriv (h (conj z)).hasDerivAt).differentiableAt,C,hc,fun z => ?_⟩
  simpa only [mirror,Complex.norm_conj,Complex.conj_im,abs_neg] using hf (conj z)

theorem Growth.sub_one (hr : 0 ≤ r) (hf : Growth r F) : Growth r (fun z => F z - 1) := by
  obtain ⟨h,C,hc,hf⟩ := hf
  refine ⟨h.sub_const _,C+1,by positivity,fun z => ?_⟩
  rw [add_mul C,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf z)
    (by rw [norm_one]; exact Real.one_le_exp_iff.mpr (by positivity)))

theorem Growth.zero (hr : r < 0) (hf : Growth r F) : ∀ z, F z = 0 := by
  obtain ⟨h,C,hc,hf⟩ := hf
  have ha : 2 * Real.pi * r < 0 := mul_neg_of_pos_of_neg (by positivity) hr
  have hb : Bornology.IsBounded (Set.range F) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C,?_⟩
    rintro _ ⟨z,rfl⟩
    exact (hf z).trans (mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg ha.le (abs_nonneg _))))
  have he : Tendsto (fun t : ℝ => C * Real.exp (2 * Real.pi * r * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)).const_mul C
  intro z
  apply norm_eq_zero.mp
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds he ?_) (norm_nonneg _)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [h.apply_eq_apply_of_bounded hb z (t * Complex.I)]
  simpa only [Complex.mul_I_im,Complex.ofReal_re,abs_of_nonneg ht] using hf (t * Complex.I)

theorem entire_product_zero (hf : Differentiable ℂ F) (hg : Differentiable ℂ G)
    (he : ∀ z, F z * G z = 0) {z : ℂ} (h : F z ≠ 0) : ∀ x, G x = 0 := by
  have hnear : G =ᶠ[𝓝 z] fun _ => (0:ℂ) := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne h] with w hw
    exact (mul_eq_zero.mp (he w)).resolve_left hw
  have ha := hg.differentiableOn.analyticOnNhd (s := Set.univ) isOpen_univ
  have hb : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) Set.univ :=
    (differentiable_const _).differentiableOn.analyticOnNhd isOpen_univ
  exact fun x => ha.eqOn_of_preconnected_of_eventuallyEq hb isPreconnected_univ
    (Set.mem_univ z) hnear (Set.mem_univ x)

theorem mirror_sample (F : ℂ → ℂ) (n : ℤ) :
    F n * mirror F n = ((‖F n‖^2:ℝ) : ℂ) := by
  rw [mirror, map_intCast, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end FourierGaps.Line
