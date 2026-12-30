-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Shared
import Mathlib.Analysis.Matrix.PosDef

public section
noncomputable section

namespace Layers.ShortPair

open Real FourierTransform MeasureTheory FourierGaps Sampling
open scoped InnerProductSpace Classical SchwartzMap ComplexConjugate ComplexOrder

variable {P : Type} {s : ℝ}

private def form (K : Matrix P P ℂ) (S : Finset P) (v : P → ℂ) : ℂ :=
  ∑ p ∈ S, ∑ q ∈ S, conj (v p) * K p q * v q

private theorem contraction_of_forms (K : Matrix P P ℂ)
    (h : ∀ (S : Finset P) (v : P → ℂ),
      0 ≤ form K S v ∧ form K S v ≤ ((∑ p ∈ S, ‖v p‖ ^ 2 : ℝ) : ℂ)) :
    PositiveContraction K := by
  have hid (S : Finset P) (v : P → ℂ) :
      form 1 S v = ((∑ p ∈ S, ‖v p‖ ^ 2 : ℝ) : ℂ) := by
    rw [form, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp [Matrix.one_apply, ite_mul, mul_ite, hp, Complex.conj_mul', Complex.ofReal_pow]
  have hsub (S : Finset P) (v : P → ℂ) :
      form (1 - K) S v = form 1 S v - form K S v := by
    simp only [form, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  constructor
  · exact Matrix.posSemidef_iff_of_complex.mpr fun v => (h v.support v).1
  · apply Matrix.posSemidef_iff_of_complex.mpr
    intro v
    change 0 ≤ form (1 - K) v.support v
    rw [hsub, hid, sub_nonneg]
    exact (h v.support v).2

private theorem disk_entry (d : Disk s) (p q : E2) :
    (𝓕 d.φ) (p - q) =
      ∫ ξ in Metric.ball (0 : E2) s, conj (Marks.chi p ξ) * Marks.chi q ξ * d.φ ξ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ => by
    rw [image_eq_zero_of_notMem_tsupport (mt (@d.support ξ) hξ), mul_zero])]
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [smul_eq_mul, Marks.chi, Marks.phase, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add, inner_sub_right]
  congr 2
  push_cast
  ring

private theorem on_ball {V : Type} [NormedAddCommGroup V] {f : E2 → V} (hf : Continuous f) :
    IntegrableOn f (Metric.ball (0 : E2) s) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) s)).mono_set
    Metric.ball_subset_closedBall

private def wave (pos : P → E2) (m : P → ℂ) (p : P) (ξ : E2) : ℂ :=
  m p * conj (Marks.chi (pos p) ξ)

private theorem continuous_wave (pos : P → E2) (m : P → ℂ) (p : P) :
    Continuous (wave pos m p) := by
  unfold wave Marks.chi Marks.phase
  fun_prop

-- Conjugating the input makes the row index carry the negative Fourier sign.
private def coeff (w : P → ℝ) (v : P → ℂ) (p : P) : ℂ :=
  conj (v p) / (√(w p) : ℂ)

private theorem disk_form (pos : P → E2) (w : P → ℝ) (d : Disk s)
    (S : Finset P) (v : P → ℂ) :
    form (Matrix.of fun p q =>
      (𝓕 d.φ) (pos p - pos q) / ((√(w p) * √(w q) : ℝ) : ℂ)) S v =
    ((∫ ξ in Metric.ball (0 : E2) s,
      ‖∑ p ∈ S, wave pos (coeff w v) p ξ‖ ^ 2 * (d.φ ξ).re : ℝ) : ℂ) := by
  have hr (ξ : E2) : ((d.φ ξ).re : ℂ) = d.φ ξ := Complex.ext rfl (d.bounds ξ).1.symm
  have hi (p q : P) : IntegrableOn (fun ξ =>
      wave pos (coeff w v) p ξ * conj (wave pos (coeff w v) q ξ) * d.φ ξ)
      (Metric.ball (0 : E2) s) volume :=
    on_ball (((continuous_wave _ _ p).mul
      (Complex.continuous_conj.comp (continuous_wave _ _ q))).mul d.φ.continuous)
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, hr, Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
    Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Matrix.of_apply, disk_entry, ← integral_div, ← integral_const_mul,
        ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with ξ
      simp only [wave, coeff, map_mul, map_inv₀, Complex.conj_ofReal,
        starRingEnd_self_apply, div_eq_mul_inv, mul_inv_rev]
      ring
    · exact fun q _ => hi p q
  · exact fun p _ => integrable_finsetSum _ (fun q _ => hi p q)

private theorem disk_bounds (pos : P → E2) (d : Disk s) (S : Finset P) (m : P → ℂ) :
    (∫ ξ in Metric.ball (0 : E2) s,
      ‖∑ p ∈ S, wave pos m p ξ‖ ^ 2 * (d.φ ξ).re) ∈
      Set.Icc 0 (energy pos S m (Metric.ball (0 : E2) s)) := by
  have hc : Continuous fun ξ => ‖∑ p ∈ S, wave pos m p ξ‖ ^ 2 :=
    (continuous_finsetSum S fun p _ => continuous_wave pos m p).norm.pow 2
  refine ⟨integral_nonneg (fun ξ => mul_nonneg (sq_nonneg _) (d.bounds ξ).2.1), ?_⟩
  apply integral_mono (on_ball (hc.mul d.φ.continuous.re)) (on_ball hc)
  exact fun ξ => mul_le_of_le_one_right (sq_nonneg _) (d.bounds ξ).2.2

private theorem coeff_bound (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) (v : P → ℂ) (p : P) :
    w p * ‖coeff w v p‖ ^ 2 ≤ ‖v p‖ ^ 2 := by
  rw [coeff, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _),
    div_pow, Real.sq_sqrt (hw p)]
  by_cases h : w p = 0
  · simp [h]
  · exact (mul_div_cancel₀ _ h).le

/-- The local sampling inequality implies the disk contraction in `ZScalarData`. -/
theorem multiplier {X : Config} (D : PlanarLayerDecomp X)
    (h : ∀ E, Region E → ∀ (s : Finset D.Layer) (m : D.Layer → ℂ),
      energy D.transverse s m E ≤ ∑ p ∈ s, (area2 (D.basis p) / 2) * ‖m p‖ ^ 2) :
    ∀ {s : ℝ}, 0 < s → s ≤ 1/2 → ∀ d : Disk s,
      PositiveContraction (Matrix.of fun p q =>
        (𝓕 d.φ) (D.transverse p - D.transverse q) /
          ((√(area2 (D.basis p) / 2) * √(area2 (D.basis q) / 2) : ℝ) : ℂ)) := by
  intro s _ hs d
  have hE : Region (Metric.ball (0 : E2) s) := by
    refine ⟨Metric.isOpen_ball, fun ξ hξ η hη => ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hξ hη
    exact (norm_sub_le ξ η).trans_lt ((add_lt_add hξ hη).trans_le (by linarith))
  let w := fun p => area2 (D.basis p) / 2
  have hw (p) : 0 ≤ w p := div_nonneg (abs_nonneg _) (by norm_num)
  apply contraction_of_forms
  intro S v
  rw [disk_form D.transverse w d S v, Complex.zero_le_real, Complex.real_le_real]
  have hφ := disk_bounds D.transverse d S (coeff w v)
  exact ⟨hφ.1, hφ.2.trans ((h _ hE S (coeff w v)).trans
    (Finset.sum_le_sum fun p _ => coeff_bound w hw v p))⟩

end Layers.ShortPair
