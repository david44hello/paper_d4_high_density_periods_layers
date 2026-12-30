-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic
public import MarkedGaps.Window
public import MarkedGaps.FiniteJoint
public import MarkedGaps.WindowMeasure

/-!
# Sampling residuals for a normalized window

Version 1.00. Finite duality and an absolutely convergent mixed pairing
give the mean-square error on narrow windows and a uniform multiplier bound.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.Residual

open Filter MeasureTheory Metric Window
open scoped ComplexConjugate Topology

/-- Inverse transform of the filtered amplitude, sampled on occurrences. -/
def field (X : Marked) (w c : X.Site → ℂ) (u : ℝ) (f : Plane → ℂ) (i : X.Site) : ℂ :=
  (u : ℂ)⁻¹ * ∫ ξ, f ξ * amp X w c ξ * conj (wave (X.pos i) ξ)

variable {X : Marked} {w c : X.Site → ℂ} {u : ℝ} {E : Set Plane} {f : Plane → ℂ}

private theorem norm_wave (p ξ : Plane) : ‖wave p ξ‖ = 1 :=
  Circle.norm_coe _

private theorem wave_cont (p : Plane) : Continuous (wave p) :=
  (FiniteJoint.contDiff_wave p).continuous

private theorem amp_cont (hc : Summable c) (hw : ∀ i, ‖w i‖ = 1) :
    Continuous (amp X w c) := by
  unfold amp
  exact continuous_tsum (fun i => continuous_const.mul (wave_cont (X.pos i)))
    hc.norm fun i ξ => by simp [hw, norm_wave]

private theorem integrableOn_bounded {V : Type*} [NormedAddCommGroup V]
    {g : Plane → V} (hg : Continuous g) (hE : Bornology.IsBounded E) :
    IntegrableOn g E := by
  exact (hg.continuousOn.integrableOn_compact hE.isCompact_closure).mono_set subset_closure

private theorem integrable_wave {g : Plane → ℂ} (hg : IntegrableOn g E) (p : Plane) :
    IntegrableOn (fun ξ => g ξ * conj (wave p ξ)) E := by
  exact Integrable.mul_bdd (c := 1) hg (wave_cont p).conj.aestronglyMeasurable
    (ae_of_all _ fun ξ => by simp [norm_wave])

/-- Test the polynomial against the data defining the samples. -/
private theorem sample_pairing {g : Plane → ℂ} (hg : IntegrableOn g E)
    (a : X.Site → ℂ) (I : Finset X.Site)
    (ha : ∀ i, (u : ℂ) * a i = ∫ ξ in E, g ξ * conj (wave (X.pos i) ξ)) :
    IntegrableOn (fun ξ => (g ξ * conj (poly X (fun _ => 1) a I ξ)).re) E ∧
      (∫ ξ in E, (g ξ * conj (poly X (fun _ => 1) a I ξ)).re) =
        u * ∑ i ∈ I, ‖a i‖ ^ 2 := by
  let F (i : X.Site) (ξ : Plane) := conj (a i) * (g ξ * conj (wave (X.pos i) ξ))
  have hi : ∀ i ∈ I, Integrable (F i) (volume.restrict E) :=
    fun i _ => Integrable.const_mul (integrable_wave hg (X.pos i)) _
  have he (ξ : Plane) :
      g ξ * conj (poly X (fun _ => 1) a I ξ) = ∑ i ∈ I, F i ξ := by
    simp only [poly, mul_one, map_sum, map_mul, Finset.mul_sum, F]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [he]
  refine ⟨(integrable_finsetSum I hi).re, ?_⟩
  calc
    _ = (∫ ξ in E, ∑ i ∈ I, F i ξ).re := integral_re (integrable_finsetSum I hi)
    _ = _ := by
      rw [integral_finsetSum I hi, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [F]
      rw [integral_const_mul, ← ha i, mul_comm (conj _), mul_assoc,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Pointwise inequality used to pass the finite polynomial bound to its adjoint. -/
private theorem pairing_le (k : ℝ) (hk : 0 < k) (a b : ℂ) :
    2 * k * (a * conj b).re ≤ k ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (Complex.re_le_norm (a * conj b))
    (by positivity : 0 ≤ 2 * k)
  rw [norm_mul, Complex.norm_conj] at h
  exact h.trans (by nlinarith only [sq_nonneg (k * ‖a‖ - ‖b‖)])

/-- The same factor works for synthesis on a frequency set and for sampling
there. The pairing uses the samples themselves as the finite coefficients. -/
private theorem dual_bound {k : ℝ} (hk : 0 < k) (hE : Bornology.IsBounded E)
    (hsyn : ∀ (a : X.Site → ℂ) (I : Finset X.Site),
      (∫ ξ in E, ‖poly X (fun _ => 1) a I ξ‖ ^ 2) ≤ k * u * ∑ i ∈ I, ‖a i‖ ^ 2)
    {g : Plane → ℂ} (hg : IntegrableOn g E)
    (hg2 : IntegrableOn (fun ξ => ‖g ξ‖ ^ 2) E)
    (a : X.Site → ℂ) (I : Finset X.Site)
    (ha : ∀ i, (u : ℂ) * a i = ∫ ξ in E, g ξ * conj (wave (X.pos i) ξ)) :
    u * (∑ i ∈ I, ‖a i‖ ^ 2) ≤ k * ∫ ξ in E, ‖g ξ‖ ^ 2 := by
  obtain ⟨hi, he⟩ := sample_pairing hg a I ha
  have hp : IntegrableOn (fun ξ => ‖poly X (fun _ => 1) a I ξ‖ ^ 2) E :=
    integrableOn_bounded
      ((FiniteJoint.contDiff_poly (fun _ => 1) a I).continuous.norm.pow 2) hE
  have hh := integral_mono (Integrable.const_mul hi (2 * k))
    ((Integrable.const_mul hg2 (k ^ 2)).add hp)
    (fun ξ => pairing_le k hk (g ξ) (poly X (fun _ => 1) a I ξ))
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul, he, integral_add (Integrable.const_mul hg2 _) hp,
    integral_const_mul] at hh
  apply le_of_mul_le_mul_left _ hk
  linarith only [hh, hsyn a I]

/-- For an indicator, the field integral reduces to the frequency set. -/
theorem mul_field_indicator (hu : 0 < u) (hE : MeasurableSet E)
    (w c : X.Site → ℂ) (i : X.Site) :
    (u : ℂ) * field X w c u (E.indicator (fun _ => 1)) i =
      ∫ ξ in E, amp X w c ξ * conj (wave (X.pos i) ξ) := by
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [field, mul_inv_cancel_left₀ hu', ← integral_indicator hE]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  by_cases h : ξ ∈ E <;> simp [h]

/-- The narrow-window contraction bounds the entire sample energy on
every finite set of occurrences. -/
theorem field_indicator_le (hu : 0 < u) (hgap : X.Gap (fun _ => 1) 1 u)
    (hc : Summable c) (hw : ∀ i, ‖w i‖ = 1) (hE : Narrow E)
    (I : Finset X.Site) :
    ∑ i ∈ I, ‖field X w c u (E.indicator (fun _ => 1)) i‖ ^ 2 ≤
      u * (spectrum X w c u).real E := by
  have ha := amp_cont hc hw
  have hs := FiniteJoint.single hu hgap (w := fun _ => 1) (fun _ => norm_one) hE
  have hd := dual_bound (k := 1) zero_lt_one hE.2.1
    (fun a J => by rw [one_mul]; exact hs a J)
    (integrableOn_bounded ha hE.2.1) (integrableOn_bounded (ha.norm.pow 2) hE.2.1)
    (field X w c u (E.indicator (fun _ => 1))) I (mul_field_indicator hu hE.1.measurableSet w c)
  rw [WindowMeasure.spectrum_real u ha hE.1 hE.2.1]
  apply le_of_mul_le_mul_left _ hu
  exact hd.trans_eq (by field_simp)

private theorem countable_site (X : Marked) : Countable X.Site := by
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion (fun n : ℕ => (X.finite n).countable)).mono ?_
  intro i _
  obtain ⟨n, hn⟩ := exists_nat_gt ‖X.pos i‖
  exact Set.mem_iUnion.mpr ⟨n, hn⟩

/-- Expand the conjugated amplitude in the energy integral. The norm of
each integrand is exactly the coefficient norm times the amplitude norm. -/
private theorem hasSum_pairing (hc : Summable c) (hw : ∀ i, ‖w i‖ = 1)
    (hb : Bornology.IsBounded E) :
    HasSum (fun i => conj (c i * w i) *
      ∫ ξ in E, amp X w c ξ * conj (wave (X.pos i) ξ))
      ((∫ ξ in E, ‖amp X w c ξ‖ ^ 2 : ℝ) : ℂ) := by
  let := countable_site X
  let F (i : X.Site) (ξ : Plane) :=
    conj (c i * w i) * (amp X w c ξ * conj (wave (X.pos i) ξ))
  have ha := integrableOn_bounded (amp_cont hc hw) hb
  have hi (i : X.Site) : Integrable (F i) (volume.restrict E) :=
    Integrable.const_mul (integrable_wave ha (X.pos i)) _
  have hs : Summable (fun i => ∫ ξ in E, ‖F i ξ‖) := by
    simp only [F, norm_mul, Complex.norm_conj, norm_wave, hw, mul_one, integral_const_mul]
    exact hc.norm.mul_right _
  have hp (ξ : Plane) : ∑' i, F i ξ = (↑(‖amp X w c ξ‖ ^ 2) : ℂ) := by
    have hsum : Summable (fun i => c i * w i * wave (X.pos i) ξ) :=
      hc.norm.of_norm_bounded fun i => by simp [hw, norm_wave]
    have hconj : HasSum (fun i => conj (c i * w i * wave (X.pos i) ξ))
        (conj (amp X w c ξ)) := by
      rw [Complex.hasSum_conj, starRingEnd_self_apply]
      exact hsum.hasSum
    have h := hconj.mul_left (amp X w c ξ)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    apply HasSum.tsum_eq
    refine h.congr_fun fun i => ?_
    simp only [F, map_mul]
    ring
  have h := hasSum_integral_of_summable_integral_norm hi hs
  simp_rw [hp, integral_complex_ofReal] at h
  simpa only [F, integral_const_mul] using h

/-- The exact mixed term, before taking real parts. -/
theorem hasSum_mixed (hu : 0 < u) (hc : Summable c) (hw : ∀ i, ‖w i‖ = 1)
    (hE : Narrow E) :
    HasSum (fun i => field X w c u (E.indicator (fun _ => 1)) i * conj (c i * w i))
      ((u * (spectrum X w c u).real E : ℝ) : ℂ) := by
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have he : (u : ℂ)⁻¹ * ((∫ ξ in E, ‖amp X w c ξ‖ ^ 2 : ℝ) : ℂ) =
      ((u * (spectrum X w c u).real E : ℝ) : ℂ) := by
    rw [WindowMeasure.spectrum_real u (amp_cont hc hw) hE.1 hE.2.1]
    push_cast
    field_simp
  rw [← he]
  refine ((hasSum_pairing hc hw hE.2.1).mul_left (u : ℂ)⁻¹).congr_fun fun i => ?_
  rw [← mul_field_indicator hu hE.1.measurableSet w c i]
  field_simp

private theorem residual_sq (a b : ℂ) :
    ‖a - b‖ ^ 2 - ‖a‖ ^ 2 = ‖b‖ ^ 2 - 2 * (a * conj b).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  ring

/-- The mean-square residual is bounded by the missing spectral mass.
For the mixed term take the limit over all finite supersets of the given
sample, keeping the uniform contraction bound on the field energy. -/
theorem residual_le (hu : 0 < u) (hgap : X.Gap (fun _ => 1) 1 u)
    (hc : Normalized X u c) (hw : ∀ i, ‖w i‖ = 1) (hE : Narrow E)
    (I : Finset X.Site) :
    ∑ i ∈ I, ‖field X w c u (E.indicator (fun _ => 1)) i - c i * w i‖ ^ 2 ≤
      u * (1 - (spectrum X w c u).real E) := by
  let a := field X w c u (E.indicator (fun _ => 1))
  let m := (spectrum X w c u).real E
  have hm := Complex.hasSum_re (hasSum_mixed hu hc.1 hw hE)
  rw [Complex.ofReal_re] at hm
  have hd : HasSum (fun i => ‖a i - c i * w i‖ ^ 2 - ‖a i‖ ^ 2)
      (u - 2 * (u * m)) := by
    refine (hc.2.2.sub (hm.mul_left 2)).congr_fun fun i => ?_
    rw [residual_sq, norm_mul, hw, mul_one]
  have hl : Tendsto (fun J : Finset X.Site =>
      ∑ i ∈ J, (‖a i - c i * w i‖ ^ 2 - ‖a i‖ ^ 2)) atTop (𝓝 (u - 2 * (u * m))) := hd
  have ht := hl.add_const (u * m)
  rw [show u - 2 * (u * m) + u * m = u * (1 - m) by ring] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop I] with J hJ
  rw [Finset.sum_sub_distrib]
  have hsub : (∑ i ∈ I, ‖a i - c i * w i‖ ^ 2) ≤ ∑ i ∈ J, ‖a i - c i * w i‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hJ fun _ _ _ => sq_nonneg _
  have hb : ∑ i ∈ J, ‖a i‖ ^ 2 ≤ u * m := field_indicator_le hu hgap hc.1 hw hE J
  exact hsub.trans (by linarith only [hb])

/-- Overlap in the finite cover can only increase the integral of the
nonnegative polynomial energy. -/
private theorem poly_cover_le {ι : Type*} (T : Finset ι) (D : ι → Set Plane)
    (hD : ∀ j ∈ T, Narrow (D j)) (hu : 0 < u) (hgap : X.Gap (fun _ => 1) 1 u)
    (a : X.Site → ℂ) (I : Finset X.Site) :
    (∫ ξ in ⋃ j ∈ T, D j, ‖poly X (fun _ => 1) a I ξ‖ ^ 2) ≤
      (T.card : ℝ) * u * ∑ i ∈ I, ‖a i‖ ^ 2 := by
  let B := ⋃ j ∈ T, D j
  let P := fun ξ => ‖poly X (fun _ => 1) a I ξ‖ ^ 2
  let F (j : ι) := (D j).indicator P
  have hB : IsOpen B := isOpen_biUnion fun j hj => (hD j hj).1
  have hbb : Bornology.IsBounded B :=
    (Bornology.isBounded_biUnion_finset T).2 fun j hj => (hD j hj).2.1
  have hp : Continuous P := (FiniteJoint.contDiff_poly (fun _ => 1) a I).continuous.norm.pow 2
  have hi : ∀ j ∈ T, Integrable (F j) := fun j hj =>
    (integrable_indicator_iff (hD j hj).1.measurableSet).2
      (integrableOn_bounded hp (hD j hj).2.1)
  have hle : B.indicator P ≤ fun ξ => ∑ j ∈ T, F j ξ := by
    intro ξ
    have hn (j : ι) (_ : j ∈ T) : 0 ≤ F j ξ :=
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    by_cases hξ : ξ ∈ B
    · obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion₂.mp hξ
      rw [Set.indicator_of_mem hξ]
      exact (Set.indicator_of_mem hmem P).symm.le.trans (Finset.single_le_sum hn hj)
    · rw [Set.indicator_of_notMem hξ]
      exact Finset.sum_nonneg hn
  calc
    _ = ∫ ξ, B.indicator P ξ := (integral_indicator hB.measurableSet).symm
    _ ≤ ∫ ξ, ∑ j ∈ T, F j ξ :=
      integral_mono ((integrable_indicator_iff hB.measurableSet).2 (integrableOn_bounded hp hbb))
        (integrable_finsetSum T hi) hle
    _ = ∑ j ∈ T, ∫ ξ, F j ξ := integral_finsetSum T hi
    _ ≤ ∑ _j ∈ T, u * ∑ i ∈ I, ‖a i‖ ^ 2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [show F j = (D j).indicator P from rfl, integral_indicator (hD j hj).1.measurableSet]
      exact FiniteJoint.single hu hgap (w := fun _ => 1) (fun _ => norm_one) (hD j hj) a I
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- The sample energy for a bounded measurable multiplier is controlled
by the size of any finite narrow cover of its support. -/
theorem field_le_of_cover {ι : Type*} (T : Finset ι) (D : ι → Set Plane)
    (hD : ∀ j ∈ T, Narrow (D j)) (hu : 0 < u) (hgap : X.Gap (fun _ => 1) 1 u)
    (hc : Summable c) (hw : ∀ i, ‖w i‖ = 1)
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ ξ, ‖f ξ‖ ≤ C)
    (hs : Function.support f ⊆ ⋃ j ∈ T, D j)
    (I : Finset X.Site) :
    ∑ i ∈ I, ‖field X w c u f i‖ ^ 2 ≤
      (T.card : ℝ) * u * ∫ ξ, ‖f ξ‖ ^ 2 ∂(spectrum X w c u) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have hz : f = 0 := by
      ext ξ
      exact Function.support_subset_iff'.mp hs ξ (by simp)
    simp [hz, field]
  let B := ⋃ j ∈ T, D j
  have hB : Bornology.IsBounded B :=
    (Bornology.isBounded_biUnion_finset T).2 fun j hj => (hD j hj).2.1
  have hz : ∀ ξ ∉ B, f ξ = 0 := Function.support_subset_iff'.mp hs
  obtain ⟨C, hC⟩ := hb
  have ha := amp_cont hc hw
  have hg : IntegrableOn (fun ξ => f ξ * amp X w c ξ) B :=
    Integrable.bdd_mul (integrableOn_bounded ha hB) hf.aestronglyMeasurable
      (ae_of_all _ hC)
  have hg2 : IntegrableOn (fun ξ => ‖f ξ * amp X w c ξ‖ ^ 2) B := by
    simp only [norm_mul, mul_pow]
    refine Integrable.bdd_mul (c := C ^ 2) (integrableOn_bounded (ha.norm.pow 2) hB)
      (hf.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC ξ) 2
  have he (i : X.Site) : (u : ℂ) * field X w c u f i =
      ∫ ξ in B, f ξ * amp X w c ξ * conj (wave (X.pos i) ξ) := by
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    rw [field, mul_inv_cancel_left₀ hu']
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun ξ hξ => by simp [hz ξ hξ])).symm
  have hpos : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr hT
  have hd := dual_bound hpos hB (poly_cover_le T D hD hu hgap) hg hg2
    (field X w c u f) I he
  rw [WindowMeasure.integral_spectrum u ha]
  apply le_of_mul_le_mul_left _ hu
  refine hd.trans_eq ?_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ => by simp [hz ξ hξ])]
  simp only [norm_mul, mul_pow]
  field_simp

/-- Compactness supplies a finite cover independent of all window data. -/
theorem exists_cover :
    ∃ T : Finset Plane, closedBall (0 : Plane) 1 ⊆ ⋃ x ∈ T, ball x (1 / 2) := by
  refine (isCompact_closedBall (0 : Plane) 1).elim_finite_subcover
    (fun x => ball x (1 / 2)) (fun _ => isOpen_ball) ?_
  exact fun ξ _ => Set.mem_iUnion.mpr ⟨ξ, mem_ball_self (by norm_num)⟩

/-- A fixed number of open half-disks covering the closed unit disk. -/
def coverCount : ℕ := exists_cover.choose.card

theorem coverCount_spec :
    ∃ T : Finset Plane, T.card = coverCount ∧
      (∀ x ∈ T, Narrow (ball x (1 / 2))) ∧
      closedBall (0 : Plane) 1 ⊆ ⋃ x ∈ T, ball x (1 / 2) := by
  refine ⟨exists_cover.choose, rfl, ?_, exists_cover.choose_spec⟩
  intro z _
  refine ⟨isOpen_ball, isBounded_ball, fun x hx y hy => ?_⟩
  linarith only [mem_ball.mp hx, mem_ball.mp hy, dist_triangle_right x y z]

theorem coverCount_pos : 0 < coverCount := by
  obtain ⟨T, hT, _, h⟩ := coverCount_spec
  obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp (h (mem_closedBall_self zero_le_one))
  rw [← hT]
  exact Finset.card_pos.mpr ⟨x, hx⟩

/-- Uniform estimate including multipliers supported up to the unit circle. -/
theorem field_le_closedBall (hu : 0 < u) (hgap : X.Gap (fun _ => 1) 1 u)
    (hc : Summable c) (hw : ∀ i, ‖w i‖ = 1)
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ ξ, ‖f ξ‖ ≤ C)
    (hs : Function.support f ⊆ closedBall (0 : Plane) 1)
    (I : Finset X.Site) :
    ∑ i ∈ I, ‖field X w c u f i‖ ^ 2 ≤
      (coverCount : ℝ) * u * ∫ ξ, ‖f ξ‖ ^ 2 ∂(spectrum X w c u) := by
  obtain ⟨T, hT, hD, h⟩ := coverCount_spec
  rw [← hT]
  exact field_le_of_cover T (fun x => ball x (1 / 2)) hD hu hgap hc hw hf hb (hs.trans h) I

/-- Uniform multiplier estimate on the open unit disk. -/
theorem field_le (hu : 0 < u) (hgap : X.Gap (fun _ => 1) 1 u)
    (hc : Normalized X u c) (hw : ∀ i, ‖w i‖ = 1)
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ ξ, ‖f ξ‖ ≤ C)
    (hs : Function.support f ⊆ ball (0 : Plane) 1)
    (I : Finset X.Site) :
    ∑ i ∈ I, ‖field X w c u f i‖ ^ 2 ≤
      (coverCount : ℝ) * u * ∫ ξ, ‖f ξ‖ ^ 2 ∂(spectrum X w c u) := by
  exact field_le_closedBall hu hgap hc.1 hw hf hb (hs.trans ball_subset_closedBall) I

end MarkedGaps.Residual
