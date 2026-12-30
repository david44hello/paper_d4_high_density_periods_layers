-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Horizontal
public import Layers.Joint

@[expose] public section
noncomputable section

namespace Layers.ShortPair
open FourierGaps FourierTransform MeasureTheory Filter
open ImportedZ.PartIIHorizontal JointProof
open scoped Classical SchwartzMap ComplexConjugate Pointwise Convolution

namespace WeightedProof

variable {X : Config} {D : PlanarLayerDecomp X} {E : Set E2}

/-- Recover the pointwise reflection for the witness supplied by JointProof.reflected. -/
private lemma reflected_apply {k g : 𝓢(E2, ℂ)}
    (h : ∀ p, (𝓕 k) p = conj ((𝓕 g) p)) (ξ : E2) : k (-ξ) = conj (g ξ) := by
  rw [← fourierInv_fourier_eq (F := 𝓢(E2, ℂ)) k, ← fourierInv_fourier_eq (F := 𝓢(E2, ℂ)) g,
    SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq', Real.fourierInv_eq', ← integral_conj]
  simp only [smul_eq_mul, h, inner_neg_right, mul_neg, Complex.ofReal_neg, neg_mul,
    map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]

/-- The diagonal version of the convolution in JointProof.gap_pair. The compact
difference set lies in the open unit ball, and the value at zero is the probe cost. -/
private lemma autocorrelation (hE : Region E) (f : Probe E) :
    ∃ φ : 𝓢(E2, ℂ), HasCompactSupport φ ∧ tsupport φ ⊆ Metric.ball (0 : E2) 1 ∧
      φ 0 = (cost f : ℂ) ∧ ∀ p, (𝓕 φ) p = (↑(‖(𝓕 f.f) p‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨k, hk, hkf⟩ := reflected f
  let B := ContinuousLinearMap.mul ℂ ℂ
  let φ := SchwartzMap.convolution B f.f k
  have hc : IsCompact (tsupport f.f + -tsupport f.f) :=
    IsCompact.add f.compact (IsCompact.neg f.compact)
  have hs : tsupport φ ⊆ tsupport f.f + -tsupport f.f := by
    refine closure_minimal ?_ hc.isClosed
    have he : (φ : E2 → ℂ) = (f.f ⋆[B] k) := funext (SchwartzMap.convolution_apply B f.f k)
    rw [he]
    exact (support_convolution_subset B).trans
      (Set.add_subset_add (subset_tsupport _) ((subset_tsupport _).trans hk))
  refine ⟨φ, hc.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans ?_, ?_, ?_⟩
  · rintro _ ⟨ξ, hξ, η, hη, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    have h := hE.2 ξ (f.inside hξ) (-η) (f.inside hη)
    rw [sub_neg_eq_add] at h
    exact h
  · unfold cost
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ => by
      simp [image_eq_zero_of_notMem_tsupport (mt (@f.inside ξ) hξ)]),
      ← integral_complex_ofReal]
    simp only [φ, SchwartzMap.convolution_apply, B, convolution_mul, zero_sub,
      reflected_apply hkf, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · intro p
    simp only [φ, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
      B, ContinuousLinearMap.mul_apply', hkf, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The Z half-disk sampling identity holds on any open region of pairwise distance below one. -/
theorem sampling_isometry (td : TransverseData D) (hE : Region E) (f : Probe E) :
    HasSum (fun p => layerWeight D p * ‖(𝓕 f.f) (D.transverse p)‖ ^ 2) (cost f) := by
  obtain ⟨φ, hφ, hs, hz, hf⟩ := autocorrelation hE f
  have hr := Complex.reCLM.hasSum (td.unweighted_gap φ hφ hs)
  rw [hz, Complex.reCLM_apply, Complex.ofReal_re] at hr
  refine hr.congr_fun fun p => ?_
  rw [hf, Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Young's inequality with reciprocal weights. -/
private lemma pair_le {w : ℝ} (hw : 0 < w) (a b : ℂ) :
    2 * (a * b).re ≤ w⁻¹ * ‖a‖ ^ 2 + w * ‖b‖ ^ 2 := by
  have h := Complex.re_le_norm (a * b)
  rw [norm_mul] at h
  apply le_of_mul_le_mul_left _ hw
  rw [mul_add, ← mul_assoc w w⁻¹, mul_inv_cancel₀ hw.ne']
  nlinarith only [mul_le_mul_of_nonneg_left h hw.le, sq_nonneg (‖a‖ - w * ‖b‖)]

/-- The cutoff contributes its full energy on K. Its cost pays for the sample
term in Young's inequality, leaving just the half-area coefficient term. -/
private lemma compact_bound (td : TransverseData D) (hE : Region E)
    {K : Set E2} (hK : IsCompact K) (hKE : K ⊆ E) (s : Finset D.Layer) (m : D.Layer → ℂ) :
    energy D.transverse s m K ≤ ∑ p ∈ s, (area2 (D.basis p) / 2) * ‖m p‖ ^ 2 := by
  obtain ⟨f, he, hf⟩ := cutoff hE hK hKE _ (amp_smooth D.transverse s m)
  rw [← amp_pair] at he hf
  obtain ⟨_, hw⟩ := td.weight_bounds
  have hp (p) : 0 < layerWeight D p := lt_of_lt_of_le zero_lt_one (hw p).1
  have hs := sum_le_hasSum s (fun p _ => mul_nonneg (hp p).le (sq_nonneg _))
    (sampling_isometry td hE f)
  have h := Finset.sum_le_sum (s := s) fun p _ =>
    pair_le (hp p) (m p) ((𝓕 f.f) (D.transverse p))
  have hi (p) : (layerWeight D p)⁻¹ = area2 (D.basis p) / 2 := inv_div _ _
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, hi] at h
  refine he.trans ?_
  linarith only [h, hs, hf]

end WeightedProof

/-- The second clause of ZScalarData, with no other scalar inputs. -/
theorem weighted {X : Config} (hx : Exact X) (D : PlanarLayerDecomp X) (ha : Areas D 2) :
    ∀ E, Region E → ∀ (s : Finset D.Layer) (m : D.Layer → ℂ),
      energy D.transverse s m E ≤ ∑ p ∈ s, (area2 (D.basis p) / 2) * ‖m p‖ ^ 2 := by
  intro E hE s m
  have td := transverse_data_of_unit_gap X hx.1 hx.2 D ha
  obtain ⟨K, hK, hKE, ht⟩ := exhaustion hE D.transverse s
  exact le_of_tendsto (ht m) (Eventually.of_forall fun n =>
    WeightedProof.compact_bound td hE (hK n) (hKE n) s m)

end Layers.ShortPair
