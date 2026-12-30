-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.ShortPair
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section
noncomputable section

namespace Layers

open Real Filter FourierTransform MeasureTheory Sampling
open scoped InnerProductSpace InnerProduct Topology Classical SchwartzMap ComplexConjugate ContDiff
  Pointwise Convolution

namespace ShortPair

/-! ## Joint Bessel on open frequency regions

For a fixed finite input, test its Fourier amplitude against its conjugate
times a smooth cutoff. A compact subregion where the cutoff equals one
contributes its entire energy. The scalar bound controls the norm of the
sampled test on all sites, and the marked gaps give orthogonality there.
Thus one line per test suffices in `Sampling.bessel_partners`. Exhaustion
then recovers the sharp open regions without using a boundary mass estimate.
-/

/-- Just the finite estimate in `Scalar.sample` for a single region. -/
def SampleBound {P : Type} (pos : P → E2) (u : ℝ) (E : Set E2) : Prop :=
  ∀ (s : Finset P) (m : P → ℂ), energy pos s m E ≤ u * ∑ p ∈ s, ‖m p‖ ^ 2

namespace JointProof

variable {P : Type} {pos : P → E2} {u x : ℝ} {E F : Set E2}

/-- The sign agrees with the finite energy in ShortPair. -/
theorem fourier_formula (f : 𝓢(E2, ℂ)) (p : E2) :
    (𝓕 f) p = ∫ ξ, conj (Marks.chi p ξ) * f ξ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  simp only [Marks.chi, ← Marks.phase_neg]
  simp only [Marks.phase, neg_mul, smul_eq_mul]

/-- Smooth tests with support compactly contained in the open region. -/
structure Probe (E : Set E2) where
  f : 𝓢(E2, ℂ)
  compact : HasCompactSupport f
  inside : tsupport f ⊆ E

theorem reflected (g : Probe F) :
    ∃ h : 𝓢(E2, ℂ), tsupport h ⊆ -tsupport g.f ∧ ∀ p, (𝓕 h) p = conj ((𝓕 g.f) p) := by
  let k := fun ξ => conj (g.f (-ξ))
  have hd : ContDiff ℝ ∞ k :=
    Complex.conjCLE.contDiff.comp (g.f.smooth'.comp contDiff_neg)
  have hs : tsupport k ⊆ -tsupport g.f := by
    refine closure_minimal ?_ (isClosed_tsupport g.f).neg
    intro ξ hξ
    change -ξ ∈ tsupport g.f
    exact subset_tsupport _ (show g.f (-ξ) ≠ 0 from fun hz => hξ (by simp [k, hz]))
  have hk : HasCompactSupport k :=
    (IsCompact.neg g.compact).of_isClosed_subset (isClosed_tsupport _) hs
  refine ⟨hk.toSchwartzMap hd, hs, fun p => ?_⟩
  rw [fourier_formula, fourier_formula, ← integral_conj, ← integral_neg_eq_self
    (fun ξ => conj (Marks.chi p ξ) * (hk.toSchwartzMap hd) ξ) volume]
  simp only [HasCompactSupport.toSchwartzMap_toFun, k, Marks.chi_neg, neg_neg, map_mul]

/-- Apply the marked gap to the convolution before restricting the sites.
Compactness prevents a boundary frequency from entering the test. -/
theorem gap_pair (hc : Cross x E F) {b : P → ℂ} (hb : Gap pos x b)
    (f : Probe E) (g : Probe F) :
    HasSum (fun p => (𝓕 f.f) (pos p) * conj ((𝓕 g.f) (pos p)) * b p) 0 := by
  obtain ⟨k, hk, hkf⟩ := reflected g
  let B := ContinuousLinearMap.mul ℂ ℂ
  let φ := SchwartzMap.convolution B f.f k
  have hcomp : IsCompact (tsupport f.f + -tsupport g.f) :=
    IsCompact.add f.compact (IsCompact.neg g.compact)
  have hsub : tsupport φ ⊆ tsupport f.f + -tsupport g.f := by
    refine closure_minimal ?_ hcomp.isClosed
    have he : (φ : E2 → ℂ) = (f.f ⋆[B] k) := funext (SchwartzMap.convolution_apply B f.f k)
    rw [he]
    exact (support_convolution_subset B).trans
      (Set.add_subset_add (subset_tsupport _) ((subset_tsupport _).trans hk))
  have ht : Test x φ := by
    refine ⟨hcomp.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans ?_⟩
    rintro _ ⟨ξ,hξ,η,hη,rfl⟩
    have h := hc ξ (f.inside hξ) (-η) (g.inside hη)
    rw [sub_neg_eq_add] at h
    rw [Metric.mem_ball, dist_zero_right]
    exact h.trans_le (Real.sqrt_le_sqrt (le_max_right _ _))
  simpa only [φ, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
    B, ContinuousLinearMap.mul_apply', hkf] using hb φ ht

/-- All integrals used in finite duality are over bounded regions. -/
theorem on_region {V : Type} [NormedAddCommGroup V] {v : E2 → V}
    (hE : Region E) (hv : Continuous v) : IntegrableOn v E volume := by
  have hb : Bornology.IsBounded E := Metric.isBounded_iff.mpr
    ⟨1, fun ξ hξ η hη => by rw [dist_eq_norm]; exact (hE.2 ξ hξ η hη).le⟩
  exact (hv.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

def amp (pos : P → E2) (s : Finset P) (m : P → ℂ) (ξ : E2) :=
  ∑ p ∈ s, m p * conj (Marks.chi (pos p) ξ)

theorem amp_smooth (pos : P → E2) (s : Finset P) (m : P → ℂ) :
    ContDiff ℝ ∞ (amp pos s m) := by
  unfold amp
  simp only [Marks.chi, ← Marks.phase_neg]
  unfold Marks.phase
  apply ContDiff.sum
  intro p _
  have hi : ContDiff ℝ ∞ (fun ξ => ⟪ξ, pos p⟫_ℝ) := by
    simp_rw [real_inner_comm (pos p) _]
    exact (innerSL ℝ (pos p)).contDiff
  have hr := (contDiff_const (c := 2 * π) |>.mul hi).neg
  exact contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.comp hr).mul contDiff_const).cexp

theorem amp_pair (pos : P → E2) (s : Finset P) (m : P → ℂ) (f : Probe E) :
    (∑ p ∈ s, m p * (𝓕 f.f) (pos p)) = ∫ ξ in E, amp pos s m ξ * f.f ξ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ => by
    rw [image_eq_zero_of_notMem_tsupport (mt (@f.inside ξ) hξ), mul_zero])]
  simp only [amp, Finset.sum_mul, fourier_formula, ← integral_const_mul, mul_assoc]
  symm
  apply integral_finsetSum
  intro p _
  apply Integrable.const_mul
  have hχ : Continuous (fun ξ => conj (Marks.chi (pos p) ξ)) := by
    unfold Marks.chi Marks.phase
    fun_prop
  exact (hχ.mul f.f.continuous).integrable_of_hasCompactSupport f.compact.mul_left

def cost (f : Probe E) : ℝ := ∫ ξ in E, ‖f.f ξ‖ ^ 2

/-- Dualize the finite estimate by testing against the conjugate sample itself.
This gives the full site norm bound after taking the supremum over windows. -/
theorem dual_finite (hu : 0 < u) (hs : SampleBound pos u E) (hE : Region E)
    (f : Probe E) (s : Finset P) :
    (∑ p ∈ s, ‖(𝓕 f.f) (pos p)‖ ^ 2) ≤ u * cost f := by
  let m := fun p => conj ((𝓕 f.f) (pos p))
  let a := amp pos s m
  have ha : Continuous a := (amp_smooth pos s m).continuous
  have hf := f.f.continuous
  have he := amp_pair pos s m f
  have hi : IntegrableOn (fun ξ => a ξ * f.f ξ) E volume := on_region hE (ha.mul hf)
  have hr : (∫ ξ in E, (a ξ * f.f ξ).re) = ∑ p ∈ s, ‖(𝓕 f.f) (pos p)‖ ^ 2 := by
    change (∫ ξ in E, RCLike.re (a ξ * f.f ξ)) = _
    rw [integral_re hi, ← he]
    change (∑ p ∈ s, m p * (𝓕 f.f) (pos p)).re = _
    simp only [Complex.re_sum, m, mul_comm (conj _), Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hle : (∫ ξ in E, 2 * u * (a ξ * f.f ξ).re) ≤
      ∫ ξ in E, ‖a ξ‖ ^ 2 + u ^ 2 * ‖f.f ξ‖ ^ 2 := by
    refine integral_mono (on_region hE (by fun_prop)) (on_region hE (by fun_prop)) fun ξ => ?_
    have h := mul_le_mul_of_nonneg_left (Complex.re_le_norm (a ξ * f.f ξ))
      (show 0 ≤ 2 * u by positivity)
    rw [norm_mul] at h
    exact h.trans (by nlinarith only [sq_nonneg (‖a ξ‖ - u * ‖f.f ξ‖)])
  rw [integral_const_mul, hr, integral_add (on_region hE (by fun_prop))
    (on_region hE (by fun_prop)), integral_const_mul] at hle
  have hsam : (∫ ξ in E, ‖a ξ‖ ^ 2) ≤ u * ∑ p ∈ s, ‖(𝓕 f.f) (pos p)‖ ^ 2 := by
    simpa only [m, Complex.norm_conj] using! hs s m
  unfold cost
  apply le_of_mul_le_mul_left _ hu
  linarith only [hle, hsam]

/-- The mark acts on all sites. No summability of the unweighted site measure
is needed to construct these vectors in ℓ². -/
theorem samples (hu : 0 < u) (hs : SampleBound pos u E) (hE : Region E)
    (f : Probe E) {b : P → ℂ} (hb : ∀ p, ‖b p‖ ≤ 1) :
    ∃ v : ScalarSamples P, (∀ p, v p = b p * conj ((𝓕 f.f) (pos p))) ∧
      ‖v‖ ^ 2 ≤ u * cost f := by
  let y := fun p => b p * conj ((𝓕 f.f) (pos p))
  have hy (s : Finset P) : (∑ p ∈ s, ‖y p‖ ^ 2) ≤ u * cost f := by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (dual_finite hu hs hE f s)
    simp only [y, norm_mul, Complex.norm_conj]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hb p)) _
  let v : ScalarSamples P := ⟨y, by
    apply memℓp_gen
    simpa using (summable_of_sum_le (fun p => sq_nonneg ‖y p‖) hy)⟩
  have hv : HasSum (fun p => ‖y p‖ ^ 2) (‖v‖ ^ 2) := by
    simpa using! lp.hasSum_norm (by simp) v
  exact ⟨v, fun _ => rfl, le_of_tendsto hv (Eventually.of_forall hy)⟩

/-- Modulation in the sample vector becomes conjugate multiplication
on the finite coefficient vector. -/
theorem window_pair (pos : P → E2) (s : Finset P) (m b : P → ℂ)
    (f : Probe E) (v : ScalarSamples P) (hv : ∀ p, v p = b p * conj ((𝓕 f.f) (pos p))) :
    ⟪v, scalarWindow s m⟫_ℂ =
      ∫ ξ in E, amp pos s (fun p => m p * conj (b p)) ξ * f.f ξ := by
  rw [← amp_pair, scalarWindow, inner_sum]
  simp only [lp.inner_single_right, RCLike.inner_apply, hv, map_mul, starRingEnd_self_apply,
    mul_assoc]

theorem window_norm (s : Finset P) (m : P → ℂ) :
    ‖scalarWindow s m‖ ^ 2 = ∑ p ∈ s, ‖m p‖ ^ 2 := by
  have he (p) : scalarWindow s m p = if p ∈ s then m p else 0 := by
    simp [scalarWindow, Pi.single_apply]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [show ⟪scalarWindow s m, scalarWindow s m⟫_ℂ =
    ∑ p ∈ s, ⟪scalarWindow s m, (lp.single 2 p (m p) : ScalarSamples P)⟫_ℂ from
      inner_sum s _ _, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [lp.inner_single_right, he, ite_eq_left hp, inner_self_eq_norm_sq]

/-- On an inner compact set the cutoff sees the exact energy. Throughout
the transition region the cutoff squared is bounded by the cutoff. -/
theorem cutoff {K : Set E2} (hE : Region E) (hK : IsCompact K) (hKE : K ⊆ E)
    (a : E2 → ℂ) (ha : ContDiff ℝ ∞ a) :
    ∃ f : Probe E, (∫ ξ in K, ‖a ξ‖ ^ 2) ≤ (∫ ξ in E, a ξ * f.f ξ).re ∧
      cost f ≤ (∫ ξ in E, a ξ * f.f ξ).re := by
  obtain ⟨L,hL,hKL,hLE⟩ := exists_compact_between hK hE.1 hKE
  obtain ⟨w,hw,hw01,hws,hwK⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hK.isClosed hKL
  let g := fun ξ => (w ξ : ℂ) * conj (a ξ)
  have hd : ContDiff ℝ ∞ g :=
    (Complex.ofRealCLM.contDiff.comp hw).mul (Complex.conjCLE.contDiff.comp ha)
  have hg : tsupport g ⊆ L := by
    refine closure_minimal ?_ hL.isClosed
    intro ξ hξ
    apply interior_subset
    rw [← hws]
    exact fun hz => hξ (by simp [g, hz])
  have hcg : HasCompactSupport g := hL.of_isClosed_subset (isClosed_tsupport _) hg
  let f : Probe E := ⟨hcg.toSchwartzMap hd, hcg, hg.trans hLE⟩
  have hp (ξ) : (a ξ * f.f ξ).re = w ξ * ‖a ξ‖ ^ 2 := by
    change (a ξ * ((w ξ : ℂ) * conj (a ξ))).re = _
    rw [mul_left_comm, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hi : IntegrableOn (fun ξ => a ξ * f.f ξ) E volume :=
    on_region hE (ha.continuous.mul f.f.continuous)
  have he : (∫ ξ in E, a ξ * f.f ξ).re = ∫ ξ in E, w ξ * ‖a ξ‖ ^ 2 := by
    change RCLike.re (∫ ξ in E, a ξ * f.f ξ) = _
    rw [← integral_re hi]
    exact integral_congr_ae (Eventually.of_forall hp)
  refine ⟨f, ?_, ?_⟩ <;> rw [he]
  · calc
      _ = ∫ ξ in K, w ξ * ‖a ξ‖ ^ 2 := by
        apply setIntegral_congr_fun hK.measurableSet
        intro ξ hξ
        simp only [(hwK ξ).mp hξ, one_mul]
      _ ≤ _ := setIntegral_mono_set (on_region hE (hw.continuous.mul (ha.continuous.norm.pow 2)))
        (Eventually.of_forall fun ξ => mul_nonneg (hw01 (Set.mem_range_self ξ)).1 (sq_nonneg _))
        (Eventually.of_forall fun _ h => hKE h)
  · unfold cost
    refine integral_mono (on_region hE (f.f.continuous.norm.pow 2))
      (on_region hE (hw.continuous.mul (ha.continuous.norm.pow 2))) fun ξ => ?_
    have h := hw01 (Set.mem_range_self ξ)
    change ‖(w ξ : ℂ) * conj (a ξ)‖ ^ 2 ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1, Complex.norm_conj,
      mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.1,h.2]) (sq_nonneg _)

open ContinuousLinearMap

/-- A contraction onto the line of a sampled test. A zero test gives
the zero map, so zero energies need no extra hypothesis. -/
def lineMap (v : ScalarSamples P) : ℂ →L[ℂ] ScalarSamples P :=
  toSpanSingleton ℂ ((‖v‖ : ℂ)⁻¹ • v)

theorem line_le (v : ScalarSamples P) (c : ℂ) : ‖lineMap v c‖ ≤ ‖c‖ := by
  by_cases hv : v = 0
  · simp [lineMap, hv]
  simp [lineMap, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem line_recover (v : ScalarSamples P) : lineMap v (‖v‖ : ℂ) = v := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
  rw [lineMap, toSpanSingleton_apply, smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem line_orth {v w : ScalarSamples P} (h : ⟪v,w⟫_ℂ = 0) (c d : ℂ) :
    ⟪lineMap v c, lineMap w d⟫_ℂ = 0 := by
  simp only [lineMap, toSpanSingleton_apply, inner_smul_left, inner_smul_right, h, mul_zero]

/-- Cauchy–Schwarz on the normalized line bounds the pairing by the squared
adjoint norm times the single factor u from finite scalar duality. -/
theorem line_bound (hu : 0 < u) (v z : ScalarSamples P)
    (hv : ‖v‖ ^ 2 ≤ u * (⟪v,z⟫_ℂ).re) :
    (⟪v,z⟫_ℂ).re ≤ u * ‖((lineMap v)†) z‖ ^ 2 := by
  by_cases h : 0 < (⟪v,z⟫_ℂ).re
  · have he : ⟪(‖v‖ : ℂ), ((lineMap v)†) z⟫_ℂ = ⟪v,z⟫_ℂ := by
      rw [adjoint_inner_right, line_recover]
    have hc : (⟪v,z⟫_ℂ).re ≤ ‖v‖ * ‖((lineMap v)†) z‖ := by
      have ht := norm_inner_le_norm (𝕜 := ℂ) (‖v‖ : ℂ) (((lineMap v)†) z)
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_norm] at ht
      exact (Complex.re_le_norm _).trans ht
    apply le_of_mul_le_mul_left _ h
    calc
      _ = (⟪v,z⟫_ℂ).re ^ 2 := (sq _).symm
      _ ≤ (‖v‖ * ‖((lineMap v)†) z‖) ^ 2 := pow_le_pow_left₀ h.le hc _
      _ = ‖v‖ ^ 2 * ‖((lineMap v)†) z‖ ^ 2 := mul_pow _ _ _
      _ ≤ (u * (⟪v,z⟫_ℂ).re) * ‖((lineMap v)†) z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hv (sq_nonneg _)
      _ = _ := by ring
  · exact (le_of_not_gt h).trans (by positivity)

/-- For a specified coefficient vector one smooth test line suffices for
each compact subregion. Its orthogonality will be proved on all of P. -/
theorem test_line (hu : 0 < u) (hs : SampleBound pos u E) (hE : Region E)
    {K : Set E2} (hK : IsCompact K) (hKE : K ⊆ E)
    (s : Finset P) (m b : P → ℂ) (hb : ∀ p, ‖b p‖ ≤ 1) :
    ∃ (v : ScalarSamples P) (f : Probe E),
      (∀ p, v p = b p * conj ((𝓕 f.f) (pos p))) ∧
      energy pos s (fun p => m p * conj (b p)) K ≤
        u * ‖((lineMap v)†) (scalarWindow s m)‖ ^ 2 := by
  obtain ⟨f,he,hf⟩ := cutoff hE hK hKE _ (amp_smooth pos s (fun p => m p * conj (b p)))
  obtain ⟨v,hv,hle⟩ := samples hu hs hE f hb
  rw [← window_pair pos s m b f v hv] at he hf
  exact ⟨v,f,hv,he.trans (line_bound hu _ _ (hle.trans (mul_le_mul_of_nonneg_left hf hu.le)))⟩

theorem ordinary_orth (hc : Cross x E F) {b : P → ℂ} (hb : Gap pos x b)
    (f : Probe E) (g : Probe F) {v w : ScalarSamples P}
    (hv : ∀ p, v p = conj ((𝓕 f.f) (pos p)))
    (hw : ∀ p, w p = b p * conj ((𝓕 g.f) (pos p))) : ⟪v,w⟫_ℂ = 0 := by
  refine (lp.hasSum_inner (𝕜 := ℂ) v w).unique ?_
  have he (p) : ⟪v p,w p⟫_ℂ = (𝓕 f.f) (pos p) * conj ((𝓕 g.f) (pos p)) * b p := by
    rw [RCLike.inner_apply, hv, hw, starRingEnd_self_apply]
    ring
  simp_rw [he]
  exact gap_pair hc hb f g

theorem partner_orth {b c : P → ℂ} (hd : ∀ p, b p = 0 ∨ c p = 0)
    (g h : Probe F) {v w : ScalarSamples P}
    (hv : ∀ p, v p = b p * conj ((𝓕 g.f) (pos p)))
    (hw : ∀ p, w p = c p * conj ((𝓕 h.f) (pos p))) : ⟪v,w⟫_ℂ = 0 := by
  refine (lp.hasSum_inner (𝕜 := ℂ) v w).unique ?_
  have he (p) : ⟪v p,w p⟫_ℂ = 0 := by
    rcases hd p with h | h
    · simp [hv, h]
    · simp [hw, h]
  simp_rw [he]
  exact hasSum_zero

/-- The compact sets need not themselves be regions. All uses of the
scalar bound refer to the original open regions E and F. -/
theorem compact_bound (hu : 0 < u) (hs : SampleBound pos u E) (ht : SampleBound pos u F)
    (hE : Region E) (hF : Region F) (hc : Cross x E F)
    {K L : Set E2} (hK : IsCompact K) (hKE : K ⊆ E) (hL : IsCompact L) (hLF : L ⊆ F)
    (s : Finset P) (m : P → ℂ) (t : Finset E2) (b : E2 → P → ℂ)
    (hb : ∀ i ∈ t, ∀ p, ‖b i p‖ ≤ 1) (hg : ∀ i ∈ t, Gap pos x (b i))
    (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∀ p, b i p = 0 ∨ b j p = 0) :
    energy pos s m K + (∑ i ∈ t, energy pos s (fun p => m p * conj (b i p)) L) ≤
      u * ∑ p ∈ s, ‖m p‖ ^ 2 := by
  obtain ⟨v,f,hv,he⟩ := test_line hu hs hE hK hKE s m (fun _ => 1) (by simp)
  simp only [map_one, one_mul, mul_one] at hv he
  choose w g hw hle using fun i : t =>
    test_line hu ht hF hL hLF s m (b i.val) (hb i.val i.property)
  have ho (i : t) : ⟪v,w i⟫_ℂ = 0 :=
    ordinary_orth hc (hg i.val i.property) f (g i) hv (hw i)
  have hp (i j : t) (hij : i ≠ j) : ⟪w i,w j⟫_ℂ = 0 :=
    partner_orth (hd i.val i.property j.val j.property (fun e => hij (Subtype.ext e)))
      (g i) (g j) (hw i) (hw j)
  have hj := bessel_partners (lineMap v) (fun i => lineMap (w i)) Finset.univ
    (line_le _) (fun i _ => line_le _) (fun i _ => line_orth (ho i))
    (fun i _ j _ hij => line_orth (hp i j hij)) (scalarWindow s m)
  rw [window_norm] at hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj hu.le)
  rw [mul_add, Finset.mul_sum]
  refine add_le_add he ?_
  rw [← Finset.sum_attach t (fun i => energy pos s (fun p => m p * conj (b i p)) L)]
  exact Finset.sum_le_sum (fun i _ => hle i)

/-- Exhaust from within, using one sequence for all coefficients on the
region. This also handles the empty region. -/
theorem exhaustion (hE : Region E) (pos : P → E2) (s : Finset P) :
    ∃ K : ℕ → Set E2, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ E) ∧
      ∀ m, Tendsto (fun n => energy pos s m (K n)) atTop (𝓝 (energy pos s m E)) := by
  let : LocallyCompactSpace E := hE.1.locallyCompactSpace
  let K (n : ℕ) : Set E2 := Subtype.val '' compactCovering E n
  have hK (n) : IsCompact (K n) :=
    (isCompact_compactCovering E n).image continuous_subtypeVal
  have hm : Monotone K := fun _ _ h => Set.image_mono (compactCovering_subset E h)
  have hU : ⋃ n, K n = E := by
    unfold K
    rw [← Set.image_iUnion, iUnion_compactCovering, Set.image_univ, Subtype.range_val]
  refine ⟨K, hK, fun n => hU ▸ Set.subset_iUnion K n, fun m => ?_⟩
  have hi : IntegrableOn (fun ξ => ‖amp pos s m ξ‖ ^ 2) (⋃ n, K n) volume := by
    rw [hU]
    exact on_region hE ((amp_smooth pos s m).continuous.norm.pow 2)
  have ht := tendsto_setIntegral_of_monotone (fun n => (hK n).measurableSet) hm hi
  rw [hU] at ht
  exact ht

end JointProof

/-- Joint Bessel from the two ordinary finite estimates with `u > 0` and
the stated region and cross-distance conditions. The marks `b i` for
`i ∈ t` have modulus at most one, pairwise disjoint supports and the
full zero-extended marked gaps. -/
theorem jointBessel_of_sample {P : Type} {pos : P → E2} {u x : ℝ} {E F : Set E2}
    (hu : 0 < u) (hs : SampleBound pos u E) (ht : SampleBound pos u F)
    (hE : Region E) (hF : Region F) (hc : Cross x E F)
    (s : Finset P) (m : P → ℂ) (t : Finset E2) (b : E2 → P → ℂ)
    (hb : ∀ i ∈ t, ∀ p, ‖b i p‖ ≤ 1) (hg : ∀ i ∈ t, Gap pos x (b i))
    (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∀ p, b i p = 0 ∨ b j p = 0) :
    energy pos s m E + (∑ i ∈ t, energy pos s (fun p => m p * conj (b i p)) F) ≤
      u * ∑ p ∈ s, ‖m p‖ ^ 2 := by
  obtain ⟨K,hK,hKE,h₁⟩ := JointProof.exhaustion hE pos s
  obtain ⟨L,hL,hLF,h₂⟩ := JointProof.exhaustion hF pos s
  have hl := (h₁ m).add (tendsto_finsetSum t fun i _ => h₂ (fun p => m p * conj (b i p)))
  exact le_of_tendsto hl (Eventually.of_forall fun n =>
    JointProof.compact_bound hu hs ht hE hF hc (hK n) (hKE n) (hL n) (hLF n) s m t b hb hg hd)

/-- §8.2 joint Bessel on a selected class. Neither the local count bound
nor the smooth disk kernels in `Scalar` are used. -/
theorem zJointBessel : ZJointBessel := by
  intro P pos u x hu hs _ _ E F hE hF hc s m t b hb hg hd
  exact jointBessel_of_sample hu (hs.sample E hE) (hs.sample F hF) hE hF hc s m t b hb hg hd

end ShortPair
end Layers
