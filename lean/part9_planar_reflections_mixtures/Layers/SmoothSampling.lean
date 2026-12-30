-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.FullSampling
public import Layers.Joint
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section
noncomputable section

namespace Layers

open D4GaussianOptimality FourierGaps Real Filter FourierTransform MeasureTheory Sampling
open scoped InnerProductSpace InnerProduct Topology Classical SchwartzMap ComplexConjugate
  ContDiff Pointwise Convolution ENNReal

namespace MarkTests
namespace SmoothSampling

open ShortPair.JointProof

variable {X : Config} {D : PlanarLayerDecomp X} {G J : Set E2}

/-! ## Weighted scalar sampling on the full transverse configuration

On an open region the pairwise distance tests `< 1` and `≤ 1` agree.
The finite weighted estimate of Z II.2 controls synthesis of the
restricted negative characters. Duality gives ordinary inverse Fourier
sampling. No gap for an unweighted selection is used.
-/

theorem strict_region (hG : Region G) : ShortPair.Region G := by
  refine ⟨hG.1, fun ξ hξ η hη => ?_⟩
  have h : G ⊆ interior (Metric.closedBall η 1) := by
    apply hG.1.subset_interior_iff.mpr
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hG.2 ζ hζ η hη
  rw [interior_closedBall'] at h
  exact (dist_eq_norm ξ η) ▸ Metric.mem_ball.mp (h hξ)

private theorem weight_pos (D : PlanarLayerDecomp X) (i : D.Layer) :
    0 < area2 (D.basis i) / 2 :=
  half_pos (abs_pos.mpr (det2_ne_zero_of_indep (D.indep i)))

theorem wave_mem (hG : Region G) (p : E2) (u : ℝ) :
    MemLp (G.indicator fun ξ => conj (Marks.chi p ξ) / (↑(√u) : ℂ)) 2 volume := by
  have hb : Bornology.IsBounded G := Metric.isBounded_iff.mpr
    ⟨1, fun ξ hξ η hη => by rw [dist_eq_norm]; exact hG.2 ξ hξ η hη⟩
  have : IsFiniteMeasure (volume.restrict G) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hb.measure_lt_top⟩
  refine (memLp_indicator_iff_restrict hG.1.measurableSet.nullMeasurableSet).mpr ?_
  have hc : Continuous (fun ξ => conj (Marks.chi p ξ) / (↑(√u) : ℂ)) := by
    unfold Marks.chi Marks.phase
    fun_prop
  refine MemLp.of_bound hc.aestronglyMeasurable (1 / ‖(↑(√u) : ℂ)‖)
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_div, Complex.norm_conj, Marks.norm_chi]

/-- Riesz vector for one site, with reciprocal square-root normalization. -/
def wave (hG : Region G) (p : E2) (u : ℝ) : ScalarSpace :=
  (wave_mem hG p u).toLp _

theorem wave_ae (hG : Region G) (p : E2) (u : ℝ) :
    (wave hG p u : E2 → ℂ) =ᵐ[volume]
      G.indicator (fun ξ => conj (Marks.chi p ξ) / (↑(√u) : ℂ)) :=
  (wave_mem hG p u).coeFn_toLp

theorem wave_inner (hG : Region G) (p : E2) (u : ℝ) (f : ScalarSpace) :
    ⟪wave hG p u, f⟫_ℂ =
      𝓕⁻ (G.indicator (fun ξ => f ξ)) p / (↑(√u) : ℂ) := by
  rw [L2.inner_def, Real.fourierInv_eq', ← integral_div]
  apply integral_congr_ae
  filter_upwards [wave_ae hG p u] with ξ hξ
  rw [hξ, RCLike.inner_apply]
  by_cases h : ξ ∈ G
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, map_div₀,
      Complex.conj_ofReal, starRingEnd_self_apply, smul_eq_mul, mul_comm (f ξ),
      div_mul_eq_mul_div]
    rfl
  · simp [h]

private theorem scalar_norm_sq (f : ScalarSpace) :
    ‖f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) f, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  simp only [inner_self_eq_norm_sq]

variable {P : Type}

/-- The squared norm of finite synthesis is exactly the weighted Fourier energy. -/
theorem synthesis_norm (hG : Region G) (pos : P → E2) (w : P → ℝ)
    (s : Finset P) (m : P → ℂ) :
    ‖∑ i ∈ s, m i • wave hG (pos i) (w i)‖ ^ 2 =
      ShortPair.energy pos s (fun i => m i / (↑(√(w i)) : ℂ)) G := by
  rw [scalar_norm_sq, ShortPair.energy, ← integral_indicator hG.1.measurableSet]
  have hw : ∀ᵐ ξ ∂volume, ∀ i ∈ s, (m i • wave hG (pos i) (w i) : ScalarSpace) ξ =
      m i * G.indicator (fun η => conj (Marks.chi (pos i) η) / (↑(√(w i)) : ℂ)) ξ := by
    apply (ae_ball_iff s.countable_toSet).mpr
    intro i _
    filter_upwards [Lp.coeFn_smul (m i) (wave hG (pos i) (w i)),
      wave_ae hG (pos i) (w i)] with ξ h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards [hw, Lp.coeFn_finsetSum s (fun i => m i • wave hG (pos i) (w i))]
    with ξ hξ he
  rw [he, Finset.sum_apply, Finset.sum_congr rfl hξ]
  by_cases h : ξ ∈ G
  · simp only [Set.indicator_of_mem h, div_mul_eq_mul_div, mul_div_assoc]
  · simp [h]

/-- Only the finite energy clause of `ShortPair.ZScalarData` is needed. -/
def WeightedBound (D : PlanarLayerDecomp X) : Prop :=
  ∀ G, ShortPair.Region G → ∀ (s : Finset D.Layer) (m : D.Layer → ℂ),
    ShortPair.energy D.transverse s m G ≤
      ∑ i ∈ s, area2 (D.basis i) / 2 * ‖m i‖ ^ 2

def site (D : PlanarLayerDecomp X) (hG : Region G) (i : D.Layer) : ScalarSpace :=
  wave hG (D.transverse i) (area2 (D.basis i) / 2)

theorem synthesis_bound (hD : WeightedBound D) (hG : Region G)
    (s : Finset D.Layer) (m : D.Layer → ℂ) :
    ‖∑ i ∈ s, m i • site D hG i‖ ^ 2 ≤ ∑ i ∈ s, ‖m i‖ ^ 2 := by
  let w (i : D.Layer) := area2 (D.basis i) / 2
  rw [show (site D hG) = fun i => wave hG (D.transverse i) (w i) from rfl,
    synthesis_norm]
  refine (hD G (strict_region hG) s _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : 0 < w i := weight_pos D i
  rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hi.le]
  exact mul_div_cancel₀ _ hi.ne'

/-- Test the finite synthesis bound against the vector of its own coefficients. -/
theorem analysis_bound (hD : WeightedBound D) (hG : Region G)
    (f : ScalarSpace) (s : Finset D.Layer) :
    ∑ i ∈ s, ‖⟪site D hG i, f⟫_ℂ‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  let m := fun i => ⟪site D hG i, f⟫_ℂ
  let v := ∑ i ∈ s, m i • site D hG i
  have hv : ‖v‖ ^ 2 ≤ ∑ i ∈ s, ‖m i‖ ^ 2 := synthesis_bound hD hG s m
  have he : (⟪v, f⟫_ℂ).re = ∑ i ∈ s, ‖m i‖ ^ 2 := by
    unfold v
    rw [sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left]
    change (conj (m i) * m i).re = _
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hb := (Complex.re_le_norm ⟪v, f⟫_ℂ).trans (norm_inner_le_norm v f)
  rw [he] at hb
  change ∑ i ∈ s, ‖m i‖ ^ 2 ≤ _
  nlinarith only [hv, hb, sq_nonneg (‖v‖ - ‖f‖)]

def analysisLin (hD : WeightedBound D) (hG : Region G) :
    ScalarSpace →ₗ[ℂ] ScalarSamples D.Layer where
  toFun f := ⟨fun i => ⟪site D hG i, f⟫_ℂ, by
    apply memℓp_gen
    simpa using (summable_of_sum_le (fun i => sq_nonneg ‖⟪site D hG i, f⟫_ℂ‖)
      (analysis_bound hD hG f))⟩
  map_add' f g := lp.ext (funext fun i => inner_add_right (𝕜 := ℂ) (site D hG i) f g)
  map_smul' c f := lp.ext (funext fun i => inner_smul_right (site D hG i) f c)

theorem analysis_contract (hD : WeightedBound D) (hG : Region G) (f : ScalarSpace) :
    ‖analysisLin hD hG f‖ ≤ ‖f‖ := by
  have h : HasSum (fun i => ‖⟪site D hG i, f⟫_ℂ‖ ^ 2) (‖analysisLin hD hG f‖ ^ 2) := by
    simpa using! lp.hasSum_norm (by simp) (analysisLin hD hG f)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (le_of_tendsto h (Eventually.of_forall (analysis_bound hD hG f)))

/-- The full map on a common ambient L² space, zero for inadmissible regions. -/
def sampling (hD : WeightedBound D) (G : Set E2) : ScalarSpace →L[ℂ] ScalarSamples D.Layer :=
  if hG : Region G then
    (analysisLin hD hG).mkContinuous 1 (fun f => by simpa using analysis_contract hD hG f)
  else 0

theorem sampling_contract (hD : WeightedBound D) (hG : Region G) (f : ScalarSpace) :
    ‖sampling hD G f‖ ≤ ‖f‖ := by
  rw [sampling, dite_eq_left hG]
  exact analysis_contract hD hG f

/-- Ordinary weighted inverse Fourier sampling in Z II.2. -/
def Formula (D : PlanarLayerDecomp X)
    (A : Set E2 → ScalarSpace →L[ℂ] ScalarSamples D.Layer) : Prop :=
  ∀ G, Region G → ∀ (f : ScalarSpace) (i : D.Layer),
    A G f i = 𝓕⁻ (G.indicator (fun ξ => f ξ)) (D.transverse i) /
      (↑(√(area2 (D.basis i) / 2)) : ℂ)

theorem sampling_formula (hD : WeightedBound D) : Formula D (sampling hD) := by
  intro G hG f i
  rw [sampling, dite_eq_left hG]
  exact wave_inner hG (D.transverse i) (area2 (D.basis i) / 2) f

variable {A : Set E2 → ScalarSpace →L[ℂ] ScalarSamples D.Layer}

/-- Each column of the adjoint is the corresponding restricted character. -/
theorem Formula.single (hA : Formula D A) (hG : Region G) (i : D.Layer) (z : ℂ) :
    (A G).adjoint (lp.single 2 i z) = z • site D hG i := by
  apply ext_inner_right ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left,
    RCLike.inner_apply, inner_smul_left, site, wave_inner, hA G hG, mul_comm]

theorem Formula.window (hA : Formula D A) (hG : Region G)
    (s : Finset D.Layer) (m : D.Layer → ℂ) :
    (A G).adjoint (scalarWindow s m) = ∑ i ∈ s, m i • site D hG i := by
  simp only [scalarWindow, map_sum, hA.single hG]

/-- Diagonal of the sharp disk kernel, without a limit of multipliers. -/
theorem Formula.diagonal (hA : Formula D A) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/2)
    (i : D.Layer) :
    ‖(A (disk r)).adjoint (lp.single 2 i (1:ℂ))‖ ^ 2 =
      π * r ^ 2 / (area2 (D.basis i)/2) := by
  have hG := ball_region (0 : E2) hr'
  rw [hA.single hG, one_smul, site, scalar_norm_sq]
  calc
    _ = ∫ ξ in disk r, (1 / (area2 (D.basis i)/2)) := by
      rw [← integral_indicator hG.1.measurableSet]
      apply integral_congr_ae
      filter_upwards [wave_ae hG (D.transverse i) (area2 (D.basis i) / 2)] with ξ hξ
      rw [hξ]
      by_cases h : ξ ∈ disk r
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, norm_div, Complex.norm_conj,
          Marks.norm_chi, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, one_pow,
          Real.sq_sqrt (weight_pos D i).le]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, norm_zero, zero_pow (by decide)]
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, LossTests.disk_area _ hr.le, mul_one_div]

private theorem char_eq (p ξ : E2) :
    conj (Marks.chi p ξ) = Complex.exp ((-2 * π * ⟪p, ξ⟫_ℝ : ℝ) * Complex.I) := by
  rw [Marks.chi, ← Marks.phase_neg, Marks.phase, real_inner_comm ξ p, neg_mul, neg_mul]

theorem Formula.window_norm (hA : Formula D A) (hG : Region G)
    (s : Finset D.Layer) (u : ℝ) (hu : 0 < u)
    (he : ∀ i ∈ s, area2 (D.basis i) / 2 = u) (m : D.Layer → ℂ) :
    ‖(A G).adjoint (scalarWindow s m)‖ ^ 2 =
      ∫ ξ in G, ‖amp D.transverse s m ξ‖ ^ 2 / u := by
  rw [hA.window hG]
  have hw : (∑ i ∈ s, m i • site D hG i) =
      ∑ i ∈ s, m i • wave hG (D.transverse i) u :=
    Finset.sum_congr rfl fun i hi => by rw [site, he i hi]
  rw [hw, synthesis_norm hG D.transverse (fun _ => u), ShortPair.energy]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, norm_div,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hu.le, amp]

theorem Formula.finite (hA : Formula D A) (G : Set E2) (hG : Region G)
    (s : Finset D.Layer) (hs : s.Nonempty) (u : ℝ)
    (he : ∀ i ∈ s, area2 (D.basis i) / 2 = u) (m : D.Layer → ℂ) :
    sectionMeasure D.transverse u s m G =
      ENNReal.ofReal (‖(A G).adjoint (scalarWindow s m)‖ ^ 2 / s.card) := by
  obtain ⟨i, hi⟩ := hs
  have hu : 0 < u := he i hi ▸ weight_pos D i
  have hc := (amp_smooth D.transverse s m).continuous
  rw [hA.window_norm hG s u hu he, ← integral_div, sectionMeasure,
    withDensity_apply _ hG.1.measurableSet, ofReal_integral_eq_lintegral_ofReal]
  · simp only [amp, char_eq, div_div]
  · exact on_region (strict_region hG) (((hc.norm.pow 2).div_const _).div_const _)
  · exact Eventually.of_forall fun ξ => div_nonneg (div_nonneg (sq_nonneg _) hu.le)
      (Nat.cast_nonneg _)

/-! ## Approximation by compact interior tests

The orthogonal complement of the test functions consists of functions
vanishing almost everywhere on the region. This gives approximation
even if the boundary has positive area.
-/

private def tests (G : Set E2) : Submodule ℂ ScalarSpace where
  carrier := {f | ∃ a : Probe G, a.f.toLp 2 volume = f}
  zero_mem' := by
    refine ⟨⟨0, ?_, ?_⟩, ?_⟩
    · exact HasCompactSupport.zero
    · simp
    · exact (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E2)).map_zero
  add_mem' := by
    rintro f g ⟨a, rfl⟩ ⟨b, rfl⟩
    have hs : tsupport ⇑(a.f + b.f) ⊆ tsupport a.f ∪ tsupport b.f :=
      tsupport_add _ _
    have hc : HasCompactSupport ⇑(a.f + b.f) :=
      (IsCompact.union a.compact b.compact).of_isClosed_subset (isClosed_tsupport _) hs
    exact ⟨⟨a.f + b.f, hc, hs.trans (Set.union_subset a.inside b.inside)⟩,
      (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E2)).map_add a.f b.f⟩
  smul_mem' := by
    rintro c f ⟨a, rfl⟩
    have hs : tsupport ⇑(c • a.f) ⊆ tsupport a.f :=
      tsupport_smul_subset_right (fun _ => c) a.f
    have hc : HasCompactSupport ⇑(c • a.f) :=
      a.compact.isCompact.of_isClosed_subset (isClosed_tsupport _) hs
    exact ⟨⟨c • a.f, hc, hs.trans a.inside⟩,
      (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E2)).map_smul c a.f⟩

private theorem vanishes (hG : IsOpen G) {v : ScalarSpace} (hv : v ∈ (tests G)ᗮ) :
    ∀ᵐ ξ ∂volume, ξ ∈ G → v ξ = 0 := by
  apply hG.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp v).locallyIntegrable (by norm_num)).locallyIntegrableOn G)
  intro b hb hc hs
  let a (ξ : E2) := (b ξ : ℂ)
  have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp hb
  have hsub : tsupport a ⊆ tsupport b := by
    exact closure_mono (fun ξ hξ hz => hξ (by simp [a, hz]))
  have hca : HasCompactSupport a :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub
  let t : Probe G := ⟨hca.toSchwartzMap ha, hca, hsub.trans hs⟩
  have ht : t.f.toLp 2 volume ∈ tests G := ⟨t, rfl⟩
  have hz := ((tests G).mem_orthogonal v).mp hv _ ht
  rw [L2.inner_def] at hz
  refine Eq.trans ?_ hz
  apply integral_congr_ae
  filter_upwards [t.f.coeFn_toLp (p := 2) (by norm_num) volume] with ξ hξ
  rw [hξ, RCLike.inner_apply, Complex.real_smul]
  change (b ξ : ℂ) * v ξ = v ξ * conj (b ξ : ℂ)
  rw [Complex.conj_ofReal, mul_comm]

theorem approximate (hG : IsOpen G) (f : ScalarSpace) :
    ∃ a : ℕ → Probe G, Tendsto (fun n => (a n).f.toLp 2 volume) atTop
      (𝓝 (((Lp.memLp f).indicator hG.measurableSet.nullMeasurableSet).toLp _)) := by
  let hf := (Lp.memLp f).indicator hG.measurableSet.nullMeasurableSet
  let g := hf.toLp _
  have h : g ∈ (tests G).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    apply (Submodule.mem_orthogonal _ _).mpr
    intro v hv
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [vanishes hG hv, hf.coeFn_toLp] with ξ hz hξ
    change ⟪v ξ, g ξ⟫_ℂ = (0 : ℂ)
    rw [show g ξ = _ from hξ]
    by_cases hi : ξ ∈ G
    · rw [hz hi, inner_zero_left]
    · rw [Set.indicator_of_notMem hi, inner_zero_right]
  change g ∈ closure (tests G : Set ScalarSpace) at h
  obtain ⟨x,hx,hlim⟩ := mem_closure_iff_seq_limit.mp h
  change ∀ n, ∃ a : Probe G, a.f.toLp 2 volume = x n at hx
  choose a ha using hx
  exact ⟨a, by simpa only [ha] using hlim⟩

theorem Formula.approx (hA : Formula D A) (hG : Region G) (f : ScalarSpace) :
    ∃ a : ℕ → Probe G, Tendsto (fun n => A G ((a n).f.toLp 2 volume))
      atTop (𝓝 (A G f)) := by
  obtain ⟨a, ha⟩ := approximate hG.1 f
  let hf := (Lp.memLp f).indicator hG.1.measurableSet.nullMeasurableSet
  have he : A G (hf.toLp _) = A G f := by
    apply lp.ext
    funext i
    rw [hA G hG, hA G hG]
    congr 1
    apply Real.fourierInv_congr_ae
    filter_upwards [hf.coeFn_toLp] with ξ hξ
    by_cases h : ξ ∈ G
    · simp only [Set.indicator_of_mem h, hξ]
    · simp [h]
  refine ⟨a, ?_⟩
  rw [← he]
  exact ((A G).continuous.tendsto _).comp ha

/-- Conjugating the input turns the inverse transform into the conjugate
of a forward transform without changing the frequency support. -/
theorem Formula.probe (hA : Formula D A) (hG : Region G) (a : Probe G) :
    ∃ b : Probe G, ∀ i, A G (a.f.toLp 2 volume) i =
      conj ((𝓕 b.f) (D.transverse i)) / (↑(√(area2 (D.basis i)/2)) : ℂ) := by
  let q := fun ξ => conj (a.f ξ)
  have hd : ContDiff ℝ ∞ q := Complex.conjCLE.contDiff.comp a.f.smooth'
  have hs : tsupport q ⊆ tsupport a.f :=
    closure_mono (fun ξ hξ hz => hξ (by simp [q, hz]))
  have hc : HasCompactSupport q :=
    a.compact.isCompact.of_isClosed_subset (isClosed_tsupport _) hs
  let b : Probe G := ⟨hc.toSchwartzMap hd, hc, hs.trans a.inside⟩
  refine ⟨b, fun i => ?_⟩
  rw [hA G hG, Real.fourierInv_eq', fourier_formula, ← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards [a.f.coeFn_toLp (p := 2) (by norm_num) volume] with ξ hξ
  have he : G.indicator (fun η => a.f.toLp 2 volume η) ξ = a.f ξ := by
    by_cases h : ξ ∈ G
    · rw [Set.indicator_of_mem h, hξ]
    · rw [Set.indicator_of_notMem h, image_eq_zero_of_notMem_tsupport (mt (@a.inside ξ) h)]
  simp only [he, smul_eq_mul, map_mul, starRingEnd_self_apply, b,
    HasCompactSupport.toSchwartzMap_toFun, q, Marks.chi, Marks.phase]

/-- Before any mark or sum is introduced, one convolution works at
every site. Compact supports keep the difference set in the open gap. -/
theorem cross_test {d : ℝ} (hc : Cross G J (radius d)) (a : Probe G) (b : Probe J) :
    ∃ φ : 𝓢(E2,ℂ), Test d φ ∧
      ∀ p, (𝓕 φ) p = (𝓕 a.f) p * conj ((𝓕 b.f) p) := by
  obtain ⟨k, hk, hkf⟩ := reflected b
  let B := ContinuousLinearMap.mul ℂ ℂ
  let φ := SchwartzMap.convolution B a.f k
  have hcomp : IsCompact (tsupport a.f + -tsupport b.f) :=
    IsCompact.add a.compact (IsCompact.neg b.compact)
  have hsub : tsupport φ ⊆ tsupport a.f + -tsupport b.f := by
    refine closure_minimal ?_ hcomp.isClosed
    have he : (φ : E2 → ℂ) = (a.f ⋆[B] k) := funext (SchwartzMap.convolution_apply B a.f k)
    rw [he]
    exact (support_convolution_subset B).trans
      (Set.add_subset_add (subset_tsupport _) ((subset_tsupport _).trans hk))
  refine ⟨φ, ⟨hcomp.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans ?_⟩, ?_⟩
  · rintro _ ⟨ξ,hξ,η,hη,rfl⟩
    have h := hc ξ (a.inside hξ) (-η) (b.inside hη)
    rw [sub_neg_eq_add] at h
    rw [Metric.mem_ball, dist_zero_right]
    exact h
  · intro p
    simp only [φ, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
      B, ContinuousLinearMap.mul_apply', hkf]

theorem Formula.smooth (hA : Formula D A) (hG : Region G) (hJ : Region J)
    {d : ℝ} (hc : Cross G J (radius d)) (f g : ScalarSpace) :
    ∃ a b : ℕ → ScalarSpace, Tendsto (fun n => A G (a n)) atTop (𝓝 (A G f)) ∧
      Tendsto (fun n => A J (b n)) atTop (𝓝 (A J g)) ∧
      ∀ n, ∃ φ : 𝓢(E2,ℂ), Test d φ ∧
        ∀ i, A J (b n) i * conj (A G (a n) i) =
          (𝓕 φ) (D.transverse i) / ((area2 (D.basis i) / 2 : ℝ) : ℂ) := by
  obtain ⟨a,ha⟩ := hA.approx hG f
  obtain ⟨b,hb⟩ := hA.approx hJ g
  refine ⟨fun n => (a n).f.toLp 2 volume, fun n => (b n).f.toLp 2 volume, ha, hb,
    fun n => ?_⟩
  obtain ⟨α,hα⟩ := hA.probe hG (a n)
  obtain ⟨β,hβ⟩ := hA.probe hJ (b n)
  obtain ⟨φ,hφ,hp⟩ := cross_test hc α β
  refine ⟨φ, hφ, fun i => ?_⟩
  rw [hβ, hα, map_div₀, Complex.conj_ofReal, starRingEnd_self_apply, div_mul_div_comm,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (weight_pos D i).le, hp, mul_comm]

/-- The direct Z II.2 formula and contractivity suffice for all the
fields of `FullSample`. The proof works for the given operator itself. -/
def Formula.toFullSample (hA : Formula D A)
    (hC : ∀ G, Region G → ∀ f, ‖A G f‖ ≤ ‖f‖) : FullSample D where
  A := A
  contraction := hC
  smooth := hA.smooth
  diagonal := hA.diagonal
  finite := hA.finite

/-- Construct the operator from the finite scalar bound alone. -/
def WeightedBound.toFullSample (hD : WeightedBound D) : FullSample D :=
  (sampling_formula hD).toFullSample (fun _ => sampling_contract hD)

/-- Conversely, the ordinary contraction gives the finite clause of
`ShortPair.ZScalarData`, including windows with different weights. -/
theorem Formula.weightedBound (hA : Formula D A)
    (hC : ∀ G, Region G → ∀ f, ‖A G f‖ ≤ ‖f‖) : WeightedBound D := by
  intro G hG s m
  have h : Region G := ⟨hG.1, fun ξ hξ η hη => (hG.2 ξ hξ η hη).le⟩
  let w (i : D.Layer) := area2 (D.basis i) / 2
  let z (i : D.Layer) := m i * (↑(√(w i)) : ℂ)
  have hz : (fun i => z i / (↑(√(w i)) : ℂ)) = m := by
    funext i
    have hi : 0 < w i := weight_pos D i
    exact mul_div_cancel_right₀ _ (by positivity)
  have he : ‖(A G).adjoint (scalarWindow s z)‖ ^ 2 = ShortPair.energy D.transverse s m G := by
    rw [hA.window h, show (site D h) = fun i => wave h (D.transverse i) (w i) from rfl,
      synthesis_norm, hz]
  have ha : ‖(A G).adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (A G).opNorm_le_bound zero_le_one (fun f => by simpa using hC G h f)
  have hb : ‖(A G).adjoint (scalarWindow s z)‖ ≤ ‖scalarWindow s z‖ :=
    ((A G).adjoint.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  rw [← he]
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq ?_
  rw [ShortPair.JointProof.window_norm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [z, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (show 0 ≤ w i from (weight_pos D i).le)]
  exact mul_comm _ _

/-- This equivalence concerns contractivity. The isometry assertion of
Z II.2 is stronger and is only used in the forward direction below. -/
theorem weightedBound_iff (D : PlanarLayerDecomp X) :
    WeightedBound D ↔ ∃ A : Set E2 → ScalarSpace →L[ℂ] ScalarSamples D.Layer,
      Formula D A ∧ ∀ G, Region G → ∀ f, ‖A G f‖ ≤ ‖f‖ :=
  ⟨fun h => ⟨sampling h, sampling_formula h, fun _ => sampling_contract h⟩,
    fun ⟨_, hA, hC⟩ => hA.weightedBound hC⟩

/-! ## The isometry in Z II.2 on the region's own L² space -/

/-- Ordinary scalar sampling before restriction to any selected sites.
The indicator extends the input by zero off the frequency region. -/
def OrdinaryIsometry (D : PlanarLayerDecomp X) : Prop :=
  ∀ G, Region G → ∃ T : Lp ℂ 2 (volume.restrict G) →ₗᵢ[ℂ] ScalarSamples D.Layer,
    ∀ (g : Lp ℂ 2 (volume.restrict G)) (i : D.Layer),
      T g i = 𝓕⁻ (G.indicator (fun ξ => g ξ)) (D.transverse i) /
        (↑(√(area2 (D.basis i) / 2)) : ℂ)

private def restrictLin (G : Set E2) : ScalarSpace →ₗ[ℂ] Lp ℂ 2 (volume.restrict G) where
  toFun f := ((Lp.memLp f).restrict G).toLp _
  map_add' f g := by
    refine (MemLp.toLp_congr _ (((Lp.memLp f).restrict G).add ((Lp.memLp g).restrict G))
      (ae_restrict_of_ae (Lp.coeFn_add f g))).trans ?_
    exact MemLp.toLp_add _ _
  map_smul' c f := by
    refine (MemLp.toLp_congr _ (((Lp.memLp f).restrict G).const_smul c)
      (ae_restrict_of_ae (Lp.coeFn_smul c f))).trans ?_
    exact MemLp.toLp_const_smul _ _

private theorem restrict_bound (G : Set E2) (f : ScalarSpace) : ‖restrictLin G f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).restrict G).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- Restrict the input first, retaining every site of the full isometry. -/
theorem OrdinaryIsometry.ordinary (h : OrdinaryIsometry D) :
    ∃ A : Set E2 → ScalarSpace →L[ℂ] ScalarSamples D.Layer,
      Formula D A ∧ ∀ G, Region G → ∀ f, ‖A G f‖ ≤ ‖f‖ := by
  choose T hT using h
  let R (G : Set E2) := (restrictLin G).mkContinuous 1 (fun f => by simpa using restrict_bound G f)
  let A (G : Set E2) : ScalarSpace →L[ℂ] ScalarSamples D.Layer :=
    if hG : Region G then (T G hG).toContinuousLinearMap ∘L R G else 0
  refine ⟨A, ?_, ?_⟩
  · intro G hG f i
    dsimp only [A]
    rw [dite_eq_left hG]
    change T G hG (restrictLin G f) i = _
    rw [hT G hG]
    congr 1
    apply Real.fourierInv_congr_ae
    exact (ae_eq_restrict_iff_indicator_ae_eq hG.1.measurableSet).mp
      ((Lp.memLp f).restrict G).coeFn_toLp
  · intro G hG f
    dsimp only [A]
    rw [dite_eq_left hG]
    change ‖T G hG (restrictLin G f)‖ ≤ _
    rw [(T G hG).norm_map]
    exact restrict_bound G f

theorem OrdinaryIsometry.weightedBound (h : OrdinaryIsometry D) : WeightedBound D :=
  (weightedBound_iff D).mpr h.ordinary

theorem OrdinaryIsometry.fullSample (h : OrdinaryIsometry D) : Nonempty (FullSample D) := by
  obtain ⟨A, hA, hC⟩ := h.ordinary
  exact ⟨hA.toFullSample hC⟩

end SmoothSampling

/-- The literal full weighted L² isometry of Z II.2 implies `ZFullSample`. -/
theorem ZFullSample.of_isometry
    (hZ : ∀ {X : Config}, Exact X → ∀ D : PlanarLayerDecomp X, Areas D 2 →
      SmoothSampling.OrdinaryIsometry D) : ZFullSample := by
  intro X hX D hD
  exact (hZ hX D hD).fullSample

/-- A bound on ordinary finite Fourier sums suffices on its own. -/
theorem ZFullSample.of_weightedBound
    (hZ : ∀ {X : Config}, Exact X → ∀ D : PlanarLayerDecomp X, Areas D 2 →
      SmoothSampling.WeightedBound D) : ZFullSample := by
  intro X hX D hD
  exact ⟨(hZ hX D hD).toFullSample⟩

/-- Z II.2, in finite adjoint form, supplies the full sampling package.
Neither the local counts nor the multiplier clause is used here. -/
theorem ZFullSample.of_scalarData (hZ : ShortPair.ZScalarData) : ZFullSample :=
  ZFullSample.of_weightedBound fun hX D hD => (hZ hX D hD).2.1

end MarkTests
end Layers
