-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic
public import MarkedGaps.Window

@[expose] public section
noncomputable section

namespace MarkedGaps.WindowLimit

open Filter FourierTransform MeasureTheory Window
open scoped Classical InnerProductSpace Topology

theorem norm_wave (p ξ : Plane) : ‖wave p ξ‖ = 1 := by
  simp only [wave, Real.fourierChar_apply, Complex.norm_exp_ofReal_mul_I]

theorem continuous_wave (p : Plane) : Continuous (wave p) := by
  unfold wave
  exact continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop))

theorem continuous_poly (X : Marked) (w c : X.Site → ℂ) (I : Finset X.Site) :
    Continuous (poly X w c I) := by
  unfold poly
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_wave _)

/-- Unconditional summability in the complex plane implies absolute summability. -/
theorem summable_norm_coeff {ι : Type*} {c : ι → ℂ} (hc : Summable c) :
    Summable (fun i => ‖c i‖) :=
  summable_norm_iff.mpr hc

theorem summable_norm_sq_coeff {ι : Type*} {c : ι → ℂ} (hc : Summable c) :
    Summable (fun i => ‖c i‖ ^ 2) := by
  have h := summable_norm_coeff hc
  refine (h.mul_left (∑' j, ‖c j‖)).of_norm_bounded fun i => ?_
  change ‖‖c i‖ ^ 2‖ ≤ (∑' j, ‖c j‖) * ‖c i‖
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa only [Finset.sum_singleton] using
    h.sum_le_tsum {i} (fun _ _ => norm_nonneg _)

/-- The absolute coefficient mass omitted by a finite truncation. -/
def normTail {ι : Type*} (c : ι → ℂ) (I : Finset ι) : ℝ :=
  (∑' i, ‖c i‖) - ∑ i ∈ I, ‖c i‖

theorem normTail_nonneg {ι : Type*} {c : ι → ℂ} (hc : Summable c)
    (I : Finset ι) : 0 ≤ normTail c I :=
  sub_nonneg.mpr ((summable_norm_coeff hc).sum_le_tsum I (fun _ _ => norm_nonneg _))

theorem tendsto_normTail {ι : Type*} {c : ι → ℂ} (hc : Summable c) :
    Tendsto (normTail c) atTop (𝓝 0) := by
  have h : Tendsto (fun I : Finset ι => ∑ i ∈ I, ‖c i‖)
      atTop (𝓝 (∑' i, ‖c i‖)) := (summable_norm_coeff hc).hasSum
  unfold normTail
  simpa only [sub_self] using
    (tendsto_const_nhds (x := ∑' i, ‖c i‖)).sub h

private theorem uniform_of_bound {ι α G : Type*} [NormedAddCommGroup G]
    {l : Filter ι} {f : ι → α → G} {g : α → G} {b : ι → ℝ}
    (hb : Tendsto b l (𝓝 0)) (h : ∀ i x, ‖g x - f i x‖ ≤ b i) :
    TendstoUniformly f g l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have he : ∀ᶠ i in l, b i < ε :=
    hb.eventually_lt tendsto_const_nhds hε
  filter_upwards [he] with i hi
  intro x
  have hx : dist (g x) (f i x) < ε := by
    rw [dist_eq_norm]
    exact (h i x).trans_lt hi
  simpa only [dist_comm] using hx

variable (X : Marked) {w c : X.Site → ℂ}

theorem norm_term (hw : ∀ i, ‖w i‖ = 1) (c : X.Site → ℂ)
    (i : X.Site) (ξ : Plane) :
    ‖c i * w i * wave (X.pos i) ξ‖ = ‖c i‖ := by
  simp only [norm_mul, hw, norm_wave, mul_one]

theorem summable_terms (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c) (ξ : Plane) :
    Summable (fun i => c i * w i * wave (X.pos i) ξ) := by
  refine (summable_norm_coeff hc).of_norm_bounded fun i => ?_
  exact (norm_term X hw c i ξ).le

theorem summable_norm_terms (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c) (ξ : Plane) :
    Summable (fun i => ‖c i * w i * wave (X.pos i) ξ‖) :=
  summable_norm_coeff (summable_terms X hw hc ξ)

theorem hasSum_amp (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c) (ξ : Plane) :
    HasSum (fun i => c i * w i * wave (X.pos i) ξ) (amp X w c ξ) :=
  (summable_terms X hw hc ξ).hasSum

theorem tendsto_poly (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c) (ξ : Plane) :
    Tendsto (fun I : Finset X.Site => poly X w c I ξ)
      atTop (𝓝 (amp X w c ξ)) :=
  hasSum_amp X hw hc ξ

theorem norm_poly_le_sum (hw : ∀ i, ‖w i‖ = 1) (c : X.Site → ℂ)
    (I : Finset X.Site) (ξ : Plane) :
    ‖poly X w c I ξ‖ ≤ ∑ i ∈ I, ‖c i‖ := by
  unfold poly
  calc
    _ ≤ ∑ i ∈ I, ‖c i * w i * wave (X.pos i) ξ‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun i _ => norm_term X hw c i ξ

theorem norm_poly_le (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c)
    (I : Finset X.Site) (ξ : Plane) :
    ‖poly X w c I ξ‖ ≤ ∑' i, ‖c i‖ :=
  (norm_poly_le_sum X hw c I ξ).trans
    ((summable_norm_coeff hc).sum_le_tsum I (fun _ _ => norm_nonneg _))

theorem norm_amp_le (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c) (ξ : Plane) :
    ‖amp X w c ξ‖ ≤ ∑' i, ‖c i‖ :=
  le_of_tendsto (tendsto_poly X hw hc ξ).norm
    (Eventually.of_forall fun I => norm_poly_le X hw hc I ξ)

/-- The truncation error is bounded independently of the frequency. -/
theorem norm_amp_sub_poly_le (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c)
    (I : Finset X.Site) (ξ : Plane) :
    ‖amp X w c ξ - poly X w c I ξ‖ ≤ normTail c I := by
  have hn : Tendsto (fun J : Finset X.Site => ∑ i ∈ J, ‖c i‖)
      atTop (𝓝 (∑' i, ‖c i‖)) := (summable_norm_coeff hc).hasSum
  unfold normTail
  refine le_of_tendsto_of_tendsto
    ((tendsto_poly X hw hc ξ).sub
      (tendsto_const_nhds (x := poly X w c I ξ))).norm
    (hn.sub (tendsto_const_nhds (x := ∑ i ∈ I, ‖c i‖))) ?_
  filter_upwards [eventually_ge_atTop I] with J hIJ
  have hd : Disjoint (J \ I) I := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hi'
    exact (Finset.mem_sdiff.mp hi).2 hi'
  have hu : (J \ I) ∪ I = J := by
    ext i
    by_cases hi : i ∈ I
    · simp [hi, hIJ hi]
    · simp [hi]
  have hs {A : Type} [AddCommGroup A] (f : X.Site → A) :
      (∑ i ∈ J, f i) - ∑ i ∈ I, f i = ∑ i ∈ J \ I, f i := by
    rw [sub_eq_iff_eq_add, ← Finset.sum_union hd, hu]
  change ‖poly X w c J ξ - poly X w c I ξ‖ ≤
    (∑ i ∈ J, ‖c i‖) - ∑ i ∈ I, ‖c i‖
  unfold poly
  rw [hs, hs]
  exact norm_poly_le_sum X hw c (J \ I) ξ

/-- Uniform convergence on the entire frequency plane along the directed
family of finite subsets of the occurrence type. -/
theorem tendstoUniformly_poly (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c) :
    TendstoUniformly (poly X w c) (amp X w c) atTop :=
  uniform_of_bound (tendsto_normTail hc) (norm_amp_sub_poly_le X hw hc)

theorem continuous_amp (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c) :
    Continuous (amp X w c) :=
  (tendstoUniformly_poly X hw hc).continuous
    (Eventually.of_forall fun I => continuous_poly X w c I).frequently

theorem continuous_norm_sq_poly (w c : X.Site → ℂ) (I : Finset X.Site) :
    Continuous (fun ξ => ‖poly X w c I ξ‖ ^ 2) :=
  (continuous_poly X w c I).norm.pow 2

theorem continuous_norm_sq_amp (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c) :
    Continuous (fun ξ => ‖amp X w c ξ‖ ^ 2) :=
  (continuous_amp X hw hc).norm.pow 2

theorem norm_sq_poly_le (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c)
    (I : Finset X.Site) (ξ : Plane) :
    ‖poly X w c I ξ‖ ^ 2 ≤ (∑' i, ‖c i‖) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_poly_le X hw hc I ξ) 2

theorem norm_sq_amp_le (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c) (ξ : Plane) :
    ‖amp X w c ξ‖ ^ 2 ≤ (∑' i, ‖c i‖) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_amp_le X hw hc ξ) 2

private theorem norm_sq_sub_bound {z u : ℂ} {M d : ℝ}
    (hz : ‖z‖ ≤ M) (hu : ‖u‖ ≤ M) (hd : ‖z - u‖ ≤ d) :
    ‖‖z‖ ^ 2 - ‖u‖ ^ 2‖ ≤ 2 * M * d := by
  have hsum : ‖‖z‖ + ‖u‖‖ ≤ 2 * M := by
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), two_mul]
    exact add_le_add hz hu
  have hdiff : ‖‖z‖ - ‖u‖‖ ≤ d := by
    rw [Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le z u).trans hd
  rw [show ‖z‖ ^ 2 - ‖u‖ ^ 2 = (‖z‖ + ‖u‖) * (‖z‖ - ‖u‖) by ring,
    norm_mul]
  exact mul_le_mul hsum hdiff (norm_nonneg _) ((norm_nonneg _).trans hsum)

/-- A uniform error estimate for the squared moduli. -/
theorem norm_sq_amp_sub_poly_le (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c)
    (I : Finset X.Site) (ξ : Plane) :
    ‖‖amp X w c ξ‖ ^ 2 - ‖poly X w c I ξ‖ ^ 2‖ ≤
      2 * (∑' i, ‖c i‖) * normTail c I :=
  norm_sq_sub_bound (norm_amp_le X hw hc ξ) (norm_poly_le X hw hc I ξ)
    (norm_amp_sub_poly_le X hw hc I ξ)

private theorem tendsto_sq_error {ι : Type*} {a : ι → ℂ} (ha : Summable a) :
    Tendsto (fun I : Finset ι => 2 * (∑' i, ‖a i‖) * normTail a I)
      atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_const_nhds (x := 2 * (∑' i, ‖a i‖))).mul (tendsto_normTail ha)

theorem tendstoUniformly_norm_sq_poly (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c) :
    TendstoUniformly (fun I ξ => ‖poly X w c I ξ‖ ^ 2)
      (fun ξ => ‖amp X w c ξ‖ ^ 2) atTop :=
  uniform_of_bound (tendsto_sq_error hc) (norm_sq_amp_sub_poly_le X hw hc)

section FiniteMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem integrable_sq_comp_of_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    {φ : Ω → Plane} (hφ : Measurable φ) {f : Plane → ℂ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ ξ, ‖f ξ‖ ≤ C) :
    Integrable (fun x => ‖f (φ x)‖ ^ 2) μ := by
  refine (integrable_const (μ := μ) (C ^ 2)).mono'
    ((hf.norm.pow 2).measurable.comp hφ).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  change ‖‖f (φ x)‖ ^ 2‖ ≤ C ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC (φ x)) 2

theorem integrable_norm_sq_poly_comp (hw : ∀ i, ‖w i‖ = 1)
    (c : X.Site → ℂ) (I : Finset X.Site)
    (μ : Measure Ω) [IsFiniteMeasure μ] {φ : Ω → Plane} (hφ : Measurable φ) :
    Integrable (fun x => ‖poly X w c I (φ x)‖ ^ 2) μ :=
  integrable_sq_comp_of_bound μ hφ (continuous_poly X w c I)
    (norm_poly_le_sum X hw c I)

theorem integrable_norm_sq_amp_comp (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c)
    (μ : Measure Ω) [IsFiniteMeasure μ] {φ : Ω → Plane} (hφ : Measurable φ) :
    Integrable (fun x => ‖amp X w c (φ x)‖ ^ 2) μ :=
  integrable_sq_comp_of_bound μ hφ (continuous_amp X hw hc)
    (norm_amp_le X hw hc)

/-- Precomposition with a measurable frequency map preserves the uniform
error bound. Integration contributes at most the total mass. -/
theorem norm_integral_amp_sub_poly_le (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c)
    (μ : Measure Ω) [IsFiniteMeasure μ] {φ : Ω → Plane} (hφ : Measurable φ)
    (I : Finset X.Site) :
    ‖(∫ x, ‖amp X w c (φ x)‖ ^ 2 ∂μ) -
      (∫ x, ‖poly X w c I (φ x)‖ ^ 2 ∂μ)‖ ≤
      μ.real Set.univ * (2 * (∑' i, ‖c i‖) * normTail c I) := by
  have ha := integrable_norm_sq_amp_comp X hw hc μ hφ
  have hp := integrable_norm_sq_poly_comp X hw c I μ hφ
  rw [← integral_sub ha hp]
  calc
    _ ≤ ∫ x, ‖‖amp X w c (φ x)‖ ^ 2 - ‖poly X w c I (φ x)‖ ^ 2‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Ω, 2 * (∑' i, ‖c i‖) * normTail c I ∂μ :=
      integral_mono (ha.sub hp).norm (integrable_const _)
        (fun x => norm_sq_amp_sub_poly_le X hw hc I (φ x))
    _ = _ := by rw [integral_const, smul_eq_mul]

/-- Convergence of the integrals along the full net of finite truncations.
The measure space is arbitrary and the measure is finite. -/
theorem tendsto_integral_norm_sq_poly_comp (hw : ∀ i, ‖w i‖ = 1)
    (hc : Summable c) (μ : Measure Ω) [IsFiniteMeasure μ]
    {φ : Ω → Plane} (hφ : Measurable φ) :
    Tendsto (fun I : Finset X.Site => ∫ x, ‖poly X w c I (φ x)‖ ^ 2 ∂μ)
      atTop (𝓝 (∫ x, ‖amp X w c (φ x)‖ ^ 2 ∂μ)) := by
  have hlim : Tendsto
      (fun I : Finset X.Site =>
        μ.real Set.univ * (2 * (∑' i, ‖c i‖) * normTail c I))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := μ.real Set.univ)).mul (tendsto_sq_error hc)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have he : ∀ᶠ I in (atTop : Filter (Finset X.Site)),
      μ.real Set.univ * (2 * (∑' i, ‖c i‖) * normTail c I) < ε :=
    hlim.eventually_lt tendsto_const_nhds hε
  filter_upwards [he] with I hI
  rw [dist_comm, dist_eq_norm]
  exact (norm_integral_amp_sub_poly_le X hw hc μ hφ I).trans_lt hI

end FiniteMeasure

theorem integrableOn_norm_sq_poly (w c : X.Site → ℂ) (I : Finset X.Site)
    {E : Set Plane} (hE : Bornology.IsBounded E) :
    IntegrableOn (fun ξ => ‖poly X w c I ξ‖ ^ 2) E :=
  ((continuous_norm_sq_poly X w c I).continuousOn.integrableOn_compact
    hE.isCompact_closure).mono_set subset_closure

theorem integrableOn_norm_sq_amp (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c)
    {E : Set Plane} (hE : Bornology.IsBounded E) :
    IntegrableOn (fun ξ => ‖amp X w c ξ‖ ^ 2) E :=
  ((continuous_norm_sq_amp X hw hc).continuousOn.integrableOn_compact
    hE.isCompact_closure).mono_set subset_closure

/-- The single integral limit holds for every bounded frequency set,
in particular for every bounded open window. -/
theorem tendsto_integral_norm_sq_poly (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c)
    {E : Set Plane} (hE : Bornology.IsBounded E) :
    Tendsto (fun I : Finset X.Site => ∫ ξ in E, ‖poly X w c I ξ‖ ^ 2)
      atTop (𝓝 (∫ ξ in E, ‖amp X w c ξ‖ ^ 2)) := by
  let : IsFiniteMeasure (volume.restrict E) :=
    isFiniteMeasure_restrict.mpr hE.measure_lt_top.ne
  exact tendsto_integral_norm_sq_poly_comp X hw hc
    (volume.restrict E) (φ := id) measurable_id

/-- Fubini transfers the product-measure limit along subtraction to
the iterated integral for any two finite planar measures. -/
theorem tendsto_integral_integral_norm_sq_poly_measure
    (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c)
    (μ ν : Measure Plane) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Tendsto
      (fun I : Finset X.Site =>
        ∫ x, ∫ y, ‖poly X w c I (x - y)‖ ^ 2 ∂ν ∂μ)
      atTop (𝓝 (∫ x, ∫ y, ‖amp X w c (x - y)‖ ^ 2 ∂ν ∂μ)) := by
  let d : Plane × Plane → Plane := fun p => p.1 - p.2
  have hd : Measurable d := measurable_fst.sub measurable_snd
  have ht := tendsto_integral_norm_sq_poly_comp X hw hc (μ.prod ν) hd
  have ha := integrable_norm_sq_amp_comp X hw hc (μ.prod ν) hd
  rw [integral_prod (fun p => ‖amp X w c (d p)‖ ^ 2) ha] at ht
  refine ht.congr' (Eventually.of_forall fun I => ?_)
  exact integral_prod (fun p => ‖poly X w c I (d p)‖ ^ 2)
    (integrable_norm_sq_poly_comp X hw c I (μ.prod ν) hd)

/-- The double integral limit for bounded frequency sets, including
empty windows and windows of zero volume. -/
theorem tendsto_integral_integral_norm_sq_poly
    (hw : ∀ i, ‖w i‖ = 1) (hc : Summable c)
    {E F : Set Plane} (hE : Bornology.IsBounded E) (hF : Bornology.IsBounded F) :
    Tendsto
      (fun I : Finset X.Site =>
        ∫ x in E, ∫ y in F, ‖poly X w c I (x - y)‖ ^ 2)
      atTop (𝓝 (∫ x in E, ∫ y in F, ‖amp X w c (x - y)‖ ^ 2)) := by
  let : IsFiniteMeasure (volume.restrict E) :=
    isFiniteMeasure_restrict.mpr hE.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict F) :=
    isFiniteMeasure_restrict.mpr hF.measure_lt_top.ne
  exact tendsto_integral_integral_norm_sq_poly_measure X hw hc
    (volume.restrict E) (volume.restrict F)

end MarkedGaps.WindowLimit
