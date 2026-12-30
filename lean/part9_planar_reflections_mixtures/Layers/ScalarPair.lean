-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.Assembly
public import Mathlib.Analysis.Fourier.Convolution

@[expose] public section
noncomputable section

namespace Layers
namespace MarkTests

open Real Filter MeasureTheory FourierTransform Metric
open scoped InnerProductSpace Topology Classical ComplexConjugate ENNReal Convolution

variable {P : Type} {pos : P → E2} {u : ℝ}

/-- Rotation invariance allows us to move the second center off the axis. -/
theorem lens_eq_inter (s t : ℝ) (ξ : E2) :
    lens s t ξ = volume.real (disk s ∩ ball ξ t) :=
  LossTests.overlap_center s t ξ

private theorem lens_eq_integral (s t : ℝ) (ξ : E2) :
    lens s t ξ = ∫ c in disk s, (ball ξ t).indicator (1 : E2 → ℝ) c := by
  rw [lens_eq_inter, integral_indicator_one measurableSet_ball, Measure.real_def,
    Measure.real_def, Measure.restrict_apply measurableSet_ball, Set.inter_comm]

/-- Moving an open disk changes its indicator continuously away from its
boundary circle, which is null for the area measure in the first disk. -/
theorem continuous_lens (s t : ℝ) : Continuous (lens s t) := by
  rw [show lens s t = _ from funext (lens_eq_integral s t)]
  refine continuous_iff_continuousAt.mpr fun ξ => ?_
  refine continuousAt_of_dominated
    (F := fun x : E2 => (ball x t).indicator (1 : E2 → ℝ))
    (bound := fun _ => 1) (Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => Eventually.of_forall fun c => ?_) ?_ ?_
  · exact (stronglyMeasurable_const.indicator measurableSet_ball).aestronglyMeasurable
  · by_cases hc : c ∈ ball x t <;> simp [hc]
  · exact integrableOn_const measure_ball_lt_top.ne
  · have hnull : ∀ᵐ c : E2 ∂volume, c ∉ sphere ξ t := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using Measure.addHaar_sphere volume ξ t
    filter_upwards [ae_restrict_of_ae hnull] with c hc
    have hd : ContinuousAt (fun x : E2 => dist c x) ξ :=
      continuousAt_const.dist continuousAt_id
    rcases lt_or_gt_of_ne (show dist c ξ ≠ t from hc) with h | h
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [hd.eventually (gt_mem_nhds h)] with x hx
      exact (Set.indicator_of_mem (mem_ball.mpr hx) (1 : E2 → ℝ)).symm
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hd.eventually (lt_mem_nhds h)] with x hx
      exact (Set.indicator_of_notMem (mt mem_ball.mp (not_lt_of_ge hx.le)) _).symm

theorem hasCompactSupport_lens (s t : ℝ) : HasCompactSupport (lens s t) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) (s + t)) fun ξ hξ => ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hξ
  exact lens_zero hξ.le

theorem integrable_lens (μ : Measure E2) [IsLocallyFiniteMeasure μ] (s t : ℝ) :
    Integrable (lens s t) μ :=
  (continuous_lens s t).integrable_of_hasCompactSupport (hasCompactSupport_lens s t)

/-- The open frequency disk as a complex multiplier. -/
def diskIndicator (r : ℝ) : E2 → ℂ := (disk r).indicator 1

theorem diskIndicator_integrable (r : ℝ) : Integrable (diskIndicator r) := by
  exact (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)

/-- The overlap is the convolution used in Y II (5) and III (2).
The disk indicators are real and invariant under reflection. -/
theorem lens_eq_convolution (s t : ℝ) :
    (fun ξ => (lens s t ξ : ℂ)) =
      diskIndicator s ⋆[ContinuousLinearMap.mul ℂ ℂ] diskIndicator t := by
  funext ξ
  rw [lens_eq_inter, ← integral_indicator_one (measurableSet_ball.inter measurableSet_ball),
    ← integral_complex_ofReal, convolution_mul]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  have hmem : ξ - c ∈ disk t ↔ c ∈ ball ξ t := by
    rw [mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm, mem_ball]
  by_cases h : c ∈ disk s <;> by_cases k : c ∈ ball ξ t <;>
    simp [diskIndicator, hmem, h, k]

private def planeWave (p ξ : E2) : ℂ :=
  Complex.exp ((-2 * π * ⟪p, ξ⟫_ℝ : ℝ) * Complex.I)

private theorem planeWave_sub (p q ξ : E2) :
    planeWave (p - q) ξ = planeWave p ξ * conj (planeWave q ξ) := by
  unfold planeWave
  rw [inner_sub_left, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem fourier_planeWave (f : E2 → ℂ) (p : E2) :
    𝓕 f p = ∫ ξ, planeWave p ξ * f ξ := by
  rw [Real.fourier_eq']
  simp only [smul_eq_mul, planeWave, real_inner_comm _ p]

theorem fourier_diskIndicator_neg (r : ℝ) (p : E2) :
    𝓕 (diskIndicator r) (-p) = 𝓕 (diskIndicator r) p := by
  rw [fourier_planeWave, fourier_planeWave,
    ← integral_neg_eq_self (fun ξ => planeWave p ξ * diskIndicator r ξ) volume]
  simp only [planeWave, inner_neg_left, inner_neg_right]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp [diskIndicator, disk, Set.indicator, mem_ball]

/-- The disk Fourier identity of Y II–III, stated without sampling data. -/
def YDiskFourier : Prop :=
  ∀ (s t : ℝ) (p : E2), 𝓕 (fun ξ => (lens s t ξ : ℂ)) p =
    𝓕 (diskIndicator s) p * 𝓕 (diskIndicator t) (-p)

theorem yDiskFourier : YDiskFourier := by
  intro s t p
  rw [lens_eq_convolution, fourier_diskIndicator_neg]
  exact Real.fourier_mul_convolution_eq (diskIndicator_integrable s) (diskIndicator_integrable t) p

/-- Ordinary scalar disk kernel formula in Y II, with the normalization of §8.1.
The frequency sign is that of the inverse transform at pos i - pos j. -/
def ScalarDiskKernel (S : ScalarSampling pos u ScalarSpace) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ i j : P,
    ⟪(S.A (disk r)).adjoint (lp.single 2 i (1 : ℂ)),
      (S.A (disk r)).adjoint (lp.single 2 j (1 : ℂ))⟫_ℂ =
      𝓕 (diskIndicator r) (pos j - pos i) / (u : ℂ)

/-! ## Fourier expansion of a finite section -/

private def amplitude (pos : P → E2) (w : Finset P) (m : P → ℂ) (ξ : E2) : ℂ :=
  ∑ j ∈ w, m j * planeWave (pos j) ξ

private theorem continuous_planeWave (p : E2) : Continuous (planeWave p) := by
  unfold planeWave
  fun_prop

private theorem continuous_amplitude (pos : P → E2) (w : Finset P) (m : P → ℂ) :
    Continuous (amplitude pos w m) := by
  unfold amplitude
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_planeWave _))

private theorem amplitude_sq (pos : P → E2) (w : Finset P) (m : P → ℂ)
    (f : E2 → ℝ) (ξ : E2) :
    ((‖amplitude pos w m ξ‖ ^ 2 * f ξ : ℝ) : ℂ) =
      ∑ i : w, ∑ j : w, planeWave (pos j.val - pos i.val) ξ * (f ξ : ℂ) *
        (m j.val * conj (m i.val)) := by
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  have ha : amplitude pos w m ξ = ∑ j : w, m j.val * planeWave (pos j.val) ξ :=
    (Finset.sum_attach w (fun j => m j * planeWave (pos j) ξ)).symm
  rw [ha, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, planeWave_sub]
  ring

private theorem integral_amplitude_sq (pos : P → E2) (w : Finset P) (m : P → ℂ)
    (f : E2 → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    ((∫ ξ, ‖amplitude pos w m ξ‖ ^ 2 * f ξ : ℝ) : ℂ) =
      ∑ i : w, ∑ j : w, 𝓕 (fun ξ => (f ξ : ℂ)) (pos j.val - pos i.val) *
        (m j.val * conj (m i.val)) := by
  let K (i j : w) (ξ : E2) :=
    planeWave (pos j.val - pos i.val) ξ * (f ξ : ℂ) * (m j.val * conj (m i.val))
  have hi (i j : w) : Integrable (K i j) := by
    have hcont : Continuous (K i j) :=
      ((continuous_planeWave _).mul (Complex.continuous_ofReal.comp hf)).mul continuous_const
    refine hcont.integrable_of_hasCompactSupport ?_
    exact (hc.comp_left Complex.ofReal_zero).mul_left.mul_right
  rw [← integral_complex_ofReal]
  simp_rw [amplitude_sq]
  change (∫ ξ, ∑ i : w, ∑ j : w, K i j ξ) = _
  rw [integral_finsetSum _ (f := fun i ξ => ∑ j : w, K i j ξ)
    (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold K
  rw [integral_mul_const, fourier_planeWave]

/-- Exact expansion at any continuous compactly supported test. The sum
indexes occurrences, with no separation or size hypothesis on their marks. -/
theorem sectionMeasure_fourier (pos : P → E2) {u : ℝ} (hu : 0 < u)
    (w : Finset P) (m : P → ℂ) (f : E2 → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    ((∫ ξ, f ξ ∂sectionMeasure pos u w m : ℝ) : ℂ) =
      (∑ i : w, ∑ j : w, 𝓕 (fun ξ => (f ξ : ℂ)) (pos j.val - pos i.val) *
        (m j.val * conj (m i.val))) / ((u * w.card : ℝ) : ℂ) := by
  let D := fun ξ => ‖amplitude pos w m ξ‖ ^ 2 / (u * w.card)
  have hD : Measurable (fun ξ => ENNReal.ofReal (D ξ)) :=
    (((continuous_amplitude pos w m).norm.pow 2).div_const _).measurable.ennreal_ofReal
  change ((∫ ξ, f ξ ∂volume.withDensity (fun ξ => ENNReal.ofReal (D ξ)) : ℝ) : ℂ) = _
  rw [integral_withDensity_eq_integral_toReal_smul hD
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_amplitude_sq pos w m f hf hc, ← Complex.ofReal_div, ← integral_div]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (show 0 ≤ D ξ by unfold D; positivity), smul_eq_mul]
  exact div_mul_eq_mul_div _ _ _

/-! ## Recovering the kernel from the finite adjoint formula -/

open Sampling

section Windows

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : ScalarSampling pos u H}

/-- On one window only the entries within the compression are needed. -/
def WindowDiskKernel (S : ScalarSampling pos u H) (w : Finset P) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ i j : w,
    kernel S w r i j = 𝓕 (diskIndicator r) (pos j.val - pos i.val) / (u : ℂ)

private theorem disk_norm (D : Sections S) (n : ℕ) (m : P → ℂ)
    {r : ℝ} (hr : r ≤ 1 / 2) :
    (‖(S.A (disk r)).adjoint (scalarWindow (D.w n) m)‖ : ℂ) ^ 2 =
      (∫ ξ in disk r, (‖amplitude pos (D.w n) m ξ‖ : ℂ) ^ 2) / (u : ℂ) := by
  have hu := S.positive
  have hn : 0 < ((D.w n).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (D.nonempty n)
  let F (ξ : E2) := ‖amplitude pos (D.w n) m ξ‖ ^ 2 / (u * (D.w n).card)
  have hf : Continuous F :=
    ((continuous_amplitude pos (D.w n) m).norm.pow 2).div_const _
  have h := congrArg ENNReal.toReal (D.adjoint _ (ball_region 0 hr) n m)
  change ((volume.withDensity fun ξ => ENNReal.ofReal (F ξ)) (disk r)).toReal =
    (ENNReal.ofReal (‖(S.A (disk r)).adjoint (scalarWindow (D.w n) m)‖ ^ 2 /
      ((D.w n).card : ℝ))).toReal at h
  rw [withDensity_apply _ measurableSet_ball,
    ← integral_eq_lintegral_of_nonneg_ae
      (show 0 ≤ᵐ[volume.restrict (disk r)] F from
        Eventually.of_forall fun ξ => show 0 ≤ F ξ by unfold F; positivity)
      hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by positivity)] at h
  unfold F at h
  rw [integral_div, div_mul_eq_div_div] at h
  have he := (div_left_inj₀ hn.ne').mp h
  rw [← Complex.ofReal_pow, ← he, Complex.ofReal_div, ← integral_complex_ofReal]
  simp only [Complex.ofReal_pow]

omit [CompleteSpace H] in
private theorem polarize_disk {r : ℝ} (x y : H) (f g : E2 → ℂ)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ c : ℂ, (‖x + c • y‖ : ℂ) ^ 2 =
      (∫ ξ in disk r, (‖f ξ + c • g ξ‖ : ℂ) ^ 2) / (u : ℂ)) :
    ⟪x, y⟫_ℂ = (∫ ξ in disk r, ⟪f ξ, g ξ⟫_ℂ) / (u : ℂ) := by
  let F (c : ℂ) (ξ : E2) := (‖f ξ + c • g ξ‖ : ℂ) ^ 2
  have hi (c : ℂ) : Integrable (F c) (volume.restrict (disk r)) := by
    have hc : Continuous (F c) := by unfold F; fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) r)).mono_set
      ball_subset_closedBall
  let I := (RCLike.I : ℂ)
  have hp (ξ : E2) : ⟪f ξ, g ξ⟫_ℂ =
      (F 1 ξ - F (-1) ξ + (F (-I) ξ - F I ξ) * I) / 4 := by
    simp only [F, neg_smul, one_smul, ← sub_eq_add_neg]
    exact inner_eq_sum_norm_sq_div_four _ _
  simp_rw [hp]
  rw [integral_div, integral_add (f := fun ξ => F 1 ξ - F (-1) ξ)
    (g := fun ξ => (F (-I) ξ - F I ξ) * I)
    ((hi 1).sub (hi (-1))) (((hi (-I)).sub (hi I)).mul_const I), integral_sub (hi 1) (hi (-1)),
    integral_mul_const, integral_sub (hi (-I)) (hi I)]
  calc
    _ = ((‖x + (1 : ℂ) • y‖ : ℂ) ^ 2 - (‖x + (-1 : ℂ) • y‖ : ℂ) ^ 2 +
        ((‖x + (-I) • y‖ : ℂ) ^ 2 - (‖x + I • y‖ : ℂ) ^ 2) * I) / 4 := by
      simp only [neg_smul, one_smul, ← sub_eq_add_neg]
      exact inner_eq_sum_norm_sq_div_four _ _
    _ = _ := by
      rw [h, h, h, h]
      unfold F
      ring

private theorem fourier_diskIndicator_eq (r : ℝ) (p q : E2) :
    𝓕 (diskIndicator r) (q - p) =
      ∫ ξ in disk r, ⟪planeWave p ξ, planeWave q ξ⟫_ℂ := by
  rw [fourier_planeWave, ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  by_cases h : ξ ∈ disk r <;> simp [diskIndicator, h, RCLike.inner_apply, planeWave_sub]

/-- Polarizing the adjoint identity on two coordinate vectors proves the
kernel formula on each of the supplied windows. The indices may coincide. -/
theorem Sections.windowDiskKernel (D : Sections S) (n : ℕ) : WindowDiskKernel S (D.w n) := by
  intro r _ hr i j
  let e (k : D.w n) : P → ℂ := fun p => if p = k.val then 1 else 0
  have hw (k : D.w n) : scalarWindow (D.w n) (e k) = lp.single 2 k.val (1 : ℂ) := by
    rw [scalarWindow, Finset.sum_eq_single_of_mem k.val k.property]
    · simp [e]
    · intro p _ hne
      simp [e, hne]
  have ha (k : D.w n) (ξ : E2) :
      amplitude pos (D.w n) (e k) ξ = planeWave (pos k.val) ξ := by
    rw [amplitude, Finset.sum_eq_single_of_mem k.val k.property]
    · simp [e]
    · intro p _ hne
      simp [e, hne]
  rw [fourier_diskIndicator_eq, kernel, compression, Matrix.gram_apply]
  refine polarize_disk _ _ _ _ (continuous_planeWave _) (continuous_planeWave _) ?_
  intro c
  have hw' : scalarWindow (D.w n) (e i + c • e j) =
      lp.single 2 i.val (1 : ℂ) + c • lp.single 2 j.val (1 : ℂ) := by
    rw [← hw i, ← hw j]
    simp only [scalarWindow, Pi.add_apply, Pi.smul_apply, lp.single_add, lp.single_smul,
      Finset.sum_add_distrib, Finset.smul_sum]
  have ha' (ξ : E2) : amplitude pos (D.w n) (e i + c • e j) ξ =
      planeWave (pos i.val) ξ + c • planeWave (pos j.val) ξ := by
    rw [← ha i ξ, ← ha j ξ]
    simp only [amplitude, Pi.add_apply, Pi.smul_apply, add_mul, smul_mul_assoc,
      Finset.sum_add_distrib, Finset.smul_sum]
  have h := disk_norm D n (e i + c • e j) hr
  simp only [hw', ha', map_add, map_smul] at h
  exact h

/-- The finite scalar pair is the overlap integral, before taking any
subsequence. The factor u² Z equals u times the window cardinality. -/
theorem WindowDiskKernel.scalarPair_eq_integralLens {w : Finset P}
    (hK : WindowDiskKernel S w) (hw : w.Nonempty) (m : P → ℂ)
    {s t : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    scalarPair S w s t m = integralLens (sectionMeasure pos u w m) s t := by
  have hu : 0 < u := S.positive
  have hn : 0 < (w.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hw
  unfold scalarPair integralLens
  rw [← Complex.div_ofReal_re, ← Complex.ofReal_re (∫ ξ, lens s t ξ ∂sectionMeasure pos u w m),
    sectionMeasure_fourier pos hu w m _ (continuous_lens s t) (hasCompactSupport_lens s t)]
  apply congrArg Complex.re
  simp only [Finset.sum_div, hK s hs hs', hK t ht ht', yDiskFourier s t, neg_sub]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold Z
  push_cast
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hn' : (w.card : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- The finite identity on any window of the section data follows from
the adjoint identity and nonemptiness. -/
theorem Sections.scalarPair_eq_integralLens (D : Sections S) (n : ℕ) (m : P → ℂ)
    {s t : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    scalarPair S (D.w n) s t m = integralLens (sectionMeasure pos u (D.w n) m) s t :=
  (D.windowDiskKernel n).scalarPair_eq_integralLens (D.nonempty n) m hs hs' ht ht'

/-- The pair field of ScalarLimit for every admissible sharp disk test,
on the original subsequence of vague convergence. -/
theorem Sections.tendsto_scalarPair (D : Sections S) {m : P → ℂ} {η : Measure E2}
    (hv : VagueLimit atTop (fun n => sectionMeasure pos u (D.w n) m) η)
    (s t : ℝ) (hs : 0 < s) (hs' : s ≤ 1 / 2) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    Tendsto (fun n => scalarPair S (D.w n) s t m) atTop (𝓝 (integralLens η s t)) := by
  simp_rw [D.scalarPair_eq_integralLens _ m hs hs' ht ht']
  exact hv _ (continuous_lens s t) (hasCompactSupport_lens s t)

/-- Assemble a scalar limit with the two sharp disk fields discharged. -/
def ScalarLimit.ofVague (D : Sections S) (m : P → ℂ)
    (η : Measure E2) [hη : IsLocallyFiniteMeasure η]
    (hv : VagueLimit atTop (fun n => sectionMeasure pos u (D.w n) m) η)
    (hgap : ∀ {d}, ScalarGap pos d m → η (disk (radius d)) = 0) : ScalarLimit D m where
  η := η
  localFinite := hη
  vague := hv
  gap := hgap
  integrable s t _ _ _ _ := integrable_lens η s t
  pair := D.tendsto_scalarPair hv

end Windows

/-! ## Ordinary inverse Fourier sampling on an arbitrary disk -/

/-- Ordinary sampling from Y II, restricted to a disk as in §8.1.
The input is first cut down to the disk in the common frequency space. -/
def ScalarDiskSampling (S : ScalarSampling pos u ScalarSpace) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ (f : ScalarSpace) (i : P),
    S.A (disk r) f i = 𝓕⁻ ((disk r).indicator (fun ξ => f ξ)) (pos i) / (↑(√u) : ℂ)

private theorem adjoint_single_disk {S : ScalarSampling pos u ScalarSpace}
    (hA : ScalarDiskSampling S) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) (i : P) :
    (fun ξ => (S.A (disk r)).adjoint (lp.single 2 i (1 : ℂ)) ξ) =ᵐ[volume]
      (disk r).indicator (fun ξ => planeWave (pos i) ξ / (↑(√u) : ℂ)) := by
  let φ := (disk r).indicator (fun ξ => planeWave (pos i) ξ / (↑(√u) : ℂ))
  have hφ : MemLp φ 2 volume := by
    have : IsFiniteMeasure (volume.restrict (disk r)) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_ball_lt_top⟩
    refine (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr ?_
    refine MemLp.of_bound ((continuous_planeWave _).div_const _).aestronglyMeasurable
      (1 / ‖(↑(√u) : ℂ)‖) (Eventually.of_forall fun ξ => ?_)
    rw [norm_div, planeWave, Complex.norm_exp_ofReal_mul_I]
  have h : (S.A (disk r)).adjoint (lp.single 2 i (1 : ℂ)) = hφ.toLp φ := by
    refine ext_inner_right ℂ fun f => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left, RCLike.inner_apply,
      map_one, mul_one, hA r hr hr', Real.fourierInv_eq', ← integral_div, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ.coeFn_toLp] with ξ hξ
    rw [hξ, RCLike.inner_apply]
    unfold φ
    by_cases hx : ξ ∈ disk r
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, map_div₀, Complex.conj_ofReal,
        planeWave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        real_inner_comm ξ (pos i), smul_eq_mul, neg_mul, neg_mul, Complex.ofReal_neg,
        neg_mul_neg, mul_div_assoc', mul_comm (f ξ)]
    · simp [hx]
  rw [h]
  exact hφ.coeFn_toLp

/-- The ordinary sampling formula implies the sharp disk kernel formula
before restricting either endpoint to a finite window. -/
theorem ScalarDiskKernel.of_sampling {S : ScalarSampling pos u ScalarSpace}
    (hA : ScalarDiskSampling S) : ScalarDiskKernel S := by
  intro r hr hr' i j
  rw [L2.inner_def, fourier_diskIndicator_eq, ← integral_div,
    ← integral_indicator measurableSet_ball]
  refine integral_congr_ae ?_
  filter_upwards [adjoint_single_disk hA hr hr' i, adjoint_single_disk hA hr hr' j] with ξ hi hj
  rw [hi, hj]
  by_cases hx : ξ ∈ disk r
  · simp only [Set.indicator_of_mem hx, RCLike.inner_apply, map_div₀, Complex.conj_ofReal]
    rw [div_mul_div_comm, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt S.positive.le]
  · simp [hx]

/-- On an arbitrary nonempty window the ordinary disk kernel formula
suffices. For windows supplied by Sections it follows by polarization. -/
theorem scalarPair_eq_integralLens {S : ScalarSampling pos u ScalarSpace}
    (hK : ScalarDiskKernel S) (w : Finset P) (hw : w.Nonempty) (m : P → ℂ)
    {s t : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    scalarPair S w s t m = integralLens (sectionMeasure pos u w m) s t := by
  have h : WindowDiskKernel S w := fun r hr hr' i j => hK r hr hr' i.val j.val
  exact h.scalarPair_eq_integralLens hw m hs hs' ht ht'

end MarkTests
end Layers
