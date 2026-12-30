-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.Reduction
public import Layers.Lens
public import Layers.Endpoint

@[expose] public section
noncomputable section

namespace Layers
open Real Set MeasureTheory Filter InnerProductGeometry
open scoped InnerProductSpace Topology Classical ENNReal

/-! Angular test of Y, Parts II and V, for the two measures in §4.
Only the first measure is assumed to have a gap. The second measure is
restricted to the tested annulus before averaging. -/

/-- The joint open-set inequality of §3, in the normalization of the
two diffractions. Diameter is expressed using the extended metric. -/
def SectorBessel (η ν : Measure E2) (k : ℝ) : Prop :=
  ∀ E F : Set E2, IsOpen E → IsOpen F →
    Metric.ediam E ≤ 1 → Metric.ediam F ≤ 1 →
    (∀ ξ ∈ E, ∀ s ∈ F, ‖ξ - s‖ < k) → η E + ν F ≤ 1

namespace Sector

private def dir (t : ℝ) : E2 := !₂[cos t, sin t]

private lemma norm_dir (t : ℝ) : ‖dir t‖ = 1 := by
  simp [dir, EuclideanSpace.norm_eq, Fin.sum_univ_two, cos_sq_add_sin_sq]

private lemma continuous_dir : Continuous dir := by
  have he : dir = fun t => cos t • (!₂[1, 0] : E2) + sin t • (!₂[0, 1] : E2) := by
    ext t i
    fin_cases i <;> simp [dir]
  rw [he]
  exact (continuous_cos.smul continuous_const).add (continuous_sin.smul continuous_const)

/-- An open angular window with half-angle depending on the tested point. -/
private def cone (a : E2 → ℝ) (n : E2) : Set E2 :=
  {v | ‖v‖ * cos (a v) < ⟪v, n⟫_ℝ}

private lemma cone_open {a : E2 → ℝ} (ha : Continuous a) (n : E2) :
    IsOpen (cone a n) :=
  isOpen_lt (continuous_norm.mul (continuous_cos.comp ha)) (continuous_id.inner continuous_const)

private lemma cone_dir {v : E2} (hv : 0 < ‖v‖) :
    ∃ φ : ℝ, ∀ t, ⟪v, dir t⟫_ℝ = ‖v‖ * cos (t - φ) := by
  let z : ℂ := ⟨v 0, v 1⟩
  have he : ‖z‖ = ‖v‖ := by
    simp [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq, z,
      Fin.sum_univ_two, sq]
  have hz : z ≠ 0 := norm_pos_iff.mp (he.symm ▸ hv : 0 < ‖z‖)
  refine ⟨z.arg, fun t => ?_⟩
  rw [cos_sub, Complex.cos_arg hz, Complex.sin_arg, he]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    dir, star_trivial, z]
  simp
  field_simp

private abbrev turn : Measure ℝ := volume.restrict (Ioc (-π) π)

private lemma turn_mass : turn.real univ = 2 * π := by
  rw [measureReal_restrict_apply_univ, volume_real_Ioc, max_eq_left (by linarith [pi_pos])]
  ring

private lemma arc_length {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ π) (φ : ℝ) :
    (∫ t, {s : ℝ | cos a < cos (s - φ)}.indicator (1 : ℝ → ℝ) t ∂turn) =
      2 * a := by
  let f := {s : ℝ | cos a < cos s}.indicator (1 : ℝ → ℝ)
  have hf : Function.Periodic f (2 * π) := by
    intro t
    simp [f, Set.indicator, cos_periodic t]
  change (∫ t in Ioc (-π) π, f (t - φ)) = _
  rw [← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    intervalIntegral.integral_comp_sub_right,
    show π - φ = -π - φ + 2 * π by ring, hf.intervalIntegral_add_eq _ (-π),
    show -π + 2 * π = π by ring,
    intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  have he : {s | cos a < cos s} ∩ Ioc (-π) π = Ioo (-a) a := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨ht, hl, hu⟩
      have hab : |t| < a := by
        by_contra! hb
        have h := cos_le_cos_of_nonneg_of_le_pi ha (abs_le.mpr ⟨hl.le, hu⟩) hb
        rw [cos_abs] at h
        exact ht.not_ge h
      exact abs_lt.mp hab
    · rintro ⟨hl, hu⟩
      refine ⟨?_, by linarith, by linarith⟩
      rw [← cos_abs t]
      exact strictAntiOn_cos ⟨abs_nonneg _, (abs_lt.mpr ⟨hl, hu⟩).le.trans ha'⟩
        ⟨ha, ha'⟩ (abs_lt.mpr ⟨hl, hu⟩)
  unfold f
  rw [integral_indicator_one (isOpen_lt continuous_const continuous_cos).measurableSet,
    measureReal_restrict_apply (isOpen_lt continuous_const continuous_cos).measurableSet,
    he, volume_real_Ioo, max_eq_left (by linarith)]
  ring

private lemma cone_length {a : E2 → ℝ} {v : E2} (hv : 0 < ‖v‖)
    (ha : 0 ≤ a v) (ha' : a v ≤ π) :
    (∫ t, (cone a (dir t)).indicator (1 : E2 → ℝ) v ∂turn) = 2 * a v := by
  obtain ⟨φ, hφ⟩ := cone_dir hv
  rw [← arc_length ha ha' φ]
  apply integral_congr_ae
  filter_upwards with t
  simp [Set.indicator, cone, hφ, mul_lt_mul_iff_right₀ hv]

/-- Integrate the angular window over one full turn, then exchange the
two integrals. Finiteness is only needed on the region being tested. -/
private lemma average (μ : Measure E2) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 < ‖v‖) {a : E2 → ℝ} (ha : Continuous a)
    (ha' : ∀ v, a v ∈ Icc 0 π) :
    Integrable (fun t => μ.real (cone a (dir t))) turn ∧
    (∫ t, μ.real (cone a (dir t)) ∂turn) = 2 * π * ∫ v, a v / π ∂μ := by
  let f := fun t v => (cone a (dir t)).indicator (1 : E2 → ℝ) v
  have hi : Integrable (Function.uncurry f) (turn.prod μ) := by
    let S := {p : ℝ × E2 | ‖p.2‖ * cos (a p.2) < ⟪p.2, dir p.1⟫_ℝ}
    have hs : IsOpen S :=
      isOpen_lt (continuous_snd.norm.mul (continuous_cos.comp (ha.comp continuous_snd)))
        (continuous_snd.inner (continuous_dir.comp continuous_fst))
    exact (integrable_const (1 : ℝ)).indicator hs.measurableSet
  have he : (fun t => μ.real (cone a (dir t))) = fun t => ∫ v, f t v ∂μ := by
    funext t
    exact (integral_indicator_one (cone_open ha _).measurableSet).symm
  rw [he]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  calc
    _ = ∫ v, 2 * a v ∂μ := by
      apply integral_congr_ae
      filter_upwards [hμ] with v hv
      exact cone_length hv (ha' v).1 (ha' v).2
    _ = _ := by rw [integral_const_mul, integral_div]; field_simp

private def aperture (v : E2) := arccos ‖v‖

private lemma aperture_average (μ : Measure E2) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 < ‖v‖) :
    Integrable (fun t => μ.real (cone aperture (dir t))) turn ∧
    (∫ t, μ.real (cone aperture (dir t)) ∂turn) = 2 * π * ∫ v, aperture v / π ∂μ :=
  average μ hμ (continuous_arccos.comp continuous_norm)
    (fun _ => ⟨arccos_nonneg _, arccos_le_pi _⟩)

private lemma disk_of_cone {v n : E2} (hn : ‖n‖ = 1) (hv : ‖v‖ < 1)
    (hc : v ∈ cone aperture n) : ‖v - (1 / 2 : ℝ) • n‖ < 1 / 2 := by
  change ‖v‖ * cos (arccos ‖v‖) < ⟪v, n⟫_ℝ at hc
  rw [cos_arccos (by linarith [norm_nonneg v]) hv.le] at hc
  have hs := norm_sub_sq_real v ((1 / 2 : ℝ) • n)
  rw [norm_smul, hn, Real.norm_of_nonneg (by norm_num), real_inner_smul_right] at hs
  by_contra! h
  linarith only [hc, hs, pow_le_pow_left₀ (by norm_num) h 2]

private lemma angle_of_cone {v n : E2} (hn : ‖n‖ = 1) (hv : 0 < ‖v‖)
    (hc : v ∈ cone (fun _ => 0.26) n) : angle v n ≤ 0.26 := by
  have h : cos 0.26 ≤ cos (angle v n) := by
    rw [cos_angle, hn, mul_one, le_div_iff₀ hv, mul_comm]
    exact le_of_lt hc
  have h' := arccos_le_arccos h
  rwa [arccos_cos (angle_nonneg _ _) (angle_le_pi _ _),
    arccos_cos (by norm_num : (0:ℝ) ≤ 0.26) (by linarith [pi_gt_d2])] at h'

private lemma ediam_one {S : Set E2} {c : E2}
    (hs : ∀ v ∈ S, ‖v - c‖ < 1 / 2) : Metric.ediam S ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  apply Metric.ediam_le_of_forall_dist_le
  intro v hv w hw
  have h := dist_triangle_right v w c
  rw [dist_eq_norm v c, dist_eq_norm w c] at h
  linarith only [h, hs v hv, hs w hw]

/-- Apply the open-set inequality to two submeasures. The first cutoff
is strictly below h, so a possible atom on the gap circle is retained.
The second open set starts strictly below the inner edge of the annulus. -/
private lemma windows {x y e : ℝ} {η ν μ ρ : Measure E2}
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (he : 0 < e) (he' : e ≤ 1 / 4)
    (hT : x + y - 1 ≤ 2.35 * e ^ 4)
    (hb : SectorBessel η ν (√(1 - y)))
    (hμη : μ ≤ η) (hρν : ρ ≤ ν)
    (hμ : ∀ᵐ v ∂μ, 0.70 < ‖v‖ ∧ ‖v‖ < √(1 - x) + 0.23 * e)
    (hρ : ∀ᵐ v ∂ρ, e ≤ ‖v‖ ∧ ‖v‖ < 0.40)
    {n : E2} (hn : ‖n‖ = 1) :
    μ.real (cone aperture n) + ρ.real (cone (fun _ => 0.26) n) ≤ 1 := by
  let H := √(1 - x) + 0.23 * e
  let E := {v : E2 | ‖v - (1 / 2 : ℝ) • n‖ < 1 / 2} ∩
    {v | 0.70 < ‖v‖ ∧ ‖v‖ < H}
  let F := cone (fun _ => 0.26) n ∩ {v | 0.99 * e < ‖v‖ ∧ ‖v‖ < 0.40}
  have hoE : IsOpen E :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
  have hoF : IsOpen F :=
    (cone_open continuous_const n).inter
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
  have hdE : Metric.ediam E ≤ 1 := ediam_one (c := (1 / 2 : ℝ) • n) fun _ hv => hv.1
  have hdF : Metric.ediam F ≤ 1 := by
    apply ediam_one (c := 0)
    intro v hv
    rw [sub_zero]
    exact hv.2.2.trans (by norm_num)
  have hEF : η E + ν F ≤ 1 := by
    apply hb E F hoE hoF hdE hdF
    rintro ξ ⟨hd, hl, hu⟩ s ⟨hc, hs, hs'⟩
    exact Endpoint.sector_vectors hx hxy he he' hT hn hd hl.le hu.le hs.le hs'.le
      (angle_of_cone hn (by linarith) hc)
  have hE : μ (cone aperture n) ≤ η E := by
    refine le_trans (measure_mono_ae ?_) (hμη E)
    filter_upwards [hμ] with v hv hc
    have hH := (Endpoint.sector_heights hx hxy he.le he' hT).2.2
    exact ⟨disk_of_cone hn (hv.2.trans (hH.trans (by norm_num))) hc, hv⟩
  have hF : ρ (cone (fun _ => 0.26) n) ≤ ν F := by
    refine le_trans (measure_mono_ae ?_) (hρν F)
    filter_upwards [hρ] with v hv hc
    exact ⟨hc, (show 0.99 * e < e by linarith).trans_le hv.1, hv.2⟩
  have h := (add_le_add hE hF).trans hEF
  obtain ⟨hl, hr⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top ENNReal.one_ne_top h)
  simpa only [measureReal_def, ENNReal.toReal_one, ENNReal.toReal_add hl hr] using
    ENNReal.toReal_mono ENNReal.one_ne_top h

private lemma disk_average_le {η μ : Measure E2} [IsFiniteMeasure μ]
    (hdisk : ∀ c : E2, η (Metric.ball c (1 / 2)) ≤ 1) (hm : μ ≤ η)
    (hr : ∀ᵐ v ∂μ, 0 < ‖v‖ ∧ ‖v‖ < 1) :
    (∫ v, aperture v / π ∂μ) ≤ 1 := by
  obtain ⟨hi, he⟩ := aperture_average μ (hr.mono fun _ hv => hv.1)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * π)
  rw [← he, ← turn_mass, ← smul_eq_mul, ← integral_const]
  apply integral_mono hi (integrable_const _)
  intro t
  let c := (1 / 2 : ℝ) • dir t
  have h : μ (cone aperture (dir t)) ≤ 1 := by
    refine le_trans (measure_mono_ae ?_) ((hm (Metric.ball c (1 / 2))).trans (hdisk c))
    filter_upwards [hr] with v hv hc
    rw [Metric.mem_ball, dist_eq_norm]
    exact disk_of_cone (norm_dir t) hv.2 hc
  simpa only [measureReal_def, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h

private lemma windows_average {x y e : ℝ} {η ν μ ρ : Measure E2}
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (he : 0 < e) (he' : e ≤ 1 / 4)
    (hT : x + y - 1 ≤ 2.35 * e ^ 4)
    (hb : SectorBessel η ν (√(1 - y)))
    (hμη : μ ≤ η) (hρν : ρ ≤ ν)
    (hμ : ∀ᵐ v ∂μ, 0.70 < ‖v‖ ∧ ‖v‖ < √(1 - x) + 0.23 * e)
    (hρ : ∀ᵐ v ∂ρ, e ≤ ‖v‖ ∧ ‖v‖ < 0.40) :
    0.26 / π * ρ.real univ ≤ 1 - ∫ v, aperture v / π ∂μ := by
  obtain ⟨hi, heq⟩ := aperture_average μ (hμ.mono fun _ hv =>
    lt_trans (by norm_num) hv.1)
  obtain ⟨hi', heq'⟩ := average ρ (hρ.mono fun _ hv => he.trans_le hv.1)
    (a := fun _ => 0.26) continuous_const
    (fun _ => ⟨by norm_num, by linarith [pi_gt_d2]⟩)
  have h := integral_mono (hi.add hi') (integrable_const (1 : ℝ))
    (fun t => windows hx hxy he he' hT hb hμη hρν hμ hρ (norm_dir t))
  simp only [Pi.add_apply] at h
  rw [integral_add hi hi', heq, heq', integral_const, integral_const, turn_mass,
    smul_eq_mul, smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * π)
  linarith only [h]

private def inside (s : ℝ) : Set E2 := {v | ‖v‖ < s}

private lemma inside_meas (s : ℝ) : MeasurableSet (inside s) :=
  (isOpen_lt continuous_norm continuous_const).measurableSet

private def annulus (e : ℝ) : Set E2 := {v | e ≤ ‖v‖ ∧ ‖v‖ < 0.40}

private lemma annulus_meas (e : ℝ) : MeasurableSet (annulus e) :=
  (measurableSet_le measurable_const continuous_norm.measurable).inter (inside_meas _)

private lemma finite_core {η : Measure E2}
    (hdisk : ∀ c : E2, η (Metric.ball c (1 / 2)) ≤ 1) :
    IsFiniteMeasure (η.restrict (inside 1)) := by
  have : IsLocallyFiniteMeasure η :=
    ⟨fun c => ⟨Metric.ball c (1 / 2), Metric.ball_mem_nhds c (by norm_num),
      (hdisk c).trans_lt ENNReal.one_lt_top⟩⟩
  apply isFiniteMeasure_restrict.mpr
  have he : inside 1 = Metric.ball (0 : E2) 1 := by
    ext v
    simp [inside, Metric.mem_ball]
  rw [he]
  exact Metric.isBounded_ball.measure_lt_top.ne

private lemma finite_annulus {ν η : Measure E2} {k : ℝ} (hb : SectorBessel η ν k)
    (e : ℝ) : IsFiniteMeasure (ν.restrict (annulus e)) := by
  have h : ν (inside 0.40) ≤ 1 := by
    have hd : Metric.ediam (inside 0.40) ≤ 1 := by
      apply ediam_one (c := 0)
      intro v hv
      rw [sub_zero]
      exact lt_trans hv (by norm_num)
    simpa using hb ∅ (inside 0.40) isOpen_empty (isOpen_lt continuous_norm continuous_const)
      (by simp) hd (by simp)
  exact isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_trans (measure_mono fun _ hv => hv.2) h))

private lemma core_radii {η : Measure E2} {h : ℝ}
    (hgap : η (Metric.ball (0 : E2) h) = 0) :
    ∀ᵐ v ∂η.restrict (inside 1), h ≤ ‖v‖ ∧ ‖v‖ < 1 := by
  have hg : ∀ᵐ v ∂η, h ≤ ‖v‖ := by
    rw [ae_iff]
    simpa [Metric.ball] using hgap
  filter_upwards [ae_restrict_of_ae hg, ae_restrict_mem (inside_meas 1)] with v hv hv'
  exact ⟨hv, hv'⟩

/-- Y V (6), restricted to the annulus. No lower support condition
on ν occurs in this estimate. -/
private lemma annular_average {x y e : ℝ} {η ν : Measure E2}
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (he : 0 < e) (he' : e ≤ 1 / 4)
    (hT : x + y - 1 ≤ 2.35 * e ^ 4)
    (hgap : η (Metric.ball (0 : E2) (√(1 - x))) = 0)
    (hdisk : ∀ c : E2, η (Metric.ball c (1 / 2)) ≤ 1)
    (hb : SectorBessel η ν (√(1 - y))) :
    0.26 / π * ν.real (annulus e) ≤
      1 - ∫ v in inside (√(1 - x) + 0.23 * e), aperture v / π ∂η.restrict (inside 1) := by
  let μ := η.restrict (inside 1)
  let H := √(1 - x) + 0.23 * e
  have : IsFiniteMeasure μ := finite_core hdisk
  have hfin := finite_annulus hb e
  obtain ⟨hlo, hle, _⟩ := Endpoint.sector_heights hx hxy he.le he' hT
  have hs : ∀ᵐ v ∂μ.restrict (inside H), 0.70 < ‖v‖ ∧ ‖v‖ < H := by
    filter_upwards [ae_restrict_of_ae (core_radii hgap),
      ae_restrict_mem (inside_meas H)] with v hv hv'
    exact ⟨(hlo.trans_le hle).trans_le hv.1, hv'⟩
  rw [← measureReal_restrict_apply_univ (μ := ν)]
  exact windows_average hx hxy he he' hT hb
    (Measure.restrict_le_self.trans Measure.restrict_le_self)
    Measure.restrict_le_self hs (ae_restrict_mem (annulus_meas e))

/-! The lens ratio and its variation on the square-box interval. -/

/-- The ratio of the lens area to its angular coverage for 0 < r < 1.
The trigonometric form makes its derivative a single quotient. -/
private def L (r : ℝ) : ℝ :=
  π / 2 * (1 - sin (2 * arccos r) / (2 * arccos r))

private def slopeLoss (r : ℝ) : ℝ :=
  π * (sin (2 * arccos r) - 2 * arccos r * cos (2 * arccos r)) /
    (4 * (arccos r) ^ 2 * √(1 - r ^ 2))

private lemma lens_eq {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    labelLens r = L r * (arccos r / π) := by
  have ha := arccos_pos.mpr hr'
  rw [labelLens, ite_eq_left hr'.le, L, sin_two_mul, sin_arccos, cos_arccos (by linarith) hr'.le]
  field_simp

private lemma L_nonneg {r : ℝ} (hr : r < 1) : 0 ≤ L r := by
  have ha := arccos_pos.mpr hr
  exact mul_nonneg (by positivity) (sub_nonneg.mpr
    ((div_le_one (by positivity : 0 < 2 * arccos r)).mpr (sin_le (by positivity))))

private lemma L_deriv {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    HasDerivAt L (-slopeLoss r) r := by
  have ha := arccos_pos.mpr hr'
  have hs : 0 < √(1 - r ^ 2) := sqrt_pos.mpr (by nlinarith)
  have ht := (hasDerivAt_arccos (x := r) (by linarith) hr'.ne).const_mul 2
  have hd := ((ht.sin.fun_div ht (by dsimp; positivity)).const_sub 1).const_mul (π / 2)
  convert hd using 1
  · rfl
  unfold slopeLoss
  field_simp
  ring

private lemma L_cont {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn L (Icc a b) :=
  fun _ ht => (L_deriv (ha.trans_le ht.1) (ht.2.trans_lt hb)).continuousAt.continuousWithinAt

private lemma L_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    L b ≤ L a := by
  have h : 0 * (b - a) ≤ -L b - -L a := by
    apply Endpoint.secant_lower (f := fun t => -L t) hab (L_cont ha hb).neg
    intro t ht
    have ht0 := ha.trans ht.1
    have ht1 := ht.2.trans hb
    refine ⟨_, (L_deriv ht0 ht1).neg, ?_⟩
    rw [neg_neg]
    have ha' := arccos_le_pi_div_two.mpr ht0.le
    have hc := Endpoint.cos_mul_le_sin (t := 2 * arccos t)
      (by linarith [arccos_nonneg t]) (by linarith)
    exact div_nonneg (mul_nonneg pi_pos.le (by linarith)) (by positivity)
  linarith only [h]

private lemma L_gain {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    π / 2 - L (√(1 - x)) = π * √(x * (1 - x)) / (2 * arcsin (√x)) := by
  have hx0 : 0 < 1 - x := by linarith
  have hr : √(1 - x) < 1 := (sqrt_lt hx0.le (by norm_num)).mpr (by linarith)
  have ha : 0 < arcsin (√x) := arcsin_pos.mpr (by positivity)
  have he : arccos (√(1 - x)) = arcsin (√x) := by
    have hc : cos (arcsin (√x)) = √(1 - x) := by
      rw [cos_arcsin, sq_sqrt hx.le]
    rw [← hc, arccos_cos ha.le ((arcsin_le_pi_div_two _).trans (by linarith [pi_pos]))]
  rw [L, sin_two_mul, sin_arccos, cos_arccos (by linarith [sqrt_nonneg (1 - x)]) hr.le,
    sq_sqrt hx0.le, sub_sub_cancel, he, sqrt_mul hx.le]
  field_simp
  ring

/-- The angle bound uses the cosine estimate at half the target angle. -/
private lemma angle_upper {r : ℝ} (hr : 0.70 ≤ r) : arccos r ≤ 0.8 := by
  have h := cos_bound (x := 0.4) (by norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.4)] at h
  have hs : |cos 0.4| ≤ 0.9215 := by
    obtain ⟨hl, hu⟩ := abs_le.mp h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hc : cos 0.8 ≤ r := by
    rw [show (0.8 : ℝ) = 2 * 0.4 by norm_num, cos_two_mul]
    have ht := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at ht
    linarith
  have hu := arccos_le_arccos hc
  rwa [arccos_cos (by norm_num : (0 : ℝ) ≤ 0.8) (by linarith [pi_gt_d2])] at hu

/-- On the test interval the double angle has small cosine. Its sine
is positive, so the Pythagorean identity bounds the numerator directly. -/
private lemma slope_lower {r : ℝ} (hr : 0.70 ≤ r) (hr' : r ≤ 0.765) :
    1.2 ≤ slopeLoss r := by
  have hr₀ : 0 < r := by linarith
  have hr₁ : r < 1 := by linarith
  have ha := arccos_pos.mpr hr₁
  have hb := angle_upper hr
  have hs : 0 < √(1 - r ^ 2) := sqrt_pos.mpr (by nlinarith)
  have hs' : √(1 - r ^ 2) ≤ 0.715 :=
    sqrt_le_iff.mpr ⟨by norm_num, by linarith only [pow_le_pow_left₀ (by norm_num) hr 2]⟩
  have hc : |cos (2 * arccos r)| ≤ 0.171 := by
    rw [cos_two_mul, cos_arccos (by linarith) hr₁.le]
    apply abs_le.mpr
    exact ⟨by linarith only [pow_le_pow_left₀ (by norm_num) hr 2],
      by linarith only [pow_le_pow_left₀ hr₀.le hr' 2]⟩
  have hsin : 0.98 ≤ sin (2 * arccos r) := by
    have hp : 0 ≤ sin (2 * arccos r) := by
      rw [sin_two_mul, sin_arccos, cos_arccos (by linarith) hr₁.le]
      positivity
    have ht := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs] at ht
    by_contra! hl
    linarith only [ht, sin_sq_add_cos_sq (2 * arccos r), pow_le_pow_left₀ hp hl.le 2]
  have hn : 0.70 ≤ sin (2 * arccos r) - 2 * arccos r * cos (2 * arccos r) := by
    linarith only [hsin, hb, mul_le_mul_of_nonneg_left (abs_le.mp hc).2 ha.le]
  have hd := mul_le_mul (pow_le_pow_left₀ ha.le hb 2) hs' hs.le (by norm_num)
  unfold slopeLoss
  rw [le_div_iff₀ (by positivity)]
  linarith only [hd, mul_le_mul pi_gt_d4.le hn (by norm_num) pi_pos.le]

private lemma coverage_integrable (μ : Measure E2) [IsFiniteMeasure μ] :
    Integrable (fun v => aperture v / π) μ := by
  have hc : Continuous (fun v => aperture v / π) :=
    (continuous_arccos.comp continuous_norm).div_const _
  apply (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
  filter_upwards with v
  dsimp only [aperture]
  rw [Real.norm_of_nonneg (div_nonneg (arccos_nonneg _) pi_pos.le)]
  exact (div_le_one pi_pos).mpr (arccos_le_pi _)

private lemma lens_core (η : Measure E2) :
    (∫ v in inside 1, labelLens ‖v‖ ∂η) = ∫ v, labelLens ‖v‖ ∂η := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro v hv
  have h : 1 ≤ ‖v‖ := le_of_not_gt hv
  rcases h.eq_or_lt with he | hl
  · rw [← he]
    norm_num [labelLens]
  · simp [labelLens, hl.not_ge]

/-- The two-level majorant from Y V. On the inner region use the ratio
at h, on the rest of the unit disk use the ratio at H. This also includes
the one-level estimate of Y II when H = h. -/
private lemma lens_upper {η : Measure E2} {h H : ℝ}
    (hh : 0 < h) (hhH : h ≤ H) (hH : H < 1)
    (hgap : η (Metric.ball (0 : E2) h) = 0)
    (hdisk : ∀ c : E2, η (Metric.ball c (1 / 2)) ≤ 1) :
    (∫ v, labelLens ‖v‖ ∂η) ≤ L H + (L h - L H) *
      ∫ v in inside H, aperture v / π ∂η.restrict (inside 1) := by
  let μ := η.restrict (inside 1)
  let w := fun v => aperture v / π
  have hfin : IsFiniteMeasure μ := finite_core hdisk
  have hr : ∀ᵐ v ∂μ, h ≤ ‖v‖ ∧ ‖v‖ < 1 := core_radii hgap
  have htotal : (∫ v, w v ∂μ) ≤ 1 :=
    disk_average_le hdisk Measure.restrict_le_self
      (hr.mono fun _ hv => ⟨hh.trans_le hv.1, hv.2⟩)
  have hi : Integrable w μ := coverage_integrable μ
  have hi₁ := hi.const_mul (L H)
  have hi₂ := (hi.indicator (inside_meas H)).const_mul (L h - L H)
  rw [← lens_core η]
  calc
    _ ≤ ∫ v, L H * w v + (L h - L H) * (inside H).indicator w v ∂μ := by
      refine integral_mono_of_nonneg ?_ (hi₁.add hi₂) ?_
      · filter_upwards [hr] with v hv
        have hp := hh.trans_le hv.1
        rw [lens_eq hp hv.2]
        exact mul_nonneg (L_nonneg hv.2) (div_nonneg (arccos_nonneg _) pi_pos.le)
      · filter_upwards [hr] with v hv
        have hp := hh.trans_le hv.1
        have hw : 0 ≤ w v := div_nonneg (arccos_nonneg _) pi_pos.le
        change labelLens ‖v‖ ≤ L H * w v + (L h - L H) * (inside H).indicator w v
        rw [lens_eq hp hv.2]
        by_cases hin : v ∈ inside H
        · rw [Set.indicator_of_mem hin, show L H * w v + (L h - L H) * w v = L h * w v by ring]
          exact mul_le_mul_of_nonneg_right (L_anti hh hv.1 hv.2) hw
        · rw [Set.indicator_of_notMem hin, mul_zero, add_zero]
          exact mul_le_mul_of_nonneg_right (L_anti (hh.trans_le hhH) (le_of_not_gt hin) hv.2) hw
    _ ≤ _ := by
      rw [integral_add hi₁ hi₂, integral_const_mul, integral_const_mul,
        integral_indicator (inside_meas H)]
      exact add_le_add_left (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left htotal (L_nonneg hH)) _

end Sector

open Sector

/-- The one-level case of the lens bound supplies the input of
`label_estimate` from Y, Part II. -/
theorem yLensUpper : YLensUpper := by
  intro η h hh hh' hgap hdisk
  have hle := lens_upper hh le_rfl hh' hgap hdisk
  rw [sub_self, zero_mul, add_zero] at hle
  rw [lens_eq hh hh', mul_div_cancel_right₀ _ (div_pos (arccos_pos.mpr hh') pi_pos).ne']
  exact hle

/-- Reflections §4, using the angular test of Y V. The only gap
assumption is on η. Mass of ν on the inner boundary is counted,
while mass strictly below e need not vanish. -/
theorem sector_annulus {u x y z e : ℝ} {η ν : Measure E2}
    (shape : Shape u x y z) (hy : y ≤ 52 / 100) (hz : 15 / 16 ≤ z)
    (he : e = √(max 0 (1 - z)))
    (hgap : η (Metric.ball (0 : E2) (√(1 - x))) = 0)
    (hdisk : ∀ c : E2, η (Metric.ball c (1 / 2)) ≤ 1)
    (htrace : π / 2 - u ≤ ∫ ξ, labelLens ‖ξ‖ ∂η)
    (hb : SectorBessel η ν (√(1 - y))) :
    ν.real {ξ | e ≤ ‖ξ‖ ∧ ‖ξ‖ < 0.40} ≤ 0.26 * (e / 0.25) ^ 3 := by
  have hx := shape.half
  have hxy := shape.xy
  have hu : 0 < u := lt_of_lt_of_le (by positivity) shape.large
  have hx₁ : x < 1 := by linarith
  obtain ⟨he₀, he₁, _, hT, hδ⟩ :=
    Endpoint.square_of_gain hx hxy hy hz shape.acute.le hu shape.cap shape.det he
      (shape.single (by linarith))
  rw [lens_rewrite hx.le hx₁, ← L_gain (by linarith) hx₁] at hδ
  obtain ⟨hk, hkh, hH⟩ := Endpoint.sector_heights hx.le hxy he₀.le he₁ hT
  have hh : 0 < √(1 - x) := by linarith
  have hH₁ : √(1 - x) + 0.23 * e < 1 := by linarith
  have hB := annular_average hx.le hxy he₀ he₁ hT hgap hdisk hb
  refine Endpoint.sector_mass_of_ratio (h := √(1 - x)) (L := L) he₀
    measureReal_nonneg hδ hB ?_ (L_cont hh hH₁) ?_
  · have ht := htrace.trans (lens_upper hh (le_add_of_nonneg_right
      (show 0 ≤ 0.23 * e by positivity)) hH₁ hgap hdisk)
    linarith only [ht]
  · intro r hr
    have hr₀ := hh.trans hr.1
    have hr₁ := hr.2.trans hH₁
    exact ⟨_, L_deriv hr₀ hr₁,
      neg_le_neg (slope_lower ((hk.trans_le hkh).trans hr.1).le (hr.2.trans hH).le)⟩

end Layers
