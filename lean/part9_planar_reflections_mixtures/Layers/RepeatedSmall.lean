-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.ShortPair
public import Layers.DiskScaling
import all Layers.Sector

@[expose] public section
noncomputable section

namespace Layers
open Real Set MeasureTheory Filter InnerProductGeometry
open scoped InnerProductSpace Topology Classical ENNReal

namespace ShortPair

/-! Z IV.4 on the repeated shorter pair. The two open windows use the
same gap radius h. This permits a direct radial comparison through e = 0.30.
We use the angular integrals and lens ratio from Layers.Sector. -/

open Sector

private lemma small_height {x e : ℝ} (hx : 1 / 2 < x) (he : e ≤ 0.30) :
    √(1 - x) + 0.19 * e < 0.765 := by
  have h : √(1 - x) ≤ 0.7072 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  linarith

private lemma small_cross {x e : ℝ} {ξ s n : E2}
    (hx : 1 / 2 < x) (hx' : x < 1) (he : 0 < e) (he' : e ≤ 0.30)
    (hn : ‖n‖ = 1) (hd : ‖ξ - (1 / 2 : ℝ) • n‖ < 1 / 2)
    (hl : 0.70 < ‖ξ‖) (hu : ‖ξ‖ < √(1 - x) + 0.19 * e)
    (hc : s ∈ cone (fun _ => 0.26) n)
    (hs : 0.99 * e < ‖s‖) (hs' : ‖s‖ < 0.40) :
    ‖ξ - s‖ < √(1 - x) := by
  have hθ := Endpoint.sector_vector_cosine hn (by linarith : 0 < ‖ξ‖) hd
    (angle_of_cone hn (by linarith : 0 < ‖s‖) hc)
  have hcos := (Endpoint.sector_cosine hl.le).trans_le hθ
  have hrc := mul_le_mul hl.le hcos.le (by norm_num) (norm_nonneg _)
  have hq : 0.35 * e < ‖s‖ * (0.672 - ‖s‖) := by
    rcases le_total ‖s‖ 0.31 with h | h
    · linarith only [mul_le_mul_of_nonneg_left h (norm_nonneg s), hs, he]
    · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs'.le), hs', he']
  have hh : √(1 - x) ≤ 0.7072 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hr : ‖ξ‖ ^ 2 - (1 - x) < 0.29 * e := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hu.le 2, sq_sqrt (sub_nonneg.mpr hx'.le),
      mul_le_mul_of_nonneg_right hh he.le, mul_le_mul_of_nonneg_right he' he.le, he]
  apply (lt_sqrt (norm_nonneg _)).mpr
  rw [sq, norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle]
  linarith only [hr, hq, he, mul_le_mul_of_nonneg_right hrc (norm_nonneg s)]

/-- Both windows are open. In `small_average`, the additional hypothesis
`0.70 < √(1 - x)` together with `0 < e` puts the lower cuts 0.70 and 0.99e
strictly below the respective gap radii, retaining mass on the circles. -/
private lemma small_windows {x e : ℝ} {η ζ μ ρ : Measure E2}
    (hx : 1 / 2 < x) (hx' : x < 1) (he : 0 < e) (he' : e ≤ 0.30)
    (hj : Joint x η ζ) (hμη : μ ≤ η) (hρζ : ρ ≤ ζ)
    (hμ : ∀ᵐ v ∂μ, 0.70 < ‖v‖ ∧ ‖v‖ < √(1 - x) + 0.19 * e)
    (hρ : ∀ᵐ v ∂ρ, e ≤ ‖v‖ ∧ ‖v‖ < 0.40)
    {n : E2} (hn : ‖n‖ = 1) :
    μ.real (cone aperture n) + ρ.real (cone (fun _ => 0.26) n) ≤ 1 := by
  let H := √(1 - x) + 0.19 * e
  let E := Metric.ball ((1 / 2 : ℝ) • n) (1 / 2) ∩ {v | 0.70 < ‖v‖ ∧ ‖v‖ < H}
  let F := cone (fun _ => 0.26) n ∩ {v | 0.99 * e < ‖v‖ ∧ ‖v‖ < 0.40}
  have hE : Region E := by
    refine ⟨Metric.isOpen_ball.inter ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)), ?_⟩
    exact fun v hv w hw => (ball_region _).2 v hv.1 w hw.1
  have hF : Region F := by
    refine ⟨(cone_open continuous_const n).inter ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)), ?_⟩
    intro v hv w hw
    linarith only [norm_sub_le v w, hv.2.2, hw.2.2]
  have hEF : η E + ζ F ≤ 1 := by
    apply hj E F hE hF
    rintro ξ ⟨hd, hl, hu⟩ s ⟨hc, hs, hs'⟩
    rw [Metric.mem_ball, dist_eq_norm] at hd
    exact small_cross hx hx' he he' hn hd hl hu hc hs hs'
  have h₁ : μ (cone aperture n) ≤ η E := by
    refine le_trans (measure_mono_ae ?_) (hμη E)
    filter_upwards [hμ] with v hv hc
    refine ⟨?_, hv⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact disk_of_cone hn (hv.2.trans ((small_height hx he').trans (by norm_num))) hc
  have h₂ : ρ (cone (fun _ => 0.26) n) ≤ ζ F := by
    refine le_trans (measure_mono_ae ?_) (hρζ F)
    filter_upwards [hρ] with v hv hc
    exact ⟨hc, (show 0.99 * e < e by linarith).trans_le hv.1, hv.2⟩
  have h := (add_le_add h₁ h₂).trans hEF
  obtain ⟨hl, hr⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top ENNReal.one_ne_top h)
  simpa only [measureReal_def, ENNReal.toReal_one, ENNReal.toReal_add hl hr] using
    ENNReal.toReal_mono ENNReal.one_ne_top h

/-- Average the joint test over the circle. Restriction of the second
measure to the open ball suffices since it already has a gap. -/
private lemma small_average {x e : ℝ} {η ζ : Measure E2} [IsLocallyFiniteMeasure ζ]
    (hx : 1 / 2 < x) (hx' : x < 1) (he : 0 < e) (he' : e ≤ 0.30)
    (hh : 0.70 < √(1 - x)) (hj : Joint x η ζ)
    (hg : η (Metric.ball 0 (√(1 - x))) = 0) (hd : ζ (Metric.ball 0 e) = 0) :
    0.26 / π * ζ.real (Metric.ball 0 0.40) ≤
      1 - ∫ v in inside (√(1 - x) + 0.19 * e), aperture v / π ∂η.restrict (inside 1) := by
  let H := √(1 - x) + 0.19 * e
  let μ := (η.restrict (inside 1)).restrict (inside H)
  let ρ := ζ.restrict (Metric.ball 0 0.40)
  have : IsFiniteMeasure (η.restrict (inside 1)) := finite_core hj.half.1
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hμ : ∀ᵐ v ∂μ, 0.70 < ‖v‖ ∧ ‖v‖ < H := by
    filter_upwards [ae_restrict_of_ae (core_radii hg),
      ae_restrict_mem (inside_meas H)] with v hv hv'
    exact ⟨hh.trans_le hv.1, hv'⟩
  have hρ : ∀ᵐ v ∂ρ, e ≤ ‖v‖ ∧ ‖v‖ < 0.40 := by
    have hrad : ∀ᵐ v ∂ζ, e ≤ ‖v‖ := by
      rw [ae_iff]
      simpa [Metric.ball] using hd
    filter_upwards [ae_restrict_of_ae hrad, ae_restrict_mem measurableSet_ball] with v hv hv'
    exact ⟨hv, by simpa [Metric.mem_ball] using hv'⟩
  obtain ⟨hi, hA⟩ := aperture_average μ (hμ.mono fun _ hv => lt_trans (by norm_num) hv.1)
  obtain ⟨hi', hB⟩ := average ρ (hρ.mono fun _ hv => he.trans_le hv.1)
    (a := fun _ => 0.26) continuous_const (fun _ => ⟨by norm_num, by linarith [pi_gt_d2]⟩)
  have h := integral_mono (hi.add hi') (integrable_const (1 : ℝ))
    (fun t => small_windows hx hx' he he' hj
      (Measure.restrict_le_self.trans Measure.restrict_le_self)
      Measure.restrict_le_self hμ hρ (norm_dir t))
  simp only [Pi.add_apply] at h
  rw [integral_add hi hi', hA, hB, integral_const, integral_const, turn_mass,
    smul_eq_mul, smul_eq_mul] at h
  rw [← measureReal_restrict_apply_univ (μ := ζ)]
  change 0.26 / π * ρ.real univ ≤ 1 - ∫ v, aperture v / π ∂μ
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * π)
  linarith only [h]

/-- The determinant already gives a ≤ 0.094. On this interval the
tangent inequality suffices for Z's linear estimate, with no series expansion. -/
private lemma small_linear {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 0.094) :
    1 - 1.33 * a ≤ √(1 - 4 * a ^ 2) / (1 + 2 / π * arcsin (2 * a)) := by
  have ha₂ := pow_le_pow_left₀ ha hb 2
  have hs : 0 ≤ 1 - 4 * a ^ 2 := by linarith
  have hc : 0.982 ≤ √(1 - 4 * a ^ 2) := (le_sqrt (by norm_num) hs).mpr (by linarith)
  have hc' : √(1 - 4 * a ^ 2) ≤ 1 :=
    sqrt_le_iff.mpr ⟨by norm_num, by linarith [sq_nonneg a]⟩
  have hnum : 1 - 2.02 * a ^ 2 ≤ √(1 - 4 * a ^ 2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hc),
      sq_sqrt hs, sq_nonneg a]
  have ht : 0 ≤ arcsin (2 * a) := arcsin_nonneg.mpr (by positivity)
  have ht' : arcsin (2 * a) ≤ 2.037 * a := by
    have h := Endpoint.cos_mul_le_sin ht
      ((arcsin_le_pi_div_two _).trans (by linarith [pi_pos]))
    rw [sin_arcsin (by linarith) (by linarith), cos_arcsin,
      show (2 * a) ^ 2 = 4 * a ^ 2 by ring] at h
    linarith only [h, mul_le_mul_of_nonneg_right hc ht, ha]
  have hπ : 2 / π ≤ 0.637 := (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_d4])
  have hden : 1 + 2 / π * arcsin (2 * a) ≤ 1 + 1.298 * a := by
    linarith only [mul_le_mul_of_nonneg_right hπ ht, ht', ha]
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hden (by linarith : 0 ≤ 1 - 1.33 * a)).trans ?_
  linarith only [hnum, ha, mul_le_mul_of_nonneg_right hb ha]

/-- The determinant and the single lens test force a strict gap, give
the required height, and control the slack available for angular averaging.
The lower estimate on the determinant includes the truncated case z ≥ 1. -/
private lemma small_scalar {u x z e : ℝ} (hp : Parameters u x z)
    (hgain : π * √(x * (1 - x)) / (2 * arcsin (√x)) ≤ u)
    (heq : e = √(max 0 (1 - z))) (he' : e ≤ 0.30) :
    0 < e ∧ 0.70 < √(1 - x) ∧
      u - π * √(x * (1 - x)) / (2 * arcsin (√x)) ≤ 0.37 * e ^ 4 := by
  have hx := hp.hx
  have hu : 0 < u := lt_of_lt_of_le (by positivity) hp.lo
  have hdet : u ^ (-2 : ℤ) = 4 * x * x - (x + x - z) ^ 2 := by rw [hp.det]; ring
  have sh := make_shape hp.lo hp.hi hx le_rfl hp.hxz (by linarith [hp.hz]) hdet
    (fun _ => hgain)
  let a := x - 1 / 2
  have ha : 0 < a := sub_pos.mpr hx
  have he : 0 ≤ e := heq.symm ▸ sqrt_nonneg _
  have he₂ : e ^ 2 = max 0 (1 - z) := by rw [heq, sq_sqrt (le_max_left _ _)]
  have he₄ := pow_le_pow_left₀ he he' 4
  have hlow : 3.64 * a - e ^ 4 ≤ (1 / u) ^ 2 - 1 := by
    have hz : x + x - z ≤ 2 * a + e ^ 2 := by
      dsimp [a]
      linarith only [he₂, le_max_right (0 : ℝ) (1 - z)]
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr sh.acute.le) hz 2
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he he' 2) ha.le
    rw [← (Endpoint.determinant_forms hdet).1]
    dsimp [a] at hs hm ⊢
    linarith only [hs, hm]
  have hi : (1 / u) ^ 2 ≤ 4 / 3 := (Endpoint.determinant_forms hdet).1.symm.trans_le sh.hi
  have hb : a ≤ 0.094 := by linarith only [hlow, hi, he₄]
  have hlin := (small_linear ha.le hb).trans_eq (lens_rewrite hx.le hp.lt_one)
  have hdef : 1 - u ≤ 1.33 * a := by linarith only [hlin, hgain]
  have hrough : (1 / u) ^ 2 - 1 ≤ 3.31 * a := by
    have hi' : 1 / u ≤ 1.155 := le_of_sq_le_sq (by linarith only [hi]) (by norm_num)
    have id : (1 / u) ^ 2 - 1 = ((1 / u) ^ 2 + 1 / u) * (1 - u) := by
      field_simp
      ring
    rw [id]
    linarith only [mul_le_mul (add_le_add hi hi') hdef (sub_nonneg.mpr hp.hi)
      (by norm_num), ha]
  have ha' : a < 0.025 := by linarith only [hlow, hrough, he₄]
  have hsharp := Endpoint.square_density_deficit hu hp.hi
    (show (1 / u) ^ 2 ≤ 1.04 ^ 2 by
      have hb' : 1 / u ≤ 1.04 := (div_le_iff₀ hu).mpr (by linarith only [hdef, ha'])
      exact pow_le_pow_left₀ (by positivity) hb' 2)
  have ha'' : a < 0.01 := by linarith only [hlow, hsharp, hdef, he₄]
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hn
    rw [le_antisymm hn he] at hlow
    linarith only [hlow, hrough, ha]
  · apply (lt_sqrt (by norm_num : (0 : ℝ) ≤ 0.70)).mpr
    dsimp [a] at ha''
    linarith
  · linarith only [hlow, hsharp, hlin, hp.hi, pow_nonneg he 4]

/-- The ratio of the lens to its angular coverage loses at least
1.2 times the increase in radius across the two levels of the test. -/
private lemma small_mass {e h G m : ℝ} (he : 0 < e) (hh : 0.70 < h)
    (hH : h + 0.19 * e < 0.765) (hm : 0 ≤ m) (hB : 0.26 / π * m ≤ 1 - G)
    (hslack : (L h - L (h + 0.19 * e)) * (1 - G) ≤ 0.37 * e ^ 4) :
    m ≤ 20 * e ^ 3 := by
  have hsec : 1.2 * ((h + 0.19 * e) - h) ≤ -L (h + 0.19 * e) - -L h := by
    apply Endpoint.secant_lower (f := fun r => -L r) (by linarith)
      (L_cont (by linarith) (by linarith)).neg
    intro r hr
    refine ⟨_, (L_deriv (by linarith [hr.1] : 0 < r) (by linarith [hr.2])).neg, ?_⟩
    rw [neg_neg]
    exact slope_lower (hh.trans hr.1).le (hr.2.trans hH).le
  have hlo : 1.2 * (0.19 * e) ≤ L h - L (h + 0.19 * e) := by linarith only [hsec]
  have hπ : 0.082 ≤ 0.26 / π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_d4])
  have hG := (mul_le_mul_of_nonneg_right hπ hm).trans hB
  have h := (mul_le_mul hlo hG (by positivity) (le_trans (by positivity) hlo)).trans hslack
  apply le_of_mul_le_mul_left _ he
  linarith only [h, pow_nonneg he.le 4]

/-- Z IV.4, with the precise hypotheses of `ZCalculation.small`.
Only the half-disk intersection formula is supplied externally.
The argument uses the given measures and the open-set joint inequality. -/
theorem small_angle (hY : YHalfLens) {u x z : ℝ} {η ζ : Measure E2}
    [IsLocallyFiniteMeasure η] [IsLocallyFiniteMeasure ζ]
    (hp : Parameters u x z) (_hxz : x < z) (hη : HalfDisks η) (_hζ : HalfDisks ζ)
    (hg : η (Metric.ball 0 (√(1 - x))) = 0)
    (hd : ζ (Metric.ball 0 (√(max 0 (1 - z)))) = 0)
    (ht : π / 2 - u ≤ lens (1 / 2) (1 / 2) η) (hj : Joint x η ζ)
    (he' : √(max 0 (1 - z)) ≤ 0.30) :
    let e := √(max 0 (1 - z))
    0 < e ∧ 0.70 < √(1 - x) ∧ ζ.real (Metric.ball 0 0.40) ≤ 20 * e ^ 3 := by
  let e := √(max 0 (1 - z))
  have htrace : π / 2 - u ≤ ∫ ξ, labelLens ‖ξ‖ ∂η := by
    change π / 2 - u ≤ ∫ ξ, Integer.diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ∂η at ht
    simp_rw [(equal_disks_of_half hY).1] at ht
    exact ht
  have hx : 0 < x := by linarith only [hp.hx]
  have hgain := label_lower_of_lens yLensUpper hx hp.lt_one hg hη htrace
  obtain ⟨he, hh, hδ⟩ := small_scalar hp hgain (e := e) rfl he'
  refine ⟨he, hh, ?_⟩
  have hH := small_height hp.hx he'
  have hB := small_average hp.hx hp.lt_one he he' hh hj hg hd
  apply small_mass he hh hH measureReal_nonneg hB
  have hL := htrace.trans (lens_upper (by linarith : 0 < √(1 - x))
    (le_add_of_nonneg_right (by positivity : 0 ≤ 0.19 * e)) (by linarith only [hH]) hg hη)
  rw [← L_gain hx hp.lt_one] at hδ
  linarith only [hL, hδ]

end ShortPair
end Layers
