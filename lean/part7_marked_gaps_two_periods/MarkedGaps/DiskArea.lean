-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
public import MarkedGaps.Lens
public import MarkedGaps.Radial

@[expose] public section

noncomputable section

namespace MarkedGaps.DiskArea

/-!
# Areas of overlapping open disks

We integrate vertical sections of a circular cap by substituting the cosine
of the polar angle. In coordinates along the line of centers, the common
chord cuts the lens into two caps. We include the chord in just one cap.
-/

open Real Set MeasureTheory Metric

abbrev E := EuclideanSpace ℝ (Fin 2)

private theorem normalized_height {r u h : ℝ} (hr : 0 < r) (hh : 0 ≤ h)
    (he : u ^ 2 + h ^ 2 = r ^ 2) :
    √(1 - (u / r) ^ 2) = h / r := by
  have hsq : 1 - (u / r) ^ 2 = (h / r) ^ 2 := by
    field_simp
    linarith
  rw [hsq, sqrt_sq (div_nonneg hh hr.le)]

private theorem cap_integral {r u h : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hh : 0 ≤ h)
    (he : u ^ 2 + h ^ 2 = r ^ 2) :
    (∫ x in u..r, 2 * √(r ^ 2 - x ^ 2)) = r ^ 2 * arccos (u / r) - u * h := by
  let θ := arccos (u / r)
  have hur : u ≤ r := by nlinarith [sq_nonneg h]
  have hcos : cos θ = u / r :=
    cos_arccos (by linarith [div_nonneg hu hr.le]) ((div_le_one hr).mpr hur)
  have hsin : sin θ = h / r := (sin_arccos _).trans (normalized_height hr hh he)
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := θ) (b := 0)
    (f := fun t => r * cos t) (f' := fun t => r * -sin t)
    (g := fun x => 2 * √(r ^ 2 - x ^ 2))
    (fun t _ => (hasDerivAt_cos t).const_mul r) (by fun_prop) (by fun_prop)
  rw [hcos, mul_div_cancel₀ _ hr.ne', cos_zero, mul_one] at hsub
  calc
    _ = ∫ t in θ..0, (-2 * r ^ 2) * sin t ^ 2 := by
      rw [← hsub]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_comm, uIcc_of_le (arccos_nonneg _)] at ht
      have ht' : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (arccos_le_pi _))
      have hs : r ^ 2 - (r * cos t) ^ 2 = (r * sin t) ^ 2 := by
        linear_combination -r ^ 2 * (sin_sq_add_cos_sq t)
      simp only [Function.comp_apply, hs, sqrt_sq (mul_nonneg hr.le ht')]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_sin_sq, hsin, hcos, sin_zero]
      change _ = r ^ 2 * θ - u * h
      field_simp
      ring

private def cap (r : ℝ) (I : Set ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun x => -√(r ^ 2 - x ^ 2)) (fun x => √(r ^ 2 - x ^ 2)) I

private theorem measurableSet_cap (r : ℝ) {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet (cap r I) :=
  measurableSet_regionBetween (by fun_prop) (by fun_prop) hI

private theorem mem_cap {p : ℝ × ℝ} {r : ℝ} {I : Set ℝ} :
    p ∈ cap r I ↔ p.1 ∈ I ∧ p.1 ^ 2 + p.2 ^ 2 < r ^ 2 := by
  change (_ ∧ -√(r ^ 2 - p.1 ^ 2) < p.2 ∧ p.2 < √(r ^ 2 - p.1 ^ 2)) ↔ _
  rw [← abs_lt, Real.lt_sqrt (abs_nonneg _), sq_abs]
  exact and_congr_right fun _ => by constructor <;> intro <;> linarith

private theorem volume_cap {r u : ℝ} (hur : u ≤ r) {I : Set ℝ}
    (hI : MeasurableSet I) (heq : I =ᵐ[volume] Ioc u r) :
    volume (cap r I) = ENNReal.ofReal (∫ x in u..r, 2 * √(r ^ 2 - x ^ 2)) := by
  have hi : IntegrableOn (fun x => √(r ^ 2 - x ^ 2)) I volume := by
    rw [IntegrableOn, Measure.restrict_congr_set heq]
    exact (show Continuous fun x : ℝ => √(r ^ 2 - x ^ 2) by fun_prop).integrableOn_Ioc
  have hi' : IntegrableOn (fun x => -√(r ^ 2 - x ^ 2)) I volume := hi.neg
  rw [Measure.volume_eq_prod, cap, volume_regionBetween_eq_integral hi' hi hI
    (fun x _ => neg_le_self (sqrt_nonneg _)), Measure.restrict_congr_set heq,
    intervalIntegral.integral_of_le hur]
  simp only [Pi.sub_apply, sub_neg_eq_add, two_mul]

private theorem norm_sq (z : E) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Translate the first center to the origin and reflect the second to the positive axis. -/
private theorem exists_coordinates (x y : E) :
    ∃ T : E → ℝ × ℝ, MeasurePreserving T volume volume ∧
      ∀ z, (T z).1 ^ 2 + (T z).2 ^ 2 = dist z x ^ 2 ∧
        (dist x y - (T z).1) ^ 2 + (T z).2 ^ 2 = dist z y ^ 2 := by
  let e : E := WithLp.toLp 2 ![dist x y, (0 : ℝ)]
  have he : ‖y - x‖ = ‖e‖ := by
    rw [← dist_eq_norm, dist_comm]
    apply (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp
    simp [norm_sq, e]
  let R := (Submodule.span ℝ {y - x - e})ᗮ.reflection
  have hR : R (y - x) = e := Submodule.reflection_sub he
  refine ⟨fun z => (R (z - x) 0, R (z - x) 1), ?_, fun z => ⟨?_, ?_⟩⟩
  · exact (volume_preserving_finTwoArrow ℝ).comp ((PiLp.volume_preserving_ofLp (Fin 2)).comp
      (R.measurePreserving.comp (measurePreserving_sub_right volume x)))
  · rw [dist_eq_norm, ← R.norm_map (z - x), norm_sq]
  · have hz : R (z - y) = R (z - x) - e := by
      rw [← hR, ← map_sub, sub_sub_sub_cancel_right]
    rw [dist_eq_norm z y, ← R.norm_map (z - y), hz, norm_sq]
    simp [e, sub_sq_comm (dist x y)]

private def halfTurn (d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (d, 0) - p

private theorem halfTurn_preserving (d : ℝ) :
    MeasurePreserving (halfTurn d) volume volume :=
  volume.measurePreserving_sub_left (d, (0 : ℝ))

/-- The difference of the two squared distances, corrected by the squared
radii, changes sign at the chord. -/
private theorem mem_lens {d r s u v : ℝ} (hd : 0 < d) (hr : 0 < r) (hs : 0 < s)
    (huv : u + v = d) (he : r ^ 2 - u ^ 2 = s ^ 2 - v ^ 2) (p : ℝ × ℝ) :
    p.1 ^ 2 + p.2 ^ 2 < r ^ 2 ∧ (d - p.1) ^ 2 + p.2 ^ 2 < s ^ 2 ↔
      p ∈ cap r (Ioc u r) ∪ halfTurn d ⁻¹' cap s (Icc v s) := by
  rw [mem_union, mem_preimage, mem_cap, mem_cap, mem_Ioc, mem_Icc]
  simp only [halfTurn, Prod.fst_sub, Prod.snd_sub, zero_sub, neg_sq]
  have hdiff : (d - p.1) ^ 2 + p.2 ^ 2 - s ^ 2 =
      p.1 ^ 2 + p.2 ^ 2 - r ^ 2 + 2 * d * (u - p.1) := by
    rw [← huv]
    linear_combination he
  constructor
  · rintro ⟨h₁, h₂⟩
    rcases lt_or_ge u p.1 with hp | hp
    · exact Or.inl ⟨⟨hp, by nlinarith [sq_nonneg p.2]⟩, h₁⟩
    · exact Or.inr ⟨⟨by linarith, by nlinarith [sq_nonneg p.2]⟩, h₂⟩
  · rintro (⟨⟨hp, _⟩, h₁⟩ | ⟨⟨hp, _⟩, h₂⟩)
    · exact ⟨h₁, by linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 2 * d) (sub_neg.mpr hp)]⟩
    · have hp' : 0 ≤ u - p.1 := by linarith
      exact ⟨by linarith [mul_nonneg (by positivity : 0 ≤ 2 * d) hp'], h₂⟩

private theorem disjoint_caps {d r s u v : ℝ} (huv : u + v = d) :
    Disjoint (cap r (Ioc u r)) (halfTurn d ⁻¹' cap s (Icc v s)) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hp' := (mem_cap.mp hp).1.1
  have hq' : v ≤ d - p.1 := (mem_cap.mp (mem_preimage.mp hq)).1.1
  linarith

/-- Area of two intersecting disks when their common chord meets the segment
between the centers. Its half-length is `h`, and the distances of the centers
to the chord are `u` and `v`. -/
theorem volumeReal_ball_inter_ball_of_chord (x y : E) {r s u v h : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hd : 0 < dist x y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hh : 0 ≤ h) (huv : u + v = dist x y)
    (he₁ : u ^ 2 + h ^ 2 = r ^ 2) (he₂ : v ^ 2 + h ^ 2 = s ^ 2) :
    volume.real (ball x r ∩ ball y s) =
      r ^ 2 * arccos (u / r) + s ^ 2 * arccos (v / s) - dist x y * h := by
  have hur : u ≤ r := by nlinarith [sq_nonneg h]
  have hvs : v ≤ s := by nlinarith [sq_nonneg h]
  obtain ⟨T, hT, hdist⟩ := exists_coordinates x y
  have he : r ^ 2 - u ^ 2 = s ^ 2 - v ^ 2 := by linarith
  have hpre : ball x r ∩ ball y s =
      T ⁻¹' (cap r (Ioc u r) ∪ halfTurn (dist x y) ⁻¹' cap s (Icc v s)) := by
    ext z
    rw [mem_preimage, ← mem_lens hd hr hs huv he, (hdist z).1, (hdist z).2,
      sq_lt_sq₀ dist_nonneg hr.le, sq_lt_sq₀ dist_nonneg hs.le]
    rfl
  have hm₁ := measurableSet_cap r (measurableSet_Ioc (a := u) (b := r))
  have hm₂ := measurableSet_cap s (measurableSet_Icc (a := v) (b := s))
  have hU := halfTurn_preserving (dist x y)
  have hm := hU.measurable hm₂
  rw [measureReal_def, hpre, hT.measure_preimage (hm₁.union hm).nullMeasurableSet,
    measure_union (disjoint_caps huv) hm, hU.measure_preimage hm₂.nullMeasurableSet,
    volume_cap hur (I := Ioc u r) measurableSet_Ioc (ae_of_all _ fun _ => Iff.rfl),
    volume_cap hvs measurableSet_Icc Ioc_ae_eq_Icc.symm,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg_of_forall hur (fun x => by positivity)),
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg_of_forall hvs (fun x => by positivity)),
    cap_integral hr hu hh he₁, cap_integral hs hv hh he₂, ← huv]
  ring

/-- Open disks also have zero overlap at external tangency. -/
theorem volumeReal_ball_inter_ball_eq_zero (x y : E) {r s : ℝ}
    (hd : r + s ≤ dist x y) : volume.real (ball x r ∩ ball y s) = 0 := by
  have hdisj : Disjoint (ball x r) (ball y s) := by
    refine Set.disjoint_left.mpr fun z hx hy => ?_
    have h₁ := mem_ball.mp hx
    have h₂ := mem_ball.mp hy
    linarith [dist_triangle x z y, dist_comm x z]
  rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, measureReal_empty]

private theorem cap_angle {r u h : ℝ} (hr : 0 < r) (hu : 0 < u) (hh : 0 ≤ h)
    (he : u ^ 2 + h ^ 2 = r ^ 2) :
    arccos (u / r) = arctan (h / u) := by
  rw [arccos_eq_arctan (div_pos hu hr), normalized_height hr hh he,
    div_div_div_cancel_right₀ hr.ne']

/-- Part IV. The overlap function is valid from distance one half onwards,
including the region where the two open disks are disjoint. In the overlap
case the paper's `a, b, c` are the chord parameters `u, v, h` scaled by `2 * d`.
Thus the two triangles together have area `d * h = c / 2`. -/
theorem volumeReal_ball_inter_ball_eq_lens (x y : E) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1 / 2) (hd : 1 / 2 ≤ dist x y) :
    volume.real (ball x (1 / 2) ∩ ball y s) = Lens.F s (dist x y) := by
  set d := dist x y
  rcases lt_or_ge d (1 / 2 + s) with hd' | hd'
  · have hd₀ : 0 < d := by linarith
    have hr : (0 : ℝ) < 1 / 2 := by norm_num
    have hden : 0 < 2 * d := by positivity
    have hu := div_pos (Lens.a_pos hs hs' hd) hden
    have hv := div_pos (Lens.b_pos hs hd) hden
    have hh := (div_pos (Lens.c_pos hs hs' hd hd') hden).le
    have huv : Lens.a s d / (2 * d) + Lens.b s d / (2 * d) = d := by
      unfold Lens.a Lens.b
      field_simp
      ring
    have he₁ : (Lens.a s d / (2 * d)) ^ 2 + (Lens.c s d / (2 * d)) ^ 2 =
        (1 / 2 : ℝ) ^ 2 := by
      field_simp
      rw [Lens.c_sq hs hs' hd hd']
      ring
    have he₂ : (Lens.b s d / (2 * d)) ^ 2 + (Lens.c s d / (2 * d)) ^ 2 = s ^ 2 := by
      field_simp
      rw [Lens.c_sq hs hs' hd hd']
      unfold Lens.a Lens.b
      ring
    rw [Lens.F_overlap hd hd',
      volumeReal_ball_inter_ball_of_chord x y hr hs hd₀ hu.le hv.le hh huv he₁ he₂,
      cap_angle hr hu hh he₁, cap_angle hs hv hh he₂,
      div_div_div_cancel_right₀ hden.ne', div_div_div_cancel_right₀ hden.ne']
    change (1 / 2 : ℝ) ^ 2 * Lens.alpha s d + s ^ 2 * Lens.beta s d -
      d * (Lens.c s d / (2 * d)) = Lens.area s d
    unfold Lens.area
    field_simp
    ring
  · rw [Lens.F_no_overlap hd', volumeReal_ball_inter_ball_eq_zero x y hd']

private theorem midpoint_height {d r : ℝ} (hd : 0 < d) (hd' : d ≤ 2 * r) :
    (d / 2) ^ 2 + (√(4 * r ^ 2 - d ^ 2) / 2) ^ 2 = r ^ 2 := by
  have h : 0 ≤ 4 * r ^ 2 - d ^ 2 := by nlinarith
  rw [div_pow, div_pow, sq_sqrt h]
  ring

/-- Equal radii. The chord lies on the perpendicular bisector. -/
theorem volumeReal_ball_inter_ball_eq_arccos (x y : E) {r : ℝ}
    (hd : 0 < dist x y) (hd' : dist x y ≤ 2 * r) :
    volume.real (ball x r ∩ ball y r) =
      2 * r ^ 2 * arccos (dist x y / (2 * r)) -
      dist x y * √(4 * r ^ 2 - dist x y ^ 2) / 2 := by
  have hr : 0 < r := by linarith
  have hu := (half_pos hd).le
  have he := midpoint_height hd hd'
  rw [volumeReal_ball_inter_ball_of_chord x y hr hr hd hu hu (by positivity)
    (add_halves _) he he, div_div]
  ring

/-- Equal-radius formula used for the upper bound in the third test of Part IV. -/
theorem volumeReal_ball_inter_ball_eq_arctan (x y : E) {r : ℝ}
    (hd : 0 < dist x y) (hd' : dist x y ≤ 2 * r) :
    volume.real (ball x r ∩ ball y r) =
      2 * r ^ 2 * arctan (√(4 * r ^ 2 - dist x y ^ 2) / dist x y) -
      dist x y * √(4 * r ^ 2 - dist x y ^ 2) / 2 := by
  have hr : 0 < r := by linarith
  have hangle := cap_angle hr (half_pos hd) (by positivity) (midpoint_height hd hd')
  rw [div_div, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)] at hangle
  rw [volumeReal_ball_inter_ball_eq_arccos x y hd hd', hangle]

/-- Part II, equation (5). The origin is excluded because `Radial.F` is
extended by zero there. The outer endpoint and all larger distances are included. -/
theorem volumeReal_ball_inter_ball_eq_radial (x y : E) (hd : 0 < dist x y) :
    volume.real (ball x (1 / 2) ∩ ball y (1 / 2)) = Radial.F (dist x y) := by
  rcases lt_or_ge (dist x y) 1 with hd' | hd'
  · rw [Radial.F_eq hd hd', volumeReal_ball_inter_ball_eq_arccos x y hd (by linarith)]
    norm_num
    ring
  · rw [Radial.F_eq_zero hd', volumeReal_ball_inter_ball_eq_zero x y (by linarith)]

end MarkedGaps.DiskArea
