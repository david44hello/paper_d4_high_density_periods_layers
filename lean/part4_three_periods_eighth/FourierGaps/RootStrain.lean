-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.SampleMean
public import FourierGaps.SampleError
public import FourierGaps.SampleQuadratics
public import FourierGaps.SampleScale
public import FourierGaps.RootMatch
public import FourierGaps.DefectSites

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical InnerProductSpace

variable {X : Config} {θ : ℝ}

private theorem root_strain_card : roots4.card = 24 := by
  rw [roots4, Finset.card_map, Finset.card_attach, card_d4Shell_one]

private theorem root_strain_theta_sq (A : Atlas X θ) : θ ^ 2 ≤ 1 := by
  have hθ : θ ≤ 1 := A.small.trans (by norm_num)
  simpa only [one_pow] using pow_le_pow_left₀ A.pos.le hθ 2

private def rootQuadratic (A : Atlas X θ) (P : Presentation X)
    (p : Sample P) : ℝ :=
  ∑ v ∈ roots4, ⟪v.val, A.obs P p v⟫_ℝ ^ 2

private def rootWeight (X : Config) (θ : ℝ) (i : X.Site) : ℝ :=
  if X.Visible θ i then X.strainAt i else 0

private theorem root_obs_bounds (A : Atlas X θ) (P : Presentation X)
    (p : Sample P) (v : L) (hv : v ∈ roots4) :
    ‖A.obs P p v‖ ≤ sampleError P θ 2 p ∧
      |⟪v.val, A.obs P p v⟫_ℝ| ≤ 2 * sampleError P θ 2 p := by
  have hv2 : ‖v.val‖ ≤ 2 := by
    unfold roots4 at hv
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hv
    exact root_small (rootVec r) (rootVec_mem r)
  have hu := A.obs_bound (R := 2) P p (by norm_num) (v := v) hv2
  exact ⟨hu, (abs_real_inner_le_norm v.val (A.obs P p v)).trans
    (mul_le_mul hv2 hu (norm_nonneg _) (by norm_num))⟩

private theorem root_quadratic_bound (A : Atlas X θ) (P : Presentation X)
    (p : Sample P) :
    |rootQuadratic A P p| ≤ 96 * sampleError P θ 2 p ^ 2 := by
  have hq : 0 ≤ rootQuadratic A P p := by
    unfold rootQuadratic
    exact Finset.sum_nonneg fun v _ => sq_nonneg _
  rw [abs_of_nonneg hq, rootQuadratic]
  calc
    _ ≤ ∑ _v ∈ roots4, (2 * sampleError P θ 2 p) ^ 2 := by
      refine Finset.sum_le_sum fun v hv => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (root_obs_bounds A P p v hv).2 2
    _ = _ := by
      rw [Finset.sum_const, root_strain_card, nsmul_eq_mul]
      push_cast
      ring

-- The remainder in the squared distance error is cubic in the displacement.
private theorem root_term_remainder (v u : E4) (d : ℝ)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hu : ‖u‖ ≤ d)
    (hi : |⟪v, u⟫_ℝ| ≤ 2 * d) :
    |4 * ⟪v, u⟫_ℝ ^ 2 - (‖v + u‖ ^ 2 - ‖v‖ ^ 2) ^ 2| ≤
      9 * d ^ 3 := by
  have hu2 : ‖u‖ ^ 2 ≤ d ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg u) hu 2
  have hd2 : d ^ 2 ≤ d := by
    rw [pow_two]
    exact mul_le_of_le_one_right hd hd1
  have hlin : |4 * ⟪v, u⟫_ℝ + ‖u‖ ^ 2| ≤ 9 * d := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (sq_nonneg ‖u‖)]
    linarith only [hi, hu2, hd2]
  have he :
      4 * ⟪v, u⟫_ℝ ^ 2 - (‖v + u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 =
        -((4 * ⟪v, u⟫_ℝ + ‖u‖ ^ 2) * ‖u‖ ^ 2) := by
    rw [norm_add_sq_real v u]
    ring
  rw [he, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖u‖)]
  calc
    _ ≤ 9 * d * d ^ 2 :=
      mul_le_mul hlin hu2 (sq_nonneg _) (by positivity)
    _ = _ := by ring

private theorem root_reliable_estimate (A : Atlas X θ) (P : Presentation X)
    (hd : X.HalfDensity) (p : Sample P)
    (hr : X.Reliable θ 2 (P.label (p.1, 0))) :
    |4 * rootQuadratic A P p - X.strainAt (P.label (p.1, 0))| ≤
      216 * sampleError P θ 2 p ^ 3 := by
  have hm :
      (∑ v ∈ roots4, (‖v.val + A.obs P p v‖ ^ 2 - ‖v.val‖ ^ 2) ^ 2) =
        X.strainAt (P.label (p.1, 0)) :=
    A.root_match hd hr p.2
  have hd0 := sampleError_nonneg (P := P) (R := 2) A.pos p
  have hd1 := sampleError_le (P := P) (R := 2) A.pos p
  rw [← hm, rootQuadratic, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ roots4, 9 * sampleError P θ 2 p ^ 3 := by
      refine Finset.sum_le_sum fun v hv => ?_
      obtain ⟨hu, hi⟩ := root_obs_bounds A P p v hv
      exact root_term_remainder v.val (A.obs P p v)
        (sampleError P θ 2 p) hd0 hd1 hu hi
    _ = _ := by
      rw [Finset.sum_const, root_strain_card, nsmul_eq_mul]
      push_cast
      ring

private theorem root_weight_bound (A : Atlas X θ) (i : X.Site) :
    |rootWeight X θ i| ≤ 1536 := by
  unfold rootWeight
  by_cases hv : X.Visible θ i
  · rw [ite_eq_left hv, abs_of_nonneg (X.strainAt_nonneg i)]
    obtain ⟨t, ht, hg⟩ := hv
    have h := star_strain_bound (X := X) A.pos
      (A.small.trans (by norm_num)) i t ht hg
    linarith only [h, root_strain_theta_sq A]
  · rw [ite_eq_right hv, abs_zero]
    norm_num

-- A failed match has sample error one, which also pays for the visible strain.
private theorem root_point_estimate (A : Atlas X θ) (P : Presentation X)
    (hd : X.HalfDensity) (p : Sample P) :
    |4 * rootQuadratic A P p - rootWeight X θ (P.label (p.1, 0))| ≤
      2000 * sampleError P θ 2 p ^ 3 := by
  by_cases hr : X.Reliable θ 2 (P.label (p.1, 0))
  · have hv := hr.1.visible (by norm_num)
    rw [rootWeight, ite_eq_left hv]
    refine (root_reliable_estimate A P hd p hr).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num)
      (pow_nonneg (sampleError_nonneg (P := P) (R := 2) A.pos p) 3)
  · have he : sampleError P θ 2 p = 1 := by
      rw [sampleError, ite_eq_right hr]
    have hq := root_quadratic_bound A P p
    rw [he, one_pow, mul_one] at hq
    have hw := root_weight_bound A (P.label (p.1, 0))
    rw [he, one_pow, mul_one, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_neg]
    linarith only [hq, hw]

private theorem root_mean_estimate (A : Atlas X θ) (P : Presentation X)
    (hd : X.HalfDensity) :
    |4 * expectation P (rootQuadratic A P) - P.strain θ| ≤
      2000 * (10 ^ 72 * 2 ^ 12 * (θ * P.strain θ + P.badMass θ)) +
        3072 * P.badMass θ := by
  have hm := expectation_diff (P := P)
    (f := fun p => 4 * rootQuadratic A P p)
    (g := fun p => rootWeight X θ (P.label (p.1, 0)))
    (z := fun p => 2000 * sampleError P θ 2 p ^ 3)
    (root_point_estimate A P hd)
  rw [expectation_mul P 4 (rootQuadratic A P),
    expectation_site P (rootWeight X θ),
    expectation_mul P 2000 (fun p => sampleError P θ 2 p ^ 3)] at hm
  have hc := sampleError_cube (R := 2) P hd A.pos A.small (by norm_num)
  have hv :
      P.strain θ ≤ P.siteMean (rootWeight X θ) ∧
      P.siteMean (rootWeight X θ) ≤
        P.strain θ + 3072 * θ ^ 2 * P.badMass θ :=
    P.visible_strain hd A.pos (A.small.trans (by norm_num))
  have hw : |P.siteMean (rootWeight X θ) - P.strain θ| ≤
      3072 * P.badMass θ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]
    have hθb := mul_le_mul_of_nonneg_right
      (root_strain_theta_sq A) (P.badMass_nonneg θ)
    linarith only [hv.2, hθb]
  refine (abs_sub_le (4 * expectation P (rootQuadratic A P))
    (P.siteMean (rootWeight X θ)) (P.strain θ)).trans ?_
  exact add_le_add
    (hm.trans (mul_le_mul_of_nonneg_left hc (by norm_num))) hw

private theorem root_longRoots_sample (A : Atlas X θ) (P : Presentation X) :
    longRoots (A.field P) =
      (P.strain θ + P.badMass θ)⁻¹ * expectation P (rootQuadratic A P) := by
  have he : expectation P (rootQuadratic A P) =
      ∑ v ∈ roots4, expectation P
        (fun p => ⟪v.val, A.obs P p v⟫_ℝ ^ 2) :=
    expectation_sum P roots4
      (fun (v : L) (p : Sample P) => ⟪v.val, A.obs P p v⟫_ℝ ^ 2)
  rw [longRoots, he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => A.longSq_sample P v

-- Multiplying back by strain keeps the identity valid at zero strain.
private theorem root_strain_split (s l q : ℝ) (hs : 0 ≤ s) :
    s * |4 * l - 1| ≤ 4 * |s * l - q| + |4 * q - s| := by
  have he : s * (4 * l - 1) = 4 * (s * l - q) + (4 * q - s) := by
    ring
  calc
    s * |4 * l - 1| = |4 * (s * l - q) + (4 * q - s)| := by
      rw [← he, abs_mul, abs_of_nonneg hs]
    _ ≤ |4 * (s * l - q)| + |4 * q - s| := abs_add_le _ _
    _ = _ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]

theorem Atlas.root_strain (A : Atlas X θ) (P : Presentation X) (hd : X.HalfDensity) :
    P.strain θ * |4 * longRoots (A.field P) - 1| ≤
      10 ^ 90 * (θ * P.strain θ + P.badMass θ) := by
  have hscale := sample_scale_cost (R := 2) P hd A.pos A.small (by norm_num)
    (rootQuadratic A P) (K := 96) (by norm_num) (root_quadratic_bound A P)
  rw [← root_longRoots_sample A P] at hscale
  have hmean := root_mean_estimate A P hd
  have hs := P.strain_nonneg θ
  have hb := P.badMass_nonneg θ
  have ht := mul_nonneg A.pos.le hs
  refine (root_strain_split (P.strain θ) (longRoots (A.field P))
    (expectation P (rootQuadratic A P)) hs).trans ?_
  refine (add_le_add
    (mul_le_mul_of_nonneg_left hscale (by norm_num : (0 : ℝ) ≤ 4))
    hmean).trans ?_
  linarith only [hb, ht]

end FourierGaps
