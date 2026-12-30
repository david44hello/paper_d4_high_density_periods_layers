-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rotations.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Part IV.4: Small angle analytic estimates for `x = y < z` (`0 ≤ e ≤ 0.30`)
Version 1.00. Proves the bootstrap bounds `a < 0.01`, `h > 0.70`, `e > 0`, slack
`δ ≤ 0.37 e⁴`, sector geometry slack `|ξ - s| < h`, derivative bound `-L'(r) > 1.2`
on `[0.70, 0.765]`, and the three-interval contradiction `20 e³ F_{0.20, 0.20}(e) < 0.021`.
-/

@[expose] public section
noncomputable section

namespace RotationsPlanar.PartIVSmallAngle

open Real RotationsPlanar
open scoped InnerProductSpace

private lemma sin_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t := by
  have hmono : MonotoneOn (fun x : ℝ => x - Real.sin x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x _
      have hd : HasDerivAt (fun x : ℝ => x - Real.sin x) (1 - Real.cos x) x :=
        (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
      rw [hd.deriv]; linarith [Real.cos_le_one x]
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp at h0; linarith

private lemma one_sub_sq_div_two_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 ≤ Real.cos t := by
  have hmono : MonotoneOn (fun x : ℝ => Real.cos x - (1 - x ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      have hd : HasDerivAt (fun x : ℝ => Real.cos x - (1 - x ^ 2 / 2)) (-Real.sin x + x) x := by
        have h2 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x ^ 2 / 2) (0 - 2 * x ^ 1 / 2) x :=
          (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)
        convert (Real.hasDerivAt_cos x).sub h2 using 1; ring
      rw [hd.deriv]; linarith [sin_le_self_of_nonneg hx']
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp at h0; linarith

private lemma sub_cube_div_six_le_sin {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ Real.sin t := by
  have hmono : MonotoneOn (fun x : ℝ => Real.sin x - (x - x ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      have hd : HasDerivAt (fun x : ℝ => Real.sin x - (x - x ^ 3 / 6))
          (Real.cos x - (1 - x ^ 2 / 2)) x := by
        have h2 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - 3 * x ^ 2 / 6) x :=
          (hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)
        convert (Real.hasDerivAt_sin x).sub h2 using 1; ring
      rw [hd.deriv]; linarith [one_sub_sq_div_two_le_cos hx']
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp at h0; linarith

private lemma cos_le_quartic {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have hmono : MonotoneOn (fun x : ℝ => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      have hd : HasDerivAt (fun x : ℝ => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
          (Real.sin x - (x - x ^ 3 / 6)) x := by
        have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x ^ 2 / 2 + x ^ 4 / 24)
            (0 - 2 * x ^ 1 / 2 + 4 * x ^ 3 / 24) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
            ((hasDerivAt_pow 4 x).div_const 24)
        convert h1.sub (Real.hasDerivAt_cos x) using 1; ring
      rw [hd.deriv]; linarith [sub_cube_div_six_le_sin hx']
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp at h0; linarith

private lemma sin_le_quintic {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have hmono : MonotoneOn (fun x : ℝ => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      have hd : HasDerivAt (fun x : ℝ => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
          ((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) x := by
        have h1 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6 + x ^ 5 / 120)
            (1 - 3 * x ^ 2 / 6 + 5 * x ^ 4 / 120) x :=
          ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
            ((hasDerivAt_pow 5 x).div_const 120)
        convert h1.sub (Real.hasDerivAt_sin x) using 1; ring
      rw [hd.deriv]; linarith [cos_le_quartic hx']
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp at h0; linarith

private lemma cos_ge_sextic {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  have hmono : MonotoneOn (fun x : ℝ => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      have hd : HasDerivAt (fun x : ℝ => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
          ((x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) x := by
        have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)
            (0 - 2 * x ^ 1 / 2 + 4 * x ^ 3 / 24 - 6 * x ^ 5 / 720) x :=
          (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
            ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)
        convert (Real.hasDerivAt_cos x).sub h1 using 1; ring
      rw [hd.deriv]; linarith [sin_le_quintic hx']
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp at h0; linarith

private lemma arcsin_le_cubic {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 20 / 100) :
    Real.arcsin t ≤ t + (177 / 1000 : ℝ) * t ^ 3 := by
  have hmono : MonotoneOn (fun x : ℝ => x + (177 / 1000 : ℝ) * x ^ 3 - Real.arcsin x)
      (Set.Icc 0 (20 / 100)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (20 / 100))
    · apply Continuous.continuousOn; fun_prop
    · intro x hx
      rw [interior_Icc] at hx
      have h1 : HasDerivAt (fun x : ℝ => x + (177 / 1000 : ℝ) * x ^ 3)
          (1 + (177 / 1000 : ℝ) * (3 * x ^ 2)) x :=
        (hasDerivAt_id x).add ((hasDerivAt_pow 3 x).const_mul _)
      have h2 := Real.hasDerivAt_arcsin (x := x) (by linarith [hx.1]) (by linarith [hx.2])
      exact (h1.fun_sub h2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h1 : HasDerivAt (fun x : ℝ => x + (177 / 1000 : ℝ) * x ^ 3)
          (1 + (177 / 1000 : ℝ) * (3 * x ^ 2)) x :=
        (hasDerivAt_id x).add ((hasDerivAt_pow 3 x).const_mul _)
      have h2 := Real.hasDerivAt_arcsin (x := x) (by linarith [hx.1]) (by linarith [hx.2])
      rw [(h1.fun_sub h2).deriv]
      have hsq_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hsq_pos
      have hge1 : 1 ≤ (1 + (531 / 1000 : ℝ) * x ^ 2) ^ 2 * (1 - x ^ 2) := by
        have hx2 : x ^ 2 ≤ (20 / 100 : ℝ) ^ 2 := by nlinarith only [hx.1, hx.2]
        have hx4 : x ^ 4 ≤ (20 / 100 : ℝ) ^ 2 * x ^ 2 := by nlinarith only [hx2, sq_nonneg x]
        have hx6 : x ^ 6 ≤ (20 / 100 : ℝ) ^ 2 * x ^ 4 := by nlinarith only [hx2, sq_nonneg (x ^ 2)]
        nlinarith only [hx2, hx4, hx6, sq_nonneg x]
      have hprod : 1 ≤ (1 + (531 / 1000 : ℝ) * x ^ 2) * Real.sqrt (1 - x ^ 2) := by
        have hpos1 : 0 < 1 + (531 / 1000 : ℝ) * x ^ 2 := by positivity
        have hsq : 1 ^ 2 ≤ ((1 + (531 / 1000 : ℝ) * x ^ 2) * Real.sqrt (1 - x ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hsq_pos.le]; linarith [hge1]
        nlinarith [hsq, mul_pos hpos1 hrt_pos]
      have hinv : (Real.sqrt (1 - x ^ 2))⁻¹ ≤ 1 + (531 / 1000 : ℝ) * x ^ 2 := by
        rw [inv_le_iff_one_le_mul₀' hrt_pos]; linarith [hprod]
      rw [one_div]; linarith only [hinv]
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  simp at h0; linarith

private lemma sin_sub_mul_cos_lower {u : ℝ} (hu : 0 ≤ u) :
    u ^ 3 / 3 - u ^ 5 / 30 ≤ Real.sin u - u * Real.cos u := by
  have hmono : MonotoneOn (fun x : ℝ => (Real.sin x - x * Real.cos x) - (x ^ 3 / 3 - x ^ 5 / 30))
      (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      have hd : HasDerivAt (fun x : ℝ => (Real.sin x - x * Real.cos x) - (x ^ 3 / 3 - x ^ 5 / 30))
          (x * (Real.sin x - (x - x ^ 3 / 6))) x := by
        have h1 := (Real.hasDerivAt_sin x).fun_sub ((hasDerivAt_id x).fun_mul (Real.hasDerivAt_cos x))
        have h2 := ((hasDerivAt_pow 3 x).div_const 3).fun_sub ((hasDerivAt_pow 5 x).div_const 30)
        have h3 : HasDerivAt (fun x : ℝ => (Real.sin x - x * Real.cos x) - (x ^ 3 / 3 - x ^ 5 / 30))
            ((Real.cos x - (1 * Real.cos x + x * -Real.sin x)) - (3 * x ^ 2 / 3 - 5 * x ^ 4 / 30)) x :=
          h1.fun_sub h2
        convert h3 using 1; ring
      rw [hd.deriv]
      exact mul_nonneg hx' (sub_nonneg.mpr (sub_cube_div_six_le_sin hx'))
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  simp at h0; linarith

private lemma hasDerivAt_sqrt_pos {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hpos : 0 < f x) :
    HasDerivAt (fun t => Real.sqrt (f t)) (f' / (2 * Real.sqrt (f x))) x := by
  have hrp : HasDerivAt (fun t => (f t) ^ (1 / 2 : ℝ))
      (f' * (1 / 2 : ℝ) * (f x) ^ ((1 / 2 : ℝ) - 1)) x :=
    hf.rpow_const (Or.inl hpos.ne')
  convert hrp using 1
  · funext t; exact Real.sqrt_eq_rpow (f t)
  · have hrt : Real.sqrt (f x) = (f x) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (f x)
    have hneg : (f x) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (f x))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le, hrt]
    rw [hneg]; ring

private lemma lens_aux_antitone_unit :
    AntitoneOn (fun t : ℝ => Real.arccos t - t * Real.sqrt (1 - t ^ 2)) (Set.Icc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
  · apply Continuous.continuousOn; fun_prop
  · intro x hx
    rw [interior_Icc] at hx
    have h1x_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hd1 := Real.hasDerivAt_arccos (by linarith [hx.1]) hx.2.ne
    have hd2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; ring
    exact (hd1.fun_sub ((hasDerivAt_id x).fun_mul (hasDerivAt_sqrt_pos hd2 h1x_pos))).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have h1x_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x_pos
    have hd1 := Real.hasDerivAt_arccos (by linarith [hx.1]) hx.2.ne
    have hd2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; ring
    have hd_all : HasDerivAt (fun t : ℝ => Real.arccos t - t * Real.sqrt (1 - t ^ 2))
        (-(1 / Real.sqrt (1 - x ^ 2)) -
          (1 * Real.sqrt (1 - x ^ 2) + x * (-2 * x / (2 * Real.sqrt (1 - x ^ 2))))) x :=
      hd1.fun_sub ((hasDerivAt_id x).fun_mul (hasDerivAt_sqrt_pos hd2 h1x_pos))
    rw [hd_all.deriv]
    have hval : -(1 / Real.sqrt (1 - x ^ 2)) -
        (1 * Real.sqrt (1 - x ^ 2) + x * (-2 * x / (2 * Real.sqrt (1 - x ^ 2)))) =
        -2 * Real.sqrt (1 - x ^ 2) := by
      have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x_pos.le
      field_simp [hsq_pos.ne']
      nlinarith [hsq]
    rw [hval]; linarith [hsq_pos]

/-- Bootstrap parameter bounds in Part IV.4: for `1/2 < x < z ≤ 2x`, `√3/2 ≤ u ≤ 1`,
`u⁻² = 4x² - (2x - z)²`, `π/2 - lensRatio(√(1-x)) ≤ u`, and `e = √(max 0 (1 - z)) ≤ 0.30`,
we have `e > 0`, `x - 1/2 < 0.01`, `√(1 - x) > 0.70`, and
`δ = lensRatio(√(1 - x)) - (π/2 - u) ≤ 0.37 e⁴`. -/
theorem partIV_small_angle_bootstrap
    (x z u : ℝ)
    (hx_lo : 1 / 2 < x) (hxz : x < z) (hz_le : z ≤ 2 * x)
    (hu_lo : Real.sqrt 3 / 2 ≤ u) (hu_hi : u ≤ 1)
    (hdet : u ^ (-2 : ℤ) = 4 * x ^ 2 - (2 * x - z) ^ 2)
    (hlens : Real.pi / 2 - lensRatio (Real.sqrt (1 - x)) ≤ u)
    (he_hi : Real.sqrt (max 0 (1 - z)) ≤ 30 / 100) :
    let h := Real.sqrt (1 - x)
    let e := Real.sqrt (max 0 (1 - z))
    0 < e ∧ x - 1 / 2 < 1 / 100 ∧ 70 / 100 < h ∧
      h + (19 / 100) * e < 765 / 1000 ∧
      lensRatio h - (Real.pi / 2 - u) ≤ (37 / 100) * e ^ 4 := by
  intro h e
  set a : ℝ := x - 1 / 2 with ha_def
  have ha_pos : 0 < a := by linarith [ha_def, hx_lo]
  have he_nn : 0 ≤ e := Real.sqrt_nonneg _
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
  have hdet_inv : u ^ (-2 : ℤ) = (u ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  have hdet_le43 : (u ^ 2)⁻¹ ≤ 4 / 3 := by
    have hsq : 3 / 4 ≤ u ^ 2 := by
      have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      nlinarith only [hu_lo, Real.sqrt_nonneg 3, h3]
    rw [← one_div, div_le_iff₀ (sq_pos_of_pos hu_pos)]
    nlinarith only [hsq]
  -- Determinant lower bound `u⁻² ≥ 1 + 4a(1 - e²) - e⁴`
  have he_sq : e ^ 2 = max 0 (1 - z) := Real.sq_sqrt (le_max_left _ _)
  have hdet_ge : 1 + 4 * a * (1 - e ^ 2) - e ^ 4 ≤ (u ^ 2)⁻¹ := by
    rw [← hdet_inv, hdet]
    by_cases hz1 : z ≤ 1
    · have he2 : e ^ 2 = 1 - z := by rw [he_sq, max_eq_right (by linarith)]
      have hz_eq : z = 1 - e ^ 2 := by linarith [he2]
      have hx_eq : x = 1 / 2 + a := by linarith [ha_def]
      rw [hz_eq, hx_eq]; ring_nf; rfl
    · push Not at hz1
      have he2 : e ^ 2 = 0 := by rw [he_sq, max_eq_left (by linarith)]
      have he4 : e ^ 4 = 0 := by rw [show e ^ 4 = (e ^ 2) ^ 2 by ring, he2]; ring
      rw [he2, he4]
      have hx_eq : x = 1 / 2 + a := by linarith [ha_def]
      rw [hx_eq]
      nlinarith only [hz1, hz_le, ha_pos, hx_eq]
  have he2_le : e ^ 2 ≤ 9 / 100 := by nlinarith only [he_nn, he_hi]
  have he4_le : e ^ 4 ≤ 81 / 10000 := by nlinarith only [he2_le, sq_nonneg e]
  -- Step 1: `a < 1 / 10`
  have ha_lt10 : a < 1 / 10 := by
    nlinarith only [hdet_ge, hdet_le43, ha_pos, he2_le, he4_le]
  -- Step 2: `1 - 1.33 a ≤ π/2 - lensRatio h ≤ u`
  have hh_sq : h ^ 2 = 1 - x := Real.sq_sqrt (by linarith only [ha_def, ha_lt10])
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by linarith only [ha_def, ha_lt10])
  have hh_lt1 : h < 1 := by nlinarith only [hh_sq, hh_pos, hx_lo]
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlens_lower : 1 - (133 / 100 : ℝ) * a ≤ Real.pi / 2 - lensRatio h := by
    set θ : ℝ := Real.arccos h with hθ_def
    have hcosθ : Real.cos θ = h := Real.cos_arccos (by linarith) hh_lt1.le
    have hsinθ : Real.sin θ = Real.sqrt (1 - h ^ 2) := Real.sin_arccos h
    have hθ_pos : 0 < θ := by
      rw [hθ_def, Real.arccos_pos]; exact hh_lt1
    have hθ_lt : θ < Real.pi / 2 := by
      rw [hθ_def]; exact Real.arccos_lt_pi_div_two.mpr hh_pos
    have h2θ_eq : 2 * θ = Real.pi / 2 + Real.arcsin (2 * a) := by
      have h2a_le : 2 * a ≤ 1 := by linarith only [ha_lt10]
      have h2a_ge : -1 ≤ 2 * a := by linarith only [ha_pos]
      have hcos_lhs : Real.cos (2 * θ) = -(2 * a) := by
        rw [Real.cos_two_mul, hcosθ, hh_sq]; linarith only [ha_def]
      have hcos_rhs : Real.cos (Real.pi / 2 + Real.arcsin (2 * a)) = -(2 * a) := by
        rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul,
          zero_sub, Real.sin_arcsin h2a_ge h2a_le]
      have hmem1 : 2 * θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
      have hmem2 : Real.pi / 2 + Real.arcsin (2 * a) ∈ Set.Icc (0 : ℝ) Real.pi := by
        have h1 := Real.arcsin_nonneg.mpr (by linarith only [ha_pos] : (0 : ℝ) ≤ 2 * a)
        have h2 := Real.arcsin_le_pi_div_two (2 * a)
        exact ⟨by linarith [Real.pi_pos], by linarith⟩
      exact Real.strictAntiOn_cos.injOn hmem1 hmem2 (hcos_lhs.trans hcos_rhs.symm)
    have hsin2θ : Real.sin (2 * θ) = Real.sqrt (1 - 4 * a ^ 2) := by
      rw [Real.sin_two_mul, hsinθ, hcosθ]
      have h1 : 0 ≤ 2 * Real.sqrt (1 - h ^ 2) * h := by positivity
      have hsq : (2 * Real.sqrt (1 - h ^ 2) * h) ^ 2 = 1 - 4 * a ^ 2 := by
        have h1h : 0 ≤ 1 - h ^ 2 := by nlinarith only [hh_sq, ha_def, ha_pos]
        calc (2 * Real.sqrt (1 - h ^ 2) * h) ^ 2
            = 4 * (Real.sqrt (1 - h ^ 2)) ^ 2 * h ^ 2 := by ring
          _ = 4 * (1 - h ^ 2) * h ^ 2 := by rw [Real.sq_sqrt h1h]
          _ = 1 - 4 * a ^ 2 := by rw [hh_sq, ha_def]; ring
      rw [← Real.sqrt_sq h1, hsq]
    have hrew : Real.pi / 2 - lensRatio h =
        Real.pi * Real.sin (2 * θ) / (4 * θ) := by
      unfold lensRatio; rw [← hθ_def]; ring
    rw [hrew, hsin2θ]
    have h4θ_pos : 0 < 4 * θ := by linarith
    rw [le_div_iff₀ h4θ_pos]
    have harcsin_le : Real.arcsin (2 * a) ≤ 2 * a + (142 / 100 : ℝ) * a ^ 3 := by
      have h1 := arcsin_le_cubic (t := 2 * a) (by linarith only [ha_pos]) (by linarith only [ha_lt10])
      have hcub : (177 / 1000 : ℝ) * (2 * a) ^ 3 ≤ (142 / 100 : ℝ) * a ^ 3 := by
        have ha3 : 0 ≤ a ^ 3 := by positivity
        nlinarith only [ha3]
      linarith only [h1, hcub]
    have hsqrt_ge : 1 - (2021 / 1000 : ℝ) * a ^ 2 ≤ Real.sqrt (1 - 4 * a ^ 2) := by
      have hnn : 0 ≤ 1 - (2021 / 1000 : ℝ) * a ^ 2 := by nlinarith only [ha_pos, ha_lt10]
      have hsq : (1 - (2021 / 1000 : ℝ) * a ^ 2) ^ 2 ≤ 1 - 4 * a ^ 2 := by
        have ha2 : a ^ 2 ≤ 1 / 100 := by nlinarith only [ha_pos, ha_lt10]
        nlinarith only [ha2, sq_nonneg a]
      nlinarith only [hsq, hnn, Real.sq_sqrt (by nlinarith only [ha_pos, ha_lt10] : 0 ≤ 1 - 4 * a ^ 2),
        Real.sqrt_nonneg (1 - 4 * a ^ 2)]
    have h4θ_le : 4 * θ ≤ Real.pi + 2 * (2 * a + (142 / 100 : ℝ) * a ^ 3) := by
      linarith only [h2θ_eq, harcsin_le]
    have h133_pos : 0 ≤ 1 - (133 / 100 : ℝ) * a := by linarith only [ha_lt10]
    have h1 : (1 - (133 / 100 : ℝ) * a) * (4 * θ) ≤
        (1 - (133 / 100 : ℝ) * a) * (Real.pi + 4 * a + (284 / 100 : ℝ) * a ^ 3) := by
      nlinarith only [h133_pos, h4θ_le]
    have h2 : (1 - (133 / 100 : ℝ) * a) * (Real.pi + 4 * a + (284 / 100 : ℝ) * a ^ 3) ≤
        Real.pi * (1 - (2021 / 1000 : ℝ) * a ^ 2) := by
      have ha2 : a ^ 2 ≤ 1 / 100 := by nlinarith only [ha_pos, ha_lt10]
      have ha3 : a ^ 3 ≤ a ^ 2 / 10 := by nlinarith only [ha_pos, ha_lt10, sq_nonneg a]
      have ha4 : 0 ≤ a ^ 4 := by positivity
      -- Expand: `π*(1 - 2.021 a²) - (1 - 1.33 a)*(π + 4a + 2.84 a³) = a*(1.33 π - 4) + a²*(5.32 - 2.021 π) - 2.84 a³ + 3.7772 a⁴`
      have hlin : (178 / 1000 : ℝ) * a ≤ a * ((133 / 100 : ℝ) * Real.pi - 4) := by
        nlinarith only [ha_pos, hpi_gt]
      have hquad : -(103 / 100 : ℝ) * a ^ 2 ≤ a ^ 2 * ((532 / 100 : ℝ) - (2021 / 1000 : ℝ) * Real.pi) := by
        nlinarith only [sq_nonneg a, hpi_lt]
      have hrem : 0 ≤ (178 / 1000 : ℝ) * a - (103 / 100 : ℝ) * a ^ 2 - (284 / 100 : ℝ) * a ^ 3 := by
        nlinarith only [ha_pos, ha_lt10, ha2, ha3]
      nlinarith only [hlin, hquad, hrem, ha4]
    have h3 : Real.pi * (1 - (2021 / 1000 : ℝ) * a ^ 2) ≤ Real.pi * Real.sqrt (1 - 4 * a ^ 2) :=
      mul_le_mul_of_nonneg_left hsqrt_ge Real.pi_pos.le
    linarith only [h1, h2, h3]
  have hu_ge_133 : 1 - (133 / 100 : ℝ) * a ≤ u := le_trans hlens_lower hlens
  -- Step 3: bootstrap `a < 0.025`, then `a < 0.01` and `0 < e`
  have hinv_le : (u ^ 2)⁻¹ ≤ ((1 - (133 / 100 : ℝ) * a) ^ 2)⁻¹ := by
    have hpos : 0 < (1 - (133 / 100 : ℝ) * a) ^ 2 := by
      have : 0 < 1 - (133 / 100 : ℝ) * a := by linarith only [ha_lt10]
      positivity
    have hsq : (1 - (133 / 100 : ℝ) * a) ^ 2 ≤ u ^ 2 := by
      have : 0 < 1 - (133 / 100 : ℝ) * a := by linarith only [ha_lt10]
      nlinarith only [hu_ge_133, this]
    exact (inv_le_inv₀ (sq_pos_of_pos hu_pos) hpos).mpr hsq
  have ha_lt025 : a < 25 / 1000 := by
    have h331 : ((1 - (133 / 100 : ℝ) * a) ^ 2)⁻¹ ≤ 1 + (331 / 100 : ℝ) * a := by
      have hpos : 0 < (1 - (133 / 100 : ℝ) * a) ^ 2 := by
        have : 0 < 1 - (133 / 100 : ℝ) * a := by linarith only [ha_lt10]
        positivity
      rw [inv_le_iff_one_le_mul₀' hpos]
      have ha2 : a ^ 2 ≤ (1 / 10 : ℝ) * a := by nlinarith only [ha_pos, ha_lt10]
      nlinarith only [ha_pos, ha_lt10, ha2, sq_nonneg a]
    have h364 : 1 + (364 / 100 : ℝ) * a - e ^ 4 ≤ 1 + (331 / 100 : ℝ) * a := by
      nlinarith only [hdet_ge, hinv_le, h331, ha_pos, he2_le]
    nlinarith only [h364, he4_le]
  have ha_lt001 : a < 1 / 100 := by
    have h281 : ((1 - (133 / 100 : ℝ) * a) ^ 2)⁻¹ ≤ 1 + (281 / 100 : ℝ) * a := by
      have hpos : 0 < (1 - (133 / 100 : ℝ) * a) ^ 2 := by
        have : 0 < 1 - (133 / 100 : ℝ) * a := by linarith only [ha_lt025]
        positivity
      rw [inv_le_iff_one_le_mul₀' hpos]
      have ha2 : a ^ 2 ≤ (25 / 1000 : ℝ) * a := by nlinarith only [ha_pos, ha_lt025]
      nlinarith only [ha_pos, ha_lt025, ha2, sq_nonneg a]
    have h364 : 1 + (364 / 100 : ℝ) * a - e ^ 4 ≤ 1 + (281 / 100 : ℝ) * a := by
      nlinarith only [hdet_ge, hinv_le, h281, ha_pos, he2_le]
    nlinarith only [h364, he4_le]
  have he_pos : 0 < e := by
    by_contra hle
    push Not at hle
    have he0 : e = 0 := le_antisymm hle he_nn
    have h281 : ((1 - (133 / 100 : ℝ) * a) ^ 2)⁻¹ ≤ 1 + (281 / 100 : ℝ) * a := by
      have hpos : 0 < (1 - (133 / 100 : ℝ) * a) ^ 2 := by
        have : 0 < 1 - (133 / 100 : ℝ) * a := by linarith only [ha_lt001]
        positivity
      rw [inv_le_iff_one_le_mul₀' hpos]
      have ha2 : a ^ 2 ≤ (1 / 100 : ℝ) * a := by nlinarith only [ha_pos, ha_lt001]
      nlinarith only [ha_pos, ha_lt001, ha2, sq_nonneg a]
    rw [he0] at hdet_ge
    nlinarith only [hdet_ge, hinv_le, h281, ha_pos]
  have hh_gt70 : 70 / 100 < h := by
    have : (70 / 100 : ℝ) ^ 2 < 1 - x := by linarith only [ha_def, ha_lt001]
    nlinarith only [this, hh_sq, hh_pos]
  have hh_lt7072 : h < 7072 / 10000 := by
    have : 1 - x < (7072 / 10000 : ℝ) ^ 2 := by linarith only [ha_def, ha_pos]
    nlinarith only [this, hh_sq, hh_pos]
  have hH_lt : h + (19 / 100 : ℝ) * e < 765 / 1000 := by
    linarith only [hh_lt7072, he_hi]
  -- Step 4: `δ = lensRatio h - (π/2 - u) ≤ 0.37 e⁴`
  have hdelta : lensRatio h - (Real.pi / 2 - u) ≤ (37 / 100 : ℝ) * e ^ 4 := by
    set q : ℝ := 4 * a * (1 - e ^ 2) - e ^ 4 with hq_def
    have hq_nn : 0 ≤ q := by
      have hinv_ge1 : 1 ≤ (u ^ 2)⁻¹ := by
        rw [← one_div, one_le_div (sq_pos_of_pos hu_pos)]
        nlinarith only [hu_pos, hu_hi]
      have hz1 : z < 1 := by
        by_contra hge; push Not at hge
        have : max (0 : ℝ) (1 - z) = 0 := max_eq_left (by linarith)
        have : e = 0 := by dsimp [e]; rw [this, Real.sqrt_zero]
        linarith only [he_pos, this]
      have he2 : e ^ 2 = 1 - z := by rw [he_sq, max_eq_right (by linarith)]
      have hdet_eq : (u ^ 2)⁻¹ = 1 + q := by
        rw [← hdet_inv, hdet, hq_def]
        have hz_eq : z = 1 - e ^ 2 := by linarith [he2]
        have hx_eq : x = 1 / 2 + a := by linarith [ha_def]
        rw [hz_eq, hx_eq]; ring
      linarith only [hinv_ge1, hdet_eq]
    have hq_le : q ≤ 4 / 100 := by
      nlinarith only [hq_def, ha_pos, ha_lt001, sq_nonneg e, sq_nonneg (e ^ 2)]
    have hu_le_lin : u ≤ 1 - (485 / 1000 : ℝ) * q := by
      have hrhs_pos : 0 < 1 - (485 / 1000 : ℝ) * q := by linarith only [hq_le]
      have hpoly : 1 ≤ (1 + q) * (1 - (485 / 1000 : ℝ) * q) ^ 2 := by
        have hq2 : q ^ 2 ≤ (4 / 100 : ℝ) * q := by nlinarith only [hq_nn, hq_le]
        have hq3 : 0 ≤ q ^ 3 := by positivity
        nlinarith only [hq_nn, hq_le, hq2, hq3]
      have h1q : 1 + q ≤ (u ^ 2)⁻¹ := by linarith only [hdet_ge, hq_def]
      have hmul : 1 ≤ (u ^ 2)⁻¹ * (1 - (485 / 1000 : ℝ) * q) ^ 2 := by
        nlinarith only [hpoly, h1q, sq_pos_of_pos hrhs_pos]
      have hu2_le : u ^ 2 ≤ (1 - (485 / 1000 : ℝ) * q) ^ 2 := by
        have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
        have := mul_le_mul_of_nonneg_left hmul hu2_pos.le
        rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hu2_pos.ne', one_mul] at this
        exact this
      nlinarith only [hu2_le, hu_pos, hrhs_pos]
    have hcoef_pos : 0 < (194 / 100 : ℝ) * (1 - e ^ 2) - 133 / 100 := by
      nlinarith only [he2_le]
    have ha_lower : e ^ 4 ≤ 4 * a * (1 - e ^ 2) := by linarith only [hq_def, hq_nn]
    have h41e : 0 < 4 * (1 - e ^ 2) := by linarith only [he2_le]
    have hfinal_mul :
        ((485 / 1000 : ℝ) * e ^ 4 - ((194 / 100 : ℝ) * (1 - e ^ 2) - 133 / 100) * a) *
          (4 * (1 - e ^ 2)) ≤ (37 / 100 : ℝ) * e ^ 4 * (4 * (1 - e ^ 2)) := by
      nlinarith only [ha_lower, hcoef_pos, he2_le, sq_nonneg (e ^ 2)]
    have hfinal : (485 / 1000 : ℝ) * e ^ 4 - ((194 / 100 : ℝ) * (1 - e ^ 2) - 133 / 100) * a ≤
        (37 / 100 : ℝ) * e ^ 4 := by
      nlinarith only [hfinal_mul, h41e]
    linarith only [hlens_lower, hu_le_lin, hq_def, hfinal]
  exact ⟨he_pos, ha_lt001, hh_gt70, hH_lt, hdelta⟩

/-- Strict sector separation slack in Part IV.4: for `0.70 < h ≤ 1/√2`, `0 < e ≤ 0.30`,
`H = h + 0.19 e`, unit vector `n ∈ ℝ²`, `ξ` with `h ≤ ‖ξ‖ ≤ H` and `‖ξ - (1/2) n‖ < 1/2`,
and `s` with `0.99 e < ‖s‖ < 0.40` and `⟪s, n⟫ ≥ ‖s‖ cos(0.26)`, we have `‖ξ - s‖ < h`
with uniform margin `‖ξ - s‖² ≤ h² - 0.05 e`. -/
theorem partIV_sector_separation
    (h e : ℝ) (hh_lo : 70 / 100 < h) (hh_hi : h ≤ 1 / Real.sqrt 2)
    (he_pos : 0 < e) (he_hi : e ≤ 30 / 100)
    (n ξ s : E2) (hn : ‖n‖ = 1)
    (hξ_lo : h ≤ ‖ξ‖) (hξ_hi : ‖ξ‖ ≤ h + (19 / 100) * e)
    (hξ_disk : ‖ξ - (1 / 2 : ℝ) • n‖ < 1 / 2)
    (hs_lo : (99 / 100) * e < ‖s‖) (hs_hi : ‖s‖ < 40 / 100)
    (hs_ang : ‖s‖ * Real.cos (26 / 100) ≤ ⟪s, n⟫_ℝ) :
    ‖ξ - s‖ ^ 2 ≤ h ^ 2 - (5 / 100) * e := by
  set r : ℝ := ‖ξ‖ with hr_def
  set d : ℝ := ‖s‖ with hd_def
  have hr_gt70 : 70 / 100 < r := lt_of_lt_of_le hh_lo hξ_lo
  have hr_pos : 0 < r := by linarith only [hr_gt70]
  have hd_pos : 0 < d := by linarith only [hs_lo, he_pos]
  have hhn_sq : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  -- `⟪ξ, n⟫ > r^2` from `‖ξ - (1/2)•n‖ < 1/2`
  have hξn_gt : r ^ 2 < ⟪ξ, n⟫_ℝ := by
    have hsq : ‖ξ - (1 / 2 : ℝ) • n‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      nlinarith only [hξ_disk, norm_nonneg (ξ - (1 / 2 : ℝ) • n)]
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      hn, mul_one, inner_smul_right] at hsq
    linarith only [hsq, hr_def]
  have hξn_le : ⟪ξ, n⟫_ℝ ≤ r := by
    have := abs_real_inner_le_norm ξ n
    rw [hn, mul_one] at this
    exact (le_abs_self _).trans this
  have hr_lt1 : r < 1 := by nlinarith only [hξn_gt, hξn_le, hr_pos]
  -- Orthogonal decomposition along `n`
  set α : ℝ := ⟪ξ, n⟫_ℝ with hα_def
  set β : ℝ := ⟪s, n⟫_ℝ with hβ_def
  let ξp : E2 := ξ - α • n
  let sp : E2 := s - β • n
  have hξp_sq : ‖ξp‖ ^ 2 = r ^ 2 - α ^ 2 := by
    dsimp only [ξp]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs, inner_smul_right]
    rw [← hr_def, ← hα_def]; ring
  have hsp_sq : ‖sp‖ ^ 2 = d ^ 2 - β ^ 2 := by
    dsimp only [sp]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs, inner_smul_right]
    rw [← hd_def, ← hβ_def]; ring
  have hξs_decomp : ⟪ξ, s⟫_ℝ = α * β + ⟪ξp, sp⟫_ℝ := by
    have h1 : ⟪ξp, sp⟫_ℝ = ⟪ξ, s⟫_ℝ - α * β := by
      dsimp only [ξp, sp]
      have hns : ⟪n, s⟫_ℝ = β := by rw [real_inner_comm, ← hβ_def]
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        hns, hhn_sq]
      simp only [conj_trivial, ← hα_def]
      ring
    linarith only [h1]
  have hcs : -‖ξp‖ * ‖sp‖ ≤ ⟪ξp, sp⟫_ℝ := by
    have h := abs_real_inner_le_norm ξp sp
    linarith only [(abs_le.mp h).1]
  have hξp_le : ‖ξp‖ ≤ r * Real.sqrt (1 - r ^ 2) := by
    have h1 : ‖ξp‖ ^ 2 ≤ (r * Real.sqrt (1 - r ^ 2)) ^ 2 := by
      rw [hξp_sq, mul_pow, Real.sq_sqrt (by nlinarith only [hr_pos, hr_lt1])]
      nlinarith only [hξn_gt, hr_pos]
    nlinarith only [h1, norm_nonneg ξp, mul_nonneg hr_pos.le (Real.sqrt_nonneg (1 - r ^ 2))]
  have hcos26 : 9662 / 10000 ≤ Real.cos (26 / 100) := by
    have h1 := one_sub_sq_div_two_le_cos (by norm_num : (0 : ℝ) ≤ 26 / 100)
    linarith only [h1]
  have hsin26 : Real.sin (26 / 100) ≤ 26 / 100 :=
    sin_le_self_of_nonneg (by norm_num)
  have hsin26_pos : 0 ≤ Real.sin (26 / 100) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_d4])
  have hsp_le : ‖sp‖ ≤ d * Real.sin (26 / 100) := by
    have h1 : ‖sp‖ ^ 2 ≤ (d * Real.sin (26 / 100)) ^ 2 := by
      rw [hsp_sq, mul_pow]
      have hcs2 := Real.cos_sq_add_sin_sq (26 / 100)
      have hβ_pos : 0 ≤ d * Real.cos (26 / 100) := by nlinarith only [hd_pos, hcos26]
      have hβ2 : (d * Real.cos (26 / 100)) ^ 2 ≤ β ^ 2 := by nlinarith only [hs_ang, hβ_pos, hβ_def]
      nlinarith only [hβ2, hcs2, sq_nonneg d]
    nlinarith only [h1, norm_nonneg sp, mul_nonneg hd_pos.le hsin26_pos]
  have hrt_lt : Real.sqrt (1 - r ^ 2) < 715 / 1000 := by
    have h1 : 1 - r ^ 2 < (715 / 1000 : ℝ) ^ 2 := by nlinarith only [hr_gt70]
    nlinarith only [h1, Real.sq_sqrt (by nlinarith only [hr_pos, hr_lt1] : 0 ≤ 1 - r ^ 2),
      Real.sqrt_nonneg (1 - r ^ 2)]
  have hinner_ge : (336 / 1000 : ℝ) * d < ⟪ξ, s⟫_ℝ := by
    have hterm1 : r ^ 2 * (d * Real.cos (26 / 100)) < α * β := by
      have hβ_pos : 0 < d * Real.cos (26 / 100) := by nlinarith only [hd_pos, hcos26]
      nlinarith only [hξn_gt, hs_ang, hβ_pos, hβ_def, hr_pos]
    have hterm2 : ‖ξp‖ * ‖sp‖ ≤ (r * Real.sqrt (1 - r ^ 2)) * (d * Real.sin (26 / 100)) :=
      mul_le_mul hξp_le hsp_le (norm_nonneg sp) (mul_nonneg hr_pos.le (Real.sqrt_nonneg _))
    have hcomb : (48 / 100 : ℝ) < r * Real.cos (26 / 100) - Real.sqrt (1 - r ^ 2) * Real.sin (26 / 100) := by
      nlinarith only [hr_gt70, hcos26, hrt_lt, hsin26, hsin26_pos, Real.sqrt_nonneg (1 - r ^ 2)]
    have hrd : (336 / 1000 : ℝ) * d < r * d * (r * Real.cos (26 / 100) - Real.sqrt (1 - r ^ 2) * Real.sin (26 / 100)) := by
      have hrd_pos : (70 / 100 : ℝ) * d < r * d := by nlinarith only [hr_gt70, hd_pos]
      nlinarith only [hrd_pos, hd_pos, hcomb]
    nlinarith only [hξs_decomp, hcs, hterm1, hterm2, hrd]
  have hquad_s : (35 / 100 : ℝ) * e < 2 * ⟪ξ, s⟫_ℝ - d ^ 2 := by
    have hconc : (35 / 100 : ℝ) * e < d * ((672 / 1000 : ℝ) - d) := by
      -- Concave quadratic `d * (0.672 - d)` on `[0.99 e, 0.40]`
      have h1 : 0 < (d - (99 / 100 : ℝ) * e) * ((40 / 100 : ℝ) - d) :=
        mul_pos (by linarith only [hs_lo, hd_def]) (by linarith only [hs_hi, hd_def])
      -- `d * (0.672 - d) = (0.672 - 0.99 e - 0.40) * d + 0.396 e + (d - 0.99 e)(0.40 - d)`
      -- Evaluate directly using `(d - 0.99 e)(0.40 - d) > 0`:
      nlinarith only [h1, hs_lo, hs_hi, hd_def, he_pos, he_hi]
    nlinarith only [hinner_ge, hconc]
  have hh_lt7072 : h < 7072 / 10000 := by
    have hsqrt2 : (1.4142 : ℝ) < Real.sqrt 2 := by
      have : (1.4142 : ℝ) ^ 2 < 2 := by norm_num
      nlinarith only [this, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have : 1 / Real.sqrt 2 < 7072 / 10000 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith only [hsqrt2]
    linarith only [hh_hi, this]
  have hr2_sub : r ^ 2 - h ^ 2 ≤ (30 / 100 : ℝ) * e := by
    have hr2_le : r ^ 2 ≤ (h + (19 / 100 : ℝ) * e) ^ 2 := by
      nlinarith only [hξ_hi, hr_def, hr_pos, hh_lo, he_pos]
    nlinarith only [hr2_le, hh_lt7072, he_pos, he_hi]
  rw [norm_sub_sq_real, ← hr_def, ← hd_def]
  linarith only [hr2_sub, hquad_s]

/-- Derivative lower bound `-L'(r) > 1.2` on `[0.70, 0.765]`, giving
`lensRatio h - lensRatio H ≥ 1.2 * (H - h)` for `0.70 ≤ h ≤ H ≤ 0.765`. -/
theorem lensRatio_lip_lower
    (h H : ℝ) (hh : 70 / 100 ≤ h) (hH_le : H ≤ 765 / 1000) (h_le : h ≤ H) :
    (12 / 10 : ℝ) * (H - h) ≤ lensRatio h - lensRatio H := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hanti : AntitoneOn (fun r : ℝ => lensRatio r + (12 / 10 : ℝ) * r)
      (Set.Icc (70 / 100) (765 / 1000)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (70 / 100) (765 / 1000))
    · apply ContinuousOn.add _ (continuous_const.mul continuous_id).continuousOn
      unfold lensRatio
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub continuousOn_const ?_)
      refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
      intro x hx
      have hpos : 0 < Real.arccos x := Real.arccos_pos.mpr (by linarith [hx.2])
      linarith
    · intro x hx
      rw [interior_Icc] at hx
      have hθ_pos : 0 < Real.arccos x := Real.arccos_pos.mpr (by linarith [hx.2])
      have hd_acos := Real.hasDerivAt_arccos (x := x) (by linarith [hx.1]) (by linarith [hx.2])
      have hd_2acos : HasDerivAt (fun r : ℝ => 2 * Real.arccos r)
          (2 * -(1 / Real.sqrt (1 - x ^ 2))) x := hd_acos.const_mul 2
      have hd_sin : HasDerivAt (fun r : ℝ => Real.sin (2 * Real.arccos r))
          (Real.cos (2 * Real.arccos x) * (2 * -(1 / Real.sqrt (1 - x ^ 2)))) x :=
        hd_2acos.sin
      have hd_div := hd_sin.fun_div hd_2acos (by linarith)
      have hd_L := ((hasDerivAt_const x (1 : ℝ)).fun_sub hd_div).const_mul (Real.pi / 2)
      have hd_all : HasDerivAt (fun r : ℝ => lensRatio r + (12 / 10 : ℝ) * r)
          (Real.pi / 2 * (0 - (Real.cos (2 * Real.arccos x) * (2 * -(1 / Real.sqrt (1 - x ^ 2))) *
            (2 * Real.arccos x) - Real.sin (2 * Real.arccos x) * (2 * -(1 / Real.sqrt (1 - x ^ 2)))) /
            (2 * Real.arccos x) ^ 2) + (12 / 10 : ℝ) * 1) x :=
        hd_L.fun_add ((hasDerivAt_id x).const_mul (12 / 10 : ℝ))
      exact hd_all.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      set θ : ℝ := Real.arccos x with hθ_def
      have hθ_pos : 0 < θ := by rw [hθ_def, Real.arccos_pos]; linarith [hx.2]
      have h1x_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x_pos
      have hd_acos := Real.hasDerivAt_arccos (x := x) (by linarith [hx.1]) (by linarith [hx.2])
      have hd_2acos : HasDerivAt (fun r : ℝ => 2 * Real.arccos r)
          (2 * -(1 / Real.sqrt (1 - x ^ 2))) x := hd_acos.const_mul 2
      have hd_sin : HasDerivAt (fun r : ℝ => Real.sin (2 * Real.arccos r))
          (Real.cos (2 * Real.arccos x) * (2 * -(1 / Real.sqrt (1 - x ^ 2)))) x :=
        hd_2acos.sin
      have hd_div := hd_sin.fun_div hd_2acos (by linarith)
      have hd_L := ((hasDerivAt_const x (1 : ℝ)).fun_sub hd_div).const_mul (Real.pi / 2)
      have hd_all : HasDerivAt (fun r : ℝ => lensRatio r + (12 / 10 : ℝ) * r)
          (Real.pi / 2 * (0 - (Real.cos (2 * Real.arccos x) * (2 * -(1 / Real.sqrt (1 - x ^ 2))) *
            (2 * Real.arccos x) - Real.sin (2 * Real.arccos x) * (2 * -(1 / Real.sqrt (1 - x ^ 2)))) /
            (2 * Real.arccos x) ^ 2) + (12 / 10 : ℝ) * 1) x :=
        hd_L.fun_add ((hasDerivAt_id x).const_mul (12 / 10 : ℝ))
      rw [hd_all.deriv]
      have hderiv_eq :
          Real.pi / 2 * (0 - (Real.cos (2 * Real.arccos x) * (2 * -(1 / Real.sqrt (1 - x ^ 2))) *
            (2 * Real.arccos x) - Real.sin (2 * Real.arccos x) * (2 * -(1 / Real.sqrt (1 - x ^ 2)))) /
            (2 * Real.arccos x) ^ 2) + 12 / 10 * 1 =
          -(Real.pi * (Real.sin (2 * θ) - 2 * θ * Real.cos (2 * θ)) /
            (4 * θ ^ 2 * Real.sqrt (1 - x ^ 2))) + 12 / 10 := by
        rw [← hθ_def]; field_simp [hθ_pos.ne', hrt_pos.ne']; ring
      rw [hderiv_eq]
      -- Bounds `0.69 < θ < 0.80`
      have hθ_gt : 69 / 100 < θ := by
        have hcos69 : 765 / 1000 < Real.cos (69 / 100) := by
          have h1 := cos_ge_sextic (by norm_num : (0 : ℝ) ≤ 69 / 100)
          linarith only [h1]
        by_contra hle; push Not at hle
        have := Real.strictAntiOn_cos.antitoneOn ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
          ⟨by norm_num, by linarith [hpi_gt]⟩ hle
        rw [Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])] at this
        linarith only [this, hcos69, hx.2]
      have hθ_lt : θ < 80 / 100 := by
        have hcos80 : Real.cos (80 / 100) < 70 / 100 := by
          have hq := cos_le_quartic (by norm_num : (0 : ℝ) ≤ 80 / 100)
          linarith only [hq]
        by_contra hge; push Not at hge
        have := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [hpi_gt]⟩
          ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hge
        rw [Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])] at this
        linarith only [this, hcos80, hx.1]
      have hnum_gt : 70 / 100 < Real.sin (2 * θ) - 2 * θ * Real.cos (2 * θ) := by
        have h1 := sin_sub_mul_cos_lower (by linarith : (0 : ℝ) ≤ 2 * θ)
        -- `u^3/3 - u^5/30` is increasing on `[0, √6]` since deriv is `u^2*(1 - u^2/6) ≥ 0`
        have hmono_p : MonotoneOn (fun u : ℝ => u ^ 3 / 3 - u ^ 5 / 30) (Set.Icc 0 2) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 2) (by fun_prop) (by fun_prop)
          intro u hu; rw [interior_Icc] at hu
          have hd : HasDerivAt (fun u : ℝ => u ^ 3 / 3 - u ^ 5 / 30) (u ^ 2 - u ^ 4 / 6) u := by
            convert ((hasDerivAt_pow 3 u).div_const 3).sub ((hasDerivAt_pow 5 u).div_const 30) using 1
            ring
          rw [hd.deriv]
          have hu2 : u ^ 2 < 4 := by nlinarith only [hu.1, hu.2]
          nlinarith only [hu2, sq_nonneg u]
        have h2 := hmono_p ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith : (138 / 100 : ℝ) ≤ 2 * θ)
        linarith only [h1, h2]
      have hrt_lt : Real.sqrt (1 - x ^ 2) < 715 / 1000 := by
        have h1 : 1 - x ^ 2 < (715 / 1000 : ℝ) ^ 2 := by nlinarith only [hx.1]
        nlinarith only [h1, Real.sq_sqrt h1x_pos.le, Real.sqrt_nonneg (1 - x ^ 2)]
      have hden_pos : 0 < 4 * θ ^ 2 * Real.sqrt (1 - x ^ 2) := by positivity
      have hden_lt : 4 * θ ^ 2 * Real.sqrt (1 - x ^ 2) < 1831 / 1000 := by
        have hθ2 : θ ^ 2 < (80 / 100 : ℝ) ^ 2 := by nlinarith only [hθ_pos, hθ_lt]
        nlinarith only [hθ2, hrt_lt, hrt_pos, sq_nonneg θ]
      have hfrac : 12 / 10 ≤ Real.pi * (Real.sin (2 * θ) - 2 * θ * Real.cos (2 * θ)) /
          (4 * θ ^ 2 * Real.sqrt (1 - x ^ 2)) := by
        rw [le_div_iff₀ hden_pos]
        nlinarith only [hpi_gt, hnum_gt, hden_lt]
      linarith only [hfrac]
  have h1 := hanti ⟨hh, le_trans h_le hH_le⟩ ⟨le_trans hh h_le, hH_le⟩ h_le
  linarith only [h1]

/-- Three-interval final contradiction of Part IV.4: for `0 < e ≤ 0.30` and `u ≤ 1`
(with `u > π/4`), `20 e³ * F_{0.20, 0.20}(e) < 2 * (π * 0.20²)² / (u - π/4) - π * 0.20²`. -/
theorem partIV_small_angle_final
    (e u : ℝ) (he_pos : 0 < e) (he_hi : e ≤ 30 / 100)
    (hu_lo : Real.pi / 4 < u) (hu_hi : u ≤ 1) :
    let s : ℝ := 20 / 100
    let Ms := Real.pi * s ^ 2
    20 * e ^ 3 * diskOverlap s s e < 2 * Ms ^ 2 / (u - Real.pi / 4) - Ms := by
  intro s Ms
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  -- Lower bound RHS > 0.021
  have hrhs_gt : 21 / 1000 < 2 * Ms ^ 2 / (u - Real.pi / 4) - Ms := by
    have hdiff_pos : 0 < u - Real.pi / 4 := sub_pos.mpr hu_lo
    have hdiff_le : u - Real.pi / 4 ≤ 1 - 3.1415 / 4 := by linarith only [hu_hi, hpi_gt]
    have hMs_lo : 12566 / 100000 < Ms := by dsimp [Ms, s]; nlinarith only [hpi_gt]
    have hMs_hi : Ms < 125664 / 1000000 := by dsimp [Ms, s]; nlinarith only [hpi_lt]
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hdiff_pos]
    nlinarith only [hMs_lo, hMs_hi, hdiff_le, hdiff_pos]
  -- Formula for `diskOverlap s s e` on `0 < e < 0.40`
  have hdisk_eq : ∀ d : ℝ, 0 < d → d < 40 / 100 →
      diskOverlap s s d = 2 * s ^ 2 * (Real.arccos (d / (2 * s)) -
        (d / (2 * s)) * Real.sqrt (1 - (d / (2 * s)) ^ 2)) := by
    intro d hd0 hd1
    have hs_pos : 0 < s := by dsimp [s]; norm_num
    have hnot1 : ¬ (s ≤ 0 ∨ s ≤ 0 ∨ s + s ≤ d) := by
      push Not; exact ⟨hs_pos, hs_pos, by dsimp [s]; linarith⟩
    have hnot2 : ¬ (d ≤ |s - s|) := by simp; exact hd0
    unfold diskOverlap
    rw [ite_eq_right hnot1, ite_eq_right hnot2]
    dsimp only
    set t : ℝ := d / (2 * s) with ht_def
    have hrew_a : (d ^ 2 + s ^ 2 - s ^ 2) / (2 * d) = d / 2 := by field_simp [hd0.ne']; ring
    have hrew_as : (d / 2) / s = t := by rw [ht_def]; field_simp [hs_pos.ne']
    have hrew_c : Real.sqrt (s ^ 2 - (d / 2) ^ 2) = s * Real.sqrt (1 - t ^ 2) := by
      have h1 : s ^ 2 - (d / 2) ^ 2 = s ^ 2 * (1 - t ^ 2) := by
        rw [ht_def]; field_simp [hs_pos.ne']
      rw [h1, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]
    rw [hrew_a, hrew_as, hrew_c]
    have hd_eq : d = 2 * s * t := by rw [ht_def]; field_simp [hs_pos.ne']
    rw [hd_eq]; ring
  have hdisk_val := hdisk_eq e he_pos (by linarith only [he_hi])
  have h2s_val : 2 * s = 4 / 10 := by dsimp [s]; norm_num
  have h2s2_val : 2 * s ^ 2 = 8 / 100 := by dsimp [s]; norm_num
  have he3_pos : 0 < e ^ 3 := pow_pos he_pos 3
  have hlhs_lt : 20 * e ^ 3 * diskOverlap s s e < 21 / 1000 := by
    rw [hdisk_val, h2s_val, h2s2_val]
    have harg_nn : 0 ≤ e / (4 / 10) := by linarith only [he_pos]
    have harg_le1 : e / (4 / 10) ≤ 1 := by linarith only [he_hi]
    by_cases h1 : e ≤ 20 / 100
    · -- Interval 1: `0 < e ≤ 0.20`
      have haux := lens_aux_antitone_unit ⟨le_rfl, zero_le_one⟩ ⟨harg_nn, harg_le1⟩ harg_nn
      dsimp only at haux
      simp only [Real.arccos_zero, zero_mul, sub_zero] at haux
      have hF_le : (8 / 100 : ℝ) * (Real.arccos (e / (4 / 10)) -
          (e / (4 / 10)) * Real.sqrt (1 - (e / (4 / 10)) ^ 2)) < 126 / 1000 := by
        nlinarith only [haux, hpi_lt]
      have he3 : e ^ 3 ≤ (20 / 100 : ℝ) ^ 3 := by
        have he2 : e ^ 2 ≤ (20 / 100 : ℝ) ^ 2 := by nlinarith only [he_pos, h1]
        nlinarith only [he_pos, h1, he2]
      nlinarith only [hF_le, he3, he3_pos]
    · push Not at h1
      by_cases h2 : e ≤ 25 / 100
      · -- Interval 2: `0.20 < e ≤ 0.25`
        have harg_ge : (1 / 2 : ℝ) ≤ e / (4 / 10) := by linarith only [h1]
        have haux := lens_aux_antitone_unit ⟨by norm_num, by norm_num⟩ ⟨harg_nn, harg_le1⟩ harg_ge
        dsimp only at haux
        have hcos_half : Real.arccos (1 / 2) = Real.pi / 3 := by
          have := Real.arccos_cos (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 3)
            (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi)
          rw [Real.cos_pi_div_three] at this; exact this
        have hsqrt34 : (1732 / 1000 : ℝ) / 2 < Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := by
          have hsq : ((1732 / 1000 : ℝ) / 2) ^ 2 < 1 - (1 / 2 : ℝ) ^ 2 := by norm_num
          nlinarith only [hsq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ 2),
            Real.sqrt_nonneg (1 - (1 / 2 : ℝ) ^ 2)]
        have hF_lt : (8 / 100 : ℝ) * (Real.arccos (e / (4 / 10)) -
            (e / (4 / 10)) * Real.sqrt (1 - (e / (4 / 10)) ^ 2)) < 50 / 1000 := by
          rw [hcos_half] at haux
          nlinarith only [haux, hpi_lt, hsqrt34]
        have he3 : e ^ 3 ≤ (25 / 100 : ℝ) ^ 3 := by
          have he2 : e ^ 2 ≤ (25 / 100 : ℝ) ^ 2 := by nlinarith only [he_pos, h2]
          nlinarith only [he_pos, h2, he2]
        nlinarith only [hF_lt, he3, he3_pos]
      · push Not at h2
        -- Interval 3: `0.25 < e ≤ 0.30`
        have harg_ge : (5 / 8 : ℝ) ≤ e / (4 / 10) := by linarith only [h2]
        have haux := lens_aux_antitone_unit ⟨by norm_num, by norm_num⟩ ⟨harg_nn, harg_le1⟩ harg_ge
        dsimp only at haux
        have harccos58 : Real.arccos (5 / 8) < 90 / 100 := by
          have hcos90 : Real.cos (90 / 100) < 5 / 8 := by
            have hq := cos_le_quartic (by norm_num : (0 : ℝ) ≤ 90 / 100)
            linarith only [hq]
          by_contra hge; push Not at hge
          have := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [hpi_gt]⟩
            ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hge
          rw [Real.cos_arccos (by norm_num) (by norm_num)] at this
          linarith only [this, hcos90]
        have hsqrt39 : (6244 / 1000 : ℝ) / 8 < Real.sqrt (1 - (5 / 8 : ℝ) ^ 2) := by
          have hsq : ((6244 / 1000 : ℝ) / 8) ^ 2 < 1 - (5 / 8 : ℝ) ^ 2 := by norm_num
          nlinarith only [hsq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - (5 / 8 : ℝ) ^ 2),
            Real.sqrt_nonneg (1 - (5 / 8 : ℝ) ^ 2)]
        have hF_lt : (8 / 100 : ℝ) * (Real.arccos (e / (4 / 10)) -
            (e / (4 / 10)) * Real.sqrt (1 - (e / (4 / 10)) ^ 2)) < 34 / 1000 := by
          nlinarith only [haux, harccos58, hsqrt39]
        have he3 : e ^ 3 ≤ (30 / 100 : ℝ) ^ 3 := by
          have he2 : e ^ 2 ≤ (30 / 100 : ℝ) ^ 2 := by nlinarith only [he_pos, he_hi]
          nlinarith only [he_pos, he_hi, he2]
        nlinarith only [hF_lt, he3, he3_pos]
  linarith only [hlhs_lt, hrhs_gt]

end RotationsPlanar.PartIVSmallAngle
