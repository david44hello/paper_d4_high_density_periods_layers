-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rotations.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Part IV.3: Intermediate angle exclusion for `x = y < z`
Version 1.00. Proves that for `0.30 ≤ e < 2(h - 1/2)`, taking `s = min(0.20, h - 1/2)`
yields `F_{s,s}(e) < 0.15 M_s` and `u < π/4 + 2 M_s / 1.15`, contradicting the
second-moment bound (3) of Part IV.2.
-/

@[expose] public section
noncomputable section

namespace RotationsPlanar.PartIVIntermediate

open Real RotationsPlanar

private lemma sin_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t := by
  have hmono : MonotoneOn (fun x : ℝ => x - Real.sin x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x _
      have hd : HasDerivAt (fun x : ℝ => x - Real.sin x) (1 - Real.cos x) x :=
        (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
      rw [hd.deriv]
      linarith [Real.cos_le_one x]
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp at h0
  linarith

private lemma one_sub_sq_div_two_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 ≤ Real.cos t := by
  have hmono : MonotoneOn (fun x : ℝ => Real.cos x - (1 - x ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x hx
      have hx' : 0 ≤ x := (interior_subset hx : 0 ≤ x)
      have hd : HasDerivAt (fun x : ℝ => Real.cos x - (1 - x ^ 2 / 2)) (-Real.sin x + x) x := by
        have h1 := Real.hasDerivAt_cos x
        have h2 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x ^ 2 / 2) (0 - 2 * x ^ 1 / 2) x :=
          (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)
        convert h1.sub h2 using 1; ring
      rw [hd.deriv]
      linarith [sin_le_self_of_nonneg hx']
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp at h0
  linarith

private lemma sub_cube_div_six_le_sin {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ Real.sin t := by
  have hmono : MonotoneOn (fun x : ℝ => Real.sin x - (x - x ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x hx
      have hx' : 0 ≤ x := (interior_subset hx : 0 ≤ x)
      have hd : HasDerivAt (fun x : ℝ => Real.sin x - (x - x ^ 3 / 6))
          (Real.cos x - (1 - x ^ 2 / 2)) x := by
        have h1 := Real.hasDerivAt_sin x
        have h2 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - 3 * x ^ 2 / 6) x :=
          (hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)
        convert h1.sub h2 using 1; ring
      rw [hd.deriv]
      linarith [one_sub_sq_div_two_le_cos hx']
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp at h0
  linarith

private lemma cos_le_quartic {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have hmono : MonotoneOn (fun x : ℝ => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x hx
      have hx' : 0 ≤ x := (interior_subset hx : 0 ≤ x)
      have hd : HasDerivAt (fun x : ℝ => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
          (Real.sin x - (x - x ^ 3 / 6)) x := by
        have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x ^ 2 / 2 + x ^ 4 / 24)
            (0 - 2 * x ^ 1 / 2 + 4 * x ^ 3 / 24) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
            ((hasDerivAt_pow 4 x).div_const 24)
        convert h1.sub (Real.hasDerivAt_cos x) using 1; ring
      rw [hd.deriv]
      linarith [sub_cube_div_six_le_sin hx']
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp at h0
  linarith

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

private lemma lens_aux_antitone :
    AntitoneOn (fun t : ℝ => Real.arccos t - t * Real.sqrt (1 - t ^ 2)) (Set.Icc (3 / 4) 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc (3 / 4) 1)
  · apply Continuous.continuousOn
    fun_prop
  · intro x hx
    rw [interior_Icc] at hx
    have hx_ne1 : x ≠ 1 := hx.2.ne
    have hx_nem1 : x ≠ -1 := by linarith [hx.1]
    have h1x_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hd1 := Real.hasDerivAt_arccos hx_nem1 hx_ne1
    have hd2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; ring
    have hd3 := (hasDerivAt_id x).fun_mul (hasDerivAt_sqrt_pos hd2 h1x_pos)
    exact (hd1.fun_sub hd3).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx_ne1 : x ≠ 1 := hx.2.ne
    have hx_nem1 : x ≠ -1 := by linarith [hx.1]
    have h1x_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x_pos
    have hd1 := Real.hasDerivAt_arccos hx_nem1 hx_ne1
    have hd2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; ring
    have hd3 := (hasDerivAt_id x).fun_mul (hasDerivAt_sqrt_pos hd2 h1x_pos)
    have hd_all : HasDerivAt (fun t : ℝ => Real.arccos t - t * Real.sqrt (1 - t ^ 2))
        (-(1 / Real.sqrt (1 - x ^ 2)) -
          (1 * Real.sqrt (1 - x ^ 2) + x * (-2 * x / (2 * Real.sqrt (1 - x ^ 2))))) x :=
      hd1.fun_sub hd3
    rw [hd_all.deriv]
    have hval : -(1 / Real.sqrt (1 - x ^ 2)) -
        (1 * Real.sqrt (1 - x ^ 2) + x * (-2 * x / (2 * Real.sqrt (1 - x ^ 2)))) =
        -2 * Real.sqrt (1 - x ^ 2) := by
      have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x_pos.le
      field_simp [hsq_pos.ne']
      nlinarith [hsq]
    rw [hval]
    linarith [hsq_pos]

private lemma poly_gt_one (s : ℝ) (hs_lo : (15 / 100 : ℝ) < s) (hs_le_20 : s ≤ 20 / 100) :
    1 < 2 * (1 - 2 * s) * (1 - 4 * s ^ 2) *
      (Real.pi / 4 + 2 * (Real.pi * s ^ 2) / (115 / 100)) ^ 2 := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  set t : ℝ := s - 175 / 1000 with ht_def
  have ht_lo : -(25 / 1000 : ℝ) ≤ t := by linarith only [ht_def, hs_lo]
  have ht_hi : t ≤ 25 / 1000 := by linarith only [ht_def, hs_le_20]
  have ht_sq : t ^ 2 ≤ (25 / 1000 : ℝ) ^ 2 := by nlinarith only [ht_lo, ht_hi]
  have hs_t : s = t + 175 / 1000 := by linarith only [ht_def]
  have hfactor1 : (11405 / 10000 : ℝ) - (533 / 100) * t ≤ 2 * (1 - 2 * s) * (1 - 4 * s ^ 2) := by
    rw [hs_t]
    have hcub : -(25 / 100000 : ℝ) ≤ 16 * t ^ 3 := by nlinarith only [ht_lo, ht_sq]
    nlinarith only [hcub, sq_nonneg t]
  have hlin : (30326 / 100000 : ℝ) + (60869 / 100000) * t ≤
      1 / 4 + 2 * s ^ 2 / (115 / 100) := by
    rw [hs_t]; nlinarith only [sq_nonneg t]
  have hpos_lin : 0 < (30326 / 100000 : ℝ) + (60869 / 100000) * t := by linarith only [ht_lo]
  have hfactor2_base : (9526 / 10000 : ℝ) + (1912 / 1000) * t ≤
      Real.pi / 4 + 2 * (Real.pi * s ^ 2) / (115 / 100) := by
    have hrew : Real.pi / 4 + 2 * (Real.pi * s ^ 2) / (115 / 100) =
        Real.pi * (1 / 4 + 2 * s ^ 2 / (115 / 100)) := by ring
    rw [hrew]; nlinarith only [hpi_gt, hlin, hpos_lin, ht_lo, ht_hi]
  have hfactor2_pos : 0 < (9526 / 10000 : ℝ) + (1912 / 1000) * t := by linarith only [ht_lo]
  have hfactor2_sq : (9074 / 10000 : ℝ) + (3642 / 1000) * t ≤
      (Real.pi / 4 + 2 * (Real.pi * s ^ 2) / (115 / 100)) ^ 2 := by
    have h1 : ((9526 / 10000 : ℝ) + (1912 / 1000) * t) ^ 2 ≤
        (Real.pi / 4 + 2 * (Real.pi * s ^ 2) / (115 / 100)) ^ 2 := by
      nlinarith only [hfactor2_base, hfactor2_pos]
    nlinarith only [h1, sq_nonneg t, ht_lo, ht_hi]
  have h1pos : 0 < (11405 / 10000 : ℝ) - (533 / 100) * t := by linarith only [ht_hi]
  have h2pos : 0 < (9074 / 10000 : ℝ) + (3642 / 1000) * t := by linarith only [ht_lo]
  have hmul : ((11405 / 10000 : ℝ) - (533 / 100) * t) *
      ((9074 / 10000 : ℝ) + (3642 / 1000) * t) ≤
      2 * (1 - 2 * s) * (1 - 4 * s ^ 2) * (Real.pi / 4 + 2 * (Real.pi * s ^ 2) / (115 / 100)) ^ 2 :=
    mul_le_mul hfactor1 hfactor2_sq h2pos.le (le_trans h1pos.le hfactor1)
  have hquad_gt : 1 < ((11405 / 10000 : ℝ) - (533 / 100) * t) *
      ((9074 / 10000 : ℝ) + (3642 / 1000) * t) := by
    nlinarith only [ht_lo, ht_hi, ht_sq]
  exact lt_of_lt_of_le hquad_gt hmul

/-- Part IV.3 strict analytic exclusion: for `1/2 < x < z`, `√3/2 ≤ u ≤ 1`,
`u⁻² = 4x² - (2x - z)² = (1 - e²)(4x - 1 + e²)`, `h = √(1 - x)`, `e = √(max 0 (1 - z))`,
if `0.30 ≤ e < 2(h - 1/2)` then `s = min(0.20, h - 1/2)` satisfies
`0 < s`, `s ≤ h - 1/2`, `2s < 1/2`, and
`diskOverlap s s e < 2 * (π s²)² / (u - π/4) - π s²`. -/
theorem partIV_intermediate_contra
    (x z u : ℝ)
    (hx_lo : 1 / 2 < x) (hxz : x < z) (hz_le : z ≤ 2 * x)
    (hu_lo : Real.sqrt 3 / 2 ≤ u) (hu_hi : u ≤ 1)
    (hdet : u ^ (-2 : ℤ) = 4 * x ^ 2 - (2 * x - z) ^ 2)
    (he_lo : 30 / 100 ≤ Real.sqrt (max 0 (1 - z)))
    (he_hi : Real.sqrt (max 0 (1 - z)) < 2 * (Real.sqrt (1 - x) - 1 / 2)) :
    let h := Real.sqrt (1 - x)
    let e := Real.sqrt (max 0 (1 - z))
    let s := min (20 / 100 : ℝ) (h - 1 / 2)
    let Ms := Real.pi * s ^ 2
    0 < s ∧ s ≤ h - 1 / 2 ∧ 2 * s < 1 / 2 ∧
      diskOverlap s s e < 2 * Ms ^ 2 / (u - Real.pi / 4) - Ms := by
  intro h e s Ms
  have hs_lo : (15 / 100 : ℝ) < s := by
    dsimp [s]
    apply lt_min (by norm_num)
    linarith [he_lo, he_hi]
  have hs_le_20 : s ≤ 20 / 100 := min_le_left _ _
  have hs_le_h : s ≤ h - 1 / 2 := min_le_right _ _
  have hs_pos : 0 < s := by linarith
  have h2s_lt : 2 * s < 1 / 2 := by linarith
  refine ⟨hs_pos, hs_le_h, h2s_lt, ?_⟩
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hMs_pos : 0 < Ms := by dsimp [Ms]; positivity
  have hu_gt_pi4 : Real.pi / 4 < u := by
    have hsqrt3 : (1.73 : ℝ) < Real.sqrt 3 := by
      have : (1.73 : ℝ) ^ 2 < 3 := by norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    linarith [hu_lo, hpi_lt, hsqrt3]
  -- Step 1: `diskOverlap s s e < (15 / 100) * Ms`
  have hoverlap : diskOverlap s s e < (15 / 100 : ℝ) * Ms := by
    by_cases h2se : s + s ≤ e
    · unfold diskOverlap
      rw [ite_eq_left (Or.inr (Or.inr h2se))]
      linarith [hMs_pos]
    · push Not at h2se
      have he_pos : 0 < e := by linarith [he_lo]
      have hnot1 : ¬ (s ≤ 0 ∨ s ≤ 0 ∨ s + s ≤ e) := by push Not; exact ⟨hs_pos, hs_pos, h2se⟩
      have hnot2 : ¬ (e ≤ |s - s|) := by simp; exact he_pos
      unfold diskOverlap
      rw [ite_eq_right hnot1, ite_eq_right hnot2]
      dsimp only
      set t : ℝ := e / (2 * s) with ht_def
      have ht_lo : (3 / 4 : ℝ) ≤ t := by
        rw [ht_def, le_div_iff₀ (by linarith)]
        linarith [he_lo, hs_le_20]
      have ht_lt1 : t < 1 := by
        rw [ht_def, div_lt_one (by linarith)]
        linarith
      have hrew_a : (e ^ 2 + s ^ 2 - s ^ 2) / (2 * e) = e / 2 := by field_simp [he_pos.ne']; ring
      have hrew_as : (e / 2) / s = t := by rw [ht_def]; field_simp [hs_pos.ne']
      have hrew_c : Real.sqrt (s ^ 2 - (e / 2) ^ 2) = s * Real.sqrt (1 - t ^ 2) := by
        have h1 : s ^ 2 - (e / 2) ^ 2 = s ^ 2 * (1 - t ^ 2) := by
          rw [ht_def]; field_simp [hs_pos.ne']
        rw [h1, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]
      rw [hrew_a, hrew_as, hrew_c]
      have hEq : s ^ 2 * Real.arccos t + s ^ 2 * Real.arccos t - e * (s * Real.sqrt (1 - t ^ 2)) =
          2 * s ^ 2 * (Real.arccos t - t * Real.sqrt (1 - t ^ 2)) := by
        have he_eq : e = 2 * s * t := by rw [ht_def]; field_simp [hs_pos.ne']
        rw [he_eq]; ring
      rw [hEq]
      have hg_le : Real.arccos t - t * Real.sqrt (1 - t ^ 2) ≤
          Real.arccos (3 / 4) - (3 / 4) * Real.sqrt (1 - (3 / 4) ^ 2) :=
        lens_aux_antitone ⟨le_rfl, by norm_num⟩ ⟨ht_lo, ht_lt1.le⟩ ht_lo
      have harccos_lt : Real.arccos (3 / 4) < 73 / 100 := by
        have hcos73 : Real.cos (73 / 100) < 3 / 4 := by
          have hq := cos_le_quartic (by norm_num : (0 : ℝ) ≤ 73 / 100)
          linarith [hq]
        have hmem1 : Real.arccos (3 / 4) ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        have hmem2 : (73 / 100 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by norm_num, by linarith [hpi_gt]⟩
        by_contra hge
        push Not at hge
        have := Real.strictAntiOn_cos.antitoneOn hmem2 hmem1 hge
        rw [Real.cos_arccos (by norm_num) (by norm_num)] at this
        linarith
      have hsqrt7 : (2.645 : ℝ) / 4 < Real.sqrt (1 - (3 / 4) ^ 2) := by
        have hsq : ((2.645 : ℝ) / 4) ^ 2 < 1 - (3 / 4) ^ 2 := by norm_num
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - (3 / 4) ^ 2),
          Real.sqrt_nonneg (1 - (3 / 4) ^ 2)]
      have hg_lt : Real.arccos t - t * Real.sqrt (1 - t ^ 2) < (15 / 200 : ℝ) * Real.pi := by
        nlinarith [hg_le, harccos_lt, hsqrt7, hpi_gt]
      dsimp [Ms]
      nlinarith [sq_pos_of_pos hs_pos, hg_lt]
  -- Step 2: `u < π / 4 + 2 * Ms / (115 / 100)`
  have hu_lt : u < Real.pi / 4 + 2 * Ms / (115 / 100) := by
    by_cases hcase : (20 / 100 : ℝ) ≤ h - 1 / 2
    · have hs_eq : s = 20 / 100 := min_eq_left hcase
      have : 1 < Real.pi / 4 + 2 * (Real.pi * (20 / 100) ^ 2) / (115 / 100) := by
        nlinarith [hpi_gt]
      dsimp [Ms]
      rw [hs_eq]
      linarith [hu_hi, this]
    · push Not at hcase
      have hs_eq : s = h - 1 / 2 := min_eq_right hcase.le
      have he_lt_2s : e < 2 * s := by rw [hs_eq]; exact he_hi
      have he_sq : e ^ 2 = 1 - z := by
        have h1z : 0 < 1 - z := by
          by_contra hle
          push Not at hle
          have : max (0 : ℝ) (1 - z) = 0 := max_eq_left hle
          have : e = 0 := by dsimp [e]; rw [this, Real.sqrt_zero]
          linarith [he_lo]
        dsimp [e]
        rw [max_eq_right h1z.le, Real.sq_sqrt h1z.le]
      have hh_sq : h ^ 2 = 1 - x := by
        have h1x : 0 < 1 - x := by
          have : 0 < h := by linarith [hs_pos, hs_eq]
          by_contra hle; push Not at hle
          have : h = 0 := Real.sqrt_eq_zero_of_nonpos hle
          linarith
        exact Real.sq_sqrt h1x.le
      have hx_eq : x = 1 - (s + 1 / 2) ^ 2 := by
        have hh_eq : h = s + 1 / 2 := by linarith [hs_eq]
        rw [hh_eq] at hh_sq; linarith
      have hu_pos : 0 < u := lt_trans (by positivity) hu_gt_pi4
      have hdet_inv : u ^ (-2 : ℤ) = (u ^ 2)⁻¹ := by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
      have hdet_gt : 2 * (1 - 2 * s) * (1 - 4 * s ^ 2) < (u ^ 2)⁻¹ := by
        rw [← hdet_inv, hdet]
        have hfac : 4 * x ^ 2 - (2 * x - z) ^ 2 = (1 - e ^ 2) * (4 * x - 1 + e ^ 2) := by
          have hz_eq : z = 1 - e ^ 2 := by linarith [he_sq]
          rw [hz_eq]; ring
        have hbound_val : (1 - 4 * s ^ 2) * (4 * x - 1 + 4 * s ^ 2) =
            2 * (1 - 2 * s) * (1 - 4 * s ^ 2) := by
          rw [hx_eq]; ring
        rw [hfac, ← hbound_val]
        have he2_lt : e ^ 2 < 4 * s ^ 2 := by
          have he_nn : 0 ≤ e := Real.sqrt_nonneg _
          nlinarith [he_lt_2s, he_nn, hs_pos]
        -- `(1 - q) * (4x - 1 + q) - (1 - Q) * (4x - 1 + Q) = (Q - q) * (4x - 2 + Q + q) > 0`
        nlinarith [he2_lt, hx_lo, sq_nonneg e, sq_nonneg s]
      have hprod_gt1 : 1 < 2 * (1 - 2 * s) * (1 - 4 * s ^ 2) *
          (Real.pi / 4 + 2 * Ms / (115 / 100)) ^ 2 :=
        poly_gt_one s hs_lo hs_le_20
      have hrhs_pos : 0 < Real.pi / 4 + 2 * Ms / (115 / 100) := by
        linarith only [hpi_gt, hMs_pos]
      have h2pos : 0 < (Real.pi / 4 + 2 * Ms / (115 / 100)) ^ 2 := sq_pos_of_pos hrhs_pos
      have hmul : 1 < (u ^ 2)⁻¹ * (Real.pi / 4 + 2 * Ms / (115 / 100)) ^ 2 :=
        lt_trans hprod_gt1 (mul_lt_mul_of_pos_right hdet_gt h2pos)
      have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
      have hsq_lt : u ^ 2 < (Real.pi / 4 + 2 * Ms / (115 / 100)) ^ 2 := by
        have hstep1 := mul_lt_mul_of_pos_left hmul hu2_pos
        rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hu2_pos.ne', one_mul] at hstep1
        exact hstep1
      nlinarith only [hsq_lt, hu_pos, hrhs_pos]
  -- Step 3: combine Steps 1 & 2
  have hdiff_pos : 0 < u - Real.pi / 4 := sub_pos.mpr hu_gt_pi4
  have hstep : (15 / 100 : ℝ) * Ms < 2 * Ms ^ 2 / (u - Real.pi / 4) - Ms := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hdiff_pos]
    have h1 : u - Real.pi / 4 < 2 * Ms / (115 / 100) := by linarith only [hu_lt]
    nlinarith only [h1, hMs_pos]
  linarith only [hoverlap, hstep]

end RotationsPlanar.PartIVIntermediate
