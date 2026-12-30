-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rotations.Defs
public import Rotations.PartV_Soundness

/-!
# Part V.3: Retained triangular box exclusion for `x < y = z`
Version 1.00. Combines `Input_Y.partVI_triangular_derivs` with the Part V.3 attenuation
loss bound `< 1.2 (a - b)² ≤ 0.0024 (a - b)` to rule out the retained triangular box,
and combines with `PartV_Soundness` to rule out all `(x, y)` on a cycle.
-/

@[expose] public section
noncomputable section

namespace RotationsPlanar.PartVRetained

open Real RotationsPlanar

/-- In the retained triangular box `2/3 - 0.001 ≤ x < y ≤ 2/3 + 0.001`, the attenuated
Part V.2 gain inequality contradicts `u ≤ 1` and `u⁻² = 4xy - x²`. -/
theorem partV_retained_impossible
    (hY : Input_Y)
    (x y u : ℝ)
    (hx_lo : 2 / 3 - 1 / 1000 ≤ x) (hxy : x < y) (hy_hi : y ≤ 2 / 3 + 1 / 1000)
    (hu_lo : Real.sqrt 3 / 2 ≤ u) (hu_hi : u ≤ 1)
    (hdet : u ^ (-2 : ℤ) = 4 * x * y - x ^ 2)
    (hdouble :
      let h := Real.sqrt (1 - x)
      let k := Real.sqrt (1 - y)
      let s := k / 2
      let d₀ := 1 - 2 * (1 - x / y) ^ 2
      Real.pi / 4 + gainL s h + d₀ * gainL s k ≤ u) :
    False := by
  dsimp only at hdouble
  set a : ℝ := 2 / 3 - x with ha_def
  set b : ℝ := 2 / 3 - y with hb_def
  set h : ℝ := Real.sqrt (1 - x) with hh_def
  set k : ℝ := Real.sqrt (1 - y) with hk_def
  set s : ℝ := k / 2 with hs_def
  set d₀ : ℝ := 1 - 2 * (1 - x / y) ^ 2 with hd0_def
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
  have hdet_inv : u ^ (-2 : ℤ) = (u ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  have hdet_le : 4 * x * y - x ^ 2 ≤ 4 / 3 := by
    rw [← hdet, hdet_inv, ← one_div]
    have hsq : 3 / 4 ≤ u ^ 2 := by
      have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      nlinarith [hu_lo, Real.sqrt_nonneg 3]
    rw [div_le_iff₀ (pow_pos hu_pos 2)]
    nlinarith
  have ha_pos : 0 < a := by
    have hx_pos : 0 < x := by linarith
    have h3x : 3 * x ^ 2 < 4 / 3 := by nlinarith
    have hx_lt : x < 2 / 3 := by nlinarith
    linarith [ha_def]
  have hab : b < a := by linarith [ha_def, hb_def]
  have ha_abs : |a| ≤ 1 / 1000 := by
    rw [abs_le]; constructor <;> linarith [ha_def]
  have hb_abs : |b| ≤ 1 / 1000 := by
    rw [abs_le]; constructor <;> linarith [hb_def]
  obtain ⟨Ea, Eb, Ec, hEa_lo, hEa_hi, hEb_lo, hEb_hi, hEc_lo, hEc_hi, hEeq⟩ :=
    hY.partVI_triangular_derivs a b b ha_abs hb_abs hb_abs
  -- Identify the terms in `hEeq` with `gainL s h`, `gainL s k`, and `u`
  have h1x : 1 / 3 + a = 1 - x := by linarith [ha_def]
  have h1y : 1 / 3 + b = 1 - y := by linarith [hb_def]
  have h2x : 2 / 3 - a = x := by linarith [ha_def]
  have h2y : 2 / 3 - b = y := by linarith [hb_def]
  have hdet_rpow : (4 * x * y - x ^ 2) ^ (-(1 / 2 : ℝ)) = u := by
    rw [← hdet, hdet_inv]
    have hinv_eq : (u ^ 2)⁻¹ = u ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hu_pos.le, Real.rpow_two]
    rw [hinv_eq, ← Real.rpow_mul hu_pos.le]
    norm_num
  have hE_ident : Real.pi / 4 + gainL s h + gainL s k - u = Ea * a + (Eb + Ec) * b := by
    have hsub : 4 * (2 / 3 - a) * (2 / 3 - b) -
        ((2 / 3 - a) + (2 / 3 - b) - (2 / 3 - b)) ^ 2 = 4 * x * y - x ^ 2 := by
      rw [h2x, h2y]; ring
    rw [h1x, h1y, hsub, hdet_rpow] at hEeq
    linarith
  -- Step 1: lower bound the unattenuated excess `E > 0.026 (a - b)`
  have hE_lower : (26 / 1000 : ℝ) * (a - b) < Real.pi / 4 + gainL s h + gainL s k - u := by
    rw [hE_ident]
    by_cases hb0 : 0 ≤ b
    · have h1 : (25 / 100 : ℝ) * (a - b) < Ea * (a - b) := by nlinarith only [hEa_lo, hab]
      have h2 : (46 / 1000 : ℝ) * b ≤ (Ea + Eb + Ec) * b := by
        nlinarith only [hEa_lo, hEb_lo, hEc_lo, hb0]
      linarith only [h1, h2, hab, hb0]
    · push Not at hb0
      have h1 : (25 / 100 : ℝ) * a < Ea * a := by nlinarith only [hEa_lo, ha_pos]
      have h2 : -(26 / 1000 : ℝ) * b < (Eb + Ec) * b := by
        nlinarith only [hEb_hi, hEc_hi, hb0]
      linarith only [h1, h2, ha_pos, hb0]
  -- Step 2: upper bound `gainL s k ≤ 3 / 5` directly from its formula
  have hk_sq : k ^ 2 = 1 - y := Real.sq_sqrt (by linarith only [hy_hi])
  have hk_lo : (57 / 100 : ℝ) < k := by
    have hk_nn : 0 ≤ k := Real.sqrt_nonneg _
    nlinarith only [hk_sq, hk_nn, hy_hi]
  have hk_hi : k < 58 / 100 := by
    have hk_nn : 0 ≤ k := Real.sqrt_nonneg _
    nlinarith only [hk_sq, hk_nn, hx_lo, hxy]
  have hs_pos : 0 < s := by linarith only [hs_def, hk_lo]
  have hgain_le : gainL s k ≤ 3 / 5 := by
    have hnot1 : ¬ (s ≤ 0 ∨ k < 1 / 2) := by push Not; exact ⟨hs_pos, by linarith only [hk_lo]⟩
    have hnot2 : ¬ (1 / 2 + s ≤ k) := by push Not; linarith only [hs_def, hk_hi]
    rw [gainL, ite_eq_right hnot1, ite_eq_right hnot2]
    dsimp only
    set a' : ℝ := k ^ 2 + 1 / 4 - s ^ 2 with ha'_def
    set b' : ℝ := k ^ 2 + s ^ 2 - 1 / 4 with hb'_def
    set c' : ℝ := Real.sqrt (k ^ 2 - a' ^ 2) with hc'_def
    have ha'_eq : a' = 3 / 4 * k ^ 2 + 1 / 4 := by rw [ha'_def, hs_def]; ring
    have hb'_eq : b' = 5 / 4 * k ^ 2 - 1 / 4 := by rw [hb'_def, hs_def]; ring
    have ha'_pos : 0 < a' := by nlinarith only [hk_sq, ha'_eq, hy_hi]
    have hb'_pos : 0 < b' := by nlinarith only [hk_sq, hb'_eq, hy_hi]
    have hb'_hi : b' < 17 / 100 := by nlinarith only [hk_sq, hb'_eq, hx_lo, hxy]
    have hc_sq : c' ^ 2 = k ^ 2 - a' ^ 2 := by
      apply Real.sq_sqrt; nlinarith only [hk_sq, ha'_eq, hx_lo, hxy, hy_hi]
    have hc_nn : 0 ≤ c' := Real.sqrt_nonneg _
    have hc_lo : (28 / 100 : ℝ) < c' := by
      nlinarith only [hc_sq, hc_nn, hk_sq, ha'_eq, hx_lo, hxy, hy_hi]
    have hc_hi : c' < 30 / 100 := by
      nlinarith only [hc_sq, hc_nn, hk_sq, ha'_eq, hx_lo, hxy, hy_hi]
    have hatan_a : 0 ≤ Real.arctan (c' / a') :=
      Real.arctan_nonneg.mpr (div_nonneg hc_nn ha'_pos.le)
    have hcb_gt1 : 1 < c' / b' := by
      rw [one_lt_div hb'_pos]; linarith only [hc_lo, hb'_hi]
    have hatan_b : Real.pi / 4 < Real.arctan (c' / b') := by
      rw [← Real.arctan_one]
      exact Real.arctan_strictMono hcb_gt1
    have hden_pos : 0 < 4 * Real.arctan (c' / b') := by linarith only [hatan_b, Real.pi_pos]
    rw [div_le_iff₀ hden_pos]
    have hnum : Real.pi * (2 * c' - Real.arctan (c' / a')) ≤ Real.pi * (3 / 5) := by
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      linarith only [hc_hi, hatan_a]
    have hden : Real.pi ≤ 4 * Real.arctan (c' / b') := by linarith only [hatan_b]
    nlinarith only [hnum, hden, Real.pi_pos]
  -- Step 3: combine with `hdouble` and `(1 - d₀) = 2 (a - b)² / y²`
  have hy_lo : (665 / 1000 : ℝ) < y := by linarith only [hx_lo, hxy]
  have hy_pos : 0 < y := by linarith only [hy_lo]
  have h1d0 : 1 - d₀ = 2 * ((a - b) / y) ^ 2 := by
    rw [hd0_def, ha_def, hb_def]
    have hxy_eq : 1 - x / y = (y - x) / y := by field_simp
    rw [hxy_eq]; ring
  have hloss_le : (1 - d₀) * gainL s k ≤ (26 / 1000 : ℝ) * (a - b) := by
    have hsq_le : ((a - b) / y) ^ 2 ≤ ((a - b) / (665 / 1000)) ^ 2 := by
      gcongr
    have h1d0_nn : 0 ≤ 1 - d₀ := by rw [h1d0]; positivity
    have h1d0_le : 1 - d₀ ≤ 5 * (a - b) ^ 2 := by
      rw [h1d0]
      have hinv : (1 / (665 / 1000 : ℝ)) ^ 2 ≤ 5 / 2 := by norm_num
      have hrew : ((a - b) / (665 / 1000 : ℝ)) ^ 2 = (a - b) ^ 2 * (1 / (665 / 1000 : ℝ)) ^ 2 := by ring
      nlinarith only [hsq_le, hinv, hrew, sq_nonneg (a - b)]
    have hgain_prod : (1 - d₀) * gainL s k ≤ (5 * (a - b) ^ 2) * (3 / 5) := by
      nlinarith only [h1d0_nn, h1d0_le, hgain_le]
    have hab_le : a - b ≤ 2 / 1000 := by linarith only [ha_def, hb_def, hx_lo, hy_hi]
    nlinarith only [hgain_prod, hab, hab_le]
  linarith only [hdouble, hE_lower, hloss_le]

/-- Full Part V.3 exclusion: no real `(x, y, u)` with `1/2 < x < y ≤ 8/10`, `√3/2 ≤ u ≤ 1`,
`u⁻² = 4xy - x²` satisfies both the single-label and attenuated double-label gain bounds. -/
theorem partV_no_cycle_params
    (hY : Input_Y)
    (x y u : ℝ)
    (hx_lo : 1 / 2 < x) (hxy : x < y) (hy_hi : y ≤ 8 / 10)
    (hu_lo : Real.sqrt 3 / 2 ≤ u) (hu_hi : u ≤ 1)
    (hdet : u ^ (-2 : ℤ) = 4 * x * y - x ^ 2)
    (hsingle : Real.pi / 4 + max 0 (gainL (1 / 2) (Real.sqrt (1 - x))) ≤ u)
    (hdouble :
      let h := Real.sqrt (1 - x)
      let k := Real.sqrt (1 - y)
      let d₀ := 1 - 2 * (1 - x / y) ^ 2
      ∀ s : ℝ, 0 < s → 2 * s ≤ k → Real.pi / 4 + max 0 (gainL s h) + d₀ * max 0 (gainL s k) ≤ u) :
    False := by
  obtain ⟨hx', hy'⟩ :=
    PartVSoundness.partV_enclosure_sound x y u hx_lo hxy hy_hi hu_lo hu_hi hdet hsingle hdouble
  have hk_pos : 0 < Real.sqrt (1 - y) := Real.sqrt_pos.mpr (by linarith)
  have hd0_nn : 0 ≤ 1 - 2 * (1 - x / y) ^ 2 := by
    have hy_pos : 0 < y := by linarith
    have h1 : 0 ≤ 1 - x / y := by rw [sub_nonneg, div_le_one hy_pos]; exact hxy.le
    have h2 : 1 - x / y ≤ 1 / 2 := by
      have : x / y ≥ 1 / 2 := by rw [ge_iff_le, le_div_iff₀ hy_pos]; linarith
      linarith
    nlinarith
  have hd := hdouble (Real.sqrt (1 - y) / 2) (by linarith) (by linarith)
  have hd' : Real.pi / 4 + gainL (Real.sqrt (1 - y) / 2) (Real.sqrt (1 - x)) +
      (1 - 2 * (1 - x / y) ^ 2) * gainL (Real.sqrt (1 - y) / 2) (Real.sqrt (1 - y)) ≤ u := by
    have h1 := le_max_right (0 : ℝ) (gainL (Real.sqrt (1 - y) / 2) (Real.sqrt (1 - x)))
    have h2 := le_max_right (0 : ℝ) (gainL (Real.sqrt (1 - y) / 2) (Real.sqrt (1 - y)))
    have h3 : (1 - 2 * (1 - x / y) ^ 2) * gainL (Real.sqrt (1 - y) / 2) (Real.sqrt (1 - y)) ≤
        (1 - 2 * (1 - x / y) ^ 2) * max 0 (gainL (Real.sqrt (1 - y) / 2) (Real.sqrt (1 - y))) :=
      mul_le_mul_of_nonneg_left h2 hd0_nn
    linarith [hd, h1, h3]
  exact partV_retained_impossible hY x y u hx' hxy hy' hu_lo hu_hi hdet hd'

end RotationsPlanar.PartVRetained
