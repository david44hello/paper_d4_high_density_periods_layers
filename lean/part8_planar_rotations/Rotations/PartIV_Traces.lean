-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rotations.Defs
public import Rotations.PartII_Horizontal
public import Rotations.PartIII_Geometry
public import Rotations.PartIV_Intermediate
public import Rotations.PartIV_SmallAngle
public import Rotations.SpectralTools

/-!
# Part IV.1–2: Aggregated traces for `x = y < z` and exclusion of shorter repeated pair
Version 1.00. Builds the aggregated diffraction measures `η, ζ` and operators `U_s`, proves
the scalar lens bound (1), contraction for `2s ≤ e` and bound (2), the second-moment
bound (3), and joint Bessel `η(E_n) + ζ(F_n) ≤ 1`, then rules out `x = y < z` via
`PartIV_Intermediate`, `PartIV_SmallAngle`, and `Input_Y.partIV_VI_boxes`.
-/

@[expose] public section
noncomputable section

namespace RotationsPlanar.PartIVTraces

open Real MeasureTheory Filter FourierTransform RotationsPlanar.PartIIHorizontal RotationsPlanar.SpectralTools
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical ComplexOrder

/-! ## Section 1: Analytic and angular-averaging lemmas for `diskOverlap`, `movingFrac`, `gainL`, `lensRatio` -/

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

/-- Elementary trig bound: `x * cos x ≤ sin x` for all `x ∈ [0, π/2]`. -/
private lemma mul_cos_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    x * Real.cos x ≤ Real.sin x := by
  have hmono : MonotoneOn (fun t : ℝ => Real.sin t - t * Real.cos t) (Set.Icc 0 (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) (by fun_prop) (by fun_prop)
    intro t ht
    rw [interior_Icc] at ht
    have h1 : HasDerivAt (fun u : ℝ => Real.sin u - u * Real.cos u)
        (Real.cos t - (1 * Real.cos t + t * -Real.sin t)) t :=
      (Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cos t))
    have hd : HasDerivAt (fun u : ℝ => Real.sin u - u * Real.cos u) (t * Real.sin t) t := by
      convert h1 using 1; ring
    rw [hd.deriv]
    exact mul_nonneg ht.1.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.pi_pos]))
  have h0 := hmono ⟨le_rfl, by positivity⟩ ⟨hx0, hx1⟩ hx0
  simp at h0; linarith

/-- `t ↦ arccos t - t * √(1 - t²)` is antitone on `[0, 1]`. -/
private lemma lens_aux_antitone :
    AntitoneOn (fun t : ℝ => Real.arccos t - t * Real.sqrt (1 - t ^ 2)) (Set.Icc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (by fun_prop)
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

/-- `d ↦ diskOverlap s s d` is antitone on `[0, ∞)` for `s > 0`. -/
private lemma diskOverlap_diag_antitone {s : ℝ} (hs : 0 < s) :
    AntitoneOn (fun d : ℝ => diskOverlap s s d) (Set.Ici 0) := by
  have heq : ∀ d : ℝ, 0 ≤ d →
      diskOverlap s s d = 2 * s ^ 2 *
        (Real.arccos (min 1 (d / (2 * s))) -
          min 1 (d / (2 * s)) * Real.sqrt (1 - (min 1 (d / (2 * s))) ^ 2)) := by
    intro d hd
    by_cases h2s : 2 * s ≤ d
    · have h1 : s ≤ 0 ∨ s ≤ 0 ∨ s + s ≤ d := Or.inr (Or.inr (by linarith))
      have hm : min 1 (d / (2 * s)) = 1 := min_eq_left ((one_le_div (by positivity)).mpr h2s)
      unfold diskOverlap
      rw [ite_eq_left h1, hm]; simp
    · push Not at h2s
      have hnot1 : ¬ (s ≤ 0 ∨ s ≤ 0 ∨ s + s ≤ d) := by push Not; exact ⟨hs, hs, by linarith⟩
      have hm : min 1 (d / (2 * s)) = d / (2 * s) :=
        min_eq_right ((div_le_one (by positivity)).mpr h2s.le)
      rw [hm]
      by_cases hd0 : d = 0
      · subst hd0
        unfold diskOverlap
        rw [ite_eq_right hnot1, ite_eq_left (by simp)]
        simp [Real.arccos_zero]; ring
      · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
        have hnot2 : ¬ (d ≤ |s - s|) := by simp; exact hd_pos
        unfold diskOverlap
        rw [ite_eq_right hnot1, ite_eq_right hnot2]
        dsimp only
        have ha : (d ^ 2 + s ^ 2 - s ^ 2) / (2 * d) = d / 2 := by field_simp [hd_pos.ne']; ring
        have has : (d / 2) / s = d / (2 * s) := by field_simp [hs.ne']
        have hc : Real.sqrt (s ^ 2 - (d / 2) ^ 2) = s * Real.sqrt (1 - (d / (2 * s)) ^ 2) := by
          have h1 : s ^ 2 - (d / 2) ^ 2 = s ^ 2 * (1 - (d / (2 * s)) ^ 2) := by field_simp [hs.ne']
          rw [h1, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
        rw [ha, has, hc]; field_simp [hs.ne']; ring
  intro d₁ hd₁ d₂ hd₂ hle
  dsimp only
  rw [heq d₁ hd₁, heq d₂ hd₂]
  have hm1 : min 1 (d₁ / (2 * s)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg hd₁ (by positivity)), min_le_left _ _⟩
  have hm2 : min 1 (d₂ / (2 * s)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg hd₂ (by positivity)), min_le_left _ _⟩
  have hmin_le : min 1 (d₁ / (2 * s)) ≤ min 1 (d₂ / (2 * s)) :=
    min_le_min le_rfl (div_le_div_of_nonneg_right hle (by positivity))
  exact mul_le_mul_of_nonneg_left (lens_aux_antitone hm1 hm2 hmin_le) (by positivity)

/-- Auxiliary identity `arctan (√(1 - t²) / t) = arccos t` for `t ∈ (0, 1]`. -/
private lemma arctan_sqrt_div_eq_arccos {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.arctan (Real.sqrt (1 - t ^ 2) / t) = Real.arccos t := by
  have hcos : Real.cos (Real.arccos t) = t := Real.cos_arccos (by linarith) ht1
  have hsin : Real.sin (Real.arccos t) = Real.sqrt (1 - t ^ 2) := Real.sin_arccos t
  have htan : Real.tan (Real.arccos t) = Real.sqrt (1 - t ^ 2) / t := by
    rw [Real.tan_eq_sin_div_cos, hsin, hcos]
  rw [← htan, Real.arctan_tan]
  · linarith [Real.arccos_nonneg t, Real.pi_pos]
  · exact Real.arccos_lt_pi_div_two.mpr ht0

/-- Exact identity `diskOverlap (1/2) s r = (π s² - gainL s r) * movingFrac s r` for
`0 < s ≤ 1/2` and `1/2 ≤ r < 1/2 + s`. -/
private lemma diskOverlap_eq_gainL_mul_movingFrac {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hr0 : 1 / 2 ≤ r) (hr1 : r < 1 / 2 + s) :
    diskOverlap (1 / 2) s r = (Real.pi * s ^ 2 - gainL s r) * movingFrac s r := by
  set a : ℝ := r ^ 2 + 1 / 4 - s ^ 2 with ha_def
  set b : ℝ := r ^ 2 + s ^ 2 - 1 / 4 with hb_def
  have hr_pos : 0 < r := by linarith
  have ha_pos : 0 < a := by rw [ha_def]; nlinarith [hs0, hs1, hr0]
  have hb_pos : 0 < b := by rw [hb_def]; nlinarith [hs0, hr0]
  have hrad_pos : 0 < r ^ 2 - a ^ 2 := by
    have hfac : r ^ 2 - a ^ 2 = (r + s - 1 / 2) * (1 / 2 + s - r) * (r + 1 / 2 - s) * (r + 1 / 2 + s) := by
      dsimp [a]; ring
    rw [hfac]
    have h1 : 0 < r + s - 1 / 2 := by linarith
    have h2 : 0 < 1 / 2 + s - r := by linarith
    have h3 : 0 < r + 1 / 2 - s := by linarith
    have h4 : 0 < r + 1 / 2 + s := by linarith
    positivity
  have hrad_eq_b : (2 * r * s) ^ 2 - b ^ 2 = r ^ 2 - a ^ 2 := by dsimp [a, b]; ring
  set c : ℝ := Real.sqrt (r ^ 2 - a ^ 2) with hc_def
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hrad_pos
  have ha_lt_r : a < r := by nlinarith [hrad_pos, ha_pos, hr_pos]
  have hb_lt_2rs : b < 2 * r * s := by nlinarith [hrad_pos, hrad_eq_b, hb_pos, mul_pos hr_pos hs0]
  have hca_eq : Real.arctan (c / a) = Real.arccos (a / r) := by
    have h1 : c / a = Real.sqrt (1 - (a / r) ^ 2) / (a / r) := by
      have hsq : 1 - (a / r) ^ 2 = (r ^ 2 - a ^ 2) / r ^ 2 := by field_simp [hr_pos.ne']
      rw [hsq, Real.sqrt_div hrad_pos.le, Real.sqrt_sq hr_pos.le, ← hc_def]
      field_simp [hr_pos.ne', ha_pos.ne']
    rw [h1]
    exact arctan_sqrt_div_eq_arccos (div_pos ha_pos hr_pos) ((div_le_one hr_pos).mpr ha_lt_r.le)
  have hcb_eq : Real.arctan (c / b) = Real.arccos (b / (2 * r * s)) := by
    have h2rs : 0 < 2 * r * s := by positivity
    have h1 : c / b = Real.sqrt (1 - (b / (2 * r * s)) ^ 2) / (b / (2 * r * s)) := by
      have hsq : 1 - (b / (2 * r * s)) ^ 2 = (r ^ 2 - a ^ 2) / (2 * r * s) ^ 2 := by
        rw [← hrad_eq_b]; field_simp [h2rs.ne']
      rw [hsq, Real.sqrt_div hrad_pos.le, Real.sqrt_sq h2rs.le, ← hc_def]
      field_simp [h2rs.ne', hb_pos.ne']
    rw [h1]
    exact arctan_sqrt_div_eq_arccos (div_pos hb_pos h2rs) ((div_le_one h2rs).mpr hb_lt_2rs.le)
  have hβ_pos : 0 < Real.arccos (b / (2 * r * s)) := by
    rw [Real.arccos_pos, div_lt_one (by positivity)]; exact hb_lt_2rs
  have hdo : diskOverlap (1 / 2) s r =
      (1 / 4) * Real.arccos (a / r) + s ^ 2 * Real.arccos (b / (2 * r * s)) - c / 2 := by
    have hnot1 : ¬ ((1 / 2 : ℝ) ≤ 0 ∨ s ≤ 0 ∨ 1 / 2 + s ≤ r) := by push Not; exact ⟨by norm_num, hs0, hr1⟩
    have hnot2 : ¬ (r ≤ |(1 / 2 : ℝ) - s|) := by
      rw [abs_of_nonneg (by linarith)]; linarith
    unfold diskOverlap
    rw [ite_eq_right hnot1, ite_eq_right hnot2]
    dsimp only
    have h1 : (r ^ 2 + (1 / 2 : ℝ) ^ 2 - s ^ 2) / (2 * r) / (1 / 2) = a / r := by
      dsimp [a]; field_simp [hr_pos.ne']; ring
    have h2 : (r ^ 2 + s ^ 2 - (1 / 2 : ℝ) ^ 2) / (2 * r) / s = b / (2 * r * s) := by
      dsimp [b]; field_simp [hr_pos.ne', hs0.ne']; ring
    have h3 : r * Real.sqrt ((1 / 2 : ℝ) ^ 2 - ((r ^ 2 + (1 / 2 : ℝ) ^ 2 - s ^ 2) / (2 * r)) ^ 2) = c / 2 := by
      have hsq : (1 / 2 : ℝ) ^ 2 - ((r ^ 2 + (1 / 2 : ℝ) ^ 2 - s ^ 2) / (2 * r)) ^ 2 = (r ^ 2 - a ^ 2) / (2 * r) ^ 2 := by
        dsimp [a]; field_simp [hr_pos.ne']; ring
      rw [hsq, Real.sqrt_div hrad_pos.le, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * r), ← hc_def]
      field_simp [hr_pos.ne']
    rw [h1, h2, h3]; ring
  have hgl : gainL s r = Real.pi * (2 * c - Real.arccos (a / r)) / (4 * Real.arccos (b / (2 * r * s))) := by
    have hnot1 : ¬ (s ≤ 0 ∨ r < 1 / 2) := by push Not; exact ⟨hs0, hr0⟩
    have hnot2 : ¬ (1 / 2 + s ≤ r) := not_le.mpr hr1
    unfold gainL
    rw [ite_eq_right hnot1, ite_eq_right hnot2]
    dsimp only
    rw [← ha_def, ← hb_def, ← hc_def, hca_eq, hcb_eq]
  have hmf : movingFrac s r = Real.arccos (b / (2 * r * s)) / Real.pi := by
    have hnot1 : ¬ (s ≤ 0 ∨ r < 0 ∨ 1 / 2 + s ≤ r ∨ r + 1 / 2 ≤ s) := by
      push Not; exact ⟨hs0, by linarith, hr1, by linarith⟩
    have hnot2 : ¬ (r + s < 1 / 2 ∨ r + s = 1 / 2 ∧ 0 < r) := by
      push Not; exact ⟨by linarith, fun h => by linarith⟩
    unfold movingFrac
    rw [ite_eq_right hnot1, ite_eq_right hnot2, ← hb_def]
  set β_val : ℝ := Real.arccos (b / (2 * r * s)) with hβ_val_def
  rw [hdo, hgl, hmf]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi_ne, hβ_pos.ne']
  ring

/-- Identity `gainL (1/2) r = π/4 - lensRatio r` for `1/2 ≤ r < 1`. -/
private lemma gainL_half_eq_lensRatio {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1) :
    gainL (1 / 2) r = Real.pi / 4 - lensRatio r := by
  have hr_pos : 0 < r := by linarith
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have hnot1 : ¬ ((1 / 2 : ℝ) ≤ 0 ∨ r < 1 / 2) := by push Not; exact ⟨by norm_num, hr0⟩
  have hnot2 : ¬ (1 / 2 + 1 / 2 ≤ r) := by linarith
  unfold gainL lensRatio
  rw [ite_eq_right hnot1, ite_eq_right hnot2]
  dsimp only
  have ha : r ^ 2 + 1 / 4 - (1 / 2 : ℝ) ^ 2 = r ^ 2 := by ring
  have hb : r ^ 2 + (1 / 2 : ℝ) ^ 2 - 1 / 4 = r ^ 2 := by ring
  rw [ha, hb]
  have hc : Real.sqrt (r ^ 2 - (r ^ 2) ^ 2) = r * Real.sqrt (1 - r ^ 2) := by
    have : r ^ 2 - (r ^ 2) ^ 2 = r ^ 2 * (1 - r ^ 2) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le]
  rw [hc]
  have hdiv : r * Real.sqrt (1 - r ^ 2) / r ^ 2 = Real.sqrt (1 - r ^ 2) / r := by
    field_simp [hr_pos.ne']
  rw [hdiv, arctan_sqrt_div_eq_arccos hr_pos hr1.le]
  have hsin2 : Real.sin (2 * Real.arccos r) = 2 * r * Real.sqrt (1 - r ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arccos, Real.cos_arccos (by linarith) hr1.le]; ring
  have hθ_pos : 0 < Real.arccos r := Real.arccos_pos.mpr hr1
  rw [hsin2]
  field_simp [hθ_pos.ne']
  ring

/-- Core trig inequality behind monotonicity of `gainL s`:
for `0 < A ≤ B < π/2`, `r > 0`, `s > 0`, `a = r cos A`, `c = r sin A = 2 r s sin B`,
`2 r sin B = sin A cos B + cos A sin B`, we have `a * ((1/4) A + s² B - c/2) ≤ c² B`. -/
private lemma gainL_deriv_num_nonpos {s r a c A B : ℝ}
    (hr_pos : 0 < r) (hA0 : 0 < A) (hA1 : A < Real.pi / 2)
    (hB0 : 0 < B) (hB1 : B < Real.pi / 2) (hAB : A ≤ B)
    (ha_eq : a = r * Real.cos A) (hc_eq : c = r * Real.sin A)
    (hs_eq : 2 * s * Real.sin B = Real.sin A)
    (h2r_eq : 2 * r * Real.sin B = Real.sin A * Real.cos B + Real.cos A * Real.sin B) :
    a * ((1 / 4) * A + s ^ 2 * B - c / 2) - c ^ 2 * B ≤ 0 := by
  have hsinA_pos : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA0 (by linarith [Real.pi_pos])
  have hsinB_pos : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB0 (by linarith [Real.pi_pos])
  have hcosA_pos : 0 < Real.cos A := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hA1⟩
  have hcosB_pos : 0 < Real.cos B := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hB1⟩
  set F : ℝ := (1 / 4) * A + s ^ 2 * B - c / 2
  have hF_mul : 4 * (Real.sin B) ^ 2 * F =
      A * (Real.sin B) ^ 2 + (Real.sin A) ^ 2 * B -
        Real.sin A * Real.sin B * (Real.sin A * Real.cos B + Real.cos A * Real.sin B) := by
    have h1 : 4 * (Real.sin B) ^ 2 * (s ^ 2 * B) = (2 * s * Real.sin B) ^ 2 * B := by ring
    have h2 : 4 * (Real.sin B) ^ 2 * (c / 2) = (2 * r * Real.sin B) * Real.sin A * Real.sin B := by
      rw [hc_eq]; ring
    have h3 : 4 * (Real.sin B) ^ 2 * F =
        A * (Real.sin B) ^ 2 + 4 * (Real.sin B) ^ 2 * (s ^ 2 * B) - 4 * (Real.sin B) ^ 2 * (c / 2) := by
      dsimp [F]; ring
    rw [h3, h1, h2, hs_eq, h2r_eq]; ring
  have hcsq_mul : 4 * (Real.sin B) ^ 2 * (c ^ 2 * B) =
      2 * r * (Real.sin A) ^ 2 * B * Real.sin B * (Real.sin A * Real.cos B + Real.cos A * Real.sin B) := by
    rw [hc_eq]
    have : 4 * (Real.sin B) ^ 2 * ((r * Real.sin A) ^ 2 * B) =
        2 * r * (Real.sin A) ^ 2 * B * Real.sin B * (2 * r * Real.sin B) := by ring
    rw [this, h2r_eq]
  have hQ_eq : 4 * (Real.sin B) ^ 2 * (a * F - c ^ 2 * B) =
      r * (Real.cos A * (A - Real.sin A * Real.cos A) * (Real.sin B) ^ 2 +
           Real.cos A * (B - Real.sin B * Real.cos B) * (Real.sin A) ^ 2 -
           2 * B * Real.cos A * (Real.sin A) ^ 2 * (Real.sin B) ^ 2 -
           2 * B * (Real.sin A) ^ 3 * Real.sin B * Real.cos B) := by
    calc 4 * (Real.sin B) ^ 2 * (a * F - c ^ 2 * B)
        = a * (4 * (Real.sin B) ^ 2 * F) - 4 * (Real.sin B) ^ 2 * (c ^ 2 * B) := by ring
      _ = (r * Real.cos A) * (A * (Real.sin B) ^ 2 + (Real.sin A) ^ 2 * B -
            Real.sin A * Real.sin B * (Real.sin A * Real.cos B + Real.cos A * Real.sin B)) -
          2 * r * (Real.sin A) ^ 2 * B * Real.sin B * (Real.sin A * Real.cos B + Real.cos A * Real.sin B) := by
          rw [hF_mul, hcsq_mul, ← ha_eq]
      _ = r * (Real.cos A * (A - Real.sin A * Real.cos A) * (Real.sin B) ^ 2 +
               Real.cos A * (B - Real.sin B * Real.cos B) * (Real.sin A) ^ 2 -
               2 * B * Real.cos A * (Real.sin A) ^ 2 * (Real.sin B) ^ 2 -
               2 * B * (Real.sin A) ^ 3 * Real.sin B * Real.cos B) := by ring
  have hA_bd : A - Real.sin A * Real.cos A ≤ A * (Real.sin A) ^ 2 := by
    have h1 := mul_cos_le_sin hA0.le hA1.le
    have h2 := Real.sin_sq_add_cos_sq A
    nlinarith [hcosA_pos]
  have hB_bd : B - Real.sin B * Real.cos B ≤ B * (Real.sin B) ^ 2 := by
    have h1 := mul_cos_le_sin hB0.le hB1.le
    have h2 := Real.sin_sq_add_cos_sq B
    nlinarith [hcosB_pos]
  have hterm1 : Real.cos A * (A - Real.sin A * Real.cos A) * (Real.sin B) ^ 2 ≤
      B * Real.cos A * (Real.sin A) ^ 2 * (Real.sin B) ^ 2 := by
    have h1 : A - Real.sin A * Real.cos A ≤ B * (Real.sin A) ^ 2 :=
      le_trans hA_bd (mul_le_mul_of_nonneg_right hAB (sq_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 hcosA_pos.le
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.sin B))
    linarith
  have hterm2 : Real.cos A * (B - Real.sin B * Real.cos B) * (Real.sin A) ^ 2 ≤
      B * Real.cos A * (Real.sin A) ^ 2 * (Real.sin B) ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left hB_bd hcosA_pos.le
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.sin A))
    linarith
  have hterm4 : 0 ≤ 2 * B * (Real.sin A) ^ 3 * Real.sin B * Real.cos B := by positivity
  have hQ_le0 : 4 * (Real.sin B) ^ 2 * (a * F - c ^ 2 * B) ≤ 0 := by
    rw [hQ_eq]
    exact mul_nonpos_of_nonneg_of_nonpos hr_pos.le (by linarith)
  have h4s : 0 < 4 * (Real.sin B) ^ 2 := by positivity
  nlinarith

/-- `gainL s` is monotone on `[1/2, 1/2 + s)` for `0 < s ≤ 1/2`. -/
private lemma gainL_monotoneOn {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) :
    MonotoneOn (gainL s) (Set.Ico (1 / 2) (1 / 2 + s)) := by
  let a : ℝ → ℝ := fun r => r ^ 2 + 1 / 4 - s ^ 2
  let b : ℝ → ℝ := fun r => r ^ 2 + s ^ 2 - 1 / 4
  let c : ℝ → ℝ := fun r => Real.sqrt (r ^ 2 - (a r) ^ 2)
  let α : ℝ → ℝ := fun r => Real.arccos (a r / r)
  let β : ℝ → ℝ := fun r => Real.arccos (b r / (2 * r * s))
  let F : ℝ → ℝ := fun r => (1 / 4) * α r + s ^ 2 * β r - c r / 2
  have hgeom : ∀ r ∈ Set.Ico (1 / 2) (1 / 2 + s),
      0 < r ∧ 0 < a r ∧ 0 < b r ∧ 0 < r ^ 2 - (a r) ^ 2 ∧
      (2 * r * s) ^ 2 - (b r) ^ 2 = r ^ 2 - (a r) ^ 2 ∧
      a r < r ∧ b r < 2 * r * s ∧ 0 < c r ∧ 0 < α r ∧ 0 < β r := by
    intro r ⟨hr0, hr1⟩
    have hr_pos : 0 < r := by linarith
    have ha_pos : 0 < a r := by dsimp [a]; nlinarith [hs0, hs1, hr0]
    have hb_pos : 0 < b r := by dsimp [b]; nlinarith [hs0, hr0]
    have hrad : 0 < r ^ 2 - (a r) ^ 2 := by
      have hfac : r ^ 2 - (a r) ^ 2 = (r + s - 1 / 2) * (1 / 2 + s - r) * (r + 1 / 2 - s) * (r + 1 / 2 + s) := by
        dsimp [a]; ring
      rw [hfac]
      have h1 : 0 < r + s - 1 / 2 := by linarith
      have h2 : 0 < 1 / 2 + s - r := by linarith
      have h3 : 0 < r + 1 / 2 - s := by linarith
      have h4 : 0 < r + 1 / 2 + s := by linarith
      positivity
    have hrad_b : (2 * r * s) ^ 2 - (b r) ^ 2 = r ^ 2 - (a r) ^ 2 := by dsimp [a, b]; ring
    have ha_lt : a r < r := by nlinarith [hrad, ha_pos, hr_pos]
    have hb_lt : b r < 2 * r * s := by nlinarith [hrad, hrad_b, hb_pos, mul_pos hr_pos hs0]
    have hc_pos : 0 < c r := Real.sqrt_pos.mpr hrad
    have hα_pos : 0 < α r := by dsimp [α]; rw [Real.arccos_pos, div_lt_one hr_pos]; exact ha_lt
    have hβ_pos : 0 < β r := by dsimp [β]; rw [Real.arccos_pos, div_lt_one (by positivity)]; exact hb_lt
    exact ⟨hr_pos, ha_pos, hb_pos, hrad, hrad_b, ha_lt, hb_lt, hc_pos, hα_pos, hβ_pos⟩
  have hgain_eq : ∀ r ∈ Set.Ico (1 / 2) (1 / 2 + s),
      gainL s r = Real.pi * (s ^ 2 - F r / β r) := by
    intro r hr
    have ⟨hr_pos, _, _, hrad, _, _, _, _, _, hβ_pos⟩ := hgeom r hr
    have h1 := diskOverlap_eq_gainL_mul_movingFrac hs0 hs1 hr.1 hr.2
    have hmf : movingFrac s r = β r / Real.pi := by
      have hnot1 : ¬ (s ≤ 0 ∨ r < 0 ∨ 1 / 2 + s ≤ r ∨ r + 1 / 2 ≤ s) := by
        push Not; exact ⟨hs0, by linarith [hr.1], hr.2, by linarith [hr.1, hs1]⟩
      have hnot2 : ¬ (r + s < 1 / 2 ∨ r + s = 1 / 2 ∧ 0 < r) := by
        push Not; exact ⟨by linarith [hr.1], fun h => by linarith [hr.1]⟩
      unfold movingFrac; rw [ite_eq_right hnot1, ite_eq_right hnot2]
    have hdo : diskOverlap (1 / 2) s r = F r := by
      have hnot1 : ¬ ((1 / 2 : ℝ) ≤ 0 ∨ s ≤ 0 ∨ 1 / 2 + s ≤ r) := by
        push Not; exact ⟨by norm_num, hs0, hr.2⟩
      have hnot2 : ¬ (r ≤ |(1 / 2 : ℝ) - s|) := by rw [abs_of_nonneg (by linarith)]; linarith [hr.1]
      unfold diskOverlap; rw [ite_eq_right hnot1, ite_eq_right hnot2]; dsimp only [F, α, β, c]
      have h1' : (r ^ 2 + (1 / 2 : ℝ) ^ 2 - s ^ 2) / (2 * r) / (1 / 2) = a r / r := by
        dsimp [a]; field_simp [hr_pos.ne']; ring
      have h2' : (r ^ 2 + s ^ 2 - (1 / 2 : ℝ) ^ 2) / (2 * r) / s = b r / (2 * r * s) := by
        dsimp [b]; field_simp [hr_pos.ne', hs0.ne']; ring
      have h3' : r * Real.sqrt ((1 / 2 : ℝ) ^ 2 - ((r ^ 2 + (1 / 2 : ℝ) ^ 2 - s ^ 2) / (2 * r)) ^ 2) =
          Real.sqrt (r ^ 2 - (a r) ^ 2) / 2 := by
        have hsq : (1 / 2 : ℝ) ^ 2 - ((r ^ 2 + (1 / 2 : ℝ) ^ 2 - s ^ 2) / (2 * r)) ^ 2 =
            (r ^ 2 - (a r) ^ 2) / (2 * r) ^ 2 := by dsimp [a]; field_simp [hr_pos.ne']; ring
        rw [hsq, Real.sqrt_div hrad.le, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * r)]
        field_simp [hr_pos.ne']
      rw [h1', h2', h3']; ring
    rw [hdo, hmf] at h1
    set βv : ℝ := β r
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hβ_ne : βv ≠ 0 := hβ_pos.ne'
    field_simp [hpi_ne, hβ_ne] at h1 ⊢
    linarith
  have hderiv : ∀ r ∈ Set.Ioo (1 / 2) (1 / 2 + s),
      HasDerivAt (fun x => F x / β x) ((a r * F r - (c r) ^ 2 * β r) / (r * c r * (β r) ^ 2)) r := by
    intro r hr
    have hr' : r ∈ Set.Ico (1 / 2) (1 / 2 + s) := ⟨hr.1.le, hr.2⟩
    have ⟨hr_pos, ha_pos, hb_pos, hrad, hrad_b, ha_lt, hb_lt, hc_pos, _, hβ_pos⟩ := hgeom r hr'
    have h2rs : 0 < 2 * r * s := by positivity
    have hda : HasDerivAt a (2 * r) r := by
      have h0 : HasDerivAt (fun x : ℝ => x ^ 2 + 1 / 4 - s ^ 2) (2 * r ^ 1 + 0 - 0) r :=
        ((hasDerivAt_pow 2 r).fun_add (hasDerivAt_const r (1 / 4 : ℝ))).fun_sub (hasDerivAt_const r (s ^ 2))
      convert h0 using 1; ring
    have hdb : HasDerivAt b (2 * r) r := by
      have h0 : HasDerivAt (fun x : ℝ => x ^ 2 + s ^ 2 - 1 / 4) (2 * r ^ 1 + 0 - 0) r :=
        ((hasDerivAt_pow 2 r).fun_add (hasDerivAt_const r (s ^ 2))).fun_sub (hasDerivAt_const r (1 / 4 : ℝ))
      convert h0 using 1; ring
    have hdar : HasDerivAt (fun x => a x / x) (b r / r ^ 2) r := by
      have h0 : HasDerivAt (fun x => a x / x) ((2 * r * r - a r * 1) / r ^ 2) r :=
        hda.fun_div (hasDerivAt_id r) hr_pos.ne'
      convert h0 using 1; dsimp [a, b]; field_simp [hr_pos.ne']; ring
    have hdbr : HasDerivAt (fun x => b x / (2 * x * s)) (a r / (2 * r ^ 2 * s)) r := by
      have hden : HasDerivAt (fun x : ℝ => 2 * x * s) (2 * s) r := by
        have h0 : HasDerivAt (fun x : ℝ => (2 : ℝ) * x * s) ((0 * r + 2 * 1) * s + 2 * r * 0) r :=
          ((hasDerivAt_const r (2 : ℝ)).fun_mul (hasDerivAt_id r)).fun_mul (hasDerivAt_const r s)
        convert h0 using 1; ring
      have h0 : HasDerivAt (fun x => b x / (2 * x * s)) ((2 * r * (2 * r * s) - b r * (2 * s)) / (2 * r * s) ^ 2) r :=
        hdb.fun_div hden h2rs.ne'
      convert h0 using 1; dsimp [a, b]; field_simp [hr_pos.ne', hs0.ne']; ring
    have hrt_a : Real.sqrt (1 - (a r / r) ^ 2) = c r / r := by
      have h1 : 1 - (a r / r) ^ 2 = (r ^ 2 - (a r) ^ 2) / r ^ 2 := by field_simp [hr_pos.ne']
      rw [h1, Real.sqrt_div hrad.le, Real.sqrt_sq hr_pos.le]
    have hrt_b : Real.sqrt (1 - (b r / (2 * r * s)) ^ 2) = c r / (2 * r * s) := by
      have h1 : 1 - (b r / (2 * r * s)) ^ 2 = (r ^ 2 - (a r) ^ 2) / (2 * r * s) ^ 2 := by
        rw [← hrad_b]; field_simp [h2rs.ne']
      rw [h1, Real.sqrt_div hrad.le, Real.sqrt_sq h2rs.le]
    have hdα : HasDerivAt α (-(b r / (r * c r))) r := by
      have h1 : HasDerivAt (Real.arccos ∘ fun x => a x / x)
          (-(1 / Real.sqrt (1 - (a r / r) ^ 2)) * (b r / r ^ 2)) r :=
        HasDerivAt.comp r (Real.hasDerivAt_arccos (x := a r / r) (by linarith [div_pos ha_pos hr_pos])
          ((div_lt_one hr_pos).mpr ha_lt).ne) hdar
      have hα_eq : α = Real.arccos ∘ fun x => a x / x := rfl
      rw [hα_eq]; convert h1 using 1
      rw [hrt_a]; field_simp [hr_pos.ne', hc_pos.ne']
    have hdβ : HasDerivAt β (-(a r / (r * c r))) r := by
      have h1 : HasDerivAt (Real.arccos ∘ fun x => b x / (2 * x * s))
          (-(1 / Real.sqrt (1 - (b r / (2 * r * s)) ^ 2)) * (a r / (2 * r ^ 2 * s))) r :=
        HasDerivAt.comp r (Real.hasDerivAt_arccos (x := b r / (2 * r * s)) (by linarith [div_pos hb_pos h2rs])
          ((div_lt_one h2rs).mpr hb_lt).ne) hdbr
      have hβ_eq : β = Real.arccos ∘ fun x => b x / (2 * x * s) := rfl
      rw [hβ_eq]; convert h1 using 1
      rw [hrt_b]; field_simp [hr_pos.ne', hs0.ne', hc_pos.ne']
    have hdc : HasDerivAt c (r * (1 - 2 * a r) / c r) r := by
      have ha2 : HasDerivAt (fun x => (a x) ^ 2) (2 * (a r) ^ 1 * (2 * r)) r := hda.pow 2
      have hq : HasDerivAt (fun x => x ^ 2 - (a x) ^ 2) (2 * r * (1 - 2 * a r)) r := by
        have h0 : HasDerivAt (fun x => x ^ 2 - (a x) ^ 2) (2 * r ^ 1 - 2 * (a r) ^ 1 * (2 * r)) r :=
          (hasDerivAt_pow 2 r).fun_sub ha2
        convert h0 using 1; ring
      have h1 := hasDerivAt_sqrt_pos hq hrad
      convert h1 using 1; field_simp [hc_pos.ne']; dsimp [c]
    have hdF : HasDerivAt F (-(c r / r)) r := by
      have h1 : HasDerivAt (fun x => (1 / 4) * α x + s ^ 2 * β x - c x / 2)
          ((1 / 4) * -(b r / (r * c r)) + s ^ 2 * -(a r / (r * c r)) - (r * (1 - 2 * a r) / c r) / 2) r :=
        ((hdα.const_mul (1 / 4 : ℝ)).fun_add (hdβ.const_mul (s ^ 2))).fun_sub (hdc.div_const 2)
      convert h1 using 1
      have hcsq : (c r) ^ 2 = r ^ 2 - (a r) ^ 2 := Real.sq_sqrt hrad.le
      field_simp [hr_pos.ne', hc_pos.ne']
      dsimp [a, b] at hcsq ⊢; nlinarith [hcsq]
    have hdQ := hdF.fun_div hdβ hβ_pos.ne'
    convert hdQ using 1
    field_simp [hr_pos.ne', hc_pos.ne', hβ_pos.ne']; ring
  have hanti : AntitoneOn (fun r => F r / β r) (Set.Ico (1 / 2) (1 / 2 + s)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico (1 / 2) (1 / 2 + s))
    · refine ContinuousOn.div ?_ ?_ (fun r hr => (hgeom r hr).2.2.2.2.2.2.2.2.2.ne')
      · dsimp [F, α, β, c, a, b]
        refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) (by fun_prop)
        · exact continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn
            (ContinuousOn.div (by fun_prop) continuousOn_id (fun r hr => (hgeom r hr).1.ne')))
        · exact continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn
            (ContinuousOn.div (by fun_prop) (by fun_prop) (fun r hr => by
              have := (hgeom r hr).1; positivity)))
      · dsimp [β, b]
        exact Real.continuous_arccos.comp_continuousOn
          (ContinuousOn.div (by fun_prop) (by fun_prop) (fun r hr => by
            have := (hgeom r hr).1; positivity))
    · intro r hr
      rw [interior_Ico] at hr
      exact (hderiv r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ico] at hr
      rw [(hderiv r hr).deriv]
      have hr' : r ∈ Set.Ico (1 / 2) (1 / 2 + s) := ⟨hr.1.le, hr.2⟩
      have ⟨hr_pos, ha_pos, hb_pos, hrad, hrad_b, ha_lt, hb_lt, hc_pos, hα_pos, hβ_pos⟩ := hgeom r hr'
      have h2rs : 0 < 2 * r * s := by positivity
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      have hrt_a : Real.sqrt (1 - (a r / r) ^ 2) = c r / r := by
        have h1 : 1 - (a r / r) ^ 2 = (r ^ 2 - (a r) ^ 2) / r ^ 2 := by field_simp [hr_pos.ne']
        rw [h1, Real.sqrt_div hrad.le, Real.sqrt_sq hr_pos.le]
      have hrt_b : Real.sqrt (1 - (b r / (2 * r * s)) ^ 2) = c r / (2 * r * s) := by
        have h1 : 1 - (b r / (2 * r * s)) ^ 2 = (r ^ 2 - (a r) ^ 2) / (2 * r * s) ^ 2 := by
          rw [← hrad_b]; field_simp [h2rs.ne']
        rw [h1, Real.sqrt_div hrad.le, Real.sqrt_sq h2rs.le]
      have hcosA : Real.cos (α r) = a r / r :=
        Real.cos_arccos (by linarith [div_pos ha_pos hr_pos]) ((div_le_one hr_pos).mpr ha_lt.le)
      have hsinA : Real.sin (α r) = c r / r := by rw [Real.sin_arccos, hrt_a]
      have hcosB : Real.cos (β r) = b r / (2 * r * s) :=
        Real.cos_arccos (by linarith [div_pos hb_pos h2rs]) ((div_le_one h2rs).mpr hb_lt.le)
      have hsinB : Real.sin (β r) = c r / (2 * r * s) := by rw [Real.sin_arccos, hrt_b]
      have hA_lt : α r < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (div_pos ha_pos hr_pos)
      have hB_lt : β r < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (div_pos hb_pos h2rs)
      have hAB_le : α r ≤ β r := by
        have hsin_le : Real.sin (α r) ≤ Real.sin (β r) := by
          rw [hsinA, hsinB, div_le_div_iff₀ hr_pos h2rs]
          nlinarith [mul_pos hc_pos hr_pos, hs1]
        by_contra hgt; push Not at hgt
        have hlt := Real.strictMonoOn_sin
          ⟨by linarith [hβ_pos, Real.pi_pos], hB_lt.le⟩
          ⟨by linarith [hα_pos, Real.pi_pos], hA_lt.le⟩ hgt
        linarith
      exact gainL_deriv_num_nonpos hr_pos hα_pos hA_lt hβ_pos hB_lt hAB_le
        (by rw [hcosA]; field_simp [hr_pos.ne'])
        (by rw [hsinA]; field_simp [hr_pos.ne'])
        (by rw [hsinA, hsinB]; field_simp [hr_pos.ne', hs0.ne'])
        (by rw [hsinA, hcosA, hsinB, hcosB]
            have hab : a r + b r = 2 * r ^ 2 := by dsimp [a, b]; ring
            field_simp [hr_pos.ne', hs0.ne']; nlinarith [hab])
  intro r₁ hr₁ r₂ hr₂ hle
  rw [hgain_eq r₁ hr₁, hgain_eq r₂ hr₂]
  have h1 := hanti hr₁ hr₂ hle
  nlinarith [Real.pi_pos]

/-- Pointwise bound `diskOverlap (1/2) s r ≤ (π s² - gainL s r₀) * movingFrac s r` for
all `0 < s ≤ 1/2`, `1/2 ≤ r₀ ≤ r`. -/
private lemma diskOverlap_le_gainL_mul_movingFrac {s r₀ r : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hr0 : 1 / 2 ≤ r₀) (hle : r₀ ≤ r) :
    diskOverlap (1 / 2) s r ≤ (Real.pi * s ^ 2 - gainL s r₀) * movingFrac s r := by
  by_cases hr_far : 1 / 2 + s ≤ r
  · have hdo : diskOverlap (1 / 2) s r = 0 := by
      unfold diskOverlap; rw [ite_eq_left (Or.inr (Or.inr hr_far))]
    have hmf : movingFrac s r = 0 := by
      unfold movingFrac; rw [ite_eq_left (Or.inr (Or.inr (Or.inl hr_far)))]
    rw [hdo, hmf, mul_zero]
  · push Not at hr_far
    have hr0_lt : r₀ < 1 / 2 + s := lt_of_le_of_lt hle hr_far
    have hr_ge : 1 / 2 ≤ r := le_trans hr0 hle
    rw [diskOverlap_eq_gainL_mul_movingFrac hs0 hs1 hr_ge hr_far]
    have hmf_nn : 0 ≤ movingFrac s r := by
      unfold movingFrac; split_ifs
      · exact le_rfl
      · exact zero_le_one
      · exact div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    have hg_le : gainL s r₀ ≤ gainL s r := gainL_monotoneOn hs0 hs1 ⟨hr0, hr0_lt⟩ ⟨hr_ge, hr_far⟩ hle
    exact mul_le_mul_of_nonneg_right (by linarith) hmf_nn

/-- Nonnegativity of `π s² - gainL s r₀` for `0 < s ≤ 1/2` and `1/2 ≤ r₀`. -/
private lemma pi_mul_sq_sub_gainL_nonneg {s r₀ : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hr0 : 1 / 2 ≤ r₀) :
    0 ≤ Real.pi * s ^ 2 - gainL s r₀ := by
  by_cases hfar : 1 / 2 + s ≤ r₀
  · unfold gainL
    rw [ite_eq_right (by push Not; exact ⟨hs0, hr0⟩), ite_eq_left hfar, sub_self]
  · push Not at hfar
    have heq := diskOverlap_eq_gainL_mul_movingFrac hs0 hs1 hr0 hfar
    have hnn := diskOverlap_nonneg (1 / 2) s r₀
    have hmf_pos : 0 < movingFrac s r₀ := by
      have hnot1 : ¬ (s ≤ 0 ∨ r₀ < 0 ∨ 1 / 2 + s ≤ r₀ ∨ r₀ + 1 / 2 ≤ s) := by
        push Not; exact ⟨hs0, by linarith, hfar, by linarith⟩
      have hnot2 : ¬ (r₀ + s < 1 / 2 ∨ r₀ + s = 1 / 2 ∧ 0 < r₀) := by
        push Not; exact ⟨by linarith, fun h => by linarith⟩
      unfold movingFrac; rw [ite_eq_right hnot1, ite_eq_right hnot2]
      refine div_pos ?_ Real.pi_pos
      rw [Real.arccos_pos, div_lt_one (by positivity)]
      nlinarith [hr0, hfar, hs0]
    nlinarith

/-- Periodic angular measure on `[0, 2π)`: for any `φ : ℝ` and `β ∈ [0, π]`,
`volume {θ ∈ Ico 0 (2π) | cos β < cos (θ - φ)} = ENNReal.ofReal (2 * β)`. -/
private lemma volume_Ico_cos_sub_gt (φ : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ Real.pi) :
    volume {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | Real.cos β < Real.cos (θ - φ)} =
      ENNReal.ofReal (2 * β) := by
  let S : Set ℝ := {θ : ℝ | Real.cos β < Real.cos (θ - φ)}
  have hmeas_S : MeasurableSet S :=
    (isOpen_lt continuous_const (Real.continuous_cos.comp (continuous_id.sub continuous_const))).measurableSet
  have hS_per : ∀ x : ℝ, x + 2 * Real.pi ∈ S ↔ x ∈ S := fun x => by
    simp only [S, Set.mem_ofPred_eq]
    have : x + 2 * Real.pi - φ = (x - φ) + 2 * Real.pi := by ring
    rw [this, Real.cos_add_two_pi]
  have hper_shift : ∀ a : ℝ, volume (S ∩ Set.Ico a (a + 2 * Real.pi)) = volume (S ∩ Set.Ico 0 (2 * Real.pi)) := by
    intro a
    let k : ℤ := ⌊a / (2 * Real.pi)⌋
    let a₀ : ℝ := a - (k : ℝ) * (2 * Real.pi)
    have h2pi : 0 < 2 * Real.pi := by positivity
    have ha0_lo : 0 ≤ a₀ := by
      have h1 := Int.floor_le (a / (2 * Real.pi))
      have h2 := (le_div_iff₀ h2pi).mp h1
      dsimp [a₀, k]; linarith
    have ha0_hi : a₀ < 2 * Real.pi := by
      have h1 := Int.lt_floor_add_one (a / (2 * Real.pi))
      have h2 := (div_lt_iff₀ h2pi).mp h1
      dsimp [a₀, k]; linarith
    have hS_k : ∀ (m : ℤ) (x : ℝ), x + (m : ℝ) * (2 * Real.pi) ∈ S ↔ x ∈ S := fun m x => by
      simp only [S, Set.mem_ofPred_eq]
      have : x + (m : ℝ) * (2 * Real.pi) - φ = (x - φ) + (m : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_int_mul_two_pi]
    have hshift_k : volume (S ∩ Set.Ico a (a + 2 * Real.pi)) = volume (S ∩ Set.Ico a₀ (a₀ + 2 * Real.pi)) := by
      have hpre : (fun x => x + (k : ℝ) * (2 * Real.pi)) ⁻¹' (S ∩ Set.Ico a (a + 2 * Real.pi)) =
          S ∩ Set.Ico a₀ (a₀ + 2 * Real.pi) := by
        ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico, hS_k]
        dsimp [a₀]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
      rw [← hpre, (measurePreserving_add_right volume ((k : ℝ) * (2 * Real.pi))).measure_preimage
        (hmeas_S.inter measurableSet_Ico).nullMeasurableSet]
    rw [hshift_k]
    have hsplit1 : S ∩ Set.Ico a₀ (a₀ + 2 * Real.pi) =
        (S ∩ Set.Ico a₀ (2 * Real.pi)) ∪ (S ∩ Set.Ico (2 * Real.pi) (a₀ + 2 * Real.pi)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ico]
      constructor
      · rintro ⟨hS, h1, h2⟩
        by_cases hx : x < 2 * Real.pi
        · exact Or.inl ⟨hS, h1, hx⟩
        · exact Or.inr ⟨hS, le_of_not_gt hx, h2⟩
      · rintro (⟨hS, h1, h2⟩ | ⟨hS, h1, h2⟩)
        · exact ⟨hS, h1, by linarith⟩
        · exact ⟨hS, by linarith, h2⟩
    have hsplit2 : S ∩ Set.Ico 0 (2 * Real.pi) =
        (S ∩ Set.Ico 0 a₀) ∪ (S ∩ Set.Ico a₀ (2 * Real.pi)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ico]
      constructor
      · rintro ⟨hS, h1, h2⟩
        by_cases hx : x < a₀
        · exact Or.inl ⟨hS, h1, hx⟩
        · exact Or.inr ⟨hS, le_of_not_gt hx, h2⟩
      · rintro (⟨hS, h1, h2⟩ | ⟨hS, h1, h2⟩)
        · exact ⟨hS, h1, by linarith⟩
        · exact ⟨hS, by linarith, h2⟩
    have hdisj1 : Disjoint (S ∩ Set.Ico a₀ (2 * Real.pi)) (S ∩ Set.Ico (2 * Real.pi) (a₀ + 2 * Real.pi)) := by
      rw [Set.disjoint_left]; rintro x ⟨_, _, h1⟩ ⟨_, h2, _⟩; linarith
    have hdisj2 : Disjoint (S ∩ Set.Ico 0 a₀) (S ∩ Set.Ico a₀ (2 * Real.pi)) := by
      rw [Set.disjoint_left]; rintro x ⟨_, _, h1⟩ ⟨_, h2, _⟩; linarith
    have hpiece : volume (S ∩ Set.Ico (2 * Real.pi) (a₀ + 2 * Real.pi)) = volume (S ∩ Set.Ico 0 a₀) := by
      have hpre : (fun x => x + 2 * Real.pi) ⁻¹' (S ∩ Set.Ico (2 * Real.pi) (a₀ + 2 * Real.pi)) =
          S ∩ Set.Ico 0 a₀ := by
        ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico, hS_per]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
      rw [← hpre, (measurePreserving_add_right volume (2 * Real.pi)).measure_preimage
        (hmeas_S.inter measurableSet_Ico).nullMeasurableSet]
    rw [hsplit1, hsplit2, measure_union hdisj1 (hmeas_S.inter measurableSet_Ico),
      measure_union hdisj2 (hmeas_S.inter measurableSet_Ico), hpiece, add_comm]
  have hgoal_eq : {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | Real.cos β < Real.cos (θ - φ)} =
      S ∩ Set.Ico 0 (2 * Real.pi) := by ext x; simp [S, and_comm]
  rw [hgoal_eq, ← hper_shift (φ - Real.pi)]
  have hshift : (fun t => t + φ) ⁻¹' (S ∩ Set.Ico (φ - Real.pi) (φ - Real.pi + 2 * Real.pi)) =
      Set.Ioo (-β) β := by
    ext t
    simp only [Set.mem_preimage, Set.mem_inter_iff, S, Set.mem_ofPred_eq, Set.mem_Ico,
      add_sub_cancel_right, Set.mem_Ioo]
    constructor
    · rintro ⟨hcos, hlo, hhi⟩
      have ht_lo : -Real.pi ≤ t := by linarith
      have ht_hi : t < Real.pi := by linarith
      have habs : |t| ∈ Set.Icc (0 : ℝ) Real.pi := ⟨abs_nonneg t, abs_le.mpr ⟨ht_lo, ht_hi.le⟩⟩
      have hcos_abs : Real.cos β < Real.cos |t| := by simpa [Real.cos_abs] using hcos
      have hlt : |t| < β := by
        by_contra hge; push Not at hge
        have := Real.strictAntiOn_cos.antitoneOn ⟨hβ0, hβ1⟩ habs hge
        linarith
      exact abs_lt.mp hlt
    · rintro ⟨hlo, hhi⟩
      have habs : |t| < β := abs_lt.mpr ⟨hlo, hhi⟩
      refine ⟨?_, by linarith, by linarith⟩
      rw [← Real.cos_abs t]
      exact Real.strictAntiOn_cos ⟨abs_nonneg t, habs.le.trans hβ1⟩ ⟨hβ0, hβ1⟩ habs
  rw [← (measurePreserving_add_right volume φ).measure_preimage
    (hmeas_S.inter measurableSet_Ico).nullMeasurableSet, hshift, Real.volume_Ioo]
  congr 1; ring

/-- Polar-coordinate inner product with unit circle vector `(cos θ, sin θ)`. -/
private lemma inner_unit_circle_eq_cos (x : E2) (θ : ℝ) :
    ⟪x, WithLp.toLp 2 ![Real.cos θ, Real.sin θ]⟫_ℝ =
      ‖x‖ * Real.cos (θ - Complex.arg ⟨x 0, x 1⟩) := by
  by_cases hx : x = 0
  · simp [hx]
  · let z : ℂ := ⟨x 0, x 1⟩
    have hz_norm : ‖z‖ = ‖x‖ := by
      rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [z, Real.norm_eq_abs, sq]
    have hz_ne : z ≠ 0 := fun h => hx (by rw [← norm_eq_zero, ← hz_norm, h, norm_zero])
    have hcos : Real.cos (Complex.arg z) = x 0 / ‖x‖ := by rw [← hz_norm]; exact Complex.cos_arg hz_ne
    have hsin : Real.sin (Complex.arg z) = x 1 / ‖x‖ := by rw [← hz_norm]; exact Complex.sin_arg z
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_sub]
    rw [hcos, hsin]; field_simp [hx_pos.ne']

/-- Angular measure of `{θ ∈ [0, 2π) | ξ ∈ ball (s • (cos θ, sin θ)) (1/2)}` equals
`2π * movingFrac s ‖ξ‖` for `0 < s ≤ 1/2` and `1/2 ≤ ‖ξ‖`. -/
private lemma volume_moving_ball_eq_movingFrac {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2)
    {ξ : E2} (hξ : 1 / 2 ≤ ‖ξ‖) :
    volume {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
      ξ ∈ Metric.ball (WithLp.toLp 2 ![s * Real.cos θ, s * Real.sin θ]) (1 / 2)} =
      ENNReal.ofReal (2 * Real.pi * movingFrac s ‖ξ‖) := by
  set r : ℝ := ‖ξ‖ with hr_def
  have hr_pos : 0 < r := by linarith
  have hmem_iff : ∀ θ : ℝ,
      ξ ∈ Metric.ball (WithLp.toLp 2 ![s * Real.cos θ, s * Real.sin θ]) (1 / 2) ↔
      (r ^ 2 + s ^ 2 - 1 / 4) / (2 * r * s) < Real.cos (θ - Complex.arg ⟨ξ 0, ξ 1⟩) := by
    intro θ
    rw [Metric.mem_ball, dist_eq_norm]
    have hc_eq : WithLp.toLp 2 ![s * Real.cos θ, s * Real.sin θ] =
        s • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
      ext i; fin_cases i <;> simp
    have hnorm_u : ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ ^ 2 = 1 := by
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        linarith [Real.cos_sq_add_sin_sq θ]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])]
    have hsq_eq : ‖ξ - WithLp.toLp 2 ![s * Real.cos θ, s * Real.sin θ]‖ ^ 2 =
        r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (θ - Complex.arg ⟨ξ 0, ξ 1⟩) := by
      rw [hc_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs0.le, hnorm_u, mul_one,
        inner_smul_right, inner_unit_circle_eq_cos, ← hr_def]
      ring
    have h2rs : 0 < 2 * r * s := by positivity
    rw [div_lt_iff₀ h2rs]
    constructor
    · intro hlt
      have hsq : ‖ξ - WithLp.toLp 2 ![s * Real.cos θ, s * Real.sin θ]‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        nlinarith [norm_nonneg (ξ - WithLp.toLp 2 ![s * Real.cos θ, s * Real.sin θ])]
      rw [hsq_eq] at hsq; linarith
    · intro hlt
      have hsq : ‖ξ - WithLp.toLp 2 ![s * Real.cos θ, s * Real.sin θ]‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        rw [hsq_eq]; linarith
      nlinarith [norm_nonneg (ξ - WithLp.toLp 2 ![s * Real.cos θ, s * Real.sin θ])]
  by_cases hfar : 1 / 2 + s ≤ r
  · have hemp : {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        ξ ∈ Metric.ball (WithLp.toLp 2 ![s * Real.cos θ, s * Real.sin θ]) (1 / 2)} = ∅ := by
      ext θ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, hmem_iff]
      intro _; push Not
      have hq1 : 1 ≤ (r ^ 2 + s ^ 2 - 1 / 4) / (2 * r * s) := by
        rw [one_le_div (by positivity)]; nlinarith [hfar, hs0]
      exact (Real.cos_le_one _).trans hq1
    have hmf : movingFrac s r = 0 := by unfold movingFrac; rw [ite_eq_left (Or.inr (Or.inr (Or.inl hfar)))]
    rw [hemp, measure_empty, hmf, mul_zero, ENNReal.ofReal_zero]
  · push Not at hfar
    set q : ℝ := (r ^ 2 + s ^ 2 - 1 / 4) / (2 * r * s)
    have hq_lo : -1 ≤ q := by
      dsimp [q]; rw [le_div_iff₀ (by positivity)]; nlinarith [hξ, hs0]
    have hq_hi : q ≤ 1 := by
      dsimp [q]; rw [div_le_one (by positivity)]; nlinarith [hξ, hfar, hs0, hs1]
    set β : ℝ := Real.arccos q
    have hcos_β : Real.cos β = q := Real.cos_arccos hq_lo hq_hi
    have hset : {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        ξ ∈ Metric.ball (WithLp.toLp 2 ![s * Real.cos θ, s * Real.sin θ]) (1 / 2)} =
        {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | Real.cos β < Real.cos (θ - Complex.arg ⟨ξ 0, ξ 1⟩)} := by
      ext θ; simp only [Set.mem_ofPred_eq, hmem_iff, hcos_β]
    rw [hset, volume_Ico_cos_sub_gt _ (Real.arccos_nonneg q) (Real.arccos_le_pi q)]
    have hmf : movingFrac s r = β / Real.pi := by
      have hnot1 : ¬ (s ≤ 0 ∨ r < 0 ∨ 1 / 2 + s ≤ r ∨ r + 1 / 2 ≤ s) := by
        push Not; exact ⟨hs0, by linarith, hfar, by linarith⟩
      have hnot2 : ¬ (r + s < 1 / 2 ∨ r + s = 1 / 2 ∧ 0 < r) := by
        push Not; exact ⟨by linarith, fun h => by linarith⟩
      unfold movingFrac; rw [ite_eq_right hnot1, ite_eq_right hnot2]
    rw [hmf]; congr 1; dsimp [β]; field_simp [Real.pi_pos.ne']

/-- Measurability and integrability of `ξ ↦ movingFrac s ‖ξ‖` for any Radon measure `η`. -/
private lemma integrable_movingFrac {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2)
    (η : Measure E2) [IsFiniteMeasureOnCompacts η] :
    Integrable (fun ξ : E2 => movingFrac s ‖ξ‖) η := by
  have hmeas : Measurable (fun ξ : E2 => movingFrac s ‖ξ‖) := by
    have h1 : Measurable (fun r : ℝ => movingFrac s r) := by
      have hrew : (fun r : ℝ => movingFrac s r) = fun r =>
          if r < 0 ∨ 1 / 2 + s ≤ r ∨ r + 1 / 2 ≤ s then (0 : ℝ)
          else if r + s < 1 / 2 ∨ (r + s = 1 / 2 ∧ 0 < r) then 1
          else Real.arccos ((r ^ 2 + s ^ 2 - 1 / 4) / (2 * r * s)) / Real.pi := by
        funext r; unfold movingFrac; simp [not_le.mpr hs0]
      rw [hrew]
      have hm1 : MeasurableSet {r : ℝ | r < 0 ∨ 1 / 2 + s ≤ r ∨ r + 1 / 2 ≤ s} := by
        have ha : MeasurableSet {r : ℝ | r < 0} := (isOpen_lt continuous_id continuous_const).measurableSet
        have hb : MeasurableSet {r : ℝ | 1 / 2 + s ≤ r} := (isClosed_le continuous_const continuous_id).measurableSet
        have hc : MeasurableSet {r : ℝ | r + 1 / 2 ≤ s} :=
          (isClosed_le (continuous_id.add continuous_const) continuous_const).measurableSet
        exact ha.union (hb.union hc)
      have hm2 : MeasurableSet {r : ℝ | r + s < 1 / 2 ∨ (r + s = 1 / 2 ∧ 0 < r)} := by
        have ha : MeasurableSet {r : ℝ | r + s < 1 / 2} :=
          (isOpen_lt (continuous_id.add continuous_const) continuous_const).measurableSet
        have hb : MeasurableSet {r : ℝ | r + s = 1 / 2} :=
          (isClosed_eq (continuous_id.add continuous_const) continuous_const).measurableSet
        have hc : MeasurableSet {r : ℝ | (0 : ℝ) < r} := (isOpen_lt continuous_const continuous_id).measurableSet
        exact ha.union (hb.inter hc)
      refine Measurable.ite hm1 measurable_const (Measurable.ite hm2 measurable_const (by fun_prop))
    exact h1.comp continuous_norm.measurable
  have hbd : ∀ ξ : E2, ‖movingFrac s ‖ξ‖‖ ≤ (Metric.closedBall (0 : E2) (1 / 2 + s)).indicator (fun _ => (1 : ℝ)) ξ := by
    intro ξ
    have hnn : 0 ≤ movingFrac s ‖ξ‖ := by
      unfold movingFrac; split_ifs
      · exact le_rfl
      · exact zero_le_one
      · exact div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    rw [Real.norm_of_nonneg hnn]
    by_cases hmem : ξ ∈ Metric.closedBall (0 : E2) (1 / 2 + s)
    · rw [Set.indicator_of_mem hmem]
      unfold movingFrac; split_ifs
      · exact zero_le_one
      · exact le_rfl
      · exact (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)
    · rw [Set.indicator_of_notMem hmem]
      have hgt : 1 / 2 + s < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
      unfold movingFrac; rw [ite_eq_left (Or.inr (Or.inr (Or.inl hgt.le)))]
  exact ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
    (integrableOn_const (μ := η) (hs := (isCompact_closedBall (0 : E2) (1 / 2 + s)).measure_lt_top.ne) (C := 1))).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hbd)

/-- Angular Fubini bound: for any Radon measure `η` with `η (ball 0 (1/2)) = 0` and
`∀ c, η (ball c (1/2)) ≤ 1`, we have `∫ ξ, movingFrac s ‖ξ‖ ∂η ≤ 1` for `0 < s ≤ 1/2`. -/
private lemma integral_movingFrac_le_one {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2)
    {η : Measure E2} [IsFiniteMeasureOnCompacts η]
    (hgap : η (Metric.ball (0 : E2) (1 / 2)) = 0)
    (hball : ∀ c : E2, η (Metric.ball c (1 / 2)) ≤ 1) :
    ∫ ξ : E2, movingFrac s ‖ξ‖ ∂η ≤ 1 := by
  let μθ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))
  let c : ℝ → E2 := fun θ => WithLp.toLp 2 ![s * Real.cos θ, s * Real.sin θ]
  have hc_cont : Continuous c := by
    have : c = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ∘ fun θ => ![s * Real.cos θ, s * Real.sin θ] := rfl
    rw [this]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp <;> fun_prop
  let U : Set (ℝ × E2) := {p : ℝ × E2 | ‖p.2 - c p.1‖ < 1 / 2}
  have hU_meas : MeasurableSet U :=
    (isOpen_lt (continuous_norm.comp (continuous_snd.sub (hc_cont.comp continuous_fst))) continuous_const).measurableSet
  let f : ℝ → E2 → ℝ≥0∞ := fun θ ξ => U.indicator (fun _ => (1 : ℝ≥0∞)) (θ, ξ)
  have hf_meas : AEMeasurable (Function.uncurry f) (μθ.prod η) :=
    (measurable_const.indicator hU_meas).aemeasurable
  have hton := lintegral_lintegral_swap (μ := μθ) (ν := η) hf_meas
  have hRHS : (∫⁻ θ : ℝ, ∫⁻ ξ : E2, f θ ξ ∂η ∂μθ) ≤ ENNReal.ofReal (2 * Real.pi) := by
    have hinner : ∀ θ : ℝ, (∫⁻ ξ : E2, f θ ξ ∂η) ≤ 1 := fun θ => by
      have hrew : (fun ξ : E2 => f θ ξ) = (Metric.ball (c θ) (1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext ξ; dsimp [f]; by_cases h : ‖ξ - c θ‖ < 1 / 2
        · rw [Set.indicator_of_mem (show (θ, ξ) ∈ U from h),
              Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_eq_norm] using h)]
        · rw [Set.indicator_of_notMem (show (θ, ξ) ∉ U from h),
              Set.indicator_of_notMem (by simpa [Metric.mem_ball, dist_eq_norm] using h)]
      rw [hrew, lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_one, Measure.restrict_apply_univ]
      exact hball (c θ)
    calc (∫⁻ θ : ℝ, ∫⁻ ξ : E2, f θ ξ ∂η ∂μθ)
        ≤ ∫⁻ _θ : ℝ, (1 : ℝ≥0∞) ∂μθ := lintegral_mono hinner
      _ = volume (Set.Ico (0 : ℝ) (2 * Real.pi)) := by rw [lintegral_one, Measure.restrict_apply_univ]
      _ = ENNReal.ofReal (2 * Real.pi) := by rw [Real.volume_Ico, sub_zero]
  have hLHS : (∫⁻ ξ : E2, ENNReal.ofReal (2 * Real.pi * movingFrac s ‖ξ‖) ∂η) =
      ∫⁻ ξ : E2, ∫⁻ θ : ℝ, f θ ξ ∂μθ ∂η := by
    refine lintegral_congr_ae ?_
    have hae : ∀ᵐ ξ : E2 ∂η, (1 / 2 : ℝ) ≤ ‖ξ‖ := by
      rw [ae_iff]
      have hsub : {ξ : E2 | ¬ (1 / 2 : ℝ) ≤ ‖ξ‖} = Metric.ball (0 : E2) (1 / 2) := by
        ext ξ; simp [Metric.mem_ball, dist_zero_right]
      rw [hsub]; exact hgap
    filter_upwards [hae] with ξ hξ
    have hrew : (fun θ : ℝ => f θ ξ) =
        {θ : ℝ | ξ ∈ Metric.ball (c θ) (1 / 2)}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext θ; dsimp [f]; by_cases h : ‖ξ - c θ‖ < 1 / 2
      · rw [Set.indicator_of_mem (show (θ, ξ) ∈ U from h),
            Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_eq_norm] using h)]
      · rw [Set.indicator_of_notMem (show (θ, ξ) ∉ U from h),
            Set.indicator_of_notMem (by simpa [Metric.mem_ball, dist_eq_norm] using h)]
    have hmeas_θ : MeasurableSet {θ : ℝ | ξ ∈ Metric.ball (c θ) (1 / 2)} :=
      (isOpen_lt (continuous_norm.comp (continuous_const.sub hc_cont)) continuous_const).measurableSet
    rw [hrew, lintegral_indicator hmeas_θ, lintegral_one, Measure.restrict_apply_univ,
      Measure.restrict_apply hmeas_θ]
    have hset : {θ : ℝ | ξ ∈ Metric.ball (c θ) (1 / 2)} ∩ Set.Ico 0 (2 * Real.pi) =
        {θ ∈ Set.Ico 0 (2 * Real.pi) | ξ ∈ Metric.ball (c θ) (1 / 2)} := by
      ext θ; simp [and_comm]
    rw [hset]
    exact (volume_moving_ball_eq_movingFrac hs0 hs1 hξ).symm
  have hle_enn : (∫⁻ ξ : E2, ENNReal.ofReal (2 * Real.pi * movingFrac s ‖ξ‖) ∂η) ≤
      ENNReal.ofReal (2 * Real.pi) := by
    rw [hLHS, ← hton]; exact hRHS
  have hint := (integrable_movingFrac hs0 hs1 η).const_mul (2 * Real.pi)
  have hnn : ∀ ξ : E2, 0 ≤ 2 * Real.pi * movingFrac s ‖ξ‖ := fun ξ => by
    refine mul_nonneg (by positivity) ?_
    unfold movingFrac; split_ifs
    · exact le_rfl
    · exact zero_le_one
    · exact div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)] at hle_enn
  have hle_r := (ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ 2 * Real.pi)).mp hle_enn
  rw [integral_const_mul] at hle_r
  nlinarith [Real.pi_pos]

/-- Angular-averaging gain bound: for `0 < s ≤ 1/2`, `1/2 ≤ r₀`, and Radon `η` with
`η (ball 0 r₀) = 0` and `∀ c, η (ball c (1/2)) ≤ 1`,
`∫ ξ, diskOverlap (1/2) s ‖ξ‖ ∂η ≤ π s² - gainL s r₀`. -/
private lemma integral_diskOverlap_le_gainL {s r₀ : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hr0 : 1 / 2 ≤ r₀)
    {η : Measure E2} [IsFiniteMeasureOnCompacts η]
    (hgap : η (Metric.ball (0 : E2) r₀) = 0)
    (hball : ∀ c : E2, η (Metric.ball c (1 / 2)) ≤ 1) :
    ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η ≤ Real.pi * s ^ 2 - gainL s r₀ := by
  have hgap_half : η (Metric.ball (0 : E2) (1 / 2)) = 0 :=
    le_antisymm ((measure_mono (Metric.ball_subset_ball hr0)).trans (le_of_eq hgap)) bot_le
  have hmf_le := integral_movingFrac_le_one hs0 hs1 hgap_half hball
  have hae : ∀ᵐ ξ : E2 ∂η, diskOverlap (1 / 2) s ‖ξ‖ ≤ (Real.pi * s ^ 2 - gainL s r₀) * movingFrac s ‖ξ‖ := by
    have hae_r0 : ∀ᵐ ξ : E2 ∂η, r₀ ≤ ‖ξ‖ := by
      rw [ae_iff]
      have : {ξ : E2 | ¬ r₀ ≤ ‖ξ‖} = Metric.ball (0 : E2) r₀ := by ext ξ; simp [Metric.mem_ball, dist_zero_right]
      rw [this]; exact hgap
    filter_upwards [hae_r0] with ξ hξ
    exact diskOverlap_le_gainL_mul_movingFrac hs0 hs1 hr0 hξ
  have hint1 := integrable_diskOverlap (s := 1 / 2) (t := s) η
  have hint2 := (integrable_movingFrac hs0 hs1 η).const_mul (Real.pi * s ^ 2 - gainL s r₀)
  calc ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η
      ≤ ∫ ξ : E2, (Real.pi * s ^ 2 - gainL s r₀) * movingFrac s ‖ξ‖ ∂η :=
        integral_mono_ae hint1 hint2 hae
    _ = (Real.pi * s ^ 2 - gainL s r₀) * ∫ ξ : E2, movingFrac s ‖ξ‖ ∂η := integral_const_mul _ _
    _ ≤ (Real.pi * s ^ 2 - gainL s r₀) * 1 :=
        mul_le_mul_of_nonneg_left hmf_le (pi_mul_sq_sub_gainL_nonneg hs0 hs1 hr0)
    _ = Real.pi * s ^ 2 - gainL s r₀ := mul_one _

/-- Pointwise sector joint bound `η (A θ) + ζ (F θ) ≤ 1` for every direction `θ : ℝ`. -/
private lemma sector_pt_joint
    {h e : ℝ} (hh_lo : 70 / 100 < h) (hh_hi : h ≤ 1 / Real.sqrt 2)
    (he_pos : 0 < e) (he_hi : e ≤ 30 / 100)
    {η ζ : Measure E2}
    (hjoint : ∀ E F : Set E2, IsOpen E → IsOpen F →
      (∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ 1) → (∀ x ∈ F, ∀ y ∈ F, ‖x - y‖ ≤ 1) →
      (∀ ξ ∈ E, ∀ s ∈ F, ‖ξ - s‖ < h) → η E + ζ F ≤ 1)
    (θ : ℝ) :
    let n : E2 := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
    let H := h + (19 / 100) * e
    η {ξ : E2 | h ≤ ‖ξ‖ ∧ ‖ξ‖ < H ∧ ‖ξ - (1 / 2 : ℝ) • n‖ < 1 / 2} +
      ζ {s : E2 | (99 / 100) * e < ‖s‖ ∧ ‖s‖ < 40 / 100 ∧ ‖s‖ * Real.cos (26 / 100) < ⟪s, n⟫_ℝ} ≤ 1 := by
  intro n H
  have hn_norm : ‖n‖ = 1 := by
    have hsq : ‖n‖ ^ 2 = 1 := by
      simp only [n, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      linarith [Real.cos_sq_add_sin_sq θ]
    nlinarith [norm_nonneg n]
  let F : Set E2 := {s : E2 | (99 / 100) * e < ‖s‖ ∧ ‖s‖ < 40 / 100 ∧ ‖s‖ * Real.cos (26 / 100) < ⟪s, n⟫_ℝ}
  have hF_open : IsOpen F :=
    (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (continuous_norm.mul continuous_const) (continuous_id.inner continuous_const)))
  have hF_diam : ∀ x ∈ F, ∀ y ∈ F, ‖x - y‖ ≤ 1 := fun x hx y hy => by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 40 / 100 + 40 / 100 := by linarith [hx.2.1, hy.2.1]
      _ ≤ 1 := by norm_num
  have hgap_sq_pos : 0 < h ^ 2 - (5 / 100) * e := by nlinarith [hh_lo, he_hi]
  have hrt_lt : Real.sqrt (h ^ 2 - (5 / 100) * e) < h := by
    have hsq : (Real.sqrt (h ^ 2 - (5 / 100) * e)) ^ 2 < h ^ 2 := by
      rw [Real.sq_sqrt hgap_sq_pos.le]; linarith
    nlinarith [Real.sqrt_nonneg (h ^ 2 - (5 / 100) * e), hh_lo]
  let A_k : ℕ → Set E2 := fun k =>
    {ξ : E2 | h ≤ ‖ξ‖ ∧ ‖ξ‖ < H ∧ ‖ξ - (1 / 2 : ℝ) • n‖ < 1 / 2 - 1 / ((k : ℝ) + 4)}
  have hA_mono : Monotone A_k := fun k₁ k₂ hle ξ hξ => by
    refine ⟨hξ.1, hξ.2.1, lt_of_lt_of_le hξ.2.2 ?_⟩
    have h1 : (1 : ℝ) / ((k₂ : ℝ) + 4) ≤ 1 / ((k₁ : ℝ) + 4) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 4)
    linarith
  have hA_union : ⋃ k : ℕ, A_k k = {ξ : E2 | h ≤ ‖ξ‖ ∧ ‖ξ‖ < H ∧ ‖ξ - (1 / 2 : ℝ) • n‖ < 1 / 2} := by
    ext ξ; simp only [Set.mem_iUnion, A_k, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, h1, h2, h3⟩
      exact ⟨h1, h2, lt_trans h3 (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 4) by positivity])⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 / 2 - ‖ξ - (1 / 2 : ℝ) • n‖))
      refine ⟨k, h1, h2, ?_⟩
      have hpos : 0 < 1 / 2 - ‖ξ - (1 / 2 : ℝ) • n‖ := by linarith
      have hinv : 1 / ((k : ℝ) + 4) < 1 / 2 - ‖ξ - (1 / 2 : ℝ) • n‖ := by
        rw [div_lt_iff₀ (by positivity)]
        have h1' := (div_lt_iff₀ hpos).mp hk
        nlinarith
      linarith
  have hAk_le : ∀ k : ℕ, η (A_k k) + ζ F ≤ 1 := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 4)
    set δ₁ : ℝ := min ε ((h - Real.sqrt (h ^ 2 - (5 / 100) * e)) / 2)
    have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by linarith)
    let E_k : Set E2 := ⋃ ξ₀ ∈ A_k k, Metric.ball ξ₀ δ₁
    have hEk_open : IsOpen E_k := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hEk_sub : A_k k ⊆ E_k := fun ξ₀ hξ₀ =>
      Set.mem_biUnion hξ₀ (Metric.mem_ball_self hδ₁_pos)
    have hEk_ball : E_k ⊆ Metric.ball ((1 / 2 : ℝ) • n) (1 / 2) := by
      intro ξ hξ
      obtain ⟨ξ₀, hξ₀, hball⟩ := Set.mem_iUnion₂.mp hξ
      rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
      have htri := norm_add_le (ξ - ξ₀) (ξ₀ - (1 / 2 : ℝ) • n)
      have heq : (ξ - ξ₀) + (ξ₀ - (1 / 2 : ℝ) • n) = ξ - (1 / 2 : ℝ) • n := by abel
      rw [heq] at htri
      have hδ_le : δ₁ ≤ ε := min_le_left _ _
      linarith [hξ₀.2.2]
    have hEk_diam : ∀ x ∈ E_k, ∀ y ∈ E_k, ‖x - y‖ ≤ 1 := fun x hx y hy => by
      have hx' := Metric.mem_ball.mp (hEk_ball hx)
      have hy' := Metric.mem_ball.mp (hEk_ball hy)
      rw [dist_eq_norm] at hx' hy'
      have htri := norm_sub_le (x - (1 / 2 : ℝ) • n) (y - (1 / 2 : ℝ) • n)
      have heq : (x - (1 / 2 : ℝ) • n) - (y - (1 / 2 : ℝ) • n) = x - y := by abel
      rw [heq] at htri; linarith
    have hEk_dist : ∀ ξ ∈ E_k, ∀ s ∈ F, ‖ξ - s‖ < h := by
      intro ξ hξ s hs
      obtain ⟨ξ₀, hξ₀, hball⟩ := Set.mem_iUnion₂.mp hξ
      rw [Metric.mem_ball, dist_eq_norm] at hball
      have hξ₀_disk : ‖ξ₀ - (1 / 2 : ℝ) • n‖ < 1 / 2 :=
        lt_trans hξ₀.2.2 (by linarith [show (0 : ℝ) < ε by positivity])
      have hsep := PartIVSmallAngle.partIV_sector_separation h e hh_lo hh_hi he_pos he_hi
        n ξ₀ s hn_norm hξ₀.1 hξ₀.2.1.le hξ₀_disk hs.1 hs.2.1 hs.2.2.le
      have hξ₀s_le : ‖ξ₀ - s‖ ≤ Real.sqrt (h ^ 2 - (5 / 100) * e) := by
        have hsq : ‖ξ₀ - s‖ ^ 2 ≤ (Real.sqrt (h ^ 2 - (5 / 100) * e)) ^ 2 := by
          rw [Real.sq_sqrt hgap_sq_pos.le]; exact hsep
        nlinarith [norm_nonneg (ξ₀ - s), Real.sqrt_nonneg (h ^ 2 - (5 / 100) * e)]
      have htri := norm_add_le (ξ - ξ₀) (ξ₀ - s)
      have heq : (ξ - ξ₀) + (ξ₀ - s) = ξ - s := by abel
      rw [heq] at htri
      have hδ_le : δ₁ ≤ (h - Real.sqrt (h ^ 2 - (5 / 100) * e)) / 2 := min_le_right _ _
      linarith
    exact le_trans (add_le_add (measure_mono hEk_sub) le_rfl)
      (hjoint E_k F hEk_open hF_open hEk_diam hF_diam hEk_dist)
  rw [← hA_union, hA_mono.measure_iUnion, ENNReal.iSup_add]
  exact iSup_le hAk_le

/-- Case C sector-averaging bound from joint Bessel. -/
private lemma sector_avg_bound
    {h e : ℝ} (hh_lo : 70 / 100 < h) (hh_hi : h ≤ 1 / Real.sqrt 2)
    (he_pos : 0 < e) (he_hi : e ≤ 30 / 100)
    {η ζ : Measure E2} [IsFiniteMeasureOnCompacts η] [IsFiniteMeasureOnCompacts ζ]
    (hη_gap : η (Metric.ball (0 : E2) h) = 0)
    (hζ_gap : ζ (Metric.ball (0 : E2) e) = 0)
    (hjoint : ∀ E F : Set E2, IsOpen E → IsOpen F →
      (∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ 1) → (∀ x ∈ F, ∀ y ∈ F, ‖x - y‖ ≤ 1) →
      (∀ ξ ∈ E, ∀ s ∈ F, ‖ξ - s‖ < h) → η E + ζ F ≤ 1) :
    let H := h + (19 / 100) * e
    (26 / 100 / Real.pi) * ζ.real (Metric.ball (0 : E2) (40 / 100)) ≤
      1 - ∫ ξ in Metric.ball (0 : E2) H, movingFrac (1 / 2) ‖ξ‖ ∂η := by
  intro H
  let n : ℝ → E2 := fun θ => WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have hn_cont : Continuous n := by
    have : n = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ∘ fun θ => ![Real.cos θ, Real.sin θ] := rfl
    rw [this]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp <;> fun_prop
  let A : ℝ → Set E2 := fun θ =>
    {ξ : E2 | h ≤ ‖ξ‖ ∧ ‖ξ‖ < H ∧ ‖ξ - (1 / 2 : ℝ) • n θ‖ < 1 / 2}
  let F : ℝ → Set E2 := fun θ =>
    {s : E2 | (99 / 100) * e < ‖s‖ ∧ ‖s‖ < 40 / 100 ∧ ‖s‖ * Real.cos (26 / 100) < ⟪s, n θ⟫_ℝ}
  let μθ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))
  let UA : Set (ℝ × E2) := {p : ℝ × E2 | h ≤ ‖p.2‖ ∧ ‖p.2‖ < H ∧ ‖p.2 - (1 / 2 : ℝ) • n p.1‖ < 1 / 2}
  let UF : Set (ℝ × E2) := {p : ℝ × E2 | (99 / 100) * e < ‖p.2‖ ∧ ‖p.2‖ < 40 / 100 ∧ ‖p.2‖ * Real.cos (26 / 100) < ⟪p.2, n p.1⟫_ℝ}
  have hUA_meas : MeasurableSet UA := by
    have h1 : IsClosed {p : ℝ × E2 | h ≤ ‖p.2‖} := isClosed_le continuous_const (by fun_prop)
    have h2 : IsOpen {p : ℝ × E2 | ‖p.2‖ < H} := isOpen_lt (by fun_prop) continuous_const
    have h3 : IsOpen {p : ℝ × E2 | ‖p.2 - (1 / 2 : ℝ) • n p.1‖ < 1 / 2} :=
      isOpen_lt (continuous_norm.comp (continuous_snd.sub ((hn_cont.comp continuous_fst).const_smul (1 / 2 : ℝ))))
        continuous_const
    exact h1.measurableSet.inter (h2.measurableSet.inter h3.measurableSet)
  have hUF_meas : MeasurableSet UF := by
    have h1 : IsOpen {p : ℝ × E2 | (99 / 100) * e < ‖p.2‖} := isOpen_lt continuous_const (by fun_prop)
    have h2 : IsOpen {p : ℝ × E2 | ‖p.2‖ < 40 / 100} := isOpen_lt (by fun_prop) continuous_const
    have h3 : IsOpen {p : ℝ × E2 | ‖p.2‖ * Real.cos (26 / 100) < ⟪p.2, n p.1⟫_ℝ} :=
      isOpen_lt ((continuous_norm.comp continuous_snd).mul continuous_const)
        (continuous_snd.inner (hn_cont.comp continuous_fst))
    exact h1.measurableSet.inter (h2.measurableSet.inter h3.measurableSet)
  have hA_meas : ∀ θ, MeasurableSet (A θ) := fun θ =>
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      ((isOpen_lt continuous_norm continuous_const).measurableSet.inter
        (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet)
  have hF_meas : ∀ θ, MeasurableSet (F θ) := fun θ =>
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      ((isOpen_lt continuous_norm continuous_const).measurableSet.inter
        (isOpen_lt (continuous_norm.mul continuous_const) (continuous_id.inner continuous_const)).measurableSet)
  let fA : ℝ → E2 → ℝ≥0∞ := fun θ ξ => UA.indicator (fun _ => (1 : ℝ≥0∞)) (θ, ξ)
  let fF : ℝ → E2 → ℝ≥0∞ := fun θ s => UF.indicator (fun _ => (1 : ℝ≥0∞)) (θ, s)
  have hfA_eq : ∀ θ, η (A θ) = ∫⁻ ξ : E2, fA θ ξ ∂η := fun θ => by
    have hrew : (fun ξ => fA θ ξ) = (A θ).indicator (fun _ => 1) := by
      funext ξ; dsimp [fA]; by_cases h' : ξ ∈ A θ
      · rw [Set.indicator_of_mem (show (θ, ξ) ∈ UA from h'), Set.indicator_of_mem h']
      · rw [Set.indicator_of_notMem (show (θ, ξ) ∉ UA from h'), Set.indicator_of_notMem h']
    rw [hrew, lintegral_indicator (hA_meas θ), lintegral_one, Measure.restrict_apply_univ]
  have hfF_eq : ∀ θ, ζ (F θ) = ∫⁻ s : E2, fF θ s ∂ζ := fun θ => by
    have hrew : (fun s => fF θ s) = (F θ).indicator (fun _ => 1) := by
      funext s; dsimp [fF]; by_cases h' : s ∈ F θ
      · rw [Set.indicator_of_mem (show (θ, s) ∈ UF from h'), Set.indicator_of_mem h']
      · rw [Set.indicator_of_notMem (show (θ, s) ∉ UF from h'), Set.indicator_of_notMem h']
    rw [hrew, lintegral_indicator (hF_meas θ), lintegral_one, Measure.restrict_apply_univ]
  have hsum_int :
      (∫⁻ θ : ℝ, η (A θ) ∂μθ) + (∫⁻ θ : ℝ, ζ (F θ) ∂μθ) ≤ ENNReal.ofReal (2 * Real.pi) := by
    have hmA : Measurable (fun θ => η (A θ)) := by
      simp_rw [hfA_eq]; exact (measurable_const.indicator hUA_meas).lintegral_prod_right'
    rw [← lintegral_add_left hmA]
    calc (∫⁻ θ : ℝ, η (A θ) + ζ (F θ) ∂μθ)
        ≤ ∫⁻ _θ : ℝ, (1 : ℝ≥0∞) ∂μθ :=
          lintegral_mono fun θ => sector_pt_joint hh_lo hh_hi he_pos he_hi hjoint θ
      _ = ENNReal.ofReal (2 * Real.pi) := by
          rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
  have hI_A : (∫⁻ θ : ℝ, η (A θ) ∂μθ) =
      ENNReal.ofReal (2 * Real.pi * ∫ ξ in Metric.ball (0 : E2) H, movingFrac (1 / 2) ‖ξ‖ ∂η) := by
    simp_rw [hfA_eq]
    have hfA_meas : AEMeasurable (Function.uncurry fA) (μθ.prod η) :=
      (measurable_const.indicator hUA_meas).aemeasurable
    rw [lintegral_lintegral_swap (μ := μθ) (ν := η) hfA_meas]
    have hinner : (∫⁻ ξ : E2, ∫⁻ θ : ℝ, fA θ ξ ∂μθ ∂η) =
        ∫⁻ ξ : E2, (Metric.ball (0 : E2) H).indicator (fun ξ => ENNReal.ofReal (2 * Real.pi * movingFrac (1 / 2) ‖ξ‖)) ξ ∂η := by
      refine lintegral_congr_ae ?_
      have hae : ∀ᵐ ξ : E2 ∂η, h ≤ ‖ξ‖ := by
        rw [ae_iff]
        have : {ξ : E2 | ¬ h ≤ ‖ξ‖} = Metric.ball (0 : E2) h := by ext ξ; simp [Metric.mem_ball, dist_zero_right]
        rw [this]; exact hη_gap
      filter_upwards [hae] with ξ hξ
      by_cases hH : ‖ξ‖ < H
      · rw [Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_zero_right] using hH)]
        have hc_eq : ∀ θ, WithLp.toLp 2 ![(1 / 2 : ℝ) * Real.cos θ, (1 / 2 : ℝ) * Real.sin θ] = (1 / 2 : ℝ) • n θ := by
          intro θ; ext i; fin_cases i <;> simp [n]
        have hrew : (fun θ => fA θ ξ) =
            {θ : ℝ | ξ ∈ Metric.ball ((1 / 2 : ℝ) • n θ) (1 / 2)}.indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext θ; dsimp [fA]
          by_cases hdisk : ‖ξ - (1 / 2 : ℝ) • n θ‖ < 1 / 2
          · rw [Set.indicator_of_mem (show (θ, ξ) ∈ UA from ⟨hξ, hH, hdisk⟩),
                Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_eq_norm] using hdisk)]
          · rw [Set.indicator_of_notMem (show (θ, ξ) ∉ UA from fun h' => hdisk h'.2.2),
                Set.indicator_of_notMem (by simpa [Metric.mem_ball, dist_eq_norm] using hdisk)]
        have hmeas_θ : MeasurableSet {θ : ℝ | ξ ∈ Metric.ball ((1 / 2 : ℝ) • n θ) (1 / 2)} :=
          (isOpen_lt (continuous_norm.comp (continuous_const.sub (hn_cont.const_smul (1 / 2 : ℝ)))) continuous_const).measurableSet
        rw [hrew, lintegral_indicator hmeas_θ, lintegral_one, Measure.restrict_apply_univ, Measure.restrict_apply hmeas_θ]
        have hset : {θ : ℝ | ξ ∈ Metric.ball ((1 / 2 : ℝ) • n θ) (1 / 2)} ∩ Set.Ico 0 (2 * Real.pi) =
            {θ ∈ Set.Ico 0 (2 * Real.pi) | ξ ∈ Metric.ball (WithLp.toLp 2 ![(1 / 2 : ℝ) * Real.cos θ, (1 / 2 : ℝ) * Real.sin θ]) (1 / 2)} := by
          ext θ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hc_eq, and_comm]
        rw [hset]
        exact volume_moving_ball_eq_movingFrac (by norm_num) le_rfl (by linarith)
      · rw [Set.indicator_of_notMem (by simpa [Metric.mem_ball, dist_zero_right] using hH)]
        have h0 : ∀ θ, fA θ ξ = 0 := fun θ => by
          dsimp [fA]; rw [Set.indicator_of_notMem (fun (h' : (θ, ξ) ∈ UA) => hH h'.2.1)]
        simp_rw [h0, lintegral_zero]
    rw [hinner, lintegral_indicator Metric.isOpen_ball.measurableSet]
    have hint := ((integrable_movingFrac (s := 1 / 2) (by norm_num) le_rfl η).const_mul (2 * Real.pi)).integrableOn
      (s := Metric.ball (0 : E2) H)
    have hnn : ∀ ξ : E2, 0 ≤ 2 * Real.pi * movingFrac (1 / 2) ‖ξ‖ := fun ξ => by
      refine mul_nonneg (by positivity) ?_
      unfold movingFrac; split_ifs
      · exact le_rfl
      · exact zero_le_one
      · exact div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn), integral_const_mul]
  have hI_F : (∫⁻ θ : ℝ, ζ (F θ) ∂μθ) =
      ENNReal.ofReal (2 * (26 / 100 : ℝ)) * ζ (Metric.ball (0 : E2) (40 / 100)) := by
    simp_rw [hfF_eq]
    have hfF_meas : AEMeasurable (Function.uncurry fF) (μθ.prod ζ) :=
      (measurable_const.indicator hUF_meas).aemeasurable
    rw [lintegral_lintegral_swap (μ := μθ) (ν := ζ) hfF_meas]
    have hinner : (∫⁻ s : E2, ∫⁻ θ : ℝ, fF θ s ∂μθ ∂ζ) =
        ∫⁻ s : E2, (Metric.ball (0 : E2) (40 / 100)).indicator (fun _ => ENNReal.ofReal (2 * (26 / 100 : ℝ))) s ∂ζ := by
      refine lintegral_congr_ae ?_
      have hae : ∀ᵐ s : E2 ∂ζ, e ≤ ‖s‖ := by
        rw [ae_iff]
        have : {s : E2 | ¬ e ≤ ‖s‖} = Metric.ball (0 : E2) e := by ext s; simp [Metric.mem_ball, dist_zero_right]
        rw [this]; exact hζ_gap
      filter_upwards [hae] with s hs
      by_cases hs40 : ‖s‖ < 40 / 100
      · rw [Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_zero_right] using hs40)]
        have hs_pos : 0 < ‖s‖ := lt_of_lt_of_le he_pos hs
        have hrew : (fun θ => fF θ s) =
            {θ : ℝ | Real.cos (26 / 100) < Real.cos (θ - Complex.arg ⟨s 0, s 1⟩)}.indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext θ; dsimp [fF]
          have hang : ‖s‖ * Real.cos (26 / 100) < ⟪s, n θ⟫_ℝ ↔
              Real.cos (26 / 100) < Real.cos (θ - Complex.arg ⟨s 0, s 1⟩) := by
            rw [inner_unit_circle_eq_cos]; exact mul_lt_mul_iff_right₀ hs_pos
          by_cases h' : Real.cos (26 / 100) < Real.cos (θ - Complex.arg ⟨s 0, s 1⟩)
          · rw [Set.indicator_of_mem (show (θ, s) ∈ UF from ⟨by linarith, hs40, hang.mpr h'⟩),
                Set.indicator_of_mem h']
          · rw [Set.indicator_of_notMem (show (θ, s) ∉ UF from fun h'' => h' (hang.mp h''.2.2)),
                Set.indicator_of_notMem h']
        have hmeas_θ : MeasurableSet {θ : ℝ | Real.cos (26 / 100) < Real.cos (θ - Complex.arg ⟨s 0, s 1⟩)} :=
          (isOpen_lt continuous_const (Real.continuous_cos.comp (continuous_id.sub continuous_const))).measurableSet
        rw [hrew, lintegral_indicator hmeas_θ, lintegral_one, Measure.restrict_apply_univ, Measure.restrict_apply hmeas_θ]
        have hset : {θ : ℝ | Real.cos (26 / 100) < Real.cos (θ - Complex.arg ⟨s 0, s 1⟩)} ∩ Set.Ico 0 (2 * Real.pi) =
            {θ ∈ Set.Ico 0 (2 * Real.pi) | Real.cos (26 / 100) < Real.cos (θ - Complex.arg ⟨s 0, s 1⟩)} := by
          ext θ; simp [and_comm]
        rw [hset]
        exact volume_Ico_cos_sub_gt _ (by norm_num) (by linarith [Real.pi_gt_d4])
      · rw [Set.indicator_of_notMem (by simpa [Metric.mem_ball, dist_zero_right] using hs40)]
        have h0 : ∀ θ, fF θ s = 0 := fun θ => by
          dsimp [fF]; rw [Set.indicator_of_notMem (fun (h'' : (θ, s) ∈ UF) => hs40 h''.2.1)]
        simp_rw [h0, lintegral_zero]
    rw [hinner, lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const,
      Measure.restrict_apply_univ]
  rw [hI_A, hI_F] at hsum_int
  have hζ_lt_top : ζ (Metric.ball (0 : E2) (40 / 100)) < ⊤ := measure_ball_lt_top
  have hζ_eq : ζ (Metric.ball (0 : E2) (40 / 100)) = ENNReal.ofReal (ζ.real (Metric.ball (0 : E2) (40 / 100))) :=
    (ENNReal.ofReal_toReal hζ_lt_top.ne).symm
  have hnnA : 0 ≤ 2 * Real.pi * ∫ ξ in Metric.ball (0 : E2) H, movingFrac (1 / 2) ‖ξ‖ ∂η := by
    refine mul_nonneg (by positivity) (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun ξ _ => ?_)
    unfold movingFrac; split_ifs
    · exact le_rfl
    · exact zero_le_one
    · exact div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
  have hnnF : 0 ≤ 2 * (26 / 100 : ℝ) * ζ.real (Metric.ball (0 : E2) (40 / 100)) :=
    mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  rw [hζ_eq, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 * (26 / 100)),
    ← ENNReal.ofReal_add hnnA hnnF] at hsum_int
  have hle_r := (ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ 2 * Real.pi)).mp hsum_int
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hdiv : (26 / 100 / Real.pi) * ζ.real (Metric.ball (0 : E2) (40 / 100)) +
      ∫ ξ in Metric.ball (0 : E2) H, movingFrac (1 / 2) ‖ξ‖ ∂η ≤ 1 := by
    have h1 : (2 * Real.pi) * ((26 / 100 / Real.pi) * ζ.real (Metric.ball (0 : E2) (40 / 100)) +
        ∫ ξ in Metric.ball (0 : E2) H, movingFrac (1 / 2) ‖ξ‖ ∂η) ≤ 2 * Real.pi := by
      have : (2 * Real.pi) * ((26 / 100 / Real.pi) * ζ.real (Metric.ball (0 : E2) (40 / 100)) +
          ∫ ξ in Metric.ball (0 : E2) H, movingFrac (1 / 2) ‖ξ‖ ∂η) =
          2 * Real.pi * (∫ ξ in Metric.ball (0 : E2) H, movingFrac (1 / 2) ‖ξ‖ ∂η) +
          2 * (26 / 100) * ζ.real (Metric.ball (0 : E2) (40 / 100)) := by
        field_simp [hpi_pos.ne']; ring
      linarith
    nlinarith
  linarith

/-! ## Section 2: Lattice geometry for `x = y < z` and aggregated diffraction tools -/

private lemma dual_rot2_image (b : Frame2) (θ : ℝ) :
    DualLattice2 (fun i => rot2 θ (b i)) = (rot2 θ) '' DualLattice2 b := by
  ext a; constructor
  · intro ha
    refine ⟨(rot2 θ).symm a, ?_, (rot2 θ).apply_symm_apply a⟩
    intro n
    obtain ⟨k, hk⟩ := ha n
    refine ⟨k, ?_⟩
    have h1 : shift2 (fun i => rot2 θ (b i)) n = rot2 θ (shift2 b n) := by simp [shift2]
    rw [h1] at hk
    have h2 : ⟪(rot2 θ).symm a, shift2 b n⟫_ℝ = ⟪rot2 θ ((rot2 θ).symm a), rot2 θ (shift2 b n)⟫_ℝ :=
      (LinearIsometryEquiv.inner_map_map (rot2 θ) _ _).symm
    rw [(rot2 θ).apply_symm_apply] at h2
    exact h2.trans hk
  · rintro ⟨a₀, ha₀, rfl⟩ n
    have h1 : shift2 (fun i => rot2 θ (b i)) n = rot2 θ (shift2 b n) := by simp [shift2]
    rw [h1, LinearIsometryEquiv.inner_map_map]
    exact ha₀ n

private lemma dual_eq_of_lattice_eq {b₁ b₂ : Frame2} (h : Lattice2 b₁ = Lattice2 b₂) :
    DualLattice2 b₁ = DualLattice2 b₂ := by
  ext a; constructor <;> intro ha n
  · have hmem : shift2 b₂ n ∈ Lattice2 b₁ := by rw [h]; exact ⟨n, rfl⟩
    rcases hmem with ⟨m, hm⟩; rw [← hm]; exact ha m
  · have hmem : shift2 b₁ n ∈ Lattice2 b₂ := by rw [← h]; exact ⟨n, rfl⟩
    rcases hmem with ⟨m, hm⟩; rw [← hm]; exact ha m

private lemma area2_eq_of_lattice_eq {b₁ b₂ : Frame2}
    (hb₁ : LinearIndependent ℝ b₁) (_hb₂ : LinearIndependent ℝ b₂)
    (h : Lattice2 b₁ = Lattice2 b₂) : area2 b₁ = area2 b₂ := by
  have h10 : b₁ 0 ∈ Lattice2 b₂ := by rw [← h]; exact ⟨![1, 0], by simp [shift2]⟩
  have h11 : b₁ 1 ∈ Lattice2 b₂ := by rw [← h]; exact ⟨![0, 1], by simp [shift2]⟩
  have h20 : b₂ 0 ∈ Lattice2 b₁ := by rw [h]; exact ⟨![1, 0], by simp [shift2]⟩
  have h21 : b₂ 1 ∈ Lattice2 b₁ := by rw [h]; exact ⟨![0, 1], by simp [shift2]⟩
  obtain ⟨m0, hm0⟩ := h10; obtain ⟨m1, hm1⟩ := h11
  obtain ⟨n0, hn0⟩ := h20; obtain ⟨n1, hn1⟩ := h21
  have hdet1 : det2 b₁ = ((m0 0 * m1 1 - m0 1 * m1 0 : ℤ) : ℝ) * det2 b₂ := by
    simp only [det2, ← hm0, ← hm1, shift2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Int.cast_sub, Int.cast_mul]; ring
  have hdet2 : det2 b₂ = ((n0 0 * n1 1 - n0 1 * n1 0 : ℤ) : ℝ) * det2 b₁ := by
    simp only [det2, ← hn0, ← hn1, shift2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Int.cast_sub, Int.cast_mul]; ring
  have hd1_ne : det2 b₁ ≠ 0 := by
    intro hd0
    have h1 := (dualBasis2_spec b₁ hb₁).2.2.2 0 0
    simp only [↓reduceIte] at h1
    have hdb0 : dualBasis2 b₁ 0 = 0 := by ext i; fin_cases i <;> simp [dualBasis2, hd0]
    rw [hdb0, inner_zero_left] at h1; norm_num at h1
  set d1 : ℤ := m0 0 * m1 1 - m0 1 * m1 0
  set d2 : ℤ := n0 0 * n1 1 - n0 1 * n1 0
  have hprod_r : ((d1 * d2 : ℤ) : ℝ) * det2 b₁ = 1 * det2 b₁ := by
    push_cast; rw [mul_assoc, ← hdet2, ← hdet1, one_mul]
  have hprod_z : d1 * d2 = 1 := by exact_mod_cast mul_right_cancel₀ hd1_ne hprod_r
  have hd1_abs : |(d1 : ℝ)| = 1 := by
    rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod_z).imp And.left And.left with h1 | h1 <;> simp [h1]
  rw [area2, area2, hdet1, abs_mul, hd1_abs, one_mul]

private lemma area2_eq_of_rot2 {b₁ b₀ : Frame2} {θ : ℝ}
    (hb₁ : LinearIndependent ℝ b₁) (hb₀ : LinearIndependent ℝ b₀)
    (hlat : Lattice2 b₁ = (rot2 θ) '' Lattice2 b₀) :
    area2 b₁ = area2 b₀ := by
  let bR : Frame2 := fun i => rot2 θ (b₀ i)
  have hbR_lat : Lattice2 bR = (rot2 θ) '' Lattice2 b₀ := by
    ext x; constructor
    · rintro ⟨n, rfl⟩; exact ⟨shift2 b₀ n, ⟨n, rfl⟩, by simp [bR, shift2]⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, by simp [bR, shift2]⟩
  have hbR_indep : LinearIndependent ℝ bR :=
    hb₀.map' (rot2 θ).toLinearMap (LinearEquiv.ker (rot2 θ).toLinearEquiv)
  have harea_eq := area2_eq_of_lattice_eq hb₁ hbR_indep (hlat.trans hbR_lat.symm)
  have hdet_rot : det2 bR = det2 b₀ := by
    simp only [det2, bR, rot2, rot2Map, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcs := Real.cos_sq_add_sin_sq θ
    calc (Real.cos θ * b₀ 0 0 - Real.sin θ * b₀ 0 1) * (Real.sin θ * b₀ 1 0 + Real.cos θ * b₀ 1 1) -
          (Real.sin θ * b₀ 0 0 + Real.cos θ * b₀ 0 1) * (Real.cos θ * b₀ 1 0 - Real.sin θ * b₀ 1 1)
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (b₀ 0 0 * b₀ 1 1 - b₀ 0 1 * b₀ 1 0) := by ring
      _ = b₀ 0 0 * b₀ 1 1 - b₀ 0 1 * b₀ 1 0 := by rw [hcs, one_mul]
  rw [harea_eq, area2, area2, hdet_rot]

private lemma dual_eq_rot2_image {b₁ b₀ : Frame2} {θ : ℝ}
    (hlat : Lattice2 b₁ = (rot2 θ) '' Lattice2 b₀) :
    DualLattice2 b₁ = (rot2 θ) '' DualLattice2 b₀ := by
  let bR : Frame2 := fun i => rot2 θ (b₀ i)
  have hbR_lat : Lattice2 bR = (rot2 θ) '' Lattice2 b₀ := by
    ext x; constructor
    · rintro ⟨n, rfl⟩; exact ⟨shift2 b₀ n, ⟨n, rfl⟩, by simp [bR, shift2]⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, by simp [bR, shift2]⟩
  rw [dual_eq_of_lattice_eq (hlat.trans hbR_lat.symm), dual_rot2_image]

/-- Two explicit acute partners `b_±(a)` of `a` (with `‖a‖ = √x`) satisfying `‖b‖ = √x`
and `⟪a, b⟫ = c_ip` (for `0 < c_ip < x`). -/
private def partnerPlus (c_ip x : ℝ) (a : E2) : E2 :=
  (c_ip / x) • a + Real.sqrt (1 - (c_ip / x) ^ 2) • rot2 (Real.pi / 2) a

private def partnerMinus (c_ip x : ℝ) (a : E2) : E2 :=
  (c_ip / x) • a - Real.sqrt (1 - (c_ip / x) ^ 2) • rot2 (Real.pi / 2) a

private lemma rot2_pi_div_two_inner (a : E2) : ⟪a, rot2 (Real.pi / 2) a⟫_ℝ = 0 := by
  simp only [rot2, rot2Map, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk, Real.cos_pi_div_two, Real.sin_pi_div_two,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma partner_iff {c_ip x : ℝ} (hx : 0 < x) (hc0 : 0 < c_ip) (hc1 : c_ip < x)
    {a b : E2} (ha : ‖a‖ ^ 2 = x) :
    (‖b‖ ^ 2 = x ∧ ⟪a, b⟫_ℝ = c_ip) ↔ (b = partnerPlus c_ip x a ∨ b = partnerMinus c_ip x a) := by
  let ap : E2 := rot2 (Real.pi / 2) a
  have hap_norm : ‖ap‖ ^ 2 = x := by dsimp [ap]; rw [LinearIsometryEquiv.norm_map]; exact ha
  have hap_orth : ⟪a, ap⟫_ℝ = 0 := rot2_pi_div_two_inner a
  have h1c : 0 < 1 - (c_ip / x) ^ 2 := by
    have : (c_ip / x) ^ 2 < 1 := by
      have h1 : c_ip / x < 1 := (div_lt_one hx).mpr hc1
      have h0 : 0 < c_ip / x := div_pos hc0 hx
      nlinarith
    linarith
  constructor
  · rintro ⟨hb_norm, hab⟩
    -- Project `b` onto orthogonal basis `{a, ap}` of `E2`:
    let α : ℝ := ⟪b, a⟫_ℝ / x
    let β : ℝ := ⟪b, ap⟫_ℝ / x
    have hα : α = c_ip / x := by dsimp [α]; rw [real_inner_comm, hab]
    have hdecomp : b = α • a + β • ap := by
      have hr : b - (α • a + β • ap) = 0 := by
        have hap_orth' : ⟪ap, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hap_orth
        have h1 : ⟪b - (α • a + β • ap), a⟫_ℝ = 0 := by
          rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
            real_inner_self_eq_norm_sq, hap_orth', ha]
          dsimp [α]; simp only [conj_trivial, mul_zero, add_zero]
          field_simp [hx.ne']; ring
        have h2 : ⟪b - (α • a + β • ap), ap⟫_ℝ = 0 := by
          rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
            real_inner_self_eq_norm_sq, hap_orth, hap_norm]
          dsimp [β]; simp only [conj_trivial, mul_zero, zero_add]
          field_simp [hx.ne']; ring
        set d : E2 := b - (α • a + β • ap)
        have hdet : det2 ![a, ap] = x := by
          have hap0 : ap 0 = -a 1 := by
            simp [ap, rot2, rot2Map, Real.cos_pi_div_two, Real.sin_pi_div_two]
          have hap1 : ap 1 = a 0 := by
            simp [ap, rot2, rot2Map, Real.cos_pi_div_two, Real.sin_pi_div_two]
          simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one, hap0, hap1]
          have hsq : a 0 ^ 2 + a 1 ^ 2 = x := by
            rw [← ha, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
          linarith
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two] at h1 h2
        have hd0 : d 0 * x = 0 := by
          rw [← hdet]; simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination ap 1 * h1 - a 1 * h2
        have hd1 : d 1 * x = 0 := by
          rw [← hdet]; simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination -ap 0 * h1 + a 0 * h2
        ext i; fin_cases i
        · exact (mul_eq_zero.mp hd0).resolve_right hx.ne'
        · exact (mul_eq_zero.mp hd1).resolve_right hx.ne'
      exact sub_eq_zero.mp hr
    have hβ_sq : β ^ 2 = 1 - (c_ip / x) ^ 2 := by
      have hsq : ‖α • a + β • ap‖ ^ 2 = (α ^ 2 + β ^ 2) * x := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, ha, hap_norm, inner_smul_left, inner_smul_right, hap_orth]
        simp; ring
      rw [← hdecomp, hb_norm, hα] at hsq
      nlinarith [hx]
    have hβ_pm : β = Real.sqrt (1 - (c_ip / x) ^ 2) ∨ β = -Real.sqrt (1 - (c_ip / x) ^ 2) := by
      have hsq : β ^ 2 = (Real.sqrt (1 - (c_ip / x) ^ 2)) ^ 2 := by rw [hβ_sq, Real.sq_sqrt h1c.le]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    rcases hβ_pm with hβ | hβ
    · left; rw [hdecomp, hα, hβ]; rfl
    · right; rw [hdecomp, hα, hβ]; dsimp [partnerMinus, ap]; rw [neg_smul, ← sub_eq_add_neg]
  · rintro (rfl | rfl)
    · refine ⟨?_, ?_⟩
      · dsimp [partnerPlus]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, ha, hap_norm, inner_smul_left, inner_smul_right,
          hap_orth, Real.sq_sqrt h1c.le]
        simp; ring
      · dsimp [partnerPlus]
        rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, ha, hap_orth]
        simp; field_simp [hx.ne']
    · refine ⟨?_, ?_⟩
      · dsimp [partnerMinus]
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, ha, hap_norm, inner_smul_left, inner_smul_right,
          hap_orth, Real.sq_sqrt h1c.le]
        simp; ring
      · dsimp [partnerMinus]
        rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, ha, hap_orth]
        simp; field_simp [hx.ne']

private lemma partnerPlus_inner_partnerMinus {c_ip x : ℝ} (hx : 0 < x) (hc0 : 0 < c_ip) (hc1 : c_ip < x)
    {a : E2} (ha : ‖a‖ ^ 2 = x) :
    ⟪partnerPlus c_ip x a, partnerMinus c_ip x a⟫_ℝ = (2 * (c_ip / x) ^ 2 - 1) * x := by
  let ap : E2 := rot2 (Real.pi / 2) a
  have hap_norm : ‖ap‖ ^ 2 = x := by dsimp [ap]; rw [LinearIsometryEquiv.norm_map]; exact ha
  have hap_orth : ⟪a, rot2 (Real.pi / 2) a⟫_ℝ = 0 := rot2_pi_div_two_inner a
  have hap_orth' : ⟪rot2 (Real.pi / 2) a, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hap_orth
  have h1c : 0 ≤ 1 - (c_ip / x) ^ 2 := by
    have : c_ip / x ≤ 1 := (div_le_one hx).mpr hc1.le
    have : 0 ≤ c_ip / x := div_nonneg hc0.le hx.le
    nlinarith
  dsimp [partnerPlus, partnerMinus]
  rw [inner_add_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hap_orth, hap_orth', ha, hap_norm]
  simp only [conj_trivial, mul_zero, sub_zero, zero_sub]
  have hsq : Real.sqrt (1 - (c_ip / x) ^ 2) * Real.sqrt (1 - (c_ip / x) ^ 2) = 1 - (c_ip / x) ^ 2 :=
    Real.mul_self_sqrt h1c
  nlinarith [hsq]

private lemma conv_props {χ₁ χ₂ : E2 → ℝ} {r₁ r₂ : ℝ} (_hr₁ : 0 < r₁) (_hr₂ : 0 < r₂)
    (hχ₁_cont : Continuous χ₁) (hχ₁_supp : HasCompactSupport χ₁) (hχ₁_ball : tsupport χ₁ ⊆ Metric.ball (0 : E2) r₁)
    (hχ₂_cont : Continuous χ₂) (hχ₂_supp : HasCompactSupport χ₂) (hχ₂_ball : tsupport χ₂ ⊆ Metric.ball (0 : E2) r₂) :
    let conv : E2 → ℝ := fun ξ => ∫ u : E2, χ₁ u * χ₂ (u - ξ)
    Continuous conv ∧ HasCompactSupport conv ∧ tsupport conv ⊆ Metric.ball (0 : E2) (r₁ + r₂) := by
  intro conv
  let K : Set E2 := (fun p : E2 × E2 => p.1 - p.2) '' (tsupport χ₁ ×ˢ tsupport χ₂)
  have hK_comp : IsCompact K :=
    (hχ₁_supp.isCompact.prod hχ₂_supp.isCompact).image (continuous_fst.sub continuous_snd)
  have hK_sub : K ⊆ Metric.ball (0 : E2) (r₁ + r₂) := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖u‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hχ₁_ball hu
    have h2 : ‖v‖ < r₂ := by simpa [Metric.mem_ball, dist_zero_right] using hχ₂_ball hv
    exact lt_of_le_of_lt (norm_sub_le u v) (add_lt_add h1 h2)
  have hconv_zero : ∀ ξ : E2, ξ ∉ K → conv ξ = 0 := fun ξ hξ => by
    dsimp [conv]
    have h0 : ∀ u : E2, χ₁ u * χ₂ (u - ξ) = 0 := fun u => by
      by_cases hu : u ∈ tsupport χ₁
      · by_cases hv : u - ξ ∈ tsupport χ₂
        · exfalso; exact hξ ⟨(u, u - ξ), ⟨hu, hv⟩, sub_sub_cancel u ξ⟩
        · rw [image_eq_zero_of_notMem_tsupport hv, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hu, zero_mul]
    simp_rw [h0]; exact integral_zero _ _
  have hconv_cont : Continuous conv := by
    obtain ⟨M₂, hM₂⟩ := hχ₂_supp.isCompact.exists_bound_of_continuousOn hχ₂_cont.continuousOn
    have hdom : Integrable (fun u : E2 => ‖χ₁ u‖ * max 0 M₂) volume :=
      (hχ₁_cont.norm.integrable_of_hasCompactSupport (hχ₁_supp.comp_left norm_zero)).mul_const _
    refine continuous_of_dominated (bound := fun u => ‖χ₁ u‖ * max 0 M₂)
      (fun ξ => (hχ₁_cont.mul (hχ₂_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
      (fun ξ => Filter.Eventually.of_forall fun u => ?_) hdom
      (Filter.Eventually.of_forall fun u => continuous_const.mul (hχ₂_cont.comp (continuous_const.sub continuous_id)))
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hm : u - ξ ∈ tsupport χ₂
    · exact le_trans (hM₂ _ hm) (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]; exact le_max_left _ _
  exact ⟨hconv_cont, HasCompactSupport.intro hK_comp hconv_zero,
    (closure_minimal (fun ξ hξ => by by_contra hnot; exact hξ (hconv_zero ξ hnot)) hK_comp.isClosed).trans hK_sub⟩

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
      have hrew : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  have hpair : Integrable (fun a => ∑ i ∈ s, f i a) μ ∧
      ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih =>
      have hx' : Integrable (f x) μ := hf x (Finset.mem_cons_self x s)
      have hs' := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
      simp_rw [Finset.sum_cons]
      exact ⟨hx'.add hs'.1, by rw [integral_add hx' hs'.1, hs'.2]⟩
  exact hpair.2

/-- Aggregated Bessel bound on any open set `E` of diameter `≤ 1`:
if each `l ∈ B` contributes at most `4` to `∑ i ∈ L, ‖m i l‖²`, then
`(4 * Z)⁻¹ * ∑ i ∈ L, ∫ χ * |∑_{l ∈ B} ω_l m_i(l) e^{-2πi ⟨p_l, ξ⟩}|² ≤ 1`. -/
private lemma aggregated_bessel_smooth_diam {X : Config} {D : PlanarLayerDecomp X}
    (td : TransverseData D) {ι : Type*} (L : Finset ι) (B : Finset D.Layer)
    (m : ι → D.Layer → ℂ) (hmult : ∀ l ∈ B, ∑ i ∈ L, ‖m i l‖ ^ 2 ≤ 4)
    {Z : ℝ} (hZ_pos : 0 < Z) (hZ_def : Z = ∑ l ∈ B, layerWeight D l)
    {E : Set E2} (hE : IsOpen E) (hdiam : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ 1)
    {χ : E2 → ℝ} (hχ_supp : HasCompactSupport χ) (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_E : tsupport χ ⊆ E) (hχ_bd : ∀ ξ, 0 ≤ χ ξ ∧ χ ξ ≤ 1) :
    (4 * Z)⁻¹ * ∫ ξ : E2, χ ξ *
      (∑ i ∈ L, ‖∑ l ∈ B, (layerWeight D l : ℂ) * m i l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) ≤ 1 := by
  obtain ⟨W, hW⟩ := td.weight_bounds
  have hint_i : ∀ i ∈ L, Integrable (fun ξ : E2 => χ ξ *
      ‖∑ l ∈ B, (layerWeight D l : ℂ) * m i l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) volume := fun i _ =>
    (hχ_smooth.continuous.mul ((continuous_sum_finset B fun l _ =>
      continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport
      hχ_supp.mul_right
  have hswap : (∫ ξ : E2, χ ξ * ∑ i ∈ L, ‖∑ l ∈ B, (layerWeight D l : ℂ) * m i l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
      ∑ i ∈ L, ∫ ξ : E2, χ ξ * ‖∑ l ∈ B, (layerWeight D l : ℂ) * m i l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
    simp_rw [Finset.mul_sum]
    exact integral_sum_finset L hint_i
  rw [hswap, inv_mul_le_iff₀ (by positivity), mul_one]
  have hterm : ∀ i ∈ L,
      (∫ ξ : E2, χ ξ * ‖∑ l ∈ B, (layerWeight D l : ℂ) * m i l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) ≤
      ∑ l ∈ B, layerWeight D l * ‖m i l‖ ^ 2 := by
    intro i _
    let v : D.Layer → ℂ := fun l => ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * m i l
    have hb := half_disk_bessel_smooth_diam td B v hE hdiam χ hχ_supp hχ_smooth hχ_E hχ_bd
    have hrew : (∫ ξ : E2, χ ξ * ‖∑ l ∈ B, (layerWeight D l : ℂ) * m i l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
        ∫ ξ : E2, χ ξ * ‖∑ l ∈ B, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => ?_
      dsimp [v]
      have hsq : ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) =
          (layerWeight D l : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [(hW l).1])]
      have hexp : (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ)) =
          (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hexp, ← hsq]; ring
    have hv_sum : ∑ l ∈ B, ‖v l‖ ^ 2 = ∑ l ∈ B, layerWeight D l * ‖m i l‖ ^ 2 :=
      Finset.sum_congr rfl fun l _ => by
        dsimp [v]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (by linarith [(hW l).1])]
    rw [hrew, ← hv_sum]; exact hb
  calc ∑ i ∈ L, ∫ ξ : E2, χ ξ * ‖∑ l ∈ B, (layerWeight D l : ℂ) * m i l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
      ≤ ∑ i ∈ L, ∑ l ∈ B, layerWeight D l * ‖m i l‖ ^ 2 := Finset.sum_le_sum hterm
    _ = ∑ l ∈ B, layerWeight D l * (∑ i ∈ L, ‖m i l‖ ^ 2) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ l ∈ B, layerWeight D l * 4 :=
        Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hmult l hl) (by linarith [(hW l).1])
    _ = 4 * Z := by rw [← Finset.sum_mul, ← hZ_def, mul_comm]

/-- Uniform local `L¹` bound for aggregated diffraction densities on `closedBall 0 r`. -/
private lemma aggregated_local_L1_bound {X : Config} {D : PlanarLayerDecomp X}
    (td : TransverseData D) {ι : Type*} (L : ℕ → Finset ι) (B : ℕ → Finset D.Layer)
    (m : ι → D.Layer → ℂ) (hmult : ∀ n, ∀ l ∈ B n, ∑ i ∈ L n, ‖m i l‖ ^ 2 ≤ 4)
    {Z : ℕ → ℝ} (hZ_pos : ∀ n, 0 < Z n) (hZ_def : ∀ n, Z n = ∑ l ∈ B n, layerWeight D l)
    (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ∫ ξ in Metric.closedBall (0 : E2) (r : ℝ),
        (4 * Z n)⁻¹ * ∑ i ∈ L n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * m i l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 ≤ C := by
  obtain ⟨t, _, ht_fin, hcov⟩ := (isCompact_closedBall (0 : E2) (r : ℝ)).elim_finite_subcover_image
    (fun (c : E2) (_ : c ∈ Metric.closedBall (0 : E2) (r : ℝ)) => Metric.isOpen_ball (x := c) (ε := (1 / 4 : ℝ)))
    (fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)))
  let F : Finset E2 := ht_fin.toFinset
  let χB : ∀ c : E2, ContDiffBump c := fun c => ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
  let χ : E2 → E2 → ℝ := fun c => χB c
  refine ⟨(F.card : ℝ), Nat.cast_nonneg _, fun n => ?_⟩
  let ρ : E2 → ℝ := fun ξ => (4 * Z n)⁻¹ * ∑ i ∈ L n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * m i l *
    Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
  have hρ_cont : Continuous ρ :=
    continuous_const.mul (continuous_sum_finset (L n) fun i _ =>
      (continuous_sum_finset (B n) fun l _ => continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)
  have hρ_nn : ∀ ξ, 0 ≤ ρ ξ := fun ξ =>
    mul_nonneg (inv_nonneg.mpr (by linarith [hZ_pos n])) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpt : ∀ ξ : E2, (Metric.closedBall (0 : E2) (r : ℝ)).indicator ρ ξ ≤ ∑ c ∈ F, χ c ξ * ρ ξ := fun ξ => by
    by_cases hmem : ξ ∈ Metric.closedBall (0 : E2) (r : ℝ)
    · rw [Set.indicator_of_mem hmem]
      obtain ⟨c₀, hc₀t, hξ_ball⟩ := Set.mem_iUnion₂.mp (hcov hmem)
      have h1 : χ c₀ ξ = 1 := (χB c₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hξ_ball)
      calc ρ ξ = χ c₀ ξ * ρ ξ := by rw [h1, one_mul]
        _ ≤ ∑ c ∈ F, χ c ξ * ρ ξ :=
            Finset.single_le_sum (fun c _ => mul_nonneg (χB c).nonneg (hρ_nn ξ))
              ((Set.Finite.mem_toFinset ht_fin).mpr hc₀t)
    · rw [Set.indicator_of_notMem hmem]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (χB c).nonneg (hρ_nn ξ)
  have hint_ind : Integrable ((Metric.closedBall (0 : E2) (r : ℝ)).indicator ρ) volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (hρ_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have hint_c : ∀ c : E2, Integrable (fun ξ : E2 => χ c ξ * ρ ξ) volume := fun c =>
    ((χB c).continuous.mul hρ_cont).integrable_of_hasCompactSupport (χB c).hasCompactSupport.mul_right
  have hint_sum : Integrable (fun ξ : E2 => ∑ c ∈ F, χ c ξ * ρ ξ) volume := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        have hrew : (fun ξ : E2 => ∑ c ∈ insert a s, χ c ξ * ρ ξ) =
            fun ξ : E2 => χ a ξ * ρ ξ + ∑ c ∈ s, χ c ξ * ρ ξ := by funext ξ; exact Finset.sum_insert ha
        rw [hrew]; exact (hint_c a).add ih
  calc ∫ ξ in Metric.closedBall (0 : E2) (r : ℝ), ρ ξ
      = ∫ ξ : E2, (Metric.closedBall (0 : E2) (r : ℝ)).indicator ρ ξ :=
          (integral_indicator Metric.isClosed_closedBall.measurableSet).symm
    _ ≤ ∫ ξ : E2, ∑ c ∈ F, χ c ξ * ρ ξ := integral_mono hint_ind hint_sum hpt
    _ = ∑ c ∈ F, ∫ ξ : E2, χ c ξ * ρ ξ := integral_sum_finset F fun c _ => hint_c c
    _ ≤ ∑ _c ∈ F, (1 : ℝ) := Finset.sum_le_sum fun c _ => by
          have hsupp_sub : tsupport (χ c) ⊆ Metric.ball c (1 / 2) := by
            change tsupport (χB c) ⊆ _
            rw [(χB c).tsupport_eq]
            exact Metric.closedBall_subset_ball (by norm_num : (3 / 8 : ℝ) < 1 / 2)
          have hdiam : ∀ x ∈ Metric.ball c (1 / 2), ∀ y ∈ Metric.ball c (1 / 2), ‖x - y‖ ≤ 1 := fun x hx y hy => by
            rw [Metric.mem_ball, dist_eq_norm] at hx hy
            have htri := norm_sub_le (x - c) (y - c)
            have heq : (x - c) - (y - c) = x - y := by abel
            rw [heq] at htri; linarith
          have hb := aggregated_bessel_smooth_diam td (L n) (B n) m (hmult n) (hZ_pos n) (hZ_def n)
            Metric.isOpen_ball hdiam (χB c).hasCompactSupport (χB c).contDiff hsupp_sub
            (fun ξ => ⟨(χB c).nonneg, (χB c).le_one⟩)
          have hrew : (∫ ξ : E2, χ c ξ * ρ ξ) =
              (4 * Z n)⁻¹ * ∫ ξ : E2, χ c ξ * ∑ i ∈ L n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * m i l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
            rw [← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by dsimp [ρ]; ring)
          rw [hrew]; exact hb
    _ = (F.card : ℝ) := by simp

/-- Single-label smooth-bump tail bound using `td.marked_gap` (extracted so both `η` and `ζ`
can sum it over their label sets `A_n`, `P_n`). -/
private lemma single_label_gap_tail_bound {X : Config} {D : PlanarLayerDecomp X}
    (td : TransverseData D) {a : E2} (ha : a ≠ 0) {R w : ℝ} (hw : 0 < w)
    {χ : E2 → ℝ} (hχ_supp : HasCompactSupport χ) (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_ball : tsupport χ ⊆ Metric.ball (0 : E2) (Real.sqrt (max 0 (1 - ‖a‖ ^ 2))))
    (hχ_bd : ∀ ξ, 0 ≤ χ ξ ∧ χ ξ ≤ 1)
    {K C : ℝ} (hK_nn : 0 ≤ K) (hC_nn : 0 ≤ C)
    (hFf_decay : ∀ y : E2,
      ‖(𝓕 ((hχ_supp.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hχ_smooth))) y‖ ≤ K * (1 + ‖y‖) ^ (-5 : ℝ))
    (hC_bd : ∀ t : E2,
      Summable (fun l : D.Layer => layerWeight D l * (1 + ‖D.transverse l - t‖) ^ (-4 : ℝ)) ∧
      (∑' l : D.Layer, layerWeight D l * (1 + ‖D.transverse l - t‖) ^ (-4 : ℝ)) ≤ C) :
    let Bn := (td.local_finite R).toFinset
    let Sn := Bn.filter (fun l => a ∈ DualLattice2 (D.basis l))
    (∫ ξ : E2, χ ξ *
      ‖∑ l ∈ Bn, (layerWeight D l : ℂ) * indMark D a l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) ≤
    K * C * (∑ l ∈ (td.local_finite (R + w)).toFinset.filter
        (fun l => a ∈ DualLattice2 (D.basis l) ∧ R - w ≤ ‖D.transverse l‖), layerWeight D l) +
    (K * C / (1 + w)) * (∑ l ∈ Sn, layerWeight D l) := by
  intro Bn Sn
  obtain ⟨W, hW⟩ := td.weight_bounds
  let f : 𝓢(E2, ℂ) :=
    (hχ_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχ_smooth)
  have hf_supp : HasCompactSupport f := hχ_supp.comp_left Complex.ofReal_zero
  have hf_ball : tsupport f ⊆ Metric.ball (0 : E2) (Real.sqrt (max 0 (1 - ‖a‖ ^ 2))) := fun ξ hξ =>
    hχ_ball (tsupport_comp_subset Complex.ofReal_zero χ hξ)
  have hK4 : ∀ y : E2, ‖(𝓕 f) y‖ ≤ K * (1 + ‖y‖) ^ (-4 : ℝ) := fun y => by
    refine le_trans (hFf_decay y) (mul_le_mul_of_nonneg_left ?_ hK_nn)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) (by norm_num)
  have hsum_Bn_eq_Sn : ∀ ξ : E2,
      (∑ l ∈ Bn, (layerWeight D l : ℂ) * indMark D a l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))) =
      ∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ)) := fun ξ => by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp [indMark]; split_ifs <;> simp
  simp_rw [hsum_Bn_eq_Sn]
  have hexpand : ((∫ ξ : E2, χ ξ *
        ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ l ∈ Sn, (layerWeight D l : ℂ) * starRingEnd ℂ (layerMark D a l) *
        (∑ l' ∈ Sn, (layerWeight D l' : ℂ) * layerMark D a l' * (𝓕 f) (D.transverse l' - D.transverse l)) := by
    have hinner : ∀ l ∈ Sn,
        (layerWeight D l : ℂ) * starRingEnd ℂ (layerMark D a l) *
          (∑ l' ∈ Sn, (layerWeight D l' : ℂ) * layerMark D a l' * (𝓕 f) (D.transverse l' - D.transverse l)) =
        ∫ ξ : E2, ((χ ξ : ℝ) : ℂ) *
          ((layerWeight D l : ℂ) * starRingEnd ℂ (layerMark D a l) *
            Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))) *
          (∑ l' ∈ Sn, (layerWeight D l' : ℂ) * layerMark D a l' *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l', ξ⟫_ℝ : ℂ))) := by
      intro l _
      rw [Finset.mul_sum]
      have hterm : ∀ l' ∈ Sn,
          (layerWeight D l : ℂ) * starRingEnd ℂ (layerMark D a l) *
            ((layerWeight D l' : ℂ) * layerMark D a l' * (𝓕 f) (D.transverse l' - D.transverse l)) =
          ∫ ξ : E2, ((χ ξ : ℝ) : ℂ) *
            ((layerWeight D l : ℂ) * starRingEnd ℂ (layerMark D a l) *
              Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))) *
            ((layerWeight D l' : ℂ) * layerMark D a l' *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l', ξ⟫_ℝ : ℂ))) := by
        intro l' _
        have hf_apply : ∀ ξ : E2, f ξ = ((χ ξ : ℝ) : ℂ) := fun _ => rfl
        rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only; rw [smul_eq_mul, hf_apply, real_inner_comm, inner_sub_left]
        have hexp : Complex.exp (((-2 * Real.pi * (⟪D.transverse l', ξ⟫_ℝ - ⟪D.transverse l, ξ⟫_ℝ) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l', ξ⟫_ℝ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      rw [Finset.sum_congr rfl hterm, ← integral_sum_finset]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by dsimp only; rw [← Finset.mul_sum])
      · intro l' _
        exact (((Complex.continuous_ofReal.comp hχ_smooth.continuous).mul
          (continuous_const.mul (Continuous.cexp (by fun_prop)))).mul
          (continuous_const.mul (Continuous.cexp (by fun_prop)))).integrable_of_hasCompactSupport
          (((hχ_supp.comp_left Complex.ofReal_zero).mul_right).mul_right)
    rw [Finset.sum_congr rfl hinner, ← integral_sum_finset]
    · have hrew : (fun ξ : E2 => ∑ l ∈ Sn, ((χ ξ : ℝ) : ℂ) *
          ((layerWeight D l : ℂ) * starRingEnd ℂ (layerMark D a l) *
            Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))) *
          (∑ l' ∈ Sn, (layerWeight D l' : ℂ) * layerMark D a l' *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l', ξ⟫_ℝ : ℂ)))) =
        fun ξ : E2 => ((χ ξ * ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
        funext ξ
        set T : ℂ := ∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))
        have hT_conj : starRingEnd ℂ T = ∑ l ∈ Sn, (layerWeight D l : ℂ) * starRingEnd ℂ (layerMark D a l) *
            Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ)) := by
          dsimp [T]; rw [map_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, map_neg, map_ofNat]
          congr 1; congr 1; ring
        have hfact : (∑ l ∈ Sn, ((χ ξ : ℝ) : ℂ) *
            ((layerWeight D l : ℂ) * starRingEnd ℂ (layerMark D a l) *
              Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))) * T) =
            ((χ ξ : ℝ) : ℂ) * (starRingEnd ℂ T * T) := by
          rw [hT_conj, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [hfact, mul_comm (starRingEnd ℂ T) T, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
      rw [hrew]
      have hint_r : Integrable (fun ξ : E2 => χ ξ * ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) volume :=
        (hχ_smooth.continuous.mul ((continuous_sum_finset Sn fun l _ =>
          continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport
          hχ_supp.mul_right
      simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hint_r).symm
    · intro l _
      exact (((Complex.continuous_ofReal.comp hχ_smooth.continuous).mul
        (continuous_const.mul (Continuous.cexp (by fun_prop)))).mul
        (continuous_sum_finset Sn fun l' _ =>
          continuous_const.mul (Continuous.cexp (by fun_prop)))).integrable_of_hasCompactSupport
        (((hχ_supp.comp_left Complex.ofReal_zero).mul_right).mul_right)
  have htail_bound : ∀ l ∈ Sn,
      ‖∑ l' ∈ Sn, (layerWeight D l' : ℂ) * layerMark D a l' * (𝓕 f) (D.transverse l' - D.transverse l)‖ ≤
        if R - w ≤ ‖D.transverse l‖ then K * C else K * C / (1 + w) := by
    intro l _
    let modl : E2 → ℂ := fun ξ => Complex.exp (((2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
    have hmod_smooth : ContDiff ℝ ∞ modl :=
      ContDiff.cexp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (innerSL ℝ (D.transverse l)).contDiff)).mul contDiff_const)
    let fl : 𝓢(E2, ℂ) := (hf_supp.mul_left (f := modl)).toSchwartzMap (hmod_smooth.mul (f.smooth ⊤))
    have hfl_F : ∀ y : E2, (𝓕 fl) y = (𝓕 f) (y - D.transverse l) := fun y => by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      change Complex.exp (((-2 * Real.pi * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) • (modl ξ * f ξ) =
        Complex.exp (((-2 * Real.pi * ⟪ξ, y - D.transverse l⟫_ℝ : ℝ) : ℂ) * Complex.I) • f ξ
      simp only [smul_eq_mul, modl, inner_sub_right, real_inner_comm (D.transverse l) ξ]
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hgap_l := td.marked_gap a ha fl hf_supp.mul_left (fun ξ hξ => hf_ball (tsupport_mul_subset_right hξ))
    simp_rw [hfl_F] at hgap_l
    let term : D.Layer → ℂ := fun l' =>
      (layerWeight D l' : ℂ) * indMark D a l' * (𝓕 f) (D.transverse l' - D.transverse l)
    have hterm_summable : Summable (fun l' => ‖term l'‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l' => ?_)
        ((hC_bd (D.transverse l)).1.mul_left K)
      dsimp [term]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hW l').1])]
      calc layerWeight D l' * ‖indMark D a l'‖ * ‖(𝓕 f) (D.transverse l' - D.transverse l)‖
          ≤ layerWeight D l' * 1 * (K * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (norm_indMark_le_one D a l') (by linarith [(hW l').1]))
              (hK4 _) (norm_nonneg _) (by linarith [(hW l').1])
        _ = K * (layerWeight D l' * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) := by ring
    have hgap_l' : HasSum term 0 := hgap_l.congr_fun fun l' => by
      dsimp [term, indMark]; split_ifs <;> simp
    have hsum_eq : ∑ l' ∈ Sn, (layerWeight D l' : ℂ) * layerMark D a l' * (𝓕 f) (D.transverse l' - D.transverse l) =
        - ∑' l' : D.Layer, if l' ∈ Sn then 0 else term l' := by
      have h1 : Summable (fun l' : D.Layer => if l' ∈ Sn then term l' else 0) :=
        summable_of_ne_finset_zero (s := Sn) (fun l' hl' => by simp [hl'])
      have h2 : Summable (fun l' : D.Layer => if l' ∈ Sn then 0 else term l') := by
        have hsplit : (fun l' => if l' ∈ Sn then (0 : ℂ) else term l') =
            fun l' => term l' - if l' ∈ Sn then term l' else 0 := by funext l'; split_ifs <;> simp
        rw [hsplit]; exact hgap_l'.summable.sub h1
      have hadd := h1.tsum_add h2
      have hsum_eq' : (∑' l', ((if l' ∈ Sn then term l' else 0) + (if l' ∈ Sn then 0 else term l'))) = 0 := by
        convert hgap_l'.tsum_eq using 1
        congr 1; funext l'; split_ifs <;> simp
      rw [hsum_eq', tsum_eq_sum (s := Sn) (fun l' hl' => by simp [hl'])] at hadd
      have hSn_sum : ∑ l' ∈ Sn, (if l' ∈ Sn then term l' else 0) =
          ∑ l' ∈ Sn, (layerWeight D l' : ℂ) * layerMark D a l' * (𝓕 f) (D.transverse l' - D.transverse l) :=
        Finset.sum_congr rfl fun l' hl' => by
          rw [ite_eq_left hl']; dsimp [term, indMark]; rw [ite_eq_left (Finset.mem_filter.mp hl').2]
      rw [hSn_sum] at hadd
      exact eq_neg_of_add_eq_zero_left hadd.symm
    rw [hsum_eq, norm_neg]
    have htail_norm : ‖∑' l' : D.Layer, if l' ∈ Sn then 0 else term l'‖ ≤
        ∑' l' : D.Layer, if l' ∈ Sn then 0 else ‖term l'‖ := by
      refine le_trans (norm_tsum_le_tsum_norm ?_) (le_of_eq (tsum_congr fun l' => by split_ifs <;> simp))
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l' => ?_) hterm_summable
      split_ifs <;> simp [norm_nonneg]
    refine le_trans htail_norm ?_
    split_ifs with hbd
    · have hle : ∑' l' : D.Layer, (if l' ∈ Sn then (0 : ℝ) else ‖term l'‖) ≤
          ∑' l' : D.Layer, K * (layerWeight D l' * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) := by
        refine Summable.tsum_le_tsum (fun l' => ?_)
          (Summable.of_nonneg_of_le (fun l' => by split_ifs <;> simp [norm_nonneg])
            (fun l' => by split_ifs <;> simp [norm_nonneg]) hterm_summable)
          ((hC_bd (D.transverse l)).1.mul_left K)
        split_ifs
        · exact mul_nonneg hK_nn (mul_nonneg (by linarith [(hW l').1])
            (Real.rpow_nonneg (by linarith [norm_nonneg (D.transverse l' - D.transverse l)]) _))
        · dsimp [term]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hW l').1])]
          calc layerWeight D l' * ‖indMark D a l'‖ * ‖(𝓕 f) (D.transverse l' - D.transverse l)‖
              ≤ layerWeight D l' * 1 * (K * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (norm_indMark_le_one D a l') (by linarith [(hW l').1]))
                  (hK4 _) (norm_nonneg _) (by linarith [(hW l').1])
            _ = K * (layerWeight D l' * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) := by ring
      exact le_trans hle (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hC_bd (D.transverse l)).2 hK_nn)
    · push Not at hbd
      have hle : ∑' l' : D.Layer, (if l' ∈ Sn then (0 : ℝ) else ‖term l'‖) ≤
          ∑' l' : D.Layer, (K / (1 + w)) * (layerWeight D l' * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) := by
        refine Summable.tsum_le_tsum (fun l' => ?_)
          (Summable.of_nonneg_of_le (fun l' => by split_ifs <;> simp [norm_nonneg])
            (fun l' => by split_ifs <;> simp [norm_nonneg]) hterm_summable)
          ((hC_bd (D.transverse l)).1.mul_left (K / (1 + w)))
        split_ifs with hl'
        · exact mul_nonneg (by positivity) (mul_nonneg (by linarith [(hW l').1])
            (Real.rpow_nonneg (by linarith [norm_nonneg (D.transverse l' - D.transverse l)]) _))
        · by_cases hl'S : a ∈ DualLattice2 (D.basis l')
          · have hge_R : R ≤ ‖D.transverse l'‖ := by
              by_contra hlt; push Not at hlt
              exact hl' (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hlt, hl'S⟩)
            have hdist_ge : w ≤ ‖D.transverse l' - D.transverse l‖ := by
              have htri := norm_add_le (D.transverse l' - D.transverse l) (D.transverse l)
              rw [sub_add_cancel] at htri; linarith
            have h1p : 0 < 1 + ‖D.transverse l' - D.transverse l‖ := by
              linarith [norm_nonneg (D.transverse l' - D.transverse l)]
            have hrpow_split : (1 + ‖D.transverse l' - D.transverse l‖) ^ (-5 : ℝ) ≤
                (1 + w)⁻¹ * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ) := by
              rw [show (-5 : ℝ) = (-1 : ℝ) + (-4 : ℝ) by norm_num, Real.rpow_add h1p, Real.rpow_neg_one]
              exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith)) (Real.rpow_nonneg h1p.le _)
            dsimp [term]
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hW l').1])]
            calc layerWeight D l' * ‖indMark D a l'‖ * ‖(𝓕 f) (D.transverse l' - D.transverse l)‖
                ≤ layerWeight D l' * 1 * (K * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-5 : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (norm_indMark_le_one D a l') (by linarith [(hW l').1]))
                    (hFf_decay _) (norm_nonneg _) (by linarith [(hW l').1])
              _ ≤ layerWeight D l' * 1 * (K * ((1 + w)⁻¹ * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_split hK_nn)
                    (by linarith [(hW l').1])
              _ = (K / (1 + w)) * (layerWeight D l' * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) := by
                  rw [div_eq_mul_inv]; ring
          · dsimp [term, indMark]
            rw [ite_eq_right hl'S, mul_zero, zero_mul, norm_zero]
            exact mul_nonneg (div_nonneg hK_nn (by linarith)) (mul_nonneg (by linarith [(hW l').1])
              (Real.rpow_nonneg (by linarith [norm_nonneg (D.transverse l' - D.transverse l)]) _))
      exact le_trans hle (by
        rw [tsum_mul_left, ← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_left (hC_bd (D.transverse l)).2 (div_nonneg hK_nn (by linarith)))
  have hI_nn : 0 ≤ ∫ ξ : E2, χ ξ *
      ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 :=
    integral_nonneg fun ξ => mul_nonneg (hχ_bd ξ).1 (sq_nonneg _)
  have hI_le : (∫ ξ : E2, χ ξ *
      ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) ≤
      ∑ l ∈ Sn, layerWeight D l * (if R - w ≤ ‖D.transverse l‖ then K * C else K * C / (1 + w)) := by
    have hnorm_I : (∫ ξ : E2, χ ξ *
        ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
        ‖((∫ ξ : E2, χ ξ *
          ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hI_nn]
    rw [hnorm_I, hexpand]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun l hl => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hW l).1]),
      Complex.norm_conj, norm_layerMark, mul_one]
    exact mul_le_mul_of_nonneg_left (htail_bound l hl) (by linarith [(hW l).1])
  refine le_trans hI_le ?_
  have hpt : ∀ l ∈ Sn,
      layerWeight D l * (if R - w ≤ ‖D.transverse l‖ then K * C else K * C / (1 + w)) ≤
      (if R - w ≤ ‖D.transverse l‖ then K * C * layerWeight D l else 0) +
        (K * C / (1 + w)) * layerWeight D l := fun l _ => by
    split_ifs
    · have : 0 ≤ (K * C / (1 + w)) * layerWeight D l :=
        mul_nonneg (div_nonneg (mul_nonneg hK_nn hC_nn) (by linarith)) (by linarith [(hW l).1])
      linarith
    · linarith
  refine le_trans (Finset.sum_le_sum hpt) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add ?_ le_rfl
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK_nn hC_nn)
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) (fun l _ _ => by linarith [(hW l).1])
  have h1 := Finset.mem_filter.mp hl
  have h2 := Finset.mem_filter.mp h1.1
  have hlt : ‖D.transverse l‖ < R := (Set.Finite.mem_toFinset _).mp h2.1
  exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (show ‖D.transverse l‖ < R + w by linarith),
    h2.2, h1.2⟩

/-- Aggregated gap persistence in the Følner vague limit: works for BOTH `η` (at `r = √x`,
giving `η (ball 0 h) = 0`) and `ζ` (at `r = √z`, giving `ζ (ball 0 e) = 0`). -/
private lemma aggregated_gap_vague_zero {X : Config} {D : PlanarLayerDecomp X}
    (td : TransverseData D) {ι : Type*} (L : ℕ → Finset ι) (vec : ι → E2) {r : ℝ}
    (hvec_ne : ∀ n, ∀ i ∈ L n, vec i ≠ 0)
    (hvec_norm : ∀ n, ∀ i ∈ L n, ‖vec i‖ = r)
    (hmult_all : ∀ n, ∀ l : D.Layer, ((L n).filter (fun i => vec i ∈ DualLattice2 (D.basis l))).card ≤ 4)
    {R Z : ℕ → ℝ} (hZ_pos : ∀ n, 0 < Z n)
    (hZ_def : ∀ n, Z n = ∑ l ∈ (td.local_finite (R n)).toFinset, layerWeight D l)
    (hFolner : ∀ w : ℝ, 0 < w →
      Tendsto (fun n =>
        (∑ l ∈ (td.local_finite (R n + w)).toFinset.filter
          (fun l => R n - w ≤ ‖D.transverse l‖), layerWeight D l) / Z n)
        atTop (𝓝 0))
    {η : Measure E2} [IsFiniteMeasureOnCompacts η]
    (hη_vague : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n =>
        (4 * Z n)⁻¹ * ∫ ξ : E2, φ ξ *
          ∑ i ∈ L n, ‖∑ l ∈ (td.local_finite (R n)).toFinset,
            (layerWeight D l : ℂ) * indMark D (vec i) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, φ ξ ∂η))) :
    η (Metric.ball (0 : E2) (Real.sqrt (max 0 (1 - r ^ 2)))) = 0 := by
  set h_r : ℝ := Real.sqrt (max 0 (1 - r ^ 2))
  have hle0 : η (Metric.ball (0 : E2) h_r) ≤ ENNReal.ofReal 0 := by
    refine radon_open_bound (η := η) Metric.isOpen_ball (B := 0) fun φ hφ_cont hφ_supp hφ_ball hφ_bd => ?_
    obtain ⟨χ, hχ_smooth, hχ_supp, hχ_ball, hχ_bd, hχ_one⟩ :=
      exists_smooth_bump_of_compact_subset_open hφ_supp.isCompact Metric.isOpen_ball hφ_ball
    have hle_χ : ∫ ξ : E2, φ ξ ∂η ≤ ∫ ξ : E2, χ ξ ∂η := by
      refine integral_mono (hφ_cont.integrable_of_hasCompactSupport hφ_supp)
        (hχ_smooth.continuous.integrable_of_hasCompactSupport hχ_supp) fun ξ => ?_
      by_cases hm : ξ ∈ tsupport φ
      · rw [hχ_one ξ hm]; exact (hφ_bd ξ).2
      · rw [image_eq_zero_of_notMem_tsupport hm]; exact (hχ_bd ξ).1
    refine le_trans hle_χ ?_
    let f : 𝓢(E2, ℂ) :=
      (hχ_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχ_smooth)
    have hFf_decay : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : E2, ‖(𝓕 f) y‖ ≤ K * (1 + ‖y‖) ^ (-5 : ℝ) := by
      obtain ⟨C0, hC0⟩ := (𝓕 f).decay' 0 0
      obtain ⟨C5, hC5⟩ := (𝓕 f).decay' 5 0
      refine ⟨32 * (max 0 C0 + max 0 C5), by positivity, fun y => ?_⟩
      have h0 : ‖(𝓕 f) y‖ ≤ max 0 C0 := by
        have := hC0 y; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_right _ _)
      have h5 : ‖y‖ ^ 5 * ‖(𝓕 f) y‖ ≤ max 0 C5 := by
        have := hC5 y; simp only [norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_right _ _)
      have hpos : (0 : ℝ) < (1 + ‖y‖) ^ 5 := by positivity
      have hpow_le : (1 + ‖y‖) ^ 5 ≤ 32 * (1 + ‖y‖ ^ 5) := by
        have hny : 0 ≤ ‖y‖ := norm_nonneg y
        by_cases h1 : ‖y‖ ≤ 1
        · calc (1 + ‖y‖) ^ 5 ≤ (1 + 1 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
            _ = 32 := by norm_num
            _ ≤ 32 * (1 + ‖y‖ ^ 5) := by nlinarith [pow_nonneg hny 5]
        · push Not at h1
          calc (1 + ‖y‖) ^ 5 ≤ (‖y‖ + ‖y‖) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
            _ = 32 * ‖y‖ ^ 5 := by ring
            _ ≤ 32 * (1 + ‖y‖ ^ 5) := by linarith
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith [norm_nonneg y]),
        Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
      calc ‖(𝓕 f) y‖ * (1 + ‖y‖) ^ 5
          ≤ ‖(𝓕 f) y‖ * (32 * (1 + ‖y‖ ^ 5)) := mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
        _ = 32 * (‖(𝓕 f) y‖ + ‖y‖ ^ 5 * ‖(𝓕 f) y‖) := by ring
        _ ≤ 32 * (max 0 C0 + max 0 C5) := by linarith
    obtain ⟨K, hK_nn, hK⟩ := hFf_decay
    obtain ⟨C, hC_nn, hC⟩ := transverse_rpow_summable_bound td
    obtain ⟨W, hW⟩ := td.weight_bounds
    have hle_w : ∀ w : ℝ, 0 < w → ∫ ξ : E2, χ ξ ∂η ≤ K * C / (1 + w) := fun w hw => by
      have hstep : ∀ n : ℕ,
          (4 * Z n)⁻¹ * ∫ ξ : E2, χ ξ *
            ∑ i ∈ L n, ‖∑ l ∈ (td.local_finite (R n)).toFinset,
              (layerWeight D l : ℂ) * indMark D (vec i) l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 ≤
          K * C * ((∑ l ∈ (td.local_finite (R n + w)).toFinset.filter
            (fun l => R n - w ≤ ‖D.transverse l‖), layerWeight D l) / Z n) +
          K * C / (1 + w) := fun n => by
        set Bn := (td.local_finite (R n)).toFinset
        set Bdn := (td.local_finite (R n + w)).toFinset.filter (fun l => R n - w ≤ ‖D.transverse l‖)
        have hint_i : ∀ i ∈ L n, Integrable (fun ξ : E2 => χ ξ *
            ‖∑ l ∈ Bn, (layerWeight D l : ℂ) * indMark D (vec i) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) volume := fun i _ =>
          (hχ_smooth.continuous.mul ((continuous_sum_finset Bn fun l _ =>
            continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport
            hχ_supp.mul_right
        have hswap : (∫ ξ : E2, χ ξ * ∑ i ∈ L n, ‖∑ l ∈ Bn, (layerWeight D l : ℂ) * indMark D (vec i) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
            ∑ i ∈ L n, ∫ ξ : E2, χ ξ * ‖∑ l ∈ Bn, (layerWeight D l : ℂ) * indMark D (vec i) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
          simp_rw [Finset.mul_sum]; exact integral_sum_finset (L n) hint_i
        rw [hswap]
        have hsum_tail :
            (∑ i ∈ L n, ∫ ξ : E2, χ ξ * ‖∑ l ∈ Bn, (layerWeight D l : ℂ) * indMark D (vec i) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) ≤
            K * C * (4 * ∑ l ∈ Bdn, layerWeight D l) + (K * C / (1 + w)) * (4 * Z n) := by
          have h1 : (∑ i ∈ L n, ∫ ξ : E2, χ ξ * ‖∑ l ∈ Bn, (layerWeight D l : ℂ) * indMark D (vec i) l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) ≤
              ∑ i ∈ L n, (K * C * (∑ l ∈ (td.local_finite (R n + w)).toFinset.filter
                  (fun l => vec i ∈ DualLattice2 (D.basis l) ∧ R n - w ≤ ‖D.transverse l‖), layerWeight D l) +
                (K * C / (1 + w)) * (∑ l ∈ Bn.filter (fun l => vec i ∈ DualLattice2 (D.basis l)), layerWeight D l)) :=
            Finset.sum_le_sum fun i hi =>
              single_label_gap_tail_bound td (hvec_ne n i hi) hw hχ_supp hχ_smooth
                (by rw [hvec_norm n i hi]; exact hχ_ball) hχ_bd hK_nn hC_nn hK hC
          refine le_trans h1 ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have hcount_gen : ∀ F : Finset D.Layer,
              (∑ i ∈ L n, ∑ l ∈ F.filter (fun l => vec i ∈ DualLattice2 (D.basis l)), layerWeight D l) ≤
              4 * ∑ l ∈ F, layerWeight D l := fun F => by
            have hrew : (∑ i ∈ L n, ∑ l ∈ F.filter (fun l => vec i ∈ DualLattice2 (D.basis l)), layerWeight D l) =
                ∑ l ∈ F, layerWeight D l * (((L n).filter (fun i => vec i ∈ DualLattice2 (D.basis l))).card : ℝ) := by
              simp_rw [Finset.sum_filter]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            rw [hrew, Finset.mul_sum]
            refine Finset.sum_le_sum fun l _ => ?_
            have hcard : (((L n).filter (fun i => vec i ∈ DualLattice2 (D.basis l))).card : ℝ) ≤ 4 := by
              exact_mod_cast hmult_all n l
            have hw_nn : 0 ≤ layerWeight D l := by linarith [(hW l).1]
            nlinarith
          have hbd_eq : ∀ i ∈ L n,
              (td.local_finite (R n + w)).toFinset.filter
                (fun l => vec i ∈ DualLattice2 (D.basis l) ∧ R n - w ≤ ‖D.transverse l‖) =
              Bdn.filter (fun l => vec i ∈ DualLattice2 (D.basis l)) := fun i _ => by
            ext l; simp [Bdn]; tauto
          have hterm1 : (∑ i ∈ L n, ∑ l ∈ (td.local_finite (R n + w)).toFinset.filter
                (fun l => vec i ∈ DualLattice2 (D.basis l) ∧ R n - w ≤ ‖D.transverse l‖), layerWeight D l) ≤
              4 * ∑ l ∈ Bdn, layerWeight D l := by
            rw [Finset.sum_congr rfl fun i hi => by rw [hbd_eq i hi]]
            exact hcount_gen Bdn
          have hterm2 : (∑ i ∈ L n, ∑ l ∈ Bn.filter (fun l => vec i ∈ DualLattice2 (D.basis l)), layerWeight D l) ≤
              4 * Z n := by
            rw [hZ_def n]; exact hcount_gen Bn
          exact add_le_add (mul_le_mul_of_nonneg_left hterm1 (mul_nonneg hK_nn hC_nn))
            (mul_le_mul_of_nonneg_left hterm2 (div_nonneg (mul_nonneg hK_nn hC_nn) (by linarith)))
        have h4Zn_pos : 0 < 4 * Z n := by linarith [hZ_pos n]
        have hZn_ne : Z n ≠ 0 := (hZ_pos n).ne'
        refine le_trans (mul_le_mul_of_nonneg_left hsum_tail (inv_nonneg.mpr h4Zn_pos.le)) (le_of_eq ?_)
        field_simp [hZn_ne]
      have hlim_rhs : Tendsto (fun n =>
          K * C * ((∑ l ∈ (td.local_finite (R n + w)).toFinset.filter
            (fun l => R n - w ≤ ‖D.transverse l‖), layerWeight D l) / Z n) +
          K * C / (1 + w)) atTop (𝓝 (K * C / (1 + w))) := by
        simpa using ((hFolner w hw).const_mul (K * C)).add_const (K * C / (1 + w))
      exact le_of_tendsto_of_tendsto (hη_vague χ hχ_smooth.continuous hχ_supp) hlim_rhs
        (Filter.Eventually.of_forall hstep)
    by_contra hpos
    push Not at hpos
    have hw_pos : 0 < K * C / (∫ ξ : E2, χ ξ ∂η) + 1 := by positivity
    have h1 := hle_w (K * C / (∫ ξ : E2, χ ξ ∂η) + 1) hw_pos
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + (K * C / (∫ ξ : E2, χ ξ ∂η) + 1))] at h1
    have hmul : (∫ ξ : E2, χ ξ ∂η) * (1 + (K * C / (∫ ξ : E2, χ ξ ∂η) + 1)) =
        K * C + 2 * (∫ ξ : E2, χ ξ ∂η) := by field_simp [hpos.ne']; ring
    linarith
  rw [ENNReal.ofReal_zero] at hle0
  exact le_antisymm hle0 bot_le

/-! ## Section 3: Operator trace inequalities (1), (2), (3) and three-term joint Bessel -/

/-- Matrix Cauchy-Schwarz for Hermitian matrices: `(Re tr(A B))² ≤ Re tr(A²) * Re tr(B²)`. -/
private lemma matrix_cauchy_schwarz_trace {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace.re) ^ 2 ≤ (A * A).trace.re * (B * B).trace.re := by
  have hsq_eq : ∀ {M : Matrix n n ℂ}, M.IsHermitian →
      (M * M).trace.re = ∑ i : n, ∑ j : n, ‖M i j‖ ^ 2 := fun {M} hM => by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hji : M j i = starRingEnd ℂ (M i j) := by
      have := congrFun (congrFun hM.eq j) i
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
    rw [hji, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hsq_eq hA, hsq_eq hB]
  have habs : |(A * B).trace.re| ≤ ∑ p ∈ (Finset.univ : Finset n) ×ˢ (Finset.univ : Finset n), ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    calc |(A * B).trace.re|
        ≤ ‖(A * B).trace‖ := Complex.abs_re_le_norm _
      _ = ‖∑ i : n, ∑ j : n, A i j * B j i‖ := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      _ ≤ ∑ i : n, ‖∑ j : n, A i j * B j i‖ := norm_sum_le _ _
      _ ≤ ∑ i : n, ∑ j : n, ‖A i j * B j i‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ p ∈ (Finset.univ : Finset n) ×ˢ (Finset.univ : Finset n), ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hji : B j i = starRingEnd ℂ (B i j) := by
            have := congrFun (congrFun hB.eq j) i
            simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
          rw [norm_mul, hji, Complex.norm_conj]
  have hsq : ((A * B).trace.re) ^ 2 ≤
      (∑ p ∈ (Finset.univ : Finset n) ×ˢ (Finset.univ : Finset n), ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  refine le_trans hsq ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((Finset.univ : Finset n) ×ˢ (Finset.univ : Finset n))
    (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
  simpa only [Finset.sum_product] using hcs

/-- Open-set diameter-`≤ 1` Bessel bound in the aggregated vague limit: `η E ≤ 1`. -/
private lemma agg_open_bessel_of_vague {X : Config} {D : PlanarLayerDecomp X}
    (td : TransverseData D) {ι : Type*} (L : ℕ → Finset ι) (B : ℕ → Finset D.Layer)
    (m : ι → D.Layer → ℂ) (hmult : ∀ n, ∀ l ∈ B n, ∑ i ∈ L n, ‖m i l‖ ^ 2 ≤ 4)
    {Z : ℕ → ℝ} (hZ_pos : ∀ n, 0 < Z n) (hZ_def : ∀ n, Z n = ∑ l ∈ B n, layerWeight D l)
    {η : Measure E2} [IsFiniteMeasureOnCompacts η]
    (hη_vague : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n =>
        (4 * Z n)⁻¹ * ∫ ξ : E2, φ ξ *
          ∑ i ∈ L n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * m i l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, φ ξ ∂η)))
    {E : Set E2} (hE : IsOpen E) (hdiam : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ 1) :
    η E ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  refine radon_open_bound (η := η) hE (B := 1) fun φ hφ_cont hφ_supp hφ_E hφ_bd => ?_
  obtain ⟨χ, hχ_smooth, hχ_supp, hχ_E, hχ_bd, hχ_one⟩ :=
    exists_smooth_bump_of_compact_subset_open hφ_supp.isCompact hE hφ_E
  have hle_χ : ∫ ξ : E2, φ ξ ∂η ≤ ∫ ξ : E2, χ ξ ∂η := by
    refine integral_mono (hφ_cont.integrable_of_hasCompactSupport hφ_supp)
      (hχ_smooth.continuous.integrable_of_hasCompactSupport hχ_supp) fun ξ => ?_
    by_cases hm' : ξ ∈ tsupport φ
    · rw [hχ_one ξ hm']; exact (hφ_bd ξ).2
    · rw [image_eq_zero_of_notMem_tsupport hm']; exact (hχ_bd ξ).1
  refine le_trans hle_χ ?_
  refine le_of_tendsto (hη_vague χ hχ_smooth.continuous hχ_supp) (Filter.Eventually.of_forall fun n => ?_)
  exact aggregated_bessel_smooth_diam td (L n) (B n) m (hmult n) (hZ_pos n) (hZ_def n)
    hE hdiam hχ_supp hχ_smooth hχ_E hχ_bd

private lemma conj_diag_one_sub_posSemidef {F : Type*} [Fintype F] [DecidableEq F]
    (m : F → ℂ) (hm : ∀ i, ‖m i‖ = 1) {T : Matrix F F ℂ} (hT : (1 - T).PosSemidef) :
    (1 - Matrix.diagonal m * T * (Matrix.diagonal m)ᴴ).PosSemidef := by
  let W : Matrix F F ℂ := Matrix.diagonal m
  have hWW : W * Wᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hm i]; norm_num
    · rfl
  have heq : 1 - W * T * Wᴴ = W * (1 - T) * Wᴴ := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hWW]
  rw [heq]; exact hT.mul_mul_conjTranspose_same W

private lemma conj_diag_trace_re {F : Type*} [Fintype F] [DecidableEq F]
    (m : F → ℂ) (hm : ∀ i, ‖m i‖ = 1) (T : Matrix F F ℂ) :
    (Matrix.diagonal m * T * (Matrix.diagonal m)ᴴ).trace.re = T.trace.re := by
  let W : Matrix F F ℂ := Matrix.diagonal m
  have hWW : Wᴴ * W = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hm i]; norm_num
    · rfl
  rw [Matrix.trace_mul_cycle, hWW, Matrix.one_mul]

/-- Inequality (1): scalar lens lower bound `π/2 - u ≤ ∫ diskOverlap (1/2) (1/2) ‖ξ‖ ∂η`. -/
private lemma agg_ineq1_scalar_lens {X : Config} {D : PlanarLayerDecomp X}
    (td : TransverseData D) {u : ℝ} (hu : 0 < u) (hw_const : ∀ l : D.Layer, layerWeight D l = 1 / u)
    (A : ℕ → Finset E2) (B : ℕ → Finset D.Layer)
    (hmult4 : ∀ n, ∀ l ∈ B n, ((A n).filter (fun a => a ∈ DualLattice2 (D.basis l))).card = 4)
    {Z : ℕ → ℝ} (hZ_pos : ∀ n, 0 < Z n) (hZ_def : ∀ n, Z n = ∑ l ∈ B n, layerWeight D l)
    {η : Measure E2} [IsFiniteMeasureOnCompacts η]
    (hη_vague : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n =>
        (4 * Z n)⁻¹ * ∫ ξ : E2, φ ξ *
          ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, φ ξ ∂η))) :
    Real.pi / 2 - u ≤ ∫ ξ : E2, diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ∂η := by
  have hε : ∀ ε : ℝ, 0 < ε → Real.pi / 2 - 2 * ε - u ≤ ∫ ξ : E2, diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ∂η := by
    intro ε hε_pos
    obtain ⟨χ, hχ_supp, hχ_smooth, hχ_ball, hχ_bd, hχ_int⟩ :=
      exists_radial_bump_int_ge (s := 1 / 2) (ε := ε) (by norm_num) hε_pos
    let conv : E2 → ℝ := fun ξ => ∫ v : E2, χ v * χ (v - ξ)
    obtain ⟨hconv_cont, hconv_supp, _⟩ :=
      conv_props (by norm_num) (by norm_num) hχ_smooth.continuous hχ_supp hχ_ball
        hχ_smooth.continuous hχ_supp hχ_ball
    have hstep : ∀ n : ℕ,
        2 * (∫ v : E2, χ v) - u ≤
        (4 * Z n)⁻¹ * ∫ ξ : E2, conv ξ *
          ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := fun n => by
      have hint_a : ∀ a ∈ A n, Integrable (fun ξ : E2 => conv ξ *
          ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) volume := fun a _ =>
        (hconv_cont.mul ((continuous_sum_finset (B n) fun l _ =>
          continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport
          hconv_supp.mul_right
      have hswap : (∫ ξ : E2, conv ξ * ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
          ∑ a ∈ A n, ∫ ξ : E2, conv ξ * ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
        simp_rw [Finset.mul_sum]; exact integral_sum_finset (A n) hint_a
      rw [hswap]
      have hterm : ∀ a ∈ A n,
          (2 * (∫ v : E2, χ v) - u) * (∑ l ∈ (B n).filter (fun l => a ∈ DualLattice2 (D.basis l)), layerWeight D l) ≤
          ∫ ξ : E2, conv ξ * ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
        intro a _
        set Sa := (B n).filter (fun l => a ∈ DualLattice2 (D.basis l))
        let T := samplingGram D Sa χ
        let W : Matrix Sa Sa ℂ := Matrix.diagonal (fun i : Sa => layerMark D a i.1)
        have hT_sub := one_sub_samplingGram_posSemidef td Sa χ hχ_supp hχ_smooth hχ_ball hχ_bd
        have hW_sub := conj_diag_one_sub_posSemidef (fun i : Sa => layerMark D a i.1)
          (fun i => norm_layerMark D a i.1) hT_sub
        have htr := contraction_two_trace hT_sub hW_sub
        rw [Fintype.card_coe] at htr
        have htrT : T.trace.re = (∑ l ∈ Sa, layerWeight D l) * ∫ v : E2, χ v :=
          samplingGram_trace_re td Sa χ hχ_smooth.continuous hχ_supp
        have htrW : (W * T * Wᴴ).trace.re = (∑ l ∈ Sa, layerWeight D l) * ∫ v : E2, χ v := by
          rw [conj_diag_trace_re (fun i : Sa => layerMark D a i.1) (fun i => norm_layerMark D a i.1), htrT]
        have hcard : (Sa.card : ℝ) = u * ∑ l ∈ Sa, layerWeight D l := by
          have hsum_w : ∑ l ∈ Sa, layerWeight D l = (Sa.card : ℝ) * (1 / u) := by
            simp_rw [hw_const]; rw [Finset.sum_const, nsmul_eq_mul]
          rw [hsum_w]; field_simp [hu.ne']
        have htrTW : (T * (W * T * Wᴴ)).trace.re =
            ∫ ξ : E2, conv ξ * ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
          rw [samplingGram_mod_mul_trace_re td Sa χ χ hχ_smooth.continuous hχ_supp hχ_smooth.continuous hχ_supp]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only [conv]; congr 3
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun l _ => ?_
          dsimp [indMark]; split_ifs
          · congr 1; congr 1; push_cast; ring
          · simp
        rw [htrT, htrW, hcard, htrTW] at htr
        linarith
      have hsum_Sa : ∑ a ∈ A n, ∑ l ∈ (B n).filter (fun l => a ∈ DualLattice2 (D.basis l)), layerWeight D l = 4 * Z n := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm, hZ_def n, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hmult4 n l hl]
        push_cast; ring
      have htot := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum, hsum_Sa] at htot
      have h4Zn : 0 < 4 * Z n := by linarith [hZ_pos n]
      exact (le_inv_mul_iff₀ h4Zn).mpr (by linarith)
    have hlim := ge_of_tendsto (hη_vague conv hconv_cont hconv_supp) (Filter.Eventually.of_forall hstep)
    have hconv_le : ∫ ξ : E2, conv ξ ∂η ≤ ∫ ξ : E2, diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ∂η :=
      integral_mono (hconv_cont.integrable_of_hasCompactSupport hconv_supp) (integrable_diskOverlap η)
        (fun ξ => conv_le_diskOverlap (by norm_num) (by norm_num) hχ_smooth.continuous hχ_supp hχ_ball hχ_bd
          hχ_smooth.continuous hχ_supp hχ_ball hχ_bd ξ)
    have hpi : Real.pi / 4 - ε ≤ ∫ v : E2, χ v := by
      have : Real.pi * (1 / 2 : ℝ) ^ 2 = Real.pi / 4 := by ring
      linarith
    linarith
  by_contra hlt; push Not at hlt
  have h1 := hε (((Real.pi / 2 - u) - ∫ ξ : E2, diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ∂η) / 4) (by linarith)
  linarith

/-- Pointwise domination helper for `contraction_U_posSemidef` (split out for fast typechecking). -/
private lemma contraction_U_pt_dom {X : Config} {D : PlanarLayerDecomp X}
    (td : TransverseData D) (A : Finset E2) (vL wL : D.Layer → E2)
    (h4dist : ∀ l, vL l ≠ -vL l ∧ vL l ≠ wL l ∧ vL l ≠ -wL l ∧ -vL l ≠ wL l ∧ -vL l ≠ -wL l ∧ wL l ≠ -wL l)
    (hA_sub : ∀ l, ∀ a ∈ A, a ∈ DualLattice2 (D.basis l) → a = vL l ∨ a = -vL l ∨ a = wL l ∨ a = -wL l)
    (P_ac : Finset (E2 × E2)) {z : ℝ}
    (hP_sub : ∀ p ∈ P_ac, p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 - p.1 ≠ 0 ∧ ‖p.2 - p.1‖ ^ 2 = z ∧
      ∀ l : D.Layer, starRingEnd ℂ (indMark D p.1 l) * indMark D p.2 l = indMark D (p.2 - p.1) l)
    (hP_iff : ∀ l, ∀ p ∈ P_ac, (p.1 ∈ DualLattice2 (D.basis l) ∧ p.2 ∈ DualLattice2 (D.basis l)) ↔
      (p = (vL l, wL l) ∨ p = (wL l, vL l) ∨ p = (-vL l, -wL l) ∨ p = (-wL l, -vL l)))
    (hP_cover : ∀ l, ∀ a ∈ A, ∀ b ∈ A,
      (a = vL l ∧ b = wL l ∨ a = wL l ∧ b = vL l ∨ a = -vL l ∧ b = -wL l ∨ a = -wL l ∧ b = -vL l) →
      (a, b) ∈ P_ac)
    (val : E2 → D.Layer → ℂ) (l : D.Layer) :
    layerWeight D l * ‖((1 / 2 : ℂ)) * ∑ a ∈ A, starRingEnd ℂ (indMark D a l) * val a l‖ ^ 2 ≤
    (1 / 2 : ℝ) * (∑ a ∈ A, layerWeight D l * ‖val a l‖ ^ 2) +
    (1 / 2 : ℝ) * ∑ p ∈ P_ac,
      ((layerWeight D l : ℂ) * indMark D (p.2 - p.1) l * val p.1 l * starRingEnd ℂ (val p.2 l)).re := by
  obtain ⟨_, hW⟩ := td.weight_bounds
  let c : E2 → ℂ := fun a => if a ∈ A then starRingEnd ℂ (indMark D a l) * val a l else 0
  have ⟨h1, h2, h3, h4, h5, h6⟩ := h4dist l
  have hsum_4 : ∑ a ∈ A, starRingEnd ℂ (indMark D a l) * val a l =
      (c (vL l) + c (wL l)) + (c (-vL l) + c (-wL l)) := by
    let S4 : Finset E2 := {vL l, -vL l, wL l, -wL l}
    have hS4_sum : ∑ a ∈ S4, c a = (c (vL l) + c (wL l)) + (c (-vL l) + c (-wL l)) := by
      dsimp [S4]
      rw [Finset.sum_insert (by simp [h1, h2, h3]),
          Finset.sum_insert (by simp [h4, h5]),
          Finset.sum_insert (by simp [h6]), Finset.sum_singleton]
      ring
    rw [← hS4_sum]
    have h1' : ∑ a ∈ A, starRingEnd ℂ (indMark D a l) * val a l = ∑ a ∈ A, c a :=
      Finset.sum_congr rfl fun a ha => by simp [c, ha]
    rw [h1']
    refine (Finset.sum_subset_zero_on_sdiff (s₁ := A ∩ S4) (s₂ := A) Finset.inter_subset_left
      (fun a ha => by
        rw [Finset.mem_sdiff] at ha
        have haA := ha.1
        have haNot : a ∉ S4 := fun h => ha.2 (Finset.mem_inter.mpr ⟨haA, h⟩)
        have haNotDual : a ∉ DualLattice2 (D.basis l) := fun hdual => by
          rcases hA_sub l a haA hdual with rfl | rfl | rfl | rfl <;> exact haNot (by simp [S4])
        simp [c, haA, indMark, haNotDual]) (fun _ _ => rfl)).symm.trans ?_
    exact Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right
      (fun a ha => by
        rw [Finset.mem_sdiff] at ha
        have haNotA : a ∉ A := fun h => ha.2 (Finset.mem_inter.mpr ⟨h, ha.1⟩)
        simp [c, haNotA]) (fun _ _ => rfl)
  have hpar : ‖(1 / 2 : ℂ) * ((c (vL l) + c (wL l)) + (c (-vL l) + c (-wL l)))‖ ^ 2 ≤
      (1 / 2 : ℝ) * (‖c (vL l) + c (wL l)‖ ^ 2 + ‖c (-vL l) + c (-wL l)‖ ^ 2) := by
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [norm_mul, hhalf, mul_pow]
    have htri := norm_add_le (c (vL l) + c (wL l)) (c (-vL l) + c (-wL l))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖c (vL l) + c (wL l)‖ - ‖c (-vL l) + c (-wL l)‖)]
  have hexp_pair : ∀ u v : ℂ, ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + (u * starRingEnd ℂ v).re + (v * starRingEnd ℂ u).re := by
    intro u v
    have h1 : ((‖u + v‖ ^ 2 : ℝ) : ℂ) = (u + v) * starRingEnd ℂ (u + v) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 := congrArg Complex.re h1
    rw [Complex.ofReal_re, map_add] at h2
    have h3 : (u + v) * (starRingEnd ℂ u + starRingEnd ℂ v) =
        ((‖u‖ ^ 2 : ℝ) : ℂ) + ((‖v‖ ^ 2 : ℝ) : ℂ) + u * starRingEnd ℂ v + v * starRingEnd ℂ u := by
      have hu : u * starRingEnd ℂ u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hv : v * starRingEnd ℂ v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      linear_combination hu + hv
    rw [h3] at h2; simp only [Complex.add_re, Complex.ofReal_re] at h2; exact h2
  have hdiag_le : ‖c (vL l)‖ ^ 2 + ‖c (wL l)‖ ^ 2 + ‖c (-vL l)‖ ^ 2 + ‖c (-wL l)‖ ^ 2 ≤
      ∑ a ∈ A, ‖val a l‖ ^ 2 := by
    let S4 : Finset E2 := {vL l, -vL l, wL l, -wL l}
    have hS4_sum : ‖c (vL l)‖ ^ 2 + ‖c (wL l)‖ ^ 2 + ‖c (-vL l)‖ ^ 2 + ‖c (-wL l)‖ ^ 2 =
        ∑ a ∈ S4, ‖c a‖ ^ 2 := by
      dsimp [S4]
      rw [Finset.sum_insert (by simp [h1, h2, h3]),
          Finset.sum_insert (by simp [h4, h5]),
          Finset.sum_insert (by simp [h6]), Finset.sum_singleton]
      ring
    rw [hS4_sum]
    calc ∑ a ∈ S4, ‖c a‖ ^ 2
        = ∑ a ∈ A ∩ S4, ‖c a‖ ^ 2 := by
          symm; refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right
            (fun a ha => by
              rw [Finset.mem_sdiff] at ha
              have haNotA : a ∉ A := fun h => ha.2 (Finset.mem_inter.mpr ⟨h, ha.1⟩)
              simp [c, haNotA]) (fun _ _ => rfl)
      _ ≤ ∑ a ∈ A ∩ S4, ‖val a l‖ ^ 2 := Finset.sum_le_sum fun a ha => by
          dsimp [c]; rw [ite_eq_left (Finset.mem_inter.mp ha).1, norm_mul, Complex.norm_conj, mul_pow]
          have hle1 : ‖indMark D a l‖ ^ 2 ≤ 1 := by nlinarith [norm_indMark_le_one D a l, norm_nonneg (indMark D a l)]
          nlinarith [sq_nonneg ‖val a l‖]
      _ ≤ ∑ a ∈ A, ‖val a l‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ => sq_nonneg _
  have hcross_eq :
      (c (vL l) * starRingEnd ℂ (c (wL l))).re + (c (wL l) * starRingEnd ℂ (c (vL l))).re +
      (c (-vL l) * starRingEnd ℂ (c (-wL l))).re + (c (-wL l) * starRingEnd ℂ (c (-vL l))).re =
      ∑ p ∈ P_ac, (indMark D (p.2 - p.1) l * val p.1 l * starRingEnd ℂ (val p.2 l)).re := by
    let Q4 : Finset (E2 × E2) := {(vL l, wL l), (wL l, vL l), (-vL l, -wL l), (-wL l, -vL l)}
    have hQ4_sum :
        (c (vL l) * starRingEnd ℂ (c (wL l))).re + (c (wL l) * starRingEnd ℂ (c (vL l))).re +
        (c (-vL l) * starRingEnd ℂ (c (-wL l))).re + (c (-wL l) * starRingEnd ℂ (c (-vL l))).re =
        ∑ p ∈ Q4, (c p.1 * starRingEnd ℂ (c p.2)).re := by
      dsimp [Q4]
      rw [Finset.sum_insert (by simp [h1, h2, h3, h4, h5, h6, Ne.symm h2, Ne.symm h3, Ne.symm h4]),
          Finset.sum_insert (by simp [h1, h2, h3, h4, h5, h6, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6]),
          Finset.sum_insert (by simp [h1, h2, h3, h4, h5, h6, Ne.symm h6]),
          Finset.sum_singleton]
      ring
    rw [hQ4_sum]
    have hterm_eq : ∀ p ∈ P_ac,
        (c p.1 * starRingEnd ℂ (c p.2)).re =
        (indMark D (p.2 - p.1) l * val p.1 l * starRingEnd ℂ (val p.2 l)).re := by
      intro p hp
      have ⟨h1A, h2A, _, _, hprod⟩ := hP_sub p hp
      dsimp [c]; rw [ite_eq_left h1A, ite_eq_left h2A, map_mul, Complex.conj_conj]
      congr 1
      calc starRingEnd ℂ (indMark D p.1 l) * val p.1 l * (indMark D p.2 l * starRingEnd ℂ (val p.2 l))
          = (starRingEnd ℂ (indMark D p.1 l) * indMark D p.2 l) * val p.1 l * starRingEnd ℂ (val p.2 l) := by ring
        _ = indMark D (p.2 - p.1) l * val p.1 l * starRingEnd ℂ (val p.2 l) := by rw [hprod l]
    have h1' : ∑ p ∈ Q4, (c p.1 * starRingEnd ℂ (c p.2)).re =
        ∑ p ∈ P_ac ∩ Q4, (c p.1 * starRingEnd ℂ (c p.2)).re := by
      symm; refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right (fun p hp => ?_) (fun _ _ => rfl)
      rw [Finset.mem_sdiff] at hp
      have hpQ4 := hp.1
      have hpNotP : p ∉ P_ac := fun h => hp.2 (Finset.mem_inter.mpr ⟨h, hpQ4⟩)
      have hnotBoth : ¬ (p.1 ∈ A ∧ p.2 ∈ A) := fun ⟨h1A, h2A⟩ => by
        apply hpNotP
        have hp_cases : p.1 = vL l ∧ p.2 = wL l ∨ p.1 = wL l ∧ p.2 = vL l ∨
            p.1 = -vL l ∧ p.2 = -wL l ∨ p.1 = -wL l ∧ p.2 = -vL l := by
          simp only [Q4, Finset.mem_insert, Finset.mem_singleton] at hpQ4
          rcases hpQ4 with rfl | rfl | rfl | rfl <;> simp
        exact hP_cover l p.1 h1A p.2 h2A hp_cases
      by_cases h1A : p.1 ∈ A
      · have h2n : p.2 ∉ A := fun h => hnotBoth ⟨h1A, h⟩
        simp [c, h2n]
      · simp [c, h1A]
    rw [h1', Finset.sum_congr rfl fun p hp => hterm_eq p (Finset.mem_inter.mp hp).1]
    refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_left (fun p hp => ?_) (fun _ _ => rfl)
    rw [Finset.mem_sdiff] at hp
    have hpP := hp.1
    have hpNotQ4 : p ∉ Q4 := fun h => hp.2 (Finset.mem_inter.mpr ⟨hpP, h⟩)
    have hnotMem : ¬ (p.1 ∈ DualLattice2 (D.basis l) ∧ p.2 ∈ DualLattice2 (D.basis l)) := fun hm => by
      have h4 := (hP_iff l p hpP).mp hm
      apply hpNotQ4; simp only [Q4, Finset.mem_insert, Finset.mem_singleton]; exact h4
    have hzero : indMark D (p.2 - p.1) l = 0 := by
      rw [← (hP_sub p hpP).2.2.2.2 l]
      by_cases h1d : p.1 ∈ DualLattice2 (D.basis l)
      · have h2d : p.2 ∉ DualLattice2 (D.basis l) := fun h => hnotMem ⟨h1d, h⟩
        simp [indMark, h2d]
      · simp [indMark, h1d]
    simp [hzero]
  have hw_nn : 0 ≤ layerWeight D l := by linarith [(hW l).1]
  rw [hsum_4]
  calc layerWeight D l * ‖(1 / 2 : ℂ) * ((c (vL l) + c (wL l)) + (c (-vL l) + c (-wL l)))‖ ^ 2
      ≤ layerWeight D l * ((1 / 2 : ℝ) * (‖c (vL l) + c (wL l)‖ ^ 2 + ‖c (-vL l) + c (-wL l)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hpar hw_nn
    _ = (1 / 2 : ℝ) * layerWeight D l *
          ((‖c (vL l)‖ ^ 2 + ‖c (wL l)‖ ^ 2 + ‖c (-vL l)‖ ^ 2 + ‖c (-wL l)‖ ^ 2) +
           ((c (vL l) * starRingEnd ℂ (c (wL l))).re + (c (wL l) * starRingEnd ℂ (c (vL l))).re +
            (c (-vL l) * starRingEnd ℂ (c (-wL l))).re + (c (-wL l) * starRingEnd ℂ (c (-vL l))).re)) := by
        rw [hexp_pair, hexp_pair]; ring
    _ ≤ (1 / 2 : ℝ) * layerWeight D l *
          ((∑ a ∈ A, ‖val a l‖ ^ 2) +
           ∑ p ∈ P_ac, (indMark D (p.2 - p.1) l * val p.1 l * starRingEnd ℂ (val p.2 l)).re) := by
        rw [hcross_eq]
        exact mul_le_mul_of_nonneg_left (add_le_add hdiag_le le_rfl) (by positivity)
    _ = (1 / 2 : ℝ) * (∑ a ∈ A, layerWeight D l * ‖val a l‖ ^ 2) +
        (1 / 2 : ℝ) * ∑ p ∈ P_ac,
          ((layerWeight D l : ℂ) * indMark D (p.2 - p.1) l * val p.1 l * starRingEnd ℂ (val p.2 l)).re := by
        rw [mul_add]; congr 1
        · rw [mul_assoc, Finset.mul_sum]
        · rw [mul_assoc, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun p _ => ?_
          symm
          have h1 : (layerWeight D l : ℂ) * indMark D (p.2 - p.1) l * val p.1 l * starRingEnd ℂ (val p.2 l) =
              (layerWeight D l : ℂ) * (indMark D (p.2 - p.1) l * val p.1 l * starRingEnd ℂ (val p.2 l)) := by ring
          rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

set_option maxHeartbeats 600000 in
/-- Contraction bound `(1 - U).PosSemidef` for `U = (1/2) ∑_{a ∈ A} W_a T_χ W_aᴴ`
when `0 < 2 * s ≤ e = √(max 0 (1 - z))` and `s < 1/2`. -/
private lemma contraction_U_posSemidef {X : Config} {D : PlanarLayerDecomp X}
    (td : TransverseData D) (B : Finset D.Layer) (A : Finset E2)
    (vL wL : D.Layer → E2) {z s : ℝ}
    (_hv_mem : ∀ l, vL l ∈ DualLattice2 (D.basis l))
    (_hw_mem : ∀ l, wL l ∈ DualLattice2 (D.basis l))
    (h4dist : ∀ l, vL l ≠ -vL l ∧ vL l ≠ wL l ∧ vL l ≠ -wL l ∧ -vL l ≠ wL l ∧ -vL l ≠ -wL l ∧ wL l ≠ -wL l)
    (hA_sub : ∀ l, ∀ a ∈ A, a ∈ DualLattice2 (D.basis l) → a = vL l ∨ a = -vL l ∨ a = wL l ∨ a = -wL l)
    (P_ac : Finset (E2 × E2))
    (hP_sub : ∀ p ∈ P_ac, p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 - p.1 ≠ 0 ∧ ‖p.2 - p.1‖ ^ 2 = z ∧
      ∀ l : D.Layer, starRingEnd ℂ (indMark D p.1 l) * indMark D p.2 l = indMark D (p.2 - p.1) l)
    (hP_iff : ∀ l, ∀ p ∈ P_ac, (p.1 ∈ DualLattice2 (D.basis l) ∧ p.2 ∈ DualLattice2 (D.basis l)) ↔
      (p = (vL l, wL l) ∨ p = (wL l, vL l) ∨ p = (-vL l, -wL l) ∨ p = (-wL l, -vL l)))
    (hP_cover : ∀ l, ∀ a ∈ A, ∀ b ∈ A,
      (a = vL l ∧ b = wL l ∨ a = wL l ∧ b = vL l ∨ a = -vL l ∧ b = -wL l ∨ a = -wL l ∧ b = -vL l) →
      (a, b) ∈ P_ac)
    (hs0 : 0 < s) (hs_half : s < 1 / 2) (h2se : 2 * s ≤ Real.sqrt (max 0 (1 - z)))
    {χ : E2 → ℝ} (hχ_supp : HasCompactSupport χ) (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_ball : tsupport χ ⊆ Metric.ball (0 : E2) s) (hχ_bd : ∀ ξ, 0 ≤ χ ξ ∧ χ ξ ≤ 1) :
    let U : Matrix B B ℂ :=
      (1 / 2 : ℂ) • ∑ a ∈ A,
        Matrix.diagonal (fun i : B => indMark D a i.1) * samplingGram D B χ *
        (Matrix.diagonal (fun i : B => indMark D a i.1))ᴴ
    (1 - U).PosSemidef := by
  intro U
  obtain ⟨W_max, hW⟩ := td.weight_bounds
  have hU_herm : U.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def]
    have hc : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
    rw [hc]; congr 1; rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (samplingGram_isHermitian D B χ).eq, Matrix.mul_assoc]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub hU_herm, fun x => ?_⟩
  let g : E2 → E2 → ℂ := fun a ξ =>
    ∑ i : B, ((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * starRingEnd ℂ (indMark D a i.1) * x i *
      Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hU_quad : star x ⬝ᵥ U.mulVec x =
      (((1 / 2 : ℝ) * ∑ a ∈ A, ∫ ξ : E2, χ ξ * ‖g a ξ‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [U]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hsum_mv : (∑ a ∈ A, Matrix.diagonal (fun i : B => indMark D a i.1) * samplingGram D B χ *
        (Matrix.diagonal (fun i : B => indMark D a i.1))ᴴ).mulVec x =
        ∑ a ∈ A, (Matrix.diagonal (fun i : B => indMark D a i.1) * samplingGram D B χ *
        (Matrix.diagonal (fun i : B => indMark D a i.1))ᴴ).mulVec x := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsum_mv, dotProduct_sum, Complex.ofReal_mul, Complex.ofReal_sum]
    have hhalf_c : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
    rw [hhalf_c]; congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    let Wa : Matrix B B ℂ := Matrix.diagonal (fun i : B => indMark D a i.1)
    have hq : star x ⬝ᵥ (Wa * samplingGram D B χ * Waᴴ).mulVec x =
        star (Waᴴ.mulVec x) ⬝ᵥ (samplingGram D B χ).mulVec (Waᴴ.mulVec x) := by
      calc star x ⬝ᵥ (Wa * samplingGram D B χ * Waᴴ).mulVec x
          = star x ⬝ᵥ Wa.mulVec ((samplingGram D B χ).mulVec (Waᴴ.mulVec x)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (star x ᵥ* Wa) ⬝ᵥ (samplingGram D B χ).mulVec (Waᴴ.mulVec x) := by rw [Matrix.dotProduct_mulVec]
        _ = star (Waᴴ.mulVec x) ⬝ᵥ (samplingGram D B χ).mulVec (Waᴴ.mulVec x) := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hq, samplingGram_quadForm D B χ hχ_smooth.continuous hχ_supp (Waᴴ.mulVec x)]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only [g]; congr 3; refine Finset.sum_congr rfl fun i _ => ?_
    have hWi : Waᴴ.mulVec x i = starRingEnd ℂ (indMark D a i.1) * x i := by
      dsimp [Wa]; rw [Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal]; rfl
    rw [hWi]; ring
  have hx1 : star x ⬝ᵥ x = ((∑ i : B, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hx1, hU_quad, ← Complex.ofReal_sub]
  refine Complex.le_def.mpr ⟨?_, by simp only [Complex.zero_im, Complex.ofReal_im]⟩
  simp only [Complex.zero_re, Complex.ofReal_re, sub_nonneg]
  set I : ℝ := (1 / 2 : ℝ) * ∑ a ∈ A, ∫ ξ : E2, χ ξ * ‖g a ξ‖ ^ 2
  have hI_nn : 0 ≤ I := mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
    integral_nonneg fun ξ => mul_nonneg (hχ_bd ξ).1 (sq_nonneg _))
  have hg_smooth : ∀ a : E2, ContDiff ℝ ∞ (g a) := fun a =>
    ContDiff.sum fun i _ => contDiff_const.mul (ContDiff.cexp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (innerSL ℝ (D.transverse i.1)).contDiff)).mul contDiff_const))
  let φ : E2 → 𝓢(E2, ℂ) := fun a =>
    (HasCompactSupport.mul_right (hχ_supp.comp_left Complex.ofReal_zero)).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp hχ_smooth).mul (Complex.conjCLE.contDiff.comp (hg_smooth a)))
  have hφ_apply : ∀ a ξ, φ a ξ = ((χ ξ : ℝ) : ℂ) * starRingEnd ℂ (g a ξ) := fun _ _ => rfl
  have hφ_supp : ∀ a, HasCompactSupport (φ a) := fun _ => HasCompactSupport.mul_right (hχ_supp.comp_left Complex.ofReal_zero)
  have hφ_ball : ∀ a, tsupport (φ a) ⊆ Metric.ball (0 : E2) s := fun a ξ hξ =>
    hχ_ball (tsupport_comp_subset Complex.ofReal_zero χ (tsupport_mul_subset_left hξ))
  have hI_eq : ((I : ℝ) : ℂ) = ∑ i : B, x i *
      ((1 / 2 : ℂ) * ((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) *
        ∑ a ∈ A, starRingEnd ℂ (indMark D a i.1) * (𝓕 (φ a)) (D.transverse i.1)) := by
    have ha_eq : ∀ a ∈ A, ((∫ ξ : E2, χ ξ * ‖g a ξ‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : B, ((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * starRingEnd ℂ (indMark D a i.1) * x i *
          (𝓕 (φ a)) (D.transverse i.1) := by
      intro a _
      have hterm : ∀ i : B,
          ((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * starRingEnd ℂ (indMark D a i.1) * x i *
            (𝓕 (φ a)) (D.transverse i.1) =
          ∫ ξ : E2, ((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * starRingEnd ℂ (indMark D a i.1) * x i *
            Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ a ξ := by
        intro i
        rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only; rw [smul_eq_mul, real_inner_comm]; ring
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← integral_sum_finset]
      · have hrew : (fun ξ : E2 => ∑ i : B, ((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) *
              starRingEnd ℂ (indMark D a i.1) * x i *
              Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ a ξ) =
            fun ξ : E2 => ((χ ξ * ‖g a ξ‖ ^ 2 : ℝ) : ℂ) := by
          funext ξ; rw [← Finset.sum_mul, hφ_apply]
          have h1 : g a ξ * (((χ ξ : ℝ) : ℂ) * starRingEnd ℂ (g a ξ)) =
              ((χ ξ : ℝ) : ℂ) * (g a ξ * starRingEnd ℂ (g a ξ)) := by ring
          change g a ξ * (((χ ξ : ℝ) : ℂ) * starRingEnd ℂ (g a ξ)) = _
          rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
        rw [hrew]
        have hint_r : Integrable (fun ξ : E2 => χ ξ * ‖g a ξ‖ ^ 2) volume :=
          (hχ_smooth.continuous.mul ((hg_smooth a).continuous.norm.pow 2)).integrable_of_hasCompactSupport hχ_supp.mul_right
        simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hint_r).symm
      · intro i _
        exact ((continuous_const.mul (Continuous.cexp (by fun_prop))).mul (φ a).continuous).integrable_of_hasCompactSupport
          (hφ_supp a).mul_left
    dsimp [I]
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_congr rfl ha_eq, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun a _ => by push_cast; ring
  have hcs : I ^ 2 ≤ (∑ i : B, ‖x i‖ ^ 2) *
      ∑ i : B, layerWeight D i.1 * ‖(1 / 2 : ℂ) * ∑ a ∈ A, starRingEnd ℂ (indMark D a i.1) * (𝓕 (φ a)) (D.transverse i.1)‖ ^ 2 := by
    have hnorm_I : I = ‖((I : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hI_nn]
    rw [hnorm_I, hI_eq]
    have htri : ‖∑ i : B, x i * ((1 / 2 : ℂ) * ((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) *
          ∑ a ∈ A, starRingEnd ℂ (indMark D a i.1) * (𝓕 (φ a)) (D.transverse i.1))‖ ≤
        ∑ i : B, ‖x i‖ * (Real.sqrt (layerWeight D i.1) *
          ‖(1 / 2 : ℂ) * ∑ a ∈ A, starRingEnd ℂ (indMark D a i.1) * (𝓕 (φ a)) (D.transverse i.1)‖) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
      have hfac : x i * ((1 / 2 : ℂ) * ((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) *
            ∑ a ∈ A, starRingEnd ℂ (indMark D a i.1) * (𝓕 (φ a)) (D.transverse i.1)) =
          x i * (((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) *
            ((1 / 2 : ℂ) * ∑ a ∈ A, starRingEnd ℂ (indMark D a i.1) * (𝓕 (φ a)) (D.transverse i.1))) := by ring
      rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hfin_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset B) (fun i : B => ‖x i‖)
      (fun i : B => Real.sqrt (layerWeight D i.1) *
        ‖(1 / 2 : ℂ) * ∑ a ∈ A, starRingEnd ℂ (indMark D a i.1) * (𝓕 (φ a)) (D.transverse i.1)‖)
    have hrhs_eq : (∑ i : B, (Real.sqrt (layerWeight D i.1) *
          ‖(1 / 2 : ℂ) * ∑ a ∈ A, starRingEnd ℂ (indMark D a i.1) * (𝓕 (φ a)) (D.transverse i.1)‖) ^ 2) =
        ∑ i : B, layerWeight D i.1 * ‖(1 / 2 : ℂ) * ∑ a ∈ A, starRingEnd ℂ (indMark D a i.1) * (𝓕 (φ a)) (D.transverse i.1)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (by linarith [(hW i.1).1])]
    rw [hrhs_eq] at hfin_cs
    exact hsq_tri.trans hfin_cs
  let val : E2 → D.Layer → ℂ := fun a l => (𝓕 (φ a)) (D.transverse l)
  let RHS : D.Layer → ℝ := fun l =>
    (1 / 2 : ℝ) * (∑ a ∈ A, layerWeight D l * ‖val a l‖ ^ 2) +
    (1 / 2 : ℝ) * ∑ p ∈ P_ac,
      ((layerWeight D l : ℂ) * indMark D (p.2 - p.1) l * val p.1 l * starRingEnd ℂ (val p.2 l)).re
  have hpt_dom : ∀ l : D.Layer,
      layerWeight D l * ‖(1 / 2 : ℂ) * ∑ a ∈ A, starRingEnd ℂ (indMark D a l) * val a l‖ ^ 2 ≤ RHS l :=
    fun l => contraction_U_pt_dom td A vL wL h4dist hA_sub P_ac hP_sub hP_iff hP_cover val l
  have hhas_diag : HasSum (fun l : D.Layer => ∑ a ∈ A, layerWeight D l * ‖val a l‖ ^ 2)
      (∑ a ∈ A, ∫ ξ : E2, ‖φ a ξ‖ ^ 2) :=
    hasSum_sum fun a _ =>
      half_disk_sampling_isometry td (φ a) (hφ_supp a) ((hφ_ball a).trans (Metric.ball_subset_ball hs_half.le))
  have hhas_cross : HasSum (fun l : D.Layer => ∑ p ∈ P_ac,
      ((layerWeight D l : ℂ) * indMark D (p.2 - p.1) l * val p.1 l * starRingEnd ℂ (val p.2 l)).re) 0 := by
    have hzero_sum : (0 : ℝ) = ∑ _p ∈ P_ac, (0 : ℝ) := by simp
    rw [hzero_sum]
    refine hasSum_sum fun p hp => ?_
    have ⟨_, _, hne, hnorm_sq, _⟩ := hP_sub p hp
    obtain ⟨h, hh_supp, hh_ball, hh_F, _⟩ := exists_complex_crosscorr_E2 (φ p.1) (φ p.2)
      (hφ_supp p.1) (hφ_supp p.2) (by linarith : 0 < 2 * s) (fun x hx y hy => by
        have hx' : ‖x‖ < s := by simpa [Metric.mem_ball, dist_zero_right] using hφ_ball p.1 hx
        have hy' : ‖y‖ < s := by simpa [Metric.mem_ball, dist_zero_right] using hφ_ball p.2 hy
        exact lt_of_le_of_lt (norm_sub_le x y) (by linarith))
    have hh_ball_e : tsupport h ⊆ Metric.ball (0 : E2) (Real.sqrt (max 0 (1 - ‖p.2 - p.1‖ ^ 2))) := by
      rw [hnorm_sq]; exact hh_ball.trans (Metric.ball_subset_ball h2se)
    have hgap := Complex.reCLM.hasSum (td.marked_gap (p.2 - p.1) hne h hh_supp hh_ball_e)
    rw [Complex.reCLM_apply, Complex.zero_re] at hgap
    refine hgap.congr_fun fun l => ?_
    rw [Complex.reCLM_apply, hh_F]; dsimp [val, indMark]; split_ifs <;> simp [mul_assoc]
  have hhas_RHS : HasSum RHS ((1 / 2 : ℝ) * ∑ a ∈ A, ∫ ξ : E2, ‖φ a ξ‖ ^ 2) := by
    have h1 := (hhas_diag.mul_left (1 / 2 : ℝ)).add (hhas_cross.mul_left (1 / 2 : ℝ))
    simpa [RHS] using h1
  have hsum_B_le : ∑ i : B, layerWeight D i.1 *
      ‖(1 / 2 : ℂ) * ∑ a ∈ A, starRingEnd ℂ (indMark D a i.1) * val a i.1‖ ^ 2 ≤ I := by
    rw [Finset.sum_coe_sort B (fun l => layerWeight D l * ‖(1 / 2 : ℂ) * ∑ a ∈ A, starRingEnd ℂ (indMark D a l) * val a l‖ ^ 2)]
    have hRHS_nn : ∀ l : D.Layer, 0 ≤ RHS l := fun l =>
      le_trans (mul_nonneg (by linarith [(hW l).1]) (sq_nonneg _)) (hpt_dom l)
    have h1 : ∑ l ∈ B, layerWeight D l *
        ‖(1 / 2 : ℂ) * ∑ a ∈ A, starRingEnd ℂ (indMark D a l) * val a l‖ ^ 2 ≤
        (1 / 2 : ℝ) * ∑ a ∈ A, ∫ ξ : E2, ‖φ a ξ‖ ^ 2 :=
      le_trans (Finset.sum_le_sum fun l _ => hpt_dom l) (sum_le_hasSum B (fun l _ => hRHS_nn l) hhas_RHS)
    refine le_trans h1 (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by norm_num))
    have hcs2 : HasCompactSupport (fun ξ : E2 => ‖φ a ξ‖ ^ 2) :=
      (hφ_supp a).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by norm_num)
    refine integral_mono (((φ a).continuous.norm.pow 2).integrable_of_hasCompactSupport hcs2)
      ((hχ_smooth.continuous.mul ((hg_smooth a).continuous.norm.pow 2)).integrable_of_hasCompactSupport hχ_supp.mul_right)
      fun ξ => ?_
    rw [hφ_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_bd ξ).1, Complex.norm_conj, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [(hχ_bd ξ).1, (hχ_bd ξ).2]) (sq_nonneg ‖g a ξ‖)
  have hI_sq : I ^ 2 ≤ (∑ i : B, ‖x i‖ ^ 2) * I :=
    le_trans hcs (mul_le_mul_of_nonneg_left hsum_B_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  by_cases hI0 : I = 0
  · rw [hI0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [sq] using hI_sq) (lt_of_le_of_ne hI_nn (Ne.symm hI0))

/-- Inequality (2): contraction bound `π/4 + 2πs² - 2 ∫ diskOverlap (1/2) s ‖ξ‖ ∂η ≤ u`
for `0 < s < 1/2` with `2 * s ≤ √(max 0 (1 - z))`. -/
private lemma agg_ineq2_contraction {X : Config} {D : PlanarLayerDecomp X}
    (td : TransverseData D) {u z s : ℝ} (hu : 0 < u) (hw_const : ∀ l : D.Layer, layerWeight D l = 1 / u)
    (B : ℕ → Finset D.Layer) (A : ℕ → Finset E2)
    (vL wL : D.Layer → E2)
    (hv_mem : ∀ l, vL l ∈ DualLattice2 (D.basis l))
    (hw_mem : ∀ l, wL l ∈ DualLattice2 (D.basis l))
    (h4dist : ∀ l, vL l ≠ -vL l ∧ vL l ≠ wL l ∧ vL l ≠ -wL l ∧ -vL l ≠ wL l ∧ -vL l ≠ -wL l ∧ wL l ≠ -wL l)
    (hA_sub : ∀ n l, ∀ a ∈ A n, a ∈ DualLattice2 (D.basis l) → a = vL l ∨ a = -vL l ∨ a = wL l ∨ a = -wL l)
    (hmult4 : ∀ n, ∀ l ∈ B n, ((A n).filter (fun a => a ∈ DualLattice2 (D.basis l))).card = 4)
    (P_ac : ℕ → Finset (E2 × E2))
    (hP_sub : ∀ n, ∀ p ∈ P_ac n, p.1 ∈ A n ∧ p.2 ∈ A n ∧ p.2 - p.1 ≠ 0 ∧ ‖p.2 - p.1‖ ^ 2 = z ∧
      ∀ l : D.Layer, starRingEnd ℂ (indMark D p.1 l) * indMark D p.2 l = indMark D (p.2 - p.1) l)
    (hP_iff : ∀ n l, ∀ p ∈ P_ac n, (p.1 ∈ DualLattice2 (D.basis l) ∧ p.2 ∈ DualLattice2 (D.basis l)) ↔
      (p = (vL l, wL l) ∨ p = (wL l, vL l) ∨ p = (-vL l, -wL l) ∨ p = (-wL l, -vL l)))
    (hP_cover : ∀ n l, ∀ a ∈ A n, ∀ b ∈ A n,
      (a = vL l ∧ b = wL l ∨ a = wL l ∧ b = vL l ∨ a = -vL l ∧ b = -wL l ∨ a = -wL l ∧ b = -vL l) →
      (a, b) ∈ P_ac n)
    {Z : ℕ → ℝ} (hZ_pos : ∀ n, 0 < Z n) (hZ_def : ∀ n, Z n = ∑ l ∈ B n, layerWeight D l)
    {η : Measure E2} [IsFiniteMeasureOnCompacts η]
    (hη_vague : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n =>
        (4 * Z n)⁻¹ * ∫ ξ : E2, φ ξ *
          ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, φ ξ ∂η)))
    (hs0 : 0 < s) (hs_half : s < 1 / 2) (h2se : 2 * s ≤ Real.sqrt (max 0 (1 - z))) :
    Real.pi / 4 + 2 * Real.pi * s ^ 2 - 2 * ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η ≤ u := by
  have hε : ∀ ε : ℝ, 0 < ε →
      Real.pi / 4 + 2 * Real.pi * s ^ 2 - 3 * ε - 2 * ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η ≤ u := by
    intro ε hε_pos
    obtain ⟨χ₁, hχ₁_supp, hχ₁_smooth, hχ₁_ball, hχ₁_bd, hχ₁_int⟩ :=
      exists_radial_bump_int_ge (s := 1 / 2) (ε := ε) (by norm_num) hε_pos
    obtain ⟨χ₂, hχ₂_supp, hχ₂_smooth, hχ₂_ball, hχ₂_bd, hχ₂_int⟩ :=
      exists_radial_bump_int_ge (s := s) (ε := ε) hs0 hε_pos
    let conv : E2 → ℝ := fun ξ => ∫ v : E2, χ₁ v * χ₂ (v - ξ)
    obtain ⟨hconv_cont, hconv_supp, _⟩ :=
      conv_props (by norm_num) hs0 hχ₁_smooth.continuous hχ₁_supp hχ₁_ball
        hχ₂_smooth.continuous hχ₂_supp hχ₂_ball
    have hstep : ∀ n : ℕ,
        (∫ v : E2, χ₁ v) + 2 * (∫ v : E2, χ₂ v) - u ≤
        2 * ((4 * Z n)⁻¹ * ∫ ξ : E2, conv ξ *
          ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) := fun n => by
      let T₁ := samplingGram D (B n) χ₁
      let T₂ := samplingGram D (B n) χ₂
      let U : Matrix (B n) (B n) ℂ :=
        (1 / 2 : ℂ) • ∑ a ∈ A n,
          Matrix.diagonal (fun i : B n => indMark D a i.1) * T₂ *
          (Matrix.diagonal (fun i : B n => indMark D a i.1))ᴴ
      have hT₁_sub := one_sub_samplingGram_posSemidef td (B n) χ₁ hχ₁_supp hχ₁_smooth hχ₁_ball hχ₁_bd
      have hU_sub := contraction_U_posSemidef td (B n) (A n) vL wL hv_mem hw_mem h4dist (hA_sub n)
        (P_ac n) (hP_sub n) (hP_iff n) (hP_cover n) hs0 hs_half h2se hχ₂_supp hχ₂_smooth hχ₂_ball hχ₂_bd
      have htr := contraction_two_trace hT₁_sub hU_sub
      rw [Fintype.card_coe] at htr
      have htrT₁ : T₁.trace.re = Z n * ∫ v : E2, χ₁ v := by
        rw [samplingGram_trace_re td (B n) χ₁ hχ₁_smooth.continuous hχ₁_supp, ← hZ_def n]
      have htrU : U.trace.re = 2 * Z n * ∫ v : E2, χ₂ v := by
        dsimp [U]
        rw [Matrix.trace_smul, smul_eq_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.trace_sum, Complex.re_sum]
        have hterm : ∀ a ∈ A n,
            (Matrix.diagonal (fun i : B n => indMark D a i.1) * T₂ *
              (Matrix.diagonal (fun i : B n => indMark D a i.1))ᴴ).trace.re =
            (∑ l ∈ (B n).filter (fun l => a ∈ DualLattice2 (D.basis l)), layerWeight D l) * ∫ v : E2, χ₂ v := by
          intro a _
          rw [Matrix.trace, Complex.re_sum, Finset.sum_mul, Finset.sum_filter, ← Finset.sum_coe_sort (B n)]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hdiag : (Matrix.diagonal (fun k : B n => indMark D a k.1) * T₂ *
              (Matrix.diagonal (fun k : B n => indMark D a k.1))ᴴ) i i =
              indMark D a i.1 * T₂ i i * starRingEnd ℂ (indMark D a i.1) := by
            simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Complex.star_def]
          rw [Matrix.diag_apply, hdiag]
          simp only [T₂, samplingGram, sub_self, inner_zero_left, mul_zero, Complex.ofReal_zero,
            zero_mul, Complex.exp_zero, mul_one]
          have hI : (∫ v : E2, ((χ₂ v : ℝ) : ℂ)) = ((∫ v : E2, χ₂ v : ℝ) : ℂ) := by
            simpa [Complex.ofRealCLM_apply] using
              Complex.ofRealCLM.integral_comp_comm (hχ₂_smooth.continuous.integrable_of_hasCompactSupport hχ₂_supp)
          rw [hI]
          have hsq : Real.sqrt (layerWeight D i.1) * Real.sqrt (layerWeight D i.1) = layerWeight D i.1 := by
            obtain ⟨W, hW⟩ := td.weight_bounds; exact Real.mul_self_sqrt (by linarith [(hW i.1).1])
          rw [hsq]
          dsimp [indMark]; split_ifs with hm
          · have h1 : layerMark D a i.1 * ((layerWeight D i.1 : ℂ) * ((∫ v : E2, χ₂ v : ℝ) : ℂ)) *
                starRingEnd ℂ (layerMark D a i.1) =
                (layerMark D a i.1 * starRingEnd ℂ (layerMark D a i.1)) *
                ((layerWeight D i.1 * ∫ v : E2, χ₂ v : ℝ) : ℂ) := by push_cast; ring
            rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_layerMark]
            simp
          · simp
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
        have hsum4 : ∑ a ∈ A n, ∑ l ∈ (B n).filter (fun l => a ∈ DualLattice2 (D.basis l)), layerWeight D l = 4 * Z n := by
          simp_rw [Finset.sum_filter]; rw [Finset.sum_comm, hZ_def n, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hmult4 n l hl]; push_cast; ring
        rw [hsum4]; ring
      have hcard : ((B n).card : ℝ) = u * Z n := by
        have hsum_w : Z n = ((B n).card : ℝ) * (1 / u) := by
          rw [hZ_def n]; simp_rw [hw_const]; rw [Finset.sum_const, nsmul_eq_mul]
        rw [hsum_w]; field_simp [hu.ne']
      have htrTU : (T₁ * U).trace.re =
          (1 / 2 : ℝ) * ∫ ξ : E2, conv ξ * ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
        dsimp [U]
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        congr 1
        have hint_a : ∀ a ∈ A n, Integrable (fun ξ : E2 => conv ξ *
            ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) volume := fun a _ =>
          (hconv_cont.mul ((continuous_sum_finset (B n) fun l _ =>
            continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport
            hconv_supp.mul_right
        rw [show (∫ ξ : E2, conv ξ * ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
            ∑ a ∈ A n, ∫ ξ : E2, conv ξ * ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 by
          simp_rw [Finset.mul_sum]; exact integral_sum_finset (A n) hint_a]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [samplingGram_mod_mul_trace_re td (B n) χ₁ χ₂ hχ₁_smooth.continuous hχ₁_supp
          hχ₂_smooth.continuous hχ₂_supp (indMark D a)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only [conv]; congr 3; refine Finset.sum_congr rfl fun l _ => ?_
        congr 1; congr 1; push_cast; ring
      rw [htrT₁, htrU, hcard, htrTU] at htr
      have hZn_pos := hZ_pos n
      have hZn_ne : Z n ≠ 0 := hZn_pos.ne'
      set J : ℝ := ∫ ξ : E2, conv ξ * ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
      have hmul : ((∫ v : E2, χ₁ v) + 2 * (∫ v : E2, χ₂ v) - u) * Z n ≤ (2 * ((4 * Z n)⁻¹ * J)) * Z n := by
        have h1 : (2 * ((4 * Z n)⁻¹ * J)) * Z n = (1 / 2 : ℝ) * J := by field_simp [hZn_ne]; ring
        rw [h1]; linarith [htr]
      exact le_of_mul_le_mul_right hmul hZn_pos
    have hlim := ge_of_tendsto ((hη_vague conv hconv_cont hconv_supp).const_mul 2) (Filter.Eventually.of_forall hstep)
    have hconv_le : ∫ ξ : E2, conv ξ ∂η ≤ ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η :=
      integral_mono (hconv_cont.integrable_of_hasCompactSupport hconv_supp) (integrable_diskOverlap η)
        (fun ξ => conv_le_diskOverlap (by norm_num) hs0 hχ₁_smooth.continuous hχ₁_supp hχ₁_ball hχ₁_bd
          hχ₂_smooth.continuous hχ₂_supp hχ₂_ball hχ₂_bd ξ)
    have hpi1 : Real.pi / 4 - ε ≤ ∫ v : E2, χ₁ v := by
      have : Real.pi * (1 / 2 : ℝ) ^ 2 = Real.pi / 4 := by ring
      linarith
    linarith
  by_contra hlt; push Not at hlt
  have h1 := hε ((Real.pi / 4 + 2 * Real.pi * s ^ 2 - 2 * ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η - u) / 4) (by linarith)
  linarith

/-- Second-moment upper bound on `tr(U²)` for `U = (1/2) ∑_{a ∈ A} W_a T_χ W_aᴴ`. -/
private lemma second_moment_U_bound {X : Config} {D : PlanarLayerDecomp X}
    (td : TransverseData D) (B : Finset D.Layer) (A : Finset E2) (P : Finset (E2 × E2))
    (vL wL : D.Layer → E2)
    (hv_mem : ∀ l, vL l ∈ DualLattice2 (D.basis l))
    (hw_mem : ∀ l, wL l ∈ DualLattice2 (D.basis l))
    (h4dist : ∀ l, vL l ≠ -vL l ∧ vL l ≠ wL l ∧ vL l ≠ -wL l ∧ -vL l ≠ wL l ∧ -vL l ≠ -wL l ∧ wL l ≠ -wL l)
    (hA_iff : ∀ l ∈ B, ∀ a ∈ A, a ∈ DualLattice2 (D.basis l) ↔ (a = vL l ∨ a = -vL l ∨ a = wL l ∨ a = -wL l))
    (hA_has4 : ∀ l ∈ B, vL l ∈ A ∧ -vL l ∈ A ∧ wL l ∈ A ∧ -wL l ∈ A)
    (hP_iff : ∀ l ∈ B, ∀ p ∈ P, p.1 - p.2 ∈ DualLattice2 (D.basis l) ↔
      (p = (vL l, wL l) ∨ p = (wL l, vL l) ∨ p = (-vL l, -wL l) ∨ p = (-wL l, -vL l)))
    (hP_has4 : ∀ l ∈ B, (vL l, wL l) ∈ P ∧ (wL l, vL l) ∈ P ∧ (-vL l, -wL l) ∈ P ∧ (-wL l, -vL l) ∈ P)
    (hdiff_share : ∀ l₁ l₂ : D.Layer, DualLattice2 (D.basis l₁) ≠ DualLattice2 (D.basis l₂) →
      (vL l₁ ∉ DualLattice2 (D.basis l₂) ∨ wL l₁ ∉ DualLattice2 (D.basis l₂)) ∧
      ∀ p ∈ P, ¬ (p.1 - p.2 ∈ DualLattice2 (D.basis l₁) ∧ p.1 - p.2 ∈ DualLattice2 (D.basis l₂)))
    (hneg_dual : ∀ l (a : E2), -a ∈ DualLattice2 (D.basis l) ↔ a ∈ DualLattice2 (D.basis l))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2)
    {χ : E2 → ℝ} (hχ_supp : HasCompactSupport χ) (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_ball : tsupport χ ⊆ Metric.ball (0 : E2) s) (hχ_bd : ∀ ξ, 0 ≤ χ ξ ∧ χ ξ ≤ 1) :
    let T := samplingGram D B χ
    let U : Matrix B B ℂ :=
      (1 / 2 : ℂ) • ∑ a ∈ A,
        Matrix.diagonal (fun i : B => indMark D a i.1) * T *
        (Matrix.diagonal (fun i : B => indMark D a i.1))ᴴ
    (U * U).trace.re ≤
      2 * (∑ l ∈ B, layerWeight D l) * (∫ v : E2, χ v) +
      (1 / 2 : ℝ) * ∑ p ∈ P, ∫ ξ : E2, (∫ v : E2, χ v * χ (v - ξ)) *
        ‖∑ l ∈ B, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
  intro T U
  have hT_herm := samplingGram_isHermitian D B χ
  have hU_herm : U.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def]
    have hc : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
    rw [hc]; congr 1; rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hT_herm.eq, Matrix.mul_assoc]
  -- Entry formula: `U i j = M i.1 j.1 * T i j`
  let M : D.Layer → D.Layer → ℂ := fun l₁ l₂ =>
    (1 / 2 : ℂ) * ∑ a ∈ A, indMark D a l₁ * starRingEnd ℂ (indMark D a l₂)
  have hU_entry : ∀ i j : B, U i j = M i.1 j.1 * T i j := fun i j => by
    dsimp [U, M]
    rw [Matrix.sum_apply, Finset.mul_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Complex.star_def]
    ring
  -- Pointwise bound on `‖M l₁ l₂‖²` for all `l₁, l₂ ∈ B`!
  have hM_bound : ∀ l₁ ∈ B, ∀ l₂ ∈ B,
      ‖M l₁ l₂‖ ^ 2 ≤ 2 + (1 / 2 : ℝ) * ∑ p ∈ P,
        (indMark D (p.1 - p.2) l₁ * starRingEnd ℂ (indMark D (p.1 - p.2) l₂)).re := by
    intro l₁ hl₁ l₂ hl₂
    have ⟨h1, h2, h3, h4, h5, h6⟩ := h4dist l₁
    have ⟨hvA, hnvA, hwA, hnwA⟩ := hA_has4 l₁ hl₁
    let S4 : Finset E2 := {vL l₁, -vL l₁, wL l₁, -wL l₁}
    have hM_S4 : M l₁ l₂ = (1 / 2 : ℂ) *
        (indMark D (vL l₁) l₁ * starRingEnd ℂ (indMark D (vL l₁) l₂) +
         indMark D (-vL l₁) l₁ * starRingEnd ℂ (indMark D (-vL l₁) l₂) +
         indMark D (wL l₁) l₁ * starRingEnd ℂ (indMark D (wL l₁) l₂) +
         indMark D (-wL l₁) l₁ * starRingEnd ℂ (indMark D (-wL l₁) l₂)) := by
      dsimp [M]; congr 1
      have hS4_sub : S4 ⊆ A := fun a ha => by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> assumption
      have hsum_eq : ∑ a ∈ A, indMark D a l₁ * starRingEnd ℂ (indMark D a l₂) =
          ∑ a ∈ S4, indMark D a l₁ * starRingEnd ℂ (indMark D a l₂) := by
        symm; refine Finset.sum_subset_zero_on_sdiff hS4_sub (fun a ha => ?_) (fun _ _ => rfl)
        rw [Finset.mem_sdiff] at ha
        have hnot : a ∉ DualLattice2 (D.basis l₁) := fun hm => by
          have h4' := (hA_iff l₁ hl₁ a ha.1).mp hm
          exact ha.2 (by simp only [S4, Finset.mem_insert, Finset.mem_singleton]; exact h4')
        simp [indMark, hnot]
      rw [hsum_eq]; dsimp [S4]
      rw [Finset.sum_insert (by simp [h1, h2, h3]),
          Finset.sum_insert (by simp [h4, h5]),
          Finset.sum_insert (by simp [h6]), Finset.sum_singleton]
      ring
    by_cases hsame : DualLattice2 (D.basis l₁) = DualLattice2 (D.basis l₂)
    · -- Same lattice type: `‖M l₁ l₂‖² = (z₁.re + z₂.re)² ≤ 2 + 2*(z₁ * star z₂).re`!
      let z₁ : ℂ := layerMark D (vL l₁) l₁ * starRingEnd ℂ (layerMark D (vL l₁) l₂)
      let z₂ : ℂ := layerMark D (wL l₁) l₁ * starRingEnd ℂ (layerMark D (wL l₁) l₂)
      have hz₁_norm : ‖z₁‖ = 1 := by dsimp [z₁]; rw [norm_mul, Complex.norm_conj, norm_layerMark, norm_layerMark, mul_one]
      have hz₂_norm : ‖z₂‖ = 1 := by dsimp [z₂]; rw [norm_mul, Complex.norm_conj, norm_layerMark, norm_layerMark, mul_one]
      have hv1 : vL l₁ ∈ DualLattice2 (D.basis l₁) := hv_mem l₁
      have hw1 : wL l₁ ∈ DualLattice2 (D.basis l₁) := hw_mem l₁
      have hnv1 : -vL l₁ ∈ DualLattice2 (D.basis l₁) := (hneg_dual l₁ (vL l₁)).mpr hv1
      have hnw1 : -wL l₁ ∈ DualLattice2 (D.basis l₁) := (hneg_dual l₁ (wL l₁)).mpr hw1
      have hM_val : M l₁ l₂ = ((z₁.re + z₂.re : ℝ) : ℂ) := by
        rw [hM_S4]
        have hneg_prod : ∀ a : E2,
            layerMark D (-a) l₁ * starRingEnd ℂ (layerMark D (-a) l₂) =
            starRingEnd ℂ (layerMark D a l₁ * starRingEnd ℂ (layerMark D a l₂)) := fun a => by
          rw [← layerMark_conj, ← layerMark_conj, map_mul, Complex.conj_conj]
        simp only [indMark, ← hsame, ite_eq_left hv1, ite_eq_left hw1, ite_eq_left hnv1, ite_eq_left hnw1]
        rw [hneg_prod (vL l₁), hneg_prod (wL l₁)]
        change (1 / 2 : ℂ) * (z₁ + starRingEnd ℂ z₁ + z₂ + starRingEnd ℂ z₂) = _
        rw [add_assoc (z₁ + starRingEnd ℂ z₁) z₂, Complex.add_conj, Complex.add_conj]; push_cast; ring
      have hM_sq : ‖M l₁ l₂‖ ^ 2 = (z₁.re + z₂.re) ^ 2 := by
        rw [hM_val, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      let Q4 : Finset (E2 × E2) := {(vL l₁, wL l₁), (wL l₁, vL l₁), (-vL l₁, -wL l₁), (-wL l₁, -vL l₁)}
      have hQ4_sub : Q4 ⊆ P := fun p hp => by
        have ⟨hp1, hp2, hp3, hp4⟩ := hP_has4 l₁ hl₁
        simp only [Q4, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> assumption
      have hP_sum : ∑ p ∈ P, (indMark D (p.1 - p.2) l₁ * starRingEnd ℂ (indMark D (p.1 - p.2) l₂)).re =
          4 * (z₁ * starRingEnd ℂ z₂).re := by
        have hsub : ∑ p ∈ P, (indMark D (p.1 - p.2) l₁ * starRingEnd ℂ (indMark D (p.1 - p.2) l₂)).re =
            ∑ p ∈ Q4, (indMark D (p.1 - p.2) l₁ * starRingEnd ℂ (indMark D (p.1 - p.2) l₂)).re := by
          symm; refine Finset.sum_subset_zero_on_sdiff hQ4_sub (fun p hp => ?_) (fun _ _ => rfl)
          rw [Finset.mem_sdiff] at hp
          have hnot : p.1 - p.2 ∉ DualLattice2 (D.basis l₁) := fun hm => by
            have h4' := (hP_iff l₁ hl₁ p hp.1).mp hm
            exact hp.2 (by simp only [Q4, Finset.mem_insert, Finset.mem_singleton]; exact h4')
          simp [indMark, hnot]
        rw [hsub]; dsimp [Q4]
        rw [Finset.sum_insert (by simp [h1, h2, h3, h4, h5, h6, Ne.symm h2, Ne.symm h3, Ne.symm h4]),
            Finset.sum_insert (by simp [h1, h2, h3, h4, h5, h6, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6]),
            Finset.sum_insert (by simp [h1, h2, h3, h4, h5, h6, Ne.symm h6]),
            Finset.sum_singleton]
        have ⟨hp1, hp2, hp3, hp4⟩ := hP_has4 l₁ hl₁
        have hd1 : vL l₁ - wL l₁ ∈ DualLattice2 (D.basis l₁) := (hP_iff l₁ hl₁ _ hp1).mpr (Or.inl rfl)
        have hd2 : wL l₁ - vL l₁ ∈ DualLattice2 (D.basis l₁) := (hP_iff l₁ hl₁ _ hp2).mpr (Or.inr (Or.inl rfl))
        have hd3 : -vL l₁ - -wL l₁ ∈ DualLattice2 (D.basis l₁) := (hP_iff l₁ hl₁ _ hp3).mpr (Or.inr (Or.inr (Or.inl rfl)))
        have hd4 : -wL l₁ - -vL l₁ ∈ DualLattice2 (D.basis l₁) := (hP_iff l₁ hl₁ _ hp4).mpr (Or.inr (Or.inr (Or.inr rfl)))
        simp only [indMark, ← hsame, ite_eq_left hd1, ite_eq_left hd2, ite_eq_left hd3, ite_eq_left hd4]
        have hvw : layerMark D (vL l₁ - wL l₁) l₁ * starRingEnd ℂ (layerMark D (vL l₁ - wL l₁) l₂) =
            z₁ * starRingEnd ℂ z₂ := by
          rw [← layerMark_mul_conj, ← layerMark_mul_conj]
          dsimp [z₁, z₂]; simp only [map_mul, Complex.conj_conj]; ring
        have hwv : layerMark D (wL l₁ - vL l₁) l₁ * starRingEnd ℂ (layerMark D (wL l₁ - vL l₁) l₂) =
            starRingEnd ℂ (z₁ * starRingEnd ℂ z₂) := by
          rw [← layerMark_mul_conj, ← layerMark_mul_conj]
          dsimp [z₁, z₂]; simp only [map_mul, Complex.conj_conj]; ring
        have hneg_vw : -vL l₁ - -wL l₁ = wL l₁ - vL l₁ := by abel
        have hneg_wv : -wL l₁ - -vL l₁ = vL l₁ - wL l₁ := by abel
        rw [hneg_vw, hneg_wv, hvw, hwv, Complex.conj_re]; ring
      rw [hM_sq, hP_sum]
      have hz₁_sq : z₁.re ^ 2 + z₁.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq z₁; rw [hz₁_norm, Complex.normSq_apply] at this; nlinarith
      have hz₂_sq : z₂.re ^ 2 + z₂.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq z₂; rw [hz₂_norm, Complex.normSq_apply] at this; nlinarith
      have hmul_re : (z₁ * starRingEnd ℂ z₂).re = z₁.re * z₂.re + z₁.im * z₂.im := by
        simp [Complex.mul_re]
      rw [hmul_re]
      nlinarith [hz₁_sq, hz₂_sq, sq_nonneg (z₁.im + z₂.im)]
    · -- Different lattice types: `‖M l₁ l₂‖² ≤ 1 ≤ 2` and the `P` sum is `0`!
      have ⟨hmiss, hP_disj⟩ := hdiff_share l₁ l₂ hsame
      have hP_zero : ∑ p ∈ P, (indMark D (p.1 - p.2) l₁ * starRingEnd ℂ (indMark D (p.1 - p.2) l₂)).re = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hnot := hP_disj p hp
        by_cases hm1 : p.1 - p.2 ∈ DualLattice2 (D.basis l₁)
        · have hm2 : p.1 - p.2 ∉ DualLattice2 (D.basis l₂) := fun h => hnot ⟨hm1, h⟩
          simp [indMark, hm2]
        · simp [indMark, hm1]
      rw [hP_zero, mul_zero, add_zero]
      have hM_le1 : ‖M l₁ l₂‖ ≤ 1 := by
        rw [hM_S4, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        have hterm_le1 : ∀ a : E2, ‖indMark D a l₁ * starRingEnd ℂ (indMark D a l₂)‖ ≤ 1 := fun a => by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_one₀ (norm_indMark_le_one D a l₁) (norm_nonneg _) (norm_indMark_le_one D a l₂)
        rcases hmiss with hv_not | hw_not
        · have hnv_not : -vL l₁ ∉ DualLattice2 (D.basis l₂) := fun h => hv_not ((hneg_dual l₂ (vL l₁)).mp h)
          have h01 : indMark D (vL l₁) l₂ = 0 := by simp [indMark, hv_not]
          have h02 : indMark D (-vL l₁) l₂ = 0 := by simp [indMark, hnv_not]
          simp only [h01, h02, map_zero, mul_zero, add_zero, zero_add]
          have htri := norm_add_le (indMark D (wL l₁) l₁ * starRingEnd ℂ (indMark D (wL l₁) l₂))
            (indMark D (-wL l₁) l₁ * starRingEnd ℂ (indMark D (-wL l₁) l₂))
          linarith [htri, hterm_le1 (wL l₁), hterm_le1 (-wL l₁)]
        · have hnw_not : -wL l₁ ∉ DualLattice2 (D.basis l₂) := fun h => hw_not ((hneg_dual l₂ (wL l₁)).mp h)
          have h01 : indMark D (wL l₁) l₂ = 0 := by simp [indMark, hw_not]
          have h02 : indMark D (-wL l₁) l₂ = 0 := by simp [indMark, hnw_not]
          simp only [h01, h02, map_zero, mul_zero, add_zero, zero_add]
          have htri := norm_add_le (indMark D (vL l₁) l₁ * starRingEnd ℂ (indMark D (vL l₁) l₂))
            (indMark D (-vL l₁) l₁ * starRingEnd ℂ (indMark D (-vL l₁) l₂))
          linarith [htri, hterm_le1 (vL l₁), hterm_le1 (-vL l₁)]
      nlinarith [hM_le1, norm_nonneg (M l₁ l₂)]
  -- Sum over `i, j : B`!
  have htrUU : (U * U).trace.re = ∑ i : B, ∑ j : B, ‖M i.1 j.1‖ ^ 2 * ‖T i j‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hji : U j i = starRingEnd ℂ (U i j) := by
      have := congrFun (congrFun hU_herm.eq j) i
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
    rw [hji, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, hU_entry, norm_mul, mul_pow]
  have htrTT : (T * T).trace.re = ∑ i : B, ∑ j : B, ‖T i j‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hji : T j i = starRingEnd ℂ (T i j) := by
      have := congrFun (congrFun hT_herm.eq j) i
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
    rw [hji, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hTT_le : (T * T).trace.re ≤ (∑ l ∈ B, layerWeight D l) * ∫ v : E2, χ v := by
    have hT_psd : T.PosSemidef := samplingGram_posSemidef D B χ hχ_smooth.continuous hχ_supp fun ξ => (hχ_bd ξ).1
    have h1T_psd : (1 - T).PosSemidef :=
      one_sub_samplingGram_posSemidef td B χ hχ_supp hχ_smooth (hχ_ball.trans (Metric.ball_subset_ball hs1)) hχ_bd
    have hnn := posSemidef_trace_mul_re_nonneg hT_psd h1T_psd
    rw [mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re] at hnn
    rw [← samplingGram_trace_re td B χ hχ_smooth.continuous hχ_supp]
    linarith
  have hP_trace : ∀ p ∈ P,
      ∑ i : B, ∑ j : B,
        (indMark D (p.1 - p.2) i.1 * starRingEnd ℂ (indMark D (p.1 - p.2) j.1)).re * ‖T i j‖ ^ 2 =
      ∫ ξ : E2, (∫ v : E2, χ v * χ (v - ξ)) *
        ‖∑ l ∈ B, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
    intro p _
    let Wp : Matrix B B ℂ := Matrix.diagonal (fun i : B => indMark D (p.1 - p.2) i.1)
    have hmod := samplingGram_mod_mul_trace_re td B χ χ hχ_smooth.continuous hχ_supp
      hχ_smooth.continuous hχ_supp (indMark D (p.1 - p.2))
    have hLHS_eq : (T * (Wp * T * Wpᴴ)).trace.re =
        ∑ i : B, ∑ j : B, (indMark D (p.1 - p.2) i.1 * starRingEnd ℂ (indMark D (p.1 - p.2) j.1)).re * ‖T i j‖ ^ 2 := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hWp : (Wp * T * Wpᴴ) j i = indMark D (p.1 - p.2) j.1 * T j i * starRingEnd ℂ (indMark D (p.1 - p.2) i.1) := by
        simp [Wp, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Complex.star_def]
      have hji : T j i = starRingEnd ℂ (T i j) := by
        have := congrFun (congrFun hT_herm.eq j) i
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
      rw [hWp, hji]
      have hfac : T i j * (indMark D (p.1 - p.2) j.1 * starRingEnd ℂ (T i j) * starRingEnd ℂ (indMark D (p.1 - p.2) i.1)) =
          starRingEnd ℂ (indMark D (p.1 - p.2) i.1 * starRingEnd ℂ (indMark D (p.1 - p.2) j.1)) *
            ((‖T i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [map_mul, Complex.conj_conj, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
      rw [hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.conj_re]
    rw [← hLHS_eq, hmod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => ?_
    congr 1; congr 1; push_cast; ring
  rw [htrUU]
  calc ∑ i : B, ∑ j : B, ‖M i.1 j.1‖ ^ 2 * ‖T i j‖ ^ 2
      ≤ ∑ i : B, ∑ j : B, (2 + (1 / 2 : ℝ) * ∑ p ∈ P,
          (indMark D (p.1 - p.2) i.1 * starRingEnd ℂ (indMark D (p.1 - p.2) j.1)).re) * ‖T i j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hM_bound i.1 i.2 j.1 j.2) (sq_nonneg _)
    _ = 2 * (T * T).trace.re + (1 / 2 : ℝ) * ∑ p ∈ P, ∑ i : B, ∑ j : B,
          (indMark D (p.1 - p.2) i.1 * starRingEnd ℂ (indMark D (p.1 - p.2) j.1)).re * ‖T i j‖ ^ 2 := by
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, htrTT, mul_assoc, ← Finset.mul_sum]
        congr 1; congr 1
        simp_rw [Finset.sum_mul]
        calc ∑ i : B, ∑ j : B, ∑ p ∈ P,
              (indMark D (p.1 - p.2) i.1 * starRingEnd ℂ (indMark D (p.1 - p.2) j.1)).re * ‖T i j‖ ^ 2
            = ∑ i : B, ∑ p ∈ P, ∑ j : B,
              (indMark D (p.1 - p.2) i.1 * starRingEnd ℂ (indMark D (p.1 - p.2) j.1)).re * ‖T i j‖ ^ 2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p ∈ P, ∑ i : B, ∑ j : B,
              (indMark D (p.1 - p.2) i.1 * starRingEnd ℂ (indMark D (p.1 - p.2) j.1)).re * ‖T i j‖ ^ 2 :=
              Finset.sum_comm
    _ ≤ 2 * (∑ l ∈ B, layerWeight D l) * (∫ v : E2, χ v) +
        (1 / 2 : ℝ) * ∑ p ∈ P, ∫ ξ : E2, (∫ v : E2, χ v * χ (v - ξ)) *
          ‖∑ l ∈ B, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
        rw [Finset.sum_congr rfl hP_trace]
        linarith [hTT_le]

/-- Inequality (3): second-moment bound `2 M_s² / (u - π/4) - M_s ≤ ∫ diskOverlap s s ‖ξ‖ ∂ζ`
for `0 < s ≤ h - 1/2`. -/
private lemma agg_ineq3_second_moment {X : Config} {D : PlanarLayerDecomp X}
    (td : TransverseData D) {u h s : ℝ} (hu : 0 < u) (hu_gt : Real.pi / 4 < u)
    (hw_const : ∀ l : D.Layer, layerWeight D l = 1 / u)
    (B : ℕ → Finset D.Layer) (A : ℕ → Finset E2) (P : ℕ → Finset (E2 × E2))
    (vL wL : D.Layer → E2)
    (hv_mem : ∀ l, vL l ∈ DualLattice2 (D.basis l))
    (hw_mem : ∀ l, wL l ∈ DualLattice2 (D.basis l))
    (h4dist : ∀ l, vL l ≠ -vL l ∧ vL l ≠ wL l ∧ vL l ≠ -wL l ∧ -vL l ≠ wL l ∧ -vL l ≠ -wL l ∧ wL l ≠ -wL l)
    (hA_iff : ∀ n, ∀ l ∈ B n, ∀ a ∈ A n, a ∈ DualLattice2 (D.basis l) ↔ (a = vL l ∨ a = -vL l ∨ a = wL l ∨ a = -wL l))
    (hA_has4 : ∀ n, ∀ l ∈ B n, vL l ∈ A n ∧ -vL l ∈ A n ∧ wL l ∈ A n ∧ -wL l ∈ A n)
    (hmult4 : ∀ n, ∀ l ∈ B n, ((A n).filter (fun a => a ∈ DualLattice2 (D.basis l))).card = 4)
    (hP_iff : ∀ n, ∀ l ∈ B n, ∀ p ∈ P n, p.1 - p.2 ∈ DualLattice2 (D.basis l) ↔
      (p = (vL l, wL l) ∨ p = (wL l, vL l) ∨ p = (-vL l, -wL l) ∨ p = (-wL l, -vL l)))
    (hP_has4 : ∀ n, ∀ l ∈ B n, (vL l, wL l) ∈ P n ∧ (wL l, vL l) ∈ P n ∧ (-vL l, -wL l) ∈ P n ∧ (-wL l, -vL l) ∈ P n)
    (hdiff_share : ∀ n, ∀ l₁ l₂ : D.Layer, DualLattice2 (D.basis l₁) ≠ DualLattice2 (D.basis l₂) →
      (vL l₁ ∉ DualLattice2 (D.basis l₂) ∨ wL l₁ ∉ DualLattice2 (D.basis l₂)) ∧
      ∀ p ∈ P n, ¬ (p.1 - p.2 ∈ DualLattice2 (D.basis l₁) ∧ p.1 - p.2 ∈ DualLattice2 (D.basis l₂)))
    (hneg_dual : ∀ l (a : E2), -a ∈ DualLattice2 (D.basis l) ↔ a ∈ DualLattice2 (D.basis l))
    {Z : ℕ → ℝ} (hZ_pos : ∀ n, 0 < Z n) (hZ_def : ∀ n, Z n = ∑ l ∈ B n, layerWeight D l)
    {η ζ : Measure E2} [IsFiniteMeasureOnCompacts η] [IsFiniteMeasureOnCompacts ζ]
    (hη_gap : η (Metric.ball (0 : E2) h) = 0)
    (hη_vague : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n =>
        (4 * Z n)⁻¹ * ∫ ξ : E2, φ ξ *
          ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, φ ξ ∂η)))
    (hζ_vague : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n =>
        (4 * Z n)⁻¹ * ∫ ξ : E2, φ ξ *
          ∑ p ∈ P n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, φ ξ ∂ζ)))
    (hh_lt1 : h < 1) (hs0 : 0 < s) (hs_le : s ≤ h - 1 / 2) :
    let Ms := Real.pi * s ^ 2
    2 * Ms ^ 2 / (u - Real.pi / 4) - Ms ≤ ∫ ξ : E2, diskOverlap s s ‖ξ‖ ∂ζ := by
  intro Ms
  have hs1 : s ≤ 1 / 2 := by linarith
  have hMs_pos : 0 < Ms := by dsimp [Ms]; positivity
  -- Show `(2 * (Ms - ε))² ≤ (2 * Ms + 2 * ∫ diskOverlap s s ∂ζ) * (u - (π/4 - ε))` for all `0 < ε < Ms`, then send `ε → 0`!
  have hε : ∀ ε : ℝ, 0 < ε → ε < Ms →
      (2 * (Ms - ε)) ^ 2 ≤ (2 * Ms + 2 * ∫ ξ : E2, diskOverlap s s ‖ξ‖ ∂ζ) * (u - (Real.pi / 4 - ε)) := by
    intro ε hε_pos hε_lt
    obtain ⟨χ₁, hχ₁_supp, hχ₁_smooth, hχ₁_ball, hχ₁_bd, hχ₁_int⟩ :=
      exists_radial_bump_int_ge (s := 1 / 2) (ε := ε) (by norm_num) hε_pos
    obtain ⟨χ₂, hχ₂_supp, hχ₂_smooth, hχ₂_ball, hχ₂_bd, hχ₂_int⟩ :=
      exists_radial_bump_int_ge (s := s) (ε := ε) hs0 hε_pos
    let conv12 : E2 → ℝ := fun ξ => ∫ v : E2, χ₁ v * χ₂ (v - ξ)
    let conv22 : E2 → ℝ := fun ξ => ∫ v : E2, χ₂ v * χ₂ (v - ξ)
    obtain ⟨hc12_cont, hc12_supp, hc12_ball⟩ :=
      conv_props (by norm_num) hs0 hχ₁_smooth.continuous hχ₁_supp hχ₁_ball
        hχ₂_smooth.continuous hχ₂_supp hχ₂_ball
    obtain ⟨hc22_cont, hc22_supp, _⟩ :=
      conv_props hs0 hs0 hχ₂_smooth.continuous hχ₂_supp hχ₂_ball
        hχ₂_smooth.continuous hχ₂_supp hχ₂_ball
    have hc12_zero_η : ∫ ξ : E2, conv12 ξ ∂η = 0 := by
      have hae : conv12 =ᵐ[η] fun _ => (0 : ℝ) := by
        have hnull : η (Metric.ball (0 : E2) (1 / 2 + s)) = 0 :=
          le_antisymm ((measure_mono (Metric.ball_subset_ball (by linarith))).trans (le_of_eq hη_gap)) bot_le
        rw [Filter.EventuallyEq, ae_iff]
        refine le_antisymm ((measure_mono fun ξ hξ => ?_).trans (le_of_eq hnull)) bot_le
        have hne : conv12 ξ ≠ 0 := hξ
        exact hc12_ball (subset_tsupport conv12 hne)
      rw [integral_congr_ae hae, integral_zero]
    have hstep : ∀ n : ℕ,
        (2 * (∫ v : E2, χ₂ v) - 2 * ((4 * Z n)⁻¹ * ∫ ξ : E2, conv12 ξ *
          ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)) ^ 2 ≤
        (2 * (∫ v : E2, χ₂ v) + 2 * ((4 * Z n)⁻¹ * ∫ ξ : E2, conv22 ξ *
          ∑ p ∈ P n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)) *
        (u - ∫ v : E2, χ₁ v) := fun n => by
      let T₁ := samplingGram D (B n) χ₁
      let T₂ := samplingGram D (B n) χ₂
      let U : Matrix (B n) (B n) ℂ :=
        (1 / 2 : ℂ) • ∑ a ∈ A n,
          Matrix.diagonal (fun i : B n => indMark D a i.1) * T₂ *
          (Matrix.diagonal (fun i : B n => indMark D a i.1))ᴴ
      have hU_herm : U.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def]
        have hc : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
        rw [hc]; congr 1; rw [Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (samplingGram_isHermitian D (B n) χ₂).eq, Matrix.mul_assoc]
      have h1T_herm : (1 - T₁).IsHermitian := Matrix.isHermitian_one.sub (samplingGram_isHermitian D (B n) χ₁)
      have hcs := matrix_cauchy_schwarz_trace hU_herm h1T_herm
      -- Bound `((1 - T₁) * (1 - T₁)).trace.re ≤ (1 - T₁).trace.re = Z n * (u - ∫ χ₁)`!
      have h1T_sq : ((1 - T₁) * (1 - T₁)).trace.re ≤ Z n * (u - ∫ v : E2, χ₁ v) := by
        have hT₁_psd := samplingGram_posSemidef D (B n) χ₁ hχ₁_smooth.continuous hχ₁_supp fun ξ => (hχ₁_bd ξ).1
        have h1T₁_psd := one_sub_samplingGram_posSemidef td (B n) χ₁ hχ₁_supp hχ₁_smooth hχ₁_ball hχ₁_bd
        have hnn := posSemidef_trace_mul_re_nonneg h1T₁_psd hT₁_psd
        have hdiff : ((1 - T₁) * T₁).trace.re = (1 - T₁).trace.re - ((1 - T₁) * (1 - T₁)).trace.re := by
          have : (1 - T₁) * T₁ = (1 - T₁) - (1 - T₁) * (1 - T₁) := by rw [mul_sub, mul_one, sub_sub_cancel]
          rw [this, Matrix.trace_sub, Complex.sub_re]
        have htr1T : (1 - T₁).trace.re = Z n * (u - ∫ v : E2, χ₁ v) := by
          rw [Matrix.trace_sub, Matrix.trace_one, Complex.sub_re, Complex.natCast_re, Fintype.card_coe,
            samplingGram_trace_re td (B n) χ₁ hχ₁_smooth.continuous hχ₁_supp, ← hZ_def n]
          have hcard : ((B n).card : ℝ) = u * Z n := by
            have hsum_w : Z n = ((B n).card : ℝ) * (1 / u) := by
              rw [hZ_def n]; simp_rw [hw_const]; rw [Finset.sum_const, nsmul_eq_mul]
            rw [hsum_w]; field_simp [hu.ne']
          rw [hcard]; ring
        linarith
      -- Compute `(U * (1 - T₁)).trace.re = Z n * (2 * ∫ χ₂ - 2 * ∫ conv12 * ρ₀)`!
      have htrU : U.trace.re = 2 * Z n * ∫ v : E2, χ₂ v := by
        dsimp [U]
        rw [Matrix.trace_smul, smul_eq_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Matrix.trace_sum, Complex.re_sum]
        have hterm : ∀ a ∈ A n,
            (Matrix.diagonal (fun i : B n => indMark D a i.1) * T₂ *
              (Matrix.diagonal (fun i : B n => indMark D a i.1))ᴴ).trace.re =
            (∑ l ∈ (B n).filter (fun l => a ∈ DualLattice2 (D.basis l)), layerWeight D l) * ∫ v : E2, χ₂ v := by
          intro a _
          rw [Matrix.trace, Complex.re_sum, Finset.sum_mul, Finset.sum_filter, ← Finset.sum_coe_sort (B n)]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hdiag : (Matrix.diagonal (fun k : B n => indMark D a k.1) * T₂ *
              (Matrix.diagonal (fun k : B n => indMark D a k.1))ᴴ) i i =
              indMark D a i.1 * T₂ i i * starRingEnd ℂ (indMark D a i.1) := by
            simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Complex.star_def]
          rw [Matrix.diag_apply, hdiag]
          simp only [T₂, samplingGram, sub_self, inner_zero_left, mul_zero, Complex.ofReal_zero,
            zero_mul, Complex.exp_zero, mul_one]
          have hI : (∫ v : E2, ((χ₂ v : ℝ) : ℂ)) = ((∫ v : E2, χ₂ v : ℝ) : ℂ) := by
            simpa [Complex.ofRealCLM_apply] using
              Complex.ofRealCLM.integral_comp_comm (hχ₂_smooth.continuous.integrable_of_hasCompactSupport hχ₂_supp)
          rw [hI]
          have hsq : Real.sqrt (layerWeight D i.1) * Real.sqrt (layerWeight D i.1) = layerWeight D i.1 := by
            obtain ⟨W, hW⟩ := td.weight_bounds; exact Real.mul_self_sqrt (by linarith [(hW i.1).1])
          rw [hsq]; dsimp [indMark]; split_ifs
          · have h1 : layerMark D a i.1 * ((layerWeight D i.1 : ℂ) * ((∫ v : E2, χ₂ v : ℝ) : ℂ)) *
                starRingEnd ℂ (layerMark D a i.1) =
                (layerMark D a i.1 * starRingEnd ℂ (layerMark D a i.1)) *
                ((layerWeight D i.1 * ∫ v : E2, χ₂ v : ℝ) : ℂ) := by push_cast; ring
            rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_layerMark]; simp
          · simp
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
        have hsum4 : ∑ a ∈ A n, ∑ l ∈ (B n).filter (fun l => a ∈ DualLattice2 (D.basis l)), layerWeight D l = 4 * Z n := by
          simp_rw [Finset.sum_filter]; rw [Finset.sum_comm, hZ_def n, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hmult4 n l hl]; push_cast; ring
        rw [hsum4]; ring
      have htrUT₁ : (U * T₁).trace.re =
          (1 / 2 : ℝ) * ∫ ξ : E2, conv12 ξ * ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
        rw [Matrix.trace_mul_comm]
        dsimp [U]
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        congr 1
        have hint_a : ∀ a ∈ A n, Integrable (fun ξ : E2 => conv12 ξ *
            ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) volume := fun a _ =>
          (hc12_cont.mul ((continuous_sum_finset (B n) fun l _ =>
            continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport
            hc12_supp.mul_right
        rw [show (∫ ξ : E2, conv12 ξ * ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
            ∑ a ∈ A n, ∫ ξ : E2, conv12 ξ * ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 by
          simp_rw [Finset.mul_sum]; exact integral_sum_finset (A n) hint_a]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [samplingGram_mod_mul_trace_re td (B n) χ₁ χ₂ hχ₁_smooth.continuous hχ₁_supp
          hχ₂_smooth.continuous hχ₂_supp (indMark D a)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only [conv12]; congr 3; refine Finset.sum_congr rfl fun l _ => ?_
        congr 1; congr 1; push_cast; ring
      have htrUU := second_moment_U_bound td (B n) (A n) (P n) vL wL hv_mem hw_mem h4dist
        (hA_iff n) (hA_has4 n) (hP_iff n) (hP_has4 n) (hdiff_share n) hneg_dual hs0 hs1
        hχ₂_supp hχ₂_smooth hχ₂_ball hχ₂_bd
      have hswap22 : (∑ p ∈ P n, ∫ ξ : E2, conv22 ξ *
            ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
          ∫ ξ : E2, conv22 ξ * ∑ p ∈ P n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
        simp_rw [Finset.mul_sum]
        symm; exact integral_sum_finset (P n) fun p _ =>
          (hc22_cont.mul ((continuous_sum_finset (B n) fun l _ =>
            continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport
            hc22_supp.mul_right
      rw [← hZ_def n] at htrUU
      have htrUU' : (U * U).trace.re ≤ Z n * (2 * (∫ v : E2, χ₂ v) + 2 * ((4 * Z n)⁻¹ *
          ∫ ξ : E2, conv22 ξ * ∑ p ∈ P n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)) := by
        have hZn_ne : Z n ≠ 0 := (hZ_pos n).ne'
        have hrhs : Z n * (2 * (∫ v : E2, χ₂ v) + 2 * ((4 * Z n)⁻¹ *
            ∫ ξ : E2, conv22 ξ * ∑ p ∈ P n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)) =
            2 * Z n * (∫ v : E2, χ₂ v) + (1 / 2 : ℝ) * ∑ p ∈ P n, ∫ ξ : E2, conv22 ξ *
              ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
          rw [hswap22]; field_simp [hZn_ne]; ring
        rw [hrhs]; exact htrUU
      have hUU_nn : 0 ≤ (U * U).trace.re := by
        have : (U * U).trace.re = ∑ i : B n, ∑ j : B n, ‖U i j‖ ^ 2 := by
          rw [Matrix.trace, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hji : U j i = starRingEnd ℂ (U i j) := by
            have := congrFun (congrFun hU_herm.eq j) i
            simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
          rw [hji, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [this]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1T_nn : 0 ≤ ((1 - T₁) * (1 - T₁)).trace.re := by
        have : ((1 - T₁) * (1 - T₁)).trace.re = ∑ i : B n, ∑ j : B n, ‖(1 - T₁) i j‖ ^ 2 := by
          rw [Matrix.trace, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hji : (1 - T₁) j i = starRingEnd ℂ ((1 - T₁) i j) := by
            have := congrFun (congrFun h1T_herm.eq j) i
            simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
          rw [hji, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [this]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hZn_pos := hZ_pos n
      have hZn_ne : Z n ≠ 0 := hZn_pos.ne'
      have hU1T_eq : (U * (1 - T₁)).trace.re = Z n * (2 * (∫ v : E2, χ₂ v) - 2 * ((4 * Z n)⁻¹ *
          ∫ ξ : E2, conv12 ξ * ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)) := by
        rw [mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re, htrU, htrUT₁]
        field_simp [hZn_ne]; ring
      have hcs' : (Z n) ^ 2 * (2 * (∫ v : E2, χ₂ v) - 2 * ((4 * Z n)⁻¹ *
            ∫ ξ : E2, conv12 ξ * ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)) ^ 2 ≤
          (Z n) ^ 2 * ((2 * (∫ v : E2, χ₂ v) + 2 * ((4 * Z n)⁻¹ *
            ∫ ξ : E2, conv22 ξ * ∑ p ∈ P n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)) *
          (u - ∫ v : E2, χ₁ v)) := by
        have h1 : (U * U).trace.re * ((1 - T₁) * (1 - T₁)).trace.re ≤
            (Z n * (2 * (∫ v : E2, χ₂ v) + 2 * ((4 * Z n)⁻¹ *
              ∫ ξ : E2, conv22 ξ * ∑ p ∈ P n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2))) *
            (Z n * (u - ∫ v : E2, χ₁ v)) :=
          mul_le_mul htrUU' h1T_sq h1T_nn (le_trans hUU_nn htrUU')
        rw [hU1T_eq, mul_pow] at hcs
        linarith
      exact le_of_mul_le_mul_left hcs' (sq_pos_of_pos hZn_pos)
    have hlim_L : Tendsto (fun n =>
        (2 * (∫ v : E2, χ₂ v) - 2 * ((4 * Z n)⁻¹ * ∫ ξ : E2, conv12 ξ *
          ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)) ^ 2)
        atTop (𝓝 ((2 * (∫ v : E2, χ₂ v)) ^ 2)) := by
      have h1 := ((hη_vague conv12 hc12_cont hc12_supp).const_mul 2).const_sub (2 * ∫ v : E2, χ₂ v)
      rw [hc12_zero_η, mul_zero, sub_zero] at h1
      exact h1.pow 2
    have hlim_R : Tendsto (fun n =>
        (2 * (∫ v : E2, χ₂ v) + 2 * ((4 * Z n)⁻¹ * ∫ ξ : E2, conv22 ξ *
          ∑ p ∈ P n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)) *
        (u - ∫ v : E2, χ₁ v))
        atTop (𝓝 ((2 * (∫ v : E2, χ₂ v) + 2 * ∫ ξ : E2, conv22 ξ ∂ζ) * (u - ∫ v : E2, χ₁ v))) :=
      (((hζ_vague conv22 hc22_cont hc22_supp).const_mul 2).const_add (2 * ∫ v : E2, χ₂ v)).mul_const _
    have hlim := le_of_tendsto_of_tendsto hlim_L hlim_R (Filter.Eventually.of_forall hstep)
    have hχ₂_le_Ms : ∫ v : E2, χ₂ v ≤ Ms := by
      have hvol : volume.real (Metric.ball (0 : E2) s) = Ms := by
        rw [Measure.real_def, EuclideanSpace.volume_ball, Fintype.card_fin]
        have hG2 : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by norm_num
        rw [hG2, div_one, Real.sq_sqrt Real.pi_pos.le, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal hs0.le, ENNReal.toReal_ofReal Real.pi_pos.le]; dsimp [Ms]; ring
      rw [← hvol, show volume.real (Metric.ball (0 : E2) s) =
          ∫ v : E2, (Metric.ball (0 : E2) s).indicator (fun _ => (1 : ℝ)) v by
        rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one]]
      refine integral_mono (hχ₂_smooth.continuous.integrable_of_hasCompactSupport hχ₂_supp)
        ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
          (integrableOn_const (hs := measure_ball_lt_top.ne))) fun v => ?_
      by_cases hv : v ∈ Metric.ball (0 : E2) s
      · rw [Set.indicator_of_mem hv]; exact (hχ₂_bd v).2
      · rw [Set.indicator_of_notMem hv, image_eq_zero_of_notMem_tsupport (fun hm => hv (hχ₂_ball hm))]
    have hconv22_le : ∫ ξ : E2, conv22 ξ ∂ζ ≤ ∫ ξ : E2, diskOverlap s s ‖ξ‖ ∂ζ :=
      integral_mono (hc22_cont.integrable_of_hasCompactSupport hc22_supp) (integrable_diskOverlap ζ)
        (fun ξ => conv_le_diskOverlap hs0 hs0 hχ₂_smooth.continuous hχ₂_supp hχ₂_ball hχ₂_bd
          hχ₂_smooth.continuous hχ₂_supp hχ₂_ball hχ₂_bd ξ)
    have hpi1 : Real.pi / 4 - ε ≤ ∫ v : E2, χ₁ v := by
      have : Real.pi * (1 / 2 : ℝ) ^ 2 = Real.pi / 4 := by ring
      linarith
    have hchi2_nn : 0 ≤ ∫ v : E2, χ₂ v := integral_nonneg fun v => (hχ₂_bd v).1
    have hconv22_nn : 0 ≤ ∫ ξ : E2, conv22 ξ ∂ζ := integral_nonneg fun ξ =>
      integral_nonneg fun v => mul_nonneg (hχ₂_bd v).1 (hχ₂_bd (v - ξ)).1
    have hu1_pos : 0 ≤ u - ∫ v : E2, χ₁ v := by
      have hχ₁_le : ∫ v : E2, χ₁ v ≤ Real.pi / 4 := by
        have hvol : volume.real (Metric.ball (0 : E2) (1 / 2)) = Real.pi / 4 := by
          rw [Measure.real_def, EuclideanSpace.volume_ball, Fintype.card_fin]
          have hG2 : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by norm_num
          rw [hG2, div_one, Real.sq_sqrt Real.pi_pos.le, ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), ENNReal.toReal_ofReal Real.pi_pos.le]; ring
        rw [← hvol, show volume.real (Metric.ball (0 : E2) (1 / 2)) =
            ∫ v : E2, (Metric.ball (0 : E2) (1 / 2)).indicator (fun _ => (1 : ℝ)) v by
          rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one]]
        refine integral_mono (hχ₁_smooth.continuous.integrable_of_hasCompactSupport hχ₁_supp)
          ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
            (integrableOn_const (hs := measure_ball_lt_top.ne))) fun v => ?_
        by_cases hv : v ∈ Metric.ball (0 : E2) (1 / 2)
        · rw [Set.indicator_of_mem hv]; exact (hχ₁_bd v).2
        · rw [Set.indicator_of_notMem hv, image_eq_zero_of_notMem_tsupport (fun hm => hv (hχ₁_ball hm))]
      linarith
    have hL_le : (2 * (Ms - ε)) ^ 2 ≤ (2 * (∫ v : E2, χ₂ v)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hdo_nn : 0 ≤ ∫ ξ : E2, diskOverlap s s ‖ξ‖ ∂ζ :=
      integral_nonneg (μ := ζ) fun ξ => diskOverlap_nonneg s s ‖ξ‖
    have hR_le : (2 * (∫ v : E2, χ₂ v) + 2 * ∫ ξ : E2, conv22 ξ ∂ζ) * (u - ∫ v : E2, χ₁ v) ≤
        (2 * Ms + 2 * ∫ ξ : E2, diskOverlap s s ‖ξ‖ ∂ζ) * (u - (Real.pi / 4 - ε)) :=
      mul_le_mul (by linarith) (by linarith) hu1_pos (by linarith [hMs_pos, hdo_nn])
    linarith
  -- Send `ε → 0`:
  have hmain : (2 * Ms) ^ 2 ≤ (2 * Ms + 2 * ∫ ξ : E2, diskOverlap s s ‖ξ‖ ∂ζ) * (u - Real.pi / 4) := by
    by_contra hlt; push Not at hlt
    have hdo_nn : 0 ≤ ∫ ξ : E2, diskOverlap s s ‖ξ‖ ∂ζ :=
      integral_nonneg (μ := ζ) fun ξ => diskOverlap_nonneg s s ‖ξ‖
    set D0 : ℝ := (2 * Ms) ^ 2 - (2 * Ms + 2 * ∫ ξ : E2, diskOverlap s s ‖ξ‖ ∂ζ) * (u - Real.pi / 4) with hD0_def
    have hD0 : 0 < D0 := by rw [hD0_def]; linarith
    set C0 : ℝ := 8 * Ms + (2 * Ms + 2 * ∫ ξ : E2, diskOverlap s s ‖ξ‖ ∂ζ) + 1 with hC0_def
    have hC0 : 0 < C0 := by rw [hC0_def]; linarith [hMs_pos, hdo_nn]
    set ε : ℝ := min (Ms / 2) (D0 / (2 * C0))
    have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hD0 (by positivity))
    have hε_lt : ε < Ms := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1 := hε ε hε_pos hε_lt
    have hε_le : ε * C0 ≤ D0 / 2 := by
      have : ε ≤ D0 / (2 * C0) := min_le_right _ _
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C0)).mp this
      linarith
    have h2 : (2 * Ms) ^ 2 - (2 * (Ms - ε)) ^ 2 ≤ 8 * Ms * ε := by nlinarith [hε_pos, hMs_pos]
    have h3 : (2 * Ms + 2 * ∫ ξ : E2, diskOverlap s s ‖ξ‖ ∂ζ) * (u - (Real.pi / 4 - ε)) -
        (2 * Ms + 2 * ∫ ξ : E2, diskOverlap s s ‖ξ‖ ∂ζ) * (u - Real.pi / 4) =
        (2 * Ms + 2 * ∫ ξ : E2, diskOverlap s s ‖ξ‖ ∂ζ) * ε := by ring
    nlinarith [h1, h2, h3, hε_le, hε_pos, hD0_def, hC0_def]
  have hdiff_pos : 0 < u - Real.pi / 4 := sub_pos.mpr hu_gt
  rw [sub_le_iff_le_add, div_le_iff₀ hdiff_pos]
  nlinarith [hmain]

set_option maxHeartbeats 600000 in
/-- Three-term joint Bessel bound on open diam-`≤ 1` sets `E, F` separated by `< h`:
for disjoint `S_{b₁} ∩ S_{b₂} = ∅` with `‖b₁‖ = ‖b₂‖ = √x` (`h = √(max 0 (1 - x))`):
`∫ χ₁ |g₀|² + ∫ χ₂ |g₁|² + ∫ χ₂ |g₂|² ≤ ∑_{l ∈ B} ‖v l‖²`. -/
private lemma joint_bessel_three_smooth_diam {X : Config} {D : PlanarLayerDecomp X}
    (td : TransverseData D) (B : Finset D.Layer) (v : D.Layer → ℂ)
    {b₁ b₂ : E2} {x : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hb₁_norm : ‖b₁‖ ^ 2 = x) (hb₂_norm : ‖b₂‖ ^ 2 = x)
    (hdisj : ∀ l : D.Layer, ¬ (b₁ ∈ DualLattice2 (D.basis l) ∧ b₂ ∈ DualLattice2 (D.basis l)))
    {E F : Set E2} (hE : IsOpen E) (hF : IsOpen F)
    (hdE : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ 1) (hdF : ∀ x ∈ F, ∀ y ∈ F, ‖x - y‖ ≤ 1)
    (hdist : ∀ ξ ∈ E, ∀ s ∈ F, ‖ξ - s‖ < Real.sqrt (max 0 (1 - x)))
    {χ₁ χ₂ : E2 → ℝ}
    (hχ₁_supp : HasCompactSupport χ₁) (hχ₁_smooth : ContDiff ℝ ∞ χ₁)
    (hχ₁_E : tsupport χ₁ ⊆ E) (hχ₁_bd : ∀ ξ, 0 ≤ χ₁ ξ ∧ χ₁ ξ ≤ 1)
    (hχ₂_supp : HasCompactSupport χ₂) (hχ₂_smooth : ContDiff ℝ ∞ χ₂)
    (hχ₂_F : tsupport χ₂ ⊆ F) (hχ₂_bd : ∀ ξ, 0 ≤ χ₂ ξ ∧ χ₂ ξ ≤ 1) :
    (∫ ξ : E2, χ₁ ξ * ‖∑ l ∈ B, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2) +
    (∫ s : E2, χ₂ s * ‖∑ l ∈ B, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (indMark D b₁ l) * v l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, s⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2) +
    (∫ s : E2, χ₂ s * ‖∑ l ∈ B, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (indMark D b₂ l) * v l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, s⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
      ∑ l ∈ B, ‖v l‖ ^ 2 := by
  obtain ⟨W_max, hW⟩ := td.weight_bounds
  by_cases hE_ne : E.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hE_ne
    have hχ₁_0 : ∀ ξ, χ₁ ξ = 0 := fun ξ => by
      by_contra hne; exact absurd (hχ₁_E (subset_tsupport χ₁ hne)) (by rw [hE_ne]; simp)
    simp_rw [hχ₁_0, zero_mul, integral_zero, zero_add]
    have h1 := half_disk_bessel_smooth_diam td B (fun l => starRingEnd ℂ (indMark D b₁ l) * v l) hF hdF
      χ₂ hχ₂_supp hχ₂_smooth hχ₂_F hχ₂_bd
    have h2 := half_disk_bessel_smooth_diam td B (fun l => starRingEnd ℂ (indMark D b₂ l) * v l) hF hdF
      χ₂ hχ₂_supp hχ₂_smooth hχ₂_F hχ₂_bd
    have hr1 : (∫ s : E2, χ₂ s * ‖∑ l ∈ B, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (indMark D b₁ l) * v l *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse l, s⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
        ∑ l ∈ B, ‖starRingEnd ℂ (indMark D b₁ l) * v l‖ ^ 2 := by
      refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun s => ?_))) h1
      dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => by ring
    have hr2 : (∫ s : E2, χ₂ s * ‖∑ l ∈ B, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (indMark D b₂ l) * v l *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse l, s⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
        ∑ l ∈ B, ‖starRingEnd ℂ (indMark D b₂ l) * v l‖ ^ 2 := by
      refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun s => ?_))) h2
      dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => by ring
    refine le_trans (add_le_add hr1 hr2) ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hm1 : b₁ ∈ DualLattice2 (D.basis l)
    · have hm2 : b₂ ∉ DualLattice2 (D.basis l) := fun h => hdisj l ⟨hm1, h⟩
      simp [indMark, hm1, hm2, norm_layerMark]
    · simp only [indMark, ite_eq_right hm1, map_zero, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
      split_ifs <;> simp [norm_layerMark]
  by_cases hF_ne : F.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hF_ne
    have hχ₂_0 : ∀ s, χ₂ s = 0 := fun s => by
      by_contra hne; exact absurd (hχ₂_F (subset_tsupport χ₂ hne)) (by rw [hF_ne]; simp)
    simp_rw [hχ₂_0, zero_mul, integral_zero, add_zero]
    exact half_disk_bessel_smooth_diam td B v hE hdE χ₁ hχ₁_supp hχ₁_smooth hχ₁_E hχ₁_bd
  obtain ⟨ξ₀, hξ₀⟩ := hE_ne
  obtain ⟨s₀, hs₀⟩ := hF_ne
  have hh_pos : 0 < Real.sqrt (max 0 (1 - x)) := lt_of_le_of_lt (norm_nonneg _) (hdist ξ₀ hξ₀ s₀ hs₀)
  let g₀ : E2 → ℂ := fun ξ => ∑ l ∈ B, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l *
    Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
  let g₁ : E2 → ℂ := fun s => ∑ l ∈ B, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (indMark D b₁ l) * v l *
    Complex.exp (((-2 * Real.pi * ⟪D.transverse l, s⟫_ℝ : ℝ) : ℂ) * Complex.I)
  let g₂ : E2 → ℂ := fun s => ∑ l ∈ B, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (indMark D b₂ l) * v l *
    Complex.exp (((-2 * Real.pi * ⟪D.transverse l, s⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hg_sm : ContDiff ℝ ∞ g₀ ∧ ContDiff ℝ ∞ g₁ ∧ ContDiff ℝ ∞ g₂ := by
    refine ⟨ContDiff.sum fun l _ => contDiff_const.mul (ContDiff.cexp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (innerSL ℝ (D.transverse l)).contDiff)).mul contDiff_const)),
      ContDiff.sum fun l _ => contDiff_const.mul (ContDiff.cexp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (innerSL ℝ (D.transverse l)).contDiff)).mul contDiff_const)),
      ContDiff.sum fun l _ => contDiff_const.mul (ContDiff.cexp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (innerSL ℝ (D.transverse l)).contDiff)).mul contDiff_const))⟩
  let φ₀ : 𝓢(E2, ℂ) := (HasCompactSupport.mul_right (hχ₁_supp.comp_left Complex.ofReal_zero)).toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp hχ₁_smooth).mul (Complex.conjCLE.contDiff.comp hg_sm.1))
  let φ₁ : 𝓢(E2, ℂ) := (HasCompactSupport.mul_right (hχ₂_supp.comp_left Complex.ofReal_zero)).toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp hχ₂_smooth).mul (Complex.conjCLE.contDiff.comp hg_sm.2.1))
  let φ₂ : 𝓢(E2, ℂ) := (HasCompactSupport.mul_right (hχ₂_supp.comp_left Complex.ofReal_zero)).toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp hχ₂_smooth).mul (Complex.conjCLE.contDiff.comp hg_sm.2.2))
  have hφ₀_supp : HasCompactSupport φ₀ := HasCompactSupport.mul_right (hχ₁_supp.comp_left Complex.ofReal_zero)
  have hφ₁_supp : HasCompactSupport φ₁ := HasCompactSupport.mul_right (hχ₂_supp.comp_left Complex.ofReal_zero)
  have hφ₂_supp : HasCompactSupport φ₂ := HasCompactSupport.mul_right (hχ₂_supp.comp_left Complex.ofReal_zero)
  have hφ₀_E : tsupport φ₀ ⊆ E := fun ξ hξ => hχ₁_E (tsupport_comp_subset Complex.ofReal_zero χ₁ (tsupport_mul_subset_left hξ))
  have hφ₁_F : tsupport φ₁ ⊆ F := fun s hs => hχ₂_F (tsupport_comp_subset Complex.ofReal_zero χ₂ (tsupport_mul_subset_left hs))
  have hφ₂_F : tsupport φ₂ ⊆ F := fun s hs => hχ₂_F (tsupport_comp_subset Complex.ofReal_zero χ₂ (tsupport_mul_subset_left hs))
  set I₀ : ℝ := ∫ ξ : E2, χ₁ ξ * ‖g₀ ξ‖ ^ 2
  set I₁ : ℝ := ∫ s : E2, χ₂ s * ‖g₁ s‖ ^ 2
  set I₂ : ℝ := ∫ s : E2, χ₂ s * ‖g₂ s‖ ^ 2
  have hI_nn : 0 ≤ I₀ + I₁ + I₂ :=
    add_nonneg (add_nonneg (integral_nonneg fun ξ => mul_nonneg (hχ₁_bd ξ).1 (sq_nonneg _))
      (integral_nonneg fun s => mul_nonneg (hχ₂_bd s).1 (sq_nonneg _)))
      (integral_nonneg fun s => mul_nonneg (hχ₂_bd s).1 (sq_nonneg _))
  -- Identity for `I₀, I₁, I₂` in terms of `𝓕 φ₀, 𝓕 φ₁, 𝓕 φ₂`:
  have hI_id : ∀ (m : D.Layer → ℂ) (χ : E2 → ℝ) (hχ_s : HasCompactSupport χ) (hχ_sm : ContDiff ℝ ∞ χ)
      (g : E2 → ℂ) (hg_s : ContDiff ℝ ∞ g)
      (hg_def : ∀ ξ, g ξ = ∑ l ∈ B, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * m l * v l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))
      (φ : 𝓢(E2, ℂ)) (hφ_s : HasCompactSupport φ) (hφ_def : ∀ ξ, φ ξ = ((χ ξ : ℝ) : ℂ) * starRingEnd ℂ (g ξ)),
      ((∫ ξ : E2, χ ξ * ‖g ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ l ∈ B, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * m l * v l * (𝓕 φ) (D.transverse l) := by
    intro m χ hχ_s hχ_sm g hg_s hg_def φ hφ_s hφ_def
    have hterm : ∀ l ∈ B,
        ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * m l * v l * (𝓕 φ) (D.transverse l) =
        ∫ ξ : E2, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * m l * v l *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ ξ := fun l _ => by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [smul_eq_mul, real_inner_comm]; ring
    rw [Finset.sum_congr rfl hterm, ← integral_sum_finset]
    · have hrew : (fun ξ : E2 => ∑ l ∈ B, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * m l * v l *
            Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ ξ) =
          fun ξ : E2 => ((χ ξ * ‖g ξ‖ ^ 2 : ℝ) : ℂ) := by
        funext ξ; rw [← Finset.sum_mul, ← hg_def ξ, hφ_def ξ]
        have h1 : g ξ * (((χ ξ : ℝ) : ℂ) * starRingEnd ℂ (g ξ)) =
            ((χ ξ : ℝ) : ℂ) * (g ξ * starRingEnd ℂ (g ξ)) := by ring
        rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [hrew]
      have hint_r : Integrable (fun ξ : E2 => χ ξ * ‖g ξ‖ ^ 2) volume :=
        (hχ_sm.continuous.mul (hg_s.continuous.norm.pow 2)).integrable_of_hasCompactSupport hχ_s.mul_right
      simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hint_r).symm
    · intro l _
      exact ((continuous_const.mul (Continuous.cexp (by fun_prop))).mul φ.continuous).integrable_of_hasCompactSupport
        hφ_s.mul_left
  have hI₀_eq := hI_id (fun _ => 1) χ₁ hχ₁_supp hχ₁_smooth g₀ hg_sm.1
    (fun ξ => by dsimp [g₀]; refine Finset.sum_congr rfl fun l _ => by ring) φ₀ hφ₀_supp (fun _ => rfl)
  have hI₁_eq := hI_id (fun l => starRingEnd ℂ (indMark D b₁ l)) χ₂ hχ₂_supp hχ₂_smooth g₁ hg_sm.2.1
    (fun _ => rfl) φ₁ hφ₁_supp (fun _ => rfl)
  have hI₂_eq := hI_id (fun l => starRingEnd ℂ (indMark D b₂ l)) χ₂ hχ₂_supp hχ₂_smooth g₂ hg_sm.2.2
    (fun _ => rfl) φ₂ hφ₂_supp (fun _ => rfl)
  let Q : D.Layer → ℂ := fun l =>
    (𝓕 φ₀) (D.transverse l) +
    starRingEnd ℂ (indMark D b₁ l) * (𝓕 φ₁) (D.transverse l) +
    starRingEnd ℂ (indMark D b₂ l) * (𝓕 φ₂) (D.transverse l)
  have hsum_I : ((I₀ + I₁ + I₂ : ℝ) : ℂ) =
      ∑ l ∈ B, v l * (((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * Q l) := by
    push_cast; rw [hI₀_eq, hI₁_eq, hI₂_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by dsimp [Q]; ring
  have hcs : (I₀ + I₁ + I₂) ^ 2 ≤ (∑ l ∈ B, ‖v l‖ ^ 2) * (∑ l ∈ B, layerWeight D l * ‖Q l‖ ^ 2) := by
    have hnorm : I₀ + I₁ + I₂ = ‖((I₀ + I₁ + I₂ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hI_nn]
    rw [hnorm, hsum_I]
    have htri : ‖∑ l ∈ B, v l * (((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * Q l)‖ ≤
        ∑ l ∈ B, ‖v l‖ * (Real.sqrt (layerWeight D l) * ‖Q l‖) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) ?_
    refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq B (fun l => ‖v l‖) (fun l => Real.sqrt (layerWeight D l) * ‖Q l‖)) (le_of_eq ?_)
    congr 1; refine Finset.sum_congr rfl fun l _ => by rw [mul_pow, Real.sq_sqrt (by linarith [(hW l).1])]
  -- Expand `‖Q l‖²` using pointwise vanishing `star (indMark D b₁ l) * indMark D b₂ l = 0`!
  let RHS : D.Layer → ℝ := fun l =>
    layerWeight D l * ‖(𝓕 φ₀) (D.transverse l)‖ ^ 2 +
    layerWeight D l * ‖(𝓕 φ₁) (D.transverse l)‖ ^ 2 +
    layerWeight D l * ‖(𝓕 φ₂) (D.transverse l)‖ ^ 2 +
    2 * ((layerWeight D l : ℂ) * indMark D b₁ l * (𝓕 φ₀) (D.transverse l) * starRingEnd ℂ ((𝓕 φ₁) (D.transverse l))).re +
    2 * ((layerWeight D l : ℂ) * indMark D b₂ l * (𝓕 φ₀) (D.transverse l) * starRingEnd ℂ ((𝓕 φ₂) (D.transverse l))).re
  have hpt : ∀ l : D.Layer, layerWeight D l * ‖Q l‖ ^ 2 ≤ RHS l := fun l => by
    have hcross12 : starRingEnd ℂ (indMark D b₁ l) * indMark D b₂ l = 0 := by
      by_cases hm1 : b₁ ∈ DualLattice2 (D.basis l)
      · have hm2 : b₂ ∉ DualLattice2 (D.basis l) := fun h => hdisj l ⟨hm1, h⟩
        simp [indMark, hm2]
      · simp [indMark, hm1]
    have hcross21 : starRingEnd ℂ (indMark D b₂ l) * indMark D b₁ l = 0 := by
      have := congrArg (starRingEnd ℂ) hcross12
      simp only [map_mul, Complex.conj_conj, map_zero] at this
      rw [mul_comm] at this; exact this
    set a0 := (𝓕 φ₀) (D.transverse l)
    set a1 := starRingEnd ℂ (indMark D b₁ l) * (𝓕 φ₁) (D.transverse l)
    set a2 := starRingEnd ℂ (indMark D b₂ l) * (𝓕 φ₂) (D.transverse l)
    have h12 : a1 * starRingEnd ℂ a2 = 0 := by
      dsimp [a1, a2]; rw [map_mul, Complex.conj_conj]
      calc starRingEnd ℂ (indMark D b₁ l) * (𝓕 φ₁) (D.transverse l) * (indMark D b₂ l * starRingEnd ℂ ((𝓕 φ₂) (D.transverse l)))
          = (starRingEnd ℂ (indMark D b₁ l) * indMark D b₂ l) * ((𝓕 φ₁) (D.transverse l) * starRingEnd ℂ ((𝓕 φ₂) (D.transverse l))) := by ring
        _ = 0 := by rw [hcross12, zero_mul]
    have h21 : a2 * starRingEnd ℂ a1 = 0 := by
      dsimp [a1, a2]; rw [map_mul, Complex.conj_conj]
      calc starRingEnd ℂ (indMark D b₂ l) * (𝓕 φ₂) (D.transverse l) * (indMark D b₁ l * starRingEnd ℂ ((𝓕 φ₁) (D.transverse l)))
          = (starRingEnd ℂ (indMark D b₂ l) * indMark D b₁ l) * ((𝓕 φ₂) (D.transverse l) * starRingEnd ℂ ((𝓕 φ₁) (D.transverse l))) := by ring
        _ = 0 := by rw [hcross21, zero_mul]
    have hexp : ‖Q l‖ ^ 2 = ‖a0‖ ^ 2 + ‖a1‖ ^ 2 + ‖a2‖ ^ 2 + 2 * (a0 * starRingEnd ℂ a1).re + 2 * (a0 * starRingEnd ℂ a2).re := by
      have h1 : ((‖a0 + a1 + a2‖ ^ 2 : ℝ) : ℂ) = (a0 + a1 + a2) * starRingEnd ℂ (a0 + a1 + a2) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 := congrArg Complex.re h1
      rw [Complex.ofReal_re, map_add, map_add] at h2
      have h3 : (a0 + a1 + a2) * (starRingEnd ℂ a0 + starRingEnd ℂ a1 + starRingEnd ℂ a2) =
          ((‖a0‖ ^ 2 : ℝ) : ℂ) + ((‖a1‖ ^ 2 : ℝ) : ℂ) + ((‖a2‖ ^ 2 : ℝ) : ℂ) +
          (a0 * starRingEnd ℂ a1 + starRingEnd ℂ (a0 * starRingEnd ℂ a1)) +
          (a0 * starRingEnd ℂ a2 + starRingEnd ℂ (a0 * starRingEnd ℂ a2)) +
          a1 * starRingEnd ℂ a2 + a2 * starRingEnd ℂ a1 := by
        have hm0 : a0 * starRingEnd ℂ a0 = ((‖a0‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hm1 : a1 * starRingEnd ℂ a1 = ((‖a1‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hm2 : a2 * starRingEnd ℂ a2 = ((‖a2‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [map_mul, Complex.conj_conj]; linear_combination hm0 + hm1 + hm2
      rw [h3, h12, h21, Complex.add_conj, Complex.add_conj] at h2
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re, add_zero] at h2
      exact h2
    have ha1_le : ‖a1‖ ^ 2 ≤ ‖(𝓕 φ₁) (D.transverse l)‖ ^ 2 := by
      dsimp [a1]; rw [norm_mul, Complex.norm_conj, mul_pow]
      have h1 : ‖indMark D b₁ l‖ ^ 2 ≤ 1 := by nlinarith [norm_indMark_le_one D b₁ l, norm_nonneg (indMark D b₁ l)]
      nlinarith [sq_nonneg ‖(𝓕 φ₁) (D.transverse l)‖]
    have ha2_le : ‖a2‖ ^ 2 ≤ ‖(𝓕 φ₂) (D.transverse l)‖ ^ 2 := by
      dsimp [a2]; rw [norm_mul, Complex.norm_conj, mul_pow]
      have h1 : ‖indMark D b₂ l‖ ^ 2 ≤ 1 := by nlinarith [norm_indMark_le_one D b₂ l, norm_nonneg (indMark D b₂ l)]
      nlinarith [sq_nonneg ‖(𝓕 φ₂) (D.transverse l)‖]
    have hre1 : layerWeight D l * (a0 * starRingEnd ℂ a1).re =
        ((layerWeight D l : ℂ) * indMark D b₁ l * (𝓕 φ₀) (D.transverse l) * starRingEnd ℂ ((𝓕 φ₁) (D.transverse l))).re := by
      symm
      have h1 : (layerWeight D l : ℂ) * indMark D b₁ l * (𝓕 φ₀) (D.transverse l) * starRingEnd ℂ ((𝓕 φ₁) (D.transverse l)) =
          (layerWeight D l : ℂ) * (a0 * starRingEnd ℂ a1) := by
        dsimp [a0, a1]; rw [map_mul, Complex.conj_conj]; ring
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hre2 : layerWeight D l * (a0 * starRingEnd ℂ a2).re =
        ((layerWeight D l : ℂ) * indMark D b₂ l * (𝓕 φ₀) (D.transverse l) * starRingEnd ℂ ((𝓕 φ₂) (D.transverse l))).re := by
      symm
      have h1 : (layerWeight D l : ℂ) * indMark D b₂ l * (𝓕 φ₀) (D.transverse l) * starRingEnd ℂ ((𝓕 φ₂) (D.transverse l)) =
          (layerWeight D l : ℂ) * (a0 * starRingEnd ℂ a2) := by
        dsimp [a0, a2]; rw [map_mul, Complex.conj_conj]; ring
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hw_nn : 0 ≤ layerWeight D l := by linarith [(hW l).1]
    dsimp [RHS]; rw [hexp]
    nlinarith [ha1_le, ha2_le, hre1, hre2, hw_nn]
  -- `HasSum RHS (∫ ‖φ₀‖² + ∫ ‖φ₁‖² + ∫ ‖φ₂‖²)`!
  have hhas0 := half_disk_sampling_isometry_diam td φ₀ hφ₀_supp hE hdE hφ₀_E
  have hhas1 := half_disk_sampling_isometry_diam td φ₁ hφ₁_supp hF hdF hφ₁_F
  have hhas2 := half_disk_sampling_isometry_diam td φ₂ hφ₂_supp hF hdF hφ₂_F
  have hhas_c : ∀ (b : E2) (hb : b ≠ 0) (hbn : ‖b‖ ^ 2 = x) (φ : 𝓢(E2, ℂ))
      (hφ_s : HasCompactSupport φ) (hφ_F : tsupport φ ⊆ F),
      HasSum (fun l : D.Layer => 2 * ((layerWeight D l : ℂ) * indMark D b l *
        (𝓕 φ₀) (D.transverse l) * starRingEnd ℂ ((𝓕 φ) (D.transverse l))).re) 0 := by
    intro b hb hbn φ hφ_s hφ_F
    obtain ⟨h, hh_supp, hh_ball, hh_F, _⟩ := exists_complex_crosscorr_E2 φ₀ φ hφ₀_supp hφ_s
      hh_pos (fun ξ hξ s hs => hdist ξ (hφ₀_E hξ) s (hφ_F hs))
    have hh_ball' : tsupport h ⊆ Metric.ball (0 : E2) (Real.sqrt (max 0 (1 - ‖b‖ ^ 2))) := by
      rw [hbn]; exact hh_ball
    have hgap := (Complex.reCLM.hasSum (td.marked_gap b hb h hh_supp hh_ball')).mul_left 2
    rw [Complex.reCLM_apply, Complex.zero_re, mul_zero] at hgap
    refine hgap.congr_fun fun l => ?_
    rw [Complex.reCLM_apply, hh_F]; dsimp [indMark]; split_ifs <;> simp [mul_assoc]
  have hhas_RHS : HasSum RHS ((∫ ξ : E2, ‖φ₀ ξ‖ ^ 2) + (∫ s : E2, ‖φ₁ s‖ ^ 2) + (∫ s : E2, ‖φ₂ s‖ ^ 2)) := by
    have h1 := (((hhas0.add hhas1).add hhas2).add (hhas_c b₁ hb₁ hb₁_norm φ₁ hφ₁_supp hφ₁_F)).add
      (hhas_c b₂ hb₂ hb₂_norm φ₂ hφ₂_supp hφ₂_F)
    simpa [RHS] using h1
  have hφ_le_I : ∀ (χ : E2 → ℝ) (hχ_s : HasCompactSupport χ) (hχ_sm : ContDiff ℝ ∞ χ)
      (hχ_b : ∀ ξ, 0 ≤ χ ξ ∧ χ ξ ≤ 1) (g : E2 → ℂ) (hg_s : ContDiff ℝ ∞ g)
      (φ : 𝓢(E2, ℂ)) (hφ_s : HasCompactSupport φ) (hφ_def : ∀ ξ, φ ξ = ((χ ξ : ℝ) : ℂ) * starRingEnd ℂ (g ξ)),
      (∫ ξ : E2, ‖φ ξ‖ ^ 2) ≤ ∫ ξ : E2, χ ξ * ‖g ξ‖ ^ 2 := by
    intro χ hχ_s hχ_sm hχ_b g hg_s φ hφ_s hφ_def
    have hcs2 : HasCompactSupport (fun ξ : E2 => ‖φ ξ‖ ^ 2) :=
      hφ_s.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by norm_num)
    refine integral_mono ((φ.continuous.norm.pow 2).integrable_of_hasCompactSupport hcs2)
      ((hχ_sm.continuous.mul (hg_s.continuous.norm.pow 2)).integrable_of_hasCompactSupport hχ_s.mul_right) fun ξ => ?_
    rw [hφ_def ξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_b ξ).1, Complex.norm_conj, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [(hχ_b ξ).1, (hχ_b ξ).2]) (sq_nonneg ‖g ξ‖)
  have hsum_le : ∑ l ∈ B, layerWeight D l * ‖Q l‖ ^ 2 ≤ I₀ + I₁ + I₂ := by
    have hRHS_nn : ∀ l, 0 ≤ RHS l := fun l => le_trans (mul_nonneg (by linarith [(hW l).1]) (sq_nonneg _)) (hpt l)
    have h1 := le_trans (Finset.sum_le_sum fun l _ => hpt l) (sum_le_hasSum B (fun l _ => hRHS_nn l) hhas_RHS)
    have hle0 : (∫ ξ : E2, ‖φ₀ ξ‖ ^ 2) ≤ I₀ := hφ_le_I χ₁ hχ₁_supp hχ₁_smooth hχ₁_bd g₀ hg_sm.1 φ₀ hφ₀_supp (fun _ => rfl)
    have hle1 : (∫ s : E2, ‖φ₁ s‖ ^ 2) ≤ I₁ := hφ_le_I χ₂ hχ₂_supp hχ₂_smooth hχ₂_bd g₁ hg_sm.2.1 φ₁ hφ₁_supp (fun _ => rfl)
    have hle2 : (∫ s : E2, ‖φ₂ s‖ ^ 2) ≤ I₂ := hφ_le_I χ₂ hχ₂_supp hχ₂_smooth hχ₂_bd g₂ hg_sm.2.2 φ₂ hφ₂_supp (fun _ => rfl)
    exact h1.trans (add_le_add (add_le_add hle0 hle1) hle2)
  have hI_sq : (I₀ + I₁ + I₂) ^ 2 ≤ (∑ l ∈ B, ‖v l‖ ^ 2) * (I₀ + I₁ + I₂) :=
    le_trans hcs (mul_le_mul_of_nonneg_left hsum_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  by_cases hI0 : I₀ + I₁ + I₂ = 0
  · rw [hI0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [sq] using hI_sq) (lt_of_le_of_ne hI_nn (Ne.symm hI0))

/-- Aggregated joint Bessel bound `η E + ζ F ≤ 1` for open diam-`≤ 1` sets `E, F` separated by `< h`. -/
private lemma agg_joint_bessel_open {X : Config} {D : PlanarLayerDecomp X}
    (td : TransverseData D) {x c_ip : ℝ} (hx0 : 0 < x)
    (B : ℕ → Finset D.Layer) (A : ℕ → Finset E2) (P : ℕ → Finset (E2 × E2))
    (hA_norm : ∀ n, ∀ a ∈ A n, ‖a‖ ^ 2 = x)
    (hmult4 : ∀ n, ∀ l ∈ B n, ((A n).filter (fun a => a ∈ DualLattice2 (D.basis l))).card = 4)
    (hP_partner : ∀ n, ∀ p ∈ P n, p.1 ∈ A n ∧
      (p.2 = partnerPlus c_ip x p.1 ∨ p.2 = partnerMinus c_ip x p.1) ∧
      ∀ l : D.Layer, indMark D p.1 l * starRingEnd ℂ (indMark D p.2 l) = indMark D (p.1 - p.2) l)
    (hpart_props : ∀ a : E2, ‖a‖ ^ 2 = x →
      partnerPlus c_ip x a ≠ 0 ∧ partnerMinus c_ip x a ≠ 0 ∧
      partnerPlus c_ip x a ≠ partnerMinus c_ip x a ∧
      ‖partnerPlus c_ip x a‖ ^ 2 = x ∧ ‖partnerMinus c_ip x a‖ ^ 2 = x ∧
      ∀ l : D.Layer, ¬ (partnerPlus c_ip x a ∈ DualLattice2 (D.basis l) ∧ partnerMinus c_ip x a ∈ DualLattice2 (D.basis l)))
    {Z : ℕ → ℝ} (hZ_pos : ∀ n, 0 < Z n) (hZ_def : ∀ n, Z n = ∑ l ∈ B n, layerWeight D l)
    {η ζ : Measure E2} [IsFiniteMeasureOnCompacts η] [IsFiniteMeasureOnCompacts ζ]
    (hη_vague : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n =>
        (4 * Z n)⁻¹ * ∫ ξ : E2, φ ξ *
          ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, φ ξ ∂η)))
    (hζ_vague : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n =>
        (4 * Z n)⁻¹ * ∫ ξ : E2, φ ξ *
          ∑ p ∈ P n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, φ ξ ∂ζ)))
    {E F : Set E2} (hE : IsOpen E) (hF : IsOpen F)
    (hdE : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ 1) (hdF : ∀ x ∈ F, ∀ y ∈ F, ‖x - y‖ ≤ 1)
    (hdist : ∀ ξ ∈ E, ∀ s ∈ F, ‖ξ - s‖ < Real.sqrt (max 0 (1 - x))) :
    η E + ζ F ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  refine radon_joint_open_bound (η₁ := η) (η₂ := ζ) hE hF (B := 1)
    fun φ₁ φ₂ hφ₁_cont hφ₁_supp hφ₁_E hφ₁_bd hφ₂_cont hφ₂_supp hφ₂_F hφ₂_bd => ?_
  obtain ⟨χ₁, hχ₁_smooth, hχ₁_supp, hχ₁_E, hχ₁_bd, hχ₁_one⟩ :=
    exists_smooth_bump_of_compact_subset_open hφ₁_supp.isCompact hE hφ₁_E
  obtain ⟨χ₂, hχ₂_smooth, hχ₂_supp, hχ₂_F, hχ₂_bd, hχ₂_one⟩ :=
    exists_smooth_bump_of_compact_subset_open hφ₂_supp.isCompact hF hφ₂_F
  have hle₁ : ∫ ξ : E2, φ₁ ξ ∂η ≤ ∫ ξ : E2, χ₁ ξ ∂η := by
    refine integral_mono (hφ₁_cont.integrable_of_hasCompactSupport hφ₁_supp)
      (hχ₁_smooth.continuous.integrable_of_hasCompactSupport hχ₁_supp) fun ξ => ?_
    by_cases hm' : ξ ∈ tsupport φ₁
    · rw [hχ₁_one ξ hm']; exact (hφ₁_bd ξ).2
    · rw [image_eq_zero_of_notMem_tsupport hm']; exact (hχ₁_bd ξ).1
  have hle₂ : ∫ ξ : E2, φ₂ ξ ∂ζ ≤ ∫ ξ : E2, χ₂ ξ ∂ζ := by
    refine integral_mono (hφ₂_cont.integrable_of_hasCompactSupport hφ₂_supp)
      (hχ₂_smooth.continuous.integrable_of_hasCompactSupport hχ₂_supp) fun ξ => ?_
    by_cases hm' : ξ ∈ tsupport φ₂
    · rw [hχ₂_one ξ hm']; exact (hφ₂_bd ξ).2
    · rw [image_eq_zero_of_notMem_tsupport hm']; exact (hχ₂_bd ξ).1
  refine le_trans (add_le_add hle₁ hle₂) ?_
  obtain ⟨W_max, hW⟩ := td.weight_bounds
  have htend := (hη_vague χ₁ hχ₁_smooth.continuous hχ₁_supp).add (hζ_vague χ₂ hχ₂_smooth.continuous hχ₂_supp)
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
  have hswap1 : (∫ ξ : E2, χ₁ ξ * ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
      ∑ a ∈ A n, ∫ ξ : E2, χ₁ ξ * ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
    simp_rw [Finset.mul_sum]
    exact integral_sum_finset (A n) fun a _ =>
      (hχ₁_smooth.continuous.mul ((continuous_sum_finset (B n) fun l _ =>
        continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport hχ₁_supp.mul_right
  have hswap2 : (∫ s : E2, χ₂ s * ∑ p ∈ P n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, s⟫_ℝ : ℂ))‖ ^ 2) =
      ∑ p ∈ P n, ∫ s : E2, χ₂ s * ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, s⟫_ℝ : ℂ))‖ ^ 2 := by
    simp_rw [Finset.mul_sum]
    exact integral_sum_finset (P n) fun p _ =>
      (hχ₂_smooth.continuous.mul ((continuous_sum_finset (B n) fun l _ =>
        continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport hχ₂_supp.mul_right
  rw [← mul_add, hswap1, hswap2, inv_mul_le_iff₀ (by linarith [hZ_pos n]), mul_one]
  -- Group `P n` by first coordinate `a ∈ A n` and bound by `partnerPlus` + `partnerMinus`!
  let termP : E2 × E2 → ℝ := fun p =>
    ∫ s : E2, χ₂ s * ‖∑ l ∈ B n, (layerWeight D l : ℂ) * (indMark D p.1 l * starRingEnd ℂ (indMark D p.2 l)) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, s⟫_ℝ : ℂ))‖ ^ 2
  have hP_le : (∑ p ∈ P n, ∫ s : E2, χ₂ s * ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, s⟫_ℝ : ℂ))‖ ^ 2) ≤
      ∑ a ∈ A n, (termP (a, partnerPlus c_ip x a) + termP (a, partnerMinus c_ip x a)) := by
    have hsub : P n ⊆ (A n).biUnion (fun a => {(a, partnerPlus c_ip x a), (a, partnerMinus c_ip x a)}) := fun p hp => by
      have ⟨h1, h2, _⟩ := hP_partner n p hp
      refine Finset.mem_biUnion.mpr ⟨p.1, h1, ?_⟩
      rcases h2 with h2 | h2
      · exact Finset.mem_insert.mpr (Or.inl (Prod.ext rfl h2))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext rfl h2)))
    have hcongr : (∑ p ∈ P n, ∫ s : E2, χ₂ s * ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, s⟫_ℝ : ℂ))‖ ^ 2) =
        ∑ p ∈ P n, termP p :=
      Finset.sum_congr rfl fun p hp => by
        dsimp [termP]; refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
        dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => by rw [(hP_partner n p hp).2.2 l]
    rw [hcongr]
    have hbiU_disj : Set.PairwiseDisjoint (A n : Set E2)
        (fun a => ({(a, partnerPlus c_ip x a), (a, partnerMinus c_ip x a)} : Finset (E2 × E2))) := by
      intro a₁ _ a₂ _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;> exact hne (congrArg Prod.fst h)
    calc ∑ p ∈ P n, termP p
        ≤ ∑ p ∈ (A n).biUnion (fun a => {(a, partnerPlus c_ip x a), (a, partnerMinus c_ip x a)}), termP p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
            integral_nonneg fun s => mul_nonneg (hχ₂_bd s).1 (sq_nonneg _)
      _ = ∑ a ∈ A n, ∑ p ∈ ({(a, partnerPlus c_ip x a), (a, partnerMinus c_ip x a)} : Finset (E2 × E2)), termP p :=
          Finset.sum_biUnion hbiU_disj
      _ = ∑ a ∈ A n, (termP (a, partnerPlus c_ip x a) + termP (a, partnerMinus c_ip x a)) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have hne := (hpart_props a (hA_norm n a ha)).2.2.1
          rw [Finset.sum_pair (fun h => hne (congrArg Prod.snd h))]
  refine le_trans (add_le_add le_rfl hP_le) ?_
  rw [← Finset.sum_add_distrib]
  have ha_bd : ∀ a ∈ A n,
      (∫ ξ : E2, χ₁ ξ * ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) +
      (termP (a, partnerPlus c_ip x a) + termP (a, partnerMinus c_ip x a)) ≤
      ∑ l ∈ (B n).filter (fun l => a ∈ DualLattice2 (D.basis l)), layerWeight D l := by
    intro a ha
    have ⟨hb1_ne, hb2_ne, _, hb1_n, hb2_n, hdisj⟩ := hpart_props a (hA_norm n a ha)
    let v : D.Layer → ℂ := fun l => ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * indMark D a l
    have hjb := joint_bessel_three_smooth_diam td (B n) v hb1_ne hb2_ne hb1_n hb2_n hdisj
      hE hF hdE hdF hdist hχ₁_supp hχ₁_smooth hχ₁_E hχ₁_bd hχ₂_supp hχ₂_smooth hχ₂_F hχ₂_bd
    have hrew0 : (∫ ξ : E2, χ₁ ξ * ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
        ∫ ξ : E2, χ₁ ξ * ‖∑ l ∈ B n, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => ?_
      dsimp [v]
      have hsq : ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) = (layerWeight D l : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [(hW l).1])]
      have hexp : (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ)) =
          (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hexp, ← hsq]; ring
    have hrew_p : ∀ b : E2, termP (a, b) =
        ∫ s : E2, χ₂ s * ‖∑ l ∈ B n, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (indMark D b l) * v l *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse l, s⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := fun b => by
      dsimp [termP]; refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => ?_
      dsimp [v]
      have hsq : ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) = (layerWeight D l : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [(hW l).1])]
      have hexp : (-2 * Real.pi * Complex.I * (⟪D.transverse l, s⟫_ℝ : ℂ)) =
          (((-2 * Real.pi * ⟪D.transverse l, s⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hexp, ← hsq]; ring
    have hv_sum : ∑ l ∈ B n, ‖v l‖ ^ 2 = ∑ l ∈ (B n).filter (fun l => a ∈ DualLattice2 (D.basis l)), layerWeight D l := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp [v, indMark]; split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_layerMark, mul_one,
          Real.sq_sqrt (by linarith [(hW l).1])]
      · simp
    rw [hrew0, hrew_p, hrew_p, ← add_assoc, ← hv_sum]
    exact hjb
  refine le_trans (Finset.sum_le_sum ha_bd) (le_of_eq ?_)
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm, hZ_def n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hmult4 n l hl]; push_cast; ring

/-! ## Section 4: Main theorem `partIV_shorter_equal_impossible` -/

/-- Case C (`0 < e ≤ 0.30`) contradiction extracted from `partIV_shorter_equal_impossible`. -/
private lemma partIV_caseC_contra
    {x z u h e : ℝ}
    (hx_lo : 1 / 2 < x) (hxz : x < z) (hz_le : z ≤ 2 * x)
    (hu_lo : Real.sqrt 3 / 2 ≤ u) (hu_hi : u ≤ 1) (hu_gt_pi4 : Real.pi / 4 < u)
    (hdet : u ^ (-2 : ℤ) = 4 * x ^ 2 - (2 * x - z) ^ 2)
    (hh_def : h = Real.sqrt (1 - x)) (he_def : e = Real.sqrt (max 0 (1 - z)))
    (hh_gt_half : 1 / 2 < h) (hh_lt_inv_sqrt2 : h < 1 / Real.sqrt 2) (hh_lt1 : h < 1)
    (he_pos : 0 < e) (he_hi : e ≤ 30 / 100)
    {η ζ : Measure E2} [IsFiniteMeasureOnCompacts η] [IsFiniteMeasureOnCompacts ζ]
    (hη_gap : η (Metric.ball (0 : E2) h) = 0)
    (hζ_gap : ζ (Metric.ball (0 : E2) e) = 0)
    (hη_ball : ∀ c : E2, η (Metric.ball c (1 / 2)) ≤ 1)
    (hjoint : ∀ E F : Set E2, IsOpen E → IsOpen F →
      (∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ 1) → (∀ x ∈ F, ∀ y ∈ F, ‖x - y‖ ≤ 1) →
      (∀ ξ ∈ E, ∀ s ∈ F, ‖ξ - s‖ < h) → η E + ζ F ≤ 1)
    (hineq1 : Real.pi / 2 - u ≤ ∫ ξ : E2, diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ∂η)
    (hlens1 : Real.pi / 2 - lensRatio h ≤ u)
    (hineq3 : ∀ s : ℝ, 0 < s → s ≤ h - 1 / 2 →
      2 * (Real.pi * s ^ 2) ^ 2 / (u - Real.pi / 4) - Real.pi * s ^ 2 ≤ ∫ ξ : E2, diskOverlap s s ‖ξ‖ ∂ζ)
    (hζ_overlap_le : ∀ s : ℝ, 0 < s →
      ∫ ξ : E2, diskOverlap s s ‖ξ‖ ∂ζ ≤ ζ.real (Metric.ball (0 : E2) (2 * s)) * diskOverlap s s e) :
    False := by
  have hboot := PartIVSmallAngle.partIV_small_angle_bootstrap x z u hx_lo hxz hz_le hu_lo hu_hi hdet
    (by rw [← hh_def]; exact hlens1) (by rw [← he_def]; exact he_hi)
  rw [← hh_def, ← he_def] at hboot
  have ⟨_, _, hh_gt70, hH_lt765, hdelta⟩ := hboot
  set H : ℝ := h + (19 / 100) * e with hH_def
  have hsec := sector_avg_bound hh_gt70 hh_lt_inv_sqrt2.le he_pos he_hi hη_gap hζ_gap hjoint
  have hlip := PartIVSmallAngle.lensRatio_lip_lower h H hh_gt70.le hH_lt765.le (by linarith only [hH_def, he_pos])
  have hmf_int := integrable_movingFrac (s := 1 / 2) (by norm_num) le_rfl η
  have hgap_half : η (Metric.ball (0 : E2) (1 / 2)) = 0 :=
    le_antisymm ((measure_mono (Metric.ball_subset_ball hh_gt_half.le)).trans (le_of_eq hη_gap)) bot_le
  have hmf_tot : ∫ ξ : E2, movingFrac (1 / 2) ‖ξ‖ ∂η ≤ 1 :=
    integral_movingFrac_le_one (by norm_num) le_rfl hgap_half hη_ball
  have hH_lt1 : H < 1 := by linarith only [hH_lt765]
  have hH_gt_half : 1 / 2 ≤ H := by linarith only [hh_gt70, hH_def, he_pos]
  have hLH_nn : 0 ≤ lensRatio H := by
    have h1 := pi_mul_sq_sub_gainL_nonneg (s := 1 / 2) (r₀ := H) (by norm_num) le_rfl hH_gt_half
    rw [gainL_half_eq_lensRatio hH_gt_half hH_lt1] at h1
    have hq : Real.pi * (1 / 2 : ℝ) ^ 2 = Real.pi / 4 := by ring
    linarith only [h1, hq]
  let fIn : E2 → ℝ := (Metric.ball (0 : E2) H).indicator (fun ξ => lensRatio h * movingFrac (1 / 2) ‖ξ‖)
  let fOut : E2 → ℝ := (Metric.ball (0 : E2) H)ᶜ.indicator (fun ξ => lensRatio H * movingFrac (1 / 2) ‖ξ‖)
  have hae_split : ∀ᵐ ξ : E2 ∂η, diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ≤ fIn ξ + fOut ξ := by
    have hae_h : ∀ᵐ ξ : E2 ∂η, h ≤ ‖ξ‖ := by
      rw [ae_iff]
      have : {ξ : E2 | ¬ h ≤ ‖ξ‖} = Metric.ball (0 : E2) h := by ext ξ; simp [Metric.mem_ball, dist_zero_right]
      rw [this]; exact hη_gap
    filter_upwards [hae_h] with ξ hξ
    dsimp [fIn, fOut]
    by_cases hH_mem : ξ ∈ Metric.ball (0 : E2) H
    · rw [Set.indicator_of_mem hH_mem, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hH_mem), add_zero]
      have h1 := diskOverlap_le_gainL_mul_movingFrac (s := 1 / 2) (r₀ := h) (by norm_num) le_rfl hh_gt_half.le hξ
      rw [gainL_half_eq_lensRatio hh_gt_half.le hh_lt1] at h1
      have hq : Real.pi * (1 / 2 : ℝ) ^ 2 - (Real.pi / 4 - lensRatio h) = lensRatio h := by ring
      linarith only [h1, hq]
    · rw [Set.indicator_of_notMem hH_mem, Set.indicator_of_mem (Set.mem_compl hH_mem), zero_add]
      have hξ_H : H ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hH_mem
      have h1 := diskOverlap_le_gainL_mul_movingFrac (s := 1 / 2) (r₀ := H) (by norm_num) le_rfl hH_gt_half hξ_H
      rw [gainL_half_eq_lensRatio hH_gt_half hH_lt1] at h1
      have hq : Real.pi * (1 / 2 : ℝ) ^ 2 - (Real.pi / 4 - lensRatio H) = lensRatio H := by ring
      linarith only [h1, hq]
  have hint_in : Integrable fIn η :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (hmf_int.const_mul _).integrableOn
  have hint_out : Integrable fOut η :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet.compl).mpr (hmf_int.const_mul _).integrableOn
  have hsplit_int : ∫ ξ : E2, diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ∂η ≤
      lensRatio h * (∫ ξ in Metric.ball (0 : E2) H, movingFrac (1 / 2) ‖ξ‖ ∂η) +
      lensRatio H * (∫ ξ in (Metric.ball (0 : E2) H)ᶜ, movingFrac (1 / 2) ‖ξ‖ ∂η) := by
    have h1 := integral_mono_ae (integrable_diskOverlap η) (hint_in.add hint_out) hae_split
    have hadd : ∫ ξ : E2, (fIn + fOut) ξ ∂η = (∫ ξ : E2, fIn ξ ∂η) + ∫ ξ : E2, fOut ξ ∂η :=
      integral_add hint_in hint_out
    rw [hadd] at h1
    dsimp [fIn, fOut] at h1
    rw [integral_indicator Metric.isOpen_ball.measurableSet,
      integral_indicator Metric.isOpen_ball.measurableSet.compl,
      integral_const_mul, integral_const_mul] at h1
    exact h1
  have hsum_in_out : (∫ ξ in Metric.ball (0 : E2) H, movingFrac (1 / 2) ‖ξ‖ ∂η) +
      (∫ ξ in (Metric.ball (0 : E2) H)ᶜ, movingFrac (1 / 2) ‖ξ‖ ∂η) =
      ∫ ξ : E2, movingFrac (1 / 2) ‖ξ‖ ∂η :=
    integral_add_compl Metric.isOpen_ball.measurableSet hmf_int
  have hζ40_le : ζ.real (Metric.ball (0 : E2) (40 / 100)) ≤ 20 * e ^ 3 := by
    have hI_out_le : ∫ ξ in (Metric.ball (0 : E2) H)ᶜ, movingFrac (1 / 2) ‖ξ‖ ∂η ≤
        1 - ∫ ξ in Metric.ball (0 : E2) H, movingFrac (1 / 2) ‖ξ‖ ∂η := by linarith only [hsum_in_out, hmf_tot]
    have hbound_diff : (lensRatio h - lensRatio H) * (1 - ∫ ξ in Metric.ball (0 : E2) H, movingFrac (1 / 2) ‖ξ‖ ∂η) ≤
        lensRatio h - (Real.pi / 2 - u) := by
      have h1 : lensRatio H * (∫ ξ in (Metric.ball (0 : E2) H)ᶜ, movingFrac (1 / 2) ‖ξ‖ ∂η) ≤
          lensRatio H * (1 - ∫ ξ in Metric.ball (0 : E2) H, movingFrac (1 / 2) ‖ξ‖ ∂η) :=
        mul_le_mul_of_nonneg_left hI_out_le hLH_nn
      linarith only [hineq1, hsplit_int, h1]
    have hcoef : (12 / 10 : ℝ) * ((19 / 100) * e) * ((26 / 100 / Real.pi) * ζ.real (Metric.ball (0 : E2) (40 / 100))) ≤
        (37 / 100) * e ^ 4 := by
      have h1 : (12 / 10 : ℝ) * ((19 / 100) * e) ≤ lensRatio h - lensRatio H := by
        have hsub : H - h = (19 / 100) * e := by rw [hH_def]; ring
        rw [← hsub]; exact hlip
      have h2 : 0 ≤ (26 / 100 / Real.pi) * ζ.real (Metric.ball (0 : E2) (40 / 100)) :=
        mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) ENNReal.toReal_nonneg
      have h3 : (12 / 10 : ℝ) * ((19 / 100) * e) * ((26 / 100 / Real.pi) * ζ.real (Metric.ball (0 : E2) (40 / 100))) ≤
          (lensRatio h - lensRatio H) * (1 - ∫ ξ in Metric.ball (0 : E2) H, movingFrac (1 / 2) ‖ξ‖ ∂η) :=
        mul_le_mul h1 hsec h2 (by linarith only [h1, show (0 : ℝ) < (12 / 10) * ((19 / 100) * e) by positivity])
      linarith only [h3, hbound_diff, hdelta]
    have hpi_lt := Real.pi_lt_d4
    have hpi_pos := Real.pi_pos
    have hmul_pi : (12 / 10 : ℝ) * (19 / 100) * (26 / 100) * ζ.real (Metric.ball (0 : E2) (40 / 100)) ≤
        (37 / 100) * Real.pi * e ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right hcoef hpi_pos.le
      have hrew : (12 / 10 : ℝ) * ((19 / 100) * e) * ((26 / 100 / Real.pi) * ζ.real (Metric.ball (0 : E2) (40 / 100))) * Real.pi =
          e * ((12 / 10 : ℝ) * (19 / 100) * (26 / 100) * ζ.real (Metric.ball (0 : E2) (40 / 100))) := by
        field_simp [hpi_pos.ne']
      rw [hrew] at h1
      have hrhs : (37 / 100 : ℝ) * e ^ 4 * Real.pi = e * ((37 / 100) * Real.pi * e ^ 3) := by ring
      rw [hrhs] at h1
      exact le_of_mul_le_mul_left h1 he_pos
    nlinarith only [hmul_pi, hpi_lt, pow_pos he_pos 3]
  have h3_20 := hineq3 (20 / 100) (by norm_num) (by linarith only [hh_gt70])
  have hov_20 := hζ_overlap_le (20 / 100) (by norm_num)
  have h2s_40 : 2 * (20 / 100 : ℝ) = 40 / 100 := by norm_num
  rw [h2s_40] at hov_20
  have hfin := PartIVSmallAngle.partIV_small_angle_final e u he_pos he_hi hu_gt_pi4 hu_hi
  have hprod : ζ.real (Metric.ball (0 : E2) (40 / 100)) * diskOverlap (20 / 100) (20 / 100) e ≤
      20 * e ^ 3 * diskOverlap (20 / 100) (20 / 100) e :=
    mul_le_mul_of_nonneg_right hζ40_le (diskOverlap_nonneg _ _ _)
  linarith only [h3_20, hov_20, hprod, hfin]

set_option maxHeartbeats 800000 in
/-- Part IV main exclusion: in a translation-bounded unit-gap superposition of independently
rotated copies of one planar lattice of area `2u ∈ (√3, 2]`, the reciprocal reduced basis
cannot have `1/2 < x = y < z`. -/
theorem partIV_shorter_equal_impossible
    (hY : Input_Y)
    (X : Config) (hb : X.TranslationBounded) (hg : X.UnitGap)
    (D : PlanarLayerDecomp X) (b₀ : Frame2) (hb₀ : LinearIndependent ℝ b₀)
    (harea_lo : Real.sqrt 3 < area2 b₀) (harea_hi : area2 b₀ ≤ 2)
    (hrot : ∀ l, ∃ θ : ℝ, Lattice2 (D.basis l) = (rot2 θ) '' Lattice2 b₀)
    (R₀ : PartIIIGeometry.ReducedBasis2 (DualLattice2 b₀))
    (hx_lo : 1 / 2 < ‖R₀.v‖ ^ 2)
    (hxy_eq : ‖R₀.v‖ ^ 2 = ‖R₀.w‖ ^ 2)
    (hyz_lt : ‖R₀.w‖ ^ 2 < ‖R₀.v - R₀.w‖ ^ 2) :
    False := by
  -- Step 1: Parameter setup, `TransverseData D`, and constant layer weights `1 / u`
  set u : ℝ := area2 b₀ / 2 with hu_def
  set x : ℝ := ‖R₀.v‖ ^ 2 with hx_def
  set z : ℝ := ‖R₀.v - R₀.w‖ ^ 2 with hz_def
  set h : ℝ := Real.sqrt (1 - x) with hh_def
  set e : ℝ := Real.sqrt (max 0 (1 - z)) with he_def
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hu_lo : Real.sqrt 3 / 2 < u := by rw [hu_def]; linarith
  have hu_hi : u ≤ 1 := by rw [hu_def]; linarith
  have hu_pos : 0 < u := lt_trans (by positivity) hu_lo
  have hu_gt_pi4 : Real.pi / 4 < u := by
    have hsqrt3 : (1.73 : ℝ) < Real.sqrt 3 := by
      have : (1.73 : ℝ) ^ 2 < 3 := by norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    linarith [hu_lo, Real.pi_lt_d4, hsqrt3]
  have harea_l : ∀ l : D.Layer, area2 (D.basis l) = area2 b₀ := fun l => by
    obtain ⟨θ, hθ⟩ := hrot l
    exact area2_eq_of_rot2 (D.indep l) hb₀ hθ
  have hw_const : ∀ l : D.Layer, layerWeight D l = 1 / u := fun l => by
    dsimp [layerWeight]; rw [harea_l l, hu_def]; field_simp [hu_pos.ne']
  have td : TransverseData D :=
    transverse_data_of_unit_gap X hb hg D (fun l => by rw [harea_l l]; exact harea_hi)
  -- Reciprocal determinant identity `u⁻² = 4x² - (2x - z)²`
  have hR0_area : area2 ![R₀.v, R₀.w] = 1 / (2 * u) := by
    have hspec := dualBasis2_spec b₀ hb₀
    have hlat_eq : Lattice2 ![R₀.v, R₀.w] = Lattice2 (dualBasis2 b₀) := R₀.gen.trans hspec.2.1.symm
    rw [area2_eq_of_lattice_eq R₀.indep hspec.1 hlat_eq, hspec.2.2.1, hu_def]
    field_simp [hu_pos.ne']
  have hdet_pack := PartIIIGeometry.reduced_det_identity R₀ u hu_pos hR0_area
  have hz_le : z ≤ 2 * x := by
    have := hdet_pack.2.2.1; rw [← hx_def, ← hxy_eq, ← hz_def] at this; linarith
  have hdet : u ^ (-2 : ℤ) = 4 * x ^ 2 - (2 * x - z) ^ 2 := by
    have := hdet_pack.2.2.2; rw [← hx_def, ← hxy_eq, ← hz_def] at this; convert this using 1; ring
  have hxz : x < z := by linarith [hxy_eq, hyz_lt]
  have hx_lt_23 : x < 2 / 3 := by
    have hu2_gt : 3 / 4 < u ^ 2 := by
      have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      nlinarith [hu_lo, Real.sqrt_nonneg 3, h3]
    have hinv_lt : u ^ (-2 : ℤ) < 4 / 3 := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← one_div, div_lt_iff₀ (sq_pos_of_pos hu_pos)]
      linarith
    have h3x2 : 3 * x ^ 2 < 4 * x ^ 2 - (2 * x - z) ^ 2 := by
      have : (2 * x - z) ^ 2 < x ^ 2 := by nlinarith [hxz, hz_le, hx_lo]
      linarith
    nlinarith [hdet, hinv_lt, h3x2, hx_lo]
  have hx_lt1 : x < 1 := by linarith
  have hx_pos : 0 < x := by linarith
  have hh_sq : h ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by linarith)
  have hh_gt_half : 1 / 2 < h := by nlinarith [hh_sq, hh_pos, hx_lt_23]
  have hh_lt_inv_sqrt2 : h < 1 / Real.sqrt 2 := by
    have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hpos : 0 < 1 / Real.sqrt 2 := by positivity
    nlinarith [hh_sq, hh_pos, h2, hpos, hx_lo]
  have hh_lt1 : h < 1 := by nlinarith [hh_sq, hh_pos, hx_lo]
  -- Choose per-layer rotated basis `(vL l, wL l)` of `DualLattice2 (D.basis l)`
  choose θL hθL using hrot
  have hdual_rot : ∀ l : D.Layer, DualLattice2 (D.basis l) = (rot2 (θL l)) '' DualLattice2 b₀ :=
    fun l => dual_eq_rot2_image (hθL l)
  let vL : D.Layer → E2 := fun l => rot2 (θL l) R₀.v
  let wL : D.Layer → E2 := fun l => rot2 (θL l) R₀.w
  have hv_mem : ∀ l, vL l ∈ DualLattice2 (D.basis l) := fun l => by
    rw [hdual_rot l]; exact ⟨R₀.v, R₀.gen.subset ⟨![1, 0], by simp [shift2]⟩, rfl⟩
  have hw_mem : ∀ l, wL l ∈ DualLattice2 (D.basis l) := fun l => by
    rw [hdual_rot l]; exact ⟨R₀.w, R₀.gen.subset ⟨![0, 1], by simp [shift2]⟩, rfl⟩
  have hv_norm : ∀ l, ‖vL l‖ ^ 2 = x := fun l => by dsimp [vL]; rw [LinearIsometryEquiv.norm_map]
  have hw_norm : ∀ l, ‖wL l‖ ^ 2 = x := fun l => by dsimp [wL]; rw [LinearIsometryEquiv.norm_map, ← hxy_eq]
  have hneg_dual : ∀ l (a : E2), -a ∈ DualLattice2 (D.basis l) ↔ a ∈ DualLattice2 (D.basis l) := fun l a => by
    constructor <;> intro ha n <;> obtain ⟨k, hk⟩ := ha n <;> refine ⟨-k, ?_⟩
    · rw [← neg_neg a, inner_neg_left, hk]; simp
    · rw [inner_neg_left, hk]; simp
  have h4dist : ∀ l, vL l ≠ -vL l ∧ vL l ≠ wL l ∧ vL l ≠ -wL l ∧ -vL l ≠ wL l ∧ -vL l ≠ -wL l ∧ wL l ≠ -wL l := by
    intro l
    have hne_v : R₀.v ≠ 0 := R₀.indep.ne_zero 0
    have hne_w : R₀.w ≠ 0 := R₀.indep.ne_zero 1
    have hlin := Fintype.linearIndependent_iff.mp R₀.indep
    have hvw : R₀.v ≠ R₀.w := fun h => by
      have h0 := hlin ![1, -1] (by simp [Fin.sum_univ_two, h]) 0; norm_num at h0
    have hvnw : R₀.v ≠ -R₀.w := fun h => by
      have h0 := hlin ![1, 1] (by simp [Fin.sum_univ_two, h]) 0; norm_num at h0
    have hv_nv : R₀.v ≠ -R₀.v := fun h => hne_v (by
      have : (2 : ℝ) • R₀.v = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
      exact (smul_eq_zero.mp this).resolve_left (by norm_num))
    have hw_nw : R₀.w ≠ -R₀.w := fun h => hne_w (by
      have : (2 : ℝ) • R₀.w = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
      exact (smul_eq_zero.mp this).resolve_left (by norm_num))
    refine ⟨fun h => hv_nv ((rot2 (θL l)).injective (by simpa [vL, map_neg] using h)),
      fun h => hvw ((rot2 (θL l)).injective h),
      fun h => hvnw ((rot2 (θL l)).injective (by simpa [vL, wL, map_neg] using h)),
      fun h => hvnw ((rot2 (θL l)).injective (by simpa [vL, wL, map_neg] using neg_eq_iff_eq_neg.mp h)),
      fun h => hvw ((rot2 (θL l)).injective (neg_inj.mp (by simpa [vL, wL, map_neg] using h))),
      fun h => hw_nw ((rot2 (θL l)).injective (by simpa [wL, map_neg] using h))⟩
  have hshort_iff : ∀ l (a : E2), (a ∈ DualLattice2 (D.basis l) ∧ ‖a‖ ^ 2 = x) ↔
      (a = vL l ∨ a = -vL l ∨ a = wL l ∨ a = -wL l) := by
    intro l a; constructor
    · rintro ⟨ha, hna⟩
      rw [hdual_rot l] at ha; obtain ⟨a₀, ha₀, rfl⟩ := ha
      have hna₀ : ‖a₀‖ ^ 2 = x := by simpa [LinearIsometryEquiv.norm_map] using hna
      have ha₀_ne : a₀ ≠ 0 := fun h => by rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hna₀; linarith
      have ha₀_lt1 : ‖a₀‖ < 1 := by nlinarith [hna₀, hx_lt1, norm_nonneg a₀]
      rcases PartIIIGeometry.short_vectors_in_reduced R₀ hx_lo ha₀ ha₀_ne ha₀_lt1 with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (map_neg _ _))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (map_neg _ _)))
      · exfalso; rw [norm_sub_rev] at hna₀; linarith [hxz, hz_def]
      · exfalso; rw [norm_neg, norm_sub_rev] at hna₀; linarith [hxz, hz_def]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hv_mem l, hv_norm l⟩
      · exact ⟨(hneg_dual l _).mpr (hv_mem l), by rw [norm_neg]; exact hv_norm l⟩
      · exact ⟨hw_mem l, hw_norm l⟩
      · exact ⟨(hneg_dual l _).mpr (hw_mem l), by rw [norm_neg]; exact hw_norm l⟩
  -- `D.Layer` is nonempty and infinite!
  have hLayer_ne : (Set.univ : Set D.Layer).Nonempty := by
    obtain ⟨f, hf_supp, hf_ball, hf0, _, _⟩ := Poisson2D.exists_smooth_bump_E2 zero_lt_one
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 := (td.unweighted_gap f hf_supp hf_ball).tsum_eq
    have hempty : IsEmpty D.Layer := ⟨fun l => by have : l ∈ (∅ : Set D.Layer) := hemp ▸ Set.mem_univ l; exact this⟩
    rw [tsum_empty] at h0; rw [hf0] at h0; norm_num at h0
  obtain ⟨l₀, _⟩ := hLayer_ne
  have hUniv_inf : (Set.univ : Set D.Layer).Infinite := by
    let a₀ := vL l₀
    have ha₀_ne : a₀ ≠ 0 := fun h => by
      have h1 : ‖a₀‖ ^ 2 = x := hv_norm l₀
      rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h1; linarith only [h1, hx_pos]
    have ha₀_rad : Real.sqrt (max 0 (1 - ‖a₀‖ ^ 2)) = h := by
      have h1 : ‖a₀‖ ^ 2 = x := hv_norm l₀
      rw [h1, max_eq_right (by linarith only [hx_lt1])]
    have hSa_inf := infinite_of_nonempty_marked_gap td
      (S := {l : D.Layer | a₀ ∈ DualLattice2 (D.basis l)}) ⟨l₀, hv_mem l₀⟩
      (m := layerMark D a₀) (fun l _ => norm_layerMark D a₀ l) hh_pos
      (fun f hf_s hf_b => td.marked_gap a₀ ha₀_ne f hf_s (by rw [ha₀_rad]; exact hf_b))
    exact hSa_inf.mono (Set.subset_univ _)
  -- Følner balls `B n := (td.local_finite (R n)).toFinset`!
  obtain ⟨R, hR_tend, hZ_pos_raw, hFolner_raw⟩ := exists_folner_radii td hUniv_inf
  let B : ℕ → Finset D.Layer := fun n => (td.local_finite (R n)).toFinset
  let Z : ℕ → ℝ := fun n => ∑ l ∈ B n, layerWeight D l
  have hZ_pos : ∀ n, 0 < Z n := fun n => by simpa [Z, B] using hZ_pos_raw n
  have hFolner : ∀ w : ℝ, 0 < w →
      Tendsto (fun n => (∑ l ∈ (td.local_finite (R n + w)).toFinset.filter (fun l => R n - w ≤ ‖D.transverse l‖),
        layerWeight D l) / Z n) atTop (𝓝 0) := fun w hw => by
    simpa [Z, B] using hFolner_raw w hw
  -- Short label finsets `A n := (B n).biUnion short4`
  let short4 : D.Layer → Finset E2 := fun l => {vL l, -vL l, wL l, -wL l}
  let A : ℕ → Finset E2 := fun n => (B n).biUnion short4
  have hA_norm : ∀ n, ∀ a ∈ A n, ‖a‖ ^ 2 = x := fun n a ha => by
    obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp ha
    simp only [short4, Finset.mem_insert, Finset.mem_singleton] at hl
    exact ((hshort_iff l a).mpr hl).2
  have hA_ne : ∀ n, ∀ a ∈ A n, a ≠ 0 := fun n a ha h0 => by
    have := hA_norm n a ha; rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at this; linarith
  have hA_iff : ∀ n, ∀ l ∈ B n, ∀ a ∈ A n, a ∈ DualLattice2 (D.basis l) ↔ (a = vL l ∨ a = -vL l ∨ a = wL l ∨ a = -wL l) :=
    fun n l _ a ha => by rw [← hshort_iff l a]; exact ⟨fun hm => ⟨hm, hA_norm n a ha⟩, And.left⟩
  have hA_has4 : ∀ n, ∀ l ∈ B n, vL l ∈ A n ∧ -vL l ∈ A n ∧ wL l ∈ A n ∧ -wL l ∈ A n := fun n l hl =>
    ⟨Finset.mem_biUnion.mpr ⟨l, hl, by simp [short4]⟩, Finset.mem_biUnion.mpr ⟨l, hl, by simp [short4]⟩,
     Finset.mem_biUnion.mpr ⟨l, hl, by simp [short4]⟩, Finset.mem_biUnion.mpr ⟨l, hl, by simp [short4]⟩⟩
  have hA_mult_all : ∀ n, ∀ l : D.Layer, ((A n).filter (fun a => a ∈ DualLattice2 (D.basis l))).card ≤ 4 := fun n l => by
    have hsub : (A n).filter (fun a => a ∈ DualLattice2 (D.basis l)) ⊆ short4 l := fun a ha => by
      have ⟨haA, haD⟩ := Finset.mem_filter.mp ha
      simp only [short4, Finset.mem_insert, Finset.mem_singleton]
      exact (hshort_iff l a).mp ⟨haD, hA_norm n a haA⟩
    have hcard4 : (short4 l).card = 4 := by
      have ⟨h1, h2, h3, h4, h5, h6⟩ := h4dist l
      dsimp [short4]
      rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
          Finset.card_insert_of_notMem (by simp [h4, h5]),
          Finset.card_insert_of_notMem (by simp [h6]), Finset.card_singleton]
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard4)
  have hA_mult4 : ∀ n, ∀ l ∈ B n, ((A n).filter (fun a => a ∈ DualLattice2 (D.basis l))).card = 4 := fun n l hl => by
    have heq : (A n).filter (fun a => a ∈ DualLattice2 (D.basis l)) = short4 l := by
      ext a; simp only [Finset.mem_filter, short4, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨haA, haD⟩; exact (hshort_iff l a).mp ⟨haD, hA_norm n a haA⟩
      · intro h4'; have ⟨hv, hnv, hw, hnw⟩ := hA_has4 n l hl
        refine ⟨?_, ((hshort_iff l a).mpr h4').1⟩
        rcases h4' with rfl | rfl | rfl | rfl <;> assumption
    rw [heq]; have ⟨h1, h2, h3, h4, h5, h6⟩ := h4dist l
    dsimp [short4]
    rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
        Finset.card_insert_of_notMem (by simp [h4, h5]),
        Finset.card_insert_of_notMem (by simp [h6]), Finset.card_singleton]
  have hA_mult_sq : ∀ n, ∀ l ∈ B n, ∑ a ∈ A n, ‖indMark D a l‖ ^ 2 ≤ 4 := fun n l hl => by
    have h1 : ∑ a ∈ A n, ‖indMark D a l‖ ^ 2 = (((A n).filter (fun a => a ∈ DualLattice2 (D.basis l))).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [indMark]; split_ifs <;> simp [norm_layerMark]
    rw [h1, hA_mult4 n l hl]; norm_num
  -- Step 2: Rule out `z ≥ 1` (i.e. `e = 0`) using Inequality (1) on `ρ₀` + `partIV_small_angle_bootstrap`!
  let ρ₀ : ℕ → E2 → ℝ := fun n ξ =>
    (4 * Z n)⁻¹ * ∑ a ∈ A n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D a l *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
  have hρ₀_cont : ∀ n, Continuous (ρ₀ n) := fun n =>
    continuous_const.mul (continuous_sum_finset (A n) fun a _ =>
      (continuous_sum_finset (B n) fun l _ => continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)
  have hρ₀_nn : ∀ n ξ, 0 ≤ ρ₀ n ξ := fun n ξ =>
    mul_nonneg (inv_nonneg.mpr (by linarith [hZ_pos n])) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hz_lt1 : z < 1 := by
    by_contra hz_ge1; push Not at hz_ge1
    have hbdd1 : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Fin 1) (n : ℕ),
        ∫ ξ in Metric.closedBall (0 : E2) (r : ℝ), (![ρ₀] j n) ξ ≤ C := fun r => by
      obtain ⟨C, hC0, hC⟩ := aggregated_local_L1_bound td A B (indMark D) hA_mult_sq hZ_pos (fun _ => rfl) r
      exact ⟨C, hC0, fun j n => by fin_cases j; exact hC n⟩
    obtain ⟨φ, ηF, hφ_mono, hηF_fin, hηF_vague⟩ :=
      exists_radon_vague_limit_fin (m := 1) ![ρ₀] (fun j n => by fin_cases j; exact hρ₀_cont n)
        (fun j n ξ => by fin_cases j; exact hρ₀_nn n ξ) hbdd1
    let η₀ : Measure E2 := ηF 0
    haveI : IsFiniteMeasureOnCompacts η₀ := hηF_fin 0
    have hη₀_vague : ∀ f : E2 → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun k => (4 * Z (φ k))⁻¹ * ∫ ξ : E2, f ξ *
          ∑ a ∈ A (φ k), ‖∑ l ∈ B (φ k), (layerWeight D l : ℂ) * indMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
          atTop (𝓝 (∫ ξ : E2, f ξ ∂η₀)) := fun f hf_c hf_s => by
      have h1 := hηF_vague 0 f hf_c hf_s
      refine h1.congr fun k => ?_
      dsimp only [Matrix.cons_val_zero, ρ₀]; rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
    have hη₀_gap : η₀ (Metric.ball (0 : E2) h) = 0 := by
      have hrad : Real.sqrt (max 0 (1 - (Real.sqrt x) ^ 2)) = h := by
        rw [Real.sq_sqrt hx_pos.le, max_eq_right (by linarith)]
      rw [← hrad]
      exact aggregated_gap_vague_zero td (fun k => A (φ k)) id
        (fun k a ha => hA_ne (φ k) a ha)
        (fun k a ha => by
          dsimp only [id]
          have h1 := hA_norm (φ k) a ha
          have hsq : ‖a‖ ^ 2 = (Real.sqrt x) ^ 2 := by rw [h1, Real.sq_sqrt hx_pos.le]
          nlinarith only [hsq, norm_nonneg a, Real.sqrt_nonneg x])
        (fun k l => hA_mult_all (φ k) l) (fun k => hZ_pos (φ k)) (fun _ => rfl)
        (fun w hw => (hFolner w hw).comp hφ_mono.tendsto_atTop) hη₀_vague
    have hη₀_ball : ∀ c : E2, η₀ (Metric.ball c (1 / 2)) ≤ 1 := fun c =>
      agg_open_bessel_of_vague td (fun k => A (φ k)) (fun k => B (φ k)) (indMark D)
        (fun k => hA_mult_sq (φ k)) (fun k => hZ_pos (φ k)) (fun _ => rfl) hη₀_vague Metric.isOpen_ball
        (fun a ha b hb => by
          rw [Metric.mem_ball, dist_eq_norm] at ha hb
          have htri := norm_sub_le (a - c) (b - c)
          have heq : (a - c) - (b - c) = a - b := by abel
          rw [heq] at htri; linarith only [htri, ha, hb])
    have hineq1 := agg_ineq1_scalar_lens td hu_pos hw_const (fun k => A (φ k)) (fun k => B (φ k))
      (fun k => hA_mult4 (φ k)) (fun k => hZ_pos (φ k)) (fun _ => rfl) hη₀_vague
    have hgain := integral_diskOverlap_le_gainL (s := 1 / 2) (by norm_num) le_rfl hh_gt_half.le hη₀_gap hη₀_ball
    have hgl := gainL_half_eq_lensRatio hh_gt_half.le hh_lt1
    have hlens : Real.pi / 2 - lensRatio h ≤ u := by
      have hq : Real.pi * (1 / 2 : ℝ) ^ 2 = Real.pi / 4 := by ring
      linarith only [hineq1, hgain, hgl, hq]
    have he0 : e = 0 := by rw [he_def, max_eq_left (by linarith only [hz_ge1]), Real.sqrt_zero]
    have hboot := PartIVSmallAngle.partIV_small_angle_bootstrap x z u hx_lo hxz hz_le hu_lo.le hu_hi hdet
      hlens (by rw [← he_def, he0]; norm_num)
    linarith only [hboot.1, he0]
  -- Now `z < 1`! Hence `e > 0`, `e² = 1 - z`, and `0 < c_ip := ⟪R₀.v, R₀.w⟫ < x / 2`!
  have he_sq : e ^ 2 = 1 - z := by rw [he_def, max_eq_right (by linarith only [hz_lt1]), Real.sq_sqrt (by linarith only [hz_lt1])]
  have he_pos : 0 < e := by rw [he_def, max_eq_right (by linarith only [hz_lt1])]; exact Real.sqrt_pos.mpr (by linarith only [hz_lt1])
  set c_ip : ℝ := ⟪R₀.v, R₀.w⟫_ℝ with hcip_def
  have hcip_eq : 2 * c_ip = 2 * x - z := by
    have h1 : z = ‖R₀.v‖ ^ 2 - 2 * ⟪R₀.v, R₀.w⟫_ℝ + ‖R₀.w‖ ^ 2 := norm_sub_sq_real R₀.v R₀.w
    linarith only [h1, hxy_eq, hx_def, hcip_def]
  have hcip_pos : 0 < c_ip := by linarith only [hx_lo, hz_lt1, hcip_eq]
  have hcip_lt_half : c_ip < x / 2 := by linarith only [hxz, hcip_eq]
  have hcip_lt_x : c_ip < x := by linarith only [hx_pos, hcip_lt_half]
  -- Unique norm-`√z` line in `DualLattice2 b₀`: `{±(R₀.v - R₀.w)}`!
  have huniq_z : ∀ u₀ ∈ DualLattice2 b₀, ‖u₀‖ = ‖R₀.v - R₀.w‖ → u₀ = R₀.v - R₀.w ∨ u₀ = -(R₀.v - R₀.w) := by
    intro u₀ hu₀ hnu₀
    have hu₀_sq : ‖u₀‖ ^ 2 = z := by rw [hnu₀]
    have hu₀_ne : u₀ ≠ 0 := fun h0 => by rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hu₀_sq; linarith only [hu₀_sq, hx_pos, hxz]
    have hu₀_lt1 : ‖u₀‖ < 1 := by nlinarith only [hu₀_sq, hz_lt1, norm_nonneg u₀]
    rcases PartIIIGeometry.short_vectors_in_reduced R₀ hx_lo hu₀ hu₀_ne hu₀_lt1 with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; linarith only [hu₀_sq, hxz, hx_def]
    · exfalso; rw [norm_neg] at hu₀_sq; linarith only [hu₀_sq, hxz, hx_def]
    · exfalso; linarith only [hu₀_sq, hxz, hxy_eq, hx_def]
    · exfalso; rw [norm_neg] at hu₀_sq; linarith only [hu₀_sq, hxz, hxy_eq, hx_def]
    · right; abel
    · left; abel
  have htype_unique_z : ∀ l₁ l₂ : D.Layer, ∀ d : E2, ‖d‖ ^ 2 = z →
      d ∈ DualLattice2 (D.basis l₁) → d ∈ DualLattice2 (D.basis l₂) →
      DualLattice2 (D.basis l₁) = DualLattice2 (D.basis l₂) := by
    intro l₁ l₂ d hd hd1 hd2
    have hspec := dualBasis2_spec b₀ hb₀
    have hv0_mem : R₀.v - R₀.w ∈ Lattice2 (dualBasis2 b₀) := by
      rw [hspec.2.1]; exact R₀.gen.subset ⟨![1, -1], by simp [shift2, sub_eq_add_neg]⟩
    have hv0_ne : R₀.v - R₀.w ≠ 0 := fun h0 => by
      have : z = 0 := by rw [hz_def, h0, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      linarith only [this, hx_pos, hxz]
    have hd_norm : ‖d‖ = ‖R₀.v - R₀.w‖ := by nlinarith only [hd, hz_def, norm_nonneg d, norm_nonneg (R₀.v - R₀.w)]
    rw [hdual_rot l₁] at hd1 ⊢
    rw [hdual_rot l₂] at hd2 ⊢
    rw [← hspec.2.1] at hd1 hd2 ⊢
    exact PartIIIGeometry.rotated_type_unique_of_unique_line (dualBasis2 b₀) hspec.1
      (R₀.v - R₀.w) hv0_mem hv0_ne (fun u₀ hu₀ hn => huniq_z u₀ (hspec.2.1 ▸ hu₀) hn)
      (θL l₁) (θL l₂) d hd_norm hd1 hd2
  -- Acute pair characterization & partner disjointness!
  have hsub_dual : ∀ l (a b : E2), a ∈ DualLattice2 (D.basis l) → b ∈ DualLattice2 (D.basis l) →
      a - b ∈ DualLattice2 (D.basis l) := fun l a b ha hb n => by
    obtain ⟨k1, hk1⟩ := ha n; obtain ⟨k2, hk2⟩ := hb n
    exact ⟨k1 - k2, by rw [inner_sub_left, hk1, hk2, Int.cast_sub]⟩
  have hacute_ip : ∀ l, ⟪vL l, wL l⟫_ℝ = c_ip := fun l => LinearIsometryEquiv.inner_map_map (rot2 (θL l)) _ _
  have hacute_ip_rev : ∀ l, ⟪wL l, vL l⟫_ℝ = c_ip := fun l => by rw [real_inner_comm]; exact hacute_ip l
  have hacute_norm : ∀ l, ‖vL l - wL l‖ ^ 2 = z := fun l => by
    dsimp [vL, wL]; rw [← map_sub, LinearIsometryEquiv.norm_map]
  have hacute_iff : ∀ l (a b : E2),
      (a ∈ DualLattice2 (D.basis l) ∧ b ∈ DualLattice2 (D.basis l) ∧ ‖a‖ ^ 2 = x ∧ ‖b‖ ^ 2 = x ∧ ⟪a, b⟫_ℝ = c_ip) ↔
      ((a = vL l ∧ b = wL l) ∨ (a = wL l ∧ b = vL l) ∨ (a = -vL l ∧ b = -wL l) ∨ (a = -wL l ∧ b = -vL l)) := by
    intro l a b; constructor
    · rintro ⟨haD, hbD, hna, hnb, hip⟩
      have ha4 := (hshort_iff l a).mp ⟨haD, hna⟩
      have hb4 := (hshort_iff l b).mp ⟨hbD, hnb⟩
      rcases ha4 with rfl | rfl | rfl | rfl <;> rcases hb4 with rfl | rfl | rfl | rfl
      all_goals
        first
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        | (exfalso; simp only [inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq,
            hv_norm l, hw_norm l, hacute_ip l, hacute_ip_rev l] at hip; linarith only [hip, hx_pos, hcip_pos, hcip_lt_x])
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hv_mem l, hw_mem l, hv_norm l, hw_norm l, hacute_ip l⟩
      · exact ⟨hw_mem l, hv_mem l, hw_norm l, hv_norm l, by rw [real_inner_comm]; exact hacute_ip l⟩
      · exact ⟨(hneg_dual l _).mpr (hv_mem l), (hneg_dual l _).mpr (hw_mem l),
          by rw [norm_neg]; exact hv_norm l, by rw [norm_neg]; exact hw_norm l, by simp [hacute_ip l]⟩
      · exact ⟨(hneg_dual l _).mpr (hw_mem l), (hneg_dual l _).mpr (hv_mem l),
          by rw [norm_neg]; exact hw_norm l, by rw [norm_neg]; exact hv_norm l,
          by rw [inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]; exact hacute_ip l⟩
  have hpart_props : ∀ a : E2, ‖a‖ ^ 2 = x →
      partnerPlus c_ip x a ≠ 0 ∧ partnerMinus c_ip x a ≠ 0 ∧
      partnerPlus c_ip x a ≠ partnerMinus c_ip x a ∧
      ‖partnerPlus c_ip x a‖ ^ 2 = x ∧ ‖partnerMinus c_ip x a‖ ^ 2 = x ∧
      ∀ l : D.Layer, ¬ (partnerPlus c_ip x a ∈ DualLattice2 (D.basis l) ∧ partnerMinus c_ip x a ∈ DualLattice2 (D.basis l)) := by
    intro a ha
    have hp_spec := (partner_iff hx_pos hcip_pos hcip_lt_x ha).mpr (Or.inl rfl)
    have hm_spec := (partner_iff hx_pos hcip_pos hcip_lt_x ha).mpr (Or.inr rfl)
    have hp_ne : partnerPlus c_ip x a ≠ 0 := fun h0 => by
      have := hp_spec.1; rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at this; linarith
    have hm_ne : partnerMinus c_ip x a ≠ 0 := fun h0 => by
      have := hm_spec.1; rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at this; linarith
    have hpm_ip := partnerPlus_inner_partnerMinus hx_pos hcip_pos hcip_lt_x ha
    have hpm_ne : partnerPlus c_ip x a ≠ partnerMinus c_ip x a := fun h => by
      rw [h, real_inner_self_eq_norm_sq, hm_spec.1] at hpm_ip
      have : (c_ip / x) ^ 2 < 1 := by
        have h1 : c_ip / x < 1 := (div_lt_one hx_pos).mpr hcip_lt_x
        have h0 : 0 < c_ip / x := div_pos hcip_pos hx_pos
        nlinarith
      nlinarith
    refine ⟨hp_ne, hm_ne, hpm_ne, hp_spec.1, hm_spec.1, fun l ⟨h1, h2⟩ => ?_⟩
    have hp4 := (hshort_iff l _).mp ⟨h1, hp_spec.1⟩
    have hm4 := (hshort_iff l _).mp ⟨h2, hm_spec.1⟩
    have hcos_pos : 0 < c_ip / x := div_pos hcip_pos hx_pos
    have hcos_lt : c_ip / x < 1 / 2 := by rw [div_lt_iff₀ hx_pos]; linarith [hcip_lt_half]
    have hval_ne_x : (2 * (c_ip / x) ^ 2 - 1) * x ≠ x := by nlinarith
    have hval_ne_nx : (2 * (c_ip / x) ^ 2 - 1) * x ≠ -x := by nlinarith
    have hval_ne_c : (2 * (c_ip / x) ^ 2 - 1) * x ≠ c_ip := by
      have : c_ip = (c_ip / x) * x := by field_simp [hx_pos.ne']
      nlinarith
    have hval_ne_nc : (2 * (c_ip / x) ^ 2 - 1) * x ≠ -c_ip := by
      have : c_ip = (c_ip / x) * x := by field_simp [hx_pos.ne']
      nlinarith
    rcases hp4 with hp4 | hp4 | hp4 | hp4 <;> rcases hm4 with hm4 | hm4 | hm4 | hm4
    all_goals
      rw [hp4, hm4] at hpm_ip
      try simp only [inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq,
        hv_norm l, hw_norm l, hacute_ip l, hacute_ip_rev l] at hpm_ip
      first | exact hval_ne_x hpm_ip.symm | exact hval_ne_nx hpm_ip.symm
            | exact hval_ne_c hpm_ip.symm | exact hval_ne_nc hpm_ip.symm
  -- Acute pair finsets `P n := (B n).biUnion acute4`
  let acute4 : D.Layer → Finset (E2 × E2) := fun l => {(vL l, wL l), (wL l, vL l), (-vL l, -wL l), (-wL l, -vL l)}
  let P : ℕ → Finset (E2 × E2) := fun n => (B n).biUnion acute4
  have hP_occurs : ∀ n, ∀ p ∈ P n, ∃ l₀ : D.Layer,
      (p = (vL l₀, wL l₀) ∨ p = (wL l₀, vL l₀) ∨ p = (-vL l₀, -wL l₀) ∨ p = (-wL l₀, -vL l₀)) := fun n p hp => by
    obtain ⟨l₀, _, hl₀⟩ := Finset.mem_biUnion.mp hp
    simp only [acute4, Finset.mem_insert, Finset.mem_singleton] at hl₀
    exact ⟨l₀, hl₀⟩
  have hP_diff_norm : ∀ n, ∀ p ∈ P n, ‖p.1 - p.2‖ ^ 2 = z := fun n p hp => by
    obtain ⟨l₀, hl₀⟩ := hP_occurs n p hp
    rcases hl₀ with rfl | rfl | rfl | rfl
    · exact hacute_norm l₀
    · rw [norm_sub_rev]; exact hacute_norm l₀
    · have : -vL l₀ - -wL l₀ = -(vL l₀ - wL l₀) := by abel
      rw [this, norm_neg]; exact hacute_norm l₀
    · have : -wL l₀ - -vL l₀ = vL l₀ - wL l₀ := by abel
      rw [this]; exact hacute_norm l₀
  have hP_diff_ne : ∀ n, ∀ p ∈ P n, p.1 - p.2 ≠ 0 := fun n p hp h0 => by
    have := hP_diff_norm n p hp; rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at this; linarith
  have hP_ind_iff : ∀ n, ∀ p ∈ P n, ∀ l : D.Layer,
      p.1 - p.2 ∈ DualLattice2 (D.basis l) ↔ (p.1 ∈ DualLattice2 (D.basis l) ∧ p.2 ∈ DualLattice2 (D.basis l)) := by
    intro n p hp l; constructor
    · intro hdl
      obtain ⟨l₀, hl₀⟩ := hP_occurs n p hp
      have hmem0 : p.1 ∈ DualLattice2 (D.basis l₀) ∧ p.2 ∈ DualLattice2 (D.basis l₀) := by
        have h := (hacute_iff l₀ p.1 p.2).mpr (by rcases hl₀ with rfl | rfl | rfl | rfl <;> simp)
        exact ⟨h.1, h.2.1⟩
      have hd0 : p.1 - p.2 ∈ DualLattice2 (D.basis l₀) := hsub_dual l₀ p.1 p.2 hmem0.1 hmem0.2
      have hdeq := htype_unique_z l l₀ (p.1 - p.2) (hP_diff_norm n p hp) hdl hd0
      rw [hdeq]; exact hmem0
    · rintro ⟨h1, h2⟩; exact hsub_dual l p.1 p.2 h1 h2
  have hP_indMark : ∀ n, ∀ p ∈ P n, ∀ l : D.Layer,
      indMark D p.1 l * starRingEnd ℂ (indMark D p.2 l) = indMark D (p.1 - p.2) l := fun n p hp l => by
    dsimp [indMark]
    by_cases hm : p.1 - p.2 ∈ DualLattice2 (D.basis l)
    · have ⟨h1, h2⟩ := (hP_ind_iff n p hp l).mp hm
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hm, layerMark_mul_conj]
    · rw [ite_eq_right hm]
      by_cases h1 : p.1 ∈ DualLattice2 (D.basis l)
      · have h2 : p.2 ∉ DualLattice2 (D.basis l) := fun h => hm ((hP_ind_iff n p hp l).mpr ⟨h1, h⟩)
        rw [ite_eq_right h2, map_zero, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  have hP_iff_all : ∀ n l, ∀ p ∈ P n,
      p.1 - p.2 ∈ DualLattice2 (D.basis l) ↔
      (p = (vL l, wL l) ∨ p = (wL l, vL l) ∨ p = (-vL l, -wL l) ∨ p = (-wL l, -vL l)) := by
    intro n l p hp
    rcases p with ⟨a, b⟩
    rw [hP_ind_iff n (a, b) hp l]
    obtain ⟨l₀, hl₀⟩ := hP_occurs n (a, b) hp
    have h0 := (hacute_iff l₀ a b).mpr (by rcases hl₀ with h | h | h | h <;> cases h <;> simp)
    have h1 := hacute_iff l a b
    constructor
    · rintro ⟨ha, hb⟩
      rcases h1.mp ⟨ha, hb, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (h | h | h | h) <;> cases h
      · exact ⟨hv_mem l, hw_mem l⟩
      · exact ⟨hw_mem l, hv_mem l⟩
      · exact ⟨(hneg_dual l _).mpr (hv_mem l), (hneg_dual l _).mpr (hw_mem l)⟩
      · exact ⟨(hneg_dual l _).mpr (hw_mem l), (hneg_dual l _).mpr (hv_mem l)⟩
  have hP_has4 : ∀ n, ∀ l ∈ B n,
      (vL l, wL l) ∈ P n ∧ (wL l, vL l) ∈ P n ∧ (-vL l, -wL l) ∈ P n ∧ (-wL l, -vL l) ∈ P n := fun n l hl =>
    ⟨Finset.mem_biUnion.mpr ⟨l, hl, by simp [acute4]⟩, Finset.mem_biUnion.mpr ⟨l, hl, by simp [acute4]⟩,
     Finset.mem_biUnion.mpr ⟨l, hl, by simp [acute4]⟩, Finset.mem_biUnion.mpr ⟨l, hl, by simp [acute4]⟩⟩
  have hP_mult_all : ∀ n, ∀ l : D.Layer,
      ((P n).filter (fun p => p.1 - p.2 ∈ DualLattice2 (D.basis l))).card ≤ 4 := fun n l => by
    have hsub : (P n).filter (fun p => p.1 - p.2 ∈ DualLattice2 (D.basis l)) ⊆ acute4 l := fun p hp => by
      have ⟨hpP, hpD⟩ := Finset.mem_filter.mp hp
      simp only [acute4, Finset.mem_insert, Finset.mem_singleton]
      exact (hP_iff_all n l p hpP).mp hpD
    have hcard4 : (acute4 l).card = 4 := by
      have ⟨h1, h2, h3, h4, h5, h6⟩ := h4dist l
      dsimp [acute4]
      rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3, h4, h5, h6, Ne.symm h2, Ne.symm h3, Ne.symm h4]),
          Finset.card_insert_of_notMem (by simp [h1, h2, h3, h4, h5, h6, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6]),
          Finset.card_insert_of_notMem (by simp [h1, h2, h3, h4, h5, h6, Ne.symm h6]),
          Finset.card_singleton]
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard4)
  have hP_mult_sq : ∀ n, ∀ l ∈ B n, ∑ p ∈ P n, ‖indMark D (p.1 - p.2) l‖ ^ 2 ≤ 4 := fun n l _ => by
    have h1 : ∑ p ∈ P n, ‖indMark D (p.1 - p.2) l‖ ^ 2 =
        (((P n).filter (fun p => p.1 - p.2 ∈ DualLattice2 (D.basis l))).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [indMark]; split_ifs <;> simp [norm_layerMark]
    rw [h1]; exact_mod_cast hP_mult_all n l
  have hdiff_share : ∀ n, ∀ l₁ l₂ : D.Layer, DualLattice2 (D.basis l₁) ≠ DualLattice2 (D.basis l₂) →
      (vL l₁ ∉ DualLattice2 (D.basis l₂) ∨ wL l₁ ∉ DualLattice2 (D.basis l₂)) ∧
      ∀ p ∈ P n, ¬ (p.1 - p.2 ∈ DualLattice2 (D.basis l₁) ∧ p.1 - p.2 ∈ DualLattice2 (D.basis l₂)) := by
    intro n l₁ l₂ hne; constructor
    · by_contra hboth; push Not at hboth
      exact hne (htype_unique_z l₁ l₂ (vL l₁ - wL l₁) (hacute_norm l₁)
        (hsub_dual l₁ _ _ (hv_mem l₁) (hw_mem l₁)) (hsub_dual l₂ _ _ hboth.1 hboth.2))
    · intro p hp ⟨h1, h2⟩
      exact hne (htype_unique_z l₁ l₂ (p.1 - p.2) (hP_diff_norm n p hp) h1 h2)
  -- For contraction `U`: `P_ac n` = all acute pairs in `A n × A n` that occur in SOME layer of `D`!
  let P_ac : ℕ → Finset (E2 × E2) := fun n =>
    (A n ×ˢ A n).filter (fun p => ‖p.2 - p.1‖ ^ 2 = z ∧ ∃ l : D.Layer, p.1 ∈ DualLattice2 (D.basis l) ∧ p.2 ∈ DualLattice2 (D.basis l))
  have hPac_sub : ∀ n, ∀ p ∈ P_ac n, p.1 ∈ A n ∧ p.2 ∈ A n ∧ p.2 - p.1 ≠ 0 ∧ ‖p.2 - p.1‖ ^ 2 = z ∧
      ∀ l : D.Layer, starRingEnd ℂ (indMark D p.1 l) * indMark D p.2 l = indMark D (p.2 - p.1) l := by
    intro n p hp
    have ⟨hpAA, hz_p, l₀, hl₀1, hl₀2⟩ := Finset.mem_filter.mp hp
    have ⟨hp1, hp2⟩ := Finset.mem_product.mp hpAA
    have hne : p.2 - p.1 ≠ 0 := fun h0 => by rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hz_p; linarith
    refine ⟨hp1, hp2, hne, hz_p, fun l => ?_⟩
    have hiff : p.2 - p.1 ∈ DualLattice2 (D.basis l) ↔ (p.1 ∈ DualLattice2 (D.basis l) ∧ p.2 ∈ DualLattice2 (D.basis l)) := by
      constructor
      · intro hdl
        have hd0 : p.2 - p.1 ∈ DualLattice2 (D.basis l₀) := hsub_dual l₀ p.2 p.1 hl₀2 hl₀1
        rw [htype_unique_z l l₀ (p.2 - p.1) hz_p hdl hd0]; exact ⟨hl₀1, hl₀2⟩
      · rintro ⟨h1, h2⟩; exact hsub_dual l p.2 p.1 h2 h1
    dsimp [indMark]
    by_cases hm : p.2 - p.1 ∈ DualLattice2 (D.basis l)
    · have ⟨h1, h2⟩ := hiff.mp hm
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hm, mul_comm, layerMark_mul_conj]
    · rw [ite_eq_right hm]
      by_cases h1 : p.1 ∈ DualLattice2 (D.basis l)
      · have h2 : p.2 ∉ DualLattice2 (D.basis l) := fun h => hm (hiff.mpr ⟨h1, h⟩)
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, map_zero, zero_mul]
  have hPac_iff : ∀ n l, ∀ p ∈ P_ac n, (p.1 ∈ DualLattice2 (D.basis l) ∧ p.2 ∈ DualLattice2 (D.basis l)) ↔
      (p = (vL l, wL l) ∨ p = (wL l, vL l) ∨ p = (-vL l, -wL l) ∨ p = (-wL l, -vL l)) := by
    intro n l p hp
    rcases p with ⟨a, b⟩
    have ⟨hpAA, hz_p, _⟩ := Finset.mem_filter.mp hp
    have ⟨hp1, hp2⟩ := Finset.mem_product.mp hpAA
    have hna : ‖a‖ ^ 2 = x := hA_norm n a hp1
    have hnb : ‖b‖ ^ 2 = x := hA_norm n b hp2
    have hip : ⟪a, b⟫_ℝ = c_ip := by
      have hsq : ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - 2 * ⟪b, a⟫_ℝ + ‖a‖ ^ 2 := norm_sub_sq_real b a
      rw [real_inner_comm] at hsq; linarith only [hsq, hz_p, hna, hnb, hcip_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases (hacute_iff l a b).mp ⟨h1, h2, hna, hnb, hip⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (h | h | h | h) <;> cases h
      · exact ⟨hv_mem l, hw_mem l⟩
      · exact ⟨hw_mem l, hv_mem l⟩
      · exact ⟨(hneg_dual l _).mpr (hv_mem l), (hneg_dual l _).mpr (hw_mem l)⟩
      · exact ⟨(hneg_dual l _).mpr (hw_mem l), (hneg_dual l _).mpr (hv_mem l)⟩
  have hPac_cover : ∀ n l, ∀ a ∈ A n, ∀ b ∈ A n,
      (a = vL l ∧ b = wL l ∨ a = wL l ∧ b = vL l ∨ a = -vL l ∧ b = -wL l ∨ a = -wL l ∧ b = -vL l) →
      (a, b) ∈ P_ac n := fun n l a ha b hb h4' => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ?_, l, ?_⟩
    · rcases h4' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [norm_sub_rev]; exact hacute_norm l
      · exact hacute_norm l
      · have : -wL l - -vL l = vL l - wL l := by abel
        rw [this]; exact hacute_norm l
      · have : -vL l - -wL l = -(vL l - wL l) := by abel
        rw [this, norm_neg]; exact hacute_norm l
    · have h := (hacute_iff l a b).mpr h4'; exact ⟨h.1, h.2.1⟩
  -- Step 3: Build joint subsequential Radon vague limit `(η, ζ)`!
  let ρ₁ : ℕ → E2 → ℝ := fun n ξ =>
    (4 * Z n)⁻¹ * ∑ p ∈ P n, ‖∑ l ∈ B n, (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
  have hρ₁_cont : ∀ n, Continuous (ρ₁ n) := fun n =>
    continuous_const.mul (continuous_sum_finset (P n) fun p _ =>
      (continuous_sum_finset (B n) fun l _ => continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)
  have hρ₁_nn : ∀ n ξ, 0 ≤ ρ₁ n ξ := fun n ξ =>
    mul_nonneg (inv_nonneg.mpr (by linarith [hZ_pos n])) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hbdd2 : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Fin 2) (n : ℕ),
      ∫ ξ in Metric.closedBall (0 : E2) (r : ℝ), (![ρ₀, ρ₁] j n) ξ ≤ C := fun r => by
    obtain ⟨C0, hC0_nn, hC0⟩ := aggregated_local_L1_bound td A B (indMark D) hA_mult_sq hZ_pos (fun _ => rfl) r
    obtain ⟨C1, hC1_nn, hC1⟩ := aggregated_local_L1_bound td P B (fun p => indMark D (p.1 - p.2)) hP_mult_sq hZ_pos (fun _ => rfl) r
    refine ⟨max C0 C1, le_trans hC0_nn (le_max_left _ _), fun j n => ?_⟩
    fin_cases j
    · exact (hC0 n).trans (le_max_left _ _)
    · exact (hC1 n).trans (le_max_right _ _)
  obtain ⟨φ, ηF, hφ_mono, hηF_fin, hηF_vague⟩ :=
    exists_radon_vague_limit_fin (m := 2) ![ρ₀, ρ₁]
      (fun j n => by fin_cases j <;> [exact hρ₀_cont n; exact hρ₁_cont n])
      (fun j n ξ => by fin_cases j <;> [exact hρ₀_nn n ξ; exact hρ₁_nn n ξ]) hbdd2
  let η : Measure E2 := ηF 0
  let ζ : Measure E2 := ηF 1
  haveI : IsFiniteMeasureOnCompacts η := hηF_fin 0
  haveI : IsFiniteMeasureOnCompacts ζ := hηF_fin 1
  have hη_vague : ∀ f : E2 → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun k => (4 * Z (φ k))⁻¹ * ∫ ξ : E2, f ξ *
        ∑ a ∈ A (φ k), ‖∑ l ∈ B (φ k), (layerWeight D l : ℂ) * indMark D a l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, f ξ ∂η)) := fun f hf_c hf_s => by
    refine (hηF_vague 0 f hf_c hf_s).congr fun k => ?_
    dsimp only [Matrix.cons_val_zero, ρ₀]; rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  have hζ_vague : ∀ f : E2 → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun k => (4 * Z (φ k))⁻¹ * ∫ ξ : E2, f ξ *
        ∑ p ∈ P (φ k), ‖∑ l ∈ B (φ k), (layerWeight D l : ℂ) * indMark D (p.1 - p.2) l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, f ξ ∂ζ)) := fun f hf_c hf_s => by
    refine (hηF_vague 1 f hf_c hf_s).congr fun k => ?_
    dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, ρ₁]; rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  -- Verify gaps, Bessel bounds, Inequalities (1), (2), (3), and Joint Bessel on `(η, ζ)`!
  have hη_gap : η (Metric.ball (0 : E2) h) = 0 := by
    have hrad : Real.sqrt (max 0 (1 - (Real.sqrt x) ^ 2)) = h := by
      rw [Real.sq_sqrt hx_pos.le, max_eq_right (by linarith)]
    rw [← hrad]
    exact aggregated_gap_vague_zero td (fun k => A (φ k)) id
      (fun k a ha => hA_ne (φ k) a ha)
      (fun k a ha => by
        dsimp only [id]
        have hsq : ‖a‖ ^ 2 = (Real.sqrt x) ^ 2 := by rw [hA_norm (φ k) a ha, Real.sq_sqrt hx_pos.le]
        nlinarith only [hsq, norm_nonneg a, Real.sqrt_nonneg x])
      (fun k l => hA_mult_all (φ k) l) (fun k => hZ_pos (φ k)) (fun _ => rfl)
      (fun w hw => (hFolner w hw).comp hφ_mono.tendsto_atTop) hη_vague
  have hζ_gap : ζ (Metric.ball (0 : E2) e) = 0 := by
    have hrad : Real.sqrt (max 0 (1 - (Real.sqrt z) ^ 2)) = e := by
      rw [Real.sq_sqrt (by linarith only [hx_pos, hxz] : 0 ≤ z)]
    rw [← hrad]
    exact aggregated_gap_vague_zero td (fun k => P (φ k)) (fun p => p.1 - p.2)
      (fun k p hp => hP_diff_ne (φ k) p hp)
      (fun k p hp => by
        have hsq : ‖p.1 - p.2‖ ^ 2 = (Real.sqrt z) ^ 2 := by
          rw [hP_diff_norm (φ k) p hp, Real.sq_sqrt (by linarith only [hx_pos, hxz])]
        nlinarith only [hsq, norm_nonneg (p.1 - p.2), Real.sqrt_nonneg z])
      (fun k l => hP_mult_all (φ k) l) (fun k => hZ_pos (φ k)) (fun _ => rfl)
      (fun w hw => (hFolner w hw).comp hφ_mono.tendsto_atTop) hζ_vague
  have hη_ball : ∀ c : E2, η (Metric.ball c (1 / 2)) ≤ 1 := fun c =>
    agg_open_bessel_of_vague td (fun k => A (φ k)) (fun k => B (φ k)) (indMark D)
      (fun k => hA_mult_sq (φ k)) (fun k => hZ_pos (φ k)) (fun _ => rfl) hη_vague Metric.isOpen_ball
      (fun a ha b hb => by
        rw [Metric.mem_ball, dist_eq_norm] at ha hb
        have htri := norm_sub_le (a - c) (b - c); have heq : (a - c) - (b - c) = a - b := by abel
        rw [heq] at htri; linarith)
  have hζ_ball : ∀ c : E2, ζ (Metric.ball c (1 / 2)) ≤ 1 := fun c =>
    agg_open_bessel_of_vague td (fun k => P (φ k)) (fun k => B (φ k)) (fun p => indMark D (p.1 - p.2))
      (fun k => hP_mult_sq (φ k)) (fun k => hZ_pos (φ k)) (fun _ => rfl) hζ_vague Metric.isOpen_ball
      (fun a ha b hb => by
        rw [Metric.mem_ball, dist_eq_norm] at ha hb
        have htri := norm_sub_le (a - c) (b - c); have heq : (a - c) - (b - c) = a - b := by abel
        rw [heq] at htri; linarith)
  have hineq1 := agg_ineq1_scalar_lens td hu_pos hw_const (fun k => A (φ k)) (fun k => B (φ k))
    (fun k => hA_mult4 (φ k)) (fun k => hZ_pos (φ k)) (fun _ => rfl) hη_vague
  have hgain1 : Real.pi / 4 + gainL (1 / 2) h ≤ u := by
    have h1 := integral_diskOverlap_le_gainL (s := 1 / 2) (by norm_num) le_rfl hh_gt_half.le hη_gap hη_ball
    have h2 : Real.pi * (1 / 2 : ℝ) ^ 2 = Real.pi / 4 := by ring
    linarith
  have hlens1 : Real.pi / 2 - lensRatio h ≤ u := by
    rw [gainL_half_eq_lensRatio hh_gt_half.le hh_lt1] at hgain1; linarith
  have hineq2 : ∀ s : ℝ, 0 ≤ s → 2 * s ≤ e → Real.pi / 4 + gainL s h + gainL s h ≤ u := by
    intro s hs_nn h2se
    by_cases hs0 : s = 0
    · subst hs0
      have hg0 : gainL 0 h = 0 := by unfold gainL; simp
      rw [hg0]; linarith [hu_gt_pi4]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
      have hs_half : s < 1 / 2 := by
        have he_lt1 : e < 1 := by nlinarith [he_sq, he_pos, hx_lo, hxz]
        linarith
      have h2_raw := agg_ineq2_contraction td hu_pos hw_const (fun k => B (φ k)) (fun k => A (φ k))
        vL wL hv_mem hw_mem h4dist (fun k l a ha hD => (hshort_iff l a).mp ⟨hD, hA_norm (φ k) a ha⟩)
        (fun k => hA_mult4 (φ k)) (fun k => P_ac (φ k)) (fun k => hPac_sub (φ k)) (fun k => hPac_iff (φ k))
        (fun k => hPac_cover (φ k)) (fun k => hZ_pos (φ k)) (fun _ => rfl) hη_vague hs_pos hs_half h2se
      have hgain_s := integral_diskOverlap_le_gainL hs_pos hs_half.le hh_gt_half.le hη_gap hη_ball
      linarith
  have hineq3 : ∀ s : ℝ, 0 < s → s ≤ h - 1 / 2 →
      2 * (Real.pi * s ^ 2) ^ 2 / (u - Real.pi / 4) - Real.pi * s ^ 2 ≤ ∫ ξ : E2, diskOverlap s s ‖ξ‖ ∂ζ :=
    fun s hs0 hs_le => agg_ineq3_second_moment td hu_pos hu_gt_pi4 hw_const
      (fun k => B (φ k)) (fun k => A (φ k)) (fun k => P (φ k)) vL wL hv_mem hw_mem h4dist
      (fun k => hA_iff (φ k)) (fun k => hA_has4 (φ k)) (fun k => hA_mult4 (φ k))
      (fun k l hl p hp => hP_iff_all (φ k) l p hp) (fun k => hP_has4 (φ k))
      (fun k => hdiff_share (φ k)) hneg_dual (fun k => hZ_pos (φ k)) (fun _ => rfl)
      hη_gap hη_vague hζ_vague hh_lt1 hs0 hs_le
  have hjoint : ∀ E F : Set E2, IsOpen E → IsOpen F →
      (∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ 1) → (∀ x ∈ F, ∀ y ∈ F, ‖x - y‖ ≤ 1) →
      (∀ ξ ∈ E, ∀ s ∈ F, ‖ξ - s‖ < h) → η E + ζ F ≤ 1 := by
    intro E F hE hF hdE hdF hdist
    have hP_partner : ∀ k, ∀ p ∈ P (φ k), p.1 ∈ A (φ k) ∧
        (p.2 = partnerPlus c_ip x p.1 ∨ p.2 = partnerMinus c_ip x p.1) ∧
        ∀ l : D.Layer, indMark D p.1 l * starRingEnd ℂ (indMark D p.2 l) = indMark D (p.1 - p.2) l := by
      intro k p hp
      obtain ⟨l₀, hl₀B, hl₀⟩ := Finset.mem_biUnion.mp hp
      simp only [acute4, Finset.mem_insert, Finset.mem_singleton] at hl₀
      have h1A : p.1 ∈ A (φ k) := by
        have ⟨hv, hnv, hw, hnw⟩ := hA_has4 (φ k) l₀ hl₀B
        rcases hl₀ with rfl | rfl | rfl | rfl <;> assumption
      have hac := (hacute_iff l₀ p.1 p.2).mpr (by rcases hl₀ with rfl | rfl | rfl | rfl <;> simp)
      exact ⟨h1A, (partner_iff hx_pos hcip_pos hcip_lt_x hac.2.2.1).mp ⟨hac.2.2.2.1, hac.2.2.2.2⟩,
        hP_indMark (φ k) p hp⟩
    exact agg_joint_bessel_open td hx_pos (fun k => B (φ k)) (fun k => A (φ k)) (fun k => P (φ k))
      (fun k => hA_norm (φ k)) (fun k => hA_mult4 (φ k)) hP_partner hpart_props
      (fun k => hZ_pos (φ k)) (fun _ => rfl) hη_vague hζ_vague hE hF hdE hdF
      (by rw [max_eq_right (by linarith)]; exact hdist)
  -- Helper for `∫ diskOverlap s s ‖ξ‖ ∂ζ ≤ ζ.real (ball 0 (2*s)) * diskOverlap s s e`:
  have hζ_overlap_le : ∀ s : ℝ, 0 < s →
      ∫ ξ : E2, diskOverlap s s ‖ξ‖ ∂ζ ≤ ζ.real (Metric.ball (0 : E2) (2 * s)) * diskOverlap s s e := by
    intro s hs0
    have hae_e : ∀ᵐ ξ : E2 ∂ζ, e ≤ ‖ξ‖ := by
      rw [ae_iff]
      have : {ξ : E2 | ¬ e ≤ ‖ξ‖} = Metric.ball (0 : E2) e := by ext ξ; simp [Metric.mem_ball, dist_zero_right]
      rw [this]; exact hζ_gap
    have hae_le : ∀ᵐ ξ : E2 ∂ζ, diskOverlap s s ‖ξ‖ ≤
        (Metric.ball (0 : E2) (2 * s)).indicator (fun _ => diskOverlap s s e) ξ := by
      filter_upwards [hae_e] with ξ hξ
      by_cases h2s : ‖ξ‖ < 2 * s
      · rw [Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_zero_right] using h2s)]
        exact diskOverlap_diag_antitone hs0 he_pos.le (norm_nonneg ξ) hξ
      · push Not at h2s
        rw [Set.indicator_of_notMem (by simpa [Metric.mem_ball, dist_zero_right] using not_lt.mpr h2s)]
        unfold diskOverlap; rw [ite_eq_left (Or.inr (Or.inr (by linarith)))]
    have hint_ind : Integrable ((Metric.ball (0 : E2) (2 * s)).indicator (fun _ => diskOverlap s s e)) ζ :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (integrableOn_const (hs := measure_ball_lt_top.ne))
    calc ∫ ξ : E2, diskOverlap s s ‖ξ‖ ∂ζ
        ≤ ∫ ξ : E2, (Metric.ball (0 : E2) (2 * s)).indicator (fun _ => diskOverlap s s e) ξ ∂ζ :=
          integral_mono_ae (integrable_diskOverlap ζ) hint_ind hae_le
      _ = ζ.real (Metric.ball (0 : E2) (2 * s)) * diskOverlap s s e := by
          rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul]
  -- Step 4: Case C (`e ≤ 0.30`) -> Contradiction via `partIV_caseC_contra`!
  have hCaseC : e ≤ 30 / 100 → False := fun he_hi =>
    partIV_caseC_contra hx_lo hxz hz_le hu_lo.le hu_hi hu_gt_pi4 hdet hh_def he_def
      hh_gt_half hh_lt_inv_sqrt2 hh_lt1 he_pos he_hi hη_gap hζ_gap hη_ball hjoint
      hineq1 hlens1 hineq3 hζ_overlap_le
  -- Step 5: Case A (`2 * (h - 1/2) ≤ e`) vs Case B (`0.30 < e < 2 * (h - 1/2)`)!
  by_cases hCaseA : 2 * (h - 1 / 2) ≤ e
  · have hbox3 : Real.pi / 4 + Real.pi * (max 0 (h - 1 / 2)) ^ 2 + Real.pi * (max 0 (h - 1 / 2)) ^ 2 -
        diskOverlap (max 0 (h - 1 / 2)) (max 0 (h - 1 / 2)) e ≤ u := by
      have hm : max (0 : ℝ) (h - 1 / 2) = h - 1 / 2 := max_eq_right (by linarith only [hh_gt_half])
      rw [hm]
      have hdo0 : diskOverlap (h - 1 / 2) (h - 1 / 2) e = 0 := by
        unfold diskOverlap; rw [ite_eq_left (Or.inr (Or.inr (by linarith only [hCaseA])))]
      have hgl_s : gainL (h - 1 / 2) h = Real.pi * (h - 1 / 2) ^ 2 := by
        unfold gainL
        rw [ite_eq_right (by push Not; exact ⟨by linarith only [hh_gt_half], hh_gt_half.le⟩),
            ite_eq_left (by linarith only)]
      have h2 := hineq2 (h - 1 / 2) (by linarith only [hh_gt_half]) hCaseA
      rw [hgl_s] at h2; rw [hdo0]; linarith only [h2]
    have hbox := hY.partIV_VI_boxes x x z u hx_lo.le le_rfl hxz.le (by linarith only [hz_le])
      hu_lo.le hu_hi (by convert hdet using 1; ring) hgain1 hineq2 hbox3
    rcases hbox with ⟨hx23, _, hz23⟩ | ⟨_, hz15⟩
    · linarith only [hxz, hx23, hz23]
    · have he_le25 : e ≤ 30 / 100 := by
        have hsq : e ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [he_sq]; linarith only [hz15]
        nlinarith only [hsq, he_pos]
      exact hCaseC he_le25
  · push Not at hCaseA
    by_cases he30 : e ≤ 30 / 100
    · exact hCaseC he30
    · push Not at he30
      have hinter := PartIVIntermediate.partIV_intermediate_contra x z u hx_lo hxz hz_le hu_lo.le hu_hi
        hdet (by rw [← he_def]; exact he30.le) (by rw [← hh_def, ← he_def]; exact hCaseA)
      rw [← hh_def, ← he_def] at hinter
      obtain ⟨hs0, hs_le, h2s_lt, hcontra⟩ := hinter
      set s := min (20 / 100 : ℝ) (h - 1 / 2)
      have h3 := hineq3 s hs0 hs_le
      have hov := hζ_overlap_le s hs0
      have hζ_le1 : ζ.real (Metric.ball (0 : E2) (2 * s)) ≤ 1 := by
        have hsub : ζ (Metric.ball (0 : E2) (2 * s)) ≤ 1 :=
          (measure_mono (Metric.ball_subset_ball h2s_lt.le)).trans (hζ_ball 0)
        rw [Measure.real_def]
        exact (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hsub))
      have hprod : ζ.real (Metric.ball (0 : E2) (2 * s)) * diskOverlap s s e ≤ diskOverlap s s e := by
        have h1 := mul_le_mul_of_nonneg_right hζ_le1 (diskOverlap_nonneg s s e); linarith only [h1]
      linarith only [h3, hov, hprod, hcontra]

end RotationsPlanar.PartIVTraces
