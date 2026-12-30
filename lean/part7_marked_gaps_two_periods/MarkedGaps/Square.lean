-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace MarkedGaps.Square

open Real

/-!
# Part V. The scalar argument for the square endpoint

Version 1.20. The two branches use different estimates to control separation.

`bounds_four` derives both bounds on `T` and the bound on `δ` from the determinant
and the one-mark estimate. For `e > 0`, `mass_upper` gives the contradiction to (5).
The main theorem is `square_endpoint`.
-/

def L (r : ℝ) : ℝ := π / 2 - π * r * √(1 - r ^ 2) / (2 * arccos r)

def h (x : ℝ) : ℝ := √(1 - x)

def e (z : ℝ) : ℝ := √(max 0 (1 - z))

def T (x y : ℝ) : ℝ := (x - 1 / 2) + (y - 1 / 2)

def H (x z : ℝ) : ℝ := h x + 0.23 * e z

def δ (x u : ℝ) : ℝ := L (h x) - (π / 2 - u)

/-- Additional diffraction bounds for positive separation. The application takes
`m` from the open disk of radius 0.40 and `I` from the integral of G below H. -/
def DiffractionBounds (x y z u : ℝ) : Prop :=
  0 < e z → e z ≤ 1 / 4 → 0.70 < h x → 0.70 < h y →
  e z ^ 4 / 2 ≤ T x y → T x y ≤ 2.35 * e z ^ 4 → H x z < 0.765 →
    ∃ m I : ℝ, 0.29 ≤ m ∧ 0.26 / π * m ≤ 1 - I ∧
      (L (h x) - L (H x z)) * (1 - I) ≤ δ x u

/-- The ordinary marked density bound is exactly nonnegativity of the slack. -/
theorem slack_nonneg_iff (x u : ℝ) :
    0 ≤ δ x u ↔ π * h x * √(1 - h x ^ 2) / (2 * arccos (h x)) ≤ u := by
  unfold δ L
  constructor <;> intro ht <;> linarith

open MeasureTheory in
/-- Part V (5) for a three-projection integral. The overlap is bounded by
the disk area on the open disk `S` and vanishes off it. The lower bound on
the integral itself forces integrability. -/
theorem mass_lower_of_projection {α : Type*} [MeasurableSpace α] {η : Measure α}
    {S : Set α} {F : α → ℝ} {u : ℝ} (hu : u ≤ 1)
    (hS : MeasurableSet S) (hfin : η S ≠ ⊤)
    (hcap : ∀ t ∈ S, F t ≤ π * 0.20 ^ 2) (hoff : ∀ t ∉ S, F t = 0)
    (hproj : π * ((1 / 2) ^ 2 + 0.20 ^ 2 + 0.20 ^ 2) - (∫ t, F t ∂η) ≤ u) :
    (0.33 * π - 1) / (0.04 * π) ≤ η.real S := by
  have hint : Integrable F η := by
    by_contra hf
    rw [integral_undef hf] at hproj
    linarith only [hu, hproj, pi_gt_d2]
  have hle : F ≤ S.indicator (fun _ => π * 0.20 ^ 2) := by
    intro t
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht]
      exact hcap t ht
    · rw [Set.indicator_of_notMem ht, hoff t ht]
  have hi := integral_mono hint ((integrableOn_const hfin).integrable_indicator hS) hle
  rw [integral_indicator_const _ hS, smul_eq_mul] at hi
  rw [div_le_iff₀ (by positivity)]
  linarith only [hu, hproj, hi]

/-- The numerical comparison in (5). -/
theorem mass_lower {m : ℝ} (hm : (0.33 * π - 1) / (0.04 * π) ≤ m) : 0.29 < m := by
  refine lt_of_lt_of_le ?_ hm
  rw [lt_div_iff₀ (by positivity)]
  linarith [pi_gt_d4]

/-! ### The one-mark estimate near the square -/

/-- On the small interval, the derivative of arcsin is at most 1.001. -/
theorem arcsin_deriv_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 0.04) :
    deriv arcsin t ≤ 1.001 := by
  rw [(hasDerivAt_arcsin (x := t) (by linarith) (by linarith)).deriv]
  have hs : 0.9991 ≤ √(1 - t ^ 2) := le_sqrt_of_sq_le (by nlinarith)
  rw [div_le_iff₀ (by linarith : 0 < √(1 - t ^ 2))]
  linarith

theorem arcsin_bound {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.02) :
    arcsin (2 * a) ≤ 2.002 * a := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have h2 : 0 < 2 * a := by positivity
  have hd : ∀ t ∈ Set.Ioo 0 (2 * a), HasDerivAt arcsin (deriv arcsin t) t := by
    rintro t ⟨ht, ht'⟩
    exact (hasDerivAt_arcsin (x := t) (by linarith) (by linarith)).differentiableAt.hasDerivAt
  obtain ⟨t, ⟨ht, ht'⟩, heq⟩ := exists_hasDerivAt_eq_slope arcsin (deriv arcsin) h2
    continuous_arcsin.continuousOn hd
  have hb := arcsin_deriv_bound ht.le (by linarith)
  rw [heq, arcsin_zero, sub_zero, sub_zero, div_le_iff₀ h2] at hb
  linarith

theorem sqrt_bound {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.02) :
    1 - 2.001 * a ^ 2 ≤ √(1 - 4 * a ^ 2) := by
  have ha2 : a ^ 2 ≤ 0.0004 := by nlinarith
  apply le_sqrt_of_sq_le
  nlinarith only [mul_le_mul_of_nonneg_right ha2 (sq_nonneg a), sq_nonneg a]

private theorem twice_arccos {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    2 * arccos r = π / 2 + arcsin (1 - 2 * r ^ 2) := by
  have hθ := arccos_nonneg r
  have hθ' := arccos_le_pi_div_two.mpr hr
  have heq : 2 * arccos r = arccos (-(1 - 2 * r ^ 2)) := by
    symm
    refine arccos_eq_of_eq_cos (by linarith) (by linarith) ?_
    rw [cos_two_mul, cos_arccos (by linarith) hr']
    ring
  rw [heq, arccos_neg, arccos_eq_pi_div_two_sub_arcsin]
  ring

theorem density_formula {x : ℝ} (hx : 1 / 2 ≤ x) (hx' : x ≤ 0.52) :
    π / 2 - L (h x) =
      √(1 - 4 * (x - 1 / 2) ^ 2) / (1 + 2 / π * arcsin (2 * (x - 1 / 2))) := by
  have hr : 0 ≤ h x := sqrt_nonneg _
  have hr' : h x < 1 := (sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by linarith)
  have hr2 : h x ^ 2 = 1 - x := sq_sqrt (by linarith)
  have hθ : 2 * arccos (h x) = π / 2 + arcsin (2 * (x - 1 / 2)) := by
    rw [twice_arccos hr hr'.le, hr2, show 1 - 2 * (1 - x) = 2 * (x - 1 / 2) by ring]
  have hnum : √(1 - 4 * (x - 1 / 2) ^ 2) = 2 * h x * √(1 - h x ^ 2) := by
    have hsq : (2 * h x * √(1 - h x ^ 2)) ^ 2 = 1 - 4 * (x - 1 / 2) ^ 2 := by
      rw [mul_pow, mul_pow, sq_sqrt (by linarith : 0 ≤ 1 - h x ^ 2), hr2]
      ring
    rw [← hsq, sqrt_sq (by positivity)]
  have hs : 0 ≤ arcsin (2 * (x - 1 / 2)) := arcsin_nonneg.mpr (by linarith)
  unfold L
  rw [sub_sub_cancel, hθ, hnum]
  field_simp

/-- Linear lower bound for the marked density on the entire initial square box. -/
theorem density_lower {x : ℝ} (hx : 1 / 2 ≤ x) (hx' : x ≤ 0.52) :
    1 - 1.32 * (x - 1 / 2) ≤ π / 2 - L (h x) := by
  rw [density_formula hx hx']
  set a := x - 1 / 2
  have ha : 0 ≤ a := by unfold a; linarith
  have ha' : a ≤ 0.02 := by unfold a; linarith
  have hs : 0 ≤ arcsin (2 * a) := arcsin_nonneg.mpr (by positivity)
  have hu : 2 / π * arcsin (2 * a) ≤ 1.276 * a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos]
    linarith only [ha, arcsin_bound ha ha', mul_le_mul_of_nonneg_right pi_gt_d2.le ha]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (1 - 1.32 * a) * (1 + 1.276 * a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ 1 - 2.001 * a ^ 2 := by nlinarith
    _ ≤ _ := sqrt_bound ha ha'

/-! ### Slope of the overlap ratio -/

/-- The derivative, expressed directly in the radius and its complementary height. -/
theorem hasDerivAt_L {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    HasDerivAt L
      (-(π * ((1 - 2 * r ^ 2) * arccos r + r * √(1 - r ^ 2)) /
        (2 * √(1 - r ^ 2) * arccos r ^ 2))) r := by
  have hpos : 0 < 1 - r ^ 2 := by nlinarith
  have hs := sqrt_pos.mpr hpos
  have hθ := arccos_pos.mpr hr'
  have hroot := (((hasDerivAt_id' r).fun_pow 2).const_sub 1).sqrt hpos.ne'
  have hnum := ((hasDerivAt_id' r).const_mul π).fun_mul hroot
  have hden := (hasDerivAt_arccos (x := r) (by linarith) hr'.ne).const_mul 2
  unfold L
  convert (hnum.fun_div hden (by positivity)).const_sub (π / 2) using 1
  norm_num
  field_simp
  rw [sq_sqrt hpos.le]
  ring

private theorem arccos_upper {r : ℝ} (hr : 0.70 ≤ r) : arccos r < 0.8 := by
  refine lt_of_le_of_lt (arccos_le_arccos hr) ?_
  have hθ := twice_arccos (r := 0.70) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 2 * 0.70 ^ 2 = 2 * 0.01 by norm_num] at hθ
  linarith [arcsin_bound (a := 0.01) (by norm_num) (by norm_num), pi_lt_d2]

private theorem radius_product_lower {r : ℝ} (hr : 0.70 ≤ r) (hr' : r ≤ 0.765) :
    0.49 ≤ r * √(1 - r ^ 2) := by
  have h1 : 0.49 ≤ r ^ 2 := by nlinarith
  have h2 : r ^ 2 ≤ 0.5853 := by nlinarith
  have hsq : 0.49 ^ 2 ≤ (r * √(1 - r ^ 2)) ^ 2 := by
    rw [mul_pow, sq_sqrt (by linarith : 0 ≤ 1 - r ^ 2)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2), h2]
  have hr0 : 0 ≤ r := by linarith
  nlinarith only [hsq, show 0 ≤ r * √(1 - r ^ 2) by positivity]

/-- Uniform derivative bound for all radii needed in the angular test. -/
theorem deriv_L_bound {r : ℝ} (hr : 0.70 ≤ r) (hr' : r ≤ 0.765) :
    1.2 < -deriv L r := by
  have hθ : 0 < arccos r := arccos_pos.mpr (by linarith)
  have hθ' := arccos_upper hr
  have hs : 0 < √(1 - r ^ 2) := sqrt_pos.mpr (by nlinarith)
  have hs' : √(1 - r ^ 2) ≤ 0.715 := (sqrt_le_left (by norm_num)).mpr (by nlinarith)
  -- Bound the numerator in the radius variable, using 0.49 - 0.171 * 0.8.
  have hn : 0.3532 ≤ (1 - 2 * r ^ 2) * arccos r + r * √(1 - r ^ 2) := by
    have hl : -0.171 ≤ 1 - 2 * r ^ 2 := by nlinarith
    linarith only [radius_product_lower hr hr', mul_le_mul_of_nonneg_right hl hθ.le, hθ']
  have hd : 2 * √(1 - r ^ 2) * arccos r ^ 2 ≤ 2 * 0.715 * 0.8 ^ 2 := by
    gcongr
  rw [(hasDerivAt_L (r := r) (by linarith) (by linarith)).deriv, neg_neg,
    lt_div_iff₀ (by positivity)]
  linarith only [hd, mul_le_mul pi_gt_d2.le hn (by norm_num) pi_pos.le]

theorem L_drop {r s : ℝ} (hr : 0.70 ≤ r) (hrs : r < s) (hs : s ≤ 0.765) :
    1.2 * (s - r) < L r - L s := by
  have hd : ∀ t ∈ Set.Icc r s, HasDerivAt L (deriv L t) t := by
    rintro t ⟨ht, ht'⟩
    exact (hasDerivAt_L (r := t) (by linarith) (by linarith)).differentiableAt.hasDerivAt
  have hc : ContinuousOn L (Set.Icc r s) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ⟨ht, ht'⟩, heq⟩ := exists_hasDerivAt_eq_slope L (deriv L) hrs hc
    (fun t ht => hd t ⟨ht.1.le, ht.2.le⟩)
  have hb := deriv_L_bound (hr.trans ht.le) (ht'.le.trans hs)
  rw [heq, ← neg_div, lt_div_iff₀ (sub_pos.mpr hrs)] at hb
  linarith

/-! ### Determinant and the size of the slack -/

theorem e_sq (z : ℝ) : e z ^ 2 = max 0 (1 - z) :=
  sq_sqrt (le_max_left _ _)

theorem e_le_quarter {z : ℝ} (hz : 15 / 16 ≤ z) : e z ≤ 1 / 4 := by
  apply (sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr
  exact max_le (by norm_num) (by linarith)

private theorem T_nonneg {x y : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y) : 0 ≤ T x y := by
  unfold T
  linarith

private theorem det_ge_one {x y z u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (hD : 4 * x * y - (x + y - z) ^ 2 = 1 / u ^ 2) :
    1 ≤ 4 * x * y - (x + y - z) ^ 2 := by
  rw [hD, le_div_iff₀ (by positivity)]
  nlinarith

private theorem density_loss {x y z u : ℝ}
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 0.52)
    (hu : 0 < u) (hu1 : u ≤ 1)
    (hD : 4 * x * y - (x + y - z) ^ 2 = 1 / u ^ 2) :
    0.47 * (4 * x * y - (x + y - z) ^ 2 - 1) ≤ 1 - u := by
  let p := 1 / u
  have hp : 1 ≤ p := (le_div_iff₀ hu).mpr (by linarith)
  have hp0 : 0 < p := by linarith
  have hp2 : p ^ 2 = 4 * x * y - (x + y - z) ^ 2 := by
    rw [hD]
    unfold p
    rw [div_pow, one_pow]
  have hp' : p ≤ 1.04 := by
    have hprod : x * y ≤ 0.52 * 0.52 :=
      mul_le_mul (hxy.trans hy) hy (by linarith) (by norm_num)
    nlinarith only [hp, hp2, hprod, sq_nonneg (x + y - z)]
  have hcoeff : 0.47 * p * (p + 1) ≤ 1 := by nlinarith
  have hu' : u * p = 1 := by unfold p; field_simp
  rw [← hp2]
  apply le_of_mul_le_mul_right _ hp0
  linarith only [hu', mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.mpr hp)]

private theorem det_lower {x y z : ℝ}
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hzxy : z ≤ x + y) :
    2 * T x y - (T x y + e z ^ 2) ^ 2 ≤ 4 * x * y - (x + y - z) ^ 2 - 1 := by
  have hd : x + y - z ≤ T x y + e z ^ 2 := by
    unfold T
    rw [e_sq]
    linarith [le_max_right (0 : ℝ) (1 - z)]
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr hzxy) hd 2
  unfold T at *
  linarith only [hs, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (hx.trans hxy))]

/-- The lower bound of (4) also holds when the separation is zero. -/
theorem T_lower {x y z u : ℝ}
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hu : 0 < u) (hu1 : u ≤ 1)
    (hD : 4 * x * y - (x + y - z) ^ 2 = 1 / u ^ 2) :
    e z ^ 4 / 2 ≤ T x y := by
  have ht := T_nonneg hx hxy
  rcases le_total z 1 with hz | hz
  · have he : e z ^ 2 = 1 - z := by rw [e_sq, max_eq_right (sub_nonneg.mpr hz)]
    rw [show e z ^ 4 = (e z ^ 2) ^ 2 by ring, he]
    have hprod := mul_nonneg ht (sub_nonneg.mpr hz)
    unfold T at *
    linarith only [det_ge_one hu hu1 hD, sq_nonneg (x - y), hprod]
  · have he : e z = 0 := by rw [e, max_eq_left (sub_nonpos.mpr hz), sqrt_zero]
    simpa [he] using ht

theorem slack_upper {x y z u : ℝ}
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 0.52)
    (hz : 15 / 16 ≤ z) (hzxy : z ≤ x + y)
    (hu : 0 < u) (hu1 : u ≤ 1)
    (hD : 4 * x * y - (x + y - z) ^ 2 = 1 / u ^ 2) :
    δ x u ≤ 0.47 * e z ^ 4 - 0.20 * T x y := by
  have ht := T_nonneg hx hxy
  have ht' : T x y ≤ 0.04 := by unfold T; linarith
  have ha : x - 1 / 2 ≤ T x y / 2 := by unfold T; linarith
  have he2 : e z ^ 2 ≤ 1 / 16 := by
    rw [e_sq]
    exact max_le (by norm_num) (by linarith)
  calc
    δ x u ≤ 0.66 * T x y - 0.47 * (2 * T x y - (T x y + e z ^ 2) ^ 2) := by
      unfold δ
      linarith only [ha, density_lower hx (hxy.trans hy), det_lower hx hxy hzxy,
        density_loss hx hxy hy hu hu1 hD]
    _ ≤ _ := by
      linarith only [ht, mul_le_mul_of_nonneg_right ht' ht, mul_le_mul_of_nonneg_right he2 ht]

/-- Part V (4), with no positivity assumption on the separation. -/
theorem bounds_four {x y z u : ℝ}
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 0.52)
    (hz : 15 / 16 ≤ z) (hzxy : z ≤ x + y)
    (hu : 0 < u) (hu1 : u ≤ 1)
    (hD : 4 * x * y - (x + y - z) ^ 2 = 1 / u ^ 2) (hδ : 0 ≤ δ x u) :
    e z ^ 4 / 2 ≤ T x y ∧ T x y ≤ 2.35 * e z ^ 4 ∧ δ x u ≤ 0.37 * e z ^ 4 := by
  have hlo := T_lower hx hxy hu hu1 hD
  have hhi := slack_upper hx hxy hy hz hzxy hu hu1 hD
  exact ⟨hlo, by linarith only [hδ, hhi], by linarith only [hlo, hhi]⟩

theorem height_bounds {x y z : ℝ}
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (he : e z ≤ 1 / 4)
    (ht : T x y ≤ 2.35 * e z ^ 4) :
    0.70 < h x ∧ 0.70 < h y ∧ H x z < 0.765 := by
  have he4 := pow_le_pow_left₀ (show 0 ≤ e z from sqrt_nonneg _) he 4
  have hy : y < 0.51 := by
    unfold T at ht
    linarith only [hx, he4, ht]
  have hh : h x < 0.7075 := (sqrt_lt' (by norm_num : (0 : ℝ) < 0.7075)).mpr (by linarith)
  refine ⟨lt_sqrt_of_sq_lt (by linarith), lt_sqrt_of_sq_lt (by linarith), ?_⟩
  unfold H
  linarith

/-! ### Excluding positive separation -/

/-- The quantitative upper bound from (4), (6) and the slack comparison. -/
theorem mass_estimate {x z u m I : ℝ} (he : 0 < e z)
    (hh : 0.70 < h x) (hH : H x z < 0.765) (hd : δ x u ≤ 0.37 * e z ^ 4)
    (hang : 0.26 / π * m ≤ 1 - I)
    (hgap : (L (h x) - L (H x z)) * (1 - I) ≤ δ x u) :
    m ≤ π / 0.26 * (0.37 * e z ^ 4 / (1.2 * (0.23 * e z))) := by
  have hlt : h x < H x z := by unfold H; linarith
  have hdrop := L_drop hh.le hlt hH.le
  have hI : 1 - I ≤ 0.37 * e z ^ 4 / (1.2 * (0.23 * e z)) := by
    rcases le_total (1 - I) 0 with hI | hI
    · exact hI.trans (by positivity)
    rw [le_div_iff₀ (by positivity)]
    rw [H, add_sub_cancel_left] at hdrop
    rw [H] at hgap
    linarith only [mul_le_mul_of_nonneg_right hdrop.le hI, hgap, hd]
  refine le_trans (b := π / 0.26 * (1 - I)) ?_ (mul_le_mul_of_nonneg_left hI (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 0.26)]
  rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at hang
  linarith only [hang]

theorem mass_upper {x z u m I : ℝ} (he : 0 < e z) (he' : e z ≤ 1 / 4)
    (hh : 0.70 < h x) (hH : H x z < 0.765) (hd : δ x u ≤ 0.37 * e z ^ 4)
    (hang : 0.26 / π * m ≤ 1 - I)
    (hgap : (L (h x) - L (H x z)) * (1 - I) ≤ δ x u) : m < 0.26 := by
  refine lt_of_le_of_lt (mass_estimate he hh hH hd hang hgap) ?_
  have he4 : e z ^ 4 ≤ (1 / 4) ^ 3 * e z := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le he' 3) he.le
  rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
  linarith only [he, he4, mul_le_mul_of_nonneg_right pi_lt_d2.le (pow_nonneg he.le 4)]

/-- Both branches use nonnegative one-mark slack. Only the positive-separation
branch uses the additional mass and deficit estimates. -/
theorem square_endpoint {x y z u : ℝ}
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 0.52)
    (hz : 15 / 16 ≤ z) (hzxy : z ≤ x + y)
    (hu : 0 < u) (hu1 : u ≤ 1)
    (hD : 4 * x * y - (x + y - z) ^ 2 = 1 / u ^ 2)
    (hδ : 0 ≤ δ x u) (hb : DiffractionBounds x y z u) :
    x = 1 / 2 ∧ y = 1 / 2 ∧ z = 1 ∧ u = 1 := by
  obtain ⟨ht, ht', hd⟩ := bounds_four hx hxy hy hz hzxy hu hu1 hD hδ
  have he0 : 0 ≤ e z := sqrt_nonneg _
  rcases he0.eq_or_lt with he | he
  · rw [← he] at ht'
    unfold T at ht'
    have hxeq : x = 1 / 2 := by linarith
    have hyeq : y = 1 / 2 := by linarith
    have hzeq : z = 1 := by
      have hle : 1 - z ≤ e z ^ 2 := by rw [e_sq]; exact le_max_right _ _
      rw [← he] at hle
      linarith
    have hueq : u = 1 := by
      rw [hxeq, hyeq, hzeq, eq_div_iff (by positivity)] at hD
      nlinarith
    exact ⟨hxeq, hyeq, hzeq, hueq⟩
  · have he' := e_le_quarter hz
    obtain ⟨hh, hk, hH⟩ := height_bounds hx hxy he' ht'
    obtain ⟨m, I, hm, hang, hgap⟩ := hb he he' hh hk ht ht' hH
    have hm' := mass_upper he he' hh hH hd hang hgap
    linarith only [hm, hm']

end MarkedGaps.Square

