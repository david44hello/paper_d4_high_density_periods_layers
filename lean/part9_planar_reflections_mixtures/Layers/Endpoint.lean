-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace Layers.Endpoint

open Real Set

/-! Estimates for §§2, 4 and 5. Angles are in radians and x, y, z are
squared lengths. The scalar test and sampling inputs are explicit hypotheses. -/

/-- A lower bound on a derivative gives a lower bound on a secant. -/
theorem secant_lower {f : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt f d t ∧ m ≤ d) :
    m * (b - a) ≤ f b - f a := by
  rcases hab.eq_or_lt with h | h
  · simp [h]
  have hf : DifferentiableOn ℝ f (Ioo a b) := by
    intro t ht
    obtain ⟨_, hdt, _⟩ := hd t ht
    exact hdt.differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f h hc hf
  obtain ⟨d, hdt, hm⟩ := hd t ht
  rw [hdt.deriv] at he
  exact (le_div_iff₀ (sub_pos.mpr h)).mp (hm.trans_eq he)

/-- Tangent-line bound for sine on the positive half period. -/
theorem cos_mul_le_sin {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) :
    cos t * t ≤ sin t := by
  have h := secant_lower (f := sin) (m := cos t) ht continuous_sin.continuousOn
    (fun s hs => ⟨_, hasDerivAt_sin s, cos_le_cos_of_nonneg_of_le_pi hs.1.le ht' hs.2.le⟩)
  simpa using h

/-- Works for signed angular errors too. -/
theorem one_sub_cos_le (t : ℝ) : 1 - cos t ≤ t ^ 2 / 2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x := t / 2)) 2
  rw [sq_abs, sq_abs] at hs
  have h := cos_two_mul' (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h
  linarith only [hs, h, sin_sq_add_cos_sq (t / 2)]

/-- The three-vertex loss p. -/
def loss (d₀ d₁ d₂ : ℝ) : ℝ :=
  (1 - cos d₀) + (1 - cos d₁) + (1 - cos d₂)

theorem loss_le (d₀ d₁ d₂ : ℝ) :
    loss d₀ d₁ d₂ ≤ (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) / 2 := by
  unfold loss
  linarith only [one_sub_cos_le d₀, one_sub_cos_le d₁, one_sub_cos_le d₂]

/-! ## The single mark -/

/-- A common estimate for the single gain in §2 and Y, Part V. -/
theorem single_bound_132 {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.078) :
    1 - 1.32 * a ≤ √(1 - 4 * a ^ 2) / (1 + 2 / π * arcsin (2 * a)) := by
  have ha2 : a ^ 2 ≤ 0.078 ^ 2 := pow_le_pow_left₀ ha ha' 2
  have hs : 0 ≤ 1 - 4 * a ^ 2 := by linarith
  have hs1 : 0.987 ≤ √(1 - 4 * a ^ 2) := by
    apply (le_sqrt (by norm_num) hs).mpr
    linarith
  have hs2 : 1 - 2.02 * a ^ 2 ≤ √(1 - 4 * a ^ 2) := by
    have h' := mul_nonneg (sub_nonneg.mpr (show √(1 - 4 * a ^ 2) ≤ 1 from
      sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩))
      (sub_nonneg.mpr hs1)
    linarith only [h', sq_sqrt hs, sq_nonneg a]
  have ht : 0 ≤ arcsin (2 * a) := arcsin_nonneg.mpr (by positivity)
  have hsin := cos_mul_le_sin ht ((arcsin_le_pi_div_two _).trans (by linarith [pi_pos]))
  rw [sin_arcsin (by linarith) (by linarith), cos_arcsin,
    show (2 * a) ^ 2 = 4 * a ^ 2 by ring] at hsin
  have ht' : arcsin (2 * a) ≤ 2.03 * a := by
    linarith only [hsin, mul_le_mul_of_nonneg_right hs1 ht, ha]
  have hpi : 2 / π ≤ 0.637 := (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_d2])
  have hden : 1 + 2 / π * arcsin (2 * a) ≤ 1 + 1.294 * a := by
    linarith only [mul_le_mul_of_nonneg_right hpi ht, ht', ha]
  apply (le_div_iff₀ (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_left hden (show 0 ≤ 1 - 1.32 * a by linarith)).trans ?_
  linarith only [hs2, pow_le_pow_left₀ ha ha' 2,
    mul_le_mul_of_nonneg_right ha' ha, ha]

/-- Z's linear estimate on just the range needed in §2. -/
theorem linear_single_bound {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.078) :
    1 - 1.33 * a ≤ √(1 - 4 * a ^ 2) / (1 + 2 / π * arcsin (2 * a)) :=
  le_trans (by linarith only [ha]) (single_bound_132 ha ha')

/-- D < x using the linear single-label estimate only when x - 1/2 ≤ 0.078. -/
theorem D_lt_x_of_single {u x : ℝ} (hu : √3 / 2 ≤ u) (hx : 1 / 2 < x)
    (single : x - 1 / 2 ≤ 0.078 → 1 - 1.33 * (x - 1 / 2) ≤ u) :
    1 / (2 * u) < x := by
  have hu' : 1.732 ≤ 2 * u := by
    have : 1.732 ≤ √3 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  rw [div_lt_iff₀ (by linarith : 0 < 2 * u)]
  by_contra! h
  have he : x - 1 / 2 ≤ 0.078 := by
    linarith only [h, mul_le_mul_of_nonneg_left hu' (show 0 ≤ x by linarith)]
  linarith only [single he, h,
    mul_lt_mul_of_pos_right (show 1.33 < 2 * u by linarith) (sub_pos.mpr hx)]

/-- Same conclusion directly from the analytic form of the single gain. -/
theorem D_lt_x_of_gain {u x : ℝ} (hu : √3 / 2 ≤ u) (hx : 1 / 2 < x)
    (gain : x - 1 / 2 ≤ 0.078 →
      √(1 - 4 * (x - 1 / 2) ^ 2) / (1 + 2 / π * arcsin (2 * (x - 1 / 2))) ≤ u) :
    1 / (2 * u) < x :=
  D_lt_x_of_single hu hx fun h =>
    (linear_single_bound (sub_nonneg.mpr hx.le) h).trans (gain h)

/-! ### Angle range and sum from squared lengths -/

/-- §2, after clearing the positive denominator of the cotangent. -/
theorem cot_numerator_lt {x y z D : ℝ} (hD : 0 < D) (hDx : D < x)
    (hyz : y ≤ z) (hz : z ≤ x + y)
    (hdet : 4 * x * y - (x + y - z) ^ 2 = 4 * D ^ 2) :
    y + z - x < 2 * D := by
  apply lt_of_mul_lt_mul_left _ (hD.trans hDx).le
  linarith only [hdet, mul_nonneg (sub_nonneg.mpr hz)
    (show 0 ≤ x - y + z by linarith), mul_lt_mul_of_pos_right hDx hD]

/-- Given a positive twice-dot-product below 2D, the internal angle lies
strictly between π/4 and π/2. Also recover the sine from the cosine law. -/
theorem angle_range_sine {a b c D θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hD : 0 < D)
    (hn : 0 < a + b - c) (hn' : a + b - c < 2 * D)
    (hdet : 4 * a * b - (a + b - c) ^ 2 = 4 * D ^ 2)
    (ht : θ ∈ Icc 0 π) (hc : cos θ = (a + b - c) / (2 * √(a * b))) :
    θ ∈ Ioo (π / 4) (π / 2) ∧ sin θ = D / √(a * b) := by
  have hr : 0 < √(a * b) := by positivity
  have he := (eq_div_iff (by positivity : 2 * √(a * b) ≠ 0)).mp hc
  have hc₀ : 0 < cos θ := by rw [hc]; positivity
  have hs₀ := sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  have hs : sin θ * √(a * b) = D := by
    apply (sq_eq_sq₀ (mul_nonneg hs₀ hr.le) hD.le).mp
    have he2 := congrArg (fun v : ℝ => v ^ 2) he
    have hp := congrArg (fun v : ℝ => v * (√(a * b)) ^ 2) (sin_sq_add_cos_sq θ)
    linarith only [he2, hp, sq_sqrt (mul_pos ha hb).le, hdet]
  have hcs : cos θ < sin θ := by
    apply lt_of_mul_lt_mul_right _ hr.le
    linarith only [hs, he, hn']
  refine ⟨⟨?_, ?_⟩, (eq_div_iff hr.ne').mpr hs⟩
  · by_contra! h
    have hcomp := cos_le_cos_of_nonneg_of_le_pi ht.1
      (show π / 2 - θ ≤ π by linarith [ht.1, pi_pos]) (by linarith)
    rw [cos_pi_div_two_sub] at hcomp
    exact hcs.not_ge hcomp
  · by_contra! h
    have hcomp := cos_le_cos_of_nonneg_of_le_pi
      (show 0 ≤ π / 2 by positivity) ht.2 h
    rw [cos_pi_div_two] at hcomp
    exact hc₀.not_ge hcomp

/-- For `0 < D < x ≤ y ≤ z < x + y`, the determinant identity and the
cosine laws for angles in `[0, π]` give the angle bounds and sum needed
at the square endpoint. -/
theorem triangle_angles {x y z D θ₀ θ₁ θ₂ : ℝ} (hD : 0 < D) (hDx : D < x)
    (hxy : x ≤ y) (hyz : y ≤ z) (hz : z < x + y)
    (hdet : 4 * x * y - (x + y - z) ^ 2 = 4 * D ^ 2)
    (ht₀ : θ₀ ∈ Icc 0 π) (ht₁ : θ₁ ∈ Icc 0 π) (ht₂ : θ₂ ∈ Icc 0 π)
    (hc₀ : cos θ₀ = (x + y - z) / (2 * √(x * y)))
    (hc₁ : cos θ₁ = (x + z - y) / (2 * √(x * z)))
    (hc₂ : cos θ₂ = (y + z - x) / (2 * √(y * z))) :
    θ₀ ∈ Ioo (π / 4) (π / 2) ∧ θ₁ ∈ Ioo (π / 4) (π / 2) ∧
    θ₂ ∈ Ioo (π / 4) (π / 2) ∧ θ₀ + θ₁ + θ₂ = π := by
  have hx := hD.trans hDx
  have hy := hx.trans_le hxy
  have hz0 := hy.trans_le hyz
  have hn := cot_numerator_lt hD hDx hyz hz.le hdet
  obtain ⟨h₀, hs₀⟩ := angle_range_sine hx hy hD (by linarith) (by linarith) hdet ht₀ hc₀
  obtain ⟨h₁, hs₁⟩ := angle_range_sine hx hz0 hD (by linarith) (by linarith)
    (by linarith only [hdet]) ht₁ hc₁
  obtain ⟨h₂, _⟩ := angle_range_sine hy hz0 hD (by linarith) hn
    (by linarith only [hdet]) ht₂ hc₂
  have hr : √(x * y) * √(x * z) = x * √(y * z) := by
    rw [← sqrt_mul (by positivity : 0 ≤ x * y),
      show x * y * (x * z) = x ^ 2 * (y * z) by ring,
      sqrt_mul (sq_nonneg x), sqrt_sq hx.le]
  have he : cos (θ₀ + θ₁) = cos (π - θ₂) := by
    rw [cos_add, cos_pi_sub, hc₀, hc₁, hc₂, hs₀, hs₁,
      div_mul_div_comm, div_mul_div_comm,
      show 2 * √(x * y) * (2 * √(x * z)) = 4 * (√(x * y) * √(x * z)) by ring, hr]
    have hr' : 0 < √(y * z) := by positivity
    field_simp
    linarith only [hdet]
  have hsum := strictAntiOn_cos.injOn
    (show θ₀ + θ₁ ∈ Icc 0 π from ⟨add_nonneg ht₀.1 ht₁.1, by linarith [h₀.2, h₁.2]⟩)
    (show π - θ₂ ∈ Icc 0 π from ⟨sub_nonneg.mpr ht₂.2, sub_le_self _ ht₂.1⟩) he
  exact ⟨h₀, h₁, h₂, by linarith only [hsum]⟩

section Vectors

open InnerProductGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Match the real inner-product angle to the squared-length convention. -/
theorem vector_cosine_law (v w : V) :
    cos (angle v w) = (‖v‖ ^ 2 + ‖w‖ ^ 2 - ‖v - w‖ ^ 2) /
      (2 * √(‖v‖ ^ 2 * ‖w‖ ^ 2)) := by
  rw [cos_angle, norm_sub_sq_real, sqrt_mul (sq_nonneg _),
    sqrt_sq (norm_nonneg v), sqrt_sq (norm_nonneg w),
    show ‖v‖ ^ 2 + ‖w‖ ^ 2 - (‖v‖ ^ 2 - 2 * inner ℝ v w + ‖w‖ ^ 2) =
      2 * inner ℝ v w by ring, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- All six angle inputs to the triangular estimate for a concrete triangle
with vertices 0, v and w, in that order. -/
theorem vector_triangle_laws (v w : V) :
    let x := ‖v‖ ^ 2
    let y := ‖w‖ ^ 2
    let z := ‖v - w‖ ^ 2
    let θ₀ := angle v w
    let θ₁ := angle (-v) (w - v)
    let θ₂ := angle (-w) (v - w)
    θ₀ ∈ Icc 0 π ∧ θ₁ ∈ Icc 0 π ∧ θ₂ ∈ Icc 0 π ∧
      cos θ₀ = (x + y - z) / (2 * √(x * y)) ∧
      cos θ₁ = (x + z - y) / (2 * √(x * z)) ∧
      cos θ₂ = (y + z - x) / (2 * √(y * z)) := by
  intro x y z θ₀ θ₁ θ₂
  refine ⟨⟨angle_nonneg _ _, angle_le_pi _ _⟩, ⟨angle_nonneg _ _, angle_le_pi _ _⟩,
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩, vector_cosine_law v w, ?_, ?_⟩
  · unfold θ₁ x y z
    rw [vector_cosine_law, show -v - (w - v) = -w by abel, norm_neg, norm_neg,
      norm_sub_rev w v]
  · unfold θ₂ x y z
    rw [vector_cosine_law, show -w - (v - w) = -v by abel, norm_neg, norm_neg]

end Vectors

open Filter Topology

/-- Pass a continuous scalar test to the infimal angular errors. -/
theorem loss_limit {d₀ d₁ d₂ A : ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), A ≤ F (loss (d₀ + ε) (d₁ + ε) (d₂ + ε))) :
    A ≤ F (loss d₀ d₁ d₂) := by
  have hc : Continuous (fun ε : ℝ => F (loss (d₀ + ε) (d₁ + ε) (d₂ + ε))) := by
    unfold loss
    fun_prop
  have ht : ContinuousWithinAt _ (Ioi 0) (0 : ℝ) := hc.continuousWithinAt
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds ht.tendsto h
  simpa using hh

/-- The conversion from the determinant to a density deficit in Y, Part V. -/
theorem square_density_deficit {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hdet : (1 / u) ^ 2 ≤ 1.04 ^ 2) :
    0.47 * ((1 / u) ^ 2 - 1) ≤ 1 - u := by
  have hm := le_of_sq_le_sq hdet (by norm_num : (0 : ℝ) ≤ 1.04)
  have h : 0.47 * ((1 / u) ^ 2 + 1 / u) ≤ 1 := by linarith only [hdet, hm]
  have he : (1 / u) ^ 2 - 1 = ((1 / u) ^ 2 + 1 / u) * (1 - u) := by
    field_simp
    ring
  rw [he, ← mul_assoc]
  exact mul_le_of_le_one_left (sub_nonneg.mpr hu') h

/-- Square scalar estimate including the slack available for the sector test.
The variable δ here is Y's scalar slack, distinct from the angular errors. -/
theorem square_scalar {x y z u e δ : ℝ}
    (hx : 1 / 2 < x) (hxy : x ≤ y) (hy : y ≤ 0.52)
    (hz : 15 / 16 ≤ z) (hz' : z ≤ x + y)
    (hu : 0 < u) (hu' : u ≤ 1)
    (hdet : 4 * x * y - (x + y - z) ^ 2 = (1 / u) ^ 2)
    (he : e = √(max 0 (1 - z)))
    (hδ : 0 ≤ δ) (hslack : δ ≤ u - (1 - 1.32 * (x - 1 / 2))) :
    0 < e ∧ e ≤ 1 / 4 ∧ e ^ 4 / 2 ≤ x + y - 1 ∧
      x + y - 1 ≤ 2.35 * e ^ 4 ∧ δ ≤ 0.37 * e ^ 4 := by
  have he₀ : 0 ≤ e := he.symm ▸ sqrt_nonneg _
  have he₂ : e ^ 2 = max 0 (1 - z) := by rw [he, sq_sqrt (le_max_left _ _)]
  have he' : e ≤ 1 / 4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [he₂]
    exact max_le (by norm_num) (by linarith)
  have hX : 0 ≤ x := by linarith
  have hY : 0 ≤ y := by linarith
  have hT : 0 < x + y - 1 := by linarith
  have hT' : x + y - 1 ≤ 0.04 := by linarith
  have hdet' : (1 / u) ^ 2 ≤ 1.04 ^ 2 := by
    have hm := mul_le_mul (hxy.trans hy) hy hY (by norm_num)
    linarith only [hdet, hm, sq_nonneg (x + y - z)]
  have hdef := square_density_deficit hu hu' hdet'
  have hlow : 2 * (x + y - 1) - (x + y - 1 + e ^ 2) ^ 2 ≤ (1 / u) ^ 2 - 1 := by
    have hz₁ : x + y - z ≤ x + y - 1 + e ^ 2 := by
      linarith only [he₂, le_max_right (0 : ℝ) (1 - z)]
    linarith only [hdet, pow_le_pow_left₀ (sub_nonneg.mpr hz') hz₁ 2,
      mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr (hx.le.trans hxy))]
  have hsq : (x + y - 1 + e ^ 2) ^ 2 ≤ e ^ 4 + 0.165 * (x + y - 1) := by
    have hb : x + y - 1 + 2 * e ^ 2 ≤ 0.165 := by
      linarith only [hT', pow_le_pow_left₀ he₀ he' 2]
    linarith only [mul_le_mul_of_nonneg_right hb hT.le]
  have hδ' : δ ≤ 0.47 * e ^ 4 - 0.20 * (x + y - 1) := by
    linarith only [hdef, hlow, hsq, hslack, hxy, hT]
  have hupper : x + y - 1 ≤ 2.35 * e ^ 4 := by linarith only [hδ, hδ']
  have hpos : 0 < e := by
    rcases he₀.eq_or_lt with h | h
    · rw [← h] at hupper
      linarith only [hupper, hT]
    exact h
  have heq : e ^ 2 = 1 - z := by
    rw [he₂]
    apply max_eq_right
    by_contra! h
    rw [max_eq_left h.le] at he₂
    exact (pow_pos hpos 2).ne' he₂
  have hmin : 1 ≤ 1 / u := (le_div_iff₀ hu).mpr (by simpa using hu')
  have hlow' : e ^ 4 / 2 ≤ x + y - 1 := by
    have hz₁ : (x + y - z) ^ 2 = (x + y - 1 + e ^ 2) ^ 2 := by rw [heq]; ring
    linarith only [hdet, hz₁, sq_nonneg (x - y), pow_le_pow_left₀ zero_le_one hmin 2,
      mul_nonneg hT.le (sq_nonneg e)]
  exact ⟨hpos, he', hlow', hupper, by linarith only [hlow', hδ']⟩

/-- Convert the determinant in the reduced-basis identity to the two forms
used in the endpoint calculations. -/
theorem determinant_forms {x y z u : ℝ}
    (hdet : u ^ (-2 : ℤ) = 4 * x * y - (x + y - z) ^ 2) :
    4 * x * y - (x + y - z) ^ 2 = (1 / u) ^ 2 ∧
    4 * x * y - (x + y - z) ^ 2 = 4 * (1 / (2 * u)) ^ 2 := by
  have h : u ^ (-2 : ℤ) = (1 / u) ^ 2 := by
    rw [zpow_neg, zpow_ofNat, one_div, inv_pow]
  have h' : 1 / (2 * u) = (1 / u) / 2 := by
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  rw [← hdet, h, h']
  exact ⟨rfl, by ring⟩

/-- Square-box interface starting with the original determinant and single
gain. Here e is the gap, including the truncation at zero. -/
theorem square_of_gain {x y z u e : ℝ}
    (hx : 1 / 2 < x) (hxy : x ≤ y) (hy : y ≤ 52 / 100)
    (hz : 15 / 16 ≤ z) (hz' : z ≤ x + y) (hu : 0 < u) (hu' : u ≤ 1)
    (hdet : u ^ (-2 : ℤ) = 4 * x * y - (x + y - z) ^ 2)
    (he : e = √(max 0 (1 - z)))
    (gain : √(1 - 4 * (x - 1 / 2) ^ 2) /
      (1 + 2 / π * arcsin (2 * (x - 1 / 2))) ≤ u) :
    0 < e ∧ e ≤ 1 / 4 ∧ e ^ 4 / 2 ≤ x + y - 1 ∧ x + y - 1 ≤ 2.35 * e ^ 4 ∧
    u - √(1 - 4 * (x - 1 / 2) ^ 2) / (1 + 2 / π * arcsin (2 * (x - 1 / 2))) ≤
      0.37 * e ^ 4 := by
  have hg := single_bound_132 (sub_nonneg.mpr hx.le) (by linarith)
  exact square_scalar hx hxy (by linarith) hz hz' hu hu' (determinant_forms hdet).1 he
    (sub_nonneg.mpr gain) (sub_le_sub_left hg _)

/-! ## Square box -/

/-- The only input from Y needed to estimate the angle is the upper bound on T.
The inequality for z also works with the truncated definition of e. -/
theorem square_sin_bound {x y z e θ : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y)
    (hz : 1 - z ≤ e ^ 2) (hT : x + y - 1 ≤ 2.35 * e ^ 4)
    (hc : cos θ = (x + y - z) / (2 * √(x * y))) :
    sin (π / 2 - θ) ≤ e ^ 2 + 2.35 * e ^ 4 := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hden : 1 ≤ 2 * √(x * y) := by
    have h : x ≤ √(x * y) := (le_sqrt hx0 (by positivity)).mpr
      (by rw [sq]; exact mul_le_mul_of_nonneg_left hxy hx0)
    linarith
  rw [sin_pi_div_two_sub, hc, div_le_iff₀ (by linarith : 0 < 2 * √(x * y))]
  have h := mul_le_mul_of_nonneg_left hden
    (show 0 ≤ e ^ 2 + 2.35 * e ^ 4 by positivity)
  linarith only [h, hz, hT]

/-- On this small interval, use the endpoint cosine to bound the sine secant. -/
theorem square_beta_le {e β : ℝ} (he : 0 ≤ e) (he' : e ≤ 1 / 4)
    (hb : 0 ≤ β) (hb' : β ≤ π / 2)
    (hs : sin β ≤ e ^ 2 + 2.35 * e ^ 4) :
    β ≤ 1.16 * e ^ 2 := by
  have he2 := pow_le_pow_left₀ he he' 2
  have he4 := pow_le_pow_left₀ he he' 4
  have hs' : sin β ≤ 0.072 := by linarith only [hs, he2, he4]
  have hbp : β ≤ π := by linarith [pi_pos]
  have hc : 0.997 ≤ cos β := by
    apply le_of_sq_le_sq _ (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hb'⟩)
    linarith only [sin_sq_add_cos_sq β,
      pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi hb hbp) hs' 2]
  linarith only [mul_le_mul_of_nonneg_right hc hb, cos_mul_le_sin hb hbp, hs,
    mul_le_mul_of_nonneg_right he2 (sq_nonneg e), sq_nonneg e]

/-- The sum of the two excesses above π/4 equals the deficit at θ₀. -/
theorem square_delta_sum {θ₀ θ₁ θ₂ d₀ d₁ d₂ : ℝ}
    (hsum : θ₀ + θ₁ + θ₂ = π)
    (h₀ : d₀ ≤ 2 * (π / 2 - θ₀)) (h₁ : d₁ ≤ 4 * (θ₁ - π / 4))
    (h₂ : d₂ ≤ 4 * (θ₂ - π / 4)) :
    d₀ + d₁ + d₂ ≤ 6 * (π / 2 - θ₀) := by
  linarith

theorem square_loss_le {β d₀ d₁ d₂ : ℝ}
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hd : d₀ + d₁ + d₂ ≤ 6 * β) :
    loss d₀ d₁ d₂ ≤ 18 * β ^ 2 := by
  have h := pow_le_pow_left₀ (by positivity) hd 2
  linarith only [loss_le d₀ d₁ d₂, h,
    mul_nonneg hd₀ hd₁, mul_nonneg hd₀ hd₂, mul_nonneg hd₁ hd₂]

theorem square_loss_lt {e β d₀ d₁ d₂ : ℝ} (he : 0 < e) (hb : β ≤ 1.16 * e ^ 2)
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hd : d₀ + d₁ + d₂ ≤ 6 * β) :
    loss d₀ d₁ d₂ < 25 * e ^ 4 := by
  have hb0 : 0 ≤ β := by linarith
  linarith only [square_loss_le hd₀ hd₁ hd₂ hd,
    pow_le_pow_left₀ hb0 hb 2, pow_pos he 4]

/-- Full angular estimate for the square box, with θ₀ opposite z. -/
theorem square_loss {x y z e θ₀ θ₁ θ₂ d₀ d₁ d₂ : ℝ}
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hz : 1 - z ≤ e ^ 2)
    (he : 0 < e) (he' : e ≤ 1 / 4) (hT : x + y - 1 ≤ 2.35 * e ^ 4)
    (hc : cos θ₀ = (x + y - z) / (2 * √(x * y)))
    (ht : θ₀ ∈ Icc 0 (π / 2)) (hsum : θ₀ + θ₁ + θ₂ = π)
    (hd₀ : d₀ ∈ Icc 0 (2 * (π / 2 - θ₀)))
    (hd₁ : d₁ ∈ Icc 0 (4 * (θ₁ - π / 4)))
    (hd₂ : d₂ ∈ Icc 0 (4 * (θ₂ - π / 4))) :
    loss d₀ d₁ d₂ < 25 * e ^ 4 := by
  have hsin := square_sin_bound hx hxy hz hT hc
  have hb := square_beta_le he.le he' (sub_nonneg.mpr ht.2)
    (sub_le_self _ ht.1) hsin
  exact square_loss_lt he hb hd₀.1 hd₁.1 hd₂.1 (square_delta_sum hsum hd₀.2 hd₁.2 hd₂.2)

/-- Evaluate the constant in the last sector estimate of Y, Part V. -/
theorem sector_mass_le {e m : ℝ} (he : 0 < e)
    (hY : 1.2 * (0.23 * e) * (0.26 / π * m) ≤ 0.37 * e ^ 4) :
    m ≤ 0.26 * (e / 0.25) ^ 3 := by
  have h : 1.2 * (0.23 * e) * (0.26 * m) ≤ 0.37 * e ^ 4 * π := by
    apply (div_le_iff₀ pi_pos).mp
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using hY
  rw [show e / 0.25 = 4 * e by ring]
  apply le_of_mul_le_mul_left _ he
  linarith only [h, mul_le_mul_of_nonneg_left pi_lt_d4.le (show 0 ≤ 0.37 * e ^ 4 by positivity),
    pow_pos he 4]

/-- The two ranges in §4 give a uniform contradiction even with non-strict
upper bounds for the two masses. -/
theorem square_numeric {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1 / 4) :
    25 * e ^ 4 + (1 - e / 0.40) * (0.26 * (e / 0.25) ^ 3) < 0.29 := by
  rw [show e / 0.25 = 4 * e by ring, show e / 0.40 = 2.5 * e by ring]
  have hn : 0 ≤ 0.26 * (4 * e) ^ 3 := by positivity
  rcases le_total e 0.20 with h | h
  · have hu := mul_le_mul_of_nonneg_right (show 1 - 2.5 * e ≤ 1 by linarith) hn
    linarith only [hu, pow_le_pow_left₀ he h 3, pow_le_pow_left₀ he h 4]
  · have hu := mul_le_mul_of_nonneg_right (show 1 - 2.5 * e ≤ 1 / 2 by linarith) hn
    linarith only [hu, pow_le_pow_left₀ he he' 3, pow_le_pow_left₀ he he' 4]

theorem square_trace_strict : 0.29 * (0.04 * π) < 0.33 * π - 1 := by
  linarith only [pi_gt_d4]

/-- The letters I, p, m denote the overlap integral, the inner mass budget
and the mass on e ≤ r < 0.40. The upper bound here is unnormalized. -/
theorem square_contradiction {e I p m : ℝ} (he : 0 ≤ e) (he' : e ≤ 1 / 4)
    (hp : p ≤ 25 * e ^ 4) (hm : m ≤ 0.26 * (e / 0.25) ^ 3)
    (htrace : 0.33 * π - 1 ≤ I)
    (hupper : I ≤ (p + (1 - e / 0.40) * m) * (0.04 * π)) : False := by
  have hw : 0 ≤ 1 - e / 0.40 := by
    rw [show e / 0.40 = 2.5 * e by ring]
    linarith
  have hm' := mul_le_mul_of_nonneg_left hm hw
  have h := (add_le_add hp hm').trans_lt (square_numeric he he')
  exact (square_trace_strict.trans_le (htrace.trans hupper)).not_ge
    (mul_le_mul_of_nonneg_right h.le (by positivity))

/-! ### Numerical estimates for the angular test in Y, Part V -/

/-- The full height interval used for the mean value estimate is admissible. -/
theorem sector_heights {x y e : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y)
    (he : 0 ≤ e) (he' : e ≤ 1 / 4) (hT : x + y - 1 ≤ 2.35 * e ^ 4) :
    0.70 < √(1 - y) ∧ √(1 - y) ≤ √(1 - x) ∧ √(1 - x) + 0.23 * e < 0.765 := by
  have hy : y < 0.51 := by linarith only [hx, hT, pow_le_pow_left₀ he he' 4]
  have hy' : 0 ≤ 1 - y := by linarith
  have hhigh : √(1 - x) ≤ 0.7072 :=
    sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  refine ⟨?_, sqrt_le_sqrt (by linarith), by linarith⟩
  by_contra! h
  linarith only [hy, sq_sqrt hy', pow_le_pow_left₀ (sqrt_nonneg _) h 2]

/-- Lower bound on the cosine supplied by the two angular sectors. -/
theorem sector_cosine {r : ℝ} (hr : 0.70 ≤ r) :
    0.48 < r * cos 0.26 - √(1 - r ^ 2) * sin 0.26 := by
  have hc : 0.966 ≤ cos 0.26 := by linarith only [one_sub_cos_le 0.26]
  have hs : √(1 - r ^ 2) ≤ 0.715 := sqrt_le_iff.mpr
    ⟨by norm_num, by linarith only [pow_le_pow_left₀ (by norm_num) hr 2]⟩
  have h₁ := mul_le_mul hr hc (by norm_num) (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (sin_le (by norm_num : (0 : ℝ) ≤ 0.26))
    (sqrt_nonneg (1 - r ^ 2))
  linarith only [h₁, h₂, hs]

/-- The radial part of the cross-distance comparison. -/
theorem sector_radial {x y e r : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y)
    (he : 0 < e) (he' : e ≤ 1 / 4)
    (hT : x + y - 1 ≤ 2.35 * e ^ 4)
    (hr : 0 ≤ r) (hr' : r ≤ √(1 - x) + 0.23 * e) :
    r ^ 2 - (1 - y) < 0.38 * e := by
  have hhi : √(1 - x) ≤ 0.7072 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hxy' := sub_nonneg.mpr (hxy.trans (show y ≤ 1 by
    linarith only [hT, hx, pow_le_pow_left₀ he.le he' 4]))
  have he4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le he' 3) he.le
  linarith only [pow_le_pow_left₀ hr hr' 2, sq_sqrt hxy',
    mul_le_mul_of_nonneg_right hhi he.le, hT, hx, he4,
    mul_le_mul_of_nonneg_right he' he.le, he]

/-- Uniform margin for the sector Bessel test. θ is the angle between the
points with radii r and d. The bound on r permits enlargement below h. -/
theorem sector_cross_distance {x y e r d θ : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y)
    (he : 0 < e) (he' : e ≤ 1 / 4)
    (hT : x + y - 1 ≤ 2.35 * e ^ 4)
    (hr : 0.70 ≤ r) (hr' : r ≤ √(1 - x) + 0.23 * e)
    (hd : 0.99 * e ≤ d) (hd' : d ≤ 0.40)
    (hθ : r * cos 0.26 - √(1 - r ^ 2) * sin 0.26 ≤ cos θ) :
    r ^ 2 + d ^ 2 - 2 * r * d * cos θ < 1 - y - 0.02 * e := by
  have hc := (sector_cosine hr).trans_le hθ
  have hrc := mul_le_mul hr hc.le (by norm_num) (by linarith)
  have hd₀ : 0 ≤ d := by linarith
  have hq : 0.40 * e < d * (0.672 - d) := by
    rcases le_total d 0.25 with h | h
    · linarith only [mul_le_mul_of_nonneg_left h hd₀, hd, he]
    · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hd'), h, he']
  have hrad := sector_radial hx hxy he he' hT (by linarith : 0 ≤ r) hr'
  linarith only [hrad, hq, mul_le_mul_of_nonneg_right hrc hd₀]

/-- The averaged sector Bessel bound and Y's ratio comparison imply the
annular mass estimate. G denotes the integrated angular fraction below H. -/
theorem sector_mass_of_ratio {e h m G δ : ℝ} {L : ℝ → ℝ}
    (he : 0 < e) (hm : 0 ≤ m) (hδ : δ ≤ 0.37 * e ^ 4)
    (hB : 0.26 / π * m ≤ 1 - G)
    (hL : (L h - L (h + 0.23 * e)) * (1 - G) ≤ δ)
    (hc : ContinuousOn L (Icc h (h + 0.23 * e)))
    (hd : ∀ r ∈ Ioo h (h + 0.23 * e), ∃ d, HasDerivAt L d r ∧ d ≤ -1.2) :
    m ≤ 0.26 * (e / 0.25) ^ 3 := by
  have hsec : 1.2 * ((h + 0.23 * e) - h) ≤ -L (h + 0.23 * e) - -L h := by
    apply secant_lower (f := fun r => -L r) (by linarith) hc.neg
    intro r hr
    obtain ⟨d, hd', hdle⟩ := hd r hr
    exact ⟨_, hd'.neg, by linarith⟩
  have hlo : 1.2 * (0.23 * e) ≤ L h - L (h + 0.23 * e) := by linarith only [hsec]
  exact sector_mass_le he ((mul_le_mul hlo hB (by positivity)
    (le_trans (by positivity) hlo)).trans (hL.trans hδ))

section SectorVectors

open InnerProductGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The angle between a point of the moving disk and a point of the sector.
The disk is centered at n/2 and n is a unit vector. -/
theorem sector_vector_cosine {ξ s n : V} (hn : ‖n‖ = 1) (hξ : 0 < ‖ξ‖)
    (hball : ‖ξ - (1 / 2 : ℝ) • n‖ < 1 / 2) (hs : angle s n ≤ 0.26) :
    ‖ξ‖ * cos 0.26 - √(1 - ‖ξ‖ ^ 2) * sin 0.26 ≤ cos (angle ξ s) := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hball.le 2
  rw [norm_sub_sq_real, norm_smul, hn, Real.norm_of_nonneg (by norm_num),
    real_inner_smul_right] at hsq
  have hcos : ‖ξ‖ ≤ cos (angle ξ n) := by
    rw [cos_angle, hn, mul_one, le_div_iff₀ hξ]
    linarith only [hsq]
  have hξ' := hcos.trans (cos_le_one _)
  have hα : angle ξ n ≤ arccos ‖ξ‖ := by
    have h := arccos_le_arccos hcos
    rwa [arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)] at h
  have hθ : angle ξ s ≤ arccos ‖ξ‖ + 0.26 := by
    have h := angle_le_angle_add_angle ξ n s
    rw [angle_comm n s] at h
    exact h.trans (add_le_add hα hs)
  have hπ : arccos ‖ξ‖ + 0.26 ≤ π := by
    linarith only [arccos_le_pi_div_two.mpr hξ.le, pi_gt_d2]
  have h := cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) hπ hθ
  rwa [cos_add, cos_arccos (by linarith) hξ', sin_arccos] at h

/-- Cross-distance hypothesis for the sector estimate, in real inner-product
spaces. The marked annulus may reach below h as long as r remains ≥ 0.70. -/
theorem sector_vectors {x y e : ℝ} {ξ s n : V} (hx : 1 / 2 ≤ x) (hxy : x ≤ y)
    (he : 0 < e) (he' : e ≤ 1 / 4) (hT : x + y - 1 ≤ 2.35 * e ^ 4)
    (hn : ‖n‖ = 1) (hball : ‖ξ - (1 / 2 : ℝ) • n‖ < 1 / 2)
    (hr : 0.70 ≤ ‖ξ‖) (hr' : ‖ξ‖ ≤ √(1 - x) + 0.23 * e)
    (hd : 0.99 * e ≤ ‖s‖) (hd' : ‖s‖ ≤ 0.40) (hs : angle s n ≤ 0.26) :
    ‖ξ - s‖ < √(1 - y) := by
  have hθ := sector_vector_cosine hn (by linarith : 0 < ‖ξ‖) hball hs
  have h := sector_cross_distance hx hxy he he' hT hr hr' hd hd' hθ
  have hl := norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle ξ s
  have h2 : ‖ξ - s‖ ^ 2 < 1 - y := by linarith only [h, hl, he]
  by_contra! hge
  linarith only [h2, sq_sqrt ((sq_nonneg _).trans h2.le),
    pow_le_pow_left₀ (sqrt_nonneg _) hge 2]

end SectorVectors

/-! ### The disk overlap

Use the elementary equal-disk lens expression. The chord comparison is
proved in the angle variable, so there are no endpoint derivative singularities. -/

private def chordGap (t : ℝ) : ℝ :=
  π / 2 * (1 - cos t) - (t - cos t * sin t)

private theorem chordGap_deriv (t : ℝ) :
    HasDerivAt chordGap (sin t * (π / 2 - 2 * sin t)) t := by
  unfold chordGap
  convert (((hasDerivAt_cos t).const_sub 1).const_mul (π / 2)).sub
    ((hasDerivAt_id' t).sub ((hasDerivAt_cos t).mul (hasDerivAt_sin t))) using 1
  linarith only [sin_sq_add_cos_sq t]

theorem lens_chord {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π / 2) :
    t - cos t * sin t ≤ π / 2 * (1 - cos t) := by
  suffices h : 0 ≤ chordGap t from sub_nonneg.mp h
  have hc : Continuous chordGap := continuous_iff_continuousAt.mpr
    (fun s => (chordGap_deriv s).continuousAt)
  have h0 : chordGap 0 = 0 := by simp [chordGap]
  have hp : chordGap (π / 2) = 0 := by simp [chordGap]
  rcases le_total (sin t) (π / 4) with h | h
  · have hsec : 0 * (t - 0) ≤ chordGap t - chordGap 0 := by
      apply secant_lower ht hc.continuousOn
      intro s hs
      have hst := sin_le_sin_of_le_of_le_pi_div_two
        (show -(π / 2) ≤ s by linarith [hs.1, pi_pos]) ht' hs.2.le
      exact ⟨_, chordGap_deriv s, mul_nonneg
        (sin_nonneg_of_nonneg_of_le_pi hs.1.le (by linarith [hs.2, pi_pos])) (by linarith)⟩
    linarith only [hsec, h0]
  · have hsec : 0 * (π / 2 - t) ≤ -chordGap (π / 2) - -chordGap t := by
      apply secant_lower (f := fun s => -chordGap s) ht' hc.neg.continuousOn
      intro s hs
      have hts := sin_le_sin_of_le_of_le_pi_div_two
        (show -(π / 2) ≤ t by linarith [pi_pos]) hs.2.le hs.1.le
      exact ⟨_, (chordGap_deriv s).neg, neg_nonneg.mpr
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [pi_pos]) (by linarith))⟩
    linarith only [hsec, hp]

/-- Analytic expression for the overlap of two disks of radius 0.20.
The argument r is the nonnegative center separation. -/
def squareOverlap (r : ℝ) : ℝ :=
  if r < 0.40 then
    2 * 0.20 ^ 2 * (arccos (r / 0.40) - r / 0.40 * √(1 - (r / 0.40) ^ 2))
  else 0

theorem squareOverlap_bounds {r : ℝ} (hr : 0 ≤ r) (hr' : r < 0.40) :
    0 ≤ squareOverlap r ∧ squareOverlap r ≤ (1 - r / 0.40) * (0.04 * π) := by
  have hd : 0 ≤ r / 0.40 := by positivity
  have hd' : r / 0.40 ≤ 1 := (div_le_one (by norm_num)).mpr hr'.le
  have ht := arccos_nonneg (r / 0.40)
  have ht' := arccos_le_pi_div_two.mpr hd
  have h := lens_chord ht ht'
  rw [cos_arccos (by linarith) hd', sin_arccos] at h
  have hs := sin_le ht
  rw [sin_arccos] at hs
  rw [squareOverlap, ite_eq_left hr']
  constructor
  · have hm := mul_le_mul_of_nonneg_right hd' (sqrt_nonneg (1 - (r / 0.40) ^ 2))
    linarith only [hm, hs]
  · linarith only [h]

open MeasureTheory

/-- Measure version of the chord comparison. Only finiteness on the open
0.40-disk is needed. In particular, atoms at radius e count in the annulus. -/
theorem square_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : α → ℝ} {e : ℝ} (hr : Measurable r) (hr₀ : ∀ a, 0 ≤ r a)
    (he : e ≤ 1 / 4) (hfin : μ {a | r a < 0.40} ≠ ⊤) :
    (∫ a, squareOverlap (r a) ∂μ) ≤
      (μ.real {a | r a < e} + (1 - e / 0.40) * μ.real {a | e ≤ r a ∧ r a < 0.40}) *
        (0.04 * π) := by
  let A := {a | r a < e}
  let B := {a | e ≤ r a ∧ r a < 0.40}
  have hA : MeasurableSet A := measurableSet_lt hr measurable_const
  have hB : MeasurableSet B := (measurableSet_le measurable_const hr).inter
    (measurableSet_lt hr measurable_const)
  have hA' : μ A ≠ ⊤ := measure_ne_top_of_subset (fun _ h =>
    lt_trans h (show e < 0.40 by linarith)) hfin
  have hB' : μ B ≠ ⊤ := measure_ne_top_of_subset (fun _ h => h.2) hfin
  let f := A.indicator (fun _ => 0.04 * π)
  let g := B.indicator (fun _ => (1 - e / 0.40) * (0.04 * π))
  have hf : Integrable f μ := (integrable_indicator_iff hA).mpr (integrableOn_const hA')
  have hg : Integrable g μ := (integrable_indicator_iff hB).mpr (integrableOn_const hB')
  have hpoint (a : α) : 0 ≤ squareOverlap (r a) ∧ squareOverlap (r a) ≤ f a + g a := by
    by_cases h : r a < 0.40
    · obtain ⟨hl, hu⟩ := squareOverlap_bounds (hr₀ a) h
      refine ⟨hl, hu.trans ?_⟩
      rcases lt_or_ge (r a) e with h' | h'
      · have hna : a ∉ B := fun hb => h'.not_ge hb.1
        rw [show f a = 0.04 * π from indicator_of_mem (show a ∈ A from h') _,
          show g a = 0 from indicator_of_notMem hna _, add_zero]
        exact mul_le_of_le_one_left (by positivity) (sub_le_self _
          (div_nonneg (hr₀ a) (by norm_num)))
      · have hna : a ∉ A := not_lt.mpr h'
        rw [show f a = 0 from indicator_of_notMem hna _,
          show g a = (1 - e / 0.40) * (0.04 * π) from indicator_of_mem
            (show a ∈ B from ⟨h', h⟩) _, zero_add]
        exact mul_le_mul_of_nonneg_right
          (sub_le_sub_left (div_le_div_of_nonneg_right h' (by norm_num)) _) (by positivity)
    · have hna : a ∉ A := fun ha => h (lt_trans ha (by linarith : e < 0.40))
      have hnb : a ∉ B := fun hb => h hb.2
      simp [squareOverlap, h, f, g, hna, hnb]
  have hmeas : Measurable (fun a => squareOverlap (r a)) := by
    unfold squareOverlap
    refine Measurable.ite (measurableSet_lt hr measurable_const) ?_ measurable_const
    exact measurable_const.mul ((measurable_arccos.comp (hr.div_const _)).sub
      ((hr.div_const _).mul ((measurable_const.sub ((hr.div_const _).pow_const 2)).sqrt)))
  have hi : Integrable (fun a => squareOverlap (r a)) μ :=
    (hf.add hg).mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpoint a).1]
      exact (hpoint a).2)
  calc
    _ ≤ ∫ a, f a + g a ∂μ := integral_mono hi (hf.add hg) (fun a => (hpoint a).2)
    _ = _ := by
      rw [integral_add hf hg]
      unfold f g
      rw [integral_indicator hA, integral_indicator hB, setIntegral_const, setIntegral_const,
        smul_eq_mul, smul_eq_mul]
      unfold A B
      ring

/-- Square contradiction with a trace lower bound and the two separate
diffraction mass estimates. -/
theorem square_measure_contradiction {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : α → ℝ} {e p : ℝ} (hr : Measurable r) (hr₀ : ∀ a, 0 ≤ r a)
    (he : 0 ≤ e) (he' : e ≤ 1 / 4) (hp : p ≤ 25 * e ^ 4)
    (hfin : μ {a | r a < 0.40} ≠ ⊤)
    (hinner : μ.real {a | r a < e} ≤ p)
    (hsector : μ.real {a | e ≤ r a ∧ r a < 0.40} ≤ 0.26 * (e / 0.25) ^ 3)
    (htrace : 0.33 * π - 1 ≤ ∫ a, squareOverlap (r a) ∂μ) : False :=
  square_contradiction he he' (hinner.trans hp) hsector htrace
    (square_integral_le hr hr₀ he' hfin)

/-- §4, allowing the averaged diffraction measure itself to vary with ε.
The scalar estimate, angle bounds, trace, and the two distinct mass estimates
are all inputs. No weak convergence of the measures is required. -/
theorem square_exclusion {α : Type*} [MeasurableSpace α] {r : α → ℝ}
    {x y z e θ₀ θ₁ θ₂ d₀ d₁ d₂ : ℝ}
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hz : 1 - z ≤ e ^ 2)
    (he : 0 < e) (he' : e ≤ 1 / 4) (hT : x + y - 1 ≤ 2.35 * e ^ 4)
    (hc : cos θ₀ = (x + y - z) / (2 * √(x * y)))
    (ht : θ₀ ∈ Icc 0 (π / 2)) (hsum : θ₀ + θ₁ + θ₂ = π)
    (hd₀ : d₀ ∈ Icc 0 (2 * (π / 2 - θ₀)))
    (hd₁ : d₁ ∈ Icc 0 (4 * (θ₁ - π / 4)))
    (hd₂ : d₂ ∈ Icc 0 (4 * (θ₂ - π / 4)))
    (hr : Measurable r) (hr₀ : ∀ a, 0 ≤ r a)
    (htests : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : Measure α,
      μ {a | r a < 0.40} ≠ ⊤ ∧
      μ.real {a | r a < e} ≤ loss (d₀ + ε) (d₁ + ε) (d₂ + ε) ∧
      μ.real {a | e ≤ r a ∧ r a < 0.40} ≤ 0.26 * (e / 0.25) ^ 3 ∧
      0.33 * π - 1 ≤ ∫ a, squareOverlap (r a) ∂μ) : False := by
  have hp := square_loss hx hxy hz he he' hT hc ht hsum hd₀ hd₁ hd₂
  have h : 25 * e ^ 4 ≤ loss d₀ d₁ d₂ := by
    apply loss_limit (d₀ := d₀) (d₁ := d₁) (d₂ := d₂) (F := id) continuous_id
    filter_upwards [htests] with ε hε
    obtain ⟨μ, hfin, hin, hout, htrace⟩ := hε
    exact le_of_not_gt fun hlt =>
      square_measure_contradiction hr hr₀ he.le he' hlt.le hfin hin hout htrace
  exact hp.not_ge h

/-! ## Triangular box -/

/-- For adjacent squared lengths a, b, the number a + b - √(a b)
lies between them. Subtracting the opposite squared length c now costs
at most z - x, regardless of which position is the largest. -/
theorem triangular_cos_bound {x z a b c θ : ℝ} (hx : 0 < x)
    (ha : a ∈ Icc x z) (hb : b ∈ Icc x z) (hc : c ∈ Icc x z)
    (hlaw : cos θ = (a + b - c) / (2 * √(a * b))) :
    |cos θ - 1 / 2| ≤ (z - x) / (2 * x) := by
  have ha0 := hx.trans_le ha.1
  have hb0 := hx.trans_le hb.1
  have hr : x ≤ √(a * b) :=
    (le_sqrt hx.le (by positivity)).mpr (by
      rw [sq]
      exact mul_le_mul ha.1 hb.1 hx.le ha0.le)
  have hmid : a + b - √(a * b) ∈ Icc x z := by
    rcases le_total a b with hab | hba
    · have h₁ : a ≤ √(a * b) := (le_sqrt ha0.le (by positivity)).mpr
        (by rw [sq]; exact mul_le_mul_of_nonneg_left hab ha0.le)
      have h₂ : √(a * b) ≤ b := sqrt_le_iff.mpr ⟨hb0.le, by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hab hb0.le⟩
      constructor <;> linarith only [ha.1, hb.2, h₁, h₂]
    · have h₁ : b ≤ √(a * b) := (le_sqrt hb0.le (by positivity)).mpr
        (by rw [sq]; exact mul_le_mul_of_nonneg_right hba hb0.le)
      have h₂ : √(a * b) ≤ a := sqrt_le_iff.mpr ⟨ha0.le, by
        rw [sq]
        exact mul_le_mul_of_nonneg_left hba ha0.le⟩
      constructor <;> linarith only [hb.1, ha.2, h₁, h₂]
  have he := (eq_div_iff (by positivity : 2 * √(a * b) ≠ 0)).mp hlaw
  apply (le_div_iff₀ (by positivity : 0 < 2 * x)).mpr
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr
    (show (0 : ℝ) ≤ 2 by norm_num)) (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg (show 0 ≤ 2 * √(a * b) by positivity), ← abs_mul]
  exact abs_le.mpr (by constructor <;> linarith only [he, hmid.1, hmid.2, hc.1, hc.2])

/-- The derivative estimate used to invert cosine near π/3. -/
theorem triangular_cos_secant {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) (hab : a ≤ b)
    (hca : cos a ≤ 0.51) (hcb : 0 ≤ cos b) :
    0.86 * (b - a) ≤ cos a - cos b := by
  have h := secant_lower (f := fun t => -cos t) (m := 0.86) hab
    continuous_cos.neg.continuousOn
  have hh : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt (fun s => -cos s) d t ∧ 0.86 ≤ d := by
    intro t ht
    have ht₀ := ha.trans ht.1.le
    have htπ := ht.2.le.trans hb
    have hc₀ := hcb.trans (cos_le_cos_of_nonneg_of_le_pi ht₀ hb ht.2.le)
    have hc₁ := (cos_le_cos_of_nonneg_of_le_pi ha htπ ht.1.le).trans hca
    refine ⟨_, (hasDerivAt_cos t).neg, ?_⟩
    rw [neg_neg]
    apply le_of_sq_le_sq _ (sin_nonneg_of_nonneg_of_le_pi ht₀ htπ)
    linarith only [sin_sq_add_cos_sq t, pow_le_pow_left₀ hc₀ hc₁ 2]
  linarith only [h hh]

/-- Angle control for any permutation of the three squared lengths.
The lower bound 0.66 is weaker than the actual box lower bound. -/
theorem triangular_angle {x z a b c θ : ℝ} (hx : 0.66 ≤ x) (hΔ : z - x ≤ 0.002)
    (ha : a ∈ Icc x z) (hb : b ∈ Icc x z) (hc : c ∈ Icc x z)
    (ht : θ ∈ Icc 0 π) (hlaw : cos θ = (a + b - c) / (2 * √(a * b))) :
    |θ - π / 3| ≤ z - x := by
  have hxz := ha.1.trans ha.2
  have hcos := triangular_cos_bound (by linarith : 0 < x) ha hb hc hlaw
  have hbound : |cos θ - 1 / 2| ≤ 0.86 * (z - x) := by
    refine hcos.trans ((div_le_iff₀ (show 0 < 2 * x by linarith)).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hxz), hxz]
  obtain ⟨hl, hu⟩ := abs_le.mp hbound
  rcases le_total θ (π / 3) with h | h
  · have hsec := triangular_cos_secant ht.1 (by linarith [pi_pos]) h
      (by linarith) (by rw [cos_pi_div_three]; norm_num)
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hsec, cos_pi_div_three, hu]
  · have hsec := triangular_cos_secant (by linarith [pi_pos]) ht.2 h
      (by rw [cos_pi_div_three]; norm_num) (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hsec, cos_pi_div_three, hl]

theorem triangular_loss_le {Δ d₀ d₁ d₂ : ℝ}
    (hd₀ : d₀ ∈ Icc 0 (3 * Δ)) (hd₁ : d₁ ∈ Icc 0 (3 * Δ))
    (hd₂ : d₂ ∈ Icc 0 (3 * Δ)) :
    loss d₀ d₁ d₂ ≤ 27 / 2 * Δ ^ 2 := by
  linarith only [loss_le d₀ d₁ d₂, pow_le_pow_left₀ hd₀.1 hd₀.2 2,
    pow_le_pow_left₀ hd₁.1 hd₁.2 2, pow_le_pow_left₀ hd₂.1 hd₂.2 2]

/-- The vertices 0, 1, 2 face squared lengths z, y, x respectively. -/
theorem triangular_loss {x y z θ₀ θ₁ θ₂ d₀ d₁ d₂ : ℝ}
    (hx : 0.66 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hΔ : z - x ≤ 0.002)
    (ht₀ : θ₀ ∈ Icc 0 π) (ht₁ : θ₁ ∈ Icc 0 π) (ht₂ : θ₂ ∈ Icc 0 π)
    (hc₀ : cos θ₀ = (x + y - z) / (2 * √(x * y)))
    (hc₁ : cos θ₁ = (x + z - y) / (2 * √(x * z)))
    (hc₂ : cos θ₂ = (y + z - x) / (2 * √(y * z)))
    (hd₀ : d₀ ∈ Icc 0 (3 * |θ₀ - π / 3|)) (hd₁ : d₁ ∈ Icc 0 (3 * |θ₁ - π / 3|))
    (hd₂ : d₂ ∈ Icc 0 (3 * |θ₂ - π / 3|)) :
    loss d₀ d₁ d₂ ≤ 27 / 2 * (z - x) ^ 2 := by
  have hX : x ∈ Icc x z := left_mem_Icc.mpr (hxy.trans hyz)
  have hY : y ∈ Icc x z := ⟨hxy, hyz⟩
  have hZ : z ∈ Icc x z := right_mem_Icc.mpr (hxy.trans hyz)
  have h₀ := triangular_angle hx hΔ hX hY hZ ht₀ hc₀
  have h₁ := triangular_angle hx hΔ hX hZ hY ht₁ hc₁
  have h₂ := triangular_angle hx hΔ hY hZ hX ht₂ hc₂
  exact triangular_loss_le ⟨hd₀.1, by linarith only [hd₀.2, h₀]⟩
    ⟨hd₁.1, by linarith only [hd₁.2, h₁]⟩ ⟨hd₂.1, by linarith only [hd₂.2, h₂]⟩

/-- Normalize the triangular excess at the equilateral point, from the
central overlap value in Y, Part VI. -/
theorem triangular_center {F J : ℝ} (hF : F = 5 * π / 72 - 1 / (4 * √3))
    (hJ : J = π * (1 / √3 / 2) ^ 2 - π * F / (π / 3)) :
    π / 4 + J + J - √3 / 2 = 0 := by
  have hr : 1 / √3 = √3 / 3 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linarith only [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hr' : 1 / (4 * √3) = √3 / 12 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linarith only [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hπ : π * F / (π / 3) = 3 * F := by
    field_simp
  rw [hJ, hπ, hF, hr, hr']
  linarith only [congrArg (fun t => π * t) (sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))]

/-- Combine Y's separate bounds for the partial derivatives of J and u.
Here A and B are the first partials of the two terms, C and D the second. -/
theorem triangular_partials {A B C D u₁ u₂ u₃ : ℝ}
    (hA : A ∈ Icc 0.70 0.81) (hB : B ∈ Icc 0.70 0.81)
    (hC : |C| ≤ 0.002) (hD : |D| ≤ 0.002)
    (hu₁ : u₁ ∈ Icc 0.42 0.45) (hu₂ : u₂ ∈ Icc 0.42 0.45)
    (hu₃ : u₃ ∈ Icc 0.42 0.45) :
    A - u₁ ∈ Icc 0.25 0.39 ∧ B - u₂ ∈ Icc 0.25 0.39 ∧
    C + D - u₃ ∈ Icc (-0.454) (-0.416) := by
  rw [abs_le] at hC hD
  simp only [mem_Icc] at *
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

/-- Lower bound for the directional derivative along the segment. -/
theorem triangular_directional {a b c A B C : ℝ}
    (ha : 0 ≤ a) (hab : b ≤ a) (hbc : c ≤ b)
    (hA : A ∈ Icc 0.25 0.39) (hB : B ∈ Icc 0.25 0.39)
    (hC : C ∈ Icc (-0.454) (-0.416)) :
    0.026 * (a - c) ≤ A * a + B * b + C * c := by
  have h₁ := mul_le_mul_of_nonneg_right hA.1 ha
  rcases le_total 0 b with hb | hb
  · have h₂ := mul_le_mul_of_nonneg_right hB.1 hb
    rcases le_total 0 c with hc | hc
    · linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hC.1 hc, hab, hbc, ha]
    · linarith only [h₁, h₂, mul_le_mul_of_nonpos_right hC.2 hc, ha, hb, hc]
  · have hc := hbc.trans hb
    linarith only [h₁, mul_le_mul_of_nonpos_right hB.2 hb,
      mul_le_mul_of_nonpos_right hC.2 hc, ha, hbc]

/-- Restrict the unattenuated excess to `(ta, tb, tc)` with `0 ≤ a` and
`c ≤ b ≤ a`. Given `E(0) = 0` and continuity on `[0, 1]`, the interior
derivative bounds give the lower bound for `E(1)`. -/
theorem triangular_excess {a b c : ℝ} {E : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : b ≤ a) (hbc : c ≤ b)
    (hzero : E 0 = 0) (hcont : ContinuousOn E (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ A B C : ℝ,
      HasDerivAt E (A * a + B * b + C * c) t ∧
      A ∈ Icc 0.25 0.39 ∧ B ∈ Icc 0.25 0.39 ∧ C ∈ Icc (-0.454) (-0.416)) :
    0.026 * (a - c) ≤ E 1 := by
  have h : 0.026 * (a - c) * (1 - 0) ≤ E 1 - E 0 := by
    apply secant_lower zero_le_one hcont
    intro t ht
    obtain ⟨A, B, C, he, hA, hB, hC⟩ := hd t ht
    exact ⟨_, he, triangular_directional ha hab hbc hA hB hC⟩
  simpa [hzero] using h

theorem triangular_radius {z : ℝ} (hz : 2 / 3 - 0.001 ≤ z) :
    √(max 0 (1 - z)) / 2 ∈ Icc (0 : ℝ) 0.29 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), sqrt_le_iff, max_le_iff]
  exact ⟨by norm_num, by norm_num, by linarith⟩

theorem triangular_penalty {s p Δ : ℝ} (hs : s ∈ Icc (0 : ℝ) 0.29)
    (hΔ : 0 < Δ) (hp : p ≤ 27 / 2 * Δ ^ 2) :
    π * s ^ 2 * p < 3.57 * Δ ^ 2 := by
  have h := mul_le_mul pi_lt_d4.le (pow_le_pow_left₀ hs.1 hs.2 2)
    (sq_nonneg s) (by norm_num)
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ π * s ^ 2)).trans_lt ?_
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg Δ), pow_pos hΔ 2]

/-- E is the value before subtracting the loss, i.e. π/4 + J₁ + J₂ - u. -/
theorem triangular_contradiction {s p Δ E : ℝ} (hs : s ∈ Icc (0 : ℝ) 0.29)
    (hΔ : 0 < Δ) (hΔ' : Δ ≤ 0.002) (hp : p ≤ 27 / 2 * Δ ^ 2)
    (hexcess : 0.026 * Δ ≤ E) (htest : E ≤ π * s ^ 2 * p) : False := by
  linarith only [triangular_penalty hs hΔ hp, htest, hexcess,
    mul_le_mul_of_nonneg_right hΔ' hΔ.le, hΔ]

/-- Derive the segment estimate directly from a Fréchet derivative with the
three partial derivative bounds in Y, Part VI. Only points on the line segment
are needed, and its value at zero is the equilateral normalization. -/
theorem triangular_excess_of_partials {a b c : ℝ} {E : ℝ × ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hab : b ≤ a) (hbc : c ≤ b)
    (hzero : E (0, 0, 0) = 0)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∃ J : (ℝ × ℝ × ℝ) →L[ℝ] ℝ,
      HasFDerivAt E J (t * a, t * b, t * c) ∧
      J (1, 0, 0) ∈ Icc 0.25 0.39 ∧ J (0, 1, 0) ∈ Icc 0.25 0.39 ∧
      J (0, 0, 1) ∈ Icc (-0.454) (-0.416)) :
    0.026 * (a - c) ≤ E (a, b, c) := by
  let γ : ℝ → ℝ × ℝ × ℝ := fun t => (t * a, t * b, t * c)
  have hγ (t : ℝ) : HasDerivAt γ (a, b, c) t := by
    simpa only [one_mul, γ] using (((hasDerivAt_id' t).mul_const a).prodMk
      (((hasDerivAt_id' t).mul_const b).prodMk ((hasDerivAt_id' t).mul_const c)))
  have hcont : ContinuousOn (E ∘ γ) (Icc 0 1) := by
    intro t ht
    obtain ⟨J, hJ, _⟩ := hd t ht
    exact (hJ.comp_hasDerivAt t (hγ t)).continuousAt.continuousWithinAt
  have h : 0.026 * (a - c) ≤ (E ∘ γ) 1 := by
    apply triangular_excess ha hab hbc (by simp [γ, hzero]) hcont
    intro t ht
    obtain ⟨J, hJ, hA, hB, hC⟩ := hd t (Ioo_subset_Icc_self ht)
    refine ⟨_, _, _, ?_, hA, hB, hC⟩
    have hlin : J (a, b, c) = J (1, 0, 0) * a + J (0, 1, 0) * b + J (0, 0, 1) * c := by
      have hvec : (a, b, c) = a • ((1, 0, 0) : ℝ × ℝ × ℝ) +
          b • ((0, 1, 0) : ℝ × ℝ × ℝ) + c • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
        ext <;> simp
      rw [hvec, map_add, map_add, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul]
      ring
    rw [← hlin]
    exact hJ.comp_hasDerivAt t (hγ t)
  simpa [γ] using h

/-- §5 with the three partial derivative bounds on the segment and the
second test at s = e/2 for all sufficiently small positive ε. -/
theorem triangular_exclusion {x y z θ₀ θ₁ θ₂ d₀ d₁ d₂ : ℝ} {E : ℝ × ℝ × ℝ → ℝ}
    (hx : 2 / 3 - 1 / 1000 ≤ x) (hx' : x ≤ 2 / 3) (hz : z ≤ 2 / 3 + 1 / 1000)
    (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z)
    (ht₀ : θ₀ ∈ Icc 0 π) (ht₁ : θ₁ ∈ Icc 0 π) (ht₂ : θ₂ ∈ Icc 0 π)
    (hc₀ : cos θ₀ = (x + y - z) / (2 * √(x * y)))
    (hc₁ : cos θ₁ = (x + z - y) / (2 * √(x * z)))
    (hc₂ : cos θ₂ = (y + z - x) / (2 * √(y * z)))
    (hd₀ : d₀ ∈ Icc 0 (3 * |θ₀ - π / 3|)) (hd₁ : d₁ ∈ Icc 0 (3 * |θ₁ - π / 3|))
    (hd₂ : d₂ ∈ Icc 0 (3 * |θ₂ - π / 3|))
    (hzero : E (0, 0, 0) = 0)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∃ J : (ℝ × ℝ × ℝ) →L[ℝ] ℝ,
      HasFDerivAt E J (t * (2 / 3 - x), t * (2 / 3 - y), t * (2 / 3 - z)) ∧
      J (1, 0, 0) ∈ Icc 0.25 0.39 ∧ J (0, 1, 0) ∈ Icc 0.25 0.39 ∧
      J (0, 0, 1) ∈ Icc (-0.454) (-0.416))
    (htest : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      E (2 / 3 - x, 2 / 3 - y, 2 / 3 - z) ≤
        π * (√(max 0 (1 - z)) / 2) ^ 2 * loss (d₀ + ε) (d₁ + ε) (d₂ + ε)) :
    False := by
  have hΔ : z - x ≤ 0.002 := by linarith only [hx, hz]
  have hp := triangular_loss (by linarith : 0.66 ≤ x) hxy hyz hΔ
    ht₀ ht₁ ht₂ hc₀ hc₁ hc₂ hd₀ hd₁ hd₂
  have he := triangular_excess_of_partials (sub_nonneg.mpr hx')
    (sub_le_sub_left hxy _) (sub_le_sub_left hyz _) hzero hd
  rw [show 2 / 3 - x - (2 / 3 - z) = z - x by ring] at he
  have hlim := loss_limit (F := fun p => π * (√(max 0 (1 - z)) / 2) ^ 2 * p)
    (by fun_prop) htest
  exact triangular_contradiction (triangular_radius (by linarith : 2 / 3 - 0.001 ≤ z)) (sub_pos.mpr hxz)
    hΔ hp he hlim

end Layers.Endpoint
