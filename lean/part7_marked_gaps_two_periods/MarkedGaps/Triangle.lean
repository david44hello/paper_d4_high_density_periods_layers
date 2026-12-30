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
namespace MarkedGaps.Triangle

open Real Set

/-! # The triangular case

The quantities p, q, C below are a, b, c in the overlap formula of Part IV.
Using A = r² and B = 4t² makes C² both A - p² and AB - q². This gives
the angle derivatives directly, without separate trigonometric estimates.

* `J_partials` gives the derivative bounds in squared variables.
* `E_lower_bound` compares both gains with the density along one segment.
* `triangle_endpoint_of_density` uses the planar minimum and the second gain bound.
-/

/-- The gain of Part IV on its domain 0 < t ≤ 1/2, r ≥ 1/2. -/
def L (t r : ℝ) : ℝ :=
  if 1 / 2 + t ≤ r then π * t^2 else
    let a := r^2 + 1 / 4 - t^2
    let b := r^2 + t^2 - 1 / 4
    let c := √(r^2 - a^2)
    π * (2 * c - arctan (c / a)) / (4 * arctan (c / b))

def J (A B : ℝ) : ℝ := L (√B / 2) (√A)

def p (A B : ℝ) : ℝ := A + 1 / 4 - B / 4
def q (A B : ℝ) : ℝ := A + B / 4 - 1 / 4
def C (A B : ℝ) : ℝ := √(A - p A B ^ 2)
def alpha (A B : ℝ) : ℝ := arctan (C A B / p A B)
def beta (A B : ℝ) : ℝ := arctan (C A B / q A B)
def area (A B : ℝ) : ℝ := alpha A B / 4 + B * beta A B / 4 - C A B / 2

def Near (A : ℝ) : Prop := |A - 1 / 3| ≤ 0.001

variable {A B : ℝ}

theorem Near.bounds (h : Near A) : 0.3323 ≤ A ∧ A ≤ 0.3344 := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> linarith

theorem Near.pos (h : Near A) : 0 < A := by linarith only [h.bounds.1]

theorem near_center : Near (1 / 3) := by norm_num [Near]

theorem p_bounds (ha : Near A) (hb : Near B) : 0.4987 ≤ p A B ∧ p A B ≤ 0.5013 := by
  obtain ⟨al, au⟩ := abs_le.mp ha
  obtain ⟨bl, bu⟩ := abs_le.mp hb
  unfold p
  constructor <;> linarith

theorem q_pos (ha : Near A) (hb : Near B) : 0 < q A B := by
  unfold q
  linarith only [ha.bounds.1, hb.bounds.1]

/-- Centering the radicand removes the linear term in A. -/
theorem radicand_bounds (ha : Near A) (hb : Near B) :
    0.2882 ^ 2 < A - p A B ^ 2 ∧ A - p A B ^ 2 < 0.2892 ^ 2 := by
  have he : A - p A B ^ 2 = B / 4 - (p A B - 1 / 2)^2 := by unfold p; ring
  obtain ⟨pl, pu⟩ := p_bounds ha hb
  obtain ⟨bl, bu⟩ := abs_le.mp hb
  rw [he]
  constructor
  · nlinarith only [bl, mul_nonneg (sub_nonneg.mpr pl) (sub_nonneg.mpr pu)]
  · nlinarith only [bu, sq_nonneg (p A B - 1 / 2)]

theorem C_bounds (ha : Near A) (hb : Near B) :
    0.2882 < C A B ∧ C A B < 0.2892 := by
  obtain ⟨hl, hu⟩ := radicand_bounds ha hb
  exact ⟨Real.lt_sqrt_of_sq_lt hl, Real.sqrt_lt' (by norm_num) |>.mpr hu⟩

theorem C_pos (ha : Near A) (hb : Near B) : 0 < C A B := by
  linarith only [(C_bounds ha hb).1]

theorem C_sq (ha : Near A) (hb : Near B) : C A B ^ 2 = A - p A B ^ 2 :=
  Real.sq_sqrt (by linarith only [(radicand_bounds ha hb).1])

theorem beta_pos (ha : Near A) (hb : Near B) : 0 < beta A B :=
  Real.arctan_pos.mpr (div_pos (C_pos ha hb) (q_pos ha hb))

theorem radii_bounds (ha : Near A) (hb : Near B) :
    (0.5764 < √A ∧ √A < 0.5783) ∧ (0.2882 < √B / 2 ∧ √B / 2 < 0.2892) := by
  obtain ⟨al, au⟩ := abs_le.mp ha
  obtain ⟨bl, bu⟩ := abs_le.mp hb
  constructor
  · exact ⟨Real.lt_sqrt_of_sq_lt (by linarith), (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩
  · exact ⟨(lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (Real.lt_sqrt_of_sq_lt (by linarith)),
      (div_lt_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
        ((Real.sqrt_lt' (by norm_num)).mpr (by linarith))⟩

private theorem J_eq_overlap (ha : 0 < A) (hb : 0 < B)
    (hr : √A < 1 / 2 + √B / 2) (hβ : 0 < beta A B) :
    J A B = π * B / 4 - π * area A B / beta A B := by
  have hs : (√B / 2)^2 = B / 4 := by rw [div_pow, sq_sqrt hb.le]; norm_num
  rw [J, L, ite_eq_right hr.not_ge, sq_sqrt ha.le, hs]
  change π * (2 * C A B - alpha A B) / (4 * beta A B) = _
  unfold area
  field_simp
  ring

theorem J_eq (ha : Near A) (hb : Near B) :
    J A B = π * B / 4 - π * area A B / beta A B := by
  obtain ⟨⟨_, hr⟩, ht, _⟩ := radii_bounds ha hb
  exact J_eq_overlap ha.pos hb.pos (by linarith) (beta_pos ha hb)

theorem C_center : C (1 / 3) (1 / 3) = √3 / 6 := by
  unfold C p
  refine (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr ?_
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem alpha_center : alpha (1 / 3) (1 / 3) = π / 6 := by
  rw [alpha, C_center, ← Real.arctan_inv_sqrt_three]
  congr 1
  unfold p
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem beta_center : beta (1 / 3) (1 / 3) = π / 3 := by
  rw [beta, C_center, ← Real.arctan_sqrt_three]
  congr 1
  unfold q
  ring

theorem area_center : area (1 / 3) (1 / 3) = 5 * π / 72 - √3 / 12 := by
  rw [area, alpha_center, beta_center, C_center]
  ring

theorem J_center : π / 4 + J (1 / 3) (1 / 3) + J (1 / 3) (1 / 3) = √3 / 2 := by
  rw [J_eq near_center near_center, area_center, beta_center]
  have hπ := Real.pi_pos
  field_simp
  ring

/-! Differentiation in squared variables. All path derivatives are ordinary real
derivatives, including at the boundary of the closed box. -/

section Derivatives

variable {f g : ℝ → ℝ} {df dg s : ℝ}

private theorem hasDerivAt_angle (hf : HasDerivAt f df s) (hg : HasDerivAt g dg s)
    (hg0 : 0 < g s) (hr : 0 < f s - g s ^ 2) :
    HasDerivAt (fun t => arctan (√(f t - g t ^ 2) / g t))
      ((g s * df - 2 * f s * dg) / (2 * f s * √(f s - g s ^ 2))) s := by
  have hf0 : 0 < f s := by nlinarith [sq_nonneg (g s)]
  have hc := Real.sqrt_pos.mpr hr
  have he : 1 + (√(f s - g s ^ 2) / g s)^2 = f s / g s ^ 2 := by
    rw [div_pow, sq_sqrt hr.le]
    field_simp
    ring
  refine (((hf.sub (hg.pow 2)).sqrt hr.ne' |>.div hg hg0.ne').arctan).congr_deriv ?_
  simp only [Pi.div_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, he]
  field_simp
  rw [Real.sq_sqrt hr.le]
  ring

private theorem hasDerivAt_p (hf : HasDerivAt f df s) (hg : HasDerivAt g dg s) :
    HasDerivAt (fun t => p (f t) (g t)) (df - dg / 4) s :=
  (hf.add_const (1 / 4)).sub (hg.div_const 4)

private theorem hasDerivAt_q (hf : HasDerivAt f df s) (hg : HasDerivAt g dg s) :
    HasDerivAt (fun t => q (f t) (g t)) (df + dg / 4) s :=
  (hf.add (hg.div_const 4)).sub_const (1 / 4)

private theorem hasDerivAt_C (hf : HasDerivAt f df s) (hg : HasDerivAt g dg s)
    (ha : Near (f s)) (hb : Near (g s)) :
    HasDerivAt (fun t => C (f t) (g t))
      ((df - 2 * p (f s) (g s) * (df - dg / 4)) / (2 * C (f s) (g s))) s := by
  have hr : 0 < f s - p (f s) (g s) ^ 2 := by linarith only [(radicand_bounds ha hb).1]
  refine ((hf.sub ((hasDerivAt_p hf hg).pow 2)).sqrt hr.ne').congr_deriv ?_
  simp [C]

theorem hasDerivAt_alpha (hf : HasDerivAt f df s) (hg : HasDerivAt g dg s)
    (ha : Near (f s)) (hb : Near (g s)) :
    HasDerivAt (fun t => alpha (f t) (g t))
      ((p (f s) (g s) * df - 2 * f s * (df - dg / 4)) /
        (2 * f s * C (f s) (g s))) s :=
  hasDerivAt_angle hf (hasDerivAt_p hf hg)
    (by linarith only [(p_bounds ha hb).1]) (by linarith only [(radicand_bounds ha hb).1])

def betaA (A B : ℝ) : ℝ := -p A B / (2 * A * C A B)
def betaB (A B : ℝ) : ℝ := (A - B / 4 - 1 / 4) / (2 * B * C A B)

theorem hasDerivAt_beta (hf : HasDerivAt f df s) (hg : HasDerivAt g dg s)
    (ha : Near (f s)) (hb : Near (g s)) :
    HasDerivAt (fun t => beta (f t) (g t))
      (betaA (f s) (g s) * df + betaB (f s) (g s) * dg) s := by
  have he (x y : ℝ) : x * y - q x y ^ 2 = x - p x y ^ 2 := by unfold q p; ring
  have hr : 0 < f s * g s - q (f s) (g s) ^ 2 := by
    rw [he]
    linarith only [(radicand_bounds ha hb).1]
  have h := hasDerivAt_angle (hf.mul hg) (hasDerivAt_q hf hg) (q_pos ha hb) hr
  simp only [Pi.mul_apply, he] at h
  refine h.congr_deriv ?_
  unfold betaA betaB
  have hA := ha.pos
  have hB := hb.pos
  have hC := C_pos ha hb
  unfold C at hC ⊢
  field_simp
  unfold p q
  ring

theorem hasDerivAt_area (hf : HasDerivAt f df s) (hg : HasDerivAt g dg s)
    (ha : Near (f s)) (hb : Near (g s)) :
    HasDerivAt (fun t => area (f t) (g t))
      (-(C (f s) (g s) / (2 * f s)) * df + beta (f s) (g s) / 4 * dg) s := by
  have hα := hasDerivAt_alpha hf hg ha hb
  have hβ := hasDerivAt_beta hf hg ha hb
  have hc := hasDerivAt_C hf hg ha hb
  refine (((hα.div_const 4).add ((hg.mul hβ).div_const 4)).sub (hc.div_const 2)).congr_deriv ?_
  unfold betaA betaB
  have hA := ha.pos
  have hB := hb.pos
  have hC := C_pos ha hb
  field_simp
  ring_nf
  rw [C_sq ha hb]
  unfold p
  ring

/-- The partial derivatives of the gain in squared coordinates. -/
def JA (A B : ℝ) : ℝ :=
  π / beta A B * (C A B / (2 * A) + area A B * betaA A B / beta A B)

def JB (A B : ℝ) : ℝ := π * area A B * betaB A B / beta A B ^ 2

theorem hasDerivAt_J (hf : HasDerivAt f df s) (hg : HasDerivAt g dg s)
    (ha : Near (f s)) (hb : Near (g s)) :
    HasDerivAt (fun t => J (f t) (g t))
      (JA (f s) (g s) * df + JB (f s) (g s) * dg) s := by
  have hβ := hasDerivAt_beta hf hg ha hb
  have hF := hasDerivAt_area hf hg ha hb
  have hpos := beta_pos ha hb
  have h := ((hg.const_mul π).div_const 4).sub ((hF.const_mul π).div hβ hpos.ne')
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold JA JB
    have hA := ha.pos
    field_simp
    ring
  · obtain ⟨⟨_, hr⟩, ht, _⟩ := radii_bounds ha hb
    have hi : √(f s) < 1 / 2 + √(g s) / 2 := by linarith
    have hlt := hf.continuousAt.sqrt.eventually_lt
      (continuousAt_const.add (hg.continuousAt.sqrt.div_const 2)) hi
    filter_upwards [hlt, hf.continuousAt.eventually (lt_mem_nhds ha.pos),
      hg.continuousAt.eventually (lt_mem_nhds hb.pos),
      hβ.continuousAt.eventually (lt_mem_nhds hpos)] with t h1 h2 h3 h4
    exact J_eq_overlap h2 h3 h1 h4

end Derivatives

/-! Quantitative estimates on the whole box. -/

theorem segment_mvt (F D : ℝ → ℝ)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt F (D s) s) :
    ∃ s ∈ Ioo (0 : ℝ) 1, F 1 - F 0 = D s := by
  have hc : ContinuousOn F (Icc 0 1) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope F D zero_lt_one hc
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  exact ⟨s, hs, by simpa using he.symm⟩

private def ray (d s : ℝ) : ℝ := 1 / 3 + s * d

private theorem ray_deriv (d s : ℝ) : HasDerivAt (ray d) d s := by
  exact (((hasDerivAt_id' s).mul_const d).const_add (1 / 3)).congr_deriv (one_mul d)

private theorem abs_scale {s d : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hd : |d| ≤ 0.001) :
    |s * d| ≤ 0.001 := by
  rw [abs_mul, abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans hd

private theorem ray_near {s d : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hd : |d| ≤ 0.001) :
    Near (ray d s) := by
  simpa only [Near, ray, add_sub_cancel_left] using abs_scale hs hd

private theorem center_mvt (G U V : ℝ → ℝ → ℝ)
    (hd : ∀ {f g : ℝ → ℝ} {df dg s : ℝ}, HasDerivAt f df s → HasDerivAt g dg s →
      Near (f s) → Near (g s) →
      HasDerivAt (fun t => G (f t) (g t)) (U (f s) (g s) * df + V (f s) (g s) * dg) s)
    (ha : Near A) (hb : Near B) :
    ∃ x y, Near x ∧ Near y ∧
      G A B - G (1 / 3) (1 / 3) = U x y * (A - 1 / 3) + V x y * (B - 1 / 3) := by
  let f := ray (A - 1 / 3)
  let g := ray (B - 1 / 3)
  obtain ⟨s, hs, he⟩ := segment_mvt (fun t => G (f t) (g t))
    (fun t => U (f t) (g t) * (A - 1 / 3) + V (f t) (g t) * (B - 1 / 3))
    (fun t ht => hd (ray_deriv _ _) (ray_deriv _ _) (ray_near ht ha) (ray_near ht hb))
  have hfa : Near (f s) := ray_near (Ioo_subset_Icc_self hs) ha
  have hgb : Near (g s) := ray_near (Ioo_subset_Icc_self hs) hb
  have hf1 : f 1 = A := by unfold f ray; ring
  have hg1 : g 1 = B := by unfold g ray; ring
  have hf0 : f 0 = 1 / 3 := by unfold f ray; ring
  have hg0 : g 0 = 1 / 3 := by unfold g ray; ring
  rw [hf1, hg1, hf0, hg0] at he
  exact ⟨f s, g s, hfa, hgb, he⟩

/-- Uniform bounds for two coefficients give an error bound from the center
by one application of the mean value theorem. -/
private theorem deviation (G U V : ℝ → ℝ → ℝ) (M N : ℝ)
    (hd : ∀ {f g : ℝ → ℝ} {df dg s : ℝ}, HasDerivAt f df s → HasDerivAt g dg s →
      Near (f s) → Near (g s) →
      HasDerivAt (fun t => G (f t) (g t)) (U (f s) (g s) * df + V (f s) (g s) * dg) s)
    (hu : ∀ {x y : ℝ}, Near x → Near y → |U x y| ≤ M)
    (hv : ∀ {x y : ℝ}, Near x → Near y → |V x y| ≤ N)
    (ha : Near A) (hb : Near B) :
    |G A B - G (1 / 3) (1 / 3)| ≤ M * 0.001 + N * 0.001 := by
  obtain ⟨x, y, hfa, hgb, he⟩ := center_mvt G U V hd ha hb
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul (hu hfa hgb) ha (abs_nonneg _) ((abs_nonneg _).trans (hu hfa hgb))
  · exact mul_le_mul (hv hfa hgb) hb (abs_nonneg _) ((abs_nonneg _).trans (hv hfa hgb))

private theorem denominator_bounds (ha : Near A) (hb : Near B) {X : ℝ} (hx : Near X) :
    0.191 < 2 * X * C A B ∧ 2 * X * C A B < 0.194 := by
  obtain ⟨xl, xu⟩ := hx.bounds
  obtain ⟨cl, cu⟩ := C_bounds ha hb
  constructor
  · calc
      _ < 2 * (0.3323 : ℝ) * 0.2882 := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 2 * (0.3344 : ℝ) * 0.2892 := by gcongr
      _ < _ := by norm_num

theorem betaA_bounds (ha : Near A) (hb : Near B) :
    2.57 < -betaA A B ∧ -betaA A B < 2.63 := by
  obtain ⟨dl, du⟩ := denominator_bounds ha hb ha
  obtain ⟨pl, pu⟩ := p_bounds ha hb
  have hd : 0 < 2 * A * C A B := by linarith
  rw [betaA, neg_div, neg_neg, lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor <;> linarith

theorem betaB_bound (ha : Near A) (hb : Near B) : |betaB A B| < 0.007 := by
  have dl := (denominator_bounds ha hb hb).1
  have hd : 0 < 2 * B * C A B := by linarith
  obtain ⟨al, au⟩ := abs_le.mp ha
  obtain ⟨bl, bu⟩ := abs_le.mp hb
  rw [betaB, abs_div, abs_of_pos hd, div_lt_iff₀ hd, abs_lt]
  constructor <;> linarith

theorem beta_bounds (ha : Near A) (hb : Near B) : 1.040 < beta A B ∧ beta A B < 1.055 := by
  have h := deviation beta betaA betaB 2.63 0.007 hasDerivAt_beta
    (by
      intro x y hx hy
      obtain ⟨hl, hu⟩ := betaA_bounds hx hy
      rw [abs_le]
      constructor <;> linarith)
    (fun hx hy => (betaB_bound hx hy).le) ha hb
  rw [beta_center, abs_le] at h
  constructor <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]

theorem areaA_bounds (ha : Near A) (hb : Near B) :
    0.429 < C A B / (2 * A) ∧ C A B / (2 * A) < 0.437 := by
  obtain ⟨al, au⟩ := ha.bounds
  obtain ⟨cl, cu⟩ := C_bounds ha hb
  have hd : 0 < 2 * A := by linarith
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor <;> linarith

theorem area_bounds (ha : Near A) (hb : Near B) : 0.072 < area A B ∧ area A B < 0.075 := by
  have h := deviation area (fun x y => -(C x y / (2 * x))) (fun x y => beta x y / 4)
    0.437 0.264 hasDerivAt_area
    (by
      intro x y hx hy
      obtain ⟨hl, hu⟩ := areaA_bounds hx hy
      rw [abs_le]
      constructor <;> linarith)
    (by
      intro x y hx hy
      obtain ⟨hl, hu⟩ := beta_bounds hx hy
      rw [abs_le]
      constructor <;> linarith) ha hb
  rw [area_center, abs_le] at h
  have hl : (1.732 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hu : √3 < (1.733 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]

theorem multiplier_bounds (ha : Near A) (hb : Near B) :
    2.42 < -betaA A B / beta A B ∧ -betaA A B / beta A B < 2.55 := by
  have hβ := beta_pos ha hb
  obtain ⟨al, au⟩ := betaA_bounds ha hb
  obtain ⟨bl, bu⟩ := beta_bounds ha hb
  rw [lt_div_iff₀ hβ, div_lt_iff₀ hβ]
  constructor <;> linarith

theorem JA_bounds (ha : Near A) (hb : Near B) : 0.70 < JA A B ∧ JA A B < 0.81 := by
  obtain ⟨fl, fu⟩ := area_bounds ha hb
  obtain ⟨cl, cu⟩ := areaA_bounds ha hb
  obtain ⟨ml, mu⟩ := multiplier_bounds ha hb
  obtain ⟨bl, bu⟩ := beta_bounds ha hb
  have hβ := beta_pos ha hb
  have hf : 0 < area A B := by linarith
  have hm : 0 < -betaA A B / beta A B := by linarith
  have hlo : (0.072 : ℝ) * 2.42 ≤ area A B * (-betaA A B / beta A B) := by gcongr
  have hhi : area A B * (-betaA A B / beta A B) ≤ 0.075 * 2.55 := by gcongr
  have he : JA A B = π / beta A B *
      (C A B / (2 * A) - area A B * (-betaA A B / beta A B)) := by unfold JA; ring
  rw [he]
  have hp := Real.pi_pos
  have hpl := Real.pi_gt_d6
  have hpu := Real.pi_lt_d6
  constructor
  · calc
      _ < 3.141592 / 1.055 * (0.429 - 0.075 * 2.55 : ℝ) := by norm_num
      _ ≤ _ := mul_le_mul (by gcongr) (sub_le_sub cl.le hhi) (by norm_num) (by positivity)
  · calc
      _ ≤ 3.141593 / 1.040 * (0.437 - 0.072 * 2.42 : ℝ) :=
        mul_le_mul_of_nonneg_left (sub_le_sub cu.le hlo) (by positivity) |>.trans
          (mul_le_mul_of_nonneg_right (by gcongr) (by norm_num))
      _ < _ := by norm_num

theorem JB_bound (ha : Near A) (hb : Near B) : |JB A B| < 0.002 := by
  obtain ⟨fl, fu⟩ := area_bounds ha hb
  have hf : 0 < area A B := by linarith
  have hb' := betaB_bound ha hb
  have hl := (beta_bounds ha hb).1
  have hp := Real.pi_lt_d6
  rw [JB, abs_div, abs_mul, abs_mul, abs_of_pos pi_pos, abs_of_pos hf,
    abs_of_nonneg (sq_nonneg (beta A B))]
  calc
    _ ≤ (3.141593 : ℝ) * 0.075 * 0.007 / 1.040 ^ 2 := by gcongr
    _ < _ := by norm_num

theorem J_partials (ha : Near A) (hb : Near B) :
    (HasDerivAt (fun x => J x B) (JA A B) A ∧ 0.70 < JA A B ∧ JA A B < 0.81) ∧
    (HasDerivAt (J A) (JB A B) B ∧ |JB A B| < 0.002) := by
  refine ⟨⟨?_, JA_bounds ha hb⟩, ⟨?_, JB_bound ha hb⟩⟩
  · exact (hasDerivAt_J (hasDerivAt_id' A) (hasDerivAt_const A B) ha hb).congr_deriv (by ring)
  · exact (hasDerivAt_J (hasDerivAt_const B A) (hasDerivAt_id' B) ha hb).congr_deriv (by ring)

/-- Comparison with the central gain using coefficients evaluated at a common point. -/
theorem J_comparison (ha : Near A) (hb : Near B) :
    ∃ m n : ℝ, (0.70 < m ∧ m < 0.81) ∧ |n| < 0.002 ∧
      J A B - J (1 / 3) (1 / 3) = m * (A - 1 / 3) + n * (B - 1 / 3) := by
  obtain ⟨x, y, hx, hy, he⟩ := center_mvt J JA JB hasDerivAt_J ha hb
  exact ⟨JA x y, JB x y, JA_bounds hx hy, JB_bound hx hy, he⟩

/-! The determinant and its inverse square root, in the deviations
a = 2/3 - x, b = 2/3 - y, c = 2/3 - z. -/

def D (a b c : ℝ) : ℝ :=
  4 * (2 / 3 - a) * (2 / 3 - b) - ((2 / 3 - a) + (2 / 3 - b) - (2 / 3 - c)) ^ 2

def density (a b c : ℝ) : ℝ := (√(D a b c))⁻¹

def dU (u a b c : ℝ) : ℝ := u ^ 3 * (2 / 3 + a - b - c)

variable {a b c u : ℝ}

theorem D_bounds (ha : |a| ≤ 0.001) (hb : |b| ≤ 0.001) (hc : |c| ≤ 0.001) :
    1.329 < D a b c ∧ D a b c < 1.338 := by
  have he : D a b c = 4 / 3 - 4 / 3 * (a + b + c) + (a + b + c)^2 -
      2 * (a^2 + b^2 + c^2) := by unfold D; ring
  obtain ⟨al, au⟩ := abs_le.mp ha
  obtain ⟨bl, bu⟩ := abs_le.mp hb
  obtain ⟨cl, cu⟩ := abs_le.mp hc
  have hs : -(0.003 : ℝ) ≤ a + b + c ∧ a + b + c ≤ 0.003 := by constructor <;> linarith
  rw [he]
  constructor
  · linarith only [sq_le_sq' al au, sq_le_sq' bl bu, sq_le_sq' cl cu, hs.2, sq_nonneg (a+b+c)]
  · linarith only [sq_le_sq' hs.1 hs.2, hs.1, sq_nonneg a, sq_nonneg b, sq_nonneg c]

theorem density_bounds (ha : |a| ≤ 0.001) (hb : |b| ≤ 0.001) (hc : |c| ≤ 0.001) :
    0.864 < density a b c ∧ density a b c < 0.869 := by
  obtain ⟨dl, du⟩ := D_bounds ha hb hc
  have hl : 1.152 < √(D a b c) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hu : √(D a b c) < 1.157 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hp : 0 < √(D a b c) := by linarith
  rw [density, ← one_div, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

theorem density_eq_of_det (hu : 0 < u) (hdet : D a b c * u^2 = 1) : density a b c = u := by
  have he : D a b c = (u⁻¹)^2 := by
    rw [inv_pow, ← one_div]
    exact (eq_div_iff (by positivity)).mpr hdet
  rw [density, he, Real.sqrt_sq (by positivity), inv_inv]

theorem density_center : density 0 0 0 = √3 / 2 := by
  apply density_eq_of_det (by positivity)
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num [D]

theorem dU_bounds (hu : 0.864 < u ∧ u < 0.869)
    (ha : |a| ≤ 0.001) (hb : |b| ≤ 0.001) (hc : |c| ≤ 0.001) :
    0.42 < dU u a b c ∧ dU u a b c < 0.45 := by
  obtain ⟨al, au⟩ := abs_le.mp ha
  obtain ⟨bl, bu⟩ := abs_le.mp hb
  obtain ⟨cl, cu⟩ := abs_le.mp hc
  have hl : 0.663 ≤ 2 / 3 + a - b - c := by linarith
  have hh : 2 / 3 + a - b - c ≤ 0.670 := by linarith
  have hp : 0 < u := by linarith [hu.1]
  obtain ⟨ul, uu⟩ := hu
  unfold dU
  constructor
  · calc
      _ < (0.864 : ℝ) ^ 3 * 0.663 := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (0.869 : ℝ) ^ 3 * 0.670 := by gcongr
      _ < _ := by norm_num

section DensityDerivatives

variable {f g k : ℝ → ℝ} {df dg dk s : ℝ}

private theorem hasDerivAt_D (hf : HasDerivAt f df s) (hg : HasDerivAt g dg s)
    (hk : HasDerivAt k dk s) :
    HasDerivAt (fun t => D (f t) (g t) (k t))
      (-2 * ((2 / 3 + f s - g s - k s) * df + (2 / 3 + g s - k s - f s) * dg +
        (2 / 3 + k s - f s - g s) * dk)) s := by
  have hx := hf.const_sub (2 / 3)
  have hy := hg.const_sub (2 / 3)
  have hz := hk.const_sub (2 / 3)
  refine (((hx.const_mul 4).mul hy).sub (((hx.add hy).sub hz).pow 2)).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.add_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem hasDerivAt_density (hf : HasDerivAt f df s) (hg : HasDerivAt g dg s)
    (hk : HasDerivAt k dk s) (ha : |f s| ≤ 0.001) (hb : |g s| ≤ 0.001) (hc : |k s| ≤ 0.001) :
    HasDerivAt (fun t => density (f t) (g t) (k t))
      (dU (density (f s) (g s) (k s)) (f s) (g s) (k s) * df +
       dU (density (f s) (g s) (k s)) (g s) (k s) (f s) * dg +
       dU (density (f s) (g s) (k s)) (k s) (f s) (g s) * dk) s := by
  have hd : 0 < D (f s) (g s) (k s) := by linarith only [(D_bounds ha hb hc).1]
  have hr := Real.sqrt_pos.mpr hd
  refine (((hasDerivAt_D hf hg hk).sqrt hd.ne').inv hr.ne').congr_deriv ?_
  unfold dU density
  field_simp

end DensityDerivatives

theorem density_partials (ha : |a| ≤ 0.001) (hb : |b| ≤ 0.001) (hc : |c| ≤ 0.001) :
    HasDerivAt (fun x => density x b c) (dU (density a b c) a b c) a ∧
    HasDerivAt (fun x => density a x c) (dU (density a b c) b c a) b ∧
    HasDerivAt (density a b) (dU (density a b c) c a b) c := by
  refine ⟨?_, ?_, ?_⟩
  · exact (hasDerivAt_density (hasDerivAt_id' a) (hasDerivAt_const a b)
      (hasDerivAt_const a c) ha hb hc).congr_deriv (by ring)
  · exact (hasDerivAt_density (hasDerivAt_const b a) (hasDerivAt_id' b)
      (hasDerivAt_const b c) ha hb hc).congr_deriv (by ring)
  · exact (hasDerivAt_density (hasDerivAt_const c a) (hasDerivAt_const c b)
      (hasDerivAt_id' c) ha hb hc).congr_deriv (by ring)

/-! Strict comparison along the segment. -/

/-- Excess of the second density bound over the determinant density. -/
def E (a b c : ℝ) : ℝ :=
  π / 4 + J (1 / 3 + a) (1 / 3 + c) + J (1 / 3 + b) (1 / 3 + c) - density a b c

def Ea (a b c : ℝ) : ℝ := JA (1 / 3 + a) (1 / 3 + c) - dU (density a b c) a b c
def Eb (a b c : ℝ) : ℝ := JA (1 / 3 + b) (1 / 3 + c) - dU (density a b c) b c a
def Ec (a b c : ℝ) : ℝ :=
  JB (1 / 3 + a) (1 / 3 + c) + JB (1 / 3 + b) (1 / 3 + c) - dU (density a b c) c a b

theorem E_center : E 0 0 0 = 0 := by
  simp only [E, add_zero, J_center, density_center, sub_self]

private theorem near_add (ha : |a| ≤ 0.001) : Near (1 / 3 + a) := by
  simpa only [Near, add_sub_cancel_left] using ha

theorem E_bounds (ha : |a| ≤ 0.001) (hb : |b| ≤ 0.001) (hc : |c| ≤ 0.001) :
    (0.25 < Ea a b c ∧ Ea a b c < 0.39) ∧
    (0.25 < Eb a b c ∧ Eb a b c < 0.39) ∧
    (-0.454 < Ec a b c ∧ Ec a b c < -0.416) := by
  have hu := density_bounds ha hb hc
  refine ⟨?_, ?_, ?_⟩
  · unfold Ea
    constructor <;> linarith [JA_bounds (near_add ha) (near_add hc), dU_bounds hu ha hb hc]
  · unfold Eb
    constructor <;> linarith [JA_bounds (near_add hb) (near_add hc), dU_bounds hu hb hc ha]
  · unfold Ec
    have h1 := abs_lt.mp (JB_bound (near_add ha) (near_add hc))
    have h2 := abs_lt.mp (JB_bound (near_add hb) (near_add hc))
    constructor <;> linarith [dU_bounds hu hc ha hb]

theorem hasDerivAt_E {f g k : ℝ → ℝ} {df dg dk s : ℝ}
    (hf : HasDerivAt f df s) (hg : HasDerivAt g dg s) (hk : HasDerivAt k dk s)
    (ha : |f s| ≤ 0.001) (hb : |g s| ≤ 0.001) (hc : |k s| ≤ 0.001) :
    HasDerivAt (fun t => E (f t) (g t) (k t))
      (Ea (f s) (g s) (k s) * df + Eb (f s) (g s) (k s) * dg +
        Ec (f s) (g s) (k s) * dk) s := by
  have h1 := hasDerivAt_J (hf.const_add (1 / 3)) (hk.const_add (1 / 3)) (near_add ha) (near_add hc)
  have h2 := hasDerivAt_J (hg.const_add (1 / 3)) (hk.const_add (1 / 3)) (near_add hb) (near_add hc)
  have hu := hasDerivAt_density hf hg hk ha hb hc
  refine (((h1.const_add (π / 4)).add h2).sub hu).congr_deriv ?_
  unfold Ea Eb Ec
  ring

/-- The lower bound is uniform over all admissible directions. The constant
0.013 is half the smaller margin, 0.416 - 0.39, for the direction (0,-1,-1). -/
theorem directional_lower_bound {P Q R : ℝ}
    (hp : 0.25 < P ∧ P < 0.39) (hq : 0.25 < Q ∧ Q < 0.39)
    (hr : -0.454 < R ∧ R < -0.416)
    (ha : 0 ≤ a) (hab : b ≤ a) (hbc : c ≤ b) :
    0.013 * (|a| + |b| + |c|) ≤ P * a + Q * b + R * c := by
  have hpa : 0.25 * a ≤ P * a := mul_le_mul_of_nonneg_right hp.1.le ha
  have hrc : 0.416 * (b - c) ≤ -R * (b - c) :=
    mul_le_mul_of_nonneg_right (by linarith [hr.2]) (sub_nonneg.mpr hbc)
  rw [abs_of_nonneg ha]
  rcases le_or_gt 0 b with hb | hb
  · have hqb : 0.25 * b ≤ Q * b := mul_le_mul_of_nonneg_right hq.1.le hb
    have hrb : -0.454 * b ≤ R * b := mul_le_mul_of_nonneg_right hr.1.le hb
    have hc : |c| ≤ b + (b - c) := abs_le.mpr (by constructor <;> linarith)
    rw [abs_of_nonneg hb]
    linarith
  · have hqb : 0.39 * b ≤ Q * b := mul_le_mul_of_nonpos_right hq.2.le hb.le
    have hrb : -0.416 * b ≤ R * b := mul_le_mul_of_nonpos_right hr.2.le hb.le
    rw [abs_of_neg hb, abs_of_neg (lt_of_le_of_lt hbc hb)]
    linarith

theorem directional_pos {P Q R : ℝ}
    (hp : 0.25 < P ∧ P < 0.39) (hq : 0.25 < Q ∧ Q < 0.39)
    (hr : -0.454 < R ∧ R < -0.416)
    (ha : 0 ≤ a) (hab : b ≤ a) (hbc : c ≤ b) (hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    0 < P * a + Q * b + R * c := by
  refine lt_of_lt_of_le ?_ (directional_lower_bound hp hq hr ha hab hbc)
  apply mul_pos (by norm_num)
  by_contra! h
  have hn := abs_nonneg a
  have hm := abs_nonneg b
  have hl := abs_nonneg c
  exact hne ⟨abs_eq_zero.mp (by linarith), abs_eq_zero.mp (by linarith),
    abs_eq_zero.mp (by linarith)⟩

/-- The mean value theorem compares both gains and the density at one common
point of the segment. -/
theorem E_lower_bound (ha : |a| ≤ 0.001) (hb : |b| ≤ 0.001) (hc : |c| ≤ 0.001)
    (ha0 : 0 ≤ a) (hab : b ≤ a) (hbc : c ≤ b) :
    0.013 * (|a| + |b| + |c|) ≤ E a b c := by
  have hm (d t : ℝ) : HasDerivAt (fun x => x * d) d t :=
    ((hasDerivAt_id' t).mul_const d).congr_deriv (one_mul d)
  obtain ⟨s, hs, he⟩ := segment_mvt (fun t => E (t * a) (t * b) (t * c))
    (fun t => Ea (t * a) (t * b) (t * c) * a + Eb (t * a) (t * b) (t * c) * b +
      Ec (t * a) (t * b) (t * c) * c)
    (fun t ht => hasDerivAt_E (hm a t) (hm b t) (hm c t)
      (abs_scale ht ha) (abs_scale ht hb) (abs_scale ht hc))
  have hi := Ioo_subset_Icc_self hs
  obtain ⟨hp, hq, hr⟩ := E_bounds (abs_scale hi ha) (abs_scale hi hb) (abs_scale hi hc)
  simp only [one_mul, zero_mul, E_center, sub_zero] at he
  rw [he]
  exact directional_lower_bound hp hq hr ha0 hab hbc

theorem zero_of_second_bound (ha : |a| ≤ 0.001) (hb : |b| ≤ 0.001) (hc : |c| ≤ 0.001)
    (ha0 : 0 ≤ a) (hab : b ≤ a) (hbc : c ≤ b) (he : E a b c ≤ 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hl := E_lower_bound ha hb hc ha0 hab hbc
  have hn := abs_nonneg a
  have hm := abs_nonneg b
  have ho := abs_nonneg c
  exact ⟨abs_eq_zero.mp (by linarith), abs_eq_zero.mp (by linarith),
    abs_eq_zero.mp (by linarith)⟩

/-- Admissibility of the two equal radii in the second density bound.
Both gaps are in the overlap range and the separation constraint is sharp. -/
theorem triangle_radii {x y z : ℝ}
    (hx : |x - 2 / 3| ≤ 0.001) (hy : |y - 2 / 3| ≤ 0.001) (hz : |z - 2 / 3| ≤ 0.001) :
    let t := √(1 - z) / 2
    0 < t ∧ t ≤ 1 / 2 ∧ 2 * t = √(max 0 (1 - z)) ∧
    (1 / 2 ≤ √(1 - x) ∧ √(1 - x) < 1 / 2 + t) ∧
    (1 / 2 ≤ √(1 - y) ∧ √(1 - y) < 1 / 2 + t) := by
  have h (w : ℝ) (hw : |w - 2 / 3| ≤ 0.001) : Near (1 - w) := by
    rw [Near, show 1 - w - 1 / 3 = -(w - 2 / 3) by ring, abs_neg]
    exact hw
  obtain ⟨⟨xl, xu⟩, tl, tu⟩ := radii_bounds (h x hx) (h z hz)
  obtain ⟨⟨yl, yu⟩, _⟩ := radii_bounds (h y hy) (h z hz)
  dsimp only
  rw [max_eq_right (h z hz).pos.le]
  refine ⟨by linarith, by linarith, by ring, ?_, ?_⟩ <;> constructor <;> linarith

/-- In the triangular box the second bound forces both gains to take their
central values and fixes the determinant density. -/
theorem triangle_endpoint {x y z u : ℝ}
    (hx : |x - 2 / 3| ≤ 0.001) (hy : |y - 2 / 3| ≤ 0.001) (hz : |z - 2 / 3| ≤ 0.001)
    (hxy : x ≤ y) (hyz : y ≤ z) (hxmax : x ≤ 2 / 3)
    (hu : 0 < u) (hdet : (4 * x * y - (x + y - z)^2) * u^2 = 1)
    (hgain : π / 4 + L (√(1 - z) / 2) (√(1 - x)) +
      L (√(1 - z) / 2) (√(1 - y)) ≤ u) :
    x = 2 / 3 ∧ y = 2 / 3 ∧ z = 2 / 3 ∧ u = √3 / 2 := by
  have ha : |2 / 3 - x| ≤ 0.001 := by rw [abs_sub_comm]; exact hx
  have hb : |2 / 3 - y| ≤ 0.001 := by rw [abs_sub_comm]; exact hy
  have hc : |2 / 3 - z| ≤ 0.001 := by rw [abs_sub_comm]; exact hz
  have hd : density (2 / 3 - x) (2 / 3 - y) (2 / 3 - z) = u :=
    density_eq_of_det hu (by simpa only [D, sub_sub_cancel] using hdet)
  have hi (t : ℝ) : 1 / 3 + (2 / 3 - t) = 1 - t := by ring
  have he : E (2 / 3 - x) (2 / 3 - y) (2 / 3 - z) ≤ 0 := by
    rw [E, hd, hi, hi, hi, J, J]
    exact sub_nonpos.mpr hgain
  obtain ⟨xa, yb, zc⟩ := zero_of_second_bound ha hb hc (sub_nonneg.mpr hxmax)
    (sub_le_sub_left hxy _) (sub_le_sub_left hyz _) he
  rw [xa, yb, zc, density_center] at hd
  exact ⟨(sub_eq_zero.mp xa).symm, (sub_eq_zero.mp yb).symm,
    (sub_eq_zero.mp zc).symm, hd.symm⟩

/-- The planar minimum alone supplies the sign of the first deviation. -/
theorem shortest_le {x y z u : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ x + y)
    (hmin : √3 / 2 ≤ u) (hdet : (4 * x * y - (x + y - z)^2) * u^2 = 1) :
    x ≤ 2 / 3 := by
  have hu : 0 < u := lt_of_lt_of_le (by positivity) hmin
  have hu2 : 3 / 4 ≤ u ^ 2 := by
    calc
      _ = (√3 / 2) ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      _ ≤ _ := by gcongr
  by_contra! hx
  have hx0 : 0 < x := by linarith
  have hs : (x + y - z)^2 ≤ x^2 := sq_le_sq' (by linarith) (by linarith)
  have ht : 4 / 3 < 4 * x * y - (x + y - z)^2 := by
    nlinarith only [hs, mul_nonneg hx0.le (sub_nonneg.mpr hxy),
      mul_pos (sub_pos.mpr hx) (show 0 < x + 2 / 3 by positivity)]
  linarith only [mul_lt_mul_of_pos_right ht (sq_pos_of_pos hu), hdet, hu2]

/-- A version taking the planar minimum, without assuming x ≤ 2/3. -/
theorem triangle_endpoint_of_density {x y z u : ℝ}
    (hx : |x - 2 / 3| ≤ 0.001) (hy : |y - 2 / 3| ≤ 0.001) (hz : |z - 2 / 3| ≤ 0.001)
    (hxy : x ≤ y) (hyz : y ≤ z) (hmin : √3 / 2 ≤ u)
    (hdet : (4 * x * y - (x + y - z)^2) * u^2 = 1)
    (hgain : π / 4 + L (√(1 - z) / 2) (√(1 - x)) +
      L (√(1 - z) / 2) (√(1 - y)) ≤ u) :
    x = 2 / 3 ∧ y = 2 / 3 ∧ z = 2 / 3 ∧ u = √3 / 2 := by
  obtain ⟨xl, _⟩ := abs_le.mp hx
  obtain ⟨yl, _⟩ := abs_le.mp hy
  obtain ⟨_, zu⟩ := abs_le.mp hz
  have hxmax := shortest_le hxy hyz (by linarith) hmin hdet
  exact triangle_endpoint hx hy hz hxy hyz hxmax (lt_of_lt_of_le (by positivity) hmin) hdet hgain

/-- The same endpoint with the extended determinant and nonnegative part
used in the reduction to boxes. -/
theorem triangle_endpoint_of_inv_sq {x y z u : ℝ}
    (hx : |x - 2 / 3| ≤ 0.001) (hy : |y - 2 / 3| ≤ 0.001) (hz : |z - 2 / 3| ≤ 0.001)
    (hxy : x ≤ y) (hyz : y ≤ z) (hmin : √3 / 2 ≤ u)
    (hdet : 4 * x * y - (max 0 (x + y - z))^2 = 1 / u^2)
    (hgain : π / 4 + L (√(max 0 (1 - z)) / 2) (√(1 - x)) +
      L (√(max 0 (1 - z)) / 2) (√(1 - y)) ≤ u) :
    x = 2 / 3 ∧ y = 2 / 3 ∧ z = 2 / 3 ∧ u = √3 / 2 := by
  obtain ⟨xl, _⟩ := abs_le.mp hx
  obtain ⟨yl, _⟩ := abs_le.mp hy
  obtain ⟨_, zu⟩ := abs_le.mp hz
  have hu : 0 < u := lt_of_lt_of_le (by positivity) hmin
  rw [max_eq_right (show 0 ≤ x + y - z by linarith), eq_div_iff (by positivity)] at hdet
  rw [max_eq_right (show 0 ≤ 1 - z by linarith)] at hgain
  exact triangle_endpoint_of_density hx hy hz hxy hyz hmin hdet hgain

theorem L_center : L (1 / √3 / 2) (1 / √3) = √3 / 4 - π / 8 := by
  have he := J_center
  unfold J at he
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at he
  linarith

/-- Scalar saturation at the endpoint. Each individual gain must attain its
lower bound, so both of the corresponding overlap bounds are sharp. -/
theorem gains_eq_center {g k : ℝ}
    (hg : L (1 / √3 / 2) (1 / √3) ≤ g) (hk : L (1 / √3 / 2) (1 / √3) ≤ k)
    (hs : π / 4 + g + k ≤ √3 / 2) :
    g = L (1 / √3 / 2) (1 / √3) ∧ k = L (1 / √3 / 2) (1 / √3) := by
  constructor <;> linarith [L_center]

end MarkedGaps.Triangle
