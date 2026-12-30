-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.Integer
public import Layers.Angles
public import Layers.Shared

@[expose] public section
noncomputable section

namespace Layers
namespace Integer

open Real

/-! ## Section 6. Enclosing the angular loss

Angles and errors are in radians. The integer bounds for both use scale
`M`. Only successful calls to the upper arctangent routine need a bound.
-/

/-- The range and odd-multiplier facts at one vertex, with the approximation
and the finite search referring to the same error. -/
structure CornerData (θ δ : ℝ) : Prop where
  lo : π / 4 < θ
  hi : θ < π / 2
  nonneg : 0 ≤ δ
  eighth : δ ≤ π / 8
  half : δ ≤ 2 * (π / 2 - θ)
  third : δ ≤ 3 * |θ - π / 3|
  quarter : δ ≤ 4 * (θ - π / 4)
  denominator : δ = 0 ∨ ∃ m n : ℤ, 8 ≤ n ∧ Even n ∧ Odd m ∧ IsCoprime m n ∧
    θ / π = (m : ℝ) / n ∧ δ = π / n ∧
    ∃ ℓ k : ℤ, Odd ℓ ∧ |(ℓ : ℝ) * θ - k * π| = δ
  lower : ∀ ℓ k : ℤ, Odd ℓ → δ ≤ |(ℓ : ℝ) * θ - k * π|
  approx : ∀ ε : ℝ, 0 < ε → ∃ ℓ k : ℤ, Odd ℓ ∧ |(ℓ : ℝ) * θ - k * π| ≤ δ + ε

theorem exists_cornerData {θ : ℝ} (lo : π / 4 < θ) (hi : θ < π / 2) :
    ∃ δ : ℝ, CornerData θ δ := by
  obtain ⟨δ, h₀, h₈, h₂, h₃, h₄, hd, hl, ha⟩ :=
    Angles.odd_multiplier_approximation lo hi
  exact ⟨δ, lo, hi, h₀, h₈, h₂, h₃, h₄, hd, hl, ha⟩

private lemma scale_pos : (0 : ℝ) < M := by norm_num [M]

theorem scaled_pi_bounds : (Pi : ℝ) < M * π ∧ (M : ℝ) * π < Pi + 1 := by
  norm_num [Pi, M]
  constructor <;> linarith only [pi_gt_d20, pi_lt_d20]

/-! ### From the enclosed angle to the rounded penalty -/

variable {θ δ : ℝ} {l r : ℤ}

/-- A genuine even denominator meets the integer test. The two sides of
the interval use opposite roundings of π. -/
theorem CornerData.denom_le_of_ratio (h : CornerData θ δ)
    (hl : (l : ℝ) ≤ M * θ) (hr : (M : ℝ) * θ ≤ r)
    {m n : ℤ} (hn : 8 ≤ n) (he : Even n) (ho : Odd m)
    (hq : θ / π = (m : ℝ) / n) : denom l r ≤ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq' := (div_eq_div_iff pi_pos.ne' hn'.ne').mp hq
  have ha : n < 4 * m := by
    have : (n : ℝ) < 4 * m := by
      rw [← mul_lt_mul_iff_left₀ pi_pos]
      linarith only [hq', mul_lt_mul_of_pos_right h.lo hn']
    exact_mod_cast this
  have hb : 2 * m < n := by
    have : 2 * (m : ℝ) < n := by
      rw [← mul_lt_mul_iff_left₀ pi_pos]
      linarith only [hq', mul_lt_mul_of_pos_right h.hi hn']
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := by exact_mod_cast (show 0 ≤ m by omega)
  have heq : (n : ℝ) * (M * θ) = m * (M * π) := by
    linear_combination (M : ℝ) * hq'
  apply denom_le (Int.even_iff.mp he) (Int.odd_iff.mp ho) ha hb
  · have hl' : (n : ℝ) * l ≤ m * ((Pi : ℝ) + 1) := calc
      _ ≤ (n : ℝ) * (M * θ) := mul_le_mul_of_nonneg_left hl hn'.le
      _ = (m : ℝ) * (M * π) := heq
      _ ≤ _ := mul_le_mul_of_nonneg_left scaled_pi_bounds.2.le hm
    exact_mod_cast hl'
  · have hr' : (m : ℝ) * Pi ≤ n * (r : ℝ) := calc
      _ ≤ (m : ℝ) * (M * π) := mul_le_mul_of_nonneg_left scaled_pi_bounds.1.le hm
      _ = (n : ℝ) * (M * θ) := heq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hr hn'.le
    exact_mod_cast hr'

private lemma ceil_mul_bound {a d : ℤ} (hd : 0 < d) :
    (a : ℝ) ≤ (ceilRatio a d : ℝ) * d := by
  exact_mod_cast (ceilRatio_le_iff hd).mp (le_refl (ceilRatio a d))

/-- The first candidate for the angular error bound. -/
theorem CornerData.denom_bound (h : CornerData θ δ)
    (hl : (l : ℝ) ≤ M * θ) (hr : (M : ℝ) * θ ≤ r) :
    (M : ℝ) * δ ≤ ceilRatio (Pi + 1) (denom l r) := by
  have hd : 0 < denom l r := lt_of_lt_of_le (by decide) (denom_spec l r).1.1
  have hd' : (0 : ℝ) < denom l r := by exact_mod_cast hd
  apply (mul_le_mul_iff_left₀ hd').mp
  apply le_trans _ (ceil_mul_bound hd)
  rw [Int.cast_add, Int.cast_one]
  apply le_trans _ scaled_pi_bounds.2.le
  rcases h.denominator with hz | ⟨m, n, hn, he, ho, _, hq, hδ, _⟩
  · rw [hz, mul_zero, zero_mul]
    exact mul_nonneg scale_pos.le pi_pos.le
  · have hdn : (denom l r : ℝ) ≤ n :=
      by exact_mod_cast h.denom_le_of_ratio hl hr hn he ho hq
    apply (mul_le_mul_of_nonneg_left hdn (mul_nonneg scale_pos.le h.nonneg)).trans
    rw [hδ, mul_assoc, div_mul_cancel₀ _ (hd'.trans_le hdn).ne']

/-- All four candidates in the integer minimum bound the same scaled δ. -/
theorem CornerData.shift_bound (h : CornerData θ δ)
    (hl : (l : ℝ) ≤ M * θ) (hr : (M : ℝ) * θ ≤ r) :
    (M : ℝ) * δ ≤ shift l r := by
  unfold shift
  simp only [Int.cast_min, Int.cast_max]
  refine le_min (le_min (h.denom_bound hl hr) ?_) (le_min ?_ ?_)
  · push_cast
    linarith only [hl, scaled_pi_bounds.2, mul_le_mul_of_nonneg_left h.half scale_pos.le]
  · push_cast
    linarith only [hr, scaled_pi_bounds.1, mul_le_mul_of_nonneg_left h.quarter scale_pos.le]
  · have ht := mul_le_mul_of_nonneg_left h.third scale_pos.le
    rcases le_total θ (π / 3) with hθ | hθ
    · rw [abs_of_nonpos (sub_nonpos.mpr hθ)] at ht
      apply le_max_of_le_left
      push_cast
      linarith only [hl, scaled_pi_bounds.2, ht]
    · rw [abs_of_nonneg (sub_nonneg.mpr hθ)] at ht
      apply le_max_of_le_right
      push_cast
      linarith only [hr, scaled_pi_bounds.1, ht]

/-- Round the quadratic bound upward after squaring the scaled error. -/
theorem penalty_bound {d : ℤ} (h₀ : 0 ≤ δ) (hd : (M : ℝ) * δ ≤ d) :
    (M : ℝ) * (1 - cos δ) ≤ ceilRatio (sq d) (2 * M) := by
  have hs := mul_self_le_mul_self (mul_nonneg scale_pos.le h₀) hd
  have hc := ceil_mul_bound (a := sq d) (show 0 < 2 * M by norm_num [M])
  unfold sq at hc ⊢
  push_cast at hc
  have hcos : 1 - cos δ ≤ δ ^ 2 / 2 := by linarith only [one_sub_sq_div_two_le_cos (x := δ)]
  apply (mul_le_mul_of_nonneg_left hcos scale_pos.le).trans
  apply (mul_le_mul_iff_left₀ (show 0 < 2 * (M : ℝ) from mul_pos (by norm_num) scale_pos)).mp
  linarith only [hs, hc]

/-! ### The two sides of the angle interval -/

variable {q s : ℝ} {lo hi a b t u : ℤ}

private lemma CornerData.sin_pos (h : CornerData θ δ) : 0 < sin θ :=
  sin_pos_of_pos_of_lt_pi (lt_trans (by positivity) h.lo) (by linarith [h.hi, pi_pos])

private lemma CornerData.cos_pos (h : CornerData θ δ) : 0 < cos θ :=
  cos_pos_of_mem_Ioo ⟨by linarith [h.lo, pi_pos], h.hi⟩

theorem CornerData.cot_pos (h : CornerData θ δ) : 0 < cot θ := by
  rw [cot_eq_cos_div_sin]
  exact div_pos h.cos_pos h.sin_pos

/-- Upper endpoint used on its own when the lower cotangent numerator is zero. -/
theorem CornerData.half_pi_upper (h : CornerData θ δ) :
    (M : ℝ) * θ ≤ ((Pi / 2 + 1 : ℤ) : ℝ) := by
  have hp := scaled_pi_bounds.2
  norm_num [Pi] at hp ⊢
  linarith only [hp, mul_lt_mul_of_pos_left h.hi scale_pos]

/-- Lower bound via the complementary angle. Here `q` is the true scaled
square root of the determinant and `s` is the scaled cotangent numerator. -/
theorem CornerData.angle_lower (h : CornerData θ δ) (hA : YAngleBound)
    (hc : cot θ = s / q) (hl₀ : 0 < lo) (hl : (lo : ℝ) ≤ q)
    (ha : s ≤ a) (ht : angle a lo = some t) :
    ((max (Pi / 4) (Pi / 2 - t) : ℤ) : ℝ) ≤ M * θ := by
  have hl' : (0 : ℝ) < lo := by exact_mod_cast hl₀
  have hs : 0 < s := (div_pos_iff_of_pos_right (hl'.trans_le hl)).mp (hc ▸ h.cot_pos)
  have ha' : (0 : ℝ) ≤ a := hs.le.trans ha
  have htan : tan (π / 2 - θ) ≤ (a : ℝ) / lo := by
    rw [tan_pi_div_two_sub, tan_inv_eq_cot, hc]
    exact div_le_div₀ ha' ha hl' hl
  have hθ : π / 2 - θ ≤ arctan ((a : ℝ) / lo) := by
    have hh := arctan_strictMono.monotone htan
    rwa [arctan_tan (by linarith [h.hi, pi_pos]) (by linarith [h.lo, pi_pos])] at hh
  have hcomp := (mul_le_mul_of_nonneg_left hθ scale_pos.le).trans
    (hA (by exact_mod_cast ha') hl₀ ht)
  have hp := scaled_pi_bounds.1
  rw [Int.cast_max, Int.cast_sub]
  norm_num [Pi] at hp ⊢
  constructor
  · linarith only [hp, mul_lt_mul_of_pos_left h.lo scale_pos]
  · linarith only [hp, hcomp]

/-- Upper bound when the lower bound on the cotangent numerator is positive. -/
theorem CornerData.angle_upper (h : CornerData θ δ) (hA : YAngleBound)
    (hc : cot θ = s / q) (hq : 0 < q) (hh : q ≤ hi)
    (hb₀ : 0 < b) (hb : (b : ℝ) ≤ s) (hu : angle hi b = some u) :
    (M : ℝ) * θ ≤ ((min (Pi / 2 + 1) u : ℤ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb₀
  have hh' : (0 : ℝ) ≤ hi := hq.le.trans hh
  have htan : tan θ ≤ (hi : ℝ) / b := by
    rw [← cot_inv_eq_tan, hc, inv_div]
    exact div_le_div₀ hh' hh hb' hb
  have hθ : θ ≤ arctan ((hi : ℝ) / b) := by
    have hhθ := arctan_strictMono.monotone htan
    rwa [arctan_tan (by linarith [h.lo, pi_pos]) h.hi] at hhθ
  rw [Int.cast_min]
  exact le_min h.half_pi_upper ((mul_le_mul_of_nonneg_left hθ scale_pos.le).trans
    (hA (by exact_mod_cast hh') hb₀ hu))

/-- A successful corner evaluation at a genuine angle cannot be impossible. -/
theorem corner_spec (hA : YAngleBound) (h : CornerData θ δ)
    (hc : cot θ = s / q) (hl₀ : 0 < lo) (hl : (lo : ℝ) ≤ q) (hh : q ≤ hi)
    (ha : s ≤ a) (hb₀ : 0 ≤ b) (hb : (b : ℝ) ≤ s)
    {v : Leakage} (hv : corner lo hi a b = some v) :
    ∃ p : ℤ, v = .penalty p ∧ (M : ℝ) * (1 - cos δ) ≤ p := by
  have hq : 0 < q := lt_of_lt_of_le (by exact_mod_cast hl₀) hl
  have hs : 0 < s := (div_pos_iff_of_pos_right hq).mp (hc ▸ h.cot_pos)
  have ha' : 0 < a := by exact_mod_cast hs.trans_le ha
  cases ht : angle a lo with
  | none => simp [corner, ha'.not_ge, ht] at hv
  | some t =>
    have hlow := h.angle_lower hA hc hl₀ hl ha ht
    have finish {l r : ℤ} (hlow : (l : ℝ) ≤ M * θ) (hupp : (M : ℝ) * θ ≤ r) :
        ¬ r < l ∧ 0 ≤ shift l r ∧
        (M : ℝ) * (1 - cos δ) ≤ ceilRatio (sq (shift l r)) (2 * M) := by
      have hd := h.shift_bound hlow hupp
      exact ⟨not_lt.mpr (by exact_mod_cast hlow.trans hupp),
        by exact_mod_cast (mul_nonneg scale_pos.le h.nonneg).trans hd,
        penalty_bound h.nonneg hd⟩
    by_cases hb' : b = 0
    · obtain ⟨hn, hd, hp⟩ := finish hlow h.half_pi_upper
      simp [corner, ha'.not_ge, ht, hb', -lt_max_iff, hn, guard, hd] at hv
      exact ⟨_, hv.symm, hp⟩
    · cases hu : angle hi b with
      | none => simp [corner, ha'.not_ge, ht, hb', hu] at hv
      | some u =>
        have hupp := h.angle_upper hA hc hq hh (by omega) hb hu
        obtain ⟨hn, hd, hp⟩ := finish hlow hupp
        simp [corner, ha'.not_ge, ht, hb', hu, -lt_max_iff, -min_lt_iff, hn, guard, hd] at hv
        exact ⟨_, hv.symm, hp⟩

/-! ### Determinant and cotangent bounds in a box -/

variable {B : Box} {x y z : ℝ}

/-- The positive part in the determinant is at most the first coordinate. -/
private lemma ordered_det_pos {w : Triple} (hx : 0 < w.x) (hxy : w.x ≤ w.y)
    (hyz : w.y ≤ w.z) : 0 < det w := by
  have hmax : max 0 (w.x + w.y - w.z) ≤ w.x := max_le hx.le (by omega)
  have hsq := mul_self_le_mul_self (le_max_left 0 _) hmax
  unfold det sq
  nlinarith only [hsq, mul_le_mul_of_nonneg_left hxy hx.le, mul_pos hx hx]

theorem Box.Contains.det_pos (h : B.Contains x y z)
    (hi : B.Inside initial) (ho : B.Ordered) : 0 < det B.lo ∧ 0 < det B.hi := by
  have hx : 0 < B.lo.x := lt_of_lt_of_le (by norm_num [initial, M]) hi.lx
  have hr : B.lo.x ≤ B.hi.x := by exact_mod_cast h.lx.trans h.rx
  exact ⟨ordered_det_pos hx ho.lxy ho.lyz, ordered_det_pos (hx.trans_le hr) ho.rxy ho.ryz⟩

/-- The integer square roots used by `Box.leakage` bracket the scaled
twice-area. The lower one is a valid arctangent denominator. -/
theorem Box.Contains.root_bounds (h : B.Contains (M * x) (M * y) (M * z))
    (hi : B.Inside initial) (ho : B.Ordered)
    (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ x + y) :
    0 < rt (det B.lo) ∧
      (rt (det B.lo) : ℝ) ≤ M * √(4 * x * y - (x + y - z) ^ 2) ∧
      (M : ℝ) * √(4 * x * y - (x + y - z) ^ 2) ≤ ((rt (det B.hi) + 1 : ℤ) : ℝ) := by
  obtain ⟨hl, hr⟩ := h.scaled_det_bounds hi ho hxy hyz hz
  obtain ⟨hp, hp'⟩ := h.det_pos hi ho
  have hdet : 0 < 4 * x * y - (x + y - z) ^ 2 :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by exact_mod_cast hp) hl) (by norm_num [S, M])
  have he : (S : ℝ) * (4 * x * y - (x + y - z) ^ 2) =
      ((M : ℝ) * √(4 * x * y - (x + y - z) ^ 2)) ^ 2 := by
    rw [mul_pow, sq_sqrt hdet.le, S, Int.cast_mul, pow_two (M : ℝ)]
  rw [he] at hl hr
  obtain ⟨hl₀, hl₁, hl₂⟩ := rt_spec hp.le
  obtain ⟨hr₀, _, hr₂⟩ := rt_spec hp'.le
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hn
    rw [show rt (det B.lo) = 0 by omega] at hl₂
    unfold sq at hl₂
    omega
  · apply le_of_sq_le_sq _ (mul_nonneg scale_pos.le (by positivity))
    apply le_trans _ hl
    rw [pow_two]
    unfold sq at hl₁
    exact_mod_cast hl₁
  · apply le_of_sq_le_sq _ (by exact_mod_cast (show 0 ≤ rt (det B.hi) + 1 by omega))
    apply hr.trans
    rw [pow_two]
    unfold sq at hr₂
    exact_mod_cast hr₂.le

/-- Put an individual vertex into the scaled coordinates of `corner`.
The argument order is opposite side, first adjacent side, second adjacent side. -/
private theorem scaled_corner (hA : YAngleBound) (h : CornerData θ δ)
    {i j k : ℝ} {li lj lk ri rj rk : ℤ}
    (hli : (li : ℝ) ≤ M * i) (hlj : (lj : ℝ) ≤ M * j) (hlk : (lk : ℝ) ≤ M * k)
    (hri : (M : ℝ) * i ≤ ri) (hrj : (M : ℝ) * j ≤ rj) (hrk : (M : ℝ) * k ≤ rk)
    (hl₀ : 0 < lo) (hl : (lo : ℝ) ≤ M * q) (hh : (M : ℝ) * q ≤ hi)
    (hc : cot θ = (j + k - i) / q) :
    let c := corner lo hi (rj + rk - li) (max 0 (lj + lk - ri))
    c = none ∨ ∃ p : ℤ, c = some (.penalty p) ∧ (M : ℝ) * (1 - cos δ) ≤ p := by
  have hc' : cot θ = (M * (j + k - i)) / (M * q) := by
    rw [mul_div_mul_left _ _ scale_pos.ne', hc]
  have ha : (M : ℝ) * (j + k - i) ≤ ((rj + rk - li : ℤ) : ℝ) := by
    push_cast
    linarith only [hrj, hrk, hli]
  have hb : ((max 0 (lj + lk - ri) : ℤ) : ℝ) ≤ M * (j + k - i) := by
    rw [Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_add]
    refine max_le ?_ (by linarith only [hlj, hlk, hri])
    have hq : (0 : ℝ) < M * q := lt_of_lt_of_le (by exact_mod_cast hl₀) hl
    exact ((div_pos_iff_of_pos_right hq).mp (hc' ▸ h.cot_pos)).le
  dsimp only
  cases hv : corner lo hi (rj + rk - li) (max 0 (lj + lk - ri)) with
  | none => exact Or.inl rfl
  | some v =>
    obtain ⟨p, rfl, hp⟩ := corner_spec hA h hc' hl₀ hl hh ha (le_max_left _ _) hb hv
    exact Or.inr ⟨p, rfl, hp⟩

variable {θ₀ θ₁ θ₂ δ₀ δ₁ δ₂ : ℝ}

/-- Soundness of a successful three-corner test. The angles at 0, v, w
are opposite z, y, x respectively, in reverse order to the integer calls. -/
theorem Box.Contains.leakage_spec (h : B.Contains (M * x) (M * y) (M * z))
    (hA : YAngleBound) (hi : B.Inside initial) (ho : B.Ordered)
    (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ x + y)
    (h₀ : CornerData θ₀ δ₀) (h₁ : CornerData θ₁ δ₁) (h₂ : CornerData θ₂ δ₂)
    (hc₀ : cot θ₀ = (x + y - z) / √(4 * x * y - (x + y - z) ^ 2))
    (hc₁ : cot θ₁ = (x + z - y) / √(4 * x * y - (x + y - z) ^ 2))
    (hc₂ : cot θ₂ = (y + z - x) / √(4 * x * y - (x + y - z) ^ 2))
    {v : Leakage} (hv : B.leakage = some v) :
    ∃ p : ℤ, v = .penalty p ∧
      (M : ℝ) * ((1 - cos δ₀) + (1 - cos δ₁) + (1 - cos δ₂)) ≤ p := by
  obtain ⟨hlo, hhi⟩ := h.det_pos hi ho
  obtain ⟨hl₀, hl, hr⟩ := h.root_bounds hi ho hxy hyz hz
  rcases scaled_corner hA h₂ h.lx h.ly h.lz h.rx h.ry h.rz hl₀ hl hr hc₂ with
      hx | ⟨px, hx, hpx⟩
  · simp [Box.leakage, guard, hlo, hhi.le, hx] at hv
  rw [add_comm x z] at hc₁
  rcases scaled_corner hA h₁ h.ly h.lz h.lx h.ry h.rz h.rx hl₀ hl hr hc₁ with
      hy | ⟨py, hy, hpy⟩
  · simp [Box.leakage, guard, hlo, hhi.le, hx, hy] at hv
  rcases scaled_corner hA h₀ h.lz h.lx h.ly h.rz h.rx h.ry hl₀ hl hr hc₀ with
      hz' | ⟨pz, hz', hpz⟩
  · simp [Box.leakage, guard, hlo, hhi.le, hx, hy, hz'] at hv
  simp [Box.leakage, guard, hlo, hhi.le, hx, hy, hz'] at hv
  refine ⟨px + py + pz, hv.symm, ?_⟩
  push_cast
  linarith only [hpx, hpy, hpz]

/-- For callers with cosine laws, recover the common determinant denominator
by squaring the sine and using its positive sign on the angle interval. -/
theorem CornerData.cot_of_cos (h : CornerData θ δ) {i j k : ℝ}
    (hc : cos θ = (i + j - k) / (2 * √(i * j))) :
    cot θ = (i + j - k) / √(4 * i * j - (i + j - k) ^ 2) := by
  have hp : 0 < i * j := by
    by_contra! hn
    rw [sqrt_eq_zero_of_nonpos hn, mul_zero, div_zero] at hc
    exact h.cos_pos.ne' hc
  have hr : 0 < 2 * √(i * j) := by positivity
  have he := (eq_div_iff hr.ne').mp hc
  have hs : 4 * i * j - (i + j - k) ^ 2 = (sin θ * (2 * √(i * j))) ^ 2 := by
    simp only [← he, mul_pow, sq_sqrt hp.le]
    linear_combination -4 * i * j * sin_sq_add_cos_sq θ
  rw [cot_eq_cos_div_sin, ← mul_div_mul_right _ _ hr.ne', he, hs,
    sqrt_sq (mul_pos h.sin_pos hr).le]

/-- The same successful test, using the three cosine laws of the endpoint estimates. -/
theorem Box.Contains.leakage_of_cos (h : B.Contains (M * x) (M * y) (M * z))
    (hA : YAngleBound) (hi : B.Inside initial) (ho : B.Ordered)
    (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ x + y)
    (h₀ : CornerData θ₀ δ₀) (h₁ : CornerData θ₁ δ₁) (h₂ : CornerData θ₂ δ₂)
    (hc₀ : cos θ₀ = (x + y - z) / (2 * √(x * y)))
    (hc₁ : cos θ₁ = (x + z - y) / (2 * √(x * z)))
    (hc₂ : cos θ₂ = (y + z - x) / (2 * √(y * z)))
    {v : Leakage} (hv : B.leakage = some v) :
    ∃ p : ℤ, v = .penalty p ∧
      (M : ℝ) * ((1 - cos δ₀) + (1 - cos δ₁) + (1 - cos δ₂)) ≤ p := by
  have ht₁ := h₁.cot_of_cos hc₁
  have ht₂ := h₂.cot_of_cos hc₂
  rw [show 4 * x * z - (x + z - y) ^ 2 = 4 * x * y - (x + y - z) ^ 2 by ring] at ht₁
  rw [show 4 * y * z - (y + z - x) ^ 2 = 4 * x * y - (x + y - z) ^ 2 by ring] at ht₂
  exact h.leakage_spec hA hi ho hxy hyz hz h₀ h₁ h₂ (h₀.cot_of_cos hc₀) ht₁ ht₂ hv

end Integer
end Layers
