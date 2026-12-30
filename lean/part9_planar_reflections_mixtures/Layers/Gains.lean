-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.Integer
public import Layers.Shared

@[expose] public section
noncomputable section

namespace Layers
namespace Integer
open Real MeasureTheory

/-!
# Section 6. From the penalized sampling tests to the integer gains

`GainTests` gives the real inequalities of §3 after passage to the limiting
loss. The two inputs from Y (Part IV,
“Exact finite verification”) concern only rounding unpenalized disk gains.
Neither refers to the density or loss.
-/

/-- Exact tests at the actual gap radii h,k,e. The single test covers
both the radius 1/2 test and omission of the second marked disk. -/
structure GainTests (u h k e p : ℝ) : Prop where
  ordinary : π / 4 ≤ u
  single : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → 1 / 2 ≤ h → π / 4 + gainL s h ≤ u
  second : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → 2 * s ≤ e → 1 / 2 ≤ h → 1 / 2 ≤ k →
    π / 4 + gainL s h + gainL s k - π * s ^ 2 * p ≤ u
  third : ∀ s t : ℝ, 0 < e → 0 < t → t ≤ s → s ≤ h - 1 / 2 → t ≤ k - 1 / 2 →
    s + t ≤ √2 - 1 → s + t < 1 / 2 →
    π / 4 + (π * s ^ 2 + π * t ^ 2 - diskOverlap s t e) - π * (min s t) ^ 2 * p ≤ u

/-- The actual gaps from §2. -/
abbrev ScalarTests (u x y z p : ℝ) :=
  GainTests u (√(1 - x)) (√(1 - y)) (√(max 0 (1 - z))) p

private theorem scale_pos : (0 : ℝ) < M := by norm_num [M]

private theorem pi_lower : (Pi : ℝ) ≤ M * π := by
  norm_num [Pi, M]
  linarith only [pi_gt_d20]

private theorem pi_upper : (M : ℝ) * π ≤ (Pi : ℝ) + 1 := by
  norm_num [Pi, M]
  linarith only [pi_lt_d20]

theorem radius_half : radius (M / 2) = 1 / 2 := by norm_num [radius, M]

theorem radius_nonneg {m : ℤ} (hm : 0 ≤ m) : 0 ≤ radius m :=
  div_nonneg (by exact_mod_cast hm) scale_pos.le

theorem radius_pos {m : ℤ} (hm : 0 < m) : 0 < radius m :=
  div_pos (by exact_mod_cast hm) scale_pos

theorem radius_mono : Monotone radius := by
  intro a b hab
  exact div_le_div_of_nonneg_right (by exact_mod_cast hab) scale_pos.le

theorem radius_add (a b : ℤ) : radius (a + b) = radius a + radius b := by
  simp [radius, add_div]

/-! ## Cost and ordinary area -/

/-- The added unit compensates for the inner floor even on a multiple of S. -/
theorem cost_scaled (m P : ℤ) :
    (Pi + 1) * sq m * P ≤ cost m P * M * S := by
  let n := (Pi + 1) * sq m * P
  have hm : 0 < M := by norm_num [M]
  have hs : 0 < S := mul_pos hm hm
  have hc : n / S + 1 ≤ cost m P * M :=
    (ceilRatio_le_iff hm).mp le_rfl
  have hf : n < (n / S + 1) * S :=
    (Int.ediv_lt_iff_lt_mul hs).mp (by omega)
  exact hf.le.trans (mul_le_mul_of_nonneg_right hc hs.le)

/-- The scaled charge C(m) of §6 dominates the actual loss for this radius. -/
theorem cost_bound (m : ℤ) {p : ℝ} {P : ℤ} (hp : 0 ≤ p) (hP : M * p ≤ (P : ℝ)) :
    M * (π * ((m : ℝ) / M) ^ 2 * p) ≤ (cost m P : ℝ) := by
  have hm := scale_pos
  have hc : ((Pi : ℝ) + 1) * ((m : ℝ) * m) * P ≤ (cost m P : ℝ) * M * ((M : ℝ) * M) := by
    exact_mod_cast (show (Pi + 1) * (m * m) * P ≤ cost m P * M * (M * M) from cost_scaled m P)
  apply le_of_mul_le_mul_right _ (mul_pos hm (mul_pos hm hm))
  calc
    _ = ((M : ℝ) * π) * ((m : ℝ) * m) * (M * p) := by field_simp
    _ ≤ ((Pi : ℝ) + 1) * ((m : ℝ) * m) * P := by
      have hm2 := mul_self_nonneg (m : ℝ)
      exact mul_le_mul (mul_le_mul_of_nonneg_right pi_upper hm2) hP
        (mul_nonneg hm.le hp) (mul_nonneg ((mul_pos hm pi_pos).le.trans pi_upper) hm2)
    _ ≤ _ := by rw [← mul_assoc (cost m P : ℝ)]; exact hc

theorem disk_bound (m : ℤ) : (disk m : ℝ) ≤ M * (π * radius m ^ 2) := by
  have hm := scale_pos
  have hi : disk m * S ≤ Pi * sq m :=
    Int.ediv_mul_le _ (show S ≠ 0 by norm_num [S, M])
  have hr : (disk m : ℝ) * ((M : ℝ) * M) ≤ (Pi : ℝ) * ((m : ℝ) * m) := by
    unfold S sq at hi
    exact_mod_cast hi
  apply le_of_mul_le_mul_right _ (mul_pos hm hm)
  apply hr.trans
  apply (mul_le_mul_of_nonneg_right pi_lower (mul_self_nonneg (m : ℝ))).trans
  unfold radius
  field_simp
  exact le_rfl

private theorem ordinary_bound : ((Pi / 4 : ℤ) : ℝ) ≤ M * (π / 4) := by
  norm_num [Pi, M]
  linarith only [pi_gt_d20]

private theorem add_ordinary {u v : ℝ} {g : ℤ} (ht : π / 4 + v ≤ u)
    (hg : (g : ℝ) ≤ M * v) : ((Pi / 4 + g : ℤ) : ℝ) ≤ M * u := by
  rw [Int.cast_add]
  apply (add_le_add ordinary_bound hg).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ht scale_pos.le

/-! ## Rounding the first two gains -/

theorem disk_nonneg (m : ℤ) : 0 ≤ disk m :=
  Int.ediv_nonneg (mul_nonneg (by norm_num [Pi]) (mul_self_nonneg _)) (by norm_num [S, M])

theorem gain_nonneg {J m g : ℤ} (hg : gain J m = some g) : 0 ≤ g := by
  simp only [gain] at hg
  split at hg
  · cases hg
    exact le_rfl
  split at hg
  · cases hg
    exact disk_nonneg _
  simp [guard, Option.bind_eq_some_iff] at hg
  obtain ⟨_, a, _, b, _, hg⟩ := hg
  split at hg
  · cases hg
    exact le_rfl
  rename_i hn
  split at hg
  · rename_i hb
    cases hg
    exact Int.ediv_nonneg
      (mul_nonneg (by norm_num [Pi]) (sub_nonneg.mpr (le_of_not_ge hn)))
      (mul_nonneg (by norm_num) hb.le)
  · cases hg

private theorem radius_le_of_sq {m J : ℤ} {r : ℝ} (hr : 0 ≤ r)
    (hm : sq m ≤ J * M) (hJ : (J : ℝ) ≤ M * r ^ 2) : radius m ≤ r := by
  have h : (m : ℝ) * m ≤ (J : ℝ) * M := by unfold sq at hm; exact_mod_cast hm
  have h' := h.trans (mul_le_mul_of_nonneg_right hJ scale_pos.le)
  rw [radius, div_le_iff₀ scale_pos]
  have hn := mul_nonneg hr scale_pos.le
  nlinarith only [h', hn]

private theorem gainL_full {s r : ℝ} (hs : 0 < s) (h : 1 / 2 + s ≤ r) :
    gainL s r = π * s ^ 2 := by
  have hn : ¬ (s ≤ 0 ∨ r < 1 / 2) := by
    exact not_or.mpr ⟨hs.not_ge, not_lt.mpr (by linarith)⟩
  rw [gainL, ite_eq_right hn, ite_eq_left h]

theorem gain_bound (hY : YDiskBound) {J m g : ℤ} {r : ℝ}
    (hJ : J ≤ M / 2) (hm : 0 ≤ m) (hm' : m ≤ M / 2)
    (hr : 0 ≤ r) (hJr : (J : ℝ) ≤ M * r ^ 2)
    (hg : gain J m = some g) : (g : ℝ) ≤ M * max 0 (gainL (radius m) r) := by
  by_cases h : J < M / 4 ∨ m = 0
  · have hz : g = 0 := by simpa [gain, h] using hg.symm
    rw [hz, Int.cast_zero]
    exact mul_nonneg scale_pos.le (le_max_left _ _)
  have hj := le_of_not_gt (not_or.mp h).1
  have hpos := lt_of_le_of_ne hm (Ne.symm (not_or.mp h).2)
  rcases le_or_gt (sq (m + M / 2)) (J * M) with hf | ho
  · have heq : g = disk m := by simpa [gain, h, hf] using hg.symm
    have hl := radius_le_of_sq hr hf hJr
    rw [radius_add, radius_half, add_comm] at hl
    rw [heq, gainL_full (radius_pos hpos) hl]
    exact (disk_bound m).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) scale_pos.le)
  have hq : 1 / 2 ≤ r := by
    rw [← radius_half]
    apply radius_le_of_sq hr _ hJr
    exact le_trans (by norm_num [M, sq] : sq (M / 2) ≤ (M / 4) * M)
      (mul_le_mul_of_nonneg_right hj (by norm_num [M]))
  exact hY hj hJ hpos hm' ho hq hJr hg

variable {u h k e p : ℝ}

/-- The zero branch of the integer gain permits omitting the disk. -/
theorem GainTests.single_max (T : GainTests u h k e p)
    {s : ℝ} (hs : s ≤ 1 / 2) :
    π / 4 + max 0 (gainL s h) ≤ u := by
  rw [add_max, add_zero]
  refine max_le T.ordinary ?_
  by_cases hz : s ≤ 0 ∨ h < 1 / 2
  · rw [gainL, ite_eq_left hz, add_zero]
    exact T.ordinary
  exact T.single s (lt_of_not_ge (not_or.mp hz).1) hs (le_of_not_gt (not_or.mp hz).2)

/-- The second rounded gain v is valid for both actual gaps. If it
contributes positively, both analytic gains are positive. Otherwise
the single test suffices. -/
theorem GainTests.second_max (T : GainTests u h k e p)
    (hp : 0 ≤ p) (hkh : k ≤ h) {s v : ℝ} (hs : s ≤ 1 / 2) (he : 2 * s ≤ e)
    (hv₁ : v ≤ max 0 (gainL s h)) (hv₂ : v ≤ max 0 (gainL s k)) :
    π / 4 + (max 0 (gainL s h) + max 0 (v - π * s ^ 2 * p)) ≤ u := by
  have hp' : 0 ≤ π * s ^ 2 * p := by positivity
  rw [← add_assoc, add_max, add_zero]
  refine max_le (T.single_max hs) ?_
  rcases le_or_gt v 0 with hv | hv
  · linarith only [T.single_max hs, hp', hv]
  have hh := (lt_max_iff.mp (hv.trans_le hv₁)).resolve_left (lt_irrefl _)
  have hk := (lt_max_iff.mp (hv.trans_le hv₂)).resolve_left (lt_irrefl _)
  rw [max_eq_right hh.le]
  rw [max_eq_right hk.le] at hv₂
  have hn : ¬(s ≤ 0 ∨ k < 1 / 2) := by
    intro hz
    rw [gainL, ite_eq_left hz] at hk
    exact (lt_irrefl _) hk
  have hk' := le_of_not_gt (not_or.mp hn).2
  linarith only [hv₂, T.second s (lt_of_not_ge (not_or.mp hn).1) hs he (hk'.trans hkh) hk']

/-! ## Heights and separation in a box containing the scaled point -/

variable {b : Box} {x y z : ℝ} {P g : ℤ}

private theorem height_upper {w : ℝ} {i : ℤ} (hw : M * w ≤ (i : ℝ)) :
    ((M - i : ℤ) : ℝ) ≤ M * (√(1 - w)) ^ 2 := by
  rw [Int.cast_sub]
  have hn : 1 - w ≤ (√(1 - w)) ^ 2 := by
    rcases le_total 0 (1 - w) with h | h
    · exact (Real.sq_sqrt h).symm.le
    exact h.trans (sq_nonneg _)
  linarith only [hw, mul_le_mul_of_nonneg_left hn scale_pos.le]

theorem Box.Contains.H_bound (c : b.Contains (M * x) (M * y) (M * z))
    (hi : b.Inside initial) :
    0 ≤ b.H ∧ b.H ≤ M / 2 ∧ (b.H : ℝ) ≤ M * (√(1 - x)) ^ 2 := by
  have h₀ : b.lo.x ≤ b.hi.x := by exact_mod_cast c.lx.trans c.rx
  refine ⟨?_, ?_, height_upper c.rx⟩
  · have h := hi.rx
    norm_num [Box.H, initial, M] at h ⊢
    omega
  · have h := hi.lx
    norm_num [Box.H, initial, M] at h ⊢
    omega

theorem Box.Contains.K_bound (c : b.Contains (M * x) (M * y) (M * z))
    (hi : b.Inside initial) :
    0 ≤ b.K ∧ b.K ≤ M / 2 ∧ (b.K : ℝ) ≤ M * (√(1 - y)) ^ 2 := by
  have h₀ : b.lo.y ≤ b.hi.y := by exact_mod_cast c.ly.trans c.ry
  refine ⟨?_, ?_, height_upper c.ry⟩
  · have h := hi.ry
    norm_num [Box.K, initial, M] at h ⊢
    omega
  · have h := hi.ly
    norm_num [Box.K, initial, M] at h ⊢
    omega

theorem root_radius_le {J : ℤ} {r : ℝ} (hj : 0 ≤ J) (hr : 0 ≤ r)
    (hJ : (J : ℝ) ≤ M * r ^ 2) : radius (rt (M * J)) ≤ r := by
  apply radius_le_of_sq hr _ hJ
  rw [mul_comm J M]
  exact (rt_spec (mul_nonneg (by norm_num [M]) hj)).2.1

theorem Box.Contains.E_bound (c : b.Contains (M * x) (M * y) (M * z))
    (hi : b.Inside initial) :
    0 ≤ b.E ∧ b.E ≤ M ∧ radius b.E ≤ √(max 0 (1 - z)) := by
  have h₀ : b.lo.z ≤ b.hi.z := by exact_mod_cast c.lz.trans c.rz
  have hz : max 0 (M - b.hi.z) ≤ M := by
    have h := hi.lz
    norm_num [initial, M] at h ⊢
    omega
  have hm : 0 ≤ M := by norm_num [M]
  obtain ⟨h, hs, _⟩ := rt_spec (mul_nonneg hm (le_max_left 0 (M - b.hi.z)))
  refine ⟨h, ?_, root_radius_le (le_max_left _ _) (Real.sqrt_nonneg _) ?_⟩
  · have hu := hs.trans (mul_le_mul_of_nonneg_left hz hm)
    unfold Box.E sq at *
    nlinarith only [hm, hu]
  rw [Real.sq_sqrt (le_max_left _ _), Int.cast_max, Int.cast_zero, Int.cast_sub]
  apply max_le (mul_nonneg scale_pos.le (le_max_left _ _))
  linarith only [c.rz, mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (1 - z)) scale_pos.le]

theorem Box.Contains.second_radius (c : b.Contains (M * x) (M * y) (M * z))
    (hi : b.Inside initial) :
    0 ≤ b.E / 2 ∧ b.E / 2 ≤ M / 2 ∧ 2 * radius (b.E / 2) ≤ √(max 0 (1 - z)) := by
  obtain ⟨h₀, h₁, h₂⟩ := c.E_bound hi
  refine ⟨by omega, by omega, ?_⟩
  rw [two_mul, ← radius_add]
  exact (radius_mono (by omega : b.E / 2 + b.E / 2 ≤ b.E)).trans h₂

/-- Both conclusions are exactly the gain hypotheses of `not_excludes`. -/
theorem Box.Contains.single_bound (c : b.Contains (M * x) (M * y) (M * z))
    (hi : b.Inside initial) (hY : YDiskBound) (T : ScalarTests u x y z p)
    (hg : gain b.H (M / 2) = some g) :
    0 ≤ g ∧ ((Pi / 4 + g : ℤ) : ℝ) ≤ M * u := by
  obtain ⟨_, h₁, h₂⟩ := c.H_bound hi
  exact ⟨gain_nonneg hg, add_ordinary (T.single_max radius_half.le)
    (gain_bound hY h₁ (by norm_num [M]) le_rfl (Real.sqrt_nonneg _) h₂ hg)⟩

private theorem adjusted_bound {a m : ℤ} {v : ℝ} (hp : 0 ≤ p) (hP : M * p ≤ (P : ℝ))
    (ha : (a : ℝ) ≤ M * v) :
    ((a - cost m P : ℤ) : ℝ) ≤ M * (v - π * radius m ^ 2 * p) := by
  rw [Int.cast_sub, mul_sub]
  exact sub_le_sub ha (cost_bound m hp hP)

theorem Box.Contains.second_bound (c : b.Contains (M * x) (M * y) (M * z))
    (hi : b.Inside initial) (hxy : x ≤ y) (hY : YDiskBound) (T : ScalarTests u x y z p)
    (hp : 0 ≤ p) (hP : M * p ≤ (P : ℝ)) (hg : b.secondGain P = some g) :
    0 ≤ g ∧ ((Pi / 4 + g : ℤ) : ℝ) ≤ M * u := by
  obtain ⟨_, h₁, h₂⟩ := c.H_bound hi
  obtain ⟨_, k₁, k₂⟩ := c.K_bound hi
  obtain ⟨hm, hm', he⟩ := c.second_radius hi
  simp [Box.secondGain, Option.bind_eq_some_iff] at hg
  obtain ⟨a, ha, d, hd, rfl⟩ := hg
  have hx := gain_bound hY h₁ hm hm' (Real.sqrt_nonneg _) h₂ ha
  have hy := gain_bound hY k₁ hm hm' (Real.sqrt_nonneg _) k₂ hd
  have hs := (radius_mono hm').trans radius_half.le
  have hkh := Real.sqrt_le_sqrt (sub_le_sub_left hxy 1)
  -- K also certifies the first gap. This handles the zero clipping of
  -- either gain without assuming monotonicity of the rounded routine.
  have k₃ := k₂.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hkh 2) scale_pos.le)
  have hy' := gain_bound hY k₁ hm hm' (Real.sqrt_nonneg _) k₃ hd
  have hd' : (d : ℝ) ≤ M * ((d : ℝ) / M) := by
    rw [mul_div_cancel₀ _ scale_pos.ne']
  refine ⟨add_nonneg (gain_nonneg ha) (le_max_left _ _), ?_⟩
  apply add_ordinary (T.second_max hp hkh hs he
    ((div_le_iff₀' scale_pos).mpr hy') ((div_le_iff₀' scale_pos).mpr hy))
  rw [Int.cast_add, Int.cast_max, Int.cast_zero, mul_add]
  refine add_le_add hx (max_le (mul_nonneg scale_pos.le (le_max_left _ _)) ?_)
  exact (adjusted_bound hp hP hd').trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) scale_pos.le)

/-! ## Third test. Radii of the two smaller disks -/

theorem innerRadius_nonneg (a : ℤ) : 0 ≤ innerRadius a := le_max_left _ _

theorem innerRadius_mono : Monotone innerRadius := by
  intro a b h
  exact max_le_max le_rfl (by omega : a - M / 2 ≤ b - M / 2)

theorem radius_innerRadius (a : ℤ) :
    radius (innerRadius a) = max 0 (radius a - 1 / 2) := by
  unfold innerRadius
  rw [← radius_half]
  rcases le_total a (M / 2) with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_left (sub_nonpos.mpr (radius_mono h))]
    simp [radius]
  rw [max_eq_right (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr (radius_mono h))]
  simp [radius, sub_div]

private theorem root_bounds {J : ℤ} {r : ℝ} (h₀ : 0 ≤ J) (h₁ : J ≤ M / 2)
    (hr : 0 ≤ r) (h₂ : (J : ℝ) ≤ M * r ^ 2) :
    radius (innerRadius (rt (M * J))) ≤ max 0 (r - 1 / 2) ∧
    radius (innerRadius (rt (M * J))) ≤ √2 / 2 - 1 / 2 := by
  rw [radius_innerRadius]
  have hq : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hj : (J : ℝ) ≤ M * (√2 / 2) ^ 2 := by
    rw [hq]
    have hj : (J : ℝ) ≤ ((M / 2 : ℤ) : ℝ) := by exact_mod_cast h₁
    norm_num [M] at hj ⊢
    linarith
  have hu := root_radius_le h₀ (by positivity) hj
  have hl := root_radius_le h₀ hr h₂
  refine ⟨max_le_max le_rfl (by linarith only [hl]), max_le ?_ (by linarith only [hu])⟩
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

private theorem sqrt_two_sub_one : √2 - 1 < (1 : ℝ) / 2 := by
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The floored heights give ordered radii, small enough for the
half-disk mass estimate. A radius can vanish when its gap is below 1/2. -/
theorem Box.Contains.third_radii (c : b.Contains (M * x) (M * y) (M * z))
    (hi : b.Inside initial) (ho : b.Ordered) :
    let a := rt (M * b.H)
    let d := rt (M * b.K)
    let s := radius (innerRadius a)
    let t := radius (innerRadius d)
    0 ≤ d ∧ d ≤ a ∧ 0 ≤ t ∧ t ≤ s ∧
    s ≤ max 0 (√(1 - x) - 1 / 2) ∧ t ≤ max 0 (√(1 - y) - 1 / 2) ∧
    s + t ≤ √2 - 1 ∧ s + t < 1 / 2 := by
  obtain ⟨h₀, h₁, h₂⟩ := c.H_bound hi
  obtain ⟨k₀, k₁, k₂⟩ := c.K_bound hi
  obtain ⟨hs, hs'⟩ := root_bounds h₀ h₁ (Real.sqrt_nonneg _) h₂
  obtain ⟨ht, ht'⟩ := root_bounds k₀ k₁ (Real.sqrt_nonneg _) k₂
  have hkh : b.K ≤ b.H := sub_le_sub_left ho.rxy M
  have hkh' := mul_le_mul_of_nonneg_left hkh (by norm_num [M] : 0 ≤ M)
  have hd : rt (M * b.K) ≤ rt (M * b.H) :=
    Int.ofNat_le.mpr (Nat.sqrt_le_sqrt (Int.toNat_le_toNat hkh'))
  have hsum := (add_le_add hs' ht').trans
    (by linarith only : √2 / 2 - 1 / 2 + (√2 / 2 - 1 / 2) ≤ √2 - 1)
  exact ⟨Int.natCast_nonneg _, hd, radius_nonneg (innerRadius_nonneg _),
    radius_mono (innerRadius_mono hd), hs, ht, hsum, hsum.trans_lt sqrt_two_sub_one⟩

/-! ## Third test. Separation, omission and the penalized pair -/

/-- Open disks have empty intersection also at exact tangency. -/
theorem diskOverlap_zero {s t : ℝ} (he : 0 ≤ e) (h : s + t ≤ e) :
    diskOverlap s t e = 0 := by
  let w : E2 := WithLp.toLp 2 ![e, 0]
  have hw : dist (0 : E2) w = e := by
    rw [dist_zero_left]
    have hsq : ‖w‖ ^ 2 = e ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, w, Fin.sum_univ_two, Real.norm_eq_abs]
    nlinarith only [hsq, he, norm_nonneg w]
  have hemp : Metric.ball (0 : E2) s ∩ Metric.ball w t = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro v hv
    have hv₁ := Metric.mem_ball.mp hv.1
    have hv₂ := Metric.mem_ball.mp hv.2
    rw [dist_comm] at hv₁
    exact (not_lt.mpr h) (hw ▸ (dist_triangle 0 v w).trans_lt (add_lt_add hv₁ hv₂))
  change volume.real (Metric.ball (0 : E2) s ∩ Metric.ball w t) = 0
  rw [hemp]
  simp

theorem pairGain_omit {a d E : ℤ} (hz : E = 0 ∨ innerRadius d = 0) :
    pairGain a d E = some (disk (innerRadius a)) := by
  by_cases hd : innerRadius d = 0
  · unfold innerRadius at hd
    simp only [pairGain, hd, or_true, ite_true]
    rw [show disk 0 = 0 by norm_num [disk, sq], add_zero]
    rfl
  have he := hz.resolve_right hd
  have hn : ¬(innerRadius a + innerRadius d ≤ E ∨ innerRadius d = 0) := by
    have ha := innerRadius_nonneg a
    have hd' := innerRadius_nonneg d
    omega
  unfold innerRadius at hn
  simp only [pairGain, ite_eq_right hn, ite_eq_left he]
  rfl

/-- In the separate-disk branch the two rounded areas suffice. Only
an overlapping pair needs the Part IV lens estimate. -/
theorem pairGain_bound (hY : YPairBound) {a d E : ℤ}
    (hd : 0 ≤ d) (hda : d ≤ a) (hE : 0 < E) (he : radius E ≤ e)
    (ht : 0 < innerRadius d)
    (hsum : radius (innerRadius a) + radius (innerRadius d) ≤ √2 - 1)
    (hg : pairGain a d E = some g) :
    let s := radius (innerRadius a)
    let t := radius (innerRadius d)
    (g : ℝ) ≤ M * (π * s ^ 2 + π * t ^ 2 - diskOverlap s t e) := by
  rcases le_or_gt (innerRadius a + innerRadius d) E with hsep | hlens
  · have hval : g = disk (innerRadius a) + disk (innerRadius d) := by
      unfold innerRadius at hsep
      simpa [pairGain, innerRadius, hsep] using hg.symm
    have h := (radius_mono hsep).trans he
    rw [radius_add] at h
    dsimp only
    rw [diskOverlap_zero ((radius_pos hE).le.trans he) h, sub_zero, hval, Int.cast_add, mul_add]
    exact add_le_add (disk_bound _) (disk_bound _)
  exact hY hd hda hE he ht hlens hsum hg

private theorem GainTests.inner_single (T : GainTests u h k e p)
    {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1 / 2) (hs : s ≤ max 0 (h - 1 / 2)) :
    π / 4 + π * s ^ 2 ≤ u := by
  rcases hs₀.eq_or_lt with hz | hpos
  · simpa [← hz] using T.ordinary
  have h' := (le_max_iff.mp hs).resolve_left hpos.not_ge
  have hfull : 1 / 2 + s ≤ h := by linarith only [h']
  rw [← gainL_full hpos hfull]
  exact T.single s hpos hs₁ (by linarith only [hpos, hfull])

/-- If E is zero the code takes the first disk alone even when e is
positive. The extra subtraction in this branch can only lower the result. -/
theorem GainTests.pair_bound (T : GainTests u h k e p) (hY : YPairBound)
    (hp : 0 ≤ p) (hP : M * p ≤ (P : ℝ))
    {a d E : ℤ} (hd : 0 ≤ d) (hda : d ≤ a) (hE : 0 ≤ E) (he : radius E ≤ e)
    (hts : radius (innerRadius d) ≤ radius (innerRadius a))
    (hs : radius (innerRadius a) ≤ max 0 (h - 1 / 2))
    (ht : radius (innerRadius d) ≤ max 0 (k - 1 / 2))
    (hsum : radius (innerRadius a) + radius (innerRadius d) ≤ √2 - 1)
    (hg : pairGain a d E = some g) :
    ((Pi / 4 + (g - cost (innerRadius d) P) : ℤ) : ℝ) ≤ M * u := by
  have ht₀ := radius_nonneg (innerRadius_nonneg d)
  have hsum' := hsum.trans_lt sqrt_two_sub_one
  by_cases hz : E = 0 ∨ innerRadius d = 0
  · rw [pairGain_omit hz] at hg
    cases hg
    have hs₁ : radius (innerRadius a) ≤ 1 / 2 := by linarith only [ht₀, hsum']
    apply add_ordinary (T.inner_single (ht₀.trans hts) hs₁ hs)
    have hc : (0 : ℝ) ≤ cost (innerRadius d) P :=
      le_trans (mul_nonneg scale_pos.le
        (mul_nonneg (mul_nonneg pi_pos.le (sq_nonneg _)) hp)) (cost_bound _ hp hP)
    rw [Int.cast_sub]
    exact (sub_le_self _ hc).trans (disk_bound _)
  have hE' := lt_of_le_of_ne hE (Ne.symm (not_or.mp hz).1)
  have hd' := lt_of_le_of_ne (innerRadius_nonneg d) (Ne.symm (not_or.mp hz).2)
  have ht' := radius_pos hd'
  have hs' := (le_max_iff.mp hs).resolve_left (ht'.trans_le hts).not_ge
  have hk' := (le_max_iff.mp ht).resolve_left ht'.not_ge
  have htest := T.third _ _ ((radius_pos hE').trans_le he) ht' hts hs' hk' hsum hsum'
  rw [min_eq_right hts, add_sub_assoc] at htest
  exact add_ordinary htest (adjusted_bound hp hP (pairGain_bound hY hd hda hE' he hd' hsum hg))

/-- The classifier itself requires the remaining hypothesis `0 ≤ g`
of `not_excludes` before using this bound. -/
theorem Box.Contains.third_bound (c : b.Contains (M * x) (M * y) (M * z))
    (hi : b.Inside initial) (ho : b.Ordered) (hY : YPairBound) (T : ScalarTests u x y z p)
    (hp : 0 ≤ p) (hP : M * p ≤ (P : ℝ)) (hg : b.thirdGain P = some g) :
    ((Pi / 4 + g : ℤ) : ℝ) ≤ M * u := by
  obtain ⟨hd, hda, _, hts, hs, ht, hsum, _⟩ := c.third_radii hi ho
  obtain ⟨hE, _, he⟩ := c.E_bound hi
  have hh := (c.H_bound hi).1
  have hk := (c.K_bound hi).1
  simp [Box.thirdGain, guard, hh, hk, Option.bind_eq_some_iff] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact T.pair_bound hY hp hP hd hda hE he hts hs ht hsum hg'

/-! ## Reading the three terminal tests -/

/-- Direct application to the classifier. The last sign check comes from
the third branch of `Box.Passes`. -/
theorem Box.Contains.not_gain (c : b.Contains (M * x) (M * y) (M * z))
    (hi : b.Inside initial) (ho : b.Ordered)
    (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ x + y)
    (hu : u ≤ 1) (hD : u ^ 2 * (4 * x * y - (x + y - z) ^ 2) = 1)
    (hDisk : YDiskBound) (hPair : YPairBound) (T : ScalarTests u x y z p)
    (hp : 0 ≤ p) (hP : ∀ {P : ℤ}, b.leakage = some (.penalty P) → M * p ≤ (P : ℝ)) :
    ¬b.Passes .single ∧ ¬b.Passes .second ∧ ¬b.Passes .third := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨g, hg, he⟩
    obtain ⟨hg₀, hg₁⟩ := c.single_bound hi hDisk T hg
    exact c.not_excludes hi ho hxy hyz hz hu hD hg₀ hg₁ he
  · rintro ⟨P, g, hl, hg, he⟩
    obtain ⟨hg₀, hg₁⟩ := c.second_bound hi hxy hDisk T hp (hP hl) hg
    exact c.not_excludes hi ho hxy hyz hz hu hD hg₀ hg₁ he
  · rintro ⟨P, g, hl, hg, hg₀, he⟩
    exact c.not_excludes hi ho hxy hyz hz hu hD hg₀
      (c.third_bound hi ho hPair T hp (hP hl) hg) he

/-- The leakage hypothesis has the output type of the three-corner
comparison. Given a successful leaf from `section6`, only the two
retained real regions remain. -/
theorem Box.Contains.retained_of_passes (c : b.Contains (M * x) (M * y) (M * z))
    (hi : b.Inside initial) (ho : b.Ordered)
    (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ x + y)
    (hu : u ≤ 1) (hD : u ^ 2 * (4 * x * y - (x + y - z) ^ 2) = 1)
    (hmin : 1 ≤ 4 * x * y - (x + y - z) ^ 2)
    (hmax : 4 * x * y - (x + y - z) ^ 2 ≤ 4 / 3)
    (hDisk : YDiskBound) (hPair : YPairBound) (T : ScalarTests u x y z p)
    (hp : 0 ≤ p) (hleak : ∀ {v : Leakage}, b.leakage = some v →
      ∃ P : ℤ, v = .penalty P ∧ M * p ≤ (P : ℝ))
    {r : Reason} (hr : b.Passes r) :
    (2 / 3 - 1 / 1000 ≤ x ∧ z ≤ 2 / 3 + 1 / 1000) ∨
    (y ≤ 52 / 100 ∧ 15 / 16 ≤ z) := by
  have hP : ∀ {P : ℤ}, b.leakage = some (.penalty P) → M * p ≤ (P : ℝ) := by
    intro P h
    obtain ⟨P', he, hp'⟩ := hleak h
    cases he
    exact hp'
  obtain ⟨h₁, h₂, h₃⟩ := c.not_gain hi ho hxy hyz hz hu hD hDisk hPair T hp hP
  cases r with
  | determinant => exact (c.not_badDet hi ho hxy hyz hz hmin hmax hr).elim
  | triangular => exact .inl (c.triangular_bounds hr)
  | square => exact .inr (c.square_bounds hr)
  | single => exact (h₁ hr).elim
  | impossible =>
    obtain ⟨_, he, _⟩ := hleak (v := .impossible) hr
    cases he
  | second => exact (h₂ hr).elim
  | third => exact (h₃ hr).elim

/-- Section 6, given the finite check and a sound three-corner calculation.
All coordinates in the conclusion are unscaled. -/
theorem section6_retained (ok : check = true)
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ x + y)
    (hl : √3 / 2 ≤ u) (hu : u ≤ 1) (hD : u ^ 2 * (4 * x * y - (x + y - z) ^ 2) = 1)
    (hDisk : YDiskBound) (hPair : YPairBound) (T : ScalarTests u x y z p)
    (hp : 0 ≤ p) (hleak : ∀ {b : Box}, b.Contains (M * x) (M * y) (M * z) →
      b.Inside initial → b.Ordered → ∀ {v : Leakage}, b.leakage = some v →
      ∃ P : ℤ, v = .penalty P ∧ M * p ≤ (P : ℝ)) :
    (2 / 3 - 1 / 1000 ≤ x ∧ z ≤ 2 / 3 + 1 / 1000) ∨
    (y ≤ 52 / 100 ∧ 15 / 16 ≤ z) := by
  have hu₀ : 0 < u := lt_of_lt_of_le (by positivity) hl
  have hmin : 1 ≤ 4 * x * y - (x + y - z) ^ 2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hu₀ 2)
    rw [hD, mul_one]
    simpa using pow_le_pow_left₀ hu₀.le hu 2
  have hmax : 4 * x * y - (x + y - z) ^ 2 ≤ 4 / 3 := by
    apply le_of_mul_le_mul_left _ (pow_pos hu₀ 2)
    rw [hD]
    have h := pow_le_pow_left₀ (by positivity) hl 2
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h
    linarith only [h]
  obtain ⟨b, r, _, c, hi, ho, _, hr⟩ := section6 ok hx hxy hyz hz hmax
  exact c.retained_of_passes hi ho hxy hyz hz hu hD hmin hmax
    hDisk hPair T hp (hleak c hi ho) hr

end Integer
end Layers
