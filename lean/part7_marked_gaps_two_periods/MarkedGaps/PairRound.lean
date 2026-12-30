-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import MarkedGaps.Boxes

@[expose] public section

noncomputable section

namespace MarkedGaps.PairRound

open Boxes Real

/-! Part IV, third test. The radii and separation in the integer computation
are all at scale `M`. The two sectors are rounded up and the triangle down. -/

/-- Upper bound on the area charged for overlap. At zero separation the
larger disk alone gives the better of the two bounds. -/
def cost (s t e : ℝ) : ℝ :=
  if s + t ≤ e ∨ t = 0 then 0
  else if e = 0 then π * s ^ 2
  else 2 * s ^ 2 * arctan (√(4 * s ^ 2 - e ^ 2) / e) - e * √(4 * s ^ 2 - e ^ 2) / 2

/-! ### Dependence on the center separation -/

-- Write the sector minus triangle as a function of the tangent of the
-- half-angle. This avoids differentiating a square root at tangency.
private def segment (u : ℝ) : ℝ := arctan u - u / (1 + u ^ 2)

private theorem segment_deriv (u : ℝ) :
    HasDerivAt segment (2 * u ^ 2 / (1 + u ^ 2) ^ 2) u := by
  have hd : 0 < 1 + u ^ 2 := by positivity
  have h := (hasDerivAt_arctan u).sub
    ((hasDerivAt_id' u).div (((hasDerivAt_id' u).pow 2).const_add 1) hd.ne')
  convert h using 1
  · rfl
  norm_num [Pi.pow_apply]
  field_simp
  ring

private theorem segment_strictMono : StrictMonoOn segment (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun u _ => (segment_deriv u).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ici, Set.mem_Ioi] at hu
    rw [(segment_deriv u).deriv]
    positivity

private theorem cost_eq_segment {s t e : ℝ} (he : 0 < e) (h : ¬(s + t ≤ e ∨ t = 0)) :
    cost s t e = 2 * s ^ 2 * segment (√(4 * s ^ 2 - e ^ 2) / e) := by
  rw [cost, ite_eq_right h, ite_eq_right he.ne', segment, mul_sub]
  congr 1
  rcases le_total (4 * s ^ 2 - e ^ 2) 0 with hr | hr
  · rw [sqrt_eq_zero_of_nonpos hr]
    ring
  have hs := sq_sqrt hr
  generalize √(4 * s ^ 2 - e ^ 2) = r at hs ⊢
  have hd : 0 < 1 + (r / e) ^ 2 := by positivity
  have heq : e ^ 2 * (1 + (r / e) ^ 2) = 4 * s ^ 2 := by
    rw [mul_add, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ he.ne')]
    linarith only [hs]
  calc
    _ = e ^ 2 * (1 + (r / e) ^ 2) * (r / e / (1 + (r / e) ^ 2)) / 2 := by
      field_simp
    _ = _ := by rw [heq]; ring

theorem cost_nonneg {s t e : ℝ} (he : 0 ≤ e) : 0 ≤ cost s t e := by
  by_cases h : s + t ≤ e ∨ t = 0
  · rw [cost, ite_eq_left h]
  rcases he.eq_or_lt with he | he
  · rw [cost, ite_eq_right h, ite_eq_left he.symm]
    positivity
  rw [cost_eq_segment he h]
  have hu : 0 ≤ √(4 * s ^ 2 - e ^ 2) / e := by positivity
  apply mul_nonneg (by positivity)
  calc
    0 = segment 0 := by simp [segment]
    _ ≤ _ := segment_strictMono.monotoneOn (Set.mem_Ici.mpr le_rfl) hu hu

theorem cost_le_disk {s t e : ℝ} (he : 0 ≤ e) : cost s t e ≤ π * s ^ 2 := by
  unfold cost
  split
  · positivity
  split
  · exact le_rfl
  calc
    _ ≤ 2 * s ^ 2 * (π / 2) :=
      (sub_le_self _ (by positivity)).trans
        (mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two _).le (by positivity))
    _ = _ := by ring

/-- The charge is nonincreasing in the center separation, including the
possible jump to zero when the two disks become disjoint. -/
theorem cost_antitoneOn (s t : ℝ) : AntitoneOn (cost s t) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  by_cases h : s + t ≤ y ∨ t = 0
  · rw [cost, ite_eq_left h]
    exact cost_nonneg hx
  have h' : ¬(s + t ≤ x ∨ t = 0) := fun h' => h (h'.imp_left (·.trans hxy))
  rcases hx.eq_or_lt with hx | hx
  · rw [show cost s t x = π * s ^ 2 by rw [cost, ite_eq_right h', ite_eq_left hx.symm]]
    exact cost_le_disk hy
  have hy' := hx.trans_le hxy
  rw [cost_eq_segment hy' h, cost_eq_segment hx h']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply segment_strictMono.monotoneOn (by show 0 ≤ _; positivity) (by show 0 ≤ _; positivity)
  exact div_le_div₀ (sqrt_nonneg _) (sqrt_le_sqrt (sub_le_sub_left
    (pow_le_pow_left₀ hx.le hxy 2) _)) hx hxy

/-- For positive ordered radii the charge decreases strictly up to the
cutoff. We compare two interior points to cover both endpoints as well. -/
theorem cost_strictAntiOn {s t : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    StrictAntiOn (cost s t) (Set.Icc 0 (s + t)) := by
  intro x hx y hy hxy
  obtain ⟨u, hxu, huy⟩ := exists_between hxy
  obtain ⟨v, huv, hvy⟩ := exists_between huy
  have hu := hx.1.trans_lt hxu
  have hv := hu.trans huv
  have hs := ht.trans_le hts
  have hvst := hvy.trans_le hy.2
  have hrad : 0 < 4 * s ^ 2 - u ^ 2 := by
    have hlt : 0 < 2 * s - u := by linarith only [hts, huv, hvst]
    nlinarith only [mul_pos hlt (show 0 < 2 * s + u by positivity)]
  calc
    cost s t y ≤ cost s t v := cost_antitoneOn s t hv.le hy.1 hvy.le
    _ < cost s t u := by
      rw [cost_eq_segment hv (not_or.mpr ⟨hvst.not_ge, ht.ne'⟩),
        cost_eq_segment hu (not_or.mpr ⟨(huv.trans hvst).not_ge, ht.ne'⟩)]
      apply mul_lt_mul_of_pos_left _ (by positivity)
      apply segment_strictMono (by show 0 ≤ _; positivity) (by show 0 ≤ _; positivity)
      exact div_lt_div₀' (sqrt_le_sqrt (sub_le_sub_left
        (pow_le_pow_left₀ hu.le huv.le 2) _)) huv (sqrt_pos.mpr hrad) hu
    _ ≤ cost s t x := cost_antitoneOn s t hx.1 hu.le hxu.le

/-- At coincidence the maximum is exactly the area of the larger disk,
including when the smaller radius vanishes. -/
theorem max_eq_disk_of_zero {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    max (π * s ^ 2) (π * s ^ 2 + π * t ^ 2 - cost s t 0) = π * s ^ 2 := by
  rcases ht.eq_or_lt with h | h
  · simp [← h, cost]
  have hpos : 0 < s + t := add_pos_of_nonneg_of_pos (ht.trans hts) h
  have h' : ¬(s + t ≤ 0 ∨ t = 0) := not_or.mpr ⟨hpos.not_ge, h.ne'⟩
  rw [cost, ite_eq_right h', ite_eq_left rfl]
  apply max_eq_left
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hts 2) pi_pos.le]

/-! ### Rounding at scale `M` -/

private theorem scale_pos : (0 : ℝ) < M := by norm_num [M]

private theorem pi_lower : (Boxes.Pi : ℝ) / M ≤ π := by
  norm_num [Boxes.Pi, M]
  linarith only [pi_gt_d20]

/-- Lower rounding for one disk area. -/
private theorem disk_le (m : ℕ) : (disk m : ℝ) / M ≤ π * ((m : ℝ) / M) ^ 2 := by
  unfold disk
  calc
    _ ≤ (↑(Boxes.Pi * m * m) : ℝ) / S / M :=
      div_le_div_of_nonneg_right Nat.cast_div_le scale_pos.le
    _ = (Boxes.Pi : ℝ) / M * ((m : ℝ) / M) ^ 2 := by
      rw [S]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right pi_lower (sq_nonneg _)

private theorem le_ceilDiv (a d : ℕ) (hd : 0 < d) :
    (a : ℝ) / d ≤ ceilDiv a d := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
  have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((a + d - 1) / d))
  rw [Nat.succ_mul] at h
  exact_mod_cast (show a ≤ ceilDiv a d * d by unfold ceilDiv; omega)

private theorem sector_le (m A : ℕ) :
    2 * ((m : ℝ) / M) ^ 2 * ((A : ℝ) / M) ≤ (ceilDiv (2 * m * m * A) S : ℝ) / M := by
  calc
    _ = (↑(2 * m * m * A) : ℝ) / S / M := by
      rw [S]
      push_cast
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_ceilDiv _ S (by decide)) scale_pos.le

private theorem triangle_le (E c : ℕ) :
    (↑(E * c / (2 * M)) : ℝ) / M ≤ (E : ℝ) / M * ((c : ℝ) / M) / 2 := by
  calc
    _ ≤ (↑(E * c) : ℝ) / ↑(2 * M) / M :=
      div_le_div_of_nonneg_right Nat.cast_div_le scale_pos.le
    _ = _ := by push_cast; ring

private theorem root_bounds (a : ℕ) :
    (rt a : ℝ) ≤ √(a : ℝ) ∧ √(a : ℝ) ≤ ↑(rt a + 1) := by
  obtain ⟨hl, hu⟩ := Nat.eq_sqrt.mp (rt_eq a)
  constructor
  · apply le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast hl
  · refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [sq]
    exact_mod_cast hu.le

/-- The lower endpoint of the interval is used in the triangle, and the
upper endpoint in the angle. -/
private theorem chord_bounds (m E : ℕ) (he : E ≤ 2 * m) :
    let c := rt (4 * m * m - E * E)
    let r := √(4 * ((m : ℝ) / M) ^ 2 - ((E : ℝ) / M) ^ 2)
    (c : ℝ) / M ≤ r ∧ r ≤ (↑(c + 1) : ℝ) / M := by
  have hs : E * E ≤ 4 * m * m := by
    calc
      _ ≤ 2 * m * (2 * m) := Nat.mul_le_mul he he
      _ = _ := by ring
  have heq : 4 * ((m : ℝ) / M) ^ 2 - ((E : ℝ) / M) ^ 2 =
      (↑(4 * m * m - E * E) : ℝ) / (M : ℝ) ^ 2 := by
    rw [Nat.cast_sub hs]
    push_cast
    ring
  dsimp only
  rw [heq, sqrt_div' _ (sq_nonneg _), sqrt_sq scale_pos.le]
  exact ⟨div_le_div_of_nonneg_right (root_bounds _).1 scale_pos.le,
    div_le_div_of_nonneg_right (root_bounds _).2 scale_pos.le⟩

private theorem sub_le_max {a b : ℕ} {p q : ℝ} (hp : 0 ≤ p)
    (h : (a : ℝ) / M - (b : ℝ) / M ≤ q) :
    (↑(a - b) : ℝ) / M ≤ max p q := by
  by_cases hba : b ≤ a
  · rw [Nat.cast_sub hba, sub_div]
    exact le_max_of_le_right h
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hba), Nat.cast_zero, zero_div]
    exact le_max_of_le_left hp

variable (hangle : ∀ n d : ℕ, 0 < d → (M : ℝ) * arctan ((n : ℝ) / d) ≤ angle n d)

include hangle in
private theorem arctan_le {x : ℝ} {k E : ℕ} (he : 0 < E) (hx : x ≤ (k : ℝ) / M) :
    arctan (x / ((E : ℝ) / M)) ≤ (angle k E : ℝ) / M := by
  calc
    _ ≤ arctan ((k : ℝ) / M / ((E : ℝ) / M)) :=
      arctan_mono (div_le_div_of_nonneg_right hx (by positivity))
    _ = arctan ((k : ℝ) / E) := by rw [div_div_div_cancel_right₀ scale_pos.ne']
    _ ≤ _ := (le_div_iff₀' scale_pos).mpr (hangle k E he)

include hangle in
/-- Part IV, third test. The first entry of the maximum covers both
zero separation and truncation of the integer difference to zero. -/
theorem pairGain_le (m n E : ℕ) (hnm : n ≤ m) :
    let s := (m : ℝ) / M
    let t := (n : ℝ) / M
    let e := (E : ℝ) / M
    (pairGain m n E : ℝ) / M ≤ max (π * s ^ 2) (π * s ^ 2 + π * t ^ 2 - cost s t e) := by
  have hzero (k : ℕ) : (k : ℝ) / M = 0 ↔ k = 0 := by
    rw [div_eq_zero_iff, or_iff_left scale_pos.ne', Nat.cast_eq_zero]
  have hfree : (m : ℝ) / M + (n : ℝ) / M ≤ (E : ℝ) / M ↔ m + n ≤ E := by
    rw [← add_div, div_le_div_iff_of_pos_right scale_pos, ← Nat.cast_add, Nat.cast_le]
  have hbeq (k : ℕ) : k.beq 0 = true ↔ k = 0 := by
    cases k <;> simp [Nat.beq]
  simp only [pairGain, Bool.cond_eq_ite, Bool.or_eq_true, Nat.ble_eq, hbeq,
    cost, hfree, hzero]
  by_cases h : m + n ≤ E ∨ n = 0
  · rw [ite_eq_left h, ite_eq_left h, sub_zero, Nat.cast_add, add_div]
    exact le_max_of_le_right (add_le_add (disk_le m) (disk_le n))
  rw [ite_eq_right h, ite_eq_right h]
  by_cases hE : E = 0
  · rw [ite_eq_left hE]
    exact le_max_of_le_left (disk_le m)
  rw [ite_eq_right hE, ite_eq_right hE]
  let c := rt (4 * m * m - E * E)
  let r := √(4 * ((m : ℝ) / M) ^ 2 - ((E : ℝ) / M) ^ 2)
  obtain ⟨hl, hu⟩ := chord_bounds m E (by omega)
  have ht := (triangle_le E c).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) (by norm_num))
  have ha := arctan_le hangle (Nat.pos_of_ne_zero hE) hu
  have hs := (mul_le_mul_of_nonneg_left ha
    (show 0 ≤ 2 * ((m : ℝ) / M) ^ 2 by positivity)).trans (sector_le m (angle (c + 1) E))
  apply sub_le_max (by positivity)
  rw [Nat.cast_add, Nat.cast_add, add_div, add_div]
  calc
    _ ≤ π * ((m : ℝ) / M) ^ 2 + π * ((n : ℝ) / M) ^ 2 + (E : ℝ) / M * r / 2 -
        2 * ((m : ℝ) / M) ^ 2 * arctan (r / ((E : ℝ) / M)) :=
      sub_le_sub (add_le_add (add_le_add (disk_le m) (disk_le n)) ht) hs
    _ = _ := by dsimp only [r]; ring

include hangle in
/-- The same certificate applies when the actual separation is at least
the scaled integer lower bound used by the box. -/
theorem pairGain_le_of_le (m n E : ℕ) (hnm : n ≤ m) {e : ℝ} (he : (E : ℝ) / M ≤ e) :
    let s := (m : ℝ) / M
    let t := (n : ℝ) / M
    (pairGain m n E : ℝ) / M ≤ max (π * s ^ 2) (π * s ^ 2 + π * t ^ 2 - cost s t e) := by
  have hE : 0 ≤ (E : ℝ) / M := by positivity
  exact (pairGain_le hangle m n E hnm).trans (max_le_max le_rfl
    (sub_le_sub_left (cost_antitoneOn _ _ hE (hE.trans he) he) _))

end MarkedGaps.PairRound
