-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic
public import MarkedGaps.Boxes
public import MarkedGaps.Lens

@[expose] public section

noncomputable section

namespace MarkedGaps.GainRound

open Boxes
open scoped Real

/-!
# Rounding the single and double gains in Part IV

The integer coordinates of the lens have scale `S = M * M`. The numerator
and the two angles have scale `M`. We keep each comparison at its original
scale until the final division.
-/

private theorem M_pos : 0 < (M : ℝ) := by norm_num [M]

private theorem S_pos : 0 < (S : ℝ) := by norm_num [S, M]

private theorem cast_half : ((M / 2 : ℕ) : ℝ) = (M : ℝ) / 2 := by
  norm_num [M]

private theorem cast_quarter : ((S / 4 : ℕ) : ℝ) = (S : ℝ) / 4 := by
  norm_num [S, M]

theorem pi_scaled_lt : (Boxes.Pi : ℝ) < π * M := by
  norm_num [Boxes.Pi, M]
  linarith only [Real.pi_gt_d20]

private theorem floor_mul_le (n d : ℕ) : ((n / d : ℕ) : ℝ) * d ≤ n := by
  exact_mod_cast Nat.div_mul_le_self n d

/-- The integer disk area rounds down at every radius. -/
theorem disk_le (m : ℕ) : (disk m : ℝ) / M ≤ π * ((m : ℝ) / M) ^ 2 := by
  have hf := floor_mul_le (Boxes.Pi * m * m) S
  rw [Nat.cast_mul, Nat.cast_mul] at hf
  have h : (disk m : ℝ) * S ≤ π * M * m * m :=
    hf.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right pi_scaled_lt.le (Nat.cast_nonneg m)) (Nat.cast_nonneg m))
  apply (div_le_iff₀ M_pos).mpr
  apply le_of_mul_le_mul_right _ S_pos
  refine h.trans_eq ?_
  rw [S, Nat.cast_mul]
  have := M_pos
  field_simp

/-- Trap a scaled length between the integer square root and its successor.
The square identity also ensures that natural subtraction is exact. -/
private theorem root_bounds {p a : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (he : (p : ℝ) - (a : ℝ) * a = x ^ 2) :
    (rt (p - a * a) : ℝ) ≤ x ∧ x < ((rt (p - a * a) + 1 : ℕ) : ℝ) := by
  have hle : a * a ≤ p := by
    have h := sub_nonneg.mp (he.symm ▸ sq_nonneg x : 0 ≤ (p : ℝ) - a * a)
    exact_mod_cast h
  have hsq : ((p - a * a : ℕ) : ℝ) = x ^ 2 := by
    rw [Nat.cast_sub hle, Nat.cast_mul, he]
  obtain ⟨hl, hu⟩ := Nat.eq_sqrt.mp (rt_eq (p - a * a))
  constructor
  · apply (sq_le_sq₀ (Nat.cast_nonneg _) hx).mp
    rw [← hsq, sq]
    exact_mod_cast hl
  · apply (sq_lt_sq₀ hx (Nat.cast_nonneg _)).mp
    rw [← hsq, sq]
    exact_mod_cast hu

/-- A common scale for the two arguments cancels in the angle.
Only the numerator needs rounding. -/
private theorem angle_le
    (hangle : ∀ n d : ℕ, 0 < d → (M : ℝ) * Real.arctan ((n : ℝ) / d) ≤ angle n d)
    {n d : ℕ} {x y : ℝ} (hy : 0 < y) (hn : x * S ≤ (n : ℝ))
    (hd : (d : ℝ) = y * S) :
    (M : ℝ) * Real.arctan (x / y) ≤ angle n d := by
  have hd' : 0 < (d : ℝ) := hd.symm ▸ mul_pos hy S_pos
  refine le_trans ?_ (hangle n d (Nat.cast_pos.mp hd'))
  apply mul_le_mul_of_nonneg_left _ M_pos.le
  rw [Real.arctan_le_arctan_iff, ← mul_div_mul_right x y S_pos.ne', hd]
  exact div_le_div_of_nonneg_right hn (mul_pos hy S_pos).le

/-- Compare the two quotients after clearing the real denominators.
The integer division contributes a further downward rounding. -/
private theorem quotient_le {N B : ℕ} {x y : ℝ}
    (hN : (N : ℝ) ≤ M * x) (hB : (M : ℝ) * y ≤ B) (hy : 0 < y) :
    ((Boxes.Pi * N / (4 * B) : ℕ) : ℝ) / M ≤ π * x / (4 * y) := by
  let q := Boxes.Pi * N / (4 * B)
  have hf : (q : ℝ) * (4 * (B : ℝ)) ≤ (Boxes.Pi : ℝ) * N := by
    exact_mod_cast Nat.div_mul_le_self (Boxes.Pi * N) (4 * B)
  apply (div_le_div_iff₀ M_pos (by positivity : 0 < 4 * y)).mpr
  apply le_of_mul_le_mul_right _ M_pos
  calc
    (q : ℝ) * (4 * y) * M = (q : ℝ) * (4 * (M * y)) := by ring
    _ ≤ (q : ℝ) * (4 * (B : ℝ)) := by gcongr
    _ ≤ (Boxes.Pi : ℝ) * N := hf
    _ ≤ (π * M) * (M * x) :=
      mul_le_mul pi_scaled_lt.le hN (Nat.cast_nonneg N) (mul_pos Real.pi_pos M_pos).le
    _ = π * x * M * M := by ring

/-- If subtraction would truncate, the disk can be omitted. Otherwise
the floor in the triangle term and the upper angle both lower the numerator. -/
private theorem fraction_le {s r : ℝ} {C A B : ℕ}
    (hr : 1 / 2 ≤ r) (hov : r < 1 / 2 + s) (hβ : 0 < Lens.beta s r)
    (hc : (C : ℝ) ≤ Lens.c s r * S)
    (hA : (M : ℝ) * Lens.alpha s r ≤ A) (hB : (M : ℝ) * Lens.beta s r ≤ B) :
    ((Boxes.Pi * (2 * (C / M) - A) / (4 * B) : ℕ) : ℝ) / M ≤ Lens.optionalL s r := by
  by_cases h : A ≤ 2 * (C / M)
  · have ht : ((C / M : ℕ) : ℝ) ≤ M * Lens.c s r := by
      apply le_of_mul_le_mul_right _ M_pos
      refine ((floor_mul_le C M).trans hc).trans_eq ?_
      rw [S, Nat.cast_mul]
      ring
    have hN : ((2 * (C / M) - A : ℕ) : ℝ) ≤ M * (2 * Lens.c s r - Lens.alpha s r) := by
      rw [Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [ht, hA]
    rw [Lens.optionalL, ite_eq_left hr, Lens.L_overlap hov]
    exact le_max_of_le_right (quotient_le hN hB hβ)
  · rw [Nat.sub_eq_zero_of_le (lt_of_not_ge h).le, mul_zero, Nat.zero_div, Nat.cast_zero,
      zero_div]
    exact Lens.optionalL_nonneg _ _

/-- Exact integer coordinates `a` and `b` at scale `S` suffice to control
both angles with the same upward-rounded square root. -/
private theorem overlap_le
    (hangle : ∀ n d : ℕ, 0 < d → (M : ℝ) * Real.arctan ((n : ℝ) / d) ≤ angle n d)
    {J a b : ℕ} {s r : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hr : 1 / 2 ≤ r) (hov : r < 1 / 2 + s)
    (hJ : ((J * M : ℕ) : ℝ) = r ^ 2 * S)
    (ha : (a : ℝ) = Lens.a s r * S) (hb : (b : ℝ) = Lens.b s r * S) :
    let c := rt (J * M * S - a * a)
    let N := 2 * (c / M) - angle (c + 1) a
    ((Boxes.Pi * N / (4 * angle (c + 1) b) : ℕ) : ℝ) / M ≤ Lens.optionalL s r := by
  have he : ((J * M * S : ℕ) : ℝ) - (a : ℝ) * a = (Lens.c s r * S) ^ 2 := by
    rw [Nat.cast_mul, hJ, ha, mul_pow, Lens.c_sq hs hs' hr hov]
    ring
  obtain ⟨hl, hu⟩ := root_bounds (mul_pos (Lens.c_pos hs hs' hr hov) S_pos).le he
  exact fraction_le hr hov (Lens.beta_pos hs hs' hr hov) hl
    (angle_le hangle (Lens.a_pos hs hs' hr) hu.le ha)
    (angle_le hangle (Lens.b_pos hs hr) hu.le hb)

private theorem scaled_coords {J m : ℕ} {s r : ℝ}
    (hm : m ≤ M / 2) (hJ : M / 4 ≤ J)
    (hms : (m : ℝ) = s * M) (hJr : ((J * M : ℕ) : ℝ) = r ^ 2 * S) :
    ((J * M + S / 4 - m * m : ℕ) : ℝ) = Lens.a s r * S ∧
    ((J * M - S / 4 + m * m : ℕ) : ℝ) = Lens.b s r * S := by
  have hm4 : m * m ≤ S / 4 := Nat.mul_le_mul hm hm
  have hJ4 : S / 4 ≤ J * M := Nat.mul_le_mul_right M hJ
  have hm2 : ((m * m : ℕ) : ℝ) = s ^ 2 * S := by
    rw [Nat.cast_mul, hms, S, Nat.cast_mul]
    ring
  constructor
  · rw [Nat.cast_sub (hm4.trans (Nat.le_add_left _ _)), Nat.cast_add, hJr,
      cast_quarter, hm2, Lens.a]
    ring
  · rw [Nat.cast_add, Nat.cast_sub hJ4, hJr, cast_quarter, hm2, Lens.b]
    ring

private theorem no_overlap_iff {J m : ℕ} {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hms : (m : ℝ) = s * M) (hJr : ((J * M : ℕ) : ℝ) = r ^ 2 * S) :
    (m + M / 2) * (m + M / 2) ≤ J * M ↔ 1 / 2 + s ≤ r := by
  have he : (((m + M / 2) * (m + M / 2) : ℕ) : ℝ) = (1 / 2 + s) ^ 2 * S := by
    rw [Nat.cast_mul, Nat.cast_add, cast_half, hms, S, Nat.cast_mul]
    ring
  rw [← Nat.cast_le (α := ℝ), he, hJr, mul_le_mul_iff_left₀ S_pos,
    sq_le_sq₀ (by positivity) hr]

/-- Integer lower gain for a disk of radius `m / M` and squared height `J / M`.
This applies to the single disk and to each summand of the double gain.
The only input about the angle routine is its upper bound at positive denominators. -/
theorem gain_le_optionalL
    (hangle : ∀ n d : ℕ, 0 < d → (M : ℝ) * Real.arctan ((n : ℝ) / d) ≤ angle n d)
    (J m : ℕ) (hm : m ≤ M / 2) :
    (gain J m : ℝ) / M ≤ Lens.optionalL ((m : ℝ) / M) (Real.sqrt ((J : ℝ) / M)) := by
  let s := (m : ℝ) / M
  let r := Real.sqrt ((J : ℝ) / M)
  change (gain J m : ℝ) / M ≤ Lens.optionalL s r
  simp only [gain, Bool.cond_eq_ite, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq]
  split
  · rw [Nat.cast_zero, zero_div]
    exact Lens.optionalL_nonneg _ _
  rename_i h
  obtain ⟨hJ, hm0⟩ := not_or.mp h
  have hJ' : M / 4 ≤ J := le_of_not_gt hJ
  have hm_ne : m ≠ 0 := by
    rintro rfl
    exact hm0 rfl
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne)) M_pos
  have hs' : s ≤ 1 / 2 := by
    apply (div_le_iff₀ M_pos).mpr
    have hl : (m : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := Nat.cast_le.mpr hm
    rw [cast_half] at hl
    linarith only [hl]
  have hr : 1 / 2 ≤ r := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ M_pos).mpr
    have hl : ((M / 4 : ℕ) : ℝ) ≤ J := Nat.cast_le.mpr hJ'
    norm_num [M] at hl ⊢
    exact hl
  have hms : (m : ℝ) = s * M := (div_mul_cancel₀ _ M_pos.ne').symm
  have hJr : ((J * M : ℕ) : ℝ) = r ^ 2 * S := by
    rw [Nat.cast_mul, show r ^ 2 = (J : ℝ) / M from
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg J) M_pos.le), S, Nat.cast_mul,
      ← mul_assoc, div_mul_cancel₀ _ M_pos.ne']
  have hdisj := no_overlap_iff hs.le (Real.sqrt_nonneg _) hms hJr
  split
  · next h =>
      rw [Lens.optionalL, ite_eq_left hr, Lens.L_no_overlap (hdisj.mp h)]
      exact le_max_of_le_right (disk_le m)
  · next h =>
      obtain ⟨ha, hb⟩ := scaled_coords hm hJ' hms hJr
      exact overlap_le hangle hs hs' hr (lt_of_not_ge (mt hdisj.mpr h)) hJr ha hb

/-- Specialization to the disk of radius one half. -/
theorem single_le_optionalL
    (hangle : ∀ n d : ℕ, 0 < d → (M : ℝ) * Real.arctan ((n : ℝ) / d) ≤ angle n d)
    (J : ℕ) :
    (gain J (M / 2) : ℝ) / M ≤ Lens.optionalL (1 / 2) (Real.sqrt ((J : ℝ) / M)) := by
  have h := gain_le_optionalL hangle J (M / 2) le_rfl
  have he : ((M / 2 : ℕ) : ℝ) / M = 1 / 2 := by norm_num [M]
  rw [he] at h
  exact h

/-- Rounding both contributions at a common radius preserves the lower bound. -/
theorem double_le_optionalL
    (hangle : ∀ n d : ℕ, 0 < d → (M : ℝ) * Real.arctan ((n : ℝ) / d) ≤ angle n d)
    (J K m : ℕ) (hm : m ≤ M / 2) :
    ((gain J m + gain K m : ℕ) : ℝ) / M ≤
      Lens.optionalL ((m : ℝ) / M) (Real.sqrt ((J : ℝ) / M)) +
      Lens.optionalL ((m : ℝ) / M) (Real.sqrt ((K : ℝ) / M)) := by
  rw [Nat.cast_add, add_div]
  exact add_le_add (gain_le_optionalL hangle J m hm) (gain_le_optionalL hangle K m hm)

end MarkedGaps.GainRound
