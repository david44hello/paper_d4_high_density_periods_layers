-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic
public import MarkedGaps.Foundation

@[expose] public section
noncomputable section

namespace MarkedGaps.D4Sites

open D4GaussianOptimality FourierGaps
open scoped InnerProductSpace Matrix Classical

theorem d4_add_mem {x y : E4} (hx : x ∈ D4) (hy : y ∈ D4) :
    x + y ∈ D4 := by
  obtain ⟨m, hm, a, ha⟩ := hx
  obtain ⟨n, hn, b, hb⟩ := hy
  refine ⟨fun i => m i + n i, ?_, a + b, ?_⟩
  · intro i
    change x i + y i = ((m i + n i : ℤ) : ℝ)
    rw [hm i, hn i, Int.cast_add]
  · rw [Finset.sum_add_distrib, ha, hb]
    ring

theorem d4_sub_mem {x y : E4} (hx : x ∈ D4) (hy : y ∈ D4) :
    x - y ∈ D4 := by
  obtain ⟨m, hm, a, ha⟩ := hx
  obtain ⟨n, hn, b, hb⟩ := hy
  refine ⟨fun i => m i - n i, ?_, a - b, ?_⟩
  · intro i
    change x i - y i = ((m i - n i : ℤ) : ℝ)
    rw [hm i, hn i, Int.cast_sub]
  · rw [Finset.sum_sub_distrib, ha, hb]
    ring

/-- Every translated unit window injects into the radius-two window at the origin. -/
theorem checkerboard_bounded : checkerboard.TranslationBounded := by
  refine ⟨(checkerboard.window 2).card, fun t => ?_⟩
  let A : Finset D4 := (checkerboard.translate t).window 1
  change A.card ≤ _
  by_cases h : A.Nonempty
  · obtain ⟨i, hi⟩ := h
    let f : D4 → D4 := fun j =>
      ⟨(j : E4) - (i : D4).val, d4_sub_mem j.2 (i : D4).2⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro j hj
      have hi' : ‖(i : D4).val + t‖ < 1 :=
        (Config.mem_window (X := checkerboard.translate t) (i := i) (r := 1)).mp hi
      have hj' : ‖(j : D4).val + t‖ < 1 :=
        (Config.mem_window (X := checkerboard.translate t) (i := j) (r := 1)).mp hj
      apply (Config.mem_window (X := checkerboard) (i := f j) (r := 2)).mpr
      change ‖(j : D4).val - (i : D4).val‖ < 2
      rw [← add_sub_add_right_eq_sub (j : D4).val (i : D4).val t]
      exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith)
    · intro x _ y _ he
      exact Subtype.ext (sub_left_inj.mp
        (show (x : D4).val - (i : D4).val = (y : D4).val - (i : D4).val
          from congrArg Subtype.val he))
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Translation by any checkerboard vector permutes its sites. -/
theorem checkerboard_period {v : E4} (hv : v ∈ D4) :
    IsPeriod checkerboard v := by
  let e : D4 ≃ D4 :=
    { toFun := fun x => ⟨(x : E4) + v, d4_add_mem x.2 hv⟩
      invFun := fun y => ⟨(y : E4) - v, d4_sub_mem y.2 hv⟩
      left_inv := fun _ => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun _ => Subtype.ext (sub_add_cancel _ _) }
  exact ⟨e, fun _ => rfl⟩

/-- The root common to both pairs of periods. -/
def root1100 : E4 := intVec ![1, 1, 0, 0]

/-- The second root of the pair forming an angle of sixty degrees. -/
def root1010 : E4 := intVec ![1, 0, 1, 0]

/-- The second root of the orthogonal pair. -/
def root0011 : E4 := intVec ![0, 0, 1, 1]

theorem root1100_mem : root1100 ∈ D4 := by
  refine ⟨![1, 1, 0, 0], fun _ => rfl, 1, ?_⟩
  norm_num [Fin.sum_univ_four]

theorem root1010_mem : root1010 ∈ D4 := by
  refine ⟨![1, 0, 1, 0], fun _ => rfl, 1, ?_⟩
  norm_num [Fin.sum_univ_four]

theorem root0011_mem : root0011 ∈ D4 := by
  refine ⟨![0, 0, 1, 1], fun _ => rfl, 1, ?_⟩
  norm_num [Fin.sum_univ_four]

theorem inner_1100_1100 : ⟪root1100, root1100⟫_ℝ = 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  norm_num [root1100, intVec]

theorem inner_1010_1010 : ⟪root1010, root1010⟫_ℝ = 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  norm_num [root1010, intVec]

theorem inner_0011_0011 : ⟪root0011, root0011⟫_ℝ = 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  norm_num [root0011, intVec]

theorem inner_1100_1010 : ⟪root1100, root1010⟫_ℝ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  norm_num [root1100, root1010, intVec]

theorem inner_1100_0011 : ⟪root1100, root0011⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  norm_num [root1100, root0011, intVec]

/-- The Gram determinant of the sixty-degree pair is three. -/
theorem area_1100_1010 :
    MarkedGaps.area root1100 root1010 = Real.sqrt 3 := by
  rw [MarkedGaps.area, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_1100_1100, inner_1010_1010,
    inner_1100_1010]
  apply congrArg Real.sqrt
  norm_num

/-- The Gram determinant of the orthogonal pair is four. -/
theorem area_1100_0011 :
    MarkedGaps.area root1100 root0011 = 2 := by
  rw [MarkedGaps.area, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_1100_1100, inner_0011_0011,
    inner_1100_0011]
  rw [show (2 : ℝ) * 2 - 0 ^ 2 = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- The checkerboard has two independent periods spanning area exactly `√3`. -/
theorem checkerboard_twoPeriods_sqrt_three :
    MarkedGaps.TwoPeriods checkerboard (Real.sqrt 3) := by
  refine ⟨root1100, root1010, checkerboard_period root1100_mem,
    checkerboard_period root1010_mem, ?_, area_1100_1010.le⟩
  rw [area_1100_1010]
  positivity

/-- The checkerboard has two orthogonal periods spanning area exactly two. -/
theorem checkerboard_twoPeriods_two :
    MarkedGaps.TwoPeriods checkerboard 2 := by
  refine ⟨root1100, root0011, checkerboard_period root1100_mem,
    checkerboard_period root0011_mem, ?_, area_1100_0011.le⟩
  rw [area_1100_0011]
  norm_num

end MarkedGaps.D4Sites
