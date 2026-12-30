-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Sign
public import FourierGaps.Grid

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

private theorem half_short_sub (u v : E4)
    (hu : u ∈ halfGrid) (hv : v ∈ halfGrid) :
    u - v ∈ halfGrid := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · left
    intro i
    obtain ⟨m, hm⟩ := hu i
    obtain ⟨n, hn⟩ := hv i
    refine ⟨m - n, ?_⟩
    rw [PiLp.sub_apply, hm, hn, Int.cast_sub]
  · right
    intro i
    obtain ⟨m, hm⟩ := hu i
    obtain ⟨n, hn⟩ := hv i
    refine ⟨m - n - 1, ?_⟩
    rw [PiLp.sub_apply, hm, hn, Int.cast_sub, Int.cast_sub, Int.cast_one]
    ring
  · right
    intro i
    obtain ⟨m, hm⟩ := hu i
    obtain ⟨n, hn⟩ := hv i
    refine ⟨m - n, ?_⟩
    rw [PiLp.sub_apply, hm, hn, Int.cast_sub]
    ring
  · left
    intro i
    obtain ⟨m, hm⟩ := hu i
    obtain ⟨n, hn⟩ := hv i
    refine ⟨m - n, ?_⟩
    rw [PiLp.sub_apply, hm, hn, Int.cast_sub]
    ring

private theorem half_short_neg (x : E4) (hd : x + x ∈ halfGrid) :
    -x - x ∈ halfGrid := by
  have hzero : (0 : E4) ∈ halfGrid := by
    left
    intro i
    refine ⟨0, ?_⟩
    change (0 : ℝ) = ((0 : ℤ) : ℝ)
    rw [Int.cast_zero]
  rw [show -x - x = 0 - (x + x) by abel]
  exact half_short_sub 0 (x + x) hzero hd

-- Reduce each coordinate by an integer using the parity of its double.
private theorem half_short_reduce (x : E4) (a : ℝ)
    (h : ∀ i : Fin 4, ∃ m : ℤ, (x + x) i = (m : ℝ) + 2 * a) :
    ∃ y : E4, y - x ∈ halfGrid ∧
      ∀ i : Fin 4, y i = a ∨ y i = a + 1 / 2 := by
  have hr (i : Fin 4) :
      ∃ k : ℤ, x i - (k : ℝ) = a ∨ x i - (k : ℝ) = a + 1 / 2 := by
    obtain ⟨m, hm⟩ := h i
    rw [PiLp.add_apply] at hm
    obtain ⟨k, hk⟩ : ∃ k : ℤ, m = 2 * k ∨ m = 2 * k + 1 :=
      ⟨m / 2, by omega⟩
    refine ⟨k, ?_⟩
    rcases hk with hk | hk
    · left
      rw [hk] at hm
      push_cast at hm
      linarith only [hm]
    · right
      rw [hk] at hm
      push_cast at hm
      linarith only [hm]
  choose k hk using hr
  let y : E4 := WithLp.toLp 2 (fun i : Fin 4 => x i - (k i : ℝ))
  refine ⟨y, ?_, ?_⟩
  · left
    intro i
    refine ⟨-(k i), ?_⟩
    change x i - (k i : ℝ) - x i = ((-(k i) : ℤ) : ℝ)
    rw [Int.cast_neg]
    ring
  · intro i
    exact hk i

private theorem half_short_of_sq (v : E4) (h : ‖v‖ ^ 2 < 1) :
    ‖v‖ < 1 := by
  nlinarith only [h, sq_nonneg (‖v‖ - 1)]

private theorem half_short_dist (v : E4) (i : Fin 4)
    (hi : ‖v‖ ^ 2 < 2 * v i) :
    ‖v - gridBasis i‖ < 1 := by
  have hinner (w : E4) : ⟪w, gridBasis i⟫_ℝ = w i := by
    rw [real_inner_comm]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp [gridBasis]
    · intro j _ hji
      simp [gridBasis, Matrix.one_apply, hji]
    · simp
  have hunit : ‖gridBasis i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hinner (gridBasis i)]
    simp [gridBasis, Matrix.one_apply]
  apply half_short_of_sq (v - gridBasis i)
  rw [norm_sub_sq_real, hinner v, hunit]
  linarith only [hi]

-- A representative with coordinates zero or one half must have a zero
-- coordinate, since the constant half vector belongs to the half grid.
private theorem half_short_binary (x v : E4) (hx : x ∉ halfGrid)
    (hvx : v - x ∈ halfGrid)
    (hv : ∀ i : Fin 4, v i = 0 ∨ v i = 1 / 2) :
    ‖v‖ ^ 2 < 1 := by
  have hzero : ∃ i : Fin 4, v i = 0 := by
    by_contra! hn
    have hm : v ∈ halfGrid := by
      right
      intro i
      refine ⟨0, ?_⟩
      rw [Int.cast_zero, zero_add]
      exact (hv i).resolve_left (hn i)
    have he := half_short_sub v (v - x) hm hvx
    rw [show v - (v - x) = x by abel] at he
    exact hx he
  obtain ⟨i, hi⟩ := hzero
  rw [EuclideanSpace.norm_sq_eq]
  calc
    (∑ j : Fin 4, ‖v j‖ ^ 2) < ∑ _j : Fin 4, (1 / 4 : ℝ) := by
      refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ i, ?_⟩
      · intro j _
        rw [Real.norm_eq_abs, sq_abs]
        rcases hv j with hj | hj <;> norm_num [hj]
      · rw [hi]
        norm_num
    _ = 1 := by norm_num [Fin.sum_univ_four]

private theorem half_short_quarter (v : E4)
    (hv : ∀ i : Fin 4, v i = -(1 / 4) ∨ v i = 1 / 4) :
    ‖v‖ ^ 2 = 1 / 4 := by
  have hs (i : Fin 4) : ‖v i‖ ^ 2 = 1 / 16 := by
    rw [Real.norm_eq_abs, sq_abs]
    rcases hv i with hi | hi <;> norm_num [hi]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [hs]
  norm_num [Fin.sum_univ_four]

theorem half_short {x : E4} (hx : x ∉ halfGrid) (hd : x + x ∈ halfGrid) :
    (∀ i : Fin 4, ∃ y : E4, y - x ∈ halfGrid ∧ ‖y‖ < 1 ∧
      ‖y - gridBasis i‖ < 1) ∧
    ∃ y z : E4, y - x ∈ halfGrid ∧ z - x ∈ halfGrid ∧
      ‖y‖ < 1 ∧ ‖z‖ < 1 ∧
      ∀ i : Fin 4, ∃ n : ℤ, (y - z) i = (n : ℝ) + 1 / 2 := by
  have hneg := half_short_neg x hd
  rcases hd with h | h
  · -- Integral double. Use complementary representatives.
    obtain ⟨y, hyx, hy⟩ := half_short_reduce x 0 (by
      intro i
      obtain ⟨m, hm⟩ := h i
      refine ⟨m, ?_⟩
      rw [hm, mul_zero, add_zero])
    simp only [zero_add] at hy
    let z : E4 := halfStep - y
    have hzi (i : Fin 4) : z i = 1 / 2 - y i := rfl
    have hz (i : Fin 4) : z i = 0 ∨ z i = 1 / 2 := by
      rw [hzi i]
      rcases hy i with hi | hi <;> norm_num [hi]
    have hstep : halfStep ∈ halfGrid := by
      right
      intro i
      refine ⟨0, ?_⟩
      change (1 / 2 : ℝ) = ((0 : ℤ) : ℝ) + 1 / 2
      rw [Int.cast_zero, zero_add]
    have hsum : y + x ∈ halfGrid := by
      rw [show y + x = (y - x) - (-x - x) by abel]
      exact half_short_sub (y - x) (-x - x) hyx hneg
    have hzx : z - x ∈ halfGrid := by
      change halfStep - y - x ∈ halfGrid
      rw [show halfStep - y - x = halfStep - (y + x) by abel]
      exact half_short_sub halfStep (y + x) hstep hsum
    have hy2 := half_short_binary x y hx hyx hy
    have hz2 := half_short_binary x z hx hzx hz
    have hyn := half_short_of_sq y hy2
    have hzn := half_short_of_sq z hz2
    constructor
    · intro i
      rcases hy i with hi | hi
      · refine ⟨z, hzx, hzn, half_short_dist z i ?_⟩
        rw [hzi i, hi]
        linarith only [hz2]
      · refine ⟨y, hyx, hyn, half_short_dist y i ?_⟩
        rw [hi]
        linarith only [hy2]
    · refine ⟨y, z, hyx, hzx, hyn, hzn, ?_⟩
      intro i
      change ∃ n : ℤ, y i - (1 / 2 - y i) = (n : ℝ) + 1 / 2
      rcases hy i with hi | hi
      · exact ⟨-1, by norm_num [hi]⟩
      · exact ⟨0, by norm_num [hi]⟩
  · -- Half-integral double. Both signs of the quarter vector are short.
    obtain ⟨y, hyx, hy⟩ := half_short_reduce x (-(1 / 4)) (by
      intro i
      obtain ⟨m, hm⟩ := h i
      refine ⟨m + 1, ?_⟩
      rw [hm, Int.cast_add, Int.cast_one]
      ring)
    have hq (i : Fin 4) : y i = -(1 / 4) ∨ y i = 1 / 4 := by
      rcases hy i with hi | hi
      · exact Or.inl hi
      · right
        rw [hi]
        norm_num
    have hzx : -y - x ∈ halfGrid := by
      rw [show -y - x = (-x - x) - (y - x) by abel]
      exact half_short_sub (-x - x) (y - x) hneg hyx
    have hy2 := half_short_quarter y hq
    have hyn : ‖y‖ < 1 := by
      apply half_short_of_sq y
      rw [hy2]
      norm_num
    have hzn : ‖-y‖ < 1 := by
      rw [norm_neg]
      exact hyn
    constructor
    · intro i
      rcases hq i with hi | hi
      · refine ⟨-y, hzx, hzn, half_short_dist (-y) i ?_⟩
        rw [norm_neg, hy2]
        change (1 / 4 : ℝ) < 2 * (-(y i))
        norm_num [hi]
      · refine ⟨y, hyx, hyn, half_short_dist y i ?_⟩
        rw [hy2, hi]
        norm_num
    · refine ⟨y, -y, hyx, hzx, hyn, hzn, ?_⟩
      intro i
      change ∃ n : ℤ, y i - (-(y i)) = (n : ℝ) + 1 / 2
      rcases hq i with hi | hi
      · exact ⟨-1, by norm_num [hi]⟩
      · exact ⟨0, by norm_num [hi]⟩

end FourierGaps
