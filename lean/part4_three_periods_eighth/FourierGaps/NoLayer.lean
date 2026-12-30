-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import FourierGaps.Examples
public import FourierGaps.Density
public import FourierGaps.PeriodOrbits

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical Matrix

/-- Every occurrence in an entire lattice layer is the midpoint of two
other occurrences in that layer. -/
private theorem layer_opposite_sites (Y : Config) (u : ℝ) (h : Layers Y u)
    (s : Y.Site) :
    ∃ a b : Y.Site, a ≠ s ∧ b ≠ s ∧
      Y.pos a + Y.pos b = Y.pos s + Y.pos s := by
  obtain ⟨I, p, b, e, _, _, hp⟩ := h
  obtain ⟨⟨i, n⟩, rfl⟩ := e.surjective s
  let d : Fin 3 → ℤ := fun _ => 1
  have hne (m : Fin 3 → ℤ) (hm : m 0 ≠ n 0) :
      e (i, m) ≠ e (i, n) := by
    intro he
    have hmn : m = n := congrArg Prod.snd (e.injective he)
    exact hm (congrFun hmn 0)
  refine ⟨e (i, n + d), e (i, n - d), hne (n + d) ?_, hne (n - d) ?_, ?_⟩
  · change n 0 + 1 ≠ n 0
    omega
  · change n 0 - 1 ≠ n 0
    omega
  · have hsum : (n + d) + (n - d) = n + n := by abel
    rw [hp i (n + d), hp i (n - d), hp i n, add_add_add_comm,
      ← PeriodOrbits.shift_add (b i) (n + d) (n - d), hsum,
      PeriodOrbits.shift_add (b i) n n, add_add_add_comm]

/-- Move only the origin of the checkerboard. If twice its new position
lies outside the checkerboard lattice, no layer decomposition survives. -/
private theorem move_checkerboard_origin (ε : ℝ) (x : E4)
    (hx : ‖x‖ ≤ ε) (hxx : x + x ∉ D4) :
    ∃ Y : Config, checkerboard.Displaced Y ε ∧ ¬ ∃ u : ℝ, Layers Y u := by
  let o : D4 := ⟨0, d4_zero_mem⟩
  let f : D4 → E4 := fun v => if v = o then x else (v : E4)
  have ho : f o = x := by simp [f]
  have hfix (v : D4) (hv : v ≠ o) : f v = (v : E4) := by
    simp [f, hv]
  have hfin (r : ℝ) : {v : D4 | ‖f v‖ < r}.Finite := by
    have hboard : {v : D4 | ‖(v : E4)‖ < r}.Finite :=
      checkerboard.finite r
    refine hboard.subset ?_
    intro v hv
    change ‖f v‖ < r at hv
    change ‖(v : E4)‖ < r
    by_cases hvo : v = o
    · rw [hvo]
      change ‖(0 : E4)‖ < r
      rw [norm_zero]
      exact lt_of_le_of_lt (norm_nonneg (f v)) hv
    · rw [hfix v hvo] at hv
      exact hv
  let Y : Config := ⟨D4, f, hfin⟩
  refine ⟨Y, ?_, ?_⟩
  · refine ⟨Equiv.refl D4, ?_⟩
    change ∀ v : D4, dist (v : E4) (f v) ≤ ε
    intro v
    by_cases hv : v = o
    · subst v
      rw [ho]
      change dist (0 : E4) x ≤ ε
      rw [dist_zero_left]
      exact hx
    · rw [hfix v hv, dist_self]
      exact (norm_nonneg x).trans hx
  · rintro ⟨u, hu⟩
    have hpair : ∃ a b : D4, a ≠ o ∧ b ≠ o ∧
        f a + f b = f o + f o :=
      layer_opposite_sites Y u hu o
    obtain ⟨a, b, ha, hb, hab⟩ := hpair
    rw [hfix a ha, hfix b hb, ho] at hab
    apply hxx
    rw [← hab]
    exact d4_add_mem a.property b.property

/-- Section 1. Arbitrarily small displacements can destroy every layer
structure while preserving half-density. -/
theorem arbitrarily_small_displacements_destroy_layers :
    ∀ ε : ℝ, 0 < ε → ∃ X Y : Config,
      X ∈ layerClass 1 ∧ X.Displaced Y ε ∧ Y.HalfDensity ∧
        ¬ ∃ u : ℝ, Layers Y u := by
  intro ε hε
  have hmin : 0 < min ε (1 / 4 : ℝ) := lt_min hε (by norm_num)
  obtain ⟨δ, hδ, hδmin⟩ := exists_between hmin
  have hδε : δ < ε := lt_of_lt_of_le hδmin (min_le_left ε (1 / 4))
  have hδ4 : δ < 1 / 4 := lt_of_lt_of_le hδmin (min_le_right ε (1 / 4))
  let x : E4 := WithLp.toLp 2 ![δ, 0, 0, 0]
  have hnorm : ‖x‖ = δ := by
    have hsq : ‖x‖ ^ 2 = δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [x, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_sq (norm_nonneg x), hsq, Real.sqrt_sq hδ.le]
  have hxx : x + x ∉ D4 := by
    rintro ⟨z, hz, _⟩
    have he : δ + δ = (z 0 : ℝ) := hz 0
    have hpos : (0 : ℝ) < (z 0 : ℝ) := by
      linarith only [he, hδ]
    have hlt : (z 0 : ℝ) < 1 := by
      linarith only [he, hδ4]
    have hzpos : (0 : ℤ) < z 0 := by exact_mod_cast hpos
    have hzlt : z 0 < (1 : ℤ) := by exact_mod_cast hlt
    omega
  have hx : ‖x‖ ≤ ε := hnorm.le.trans hδε.le
  obtain ⟨Y, hd, hnl⟩ := move_checkerboard_origin ε x hx hxx
  exact ⟨checkerboard, Y, layer_witness.1, hd,
    Config.Displaced.halfDensity hd checkerboard_density, hnl⟩

end FourierGaps
