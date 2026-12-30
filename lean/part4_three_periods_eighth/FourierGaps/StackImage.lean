-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical

namespace DoubleStack

variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}

private theorem pair_shift_height {v : E4} (hb : NormalFrame v b)
    (m : Fin 3 → ℤ) : ⟪v, shift b m⟫_ℝ = 0 := by
  simp [shift, inner_sum, real_inner_smul_right, hb.2.2]

private theorem pair_height_injective (P : DoubleStack D b)
    (hu : 0 < u) (hp : 0 < P.τ) : Function.Injective D.height := by
  have hshift (i : Bool) :
      0 ≤ (if i then P.τ else 0) ∧ (if i then P.τ else 0) ≤ P.τ := by
    cases i
    · exact ⟨le_rfl, hp.le⟩
    · exact ⟨hp.le, le_rfl⟩
  have hlt (m n : ℤ) (i j : Bool) (hmn : m < n) :
      D.height (P.e (m,i)) < D.height (P.e (n,j)) := by
    have hstep : (m : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (show m + 1 ≤ n by omega)
    have hdiv := div_le_div_of_nonneg_right hstep (half_pos hu).le
    rw [add_div] at hdiv
    rw [P.heights m i, P.heights n j]
    linarith only [hdiv, P.upper, (hshift i).2, (hshift j).1]
  intro k l h
  obtain ⟨⟨m,i⟩,rfl⟩ := P.e.surjective k
  obtain ⟨⟨n,j⟩,rfl⟩ := P.e.surjective l
  have hmn : m = n := by
    rcases lt_trichotomy m n with hmn | heq | hnm
    · exact False.elim ((hlt m n i j hmn).ne h)
    · exact heq
    · exact False.elim ((hlt n m j i hnm).ne h.symm)
  subst n
  rw [P.heights m i, P.heights m j] at h
  have hij := add_left_cancel h
  cases i <;> cases j
  · rfl
  · exact False.elim (hp.ne hij)
  · exact False.elim (hp.ne' hij)
  · rfl

theorem pair_injective (P : DoubleStack D b)
    (hu : 0 < u) (hp : 0 < P.τ) : Function.Injective X.pos := by
  intro s t h
  obtain ⟨⟨k,m⟩,rfl⟩ := D.e.surjective s
  obtain ⟨⟨l,n⟩,rfl⟩ := D.e.surjective t
  rw [D.pos, D.pos, P.fixed k, P.fixed l] at h
  have hkl : k = l := by
    apply pair_height_injective P hu hp
    have he := congrArg (fun z : E4 => ⟪D.v,z⟫_ℝ) h
    simpa only [Stack.height, inner_add_right, pair_shift_height P.normal,
      add_zero] using he
  subst l
  have hmn : m = n :=
    PeriodOrbits.shift_injective b P.normal.2.1 (add_left_cancel h)
  rw [hmn]

theorem range_pair (P : DoubleStack D b) :
    ∀ x, x ∈ Set.range X.pos ↔
      ∃ (n : ℤ) (i : Bool), x - P.point n i ∈ Set.range (shift b) := by
  intro x
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨⟨k,m⟩,rfl⟩ := D.e.surjective s
    obtain ⟨⟨n,i⟩,rfl⟩ := P.e.surjective k
    refine ⟨n,i,m,?_⟩
    rw [D.pos, P.fixed, point, add_sub_cancel_left]
  · rintro ⟨n,i,m,hm⟩
    refine ⟨D.e (P.e (n,i),m),?_⟩
    rw [D.pos, P.fixed, hm, point, add_comm, sub_add_cancel]

private theorem pair_integral {a : Basis4} {x y : E4}
    (hx : x ∈ dual4 a) (hy : y ∈ orbit4 a) :
    ∃ k : ℤ, ⟪x,y⟫_ℝ = (k : ℝ) := by
  change ∀ i : Fin 4, ∃ k : ℤ, ⟪x,a i⟫_ℝ = (k : ℝ) at hx
  choose m hm using hx
  obtain ⟨n,rfl⟩ := hy
  refine ⟨∑ i : Fin 4, n i * m i,?_⟩
  simp only [latticeShift, inner_sum, real_inner_smul_right, hm,
    Int.cast_sum, Int.cast_mul]

private theorem pair_dual_iff {a : Basis4} (x : E4) {p q : E4}
    (h : p - q ∈ dual4 a) :
    x - p ∈ dual4 a ↔ x - q ∈ dual4 a := by
  constructor
  · intro hx j
    obtain ⟨k,hk⟩ := hx j
    obtain ⟨m,hm⟩ := h j
    refine ⟨k + m,?_⟩
    rw [Int.cast_add, ← hk, ← hm, ← inner_add_left,
      ← add_sub_assoc, sub_add_cancel]
  · intro hx j
    obtain ⟨k,hk⟩ := hx j
    obtain ⟨m,hm⟩ := h j
    refine ⟨k - m,?_⟩
    rw [Int.cast_sub, ← hk, ← hm, ← inner_sub_left,
      sub_sub_sub_cancel_right]

theorem orbit_pair (P : DoubleStack D b) (hu : 0 < u) {a : Basis4}
    (hV : (u/2) • D.v ∈ orbit4 a)
    (hstep : ∀ n i, P.point n i - P.point 0 i ∈ dual4 a)
    (hor : ∀ x, ⟪D.v,x⟫_ℝ = 0 → (x ∈ dual4 a ↔ x ∈ Set.range (shift b))) :
    ∀ x, x ∈ Set.range X.pos ↔
      x - P.point 0 false ∈ dual4 a ∨ x - P.point 0 true ∈ dual4 a := by
  intro x
  rw [P.range_pair x]
  have hback (i : Bool) (hx : x - P.point 0 i ∈ dual4 a) :
      ∃ (n : ℤ) (j : Bool), x - P.point n j ∈ Set.range (shift b) := by
    obtain ⟨n,hn⟩ := pair_integral hx hV
    rw [real_inner_smul_right, real_inner_comm, mul_comm] at hn
    have hh : ⟪D.v,x - P.point 0 i⟫_ℝ = (n : ℝ) / (u/2) :=
      (eq_div_iff (half_pos hu).ne').mpr hn
    have hz : ⟪D.v,x - P.point n i⟫_ℝ = 0 := by
      rw [inner_sub_right, P.point_height, Int.cast_zero, zero_div] at hh
      rw [inner_sub_right, P.point_height]
      linarith only [hh]
    exact ⟨n,i,(hor _ hz).mp ((pair_dual_iff x (hstep n i)).mpr hx)⟩
  constructor
  · rintro ⟨n,i,hi⟩
    have hz : ⟪D.v,x - P.point n i⟫_ℝ = 0 := by
      obtain ⟨m,hm⟩ := hi
      rw [← hm]
      exact pair_shift_height P.normal m
    have hx := (pair_dual_iff x (hstep n i)).mp ((hor _ hz).mpr hi)
    cases i
    · exact Or.inl hx
    · exact Or.inr hx
  · exact fun h => h.elim (hback false) (hback true)

end DoubleStack
end FourierGaps
