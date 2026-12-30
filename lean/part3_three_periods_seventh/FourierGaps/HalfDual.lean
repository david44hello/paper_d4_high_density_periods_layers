-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Sign
public import FourierGaps.HermiteEquality
public import FourierGaps.DualFrame4
public import FourierGaps.BasisMinimum

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical

theorem half_dual {x : E4} :
    x ∈ halfGrid ↔ ∀ y ∈ D4, ∃ k : ℤ, ⟪x,y⟫_ℝ = k := by
  have pairing (y : E4) :
      ⟪x,y⟫_ℝ = ∑ i : Fin 4, x i * y i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [halfGrid, Set.mem_ofPred_eq]
  constructor
  · rintro hx y ⟨z, hz, ⟨k, hk⟩⟩
    rcases hx with hx | hx
    · choose m hm using hx
      refine ⟨∑ i : Fin 4, m i * z i, ?_⟩
      simp only [pairing y, hm, hz, Int.cast_sum, Int.cast_mul]
    · choose m hm using hx
      have hhalf :
          (∑ i : Fin 4, (1 / 2 : ℝ) * (z i : ℝ)) = (k : ℝ) := by
        rw [← Finset.mul_sum, ← Int.cast_sum, hk, Int.cast_add]
        ring
      refine ⟨(∑ i : Fin 4, m i * z i) + k, ?_⟩
      simp only [pairing y, hm, hz, add_mul, Finset.sum_add_distrib,
        hhalf, Int.cast_add, Int.cast_sum, Int.cast_mul]
  · intro hx
    have test (z : Fin 4 → ℤ) (hz : Even (∑ j : Fin 4, z j)) :
        ∃ k : ℤ, (∑ j : Fin 4, x j * (z j : ℝ)) = (k : ℝ) := by
      obtain ⟨k, hk⟩ := hx (intVec z) ⟨z, fun _ => rfl, hz⟩
      rw [pairing (intVec z)] at hk
      exact ⟨k, hk⟩
    let e (i j : Fin 4) : ℤ := if j = i then 1 else 0
    have esum (i : Fin 4) : (∑ j : Fin 4, e i j) = 1 := by
      simp [e]
    have edot (i : Fin 4) :
        (∑ j : Fin 4, x j * (e i j : ℝ)) = x i := by
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hji
        simp [e, hji]
      · simp
    obtain ⟨k, hk⟩ := test (fun j => e 0 j + e 0 j)
      ⟨1, by simp only [Finset.sum_add_distrib, esum]⟩
    simp only [Int.cast_add, mul_add, Finset.sum_add_distrib, edot] at hk
    have hdiff (i : Fin 4) : ∃ n : ℤ, x i - x 0 = (n : ℝ) := by
      obtain ⟨n, hn⟩ := test (fun j => e i j - e 0 j)
        ⟨0, by simp only [Finset.sum_sub_distrib, esum, sub_self, add_zero]⟩
      refine ⟨n, ?_⟩
      simpa only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib, edot] using hn
    choose n hn using hdiff
    rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · left
      intro i
      refine ⟨n i + q, ?_⟩
      rw [Int.cast_add]
      push_cast at hk
      linarith only [hk, hn i]
    · right
      intro i
      refine ⟨n i + q, ?_⟩
      rw [Int.cast_add]
      push_cast at hk
      linarith only [hk, hn i]

theorem half_extremal {b : Basis4} (hi : LinearIndependent ℝ b)
    (hm : MinLength (orbit4 b) 1) (hv : vol4 b = 1/2) :
    ∃ U : E4 ≃ₗᵢ[ℝ] E4, orbit4 b = U '' halfGrid := by
  obtain ⟨_, U, hU⟩ := hermite_equality hi hm hv.le
  obtain ⟨_, _, horbit, hdual⟩ := dual_basis4 b hi
  have mem_dual (a : Basis4) (v : E4) :
      v ∈ dual4 a ↔ ∀ w ∈ orbit4 a, ∃ k : ℤ, ⟪v,w⟫_ℝ = k := by
    constructor
    · intro hv'
      change ∀ i : Fin 4, ∃ k : ℤ, ⟪v,a i⟫_ℝ = (k : ℝ) at hv'
      choose m hm' using hv'
      rintro _ ⟨n, rfl⟩
      refine ⟨∑ i : Fin 4, n i * m i, ?_⟩
      simp only [latticeShift, inner_sum, real_inner_smul_right, hm',
        Int.cast_sum, Int.cast_mul]
    · intro h i
      exact h (a i) (orbit4_mem a i)
  refine ⟨U, ?_⟩
  apply Set.ext
  intro x
  rw [← hdual, mem_dual (dualBasis4 b hi) x, horbit, hU]
  constructor
  · intro hx
    refine ⟨U.symm x, (half_dual (x := U.symm x)).mpr ?_, U.apply_symm_apply x⟩
    intro y hy
    obtain ⟨k, hk⟩ := hx (U y) ⟨y, hy, rfl⟩
    refine ⟨k, ?_⟩
    rw [← U.inner_map_map (U.symm x) y, U.apply_symm_apply, hk]
  · rintro ⟨v, hv', rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨k, hk⟩ := (half_dual (x := v)).mp hv' y hy
    exact ⟨k, (U.inner_map_map v y).trans hk⟩

end FourierGaps
