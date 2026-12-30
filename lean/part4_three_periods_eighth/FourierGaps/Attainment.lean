-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import FourierGaps.Examples
public import FourierGaps.Mordell
public import FourierGaps.RigidDual

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory Real
open scoped InnerProductSpace Matrix

/-! Explicit equality witnesses for the Hermite bounds of Section 6.3. -/

/-- Every nonzero checkerboard vector has squared length at least two. -/
theorem d4_minLength_sqrt_two : MinLength D4 (√2) := by
  refine ⟨by positivity, ?_⟩
  intro x hx hx0
  obtain ⟨m, hm⟩ := d4_norm_sq_even x hx
  have hp : (0 : ℝ) < (m : ℝ) := by
    linarith only [hm, pow_pos (norm_pos_iff.mpr hx0) 2]
  have hm1 : 1 ≤ m :=
    Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hp.ne')
  have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  calc
    √2 ≤ √(‖x‖ ^ 2) :=
      Real.sqrt_le_sqrt (by linarith only [hm, hm1'])
    _ = ‖x‖ := Real.sqrt_sq (norm_nonneg x)

/-- The first three checkerboard generators give a sublattice of `D4`. -/
theorem exampleFrame_one_subset_d4 :
    Set.range (shift (exampleFrame 1)) ⊆ D4 := by
  rw [← d4_orbit]
  rintro _ ⟨m, rfl⟩
  refine ⟨![m 0, m 1, m 2, 0], ?_⟩
  simp [latticeShift, shift, exampleFrame, Fin.sum_univ_four, Fin.sum_univ_three]

theorem exampleFrame_one_norm (i : Fin 3) :
    ‖exampleFrame 1 i‖ = √2 := by
  have h : ‖exampleFrame 1 i‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases i <;>
      norm_num [exampleFrame, d4BasisVec, Fin.sum_univ_four, Real.norm_eq_abs]
  exact (Real.sqrt_sq (norm_nonneg (exampleFrame 1 i))).symm.trans
    (congrArg Real.sqrt h)

theorem exampleFrame_one_minLength :
    MinLength (Set.range (shift (exampleFrame 1))) (√2) := by
  refine ⟨d4_minLength_sqrt_two.1, ?_⟩
  intro x hx hx0
  exact d4_minLength_sqrt_two.2 x (exampleFrame_one_subset_d4 hx) hx0

/-- The three-dimensional Hermite bound is attained by `exampleFrame 1`.
Its first generator realizes the minimum. -/
theorem hermite_three_attained :
    LinearIndependent ℝ (exampleFrame 1) ∧
    MinLength (Set.range (shift (exampleFrame 1))) (√2) ∧
    (∃ x ∈ Set.range (shift (exampleFrame 1)), x ≠ 0 ∧ ‖x‖ = √2) ∧
    (√2) ^ 6 = 2 * covol (exampleFrame 1) ^ 2 := by
  have hi : LinearIndependent ℝ (exampleFrame 1) :=
    exampleFrame_independent (k := 1) Nat.one_pos
  refine ⟨hi, exampleFrame_one_minLength,
    ⟨exampleFrame 1 0, LayerFrame.mem (exampleFrame 1) 0,
      hi.ne_zero 0, exampleFrame_one_norm 0⟩, ?_⟩
  calc
    (√2) ^ 6 = ((√2) ^ 2) ^ 3 := by ring
    _ = 2 * covol (exampleFrame 1) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), exampleFrame_covol]
      norm_num

/-- The same frame minimizes total squared length among all bases of its
lattice and realizes equality in the sharp Gram determinant estimate. -/
theorem sharp_gram_attained :
    LayerFrame.Minimal (exampleFrame 1) ∧
    ‖exampleFrame 1 0‖ ^ 2 * ‖exampleFrame 1 1‖ ^ 2 *
      ‖exampleFrame 1 2‖ ^ 2 / 2 = covol (exampleFrame 1) ^ 2 := by
  constructor
  · intro d hd
    have hi : LinearIndependent ℝ d := by
      apply LayerFrame.independent
      rw [hd.1, exampleFrame_covol]
      norm_num
    unfold LayerFrame.cost
    refine Finset.sum_le_sum ?_
    intro i _
    have hmem : d i ∈ Set.range (shift (exampleFrame 1)) := by
      rw [← hd.2]
      exact LayerFrame.mem d i
    rw [exampleFrame_one_norm i]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg 2)
      (exampleFrame_one_minLength.2 (d i) hmem (hi.ne_zero i)) 2
  · rw [exampleFrame_one_norm 0, exampleFrame_one_norm 1,
      exampleFrame_one_norm 2,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), exampleFrame_covol]
    norm_num

/-- The determinant covolume of the checkerboard basis is two. -/
theorem vol4_d4BasisVec : vol4 d4BasisVec = 2 := by
  unfold vol4
  rw [← volume_real_latticeFundDomain d4BasisVec]
  change (volume d4FundDomain).toReal = 2
  rw [volume_d4FundDomain]
  norm_num

theorem d4BasisVec_zero_norm : ‖d4BasisVec 0‖ = √2 := by
  have h : ‖d4BasisVec 0‖ ^ 2 = 2 := e01_mem_D4Roots.2
  exact (Real.sqrt_sq (norm_nonneg (d4BasisVec 0))).symm.trans
    (congrArg Real.sqrt h)

/-- The checkerboard basis attains the four-dimensional Hermite bound. -/
theorem hermite_four_attained :
    LinearIndependent ℝ d4BasisVec ∧
    MinLength (orbit4 d4BasisVec) (√2) ∧
    (∃ x ∈ orbit4 d4BasisVec, x ≠ 0 ∧ ‖x‖ = √2) ∧
    (√2) ^ 8 = 4 * vol4 d4BasisVec ^ 2 := by
  refine ⟨linearIndependent_d4BasisVec, ?_,
    ⟨d4BasisVec 0, orbit4_mem d4BasisVec 0,
      linearIndependent_d4BasisVec.ne_zero 0, d4BasisVec_zero_norm⟩, ?_⟩
  · rw [d4_orbit]
    exact d4_minLength_sqrt_two
  · calc
      (√2) ^ 8 = ((√2) ^ 2) ^ 4 := by ring
      _ = 4 * vol4 d4BasisVec ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), vol4_d4BasisVec]
        norm_num

/-- The extremal shortest length at covolume one in dimension four. -/
def hermiteLength4 : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)

theorem hermiteLength4_pos : 0 < hermiteLength4 := by
  unfold hermiteLength4
  positivity

theorem hermiteLength4_sq : hermiteLength4 ^ 2 = √2 := by
  unfold hermiteLength4
  rw [← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow]
  norm_num

theorem hermiteLength4_fourth : hermiteLength4 ^ 4 = 2 := by
  calc
    hermiteLength4 ^ 4 = (hermiteLength4 ^ 2) ^ 2 := by ring
    _ = 2 := by
      rw [hermiteLength4_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem hermiteLength4_eighth : hermiteLength4 ^ 8 = 4 := by
  calc
    hermiteLength4 ^ 8 = (hermiteLength4 ^ 4) ^ 2 := by ring
    _ = 4 := by
      rw [hermiteLength4_fourth]
      norm_num

private theorem hermiteLength4_scale :
    hermiteLength4⁻¹ * √2 = hermiteLength4 := by
  rw [← hermiteLength4_sq, pow_two, ← mul_assoc,
    inv_mul_cancel₀ hermiteLength4_pos.ne', one_mul]

/-- Scale each checkerboard generator by the reciprocal fourth root of two. -/
def scaledD4Basis : Basis4 :=
  fun i => hermiteLength4⁻¹ • d4BasisVec i

theorem scaledD4Basis_independent :
    LinearIndependent ℝ scaledD4Basis := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have hs : (∑ j : Fin 4, (a j * hermiteLength4⁻¹) • d4BasisVec j) = 0 := by
    simpa only [scaledD4Basis, mul_smul] using ha
  have hi : a i * hermiteLength4⁻¹ = 0 :=
    Fintype.linearIndependent_iff.mp linearIndependent_d4BasisVec
      (fun j : Fin 4 => a j * hermiteLength4⁻¹) hs i
  exact (mul_eq_zero.mp hi).resolve_right
    (inv_ne_zero hermiteLength4_pos.ne')

/-- The integer orbit of the scaled basis is precisely the scaled checkerboard. -/
theorem scaledD4Basis_orbit :
    orbit4 scaledD4Basis = (fun x : E4 => hermiteLength4⁻¹ • x) '' D4 := by
  have hs (n : Fin 4 → ℤ) :
      latticeShift scaledD4Basis n =
        hermiteLength4⁻¹ • latticeShift d4BasisVec n := by
    unfold latticeShift scaledD4Basis
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact smul_comm (n i : ℝ) hermiteLength4⁻¹ (d4BasisVec i)
  rw [← d4_orbit]
  apply Set.Subset.antisymm
  · rintro _ ⟨n, rfl⟩
    exact ⟨latticeShift d4BasisVec n, ⟨n, rfl⟩, (hs n).symm⟩
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, hs n⟩

theorem scaledD4Basis_vol4 : vol4 scaledD4Basis = 1 := by
  have hmatrix : latticeMatrix scaledD4Basis =
      hermiteLength4⁻¹ • latticeMatrix d4BasisVec := by
    ext i j
    rfl
  unfold vol4
  rw [hmatrix, Matrix.det_smul, Fintype.card_fin]
  change |(hermiteLength4⁻¹) ^ 4 * (latticeMatrix d4BasisVec).det| = 1
  rw [inv_pow, hermiteLength4_fourth, abs_mul]
  change |(2 : ℝ)⁻¹| * vol4 d4BasisVec = 1
  rw [vol4_d4BasisVec]
  norm_num

theorem scaledD4Basis_minLength :
    MinLength (orbit4 scaledD4Basis) hermiteLength4 := by
  rw [scaledD4Basis_orbit]
  refine ⟨hermiteLength4_pos, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hne
  have hx0 : x ≠ 0 := by
    intro he
    apply hne
    simp only [he, smul_zero]
  have hs : 0 < hermiteLength4⁻¹ := inv_pos.mpr hermiteLength4_pos
  rw [norm_smul, Real.norm_of_nonneg hs.le]
  calc
    hermiteLength4 = hermiteLength4⁻¹ * √2 := hermiteLength4_scale.symm
    _ ≤ hermiteLength4⁻¹ * ‖x‖ :=
      mul_le_mul_of_nonneg_left (d4_minLength_sqrt_two.2 x hx hx0) hs.le

theorem scaledD4Basis_zero_norm :
    ‖scaledD4Basis 0‖ = hermiteLength4 := by
  change ‖hermiteLength4⁻¹ • d4BasisVec 0‖ = hermiteLength4
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hermiteLength4_pos).le,
    d4BasisVec_zero_norm, hermiteLength4_scale]

/-- The scaled checkerboard has covolume one and shortest length `2^(1/4)`.
Its first generator realizes that length and the Hermite inequality is exact. -/
theorem scaled_d4_attainment :
    LinearIndependent ℝ scaledD4Basis ∧
    vol4 scaledD4Basis = 1 ∧
    MinLength (orbit4 scaledD4Basis) hermiteLength4 ∧
    (∃ x ∈ orbit4 scaledD4Basis, x ≠ 0 ∧ ‖x‖ = hermiteLength4) ∧
    hermiteLength4 ^ 8 = 4 * vol4 scaledD4Basis ^ 2 := by
  refine ⟨scaledD4Basis_independent, scaledD4Basis_vol4,
    scaledD4Basis_minLength,
    ⟨scaledD4Basis 0, orbit4_mem scaledD4Basis 0,
      scaledD4Basis_independent.ne_zero 0, scaledD4Basis_zero_norm⟩, ?_⟩
  rw [hermiteLength4_eighth, scaledD4Basis_vol4]
  norm_num

/-- Section 6.3. The maximum shortest length among covolume-one
four-dimensional lattices exists and equals the fourth root of two. -/
theorem hermite_four_covol_one_max :
    IsGreatest
      {r : ℝ | ∃ b : Basis4, LinearIndependent ℝ b ∧ vol4 b = 1 ∧
        MinLength (orbit4 b) r ∧
        ∃ x ∈ orbit4 b, x ≠ 0 ∧ ‖x‖ = r}
      ((2 : ℝ) ^ (1 / 4 : ℝ)) := by
  obtain ⟨hi, hv, hm, hx, he⟩ := scaled_d4_attainment
  refine ⟨⟨scaledD4Basis, hi, hv, hm, hx⟩, ?_⟩
  rintro r ⟨b, hb, hvb, hr, _⟩
  have h := hermite_four (b := b) (r := r) hb hr
  rw [hvb] at h
  rw [hv] at he
  change r ≤ hermiteLength4
  apply le_of_not_gt
  intro hlt
  have hp : hermiteLength4 ^ 8 < r ^ 8 :=
    pow_lt_pow_left₀ hlt hermiteLength4_pos.le (by norm_num)
  exact hp.not_ge (h.trans_eq he.symm)

end FourierGaps
end
end
