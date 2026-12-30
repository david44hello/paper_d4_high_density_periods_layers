-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FullBasis
public import FourierGaps.SharpSigns

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Matrix

private theorem acute_cycle (x y z : E4) :
    LayerFrame.Same ![x, y, z] ![y, z, x] := by
  constructor
  · unfold covol
    apply congrArg Real.sqrt
    simp [Matrix.det_fin_three]; ring
  · apply Set.Subset.antisymm
    · rintro _ ⟨n, rfl⟩
      refine ⟨![n 2, n 0, n 1], ?_⟩
      simp [shift, Fin.sum_univ_three]; abel
    · rintro _ ⟨n, rfl⟩
      refine ⟨![n 1, n 2, n 0], ?_⟩
      simp [shift, Fin.sum_univ_three]; abel

private theorem acute_neg_last (x y z : E4) :
    LayerFrame.Same ![x, y, z] ![x, y, -z] := by
  constructor
  · unfold covol
    apply congrArg Real.sqrt
    simp [Matrix.det_fin_three, inner_neg_left, inner_neg_right]
  · apply Set.Subset.antisymm
    · rintro _ ⟨n, rfl⟩
      refine ⟨![n 0, n 1, -n 2], ?_⟩
      simp [shift, Fin.sum_univ_three]
    · rintro _ ⟨n, rfl⟩
      refine ⟨![n 0, n 1, -n 2], ?_⟩
      simp [shift, Fin.sum_univ_three]

private theorem acute_sub_last (x y z : E4) :
    LayerFrame.Same ![x, y, z] ![x, y, x - z] := by
  have h := LayerFrame.shear_same ![x, y, -z]
    (i := 2) (j := 0) (by decide) 1
  have he : LayerFrame.shear ![x, y, -z] 2 0 1 = ![x, y, x - z] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · change -z + ((1 : ℤ) : ℝ) • x = x - z
      rw [Int.cast_one, one_smul, add_comm, sub_eq_add_neg]
  rw [he] at h
  exact (acute_neg_last x y z).trans h

private theorem acute_sign_last (x y z p : E4)
    (hz : ‖z‖ = 1) (hpz : |⟪p, z⟫_ℝ| = 1/2) :
    ∃ w : E4, LayerFrame.Same ![x, y, z] ![x, y, w] ∧
      ‖w‖ = 1 ∧ ⟪p, w⟫_ℝ = 1/2 := by
  rcases le_total 0 ⟪p, z⟫_ℝ with h | h
  · rw [abs_of_nonneg h] at hpz
    exact ⟨z, ⟨rfl, rfl⟩, hz, hpz⟩
  · rw [abs_of_nonpos h] at hpz
    refine ⟨-z, acute_neg_last x y z, ?_, ?_⟩
    · rw [norm_neg, hz]
    · rw [inner_neg_right, hpz]

-- At least two of the three off-diagonal entries have absolute value one half.
private theorem acute_pairs (x y z : ℝ)
    (hx : x = 0 ∨ |x| = 1/2)
    (hy : y = 0 ∨ |y| = 1/2)
    (hz : z = 0 ∨ |z| = 1/2)
    (hd : 1 + 2 * x * y * z - z ^ 2 - y ^ 2 - x ^ 2 = 1/2) :
    (|x| = 1/2 ∧ |z| = 1/2) ∨
    (|z| = 1/2 ∧ |y| = 1/2) ∨
    (|y| = 1/2 ∧ |x| = 1/2) := by
  have pair (a b : ℝ) (ha : a = 0 ∨ |a| = 1/2)
      (hb : b = 0 ∨ |b| = 1/2) (hs : a ^ 2 + b ^ 2 = 1/2) :
      |a| = 1/2 ∧ |b| = 1/2 := by
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · norm_num at hs
    · rw [← sq_abs b, hb] at hs
      norm_num at hs
    · rw [← sq_abs a, ha] at hs
      norm_num at hs
    · exact ⟨ha, hb⟩
  rcases hx with rfl | hx
  · exact Or.inr (Or.inl (pair z y hz hy (by linarith only [hd])))
  rcases hz with rfl | hz
  · exact Or.inr (Or.inr (pair y x hy (Or.inr hx) (by linarith only [hd])))
  exact Or.inl ⟨hx, hz⟩

private theorem acute_triangular (x y z : E4)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : ⟪x, y⟫_ℝ = 1/2) (hxz : ⟪x, z⟫_ℝ = 1/2)
    (hyz : ⟪y, z⟫_ℝ = 1/2) :
    Triangular ![x, y, z] := by
  constructor
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  · have hyx : ⟪y, x⟫_ℝ = 1/2 := by rw [real_inner_comm, hxy]
    have hzx : ⟪z, x⟫_ℝ = 1/2 := by rw [real_inner_comm, hxz]
    have hzy : ⟪z, y⟫_ℝ = 1/2 := by rw [real_inner_comm, hyz]
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [hxy, hxz, hyz, hyx, hzx, hzy] at hij ⊢

private theorem acute_finish {b : Frame} (x y z : E4)
    (hs : LayerFrame.Same b ![x, y, z])
    (hi : LinearIndependent ℝ b) (h3 : covol b ^ 2 = 1/2)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : |⟪x, y⟫_ℝ| = 1/2) (hyz : |⟪y, z⟫_ℝ| = 1/2) :
    ∃ c : Frame, LayerFrame.Same b c ∧ Triangular c := by
  -- Orient the last vector, then rotate the pivot into the first position.
  obtain ⟨u, hu, hu1, hyu⟩ := acute_sign_last x y z y hz hyz
  have hyx : |⟪y, x⟫_ℝ| = 1/2 := by rw [real_inner_comm, hxy]
  obtain ⟨v, hv, hv1, hyv⟩ := acute_sign_last y u x y hx hyx
  have he : LayerFrame.Same b ![y, u, v] :=
    ((hs.trans hu).trans (acute_cycle x y u)).trans hv
  have hp : 0 < covol ![y, u, v] := by
    rw [he.1]
    exact LayerFrame.covol_pos hi
  -- The determinant forces the remaining inner product to be zero or one half.
  have hd := LayerFrame.gram_formula (LayerFrame.independent hp)
  rw [he.1, h3] at hd
  simp [hy, hu1, hv1, hyu, hyv] at hd
  have hf : ⟪u, v⟫_ℝ * (⟪u, v⟫_ℝ - 1/2) = 0 := by
    linear_combination hd
  rcases mul_eq_zero.mp hf with huv | huv
  · refine ⟨![y, u, y - v], he.trans (acute_sub_last y u v),
      acute_triangular y u (y - v) hy hu1 ?_ hyu ?_ ?_⟩
    · have hn : ‖y - v‖ ^ 2 = 1 := by
        rw [norm_sub_sq_real, hy, hv1, hyv]
        norm_num
      rw [← Real.sqrt_sq (norm_nonneg (y - v)), hn, Real.sqrt_one]
    · rw [inner_sub_right, real_inner_self_eq_norm_sq, hy, hyv]
      norm_num
    · rw [inner_sub_right, huv, sub_zero, real_inner_comm]
      exact hyu
  · exact ⟨![y, u, v], he,
      acute_triangular y u v hy hu1 hv1 hyu hyv (sub_eq_zero.mp huv)⟩

theorem acute_frame {b : Frame} (hi : LinearIndependent ℝ b)
    (h1 : ∀ i, ‖b i‖ = 1)
    (h2 : ∀ i j, i ≠ j → ⟪b i,b j⟫_ℝ = 0 ∨ |⟪b i,b j⟫_ℝ| = 1/2)
    (h3 : covol b ^ 2 = 1/2) :
    ∃ c : Frame, LayerFrame.Same b c ∧ Triangular c := by
  have hd := LayerFrame.gram_formula hi
  rw [h3, h1 0, h1 1, h1 2] at hd
  have hp := acute_pairs ⟪b 0, b 1⟫_ℝ ⟪b 0, b 2⟫_ℝ ⟪b 1, b 2⟫_ℝ
    (h2 0 1 (by decide)) (h2 0 2 (by decide)) (h2 1 2 (by decide))
    (by linarith only [hd])
  have h012 : LayerFrame.Same b ![b 0, b 1, b 2] := by
    have he : ![b 0, b 1, b 2] = b := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact ⟨rfl, rfl⟩
  have h120 := h012.trans (acute_cycle (b 0) (b 1) (b 2))
  have h201 := h120.trans (acute_cycle (b 1) (b 2) (b 0))
  rcases hp with ⟨h01, h12⟩ | ⟨h12, h02⟩ | ⟨h02, h01⟩
  · exact acute_finish (b 0) (b 1) (b 2) h012 hi h3
      (h1 0) (h1 1) (h1 2) h01 h12
  · rw [real_inner_comm] at h02
    exact acute_finish (b 1) (b 2) (b 0) h120 hi h3
      (h1 1) (h1 2) (h1 0) h12 h02
  · rw [real_inner_comm] at h02
    exact acute_finish (b 2) (b 0) (b 1) h201 hi h3
      (h1 2) (h1 0) (h1 1) h02 h01

end FourierGaps
