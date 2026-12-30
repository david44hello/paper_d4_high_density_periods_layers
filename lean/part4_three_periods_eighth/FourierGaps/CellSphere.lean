-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.Patch
public import FourierGaps.CrossRegion

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical InnerProductSpace

private theorem cell_inner_basis (x : E4) (i : Fin 4) :
    ⟪x, gridBasis i⟫_ℝ = x i := by
  rw [real_inner_comm]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp [gridBasis]
  · intro j _ hji
    simp [gridBasis, Matrix.one_apply, hji]
  · simp

private theorem crossRef_centered (i : Fin 4) (b : Bool) :
    crossRef i b - gridBasis 0 =
      (if b then (1 : ℝ) else -1) • gridBasis i := by
  cases b
  · change (minusEnd i).val - gridBasis 0 = (-1 : ℝ) • gridBasis i
    rw [minusEnd_val i, neg_one_smul]
    abel
  · change (plusEnd i).val - gridBasis 0 = (1 : ℝ) • gridBasis i
    rw [plusEnd_val i, one_smul, add_sub_cancel_left]

theorem crossRef_sphere (i : Fin 4) (b : Bool) :
    radiusCell (gridBasis 0) (crossRef i b) = 1 := by
  rw [radiusCell, crossRef_centered i b]
  cases b <;> simp [endpoint_length]

private theorem cell_unit_axis (x : E4) (z : Fin 4 → ℤ)
    (hz : ∀ j : Fin 4, x j = (z j : ℝ)) (hx : ‖x‖ ^ 2 = 1) :
    ∃ (i : Fin 4) (b : Bool), x = crossRef i b - gridBasis 0 := by
  have hsum : ∑ j : Fin 4, z j ^ 2 = 1 := by
    have hreal : ∑ j : Fin 4, (z j : ℝ) ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq] at hx
      simpa only [hz, Real.norm_eq_abs, sq_abs] using hx
    exact_mod_cast hreal
  have hnz : ∃ i : Fin 4, z i ≠ 0 := by
    by_contra! hall
    simp [hall] at hsum
  obtain ⟨i, hi⟩ := hnz
  have hi2 : z i ^ 2 = 1 := by
    have hp : 0 < z i ^ 2 := sq_pos_of_ne_zero hi
    have hle : z i ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (z j))
        (Finset.mem_univ i)
    omega
  have hxi : x i ^ 2 = 1 := by
    rw [hz i]
    exact_mod_cast hi2
  obtain ⟨b, hb⟩ : ∃ b : Bool, x i = if b then (1 : ℝ) else -1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hxi.trans (one_pow 2).symm) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  refine ⟨i, b, ?_⟩
  rw [crossRef_centered i b, ← hb]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real, hx, inner_smul_right, cell_inner_basis x i,
    norm_smul, endpoint_length i, mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith only [hxi]

theorem sphere_dichotomy (v : L) :
    (∃ (i : Fin 4) (b : Bool), v.val = crossRef i b) ∨
      3 ≤ radiusCell (gridBasis 0) v.val := by
  rcases le_or_gt 3 (radiusCell (gridBasis 0) v.val) with hge | hlt
  · exact Or.inr hge
  left
  obtain ⟨z, hz, _⟩ := (show v.val ∈ D4 from v.property)
  have hunit : radiusCell (gridBasis 0) v.val = 1 := by
    obtain ⟨m, hm⟩ := d4_norm_sq_even v.val v.property
    let k : ℤ := (m : ℤ) - z 0
    have hr : radiusCell (gridBasis 0) v.val = ((2 * k + 1 : ℤ) : ℝ) := by
      rw [radiusCell, norm_sub_sq_real, hm, cell_inner_basis v.val 0,
        hz 0, endpoint_length 0]
      unfold k
      push_cast
      ring
    have hnn : 0 ≤ radiusCell (gridBasis 0) v.val :=
      sq_nonneg (‖v.val - gridBasis 0‖)
    rw [hr] at hnn hlt ⊢
    have hlo : 0 ≤ 2 * k + 1 := by exact_mod_cast hnn
    have hhi : 2 * k + 1 < 3 := by exact_mod_cast hlt
    have hone : 2 * k + 1 = 1 := by omega
    rw [hone, Int.cast_one]
  let w : Fin 4 → ℤ := fun j => z j - (if j = 0 then 1 else 0)
  have hw (j : Fin 4) : (v.val - gridBasis 0) j = (w j : ℝ) := by
    rw [PiLp.sub_apply, hz j]
    by_cases hj : j = 0 <;> simp [w, gridBasis, Matrix.one_apply, hj]
  obtain ⟨i, b, hi⟩ := cell_unit_axis (v.val - gridBasis 0) w hw hunit
  exact ⟨i, b, sub_left_inj.mp hi⟩

private theorem cell_radius_shift (u : L) (g : latticeAut) (w : L) :
    radiusCell (u.val + realizeAut g (gridBasis 0)) (u + g.val w).val =
      radiusCell (gridBasis 0) w.val := by
  change ‖(u.val + (g.val w).val) - (u.val + realizeAut g (gridBasis 0))‖ ^ 2 =
    ‖w.val - gridBasis 0‖ ^ 2
  rw [add_sub_add_left_eq_sub, ← realizeAut_apply g w,
    ← map_sub (realizeAut g) w.val (gridBasis 0), (realizeAut g).norm_map]

theorem shifted_sphere (u : L) (g : latticeAut) (i : Fin 4) (b : Bool) :
    radiusCell (u.val + realizeAut g (gridBasis 0)) (shiftedRef u g i b) = 1 := by
  exact (cell_radius_shift u g (endPoint i b)).trans (crossRef_sphere i b)

theorem shifted_dichotomy (u : L) (g : latticeAut) (v : L) :
    (∃ (i : Fin 4) (b : Bool), v.val = shiftedRef u g i b) ∨
      3 ≤ radiusCell (u.val + realizeAut g (gridBasis 0)) v.val := by
  let w : L := g.val.symm (v - u)
  have hv : v = u + g.val w := by
    unfold w
    rw [g.val.apply_symm_apply, add_comm u (v - u), sub_add_cancel]
  rw [hv, cell_radius_shift u g w]
  rcases sphere_dichotomy w with ⟨i, b, hi⟩ | hge
  · have he : w = endPoint i b := Subtype.ext hi
    refine Or.inl ⟨i, b, ?_⟩
    change (u + g.val w).val = (u + g.val (endPoint i b)).val
    rw [he]
  · exact Or.inr hge

end FourierGaps
