-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.RootOrbit
public import FourierGaps.CrossGeometry

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical Matrix InnerProductSpace

private theorem diagonal_eq_of_sum (f g : Fin 4 → ℤ)
    (hle : ∀ i, f i ≤ g i)
    (hsum : (∑ i, f i) = ∑ i, g i) (i : Fin 4) :
    f i = g i := by
  by_contra hi
  have hlt : (∑ j, f j) < ∑ j, g j :=
    Finset.sum_lt_sum (fun j _ => hle j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hi⟩
  exact (ne_of_lt hlt) hsum

private theorem diagonal_integer_squares (z : Fin 4 → ℤ)
    (hsum : ∑ i : Fin 4, z i ^ 2 = 4) :
    (∃ a : Fin 4, ∀ i : Fin 4, z i ^ 2 = if i = a then 4 else 0) ∨
    (∀ i : Fin 4, z i ^ 2 = 1) := by
  by_cases h : ∃ a : Fin 4, z a ^ 2 = 4
  · obtain ⟨a, ha⟩ := h
    left
    have hle (i : Fin 4) :
        (if i = a then (4 : ℤ) else 0) ≤ z i ^ 2 := by
      by_cases hi : i = a
      · simp [hi, ha]
      · rw [ite_eq_right hi]
        exact sq_nonneg (z i)
    have heq : (∑ i : Fin 4, if i = a then (4 : ℤ) else 0) =
        ∑ i : Fin 4, z i ^ 2 := by
      rw [hsum]
      simp
    refine ⟨a, ?_⟩
    intro i
    exact (diagonal_eq_of_sum (fun j => if j = a then 4 else 0)
      (fun j => z j ^ 2) hle heq i).symm
  · right
    have hle (i : Fin 4) : z i ^ 2 ≤ 1 := by
      have hi : z i ^ 2 ≤ 4 := by
        rw [← hsum]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (z j))
          (Finset.mem_univ i)
      have hlt : z i ^ 2 < 4 :=
        lt_of_le_of_ne hi (fun he => h ⟨i, he⟩)
      have hlo : -2 < z i := by
        nlinarith only [hlt, sq_nonneg (z i + 2)]
      have hhi : z i < 2 := by
        nlinarith only [hlt, sq_nonneg (z i - 2)]
      have hcases : z i = -1 ∨ z i = 0 ∨ z i = 1 := by omega
      rcases hcases with he | he | he <;> norm_num [he]
    have heq : (∑ i : Fin 4, z i ^ 2) = ∑ _i : Fin 4, (1 : ℤ) := by
      rw [hsum]
      norm_num [Fin.sum_univ_four]
    exact diagonal_eq_of_sum (fun i => z i ^ 2) (fun _ => 1) hle heq

private theorem diagonal_plusEnd_coord (i : Fin 4) :
    (plusEnd 0).val i = if i = 0 then 2 else 0 := by
  have hb : gridBasis 0 i = if i = 0 then 1 else 0 := by
    change (1 : Matrix (Fin 4) (Fin 4) ℝ) i 0 = _
    rw [Matrix.one_apply]
  rw [plusEnd_val, PiLp.add_apply, hb]
  split_ifs <;> norm_num

private theorem diagonal_signed (x y : L) (σ : Equiv.Perm (Fin 4))
    (hsq : ∀ i : Fin 4, x.val (σ i) ^ 2 = y.val i ^ 2) :
    ∃ e : L ≃+ L, (∀ w, ‖(e w).val‖ = ‖w.val‖) ∧ e x = y := by
  have hsign (i : Fin 4) :
      ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ t * x.val (σ i) = y.val i := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq i) with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, h, neg_neg]⟩
  choose s hs using hsign
  obtain ⟨e, he, hcoord⟩ := signed_aut σ s (fun i => (hs i).1)
  refine ⟨e, he, ?_⟩
  apply Subtype.ext
  ext i
  exact (hcoord x i).trans (hs i).2

private theorem diagonal_hadamard :
    ∃ e : L ≃+ L, (∀ w, ‖(e w).val‖ = ‖w.val‖) ∧
      ∀ i : Fin 4, (e (plusEnd 0)).val i = 1 := by
  let f (w : L) : L :=
    ⟨H4Mat.toEuclideanLin w.val, (H4Mat_preserves_D4 w.val).mpr w.property⟩
  have hinv (w : L) : f (f w) = w := by
    apply Subtype.ext
    change H4Mat.toEuclideanLin (H4Mat.toEuclideanLin w.val) = w.val
    ext i
    fin_cases i <;>
      simp [toEuclideanLin_apply_coord, H4Mat, Fin.sum_univ_four] <;>
      ring
  let e : L ≃+ L :=
    { toFun := f
      invFun := f
      left_inv := hinv
      right_inv := hinv
      map_add' := by
        intro w u
        apply Subtype.ext
        exact map_add H4Mat.toEuclideanLin w.val u.val }
  refine ⟨e, ?_, ?_⟩
  · intro w
    change ‖H4Mat.toEuclideanLin w.val‖ = ‖w.val‖
    have hsq : ‖H4Mat.toEuclideanLin w.val‖ ^ 2 = ‖w.val‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Matrix.toEuclideanLin, H4Mat, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
      ring
    rw [← Real.sqrt_sq (norm_nonneg (H4Mat.toEuclideanLin w.val)),
      hsq, Real.sqrt_sq (norm_nonneg w.val)]
  · intro i
    change (H4Mat.toEuclideanLin (plusEnd 0).val) i = 1
    rw [toEuclideanLin_apply_coord, Finset.sum_eq_single (0 : Fin 4)]
    · rw [diagonal_plusEnd_coord, ite_eq_left rfl]
      fin_cases i <;> norm_num [H4Mat]
    · intro j _ hj
      rw [diagonal_plusEnd_coord, ite_eq_right hj, mul_zero]
    · simp

theorem diagonal_transitive (v : L) (hv : ‖v.val‖ ^ 2 = 4) :
    ∃ e : L ≃+ L, (∀ w, ‖(e w).val‖ = ‖w.val‖) ∧ e (plusEnd 0) = v := by
  have hmem : v.val ∈ D4 := v.property
  obtain ⟨z, hz, _⟩ := hmem
  have hsum : ∑ i : Fin 4, z i ^ 2 = 4 := by
    have hreal : ∑ i : Fin 4, (z i : ℝ) ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq] at hv
      simpa only [hz, Real.norm_eq_abs, sq_abs] using hv
    exact_mod_cast hreal
  have hcoord (i : Fin 4) : v.val i ^ 2 = ((z i ^ 2 : ℤ) : ℝ) := by
    rw [hz i, Int.cast_pow]
  rcases diagonal_integer_squares z hsum with ⟨a, ha⟩ | hunit
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap a 0
    have ha0 : σ a = 0 := Equiv.swap_apply_left a 0
    refine diagonal_signed (plusEnd 0) v σ ?_
    intro i
    have hi : σ i = 0 ↔ i = a := by
      rw [← ha0, σ.injective.eq_iff]
    rw [diagonal_plusEnd_coord, hcoord i, ha i]
    simp only [hi]
    split_ifs <;> norm_num
  · obtain ⟨H, hH, hone⟩ := diagonal_hadamard
    have hsq (i : Fin 4) : (H (plusEnd 0)).val i ^ 2 = v.val i ^ 2 := by
      rw [hone i, hcoord i, hunit i]
      norm_num
    obtain ⟨e, he, heq⟩ :=
      diagonal_signed (H (plusEnd 0)) v (Equiv.refl (Fin 4)) hsq
    exact ⟨H.trans e, fun w => (he (H w)).trans (hH w), heq⟩

end FourierGaps
