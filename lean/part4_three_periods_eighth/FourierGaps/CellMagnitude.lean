-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LimitEvaluation

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open scoped InnerProductSpace

private theorem cell_mag_sum (s : Finset (Fin 4)) (f : Fin 4 → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hf : ∀ i, |f i| ≤ b) :
    |∑ i ∈ s, f i| ≤ 4 * b := by
  calc
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
      simpa only [Real.norm_eq_abs] using (norm_sum_le s f)
    _ ≤ ∑ _i ∈ s, b :=
      Finset.sum_le_sum fun i _ => hf i
    _ ≤ ∑ _i : Fin 4, b :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun _ _ _ => hb)
    _ = 4 * b := by
      norm_num [Finset.sum_const, nsmul_eq_mul]

private theorem cell_mag_abs_sub (x y : ℝ) :
    |x - y| ≤ |x| + |y| := by
  simpa only [Real.norm_eq_abs] using (norm_sub_le x y)

private theorem cell_mag_bound
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p q : Fin 4 → Fin 4 → H) (A : ℝ) (hA : 0 ≤ A)
    (hp : ∀ j i, ‖p j i‖ ≤ A) (hq : ∀ j i, ‖q j i‖ ≤ A) :
    |cellD p q| ≤ 1792 * A ^ 2 := by
  have hdiff (x y : H) (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) :
      ‖x - y‖ ≤ 2 * A := by
    rw [two_mul]
    exact (norm_sub_le x y).trans (add_le_add hx hy)
  have hsq (x y : H) (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) :
      ‖x - y‖ ^ 2 ≤ (2 * A) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg (x - y)) (hdiff x y hx hy) 2
  have hedge :
      |cellEdges p q| ≤ 4 * (4 * (4 * (4 * (2 * A) ^ 2))) := by
    unfold cellEdges
    apply cell_mag_sum
    · positivity
    intro j
    apply cell_mag_sum
    · positivity
    intro k
    apply cell_mag_sum
    · positivity
    intro i
    rw [abs_of_nonneg]
    · linarith only [
        hsq (p j i) (p k i) (hp j i) (hp k i),
        hsq (p j i) (q k i) (hp j i) (hq k i),
        hsq (q j i) (p k i) (hq j i) (hp k i),
        hsq (q j i) (q k i) (hq j i) (hq k i)]
    · positivity
  have hg (i j : Fin 4) : ‖cellG p q i j‖ ≤ A := by
    rw [cellG, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [hdiff (p j i) (q j i) (hp j i) (hq j i)]
  have hinner (i j k l : Fin 4) :
      |⟪cellG p q i j, cellG p q k l⟫_ℝ| ≤ A ^ 2 := by
    rw [sq]
    exact (abs_real_inner_le_norm (cellG p q i j) (cellG p q k l)).trans
      (mul_le_mul (hg i j) (hg k l) (norm_nonneg (cellG p q k l)) hA)
  have hminor :
      |e₂ H (cellG p q)| ≤ 4 * (4 * (2 * A ^ 2)) := by
    unfold e₂
    apply cell_mag_sum
    · positivity
    intro i
    apply cell_mag_sum
    · positivity
    intro j
    rw [two_mul]
    exact (cell_mag_abs_sub
      ⟪cellG p q i i, cellG p q j j⟫_ℝ
      ⟪cellG p q i j, cellG p q j i⟫_ℝ).trans
        (add_le_add (hinner i i j j) (hinner i j j i))
  calc
    |cellD p q| ≤ |cellEdges p q| + |24 * e₂ H (cellG p q)| :=
      cell_mag_abs_sub (cellEdges p q) (24 * e₂ H (cellG p q))
    _ = |cellEdges p q| + 24 * |e₂ H (cellG p q)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    _ ≤ 4 * (4 * (4 * (4 * (2 * A) ^ 2))) +
          24 * (4 * (4 * (2 * A ^ 2))) :=
      add_le_add hedge
        (mul_le_mul_of_nonneg_left hminor (by norm_num))
    _ = 1792 * A ^ 2 := by ring

theorem cell_magnitude (C : ℝ) (k : ℕ) (hc : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (V : Field4 L H), FieldBound V C k →
      |observeD plusEnd minusEnd V| ≤ B := by
  let R (x : L) : ℝ := C * (1 + ‖x.val‖) ^ k
  let F (j : Fin 4) : ℝ := max (R (plusEnd j)) (R (minusEnd j))
  obtain ⟨m, _, hm⟩ :=
    Finset.exists_max_image Finset.univ F Finset.univ_nonempty
  have hends (j : Fin 4) :
      R (plusEnd j) ≤ F m ∧ R (minusEnd j) ≤ F m := by
    have hj : max (R (plusEnd j)) (R (minusEnd j)) ≤ F m :=
      hm j (Finset.mem_univ j)
    exact max_le_iff.mp hj
  have hA : 0 < F m := by
    refine lt_of_lt_of_le ?_ (hends m).1
    dsimp only [R]
    positivity
  refine ⟨1792 * (F m) ^ 2, by positivity, ?_⟩
  intro H _ _ V hV
  exact cell_mag_bound H (V ∘ plusEnd) (V ∘ minusEnd) (F m) hA.le
    (fun j i => (hV (plusEnd j) i).trans (hends j).1)
    (fun j i => (hV (minusEnd j) i).trans (hends j).2)

end FourierGaps
