-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.StrainForm
public import FourierGaps.LongControl

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def FieldBound (V : Field4 L H) (C : ℝ) (k : ℕ) : Prop :=
  ∀ v i, ‖V v i‖ ≤ C * (1 + ‖v.val‖) ^ k

private theorem moment_four_sq_le {E : Type} [NormedAddCommGroup E]
    (f : Fin 4 → E) (A : ℝ) (hf : ∀ i, ‖f i‖ ≤ A) :
    (∑ i, ‖f i‖ ^ 2) ≤ 4 * A ^ 2 := by
  calc
    _ ≤ ∑ _i : Fin 4, A ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg (f i)) (hf i) 2
    _ = 4 * A ^ 2 := by
      norm_num [Finset.sum_const, nsmul_eq_mul]

private theorem moment_long_nonneg (V : Field4 L H) (v : L) :
    0 ≤ longSq V v :=
  sq_nonneg ‖longitudinal H v V‖

private theorem moment_double_nonneg (V : Field4 L H) (u v : L) :
    0 ≤ doubleSq V u v := by
  unfold doubleSq
  exact Finset.sum_nonneg fun i _ => sq_nonneg ‖mixedStep H u v i V‖

theorem split_term_growth (C : ℝ) (k : ℕ) (hc : 0 < C) :
    ∃ (B : ℝ) (m : ℕ), 0 < B ∧ ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (V W : Field4 L H), FieldBound V C k →
      (∀ v, longSq W v ≤ 4 * longSq V v) →
      (∀ u v, doubleSq W u v ≤ 4 * doubleSq V u v) →
      ∀ v, |reflected W v| + |longSq W v| ≤ B * (1 + ‖v.val‖) ^ m := by
  refine ⟨128 * C ^ 2 * (4 : ℝ) ^ k, 2 * k + 2, by positivity, ?_⟩
  intro H _ _ V W hV hlong hdouble v
  let A : ℝ := C * (2 * (1 + ‖v.val‖)) ^ k
  have hv : ‖v.val‖ ≤ 2 * ‖v.val‖ := by
    linarith only [norm_nonneg v.val]
  have h0 : ‖(0 : L).val‖ ≤ 2 * ‖v.val‖ := by
    change ‖(0 : E4)‖ ≤ 2 * ‖v.val‖
    rw [norm_zero]
    positivity
  have hfield (x : L) (hx : ‖x.val‖ ≤ 2 * ‖v.val‖) (i : Fin 4) :
      ‖V x i‖ ≤ A := by
    have hx' : 1 + ‖x.val‖ ≤ 2 * (1 + ‖v.val‖) := by
      linarith only [hx]
    exact (hV x i).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx' k) hc.le)
  have hdiff (x y : L) (hx : ‖x.val‖ ≤ 2 * ‖v.val‖)
      (hy : ‖y.val‖ ≤ 2 * ‖v.val‖) (i : Fin 4) :
      ‖V x i - V y i‖ ≤ 2 * A := by
    rw [two_mul]
    exact (norm_sub_le (V x i) (V y i)).trans
      (add_le_add (hfield x hx i) (hfield y hy i))
  have hstep : stepSq V v ≤ 4 * (2 * A) ^ 2 := by
    unfold stepSq
    refine moment_four_sq_le (displacement V 0 v) (2 * A) ?_
    intro i
    simp only [displacement, zero_add, Pi.sub_apply]
    exact hdiff v 0 hv h0 i
  have hl : |longSq W v| ≤ 4 * (‖v.val‖ ^ 2 * (4 * (2 * A) ^ 2)) := by
    rw [abs_of_nonneg (moment_long_nonneg W v)]
    exact (hlong v).trans
      (mul_le_mul_of_nonneg_left
        ((long_le_step V v).trans
          (mul_le_mul_of_nonneg_left hstep (sq_nonneg ‖v.val‖)))
        (by norm_num))
  have hmixed (w u : L) (hw : ‖w.val‖ ≤ ‖v.val‖)
      (hu : ‖u.val‖ ≤ ‖v.val‖) :
      |doubleSq W w u| ≤ 4 * (4 * (4 * A) ^ 2) := by
    have hwu : ‖(w + u).val‖ ≤ 2 * ‖v.val‖ := by
      change ‖w.val + u.val‖ ≤ 2 * ‖v.val‖
      rw [two_mul]
      exact (norm_add_le w.val u.val).trans (add_le_add hw hu)
    rw [abs_of_nonneg (moment_double_nonneg W w u)]
    refine (hdouble w u).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    unfold doubleSq
    refine moment_four_sq_le (fun i => mixedStep H w u i V) (4 * A) ?_
    intro i
    change ‖V (w + u) i - V w i - (V u i - V 0 i)‖ ≤ 4 * A
    calc
      _ ≤ ‖V (w + u) i - V w i‖ + ‖V u i - V 0 i‖ :=
        norm_sub_le (V (w + u) i - V w i) (V u i - V 0 i)
      _ ≤ 2 * A + 2 * A :=
        add_le_add (hdiff (w + u) w hwu (hw.trans hv) i)
          (hdiff u 0 (hu.trans hv) h0 i)
      _ = 4 * A := by ring
  obtain ⟨n, hn⟩ := d4_norm_sq_even v.val v.property
  have hr : |reflected W v| ≤ (n : ℝ) / 2 * (4 * (4 * (4 * A) ^ 2)) := by
    unfold reflected
    refine (expansion_spec v hn).sum_bound
      (fun w u => doubleSq W (latticePoint w) (latticePoint u))
      (4 * (4 * (4 * A) ^ 2)) (by positivity) ?_
    intro w u hw hu hwv huv
    simp only [latticePoint, dite_eq_left hw, dite_eq_left hu]
    exact hmixed ⟨w, hw⟩ ⟨u, hu⟩ hwv huv
  calc
    |reflected W v| + |longSq W v| ≤
        (n : ℝ) / 2 * (4 * (4 * (4 * A) ^ 2)) +
          4 * (‖v.val‖ ^ 2 * (4 * (2 * A) ^ 2)) :=
      add_le_add hr hl
    _ = 128 * A ^ 2 * ‖v.val‖ ^ 2 := by
      rw [hn]
      ring
    _ ≤ 128 * A ^ 2 * (1 + ‖v.val‖) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg v.val)
          (le_add_of_nonneg_left zero_le_one) 2)
        (by positivity)
    _ = 128 * C ^ 2 * (4 : ℝ) ^ k * (1 + ‖v.val‖) ^ (2 * k + 2) := by
      dsimp only [A]
      rw [mul_pow C ((2 * (1 + ‖v.val‖)) ^ k) 2,
        ← pow_mul (2 * (1 + ‖v.val‖)) k 2, Nat.mul_comm k 2,
        mul_pow (2 : ℝ) (1 + ‖v.val‖) (2 * k),
        pow_mul (2 : ℝ) 2 k, show (2 : ℝ) ^ 2 = 4 by norm_num,
        pow_add (1 + ‖v.val‖) (2 * k) 2]
      ring

theorem term_growth (C : ℝ) (k : ℕ) (hc : 0 < C) :
    ∃ (B : ℝ) (m : ℕ), 0 < B ∧ ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (V : Field4 L H), FieldBound V C k →
      ∀ v, |reflected V v| + |longSq V v| ≤ B * (1 + ‖v.val‖) ^ m := by
  obtain ⟨B, m, hB, hg⟩ := split_term_growth C k hc
  refine ⟨B, m, hB, ?_⟩
  intro H _ _ V hV
  refine hg V V hV ?_ ?_
  · intro v
    exact le_mul_of_one_le_left (moment_long_nonneg V v) (by norm_num)
  · intro u v
    exact le_mul_of_one_le_left (moment_double_nonneg V u v) (by norm_num)

end FourierGaps
