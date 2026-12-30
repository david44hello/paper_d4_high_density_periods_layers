-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Normalization

@[expose] public section
noncomputable section

namespace FourierGaps

open D4GaussianOptimality

set_option autoImplicit false

theorem summable_gaussian_int4 (a : ℝ) (ha : 0 < a) :
    Summable (fun n : Fin 4 → ℤ => gaussian a (intVec n)) := by
  apply Summable.of_norm
  simpa only [add_zero, gaussianSchwartz_apply, Complex.norm_real, gaussian] using
    summable_int4_norm_schwartz (gaussianSchwartz a ha) 0

private theorem image_tail_norm_sq (L : Fin 4 → ℝ) (x y z w : E4)
    (hw : ∀ i, w i = L i * z i)
    (hL : ∀ i, 1 ≤ L i)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ L i)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ L i) :
    ‖z‖ ^ 2 ≤ 2 * ‖x - y + w‖ ^ 2 + 8 := by
  have hi (i : Fin 4) : ‖z i‖ ^ 2 ≤ 2 * ‖(x - y + w) i‖ ^ 2 + 2 := by
    let d := x i - y i + w i
    have ha : |z i| ≤ |d| + 1 := by
      have hp : 0 < L i := zero_lt_one.trans_le (hL i)
      have hu : |d| ≤ L i * |d| := le_mul_of_one_le_left (abs_nonneg _) (hL i)
      apply abs_le.mpr
      have he : d = x i - y i + L i * z i := by unfold d; rw [hw]
      constructor
      · apply le_of_mul_le_mul_left _ hp
        linarith [neg_le_abs d, (hx i).2, (hy i).1]
      · apply le_of_mul_le_mul_left _ hp
        linarith [le_abs_self d, (hx i).1, (hy i).2]
    change ‖z i‖ ^ 2 ≤ 2 * ‖d‖ ^ 2 + 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|d| - 1), abs_nonneg (z i)]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  norm_num

theorem image_tail (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : Fin 4 → ℝ) (v : (Fin 4 → ℤ) → E4) (g : ℝ) (x y : E4) (A : Set (Fin 4 → ℤ)),
        (∀ n i, v n i = L i * (n i : ℝ)) → (∀ i, 1 ≤ L i) → 0 ≤ g →
        (∀ i, 0 ≤ x i ∧ x i ≤ L i) →
        (∀ i, 0 ≤ y i ∧ y i ≤ L i) →
        (∀ n ∈ A, g ≤ ‖x - y + v n‖) →
        ∑' n : A, gaussian a (x - y + v n.val) ≤
          C * Real.exp (-a * g ^ 2 / 2) := by
  classical
  let w : (Fin 4 → ℤ) → ℝ :=
    fun n => Real.exp (2 * a) * gaussian (a / 4) (intVec n)
  have hw : Summable w :=
    (summable_gaussian_int4 (a / 4) (by positivity)).mul_left (Real.exp (2 * a))
  have hwpos (n : Fin 4 → ℤ) : 0 < w n := by
    dsimp only [w, gaussian]
    exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hC : 0 < ∑' n, w n := by
    have hsingle := hw.sum_le_tsum {0} (fun n _ => (hwpos n).le)
    rw [Finset.sum_singleton] at hsingle
    exact (hwpos 0).trans_le hsingle
  refine ⟨∑' n, w n, hC, ?_⟩
  intro L v g x y A hv hL hg hx hy hA
  let f : (Fin 4 → ℤ) → ℝ :=
    fun n => gaussian a (x - y + v n)
  let t : ℝ := Real.exp (-a * g ^ 2 / 2)
  have ht : 0 < t := Real.exp_pos _
  have hbound (n : Fin 4 → ℤ) :
      0 ≤ A.indicator f n ∧ A.indicator f n ≤ w n * t := by
    by_cases hn : n ∈ A
    · rw [Set.indicator_of_mem hn]
      have hnorm := image_tail_norm_sq L x y (intVec n) (v n) (hv n) hL hx hy
      have hg2 := pow_le_pow_left₀ hg (hA n hn) 2
      dsimp only [f, w, t, gaussian]
      refine ⟨(Real.exp_pos _).le, ?_⟩
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hnorm ha.le,
        mul_le_mul_of_nonneg_left hg2 ha.le]
    · rw [Set.indicator_of_notMem hn]
      exact ⟨le_rfl, (mul_pos (hwpos n) ht).le⟩
  have hs : Summable (A.indicator f) :=
    Summable.of_nonneg_of_le (fun n => (hbound n).1)
      (fun n => (hbound n).2) (hw.mul_right t)
  calc
    (∑' n : A, gaussian a (x - y + v n.val)) =
        ∑' n, A.indicator f n := tsum_subtype A f
    _ ≤ ∑' n, w n * t :=
      Summable.tsum_le_tsum (fun n => (hbound n).2) hs (hw.mul_right t)
    _ = (∑' n, w n) * t := by rw [tsum_mul_right]

end FourierGaps
