-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.CrossRegion
public import FourierGaps.EdgeTrace
public import FourierGaps.CubicDet
public import FourierGaps.SampleError

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical Matrix InnerProductSpace

theorem chart_det (f : L → E4) :
    1 + chartG f = Matrix.of (fun i j : Fin 4 => (1/2:ℝ) *
      (((endPoint j true).val + f (endPoint j true)) i -
       ((endPoint j false).val + f (endPoint j false)) i)) := by
  ext i j
  change gridBasis j i + (1 / 2 : ℝ) * (f (plusEnd j) i - f (minusEnd j) i) =
    (1 / 2 : ℝ) * (((plusEnd j).val + f (plusEnd j)) i -
      ((minusEnd j).val + f (minusEnd j)) i)
  simp only [plusEnd_val, minusEnd_val, PiLp.add_apply, PiLp.sub_apply]
  ring

private theorem chartG_obs_entry {X : Config} {θ : ℝ}
    (A : Atlas X θ) (P : Presentation X) (p : Sample P) (i j : Fin 4) :
    |chartG (A.obs P p) i j| ≤ sampleError P θ 10 p := by
  have hcoord (b : Bool) :
      |A.obs P p (endPoint j b) i| ≤ sampleError P θ 10 p := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (A.obs P p (endPoint j b)) i).trans
      (A.obs_bound (R := 10) P p (by norm_num) (v := endPoint j b)
        ((endpoint_small j b).trans (by norm_num)))
  change |(1 / 2 : ℝ) * (A.obs P p (endPoint j true) i -
    A.obs P p (endPoint j false) i)| ≤ sampleError P θ 10 p
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hdiff := (abs_sub (A.obs P p (endPoint j true) i)
    (A.obs P p (endPoint j false) i)).trans
      (add_le_add (hcoord true) (hcoord false))
  exact (mul_le_mul_of_nonneg_left hdiff
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)

theorem chart_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Config} {θ : ℝ} (A : Atlas X θ) (P : Presentation X) (p : Sample P),
      cellDelta (A.obs P p) ≤ observeD plusEnd minusEnd (fun v i => A.obs P p v i) +
        24 * ((1 + chartG (A.obs P p)).det - 1) + C * sampleError P θ 10 p ^ 3 := by
  obtain ⟨C, hC, hrem⟩ := det_cubic_uniform
  refine ⟨24 * C, by positivity, ?_⟩
  intro X θ A P p
  have hr := hrem (chartG (A.obs P p)) (sampleError P θ 10 p)
    (sampleError_nonneg (R := 10) A.pos p)
    (sampleError_le (R := 10) A.pos p)
    (chartG_obs_entry A P p)
  rw [cellDelta_eq, mul_assoc (24 : ℝ) C]
  linarith only [(abs_le.mp hr).1]

/-- Expansion along the first row bounds the absolute determinant
of a matrix whose entries have absolute value at most two. -/
private theorem cross_det_abs (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, |M i j| ≤ 2) :
    |M.det| ≤ (Nat.factorial n : ℝ) * 2 ^ n := by
  induction n with
  | zero =>
    have hzero : M = 1 := by
      ext i j
      exact Fin.elim0 i
    simp [hzero, Matrix.det_one, Nat.factorial]
  | succ n ih =>
    rw [Matrix.det_succ_row_zero (n := n) M]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin (n + 1), (2 : ℝ) * ((Nat.factorial n : ℝ) * 2 ^ n) := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        refine mul_le_mul (hM 0 j) ?_ (abs_nonneg _) (by positivity)
        apply ih
        intro i k
        rw [Matrix.submatrix_apply]
        exact hM _ _
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.factorial_succ, Nat.cast_mul, pow_succ]
        ring

theorem chart_det_bound {X : Config} {θ : ℝ} (A : Atlas X θ) (P : Presentation X) (p : Sample P) :
    (1 + chartG (A.obs P p)).det ≤ 1000 := by
  have hM (i j : Fin 4) : |(1 + chartG (A.obs P p)) i j| ≤ 2 := by
    have hij : |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ 1 := by
      rw [Matrix.one_apply]
      split <;> norm_num
    have hg : |chartG (A.obs P p) i j| ≤ 1 :=
      (chartG_obs_entry A P p i j).trans (sampleError_le (R := 10) A.pos p)
    rw [Matrix.add_apply]
    exact (abs_add_le _ _).trans ((add_le_add hij hg).trans_eq (by ring))
  have hdet := cross_det_abs 4 (1 + chartG (A.obs P p)) hM
  exact (le_abs_self _).trans (hdet.trans (by norm_num [Nat.factorial]))

end FourierGaps
