-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.UniformDecay
public import FourierGaps.Variations

/-!
# Summability of the two affine variations
Version 1.00. Uniform derivative estimates give absolute convergence in each fixed direction.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter
open scoped Topology Matrix

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

def firstJet (T : ℝ) (A : Mat4) (v : checkerGroup) :=
  fderiv ℝ (fStar T) v.val (A.toEuclideanLin v.val)

def secondJet (T : ℝ) (A : Mat4) (v : checkerGroup) :=
  (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 (fStar T) v.val
    ![A.toEuclideanLin v.val, A.toEuclideanLin v.val]

def affineSeries (T : ℝ) (A : Mat4) (t : ℝ) :=
  ∑' v : checkerGroup, fStar T (v.val + t • A.toEuclideanLin v.val)

theorem firstJet_summable {T : ℝ} (ht : T₀ ≤ T) (A : Mat4) : Summable (firstJet T A) := by
  obtain ⟨C, hC, h⟩ := uniform_derivatives 1 1
  have ha := frobNorm_nonneg_q3 A
  apply Summable.of_norm_bounded (summable_decay.mul_left (frobNorm A * C))
  intro v
  have hv := h T ht v.val v.val (by linarith [norm_nonneg v.val]) 1 le_rfl
  rw [norm_iteratedFDeriv_one, pow_one] at hv
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have hA := norm_toEuclideanLin_le_q3 A v.val
  calc
    _ ≤ ‖fderiv ℝ (fStar T) v.val‖ * (frobNorm A * (1 + ‖v.val‖)) :=
      mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) ha)) (norm_nonneg _)
    _ = frobNorm A * (‖fderiv ℝ (fStar T) v.val‖ * (1 + ‖v.val‖)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hv ha).trans_eq (mul_assoc _ _ _).symm

theorem secondJet_summable {T : ℝ} (ht : T₀ ≤ T) (A : Mat4) : Summable (secondJet T A) := by
  obtain ⟨C, hC, h⟩ := uniform_derivatives 2 2
  have ha := frobNorm_nonneg_q3 A
  apply Summable.of_norm_bounded (summable_decay.mul_left ((1 / 2) * (frobNorm A ^ 2 * C)))
  intro v
  have hv := h T ht v.val v.val (by linarith [norm_nonneg v.val]) 2 le_rfl
  have hA : ‖A.toEuclideanLin v.val‖ ≤ frobNorm A * (1 + ‖v.val‖) :=
    (norm_toEuclideanLin_le_q3 A v.val).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ha)
  rw [secondJet, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    mul_assoc (1 / 2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← sq]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA 2)
    (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

theorem affineSeries_eq (T : ℝ) (A : Mat4) (t : ℝ) :
    affineSeries T A t =
      ∑' v : D4, fStar T ((1 + t • A).toEuclideanLin v.val) := by
  refine tsum_congr (fun v : checkerGroup => ?_)
  simp

theorem affine_path_close (A : Mat4) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (v : E4) (s : ℝ), 0 ≤ s → s ≤ 1 →
      ‖v‖ ≤ 2 * ‖v + s • (t • A.toEuclideanLin v)‖ := by
  have ht : Tendsto (fun t : ℝ => |t| * frobNorm A) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => |t| * frobNorm A) from by fun_prop).tendsto 0
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht'
  intro v s hs hs'
  have hu : ‖s • (t • A.toEuclideanLin v)‖ ≤ 1 / 2 * ‖v‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_eq_abs t]
    refine (mul_le_of_le_one_left (by positivity) hs').trans ?_
    refine (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_q3 A v) (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _)
  have h := norm_sub_le (v + s • (t • A.toEuclideanLin v)) (s • (t • A.toEuclideanLin v))
  rw [add_sub_cancel_right] at h
  linarith

end FourierGaps
