-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.AffineSeries
public import FourierGaps.Normalization
public import FourierGaps.DetExpansion
public import FourierGaps.Taylor3

/-!
# Pressure and the second variation in symmetric directions
Version 1.00. The affine lower bound at finite amplitude determines the first variation
and controls the quadratic coefficient after adding the determinant term.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter
open scoped Topology Matrix

theorem affine_cubic {T : ℝ} (ht : T₀ ≤ T) (A : Mat4) :
    ∃ K : checkerGroup → ℝ, Summable K ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v : checkerGroup,
      |fStar T (v.val + t • A.toEuclideanLin v.val) -
        fStar T (v.val + (0 : ℝ) • A.toEuclideanLin v.val) - t * firstJet T A v -
        t ^ 2 * secondJet T A v| ≤ |t| ^ 3 * K v := by
  obtain ⟨C, hc, hb⟩ := uniform_derivatives 3 3
  obtain ⟨_, _, hdiff⟩ := fStar_C3_decay
  refine ⟨_, summable_decay.mul_left (frobNorm A ^ 3 * C), ?_⟩
  filter_upwards [affine_path_close A] with t h
  intro v
  let w := A.toEuclideanLin v.val
  let M := C * decayWeight v.val / (1 + ‖v.val‖) ^ 3
  have hM : 0 ≤ M := by unfold M; exact div_nonneg (mul_nonneg hc.le (decay_pos _).le) (by positivity)
  have he := third_order_estimate (fStar T) (hdiff T ht).1 v.val (t • w) M hM
    (fun s hs hu => (le_div_iff₀ (by positivity : 0 < (1 + ‖v.val‖) ^ 3)).mpr
      (hb T ht _ _ (h v.val s hs hu) 3 le_rfl))
  have hh : iteratedFDeriv ℝ 2 (fStar T) v.val ![t • w, t • w] =
      t ^ 2 * iteratedFDeriv ℝ 2 (fStar T) v.val ![w,w] := by
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_smul]
    change t * (t * (fderiv ℝ (fderiv ℝ (fStar T)) v.val w w)) =
      t ^ 2 * (fderiv ℝ (fderiv ℝ (fStar T)) v.val w w)
    ring
  rw [hh, map_smul, smul_eq_mul, mul_left_comm (1 / 2 : ℝ) (t ^ 2), norm_smul, Real.norm_eq_abs] at he
  rw [zero_smul, add_zero]
  refine he.trans ?_
  have ha := frobNorm_nonneg_q3 A
  have hw : ‖w‖ ≤ frobNorm A * (1 + ‖v.val‖) :=
    (norm_toEuclideanLin_le_q3 A v.val).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ha)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hw (abs_nonneg t)) 3) hM).trans_eq ?_
  unfold M
  field_simp

theorem affine_quadratic {T : ℝ} (ht : T₀ ≤ T) (A : Mat4) :
    Tendsto (fun t => (affineSeries T A t - affineSeries T A 0 -
      t * ∑' v, firstJet T A v) / t ^ 2) (𝓝[≠] 0) (𝓝 (∑' v, secondJet T A v)) := by
  obtain ⟨K, hk, he⟩ := affine_cubic ht A
  apply series_quadratic (fun t (v : checkerGroup) =>
    fStar T (v.val + t • A.toEuclideanLin v.val)) _ _ K _
    (firstJet_summable ht A) (secondJet_summable ht A) hk he
  simp only [zero_smul, add_zero]
  exact summable_reference (fStarSchwartz T (T0_pos.trans_le ht))
    (g := fStar T) (fStarSchwartz_apply T _)

theorem symmetric_variations :
    ∃ c : ℝ, 0 < c ∧ ∀ T ≥ T₀, ∀ A : Mat4, A.IsSymm →
      (∑' v, firstJet T A v) + pStar T * A.trace = 0 ∧
      c * frobNorm A ^ 2 ≤ (∑' v, secondJet T A v) + pStar T * e₂ ℝ (fun i j => A i j) := by
  obtain ⟨c, δ, p, hc, hd, _, h⟩ := fStar_affine_coercive
  refine ⟨c, hc, ?_⟩
  intro T ht A ha
  let g (t : ℝ) := (1 + t • A).det
  have hg : g 0 = 1 := by simp [g]
  have hdet : Tendsto (fun t => (g t - g 0 - t * A.trace) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (e₂ ℝ (fun i j => A i j))) := by
    rw [hg]
    exact det_quadratic A
  apply combine_variations (affine_quadratic ht A) hdet
  have hl : Tendsto (fun t : ℝ => |t| * frobNorm A) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => |t| * frobNorm A) from by fun_prop).tendsto 0
  filter_upwards [hl.eventually (gt_mem_nhds hd)] with t hs
  have he := (h T ht).2 (t • A) (by unfold Matrix.IsSymm at *; rw [Matrix.transpose_smul, ha])
    (by rw [frobNorm_smul_q3]; exact hs.le)
  rw [frobNorm_smul_q3, mul_pow, sq_abs] at he
  rw [affineSeries_eq, affineSeries_eq, hg, zero_smul, add_zero]
  have hone (v : E4) : (1 : Mat4).toEuclideanLin v = v := by simp
  simp_rw [hone]
  exact (show c * frobNorm A ^ 2 * t ^ 2 = c * (t ^ 2 * frobNorm A ^ 2) by ring).trans_le he

end FourierGaps
