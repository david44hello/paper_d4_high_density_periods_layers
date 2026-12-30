-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import FourierGaps.AffineKernel

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Matrix.Norms.L2Operator

/-- The affine lattice energy G_T of Section 2.3, including the origin. -/
def affineEnergy (T : ℝ) (A : Mat4) : ℝ :=
  ∑' v : checkerGroup, fStar T (A.toEuclideanLin v.val)

/-- Evaluation at a fixed vector, as a continuous linear map on matrices. -/
private def affineMatrixEval (v : E4) : Mat4 →L[ℝ] E4 :=
  let B : Mat4 ≃ₗ[ℝ] (E4 →ₗ[ℝ] E4) := Matrix.toEuclideanLin
  (B.toLinearMap.flip v).toContinuousLinearMap

private theorem affineMatrixEval_one (v : E4) :
    affineMatrixEval v (1 : Mat4) = v := by
  change (1 : Mat4).toEuclideanLin v = v
  simp

private theorem norm_affineMatrixEval_le (v : E4) :
    ‖affineMatrixEval v‖ ≤ ‖v‖ := by
  refine (affineMatrixEval v).opNorm_le_bound (norm_nonneg v) ?_
  intro A
  rw [mul_comm, Matrix.l2_opNorm_def A]
  exact A.toEuclideanLin.toContinuousLinearMap.le_opNorm v

/-- The Euclidean operator norm controls the contraction of every lattice
vector throughout a fixed open ball about the identity. -/
private theorem affineMatrixEval_lower (A : Mat4)
    (hA : A ∈ Metric.ball (1 : Mat4) (1 / 2)) (v : E4) :
    ‖v‖ ≤ 2 * ‖affineMatrixEval v A‖ := by
  rw [Metric.mem_ball, dist_eq_norm] at hA
  have h := (affineMatrixEval v).le_opNorm (A - 1)
  rw [map_sub, affineMatrixEval_one] at h
  have hs : ‖affineMatrixEval v A - v‖ ≤ ‖v‖ * (1 / 2) :=
    h.trans (mul_le_mul (norm_affineMatrixEval_le v) hA.le
      (norm_nonneg (A - 1)) (norm_nonneg v))
  have htri := norm_sub_le (affineMatrixEval v A) (affineMatrixEval v A - v)
  rw [sub_sub_cancel] at htri
  linarith only [hs, htri]

set_option maxHeartbeats 1200000 in
/-- The Fréchet derivative of the affine lattice energy at the identity
is minus the pressure times the trace functional. -/
theorem hasFDerivAt_affineEnergy (T : ℝ) (ht : T₀ ≤ T) :
    HasFDerivAt (affineEnergy T)
      ((-pStar T) • (Matrix.traceLinearMap (Fin 4) ℝ ℝ).toContinuousLinearMap)
      (1 : Mat4) := by
  let s : Set Mat4 := Metric.ball (1 : Mat4) (1 / 2)
  let g : checkerGroup → Mat4 → ℝ :=
    fun v A => fStar T (affineMatrixEval v.val A)
  let D : checkerGroup → Mat4 → (Mat4 →L[ℝ] ℝ) :=
    fun v A =>
      (fderiv ℝ (fStar T) (affineMatrixEval v.val A)).comp
        (affineMatrixEval v.val)
  have hI : (1 : Mat4) ∈ s :=
    Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)
  have hs : IsOpen s := Metric.isOpen_ball
  have hconn : IsPreconnected s :=
    (convex_ball (1 : Mat4) (1 / 2)).isPreconnected
  obtain ⟨_, _, hreg⟩ := fStar_C3_decay
  have hdiff : Differentiable ℝ (fStar T) :=
    (hreg T ht).1.differentiable (by decide)
  have hterm (v : checkerGroup) (A : Mat4) (_hA : A ∈ s) :
      HasFDerivAt (g v) (D v A) A := by
    exact (hdiff (affineMatrixEval v.val A)).hasFDerivAt.comp A
      ((affineMatrixEval v.val).hasFDerivAt (x := A))
  -- A single summable majorant bounds the operator norms of the derivatives.
  obtain ⟨C, _, hC⟩ := uniform_derivatives 1 1
  have hsum : Summable (fun v : checkerGroup => C * decayWeight v.val) :=
    summable_decay.mul_left C
  have hbound (v : checkerGroup) (A : Mat4) (hA : A ∈ s) :
      ‖D v A‖ ≤ C * decayWeight v.val := by
    have hv := hC T ht v.val (affineMatrixEval v.val A)
      (affineMatrixEval_lower A hA v.val) 1 le_rfl
    rw [norm_iteratedFDeriv_one, pow_one] at hv
    have he : ‖affineMatrixEval v.val‖ ≤ 1 + ‖v.val‖ :=
      (norm_affineMatrixEval_le v.val).trans
        (le_add_of_nonneg_left zero_le_one)
    calc
      ‖D v A‖ ≤ ‖fderiv ℝ (fStar T) (affineMatrixEval v.val A)‖ *
          ‖affineMatrixEval v.val‖ :=
        (fderiv ℝ (fStar T) (affineMatrixEval v.val A)).opNorm_comp_le
          (affineMatrixEval v.val)
      _ ≤ ‖fderiv ℝ (fStar T) (affineMatrixEval v.val A)‖ *
          (1 + ‖v.val‖) :=
        mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ ≤ C * decayWeight v.val := hv
  -- Convergence at the identity follows from the Schwartz reference sum.
  have href : Summable (fun v : checkerGroup => g v 1) := by
    simp only [g, affineMatrixEval_one]
    exact summable_reference (fStarSchwartz T (T0_pos.trans_le ht))
      (g := fStar T) (fStarSchwartz_apply T (T0_pos.trans_le ht))
  have hG : HasFDerivAt (affineEnergy T)
      (∑' v : checkerGroup, D v 1) (1 : Mat4) :=
    hasFDerivAt_tsum_of_isPreconnected
      (𝕜 := ℝ) (f := g) (f' := D) (s := s)
      (x₀ := (1 : Mat4)) (x := (1 : Mat4))
      hsum hs hconn hterm hbound hI href hI
  -- The derivative series converges in the space of continuous linear maps.
  have hDsum : Summable (fun v : checkerGroup => D v 1) :=
    by
      have hh : Summable (fun v : checkerGroup => ‖D v 1‖) :=
        Summable.of_nonneg_of_le (fun v => norm_nonneg (D v 1)) (fun v => hbound v 1 hI) hsum
      exact Summable.of_norm (f := fun v : checkerGroup => D v 1) hh
  obtain ⟨_, _, hp⟩ := affine_coercivity
  have htrace : (∑' v : checkerGroup, D v 1) =
      (-pStar T) • (Matrix.traceLinearMap (Fin 4) ℝ ℝ).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro H
    change (∑' v : checkerGroup, D v 1) H = -pStar T * H.trace
    calc
      (∑' v : checkerGroup, D v 1) H =
          ∑' v : checkerGroup, D v 1 H :=
        (ContinuousLinearMap.apply ℝ ℝ H).map_tsum hDsum
      _ = ∑' v : checkerGroup, firstJet T H v := by
        refine tsum_congr (fun v => ?_)
        change fderiv ℝ (fStar T) (affineMatrixEval v.val 1)
            (H.toEuclideanLin v.val) =
          fderiv ℝ (fStar T) v.val (H.toEuclideanLin v.val)
        rw [affineMatrixEval_one]
      _ = -pStar T * H.trace := by
        rw [neg_mul]
        exact eq_neg_of_add_eq_zero_left (hp T ht H).1
  rw [htrace] at hG
  exact hG

/-- Evaluation of DG_T(I) on an arbitrary matrix H. -/
theorem fderiv_affineEnergy_apply (T : ℝ) (ht : T₀ ≤ T) (H : Mat4) :
    fderiv ℝ (affineEnergy T) (1 : Mat4) H = -pStar T * H.trace :=
  congrArg (fun L : Mat4 →L[ℝ] ℝ => L H)
    (hasFDerivAt_affineEnergy T ht).fderiv

end FourierGaps
