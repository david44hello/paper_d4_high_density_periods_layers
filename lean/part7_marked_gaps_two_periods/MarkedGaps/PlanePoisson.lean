-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic
public import MarkedGaps.SquareExample
public import MarkedGaps.PeriodPlane
public import MarkedGaps.Window

/-!
# Poisson summation in the period plane
Version 1.00. Pull the translated Fourier transform back to square coordinates.
Fourier inversion then gives the negative phase on the reciprocal lattice.
-/

@[expose] public section
noncomputable section

namespace MarkedGaps.PlanePoisson

open FourierTransform MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {A : ℝ} {p q v w : Plane}

/-- The period vectors are the columns of the change of coordinates. -/
private def periodMap (p q : Plane) : Plane →ₗ[ℝ] Plane :=
  (Matrix.of fun i j : Fin 2 => ![p, q] j i).toEuclideanLin

private theorem periodMap_apply (p q y : Plane) :
    periodMap p q y = y 0 • p + y 1 • q := by
  ext i
  simp [periodMap, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, mul_comm]

private theorem abs_det (h : PeriodPlane.ReducedPair A p q v w) :
    |(periodMap p q).det| = A := by
  apply (sq_eq_sq₀ (abs_nonneg _) h.area_pos.le).mp
  rw [sq_abs, periodMap, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.det_toLin, Matrix.det_fin_two, ← h.direct_gram,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  ring

private theorem det_ne_zero (h : PeriodPlane.ReducedPair A p q v w) :
    (periodMap p q).det ≠ 0 :=
  abs_pos.mp ((abs_det h).symm ▸ h.area_pos)

private def periodEquiv (h : PeriodPlane.ReducedPair A p q v w) : Plane ≃L[ℝ] Plane :=
  ((periodMap p q).equivOfDetNeZero (det_ne_zero h)).toContinuousLinearEquiv

private theorem pairing (h : PeriodPlane.ReducedPair A p q v w) (y : Plane) (z : ℤ × ℤ) :
    ⟪periodMap p q y, z.1 • v + z.2 • w⟫_ℝ = ⟪y, SquareExample.site z⟫_ℝ := by
  rw [real_inner_comm _ (periodMap p q y), periodMap_apply]
  simp only [← Int.cast_smul_eq_zsmul ℝ, inner_add_left, inner_add_right,
    real_inner_smul_left, inner_smul_right, h.vp, h.vq, h.wp, h.wq, mul_zero, mul_one,
    zero_add, add_zero]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [SquareExample.site, dotProduct, Fin.sum_univ_two, mul_comm]

/-- The determinant of the period map accounts for the density of the lattice. -/
private theorem inverse_pullback (h : PeriodPlane.ReducedPair A p q v w)
    (f : 𝓢(Plane, ℂ)) (z : ℤ × ℤ) :
    (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (periodEquiv h) f))
        (SquareExample.site z) =
      (A : ℂ)⁻¹ * (𝓕⁻ f) (z.1 • v + z.2 • w) := by
  have he : MeasurableEmbedding (periodMap p q) :=
    (periodEquiv h).toHomeomorph.measurableEmbedding
  have hi := he.integral_map (μ := volume)
    (fun y : Plane => 𝐞 ⟪y, z.1 • v + z.2 • w⟫_ℝ • f y)
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (det_ne_zero h),
    abs_inv, abs_det h, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr h.area_pos).le,
    Complex.real_smul, Complex.ofReal_inv] at hi
  simp_rw [pairing h] at hi
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq, Real.fourierInv_eq]
  exact hi.symm

private theorem inverse_translate (f : 𝓢(Plane, ℂ)) (x r : Plane) :
    (𝓕⁻ (SchwartzMap.compSubConstCLM ℂ (-x) f)) r = Window.wave x r * (𝓕⁻ f) r := by
  have ht : (SchwartzMap.compSubConstCLM ℂ (-x) f : Plane → ℂ) =
      f ∘ (fun y => y + x) := by
    funext y
    simp only [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, Function.comp_apply]
  rw [SchwartzMap.fourierInv_coe, ht, SchwartzMap.fourierInv_coe]
  have hs := congrFun (VectorFourier.fourierIntegral_comp_add_right
    𝐞 volume (-innerₗ Plane) (f : Plane → ℂ) x) r
  simp only [LinearMap.neg_apply, innerₗ_apply_apply, real_inner_comm r x,
    Circle.smul_def, smul_eq_mul] at hs
  exact hs

/-- Poisson summation on a translated period lattice, with the reciprocal lattice
indexed by the dual integer coordinates. -/
theorem poisson {A : ℝ} {p q v w : Plane}
    (h : PeriodPlane.ReducedPair A p q v w) (g : 𝓢(Plane, ℂ)) (x : Plane) :
    HasSum (fun z : ℤ × ℤ =>
      (𝓕 g) (x + (z.1 : ℝ) • p + (z.2 : ℝ) • q))
      ((A : ℂ)⁻¹ * ∑' z : ℤ × ℤ,
        Window.wave x (z.1 • v + z.2 • w) * g (z.1 • v + z.2 • w)) := by
  let f := SchwartzMap.compSubConstCLM ℂ (-x) (𝓕 g)
  let F := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (periodEquiv h) f
  have hs := SquareExample.poisson (𝓕⁻ F) 0
  simp only [inner_zero_left, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_mul, fourier_fourierInv_eq, add_zero] at hs
  have hsum : (∑' z : ℤ × ℤ, (𝓕⁻ F) (SquareExample.site z)) =
      (A : ℂ)⁻¹ * ∑' z : ℤ × ℤ,
        Window.wave x (z.1 • v + z.2 • w) * g (z.1 • v + z.2 • w) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun z => ?_
    unfold F f
    rw [inverse_pullback h, inverse_translate, fourierInv_fourier_eq]
  rw [hsum] at hs
  refine hs.congr_fun fun z => ?_
  symm
  change f (periodMap p q (SquareExample.site z)) = _
  unfold f
  rw [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, add_comm, periodMap_apply, ← add_assoc]
  rfl

end MarkedGaps.PlanePoisson
