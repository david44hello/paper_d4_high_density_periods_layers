-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import D4GaussianOptimality.Proofs.AppendixQ_Kernel

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open MeasureTheory
open scoped InnerProductSpace

theorem fStar_radial (T : ℝ) (x y : E4) (h : ‖x‖ = ‖y‖) :
    fStar T x = fStar T y := by
  let R : E4 ≃ₗᵢ[ℝ] E4 :=
    (Submodule.span ℝ ({x - y} : Set E4)).orthogonal.reflection
  have hR : R x = y := Submodule.reflection_sub h
  have hinner (ξ : E4) : ⟪y, R ξ⟫_ℝ = ⟪x, ξ⟫_ℝ := by
    rw [← hR, R.inner_map_map]
  let g (ξ : E4) : ℝ :=
    hAux T (‖ξ‖ ^ 2) * Real.cos (2 * Real.pi * ⟪y, ξ⟫_ℝ)
  calc
    fStar T x = ∫ ξ : E4, g (R ξ) := by
      unfold fStar
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only [g]
      rw [R.norm_map, hinner ξ]
    _ = fStar T y :=
      R.measurePreserving.integral_comp
        R.toMeasurableEquiv.measurableEmbedding g

def signedProfile (T s : ℝ) : ℝ :=
  fStar T (Real.sqrt s • EuclideanSpace.single (0 : Fin 4) 1)

theorem signedProfile_eq (T : ℝ) (x : E4) :
    signedProfile T (‖x‖ ^ 2) = fStar T x := by
  have hunit : ‖EuclideanSpace.single (0 : Fin 4) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)).norm_eq_one 0
  unfold signedProfile
  apply fStar_radial T
  rw [Real.sqrt_sq (norm_nonneg x), norm_smul,
    Real.norm_of_nonneg (norm_nonneg x), hunit, mul_one]

theorem signedProfile_smooth {T : ℝ} (ht : T₀ ≤ T) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ 3 (signedProfile T) s := by
  obtain ⟨_, _, hdecay⟩ := fStar_C3_decay
  have hf : ContDiff ℝ 3 (fStar T) := (hdecay T ht).1
  let e : E4 := EuclideanSpace.single (0 : Fin 4) 1
  have hsqrt : ContDiffAt ℝ 3 Real.sqrt s :=
    Real.contDiffAt_sqrt hs.ne'
  have hcurve : ContDiffAt ℝ 3 (fun t : ℝ => Real.sqrt t • e) s :=
    hsqrt.fun_smul (contDiffAt_const (c := e))
  change ContDiffAt ℝ 3 (fStar T ∘ (fun t : ℝ => Real.sqrt t • e)) s
  exact ContDiffAt.comp s hf.contDiffAt hcurve

end FourierGaps
