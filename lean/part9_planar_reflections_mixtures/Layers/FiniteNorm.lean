-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Common
public import Layers.Assembly

@[expose] public section
noncomputable section

namespace Layers
namespace MarkTests

open Real Filter MeasureTheory
open scoped InnerProductSpace Classical ENNReal

private def finiteAmplitude {P : Type} (pos : P → E2) (w : Finset P)
    (m : P → ℂ) (ξ : E2) : ℂ :=
  ∑ j ∈ w, m j * Complex.exp ((-2 * π * ⟪pos j, ξ⟫_ℝ : ℝ) * Complex.I)

private theorem continuous_finiteAmplitude {P : Type} (pos : P → E2)
    (w : Finset P) (m : P → ℂ) :
    Continuous (finiteAmplitude pos w m) := by
  unfold finiteAmplitude
  refine continuous_finsetSum w fun j _ => ?_
  fun_prop

private theorem continuous_sectionDensity {P : Type} (pos : P → E2)
    (u : ℝ) (w : Finset P) (m : P → ℂ) :
    Continuous (fun ξ => ‖finiteAmplitude pos w m ξ‖ ^ 2 / (u * w.card)) :=
  ((continuous_finiteAmplitude pos w m).norm.pow 2).div_const _

/-- Local finiteness holds for every finite window and every real normalization. -/
theorem sectionMeasure_locallyFinite {P : Type} (pos : P → E2)
    (u : ℝ) (w : Finset P) (m : P → ℂ) :
    IsLocallyFiniteMeasure (sectionMeasure pos u w m) := by
  unfold sectionMeasure
  exact IsLocallyFiniteMeasure.withDensity_ofReal (μ := volume)
    (continuous_sectionDensity pos u w m)

private theorem scalarSpace_norm_sq (g : ScalarSpace) :
    ‖g‖ ^ 2 = ∫ ξ, ‖g ξ‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) g, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) g g)]
  simp only [inner_self_eq_norm_sq]

/-- The finite test identity follows by multiplying the Fourier amplitude
by the square root of the normalized test and passing to L². -/
theorem finite_testNorm {P : Type} (pos : P → E2) {u : ℝ} (hu : 0 < u)
    (w : Finset P) (hw : w.Nonempty) (f : E2 → ℝ) (hc : Continuous f)
    (hs : HasCompactSupport f) (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ L : (P → ℂ) →ₗ[ℂ] ScalarSpace, ∀ m,
      (∫ ξ, f ξ ∂sectionMeasure pos u w m) = ‖L m‖ ^ 2 := by
  let d : ℝ := u * w.card
  have hd : 0 < d := mul_pos hu (Nat.cast_pos.mpr hw.card_pos)
  let g : (P → ℂ) → E2 → ℂ := fun m ξ =>
    finiteAmplitude pos w m ξ * (Real.sqrt (f ξ / d) : ℂ)
  have hmem (m : P → ℂ) : MemLp (g m) 2 volume := by
    have hcont : Continuous (g m) :=
      (continuous_finiteAmplitude pos w m).mul
        (Complex.continuous_ofReal.comp (hc.div_const d).sqrt)
    apply hcont.memLp_of_hasCompactSupport
    refine HasCompactSupport.intro hs.isCompact ?_
    intro ξ hξ
    simp [g, image_eq_zero_of_notMem_tsupport hξ]
  let L : (P → ℂ) →ₗ[ℂ] ScalarSpace :=
    { toFun := fun m => (hmem m).toLp (g m)
      map_add' := by
        intro m n
        refine (MemLp.toLp_congr (hmem (m + n)) ((hmem m).add (hmem n)) ?_).trans
          (MemLp.toLp_add (hmem m) (hmem n))
        refine Eventually.of_forall fun ξ => ?_
        simp only [g, finiteAmplitude, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c m
        refine (MemLp.toLp_congr (hmem (c • m)) ((hmem m).const_smul c) ?_).trans
          (MemLp.toLp_const_smul c (hmem m))
        refine Eventually.of_forall fun ξ => ?_
        simp only [g, finiteAmplitude, Pi.smul_apply, smul_eq_mul, mul_assoc,
          ← Finset.mul_sum] }
  refine ⟨L, fun m => ?_⟩
  let ρ : E2 → ℝ := fun ξ => ‖finiteAmplitude pos w m ξ‖ ^ 2 / d
  have hρ : Continuous ρ := continuous_sectionDensity pos u w m
  have hρ0 (ξ : E2) : 0 ≤ ρ ξ := div_nonneg (sq_nonneg _) hd.le
  have hLm : (L m : E2 → ℂ) =ᵐ[volume] g m := (hmem m).coeFn_toLp
  change (∫ ξ, f ξ ∂volume.withDensity (fun ξ => ENNReal.ofReal (ρ ξ))) =
    ‖L m‖ ^ 2
  rw [integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), scalarSpace_norm_sq]
  apply integral_congr_ae
  filter_upwards [hLm] with ξ hξ
  rw [hξ, ENNReal.toReal_ofReal (hρ0 ξ), smul_eq_mul]
  dsimp only [g, ρ]
  rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (div_nonneg (hf ξ).1 hd.le)]
  ring

end MarkTests
end Layers
