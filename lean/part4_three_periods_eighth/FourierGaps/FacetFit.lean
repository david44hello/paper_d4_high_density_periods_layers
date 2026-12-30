-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.CrossRegion

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Matrix

theorem facet_fit (s : Fin 4 → Bool) (v : Vertices)
    (hv : ∀ i b, ‖v i b - crossRef i b‖ ≤ 1 / 1000) :
    ∃ U : E4 ≃ₗ[ℝ] E4,
      (∀ i, U (v i (s i) - gridBasis 0) = crossRef i (s i) - gridBasis 0) ∧
      ∀ z : E4, ‖U z - z‖ ≤ 1 / 200 * ‖z‖ := by
  let ε : Bool → ℝ := fun b => if b then 1 else -1
  have hε (b : Bool) : ‖ε b‖ = 1 := by
    cases b <;> simp [ε]
  have hε₂ (b : Bool) : ε b * ε b = 1 := by
    cases b <;> simp [ε]
  have href (i : Fin 4) (b : Bool) :
      crossRef i b - gridBasis 0 = ε b • gridBasis i := by
    cases b <;>
      simp [crossRef, endPoint, plusEnd_val, minusEnd_val, ε]
  let d : Fin 4 → E4 := fun i =>
    ε (s i) • (v i (s i) - crossRef i (s i))
  have hd (i : Fin 4) : ‖d i‖ ≤ 1 / 1000 := by
    dsimp only [d]
    rw [norm_smul, hε, one_mul]
    exact hv i (s i)
  let T : E4 →ₗ[ℝ] E4 := LinearMap.id + (latticeMatrix d).toEuclideanLin
  have hT (z : E4) : T z = z + ∑ i : Fin 4, z i • d i := by
    change z + (latticeMatrix d).toEuclideanLin z = _
    rw [latticeMatrix_apply]
  have hbasis (i : Fin 4) : T (gridBasis i) = gridBasis i + d i := by
    rw [hT, Finset.sum_eq_single i]
    · simp [gridBasis, Matrix.one_apply]
    · intro j _ hji
      simp [gridBasis, Matrix.one_apply, hji]
    · simp
  have hfit (i : Fin 4) :
      T (crossRef i (s i) - gridBasis 0) = v i (s i) - gridBasis 0 := by
    have hcancel : ε (s i) • d i = v i (s i) - crossRef i (s i) := by
      dsimp only [d]
      rw [smul_smul, hε₂, one_smul]
    rw [href i (s i), map_smul, hbasis i, smul_add,
      ← href i (s i), hcancel]
    abel
  have hnear (z : E4) : ‖T z - z‖ ≤ 4 / 1000 * ‖z‖ := by
    rw [hT, add_sub_cancel_left]
    calc
      _ ≤ ∑ i : Fin 4, ‖z i • d i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 4, ‖z‖ * (1 / 1000 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le z i) (hd i)
          (norm_nonneg (d i)) (norm_nonneg z)
      _ = 4 / 1000 * ‖z‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hinj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro z hz
    have h := hnear z
    rw [hz, zero_sub, norm_neg] at h
    exact norm_eq_zero.mp (by linarith only [h, norm_nonneg z])
  let F : E4 ≃ₗ[ℝ] E4 :=
    LinearEquiv.ofBijective T ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨F.symm, ?_, ?_⟩
  · intro i
    rw [← hfit i]
    exact F.symm_apply_apply (crossRef i (s i) - gridBasis 0)
  · intro z
    have hz : T (F.symm z) = z := F.apply_symm_apply z
    have h := hnear (F.symm z)
    rw [hz, norm_sub_rev] at h
    have htri : ‖F.symm z‖ ≤ ‖F.symm z - z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (F.symm z - z) z
    linarith only [h, htri, norm_nonneg z]

end FourierGaps
