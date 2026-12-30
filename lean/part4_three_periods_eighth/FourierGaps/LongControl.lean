-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.StrainForm

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem long_le_step (V : Field4 L H) (v : L) :
    longSq V v ≤ ‖v.val‖ ^ 2 * stepSq V v := by
  have he : longitudinal H v V =
      ∑ i : Fin 4, v.val i • displacement V 0 v i := by
    simp only [longitudinal, LinearMap.coe_mk, AddHom.coe_mk,
      displacement, zero_add, Pi.sub_apply]
  have h : ‖longitudinal H v V‖ ≤
      ∑ i : Fin 4, ‖v.val i‖ * ‖displacement V 0 v i‖ := by
    rw [he]
    simpa only [norm_smul] using
      (norm_sum_le (Finset.univ : Finset (Fin 4))
        (fun i => v.val i • displacement V 0 v i))
  rw [longSq, stepSq, EuclideanSpace.norm_sq_eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin 4 => ‖v.val i‖)
      (fun i : Fin 4 => ‖displacement V 0 v i‖))

private theorem long_root_norm_sq (v : L) (hv : v ∈ roots4) :
    ‖v.val‖ ^ 2 = 2 := by
  unfold roots4 at hv
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
  change ‖x.val‖ ^ 2 = 2
  simpa only [Nat.cast_one, mul_one] using
    (mem_d4Shell_iff.mp x.property).2

theorem longRoots_le (V : Field4 L H) :
    longRoots V ≤ 2 * ∑ v ∈ roots4, stepSq V v := by
  rw [longRoots, Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  simpa only [long_root_norm_sq v hv] using long_le_step V v

private theorem scalar_longitudinal_eq (A : Mat4) (v : L) :
    longitudinal ℝ v (fun x : L => fun i => (A.toEuclideanLin x.val) i) =
      ⟪v.val, A.toEuclideanLin v.val⟫_ℝ := by
  change (∑ i : Fin 4, v.val i •
    ((A.toEuclideanLin v.val) i - (A.toEuclideanLin (0 : E4)) i)) = _
  simp only [map_zero, PiLp.zero_apply, sub_zero, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    mul_comm]

theorem scalar_longRoots_le (A : Mat4) :
    longRoots (fun v : L => fun i => (A.toEuclideanLin v.val) i) ≤
      96 * frobNorm (symPart A) ^ 2 := by
  have hcard : roots4.card = 24 := by
    rw [roots4, Finset.card_map, Finset.card_attach, card_d4Shell_one]
  unfold longRoots
  calc
    _ ≤ ∑ _v ∈ roots4, (frobNorm (symPart A) * 2) ^ 2 := by
      refine Finset.sum_le_sum fun v hv => ?_
      rw [longSq, scalar_longitudinal_eq A v, ← symPart_inner A v.val,
        Real.norm_eq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      calc
        |⟪v.val, (symPart A).toEuclideanLin v.val⟫_ℝ| ≤
            ‖v.val‖ * ‖(symPart A).toEuclideanLin v.val‖ :=
          abs_real_inner_le_norm v.val ((symPart A).toEuclideanLin v.val)
        _ ≤ ‖v.val‖ * (frobNorm (symPart A) * ‖v.val‖) :=
          mul_le_mul_of_nonneg_left
            (norm_toEuclideanLin_le_q3 (symPart A) v.val) (norm_nonneg v.val)
        _ = frobNorm (symPart A) * ‖v.val‖ ^ 2 := by ring
        _ = frobNorm (symPart A) * 2 := by rw [long_root_norm_sq v hv]
    _ = 96 * frobNorm (symPart A) ^ 2 := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast
      ring

end FourierGaps
