-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical InnerProductSpace

private theorem measurement_grid_inner (j : Fin 4) (v : E4) :
    ⟪gridBasis j, v⟫_ℝ = v j := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp [gridBasis]
  · intro i _ hij
    simp [gridBasis, Matrix.one_apply, hij]
  · simp

theorem Measurement.skew_cancel (a : Measurement) (x : L) (c : E4)
    (B : E4 →ₗ[ℝ] E4) (hB : ∀ u v : E4, ⟪B u,v⟫_ℝ + ⟪u,B v⟫_ℝ = 0) (f : L → E4) :
    a.read (movedField (fun v i => (f v + (c + B v.val)) i) x) =
      a.read (movedField (fun v i => f v i) x) := by
  let V : Field4 L ℝ := movedField (fun v i => f v i) x
  let W : Field4 L ℝ := movedField (fun v i => (c + B v.val) i) x
  have hadd : a.read (V + W) = a.read V + a.read W := by
    cases a <;> simp only [Measurement.read, map_add]
  change a.read (V + W) = a.read V
  rw [hadd]
  suffices hz : a.read W = 0 by rw [hz, add_zero]
  have hW (v : L) (i : Fin 4) :
      W v i = (c + B x.val) i + B v.val i := by
    change (c + B (v.val + x.val)) i = _
    simp only [map_add, PiLp.add_apply]
    abel
  have hzero : (0 : L).val = (0 : E4) := rfl
  have hself (u : E4) : ⟪u, B u⟫_ℝ = 0 := by
    have h := hB u u
    rw [real_inner_comm] at h
    linarith only [h]
  have hdiff (i j : Fin 4) :
      halfDiff ℝ plusEnd minusEnd i j W =
        ⟪gridBasis i, B (gridBasis j)⟫_ℝ := by
    rw [measurement_grid_inner]
    change (1 / 2 : ℝ) • (W (plusEnd j) i - W (minusEnd j) i) = _
    simp only [hW, plusEnd_val, minusEnd_val, map_add, map_sub,
      PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  cases a with
  | second u v i =>
    have huv : (u + v).val = u.val + v.val := rfl
    change W (u + v) i - W u i - (W v i - W 0 i) = 0
    simp only [hW, huv, hzero, map_add, map_zero, PiLp.add_apply, PiLp.zero_apply]
    abel
  | length v =>
    change (∑ i : Fin 4, v.val i • (W v i - W 0 i)) = 0
    simpa only [hW, hzero, map_zero, PiLp.zero_apply, add_zero, add_sub_cancel_left,
      smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, mul_comm] using hself v.val
  | diagonal i =>
    exact (hdiff i i).trans (hself (gridBasis i))
  | symmetric i j =>
    simp only [Measurement.read, LinearMap.add_apply, hdiff]
    rw [real_inner_comm]
    exact hB (gridBasis j) (gridBasis i)
  | midpoint j k i =>
    have hmean (r : Fin 4) :
        halfMean ℝ plusEnd minusEnd r i W =
          (c + B x.val) i + B (gridBasis 0) i := by
      change (1 / 2 : ℝ) • (W (plusEnd r) i + W (minusEnd r) i) = _
      simp only [hW, plusEnd_val, minusEnd_val, map_add, map_sub,
        PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    simp only [Measurement.read, LinearMap.sub_apply, hmean, sub_self]

private theorem measurement_read_map (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : Measurement) (q : H →ₗ[ℝ] ℝ) (V : Field4 L H) :
    q (a.read V) = a.read (fun v i => q (V v i)) := by
  cases a <;>
    simp only [Measurement.read, mixedStep, longitudinal, halfDiff, halfMean, coordAt,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sub, map_smul, map_sum]

theorem Measurement.sample_read {X : Config} {θ : ℝ} (A : Atlas X θ) (P : Presentation X)
    (a : Measurement) (x : L) (p : Sample P) :
    (a.read (movedField (A.field P) x)) p =
      Atlas.amplitude P θ * a.read (movedField (fun v i => A.obs P p v i) x) := by
  let q : EuclideanSpace ℝ (Sample P) →ₗ[ℝ] ℝ :=
    { toFun := fun z => z p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let V : Field4 L ℝ := movedField (fun v i => A.obs P p v i) x
  change q (a.read (movedField (A.field P) x)) = Atlas.amplitude P θ • a.read V
  rw [measurement_read_map (EuclideanSpace ℝ (Sample P)) a q (movedField (A.field P) x)]
  change a.read (Atlas.amplitude P θ • V) = Atlas.amplitude P θ • a.read V
  cases a <;> simp only [Measurement.read, map_smul]

end FourierGaps
