-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LiftForm

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false
open scoped InnerProductSpace

theorem lift_radial_jet {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : Coeff4) (v : Fin 4 → ℝ) (a b : ℝ)
    (h : ∀ z : Fin 4 → ℝ, quad4 B z =
      a * (∑ i, (z i) ^ 2) + b * (∑ i, v i * z i) ^ 2)
    (u : Fin 4 → H) :
    quad4 B u = a * (∑ i, ‖u i‖ ^ 2) + b * ‖∑ i, v i • u i‖ ^ 2 := by
  let K : Submodule ℝ H := Submodule.span ℝ (Set.range u)
  let : FiniteDimensional ℝ K :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  let w : Fin 4 → K := fun i =>
    ⟨u i, Submodule.subset_span
      (show u i ∈ Set.range u from ⟨i, rfl⟩)⟩
  let e := stdOrthonormalBasis ℝ K
  have hnorm (x : K) : (∑ k, ⟪e k, x⟫_ℝ ^ 2) = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← e.sum_inner_mul_inner x x]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_two, real_inner_comm x (e k)]
  have htrace :
      (∑ k, ∑ i, ⟪e k, w i⟫_ℝ ^ 2) = ∑ i, ‖u i‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => hnorm (w i)
  have hsum : K.subtype (∑ i, v i • w i) = ∑ i, v i • u i := by
    calc
      _ = ∑ i, K.subtype (v i • w i) :=
        map_sum K.subtype (fun i => v i • w i) Finset.univ
      _ = ∑ i, v i • u i := rfl
  have hradial :
      (∑ k, (∑ i, v i * ⟪e k, w i⟫_ℝ) ^ 2) =
        ‖∑ i, v i • u i‖ ^ 2 := by
    calc
      _ = ∑ k, ⟪e k, ∑ i, v i • w i⟫_ℝ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [inner_sum, inner_smul_right]
      _ = ‖∑ i, v i • w i‖ ^ 2 := hnorm (∑ i, v i • w i)
      _ = ‖∑ i, v i • u i‖ ^ 2 :=
        congrArg (fun x : H => ‖x‖ ^ 2) hsum
  calc
    quad4 B u = quad4 B w := rfl
    _ = ∑ k, quad4 B (fun i => ⟪e k, w i⟫_ℝ) :=
      quad4_coordinates e B w
    _ = ∑ k, (a * (∑ i, ⟪e k, w i⟫_ℝ ^ 2) +
        b * (∑ i, v i * ⟪e k, w i⟫_ℝ) ^ 2) :=
      Finset.sum_congr rfl fun k _ => h (fun i => ⟪e k, w i⟫_ℝ)
    _ = a * (∑ i, ‖u i‖ ^ 2) + b * ‖∑ i, v i • u i‖ ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        htrace, hradial]

end FourierGaps
