-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.StationaryForm
public import FourierGaps.KernelCoercivity

/-!
# The displacement inequality for stationary Hilbert fields
Version 1.00. The lower bound is uniform both in the field and in the reciprocal parameter.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter
open scoped InnerProductSpace Topology Classical

theorem avgBall_lost (v : checkerGroup) :
    Tendsto (fun n => lost (avgBall n) v) atTop (𝓝 0) := by
  refine (avgBall_boundary v).congr fun n => ?_
  unfold lost
  refine congrArg (fun A : Finset checkerGroup => (A.card : ℝ) / (avgBall n).card) ?_
  ext x
  simp

theorem stationary_kernel :
    ∃ c : ℝ, 0 < c ∧ ∀ T ≥ T₀, ∀ {H : Type} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] (V : Field4 checkerGroup H),
      StationaryMoments checkerGroup H V →
      c * (∑ v ∈ roots4, ∑ i, ‖displacement V 0 v i‖ ^ 2) ≤ rowForm (kernelForm T) V 0 := by
  obtain ⟨c, hc, h⟩ := finite_kernel_coercive
  refine ⟨c, hc, ?_⟩
  intro T ht H _ _ V hV
  have he := (h T ht).stationary (excess_summable ht c) avgBall avgBall_nonempty
    avgBall_lost V hV
  have hs : Summable fun v => quad4 (kernelForm T v) (displacement V 0 v) := by
    apply (kernelForm_summable ht).bounded (fun v => displacement V 0 v)
      (fun i => ‖V 0 i‖ + ‖V 0 i‖)
    intro v i
    rw [displacement, Pi.sub_apply, zero_add]
    exact (norm_sub_le _ _).trans_eq (by rw [hV.norm v i])
  rw [excess_rows T c V 0 hs] at he
  exact sub_nonneg.mp he

theorem avgBall_symmetric (n : ℕ) (x : checkerGroup) : -x ∈ avgBall n ↔ x ∈ avgBall n := by
  rw [mem_avgBall, mem_avgBall, AddSubgroup.coe_neg, norm_neg]

theorem stationary_averages {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : checkerGroup → H ≃ₗᵢ[ℝ] H)
    (ht : ∀ x y u, T (x + y) u = T x (T y u))
    (V : Field4 checkerGroup H) (h : SecondCovariant T V) (n : ℕ) :
    StationaryMoments checkerGroup H (stationarize (avgBall n) V) := by
  intro x y z i j
  have he := h.stationary _ (avgBall_nonempty n) (avgBall_symmetric n)
  rw [he (x + z), he (y + z), add_comm x z, add_comm y z, ht, ht,
    LinearIsometryEquiv.inner_map_map, ← he x, ← he y]

end FourierGaps
