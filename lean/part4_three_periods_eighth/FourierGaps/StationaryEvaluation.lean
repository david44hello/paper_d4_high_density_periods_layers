-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservableCell
public import FourierGaps.CrossGeometry
public import FourierGaps.FormIdentities
public import FourierGaps.LongControl
public import FourierGaps.StationaryReflection

/-!
# Evaluation on stationary displacements
Version 1.00. A single cell contributes twenty-four root increments, and its
mean determinant correction vanishes by opposite-vertex symmetry.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem stationary_cell (V : Field4 L H) (hs : StationaryMoments L H V)
    (z : ℝ) (hz : ∀ v ∈ D4Roots, stepSq V (latticePoint v) = z) :
    observeD plusEnd minusEnd V = 24 * z := by
  have h0 : e₂ H (cellG (V ∘ plusEnd) (V ∘ minusEnd)) = 0 :=
    stationary_e₂ L H V hs plusEnd minusEnd opposite_ends
  have he (x y : L) (h : (x - y).val ∈ D4Roots) :
      (∑ i, ‖V x i - V y i‖ ^ 2) = z := by
    have hh := hz _ h
    rw [latticePoint_coe, stepSq] at hh
    simp only [displacement, zero_add, Pi.sub_apply] at hh
    exact (Finset.sum_congr rfl (fun i _ => stationary_distance_sq V hs x y i)).trans hh
  rw [observeD, cellD, h0, mul_zero, sub_zero, cellEdges]
  trans ∑ j : Fin 4, ∑ _k ∈ Finset.univ.filter (fun k : Fin 4 => j < k), (z + z + z + z)
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h₁, h₂, h₃, h₄⟩ := cell_roots j k (Finset.mem_filter.mp hk).2
    simp only [Function.comp_apply, Finset.sum_add_distrib]
    rw [he _ _ h₁, he _ _ h₂, he _ _ h₃, he _ _ h₄]
  · simp only [Finset.sum_filter, Fin.sum_univ_four]
    simp +decide
    ring

theorem stationary_evaluation :
    ∃ c : ℝ, 0 < c ∧ ∀ T ≥ T₀, ∀ {H : Type} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] (V : Field4 L H),
      StationaryMoments L H V → RootSymmetry V →
      c * longRoots V ≤ strainForm T V (observeD plusEnd minusEnd V) := by
  obtain ⟨c, hc, h⟩ := stationary_kernel
  refine ⟨c / 2, half_pos hc, ?_⟩
  intro T ht H _ _ V hs hi
  obtain ⟨z, hz⟩ := hi.2
  rw [stationary_cell V hs z hz, rowForm_stationary ht V hs z
    (stationary_reflection V hs hi.1 z hz)]
  have hl := longRoots_le V
  unfold stepSq at hl
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hl hc.le]) (h T ht V hs)

end FourierGaps
