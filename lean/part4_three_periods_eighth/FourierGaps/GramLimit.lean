-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

noncomputable section

namespace FourierGaps

set_option autoImplicit false

open scoped InnerProductSpace Classical

-- Completion identifies vectors at distance zero and preserves inner products.
private theorem gram_completion {I E : Type} [AddCommGroup E] [Module ℝ E]
    (K : I → I → ℝ) (c : PreInnerProductSpace.Core ℝ E) (e : I → E)
    (he : ∀ i j, c.inner (e i) (e j) = K i j) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (V : I → H), ∀ i j, ⟪V i,V j⟫_ℝ = K i j := by
  let : SeminormedAddCommGroup E :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ) (F := E) (c := c)
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore c
  refine ⟨UniformSpace.Completion E, inferInstance, inferInstance, inferInstance,
    fun i => (e i : UniformSpace.Completion E), ?_⟩
  intro i j
  exact (UniformSpace.Completion.inner_coe (𝕜 := ℝ) (e i) (e j)).trans (he i j)

theorem gram_realization {I : Type} (K : I → I → ℝ)
    (hs : ∀ i j, K i j = K j i)
    (hp : ∀ (s : Finset I) (a : I → ℝ), 0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * K i j) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (V : I → H), ∀ i j, ⟪V i,V j⟫_ℝ = K i j := by
  -- Extend the kernel to finite formal linear combinations.
  let L (y : I →₀ ℝ) : (I →₀ ℝ) →ₗ[ℝ] ℝ :=
    Finsupp.linearCombination ℝ
      (fun i : I => Finsupp.linearCombination ℝ (K i) y)
  have hsum (x y : I →₀ ℝ) :
      L y x = ∑ i ∈ x.support, ∑ j ∈ y.support, x i * y j * K i j := by
    simp only [L, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
  have hsym (x y : I →₀ ℝ) : L x y = L y x := by
    rw [hsum y x, hsum x y, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i, mul_comm (y j) (x i)]
  have hpos (x : I →₀ ℝ) : 0 ≤ L x x := by
    rw [hsum x x]
    exact hp x.support (fun i => x i)
  let c : PreInnerProductSpace.Core ℝ (I →₀ ℝ) :=
    { inner := fun x y => L y x
      conj_inner_symm := by
        intro x y
        change L x y = L y x
        exact hsym x y
      re_inner_nonneg := by
        intro x
        change 0 ≤ L x x
        exact hpos x
      add_left := by
        intro x y z
        change L z (x + y) = L z x + L z y
        exact (L z).map_add x y
      smul_left := by
        intro x y r
        change L y (r • x) = r • L y x
        exact (L y).map_smul r x }
  -- The coordinate vectors recover the original kernel.
  refine gram_completion K c (fun i : I => Finsupp.single i (1 : ℝ)) ?_
  intro i j
  change L (Finsupp.single j 1) (Finsupp.single i 1) = K i j
  simp only [L, Finsupp.linearCombination_single, one_smul]

end FourierGaps
