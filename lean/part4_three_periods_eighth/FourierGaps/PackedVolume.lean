-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.DualOrthogonality
public import FourierGaps.Rectangular

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory
open scoped Classical ENNReal

private theorem packed_box_measure (a : E4) (s : ℝ) (S : Set E4)
    (hS : S = {x : E4 | ∀ i, a i < x i ∧ x i < a i + s}) :
    MeasurableSet S ∧ volume S = (ENNReal.ofReal s) ^ 4 := by
  let C : Set (Fin 4 → ℝ) :=
    Set.univ.pi (fun i : Fin 4 => Set.Ioo (a i) (a i + s))
  have hC : MeasurableSet C :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hpre : S = (fun x : E4 => WithLp.ofLp x) ⁻¹' C := by
    rw [hS]
    ext x
    constructor
    · intro hx i _
      exact hx i
    · intro hx i
      exact hx i (Set.mem_univ i)
  rw [hpre]
  refine ⟨(PiLp.volume_preserving_ofLp (Fin 4)).measurable hC, ?_⟩
  calc
    _ = volume C :=
      (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
        hC.nullMeasurableSet
    _ = (ENNReal.ofReal s) ^ 4 := by
      unfold C
      rw [Real.volume_pi_Ioo]
      simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]

set_option maxHeartbeats 600000 in
/-- The complement of a finite disjoint family of equal open boxes in
the period cell has normalized mass given by the uncovered volume. -/
theorem packed_volume {Y : Config} (P : Presentation Y) {ι : Type} [Fintype ι]
    (u : ι → E4) (s : ℝ) (hs : 0 < s)
    (B : ι → Set E4)
    (hB : ∀ j, B j = {x : E4 | ∀ i, u j i < x i ∧ x i < u j i + s})
    (hsub : ∀ j, B j ⊆ latticeFundDomain P.basis)
    (hd : Pairwise (Function.onFun Disjoint B)) :
    ∃ q : E4 → ℝ, (∀ t, 0 ≤ q t) ∧ Integrable q P.law ∧
      (∫ t, q t ∂P.law) = 1 - (Fintype.card ι : ℝ) * s ^ 4 /
        volume.real (latticeFundDomain P.basis) ∧
      ∀ t, q t < 1 → ∃ j, t ∈ B j := by
  let D : Set E4 := latticeFundDomain P.basis
  let U : Set E4 := ⋃ j, B j
  have hbox (j : ι) :
      MeasurableSet (B j) ∧ volume (B j) = (ENNReal.ofReal s) ^ 4 :=
    packed_box_measure (u j) s (B j) (hB j)
  have hBm (j : ι) : MeasurableSet (B j) := (hbox j).1
  have hBv (j : ι) : volume (B j) = (ENNReal.ofReal s) ^ 4 :=
    (hbox j).2
  have hUm : MeasurableSet U := MeasurableSet.iUnion hBm
  have hUD : U ⊆ D := Set.iUnion_subset hsub
  have hvol : volume U =
      (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal s) ^ 4 := by
    unfold U
    rw [measure_iUnion hd hBm, tsum_fintype]
    simp only [hBv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlaw : P.law U = (volume D)⁻¹ * volume U := by
    change (volume D)⁻¹ * (volume.restrict D) U = _
    rw [Measure.restrict_apply hUm, Set.inter_eq_self_of_subset_left hUD]
  have hmass : P.law.real U =
      (Fintype.card ι : ℝ) * s ^ 4 / volume.real D := by
    change (P.law U).toReal =
      (Fintype.card ι : ℝ) * s ^ 4 / (volume D).toReal
    rw [hlaw, hvol, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hs.le, div_eq_mul_inv, mul_comm]
  have huniv : P.law.real Set.univ = 1 := by
    rw [Measure.real_def, law_univ P, ENNReal.toReal_one]
  let q : E4 → ℝ :=
    fun t => 1 - U.indicator (fun _ : E4 => (1 : ℝ)) t
  have hone : Integrable (fun _ : E4 => (1 : ℝ)) P.law :=
    integrable_const (1 : ℝ)
  have hind : Integrable (U.indicator (fun _ : E4 => (1 : ℝ))) P.law :=
    hone.indicator hUm
  refine ⟨q, ?_, hone.sub hind, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ U
    · simp [q, Set.indicator_of_mem ht]
    · simp [q, Set.indicator_of_notMem ht]
  · dsimp only [q]
    rw [integral_sub hone hind, integral_indicator hUm, setIntegral_const,
      integral_const, huniv, hmass, one_smul, smul_eq_mul, mul_one]
  · intro t ht
    have htU : t ∈ U := by
      by_contra hout
      simp [q, Set.indicator_of_notMem hout] at ht
    exact Set.mem_iUnion.mp htU

end FourierGaps
