-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CrossRegion
public import FourierGaps.ObservationData
public import FourierGaps.SampleMean
public import FourierGaps.EdgeTrace
public import FourierGaps.EdgeChange
public import FourierGaps.SampleSymmetry
public import FourierGaps.RootFace

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

private theorem mean_cell_pair_sum (z : ℝ) :
    (∑ j : Fin 4, ∑ _k ∈ Finset.univ.filter (fun k : Fin 4 => j < k),
      4 * z) = 24 * z := by
  simp only [Finset.sum_filter, Fin.sum_univ_four]
  simp +decide
  ring

private theorem mean_cell_four (a b c d r B : ℝ)
    (ha : |a - r| ≤ B) (hb : |b - r| ≤ B)
    (hc : |c - r| ≤ B) (hd : |d - r| ≤ B) :
    |a + b + c + d - 4 * r| ≤ 4 * B := by
  rw [abs_le] at ha hb hc hd ⊢
  constructor
  · linarith only [ha.1, hb.1, hc.1, hd.1]
  · linarith only [ha.2, hb.2, hc.2, hd.2]

theorem Atlas.cell_average {X : Config} {θ : ℝ} {A : Atlas X θ} {P : Presentation X}
    (ha : A.Periodic P) (hd : X.HalfDensity) :
    |expectation P (fun p => cellDelta (A.obs P p)) - 24 * A.changeSq P (plusEnd 1)| ≤
      10 ^ 72 * (θ * P.strain θ + P.badMass θ) := by
  let B : ℝ := 10 ^ 63 * 2 ^ 12 * (θ * P.strain θ + P.badMass θ)
  have hcost : 0 ≤ θ * P.strain θ + P.badMass θ :=
    add_nonneg (mul_nonneg A.pos.le (P.strain_nonneg θ)) (P.badMass_nonneg θ)
  have hmean (u v : L) :
      expectation P (fun p => edgeDelta (A.obs P p) u v) =
        A.edgeChange P u v := rfl
  have hedge (u v : L) (hu : ‖u.val‖ ≤ 2) (hv : ‖v.val‖ ≤ 2)
      (hroot : (u - v).val ∈ D4Roots) :
      |A.edgeChange P u v - A.changeSq P (plusEnd 1)| ≤ B := by
    have he := A.data_roots P (u - v).val hroot
    change A.changeSq P (latticePoint (u - v).val) =
      A.changeSq P (plusEnd 1) at he
    rw [latticePoint_coe (u - v)] at he
    rw [← he]
    exact Atlas.edge_change (R := 2) ha hd (by norm_num) u v hu hv
      (root_small (u - v) hroot)
  calc
    _ ≤ 24 * B := by
      simp only [cellDelta, expectation_sum (ι := Fin 4) P, expectation_add P, hmean]
      rw [← mean_cell_pair_sum (A.changeSq P (plusEnd 1)),
        ← mean_cell_pair_sum B, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨hpp, hpm, hmp, hmm⟩ :=
        cell_roots j k (Finset.mem_filter.mp hk).2
      apply mean_cell_four
      · exact hedge (plusEnd j) (plusEnd k)
          (endpoint_small j true) (endpoint_small k true) hpp
      · exact hedge (plusEnd j) (minusEnd k)
          (endpoint_small j true) (endpoint_small k false) hpm
      · exact hedge (minusEnd j) (plusEnd k)
          (endpoint_small j false) (endpoint_small k true) hmp
      · exact hedge (minusEnd j) (minusEnd k)
          (endpoint_small j false) (endpoint_small k false) hmm
    _ = (24 * (10 ^ 63 * 2 ^ 12)) * (θ * P.strain θ + P.badMass θ) := by
      unfold B
      rw [← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hcost

end FourierGaps
