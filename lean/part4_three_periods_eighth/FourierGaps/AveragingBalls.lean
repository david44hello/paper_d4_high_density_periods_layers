-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Counting
public import D4GaussianOptimality.Proofs.AppendixQ_Kernel

/-!
# Averaging over the checkerboard
Version 1.00. The fraction lost under any fixed translation tends to zero.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter
open scoped Topology Classical

def checkerGroup : AddSubgroup E4 where
  carrier := D4
  add_mem' := d4_add_mem
  zero_mem' := d4_zero_mem
  neg_mem' := d4_neg_mem

def avgBall (n : ℕ) : Finset checkerGroup := checkerboard.window ((n : ℝ) + 1)

theorem mem_avgBall (n : ℕ) (x : checkerGroup) :
    x ∈ avgBall n ↔ ‖x.val‖ < (n : ℝ) + 1 := Config.mem_window (X := checkerboard)

theorem avgBall_nonempty (n : ℕ) : (avgBall n).Nonempty := by
  refine ⟨0, (mem_avgBall _ _).mpr ?_⟩
  change ‖(0 : E4)‖ < _
  rw [norm_zero]
  positivity

theorem avgBall_boundary (y : checkerGroup) :
    Tendsto (fun n => (((avgBall n).filter fun x => x + y ∉ avgBall n).card : ℝ) /
      (avgBall n).card) atTop (𝓝 0) := by
  let r (n : ℕ) := (n : ℝ) + 1
  have hr : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop
  let B (n : ℕ) : Finset checkerGroup := checkerboard.window (r n - ‖y.val‖)
  have ht : Tendsto (fun n => (B n).card / ((avgBall n).card : ℝ)) atTop (𝓝 1) :=
    (checkerboard_density.count_ratio ‖y.val‖).comp hr
  have hu := ht.const_sub 1
  rw [sub_self] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => by positivity) ?_
  intro n
  let F := (avgBall n).filter fun x => x + y ∉ avgBall n
  have hB (x : checkerGroup) (hx : x ∈ B n) : ‖x.val‖ < r n - ‖y.val‖ :=
    (Config.mem_window (X := checkerboard)).mp hx
  have hs : B n ⊆ avgBall n := fun x hx =>
    (mem_avgBall _ _).mpr ((hB x hx).trans_le (sub_le_self _ (norm_nonneg _)))
  have hd : Disjoint F (B n) := by
    apply Finset.disjoint_left.mpr
    intro x hxf hxb
    exact (Finset.mem_filter.mp hxf).2 ((mem_avgBall _ _).mpr
      ((norm_add_le x.val y.val).trans_lt (lt_sub_iff_add_lt.mp (hB x hxb))))
  have hcard : F.card + (B n).card ≤ (avgBall n).card := by
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hs)
  have hp : 0 < ((avgBall n).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (avgBall_nonempty n)
  rw [le_sub_iff_add_le, ← add_div, div_le_one hp]
  exact_mod_cast hcard

end FourierGaps
