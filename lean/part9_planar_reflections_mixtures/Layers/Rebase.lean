-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Common

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical

private theorem rebase_frame (T : E2 →L[ℝ] E2) {u v : Frame2}
    (hu : LinearIndependent ℝ u) (hl : Lattice2 u = T '' Lattice2 v) :
    ∃ w : Frame2, LinearIndependent ℝ w ∧ Lattice2 w = Lattice2 v ∧
      ∀ i, T (w i) = u i := by
  have hpre (i : Fin 2) : ∃ x : E2, T x = u i := by
    have hm : u i ∈ Lattice2 u := by
      fin_cases i
      · exact ⟨![1, 0], by simp [shift2]⟩
      · exact ⟨![0, 1], by simp [shift2]⟩
    rw [hl] at hm
    obtain ⟨x, _, hx⟩ := hm
    exact ⟨x, hx⟩
  choose w hw using hpre
  have hwi : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hu c ?_
    simpa only [map_sum, map_smul, hw, map_zero] using congrArg T hc
  have hinj : Function.Injective T := by
    change Function.Injective T.toLinearMap
    rw [LinearMap.injective_iff_surjective]
    let B : Module.Basis (Fin 2) ℝ E2 :=
      basisOfLinearIndependentOfCardEqFinrank hu (by simp [finrank_euclideanSpace])
    have hB (i : Fin 2) : B i = u i := by simp [B]
    intro x
    refine ⟨∑ i, B.repr x i • w i, ?_⟩
    change T (∑ i, B.repr x i • w i) = x
    simpa only [map_sum, map_smul, hw, hB] using B.sum_repr x
  have hshift (z : Fin 2 → ℤ) : T (shift2 w z) = shift2 u z := by
    simp only [shift2, map_add, map_smul, hw]
  refine ⟨w, hwi, Set.Subset.antisymm ?_ ?_, hw⟩
  · rintro _ ⟨z, rfl⟩
    have hm : shift2 u z ∈ Lattice2 u := ⟨z, rfl⟩
    rw [hl] at hm
    obtain ⟨x, hx, hTx⟩ := hm
    rw [hinj ((hshift z).trans hTx.symm)]
    exact hx
  · intro x hx
    have hm : T x ∈ Lattice2 u := by
      rw [hl]
      exact ⟨x, hx, rfl⟩
    obtain ⟨z, hz⟩ := hm
    exact ⟨z, hinj ((hshift z).trans hz)⟩

theorem rebase_tendsto {X : ℕ → Config} {ε : ℕ → ℝ}
    (P : ∀ n, Original (X n) (ε n))
    (j : ∀ n, (P n).layers.Layer) (f : ℕ → Frame2) (b : Frame2)
    (he : Tendsto ε atTop (𝓝 0)) (hf : Tendsto f atTop (𝓝 b))
    (hi : ∀ n, LinearIndependent ℝ (f n))
    (hr : ∀ n, Lattice2 (f n) = Lattice2 ((P n).layers.basis (j n))) :
    ∃ g : ℕ → Frame2, (∀ n, LinearIndependent ℝ (g n)) ∧
      (∀ n, Lattice2 (g n) = Lattice2 ((P n).base (j n))) ∧
      Tendsto g atTop (𝓝 b) := by
  choose T hT hL using fun n : ℕ => (P n).change (j n)
  choose g hgi hgl hg using fun n : ℕ =>
    rebase_frame (T n) (hi n) ((hr n).trans (hL n))
  refine ⟨g, hgi, hgl, tendsto_pi_nhds.mpr ?_⟩
  intro i
  have hfi : Tendsto (fun n => f n i) atTop (𝓝 (b i)) :=
    tendsto_pi_nhds.mp hf i
  have hbound : Tendsto
      (fun n => ε n * (2 * ‖f n i‖) + dist (f n i) (b i))
      atTop (𝓝 (0 * (2 * ‖b i‖) + 0)) :=
    (he.mul ((tendsto_const_nhds (x := (2 : ℝ))).mul hfi.norm)).add
      (tendsto_iff_dist_tendsto_zero.mp hfi)
  rw [zero_mul, add_zero] at hbound
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [he.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
    hbound.eventually_lt_const hδ] with n hn hδn
  have hε : 0 ≤ ε n := (norm_nonneg _).trans (hT n)
  have hd : dist (g n i) (f n i) ≤ ε n * ‖g n i‖ := by
    rw [dist_comm, dist_eq_norm, ← hg n i]
    exact ((T n - ContinuousLinearMap.id ℝ E2).le_opNorm (g n i)).trans
      (mul_le_mul_of_nonneg_right (hT n) (norm_nonneg _))
  have hnorm : ‖g n i‖ ≤ 2 * ‖f n i‖ := by
    have ht := dist_triangle (g n i) (f n i) (0 : E2)
    simp only [dist_zero_right] at ht
    linarith only [ht, hd, mul_le_mul_of_nonneg_right hn.le (norm_nonneg (g n i))]
  calc
    dist (g n i) (b i) ≤ dist (g n i) (f n i) + dist (f n i) (b i) :=
      dist_triangle _ _ _
    _ ≤ ε n * (2 * ‖f n i‖) + dist (f n i) (b i) :=
      add_le_add (hd.trans (mul_le_mul_of_nonneg_left hnorm hε)) le_rfl
    _ < δ := hδn

end Layers
