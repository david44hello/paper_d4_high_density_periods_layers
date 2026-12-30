-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Common
public import Layers.Shared

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical

/-- Convergent squared lengths give bounded reciprocal witnesses.
A convergent subsequence of those witnesses supplies the limiting label. -/
theorem hasSq_limit {f : ℕ → Frame2} {b : Frame2}
    {x : ℕ → ℝ} {r : ℝ}
    (hf : Tendsto f atTop (𝓝 b))
    (hi : ∀ n, LinearIndependent ℝ (f n))
    (hr : 0 < r) (hx : ∀ n, HasSq (f n) (x n))
    (ht : Tendsto x atTop (𝓝 r)) :
    HasSq b r := by
  unfold HasSq at hx
  choose v hv using hx
  have hball : ∀ᶠ n in atTop, v n ∈ Metric.closedBall (0 : E2) (√(r + 1)) := by
    filter_upwards [ht.eventually_lt_const (show r < r + 1 by linarith)] with n hn
    rw [Metric.mem_closedBall, dist_zero_right,
      Real.le_sqrt (norm_nonneg (v n)) (show 0 ≤ r + 1 by positivity), (hv n).2]
    exact hn.le
  obtain ⟨a, _, k, hk, ha⟩ :=
    (isCompact_closedBall (0 : E2) (√(r + 1))).tendsto_subseq' hball.frequently
  have hsub := hk.tendsto_atTop
  refine ⟨a, label_limit (hf.comp hsub) ha (fun n => hi (k n))
    (Eventually.of_forall fun n => (hv (k n)).1), ?_⟩
  apply tendsto_nhds_unique (ha.norm.pow 2)
  exact (ht.comp hsub).congr fun n => (hv (k n)).2.symm

/-- The tagged endpoint argument of Section 9.
Rebasing preserves reciprocal membership, and compactness of the
bounded witnesses recovers the prescribed squared length. -/
theorem tagged_compactness (hC : TaggedBasisCompactness) : TaggedCompactness := by
  intro X hX D hA s x r hr hx ht
  obtain ⟨k, t, Y, E, hk, hv, hY, hE, i, b, hi, hb, hf⟩ :=
    hC hX D hA s
  refine ⟨t, Y, E, hv, hY, hE, i, ?_⟩
  refine hasSq_limit hf hi hr ?_ (ht.comp hk.tendsto_atTop)
  intro n
  obtain ⟨a, ha, he⟩ := hx (k n)
  exact ⟨a, ⟨label_of_same (hb n).symm ha.1, ha.2⟩, he⟩

end Layers
