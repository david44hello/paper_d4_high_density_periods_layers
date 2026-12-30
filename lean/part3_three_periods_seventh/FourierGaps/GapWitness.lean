-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Definitions
public import D4GaussianOptimality.Proofs.AppendixQ_Kernel

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Filter FourierTransform
open scoped SchwartzMap Topology

/-- A cutoff vanishing outside an open ball has compact support contained
in the corresponding closed ball. -/
private theorem cutoff_support {F : Type} [Zero F] (f : E4 → F) (r : ℝ)
    (hz : ∀ x : E4, r ≤ ‖x‖ → f x = 0) :
    HasCompactSupport f ∧ tsupport f ⊆ Metric.closedBall (0 : E4) r := by
  have hs : tsupport f ⊆ Metric.closedBall (0 : E4) r := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    change f x ≠ 0 at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun hxr => hx (hz x hxr.le)
  refine ⟨?_, hs⟩
  rw [HasCompactSupport]
  exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) r)
    (isClosed_tsupport f) hs

/-- The unit gap forces the configuration to have at least one site. -/
theorem gap_site {X : Config} (h : X.UnitGap) : Nonempty X.Site := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := (1 / 4) ^ 2
      rOut := (1 / 2) ^ 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let f : 𝓢(E4, ℂ) := radialBumpSchwartz b
  have hf (x : E4) : f x = ((b (‖x‖ ^ 2) : ℝ) : ℂ) := rfl
  have hf0 : f 0 = 1 := by
    have hb0 : b 0 = 1 := by
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_self]
      exact b.rIn_pos.le
    simp [hf, hb0]
  have hz (x : E4) (hx : 1 / 2 ≤ ‖x‖) : f x = 0 := by
    rw [hf, Complex.ofReal_eq_zero]
    apply b.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖x‖)]
    change (1 / 2 : ℝ) ^ 2 ≤ ‖x‖ ^ 2
    exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hx 2
  obtain ⟨hc, hs⟩ := cutoff_support (f : E4 → ℂ) (1 / 2) hz
  have hball : tsupport f ⊆ Metric.ball (0 : E4) 1 := by
    intro x hx
    exact Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp (hs hx))
        (by norm_num : (1 / 2 : ℝ) < 1))
  have hsum := h f hc hball
  by_contra hempty
  have hzero : (fun i : X.Site => (𝓕 f) (X.pos i)) =
      (fun _ : X.Site => (0 : ℂ)) := by
    funext i
    exact (hempty ⟨i⟩).elim
  rw [hzero, hf0, mul_one] at hsum
  have hbad : (1 / 2 : ℂ) = 0 := hsum.unique hasSum_zero
  norm_num at hbad

/-- A site of the vague limit ensures that a fixed bounded window is
eventually nonempty along the sequence. -/
theorem Config.Vague.eventually_site {Y : ℕ → Config} {Z : Config}
    (hv : Config.Vague Y Z) (hne : Nonempty Z.Site) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, ((Y k).window r).Nonempty := by
  obtain ⟨i₀⟩ := hne
  let r : ℝ := ‖Z.pos i₀‖ + 1
  have hi : ‖Z.pos i₀‖ < r := lt_add_of_pos_right _ zero_lt_one
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg (Z.pos i₀)) hi
  let f : E4 → ℝ := fun x => max (r - ‖x‖) 0
  have hcont : Continuous f := by
    unfold f
    exact (continuous_const.sub continuous_norm).max continuous_const
  have hz (x : E4) (hx : r ≤ ‖x‖) : f x = 0 :=
    max_eq_right (sub_nonpos.mpr hx)
  have hc : HasCompactSupport f := (cutoff_support f r hz).1
  have hsum (W : Config) :
      (∑' i : W.Site, f (W.pos i)) = ∑ i ∈ W.window r, f (W.pos i) := by
    refine tsum_eq_sum fun i hi' => ?_
    apply hz
    exact le_of_not_gt fun hlt => hi' (Config.mem_window.mpr hlt)
  have hpos : 0 < ∑' i : Z.Site, f (Z.pos i) := by
    rw [hsum Z]
    refine Finset.sum_pos ?_ ⟨i₀, Config.mem_window.mpr hi⟩
    intro i himem
    have hlt : ‖Z.pos i‖ < r := Config.mem_window.mp himem
    exact lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_left (r - ‖Z.pos i‖) 0)
  have hev : ∀ᶠ k in atTop, 0 < ∑' i : (Y k).Site, f ((Y k).pos i) :=
    (hv f hcont hc).eventually (Ioi_mem_nhds hpos)
  refine ⟨r, hr, hev.mono ?_⟩
  intro k hk
  rw [hsum (Y k)] at hk
  apply Finset.ne_empty_iff_nonempty.mp
  intro he
  rw [he, Finset.sum_empty] at hk
  exact (lt_irrefl (0 : ℝ)) hk

end FourierGaps
