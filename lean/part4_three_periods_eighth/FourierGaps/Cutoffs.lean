-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Expansions

/-!
# A countable family of probes
Version 1.00. A plateau on each inner ball suffices for arbitrary compact frequency tests.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality MeasureTheory Filter Real FourierTransform
open scoped Topology SchwartzMap

def TestsInside (φ : ℕ → Probe) : Prop :=
  ∀ f : 𝓢(E4, ℂ), HasCompactSupport f → tsupport f ⊆ Metric.ball (0 : E4) 1 →
    ∃ i : ℕ, ∀ y : E4, f (-y) ≠ 0 → (φ i).test y = 1

private theorem plateau (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ φ : Probe, ∀ x : E4, ‖x‖ ≤ r → φ.test x = 1 := by
  let s := (1 + r) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hs : s < 1 := by dsimp [s]; linarith
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := r ^ 2
      rOut := s ^ 2
      rIn_pos := by positivity
      rIn_lt_rOut := by nlinarith }
  let f := radialBumpSchwartz b
  have hf (x : E4) : f x = ((b (‖x‖ ^ 2) : ℝ) : ℂ) := rfl
  have hsub : tsupport f ⊆ Metric.closedBall (0 : E4) s := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    change f x ≠ 0 at hx
    by_contra! he
    apply hx
    rw [hf, Complex.ofReal_eq_zero]
    apply b.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hr.trans hrs).le he.le 2
  have hc : HasCompactSupport f := IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : E4) s) (isClosed_tsupport f) hsub
  refine ⟨⟨f, hc, hsub.trans (Metric.closedBall_subset_ball hs)⟩, fun x hx => ?_⟩
  have he : b (‖x‖ ^ 2) = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  change f x = 1
  rw [hf, he, Complex.ofReal_one]

theorem tests_inside (ψ : Probe) : ∃ φ : ℕ → Probe, φ 0 = ψ ∧ TestsInside φ := by
  let r : ℕ → ℝ := fun n => 1 - step (n+1)
  have hr (n : ℕ) : 0 < r n := by
    unfold r step
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by simp; positivity))
  have hu (n : ℕ) : r n < 1 := sub_lt_self _ (step_pos _)
  choose φ hφ using fun n => plateau _ (hr n) (hu n)
  let P : ℕ → Probe := fun n => Nat.casesOn n ψ φ
  refine ⟨P, rfl, fun f hc hs => ?_⟩
  rcases (tsupport f).eq_empty_or_nonempty with h | h
  · exact ⟨0, fun y hy => False.elim (by
      have hm : -y ∈ tsupport f := subset_tsupport _ hy
      rw [h] at hm; exact hm)⟩
  obtain ⟨z, hz, hm⟩ := hc.isCompact.exists_isMaxOn h continuous_norm.continuousOn
  have hlt := hs hz
  rw [Metric.mem_ball, dist_zero_right] at hlt
  have ht : Tendsto (fun n => step (n+1)) atTop (𝓝 0) :=
    step_zero.comp (tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr hlt))).exists
  refine ⟨n + 1, fun y hy => hφ n y ?_⟩
  have hzy : ‖-y‖ ≤ ‖z‖ := hm (subset_tsupport _ hy)
  rw [norm_neg] at hzy
  unfold r
  linarith

theorem error_nonneg (φ : Probe) (Y : Config) : 0 ≤ φ.error Y := by
  apply integral_nonneg
  intro x
  positivity

theorem probe_error_vanish {Y : ℕ → Config} {φ : ℕ → Probe}
    (he : ∀ n, observed φ n (Y n) < step n) (i : ℕ) :
    Tendsto (fun n => (φ i).error (Y n)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds step_zero
  · exact Eventually.of_forall fun _ => error_nonneg _ _
  filter_upwards [eventually_ge_atTop i] with n hn
  exact (Finset.single_le_sum (f := fun j => (φ j).error (Y n))
    (fun j _ => error_nonneg _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (he n).le

end FourierGaps
