-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Defs
public import FourierGaps.Assembly

/-!
# Section 6: Passage to Gaussian energies (Theorem 2)

Applies Theorem 2 of G (`FourierGaps.gap_reduction`) and rank-three lattice
compactness (`FourierGaps.compactFrames`, `FourierGaps.frame_limit`) to lift
the exact classification up to covolume `2√8` (`Theorem 1`) to the uniform
high-density Gaussian comparison with an absolute positive covolume margin `σ`
and small arbitrary occurrence displacements `ε`.
-/
@[expose] public section
noncomputable section
namespace HeightTransforms

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology

/-- Section 6 rank-three closure at covolume `2√8`: any translation-bounded
unit-gap vague limit of translates of half-density three-period configurations
with covolume `≤ 2√8 + 1 / (n + 1)` has three periods of covolume `≤ 2√8`. -/
theorem periodClosureEighth :
    ∀ (n : ℕ → ℕ) (X : ℕ → Config) (t : ℕ → E4) (Z : Config),
      Tendsto n atTop atTop → (∀ k, X k ∈ periodsEighth (step (n k))) →
      Config.Vague (fun k => (X k).translate (t k)) Z →
      Z.TranslationBounded → Z.UnitGap →
      ∃ u : ℝ, 0 < u ∧ 2 * u ≤ 2 * Real.sqrt 8 ∧ ThreePeriods Z u := by
  intro n X t Z hn hx hv _ hg
  have basis (k : ℕ) : ∃ b : Frame, LinearIndependent ℝ b ∧
      covol b ≤ 2 * Real.sqrt 8 + step (n k) ∧
      ∀ m, IsPeriod ((X k).translate (t k)) (shift b m) := by
    obtain ⟨u, _, hu, hp⟩ := (hx k).2
    obtain ⟨b, hi, he, hm⟩ := (threePeriods_iff_isPeriod _ _).mp hp
    exact ⟨b, hi, he.trans_le hu, fun m => (hm m).translate (t k)⟩
  choose b hi he hm using basis
  have hb (k : ℕ) : covol (b k) ≤ 2 * Real.sqrt 8 + 1 := by
    have hs : step (n k) ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    exact (he k).trans (add_le_add_right hs _)
  obtain ⟨s, B, hs, hB, hp, hl, ht⟩ := frame_limit compactFrames hv hg hi hb hm
  have hle : covol B ≤ 2 * Real.sqrt 8 := by
    have hr : Tendsto (fun k => 2 * Real.sqrt 8 + step (n (s k))) atTop (𝓝 (2 * Real.sqrt 8 + 0)) :=
      tendsto_const_nhds.add (step_zero.comp (hn.comp hs.tendsto_atTop))
    rw [add_zero] at hr
    exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun k => he (s k))
  refine ⟨covol B / 2, by positivity, by linarith, (threePeriods_iff_isPeriod _ _).mpr ?_⟩
  exact ⟨B, hB, by ring, fun m => period_of_limits _ _ _ (hv.comp hs.tendsto_atTop) (ht m)⟩

/-- **Theorem 2** deduced from **Theorem 1** via G Theorem 2 (`gap_reduction`)
and Section 6 lattice compactness. -/
theorem highDensityEighth_of_threePeriodsEighth (h1 : ThreePeriodsEighth) :
    HighDensityEighth := by
  intro hK
  have hl : GapLimits (fun k => periodsEighth (step k)) := by
    intro n X t Z hn hx hv hb hg
    obtain ⟨u, hu, hu', hp⟩ := periodClosureEighth n X t Z hn hx hv hb hg
    exact h1 hK Z u hu hu' hp hb hg
  obtain ⟨k, a, ha, hs⟩ :=
    stable_tail gap_reduction (C := fun i => periodsEighth (step i)) (fun _ _ hx => hx.1) hl
  exact ⟨step k, step_pos k, a, step k, ha, step_pos k, hs k le_rfl⟩

end HeightTransforms
