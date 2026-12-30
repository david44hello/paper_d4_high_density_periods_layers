-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThreePeriodsSeven.Defs
public import FourierGaps.PeriodLimit
public import FourierGaps.CompactFrame
public import FourierGaps.Applications

/-!
# Section 6: Passage to Gaussian energies (Theorem 2)
Version 1.00. Generalizes the three-period vague-limit closure to covolume `2√7`
and deduces Theorem 2 from Theorem 1 and **G** Theorem 2 (`GapReduction`).
-/
@[expose] public section
noncomputable section

namespace ThreePeriodsSeven

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology

/-- Three-period closure at the seventh-shell endpoint `2√7`: every translation-bounded
unit-gap vague limit of translates from `periods7 (step (n k))` with `n k → ∞` has a
three-period lattice of covolume `2u ≤ 2√7`. -/
theorem periodClosure_seven :
    ∀ (n : ℕ → ℕ) (X : ℕ → Config) (t : ℕ → E4) (Z : Config),
      Tendsto n atTop atTop → (∀ k, X k ∈ periods7 (step (n k))) →
      Config.Vague (fun k => (X k).translate (t k)) Z →
      Z.TranslationBounded → Z.UnitGap →
      ∃ u : ℝ, 0 < u ∧ 2 * u ≤ 2 * Real.sqrt 7 ∧ ThreePeriods Z u := by
  intro n X t Z hn hx hv _ hg
  have basis (k : ℕ) : ∃ b : Frame, LinearIndependent ℝ b ∧
      covol b ≤ 2 * Real.sqrt 7 + step (n k) ∧
      ∀ m, IsPeriod ((X k).translate (t k)) (shift b m) := by
    obtain ⟨u, _, hu, hp⟩ := (hx k).2
    obtain ⟨b, hi, he, hm⟩ := (threePeriods_iff_isPeriod _ _).mp hp
    exact ⟨b, hi, he.trans_le hu, fun m => (hm m).translate (t k)⟩
  choose b hi he hm using basis
  have hb (k : ℕ) : covol (b k) ≤ 2 * Real.sqrt 7 + 1 := by
    have hs : step (n k) ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    exact (he k).trans (add_le_add_right hs _)
  obtain ⟨s, B, hs, hB, hp, hl, ht⟩ := frame_limit compactFrames hv hg hi hb hm
  have hle : covol B ≤ 2 * Real.sqrt 7 := by
    have hr : Tendsto (fun k => 2 * Real.sqrt 7 + step (n (s k))) atTop
        (𝓝 (2 * Real.sqrt 7 + 0)) :=
      tendsto_const_nhds.add (step_zero.comp (hn.comp hs.tendsto_atTop))
    rw [add_zero] at hr
    exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun k => he (s k))
  refine ⟨covol B / 2, by positivity, by linarith, (threePeriods_iff_isPeriod _ _).mpr ?_⟩
  exact ⟨B, hB, by ring, fun m => period_of_limits _ _ _ (hv.comp hs.tendsto_atTop) (ht m)⟩

/-- Theorem 2 deduced from Theorem 1 (`PeriodClassificationSeven`) and **G** Theorem 2
(`GapReduction`). -/
theorem high_density_periods_seven_of_thm1
    (hG : GapReduction) (hThm1 : PeriodClassificationSeven) :
    HighDensityPeriodsSeven := by
  have hl : GapLimits (fun k => periods7 (step k)) := by
    intro n X t Z hn hx hv hb hg
    obtain ⟨u, hu, hu', hp⟩ := periodClosure_seven n X t Z hn hx hv hb hg
    exact hThm1 Z u hu hu' hp hb hg
  obtain ⟨k, a, ha, hs⟩ :=
    stable_tail hG (C := fun i => periods7 (step i)) (fun _ _ hx => hx.1) hl
  exact ⟨step k, step_pos k, a, step k, ha, step_pos k, hs k le_rfl⟩

end ThreePeriodsSeven
