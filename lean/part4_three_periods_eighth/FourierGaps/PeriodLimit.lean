-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Limits
public import FourierGaps.Uniqueness
public import FourierGaps.Separation
public import FourierGaps.GapWitness

/-!
# The endpoint of the three-period condition
Version 1.00. Extract a convergent sequence of period bases and pass to the limit.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter Real
open scoped Topology

theorem frame_limit (mc : CompactFrames)
    {X : ℕ → Config} {Z : Config} {b : ℕ → Frame} {C : ℝ}
    (hv : Config.Vague X Z) (hg : Z.UnitGap) (hb : ∀ k, LinearIndependent ℝ (b k))
    (hC : ∀ k, covol (b k) ≤ C)
    (ht : ∀ k, ∀ m, IsPeriod (X k) (shift (b k) m)) :
    ∃ (s : ℕ → ℕ) (B : Frame), StrictMono s ∧ LinearIndependent ℝ B ∧ 0 < covol B ∧
      Tendsto (fun k => covol (b (s k))) atTop (𝓝 (covol B)) ∧
      ∀ m, Config.Vague (X ∘ s) (Z.translate (shift B m)) := by
  obtain ⟨_, _, hp⟩ := hv.eventually_site (gap_site hg)
  obtain ⟨δ, hδ, hd⟩ := uniform_period_separation hv hp
  have hm : ∀ᶠ k in atTop, ∀ m : Fin 3 → ℤ, m ≠ 0 → δ ≤ ‖shift (b k) m‖ := by
    filter_upwards [hd] with k hk
    intro m hn
    refine hk _ (ht k m) (fun h => hn (PeriodOrbits.shift_injective _ (hb k) ?_))
    rw [h]
    simp [shift]
  obtain ⟨s, b', B, hs, hlim, hi, hp, heq, hr⟩ := mc b δ C hδ hb hC hm
  refine ⟨s, B, hs, hi, hp, ?_, fun m => ?_⟩
  · exact ((covol_continuous.tendsto B).comp hlim).congr (fun k => heq k)
  · apply (hv.comp hs.tendsto_atTop).limit_shift ((shift_continuous m).tendsto B |>.comp hlim)
    intro k
    have hm : shift (b' k) m ∈ Set.range (shift (b (s k))) := by
      rw [← hr k]
      exact ⟨m, rfl⟩
    obtain ⟨m', he⟩ := hm
    change IsPeriod (X (s k)) (shift (b' k) m)
    rw [← he]
    exact ht _ _

theorem period_of_limits (X : ℕ → Config) (Z : Config) (v : E4)
    (h : Config.Vague X Z) (h' : Config.Vague X (Z.translate v)) :
    IsPeriod Z v := by
  obtain ⟨e, he⟩ := sameTestSums (X := Z.translate v) (Y := Z)
    (fun f hf hk => tendsto_nhds_unique (h' f hf hk) (h f hf hk))
  exact ⟨e, he⟩

theorem periodClosure_of_compactness (mc : CompactFrames) : PeriodClosure := by
  intro n X t Z hn hx hv _ hg
  have basis (k : ℕ) : ∃ b : Frame, LinearIndependent ℝ b ∧
      covol b ≤ 2 * √6 + step (n k) ∧
      ∀ m, IsPeriod ((X k).translate (t k)) (shift b m) := by
    obtain ⟨u, _, hu, hp⟩ := (hx k).2
    obtain ⟨b, hi, he, hm⟩ := (threePeriods_iff_isPeriod _ _).mp hp
    exact ⟨b, hi, he.trans_le hu, fun m => (hm m).translate (t k)⟩
  choose b hi he hm using basis
  have hb (k : ℕ) : covol (b k) ≤ 2 * √6 + 1 := by
    have hs : step (n k) ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    exact (he k).trans (add_le_add_right hs _)
  obtain ⟨s, B, hs, hB, hp, hl, ht⟩ := frame_limit mc hv hg hi hb hm
  have hle : covol B ≤ 2 * √6 := by
    have hr : Tendsto (fun k => 2 * √6 + step (n (s k))) atTop (𝓝 (2 * √6 + 0)) :=
      tendsto_const_nhds.add (step_zero.comp (hn.comp hs.tendsto_atTop))
    rw [add_zero] at hr
    exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun k => he (s k))
  refine ⟨covol B / 2, by positivity, by linarith, (threePeriods_iff_isPeriod _ _).mpr ?_⟩
  exact ⟨B, hB, by ring, fun m => period_of_limits _ _ _ (hv.comp hs.tendsto_atTop) (ht m)⟩

end FourierGaps
