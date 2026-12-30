-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Density
public import FourierGaps.Reduction
public import FourierGaps.Row
public import FourierGaps.Vague
public import FourierGaps.PeriodOrbits

/-!
# Passage to uniformly perturbed competitors
Version 1.00. Apply the reduction to two sequences of classes, with a shrinking period margin.
-/

@[expose] public section
noncomputable section

namespace FourierGaps
open D4GaussianOptimality Filter Real
open scoped Topology ENNReal

/-- For every positive Gaussian parameter the liminf agrees with the infinite row. -/
theorem checkerboard_energy (a : ℝ) (ha : 0 < a) :
    checkerboard.energy a = reference a :=
  checkerboard_energy_of_ratio a ha checkerboard_density.count_ratio

theorem checkerboard_comparison (a : ℝ) (ha : 0 < a) : Comparison checkerboard a :=
  ⟨checkerboard_energy a ha, (checkerboard_energy a ha).ge, fun _ _ => checkerboard_rigid⟩

theorem reduction_iff_extraction : GapReduction ↔ Extraction :=
  ⟨extraction_of_reduction, reduction_of_extraction checkerboard_energy⟩

theorem Config.Displaced.translate {X Y : Config} {ε : ℝ} (h : X.Displaced Y ε) (t : E4) :
    (X.translate t).Displaced (Y.translate t) ε := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun i => (dist_add_right _ _ t).le.trans (he i)⟩

def perturb (C : ℕ → Set Config) (k : ℕ) : Set Config :=
  {Y | ∃ X ∈ C k, X.Displaced Y (step k)}

/-- The source need have no uniform separation or uniform local population bound. -/
theorem GapLimits.perturb {C : ℕ → Set Config} (h : GapLimits C) :
    GapLimits (FourierGaps.perturb C) := by
  intro n Y t Z hn hY hv hb hg
  have hp : ∀ j, ∃ X ∈ C (n j), X.Displaced (Y j) (step (n j)) := hY
  choose X hx hxy using hp
  exact h n X t Z hn hx
    (hv.displaced (step_zero.comp hn) (fun j => (hxy j).translate (t j))) hb hg

/-- The limit hypothesis on the unperturbed sequence gives an entire stable
class at every sufficiently large index. -/
theorem stable_tail (red : GapReduction) {C : ℕ → Set Config}
    (hd : ∀ k, ∀ X ∈ C k, X.HalfDensity) (hl : GapLimits C) :
    ∃ (k₀ : ℕ) (a₀ : ℝ), 0 < a₀ ∧ ∀ k ≥ k₀, ∀ X ∈ C k, ∀ Y : Config,
      X.Displaced Y (step k) → ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison Y a := by
  have hd' : ∀ k, ∀ Y ∈ perturb C k, Y.HalfDensity := by
    rintro k Y ⟨X, hx, hxy⟩
    exact hxy.halfDensity (hd k X hx)
  obtain ⟨k₀, a₀, ha₀, hop⟩ := red _ hd' hl.perturb
  exact ⟨k₀, a₀, ha₀, fun k hk X hx Y hxy => hop k hk Y ⟨X, hx, hxy⟩⟩

/-- The geometric closure assertion required in Section 7.5, without a rigidity conclusion. -/
def LayerClosure : Prop :=
  ∀ U : ℝ, 0 < U → U < 2 → ∀ (X : ℕ → Config) (t : ℕ → E4) (Z : Config),
    (∀ k, X k ∈ layerClass U) → Config.Vague (fun k => (X k).translate (t k)) Z →
    Z.TranslationBounded → Z.UnitGap → ∃ u : ℝ, 0 < u ∧ u ≤ U ∧ Layers Z u

/-- The corresponding rank-three closure statement has no positive extra margin. -/
def PeriodClosure : Prop :=
  ∀ (n : ℕ → ℕ) (X : ℕ → Config) (t : ℕ → E4) (Z : Config),
    Tendsto n atTop atTop → (∀ k, X k ∈ periods (step (n k))) →
    Config.Vague (fun k => (X k).translate (t k)) Z → Z.TranslationBounded → Z.UnitGap →
    ∃ u : ℝ, 0 < u ∧ u ≤ √6 ∧ ThreePeriods Z u

theorem layer_application (red : GapReduction) (p3 : Proposition3) (hc : LayerClosure)
    (U : ℝ) (hU : 0 < U) (hU' : U < 2) : Stable (layerClass U) := by
  have hl : GapLimits (fun _ => layerClass U) := by
    intro n X t Z _ hx hv hb hg
    obtain ⟨u, hu, hu', h⟩ := hc U hU hU' X t Z hx hv hb hg
    exact p3 Z u hu (hu'.trans_lt hU') h hb hg
  obtain ⟨k, a, ha, hs⟩ := stable_tail red (C := fun _ => layerClass U) (fun _ _ hx => hx.1) hl
  exact ⟨a, step k, ha, step_pos k, hs k le_rfl⟩

theorem period_application (red : GapReduction) (p3 : Proposition3) (p4 : Proposition4)
    (hc : PeriodClosure) : ∃ σ : ℝ, 0 < σ ∧ Stable (periods σ) := by
  have hl : GapLimits (fun k => periods (step k)) := by
    intro n X t Z hn hx hv hb hg
    obtain ⟨u, hu, hu', hp⟩ := hc n X t Z hn hx hv hb hg
    exact periods_at_endpoint p3 p4 hu hu' hp hb hg
  obtain ⟨k, a, ha, hs⟩ := stable_tail red (C := fun i => periods (step i)) (fun _ _ hx => hx.1) hl
  exact ⟨step k, step_pos k, a, step k, ha, step_pos k, hs k le_rfl⟩

/-- Section 8.4. The hypotheses are separate proof obligations of the paper. -/
theorem highDensity_of_classification (red : GapReduction)
    (p3 : Proposition3) (p4 : Proposition4) (lc : LayerClosure) (pc : PeriodClosure) :
    HighDensity :=
  ⟨layer_application red p3 lc, period_application red p3 p4 pc⟩

end FourierGaps
