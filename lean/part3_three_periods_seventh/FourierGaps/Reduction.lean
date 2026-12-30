-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Definitions

/-!
# Uniformity in the gap reduction
Version 1.00. Separate the counterexample extraction in Section 5 from the uniform thresholds.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter Real
open scoped Topology ENNReal

def step (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_zero : Tendsto step atTop (𝓝 0) :=
  by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact h.inv_tendsto_atTop

theorem ThreePeriods.layers {X : Config} {u : ℝ} (h : ThreePeriods X u) : Layers X u := by
  obtain ⟨I, p, b, e, hi, hv, ho⟩ := h
  exact ⟨I, p, fun _ => b, e, fun _ => ⟨hi, hv⟩, fun _ _ => rfl, ho⟩

theorem periods_at_endpoint (p3 : Proposition3) (p4 : Proposition4)
    {X : Config} {u : ℝ} (hu : 0 < u) (he : u ≤ √6) (hp : ThreePeriods X u)
    (hb : X.TranslationBounded) (hg : X.UnitGap) : X.Rigid := by
  rcases lt_or_ge u 2 with h | h
  · exact p3 X u hu h hp.layers hb hg
  · exact p4 X u h he hp hb hg

/-- A strict improvement, or equality by a periodic, noncongruent configuration. -/
def Counterexample (X : Config) (a : ℝ) : Prop :=
  X.energy a < reference a ∨
    (X.Periodic ∧ X.energy a = reference a ∧ ¬ X.Rigid)

theorem counterexample_iff (X : Config) (a : ℝ) (h : checkerboard.energy a = reference a) :
    Counterexample X a ↔ ¬ Comparison X a := by
  unfold Comparison Counterexample
  simp only [h, true_and]
  constructor
  · rintro (hs | ⟨hp, he, hn⟩) ⟨hle, herr⟩
    · exact hs.not_ge hle
    · exact hn (herr hp he)
  · intro hn
    by_cases hlt : X.energy a < reference a
    · exact Or.inl hlt
    · right
      by_contra hf
      exact hn ⟨le_of_not_gt hlt, fun hp he => by
        by_contra hnr
        exact hf ⟨hp, he, hnr⟩⟩

/-- The analytic extraction sought in Section 5. There is no restriction on the
input configurations other than the density and the two failure cases. -/
def Extraction : Prop :=
  ∀ (X : ℕ → Config) (a : ℕ → ℝ), (∀ k, (X k).HalfDensity) →
    (∀ k, 0 < a k) → Tendsto a atTop (𝓝 0) → (∀ k, Counterexample (X k) (a k)) →
    ∃ (s : ℕ → ℕ) (t : ℕ → E4) (Y : Config), StrictMono s ∧
      Config.Vague (fun k => (X (s k)).translate (t k)) Y ∧
      Y.TranslationBounded ∧ Y.UnitGap ∧ ¬ Y.Rigid

theorem reduction_of_extraction
    (hL : ∀ a : ℝ, 0 < a → checkerboard.energy a = reference a)
    (extract : Extraction) : GapReduction := by
  intro C hd hg
  by_contra hf
  push Not at hf
  have bad (k : ℕ) : ∃ (n : ℕ) (X : Config) (a : ℝ),
      k ≤ n ∧ X ∈ C n ∧ 0 < a ∧ a ≤ step k ∧ Counterexample X a := by
    obtain ⟨n, hn, X, hx, a, ha, hle, he⟩ := hf k (step k) (step_pos k)
    exact ⟨n, X, a, hn, hx, ha, hle, (counterexample_iff X a (hL a ha)).mpr he⟩
  choose n X a hn hx ha hle he using bad
  have htop : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hzero : Tendsto a atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds step_zero
      (fun k => (ha k).le) hle
  obtain ⟨s, t, Y, hs, hv, hb, hgap, hnr⟩ :=
    extract X a (fun k => hd (n k) (X k) (hx k)) ha hzero he
  exact hnr (hg (n ∘ s) (X ∘ s) t Y (htop.comp hs.tendsto_atTop)
    (fun k => hx (s k)) hv hb hgap)

/-- The converse isolates the exact content of the analytic extraction. Using singleton
classes here does not require any monotonicity of the classes. -/
theorem extraction_of_reduction (red : GapReduction) : Extraction := by
  intro X a hd ha haz he
  let C : ℕ → Set Config := fun k => {X k}
  have hc : ∀ k, ∀ Y ∈ C k, Y.HalfDensity := by
    intro k Y hY
    exact (Set.mem_singleton_iff.mp hY).symm ▸ hd k
  have hn : ¬ GapLimits C := by
    intro h
    obtain ⟨k₀, a₀, ha₀, hop⟩ := red C hc h
    obtain ⟨k, hk, hle⟩ := ((eventually_ge_atTop k₀).and
      (haz.eventually (ge_mem_nhds ha₀))).exists
    have hgood := hop k hk (X k) rfl (a k) (ha k) hle
    exact (counterexample_iff _ _ hgood.1).mp (he k) hgood
  unfold GapLimits at hn
  push Not at hn
  obtain ⟨n, W, t, Y, hn, hw, hv, hb, hg, hnr⟩ := hn
  obtain ⟨s, hs, hns⟩ := strictMono_subseq_of_tendsto_atTop hn
  refine ⟨n ∘ s, t ∘ s, Y, hns, ?_, hb, hg, hnr⟩
  have heq : W = X ∘ n := funext fun k => Set.mem_singleton_iff.mp (hw k)
  subst W
  intro f hfc hfs
  exact (hv f hfc hfs).comp hs.tendsto_atTop

end FourierGaps
