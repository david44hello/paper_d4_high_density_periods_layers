-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic
public import Mathlib.Topology.UrysohnsLemma
public import MarkedGaps.Fields
public import MarkedGaps.Tail
public import MarkedGaps.TranslateLimit

/-!
# Fourier gaps and fields on limits of translates
Version 1.00. A common count on unit balls controls Schwartz tails along the translation
sequence. Following each limit occurrence then transfers local error bounds to exact identities.
-/

@[expose] public section
noncomputable section

namespace MarkedGaps.FieldLimit

open Filter FourierTransform
open scoped Topology

set_option autoImplicit false

variable {X Y : Marked} {u h : ℝ} {t : ℕ → Plane}

/-- Translating the configuration preserves the same witness for the count bound. -/
theorem unitBound_translate {N : ℕ} (hb : Tail.UnitBound X N) (s : Plane) :
    Tail.UnitBound (X.translate s) N := by
  intro a
  let count (Z : Marked) := (Z.finite 1).toFinset.card
  change count ((X.translate s).translate a) ≤ N
  rw [Stationary.translate_translate]
  exact hb (s + a)

/-- Both Fourier identities and translation boundedness pass to every translated limit. -/
theorem admissible_of_translatedLimit (hx : X.Admissible u h) (hl : X.TranslatedLimit Y) :
    Y.Admissible u h := by
  obtain ⟨t, hv⟩ := hl
  obtain ⟨N, hb⟩ := hx.1
  exact Tail.admissible_of_tendsto (Z := fun n => X.translate (t n))
    (fun n => unitBound_translate hb (t n)) hv (fun n => Stationary.admissible_translate hx (t n))

/-- Sequence form for a limit supplied by `TranslateLimit.translated_limit_subseq`. -/
theorem admissible (hx : X.Admissible u h) (hy : Y.TranslationBounded)
    (hv : ∀ f : Plane × ℂ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => Marked.test f (X.translate (t n))) atTop (𝓝 (Marked.test f Y))) :
    Y.Admissible u h :=
  ⟨hy, (admissible_of_translatedLimit hx ⟨t, hv⟩).2⟩

/-- Field values converge even when the observation point moves with the configuration. -/
theorem tendsto_value (hx : X.TranslationBounded)
    (hv : ∀ f : Plane × ℂ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => Marked.test f (X.translate (t n))) atTop (𝓝 (Marked.test f Y)))
    (f : Fields.Test) {x : ℕ → Plane} {y : Plane} (hp : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => Fields.value (X.translate (t n)) f (x n)) atTop
      (𝓝 (Fields.value Y f y)) := by
  obtain ⟨N, hb⟩ := hx
  exact Tail.tendsto_sum (Z := fun n => X.translate (t n))
    (fun n => unitBound_translate hb (t n)) hv (w := id) continuous_id
    (fun _ hz => hz.le) (𝓕 f) hp

/-- Convergence of the fields is uniform on compact sets of observation points. -/
theorem tendstoLocallyUniformly_value (hx : X.TranslationBounded)
    (hv : ∀ f : Plane × ℂ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => Marked.test f (X.translate (t n))) atTop (𝓝 (Marked.test f Y)))
    (f : Fields.Test) :
    TendstoLocallyUniformly (fun n => Fields.value (X.translate (t n)) f)
      (Fields.value Y f) atTop := by
  obtain ⟨N, hb⟩ := hx
  exact Tail.tendstoLocallyUniformly_sum (Z := fun n => X.translate (t n))
    (fun n => unitBound_translate hb (t n)) hv (w := id) continuous_id
    (fun _ hz => hz.le) (𝓕 f)

/-- A common translation of all occurrences and the center cancels term by term. -/
theorem value_translate (X : Marked) (f : Fields.Test) (s x : Plane) :
    Fields.value (X.translate s) f (x + s) = Fields.value X f x := by
  change (∑' i : X.Site, X.mark i * (𝓕 f) (X.pos i + s - (x + s))) = _
  simp only [add_sub_add_right_eq_sub, Fields.value]

theorem error_translate (X : Marked) (q : Fields.Observation) (s : Plane) (i : X.Site) :
    Fields.error (X.translate s) q i = Fields.error X q i := by
  change Fields.value (X.translate s) q.1 (X.pos i + s) - q.2 * X.mark i = _
  rw [value_translate]
  rfl

/-- The original errors along occurrences whose translated positions and marks converge
tend to the error at the corresponding limit occurrence. -/
theorem tendsto_error (hx : X.TranslationBounded)
    (hv : ∀ f : Plane × ℂ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => Marked.test f (X.translate (t n))) atTop (𝓝 (Marked.test f Y)))
    (q : Fields.Observation) {i : ℕ → X.Site} {j : Y.Site}
    (hp : Tendsto (fun n => X.pos (i n) + t n) atTop (𝓝 (Y.pos j)))
    (hm : Tendsto (fun n => X.mark (i n)) atTop (𝓝 (Y.mark j))) :
    Tendsto (fun n => Fields.error X q (i n)) atTop (𝓝 (Fields.error Y q j)) := by
  refine ((tendsto_value hx hv q.1 hp).sub (hm.const_mul q.2)).congr' ?_
  exact Eventually.of_forall fun n => error_translate X q (t n) (i n)

/-- Errors uniformly small in each fixed translated ball give exact agreement at every
limit occurrence. Each occurrence may require its own initial shift of the sequence. -/
theorem «matches» (hx : X.TranslationBounded)
    (hv : ∀ f : Plane × ℂ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => Marked.test f (X.translate (t n))) atTop (𝓝 (Marked.test f Y)))
    (hmatch : TranslateLimit.FiniteMatching (fun n => X.translate (t n)) Y)
    (q : Fields.Observation)
    (herr : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ i : X.Site, ‖X.pos i + t n‖ < R → ‖Fields.error X q i‖ < ε) :
    Fields.Matches Y q := by
  intro j
  obtain ⟨k, i, hp, hm⟩ := hmatch.site j
  have hk := tendsto_add_atTop_nat k
  have he := tendsto_error (t := fun n => t (n + k)) hx
    (fun f hf hc => (hv f hf hc).comp hk) q (i := i) (j := j) hp hm
  refine tendsto_nhds_unique he (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  have hR : ‖Y.pos j‖ < ‖Y.pos j‖ + 1 := lt_add_one _
  filter_upwards [hp.norm.eventually (gt_mem_nhds hR),
    hk.eventually (herr (‖Y.pos j‖ + 1) (by positivity) ε hε)] with n hn hn'
  rw [dist_zero_right]
  exact hn' (i n) hn

/-- A single translated limit realizes all observations with locally vanishing errors
along the prescribed sequence. The subsequence is chosen independently of the observation. -/
theorem exists_matching_limit (hx : X.Admissible u h) (t : ℕ → Plane) :
    ∃ Y : Marked, X.TranslatedLimit Y ∧ Y.Admissible u h ∧
      ∀ q : Fields.Observation, (∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ i : X.Site, ‖X.pos i + t n‖ < R → ‖Fields.error X q i‖ < ε) →
        Fields.Matches Y q := by
  obtain ⟨φ, Y, hφ, hy, hl, hv, hmatch⟩ :=
    TranslateLimit.translated_limit_subseq X hx.1 t
  refine ⟨Y, hl, FieldLimit.admissible hx hy hv, fun q herr => ?_⟩
  refine FieldLimit.matches hx.1 hv hmatch q ?_
  intro R hR ε hε
  exact hφ.tendsto_atTop.eventually (herr R hR ε hε)

end MarkedGaps.FieldLimit
