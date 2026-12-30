-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FiniteDefect
public import FourierGaps.Selection
public import FourierGaps.Residual
public import FourierGaps.Applications
public import FourierGaps.UndoDilation

/-!
# The estimates used to select a pointed periodic approximation
Version 1.00. Define the spectral remainder, spatial observations and the negligible collar condition.
-/
@[expose] public section
noncomputable section

namespace FourierGaps
open D4GaussianOptimality Filter MeasureTheory Real FourierTransform
open scoped Topology SchwartzMap

def scale (a : ℝ) : ℝ := π ^ 2 / a

theorem scale_atTop {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (h : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k => scale (a k)) atTop atTop := by
  have hp : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall ha⟩
  simp only [scale, div_eq_mul_inv]
  exact Tendsto.const_mul_atTop (by positivity : 0 < π ^ 2) (tendsto_inv_nhdsGT_zero.comp hp)

def Presentation.remainder {X : Config} (P : Presentation X) (T : ℝ) : ℝ :=
  P.rows (residualKernel T) - (1 / 2) * (Real.exp T / T - hAux T 0)

/-- Agreement on an open ball after dilating the original about its translated origin. -/
def LocalCopy (X Y : Config) (d R : ℝ) : Prop :=
  ∀ f : E4 → ℝ, Continuous f → (∀ x, R ≤ ‖x‖ → f x = 0) →
    (∑' i : Y.Site, f (Y.pos i)) = ∑' i : X.Site, f (d • X.pos i)

/-- The exceptional translation function can be the indicator of the collar.
A zero gain is allowed only with a noncongruent periodic configuration. -/
def Collar : Prop :=
  ∀ (X : Config) (a : ℝ), X.HalfDensity → 0 < a → T₀ ≤ scale a → Counterexample X a →
    ∀ (R δ : ℝ), 0 < R → 0 < δ →
    ∃ (Y : Config) (P : Presentation Y) (q : E4 → ℝ) (d gain : ℝ),
      Y.HalfDensity ∧ 0 ≤ gain ∧ (Y.Rigid → gain ≠ 0) ∧
      P.signedExcess (scale a) + P.remainder (scale a) ≤ -gain ∧
      0 < d ∧ |d - 1| ≤ δ ∧ (∀ t, 0 ≤ q t) ∧ Integrable q P.law ∧
      (∫ t, q t ∂P.law) ≤ δ * gain ∧
      ∀ t, q t < 1 → ∃ v : E4, LocalCopy (X.translate v) (Y.translate t) d R

structure Probe where
  test : 𝓢(E4, ℂ)
  compact : HasCompactSupport test
  support : tsupport test ⊆ Metric.ball (0 : E4) 1

def Probe.error (φ : Probe) (Y : Config) : ℝ :=
  ∫ x : E4, (1 + ‖x‖)⁻¹ ^ 8 *
    ‖(∑' j : Y.Site, (𝓕 φ.test) (x - Y.pos j)) - (1 / 2 : ℂ) * φ.test 0‖ ^ 2

def observed (φ : ℕ → Probe) (m : ℕ) (Y : Config) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), (φ i).error Y

theorem observed_nonneg (φ : ℕ → Probe) (m : ℕ) (Y : Config) :
    0 ≤ observed φ m Y := by
  unfold observed Probe.error
  apply Finset.sum_nonneg
  intro i _
  apply integral_nonneg
  intro x
  positivity

/-- The period formula and (14) need to control every fixed finite collection
of tests. Only the eventual estimate for each tolerance is used. -/
def PeriodicFourier : Prop :=
  ∀ (φ : ℕ → Probe) (m : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ T : ℝ in atTop,
    ∀ (Y : Config) (P : Presentation Y), Y.HalfDensity →
      0 ≤ P.remainder T ∧
      Integrable (fun t => observed φ m (Y.translate t)) P.law ∧
      (∫ t, observed φ m (Y.translate t) ∂P.law) ≤ δ * P.remainder T

/-- Control of populations and the compactness implication of the determining list.
Neither condition assumes a competitor energy bound or a failure of rigidity. -/
def Detecting (φ : ℕ → Probe) (K : ℝ) : Prop :=
  (∀ (Y : Config), Y.Periodic → Y.HalfDensity → ∀ m, 1 + (Y.population : ℝ) ^ 2 ≤ K * (1 + observed φ m Y)) ∧
  (∀ Y : ℕ → Config, (∀ m, (Y m).Periodic) → (∀ m, (Y m).HalfDensity) → (∀ m, observed φ m (Y m) < step m) →
    ∃ (s : ℕ → ℕ) (Z : Config), StrictMono s ∧ Config.Vague (Y ∘ s) Z ∧
      Z.TranslationBounded ∧ Z.UnitGap)

theorem Config.HalfDensity.translate {Y : Config} (hy : Y.HalfDensity) (t : E4) :
    (Y.translate t).HalfDensity := by
  have hd : Y.Displaced (Y.translate t) ‖t‖ := by
    refine ⟨Equiv.refl _, fun i => ?_⟩
    change dist (Y.pos i) (Y.pos i + t) ≤ ‖t‖
    simp [dist_eq_norm]
  exact hd.halfDensity hy

theorem Config.Periodic.translate {Y : Config} (hp : Y.Periodic) (t : E4) :
    (Y.translate t).Periodic := by
  obtain ⟨b, m, p, e, hi, he⟩ := hp
  refine ⟨b, m, fun i => p i + t, e, hi, fun i n => ?_⟩
  change Y.pos (e (i, n)) + t = _
  rw [he, add_right_comm]

theorem integrable_of_positive_bad_mass {Y : Config} (P : Presentation Y)
    (θ : ℝ) (h : 0 < P.badMass θ) :
    Integrable (fun t => (Y.translate t).defect θ) P.law := by
  by_contra hi
  rw [P.badMass_integral, integral_undef hi] at h
  exact (lt_irrefl _) h

end FourierGaps
