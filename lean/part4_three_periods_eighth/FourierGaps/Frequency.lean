-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Detection

/-!
# Controlling each fixed finite family of Fourier tests
Version 1.00. The constants from the residual estimate are independent of the period and motif.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality MeasureTheory Filter Real
open scoped InnerProductSpace Topology

/-- Nonzero frequencies of the dual period lattice. -/
def Presentation.modes {X : Config} (P : Presentation X) : Set E4 :=
  {ξ | ξ ≠ 0 ∧ ∀ i, ∃ m : ℤ, ⟪ξ, P.basis i⟫_ℝ = m}

def Presentation.amplitude {X : Config} (P : Presentation X) (ξ : E4) : ℂ :=
  (P.size : ℂ)⁻¹ * ∑ j, Complex.exp (-2 * π * Complex.I * (⟪P.motif j, ξ⟫_ℝ : ℂ))

def weight : ℝ := ∫ x : E4, (1 + ‖x‖)⁻¹ ^ 8

/-- The two exact periodic Fourier expansions used in (13) and (14).
HasSum includes convergence. The second formula integrates in x against the fixed weight. -/
def PeriodicExpansions : Prop :=
  ∀ (X : Config) (P : Presentation X), X.HalfDensity →
    (∀ T ≥ T₀, HasSum (fun ξ : P.modes =>
      (1 / 2 : ℝ) * residual T (‖ξ.val‖ ^ 2) * ‖P.amplitude ξ.val‖ ^ 2) (P.remainder T)) ∧
    ∀ φ : Probe, Integrable (fun t => φ.error (X.translate t)) P.law ∧
      HasSum (fun ξ : P.modes =>
        (weight / 4 * ‖φ.test ξ.val‖ ^ 2) * ‖P.amplitude ξ.val‖ ^ 2)
        (∫ t, φ.error (X.translate t) ∂P.law)

/-- Uniform pointwise domination of any one test at all frequencies. -/
theorem probe_domination (φ : Probe) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ ξ : E4,
      weight / 4 * ‖φ.test ξ‖ ^ 2 ≤ δ * ((1 / 2) * residual T (‖ξ‖ ^ 2)) := by
  obtain ⟨M, hM⟩ := φ.compact.isCompact.exists_bound_of_continuousOn
    (f := fun ξ : E4 => weight / 4 * ‖φ.test ξ‖ ^ 2)
      (continuous_const.mul (φ.test.continuous.norm.pow 2)).continuousOn
  obtain ⟨c, hc, hg⟩ := residual_compact_growth φ.compact.isCompact φ.support
  filter_upwards [hg, eventually_ge_atTop T₀, eventually_ge_atTop ((2 * M / δ) / c)]
    with T hT ht ht' ξ
  by_cases h : ξ ∈ tsupport φ.test
  · have h1 : 2 * M / δ ≤ c * T :=
      (div_le_iff₀ hc).mp ht' |>.trans_eq (mul_comm _ _)
    have h2 : 2 * M / δ ≤ residual T (‖ξ‖ ^ 2) :=
      (h1.trans (by linarith [Real.add_one_le_exp (c * T)] : c * T ≤ Real.exp (c * T))).trans
        (hT ξ h)
    have h3 := (div_le_iff₀ hδ).mp h2
    refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans ((hM ξ h).trans ?_))
    linarith
  · rw [image_eq_zero_of_notMem_tsupport h, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg hδ.le (mul_nonneg (by norm_num) (residual_nonneg ht (sq_nonneg _)))

theorem finite_probe_domination (φ : ℕ → Probe) (A : Finset ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, (∀ i ∈ A, ∀ ξ : E4,
        weight / 4 * ‖(φ i).test ξ‖ ^ 2 ≤ δ * (1 / 2 * residual T (‖ξ‖ ^ 2))) := by
  exact (Filter.eventually_all_finset A).mpr (fun i _ => probe_domination (φ i) hδ)

set_option maxHeartbeats 700000 in
theorem control_of_expansions (hp : PeriodicExpansions) : PeriodicFourier := by
  intro φ m δ hδ
  let A := Finset.range (m + 1)
  let d := δ / (m + 1 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [finite_probe_domination φ A hd, eventually_ge_atTop T₀] with T hdom hT
  intro X P hx
  obtain ⟨hj, hi⟩ := hp X P hx
  have hJ := hj T hT
  have hn : 0 ≤ P.remainder T := by
    rw [← hJ.tsum_eq]
    exact tsum_nonneg (fun ξ => mul_nonneg
      (mul_nonneg (by norm_num) (residual_nonneg hT (sq_nonneg ‖ξ.val‖))) (sq_nonneg _))
  have hl (i : ℕ) (h : i ∈ A) :
      (∫ t, (φ i).error (X.translate t) ∂P.law) ≤ d * P.remainder T := by
    refine hasSum_le ?_ (hi (φ i)).2 (hJ.mul_left d)
    intro ξ
    rw [← mul_assoc d]
    exact mul_le_mul_of_nonneg_right (hdom i h ξ.val) (sq_nonneg _)
  have hg : ∀ i ∈ A, Integrable (fun t => (φ i).error (X.translate t)) P.law :=
    fun i _ => (hi (φ i)).1
  refine ⟨hn, ?_, ?_⟩
  · exact integrable_finsetSum A hg
  change (∫ t, ∑ i ∈ A, (φ i).error (X.translate t) ∂P.law) ≤ _
  rw [integral_finsetSum A hg]
  refine (Finset.sum_le_sum hl).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [A, Finset.card_range, Nat.cast_add, Nat.cast_one, d]
  apply le_of_eq
  field_simp

end FourierGaps
