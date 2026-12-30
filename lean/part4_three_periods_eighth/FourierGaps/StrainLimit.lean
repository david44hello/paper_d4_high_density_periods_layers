-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Defects
public import FourierGaps.Reduction

/-!
# From the second-moment limit to the signed inequality
Version 1.00. Separate the estimates at the end of Section 3 from the strict limit of Section 4.
-/
@[expose] public section
noncomputable section

namespace FourierGaps
open Filter D4GaussianOptimality
open scoped Topology

/-- End of Section 3.3, preceding the normalization by S. -/
def PreliminaryBound : Prop :=
  ∃ K η T₁ : ℝ, 0 < K ∧ 0 < η ∧ T₀ ≤ T₁ ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ η → ∀ T ≥ T₁,
      ∀ (X : Config) (P : Presentation X), X.HalfDensity →
        -K * (P.strain θ + P.badMass θ) ≤ P.signedExcess T

/-- The zero-defect, zero-strain assertion of Section 3.1. -/
def ChartRigidity : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ θ : ℝ, 0 < θ → θ ≤ η →
    ∀ (X : Config) (P : Presentation X), X.HalfDensity →
      P.badMass θ = 0 → P.strain θ = 0 → X.Rigid

/-- The strict lower limit at the end of Section 4, in eventual lower-bound form. -/
def PositiveStrainLimit : Prop :=
  ∀ (X : ℕ → Config) (P : ∀ n, Presentation (X n)) (θ T : ℕ → ℝ),
    (∀ n, (X n).HalfDensity) → (∀ n, 0 < θ n) → Tendsto θ atTop (𝓝 0) →
    Tendsto T atTop atTop → (∀ n, 0 < (P n).strain (θ n)) →
    Tendsto (fun n => (P n).badMass (θ n) / (P n).strain (θ n)) atTop (𝓝 0) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * (P n).strain (θ n) ≤ (P n).signedExcess (T n)

theorem step_le_one (n : ℕ) : step n ≤ 1 := inv_le_one_of_one_le₀ (by simp)

/-- Strict violation forces S positive even before we divide by it. -/
theorem violation_ratio {K S b E : ℝ} (n : ℕ) (hK : 0 < K) (hb : 0 ≤ b)
    (hl : -K * (S + b) ≤ E)
    (hu : E < step n * S - (K + (n : ℝ) + 1) * b) :
    0 < S ∧ b / S ≤ (K + 1) * step n := by
  have h : ((n : ℝ) + 1) * b < (K + step n) * S := by linarith
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hS : 0 < S := pos_of_mul_pos_right ((mul_nonneg hn.le hb).trans_lt h)
    (add_pos hK (step_pos n)).le
  refine ⟨hS, (div_le_iff₀ hS).mpr ?_⟩
  rw [mul_right_comm, step, ← div_eq_mul_inv, le_div_iff₀ hn, mul_comm b]
  exact h.le.trans (mul_le_mul_of_nonneg_right (add_le_add_right (step_le_one n) K) hS.le)

theorem estimate_from_strain_limit
    (hb : ∀ {X : Config} (P : Presentation X) (θ : ℝ), 0 ≤ P.badMass θ)
    (pre : PreliminaryBound) (rig : ChartRigidity) (lim : PositiveStrainLimit) :
    SignedEstimate := by
  obtain ⟨K, η, T₁, hK, hη, hT, hpre⟩ := pre
  obtain ⟨η', hη', hrig⟩ := rig
  let θ : ℕ → ℝ := fun n => min (step n) (min η η')
  have ht (n : ℕ) : 0 < θ n := lt_min (step_pos n) (lt_min hη hη')
  have hu (n : ℕ) : θ n ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hu' (n : ℕ) : θ n ≤ η' := (min_le_right _ _).trans (min_le_right _ _)
  have ht0 : Tendsto θ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds step_zero
      (fun n => (ht n).le) (fun n => min_le_left _ _)
  by_contra hn
  have hv (n : ℕ) : ∃ (T : ℝ) (X : Config) (P : Presentation X),
      max T₁ n ≤ T ∧ X.HalfDensity ∧
      P.signedExcess T < step n * P.strain (θ n) - (K + n + 1) * P.badMass (θ n) := by
    by_contra h
    push Not at h
    apply hn
    refine ⟨θ n, step n, K + n + 1, max T₁ n, ht n, step_pos n, by positivity,
      hT.trans (le_max_left _ _), ?_⟩
    intro T hT' X P hx
    exact ⟨h T X P hT' hx, hrig _ (ht n) (hu' n) X P hx⟩
  choose T X P hT' hx he using hv
  have hratio (n : ℕ) :
      0 < (P n).strain (θ n) ∧
      (P n).badMass (θ n) / (P n).strain (θ n) ≤ (K + 1) * step n :=
    violation_ratio n hK (hb _ _) (hpre _ (ht n) (hu n) _
      ((le_max_left _ _).trans (hT' n)) _ (P n) (hx n)) (he n)
  have hTtop : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right _ _).trans (hT' n)) tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun n => (K + 1) * step n) atTop (𝓝 0) := by
    simpa using step_zero.const_mul (K + 1)
  obtain ⟨c, hc, hlow⟩ := lim X P θ T hx ht ht0 hTtop (fun n => (hratio n).1)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun n => div_nonneg (hb _ _) (hratio n).1.le) (fun n => (hratio n).2))
  obtain ⟨n, hl, hs⟩ := (hlow.and (step_zero.eventually (gt_mem_nhds hc))).exists
  have hcS := mul_le_mul_of_nonneg_right (le_of_lt hs) (hratio n).1.le
  have hCb := mul_nonneg (by positivity : 0 ≤ K + (n : ℝ) + 1) (hb (P n) (θ n))
  exact (he n).not_ge ((sub_le_self _ hCb).trans (hcS.trans hl))

end FourierGaps
