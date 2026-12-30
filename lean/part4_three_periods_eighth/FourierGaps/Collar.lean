-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Normalization
public import FourierGaps.Applications

/-!
# From finite-ball approximation to a negligible seam
Version 1.00. Isolate the packing problem from strict improvement and periodic equality.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality MeasureTheory Filter Real
open scoped Topology ENNReal

def PeriodicEnergy : Prop :=
  ∀ {X : Config} (P : Presentation X), X.HalfDensity → ∀ a : ℝ, 0 < a →
    X.energy a = ENNReal.ofReal (P.rows (gaussian a) - 1) ∧ 1 ≤ P.rows (gaussian a)

/-- Given arbitrarily large balls of controlled energy, approximate them at any
fixed observation radius. The arbitrary tolerance is independent of the radius. -/
def Packing : Prop :=
  ∀ (X : Config) (a B : ℝ), X.HalfDensity → ¬ X.Periodic → 0 < a →
    (∃ᶠ r : ℝ in atTop, X.finiteEnergy a r < B) →
    ∀ R ε : ℝ, 0 < R → 0 < ε →
    ∃ (Y : Config) (P : Presentation Y) (q : E4 → ℝ) (d : ℝ),
      Y.HalfDensity ∧ P.rows (gaussian a) - 1 ≤ B + ε ∧
      0 < d ∧ |d - 1| ≤ ε ∧ (∀ t, 0 ≤ q t) ∧ Integrable q P.law ∧
      (∫ t, q t ∂P.law) ≤ ε ∧
      ∀ t, q t < 1 → ∃ v : E4, LocalCopy (X.translate v) (Y.translate t) d R

theorem improvement_windows {X : Config} {a : ℝ} (h : X.energy a < reference a) :
    ∃ B : ℝ, B < energyD4 a ∧ ∃ᶠ r : ℝ in atTop, X.finiteEnergy a r < B := by
  have hf : X.energy a ≠ ⊤ := ne_of_lt (h.trans_le le_top)
  have he : (X.energy a).toReal < energyD4 a := by
    by_contra! hn
    exact h.not_ge ((ENNReal.ofReal_le_ofReal hn).trans_eq (ENNReal.ofReal_toReal hf))
  obtain ⟨B, hb, hb'⟩ := exists_between he
  refine ⟨B, hb', ?_⟩
  by_contra hno
  have hv : ∀ᶠ r : ℝ in atTop, ENNReal.ofReal B ≤ ENNReal.ofReal (X.finiteEnergy a r) :=
    (not_frequently.mp hno).mono fun _ hr => ENNReal.ofReal_le_ofReal (le_of_not_gt hr)
  have hge : ENNReal.ofReal B ≤ X.energy a := le_liminf_of_le (by isBoundedDefault) hv
  have hreal := ENNReal.toReal_mono hf hge
  rw [ENNReal.toReal_ofReal (ENNReal.toReal_nonneg.trans hb.le)] at hreal
  exact hb.not_ge hreal

theorem collar_from_packing (hp : PeriodicEnergy) (pack : Packing) : Collar := by
  intro X a hd ha ht he R δ hR hδ
  have hfac := factor_pos (T0_pos.trans_le ht)
  by_cases hper : X.Periodic
  · obtain ⟨P⟩ := (periodic_iff X).mp hper
    obtain ⟨hrow, hge⟩ := hp P hd a ha
    have hle : P.rows (gaussian a) - 1 ≤ energyD4 a ∧
        (X.Rigid → P.rows (gaussian a) - 1 < energyD4 a) := by
      have hpos : 0 ≤ energyD4 a := tsum_nonneg fun _ => (Real.exp_pos _).le
      rcases he with hlt | ⟨_, heq, hn⟩
      · have hlt' : P.rows (gaussian a) - 1 < energyD4 a := by
          by_contra! h
          exact hlt.not_ge ((ENNReal.ofReal_le_ofReal h).trans_eq hrow.symm)
        exact ⟨hlt'.le, fun _ => hlt'⟩
      · have he' := congrArg ENNReal.toReal (hrow.symm.trans heq)
        rw [reference, ENNReal.toReal_ofReal (sub_nonneg.mpr hge),
          ENNReal.toReal_ofReal hpos] at he'
        exact ⟨he'.le, fun h => (hn h).elim⟩
    let g := factor (scale a) * (energyD4 a - (P.rows (gaussian a) - 1))
    have hg : 0 ≤ g := mul_nonneg hfac.le (sub_nonneg.mpr hle.1)
    refine ⟨X, P, fun _ => 0, 1, g, hd, hg, fun h =>
      (mul_pos hfac (sub_pos.mpr (hle.2 h))).ne', ?_, one_pos, by simpa using hδ.le,
      fun _ => le_rfl, integrable_zero _ _ _, ?_, ?_⟩
    · rw [signed_normalization P a ha ht]
      unfold g
      exact le_of_eq (by ring)
    · rw [integral_zero]
      exact mul_nonneg hδ.le hg
    · intro t _
      exact ⟨t, fun f _ _ => tsum_congr fun i => by rw [one_smul]⟩
  · have hlt : X.energy a < reference a := he.resolve_right (fun h => hper h.1)
    obtain ⟨B, hb, hw⟩ := improvement_windows hlt
    let d := (energyD4 a - B) / 2
    let g := factor (scale a) * d
    have hD : 0 < d := half_pos (sub_pos.mpr hb)
    have hg : 0 < g := mul_pos hfac hD
    let ε := min d (min δ (δ * g))
    have hε : 0 < ε := by unfold ε; positivity
    obtain ⟨Y, P, q, s, hy, he', hs, hd', hq, hi, hm, hc⟩ :=
      pack X a B hd hper ha hw R ε hR hε
    refine ⟨Y, P, q, s, g, hy, hg.le, fun _ => hg.ne', ?_, hs,
      hd'.trans ((min_le_right _ _).trans (min_le_left _ _)), hq, hi,
      hm.trans ((min_le_right _ _).trans (min_le_right _ _)), hc⟩
    rw [signed_normalization P a ha ht, show -g = factor (scale a) * (-d) by
      unfold g; ring]
    apply mul_le_mul_of_nonneg_left _ hfac.le
    have hh : ε ≤ d := min_le_left _ _
    unfold d at *
    linarith

end FourierGaps
