-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ShortArcs
public import FourierGaps.ModeArc
public import FourierGaps.Progression
public import FourierGaps.HeightDensity

/-!
# The two persistence tests
Version 1.00. Interpolate products at the sum of two bandwidths and use the
cubic identity to propagate occurrence from one layer to all of them.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Progression
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical

variable {X : Config} {u : ℝ} {D : Stack X u} (P : Progression D)
    (hu : 0 < u) (ht : X.TranslationBounded) (hg : X.UnitGap)

include P hu ht hg

theorem density_lower : 1 ≤ u :=
  comb_density hu ⟨P.t,P.e,P.heights⟩ (D.unweighted hu ht hg)

theorem arc {y : E4} (hy : P.present y) (hy0 : y ≠ 0) (hr : ‖y‖ < 1) :
    Arc (width u y) (P.centered y) :=
  height_arc _ (P.bounded y) _ _ _ hu
    (P.coeff_gap hu ht hg (P.horizontal_of_present hy) hy0 hr)

theorem minimum_label {y : E4} (hy : P.present y) (hy0 : y ≠ 0) :
    1 - u ^ 2 / 4 ≤ ‖y‖ ^ 2 := by
  rcases lt_or_ge ‖y‖ 1 with hr|hr
  · have h := arc_nonnegative (P.arc hu ht hg hy hy0 hr) (P.center_some hy)
    unfold width at h
    have hs := (div_le_iff₀ hu).mp (sub_nonneg.mp h)
    have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    rw [Real.sq_sqrt (by nlinarith only [hr,norm_nonneg y])] at he
    linarith only [he]
  · nlinarith only [hr,sq_nonneg u]

theorem intersection {y z : E4} (hy : P.present y) (hz : P.present z)
    (hy0 : y ≠ 0) (hz0 : z ≠ 0) (hry : ‖y‖ < 1) (hrz : ‖z‖ < 1)
    (hs : u/2 < Real.sqrt (1-‖y‖^2) + Real.sqrt (1-‖z‖^2)) :
    ∃ n, y ∈ P.labels n ∧ z ∈ P.labels n := by
  have hw : width u y + width u z < 1/2 := by
    unfold width
    have hl := (lt_div_iff₀ hu).mpr (by linarith only [hs] :
      1/2 * u < Real.sqrt (1-‖y‖^2) + Real.sqrt (1-‖z‖^2))
    rw [add_div] at hl
    linarith only [hl]
  obtain ⟨n,h1,h2⟩ := (P.arc hu ht hg hy hy0 hry).intersection
    (P.arc hu ht hg hz hz0 hrz) hw (P.center_some hy) (P.center_some hz)
  exact ⟨n, (P.center_ne _ _).mp h1, (P.center_ne _ _).mp h2⟩

omit P hu ht hg in
private theorem short_sqrt (x : ℝ) (hx : x^2 < 1 - u^2/16) :
    x < 1 ∧ u/4 < Real.sqrt (1-x^2) := by
  have h : (u/4)^2 < 1-x^2 := by linarith only [hx]
  exact ⟨by nlinarith only [hx,sq_nonneg u],Real.lt_sqrt_of_sq_lt h⟩

theorem short_intersection {y z : E4} (hy : P.present y) (hz : P.present z)
    (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hry : ‖y‖^2 < 1-u^2/16) (hrz : ‖z‖^2 < 1-u^2/16) :
    ∃ n, y ∈ P.labels n ∧ z ∈ P.labels n := by
  obtain ⟨hy',h1⟩ := short_sqrt (u := u) _ hry
  obtain ⟨hz',h2⟩ := short_sqrt (u := u) _ hrz
  exact P.intersection hu ht hg hy hz hy0 hz0 hy' hz' (by linarith only [h1,h2])

theorem no_holes {y : E4} (hy : P.present y) (hy0 : y ≠ 0)
    (hr : ‖y‖^2 < 1-u^2/8) : P.common y := by
  have hlt : ‖y‖ < 1 := by nlinarith only [hr,sq_nonneg u]
  have hw : width u y < 1/6 := by
    have hs : u / 3 < Real.sqrt (1-‖y‖^2) :=
      Real.lt_sqrt_of_sq_lt (by linarith only [hr,sq_nonneg u])
    have h := (lt_div_iff₀ hu).mpr (by linarith only [hs] :
      1/3 * u < Real.sqrt (1-‖y‖^2))
    unfold width
    linarith only [h]
  have h := (P.arc hu ht hg hy hy0 hlt).no_holes hw (fun n => by
    rw [centered_norm]; split <;> simp) (P.center_some hy)
  intro n
  exact (P.center_ne _ _).mp (norm_ne_zero_iff.mp (by rw [h]; norm_num))

theorem short_phase {y : E4} (hy : P.common y) (hy0 : y ≠ 0)
    (hr : ‖y‖^2 < 1-u^2/16) : pure (P.coeff y) := by
  obtain ⟨h1,h2⟩ := short_sqrt (u := u) _ hr
  have hw : width u y < 1/4 := by
    have hs := (lt_div_iff₀ hu).mpr (by linarith only [h2] :
      1/4 * u < Real.sqrt (1-‖y‖^2))
    unfold width
    linarith only [hs]
  obtain ⟨t,h⟩ := (P.arc hu ht hg ⟨0,hy 0⟩ hy0 h1).character hw
    (fun n => by rw [centered_norm, ite_eq_left (hy n)])
  refine ⟨t-1/2, fun n => ?_⟩
  have he := h n
  simp only [centered, Int.cast_zero, freq, mul_zero, Complex.exp_zero, one_mul] at he
  apply mul_left_cancel₀ (Complex.exp_ne_zero
    (2 * Real.pi * Complex.I * ((1/2:ℝ):ℂ) * (n:ℂ)))
  rw [he, freq, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end FourierGaps.Progression
