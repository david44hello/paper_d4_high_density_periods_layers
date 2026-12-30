-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic
public import MarkedGaps.Window

@[expose] public section
noncomputable section

namespace MarkedGaps.WindowMeasure

open Filter MeasureTheory Metric
open MarkedGaps.Window (amp)

variable {X : Marked} {w c : X.Site → ℂ} (u : ℝ)

/-- The spectral mass of a bounded measurable set. -/
theorem spectrum_apply (ha : Continuous (amp X w c))
    {E : Set Plane} (hE : MeasurableSet E) (hb : Bornology.IsBounded E) :
    Window.spectrum X w c u E =
      ENNReal.ofReal ((∫ ξ in E, ‖amp X w c ξ‖ ^ 2) / u ^ 2) := by
  have hc : Continuous (fun ξ => ‖amp X w c ξ‖ ^ 2 / u ^ 2) :=
    (ha.norm.pow 2).div_const (u ^ 2)
  have hi : IntegrableOn (fun ξ => ‖amp X w c ξ‖ ^ 2 / u ^ 2) E :=
    (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
      subset_closure
  rw [Window.spectrum, withDensity_apply _ hE, ← integral_div]
  symm
  apply ofReal_integral_eq_lintegral_ofReal hi
  exact ae_of_all _ fun ξ =>
    div_nonneg (sq_nonneg ‖amp X w c ξ‖) (sq_nonneg u)

/-- A continuous amplitude gives a locally finite spectral measure. -/
theorem isLocallyFiniteMeasure_spectrum (ha : Continuous (amp X w c)) :
    IsLocallyFiniteMeasure (Window.spectrum X w c u) := by
  have hfin (ξ : Plane) : Window.spectrum X w c u (ball ξ 1) < ⊤ := by
    rw [spectrum_apply u ha isOpen_ball.measurableSet isBounded_ball]
    exact ENNReal.ofReal_lt_top
  exact ⟨fun ξ => ⟨ball ξ 1, ball_mem_nhds ξ zero_lt_one, hfin ξ⟩⟩

/-- The real spectral mass of an arbitrary bounded open set. -/
theorem spectrum_real (ha : Continuous (amp X w c))
    {E : Set Plane} (hE : IsOpen E) (hb : Bornology.IsBounded E) :
    (Window.spectrum X w c u).real E =
      (∫ ξ in E, ‖amp X w c ξ‖ ^ 2) / u ^ 2 := by
  rw [measureReal_def, spectrum_apply u ha hE.measurableSet hb]
  apply ENNReal.toReal_ofReal
  exact div_nonneg (integral_nonneg fun ξ => sq_nonneg ‖amp X w c ξ‖)
    (sq_nonneg u)

/-- Integration against the spectrum. The Bochner integral identity holds
for every real-valued function, in particular every measurable test. -/
theorem integral_spectrum (ha : Continuous (amp X w c)) (g : Plane → ℝ) :
    (∫ ξ, g ξ ∂(Window.spectrum X w c u)) =
      (∫ ξ, g ξ * ‖amp X w c ξ‖ ^ 2) / u ^ 2 := by
  have hm : Measurable (fun ξ =>
      ENNReal.ofReal (‖amp X w c ξ‖ ^ 2 / u ^ 2)) :=
    ((ha.norm.pow 2).div_const (u ^ 2)).measurable.ennreal_ofReal
  rw [Window.spectrum, integral_withDensity_eq_integral_toReal_smul]
  · rw [← integral_div]
    apply integral_congr_ae
    apply ae_of_all
    intro ξ
    dsimp only
    rw [ENNReal.toReal_ofReal
      (div_nonneg (sq_nonneg ‖amp X w c ξ‖) (sq_nonneg u)),
      smul_eq_mul, mul_comm, ← mul_div_assoc]
  · exact hm
  · simp

/-- Vanishing of the amplitude on the open ball gives the spectral gap.
No continuity assumption is needed for this implication. -/
theorem ae_norm_ge {h : ℝ}
    (hgap : ∀ ξ : Plane, ‖ξ‖ < h → amp X w c ξ = 0) :
    ∀ᵐ ξ ∂(Window.spectrum X w c u), h ≤ ‖ξ‖ := by
  have hE : MeasurableSet {ξ : Plane | ‖ξ‖ < h} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hz : (fun ξ => ENNReal.ofReal (‖amp X w c ξ‖ ^ 2 / u ^ 2))
      =ᵐ[volume.restrict {ξ : Plane | ‖ξ‖ < h}] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem hE] with ξ hξ
    have hlt : ‖ξ‖ < h := hξ
    simp [hgap ξ hlt]
  simp only [ae_iff, not_le]
  rw [Window.spectrum, withDensity_apply _ hE, lintegral_congr_ae hz]
  simp

end MarkedGaps.WindowMeasure
