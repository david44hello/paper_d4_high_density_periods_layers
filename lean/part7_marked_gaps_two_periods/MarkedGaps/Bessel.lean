-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.WindowMeasure
public import MarkedGaps.WindowLimit
public import MarkedGaps.FiniteJoint
public import MarkedGaps.WindowBump
public import MarkedGaps.Joint

/-!
# Bessel bounds for the windowed spectra
Version 1.00. Exhaust the occurrences by finite sets. The coefficient normalization fixes the right hand side exactly.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.Bessel
open MeasureTheory Filter Metric Window WindowLimit WindowMeasure
open scoped ComplexConjugate Topology

theorem narrow_ball (z : Plane) {r : ℝ} (hr : r ≤ 1/2) : Narrow (ball z r) := by
  refine ⟨isOpen_ball,isBounded_ball,fun x hx y hy => ?_⟩
  linarith only [mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right x y z,hr]

theorem cross_ball {r s h : ℝ} (hrs : r+s ≤ h) :
    Cross (ball 0 r) (ball 0 s) h := by
  intro x hx y hy
  linarith only [mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right x y 0,hrs]

variable {X : Marked} {u k : ℝ} {w v c : X.Site → ℂ}

theorem unit_quotient (hw : ∀ i, ‖w i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    ∀ i, ‖w i * conj (v i)‖ = 1 := by
  simp [hw,hv]

theorem finite_spectrum (hc : Normalized X u c) (hw : ∀ i, ‖w i‖ = 1) :
    IsLocallyFiniteMeasure (spectrum X w c u) :=
  isLocallyFiniteMeasure_spectrum _ (continuous_amp X hw hc.1)

theorem single (hu : 0 < u) (hgap : X.Gap (fun _=>1) 1 u) (hc : Normalized X u c)
    (hw : ∀ i, ‖w i‖ = 1) {E : Set Plane} (hE : Narrow E) :
    (spectrum X w c u).real E ≤ 1 := by
  have h := le_of_tendsto_of_tendsto (tendsto_integral_norm_sq_poly X hw hc.1 hE.2.1)
    (tendsto_const_nhds.mul hc.2.2) (Eventually.of_forall (FiniteJoint.single hu hgap hw hE c))
  rw [spectrum_real _ (continuous_amp X hw hc.1) hE.1 hE.2.1,div_le_iff₀ (by positivity),one_mul,sq]
  exact h

theorem half (hu : 0 < u) (hgap : X.Gap (fun _=>1) 1 u) (hc : Normalized X u c)
    (hw : ∀ i, ‖w i‖ = 1) (z : Plane) :
    (spectrum X w c u).real (ball z (1/2)) ≤ 1 :=
  single hu hgap hc hw (narrow_ball z le_rfl)

theorem joint (hu : 0 < u) (hgap : X.Gap (fun _=>1) 1 u) (hc : Normalized X u c)
    (hw : ∀ i, ‖w i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (hcross : X.Gap (fun i => w i * conj (v i)) k 0) :
    MarkedGaps.Joint.Bessel (spectrum X w c u) (spectrum X v c u) k := by
  intro E F hE hF bE bF dE dF hEF
  have h := le_of_tendsto_of_tendsto
    ((tendsto_integral_norm_sq_poly X hw hc.1 bE).add
      (tendsto_integral_norm_sq_poly X hv hc.1 bF))
    (tendsto_const_nhds.mul hc.2.2)
    (Eventually.of_forall (FiniteJoint.joint hu hgap hw hv hcross
      ⟨hE,bE,dE⟩ ⟨hF,bF,dF⟩ hEF c))
  rw [spectrum_real _ (continuous_amp X hw hc.1) hE bE,
    spectrum_real _ (continuous_amp X hv hc.1) hF bF,← add_div,
    div_le_iff₀ (by positivity),one_mul,sq]
  exact h

theorem gap {ε h : ℝ} (hε : 0 < ε) (hw : X.Gap w h 0) :
    ∀ᵐ ξ ∂(spectrum X w (WindowBump.coeffs X hε) u), h - ε ≤ ‖ξ‖ :=
  ae_norm_ge u (fun _ hx => WindowBump.amp_eq_zero hε hw hx)

end MarkedGaps.Bessel
