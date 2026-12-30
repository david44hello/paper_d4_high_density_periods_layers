-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Projections

/-!
# A planar density bound for two Fourier gaps
Version 1.10. The bound is sharp at h = 1/√2. The conclusion for the intensity requires no stationary law.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.Planar
open MeasureTheory Filter Metric Real Bessel WeakLimit Moving Spectral
open scoped Topology

def width (n : ℕ) : ℝ := (1 / ((n:ℝ)+1)) / 4

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem width_lt (n : ℕ) : width n < 1/2 := by
  have h : 1 / ((n:ℝ)+1) ≤ 1 := one_div_le_one_div_of_le (by norm_num) (by simp) |>.trans
    (by norm_num : (1:ℝ)/1 ≤ 1)
  unfold width
  linarith

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  unfold width
  simpa only [zero_div] using h.div_const 4

def coeff (X : Marked) (n : ℕ) := WindowBump.coeffs X (width_pos n)
def spec (X : Marked) (u : ℝ) (w : X.Site → ℂ) (n : ℕ) := Window.spectrum X w (coeff X n) u

variable {X : Marked} {u h : ℝ} {w : X.Site → ℂ}

theorem normal (hgap : X.Gap (fun _=>1) 1 u) (n : ℕ) : Window.Normalized X u (coeff X n) :=
  WindowBump.normalized (width_pos n) (width_lt n) hgap

theorem local_finite (hgap : X.Gap (fun _=>1) 1 u) (hw : ∀ i, ‖w i‖=1) (n : ℕ) :
    IsLocallyFiniteMeasure (spec X u w n) :=
  finite_spectrum (normal hgap n) hw

theorem cap (hu : 0 < u) (hgap : X.Gap (fun _=>1) 1 u) (hw : ∀ i, ‖w i‖=1) (n : ℕ)
    (z : Plane) : (spec X u w n).real (ball z (1/2)) ≤ 1 :=
  Bessel.half hu hgap (normal hgap n) hw z

/-- Extract a local spectral measure for the two-disk comparison. -/
theorem extract (hu : 0 < u) (h1 : h < 1) (hgap : X.Gap (fun _=>1) 1 u)
    (hw : ∀ i, ‖w i‖=1) (hmark : X.Gap w h 0) :
    ∃ (φ : ℕ → ℕ) (μ : Measure Plane), StrictMono φ ∧ IsFiniteMeasure μ ∧
      LocalLimit (spec X u w ∘ φ) μ ∧ Band μ h ∧ π/4 + gainAt μ (1/2) ≤ u := by
  have : ∀ n, IsLocallyFiniteMeasure (spec X u w n) := local_finite hgap hw
  obtain ⟨φ,μ,hφ,hμ,_,hl⟩ := exists_localLimit _ (cap hu hgap hw)
  have hg : ∀ᵐ ξ ∂μ, h ≤ ‖ξ‖ := hl.ae_gap (by linarith)
    (width_zero.comp hφ.tendsto_atTop) (fun n => Bessel.gap (width_pos (φ n)) hmark)
  refine ⟨φ,μ,hφ,hμ,hl,⟨hg,hl.halfDisks (fun n => cap hu hgap hw (φ n))⟩,?_⟩
  apply le_of_tendsto (tendsto_const_nhds.add (tendsto_gain hl le_rfl))
  exact Eventually.of_forall fun n =>
    Projections.one hu hgap (normal hgap (φ n)) hw (by norm_num) le_rfl

/-- Theorem 3, the density bound and its two scalar threshold conclusions. -/
theorem density (hu : 0 < u) (hh : 0 < h) (hh' : h < 1) (hx : X.Admissible u h) :
    π * h * √(1-h^2) / (2 * arccos h) ≤ u ∧
    (1/√2 ≤ h → 1 ≤ u) ∧ (u = 1 → 1/√2 ≤ h → h = 1/√2) := by
  obtain ⟨_,μ,_,_,_,band,hone⟩ := extract hu hh' hx.2.1 X.unit hx.2.2
  have hl := marked_bound band hh hh' hone
  refine ⟨hl,fun hq => (Radial.one_le_bound hq hh').trans hl,?_⟩
  intro he hq
  exact Radial.strictMonoOn_bound.injOn ⟨hh,hh'⟩ Radial.one_div_sqrt_two_mem
    (by
      rw [Radial.bound_one_div_sqrt_two]
      exact le_antisymm (hl.trans_eq he) (Radial.one_le_bound hq hh'))

/-- Spectral concentration and almost-everywhere saturation at the sharp threshold. -/
theorem square_concentration (hx : X.Admissible 1 (1/√2)) :
    ∃ (φ : ℕ → ℕ) (μ : Measure Plane), StrictMono φ ∧ IsFiniteMeasure μ ∧
      LocalLimit (spec X 1 X.mark ∘ φ) μ ∧
      (radial μ).restrict (Set.Iio 1) = (4 : ENNReal) • Measure.dirac (1/√2) ∧
      (∀ᵐ θ ∂CircleAverage.angles, μ.real (CircleAverage.disk θ) = 1) := by
  obtain ⟨hp,h1⟩ := Radial.one_div_sqrt_two_mem
  obtain ⟨φ,μ,hm,hμ,hl,band,hone⟩ := extract zero_lt_one h1 hx.2.1 X.unit hx.2.2
  have hg : ∀ᵐ r ∂radial μ, 1/√2 ≤ r := CircleAverage.ae_map_norm_ge μ band.support
  have hf := two_disk band hp hone
  refine ⟨φ,μ,hm,hμ,hl,Radial.square_restrict le_rfl h1 hg hf (angular band),?_⟩
  apply CircleAverage.ae_disk_eq_one μ _ (Radial.square_equality le_rfl h1 hg hf (angular band)).2.1
  exact Eventually.of_forall fun θ => band.cap _ (by
    rw [norm_smul,CircleAverage.norm_n,mul_one,Real.norm_of_nonneg (by norm_num)])

end MarkedGaps.Planar
