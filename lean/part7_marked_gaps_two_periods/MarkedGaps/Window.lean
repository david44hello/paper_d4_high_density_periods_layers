-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.DiscTrace

/-!
# Fourier polynomials and windowed amplitudes
Version 1.00. Cycle frequencies, negative Fourier sign. Labels are unimodular marks.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.Window
open MeasureTheory FourierTransform
open scoped ComplexConjugate InnerProductSpace SchwartzMap

def wave (p ξ : Plane) : ℂ := 𝐞 (-⟪ξ,p⟫_ℝ)

def poly (X : Marked) (w c : X.Site → ℂ) (I : Finset X.Site) (ξ : Plane) : ℂ :=
  ∑ i ∈ I, c i * w i * wave (X.pos i) ξ

def amp (X : Marked) (w c : X.Site → ℂ) (ξ : Plane) : ℂ :=
  ∑' i : X.Site, c i * w i * wave (X.pos i) ξ

def spectrum (X : Marked) (w c : X.Site → ℂ) (u : ℝ) : Measure Plane :=
  volume.withDensity (fun ξ => ENNReal.ofReal (‖amp X w c ξ‖^2 / u^2))

def Narrow (E : Set Plane) : Prop :=
  IsOpen E ∧ Bornology.IsBounded E ∧ ∀ x ∈ E, ∀ y ∈ E, dist x y < 1

def Cross (E F : Set Plane) (k : ℝ) : Prop :=
  ∀ x ∈ E, ∀ y ∈ F, dist x y < k

def Joint (X : Marked) (u : ℝ) (w v : X.Site → ℂ) (E F : Set Plane) : Prop :=
  ∀ (c : X.Site → ℂ) (I : Finset X.Site),
    (∫ ξ in E, ‖poly X w c I ξ‖^2) + (∫ ξ in F, ‖poly X v c I ξ‖^2) ≤
       u * ∑ i ∈ I, ‖c i‖^2

def Single (X : Marked) (u : ℝ) (w : X.Site → ℂ) (E : Set Plane) : Prop :=
  ∀ (c : X.Site → ℂ) (I : Finset X.Site),
    (∫ ξ in E, ‖poly X w c I ξ‖^2) ≤ u * ∑ i ∈ I, ‖c i‖^2

def Normalized (X : Marked) (u : ℝ) (c : X.Site → ℂ) : Prop :=
  Summable c ∧ (∀ i, 0 ≤ (c i).re ∧ (c i).im = 0) ∧
    HasSum (fun i => ‖c i‖^2) u

end MarkedGaps.Window
