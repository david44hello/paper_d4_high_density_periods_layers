-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FullBasis
public import FourierGaps.LayerNormal

/-!
# Horizontal frequencies and vertical traces
Version 1.00. Add an auxiliary normal period of length one half. Integration
over one reciprocal period then extracts just the original layer.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality FourierTransform
open scoped InnerProductSpace SchwartzMap Classical

def NormalFrame (v : E4) (b : Frame) : Prop :=
  ‖v‖ = 1 ∧ LinearIndependent ℝ b ∧ ∀ i, ⟪v,b i⟫_ℝ = 0

def halfPeriod (v : E4) (b : Frame) : Basis4 :=
  Fin.cons ((1/2 : ℝ) • v) b

def horizontal (v : E4) (x : E4) := x - ⟪v,x⟫_ℝ • v

def spectrum3 (v : E4) (b : Frame) : Set E4 :=
  {ξ | ⟪v,ξ⟫_ℝ = 0 ∧ ∀ i, ∃ m : ℤ, ⟪ξ,b i⟫_ℝ = m}

def phase4 (p y : E4) := Complex.exp (2 * Real.pi * Complex.I * (⟪p,y⟫_ℝ : ℂ))

def beam (v : E4) (χ : E4 → ℂ) (φ : 𝓢(ℝ, ℂ)) (x : E4) : ℂ :=
  χ (-horizontal v x) * φ ⟪v,x⟫_ℝ

def verticalPhase (t h : ℝ) := Complex.exp (-2 * Real.pi * Complex.I * (t:ℂ) * (h:ℂ))

def heightGap {ι : Type} (p : ι → ℝ) (w : ι → ℂ) (ρ r : ℝ) : Prop :=
  ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (-r) r →
    HasSum (fun i => w i * (𝓕 φ) (p i)) ((ρ:ℂ) * φ 0)

def LineTB {ι : Type} (p : ι → ℝ) : Prop :=
  ∃ N : ℕ, ∀ x : ℝ, ∃ s : Finset ι, s.card ≤ N ∧ ∀ i, |p i - x| ≤ 1 → i ∈ s

end FourierGaps
