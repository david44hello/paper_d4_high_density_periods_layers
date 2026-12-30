-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Rigidity
public import MarkedGaps.Law

/-!
# The planar marked gap and the square threshold
Version 1.00. Use the common sequence of expanding disks to obtain simultaneous site equations under a stationary probability law.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps
open Real MeasureTheory Vanish Planar

theorem stationary_square (μ : Measure Marked) [IsProbabilityMeasure μ]
    (hs : Marked.Stationary μ) (ha : ∀ᵐ X ∂μ, X.Admissible 1 (1/√2)) :
    ∀ᵐ X ∂μ, X.Square := by
  have he : ∀ᵐ X ∂μ, square_arc.Exact X 1 := by
    unfold Vanish.Arc.Exact
    rw [ae_all_iff]
    intro j
    refine Law.matches_ae hs _ width_pos width_zero ?_
    filter_upwards [ha] with X hx
    exact ⟨hx.1, square_sequence hx (square_arc.generated 1 j)⟩
  filter_upwards [ha,he] with X hx hm
  exact square_of_equations hx hm

/-- Theorem 3. For translation-bounded planar counts with Fourier transform
u times the point mass at zero on the open unit disk, u > 0, and unimodular
marks with zero transform on the open disk of radius 0 < h < 1, the density
bound holds. At h ≥ 1/√2 one has u ≥ 1. If also u = 1 then h = 1/√2, and
one obtains a square with alternating marks in a translated limit and almost
surely in every stationary law of these equality configurations. -/
theorem marked_gap : MarkedGapTheorem := by
  intro u h hu hh hh'
  refine ⟨marked_configuration u h hu hh hh',?_⟩
  intro he hq μ hμ hstat hconf
  have hf : h = 1/√2 := by
    obtain ⟨X,hx⟩ := hconf.exists
    exact (density hu hh hh' hx).2.2 he hq
  subst u h
  exact stationary_square μ hstat hconf

end MarkedGaps
