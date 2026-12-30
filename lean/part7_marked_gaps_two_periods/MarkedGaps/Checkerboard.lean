-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Rigidity
public import MarkedGaps.Lifting

/-!
# Two periods in four dimensions
Version 1.00. Apply the parallel-plane classification only after constructing the transverse lattice, then transfer rigidity to the original configuration.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps
open FourierGaps D4GaussianOptimality

/-- Theorem 1. Assume the planar certificate, the parallel-plane classification
and the one-ball theorem. A translation-bounded counting measure on four-space
with the unit gap and two independent periods spanning area at most two is a
translated orthogonal copy of the checkerboard. -/
theorem checkerboard_rigidity (cert : Packing.OpenAICertificate)
    (planes : ParallelRigidity) (ball : OneBallRigidity) : TwoPeriodRigidity := by
  rintro X hb hg ⟨a,b,ha,hb',hpos,hle⟩
  obtain ⟨ih,iv,p,q,v,w,h⟩ := PeriodPlane.exists_coordinates ha hb' hpos
  obtain ⟨D⟩ := Orbits.exists_decomposition hb h
  obtain ⟨Y,hy,filled⟩ := filled_limit (Reduced.contact hg h D cert hle)
  obtain ⟨Z,t,hv,hzb,hzg,off,label,hpos'⟩ := Lifting.lift hb hg h D hy
  have hplanes := planes_of_filled h filled off label (Z := Z) hpos'
  exact BallPassage.rigid_of_vague_translate ball hb hg hv (planes Z hzb hzg hplanes)

/-- Theorem 2. Assume the inputs of Theorem 1 and the Gaussian transfer.
For a locally finite counting measure of centered-ball density one half with
two independent periods of area at most 2 + σ, comparison holds after moving
each occurrence by at most ε whenever 0 < a ≤ a₀. The constants σ, ε and a₀
are positive and uniform. A periodic displaced configuration attaining
equality must be congruent to the checkerboard. -/
theorem gaussian_comparison (cert : Packing.OpenAICertificate)
    (planes : ParallelRigidity) (ball : OneBallRigidity)
    (transfer : GapReduction) : GaussianStability :=
  gaussian_of_rigidity transfer (checkerboard_rigidity cert planes ball)

end MarkedGaps
