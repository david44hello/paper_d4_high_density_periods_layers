-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.FullSampling
public import Layers.Boundary
public import Layers.ScalarPair

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


open MarkTests Sampling MeasureTheory

/-- A single relative-boundary disk sequence supports the finite family of
all coefficient tests. It can be chosen even when the selected set has
zero ambient density. -/
theorem scalar_limits (hS : MarkTests.ZFullSample) (hZ : ShortPair.ZScalarData) :
    ZScalarLimits := by
  intro X hX D hA P e u ne he m hm
  obtain ⟨p⟩ := ne
  have hu : 0 < u := by
    rw [← he p]
    exact half_pos (abs_pos.mpr (det2_ne_zero_of_indep (D.indep _)))
  have local_counts : ShortPair.LocalCounts (D.transverse ∘ e) := by
    obtain ⟨N,hN⟩ := (hZ hX D hA).1
    refine ⟨N, fun c s hs => ?_⟩
    rw [← Finset.card_map (f := e)]
    apply hN c
    intro j hj
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hj
    exact hs q hq
  obtain ⟨W⟩ := ShortPair.z_disks _ ⟨p⟩ local_counts
  obtain ⟨A⟩ := hS hX D hA
  let F := A.sections e hu he W
  let I := Kind × Marks.Signs × Fin 2 × Fin 2
  let c (i : I) := m i.1 i.2.1 i.2.2.1 i.2.2.2
  obtain ⟨s,hs,hlim⟩ := common_sections Boundary.vagueCompactness F c
    (fun i => hm _ _ _ _)
  refine ⟨_, F.subseq s, fun a b i j => ?_⟩
  obtain ⟨η,hη,hv⟩ := hlim (a,b,i,j)
  let := hη
  refine ⟨ScalarLimit.ofVague (F.subseq s) (m a b i j) η hv ?_⟩
  exact fun {_} hg => Boundary.scalar_gap hu local_counts W hs (hm a b i j) hg hv

end Layers
