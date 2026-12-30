-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.ImportedZ.PartIIHorizontal

@[expose] public section
noncomputable section

namespace Layers.ImportedZ
open PartIIHorizontal FourierGaps FourierTransform
open scoped Classical

private lemma mark_eq {X : Config} (D : PlanarLayerDecomp X) (a : E2) (i : D.Layer) :
    layerMark D a i = Marks.chi (D.offset i) a := by
  unfold layerMark Marks.chi Marks.phase
  congr 1
  push_cast
  ring

private lemma weight_eq {X : Config} (D : PlanarLayerDecomp X) (i : D.Layer) :
    (layerWeight D i : ℂ) = ((area2 (D.basis i) / 2 : ℝ) : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, inv_div]
  rfl

/-- The unweighted series converges for every Schwartz test. The marked series
on the carrying layers is the restriction of Z's zero-extended sum. -/
theorem horizontal : Layers.Horizontal := by
  intro X hx D hA φ
  have td := transverse_data_of_unit_gap X hx.1 hx.2 D hA
  constructor
  · obtain ⟨_, hcount⟩ := td.local_count
    exact (summable_layer_schwartz td.local_finite hcount (𝓕 φ)).of_norm
  intro a ha _ hφ
  let S : Set D.Layer := {i | a ∈ DualLattice2 (D.basis i)}
  let f (i : D.Layer) := ((area2 (D.basis i) / 2 : ℝ) : ℂ)⁻¹ *
    ((𝓕 φ) (D.transverse i) * Marks.chi (D.offset i) a)
  apply (hasSum_subtype_iff_indicator (s := S) (f := f)).mpr
  refine (td.marked_gap a ha φ hφ.1 hφ.2).congr_fun fun i => ?_
  by_cases hi : a ∈ DualLattice2 (D.basis i)
  · rw [ite_eq_left hi, Set.indicator_of_mem (show i ∈ S from hi), weight_eq, mark_eq,
      mul_assoc, mul_comm (Marks.chi _ _)]
  · rw [ite_eq_right hi, Set.indicator_of_notMem (show i ∉ S from hi)]

end Layers.ImportedZ
