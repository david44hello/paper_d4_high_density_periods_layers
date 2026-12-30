-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Centered
public import FourierGaps.DualOrthogonality

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory
open scoped Classical ENNReal

variable {X : Config}

/-- The contribution of one occurrence is its weight times the normalized
volume of the intersection of its tile with the origin cube. -/
private theorem motif_site_integral (U : Set E4) (hU : MeasurableSet U)
    (P : Presentation X) (a : E4) (c : ℝ) :
    Integrable (fun t : E4 => if a + t ∈ U then c else 0) P.law ∧
    (∫ t : E4, (if a + t ∈ U then c else 0) ∂P.law) =
      (volume.real (latticeFundDomain P.basis))⁻¹ *
        (volume.real (U ∩ P.tile a) * c) := by
  let S : Set E4 := (fun t : E4 => a + t) ⁻¹' U
  have hm : MeasurableSet S :=
    hU.preimage (measurable_const.add measurable_id)
  have heq : (fun t : E4 => if a + t ∈ U then c else 0) =
      S.indicator (fun _ : E4 => c) := by
    funext t
    by_cases ht : a + t ∈ U
    · rw [ite_eq_left ht, Set.indicator_of_mem (show t ∈ S from ht)]
    · rw [ite_eq_right ht, Set.indicator_of_notMem (show t ∉ S from ht)]
  have hinter : S ∩ latticeFundDomain P.basis =
      (fun t : E4 => a + t) ⁻¹' (U ∩ P.tile a) := by
    ext t
    simp only [S, Set.mem_preimage, Set.mem_inter_iff, P.mem_tile_iff,
      add_sub_cancel_left]
  rw [heq]
  refine ⟨(integrable_const (μ := P.law) c).indicator hm, ?_⟩
  rw [Presentation.law, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, integral_indicator hm, setIntegral_const, smul_eq_mul]
  simp only [measureReal_def, Measure.restrict_apply hm, hinter,
    measure_preimage_add volume a (U ∩ P.tile a)]

/-- For each motif label, the tiles meeting the origin cube already belong
to the finite window of radius `P.cellRadius + 3`. Their intersections
with the cube form a measurable partition of the target set. -/
private theorem motif_tile_sum (U : Set E4) (hU : MeasurableSet U) (hu : U ⊆ originCube)
    (P : Presentation X) (i : Fin P.size) :
    (∑ j ∈ P.motifWindow i (P.cellRadius + 3),
      volume.real (U ∩ P.tile (X.pos j))) = volume.real U := by
  let r : ℝ := P.cellRadius + 3
  let S : X.Site → Set E4 := fun j => U ∩ P.tile (X.pos j)
  have hcover : (⋃ j ∈ P.motifWindow i r, S j) = U := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp hx
      exact hj.1
    · intro x hx
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp
        (show x ∈ ⋃ m : Fin 4 → ℤ,
            P.tile (P.motif i + latticeShift P.basis m) by
          rw [P.iUnion_tile (P.motif i)]
          exact Set.mem_univ x)
      rw [← P.sites i m] at hm
      refine Set.mem_iUnion₂.mpr ⟨P.label (i, m), ?_, ⟨hx, hm⟩⟩
      obtain ⟨t, ht, rfl⟩ := hm
      rw [Presentation.motifWindow, Finset.mem_filter]
      exact ⟨X.in_window (P.norm_le_cellRadius ht) (hu hx),
        by simp only [Equiv.symm_apply_apply]⟩
  have hdis : Set.PairwiseDisjoint (P.motifWindow i r : Set X.Site) S := by
    intro j hj k hk hjk
    have h : Disjoint (P.tile (X.pos j)) (P.tile (X.pos k)) :=
      P.motifWindow_disjoint i r hj hk hjk
    exact h.mono Set.inter_subset_right Set.inter_subset_right
  have hmeas : ∀ j ∈ P.motifWindow i r, MeasurableSet (S j) :=
    fun j _ => hU.inter (P.measurableSet_tile (X.pos j))
  have hfin : ∀ j ∈ P.motifWindow i r, volume (S j) ≠ ⊤ := by
    intro j _
    have hle : volume (S j) ≤ volume originCube :=
      measure_mono (Set.inter_subset_left.trans hu)
    rw [centered_cube_volume] at hle
    exact (lt_of_le_of_lt hle ENNReal.one_lt_top).ne
  have hsum : (∑ j ∈ P.motifWindow i r, volume (S j)) = volume U := by
    rw [← measure_biUnion_finset hdis hmeas, hcover]
  have h := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum hfin] at h
  exact h

/-- Grouping occurrences by motif label preserves multiplicities and
allows the common weight of each label to be factored out. -/
private theorem motif_weighted_sum (U : Set E4) (hU : MeasurableSet U) (hu : U ⊆ originCube)
    (P : Presentation X)
    (w : X.Site → ℝ)
    (hw : ∀ i m, w (P.label (i, m)) = w (P.label (i, 0))) :
    (∑ j ∈ X.window (P.cellRadius + 3),
      volume.real (U ∩ P.tile (X.pos j)) * w j) =
      ∑ i : Fin P.size, volume.real U * w (P.label (i, 0)) := by
  rw [← P.sum_motifWindow (P.cellRadius + 3)
    (fun j => volume.real (U ∩ P.tile (X.pos j)) * w j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← motif_tile_sum U hU hu P i,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : (P.label.symm j).1 = i :=
    ((P.mem_motifWindow i (P.cellRadius + 3) j).mp hj).2
  have hlabel : P.label (i, (P.label.symm j).2) = j := by
    rw [← hji]
    exact P.label.apply_symm_apply j
  have hjw := hw i (P.label.symm j).2
  rw [hlabel] at hjw
  rw [hjw]

/-- Mass transport from the normalized period cell to the unit cube
for arbitrary real weights constant on each motif label. -/
theorem Presentation.subcube_average (P : Presentation X) (hd : X.HalfDensity)
    (U : Set E4) (hU : MeasurableSet U) (hu : U ⊆ originCube)
    (w : X.Site → ℝ) (hw : ∀ i m, w (P.label (i, m)) = w (P.label (i, 0))) :
    Integrable (fun t => ∑' j : X.Site,
      if X.pos j + t ∈ U then w j else 0) P.law ∧
    2 * (∫ t, (∑' j : X.Site,
      if X.pos j + t ∈ U then w j else 0) ∂P.law) =
      volume.real U * ((P.size : ℝ)⁻¹ * ∑ i : Fin P.size, w (P.label (i, 0))) := by
  let A : Finset X.Site := X.window (P.cellRadius + 3)
  let f : X.Site → E4 → ℝ :=
    fun j t => if X.pos j + t ∈ U then w j else 0
  have hi : ∀ j ∈ A, Integrable (f j) P.law :=
    fun j _ => (motif_site_integral U hU P (X.pos j) (w j)).1
  have hcell : ∀ᵐ t ∂P.law, t ∈ latticeFundDomain P.basis := by
    have hz : (volume.restrict (latticeFundDomain P.basis))
        {t : E4 | t ∉ latticeFundDomain P.basis} = 0 :=
      ae_iff.mp (ae_restrict_mem P.measurableSet_fundDomain)
    rw [ae_iff, Presentation.law]
    change (volume (latticeFundDomain P.basis))⁻¹ *
      (volume.restrict (latticeFundDomain P.basis))
        {t : E4 | t ∉ latticeFundDomain P.basis} = 0
    rw [hz, mul_zero]
  have heq : (fun t : E4 => ∑ j ∈ A, f j t) =ᵐ[P.law]
      (fun t : E4 => ∑' j : X.Site,
        if X.pos j + t ∈ U then w j else 0) := by
    filter_upwards [hcell] with t ht
    symm
    refine tsum_eq_sum (s := A) (fun j hj => ?_)
    exact ite_eq_right (fun h => hj (X.in_window (P.norm_le_cellRadius ht) (hu h)))
  have hsum : (∫ t : E4, (∑ j ∈ A, f j t) ∂P.law) =
      (volume.real (latticeFundDomain P.basis))⁻¹ *
        ∑ i : Fin P.size, volume.real U * w (P.label (i, 0)) := by
    rw [integral_finsetSum A hi, ← motif_weighted_sum U hU hu P w hw,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (motif_site_integral U hU P (X.pos j) (w j)).2
  refine ⟨(integrable_finsetSum A hi).congr heq, ?_⟩
  rw [integral_congr_ae heq.symm, hsum, P.density_eq hd, ← Finset.mul_sum]
  have hn : 0 < (P.size : ℝ) := by
    exact_mod_cast P.size_pos hd
  field_simp

/-- Mass transport from the normalized period cell to the unit cube
for arbitrary real weights constant on each motif label. -/
theorem Presentation.motif_average (P : Presentation X) (hd : X.HalfDensity)
    (w : X.Site → ℝ) (hw : ∀ i m, w (P.label (i, m)) = w (P.label (i, 0))) :
    Integrable (fun t => ∑' j : X.Site,
      if X.pos j + t ∈ originCube then w j else 0) P.law ∧
    2 * (∫ t, (∑' j : X.Site,
      if X.pos j + t ∈ originCube then w j else 0) ∂P.law) =
      (P.size : ℝ)⁻¹ * ∑ i : Fin P.size, w (P.label (i, 0)) := by
  simpa only [Measure.real_def, centered_cube_volume, ENNReal.toReal_one, one_mul] using
    P.subcube_average hd originCube originCube_measurable Set.Subset.rfl w hw

end FourierGaps
