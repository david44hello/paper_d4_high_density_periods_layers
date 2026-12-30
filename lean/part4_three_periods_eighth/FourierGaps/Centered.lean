-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Statistics
public import FourierGaps.PeriodicCounting
public import FourierGaps.Neighbors
public import FourierGaps.PeriodOrbits

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory Filter
open scoped Classical ENNReal

private theorem centered_ae_zero {X : Config} (P : Presentation X)
    (stat : Config → ℝ) (hn : ∀ Y : Config, 0 ≤ stat Y)
    (hi : IntegrableOn (fun t : E4 => stat (X.translate t))
      (latticeFundDomain P.basis) volume)
    (hm : P.mean stat = 0) :
    ∀ᵐ t ∂(volume.restrict (latticeFundDomain P.basis)),
      stat (X.translate t) = 0 := by
  unfold Presentation.mean at hm
  have hv : (volume.real (latticeFundDomain P.basis))⁻¹ ≠ 0 :=
    (inv_pos.mpr P.volume_real_pos).ne'
  have hz : (∫ t in latticeFundDomain P.basis, stat (X.translate t)) = 0 :=
    (mul_eq_zero.mp hm).resolve_left hv
  have hn' : (0 : E4 → ℝ) ≤ᵐ[volume.restrict (latticeFundDomain P.basis)]
      (fun t : E4 => stat (X.translate t)) :=
    Eventually.of_forall fun t => hn (X.translate t)
  exact (integral_eq_zero_iff_of_nonneg_ae hn' hi).mp hz

private theorem centered_on_cell {X : Config} (P : Presentation X)
    {θ : ℝ} (hb : P.badMass θ = 0) (hs : P.strain θ = 0) :
    ∀ᵐ t ∂(volume.restrict (latticeFundDomain P.basis)),
      (X.translate t).Good θ ∧ (X.translate t).strain θ = 0 := by
  have hb' := centered_ae_zero P (fun Y : Config => Y.defect θ)
    (fun Y => Y.defect_nonneg θ) (defect_integrable X θ P.basis) hb
  have hs' := centered_ae_zero P (fun Y : Config => Y.strain θ)
    (fun Y => Y.strain_nonneg θ) (strain_integrable X θ P.basis) hs
  filter_upwards [hb', hs'] with t ht hz
  refine ⟨?_, hz⟩
  by_contra hbad
  change (X.translate t).defect θ = 0 at ht
  rw [Config.defect, ite_eq_right hbad] at ht
  have hp : 0 < 1 + ((X.translate t).population : ℝ) ^ 2 := by
    positivity
  exact hp.ne' ht

/-- A lattice shift permutes the occurrences while preserving motif labels. -/
private theorem centered_isPeriod {X : Config} (P : Presentation X)
    (n : Fin 4 → ℤ) : IsPeriod X (latticeShift P.basis n) := by
  let τ : Equiv.Perm (Fin P.size × (Fin 4 → ℤ)) :=
    Equiv.prodCongr (Equiv.refl (Fin P.size)) (Equiv.addRight n)
  refine ⟨(P.label.symm.trans τ).trans P.label, ?_⟩
  intro j
  obtain ⟨⟨i, k⟩, rfl⟩ := P.label.surjective j
  change X.pos (P.label (τ (P.label.symm (P.label (i, k))))) =
    X.pos (P.label (i, k)) + latticeShift P.basis n
  rw [P.label.symm_apply_apply]
  change X.pos (P.label (i, k + n)) =
    X.pos (P.label (i, k)) + latticeShift P.basis n
  rw [P.sites i (k + n), P.sites i k, add_assoc]
  simp only [latticeShift, Pi.add_apply, Int.cast_add, add_smul,
    Finset.sum_add_distrib]

/-- Pull a matching back along a position-preserving equivalence. -/
theorem centered_good_reindex {X Y : Config}
    (e : Y.Site ≃ X.Site)
    (he : ∀ j : Y.Site, Y.pos j = X.pos (e j))
    {θ : ℝ} (hg : X.Good θ) : Y.Good θ := by
  obtain ⟨g, A, B, f, hA, hB, hf⟩ := hg
  let C : Set Y.Site := e ⁻¹' A
  let r : C ≃ A :=
    Equiv.subtypeEquiv (p := fun j : Y.Site => j ∈ C)
      (q := fun j : X.Site => j ∈ A) e (fun _ => Iff.rfl)
  refine ⟨g, C, B, r.trans f, ?_, hB, ?_⟩
  · intro j hj
    rw [he j] at hj
    exact hA (e j) hj
  · intro j
    rw [he j.val]
    exact hf (r j)

/-- The image of a nearest star under a period permutation is a nearest
star with the same strain sum. -/
theorem centered_strainAt_period {X : Config} (hd : X.HalfDensity)
    {a : E4} (e : Equiv.Perm X.Site)
    (he : ∀ j : X.Site, X.pos (e j) = X.pos j + a)
    (i : X.Site) : X.strainAt (e i) = X.strainAt i := by
  have hdist (j : X.Site) :
      dist (X.pos (e i)) (X.pos (e j)) = dist (X.pos i) (X.pos j) := by
    rw [he i, he j, dist_add_right]
  obtain ⟨F, hF, hsum⟩ := hd.strainAt_attained i
  have hmem (j : X.Site) :
      e j ∈ F.map e.toEmbedding ↔ j ∈ F :=
    Finset.mem_map' (a := j) (s := F) e.toEmbedding
  have hG : X.nearest (e i) (F.map e.toEmbedding) := by
    refine ⟨by rw [Finset.card_map, hF.1], ?_, ?_⟩
    · intro hi
      exact hF.2.1 ((hmem i).mp hi)
    · intro j hj k hk hki
      obtain ⟨u, rfl⟩ := e.surjective j
      obtain ⟨v, rfl⟩ := e.surjective k
      rw [hdist u, hdist v]
      exact hF.2.2 u ((hmem u).mp hj) v
        (fun hv => hk ((hmem v).mpr hv))
        (fun hv => hki (congrArg e hv))
  rw [X.strainAt_eq_sum (e i) (F.map e.toEmbedding) hG, hsum,
    Finset.sum_map]
  refine Finset.sum_congr rfl ?_
  intro j _
  change (dist (X.pos (e i)) (X.pos (e j)) ^ 2 - 2) ^ 2 = _
  rw [hdist j]

private def centeredWeight (X : Config) (t : E4) (j : X.Site) : ℝ :=
  if X.pos j + t ∈ originCube then X.strainAt j else 0

private theorem centered_strain_sum {X : Config} {θ : ℝ} {t : E4}
    (hg : (X.translate t).Good θ) :
    (X.translate t).strain θ =
      2 * ∑' j : X.Site, centeredWeight X t j := by
  rw [Config.strain, ite_eq_left hg]
  change 2 * (∑' j : X.Site, if X.pos j + t ∈ originCube then
    (X.translate t).strainAt j else 0) = _
  simp only [Config.strainAt_translate, centeredWeight]

private theorem centered_shift {X : Config} (hd : X.HalfDensity)
    {a : E4} (ha : IsPeriod X a) {θ : ℝ} (t : E4)
    (h : (X.translate t).Good θ ∧ (X.translate t).strain θ = 0) :
    (X.translate (a + t)).Good θ ∧
      (X.translate (a + t)).strain θ = 0 := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨hg, hz⟩ := h
  have hpos (j : X.Site) :
      (X.translate (a + t)).pos j = (X.translate t).pos (e j) := by
    change X.pos j + (a + t) = X.pos (e j) + t
    rw [he j, add_assoc]
  have hg' : (X.translate (a + t)).Good θ :=
    centered_good_reindex (X := X.translate t)
      (Y := X.translate (a + t)) e hpos hg
  have hw (j : X.Site) :
      centeredWeight X (a + t) j = centeredWeight X t (e j) := by
    unfold centeredWeight
    rw [he j, add_assoc, centered_strainAt_period hd e he j]
  have hsum : (∑' j : X.Site, centeredWeight X (a + t) j) =
      ∑' j : X.Site, centeredWeight X t j := by
    refine Eq.trans ?_ (e.tsum_eq (centeredWeight X t))
    exact tsum_congr hw
  refine ⟨hg', ?_⟩
  rw [centered_strain_sum hg', hsum, ← centered_strain_sum hg]
  exact hz

/-- The exceptional set in the whole space is contained in the countable
union of the period translates of the exceptional set in the cell. -/
private theorem centered_ae_lift {X : Config} (P : Presentation X)
    (Q : E4 → Prop)
    (hcell : ∀ᵐ t ∂(volume.restrict (latticeFundDomain P.basis)), Q t)
    (hshift : ∀ (n : Fin 4 → ℤ) (t : E4),
      Q t → Q (latticeShift P.basis n + t)) :
    ∀ᵐ t ∂(volume : Measure E4), Q t := by
  let N : Set E4 := {t : E4 | ¬ Q t} ∩ latticeFundDomain P.basis
  have hN : volume N = 0 := by
    have h := ae_iff.mp hcell
    rw [Measure.restrict_apply' P.measurableSet_fundDomain] at h
    exact h
  let S : (Fin 4 → ℤ) → Set E4 :=
    fun n => (fun y : E4 => latticeShift P.basis n + y) '' N
  have hS : volume (⋃ n : Fin 4 → ℤ, S n) = 0 := by
    refine measure_iUnion_null fun n => ?_
    calc
      volume (S n) = volume N := by
        simp [S, Set.image_add_left]
      _ = 0 := hN
  have hcover :
      (⋃ n : Fin 4 → ℤ, P.tile (latticeShift P.basis n)) = Set.univ := by
    simpa only [zero_add] using P.iUnion_tile (0 : E4)
  apply ae_iff.mpr
  refine measure_mono_null ?_ hS
  intro t ht
  change ¬ Q t at ht
  have hm : t ∈ ⋃ n : Fin 4 → ℤ, P.tile (latticeShift P.basis n) := by
    rw [hcover]
    exact Set.mem_univ t
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hm
  obtain ⟨y, hy, rfl⟩ := hn
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  exact ⟨y, ⟨fun h => ht (hshift n y h), hy⟩, rfl⟩

theorem centered_cube_volume : volume originCube = 1 := by
  have heq : originCube = (WithLp.ofLp : E4 → (Fin 4 → ℝ)) ⁻¹'
      Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1) := by
    ext t
    simp [originCube, Set.mem_pi, Set.mem_Ico]
  have hmp := PiLp.volume_preserving_ofLp (Fin 4)
  have hmeas :
      MeasurableSet (Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [heq, hmp.measure_preimage hmeas.nullMeasurableSet, Real.volume_pi_Ico]
  simp

/-- Local finiteness makes the nonnegative strain series summable.
Its vanishing then forces each contribution in the cube to vanish. -/
private theorem centered_strainAt_zero {X : Config} {θ : ℝ} {t : E4}
    (hg : (X.translate t).Good θ)
    (hz : (X.translate t).strain θ = 0)
    (i : X.Site) (hi : X.pos i + t ∈ originCube) :
    X.strainAt i = 0 := by
  have ht : ‖t‖ ≤ ‖t‖ := le_rfl
  have hsum : Summable (centeredWeight X t) := by
    refine summable_of_ne_finset_zero (s := X.window (‖t‖ + 3)) ?_
    intro j hj
    unfold centeredWeight
    exact ite_eq_right (fun h => hj (X.in_window ht h))
  have hn (j : X.Site) : 0 ≤ centeredWeight X t j := by
    unfold centeredWeight
    split
    · exact X.strainAt_nonneg j
    · exact le_rfl
  rw [centered_strain_sum hg] at hz
  have hzero : (∑' j : X.Site, centeredWeight X t j) = 0 :=
    (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have hle : centeredWeight X t i ≤
      ∑' j : X.Site, centeredWeight X t j :=
    hsum.le_tsum i (fun j _ => hn j)
  rw [hzero, centeredWeight, ite_eq_left hi] at hle
  exact le_antisymm hle (X.strainAt_nonneg i)

/-- Every occurrence can be placed in the origin cube of a good translate,
and its nearest-star strain vanishes. -/
theorem centered_good {X : Config} (P : Presentation X) (hd : X.HalfDensity)
    {θ : ℝ} (hb : P.badMass θ = 0) (hs : P.strain θ = 0) (i : X.Site) :
    ∃ t : E4, X.pos i + t ∈ originCube ∧ (X.translate t).Good θ ∧
      X.strainAt i = 0 := by
  have hall : ∀ᵐ t ∂(volume : Measure E4),
      (X.translate t).Good θ ∧ (X.translate t).strain θ = 0 := by
    refine centered_ae_lift P
      (fun t : E4 => (X.translate t).Good θ ∧ (X.translate t).strain θ = 0)
      (centered_on_cell P hb hs) ?_
    intro n t h
    exact centered_shift hd (centered_isPeriod P n) t h
  have hc : ∃ᵐ t ∂(volume : Measure E4), X.pos i + t ∈ originCube := by
    apply frequently_ae_iff.mpr
    change volume ((fun t : E4 => X.pos i + t) ⁻¹' originCube) ≠ 0
    rw [measure_preimage_add volume (X.pos i) originCube, centered_cube_volume]
    exact one_ne_zero
  obtain ⟨t, hi, hg, hz⟩ := (hc.and_eventually hall).exists
  exact ⟨t, hi, hg, centered_strainAt_zero hg hz i hi⟩

end FourierGaps
