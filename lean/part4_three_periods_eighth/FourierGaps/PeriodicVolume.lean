-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.PeriodicCounting

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory
open scoped Classical ENNReal

/-- Integrate three times the multiplicity of a finite family over a cell. -/
private theorem periodic_volume_finite {ι : Type} (S : ι → Set E4)
    (hS : ∀ j, MeasurableSet (S j)) (N : ℕ)
    (hc : ∀ x : E4, ∀ t : Finset ι,
      (∀ j ∈ t, x ∈ S j) → 3 * t.card ≤ N)
    (D : Set E4) (s : Finset ι) :
    (∑ j ∈ s, (3 : ℝ≥0∞) * volume (S j ∩ D)) ≤
      (N : ℝ≥0∞) * volume D := by
  let f (j : ι) : E4 → ℝ≥0∞ :=
    (S j).indicator (fun _ : E4 => (3 : ℝ≥0∞))
  have hf (j : ι) : Measurable (f j) :=
    measurable_const.indicator (hS j)
  have hle (x : E4) : (∑ j ∈ s, f j x) ≤ (N : ℝ≥0∞) := by
    let t : Finset ι := s.filter (fun j => x ∈ S j)
    have ht : 3 * t.card ≤ N :=
      hc x t (fun j hj => (Finset.mem_filter.mp hj).2)
    have heq : (∑ j ∈ s, f j x) = ∑ _j ∈ t, (3 : ℝ≥0∞) := by
      simp only [f, t, Set.indicator_apply, Finset.sum_filter]
    rw [heq, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact_mod_cast ht
  calc
    (∑ j ∈ s, (3 : ℝ≥0∞) * volume (S j ∩ D)) =
        ∑ j ∈ s, ∫⁻ x in D, f j x := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold f
      rw [lintegral_indicator_const (hS j), Measure.restrict_apply (hS j)]
    _ = ∫⁻ x in D, ∑ j ∈ s, f j x :=
      (lintegral_finsetSum (μ := volume.restrict D) (f := f) s
        (fun j _ => hf j)).symm
    _ ≤ ∫⁻ _x in D, (N : ℝ≥0∞) := by
      apply lintegral_mono
      intro x
      exact hle x
    _ = (N : ℝ≥0∞) * volume D :=
      setLIntegral_const D (N : ℝ≥0∞)

/-- The piece in tile `n` translates to the piece of label `-n` in the
base cell. Countable additivity recovers the entire original volume. -/
private theorem periodic_volume_slices {X : Config} (P : Presentation X)
    (V : (Fin 4 → ℤ) → Set E4) (hm : MeasurableSet (V 0))
    (ht : ∀ (m : Fin 4 → ℤ) (x : E4),
      x ∈ V m ↔ x - latticeShift P.basis m ∈ V 0) :
    (∑' n : Fin 4 → ℤ, volume (V (-n) ∩ latticeFundDomain P.basis)) =
      volume (V 0) := by
  let B (n : Fin 4 → ℤ) : Set E4 :=
    V 0 ∩ P.tile (0 + latticeShift P.basis n)
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro m n hmn
    exact (P.disjoint_tiles (0 : E4) hmn).mono
      Set.inter_subset_right Set.inter_subset_right
  have hmB (n : Fin 4 → ℤ) : MeasurableSet (B n) :=
    hm.inter (P.measurableSet_tile (0 + latticeShift P.basis n))
  have hu : (⋃ n : Fin 4 → ℤ, B n) = V 0 := by
    unfold B
    rw [← Set.inter_iUnion, P.iUnion_tile (0 : E4), Set.inter_univ]
  rw [← hu, measure_iUnion hd hmB]
  refine tsum_congr fun n => ?_
  have hneg : latticeShift P.basis (-n) = -latticeShift P.basis n := by
    simp only [latticeShift, Pi.neg_apply, Int.cast_neg, neg_smul,
      Finset.sum_neg_distrib]
  have heq : V (-n) ∩ latticeFundDomain P.basis =
      (fun x : E4 => latticeShift P.basis n + x) ⁻¹' B n := by
    ext x
    simp only [B, Set.mem_preimage, Set.mem_inter_iff, zero_add,
      P.mem_tile_iff, add_sub_cancel_left]
    rw [ht (-n) x, hneg, sub_neg_eq_add, add_comm x]
  rw [heq, measure_preimage_add volume (latticeShift P.basis n) (B n)]

set_option maxHeartbeats 600000 in
/-- A periodic measurable family with the stated multiplicity bound
has expected volume at most two thirds at half density. -/
theorem periodic_volume {X : Config} (P : Presentation X) (hd : X.HalfDensity)
    (Ω : X.Site → latticeAut → Set E4)
    (hm : ∀ i g, MeasurableSet (Ω i g))
    (ht : ∀ i m g x, x ∈ Ω (P.label (i,m)) g ↔
        x - latticeShift P.basis m ∈ Ω (P.label (i,0)) g)
    (hcount : ∀ x : E4, ∀ s : Finset (X.Site × latticeAut),
      (∀ p ∈ s, x ∈ Ω p.1 p.2) → 3 * s.card ≤ Fintype.card latticeAut) :
    expectation P (fun p => volume.real (Ω (P.label (p.1,0)) p.2)) ≤ 2 / 3 := by
  let D : Set E4 := latticeFundDomain P.basis
  let e : (Sample P × (Fin 4 → ℤ)) ↪ (X.Site × latticeAut) :=
    ⟨fun q => (P.label (q.1.1, -q.2), q.1.2), by
      intro a b hab
      change (P.label (a.1.1, -a.2), a.1.2) =
        (P.label (b.1.1, -b.2), b.1.2) at hab
      obtain ⟨hsite, hg⟩ := Prod.mk.inj hab
      obtain ⟨hi, hn⟩ := Prod.mk.inj (P.label.injective hsite)
      exact Prod.ext (Prod.ext hi hg) (neg_inj.mp hn)⟩
  let w (q : Sample P × (Fin 4 → ℤ)) : ℝ≥0∞ :=
    3 * volume (Ω (e q).1 (e q).2 ∩ D)
  have hslice (p : Sample P) :
      (∑' n : Fin 4 → ℤ, w (p,n)) =
        (3 : ℝ≥0∞) * volume (Ω (P.label (p.1,0)) p.2) := by
    change (∑' n : Fin 4 → ℤ, (3 : ℝ≥0∞) *
      volume (Ω (P.label (p.1,-n)) p.2 ∩ latticeFundDomain P.basis)) = _
    rw [ENNReal.tsum_mul_left]
    exact congrArg (fun z : ℝ≥0∞ => 3 * z)
      (periodic_volume_slices P (fun m => Ω (P.label (p.1,m)) p.2)
        (hm (P.label (p.1,0)) p.2) (fun m x => ht p.1 m p.2 x))
  have hsum :
      (∑ p : Sample P, (3 : ℝ≥0∞) * volume (Ω (P.label (p.1,0)) p.2)) ≤
        (Fintype.card latticeAut : ℝ≥0∞) * volume D := by
    calc
      _ = ∑' q : Sample P × (Fin 4 → ℤ), w q := by
        rw [tsum_prod' (f := w), tsum_fintype]
        exact Finset.sum_congr rfl fun p _ => (hslice p).symm
      _ ≤ (Fintype.card latticeAut : ℝ≥0∞) * volume D := by
        rw [tsum_eq_iSup_sum]
        refine iSup_le fun s => ?_
        have h := periodic_volume_finite
          (fun q : X.Site × latticeAut => Ω q.1 q.2)
          (fun q => hm q.1 q.2) (Fintype.card latticeAut) hcount D (s.map e)
        rw [Finset.sum_map] at h
        exact h
  have htop : (Fintype.card latticeAut : ℝ≥0∞) * volume D ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) P.volume_ne_top
  have hfin := ENNReal.sum_ne_top.mp (ne_top_of_le_ne_top htop hsum)
  have hreal :
      3 * (∑ p : Sample P, volume.real (Ω (P.label (p.1,0)) p.2)) ≤
        (Fintype.card latticeAut : ℝ) * volume.real (latticeFundDomain P.basis) := by
    have h := ENNReal.toReal_mono htop hsum
    rw [ENNReal.toReal_sum hfin] at h
    simpa only [D, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_natCast, Finset.mul_sum] using h
  rw [P.density_eq hd] at hreal
  have hcard : 0 < (Fintype.card (Sample P) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hsize := P.size_pos hd
    positivity
  rw [expectation, inv_mul_le_iff₀ hcard, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul]
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 3)
  exact hreal.trans_eq (by ring)

end FourierGaps
