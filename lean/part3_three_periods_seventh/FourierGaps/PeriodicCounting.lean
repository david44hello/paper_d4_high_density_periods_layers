-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Frequency
public import FourierGaps.Counting

/-!
# Counting periodic configurations in balls

The translates of the half-open fundamental domain tile space separately
for each motif label. Summing the resulting volume bounds over the labels
counts every occurrence, including coincident occurrences.
-/

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory Filter Real
open scoped Topology ENNReal Classical

namespace Presentation

variable {X : Config}

/-- The real basis supplied by the four independent period vectors. -/
def periodBasis (P : Presentation X) : Module.Basis (Fin 4) ℝ E4 :=
  basisOfLinearIndependentOfCardEqFinrank P.independent
    (by simp [finrank_euclideanSpace])

theorem periodBasis_apply (P : Presentation X) (i : Fin 4) :
    P.periodBasis i = P.basis i := by
  simp [periodBasis]

/-- Coordinates in the period basis. -/
def coords (P : Presentation X) : E4 ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  P.periodBasis.equivFun

theorem sum_coords (P : Presentation X) (x : E4) :
    (∑ i : Fin 4, P.coords x i • P.basis i) = x := by
  change (∑ i : Fin 4, P.periodBasis.repr x i • P.basis i) = x
  simpa only [P.periodBasis_apply] using P.periodBasis.sum_repr x

theorem coords_sum (P : Presentation X) (t : Fin 4 → ℝ) :
    P.coords (∑ i : Fin 4, t i • P.basis i) = t := by
  obtain ⟨x, rfl⟩ := P.coords.surjective t
  rw [P.sum_coords x]

theorem coords_shift (P : Presentation X) (n : Fin 4 → ℤ) :
    P.coords (latticeShift P.basis n) = (fun i : Fin 4 => (n i : ℝ)) :=
  P.coords_sum (fun i : Fin 4 => (n i : ℝ))

theorem continuous_coord (P : Presentation X) (i : Fin 4) :
    Continuous (fun x : E4 => P.coords x i) := by
  have hlin : Continuous (P.coords : E4 →ₗ[ℝ] (Fin 4 → ℝ)) :=
    LinearMap.continuous_of_finiteDimensional _
  exact (continuous_apply i).comp hlin

theorem mem_fundDomain_iff (P : Presentation X) (x : E4) :
    x ∈ latticeFundDomain P.basis ↔
      ∀ i : Fin 4, 0 ≤ P.coords x i ∧ P.coords x i < 1 := by
  constructor
  · rintro ⟨t, ht, rfl⟩ i
    rw [P.coords_sum t]
    exact ht i
  · intro hx
    exact ⟨P.coords x, hx, (P.sum_coords x).symm⟩

theorem measurableSet_fundDomain (P : Presentation X) :
    MeasurableSet (latticeFundDomain P.basis) := by
  have heq : latticeFundDomain P.basis =
      ⋂ i : Fin 4, {x : E4 | 0 ≤ P.coords x i ∧ P.coords x i < 1} := by
    ext x
    simp only [P.mem_fundDomain_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine MeasurableSet.iInter fun i => ?_
  have hc := P.continuous_coord i
  exact (measurableSet_le measurable_const hc.measurable).inter
    (measurableSet_lt hc.measurable measurable_const)

/-- A uniform bound on the distance from a tile's base point. -/
def cellRadius (P : Presentation X) : ℝ :=
  ∑ i : Fin 4, ‖P.basis i‖

theorem cellRadius_nonneg (P : Presentation X) : 0 ≤ P.cellRadius :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_le_cellRadius (P : Presentation X) {x : E4}
    (hx : x ∈ latticeFundDomain P.basis) : ‖x‖ ≤ P.cellRadius := by
  obtain ⟨t, ht, rfl⟩ := hx
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (ht i).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (ht i).2.le

theorem volume_ne_top (P : Presentation X) :
    volume (latticeFundDomain P.basis) ≠ ⊤ := by
  have hsub : latticeFundDomain P.basis ⊆
      Metric.ball (0 : E4) (P.cellRadius + 1) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    linarith [P.norm_le_cellRadius hx]
  have hlt : volume (latticeFundDomain P.basis) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) measure_ball_lt_top
  exact hlt.ne

/-- The half-open period cell based at an arbitrary point. -/
def tile (P : Presentation X) (a : E4) : Set E4 :=
  (fun y : E4 => a + y) '' latticeFundDomain P.basis

theorem mem_tile_iff (P : Presentation X) (a x : E4) :
    x ∈ P.tile a ↔ x - a ∈ latticeFundDomain P.basis := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [add_sub_cancel_left]
  · intro hx
    exact ⟨x - a, hx, by change a + (x - a) = x; abel⟩

theorem measurableSet_tile (P : Presentation X) (a : E4) :
    MeasurableSet (P.tile a) := by
  rw [tile, Set.image_add_left]
  exact P.measurableSet_fundDomain.preimage (by fun_prop)

theorem tile_volume (P : Presentation X) (a : E4) :
    volume (P.tile a) = volume (latticeFundDomain P.basis) := by
  simp [tile, Set.image_add_left]

/-- The coordinate floors determine the unique tile in any shifted tiling. -/
theorem mem_shifted_tile_iff (P : Presentation X) (a : E4)
    (n : Fin 4 → ℤ) (x : E4) :
    x ∈ P.tile (a + latticeShift P.basis n) ↔
      ∀ i : Fin 4, ⌊P.coords (x - a) i⌋ = n i := by
  rw [P.mem_tile_iff, ← sub_sub, P.mem_fundDomain_iff,
    map_sub P.coords (x - a) (latticeShift P.basis n), P.coords_shift n]
  refine forall_congr' fun i => ?_
  rw [Pi.sub_apply, Int.floor_eq_iff]
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    constructor <;> linarith

theorem iUnion_tile (P : Presentation X) (a : E4) :
    (⋃ n : Fin 4 → ℤ, P.tile (a + latticeShift P.basis n)) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  let n : Fin 4 → ℤ := fun i => ⌊P.coords (x - a) i⌋
  exact Set.mem_iUnion.mpr ⟨n, (P.mem_shifted_tile_iff a n x).mpr (fun _ => rfl)⟩

theorem disjoint_tiles (P : Presentation X) (a : E4)
    {m n : Fin 4 → ℤ} (hmn : m ≠ n) :
    Disjoint (P.tile (a + latticeShift P.basis m))
      (P.tile (a + latticeShift P.basis n)) := by
  rw [Set.disjoint_left]
  intro x hm hn
  apply hmn
  funext i
  exact ((P.mem_shifted_tile_iff a m x).mp hm i).symm.trans
    ((P.mem_shifted_tile_iff a n x).mp hn i)

/-- The countably many period translates cover a set of positive volume. -/
theorem volume_pos (P : Presentation X) :
    0 < volume (latticeFundDomain P.basis) := by
  by_contra h
  have hz : volume (latticeFundDomain P.basis) = 0 :=
    le_antisymm (le_of_not_gt h) bot_le
  have hu : 0 < volume (Set.univ : Set E4) :=
    isOpen_univ.measure_pos volume Set.univ_nonempty
  apply hu.ne'
  rw [← P.iUnion_tile (0 : E4)]
  exact measure_iUnion_null fun n =>
    (P.tile_volume (0 + latticeShift P.basis n)).trans hz

theorem volume_real_pos (P : Presentation X) :
    0 < volume.real (latticeFundDomain P.basis) :=
  ENNReal.toReal_pos P.volume_pos.ne' P.volume_ne_top

/-- The occurrences in the ball carrying a fixed motif label. -/
def motifWindow (P : Presentation X) (i : Fin P.size) (r : ℝ) :
    Finset X.Site :=
  (X.window r).filter fun v => (P.label.symm v).1 = i

theorem mem_motifWindow (P : Presentation X) (i : Fin P.size)
    (r : ℝ) (v : X.Site) :
    v ∈ P.motifWindow i r ↔
      ‖X.pos v‖ < r ∧ (P.label.symm v).1 = i := by
  simp only [motifWindow, Finset.mem_filter, Config.mem_window]

/-- Partition a finite sum by motif labels, retaining all multiplicities. -/
theorem sum_motifWindow (P : Presentation X) (r : ℝ) (f : X.Site → ℝ) :
    (∑ i : Fin P.size, ∑ v ∈ P.motifWindow i r, f v) =
      ∑ v ∈ X.window r, f v := by
  simp only [motifWindow, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

/-- Tiles belonging to a single motif label are pairwise disjoint. -/
theorem motifWindow_disjoint (P : Presentation X) (i : Fin P.size) (r : ℝ) :
    Set.PairwiseDisjoint (P.motifWindow i r : Set X.Site)
      (fun v => P.tile (X.pos v)) := by
  have hlabel (v : X.Site) (hv : v ∈ P.motifWindow i r) :
      ∃ n : Fin 4 → ℤ, P.label (i, n) = v := by
    refine ⟨(P.label.symm v).2, ?_⟩
    rw [← ((P.mem_motifWindow i r v).mp hv).2]
    exact P.label.apply_symm_apply v
  intro u hu v hv huv
  obtain ⟨m, rfl⟩ := hlabel u hu
  obtain ⟨n, rfl⟩ := hlabel v hv
  have hmn : m ≠ n := fun h => huv (by rw [h])
  change Disjoint (P.tile (X.pos (P.label (i, m))))
    (P.tile (X.pos (P.label (i, n))))
  rw [P.sites i m, P.sites i n]
  exact P.disjoint_tiles (P.motif i) hmn

theorem volume_motifWindow_tiles (P : Presentation X) (i : Fin P.size) (r : ℝ) :
    volume.real (⋃ v ∈ P.motifWindow i r, P.tile (X.pos v)) =
      ((P.motifWindow i r).card : ℝ) * volume.real (latticeFundDomain P.basis) := by
  have hd := P.motifWindow_disjoint i r
  have hm : ∀ v ∈ P.motifWindow i r, MeasurableSet (P.tile (X.pos v)) :=
    fun v _ => P.measurableSet_tile (X.pos v)
  rw [measureReal_def, measure_biUnion_finset hd hm]
  simp [P.tile_volume, measureReal_def, nsmul_eq_mul, ENNReal.toReal_mul]

/-- Inner and outer ball estimates for one arbitrarily shifted period lattice. -/
theorem motif_count_bounds (P : Presentation X) (i : Fin P.size) (r : ℝ) :
    volume.real (Metric.ball (0 : E4) (r - P.cellRadius)) ≤
      ((P.motifWindow i r).card : ℝ) * volume.real (latticeFundDomain P.basis) ∧
    ((P.motifWindow i r).card : ℝ) * volume.real (latticeFundDomain P.basis) ≤
      volume.real (Metric.ball (0 : E4) (r + P.cellRadius)) := by
  have hlo : Metric.ball (0 : E4) (r - P.cellRadius) ⊆
      ⋃ v ∈ P.motifWindow i r, P.tile (X.pos v) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp
      (show x ∈ ⋃ n : Fin 4 → ℤ, P.tile (P.motif i + latticeShift P.basis n) by
        rw [P.iUnion_tile (P.motif i)]
        exact Set.mem_univ x)
    rw [← P.sites i n] at hn
    refine Set.mem_iUnion₂.mpr ⟨P.label (i, n), ?_, hn⟩
    apply (P.mem_motifWindow i r (P.label (i, n))).mpr
    constructor
    · obtain ⟨y, hy, heq⟩ := hn
      calc
        ‖X.pos (P.label (i, n))‖ = ‖x - y‖ := by
          rw [← heq, add_sub_cancel_right]
        _ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
        _ < r := by linarith [P.norm_le_cellRadius hy]
    · simp only [Equiv.symm_apply_apply]
  have hhi : (⋃ v ∈ P.motifWindow i r, P.tile (X.pos v)) ⊆
      Metric.ball (0 : E4) (r + P.cellRadius) := by
    intro x hx
    obtain ⟨v, hv, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hx
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_add_le _ _).trans_lt
      (add_lt_add_of_lt_of_le ((P.mem_motifWindow i r v).mp hv).1
        (P.norm_le_cellRadius hy))
  have hfin : volume (⋃ v ∈ P.motifWindow i r, P.tile (X.pos v)) < ⊤ :=
    lt_of_le_of_lt (measure_mono hhi) measure_ball_lt_top
  rw [← P.volume_motifWindow_tiles i r]
  exact ⟨measureReal_mono hlo hfin.ne, measureReal_mono hhi measure_ball_lt_top.ne⟩

/-- Summing the separate tiling estimates counts each occurrence once. -/
theorem count_bounds (P : Presentation X) (r : ℝ) :
    (P.size : ℝ) * volume.real (Metric.ball (0 : E4) (r - P.cellRadius)) ≤
      ((X.window r).card : ℝ) * volume.real (latticeFundDomain P.basis) ∧
    ((X.window r).card : ℝ) * volume.real (latticeFundDomain P.basis) ≤
      (P.size : ℝ) * volume.real (Metric.ball (0 : E4) (r + P.cellRadius)) := by
  have hsum :
      (∑ i : Fin P.size, ((P.motifWindow i r).card : ℝ) *
        volume.real (latticeFundDomain P.basis)) =
      ((X.window r).card : ℝ) * volume.real (latticeFundDomain P.basis) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      P.sum_motifWindow r (fun _ => volume.real (latticeFundDomain P.basis))
  have hconst (a : ℝ) : (P.size : ℝ) * a = ∑ _i : Fin P.size, a := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hsum,
    hconst (volume.real (Metric.ball (0 : E4) (r - P.cellRadius))),
    hconst (volume.real (Metric.ball (0 : E4) (r + P.cellRadius)))]
  exact ⟨Finset.sum_le_sum (fun i _ => (P.motif_count_bounds i r).1),
    Finset.sum_le_sum (fun i _ => (P.motif_count_bounds i r).2)⟩

/-- The limiting population density of any labelled periodic presentation. -/
theorem density_tendsto (P : Presentation X) :
    Tendsto (fun r : ℝ =>
      ((X.window r).card : ℝ) / volume.real (Metric.ball (0 : E4) r))
      atTop (𝓝 ((P.size : ℝ) / volume.real (latticeFundDomain P.basis))) := by
  let D : ℝ := volume.real (latticeFundDomain P.basis)
  let V : ℝ → ℝ := fun r => volume.real (Metric.ball (0 : E4) r)
  have hD : 0 < D := P.volume_real_pos
  have hV (r : ℝ) : 0 ≤ V r :=
    measureReal_nonneg (μ := volume) (s := Metric.ball (0 : E4) r)
  have hl := ((ball_volume_ratio (-P.cellRadius)).const_mul (P.size : ℝ)).div_const D
  have hu := ((ball_volume_ratio P.cellRadius).const_mul (P.size : ℝ)).div_const D
  rw [mul_one] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards with r
    change (P.size : ℝ) * (V (r + -P.cellRadius) / V r) / D ≤
      ((X.window r).card : ℝ) / V r
    rw [← sub_eq_add_neg, div_le_iff₀ hD, ← mul_div_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (P.count_bounds r).1 (hV r)
  · filter_upwards with r
    change ((X.window r).card : ℝ) / V r ≤
      (P.size : ℝ) * (V (r + P.cellRadius) / V r) / D
    rw [le_div_iff₀ hD, ← mul_div_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (P.count_bounds r).2 (hV r)

/-- At half density the period cell has volume twice the motif size. -/
theorem density_eq (P : Presentation X) (hd : X.HalfDensity) :
    volume.real (latticeFundDomain P.basis) = 2 * (P.size : ℝ) := by
  unfold Config.HalfDensity at hd
  have heq := tendsto_nhds_unique P.density_tendsto hd
  have h := (div_eq_iff P.volume_real_pos.ne').mp heq
  linarith

/-- A periodic presentation of half density has a nonempty motif. -/
theorem size_pos (P : Presentation X) (hd : X.HalfDensity) : 0 < P.size := by
  have h := P.volume_real_pos
  rw [P.density_eq hd] at h
  have hs : (0 : ℝ) < (P.size : ℝ) := by linarith
  exact_mod_cast hs

end Presentation

end FourierGaps
