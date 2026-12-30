-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.SimplexWeight
public import FourierGaps.LatticePoisson

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory
open scoped Classical ENNReal Matrix

def coneRegion (c : E4) (v : Fin 4 → E4) : Set E4 :=
  {y | ∃ t ∈ openWeights, y = c + ∑ i, t i • (v i - c)}

/-- Positive rational lower bounds on all five barycentric coordinates
give a countable compact exhaustion, valid even for singular images. -/
private theorem cone_weight_image (f : (Fin 4 → ℝ) → E4) (hf : Continuous f) :
    MeasurableSet (f '' openWeights) ∧ volume (f '' openWeights) ≠ ⊤ := by
  let B (r : ℝ) : Set (Fin 4 → ℝ) :=
    Set.univ.pi (fun _ : Fin 4 => Set.Icc r 1)
  have hB (r : ℝ) : IsCompact (B r) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : openWeights ⊆ B 0 := by
    rintro t ⟨hpos, hsum⟩ i _
    have hi : t i ≤ ∑ j, t j :=
      Finset.single_le_sum (f := t) (fun j _ => (hpos j).le)
        (Finset.mem_univ i)
    exact ⟨(hpos i).le, hi.trans hsum.le⟩
  let K (r : ℝ) : Set (Fin 4 → ℝ) :=
    B r ∩ {t : Fin 4 → ℝ | ∑ i, t i ≤ 1 - r}
  have hK (r : ℝ) : IsCompact (K r) := by
    have hs : IsClosed {t : Fin 4 → ℝ | ∑ i, t i ≤ 1 - r} :=
      isClosed_le (by fun_prop) continuous_const
    exact (hB r).of_isClosed_subset ((hB r).isClosed.inter hs)
      Set.inter_subset_left
  have hU : openWeights =
      ⋃ q : {r : ℚ // 0 < (r : ℝ)}, K (q.val : ℝ) := by
    ext t
    constructor
    · intro ht
      have hpos : ∀ i, 0 < t i := ht.1
      have hsum : ∑ i, t i < 1 := ht.2
      obtain ⟨i, _, hi⟩ :=
        Finset.exists_min_image (Finset.univ : Finset (Fin 4)) t
          ⟨0, Finset.mem_univ 0⟩
      obtain ⟨q, hq, hlt⟩ :=
        exists_rat_btwn (lt_min (hpos i) (sub_pos.mpr hsum))
      have hqi : (q : ℝ) ≤ t i :=
        hlt.le.trans (min_le_left _ _)
      have hqs : (q : ℝ) ≤ 1 - ∑ j, t j :=
        hlt.le.trans (min_le_right _ _)
      refine Set.mem_iUnion.mpr ⟨⟨q, hq⟩, ?_⟩
      change t ∈ K (q : ℝ)
      refine ⟨fun j hj => ⟨hqi.trans (hi j (Finset.mem_univ j)),
        (hsub ht j hj).2⟩, ?_⟩
      change ∑ j, t j ≤ 1 - (q : ℝ)
      linarith only [hqs]
    · intro ht
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp ht
      have hp : 0 < (q.val : ℝ) := q.property
      have hs : ∑ i, t i ≤ 1 - (q.val : ℝ) := hq.2
      exact ⟨fun i => hp.trans_le (hq.1 i (Set.mem_univ i)).1,
        hs.trans_lt (sub_lt_self _ hp)⟩
  constructor
  · rw [hU, Set.image_iUnion]
    exact MeasurableSet.iUnion fun q =>
      ((hK (q.val : ℝ)).image hf).isClosed.measurableSet
  · have hle : volume (f '' openWeights) ≤ volume (f '' B 0) :=
      measure_mono (Set.image_mono hsub)
    exact (hle.trans_lt ((hB 0).image hf).measure_lt_top).ne

private theorem cone_det_toEuclideanLin (A : Matrix (Fin 4) (Fin 4) ℝ) :
    LinearMap.det A.toEuclideanLin = A.det := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm
  have hconj : A.toEuclideanLin =
      e.toLinearMap.comp (A.mulVecLin.comp e.symm.toLinearMap) := by
    ext v i
    simp [e, toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct]
  rw [hconj, LinearMap.det_conj, Matrix.det_mulVecLin]

theorem cone_measure (c : E4) (v : Fin 4 → E4) :
    MeasurableSet (coneRegion c v) ∧ volume (coneRegion c v) ≠ ⊤ ∧
      |(Matrix.of (fun i j : Fin 4 => (v j - c) i)).det| / 24 ≤
        volume.real (coneRegion c v) := by
  let b : Fin 4 → E4 := fun i => v i - c
  let f (t : Fin 4 → ℝ) : E4 := c + ∑ i, t i • b i
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hcone : coneRegion c v = f '' openWeights := by
    ext y
    constructor
    · rintro ⟨t, ht, hy⟩
      exact ⟨t, ht, hy.symm⟩
    · rintro ⟨t, ht, hy⟩
      exact ⟨t, ht, hy.symm⟩
  have hreg := cone_weight_image f hf
  rw [← hcone] at hreg
  refine ⟨hreg.1, hreg.2, ?_⟩
  let S : Set E4 := (WithLp.ofLp : E4 → (Fin 4 → ℝ)) ⁻¹' openWeights
  have hS : volume S = volume openWeights :=
    (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
      openWeights_measurable.nullMeasurableSet
  have hpre : (fun x : E4 => c + x) ⁻¹' coneRegion c v =
      (latticeMatrix b).toEuclideanLin '' S := by
    ext x
    change (c + x ∈ coneRegion c v) ↔ _
    constructor
    · rintro ⟨t, ht, hx⟩
      have he : x = ∑ i, t i • b i := add_left_cancel hx
      exact ⟨WithLp.toLp 2 t, ht,
        (latticeMatrix_apply b (WithLp.toLp 2 t)).trans he.symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨WithLp.ofLp y, hy,
        congrArg (fun z : E4 => c + z) (latticeMatrix_apply b y)⟩
  change |(latticeMatrix b).det| / 24 ≤ volume.real (coneRegion c v)
  rw [Measure.real_def, ← measure_preimage_add volume c (coneRegion c v),
    hpre, Measure.addHaar_image_linearMap volume (latticeMatrix b).toEuclideanLin S,
    cone_det_toEuclideanLin, hS, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  calc
    |(latticeMatrix b).det| / 24 =
        |(latticeMatrix b).det| * (1 / 24) := by
      rw [← mul_div_assoc, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left openWeights_volume (abs_nonneg _)

end FourierGaps
