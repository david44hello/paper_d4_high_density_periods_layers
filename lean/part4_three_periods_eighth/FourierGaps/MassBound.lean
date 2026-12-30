-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.DefectSites
public import FourierGaps.ClusterCount

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory
open scoped Classical

variable {X : Config}

private def massCube : Set E4 :=
  {x | ∀ k, 1 / 4 ≤ x k ∧ x k < 3 / 4}

private theorem massCube_measure :
    MeasurableSet massCube ∧ volume.real massCube = 1 / 16 := by
  have heq : massCube = (WithLp.ofLp : E4 → (Fin 4 → ℝ)) ⁻¹'
      Set.univ.pi (fun _ : Fin 4 => Set.Ico (1 / 4 : ℝ) (3 / 4)) := by
    ext x
    simp [massCube, Set.mem_pi, Set.mem_Ico]
  have hmp := PiLp.volume_preserving_ofLp (Fin 4)
  have hmeas :
      MeasurableSet (Set.univ.pi
        (fun _ : Fin 4 => Set.Ico (1 / 4 : ℝ) (3 / 4))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [heq]
  refine ⟨hmeas.preimage hmp.measurable, ?_⟩
  rw [Measure.real_def, hmp.measure_preimage hmeas.nullMeasurableSet,
    Real.volume_pi_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4 - 1 / 4)]
  norm_num

private theorem massCube_near {x y : E4} (hx : x ∈ massCube)
    (hd : dist x y ≤ 1 / 4) : y ∈ originCube := by
  rw [dist_eq_norm] at hd
  intro k
  have hcoord : ‖(x - y) k‖ ≤ ‖x - y‖ := by
    apply PiLp.norm_apply_le
  have hk : ‖x k - y k‖ ≤ 1 / 4 := hcoord.trans hd
  rw [Real.norm_eq_abs, abs_le] at hk
  have hxk : 1 / 4 ≤ x k ∧ x k < 3 / 4 := hx k
  constructor
  · linarith only [hxk.1, hk.2]
  · linarith only [hxk.2, hk.1]

private theorem massCube_subset : massCube ⊆ originCube := by
  intro x hx
  exact massCube_near hx (by rw [dist_self]; norm_num)

/-- Each contributing occurrence has its entire cluster in the origin
cube. On a good translate every contributing occurrence is visible. -/
private theorem massCube_bound (X : Config) (θ : ℝ) (t : E4) :
    (∑' i : X.Site, if X.pos i + t ∈ massCube then X.mass θ i else 0) ≤
      (X.translate t).defect θ := by
  have ht : ‖t‖ ≤ ‖t‖ := le_rfl
  let A : Finset X.Site :=
    (X.window (‖t‖ + 3)).filter (fun i => X.pos i + t ∈ originCube)
  have hA (i : X.Site) : i ∈ A ↔ X.pos i + t ∈ originCube := by
    unfold A
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨X.in_window ht h, h⟩⟩
  have hpop : ((X.translate t).population : ℝ) = (A.card : ℝ) := by
    rw [X.population_eq ht, Config.cellSum, ← Finset.sum_filter]
    simp [A]
  let c : ℝ := if (X.translate t).Good θ then 0 else (A.card : ℝ)
  have hc : 0 ≤ c := by
    unfold c
    split
    · exact le_rfl
    · exact Nat.cast_nonneg _
  have hm (i : X.Site) (hi : X.pos i + t ∈ massCube) :
      X.mass θ i ≤ c := by
    rw [Config.mass]
    by_cases hv : X.Visible θ i
    · rw [ite_eq_left hv]
      exact hc
    · have hb : ¬ (X.translate t).Good θ :=
        fun hg => hv ⟨t, massCube_subset hi, hg⟩
      have hsub : X.cluster θ (1 / 4) i ⊆ A := by
        intro j hj
        apply (hA j).mpr
        refine massCube_near hi ?_
        rw [dist_add_right]
        exact (Config.mem_cluster.mp hj).2
      unfold c
      rw [ite_eq_right hv, ite_eq_right hb]
      exact_mod_cast Finset.card_le_card hsub
  calc
    _ = ∑ i ∈ A, if X.pos i + t ∈ massCube then X.mass θ i else 0 := by
      refine tsum_eq_sum (s := A) (fun i hi => ?_)
      exact ite_eq_right (fun h => hi ((hA i).mpr (massCube_subset h)))
    _ ≤ ∑ _i ∈ A, c := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : X.pos i + t ∈ massCube
      · rw [ite_eq_left hi]
        exact hm i hi
      · rw [ite_eq_right hi]
        exact hc
    _ ≤ (X.translate t).defect θ := by
      rw [Finset.sum_const, nsmul_eq_mul, Config.defect, hpop]
      unfold c
      by_cases hg : (X.translate t).Good θ
      · simp only [ite_eq_left hg, mul_zero, le_refl]
      · simp only [ite_eq_right hg, sq]
        exact le_add_of_nonneg_left zero_le_one

theorem Presentation.cluster_mass_le (P : Presentation X) (hd : X.HalfDensity) (θ : ℝ) :
    P.siteMean (X.mass θ) ≤ 32 * P.badMass θ := by
  obtain ⟨hU, hvol⟩ := massCube_measure
  obtain ⟨hi, hmean⟩ := P.subcube_average hd massCube hU massCube_subset
    (X.mass θ) (P.mass_shift θ)
  have hD := site_integrable_law P (fun t => (X.translate t).defect θ)
    (defect_integrable X θ P.basis)
  have hle := integral_mono hi hD (massCube_bound X θ)
  rw [hvol] at hmean
  rw [Presentation.siteMean, P.badMass_integral]
  linarith only [hmean, hle]

end FourierGaps
