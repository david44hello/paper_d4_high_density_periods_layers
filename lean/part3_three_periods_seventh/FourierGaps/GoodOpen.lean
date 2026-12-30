-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Defects
public import FourierGaps.Reference

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

private theorem good_cube_bound (x : E4)
    (hx : Metric.infDist x originCube ≤ 20) : ‖x‖ < 23 := by
  have hne : originCube.Nonempty := by
    refine ⟨(0 : E4), ?_⟩
    intro i
    change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1
    exact ⟨le_rfl, zero_lt_one⟩
  have hx' : Metric.infDist x originCube < 21 :=
    lt_of_le_of_lt hx (by norm_num)
  obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hne).mp hx'
  have hy_sq : ‖y‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      (∑ i : Fin 4, ‖y i‖ ^ 2) ≤ ∑ _i : Fin 4, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro i _
        obtain ⟨hlo, hhi⟩ := hy i
        rw [Real.norm_of_nonneg hlo]
        nlinarith only [hlo, hhi]
      _ = 4 := by norm_num [Fin.sum_univ_four]
  have hy_norm : ‖y‖ ≤ 2 := by
    nlinarith only [hy_sq, norm_nonneg y]
  have htri := dist_triangle x y (0 : E4)
  simp only [dist_zero_right] at htri
  linarith only [htri, hxy, hy_norm]

private theorem good_image_finite (g : E4 ≃ᵢ E4) (r : ℝ) :
    {v : D4 | ‖g (v : E4)‖ < r}.Finite := by
  have hf : {v : D4 | ‖(v : E4)‖ < r + ‖g 0‖}.Finite :=
    checkerboard.finite (r + ‖g 0‖)
  refine hf.subset ?_
  intro v hv
  change ‖g (v : E4)‖ < r at hv
  change ‖(v : E4)‖ < r + ‖g 0‖
  calc
    ‖(v : E4)‖ = dist (v : E4) (0 : E4) := (dist_zero_right _).symm
    _ = dist (g (v : E4)) (g 0) := (g.dist_eq (v : E4) 0).symm
    _ ≤ ‖g (v : E4)‖ + ‖g 0‖ := by
      rw [dist_eq_norm]
      exact norm_sub_le _ _
    _ < r + ‖g 0‖ := by linarith only [hv]

/-- A single positive translation margin suffices for all unmatched labels. -/
private theorem good_margin (ι : Type) (p : ι → E4)
    (hf : ∀ r : ℝ, {i : ι | ‖p i‖ < r}.Finite)
    (A : Set ι)
    (hA : ∀ i : ι, Metric.infDist (p i) originCube ≤ 20 → i ∈ A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : E4, ‖u‖ < ε →
      ∀ i : ι, Metric.infDist (p i + u) originCube ≤ 20 → i ∈ A := by
  -- Only these unmatched labels can enter the region under a shift of norm less than one.
  let S : Set ι := {i | ‖p i‖ < 24 ∧ i ∉ A}
  have hS : S.Finite := by
    refine (hf 24).subset ?_
    intro i hi
    exact hi.1
  let U : ι → Set E4 := fun i =>
    {u | 20 < Metric.infDist (p i + u) originCube}
  have hopen : IsOpen (⋂ i ∈ S, U i) := by
    refine hS.isOpen_biInter (f := U) ?_
    intro i _
    have hp : Continuous (fun u : E4 => p i + u) :=
      continuous_const.add continuous_id
    have hc : Continuous (fun u : E4 => Metric.infDist (p i + u) originCube) :=
      (Metric.continuous_infDist_pt originCube).comp hp
    exact isOpen_lt (continuous_const : Continuous (fun _ : E4 => (20 : ℝ))) hc
  have hzero : (0 : E4) ∈ ⋂ i ∈ S, U i := by
    refine Set.mem_iInter.mpr (fun i => Set.mem_iInter.mpr (fun hi => ?_))
    change 20 < Metric.infDist (p i + 0) originCube
    rw [add_zero]
    exact lt_of_not_ge (fun h => hi.2 (hA i h))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (0 : E4) hzero
  refine ⟨min ε 1, lt_min hε zero_lt_one, ?_⟩
  intro u hu i hi
  obtain ⟨huε, hu1⟩ := lt_min_iff.mp hu
  by_contra hmiss
  have hiS : i ∈ S := by
    refine ⟨?_, hmiss⟩
    calc
      ‖p i‖ = ‖p i + u - u‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖p i + u‖ + ‖u‖ := norm_sub_le _ _
      _ < 23 + 1 := add_lt_add (good_cube_bound (p i + u) hi) hu1
      _ = 24 := by norm_num
  have hub : u ∈ Metric.ball (0 : E4) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    exact huε
  have huU : u ∈ U i :=
    Set.mem_iInter.mp (Set.mem_iInter.mp (hball hub) i) hiS
  exact (not_lt_of_ge hi) huU

theorem open_good (X : Config) (θ : ℝ) :
    IsOpen {t : E4 | (X.translate t).Good θ} := by
  refine Metric.isOpen_iff.mpr ?_
  intro t ht
  change (X.translate t).Good θ at ht
  obtain ⟨g, A, B, e, hA, hB, he⟩ := ht
  obtain ⟨r, hr, hAr⟩ :=
    good_margin X.Site (fun i : X.Site => X.pos i + t)
      (X.translate t).finite A hA
  obtain ⟨s, hs, hBs⟩ :=
    good_margin D4 (fun v : D4 => g (v : E4))
      (good_image_finite g) B hB
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro t' ht'
  rw [Metric.mem_ball, dist_eq_norm] at ht'
  obtain ⟨htr, hts⟩ := lt_min_iff.mp ht'
  have hshift (x : E4) : x + t' = x + t + (t' - t) := by
    rw [add_assoc, add_comm t (t' - t), sub_add_cancel]
  change (X.translate t').Good θ
  refine ⟨g.trans (IsometryEquiv.addRight (t' - t)), A, B, e, ?_, ?_, ?_⟩
  · intro i hi
    change Metric.infDist (X.pos i + t') originCube ≤ 20 at hi
    rw [hshift (X.pos i)] at hi
    exact hAr (t' - t) htr i hi
  · intro v hv
    change Metric.infDist (g (v : E4) + (t' - t)) originCube ≤ 20 at hv
    exact hBs (t' - t) hts v hv
  · intro i
    change dist (X.pos i.val + t') (g (e i).val.val + (t' - t)) < θ
    rw [hshift (X.pos i.val), dist_add_right]
    exact he i

end FourierGaps
