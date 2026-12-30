-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Spectral

/-!
# Classification of the reduced shape
Version 1.00. The planar density bound gives the first minimum. The sector test and simultaneous disk estimates give exact endpoints.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.Spectral
open MeasureTheory Set Metric Real CircleAverage Moving

variable {μ ν ρ : Measure Plane} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
  [IsLocallyFiniteMeasure ρ] {x y z u : ℝ}

theorem height_lt (hx : 0 < x) : Square.h x < 1 :=
  Real.sqrt_lt' zero_lt_one |>.mpr (by linarith)

theorem height_le (hx : 1/2 ≤ x) : Square.h x ≤ 1/√2 := by
  apply Real.sqrt_le_iff.mpr
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  exact ⟨by positivity,by linarith⟩

theorem half_le_of_height (hh : Square.h x ≤ 1/√2) : 1/2 ≤ x := by
  by_cases hx : 0 ≤ 1-x
  · have h := pow_le_pow_left₀ (sqrt_nonneg _) hh 2
    rw [Real.sq_sqrt hx,div_pow, Real.sq_sqrt (by norm_num)] at h
    linarith
  linarith

theorem first_minimum (hx : 0 < x) (hu : u ≤ 1)
    (hμ : Band μ (Square.h x)) (hone : π/4 + gainAt μ (1/2) ≤ u) :
    1/2 ≤ x := by
  apply half_le_of_height
  by_contra! hlarge
  have hp := Radial.one_div_sqrt_two_mem.1.trans hlarge
  have hb := marked_bound hμ hp (height_lt hx) hone
  have hi := Radial.strictMonoOn_bound Radial.one_div_sqrt_two_mem
    ⟨hp,height_lt hx⟩ hlarge
  rw [Radial.bound_one_div_sqrt_two] at hi
  exact (hi.trans_le (hb.trans hu)).false

omit [IsLocallyFiniteMeasure ν] in
theorem diffraction_bounds (d : Estimates μ ν ρ (Square.h x) (Square.h y) (Square.e z) u)
    (hx : 1/2 ≤ x) (hu : u ≤ 1) : Square.DiffractionBounds x y z u := by
  intro he he' hh hk _ hT hH
  have hhk : Square.h x ^ 2 - Square.h y ^ 2 ≤ Square.T x y := by
    have hx' := Real.sqrt_pos.mp (lt_trans (by norm_num) hh : 0 < Square.h x)
    have hy' := Real.sqrt_pos.mp (lt_trans (by norm_num) hk : 0 < Square.h y)
    unfold Square.h Square.T
    rw [Real.sq_sqrt hx'.le,Real.sq_sqrt hy'.le]
    linarith
  have hmass : 0.29 < ρ.real {s | ‖s‖ < 0.40} := by
    have hset : {s : Plane | ‖s‖ < 0.40} = ball 0 0.40 := by ext; simp
    rw [hset]
    apply Square.mass_lower
    refine Square.mass_lower_of_projection (F := overlap 0.20 0.20) hu
      measurableSet_ball measure_ball_lt_top.ne
      (fun ξ _ => overlap_cap (by norm_num) _ ξ) (fun ξ hξ => ?_)
      (d.small _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith)) (Or.inr (by linarith)))
    apply disjoint_overlap
    simp only [mem_ball,dist_zero_right,not_lt] at hξ
    linarith
  have hs := Joint.sector_estimate μ ρ he he' hT (height_le hx) hh
    (lt_trans (by norm_num) hk) hhk d.diff.support d.first.support d.joint
  have hp : 0 < Square.h x := by linarith
  have hhH : Square.h x ≤ Square.H x z := by unfold Square.H; linarith
  have hF := two_disk d.first hp (d.one (1/2) (by norm_num) le_rfl)
  refine ⟨_,_,hmass.le,hs,?_⟩
  exact Radial.deficit_le_bound (η := radial μ) hp hhH (hH.trans (by norm_num))
    (ae_map_norm_ge μ d.first.support) hF (angular d.first)

theorem classify (d : Estimates μ ν ρ (Square.h x) (Square.h y) (Square.e z) u)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ x+y)
    (hu : 0 < u) (hu' : u ≤ 1) (hmin : √3/2 ≤ u)
    (hd : Determinant.det x y z = 1/u^2) :
    (x = 2/3 ∧ y = 2/3 ∧ z = 2/3 ∧ u = √3/2) ∨
    (x = 1/2 ∧ y = 1/2 ∧ z = 1 ∧ u = 1) := by
  have h1 := d.one (1/2) (by norm_num) le_rfl
  have hhalf := first_minimum hx hu' d.first h1
  have hD : Determinant.det x y z ≤ 4/3 := by
    have hsq := pow_le_pow_left₀ (by positivity) hmin 2
    rw [div_pow,Real.sq_sqrt (by norm_num)] at hsq
    rw [hd,div_le_iff₀ (by positivity)]
    linarith
  have hx' := (Determinant.bounds_of_det_le hhalf hxy hyz hz hD).1
  have hp : 0 < Square.h x := Real.sqrt_pos.mpr (by linarith)
  have hδ := (Square.slack_nonneg_iff x u).mpr (marked_bound d.first hp (height_lt hx) h1)
  exact Geometry.endpoints hhalf hxy hyz hz hu hu' hmin hd (real_gains d hhalf hxy hyz)
    hδ (diffraction_bounds d hhalf hu')

end MarkedGaps.Spectral
