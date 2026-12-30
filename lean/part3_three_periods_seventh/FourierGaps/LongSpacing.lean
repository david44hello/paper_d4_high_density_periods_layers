-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame
public import FourierGaps.ModeCoordinates
public import FourierGaps.NormalIndex

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Matrix

theorem ReducedThree.long {v x y z : E4} {u : ℝ} {b : Frame}
    (R : ReducedThree v u b x y z) (hu : 2 ≤ u) (hu6 : u^2 ≤ 6)
    (hl : 1-u^2/16 ≤ ‖z‖^2) :
    ∃ ξ, NormalIndex v x y z ξ ∧ ‖ξ‖ < 2 ∧ gramTwo x y < 3*(1-u^2/16)/16 := by
  obtain ⟨ξ, hn, he⟩ := normal_index R.normal
  have hξ : 0 < ‖ξ‖ := norm_pos_iff.mpr hn.nonzero
  have hV : 0 < Real.sqrt (gramTwo x y) := by
    rw [← he]
    exact mul_pos (LayerFrame.covol_pos R.normal.2.1) hξ
  have hshadow := normal_index_shadow R.normal hn he R.angle
  have hl' : 1-u^2/16 < (1/‖ξ‖)^2 + 25/96 := by
    linarith only [hl, R.reduced, hshadow, R.total]
  have hu0 : 0 < 2*u := by linarith only [hu]
  have hvol : 2*u*Real.sqrt (gramTwo x y)*(1/‖ξ‖) = 1 := by
    rw [← he, R.volume, one_div, one_div, ← mul_assoc (2*u),
      mul_inv_cancel₀ hu0.ne', one_mul, mul_inv_cancel₀ hξ.ne']
  obtain ⟨hd, hg⟩ := last_spacing (V := Real.sqrt (gramTwo x y)) (d := 1/‖ξ‖)
    hu hu6 (one_div_pos.mpr hξ) hV hvol hl'
  rw [Real.sq_sqrt (Real.sqrt_pos.mp hV).le] at hg
  refine ⟨ξ, hn, ?_, hg⟩
  linarith only [(lt_div_iff₀ hξ).mp hd]

theorem reduced_sign_bounds {p q : E4} {u : ℝ}
    (hu : 2 ≤ u) (hu6 : u^2 ≤ 6) (hm : 1-u^2/16 ≤ ‖p‖^2)
    (hpq : ‖p‖ ≤ ‖q‖) (ha : |2*⟪p,q⟫_ℝ| ≤ ‖p‖^2)
    (hg : gramTwo p q < 3*(1-u^2/16)/4) :
    ‖p‖^2 < 1-(u/2)^2/16 ∧ ‖q‖^2 < 1-(u/2)^2/16 := by
  have hs : 0 < ‖p‖^2 := by linarith only [hm, hu6]
  have hu4 : (2 : ℝ)^2 ≤ u^2 := pow_le_pow_left₀ (by norm_num) hu 2
  have hle := pow_le_pow_left₀ (norm_nonneg p) hpq 2
  have hangle := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hangle
  unfold gramTwo at hg
  have hbound :
      ‖p‖^2 * ‖q‖^2 < 3*(1-u^2/16)/4 + (‖p‖^2)^2/4 := by
    linarith only [hg, hangle]
  have hs1 : ‖p‖^2 ≤ 1 := by
    apply (sq_le_sq₀ hs.le zero_le_one).mp
    linarith only [hbound, mul_le_mul_of_nonneg_left hle hs.le, hu4]
  have hprod := mul_nonneg (sub_nonneg.mpr hm)
    (show 0 ≤ 3 - ‖p‖^2 by linarith only [hs1])
  have hq : ‖q‖^2 < 1-(u/2)^2/16 := by
    refine lt_of_mul_lt_mul_left ?_ hs.le
    linear_combination hbound + hprod / 4
  exact ⟨hle.trans_lt hq, hq⟩

end FourierGaps

end
