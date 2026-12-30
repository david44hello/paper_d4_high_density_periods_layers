-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CrossRegion

/-!
# Separating two nearby cells
Version 1.00. Straighten the common vertices. The strict quadratic gap at every
other vertex persists under the resulting change of coordinates.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical InnerProductSpace

theorem opposite_radii (d : E4) (i : Fin 4)
    (hp : radiusCell d (crossRef i true) = 1)
    (hm : radiusCell d (crossRef i false) = 1) : d = gridBasis 0 := by
  change ‖(plusEnd i).val - d‖ ^ 2 = 1 at hp
  change ‖(minusEnd i).val - d‖ ^ 2 = 1 at hm
  rw [plusEnd_val, show gridBasis 0 + gridBasis i - d =
    gridBasis 0 - d + gridBasis i by abel, norm_add_sq_real, endpoint_length] at hp
  rw [minusEnd_val, show gridBasis 0 - gridBasis i - d =
    gridBasis 0 - d - gridBasis i by abel, norm_sub_sq_real, endpoint_length] at hm
  have hz : ‖gridBasis 0 - d‖ ^ 2 = 0 := by linarith only [hp,hm]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm

theorem unique_face {d : E4} (hd : d ≠ gridBasis 0) :
    ∃ s : Fin 4 → Bool, ∀ (i : Fin 4) (b : Bool),
      radiusCell d (crossRef i b) = 1 → s i = b := by
  refine ⟨fun i => if radiusCell d (crossRef i true) = 1 then true else false, ?_⟩
  intro i b h
  cases b
  · exact ite_eq_right (fun hp => hd (opposite_radii _ _ hp h))
  · exact ite_eq_left h

theorem perturbed_radius {c d x y : E4} (hx : radiusCell c x = 1)
    (hd : 3 ≤ radiusCell d x) (hy : ‖y - x‖ ≤ 1/10) :
    radiusCell c y < radiusCell d y := by
  have h1 : ‖x-c‖ = 1 := by
    unfold radiusCell at hx
    nlinarith only [hx,norm_nonneg (x-c)]
  have h2 : 3 / 2 ≤ ‖x-d‖ := by
    unfold radiusCell at hd
    nlinarith only [hd,norm_nonneg (x-d)]
  have h3 : ‖y-c‖ ≤ 11 / 10 := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub y x c,h1,hy]
  have h4 : 14 / 10 ≤ ‖y-d‖ := by
    rw [norm_sub_rev] at hy
    linarith only [norm_sub_le_norm_sub_add_norm_sub x y d,h2,hy]
  unfold radiusCell
  exact pow_lt_pow_left₀ (by linarith only [h3,h4]) (norm_nonneg _) (by decide)

theorem straight_near {c : E4} {U : E4 ≃ₗ[ℝ] E4}
    (hu : ∀ z : E4, ‖U z - z‖ ≤ 1/200 * ‖z‖) (hc : ‖c‖ = 1) {x y : E4}
    (hx : ‖x‖ ≤ 10) (hy : ‖y-x‖ ≤ 1/1000) :
    ‖c + U (y-c) - x‖ ≤ 1/10 := by
  have hy' : ‖y‖ ≤ 11 := by
    have ht := norm_add_le (y-x) x
    rw [sub_add_cancel] at ht
    linarith only [hx,hy,ht]
  rw [show c + U (y-c) - x = (U (y-c) - (y-c)) + (y-x) by abel]
  refine (norm_add_le _ _).trans ?_
  linarith only [hu (y-c), hy, norm_sub_le y c, hy',hc]

end FourierGaps
