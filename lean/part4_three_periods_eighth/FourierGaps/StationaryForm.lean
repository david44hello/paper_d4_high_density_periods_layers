-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.BoundaryLimit
public import FourierGaps.CutForm
public import FourierGaps.LiftForm

/-!
# Transferring the displacement bound to a stationary field
Version 1.00. Cut off the field on a finite set and let the relative boundary shrink.
The correlations may be arbitrary and the common Hilbert space need not be finite dimensional.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open Filter
open scoped InnerProductSpace Topology Classical

variable {E H : Type} [AddCommGroup E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem StationaryMoments.norm {V : Field4 E H} (h : StationaryMoments E H V)
    (x : E) (i : Fin 4) : ‖V x i‖ = ‖V 0 i‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  simpa only [zero_add] using congrArg Real.sqrt (h 0 0 x i i)

theorem finiteCoercive.stationary {B : E → Coeff4} (h : finiteCoercive B)
    (hb : Summable4 B) (S : ℕ → Finset E) (hs : ∀ n, (S n).Nonempty)
    (hS : ∀ v, Tendsto (fun n => lost (S n) v) atTop (𝓝 0))
    (V : Field4 E H) (hV : StationaryMoments E H V) : 0 ≤ rowForm B V 0 := by
  let f (v : E) := quad4 (B v) (displacement V 0 v)
  let g (v : E) := 2 * quad4 (B v) (V 0) - f v
  have hf : Summable f := by
    apply hb.bounded (fun v => displacement V 0 v) (fun i => ‖V 0 i‖ + ‖V 0 i‖)
    intro v i
    rw [displacement, Pi.sub_apply, zero_add]
    exact (norm_sub_le _ _).trans_eq (by rw [hV.norm v i])
  have hg : Summable g :=
    ((hb.bounded (fun _ => V 0) (fun i => ‖V 0 i‖) (fun _ _ => le_rfl)).mul_left 2).sub hf
  refine ge_of_tendsto (vanishing_boundary S hS f g hf hg) (Eventually.of_forall ?_)
  intro n
  let A := S n
  let W := cutField A V
  have hw : W.support.Finite := A.finite_toSet.subset fun x hx =>
    by_contra fun hx' => hx (ite_eq_right hx')
  have hcard : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (hs n)
  have H := mul_nonneg (inv_nonneg.mpr hcard.le) (h.lift hb W hw)
  unfold rowForm at H
  rw [← (hb.form W hw).tsum_comm (f := fun x v => quad4 (B v) (displacement W x v)), ← tsum_mul_left] at H
  have eq (v : E) :
      (A.card : ℝ)⁻¹ * (∑' x, quad4 (B v) (displacement W x v)) =
      f v + lost A v * g v := by
    rw [cut_form A V hV]
    unfold lost g f
    field_simp
  simp_rw [eq] at H
  exact H

end FourierGaps
