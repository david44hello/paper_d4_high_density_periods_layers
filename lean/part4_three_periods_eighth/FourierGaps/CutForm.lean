-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FiniteQuadratic

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open scoped Classical InnerProductSpace

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [AddCommGroup E]

def cutField (S : Finset E) (V : Field4 E H) : Field4 E H :=
  fun x => if x ∈ S then V x else 0

theorem cut_form (S : Finset E) (V : Field4 E H) (h : StationaryMoments E H V)
    (B : Coeff4) (v : E) :
    (∑' x, quad4 B (displacement (cutField S V) x v)) =
      (S.card : ℝ) * quad4 B (displacement V 0 v) +
      (((S.filter fun x => x + v ∉ S).card : ℝ)) *
        (2 * quad4 B (V 0) - quad4 B (displacement V 0 v)) := by
  let a : ℝ := quad4 B (V 0)
  let d : ℝ := quad4 B (displacement V 0 v)
  let T : Finset E := S.filter fun x => x + v ∉ S
  have hv (x : E) : quad4 B (V x) = a := by
    have hs (y : E) : quad4 B (V (y + x)) = quad4 B (V y) := by
      simp only [quad4, h y y x]
    simpa only [a, zero_add] using hs 0
  have hd (x : E) : quad4 B (displacement V x v) = d := by
    have hs (y z : E) :
        quad4 B (V (y + x) - V (z + x)) = quad4 B (V y - V z) := by
      simp only [quad4, Pi.sub_apply, inner_sub_left, inner_sub_right,
        h y y x, h y z x, h z y x, h z z x]
    simpa only [d, displacement, zero_add, add_comm v x] using hs v 0
  have hneg (u : Fin 4 → H) : quad4 B (-u) = quad4 B u := by
    simp only [quad4, Pi.neg_apply, inner_neg_left, inner_neg_right, neg_neg]
  have hzero : quad4 B (0 : Fin 4 → H) = 0 := by
    simp [quad4]
  let F (U : Finset E) (c : ℝ) (x : E) : ℝ :=
    if x ∈ U then c else 0
  have hF (U : Finset E) (c : ℝ) :
      HasSum (F U c) ((U.card : ℝ) * c) := by
    have hsum : (∑ x ∈ U, F U c x) = (U.card : ℝ) * c := by
      calc
        (∑ x ∈ U, F U c x) = ∑ _x ∈ U, c := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          exact ite_eq_left hx
        _ = (U.card : ℝ) * c := by
          rw [Finset.sum_const, nsmul_eq_mul]
    rw [← hsum]
    apply hasSum_sum_of_ne_finset_zero
    intro x hx
    exact ite_eq_right hx
  have hshift : HasSum (fun x : E => F S a (x + v)) ((S.card : ℝ) * a) := by
    change HasSum (F S a ∘ Equiv.addRight v) ((S.card : ℝ) * a)
    exact (Equiv.addRight v).hasSum_iff.mpr (hF S a)
  have hpoint (x : E) :
      quad4 B (displacement (cutField S V) x v) =
        F S (d - a) x + F S a (x + v) + F T (2 * a - d) x := by
    by_cases hx : x ∈ S
    · by_cases hy : x + v ∈ S
      · have he : displacement (cutField S V) x v = displacement V x v := by
          simp [displacement, cutField, hx, hy]
        rw [he, hd x]
        simp [F, T, hx, hy]
      · have he : displacement (cutField S V) x v = -V x := by
          simp [displacement, cutField, hx, hy]
        rw [he, hneg (V x), hv x]
        simp [F, T, hx, hy]
        ring
    · by_cases hy : x + v ∈ S
      · simp [displacement, cutField, F, T, hx, hy, hv (x + v)]
      · simp [displacement, cutField, F, T, hx, hy, hzero]
  have htotal := ((hF S (d - a)).add hshift).add (hF T (2 * a - d))
  calc
    (∑' x, quad4 B (displacement (cutField S V) x v)) =
        ∑' x : E, (F S (d - a) x + F S a (x + v) + F T (2 * a - d) x) :=
      tsum_congr hpoint
    _ = (S.card : ℝ) * (d - a) + (S.card : ℝ) * a +
          (T.card : ℝ) * (2 * a - d) :=
      htotal.tsum_eq
    _ = (S.card : ℝ) * d + (T.card : ℝ) * (2 * a - d) := by
      ring

end FourierGaps
