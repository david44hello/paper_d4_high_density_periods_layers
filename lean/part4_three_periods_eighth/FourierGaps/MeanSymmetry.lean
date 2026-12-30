-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.StrainForm

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open scoped InnerProductSpace Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def gramTrace (V : Field4 L H) (x y : L) := ∑ i, ⟪V x i, V y i⟫_ℝ

def TraceSymmetry (V : Field4 L H) : Prop :=
  ∀ (e : L ≃+ L), (∀ v, ‖(e v).val‖ = ‖v.val‖) → ∀ x y, gramTrace V (e x) (e y) = gramTrace V x y

private def rowPair (a : Fin 4 → H) : (Fin 4 → H) →ₗ[ℝ] ℝ where
  toFun b := ∑ i, ⟪a i, b i⟫_ℝ
  map_add' b c := by
    simp only [Pi.add_apply, inner_add_right, Finset.sum_add_distrib]
  map_smul' r b := by
    change (∑ i, ⟪a i, r • b i⟫_ℝ) = r * ∑ i, ⟪a i, b i⟫_ℝ
    simp only [inner_smul_right, Finset.mul_sum]

private theorem rowPair_comm (a b : Fin 4 → H) :
    rowPair a b = rowPair b a := by
  change (∑ i, ⟪a i, b i⟫_ℝ) = ∑ i, ⟪b i, a i⟫_ℝ
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]

private theorem rowPair_stationarize (V : Field4 L H)
    (n : ℕ) (e : L ≃+ L) (he : ∀ v, ‖(e v).val‖ = ‖v.val‖)
    (a b : Fin 4 → H)
    (h : ∀ y : L, rowPair a (V (e y)) = rowPair b (V y)) (x : L) :
    rowPair a (stationarize (avgBall n) V (e x)) =
      rowPair b (stationarize (avgBall n) V x) := by
  have hsum : (∑ z ∈ avgBall n, rowPair a (V (e x + z))) =
      ∑ z ∈ avgBall n, rowPair b (V (x + z)) := by
    symm
    refine Finset.sum_equiv e.toEquiv ?_ ?_
    · intro z
      change z ∈ avgBall n ↔ e z ∈ avgBall n
      rw [mem_avgBall n z, mem_avgBall n (e z), he z]
    · intro z _
      change rowPair b (V (x + z)) = rowPair a (V (e x + e z))
      rw [← map_add e x z, h (x + z)]
  simp only [stationarize, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    movedField, map_sub, map_smul, map_sum, h x, hsum]

private theorem stepSq_eq_gramTrace (V : Field4 L H) (v : L) :
    stepSq V v = (gramTrace V v v - gramTrace V v 0) -
      (gramTrace V 0 v - gramTrace V 0 0) := by
  simp only [stepSq, displacement, zero_add, Pi.sub_apply,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left]
  simp only [inner_sub_right, gramTrace, Finset.sum_sub_distrib]

theorem TraceSymmetry.averaged {V : Field4 L H} (hs : TraceSymmetry V)
    (n : ℕ) (e : L ≃+ L) (he : ∀ v, ‖(e v).val‖ = ‖v.val‖) (v : L) :
    stepSq (stationarize (avgBall n) V) (e v) = stepSq (stationarize (avgBall n) V) v := by
  let W := stationarize (avgBall n) V
  have htrace (x y : L) :
      gramTrace W (e x) (e y) = gramTrace W x y := by
    change rowPair (W (e x)) (W (e y)) = rowPair (W x) (W y)
    refine rowPair_stationarize V n e he (W (e x)) (W x) ?_ y
    intro z
    rw [rowPair_comm (W (e x)) (V (e z)), rowPair_comm (W x) (V z)]
    refine rowPair_stationarize V n e he (V (e z)) (V z) ?_ x
    intro t
    exact hs e he z t
  have hv0 := htrace v 0
  have h0v := htrace 0 v
  rw [map_zero e] at hv0 h0v
  change stepSq W (e v) = stepSq W v
  rw [stepSq_eq_gramTrace W (e v), stepSq_eq_gramTrace W v,
    htrace v v, hv0, h0v]

end FourierGaps
