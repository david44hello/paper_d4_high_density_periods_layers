-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservableCell

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open Filter
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {p q : Fin 4 → L} {T : L → H ≃ₗᵢ[ℝ] H} {V U : Field4 L H}
    {W : ℕ → Field4 L H}

theorem observeD_split (hc : CellCovariant p q T V)
    (hl : ∀ a, NaturalObservation a → Covariant T V a →
      Tendsto (fun n => a (W n)) atTop (𝓝 (a V - a U)))
    (ho : ∀ a b, NaturalObservation a → NaturalObservation b →
      ⟪a U, b V - b U⟫_ℝ = 0) :
    Tendsto (fun n => observeD p q (W n)) atTop (𝓝 (observeD p q V - observeD p q U)) := by
  have hinner (a b : Field4 L H →ₗ[ℝ] H)
      (ha : NaturalObservation a) (hb : NaturalObservation b)
      (ca : Covariant T V a) (cb : Covariant T V b) :
      Tendsto (fun n => ⟪a (W n), b (W n)⟫_ℝ) atTop
        (𝓝 (⟪a V, b V⟫_ℝ - ⟪a U, b U⟫_ℝ)) := by
    have hba : ⟪a V - a U, b U⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact ho b a hb ha
    rw [inner_sub_left] at hba
    have he : ⟪a V - a U, b V - b U⟫_ℝ =
        ⟪a V, b V⟫_ℝ - ⟪a U, b U⟫_ℝ := by
      rw [inner_sub_left, ho a b ha hb, sub_zero, inner_sub_right, sub_eq_zero.mp hba]
    rw [← he]
    exact (hl a ha ca).inner (hl b hb cb)
  have hsq (a : Field4 L H →ₗ[ℝ] H)
      (ha : NaturalObservation a) (ca : Covariant T V a) :
      Tendsto (fun n => ‖a (W n)‖ ^ 2) atTop
        (𝓝 (‖a V‖ ^ 2 - ‖a U‖ ^ 2)) := by
    simpa only [real_inner_self_eq_norm_sq] using hinner a a ha ha ca ca
  have hmul (c : ℝ) {f : ℕ → ℝ} {x y : ℝ}
      (h : Tendsto f atTop (𝓝 (x - y))) :
      Tendsto (fun n => c * f n) atTop (𝓝 (c * x - c * y)) := by
    rw [← mul_sub]
    exact tendsto_const_nhds.mul h
  simp only [observed_formula]
  rw [add_sub_add_comm]
  refine Tendsto.add (hmul 12 ?_) ?_
  · rw [← Finset.sum_sub_distrib]
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    exact hsq (halfDiff H p q i i) (halfDiff_natural p q i i) (hc.1 i)
  · rw [← Finset.sum_sub_distrib]
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine tendsto_finsetSum (Finset.univ.filter (fun k : Fin 4 => j < k)) fun k _ => ?_
    rw [add_sub_add_comm, sub_sub_sub_comm]
    refine Tendsto.add (Tendsto.sub (hmul 12 ?_) (hmul 24 ?_)) (hmul 4 ?_)
    · exact hsq (halfDiff H p q j k + halfDiff H p q k j)
        ((halfDiff_natural p q j k).add (halfDiff_natural p q k j))
        (hc.2.1 j k)
    · exact hinner (halfDiff H p q j j) (halfDiff H p q k k)
        (halfDiff_natural p q j j) (halfDiff_natural p q k k)
        (hc.1 j) (hc.1 k)
    · rw [← Finset.sum_sub_distrib]
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      exact hsq (halfMean H p q j i - halfMean H p q k i)
        ((halfMean_natural p q j i).sub (halfMean_natural p q k i))
        (hc.2.2 j k i)

theorem longSq_split (hc : LongCovariant T V)
    (hl : ∀ a, NaturalObservation a → Covariant T V a →
      Tendsto (fun n => a (W n)) atTop (𝓝 (a V - a U)))
    (ho : ∀ a b, NaturalObservation a → NaturalObservation b →
      ⟪a U, b V - b U⟫_ℝ = 0) (v : L) :
    Tendsto (fun n => longSq (W n) v) atTop (𝓝 (longSq V v - longSq U v)) := by
  let a := longitudinal H v
  have ha : NaturalObservation a := longitudinal_natural v
  have h := ho a a ha ha
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at h
  have he : ‖a V - a U‖ ^ 2 = ‖a V‖ ^ 2 - ‖a U‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, ho a a ha ha, sub_zero,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm, sub_eq_zero.mp h]
  change Tendsto (fun n => ‖a (W n)‖ ^ 2) atTop
    (𝓝 (‖a V‖ ^ 2 - ‖a U‖ ^ 2))
  rw [← he]
  exact (hl a ha (hc.longitudinal_covariant v)).norm.pow 2

theorem doubleSq_split (hc : SecondCovariant T V)
    (hl : ∀ a, NaturalObservation a → Covariant T V a →
      Tendsto (fun n => a (W n)) atTop (𝓝 (a V - a U)))
    (ho : ∀ a b, NaturalObservation a → NaturalObservation b →
      ⟪a U, b V - b U⟫_ℝ = 0) (u v : L) :
    Tendsto (fun n => doubleSq (W n) u v) atTop
      (𝓝 (doubleSq V u v - doubleSq U u v)) := by
  unfold doubleSq
  rw [← Finset.sum_sub_distrib]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  let a := mixedStep H u v i
  have ha : NaturalObservation a := mixedStep_natural u v i
  have h := ho a a ha ha
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at h
  have he : ‖a V - a U‖ ^ 2 = ‖a V‖ ^ 2 - ‖a U‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, ho a a ha ha, sub_zero,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm, sub_eq_zero.mp h]
  change Tendsto (fun n => ‖a (W n)‖ ^ 2) atTop
    (𝓝 (‖a V‖ ^ 2 - ‖a U‖ ^ 2))
  rw [← he]
  exact (hl a ha (hc.mixedStep_covariant u v i)).norm.pow 2

end FourierGaps
