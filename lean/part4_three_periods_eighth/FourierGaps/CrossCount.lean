-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.CrossRegion
public import FourierGaps.DiagonalMultiplicity

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

theorem cross_count {I : Type} (S : Finset (I × latticeAut))
    (hlabels : ∀ i g h, (i,g) ∈ S → (i,h) ∈ S → g.val (plusEnd 0) = h.val (plusEnd 0))
    (hsite : ∀ p ∈ S, ∃ v : Fin 4 → Bool → I, ∀ q ∈ S, ∃ k b, q.1 = v k b) :
    3 * S.card ≤ Fintype.card latticeAut := by
  rcases S.eq_empty_or_nonempty with hS | ⟨p, hp⟩
  · rw [hS, Finset.card_empty, Nat.mul_zero]
    exact Nat.zero_le (Fintype.card latticeAut)
  obtain ⟨v, hv⟩ := hsite p hp
  let sites : Finset I := S.image Prod.fst
  let V : Fin 4 × Bool → I := fun x => v x.1 x.2
  have hsites : sites.card ≤ 8 := by
    have hsub : sites ⊆ Finset.univ.image V := by
      intro i hi
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨k, b, hkb⟩ := hv q hq
      exact Finset.mem_image.mpr ⟨(k, b), Finset.mem_univ (k, b), hkb.symm⟩
    calc
      sites.card ≤ (Finset.univ.image V).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin 4 × Bool)).card := Finset.card_image_le
      _ = 4 * 2 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      _ = 8 := rfl
  let fiber : I → Finset (I × latticeAut) :=
    fun i => S.filter (fun q => q.1 = i)
  have hsplit : S.card = ∑ i ∈ sites, (fiber i).card := by
    have hmaps : ∀ q ∈ S, q.1 ∈ sites :=
      fun q hq => Finset.mem_image_of_mem Prod.fst hq
    have hsum : (∑ _q ∈ S, (1 : ℕ)) =
        ∑ i ∈ sites, ∑ _q ∈ S.filter (fun q => q.1 = i), (1 : ℕ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) hmaps]
    simpa [fiber, nsmul_eq_mul] using hsum
  have hfiber (i : I) : 24 * (fiber i).card ≤ Fintype.card latticeAut := by
    let labels : Finset latticeAut := (fiber i).image Prod.snd
    have hfst (q : I × latticeAut) (hq : q ∈ fiber i) : q.1 = i :=
      (Finset.mem_filter.mp hq).2
    have hcard : (fiber i).card ≤ labels.card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro q hq
        exact Finset.mem_image_of_mem Prod.snd hq
      · intro q hq r hr he
        exact Prod.ext ((hfst q hq).trans (hfst r hr).symm) he
    have hmem (g : latticeAut) (hg : g ∈ labels) : (i, g) ∈ S := by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hg
      rw [← hfst q hq]
      exact (Finset.mem_filter.mp hq).1
    refine (Nat.mul_le_mul_left 24 hcard).trans (diagonal_multiplicity labels ?_)
    intro g hg h hh
    exact hlabels i g h (hmem g hg) (hmem h hh)
  refine le_of_mul_le_mul_left ?_ (Nat.succ_pos 7)
  calc
    8 * (3 * S.card) = 24 * S.card := (Nat.mul_assoc 8 3 S.card).symm
    _ = ∑ i ∈ sites, 24 * (fiber i).card := by
      rw [← Finset.mul_sum, ← hsplit]
    _ ≤ ∑ _i ∈ sites, Fintype.card latticeAut :=
      Finset.sum_le_sum fun i _ => hfiber i
    _ = sites.card * Fintype.card latticeAut := by
      simp
    _ ≤ 8 * Fintype.card latticeAut :=
      Nat.mul_le_mul_right (Fintype.card latticeAut) hsites

end FourierGaps
