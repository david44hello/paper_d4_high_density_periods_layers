-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame
public import FourierGaps.DoublePeriod

/-!
# Reindexing paired layers by an enlarged period lattice

Section 8.3. The two horizontal cosets at each level form a single
orbit of the enlarged lattice, with every occurrence counted once.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality

set_option autoImplicit false

namespace DoubleStack

private theorem pair_range_equiv {α β : Type} (f : α → E4) (g : β → E4)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : Set.range f = Set.range g) :
    ∃ e : β ≃ α, ∀ m : β, f (e m) = g m := by
  have hpre (m : β) : ∃ a : α, f a = g m := by
    change g m ∈ Set.range f
    rw [hr]
    exact ⟨m, rfl⟩
  choose e he using hpre
  have hi : Function.Injective e := by
    intro m l h
    apply hg
    rw [← he m, ← he l, h]
  have hs : Function.Surjective e := by
    intro a
    have ha : f a ∈ Set.range g := by
      rw [← hr]
      exact ⟨a, rfl⟩
    obtain ⟨m, hm⟩ := ha
    exact ⟨m, hf ((he m).trans hm)⟩
  exact ⟨Equiv.ofBijective e ⟨hi, hs⟩, he⟩

variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
variable (P : DoubleStack D b)

-- The coset hypotheses suffice without hp : P.τ = 0 or hu : 0 < u.
theorem reindex_period
    (hx : P.offset ∉ Set.range (shift b))
    (hx2 : P.offset + P.offset ∈ Set.range (shift b))
    (hs : ∀ n, P.point n true - P.point n false - P.offset ∈ Set.range (shift b)) :
    Layers X (u/2) := by
  obtain ⟨c, hc, hv, hcoset⟩ :=
    double_period (b := b) (x := P.offset) P.normal.2.1 hx2 hx
  have hb : Function.Injective (shift b) :=
    PeriodOrbits.shift_injective b P.normal.2.1
  have hc' : Function.Injective (shift c) :=
    PeriodOrbits.shift_injective c hc
  have hlevel (n : ℤ) :
      ∃ e : (Fin 3 → ℤ) ≃ Bool × (Fin 3 → ℤ),
        ∀ m : Fin 3 → ℤ, P.point n (e m).1 + shift b (e m).2 =
          P.point n false + shift c m := by
    obtain ⟨k, hk⟩ := hs n
    let f : Bool × (Fin 3 → ℤ) → E4 :=
      fun a => P.point n a.1 + shift b a.2 - P.point n false
    have hfalse (m : Fin 3 → ℤ) : f (false, m) = shift b m := by
      change P.point n false + shift b m - P.point n false = shift b m
      exact add_sub_cancel_left _ _
    have htrue (m : Fin 3 → ℤ) :
        f (true, m) = shift b (m + k) + P.offset := by
      change P.point n true + shift b m - P.point n false =
        shift b (m + k) + P.offset
      rw [PeriodOrbits.shift_add b m k, hk]
      abel
    have hsep (m l : Fin 3 → ℤ) : f (false, m) ≠ f (true, l) := by
      intro h
      rw [hfalse m, htrue l] at h
      have hsum : shift b (m - (l + k)) + shift b (l + k) =
          P.offset + shift b (l + k) := by
        rw [← PeriodOrbits.shift_add b (m - (l + k)) (l + k),
          sub_add_cancel, h, add_comm (shift b (l + k)) P.offset]
      exact hx ⟨m - (l + k), add_right_cancel hsum⟩
    have hf : Function.Injective f := by
      rintro ⟨i, m⟩ ⟨j, l⟩ h
      cases i <;> cases j
      · rw [hfalse m, hfalse l] at h
        exact Prod.ext rfl (hb h)
      · exact False.elim (hsep m l h)
      · exact False.elim (hsep l m h.symm)
      · rw [htrue m, htrue l] at h
        have hmk : m + k = l + k := hb (add_right_cancel h)
        exact Prod.ext rfl (add_right_cancel hmk)
    have hr : Set.range f = Set.range (shift c) := by
      apply Set.ext
      intro y
      rw [hcoset y]
      constructor
      · rintro ⟨⟨i, m⟩, rfl⟩
        cases i
        · exact Or.inl ⟨m, (hfalse m).symm⟩
        · exact Or.inr ⟨m + k, by rw [htrue m, add_sub_cancel_right]⟩
      · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
        · exact ⟨(false, m), (hfalse m).trans hm⟩
        · refine ⟨(true, m - k), ?_⟩
          rw [htrue (m - k), sub_add_cancel, hm, sub_add_cancel]
    obtain ⟨e, he⟩ := pair_range_equiv f (shift c) hf hc' hr
    refine ⟨e, fun m => ?_⟩
    have hm : P.point n (e m).1 + shift b (e m).2 - P.point n false =
        shift c m := he m
    exact (sub_eq_iff_eq_add.mp hm).trans (add_comm (shift c m) (P.point n false))
  choose e he using hlevel
  let unpair : ℤ × (Fin 3 → ℤ) ≃ ℤ × (Bool × (Fin 3 → ℤ)) :=
    { toFun := fun a => (a.1, e a.1 a.2)
      invFun := fun a => (a.1, (e a.1).symm a.2)
      left_inv := by
        rintro ⟨n, m⟩
        change (n, (e n).symm (e n m)) = (n, m)
        rw [Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨n, a⟩
        change (n, e n ((e n).symm a)) = (n, a)
        rw [Equiv.apply_symm_apply] }
  let labels : ℤ × (Fin 3 → ℤ) ≃ D.I × (Fin 3 → ℤ) :=
    (unpair.trans (Equiv.prodAssoc ℤ Bool (Fin 3 → ℤ)).symm).trans
      (Equiv.prodCongr P.e (Equiv.refl (Fin 3 → ℤ)))
  have hv' : covol c = 2 * (u/2) := by
    rw [hv, P.volume, mul_div_assoc]
  refine ⟨ℤ, fun n => P.point n false, fun _ => c, labels.trans D.e,
    fun _ => ⟨hc, hv'⟩, fun _ _ => rfl, ?_⟩
  intro n m
  change X.pos (D.e (P.e (n, (e n m).1), (e n m).2)) =
    P.point n false + shift c m
  rw [D.pos, P.fixed]
  exact he n m

end DoubleStack
end FourierGaps
