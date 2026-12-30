-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.LinkTransport

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

theorem Atlas.sample_perm {X : Config} {θ : ℝ} {A : Atlas X θ} {P : Presentation X}
    (ha : A.Periodic P) (v : L) :
    ∃ e : Equiv.Perm (Sample P), ∀ p q : Sample P, A.OnMotif P v p q → e p = q := by
  classical
  have extend (s : Finset (Sample P)) :
      ∃ e : Equiv.Perm (Sample P),
        ∀ p ∈ s, ∀ q : Sample P, A.OnMotif P v p q → e p = q := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Equiv.refl (Sample P), ?_⟩
      intro p hp
      simp at hp
    | @insert p s hp ih =>
      obtain ⟨e, he⟩ := ih
      by_cases h : ∃ q : Sample P, A.OnMotif P v p q
      · obtain ⟨q, hpq⟩ := h
        refine ⟨e.trans (Equiv.swap (e p) q), ?_⟩
        intro r hr t hrt
        change Equiv.swap (e p) q (e r) = t
        rcases Finset.mem_insert.mp hr with rfl | hrs
        · rw [Equiv.swap_apply_left]
          exact Atlas.OnMotif.unique hpq hrt
        · have hrp : r ≠ p := by
            intro h
            exact hp (h ▸ hrs)
          have htq : t ≠ q := by
            intro h
            have hrq : A.OnMotif P v r q := h ▸ hrt
            exact hrp (Atlas.OnMotif.unique
              (Atlas.OnMotif.reverse ha hrq) (Atlas.OnMotif.reverse ha hpq))
          have her : e r = t := he r hrs t hrt
          have hne₁ : e r ≠ e p := fun h => hrp (e.injective h)
          have hne₂ : e r ≠ q := fun h => htq (her.symm.trans h)
          exact (Equiv.swap_apply_of_ne_of_ne hne₁ hne₂).trans her
      · refine ⟨e, ?_⟩
        intro r hr t hrt
        rcases Finset.mem_insert.mp hr with rfl | hrs
        · exact (h ⟨t, hrt⟩).elim
        · exact he r hrs t hrt
  obtain ⟨e, he⟩ := extend Finset.univ
  exact ⟨e, fun p q hpq => he p (Finset.mem_univ p) q hpq⟩

end FourierGaps
