-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Centered

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

def Config.Visible (X : Config) (θ : ℝ) (i : X.Site) : Prop :=
  ∃ t : E4, X.pos i + t ∈ originCube ∧ (X.translate t).Good θ

variable {X : Config}

theorem Presentation.perm_shift (P : Presentation X) (m : Fin 4 → ℤ) :
    ∃ e : Equiv.Perm X.Site, (∀ j, X.pos (e j) = X.pos j + latticeShift P.basis m) ∧
      ∀ i n, e (P.label (i,n)) = P.label (i,n+m) := by
  let τ : Equiv.Perm (Fin P.size × (Fin 4 → ℤ)) :=
    Equiv.prodCongr (Equiv.refl (Fin P.size)) (Equiv.addRight m)
  let e : Equiv.Perm X.Site := (P.label.symm.trans τ).trans P.label
  have hlabel (i : Fin P.size) (n : Fin 4 → ℤ) :
      e (P.label (i, n)) = P.label (i, n + m) := by
    change P.label (τ (P.label.symm (P.label (i, n)))) = P.label (τ (i, n))
    rw [P.label.symm_apply_apply]
  refine ⟨e, ?_, hlabel⟩
  intro j
  obtain ⟨⟨i, n⟩, rfl⟩ := P.label.surjective j
  rw [hlabel i n, P.sites i (n + m), P.sites i n, add_assoc]
  simp only [latticeShift, Pi.add_apply, Int.cast_add, add_smul,
    Finset.sum_add_distrib]

theorem Presentation.visible_shift (P : Presentation X) (θ : ℝ) (i : Fin P.size) (m : Fin 4 → ℤ) :
    X.Visible θ (P.label (i,m)) ↔ X.Visible θ (P.label (i,0)) := by
  have pull (n k : Fin 4 → ℤ) :
      X.Visible θ (P.label (i, n + k)) → X.Visible θ (P.label (i, n)) := by
    obtain ⟨e, he, hlabel⟩ := P.perm_shift k
    rintro ⟨t, ht, hg⟩
    have hpos (j : X.Site) :
        X.pos j + (latticeShift P.basis k + t) = X.pos (e j) + t := by
      rw [he j, add_assoc]
    refine ⟨latticeShift P.basis k + t, ?_, ?_⟩
    · rw [hpos (P.label (i, n)), hlabel i n]
      exact ht
    · exact centered_good_reindex (X := X.translate t)
        (Y := X.translate (latticeShift P.basis k + t)) e hpos hg
  constructor
  · simpa only [zero_add] using pull 0 m
  · simpa only [add_neg_cancel] using pull m (-m)

theorem Presentation.strainAt_shift (P : Presentation X) (hd : X.HalfDensity)
    (i : Fin P.size) (m : Fin 4 → ℤ) :
    X.strainAt (P.label (i,m)) = X.strainAt (P.label (i,0)) := by
  obtain ⟨e, he, hlabel⟩ := P.perm_shift m
  have h := centered_strainAt_period (X := X) (a := latticeShift P.basis m)
    hd e he (P.label (i, 0))
  rw [hlabel i 0, zero_add] at h
  exact h

end FourierGaps
