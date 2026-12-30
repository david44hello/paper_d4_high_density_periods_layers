-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ChartDisplacement

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

variable {X : Config} {θ : ℝ} {P : Presentation X} {A : Atlas X θ}

theorem Atlas.delta_shift (ha : A.Periodic P) (i : Fin P.size) (m : Fin 4 → ℤ)
    (g : latticeAut) (v : L) :
    A.delta (P.label (i,m)) g v = A.delta (P.label (i,0)) g v := by
  by_cases hs : ∃ j f, A.Link v (P.label (i,m)) g j f
  · obtain ⟨k, f, hlink⟩ := hs
    obtain ⟨⟨j, n⟩, rfl⟩ := P.label.surjective k
    have hbase := (Atlas.Link.shift (v := v) (i := i) (j := j)
      (g := g) (h := f) ha m n).mp hlink
    obtain ⟨e, he, hlabel⟩ := P.perm_shift m
    have hi := he (P.label (i,0))
    rw [hlabel i 0, zero_add] at hi
    have hj := he (P.label (j,n-m))
    rw [hlabel j (n-m), sub_add_cancel] at hj
    rw [hlink.delta_eq, hbase.delta_eq]
    simp only [Atlas.rotation, Atlas.axes, ha i m, hi, hj, add_sub_add_right_eq_sub]
  · have h0 : ¬ ∃ j f, A.Link v (P.label (i,0)) g j f := by
      rintro ⟨k, f, hlink⟩
      obtain ⟨⟨j, n⟩, rfl⟩ := P.label.surjective k
      refine hs ⟨P.label (j,n+m), f, ?_⟩
      apply (Atlas.Link.shift (v := v) (i := i) (j := j)
        (g := g) (h := f) ha m (n+m)).mpr
      rw [add_sub_cancel_right]
      exact hlink
    unfold Atlas.delta
    rw [dite_eq_right hs, dite_eq_right h0]

theorem Atlas.transport_on_motif (A : Atlas X θ) (p : Fin P.size × latticeAut)
    {R : ℝ} (hR : 1 ≤ R) (hr : X.Reliable θ R (P.label (p.1,0))) (v : L) (hv : ‖v.val‖ ≤ R) :
    ∃ q : Fin P.size × latticeAut, A.OnMotif P v p q := by
  obtain ⟨k, f, hlink, _, _⟩ := A.reliable_link hR hr p.2 v hv
  obtain ⟨⟨j, n⟩, rfl⟩ := P.label.surjective k
  exact ⟨(j,f), n, hlink⟩

end FourierGaps
