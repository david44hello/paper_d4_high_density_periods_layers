-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Recenter
public import FourierGaps.PairTransport

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

variable {X : Config} {θ : ℝ} {P : Presentation X} {A : Atlas X θ}

theorem Atlas.Link.shift (ha : A.Periodic P) {v : L} {i j : Fin P.size}
    {g h : latticeAut} (m n : Fin 4 → ℤ) :
    A.Link v (P.label (i,m)) g (P.label (j,n)) h ↔
      A.Link v (P.label (i,0)) g (P.label (j,n-m)) h := by
  obtain ⟨e, he, hlabel⟩ := P.perm_shift m
  have hi := he (P.label (i,0))
  rw [hlabel i 0, zero_add] at hi
  have hj := he (P.label (j,n-m))
  rw [hlabel j (n-m), sub_add_cancel] at hj
  have hsource := P.visible_shift θ i m
  have htarget := (P.visible_shift θ j n).trans (P.visible_shift θ j (n-m)).symm
  have hframe := (ha j n).trans (ha j (n-m)).symm
  constructor
  · intro l
    refine ⟨hsource.mp l.source, htarget.mp l.target, ?_, ?_, fun w => ?_⟩
    · simpa only [hi, hj, add_sub_add_right_eq_sub, Atlas.axes, ha i m] using l.forward
    · simpa only [hi, hj, add_sub_add_right_eq_sub, Atlas.axes, hframe] using l.backward
    · simpa only [Atlas.axes, ha i m, hframe] using l.close w
  · intro l
    refine ⟨hsource.mpr l.source, htarget.mpr l.target, ?_, ?_, fun w => ?_⟩
    · simpa only [hi, hj, add_sub_add_right_eq_sub, Atlas.axes, ha i m] using l.forward
    · simpa only [hi, hj, add_sub_add_right_eq_sub, Atlas.axes, hframe] using l.backward
    · simpa only [Atlas.axes, ha i m, hframe] using l.close w

def Atlas.OnMotif (A : Atlas X θ) (P : Presentation X) (v : L)
    (p q : Fin P.size × latticeAut) : Prop :=
  ∃ n, A.Link v (P.label (p.1,0)) p.2 (P.label (q.1,n)) q.2

theorem Atlas.OnMotif.unique {v : L} {p q s : Fin P.size × latticeAut}
    (hq : A.OnMotif P v p q) (hs : A.OnMotif P v p s) : q = s := by
  obtain ⟨n, hn⟩ := hq
  obtain ⟨m, hm⟩ := hs
  obtain ⟨hsite, hlabel⟩ := Atlas.Link.unique hn hm
  exact Prod.ext (congrArg (fun p : Fin P.size × (Fin 4 → ℤ) => p.1) (P.label.injective hsite)) hlabel

theorem Atlas.OnMotif.reverse (ha : A.Periodic P) {v : L} {p q : Fin P.size × latticeAut}
    (hq : A.OnMotif P v p q) : A.OnMotif P (-v) q p := by
  obtain ⟨n, hn⟩ := hq
  refine ⟨0 - n, ?_⟩
  exact (Atlas.Link.shift (v := -v) (i := q.1) (j := p.1)
    (g := q.2) (h := p.2) ha n 0).mp (Atlas.Link.reverse hn)

end FourierGaps
