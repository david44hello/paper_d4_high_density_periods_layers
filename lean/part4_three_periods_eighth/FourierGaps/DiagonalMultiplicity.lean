-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.DiagonalOrbit
public import D4GaussianOptimality.Witnesses

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

theorem diagonal_multiplicity (s : Finset latticeAut)
    (h : ∀ g ∈ s, ∀ f ∈ s, g.val (plusEnd 0) = f.val (plusEnd 0)) :
    24 * s.card ≤ Fintype.card latticeAut := by
  rcases s.eq_empty_or_nonempty with hs | ⟨a, ha⟩
  · rw [hs, Finset.card_empty, Nat.mul_zero]
    exact Nat.zero_le (Fintype.card latticeAut)
  have hmove (x : d4Shell 2) :
      ∃ t : latticeAut, ∀ g : ↥s, ((t * g.val).val (plusEnd 0)).val = x.val := by
    have hx := (mem_d4Shell_iff (m := 2) (v := x.val)).mp x.property
    let v : L := ⟨x.val, hx.1⟩
    have hv : ‖v.val‖ ^ 2 = 4 := by
      calc
        ‖v.val‖ ^ 2 = 2 * ((2 : ℕ) : ℝ) := hx.2
        _ = ((2 * 2 : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
        _ = 4 := by
          change ((4 : ℕ) : ℝ) = 4
          rw [Nat.cast_ofNat]
    obtain ⟨e, he, he0⟩ := diagonal_transitive v hv
    let b : latticeAut := ⟨e, he⟩
    refine ⟨b * a⁻¹, ?_⟩
    intro g
    change (e (a.val.symm (g.val.val (plusEnd 0)))).val = x.val
    rw [h g.val g.property a ha, a.val.symm_apply_apply (plusEnd 0)]
    exact congrArg (fun w : L => w.val) he0
  choose t ht using hmove
  let F : ↥(d4Shell 2) × ↥s → latticeAut :=
    fun p => t p.1 * p.2.val
  have hF : Function.Injective F := by
    rintro ⟨x, g⟩ ⟨y, f⟩ heq
    change t x * g.val = t y * f.val at heq
    have hxy : x = y := by
      apply Subtype.ext
      calc
        x.val = ((t x * g.val).val (plusEnd 0)).val := (ht x g).symm
        _ = ((t y * f.val).val (plusEnd 0)).val := by rw [heq]
        _ = y.val := ht y f
    subst y
    have hgf : g = f := Subtype.ext (mul_left_cancel heq)
    rw [hgf]
  have hcard := Fintype.card_le_of_injective F hF
  rw [Fintype.card_prod, Fintype.card_coe (d4Shell 2),
    Fintype.card_coe s, card_d4Shell_two] at hcard
  exact hcard

end FourierGaps
