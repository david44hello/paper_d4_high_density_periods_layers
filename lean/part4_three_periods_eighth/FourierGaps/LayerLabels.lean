-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Definitions

@[expose] public section
noncomputable section

namespace FourierGaps

open D4GaussianOptimality

set_option autoImplicit false

theorem layer_labels {X : Config} {I : Type} (p : I → E4) (b : I → Frame)
    (e : I × (Fin 3 → ℤ) ≃ X.Site)
    (he : ∀ i n, X.pos (e (i, n)) = p i + shift (b i) n) :
    ∃ (l : I ↪ ℕ × ℕ) (p' : I → E4) (e' : I × (Fin 3 → ℤ) ≃ X.Site),
      (∀ i n, X.pos (e' (i, n)) = p' i + shift (b i) n) ∧
      (∀ i, ‖p' i‖ < ((l i).1 : ℝ)) ∧
      (∀ i, (l i).2 < (X.window (l i).1).card) ∧
      ∀ i n, ((l i).1 : ℝ) ≤ ‖p' i + shift (b i) n‖ + 1 := by
  classical
  -- Choose the least integer radius whose open ball meets each layer.
  let hit (i : I) (j : ℕ) : Prop :=
    ∃ n : Fin 3 → ℤ, ‖X.pos (e (i, n))‖ < (j : ℝ)
  have hex (i : I) : ∃ j : ℕ, hit i j := by
    obtain ⟨j, hj⟩ := exists_nat_gt ‖X.pos (e (i, 0))‖
    exact ⟨j, 0, hj⟩
  let r (i : I) : ℕ := Nat.find (hex i)
  have hfirst (i : I) :
      ∃ n : Fin 3 → ℤ, ‖X.pos (e (i, n))‖ < (r i : ℝ) :=
    Nat.find_spec (hex i)
  let m (i : I) : Fin 3 → ℤ := Classical.choose (hfirst i)
  have hm (i : I) : ‖X.pos (e (i, m i))‖ < (r i : ℝ) :=
    Classical.choose_spec (hfirst i)
  -- Enumerate the site occurrences in each finite window.
  let W (j : ℕ) : Finset X.Site := X.window (j : ℝ)
  let number (j : ℕ) : ↥(W j) ≃ Fin (W j).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (W j))
  have decode (j k : ℕ) (x : ↥(W j)) (y : ↥(W k))
      (h : (j, (number j x).val) = (k, (number k y).val)) :
      x.val = y.val := by
    have hjk : j = k := congrArg Prod.fst h
    subst k
    have hxy : (number j x).val = (number j y).val := congrArg Prod.snd h
    exact congrArg Subtype.val ((number j).injective (Fin.ext hxy))
  let a (i : I) : ↥(W (r i)) :=
    ⟨e (i, m i), Config.mem_window.mpr (hm i)⟩
  let label (i : I) : ℕ × ℕ := (r i, (number (r i) (a i)).val)
  have hinj : Function.Injective label := by
    intro i k h
    have hsite : e (i, m i) = e (k, m k) :=
      decode (r i) (r k) (a i) (a k) h
    exact congrArg Prod.fst (e.injective hsite)
  let l : I ↪ ℕ × ℕ := ⟨label, hinj⟩
  -- Translate the integer coordinates independently in each layer.
  let T : I × (Fin 3 → ℤ) ≃ I × (Fin 3 → ℤ) :=
    { toFun := fun z => (z.1, z.2 + m z.1)
      invFun := fun z => (z.1, z.2 - m z.1)
      left_inv := by
        rintro ⟨i, n⟩
        change (i, n + m i - m i) = (i, n)
        rw [add_sub_cancel_right]
      right_inv := by
        rintro ⟨i, n⟩
        change (i, n - m i + m i) = (i, n)
        rw [sub_add_cancel] }
  let e' : I × (Fin 3 → ℤ) ≃ X.Site := T.trans e
  let p' (i : I) : E4 := X.pos (e (i, m i))
  have he' (i : I) (n : Fin 3 → ℤ) :
      X.pos (e' (i, n)) = p' i + shift (b i) n := by
    change X.pos (e (i, n + m i)) =
      X.pos (e (i, m i)) + shift (b i) n
    rw [he i (n + m i), he i (m i), add_comm n (m i), add_assoc]
    simp only [shift, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]
  refine ⟨l, p', e', he', ?_, ?_, ?_⟩
  · intro i
    exact hm i
  · intro i
    exact (number (r i) (a i)).isLt
  · intro i n
    change (r i : ℝ) ≤ ‖p' i + shift (b i) n‖ + 1
    rw [← he' i n]
    cases hr : r i with
    | zero =>
        rw [Nat.cast_zero]
        exact add_nonneg (norm_nonneg _) zero_le_one
    | succ j =>
        have hj : (j : ℝ) ≤ ‖X.pos (e' (i, n))‖ := by
          apply le_of_not_gt
          intro hlt
          have hhit : hit i j := ⟨n + m i, hlt⟩
          have hle : r i ≤ j := Nat.find_min' (hex i) hhit
          rw [hr] at hle
          exact (Nat.lt_succ_self j).not_ge hle
        rw [Nat.cast_succ]
        exact add_le_add hj (le_refl (1 : ℝ))

end FourierGaps
