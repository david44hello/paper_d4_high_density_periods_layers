-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

noncomputable section

namespace FourierGaps

set_option autoImplicit false

private theorem tsum_subtype_remainder_le {α : Type}
    (s : Set α) (f F : α → ℝ)
    (hf : Summable f) (hF : Summable F)
    (hF0 : ∀ i, 0 ≤ F i)
    (h : ∀ i, i ∉ s → |f i| ≤ F i) :
    |(∑' i, f i) - ∑' i : s, f i.val| ≤ ∑' i, F i := by
  classical
  have hbound (i : α) : ‖f i - s.indicator f i‖ ≤ F i := by
    by_cases hi : i ∈ s
    · rw [Set.indicator_of_mem hi, sub_self, norm_zero]
      exact hF0 i
    · rw [Set.indicator_of_notMem hi, sub_zero, Real.norm_eq_abs]
      exact h i hi
  have hd : Summable (fun i => f i - s.indicator f i) :=
    Summable.of_norm_bounded hF hbound
  have hi : Summable (s.indicator f) := by
    have hsub : Summable (fun i => f i - (f i - s.indicator f i)) :=
      hf.sub hd
    simpa only [sub_sub_cancel] using hsub
  rw [tsum_subtype, ← hf.tsum_sub hi, ← Real.norm_eq_abs]
  have hn := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hbound hF
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hbound hF)

theorem paired_tsum {ι κ : Type} (f : ι → ℝ) (g : κ → ℝ) (r : ι → κ → Prop)
    (hf : Summable f) (hg : Summable g)
    (hleft : ∀ i j k, r i j → r i k → j = k)
    (hright : ∀ i j k, r i k → r j k → i = j)
    (heq : ∀ i j, r i j → f i = g j)
    (F : ι → ℝ) (G : κ → ℝ) (hF : Summable F) (hG : Summable G)
    (hF0 : ∀ i, 0 ≤ F i) (hG0 : ∀ j, 0 ≤ G j)
    (hl : ∀ i, (¬ ∃ j, r i j) → |f i| ≤ F i)
    (hr : ∀ j, (¬ ∃ i, r i j) → |g j| ≤ G j) :
    |(∑' i, f i) - ∑' j, g j| ≤ (∑' i, F i) + ∑' j, G j := by
  classical
  let s : Set ι := {i | ∃ j, r i j}
  let t : Set κ := {j | ∃ i, r i j}
  have hs (i : s) : ∃ j : t, r i.val j.val := by
    obtain ⟨j, hij⟩ := i.property
    exact ⟨⟨j, ⟨i.val, hij⟩⟩, hij⟩
  have ht (j : t) : ∃ i : s, r i.val j.val := by
    obtain ⟨i, hij⟩ := j.property
    exact ⟨⟨i, ⟨j.val, hij⟩⟩, hij⟩
  choose a ha using hs
  choose b hb using ht
  let e : s ≃ t :=
    { toFun := a
      invFun := b
      left_inv := fun i =>
        Subtype.ext
          (hright (b (a i)).val i.val (a i).val (hb (a i)) (ha i))
      right_inv := fun j =>
        Subtype.ext
          (hleft (b j).val (a (b j)).val j.val (ha (b j)) (hb j)) }
  have hmatched : (∑' i : s, f i.val) = ∑' j : t, g j.val := by
    calc
      (∑' i : s, f i.val) = ∑' i : s, g (e i).val := by
        apply tsum_congr
        intro i
        exact heq i.val (a i).val (ha i)
      _ = ∑' j : t, g j.val := e.tsum_eq (fun j : t => g j.val)
  have hL := tsum_subtype_remainder_le s f F hf hF hF0 hl
  have hR := tsum_subtype_remainder_le t g G hg hG hG0 hr
  rw [hmatched] at hL
  rw [abs_sub_comm] at hR
  exact (abs_sub_le (∑' i, f i) (∑' j : t, g j.val) (∑' j, g j)).trans
    (add_le_add hL hR)

end FourierGaps

end
