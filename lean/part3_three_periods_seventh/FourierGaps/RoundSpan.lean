-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Sign

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical

private theorem round_span_step (p v : E4) (a : ℝ) :
    ∃ k : ℤ, ‖p + (a - (k : ℝ)) • v‖ ^ 2 ≤ ‖p‖ ^ 2 + ‖v‖ ^ 2 / 4 := by
  let r : ℝ := a - (⌊a⌋ : ℝ)
  have hr₀ : 0 ≤ r := Int.fract_nonneg a
  have hr₁ : 0 ≤ 1 - r := sub_nonneg.mpr (Int.fract_lt_one a).le
  let A : ℝ := ‖p + r • v‖ ^ 2
  let B : ℝ := ‖p + (r - 1) • v‖ ^ 2
  have hmin : min A B ≤ ‖p‖ ^ 2 + ‖v‖ ^ 2 / 4 := by
    calc
      min A B = (1 - r) * min A B + r * min A B := by ring
      _ ≤ (1 - r) * A + r * B :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left A B) hr₁)
          (mul_le_mul_of_nonneg_left (min_le_right A B) hr₀)
      _ = ‖p‖ ^ 2 + ‖v‖ ^ 2 / 4 - ((r - 1 / 2) * ‖v‖) ^ 2 := by
        simp only [A, B, norm_add_sq_real, real_inner_smul_right,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      _ ≤ _ := sub_le_self _ (sq_nonneg _)
  rcases le_total A B with hab | hba
  · rw [min_eq_left hab] at hmin
    exact ⟨⌊a⌋, hmin⟩
  · rw [min_eq_right hba] at hmin
    refine ⟨⌊a⌋ + 1, ?_⟩
    rw [Int.cast_add, Int.cast_one, sub_add_eq_sub_sub]
    exact hmin

private theorem round_span_sum (a : E4 → ℝ) (t : Finset E4) :
    ∀ p : E4, ∃ m : E4 → ℤ,
      ‖p + ∑ v ∈ t, (a v - (m v : ℝ)) • v‖ ^ 2 ≤
        ‖p‖ ^ 2 + ∑ v ∈ t, ‖v‖ ^ 2 / 4 := by
  induction t using Finset.induction_on with
  | empty =>
      intro p
      exact ⟨fun _ => 0, by simp⟩
  | insert v t hv ih =>
      intro p
      obtain ⟨k, hk⟩ := round_span_step p v (a v)
      obtain ⟨m, hm⟩ := ih (p + (a v - (k : ℝ)) • v)
      let n : E4 → ℤ := fun w => if w = v then k else m w
      have hnv : n v = k := by simp [n]
      have hsum : (∑ w ∈ t, (a w - (n w : ℝ)) • w) =
          ∑ w ∈ t, (a w - (m w : ℝ)) • w := by
        refine Finset.sum_congr rfl ?_
        intro w hw
        have hwv : w ≠ v := fun h => hv (h ▸ hw)
        simp only [n, ite_eq_right hwv]
      refine ⟨n, ?_⟩
      rw [Finset.sum_insert hv, Finset.sum_insert hv, hnv, hsum,
        ← add_assoc p, ← add_assoc (‖p‖ ^ 2)]
      exact hm.trans (add_le_add hk le_rfl)

theorem round_span {S : Set E4} (hs : ∀ v ∈ S, ‖v‖ < 1)
    {x : E4} (hx : x ∈ Submodule.span ℝ S) :
    ∃ t : Finset E4, ↑t ⊆ S ∧ ∃ m : E4 → ℤ, ‖x - ∑ v ∈ t, (m v : ℝ) • v‖ < 1 := by
  obtain ⟨t, ht, hcard, hspan, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ S
  have ht4 : t.card ≤ 4 := by
    rw [hcard]
    exact (Submodule.finrank_le (Submodule.span ℝ S)).trans_eq
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  rw [← hspan] at hx
  obtain ⟨a, _, ha⟩ := Submodule.mem_span_finset.mp hx
  obtain ⟨m, hm⟩ := round_span_sum a t 0
  refine ⟨t, ht, m, ?_⟩
  have hlt : (∑ v ∈ t, ‖v‖ ^ 2 / 4) < 1 := by
    rcases t.eq_empty_or_nonempty with he | hn
    · simp [he]
    calc
      (∑ v ∈ t, ‖v‖ ^ 2 / 4) < ∑ _v ∈ t, (1 : ℝ) / 4 := by
        apply Finset.sum_lt_sum_of_nonempty hn
        intro v hv
        have hv' := (sq_lt_sq₀ (norm_nonneg v) zero_le_one).mpr (hs v (ht hv))
        rw [one_pow] at hv'
        linarith only [hv']
      _ ≤ 1 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc : (t.card : ℝ) ≤ 4 := by exact_mod_cast ht4
        linarith only [hc]
  simp only [zero_add, sub_smul, Finset.sum_sub_distrib, ha] at hm
  apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
  refine hm.trans_lt ?_
  simpa using hlt

end FourierGaps
