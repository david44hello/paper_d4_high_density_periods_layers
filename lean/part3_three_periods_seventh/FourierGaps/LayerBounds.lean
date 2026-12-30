-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CompactFrame

/-!
# Local control of independently varying layers
Version 1.00. Uniform bounds on counts give bounds on the period bases of individual layers.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter Real
open scoped Topology Classical

theorem uniform_counts {X : ℕ → Config} {Z : Config} (hv : Config.Vague X Z) :
    ∃ N : ℕ → ℕ, ∀ n j : ℕ, ((X n).window j).card ≤ N j := by
  suffices ∀ j : ℕ, ∃ m : ℕ, ∀ n, ((X n).window j).card ≤ m by
    choose M hM using this
    exact ⟨M, fun n j => hM j n⟩
  intro j
  obtain ⟨C, _, hC⟩ := vague_window_bound hv j
  obtain ⟨M, hM⟩ := exists_nat_gt C
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hC
  let f : ℕ → ℕ := fun n => ((X n).window j).card
  refine ⟨max M ((Finset.range n₀).sup f), fun n => ?_⟩
  rcases lt_or_ge n n₀ with h | h
  · exact le_max_of_le_right (Finset.le_sup (f := f) (Finset.mem_range.mpr h))
  · exact le_max_of_le_left (by exact_mod_cast ((hn₀ n h).trans hM).le)

namespace LayerFrame

def sep (N : ℕ → ℕ) (j : ℕ) : ℝ := ((N (j+1) : ℝ) + 1)⁻¹

theorem sep_pos (N : ℕ → ℕ) (j : ℕ) : 0 < sep N j := by unfold sep; positivity

def bound (N : ℕ → ℕ) (U : ℝ) (j : ℕ) : ℝ :=
  32 * (2 * U) ^ 2 / (sep N j) ^ 4 + 1

theorem bound_pos (N : ℕ → ℕ) (U : ℝ) (j : ℕ) : 0 < bound N U j := by
  unfold bound
  positivity

theorem layer_separation {X : Config} {N : ℕ → ℕ} (hN : ∀ j : ℕ, (X.window j).card ≤ N j)
    {b : Frame} {p : E4} (hi : LinearIndependent ℝ b) {j : ℕ} (hp : ‖p‖ < j)
    (e : (Fin 3 → ℤ) ↪ X.Site) (he : ∀ n, X.pos (e n) = p + shift b n)
    (m : Fin 3 → ℤ) (hm : m ≠ 0) : sep N j ≤ ‖shift b m‖ := by
  let M := N (j+1)
  have hn : shift b m ≠ 0 := by
    intro h
    exact hm (PeriodOrbits.shift_injective b hi (by rw [h]; simp [shift]))
  let z : ℕ → Fin 3 → ℤ := fun k i => (k : ℤ) * m i
  have hz (k : ℕ) : shift b (z k) = (k : ℝ) • shift b m := by
    simp [z, shift, Finset.smul_sum, mul_smul]
  have hzi : Function.Injective z := by
    intro k l h
    have h' : (k : ℝ) • shift b m = (l : ℝ) • shift b m := by rw [← hz, ← hz, h]
    exact_mod_cast smul_left_injective ℝ hn h'
  by_contra! hlt
  change ‖shift b m‖ < ((M : ℝ) + 1)⁻¹ at hlt
  have hcard : M + 1 ≤ (X.window (↑(j+1 : ℕ))).card := by
    rw [← Finset.card_range (M + 1)]
    refine Finset.card_le_card_of_injOn (e ∘ z) ?_ (e.injective.comp hzi).injOn
    intro k hk
    have hkm : (k : ℝ) < (M : ℝ) + 1 := by exact_mod_cast Finset.mem_range.mp hk
    apply Config.mem_window.mpr
    rw [Function.comp_apply, he, hz, Nat.cast_add, Nat.cast_one]
    apply (norm_add_le _ _).trans_lt
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hmul : ((M : ℝ) + 1) * ‖shift b m‖ < 1 := by
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity : (0 : ℝ) < M + 1)).mp (by simpa using hlt)
    exact add_lt_add hp ((mul_le_mul_of_nonneg_right hkm.le (norm_nonneg _)).trans_lt hmul)
  exact (Nat.not_succ_le_self M) (hcard.trans (hN _))

theorem same_equiv {b d : Frame} (hi : LinearIndependent ℝ b) (he : Same b d) :
    ∃ e : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ), ∀ n, shift b (e n) = shift d n := by
  have hi' : LinearIndependent ℝ d := independent (he.1.symm ▸ covol_pos hi)
  have h (n : Fin 3 → ℤ) : ∃ m, shift b m = shift d n := by
    change shift d n ∈ Set.range (shift b)
    rw [← he.2]
    exact ⟨n, rfl⟩
  choose f hf using h
  have hf' : Function.Bijective f := by
    constructor
    · intro m n hmn
      exact PeriodOrbits.shift_injective d hi' (by rw [← hf, ← hf, hmn])
    · intro n
      have hn : shift b n ∈ Set.range (shift d) := by rw [he.2]; exact ⟨n,rfl⟩
      obtain ⟨m, hm⟩ := hn
      exact ⟨m, PeriodOrbits.shift_injective b hi ((hf m).trans hm)⟩
  exact ⟨Equiv.ofBijective f hf', hf⟩

end LayerFrame
end FourierGaps
