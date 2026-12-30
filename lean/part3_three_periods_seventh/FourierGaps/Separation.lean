-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.PeriodOrbits
public import FourierGaps.Vague

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Filter

/-- Translating a configuration preserves every period. -/
theorem IsPeriod.translate {X : Config} {v : E4}
    (hp : IsPeriod X v) (t : E4) : IsPeriod (X.translate t) v := by
  obtain ⟨e, he⟩ := hp
  refine ⟨e, ?_⟩
  intro i
  change X.pos (e i) + t = X.pos i + t + v
  rw [he i, add_right_comm (X.pos i) v t]

/-- The first M iterates of a sufficiently short nonzero period,
together with the initial occurrence, lie in the enlarged window
and have pairwise distinct positions. -/
private theorem period_window_lower_bound {X : Config} {r : ℝ} {t : E4}
    (M : ℕ) (hw : (X.window r).Nonempty) (hp : IsPeriod X t)
    (ht : t ≠ 0) (hsmall : (M : ℝ) * ‖t‖ < 1) :
    M + 1 ≤ (X.window (r + 1)).card := by
  classical
  obtain ⟨i, hi⟩ := hw
  obtain ⟨e, he⟩ := hp
  let f : ℕ → X.Site := fun n => (e : X.Site → X.Site)^[n] i

  have hpos (n : ℕ) : X.pos (f n) = X.pos i + (n : ℝ) • t := by
    induction n with
    | zero =>
      simp [f]
    | succ n ih =>
      have hnext : f (Nat.succ n) = e (f n) :=
        Function.iterate_succ_apply' (e : X.Site → X.Site) n i
      rw [hnext, he (f n), ih, Nat.cast_succ, add_smul, one_smul,
        add_assoc]

  have hnorm (n : ℕ) : ‖(n : ℝ) • t‖ = (n : ℝ) * ‖t‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)]

  have hinj : Function.Injective f := by
    intro m n hmn
    have heq : X.pos (f m) = X.pos (f n) := congrArg X.pos hmn
    rw [hpos m, hpos n] at heq
    have hshift : (m : ℝ) • t = (n : ℝ) • t :=
      add_left_cancel heq
    have hmul : (m : ℝ) * ‖t‖ = (n : ℝ) * ‖t‖ := by
      rw [← hnorm m, ← hnorm n, hshift]
    have hcast : (m : ℝ) = (n : ℝ) :=
      mul_right_cancel₀ (norm_pos_iff.mpr ht).ne' hmul
    exact_mod_cast hcast

  have hsub : (Finset.range (M + 1)).image f ⊆ X.window (r + 1) := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
    have hnM : n ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hcast : (n : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast hnM
    have hdist : ‖(n : ℝ) • t‖ < 1 := by
      rw [hnorm n]
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right hcast (norm_nonneg t)) hsmall
    apply Config.mem_window.mpr
    rw [hpos n]
    calc
      ‖X.pos i + (n : ℝ) • t‖ ≤ ‖X.pos i‖ + ‖(n : ℝ) • t‖ :=
        norm_add_le (X.pos i) ((n : ℝ) • t)
      _ < r + 1 := add_lt_add (Config.mem_window.mp hi) hdist

  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective (Finset.range (M + 1)) hinj,
    Finset.card_range] at hcard
  exact hcard

/-- Under vague convergence, eventual occupancy of a fixed window
gives a uniform positive lower bound on all nonzero periods. -/
theorem uniform_period_separation {Y : ℕ → Config} {Z : Config} {r : ℝ}
    (h : Config.Vague Y Z)
    (hp : ∀ᶠ k in atTop, ((Y k).window r).Nonempty) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
      ∀ t : E4, IsPeriod (Y k) t → t ≠ 0 → δ ≤ ‖t‖ := by
  obtain ⟨C, hC, hbound⟩ := vague_window_bound h (r + 1)
  obtain ⟨M, hM⟩ := exists_nat_gt C
  have hMpos : 0 < (M : ℝ) := hC.trans hM
  refine ⟨1 / (M : ℝ), div_pos zero_lt_one hMpos, ?_⟩
  filter_upwards [hp, hbound] with k hk hcount
  intro t hper ht
  refine le_of_not_gt ?_
  intro hlt
  have hsmall : (M : ℝ) * ‖t‖ < 1 := by
    rw [mul_comm (M : ℝ) ‖t‖]
    exact (lt_div_iff₀ hMpos).mp hlt
  have hcard : M + 1 ≤ ((Y k).window (r + 1)).card :=
    period_window_lower_bound (X := Y k) (r := r) (t := t)
      M hk hper ht hsmall
  have hlower : M ≤ ((Y k).window (r + 1)).card :=
    (Nat.le_succ M).trans hcard
  have hreal : (M : ℝ) ≤ (((Y k).window (r + 1)).card : ℝ) := by
    exact_mod_cast hlower
  exact (not_lt_of_ge hreal) (hcount.trans hM)

end FourierGaps
