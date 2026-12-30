-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Applications

/-!
# Passage to limits of periods
Version 1.00. Translate compact tests and use uniform small displacement on each labelled orbit.
-/

@[expose] public section
noncomputable section

namespace FourierGaps
open Filter D4GaussianOptimality Real
open scoped Topology InnerProductSpace

theorem Config.Vague.comp {X : ℕ → Config} {Z : Config} (hv : Config.Vague X Z)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) : Config.Vague (X ∘ s) Z :=
  fun f hf hk => (hv f hf hk).comp hs

theorem Config.Vague.translate {X : ℕ → Config} {Z : Config} (hv : Config.Vague X Z)
    (t : E4) : Config.Vague (fun i => (X i).translate t) (Z.translate t) := by
  intro f hf hk
  have ht : HasCompactSupport (fun x => f (x + t)) := by
    apply HasCompactSupport.intro (hk.isCompact.image (continuous_id.sub (continuous_const (y := t))))
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hx ⟨x + t, h, add_sub_cancel_right _ _⟩
  exact hv (fun x => f (x + t)) (hf.comp (continuous_id.add continuous_const)) ht

/-- A translating sequence of periods gives a second specified vague limit. -/
theorem Config.Vague.limit_shift {X : ℕ → Config} {Z : Config} (hv : Config.Vague X Z)
    {p : ℕ → E4} {v : E4} (hp : Tendsto p atTop (𝓝 v))
    (h : ∀ k, IsPeriod (X k) (p k)) : Config.Vague X (Z.translate v) := by
  have he : Tendsto (fun n => dist (p n) v) atTop (𝓝 0) := by
    simpa using hp.dist (tendsto_const_nhds (x := v))
  apply (hv.translate v).displaced he
  intro n
  obtain ⟨e, he⟩ := h n
  refine ⟨e.symm, fun i => ?_⟩
  have hi := he (e.symm i)
  rw [e.apply_symm_apply] at hi
  change dist ((X n).pos i) ((X n).pos (e.symm i) + v) ≤ dist (p n) v
  rw [hi, dist_add_left]

theorem covol_continuous : Continuous covol := by
  unfold covol
  apply Continuous.sqrt
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Matrix.of_apply]
  fun_prop

theorem shift_continuous (m : Fin 3 → ℤ) : Continuous (fun b : Frame => shift b m) := by
  unfold shift
  fun_prop

/-- The bounded-frame form of Mahler compactness needed for three periods.
The change of basis preserves the volume and the group of integer translations. -/
def CompactFrames : Prop :=
  ∀ (b : ℕ → Frame) (δ C : ℝ), 0 < δ →
    (∀ k, LinearIndependent ℝ (b k)) → (∀ k, covol (b k) ≤ C) →
    (∀ᶠ k in atTop, ∀ m : Fin 3 → ℤ, m ≠ 0 → δ ≤ ‖shift (b k) m‖) →
    ∃ (s : ℕ → ℕ) (b' : ℕ → Frame) (B : Frame),
      StrictMono s ∧ Tendsto b' atTop (𝓝 B) ∧ LinearIndependent ℝ B ∧ 0 < covol B ∧
      (∀ k, covol (b' k) = covol (b (s k))) ∧
      ∀ k, Set.range (shift (b' k)) = Set.range (shift (b (s k)))

end FourierGaps
