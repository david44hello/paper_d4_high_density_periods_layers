-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Reflection

@[expose] public section
noncomputable section

namespace FourierGaps

open D4GaussianOptimality

set_option autoImplicit false

private theorem reflectionSum_sub (L : List ReflectionTerm)
    (P Q : E4 → E4 → ℝ) :
    reflectionSum L (fun w u => P w u - Q w u) =
      reflectionSum L P - reflectionSum L Q := by
  induction L with
  | nil =>
    simp [reflectionSum]
  | cons t L ih =>
    simp only [reflectionSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_sub]
    ring

theorem ReflectionFormula.sum_bound {v : E4} {m : ℕ} {L : List ReflectionTerm}
    (hf : ReflectionFormula v m L) (P : E4 → E4 → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hp : ∀ w u : E4, w ∈ D4 → u ∈ D4 → ‖w‖ ≤ ‖v‖ → ‖u‖ ≤ ‖v‖ → |P w u| ≤ b) :
    |reflectionSum L P| ≤ (m : ℝ) / 2 * b := by
  have bound (K : List ReflectionTerm) (hk : ∀ t ∈ K, t.Valid ‖v‖) :
      |reflectionSum K P| ≤ reflectionWeight K * b := by
    induction K with
    | nil =>
      simp [reflectionSum, reflectionWeight]
    | cons t K ih =>
      obtain ⟨hw, hu, hwv, huv, ht⟩ :=
        hk t (List.mem_cons.mpr (Or.inl rfl))
      have hhead : |t.weight * P t.w t.u| ≤ t.weight * b := by
        rw [abs_mul, abs_of_pos ht]
        exact mul_le_mul_of_nonneg_left (hp t.w t.u hw hu hwv huv) ht.le
      have htail : |reflectionSum K P| ≤ reflectionWeight K * b :=
        ih (fun s hs => hk s (List.mem_cons.mpr (Or.inr hs)))
      simp only [reflectionSum, reflectionWeight, List.map_cons, List.sum_cons,
        add_mul]
      exact (abs_add_le (t.weight * P t.w t.u) (reflectionSum K P)).trans
        (add_le_add hhead htail)
  exact (bound L hf.valid).trans (mul_le_mul_of_nonneg_right hf.weight_le hb)

theorem ReflectionFormula.approx {v : E4} {m : ℕ} {L : List ReflectionTerm}
    (hf : ReflectionFormula v m L) (z : E4 → ℝ) (P : E4 → E4 → ℝ) (zRoot a : ℝ)
    (hz : z 0 = 0) (hroot : ∀ r ∈ D4Roots, z r = zRoot)
    (hs : D4SignedInvariant z) (ha : 0 ≤ a)
    (hp : ∀ w u : E4, w ∈ D4 → u ∈ D4 → ‖w‖ ≤ ‖v‖ → ‖u‖ ≤ ‖v‖ →
      |z (w + u) + z (w - u) - 2 * z w - 2 * z u + P w u| ≤ a) :
    |z v - m * zRoot + reflectionSum L P| ≤ (m : ℝ) / 2 * a := by
  let Q : E4 → E4 → ℝ := fun w u =>
    2 * z w + 2 * z u - z (w + u) - z (w - u)
  have hQ : D4Parallelogram z Q := by
    intro w u _ _
    dsimp only [Q]
    ring
  have herr :
      z v - (m : ℝ) * zRoot + reflectionSum L P =
        reflectionSum L (fun w u => P w u - Q w u) := by
    rw [hf.identity z Q zRoot hz hroot hs hQ, reflectionSum_sub L P Q]
    ring
  rw [herr]
  refine hf.sum_bound (fun w u => P w u - Q w u) a ha ?_
  intro w u hw hu hwv huv
  have he :
      P w u - Q w u =
        z (w + u) + z (w - u) - 2 * z w - 2 * z u + P w u := by
    dsimp only [Q]
    ring
  rw [he]
  exact hp w u hw hu hwv huv

end FourierGaps
