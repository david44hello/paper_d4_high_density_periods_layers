-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.SharpGram

/-!
# The sharp lower bound for a three-dimensional section
Version 1.00. Equality in the determinant inequality also forces every reduced basis vector to attain the minimum.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical

variable {b : Frame} {r : ℝ}

theorem reduced_bounds (hi : LinearIndependent ℝ b)
    (hm : MinLength (Set.range (shift b)) r) :
    ∃ c : Frame, LayerFrame.Same b c ∧ LayerFrame.Minimal c ∧
      LinearIndependent ℝ c ∧ (∀ i, r ≤ ‖c i‖) := by
  have hs (m : Fin 3 → ℤ) (hn : m ≠ 0) : r ≤ ‖shift b m‖ := by
    apply hm.2 _ ⟨m,rfl⟩
    intro h
    exact hn (PeriodOrbits.shift_injective b hi (by rw [h]; simp [shift]))
  obtain ⟨c,he,hc⟩ := LayerFrame.min_frame hm.1 hs
  have hi' : LinearIndependent ℝ c :=
    LayerFrame.independent (he.1.symm ▸ LayerFrame.covol_pos hi)
  refine ⟨c,he,hc,hi',fun i => hm.2 _ ?_ (hi'.ne_zero i)⟩
  rw [← he.2]
  exact LayerFrame.mem c i

theorem hermite_three (hi : LinearIndependent ℝ b)
    (hm : MinLength (Set.range (shift b)) r) : r ^ 6 ≤ 2 * covol b ^ 2 := by
  obtain ⟨c,he,hc,hi',hl⟩ := reduced_bounds hi hm
  have h := (LayerFrame.sharp_gram hc hi').1
  rw [he.1] at h
  have hr := hm.1
  have h' : r ^ 2 * r ^ 2 * r ^ 2 ≤ ‖c 0‖ ^ 2 * ‖c 1‖ ^ 2 * ‖c 2‖ ^ 2 := by
    gcongr <;> apply hl
  linarith only [h,h']

private theorem lengths_one {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h : a ^ 2 * b ^ 2 * c ^ 2 / 2 ≤ 1/2) : a = 1 ∧ b = 1 ∧ c = 1 := by
  have h₁ := one_le_pow₀ ha (n := 2)
  have h₂ := one_le_pow₀ hb (n := 2)
  have h₃ := one_le_pow₀ hc (n := 2)
  have hp := le_mul_of_one_le_right (mul_nonneg (sq_nonneg a) (sq_nonneg b)) h₃
  have hq := le_mul_of_one_le_left (sq_nonneg c) (one_le_mul_of_one_le_of_one_le h₁ h₂)
  have hw := le_mul_of_one_le_right (sq_nonneg a) h₂
  have hx := le_mul_of_one_le_left (sq_nonneg b) h₁
  exact ⟨by nlinarith only [h,hp,hw,ha], by nlinarith only [h,hp,hx,hb],
    by nlinarith only [h,hq,hc]⟩

theorem extremal_three (hi : LinearIndependent ℝ b)
    (hm : MinLength (Set.range (shift b)) 1) (hv : covol b ^ 2 ≤ 1/2) :
    ∃ c : Frame, LayerFrame.Same b c ∧ LinearIndependent ℝ c ∧
      (∀ i, ‖c i‖ = 1) ∧ covol c ^ 2 = 1/2 ∧
      ∀ i j, i ≠ j → ⟪c i,c j⟫_ℝ = 0 ∨ |⟪c i,c j⟫_ℝ| = 1/2 := by
  obtain ⟨c,he,hc,hi',hl⟩ := reduced_bounds hi hm
  have hv' : covol c ^ 2 = 1/2 := by
    rw [he.1]
    linarith only [hv,hermite_three hi hm]
  obtain ⟨h₁,h₂⟩ := LayerFrame.sharp_gram hc hi'
  have h := lengths_one (hl 0) (hl 1) (hl 2) (h₁.trans hv'.le)
  have hu (i : Fin 3) : ‖c i‖ = 1 := by
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  exact ⟨c,he,hi',hu,hv',h₂ hu hv'⟩

end FourierGaps
