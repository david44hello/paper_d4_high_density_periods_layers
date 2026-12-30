-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Frame

/-!
# Metric inequalities for a minimizing layer basis
Version 1.00. Compare its total squared length with one and two changes of a single vector.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.LayerFrame
open D4GaussianOptimality Matrix
open scoped InnerProductSpace

def Minimal (b : Frame) : Prop := ∀ d, Same b d → cost b ≤ cost d

theorem single_change {b d : Frame} (hb : Minimal b) (h : Same b d) (i : Fin 3)
    (he : ∀ l, l ≠ i → d l = b l) : ‖b i‖ ^ 2 ≤ ‖d i‖ ^ 2 := by
  have hc := hb d h
  unfold cost at hc
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun l => ‖d l‖ ^ 2) (Finset.mem_univ i)] at hc
  have eq : (∑ l ∈ Finset.univ.erase i, ‖d l‖ ^ 2) =
      ∑ l ∈ Finset.univ.erase i, ‖b l‖ ^ 2 :=
    Finset.sum_congr rfl fun l hl => by rw [he l (Finset.mem_erase.mp hl).1]
  rw [eq] at hc
  exact le_of_add_le_add_right hc

theorem pair_bound {b : Frame} (hb : Minimal b) (i j : Fin 3) (h : i ≠ j) :
    2 * |⟪b i, b j⟫_ℝ| ≤ ‖b j‖ ^ 2 := by
  have h1 := single_change hb (shear_same b h 1) i (fun l hl => by simp [shear, hl])
  have h2 := single_change hb (shear_same b h (-1)) i (fun l hl => by simp [shear, hl])
  simp [shear, norm_add_sq_real, norm_sub_sq_real, ← sub_eq_add_neg] at h1 h2
  rcases le_total 0 ⟪b i, b j⟫_ℝ with h0 | h0
  · rw [abs_of_nonneg h0]; linarith
  · rw [abs_of_nonpos h0]; linarith

theorem pair_bounds {b : Frame} (hb : Minimal b) (i j : Fin 3) (h : i ≠ j) :
    2 * |⟪b i, b j⟫_ℝ| ≤ ‖b i‖ ^ 2 ∧ 2 * |⟪b i, b j⟫_ℝ| ≤ ‖b j‖ ^ 2 := by
  refine ⟨?_, pair_bound hb i j h⟩
  rw [real_inner_comm]
  exact pair_bound hb j i h.symm

theorem double_change {b : Frame} (hb : Minimal b)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (s t : ℤ) :
    ‖b i‖ ^ 2 ≤ ‖b i + (s : ℝ) • b j + (t : ℝ) • b k‖ ^ 2 := by
  have h := single_change hb ((shear_same b hij s).trans (shear_same _ hik t)) i
    (fun l hl => by simp [shear, hl])
  simpa [shear, hik.symm] using h

theorem sign_rep {s : ℝ} (h : s = 1 ∨ s = -1) :
    ∃ a : ℤ, (a : ℝ) = s := by
  rcases h with rfl | rfl
  · exact ⟨1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩

theorem triple_bound {b : Frame} (hb : Minimal b) (s t : ℝ)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    (‖b 0‖ ^ 2 + ‖b 1‖ ^ 2 + ‖b 2‖ ^ 2) / 3 ≤
      ‖b 0‖ ^ 2 + ‖b 1‖ ^ 2 + ‖b 2‖ ^ 2 +
      2 * (s * ⟪b 0, b 1⟫_ℝ + t * ⟪b 0, b 2⟫_ℝ + s * t * ⟪b 1, b 2⟫_ℝ) := by
  obtain ⟨a, ha⟩ := sign_rep hs
  obtain ⟨c, hc⟩ := sign_rep ht
  have h0 := double_change hb (i := 0) (j := 1) (k := 2) (by decide) (by decide) a c
  have h1 := double_change hb (i := 1) (j := 0) (k := 2) (by decide) (by decide) a (a*c)
  have h2 := double_change hb (i := 2) (j := 0) (k := 1) (by decide) (by decide) c (a*c)
  have hs' : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have ht' : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
  simp only [Int.cast_mul, ha, hc, norm_add_sq_real, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ht', hs',
    real_inner_comm (b 1) (b 0), real_inner_comm (b 2) (b 0),
    real_inner_comm (b 2) (b 1)] at h0 h1 h2 ⊢
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num at h0 h1 h2 ⊢ <;> linarith

end FourierGaps.LayerFrame
