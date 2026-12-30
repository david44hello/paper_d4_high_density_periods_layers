-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Limits
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Three-dimensional layer bases
Version 1.00. Minimize the total squared length within an orbit of equal-volume bases.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Matrix
open scoped InnerProductSpace Topology Classical

namespace LayerFrame

def cost (b : Frame) : ℝ := ∑ i, ‖b i‖ ^ 2

def Same (b c : Frame) : Prop :=
  covol c = covol b ∧ Set.range (shift c) = Set.range (shift b)

theorem Same.trans {b c d : Frame} (h : Same b c) (k : Same c d) : Same b d :=
  ⟨k.1.trans h.1, k.2.trans h.2⟩

theorem mem (b : Frame) (i : Fin 3) : b i ∈ Set.range (shift b) := by
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  simp [shift, ite_smul]

theorem det_pos {b : Frame} (hb : LinearIndependent ℝ b) :
    0 < (gram ℝ b).det := (Matrix.posDef_gram_iff_linearIndependent.mpr hb).det_pos

theorem covol_pos {b : Frame} (hb : LinearIndependent ℝ b) :
    0 < covol b := Real.sqrt_pos.mpr (det_pos hb)

theorem independent {b : Frame} (hb : 0 < covol b) : LinearIndependent ℝ b :=
  Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ) (Real.sqrt_pos.mp hb).ne'

theorem separated_finite {b : Frame} {δ : ℝ} (hd : 0 < δ)
    (hs : ∀ m : Fin 3 → ℤ, m ≠ 0 → δ ≤ ‖shift b m‖) (R : ℝ) :
    (Set.range (shift b) ∩ Metric.closedBall 0 R).Finite := by
  obtain ⟨A, _, hA, hc⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : E4) R) (half_pos hd)
  have hfin (x : E4) : (Set.range (shift b) ∩ Metric.ball x (δ / 2)).Finite := by
    apply Set.Subsingleton.finite
    rintro _ ⟨⟨m, rfl⟩, hm⟩ _ ⟨⟨n, rfl⟩, hn⟩
    by_contra hne
    have h := hs (m - n) (sub_ne_zero.mpr (fun he => hne (congrArg _ he)))
    have he : shift b (m - n) = shift b m - shift b n := by
      simp [shift, sub_smul, Finset.sum_sub_distrib]
    rw [he, ← dist_eq_norm] at h
    have hu := dist_triangle_right (shift b m) (shift b n) x
    rw [Metric.mem_ball] at hm hn
    linarith
  refine (hA.biUnion (fun x _ => hfin x)).subset ?_
  intro v hv
  obtain ⟨x, hx, hball⟩ := Set.mem_iUnion₂.mp (hc hv.2)
  exact Set.mem_iUnion₂.mpr ⟨x, hx, hv.1, hball⟩

theorem min_frame {b : Frame} {δ : ℝ} (hd : 0 < δ)
    (hs : ∀ m : Fin 3 → ℤ, m ≠ 0 → δ ≤ ‖shift b m‖) :
    ∃ c : Frame, Same b c ∧ ∀ d : Frame, Same c d → cost c ≤ cost d := by
  let S := {c : Frame | Same b c ∧ cost c ≤ cost b}
  let V := Set.range (shift b) ∩ Metric.closedBall 0 (cost b + 1)
  have hV : V.Finite := separated_finite hd hs _
  have hS : S.Finite := by
    let _ : Fintype V := hV.fintype
    let f : (Fin 3 → V) → Frame := fun a i => a i
    apply (Set.finite_range f).subset
    intro c hc
    have hm (i : Fin 3) : c i ∈ V := by
      refine ⟨hc.1.2 ▸ mem c i, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hi : ‖c i‖ ^ 2 ≤ cost c :=
        Finset.single_le_sum (f := fun j => ‖c j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [hc.2, sq_nonneg (‖c i‖ - 1)]
    exact ⟨fun i => ⟨c i, hm i⟩, rfl⟩
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image S cost hS ⟨b, ⟨rfl, rfl⟩, le_rfl⟩
  refine ⟨c, hc.1, fun d he => ?_⟩
  rcases le_total (cost d) (cost b) with h | h
  · exact hmin d ⟨hc.1.trans he, h⟩
  · exact hc.2.trans h

def shear (b : Frame) (i j : Fin 3) (k : ℤ) : Frame :=
  Function.update b i (b i + (k : ℝ) • b j)

theorem shear_range_subset (b : Frame) (i j : Fin 3) (k : ℤ) :
    Set.range (shift (shear b i j k)) ⊆ Set.range (shift b) := by
  rintro _ ⟨n, rfl⟩
  let u : Fin 3 → ℤ := fun l => if l = j then n i * k else 0
  refine ⟨n + u, ?_⟩
  rw [PeriodOrbits.shift_add]
  have hu : shift b u = (n i : ℝ) • (k : ℝ) • b j := by
    simp [shift, u, ite_smul, mul_smul]
  rw [hu]
  have hh (l : Fin 3) : (n l : ℝ) • shear b i j k l =
      (n l : ℝ) • b l + (if l = i then (n i : ℝ) • (k : ℝ) • b j else 0) := by
    by_cases hl : l = i <;> simp [shear, hl, smul_add]
  simp only [shift, hh, Finset.sum_add_distrib]
  simp

theorem shear_same (b : Frame) {i j : Fin 3} (hij : i ≠ j) (k : ℤ) :
    Same b (shear b i j k) := by
  constructor
  · let A := gram ℝ b
    let B := A.updateRow i (A i + (k : ℝ) • A j)
    have hB (l m : Fin 3) : B l m = ⟪shear b i j k l, b m⟫_ℝ := by
      by_cases h : l = i <;>
        simp [B, A, h, shear, inner_add_left, real_inner_smul_left]
    have he : gram ℝ (shear b i j k) =
        B.updateCol i (fun l => B l i + (k : ℝ) • B l j) := by
      ext l m
      rw [gram_apply]
      by_cases h : m = i
      · subst m
        rw [updateCol_self, hB, hB]
        simp [shear, inner_add_right, real_inner_smul_right]
      · rw [updateCol_ne h, hB]
        simp [shear, h]
    change Real.sqrt (gram ℝ (shear b i j k)).det = Real.sqrt A.det
    rw [he, det_updateCol_add_smul_self B hij, show B.det = A.det from
      det_updateRow_add_smul_self A hij _]
  · apply Set.Subset.antisymm (shear_range_subset _ _ _ _)
    have he : shear (shear b i j k) i j (-k) = b := by
      funext l
      by_cases h : l = i <;> simp [shear, h, hij.symm]
    have h := shear_range_subset (shear b i j k) i j (-k)
    rw [he] at h
    exact h

end LayerFrame
end FourierGaps
