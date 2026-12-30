-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame
public import FourierGaps.ModeCoordinates
public import FourierGaps.ModeBasis

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

theorem center_equal {v x y z z' ξ w : E4} {q a c s t : ℝ}
    (h : NormalIndex v x y z ξ)
    (hw : w ∈ orbit4 (modeBasis v q x y z a c s)) (he : ⟪ξ,w⟫_ℝ = 0) :
    w ∈ orbit4 (modeBasis v q x y z' a c t) := by
  obtain ⟨m, rfl⟩ := hw
  rw [h.index] at he
  exact ⟨m, by rw [mode_shift, mode_shift, he, zero_smul, zero_smul]⟩

theorem mode_unique {v x y z : E4} {q a c t s : ℝ}
    (hn : NormalFrame v ![x,y,z])
    (hq : 0 < q) (hw : raiseMode v q z t ∈ orbit4 (modeBasis v q x y z a c s)) :
    ∃ k : ℤ, t-s = k := by
  obtain ⟨m, hm⟩ := hw
  have hi := (mode_basis hn hq a c s).1
  let r : Fin 4 → ℝ := ![s-t, 0, 0, 1]
  have hr : (∑ i : Fin 4, r i • modeBasis v q x y z a c s i) =
      raiseMode v q z t := by
    simp [Fin.sum_univ_four, r, modeBasis]
    rw [← raise_vert, ← raise_add, zero_add, neg_sub, sub_add_cancel]
  have hzero : (∑ i : Fin 4, ((m i : ℝ) - r i) • modeBasis v q x y z a c s i) =
      0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hm.trans hr.symm)
  have h0 : (m 0 : ℝ) - (s-t) = 0 :=
    Fintype.linearIndependent_iff.mp hi
      (fun i : Fin 4 => (m i : ℝ) - r i) hzero 0
  refine ⟨-(m 0), ?_⟩
  rw [Int.cast_neg, sub_eq_zero.mp h0, neg_sub]

theorem mode_incompatible {v x y z z' ξ : E4} {q a c t s : ℝ}
    (hn : NormalFrame v ![x,y,z])
    (h : NormalIndex v x y z ξ) (hz : ⟪ξ,z'⟫_ℝ = 1) (hv : ⟪v,z'⟫_ℝ = 0)
    (hw : raiseMode v q z' t ∈ orbit4 (modeBasis v q x y z a c s)) :
    z'-z ∈ binaryPlane x y := by
  obtain ⟨i, j, k, l, he⟩ := mode_coords hw
  have hx : ⟪v,x⟫_ℝ = 0 := hn.2.2 0
  have hy : ⟪v,y⟫_ℝ = 0 := hn.2.2 1
  have hvz : ⟪v,z⟫_ℝ = 0 := hn.2.2 2
  have hsum : ⟪v,(i:ℝ) • x + (j:ℝ) • y + (l:ℝ) • z⟫_ℝ = 0 := by
    simp only [inner_add_right, real_inner_smul_right, hx, hy, hvz,
      mul_zero, add_zero]
  have hp := congrArg (horizontal v) he
  rw [raise_horizontal hn.1 hv, raise_horizontal hn.1 hsum] at hp
  have hl : (l : ℝ) = 1 := by
    rw [hp] at hz
    simpa only [inner_add_right, real_inner_smul_right, h.2.1, h.2.2.1,
      h.2.2.2, mul_zero, mul_one, zero_add] using hz
  rw [hl, one_smul] at hp
  exact ⟨i, j, sub_eq_iff_eq_add.mpr hp⟩

end FourierGaps
