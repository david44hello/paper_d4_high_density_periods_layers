-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame

/-!
# Lifts and the central section
Version 1.00. The fourth integer coefficient is recovered by pairing with
the normal. A short vector lies at one of the three indices −1, 0 and 1.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical ComplexConjugate Matrix
variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame} {x y z : E4}

variable {v ξ w : E4} {q s t a c : ℝ}

theorem raise_add (v : E4) (q : ℝ) (x y : E4) (s t : ℝ) :
    raiseMode v q (x+y) (s+t) = raiseMode v q x s + raiseMode v q y t := by
  rw [raiseMode,raiseMode,raiseMode,mul_add,add_smul]
  abel

theorem raise_smul (v : E4) (q : ℝ) (x : E4) (s k : ℝ) :
    raiseMode v q (k • x) (k*s) = k • raiseMode v q x s := by
  rw [raiseMode,raiseMode,mul_left_comm q, mul_smul,smul_sub]

theorem raise_vert (v : E4) (q : ℝ) (s : ℝ) :
    raiseMode v q 0 (-s) = s • q • v := by
  rw [raiseMode,mul_neg,neg_smul,zero_sub,neg_neg,mul_comm,mul_smul]

theorem raise_norm (hv : ‖v‖ = 1) (hx : ⟪v,x⟫_ℝ = 0) (q s : ℝ) :
    ‖raiseMode v q x s‖^2 = ‖x‖^2 + (q*s)^2 := by
  rw [raiseMode,norm_sub_sq_real,real_inner_smul_right,real_inner_comm v,hx,
    mul_zero,mul_zero,sub_zero,norm_smul,Real.norm_eq_abs,hv,mul_one,sq_abs]

theorem raise_horizontal (hv : ‖v‖ = 1) (hx : ⟪v,x⟫_ℝ = 0) (q s : ℝ) :
    horizontal v (raiseMode v q x s) = x := by
  rw [horizontal,raiseMode,inner_sub_right,hx,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hv,one_pow,mul_one,zero_sub,neg_smul]
  abel

theorem raise_lt (hv : ‖v‖ = 1) (hx : ⟪v,x⟫_ℝ = 0) (hu : 0 < u)
    (hl : ‖raiseMode v (u/2) x s‖ < 1) :
    ‖x‖ < 1 ∧ |s| < DoubleStack.radius u x := by
  have hh := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr hl
  rw [raise_norm hv hx,one_pow] at hh
  refine ⟨by nlinarith only [hh,sq_nonneg (u/2*s)], (lt_div_iff₀ (half_pos hu)).mpr ?_⟩
  apply Real.lt_sqrt_of_sq_lt
  rw [mul_pow,sq_abs]
  linarith only [hh]

theorem mode_shift (v : E4) (q : ℝ) (x y z : E4) (a c t : ℝ) (m : Indices4) :
    latticeShift (modeBasis v q x y z a c t) m =
      ((m 1:ℝ) • raiseMode v q x a + (m 2:ℝ) • raiseMode v q y c + (m 0:ℝ) • q • v) +
      (m 3:ℝ) • raiseMode v q z t := by
  simp only [latticeShift,Fin.sum_univ_four,modeBasis,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  abel

theorem mode_coords (h : w ∈ orbit4 (modeBasis v q x y z a c t)) :
    ∃ i j k l : ℤ, w = raiseMode v q ((i:ℝ) • x + (j:ℝ) • y + (l:ℝ) • z)
      ((i:ℝ)*a+(j:ℝ)*c + (-(k:ℝ)) + (l:ℝ)*t) := by
  obtain ⟨m,rfl⟩ := h
  refine ⟨m 1,m 2,m 0,m 3,?_⟩
  rw [mode_shift,← raise_smul,← raise_smul,← raise_vert,← raise_smul,← raise_add,
    ← raise_add,add_zero,← raise_add]

namespace NormalIndex

theorem nonzero (h : NormalIndex v x y z ξ) : ξ ≠ 0 := by
  intro he
  have hh := h.2.2.2
  simp [he] at hh

theorem index (h : NormalIndex v x y z ξ) (q a c t : ℝ) (m : Indices4) :
    ⟪ξ,latticeShift (modeBasis v q x y z a c t) m⟫_ℝ = m 3 := by
  rw [mode_shift]
  simp [raiseMode,inner_add_right,inner_sub_right,real_inner_smul_right,
    h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem dual (h : NormalIndex v x y z ξ) (q a c t : ℝ) :
    ξ ∈ dual4 (modeBasis v q x y z a c t) := by
  intro i
  obtain ⟨m,hm⟩ := orbit4_mem (modeBasis v q x y z a c t) i
  exact ⟨m 3,by rw [← hm,h.index]⟩

theorem change (h : NormalIndex v x y z ξ) (s : ℝ)
    (hw : w ∈ orbit4 (modeBasis v q x y z a c t))
    (he : ⟪ξ,w⟫_ℝ = 0) : w ∈ orbit4 (modeBasis v q x y z a c s) := by
  obtain ⟨m,rfl⟩ := hw
  rw [h.index] at he
  exact ⟨m,by rw [mode_shift,mode_shift,he,zero_smul,zero_smul]⟩

theorem small (h : NormalIndex v x y z ξ) (hξ : ‖ξ‖ < 2)
    (hw : w ∈ orbit4 (modeBasis v q x y z a c t)) (hl : ‖w‖ < 1) :
    ⟪ξ,w⟫_ℝ = 0 ∨ ⟪ξ,w⟫_ℝ = 1 ∨ ⟪ξ,w⟫_ℝ = -1 := by
  have hlt := (abs_real_inner_le_norm ξ w).trans_lt ((mul_le_of_le_one_right
    (norm_nonneg ξ) hl.le).trans_lt hξ)
  obtain ⟨m,rfl⟩ := hw
  rw [h.index] at hlt ⊢
  have hm : |m 3| < 2 := by exact_mod_cast hlt
  rw [abs_lt] at hm
  exact_mod_cast (show m 3 = 0 ∨ m 3 = 1 ∨ m 3 = -1 by omega)

theorem split (h : NormalIndex v x y z ξ)
    (hw : w ∈ orbit4 (modeBasis v q x y z a c t)) :
    ∃ i j k : ℤ, w = raiseMode v q ((i:ℝ) • x + (j:ℝ) • y)
      ((i:ℝ)*a+(j:ℝ)*c + (-(k:ℝ))) + ⟪ξ,w⟫_ℝ • raiseMode v q z t := by
  obtain ⟨m,rfl⟩ := hw
  refine ⟨m 1,m 2,m 0,?_⟩
  rw [h.index,mode_shift,← raise_smul,← raise_smul,← raise_vert,← raise_add,
    ← raise_add,add_zero]

end NormalIndex
end FourierGaps
