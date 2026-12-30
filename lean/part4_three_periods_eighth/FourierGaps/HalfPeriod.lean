-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Slices
public import FourierGaps.SectionDet

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace

variable {v : E4} {b : Frame}

private theorem halfPeriod_inner_sum (h : NormalFrame v b) (a : Fin 4 → ℝ) :
    ⟪v, ∑ i : Fin 4, a i • halfPeriod v b i⟫_ℝ = a 0 / 2 := by
  rw [inner_sum, Fin.sum_univ_succ]
  simp [halfPeriod, real_inner_smul_right, h.1, h.2.2, div_eq_mul_inv]

theorem NormalFrame.independent (h : NormalFrame v b) :
    LinearIndependent ℝ (halfPeriod v b) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have ha0 : a 0 = 0 := by
    have hc := halfPeriod_inner_sum h a
    rw [ha, inner_zero_right] at hc
    linarith only [hc]
  have ht : (∑ j : Fin 3, a j.succ • b j) = 0 := by
    rw [Fin.sum_univ_succ, ha0, zero_smul, zero_add] at ha
    simpa only [halfPeriod, Fin.cons_succ] using ha
  cases i using Fin.cases with
  | zero => exact ha0
  | succ j =>
    exact Fintype.linearIndependent_iff.mp h.2.1
      (fun k : Fin 3 => a k.succ) ht j

theorem NormalFrame.volume (h : NormalFrame v b) :
    vol4 (halfPeriod v b) = covol b / 2 := by
  have htail : fullTail (halfPeriod v b) = b := by
    funext i
    simp [fullTail, halfPeriod]
  have hpair : ⟪(2 : ℝ) • v, halfPeriod v b 0⟫_ℝ = 1 := by
    norm_num [halfPeriod, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, h.1]
  have hs : Section4 (halfPeriod v b) ((2 : ℝ) • v) := by
    refine ⟨fun i => ?_, (1 : ℤ), one_ne_zero, ?_⟩
    · rw [htail, real_inner_smul_left, h.2.2 i, mul_zero]
    · rw [Int.cast_one, hpair]
  have hn : ‖(2 : ℝ) • v‖ = 2 := by
    norm_num [norm_smul, Real.norm_eq_abs, h.1]
  have hd := (section_det h.independent hs).2
  rw [htail, hpair, abs_one, mul_one, hn] at hd
  exact (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr hd.symm

theorem NormalFrame.normal_coord (h : NormalFrame v b) (n : Fin 4 → ℤ) :
    ⟪v, latticeShift (halfPeriod v b) n⟫_ℝ = (n 0 : ℝ) / 2 :=
  halfPeriod_inner_sum h (fun i : Fin 4 => (n i : ℝ))

theorem halfPeriod_shift (v : E4) (b : Frame) (n : Fin 3 → ℤ) :
    latticeShift (halfPeriod v b) (Fin.cons 0 n) = shift b n := by
  rw [latticeShift, Fin.sum_univ_succ]
  simp [halfPeriod, shift]

end FourierGaps
