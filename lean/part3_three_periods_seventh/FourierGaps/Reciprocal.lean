-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Coherence

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical

theorem halfPeriod_zero (v : E4) (b : Frame) :
    halfPeriod v b 0 = (1 / 2 : ℝ) • v := by
  rw [halfPeriod, Fin.cons_zero]

theorem fullTail_halfPeriod (v : E4) (b : Frame) :
    fullTail (halfPeriod v b) = b := by
  funext i
  rw [fullTail, halfPeriod, Fin.cons_succ]

theorem latticeShift_split_fullTail (d : Basis4) (m : Fin 4 → ℤ) :
    latticeShift d m =
      (m 0 : ℝ) • d 0 + shift (fullTail d) (fun i => m i.succ) := by
  rw [latticeShift, Fin.sum_univ_succ]
  rfl

theorem dualBasis4_section (a : Basis4) (ha : LinearIndependent ℝ a) :
    Section4 (dualBasis4 a ha) (a 0) := by
  refine ⟨fun i => ?_, (1 : ℤ), one_ne_zero, ?_⟩
  · rw [fullTail, inner_dualBasis4 a ha 0 i.succ,
      ite_eq_right (Ne.symm (Fin.succ_ne_zero i))]
  · rw [inner_dualBasis4 a ha 0 0, ite_eq_left rfl, Int.cast_one]

theorem NormalFrame.reciprocal_eq {v : E4} {b : Frame} (h : NormalFrame v b) :
    reciprocal v b = fullTail (dualBasis4 (halfPeriod v b) h.independent) := by
  rw [reciprocal, dite_eq_left h]

theorem NormalFrame.dual_halfPeriod_zero {v : E4} {b : Frame}
    (h : NormalFrame v b) :
    dualBasis4 (halfPeriod v b) h.independent 0 = (2 : ℝ) • v := by
  apply (latticeTransposeEquiv (halfPeriod v b) h.independent).injective
  ext i
  rw [latticeTransposeEquiv_apply (halfPeriod v b) h.independent
        (dualBasis4 (halfPeriod v b) h.independent 0) i,
      latticeTransposeEquiv_apply (halfPeriod v b) h.independent ((2 : ℝ) • v) i,
      dualBasis4_inner (halfPeriod v b) h.independent 0 i]
  cases i using Fin.cases with
  | zero =>
    norm_num [halfPeriod, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, h.1]
  | succ j =>
    rw [ite_eq_right (Ne.symm (Fin.succ_ne_zero j)), halfPeriod, Fin.cons_succ,
      real_inner_smul_left, h.2.2 j, mul_zero]

theorem NormalFrame.reciprocal_inner {v : E4} {b : Frame}
    (h : NormalFrame v b) (i j : Fin 3) :
    ⟪reciprocal v b i, b j⟫_ℝ = if i = j then 1 else 0 := by
  have hj : halfPeriod v b j.succ = b j := by
    rw [halfPeriod, Fin.cons_succ]
  rw [h.reciprocal_eq, fullTail, ← hj]
  simpa using dualBasis4_inner (halfPeriod v b) h.independent i.succ j.succ

theorem NormalFrame.reciprocal_horizontal {v : E4} {b : Frame}
    (h : NormalFrame v b) (i : Fin 3) :
    ⟪v, reciprocal v b i⟫_ℝ = 0 := by
  have hz := (dualBasis4_section (halfPeriod v b) h.independent).1 i
  rw [halfPeriod_zero v b, real_inner_smul_left] at hz
  rw [h.reciprocal_eq]
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

/-- The tail lattice consists of the points whose first paired coordinate vanishes. -/
theorem range_shift_fullTail_of_pairing4 (d a : Basis4)
    (hp : ∀ i j : Fin 4, ⟪d i, a j⟫_ℝ = if i = j then 1 else 0) :
    Set.range (shift (fullTail d)) =
      {x : E4 | ⟪x, a 0⟫_ℝ = 0 ∧ x ∈ orbit4 d} := by
  apply Set.ext
  intro x
  change x ∈ Set.range (shift (fullTail d)) ↔
    ⟪x, a 0⟫_ℝ = 0 ∧ x ∈ orbit4 d
  constructor
  · intro hx
    refine ⟨?_, fullTail_orbit d hx⟩
    obtain ⟨m, rfl⟩ := hx
    have hz (i : Fin 3) : ⟪fullTail d i, a 0⟫_ℝ = 0 := by
      rw [fullTail, hp i.succ 0, ite_eq_right (Fin.succ_ne_zero i)]
    simp [shift, sum_inner, real_inner_smul_left, hz]
  · rintro ⟨hx, m, rfl⟩
    have hm : (m 0 : ℝ) = 0 :=
      (latticeShift_inner_of_pairing4 d a hp m 0).symm.trans hx
    refine ⟨fun i => m i.succ, ?_⟩
    rw [latticeShift_split_fullTail d m, hm, zero_smul, zero_add]

/-- A normal first vector identifies the horizontal spectrum with a section of the dual. -/
theorem spectrum3_fullTail (a : Basis4) (v : E4) (c : ℝ)
    (hc : c ≠ 0) (ha : a 0 = c • v) :
    spectrum3 v (fullTail a) =
      {x : E4 | ⟪x, a 0⟫_ℝ = 0 ∧ x ∈ dual4 a} := by
  apply Set.ext
  intro x
  change x ∈ spectrum3 v (fullTail a) ↔
    ⟪x, a 0⟫_ℝ = 0 ∧ x ∈ dual4 a
  have hp : ⟪x, a 0⟫_ℝ = c * ⟪v, x⟫_ℝ := by
    rw [ha, real_inner_smul_right, real_inner_comm]
  constructor
  · rintro ⟨hx, ht⟩
    have hz : ⟪x, a 0⟫_ℝ = 0 := by
      rw [hp, hx, mul_zero]
    refine ⟨hz, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨(0 : ℤ), ?_⟩
      rw [hz, Int.cast_zero]
    | succ j => exact ht j
  · rintro ⟨hz, hd⟩
    rw [hp] at hz
    exact ⟨(mul_eq_zero.mp hz).resolve_left hc, fun i => hd i.succ⟩

theorem reciprocal_frame {v : E4} {b : Frame} (h : NormalFrame v b) :
    NormalFrame v (reciprocal v b) ∧ covol (reciprocal v b) = (covol b)⁻¹ ∧
      Set.range (shift (reciprocal v b)) = spectrum3 v b ∧
      spectrum3 v (reciprocal v b) = Set.range (shift b) := by
  obtain ⟨hd, hvol, horbit, hdual⟩ :=
    dual_basis4 (halfPeriod v b) h.independent
  have hs := dualBasis4_section (halfPeriod v b) h.independent
  obtain ⟨hi, hdet⟩ := section_det hd hs
  refine ⟨⟨h.1, ?_, h.reciprocal_horizontal⟩, ?_, ?_, ?_⟩
  · rw [h.reciprocal_eq]
    exact hi
  · have hn : ‖halfPeriod v b 0‖ = (1 / 2 : ℝ) := by
      norm_num [halfPeriod_zero v b, norm_smul, Real.norm_eq_abs, h.1]
    rw [inner_dualBasis4 (halfPeriod v b) h.independent 0 0,
      ite_eq_left rfl, abs_one, mul_one, hvol, h.volume, hn] at hdet
    rw [h.reciprocal_eq]
    refine hdet.trans ?_
    rw [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  · have ha := spectrum3_fullTail (halfPeriod v b) v (1 / 2)
      (by norm_num) (halfPeriod_zero v b)
    rw [fullTail_halfPeriod v b] at ha
    rw [h.reciprocal_eq, ha,
      range_shift_fullTail_of_pairing4
        (dualBasis4 (halfPeriod v b) h.independent) (halfPeriod v b)
        (dualBasis4_inner (halfPeriod v b) h.independent),
      horbit]
  · have hb := range_shift_fullTail_of_pairing4 (halfPeriod v b)
      (dualBasis4 (halfPeriod v b) h.independent)
      (inner_dualBasis4 (halfPeriod v b) h.independent)
    rw [fullTail_halfPeriod v b] at hb
    rw [h.reciprocal_eq, hb,
      spectrum3_fullTail (dualBasis4 (halfPeriod v b) h.independent) v 2
        (by norm_num) h.dual_halfPeriod_zero,
      hdual]

end FourierGaps
