-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CutSection
public import FourierGaps.DualFrame4
public import FourierGaps.MordellScalar

/-!
# The four-dimensional Hermite constant
Version 1.00. Apply the section argument twice, interchanging a single lattice
and its dual. This also identifies the dual minimum in the equality case.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical

variable {b : Basis4} {r : ℝ}

theorem min_against_dual (hb : LinearIndependent ℝ b)
    (hm : MinLength (orbit4 b) r) {y : E4} (hy : y ∈ dual4 b) (hy0 : y ≠ 0) :
    r ^ 6 ≤ 2 * vol4 b ^ 2 * ‖y‖ ^ 2 := by
  obtain ⟨d,he,hd,hl,hc⟩ := section_lower hb hm hy hy0
  have hp := (LayerFrame.covol_pos (section_det (he.indep hb) hd).1).le
  rw [mul_assoc, ← mul_pow]
  exact hl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hc 2) (by norm_num))

theorem min_both (hb : LinearIndependent ℝ b)
    {x y : E4} (hx : x ∈ orbit4 b) (hy : y ∈ dual4 b)
    (hm : MinLength (orbit4 b) ‖x‖) (hn : MinLength (dual4 b) ‖y‖) :
    ‖x‖ ^ 8 ≤ 4 * vol4 b ^ 2 ∧
      (1 ≤ ‖x‖ → vol4 b ≤ 1/2 → ‖x‖ = 1 ∧ ‖y‖ ^ 2 = 2 ∧ vol4 b = 1/2) := by
  obtain ⟨hi,hv,he,hf⟩ := dual_basis4 b hb
  have h₁ := min_against_dual hb hm hy (norm_pos_iff.mp hn.1)
  have hx' := norm_pos_iff.mp hm.1
  have h₂ := min_against_dual hi (y := x) (r := ‖y‖) (by rwa [he]) (by rwa [hf]) hx'
  rw [hv] at h₂
  exact mordell_minima hm.1 hn.1 (abs_pos.mpr (latticeMatrix_det_ne_zero b hb)) h₁ h₂

theorem basis_dual_minimum (hb : LinearIndependent ℝ b) :
    ∃ y ∈ dual4 b, MinLength (dual4 b) ‖y‖ := by
  obtain ⟨hi,_,he,_⟩ := dual_basis4 b hb
  rw [← he]
  exact basis_minimum _ hi

theorem hermite_four (hb : LinearIndependent ℝ b)
    (hm : MinLength (orbit4 b) r) : r ^ 8 ≤ 4 * vol4 b ^ 2 := by
  obtain ⟨x,hx,hx'⟩ := basis_minimum b hb
  obtain ⟨y,hy,hy'⟩ := basis_dual_minimum hb
  have hl := hm.2 x hx (norm_pos_iff.mp hx'.1)
  exact (pow_le_pow_left₀ hm.1.le hl 8).trans (min_both hb hx hy hx' hy').1

theorem extremal_four (hb : LinearIndependent ℝ b)
    (hm : MinLength (orbit4 b) 1) (hv : vol4 b ≤ 1/2) :
    vol4 b = 1/2 ∧ ∃ y ∈ dual4 b, MinLength (dual4 b) ‖y‖ ∧ ‖y‖ ^ 2 = 2 := by
  obtain ⟨x,hx,hx'⟩ := basis_minimum b hb
  obtain ⟨y,hy,hy'⟩ := basis_dual_minimum hb
  obtain ⟨_,hs,he⟩ := (min_both hb hx hy hx' hy').2
    (hm.2 _ hx (norm_pos_iff.mp hx'.1)) hv
  exact ⟨he,y,hy,hy',hs⟩

theorem extremal_section (hb : LinearIndependent ℝ b)
    (hm : MinLength (orbit4 b) 1) (hv : vol4 b = 1/2)
    {y : E4} (hy : y ∈ dual4 b) (hy' : ‖y‖ ^ 2 = 2) :
    ∃ d : Basis4, Same4 b d ∧ Section4 d y ∧ |⟪y,d 0⟫_ℝ| = 1 ∧
      covol (fullTail d) ^ 2 = 1/2 := by
  have hn : y ≠ 0 := by intro h; simp [h] at hy'
  obtain ⟨d,he,hd,hlo,hhi⟩ := section_lower hb hm hy hn
  obtain ⟨hi,h⟩ := section_det (he.indep hb) hd
  have hp := LayerFrame.covol_pos hi
  rw [he.1, hv] at h
  rw [hv] at hhi
  have hc : covol (fullTail d) ^ 2 = 1/2 := by
    nlinarith only [hlo, pow_le_pow_left₀ hp.le hhi 2, hy']
  refine ⟨d,he,hd,?_,hc⟩
  have h' : covol (fullTail d) = 1/2 * ‖y‖ := by
    nlinarith only [hp,hc,hy',norm_nonneg y]
  apply mul_left_cancel₀ hp.ne'
  rw [mul_one,h,h']

end FourierGaps
