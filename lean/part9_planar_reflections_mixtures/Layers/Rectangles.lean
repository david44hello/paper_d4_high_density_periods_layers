-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Rigidity

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


/-- A full-rank sublattice has at least the area of the original lattice. -/
theorem area_le_of_lattice_subset {b c : Frame2} (hc : LinearIndependent ℝ c)
    (h : Lattice2 c ⊆ Lattice2 b) : area2 b ≤ area2 c := by
  obtain ⟨p,hp⟩ := h (show c 0 ∈ Lattice2 c from ⟨![1,0], by simp [shift2]⟩)
  obtain ⟨q,hq⟩ := h (show c 1 ∈ Lattice2 c from ⟨![0,1], by simp [shift2]⟩)
  let m := p 0 * q 1 - p 1 * q 0
  have hd : det2 c = (m : ℝ) * det2 b := by
    have he : c = ![shift2 b p, shift2 b q] := by
      ext i
      fin_cases i <;> simp [hp, hq]
    rw [he]
    exact det2_unimodular b _ _ _ _
  have hm : m ≠ 0 := by
    intro hm
    apply det2_ne_zero_of_indep hc
    rw [hd, hm, Int.cast_zero, zero_mul]
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    exact_mod_cast Int.one_le_abs hm
  unfold area2
  rw [hd, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) hm1

theorem label_of_same {b c : Frame2} (h : Lattice2 c = Lattice2 b)
    {a : E2} (ha : a ∈ DualLattice2 c) : a ∈ DualLattice2 b := by
  intro n
  have hn : shift2 b n ∈ Lattice2 c := h.symm ▸ (show shift2 b n ∈ Lattice2 b from ⟨n,rfl⟩)
  obtain ⟨m,hm⟩ := hn
  rw [← hm]
  exact ha m

theorem rectangle_short {b : Frame2} (hb : 0 < area2 b) (hr : Rectangular b) :
    ∃ x, HasSq b x ∧ x ≤ 1 / area2 b := by
  obtain ⟨c,hc,eqc,ho⟩ := hr
  have hare : area2 b ≤ area2 c := area_le_of_lattice_subset hc eqc.subset
  have hac : area2 c = ‖c 0‖ * ‖c 1‖ := by
    have hs := det2_sq_eq (c 0) (c 1)
    rw [ho, zero_pow (by decide : 2 ≠ 0), sub_zero] at hs
    have ha : area2 c ^ 2 = (‖c 0‖ * ‖c 1‖) ^ 2 := by
      rw [area2, sq_abs, mul_pow]
      exact hs
    exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp ha
  have hmax : √(area2 b) ≤ max ‖c 0‖ ‖c 1‖ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨le_trans (norm_nonneg _) (le_max_left _ _), hare.trans ?_⟩
    rw [hac, sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _)
      (le_trans (norm_nonneg _) (le_max_left _ _))
  obtain ⟨a,ha,ha0,ha'⟩ := short_dual_of_rectangular c hc ho (Real.sqrt_pos.mpr hb) hmax
  refine ⟨_, ⟨a,⟨label_of_same eqc ha,ha0⟩,rfl⟩, ?_⟩
  simpa only [div_pow,one_pow, Real.sq_sqrt hb.le] using pow_le_pow_left₀ (norm_nonneg a) ha' 2

theorem criterion_of_largeRect {b : Frame2} (hb : area2 b ≤ 2) (hr : LargeRect b) :
    Criterion b := by
  intro hg
  obtain ⟨x,hx,hle⟩ := rectangle_short (lt_trans (by positivity) hg) (hr hg)
  exact ⟨x,hx,Mixed.criterion_of_reciprocal (u := area2 b / 2)
    (by linarith) (by linarith) (by rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)])⟩

theorem uniform_rectangles (h : Uniform (Mixture Criterion)) :
    Uniform (Mixture LargeRect) := by
  obtain ⟨ε,a₀,hε,ha₀,h⟩ := h
  refine ⟨ε,a₀,hε,ha₀,?_⟩
  rintro X Y hd ⟨P,hP⟩
  exact h X Y hd ⟨P,fun i =>
    ⟨(hP i).1,criterion_of_largeRect (hP i).1 (hP i).2⟩⟩

end Layers
