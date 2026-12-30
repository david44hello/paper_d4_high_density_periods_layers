-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Sign
public import FourierGaps.HalfArithmetic
public import FourierGaps.HalfShort

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality

theorem half_force {x : E4} (hx : x ∉ halfGrid) (hd : x+x ∈ halfGrid)
    {χ : E4 → ℂ} (hz : χ 0 = 1) (ha : ∀ v w, χ (v+w) = χ v * χ w)
    (hs : ∀ y, y-x ∈ halfGrid → ‖y‖ < 1 → χ y = -1) :
    (∀ y ∈ halfGrid, χ y = 1) ∧ χ x = -1 := by
  obtain ⟨hshort, y, z, hy, hz', hylt, hzlt, hyz⟩ := half_short hx hd
  have hdiff (v w : E4) : χ (v - w) = 1 ↔ χ v = χ w := by
    constructor
    · intro h
      have he := ha (v - w) w
      rwa [sub_add_cancel, h, one_mul] at he
    · intro h
      rw [sub_eq_add_neg, ha, h, ← ha, add_neg_cancel, hz]
  have hb (i : Fin 4) : χ (gridBasis i) = 1 := by
    obtain ⟨v, hv, hvlt, hwlt⟩ := hshort i
    have hw : v - gridBasis i - x ∈ halfGrid := by
      rw [sub_right_comm, sub_eq_add_neg (v - x) (gridBasis i)]
      exact half_add hv (half_neg (half_coord i))
    have he := (hdiff v (v - gridBasis i)).mpr
      ((hs v hv hvlt).trans (hs (v - gridBasis i) hw hwlt).symm)
    rwa [sub_sub_cancel] at he
  have hmul (i : Fin 4) (m : ℤ) : χ ((m : ℝ) • gridBasis i) = 1 := by
    induction m using Int.induction_on with
    | zero =>
      rw [Int.cast_zero, zero_smul, hz]
    | succ n ih =>
      rw [Int.cast_add, Int.cast_one, add_smul, one_smul, ha, ih, hb i, one_mul]
    | pred n ih =>
      rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul]
      exact (hdiff _ _).mpr (ih.trans (hb i).symm)
  have hint (v : E4) (hv : ∀ i, ∃ m : ℤ, v i = (m : ℝ)) :
      χ v = 1 := by
    have hterm (i : Fin 4) : χ (v i • gridBasis i) = 1 := by
      obtain ⟨m, hm⟩ := hv i
      rw [hm]
      exact hmul i m
    rw [← gridBasis_sum v, Fin.sum_univ_four]
    simp only [ha, hterm, one_mul]
  have hhalf (v : E4) (hv : ∀ i, ∃ m : ℤ, v i = (m : ℝ) + 1/2) :
      χ v = χ halfStep := by
    apply (hdiff v halfStep).mp
    apply hint (v - halfStep)
    intro i
    obtain ⟨m, hm⟩ := hv i
    refine ⟨m, ?_⟩
    change v i - (1/2 : ℝ) = (m : ℝ)
    rw [hm, add_sub_cancel_right]
  have hχy : χ y = -1 := hs y hy hylt
  have hχz : χ z = -1 := hs z hz' hzlt
  have hstep : χ halfStep = 1 :=
    (hhalf (y - z) hyz).symm.trans
      ((hdiff y z).mpr (hχy.trans hχz.symm))
  have hall : ∀ v ∈ halfGrid, χ v = 1 := by
    intro v hv
    rcases hv with hv | hv
    · exact hint v hv
    · exact (hhalf v hv).trans hstep
  exact ⟨hall, ((hdiff y x).mp (hall (y - x) hy)).symm.trans hχy⟩

end FourierGaps
