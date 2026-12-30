-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.BasisMove
public import FourierGaps.BasisMinimum
public import FourierGaps.SectionDet
public import FourierGaps.HermiteThree

/-!
# Cutting by an integral normal
Version 1.00. Minimize the sum of absolute pairings over bases. A shear
eliminates the possibility of two nonzero pairings in a minimum.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical InnerProductSpace

private theorem minimize_pairings (b : Basis4) (y : E4) (hy : y ∈ dual4 b) :
    ∃ (d : Basis4) (n : Fin 4 → ℤ), Same4 b d ∧ (∀ i, ⟪y,d i⟫_ℝ = (n i : ℝ)) ∧
      ∀ i j, n i ≠ 0 → n j ≠ 0 → i = j := by
  let P (k : ℕ) := ∃ (d : Basis4) (n : Fin 4 → ℤ), Same4 b d ∧
    (∀ i, ⟪y,d i⟫_ℝ = (n i : ℝ)) ∧ ∑ i, (n i).natAbs = k
  have hp : ∃ k, P k := by
    change ∀ i, ∃ m : ℤ, ⟪y,b i⟫_ℝ = m at hy
    choose n hn using hy
    exact ⟨_, b, n, ⟨rfl,rfl⟩, hn, rfl⟩
  obtain ⟨d,n,he,hn,hc⟩ := Nat.find_spec hp
  have hmove (i j : Fin 4) (h : i ≠ j) (a : ℤ) :
      (n i).natAbs ≤ (n i + a * n j).natAbs := by
    let m := Function.update n i (n i + a * n j)
    have hm (l) : ⟪y, (move4 d i j a) l⟫_ℝ = (m l : ℝ) := by
      by_cases hl : l = i
      · subst l
        simp [move4, m, inner_add_right, real_inner_smul_right, hn]
      · simp [move4,m,hl,hn]
    have hle : Nat.find hp ≤ ∑ l, (m l).natAbs :=
      Nat.find_min' hp ⟨_, m, he.trans (move4_same d h a), hm, rfl⟩
    rw [← hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun l => (m l).natAbs) (Finset.mem_univ i)] at hle
    have hs : (∑ l ∈ Finset.univ.erase i, (m l).natAbs) =
        ∑ l ∈ Finset.univ.erase i, (n l).natAbs :=
      Finset.sum_congr rfl (fun l hl => by rw [show m l = n l from
        Function.update_of_ne (Finset.mem_erase.mp hl).1 _ _])
    rw [hs, show m i = _ from Function.update_self _ _ _] at hle
    exact Nat.le_of_add_le_add_right hle
  refine ⟨d,n,he,hn, fun i j hi hj => ?_⟩
  by_contra h
  have h1 := hmove i j h 1
  have h2 := hmove i j h (-1)
  have h3 := hmove j i (Ne.symm h) 1
  have h4 := hmove j i (Ne.symm h) (-1)
  simp only [one_mul, neg_mul] at h1 h2 h3 h4
  omega

theorem cut_section {b : Basis4} (hb : LinearIndependent ℝ b)
    {y : E4} (hy : y ∈ dual4 b) (hy0 : y ≠ 0) :
    ∃ d : Basis4, Same4 b d ∧ Section4 d y := by
  obtain ⟨d,n,he,hn,hs⟩ := minimize_pairings b y hy
  have hne : ∃ i, n i ≠ 0 := by
    by_contra! h
    apply hy0
    apply (latticeTransposeEquiv d (he.indep hb)).injective
    rw [map_zero]
    ext i
    rw [latticeTransposeEquiv_apply, hn, h, Int.cast_zero, PiLp.zero_apply]
  obtain ⟨i,hi⟩ := hne
  let e := Equiv.swap (0 : Fin 4) i
  have he0 : e 0 = i := Equiv.swap_apply_left _ _
  refine ⟨d ∘ e, he.trans (perm4_same d e), fun j => ?_, n i, hi, ?_⟩
  · have hz : n (e j.succ) = 0 := by
      by_contra h
      exact Fin.succ_ne_zero j (e.injective ((hs _ _ h hi).trans he0.symm))
    simp only [fullTail, Function.comp_apply, hn, hz, Int.cast_zero]
  · simp only [Function.comp_apply, he0, hn]

theorem section_lower {b : Basis4} (hb : LinearIndependent ℝ b) {r : ℝ}
    (hm : MinLength (orbit4 b) r) {y : E4} (hy : y ∈ dual4 b) (hy0 : y ≠ 0) :
    ∃ d : Basis4, Same4 b d ∧ Section4 d y ∧
      r ^ 6 ≤ 2 * covol (fullTail d) ^ 2 ∧ covol (fullTail d) ≤ vol4 b * ‖y‖ := by
  obtain ⟨d,he,hd⟩ := cut_section hb hy hy0
  obtain ⟨hi,hc⟩ := section_det (he.indep hb) hd
  have hs := fullTail_orbit d
  rw [he.2] at hs
  refine ⟨d,he,hd, hermite_three hi ⟨hm.1, fun x hx => hm.2 x (hs hx)⟩, ?_⟩
  rw [he.1] at hc
  obtain ⟨n,hn,h⟩ := hd.2
  have hl : 1 ≤ |(n : ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |n| by have := abs_pos.mpr hn; omega)
  rw [h] at hc
  exact (le_mul_of_one_le_right (LayerFrame.covol_pos hi).le hl).trans_eq hc

end FourierGaps
