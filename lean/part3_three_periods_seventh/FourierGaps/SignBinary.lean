-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Sign
public import FourierGaps.OddFunctional

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality

theorem short_functional {b : Basis4} (hs : (shortSet b).Nonempty)
    {χ : E4 → ℂ} (hzero : χ 0 = 1)
    (hadd : ∀ x y, χ (x+y) = χ x * χ y)
    (hshort : ∀ x ∈ shortSet b, χ x = -1)
    (hspan : ∀ x ∈ orbit4 b, x ∈ Submodule.span ℝ (shortSet b) → χ x ^ 2 = 1) :
    ∃ L : Parity4 →ₗ[ZMod 2] ZMod 2, ∀ n, latticeShift b n ∈ shortSet b → L (parity n) = 1 := by
  let f : Indices4 →+ E4 :=
    { toFun := latticeShift b
      map_zero' := by simp [latticeShift]
      map_add' := by
        intro n m
        simp only [latticeShift, Pi.add_apply, Int.cast_add, add_smul,
          Finset.sum_add_distrib] }
  let S : Set Indices4 := {n | f n ∈ shortSet b}
  let V : Submodule ℝ E4 := Submodule.span ℝ (shortSet b)
  have hS : S.Nonempty := by
    obtain ⟨x, hx⟩ := hs
    obtain ⟨n, rfl⟩ := hx.1
    exact ⟨n, hx⟩
  have hV (n : Indices4) (hn : n ∈ S) : f n ∈ V :=
    Submodule.subset_span (show f n ∈ shortSet b from hn)
  let K : AddSubgroup E4 :=
    { carrier := {x | x ∈ V ∧ χ x = 1}
      zero_mem' := ⟨V.zero_mem, hzero⟩
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨V.add_mem hx hy, ?_⟩
        rw [hadd, hx', hy', one_mul]
      neg_mem' := by
        rintro x ⟨hx, hx'⟩
        refine ⟨V.neg_mem hx, ?_⟩
        simpa only [neg_add_cancel, hzero, hx', mul_one] using
          (hadd (-x) x).symm }
  refine odd_functional (S := S) hS ?_
  intro n hn m hm
  have hmK : f m ∈ K := by
    induction hm using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, ha, c, hc, rfl⟩ := hu
      rw [map_sub]
      refine ⟨V.sub_mem (hV a ha) (hV c hc), ?_⟩
      have he := hadd (f a - f c) (f c)
      rw [sub_add_cancel, hshort (f a) ha, hshort (f c) hc,
        mul_neg_one] at he
      exact neg_inj.mp he.symm
    | zero =>
      rw [map_zero]
      exact K.zero_mem
    | add x y _ _ hx hy =>
      rw [map_add]
      exact K.add_mem hx hy
    | smul z x _ hx =>
      rw [map_zsmul]
      apply K.zsmul_mem
      exact hx
  change f m ∈ V ∧ χ (f m) = 1 at hmK
  intro hp
  have hd (i : Fin 4) : ∃ z : ℤ, n i - m i = 2 * z := by
    have hi : (n i : ZMod 2) = (m i : ZMod 2) := congrFun hp i
    have hz : ((n i - m i : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, hi, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    exact hz
  choose k hk using hd
  have he : n - m = k + k := by
    funext i
    rw [Pi.sub_apply, Pi.add_apply, hk i, two_mul]
  have hdiff : f n - f m = f k + f k := by
    rw [← map_sub, he, map_add]
  have hdouble : (2 : ℝ) • f k ∈ V := by
    rw [two_smul, ← hdiff]
    exact V.sub_mem (hV n hn) hmK.1
  have hkV : f k ∈ V := by
    have h := V.smul_mem (2 : ℝ)⁻¹ hdouble
    rwa [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] at h
  have hsq : χ (f k) ^ 2 = 1 :=
    hspan (f k) ⟨k, rfl⟩ hkV
  have hn' : f n = f k + f k + f m :=
    sub_eq_iff_eq_add.mp hdiff
  have hone : χ (f n) = 1 := by
    rw [hn', hadd, hadd, ← pow_two, hsq, hmK.2, one_mul]
  rw [hshort (f n) hn] at hone
  norm_num at hone

end FourierGaps
