-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.HalfForce
public import FourierGaps.HalfDual
public import FourierGaps.NextSection
public import FourierGaps.SignBinary
public import FourierGaps.RoundSpan
public import FourierGaps.ParityBasis

/-!
# A character negative on all short vectors
Version 1.00. First extend the signs modulo two. Equality in the lattice bound
then identifies the even lattice and forces the original character on the entire coset.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

variable {b : Basis4} {χ : E4 → ℂ}

theorem short_span (hz : χ 0 = 1) (ha : ∀ x y, χ (x+y) = χ x * χ y)
    (hs : ∀ x ∈ shortSet b, χ x = -1) :
    ∀ x ∈ orbit4 b, x ∈ Submodule.span ℝ (shortSet b) → χ x ^ 2 = 1 := by
  let K : AddSubgroup E4 :=
    { carrier := {x | x ∈ orbit4 b ∧ χ x ^ 2 = 1}
      zero_mem' := ⟨⟨0,by simp [latticeShift]⟩,by rw [hz,one_pow]⟩
      add_mem' := by
        rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
        exact ⟨orbit4_add hx hy,by rw [ha,mul_pow,hx',hy',one_mul]⟩
      neg_mem' := by
        rintro x ⟨hx,hx'⟩
        refine ⟨orbit4_neg hx,?_⟩
        rw [← mul_one (χ (-x)^2),← hx',← mul_pow,← ha,neg_add_cancel,hz,one_pow,hx'] }
  have hmem (x : E4) (hx : x ∈ orbit4 b) (hl : ‖x‖ < 1) : x ∈ K := by
    by_cases hn : x = 0
    · rw [hn]
      exact K.zero_mem
    exact ⟨hx,by rw [hs _ ⟨hx,hn,hl⟩]; norm_num⟩
  intro x hx he
  obtain ⟨t,ht,m,hm⟩ := round_span (S := shortSet b) (fun _ hv => hv.2.2) he
  have hk : ∑ v ∈ t, (m v:ℝ) • v ∈ K := by
    apply K.sum_mem
    intro v hv
    rw [Int.cast_smul_eq_zsmul]
    exact K.zsmul_mem (hmem v (ht hv).1 (ht hv).2.2) _
  have hr := hmem _ (show x - ∑ v ∈ t, (m v:ℝ) • v ∈ orbit4 b from by
    rw [sub_eq_add_neg]; exact orbit4_add hx (orbit4_neg hk.1)) hm
  have hu := K.add_mem hr hk
  rw [sub_add_cancel] at hu
  exact hu.2

theorem orbit4_sub {x y : E4} (hx : x ∈ orbit4 b) (hy : y ∈ orbit4 b) :
    x-y ∈ orbit4 b := by
  rw [sub_eq_add_neg]
  exact orbit4_add hx (orbit4_neg hy)

theorem quarter_short (hi : LinearIndependent ℝ b) (hv : vol4 b = 1/4) :
    (shortSet b).Nonempty := by
  obtain ⟨x,hx,hm⟩ := basis_minimum b hi
  have he := hermite_four hi hm
  rw [hv] at he
  refine ⟨x,hx,norm_pos_iff.mp hm.1,?_⟩
  by_contra! hn
  linarith only [he,one_le_pow₀ hn (n := 8)]

/-- Recover the even lattice as an actual four-frame. The coset representative
can be any short vector. -/
theorem sign_order (hi : LinearIndependent ℝ b) (hv : vol4 b = 1/4)
    (hz : χ 0 = 1) (ha : ∀ x y, χ (x+y) = χ x * χ y)
    (hs : ∀ x ∈ shortSet b, χ x = -1) :
    (∀ x ∈ orbit4 b, χ x = 1 ∨ χ x = -1) ∧
    ∃ d : Basis4, LinearIndependent ℝ d ∧ vol4 d = 1/2 ∧
      MinLength (orbit4 d) 1 ∧ ∀ x, x ∈ orbit4 d ↔ x ∈ orbit4 b ∧ χ x = 1 := by
  have hn := quarter_short hi hv
  obtain ⟨L,hL⟩ := short_functional hn hz ha hs (short_span hz ha hs)
  obtain ⟨v,hv'⟩ := hn
  obtain ⟨m,rfl⟩ := hv'.1
  obtain ⟨d,hd,hvol,he⟩ := parity_basis hi L ⟨m,hL m hv'⟩
  rw [hv,show (2:ℝ)*(1/4)=1/2 by norm_num] at hvol
  have hsub : orbit4 d ⊆ orbit4 b := by
    intro x hx
    obtain ⟨k,_,hk⟩ := (he x).mp hx
    exact ⟨k,hk⟩
  have hex (x) (hx : x ∈ shortSet b) : x ∉ orbit4 d := by
    intro h
    obtain ⟨k,hk,rfl⟩ := (he x).mp h
    exact zero_ne_one (hk.symm.trans (hL k hx))
  have hm : MinLength (orbit4 d) 1 :=
    ⟨one_pos,fun x hx hx0 => le_of_not_gt fun hl => hex x ⟨hsub hx,hx0,hl⟩ hx⟩
  let v := latticeShift b m
  have hcoset (x) (hx : x ∈ orbit4 b) : x ∈ orbit4 d ∨ x-v ∈ orbit4 d := by
    obtain ⟨k,rfl⟩ := hx
    rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) (L (parity k)) with hk|hk
    · exact Or.inl ((he _).mpr ⟨k,hk,rfl⟩)
    right
    refine (he _).mpr ⟨k-m,?_,?_⟩
    · rw [show parity (k-m) = parity k - parity m by funext i; simp [parity],
        map_sub,hL m hv',hk,sub_self]
    · simp [v,latticeShift,sub_smul,Finset.sum_sub_distrib]
  have h2 : v+v ∈ orbit4 d := by
    rcases hcoset _ (orbit4_add hv'.1 hv'.1) with h|h
    · exact h
    · change v+v-v ∈ orbit4 d at h
      rw [add_sub_cancel_right] at h
      exact False.elim (hex _ hv' h)
  obtain ⟨U,hU⟩ := half_extremal hd hm hvol
  have hem (x : E4) : x ∈ orbit4 d ↔ U.symm x ∈ halfGrid := by
    rw [hU]
    exact ⟨by rintro ⟨z,hz,rfl⟩; rwa [U.symm_apply_apply],fun h => ⟨_,h,U.apply_symm_apply x⟩⟩
  have hforce := half_force (x := U.symm v) (mt (hem v).mpr (hex _ hv'))
    (by rw [← map_add]; exact (hem _).mp h2) (χ := fun z => χ (U z))
    (by rw [map_zero,hz]) (fun x y => by rw [map_add,ha]) (by
      intro y hy hlen
      have hw : U y - v ∈ orbit4 d := (hem _).mpr (by rw [map_sub,U.symm_apply_apply]; exact hy)
      have hu := orbit4_add (hsub hw) (show v ∈ orbit4 b from hv'.1)
      rw [sub_add_cancel] at hu
      refine hs _ ⟨hu,?_,by rwa [U.norm_map]⟩
      intro h
      rw [h,zero_sub] at hw
      exact hex _ hv' (by simpa only [neg_neg] using orbit4_neg hw))
  have hev (x) (hx : x ∈ orbit4 d) : χ x = 1 := by
    simpa only [U.apply_symm_apply] using hforce.1 _ ((hem x).mp hx)
  have hod (x) (hx : x-v ∈ orbit4 d) : χ x = -1 := by
    rw [← sub_add_cancel x v,ha,hev _ hx,one_mul]
    exact hs _ hv'
  refine ⟨fun x hx => (hcoset x hx).imp (hev x) (hod x),d,hd,hvol,hm,fun x =>
    ⟨fun hx => ⟨hsub hx,hev x hx⟩,?_⟩⟩
  rintro ⟨hx,hχ⟩
  exact (hcoset x hx).resolve_right fun h => by
    have hh := hod x h
    rw [hχ] at hh
    norm_num at hh

end FourierGaps
