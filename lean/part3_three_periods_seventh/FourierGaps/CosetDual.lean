-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Line
open scoped InnerProductSpace Classical

theorem coset_dual {b d : Basis4} {a : E4}
    (hK : ∀ x, x ∈ orbit4 d ↔ x ∈ orbit4 b ∧ phase4 a x = 1)
    (h : ∀ x ∈ orbit4 b, phase4 a x = 1 ∨ phase4 a x = -1)
    (hn : ∃ x ∈ orbit4 b, phase4 a x = -1) :
    ∀ p, p ∈ dual4 d ↔ p ∈ dual4 b ∨ p-a ∈ dual4 b := by
  have dual_phase (c : Basis4) (q : E4) :
      q ∈ dual4 c ↔ ∀ x ∈ orbit4 c, phase4 q x = 1 := by
    constructor
    · intro hq
      change ∀ i : Fin 4, ∃ k : ℤ, ⟪q,c i⟫_ℝ = (k : ℝ) at hq
      choose m hm using hq
      rintro _ ⟨n, rfl⟩
      apply (phase4_one q (latticeShift c n)).mpr
      refine ⟨∑ i : Fin 4, n i * m i, ?_⟩
      simp only [latticeShift, inner_sum, real_inner_smul_right, hm,
        Int.cast_sum, Int.cast_mul]
    · intro hq i
      exact (phase4_one q (c i)).mp (hq (c i) (orbit4_mem c i))
  intro p
  have hshift (x : E4) :
      phase4 (p-a) x = 1 ↔ phase4 p x = phase4 a x := by
    have he := phase4_left_add x (p-a) a
    rw [sub_add_cancel] at he
    constructor
    · intro hx
      rw [he, hx, one_mul]
    · intro hx
      apply mul_right_cancel₀ (phase4_nz a x)
      rw [← he, hx, one_mul]
  rw [dual_phase d p, dual_phase b p, dual_phase b (p-a)]
  constructor
  · intro hp
    obtain ⟨v, hv, hav⟩ := hn
    have hsum (x : E4) (hx : x ∈ orbit4 b) (hax : phase4 a x = -1) :
        phase4 p x * phase4 p v = 1 := by
      rw [← phase4_right_add p x v]
      apply hp (x+v)
      refine (hK (x+v)).mpr ⟨orbit4_add hx hv, ?_⟩
      rw [phase4_right_add a x v, hax, hav, neg_mul_neg, one_mul]
    have hs : phase4 p v ^ 2 = (1 : ℂ) ^ 2 := by
      rw [one_pow, pow_two, hsum v hv hav]
    have hodd (x : E4) (hx : x ∈ orbit4 b) (hax : phase4 a x = -1) :
        phase4 p x = phase4 p v :=
      mul_right_cancel₀ (phase4_nz p v)
        ((hsum x hx hax).trans (hsum v hv hav).symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hpv | hpv
    · left
      intro x hx
      rcases h x hx with hax | hax
      · exact hp x ((hK x).mpr ⟨hx, hax⟩)
      · exact (hodd x hx hax).trans hpv
    · right
      intro x hx
      apply (hshift x).mpr
      rcases h x hx with hax | hax
      · exact (hp x ((hK x).mpr ⟨hx, hax⟩)).trans hax.symm
      · exact (hodd x hx hax).trans (hpv.trans hax.symm)
  · rintro (hp | hp) x hx
    · exact hp x ((hK x).mp hx).1
    · obtain ⟨hb, ha⟩ := (hK x).mp hx
      exact ((hshift x).mp (hp x hb)).trans ha

end FourierGaps
