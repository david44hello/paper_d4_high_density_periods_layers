-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace

theorem lattice_character {b : Basis4} (hi : LinearIndependent ℝ b) {χ : E4 → ℂ}
    (hu : ∀ x ∈ orbit4 b, ‖χ x‖ = 1)
    (hadd : ∀ x ∈ orbit4 b, ∀ y ∈ orbit4 b, χ (x+y) = χ x * χ y) :
    ∃ p : E4, ∀ x ∈ orbit4 b, χ x = phase4 p x := by
  let a : Fin 4 → ℝ := fun i => Complex.arg (χ (b i)) / (2 * Real.pi)
  let p : E4 := ∑ i : Fin 4, a i • dualBasis4 b hi i
  have hp (i : Fin 4) : ⟪p, b i⟫_ℝ = a i :=
    sum_inner_of_pairing4 (dualBasis4 b hi) b (dualBasis4_inner b hi) a i
  have hgen (i : Fin 4) : χ (b i) = phase4 p (b i) := by
    have ha : a i * (2 * Real.pi) = Complex.arg (χ (b i)) :=
      div_mul_cancel₀ (Complex.arg (χ (b i))) (mul_ne_zero two_ne_zero Real.pi_pos.ne')
    have he : 2 * Real.pi * Complex.I * (a i : ℂ) =
        (Complex.arg (χ (b i)) : ℂ) * Complex.I := by
      rw [← ha]
      push_cast
      ring
    rw [phase4, hp i, he]
    symm
    simpa only [hu (b i) (orbit4_mem b i), Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I (χ (b i))
  have h0 : (0 : E4) ∈ orbit4 b := ⟨0, by simp [latticeShift]⟩
  have hz : χ 0 = 1 := by
    have hn : χ 0 ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [hu 0 h0]
      exact one_ne_zero
    apply mul_left_cancel₀ hn
    rw [← hadd 0 h0 0 h0, zero_add, mul_one]
  have hp0 : phase4 p 0 = 1 := by simp [phase4]
  let K : AddSubgroup E4 :=
    { carrier := {x | x ∈ orbit4 b ∧ χ x = phase4 p x}
      zero_mem' := ⟨h0, hz.trans hp0.symm⟩
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨orbit4_add hx hy, ?_⟩
        rw [hadd x hx y hy, hx', hy', phase4_right_add p x y]
      neg_mem' := by
        rintro x ⟨hx, hx'⟩
        refine ⟨orbit4_neg hx, ?_⟩
        apply mul_left_cancel₀ (phase4_nz p x)
        rw [← phase4_right_add p x (-x), ← hx',
          ← hadd x hx (-x) (orbit4_neg hx), add_neg_cancel, hz, hp0] }
  have hb (i : Fin 4) : b i ∈ K := ⟨orbit4_mem b i, hgen i⟩
  refine ⟨p, ?_⟩
  rintro _ ⟨m, rfl⟩
  have hm : latticeShift b m ∈ K := by
    unfold latticeShift
    apply K.sum_mem
    intro i _
    rw [Int.cast_smul_eq_zsmul]
    exact K.zsmul_mem (hb i) (m i)
  exact hm.2

theorem character_order {b : Basis4} (hi : LinearIndependent ℝ b) (hv : vol4 b = 1/4)
    {χ : E4 → ℂ}
    (hu : ∀ x ∈ orbit4 b, ‖χ x‖ = 1)
    (hadd : ∀ x ∈ orbit4 b, ∀ y ∈ orbit4 b, χ (x+y) = χ x * χ y)
    (hs : ∀ x ∈ shortSet b, χ x = -1) :
    (∀ x ∈ orbit4 b, χ x = 1 ∨ χ x = -1) ∧
    ∃ d : Basis4, LinearIndependent ℝ d ∧ vol4 d = 1/2 ∧
      MinLength (orbit4 d) 1 ∧ ∀ x, x ∈ orbit4 d ↔ x ∈ orbit4 b ∧ χ x = 1 := by
  obtain ⟨p, hp⟩ := lattice_character hi hu hadd
  have hs' (x : E4) (hx : x ∈ shortSet b) : phase4 p x = -1 :=
    (hp x hx.1).symm.trans (hs x hx)
  have hz : phase4 p 0 = 1 := by simp [phase4]
  obtain ⟨hord, d, hd, hvd, hmin, hker⟩ :=
    sign_order (χ := phase4 p) hi hv hz (phase4_right_add p) hs'
  refine ⟨?_, d, hd, hvd, hmin, ?_⟩
  · intro x hx
    rw [hp x hx]
    exact hord x hx
  · intro x
    rw [hker x]
    constructor
    · rintro ⟨hx, he⟩
      exact ⟨hx, (hp x hx).trans he⟩
    · rintro ⟨hx, he⟩
      exact ⟨hx, (hp x hx).symm.trans he⟩

/-- Rounding within the real span proves integral generation on the
lattice intersection. This conclusion does not require a character. -/
theorem generated_by_shorts {b : Basis4} {x : E4}
    (hx : x ∈ orbit4 b) (he : x ∈ Submodule.span ℝ (shortSet b)) :
    x ∈ Submodule.span ℤ (shortSet b) := by
  classical
  let K := Submodule.span ℤ (shortSet b)
  obtain ⟨t,ht,m,hm⟩ := round_span (S := shortSet b) (fun _ hv => hv.2.2) he
  let p := ∑ v ∈ t, (m v : ℝ) • v
  have hk : p ∈ K := by
    apply K.sum_mem
    intro v hv
    rw [Int.cast_smul_eq_zsmul]
    exact K.smul_mem _ (Submodule.subset_span (ht hv))
  have ho : p ∈ orbit4 b := by
    let B : AddSubgroup E4 :=
      { carrier := orbit4 b
        zero_mem' := ⟨0, by simp [latticeShift]⟩
        neg_mem' := orbit4_neg
        add_mem' := orbit4_add }
    exact B.sum_mem fun v hv => orbit4_zsmul (ht hv).1 (m v)
  have hr : x - p ∈ K := by
    by_cases h : x - p = 0
    · rw [h]
      exact K.zero_mem
    exact Submodule.subset_span (show x - p ∈ shortSet b from ⟨orbit4_sub hx ho, h, hm⟩)
  simpa only [sub_add_cancel] using K.add_mem hr hk

/-- For a lattice character taking value minus one on every short vector,
the character is nontrivial of order two and its kernel is a rotated dual
checkerboard. -/
theorem character_kernel {b : Basis4} (hi : LinearIndependent ℝ b) (hv : vol4 b = 1/4)
    {χ : E4 → ℂ}
    (hu : ∀ x ∈ orbit4 b, ‖χ x‖ = 1)
    (hadd : ∀ x ∈ orbit4 b, ∀ y ∈ orbit4 b, χ (x+y) = χ x * χ y)
    (hs : ∀ x ∈ shortSet b, χ x = -1) :
    (∃ x ∈ orbit4 b, χ x = -1) ∧
    (∀ x ∈ orbit4 b, χ x = 1 ∨ χ x = -1) ∧
    ∃ U : E4 ≃ₗᵢ[ℝ] E4, {x | x ∈ orbit4 b ∧ χ x = 1} = U '' halfGrid := by
  obtain ⟨x, hx⟩ := quarter_short hi hv
  obtain ⟨hord, d, hd, hvd, hmin, hker⟩ := character_order hi hv hu hadd hs
  obtain ⟨U, hU⟩ := half_extremal hd hmin hvd
  exact ⟨⟨x, hx.1, hs x hx⟩, hord, U, (Set.ext fun x => (hker x).symm).trans hU⟩

end FourierGaps
