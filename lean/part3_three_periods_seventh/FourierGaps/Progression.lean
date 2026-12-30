-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Band
public import FourierGaps.Stack

/-!
# Phase sequences on a single progression of heights
Version 1.00. Each occurrence of a label contributes a complex number of
modulus one. An absent label contributes zero.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical

variable {X : Config} {u : ℝ}

structure Progression (D : Stack X u) where
  t : ℝ
  e : ℤ ≃ D.I
  heights : ∀ n, D.height (e n) = t + (n:ℝ)/u

theorem Stack.progression (D : Stack X u) (hu : 0 < u) (hu' : u < 2)
    (ht : X.TranslationBounded) (hg : X.UnitGap) : Nonempty (Progression D) := by
  obtain ⟨t,e,h⟩ := D.single_heights hu hu' ht hg
  exact ⟨t,e,h⟩

namespace Progression
variable {D : Stack X u} (P : Progression D)

def labels (n : ℤ) := spectrum3 D.v (D.b (P.e n))

def present (y : E4) := ∃ n, y ∈ P.labels n

def common (y : E4) := ∀ n, y ∈ P.labels n

def coeff (y : E4) (n : ℤ) := D.mode y (P.e n)

def centered (y : E4) (n : ℤ) := freq (1/2) (n:ℂ) * P.coeff y n

def width (u : ℝ) (y : E4) := 1/2 - Real.sqrt (1-‖y‖^2)/u

theorem coeff_gap (hu : 0 < u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    {y : E4} (hy : ⟪D.v,y⟫_ℝ = 0) (hy0 : y ≠ 0) (h : ‖y‖ < 1) :
    heightGap (fun n : ℤ => P.t + (n:ℝ)/u) (P.coeff y) 0 (Real.sqrt (1-‖y‖^2)) := by
  intro φ hk hs
  have hsum := D.weighted hu ht hg hy hy0 h φ hk hs
  have hsum' := (P.e.hasSum_iff).mpr hsum
  simpa only [coeff, Function.comp_def, P.heights] using hsum'

theorem coeff_norm (y : E4) (n : ℤ) :
    ‖P.coeff y n‖ = if y ∈ P.labels n then 1 else 0 := by
  unfold coeff Stack.mode modeAt labels
  split
  · exact phase_norm _ _
  · exact norm_zero

theorem bounded (y : E4) : BoundedSeq (P.coeff y) := by
  intro n
  rw [coeff_norm]
  split <;> norm_num

theorem centered_norm (y : E4) (n : ℤ) :
    ‖P.centered y n‖ = if y ∈ P.labels n then 1 else 0 := by
  rw [centered, norm_mul, coeff_norm, norm_freq]
  simp

theorem center_ne (y : E4) (n : ℤ) :
    P.centered y n ≠ 0 ↔ y ∈ P.labels n := by
  rw [← norm_ne_zero_iff,centered_norm]
  split <;> simp_all

theorem center_some {y : E4} (hy : P.present y) : ∃ n, P.centered y n ≠ 0 :=
  hy.imp fun n h => (P.center_ne y n).mpr h

theorem horizontal_of_present {y : E4} (hy : P.present y) : ⟪D.v,y⟫_ℝ = 0 := by
  obtain ⟨_,h⟩ := hy
  exact h.1

include P in
theorem injective (hu : 0 < u) : Function.Injective X.pos := by
  intro i j hij
  obtain ⟨⟨a,m⟩,rfl⟩ := D.e.surjective i
  obtain ⟨⟨b,n⟩,rfl⟩ := D.e.surjective j
  rw [D.pos,D.pos] at hij
  have hh (k : D.I) (r : Fin 3 → ℤ) :
      ⟪D.v,D.p k + shift (D.b k) r⟫_ℝ = D.height k := by
    simp [Stack.height,shift,inner_add_right,inner_sum,real_inner_smul_right,(D.normal k).2.2]
  have hab : a = b := by
    have he := congrArg (fun z : E4 => ⟪D.v,z⟫_ℝ) hij
    rw [hh,hh] at he
    obtain ⟨a',rfl⟩ := P.e.surjective a
    obtain ⟨b',rfl⟩ := P.e.surjective b
    rw [P.heights,P.heights] at he
    exact congrArg P.e (Int.cast_injective (α := ℝ)
      (div_left_inj₀ hu.ne' |>.mp (add_left_cancel he)))
  subst b
  have hmn := PeriodOrbits.shift_injective _ (D.normal a).2.1 (add_left_cancel hij)
  rw [hmn]

end Progression
end FourierGaps
