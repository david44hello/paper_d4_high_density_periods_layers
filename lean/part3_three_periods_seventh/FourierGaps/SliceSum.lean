-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Slices
public import FourierGaps.HalfPeriod

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality FourierTransform
open scoped InnerProductSpace SchwartzMap

theorem slice_sum (v p : E4) (b : Frame) (f : 𝓢(E4, ℂ)) :
    (∑' n : Fin 4 → ℤ, if n 0 = 0 then (𝓕 f) (p + latticeShift (halfPeriod v b) n) else 0) =
      ∑' m : Fin 3 → ℤ, (𝓕 f) (p + shift b m) := by
  let S : Set (Fin 4 → ℤ) := {n | n 0 = 0}
  let F : (Fin 4 → ℤ) → ℂ :=
    fun n => (𝓕 f) (p + latticeShift (halfPeriod v b) n)
  let e : (Fin 3 → ℤ) ≃ ↥S :=
    { toFun := fun m => ⟨Fin.cons 0 m, by simp [S]⟩
      invFun := fun n i => n.val i.succ
      left_inv := by
        intro m
        funext i
        simp
      right_inv := by
        intro n
        have hn : n.val 0 = 0 := n.property
        apply Subtype.ext
        funext i
        cases i using Fin.cases with
        | zero => simp [hn]
        | succ j => simp }
  calc
    _ = ∑' n : Fin 4 → ℤ, S.indicator F n := by
      refine tsum_congr fun n => ?_
      by_cases hn : n 0 = 0
      · simp [Set.indicator, S, F, hn]
      · simp [Set.indicator, S, F, hn]
    _ = ∑' n : S, F n.val := (tsum_subtype S F).symm
    _ = ∑' m : Fin 3 → ℤ, F (e m).val :=
      (e.tsum_eq (fun n : S => F n.val)).symm
    _ = _ := by
      refine tsum_congr fun m => ?_
      change (𝓕 f) (p + latticeShift (halfPeriod v b) (Fin.cons 0 m)) =
        (𝓕 f) (p + shift b m)
      rw [halfPeriod_shift v b m]

theorem slice_sum_phase {v : E4} {b : Frame} (h : NormalFrame v b)
    (f : 𝓢(E4, ℂ)) (p : E4) (t : ℝ) (n : Fin 4 → ℤ) :
    verticalPhase t ⟪v,p⟫_ℝ *
        (𝓕 (SchwartzMap.compSubConstCLM ℂ (-(t • v)) f)) (p + latticeShift (halfPeriod v b) n) =
      Complex.exp (Real.pi * Complex.I * (t:ℂ) * ((n 0 : ℤ):ℂ)) *
        (𝓕 f) (p + latticeShift (halfPeriod v b) n) := by
  rw [fourier_lattice_translate f (t • v) (p + latticeShift (halfPeriod v b) n),
    verticalPhase, ← mul_assoc, ← Complex.exp_add, real_inner_smul_left,
    inner_add_right, h.normal_coord n]
  congr 2
  push_cast
  ring

end FourierGaps
