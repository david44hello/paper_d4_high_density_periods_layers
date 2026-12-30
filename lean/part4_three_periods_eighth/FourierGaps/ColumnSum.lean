-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality

theorem cube_det_sum (v : Fin 4 → Bool → E4) (c : E4) :
    16 * (Matrix.of (fun i j : Fin 4 => (1/2:ℝ) *
      (v j true i - v j false i))).det ≤
    ∑ s : Fin 4 → Bool, |(Matrix.of (fun i j : Fin 4 => (v j (s j) - c) i)).det| := by
  let D := (Matrix.detRowAlternating (n := Fin 4) (R := ℝ)).toMultilinearMap
  have hD (x : Fin 4 → Fin 4 → ℝ) :
      D x = (Matrix.of fun i j : Fin 4 => x j i).det :=
    Matrix.det_transpose (Matrix.of fun i j : Fin 4 => x j i)
  let ε : Bool → ℝ := fun b => if b then 1 else -1
  let w : Fin 4 → Bool → Fin 4 → ℝ :=
    fun j b i => (v j b - c) i
  let g : Fin 4 → Bool → Fin 4 → ℝ :=
    fun j b => ε b • w j b
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j : Fin 4 =>
      (1 / 2 : ℝ) * (v j true i - v j false i)
  have hA : (Matrix.of fun i j : Fin 4 => (∑ b : Bool, g j b) i) =
      (2 : ℝ) • A := by
    ext i j
    simp only [A, Matrix.of_apply, Matrix.smul_apply, Fintype.sum_bool,
      g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, PiLp.sub_apply,
      show ε true = 1 from rfl, show ε false = -1 from rfl]
    ring
  have hscale : 16 * A.det = D (fun j => ∑ b : Bool, g j b) := by
    rw [hD, hA, Matrix.det_smul, Fintype.card_fin]
    norm_num
  change 16 * A.det ≤ _
  rw [hscale, D.map_sum (α := fun _ : Fin 4 => Bool) g]
  refine Finset.sum_le_sum fun s _ => ?_
  have hsign : |∏ j : Fin 4, ε (s j)| = 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    cases s j <;> simp [ε]
  change D (fun j => ε (s j) • w j (s j)) ≤ _
  rw [D.map_smul_univ (fun j => ε (s j)) (fun j => w j (s j)),
    smul_eq_mul]
  refine (le_abs_self _).trans_eq ?_
  simp only [abs_mul, RingHom.id_apply, hsign, one_mul]
  exact congrArg (fun x : ℝ => |x|) (hD (fun j => w j (s j)))

end FourierGaps
