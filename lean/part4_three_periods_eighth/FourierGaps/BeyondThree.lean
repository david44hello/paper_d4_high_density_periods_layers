-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.GridExample
public import FourierGaps.PeriodOrbits

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Matrix

/-- Translate the layer at height zero by half a unit in the first coordinate. -/
def oneLayerOffset (n : ℤ) : Fin 3 → ℝ :=
  ![if n = 0 then (1 : ℝ) / 2 else 0, 0, 0]

/-- Unit cubic grids at heights `2 * n`, with one exceptional layer. -/
def oneShiftGrid : Config :=
  shearedGrid (fun _ : ℤ => 0) oneLayerOffset

theorem oneShiftGrid_halfDensity : oneShiftGrid.HalfDensity :=
  shearedGrid_halfDensity (fun _ : ℤ => 0) oneLayerOffset

/-- Addition on the integer component of the labels induces a permutation
of the occurrences. -/
private theorem period_of_label_add (X : Config) (I : Type) (d : ℕ)
    (e : I × (Fin d → ℤ) ≃ X.Site) (n : Fin d → ℤ) (t : E4)
    (h : ∀ (j : I) (m : Fin d → ℤ),
      X.pos (e (j, m + n)) = X.pos (e (j, m)) + t) :
    IsPeriod X t := by
  let τ : Equiv.Perm (I × (Fin d → ℤ)) :=
    { toFun := fun z => (z.1, z.2 + n)
      invFun := fun z => (z.1, z.2 - n)
      left_inv := by
        rintro ⟨j, m⟩
        change (j, m + n - n) = (j, m)
        rw [add_sub_cancel_right]
      right_inv := by
        rintro ⟨j, m⟩
        change (j, m - n + n) = (j, m)
        rw [sub_add_cancel] }
  refine ⟨(e.symm.trans τ).trans e, ?_⟩
  intro x
  obtain ⟨⟨j, m⟩, rfl⟩ := e.surjective x
  change X.pos (e (τ (e.symm (e (j, m))))) = X.pos (e (j, m)) + t
  rw [e.symm_apply_apply]
  exact h j m

/-- Every translation of the horizontal unit cubic lattice is a period. -/
theorem oneShiftGrid_horizontal_period (n : Fin 3 → ℤ) :
    IsPeriod oneShiftGrid (shift (shearFrame 0) n) := by
  refine period_of_label_add oneShiftGrid ℤ 3
    (Equiv.refl (ℤ × (Fin 3 → ℤ))) n (shift (shearFrame 0) n) ?_
  intro k m
  change shearPoint (fun _ : ℤ => 0) oneLayerOffset (k, m + n) =
    shearPoint (fun _ : ℤ => 0) oneLayerOffset (k, m) + shift (shearFrame 0) n
  ext i
  fin_cases i <;>
    simp [shearPoint, shift, shearFrame, Fin.sum_univ_three] <;> ring

theorem oneShiftGrid_threePeriods : ThreePeriods oneShiftGrid (1 / 2) := by
  refine (threePeriods_iff_isPeriod oneShiftGrid (1 / 2)).mpr
    ⟨shearFrame 0, shearFrame_independent 0, ?_, oneShiftGrid_horizontal_period⟩
  rw [shearFrame_covol]
  norm_num

/-- Away from height zero, the first coordinate is integral. -/
private theorem oneShiftGrid_first_integral (p : ℤ × (Fin 3 → ℤ))
    (hp : oneShiftGrid.pos p 3 ≠ 0) :
    ∃ a : ℤ, oneShiftGrid.pos p 0 = (a : ℝ) := by
  have hn : p.1 ≠ 0 := by
    intro hz
    apply hp
    change 2 * (p.1 : ℝ) = 0
    rw [hz, Int.cast_zero, mul_zero]
  refine ⟨p.2 0, ?_⟩
  change shearPoint (fun _ : ℤ => 0) oneLayerOffset p 0 = (p.2 0 : ℝ)
  simp [shearPoint, oneLayerOffset, hn]

/-- A period with nonzero vertical component would carry a point of the
exceptional layer into ordinary layers on both its first and second iterates.
The resulting arithmetic progression cannot start at a half-integer and
have both subsequent terms integral. -/
theorem oneShiftGrid_period_horizontal (t : E4) (ht : IsPeriod oneShiftGrid t) :
    t 3 = 0 := by
  obtain ⟨e, he⟩ := ht
  let p : ℤ × (Fin 3 → ℤ) := (0, 0)
  have hp₃ : oneShiftGrid.pos p 3 = 0 := by
    change 2 * ((0 : ℤ) : ℝ) = 0
    norm_num
  have hp₀ : oneShiftGrid.pos p 0 = 1 / 2 := by
    simp [oneShiftGrid, shearedGrid, shearPoint, oneLayerOffset, p]
  by_contra ht₃
  have hq : oneShiftGrid.pos (e p) 3 ≠ 0 := by
    rw [he p, PiLp.add_apply, hp₃, zero_add]
    exact ht₃
  have hr : oneShiftGrid.pos (e (e p)) 3 ≠ 0 := by
    rw [he (e p), PiLp.add_apply, he p, PiLp.add_apply, hp₃, zero_add, ← two_mul]
    exact mul_ne_zero (by norm_num) ht₃
  obtain ⟨a, ha⟩ := oneShiftGrid_first_integral (e p) hq
  obtain ⟨b, hb⟩ := oneShiftGrid_first_integral (e (e p)) hr
  rw [he (e p), PiLp.add_apply, ha] at hb
  rw [he p, PiLp.add_apply, hp₀] at ha
  have hreal : 4 * (a : ℝ) = 2 * (b : ℝ) + 1 := by
    linarith only [ha, hb]
  have hint : 4 * a = 2 * b + 1 := by
    exact_mod_cast hreal
  omega

/-- Four periods cannot be linearly independent, since their real span
would have to contain the vertical unit vector. -/
theorem oneShiftGrid_no_four_periods (b : Fin 4 → E4)
    (hper : ∀ i : Fin 4, IsPeriod oneShiftGrid (b i)) :
    ¬ LinearIndependent ℝ b := by
  intro hb
  have hz (i : Fin 4) : b i 3 = 0 :=
    oneShiftGrid_period_horizontal (b i) (hper i)
  let v : E4 := WithLp.toLp 2 ![0, 0, 0, 1]
  obtain ⟨y, hy⟩ := (latticeLinearEquiv b hb).surjective v
  have h : (latticeLinearEquiv b hb y) 3 = 0 := by
    rw [latticeLinearEquiv_apply b hb y]
    simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hz, mul_zero, add_zero]
  rw [hy] at h
  exact one_ne_zero (show (1 : ℝ) = 0 from h)

/-- Each basis vector of a full-rank presentation permutes its occurrences. -/
private theorem presentation_basis_isPeriod (X : Config) (P : Presentation X)
    (i : Fin 4) : IsPeriod X (P.basis i) := by
  let n : Fin 4 → ℤ := fun j => if j = i then 1 else 0
  have hn : latticeShift P.basis n = P.basis i := by
    rw [latticeShift, Finset.sum_eq_single i]
    · simp [n]
    · intro j _ hji
      simp [n, hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  refine period_of_label_add X (Fin P.size) 4 P.label n (P.basis i) ?_
  intro j m
  have hadd : latticeShift P.basis (m + n) =
      latticeShift P.basis m + latticeShift P.basis n := by
    simp only [latticeShift, Pi.add_apply, Int.cast_add, add_smul,
      Finset.sum_add_distrib]
  rw [P.sites j (m + n), P.sites j m, hadd, hn, add_assoc]

theorem oneShiftGrid_not_periodic : ¬ oneShiftGrid.Periodic := by
  rintro ⟨b, m, p, e, hb, hpos⟩
  let P : Presentation oneShiftGrid := ⟨b, m, p, e, hb, hpos⟩
  exact oneShiftGrid_no_four_periods P.basis
    (presentation_basis_isPeriod oneShiftGrid P) P.independent

/-- Section 1. A half-density configuration with three independent periods
of covolume one and no fourth independent period. -/
theorem exists_threePeriods_not_periodic :
    ∃ X : Config, X.HalfDensity ∧ ThreePeriods X (1 / 2) ∧ ¬ X.Periodic :=
  ⟨oneShiftGrid, oneShiftGrid_halfDensity, oneShiftGrid_threePeriods,
    oneShiftGrid_not_periodic⟩

end FourierGaps
