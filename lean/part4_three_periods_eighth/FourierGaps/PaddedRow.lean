-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Grid
public import FourierGaps.Rectangular

/-!
# A row of separated cells
Version 1.00. Keep the entire original ball, including the points in partial cells.
Use the full cells for local copies. The first coordinate encodes the cell number.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical

structure Row where
  n : ℝ
  r : ℝ
  t : ℝ
  g : ℝ
  d : ℝ
  hn : 0 < n
  hr : 0 < r
  ht : 1 ≤ t
  hg : 0 < g
  hd : 0 < d
  width : d * (r / n) = t - 2 * g

namespace Row
abbrev Z := Fin 4 → ℤ
variable (D : Row)

def A := D.t - 2 * D.g
def boxes := grid (D.n + 2)
def core := grid (D.n + -2)
def L (k : Fin 4) := D.t * (if k = 0 then (D.boxes.card : ℝ) else 1)

theorem positive : 0 < D.A := by
  rw [A, ← D.width]
  exact mul_pos D.hd (div_pos D.hr D.hn)

theorem count_pos : 0 < D.boxes.card := by
  refine Finset.card_pos.mpr ⟨0, mem_grid.mpr ?_⟩
  have hz : intVec 0 = 0 := by ext; simp [intVec]
  rw [hz, norm_zero]
  linarith [D.hn]

theorem one_le_L (k : Fin 4) : 1 ≤ D.L k := by
  unfold L
  split
  · exact one_le_mul_of_one_le_of_one_le D.ht (by exact_mod_cast D.count_pos)
  · simpa using D.ht

theorem pos_L (k : Fin 4) : 0 < D.L k := zero_lt_one.trans_le (D.one_le_L k)

theorem prod_L : (∏ i, D.L i) = D.boxes.card * D.t ^ 4 := by
  rw [Fin.prod_univ_four]
  simp [L]
  ring

def scalePoint (x : E4) := (D.r / D.n)⁻¹ • x
def loc (z : Z) (x : E4) : E4 := D.d • x - D.A • intVec z

theorem scale_norm (x : E4) : ‖D.scalePoint x‖ < D.n ↔ ‖x‖ < D.r := by
  have hp := div_pos D.hr D.hn
  rw [scalePoint, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_lt_iff₀ hp, div_mul_cancel₀ _ D.hn.ne']

theorem loc_eq (z : Z) (x : E4) :
    D.loc z x = D.A • (D.scalePoint x - intVec z) := by
  rw [loc, smul_sub, scalePoint, smul_smul]
  have he : D.A * (D.r / D.n)⁻¹ = D.d := by
    rw [A, ← D.width, mul_inv_cancel_right₀ (div_pos D.hr D.hn).ne']
  rw [he]

def Inside (u : E4) := ∀ k, 0 ≤ u k ∧ u k < D.A

theorem inside_iff (z : Z) (x : E4) :
    D.Inside (D.loc z x) ↔ indexOf (D.scalePoint x) = z := by
  rw [D.loc_eq]
  constructor
  · intro hi
    funext k
    have hk := hi k
    change 0 ≤ D.A * (D.scalePoint x k - z k) ∧
        D.A * (D.scalePoint x k - z k) < D.A at hk
    apply Int.floor_eq_iff.mpr
    have h₁ := nonneg_of_mul_nonneg_right hk.1 D.positive
    have h₂ : D.scalePoint x k - z k < 1 :=
      lt_of_mul_lt_mul_left (hk.2.trans_eq (mul_one D.A).symm) D.positive.le
    constructor <;> linarith
  · intro hz k
    rw [← hz]
    have hu := grid_remainder (D.scalePoint x) k
    rw [PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg D.positive.le hu.1,
      (mul_lt_mul_of_pos_left hu.2 D.positive).trans_eq (mul_one _)⟩

def box (x : E4) (hx : ‖x‖ < D.r) : D.boxes :=
  ⟨indexOf (D.scalePoint x), index_in_grid _ _ ((D.scale_norm x).mpr hx)⟩

def outer (j : D.core) : D.boxes :=
  ⟨j.val, mem_grid.mpr ((mem_grid.mp j.property).trans (by linarith))⟩

theorem outer_injective : Function.Injective D.outer :=
  fun _ _ h => Subtype.ext (congrArg (fun z : D.boxes => z.val) h)

theorem core_mem (j : D.core) (x : E4) (hi : D.Inside (D.loc j.val x)) :
    ‖x‖ < D.r := by
  have hu := grid_remainder (D.scalePoint x)
  rw [(D.inside_iff _ _).mp hi] at hu
  apply (D.scale_norm _).mp
  have h := norm_add_le (D.scalePoint x - intVec j.val) (intVec j.val)
  rw [sub_add_cancel] at h
  linarith [originCube_norm hu, mem_grid.mp j.property]

/-- The position of the padded box's lower corner inside a period. -/
def anchor (j : D.boxes) : E4 :=
  WithLp.toLp 2 fun k => D.g + D.t * (if k = 0 then ((D.boxes.equivFin j).val : ℝ) else 0)

theorem anchor_bounds (j : D.boxes) (k : Fin 4) :
    0 < D.anchor j k ∧ D.anchor j k + D.A < D.L k := by
  have ht := zero_lt_one.trans_le D.ht
  have hg := D.hg
  by_cases hk : k = 0
  · have hj : ((D.boxes.equivFin j).val : ℝ) + 1 ≤ D.boxes.card := by
      exact_mod_cast (D.boxes.equivFin j).isLt
    simp only [anchor, WithLp.ofLp_toLp, L, hk, ite_true, A]
    exact ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left hj ht.le]⟩
  · simp only [anchor, WithLp.ofLp_toLp, L, hk, ite_false, A]
    constructor <;> linarith

theorem point_bounds (j : D.boxes) {u : E4} (hu : D.Inside u) (k : Fin 4) :
    0 ≤ (D.anchor j + u) k ∧ (D.anchor j + u) k ≤ D.L k := by
  rw [PiLp.add_apply]
  exact ⟨add_nonneg (D.anchor_bounds j k).1.le (hu k).1,
    ((add_lt_add_right (hu k).2 _).trans (D.anchor_bounds j k).2).le⟩

/-- The cell numbering and residue argument also work for a single box. -/
def cell {M : ℕ} (j : Fin M) (m : Z) : Z :=
  fun k => if k = 0 then (j.val : ℤ) + m k * M else m k

theorem cell_eq {M : ℕ} {i j : Fin M} {m : Z} (h : cell j m = cell i 0) :
    j = i ∧ m = 0 := by
  have h0 : (j.val : ℤ) + m 0 * M = i.val := by simpa [cell] using congrFun h 0
  have hji : j = i := by
    have hm := congrArg (fun z : ℤ => z % M) h0
    rw [Int.add_mul_emod_self_right, ← Int.natCast_emod, ← Int.natCast_emod,
      Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt i.isLt] at hm
    exact Fin.ext (by exact_mod_cast hm)
  subst j
  refine ⟨rfl, ?_⟩
  funext k
  by_cases hk : k = 0
  · subst k
    simpa [i.pos.ne'] using h0
  · simpa [cell, hk] using congrFun h k

theorem translated_coord (j : D.boxes) (m : Z) (k : Fin 4) :
    D.anchor j k + latticeShift (rectBasis D.L) m k =
      D.g + D.t * (cell (D.boxes.equivFin j) m k : ℝ) := by
  rw [rect_shift]
  by_cases hk : k = 0 <;> simp [anchor, L, cell, hk]
  ring

theorem near {j j' : D.boxes} {u v : E4} (hu : D.Inside u) (hv : D.Inside v)
    {m : Z} (h : ‖D.anchor j + u - (D.anchor j' + v) + latticeShift (rectBasis D.L) m‖ < D.g) :
    j = j' ∧ m = 0 := by
  have hc : cell (D.boxes.equivFin j) m = cell (D.boxes.equivFin j') 0 := by
    funext k
    have hk := (PiLp.norm_apply_le _ k).trans_lt h
    rw [Real.norm_eq_abs, PiLp.add_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.add_apply] at hk
    have he := D.translated_coord j m k
    have he' := D.translated_coord j' 0 k
    rw [rect_shift, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero] at he'
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hk
    have hp := zero_le_one.trans D.ht
    have hg := D.hg
    have hA : D.A = D.t - 2 * D.g := rfl
    have hj := hu k
    have hj' := hv k
    generalize cell (D.boxes.equivFin j) m k = a at *
    generalize cell (D.boxes.equivFin j') 0 k = b at *
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hs : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
      linarith [mul_le_mul_of_nonneg_left hs hp]
    · rfl
    · have hs : (b : ℝ) + 1 ≤ a := by exact_mod_cast (show b + 1 ≤ a by omega)
      linarith [mul_le_mul_of_nonneg_left hs hp]
  exact ⟨D.boxes.equivFin.injective (cell_eq hc).1, (cell_eq hc).2⟩

end Row
end FourierGaps
